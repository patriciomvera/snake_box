import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1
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
private def s37876 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1103514964915290292) (lf 8560036937906308562980) (lf 155653)) (node (lf 10478164998020038606860) (lf 117660831105064) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 35737953558569) (lf 94563234840616) (lf 35737953558569) (lf 35737953558569)) (node (lf 8117540287063797563540) (lf 1062946279485440048) (lf 8117540287063797563540) (lf 8117540287063797563540))) (node (node (lf 1677795333) (lf 3457297) (lf 9076770962947600744504) (lf 1677795333)) (node (lf 31338833174537) (lf 15033983072) (lf 31338833174537) (lf 31338833174537)) (node (lf 4362592303) (lf 11543363628) (lf 4362592303) (lf 4362592303)) (node (lf 1008925627905638600) (lf 1153018270757289992) (lf 1008925627905638600) (lf 1008925627905638600))) (node (node (lf 3288457225) (lf 3178821) (lf 3288457225) (lf 3288457225)) (node (lf 91276186993368266130636814) (lf 963853888912998424) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 8412670172895966150788) (lf 954868679756595264) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 17248821465) (lf 107761669537806) (lf 17248821465) (lf 17248821465))) (node (node (lf 100615582834835) (lf 3424633) (lf 100615582834835) (lf 100615582834835)) (node (lf 31339638464533) (lf 116558702215196) (lf 31339638464533) (lf 31339638464533)) (node (lf 12249124496039062568972) (lf 1062934733740933134) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 128108541542600) (lf 17181212708) (lf 128108541542600) (lf 128108541542600)))) (node (node (node (lf 7158066364012550996100) (lf 7986815033) (lf 9076770951952484466724) (lf 7158066364012550996100)) (node (lf 122606218043535) (lf 13087637548) (lf 122606218043535) (lf 122606218043535)) (node (lf 106115288719541) (lf 1008905279020367912) (lf 106115288719541) (lf 106115288719541)) (node (lf 103367511432038939215052822) (lf 1099008059235991579) (lf 103367511432038939215052822) (lf 103367511432038939215052822))) (node (node (lf 9597722763) (lf 3440925) (lf 9076770970644182138950) (lf 9597722763)) (node (lf 3154485291) (lf 7526983234382605828120) (lf 3154485291) (lf 3154485291)) (node (lf 11806208975238779568176) (lf 900815588220796974) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1810643) (lf 1153040260990173192) (lf 1810643) (lf 1810643))) (node (node (lf 29139004465171) (lf 3440973) (lf 29139004465171) (lf 29139004465171)) (node (lf 131403384971407) (lf 86871887822876) (lf 131403384971407) (lf 131403384971407)) (node (lf 48933166964805) (lf 13690847308) (lf 48933166964805) (lf 48933166964805)) (node (lf 1990819) (lf 82473304375316) (lf 1990819) (lf 1990819))) (node (node (lf 7895918115861830975622) (lf 83568118751256) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 101716973625493) (lf 7527046288075924013086) (lf 101716973625493) (lf 101716973625493)) (node (lf 61028197556295) (lf 891797948437413910) (lf 61028197556295) (lf 61028197556295)) (node (lf 59930564993069) (lf 130853695766576) (lf 59930564993069) (lf 59930564993069)))) (node (node (node (lf 10000375941) (lf 17248936127) (lf 9076626837863919976486) (lf 10000375941)) (node (lf 55528894341157) (lf 13087719478) (lf 55528894341157) (lf 55528894341157)) (node (lf 516139) (lf 117653516173352) (lf 516139) (lf 516139)) (node (lf 9076798002144061571222) (lf 91268592222216) (lf 9076798002144061571222) (lf 9076798002144061571222))) (node (node (lf 42334217805837) (lf 3309863) (lf 42334217805837) (lf 42334217805837)) (node (lf 59926672416781) (lf 6715389545532692463640) (lf 59926672416781) (lf 59926672416781)) (node (lf 1153027620231151792) (lf 8265006135112823734324) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 6241755165) (lf 118756651761676) (lf 6241755165) (lf 6241755165))) (node (node (lf 117108257235091) (lf 3473751) (lf 117108257235091) (lf 117108257235091)) (node (lf 4362477615) (lf 7527046286976412385308) (lf 4362477615) (lf 4362477615)) (node (lf 128106595147973) (lf 747682759421771784) (lf 128106595147973) (lf 128106595147973)) (node (lf 16443613413) (lf 9002983966861419020308) (lf 16443613413) (lf 16443613413))) (node (node (lf 10330428896601853558792) (lf 963856087936163868) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 65424767508519) (lf 8264952079822667284510) (lf 65424767508519) (lf 65424767508519)) (node (lf 5704933395) (lf 15570526312) (lf 5704933395) (lf 5704933395)) (node (lf 7449927727) (lf 134153572876356) (lf 7449927727) (lf 7449927727)))) (node (node (node (lf 4765048839) (lf 3326211) (lf 1153030368069730352) (lf 4765048839)) (node (lf 88859811084653856798556166) (lf 13690830915) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1548349) (lf 8264952087519248678956) (lf 1548349) (lf 1548349)) (node (lf 5973385289) (lf 8707601867903835865096) (lf 5973385289) (lf 5973385289))) (node (node (lf 2080497671) (lf 3408183) (lf 2080497671) (lf 2080497671)) (node (lf 130304812884133) (lf 810731501045317656) (lf 130304812884133) (lf 130304812884133)) (node (lf 97926090784102505085681668) (lf 8265006136212335362102) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15101321375) (lf 9002839847275296391180) (lf 15101321375) (lf 15101321375))) (node (node (lf 7822230220957885309074) (lf 3514795) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 12886352046) (lf 819740899323330588) (lf 12886352046) (lf 12886352046)) (node (lf 15638012041) (lf 882790748511567884) (lf 15638012041) (lf 15638012041)) (node (lf 16040927463) (lf 9076536757075279380502) (lf 16040927463) (lf 16040927463))) (node (node (lf 972878684850667668) (lf 963877533244899358) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 135802102669463) (lf 918821190637289502) (lf 135802102669463) (lf 135802102669463)) (node (lf 102762974726248130400632852) (lf 1062939682415673380) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16443662547) (lf 129757942218856) (lf 16443662547) (lf 16443662547))))) (node (node (node (node (lf 1204357) (lf 7986896951) (lf 6789194542823244169252) (lf 1204357)) (node (lf 846763051944411276) (lf 1597480) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 3825655849) (lf 810743593928343592) (lf 3825655849) (lf 3825655849)) (node (lf 9003002018649834291348) (lf 891820488761327684) (lf 9003002018649834291348) (lf 9003002018649834291348))) (node (node (lf 79791760605869319544422404) (lf 3178773) (lf 9076843020541638803512) (lf 79791760605869319544422404)) (node (lf 26940786647049) (lf 6715317487938654404632) (lf 26940786647049) (lf 26940786647049)) (node (lf 4228243487) (lf 123156845821996) (lf 4228243487) (lf 4228243487)) (node (lf 1008925627905540248) (lf 8560117987306438590472) (lf 1008925627905540248) (lf 1008925627905540248))) (node (node (lf 149536802717704) (lf 3342661) (lf 149536802717704) (lf 149536802717704)) (node (lf 91277957943850287122137102) (lf 116558433779736) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 98531217785703672605851654) (lf 8265096213702441074752) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1925349) (lf 129751902421006) (lf 1925349) (lf 1925349))) (node (node (lf 118208171548823) (lf 3187075) (lf 118208171548823) (lf 118208171548823)) (node (lf 93089501971846011145191444) (lf 783713199668396062) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 15906480331) (lf 10403086356) (lf 15906480331) (lf 15906480331)) (node (lf 15638249672) (lf 118758396592166) (lf 15638249672) (lf 15638249672)))) (node (node (node (lf 2483101701) (lf 7852466233) (lf 1153049058962374692) (lf 2483101701)) (node (lf 999903581552459918) (lf 13087653934) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 864792845495992472) (lf 1008906378532012072) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 122610110881991) (lf 6493884492663606050824) (lf 122610110881991) (lf 122610110881991))) (node (node (lf 13624270987) (lf 3359007) (lf 1153049062452035672) (lf 13624270987)) (node (lf 11611234443) (lf 8264852997332330070040) (lf 11611234443) (lf 11611234443)) (node (lf 1441187619047669808) (lf 1008901980485697582) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1827019) (lf 6051171644292049518604) (lf 1827019) (lf 1827019))) (node (node (lf 46731190542357) (lf 3408207) (lf 46731190542357) (lf 46731190542357)) (node (lf 8781442908838841073806) (lf 819740897712603164) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 48933166964745) (lf 14227767374) (lf 48933166964745) (lf 48933166964745)) (node (lf 7852597349) (lf 118757188632596) (lf 7852597349) (lf 7852597349))) (node (node (lf 7896026205551422750854) (lf 10201096216) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 134702859460757) (lf 94568603549726) (lf 134702859460757) (lf 134702859460757)) (node (lf 12322848423038629232654) (lf 11007123492) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 13429720636300764741676) (lf 107764488110136) (lf 13429720636300764741676) (lf 13429720636300764741676)))) (node (node (node (lf 13221666949) (lf 140753999085758) (lf 1153040263003439142) (lf 13221666949)) (node (lf 88255274414894044026257412) (lf 12886237248) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 94905178124558540946620442) (lf 14227767336) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1777753) (lf 108860778528776) (lf 1777753) (lf 1777753))) (node (node (lf 95118293049477) (lf 3391789) (lf 95118293049477) (lf 95118293049477)) (node (lf 90673421238059478307651596) (lf 7822194189957278826520) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 581699) (lf 112162266251316) (lf 581699) (lf 581699)) (node (lf 14832804045) (lf 135249326424076) (lf 14832804045) (lf 14832804045))) (node (node (lf 86321931657349) (lf 3359067) (lf 86321931657349) (lf 86321931657349)) (node (lf 3288703017) (lf 7084333436405832597532) (lf 3288703017) (lf 3288703017)) (node (lf 13490512009) (lf 891797947497889800) (lf 13490512009) (lf 13490512009)) (node (lf 16443547813) (lf 91269531746326) (lf 16443547813) (lf 16443547813))) (node (node (lf 84122774184073) (lf 10469531676) (lf 84122774184073) (lf 84122774184073)) (node (lf 93696104730989123407855654) (lf 819741998834958366) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 16309215443) (lf 16375832692) (lf 16309215443) (lf 16309215443)) (node (lf 131407344877742) (lf 127556637229126) (lf 131407344877742) (lf 131407344877742)))) (node (node (node (lf 13355786375) (lf 3514795) (lf 1153040263674527792) (lf 13355786375)) (node (lf 819750800901554310) (lf 1335374) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 4094074925) (lf 100067101294636) (lf 4094074925) (lf 4094074925)) (node (lf 5973286937) (lf 6789149491433807593480) (lf 5973286937) (lf 5973286937))) (node (node (lf 43433863536651) (lf 3391803) (lf 43433863536651) (lf 43433863536651)) (node (lf 8707655931444491223180) (lf 819738700300075032) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 117111747322053) (lf 112162400469046) (lf 117111747322053) (lf 117111747322053)) (node (lf 1843297) (lf 9002983962463372509196) (lf 1843297) (lf 1843297))) (node (node (lf 1237015) (lf 3342691) (lf 1237015) (lf 1237015)) (node (lf 3557187603) (lf 864776895597117468) (lf 3557187603) (lf 3557187603)) (node (lf 5302231115) (lf 1098963530625744908) (lf 5302231115) (lf 5302231115)) (node (lf 16577847527) (lf 7969822184643240591382) (lf 16577847527) (lf 16577847527))) (node (node (lf 1269787) (lf 13087522846) (lf 1269787) (lf 1269787)) (node (lf 135801968320663) (lf 1008893184392675358) (lf 135801968320663) (lf 135801968320663)) (node (lf 119311307530389) (lf 882796796832153638) (lf 119311307530389) (lf 119311307530389)) (node (lf 16309182643) (lf 17181769832) (lf 16309182643) (lf 16309182643))))) (node (node (node (node (lf 1204359) (lf 16577781975) (lf 1153018272636338212) (lf 1204359)) (node (lf 8117414155484147122316) (lf 864785697394393132) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 4362543157) (lf 918829986595848232) (lf 4362543157) (lf 4362543157)) (node (lf 65426915254295) (lf 1071964473856475204) (lf 65426915254295) (lf 65426915254295))) (node (node (lf 900803497552822404) (lf 3211543) (lf 8560181070686570725444) (lf 900803497552822404)) (node (lf 57727112224777) (lf 85772107743256) (lf 57727112224777) (lf 57727112224777)) (node (lf 1581247) (lf 7822239238048180518958) (lf 1581247) (lf 1581247)) (node (lf 761931) (lf 1153022668803866632) (lf 761931) (lf 761931))) (node (node (lf 10134659219) (lf 3293511) (lf 10134659219) (lf 10134659219)) (node (lf 105015240155303) (lf 711654505716105244) (lf 105015240155303) (lf 105015240155303)) (node (lf 118210990497927) (lf 123158187999296) (lf 118210990497927) (lf 118210990497927)) (node (lf 1925351) (lf 17181032462) (lf 1925351) (lf 1925351))) (node (node (lf 100615985488019) (lf 734172511369134104) (lf 100615985488019) (lf 100615985488019)) (node (lf 101716973740181) (lf 86866653413406) (lf 101716973740181) (lf 101716973740181)) (node (lf 15906480325) (lf 891797948303196180) (lf 15906480325) (lf 15906480325)) (node (lf 15906726091) (lf 135251071254566) (lf 15906726091) (lf 15906726091)))) (node (node (node (lf 4630618117) (lf 1693418338862694456) (lf 7969786164642314584102) (lf 4630618117)) (node (lf 352291) (lf 12080930868) (lf 352291) (lf 352291)) (node (lf 105565532897432) (lf 954868679756480552) (lf 105565532897432) (lf 105565532897432)) (node (lf 135804250415255) (lf 6124958618387998687240) (lf 135804250415255) (lf 135804250415255))) (node (node (lf 1946263563) (lf 3490079) (lf 1153056759033544792) (lf 1946263563)) (node (lf 15771984011) (lf 810731499300388888) (lf 15771984011) (lf 15771984011)) (node (lf 141300197744817) (lf 123156980039726) (lf 141300197744817) (lf 141300197744817)) (node (lf 1663131) (lf 8559955859918876213260) (lf 1663131) (lf 1663131))) (node (node (lf 46732801122309) (lf 3375445) (lf 46732801122309) (lf 46732801122309)) (node (lf 1450033) (lf 85767141785628) (lf 1450033) (lf 1450033)) (node (lf 57729259970569) (lf 8265105231896812109908) (lf 57729259970569) (lf 57729259970569)) (node (lf 7315693605) (lf 135249863294996) (lf 7315693605) (lf 7315693605))) (node (node (lf 48929945346069) (lf 107212853018652) (lf 48929945346069) (lf 48929945346069)) (node (lf 9002857885867424759956) (lf 8264925058224903012382) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 15101173961) (lf 12349300792) (lf 15101173961) (lf 15101173961)) (node (lf 130307833233580) (lf 129754720993336) (lf 130307833233580) (lf 130307833233580)))) (node (node (node (lf 1006706695) (lf 17248821441) (lf 8560118009296671146032) (lf 1006706695)) (node (lf 810742502000967812) (lf 954873077803057219) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 1548443) (lf 8264925065921484406828) (lf 1548443) (lf 1548443)) (node (lf 48934106603545) (lf 134149546344456) (lf 48934106603545) (lf 48934106603545))) (node (node (lf 774704907278172292) (lf 3408175) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 130304007577771) (lf 783709903281045528) (lf 130304007577771) (lf 130304007577771)) (node (lf 1630403) (lf 8265096207105371308084) (lf 1630403) (lf 1630403)) (node (lf 6510338135) (lf 8560027917512914272268) (lf 6510338135) (lf 6510338135))) (node (node (lf 117108257235077) (lf 3490139) (lf 117108257235077) (lf 117108257235077)) (node (lf 4362477609) (lf 95667980976156) (lf 4362477609) (lf 4362477609)) (node (lf 14564270277) (lf 1098963530357309448) (lf 14564270277) (lf 14564270277)) (node (lf 7986815079) (lf 118757322850326) (lf 7986815079) (lf 7986815079))) (node (node (lf 119307280507017) (lf 878296495940796446) (lf 119307280507017) (lf 119307280507017)) (node (lf 93696104730988573316399126) (lf 7527136360068471586846) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1744981) (lf 2097307) (lf 1744981) (lf 1744981)) (node (lf 7315726385) (lf 135253218738246) (lf 7315726385) (lf 7315726385)))) (node (node (node (lf 11208417415) (lf 3211529) (lf 9076897059339120836656) (lf 11208417415)) (node (lf 8486322024707295297670) (lf 14228414548) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 12953559213) (lf 105564659515436) (lf 12953559213) (lf 12953559213)) (node (lf 119311441764505) (lf 9002758780282980319240) (lf 119311441764505) (lf 119311441764505))) (node (node (lf 783713206178758790) (lf 3350935) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 1433647) (lf 864774696573861912) (lf 1433647) (lf 1433647)) (node (lf 117111478853765) (lf 117659958689846) (lf 117111478853765) (lf 117111478853765)) (node (lf 193520556818524) (lf 9003074034455920082956) (lf 193520556818524) (lf 193520556818524))) (node (node (lf 47832447000599) (lf 3375473) (lf 47832447000599) (lf 47832447000599)) (node (lf 16308936883) (lf 109961632350236) (lf 16308936883) (lf 16308936883)) (node (lf 13758980235) (lf 738675560569667598) (lf 13758980235) (lf 13758980235)) (node (lf 16577781927) (lf 96768029491236) (lf 16577781927) (lf 16577781927))) (node (node (lf 1286299) (lf 107214061027368) (lf 1286299) (lf 1286299)) (node (lf 9076626847213796245654) (lf 8265105202209998159902) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 121510599237781) (lf 1062940781927301158) (lf 121510599237781) (lf 121510599237781)) (node (lf 7852679221) (lf 135255903092846) (lf 7852679221) (lf 7852679221))))) (node (node (node (node (lf 1335435) (lf 7986913385) (lf 9002839860469435924516) (lf 1335435)) (node (lf 10551960982613777399830) (lf 94568939372588) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 35737953443865) (lf 819754091852234792) (lf 35737953443865) (lf 35737953443865)) (node (lf 103367511432038939215151174) (lf 1071965573368102982) (lf 103367511432038939215151174) (lf 103367511432038939215151174))) (node (node (lf 109961364447364) (lf 3424537) (lf 8560262136579375169606) (lf 109961364447364)) (node (lf 57728185999369) (lf 6641539518842936737816) (lf 57728185999369) (lf 57728185999369)) (node (lf 12819226783) (lf 7527136368864564609070) (lf 12819226783) (lf 12819226783)) (node (lf 1007711) (lf 7969885227341442498568) (lf 1007711) (lf 1007711))) (node (node (lf 14161207443) (lf 3457353) (lf 14161207443) (lf 14161207443)) (node (lf 131404458762415) (lf 7084261378811794538524) (lf 131404458762415) (lf 131404458762415)) (node (lf 1035937878814244998) (lf 116561655005256) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1990891) (lf 6789194530728616263694) (lf 1990891) (lf 1990891))) (node (node (lf 118208171532423) (lf 819738699561877528) (lf 118208171532423) (lf 118208171532423)) (node (lf 134702322573461) (lf 10603528222) (lf 134702322573461) (lf 134702322573461)) (node (lf 15906480269) (lf 738675561106538518) (lf 15906480269) (lf 15906480269)) (node (lf 15772246187) (lf 108863462883376) (lf 15772246187) (lf 15772246187)))) (node (node (node (lf 9463472261) (lf 17249001711) (lf 7969822193439333613606) (lf 9463472261)) (node (lf 1400995) (lf 864791188510081078) (lf 1400995) (lf 1400995)) (node (lf 499755) (lf 1008916274136809512) (lf 499755) (lf 499755)) (node (lf 135804653068487) (lf 8559955857719852957704) (lf 135804653068487) (lf 135804653068487))) (node (node (lf 3020005381) (lf 3309861) (lf 1153055660864077932) (lf 3020005381)) (node (lf 59926403964965) (lf 954846689523728408) (lf 59926403964965) (lf 59926403964965)) (node (lf 141300197695665) (lf 8264961099116549947444) (lf 141300197695665) (lf 141300197695665)) (node (lf 6510321741) (lf 96766418878476) (lf 6510321741) (lf 6510321741))) (node (node (lf 83418980840614172431630340) (lf 3539285) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 35737416622121) (lf 10469310492) (lf 35737416622121) (lf 35737416622121)) (node (lf 12101532535098123534344) (lf 96767426125872) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 15906709733) (lf 7305739396888977145876) (lf 15906709733) (lf 15906709733))) (node (node (lf 31337759285257) (lf 864780749122306076) (lf 31337759285257) (lf 31337759285257)) (node (lf 1499191) (lf 7379508364282998194206) (lf 1499191) (lf 1499191)) (node (lf 1835208) (lf 13288562758) (lf 1835208) (lf 1835208)) (node (lf 1957999) (lf 17181376568) (lf 1957999) (lf 1957999)))) (node (node (node (lf 2617368583) (lf 3195139) (lf 7969876242132420296752) (lf 2617368583)) (node (lf 8412526040113556504708) (lf 13423370312) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1466539) (lf 7379508371979579588652) (lf 1466539) (lf 1466539)) (node (lf 48934106505241) (lf 6493992579054663139336) (lf 48934106505241) (lf 48934106505241))) (node (node (lf 7527046286980775231620) (lf 3522863) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 97318390243469) (lf 95667712540696) (lf 97318390243469) (lf 97318390243469)) (node (lf 46734412161093) (lf 123157382692916) (lf 46734412161093) (lf 46734412161093)) (node (lf 6376054815) (lf 9002803818478277361676) (lf 6376054815) (lf 6376054815))) (node (node (lf 117110136348821) (lf 3408225) (lf 117110136348821) (lf 117110136348821)) (node (lf 106114751783085) (lf 810733700068573212) (lf 106114751783085) (lf 106114751783085)) (node (lf 119310502109321) (lf 738675560435449868) (lf 119310502109321) (lf 119310502109321)) (node (lf 7449927719) (lf 134150485868566) (lf 7449927719) (lf 7449927719))) (node (node (lf 119309428007061) (lf 900806791725080606) (lf 119309428007061) (lf 119309428007061)) (node (lf 105015777091751) (lf 8265006123018195828766) (lf 105015777091751) (lf 105015777091751)) (node (lf 64327403610133) (lf 882795697320525860) (lf 64327403610133) (lf 64327403610133)) (node (lf 1990771) (lf 130856380121176) (lf 1990771) (lf 1990771)))) (node (node (node (lf 1122313) (lf 3457291) (lf 8560181064089500958776) (lf 1122313)) (node (lf 57727112241189) (lf 14362001475) (lf 57727112241189) (lf 57727112241189)) (node (lf 12684992669) (lf 7822338316140471222316) (lf 12684992669) (lf 12684992669)) (node (lf 123709622493385) (lf 7305703361494888349704) (lf 123709622493385) (lf 123709622493385))) (node (node (lf 95668115988614) (lf 3473729) (lf 95668115988614) (lf 95668115988614)) (node (lf 61026049810471) (lf 900803493592891416) (lf 61026049810471) (lf 61026049810471)) (node (lf 8412670172896167502018) (lf 109964048269376) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 17248821471) (lf 90169483231246) (lf 17248821471) (lf 17248821471))) (node (node (lf 47832447049751) (lf 3539313) (lf 47832447049751) (lf 47832447049751)) (node (lf 1482805) (lf 963856087936253980) (lf 1482805) (lf 1482805)) (node (lf 42336231399437) (lf 882790748645785614) (lf 42336231399437) (lf 42336231399437)) (node (lf 860261) (lf 127554355527716) (lf 860261) (lf 860261))) (node (node (lf 1286173) (lf 107215269134376) (lf 1286173) (lf 1286173)) (node (lf 35737953558581) (lf 819749693805658152) (lf 35737953558581) (lf 35737953558581)) (node (lf 134705007206597) (lf 882802294390292528) (lf 134705007206597) (lf 134705007206597)) (node (lf 134705544077493) (lf 17181884534) (lf 134705544077493) (lf 134705544077493)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 1103514964915290292) (lf 8707610890496253411364) (lf 77978150488493595035746308)) (node (lf 85837127663780156267462668) (lf 327715) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 35737953558553) (lf 954857684640038952) (lf 35737953558553) (lf 35737953558553)) (node (lf 9003002018649834406036) (lf 1071953478740197424) (lf 9003002018649834406036) (lf 9003002018649834406036))) (node (node (lf 2751668233) (lf 3490065) (lf 1153040264211398712) (lf 2751668233)) (node (lf 57728185999399) (lf 5829873772398985314328) (lf 57728185999399) (lf 57728185999399)) (node (lf 4362592287) (lf 8265096202707324796972) (lf 4362592287) (lf 4362592287)) (node (lf 8265118743802991411352) (lf 7231952413996934955016) (lf 8265118743802991411352) (lf 8265118743802991411352))) (node (node (lf 3288440841) (lf 3195205) (lf 3288440841) (lf 3288440841)) (node (lf 91277957943850287122169894) (lf 10201186328) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1630279) (lf 1008911876090347584) (lf 1630279) (lf 1630279)) (node (lf 1153045214564942040) (lf 108861181181966) (lf 1153045214564942040) (lf 1153045214564942040))) (node (node (lf 118207768879251) (lf 3449251) (lf 118207768879251) (lf 118207768879251)) (node (lf 64325255864357) (lf 117658213859356) (lf 64325255864357) (lf 64325255864357)) (node (lf 12249124504285601153036) (lf 1071941932995690510) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 15638249700) (lf 96768163708966) (lf 15638249700) (lf 15638249700)))) (node (node (node (lf 1089541) (lf 7986683961) (lf 1153040262869221412) (lf 1089541)) (node (lf 855771350710796430) (lf 864786796906020910) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 101717107974297) (lf 12080021544) (lf 101717107974297) (lf 101717107974297)) (node (lf 119311441748167) (lf 1099008059705819244) (lf 119311441748167) (lf 119311441748167))) (node (node (lf 11476770955) (lf 3473693) (lf 1153040265150922822) (lf 11476770955)) (node (lf 3020251147) (lf 711652309242986520) (lf 3020251147) (lf 3020251147)) (node (lf 11806208975238779568176) (lf 109962840309806) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1810635) (lf 9003056017858387312648) (lf 1810635) (lf 1810635))) (node (node (lf 46731190509587) (lf 3457357) (lf 46731190509587) (lf 46731190509587)) (node (lf 131403384938639) (lf 774704900767809564) (lf 131403384938639) (lf 131403384938639)) (node (lf 57729259987013) (lf 116561923440716) (lf 57729259987013) (lf 57729259987013)) (node (lf 8929278100447367282850) (lf 96766955749396) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 7896026205551489900690) (lf 954852741401444376) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 134702591025317) (lf 774706002561171486) (lf 134702591025317) (lf 134702591025317)) (node (lf 61029271330887) (lf 1044920335768289302) (lf 61029271330887) (lf 61029271330887)) (node (lf 7315693645) (lf 134152230699056) (lf 7315693645) (lf 7315693645)))) (node (node (node (lf 11074117765) (lf 16577847519) (lf 1153022670817132582) (lf 11074117765)) (node (lf 88255274414894044227608610) (lf 900825483422752832) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 516123) (lf 123151745400872) (lf 516123) (lf 516123)) (node (lf 9076770979996205891734) (lf 96766150443016) (lf 9076770979996205891734) (lf 9076770979996205891734))) (node (node (lf 95118293049483) (lf 3326247) (lf 95118293049483) (lf 95118293049483)) (node (lf 59926403915789) (lf 7084324427007554584600) (lf 59926403915789) (lf 59926403915789)) (node (lf 1153027620231119024) (lf 105565196386356) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 15101305045) (lf 127552744914956) (lf 15101305045) (lf 15101305045))) (node (node (lf 99516339626131) (lf 3539287) (lf 99516339626131) (lf 99516339626131)) (node (lf 401455) (lf 774704903049543708) (lf 401455) (lf 401455)) (node (lf 110514274869385) (lf 792718755695558664) (lf 110514274869385) (lf 110514274869385)) (node (lf 15906676933) (lf 1153040261795479572) (lf 15906676933) (lf 15906676933))) (node (node (lf 10330573028832560988180) (lf 963877533110681628) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 30239992635415) (lf 98966650126366) (lf 30239992635415) (lf 30239992635415)) (node (lf 14430150867) (lf 15570264168) (lf 14430150867) (lf 14430150867)) (node (lf 7449731119) (lf 135253084520516) (lf 7449731119) (lf 7449731119)))) (node (node (node (lf 9597689991) (lf 3350935) (lf 8560262124484747264048) (lf 9597689991)) (node (lf 88859811120682653817520134) (lf 13691805772) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 4362575925) (lf 98967589650476) (lf 4362575925) (lf 4362575925)) (node (lf 5973385241) (lf 9002749773083725561864) (lf 5973385241) (lf 5973385241))) (node (node (lf 3154370575) (lf 3424567) (lf 3154370575) (lf 3154370575)) (node (lf 130303739076749) (lf 8264952076524132401176) (lf 130303739076749) (lf 130303739076749)) (node (lf 97926681079912863791333380) (lf 105565330604086) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1827031) (lf 1153022669072302092) (lf 1827031) (lf 1827031))) (node (node (lf 7822230218758660702340) (lf 3539297) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 12886352044) (lf 7822239228152575868956) (lf 12886352044) (lf 12886352044)) (node (lf 128107668906121) (lf 1044920335097200652) (lf 128107668906121) (lf 128107668906121)) (node (lf 16577798375) (lf 7969786155846221561878) (lf 16577798375) (lf 16577798375))) (node (node (lf 7969822186296669536392) (lf 10603487262) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 135801968418983) (lf 112160789856286) (lf 135801968418983) (lf 135801968418983)) (node (lf 102762974708232082422267924) (lf 1098968479434702884) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 16443662515) (lf 130857453863016) (lf 16443662515) (lf 16443662515))))) (node (node (node (node (lf 1335429) (lf 7986667575) (lf 7969786163542802956324) (lf 1335429)) (node (lf 990878240020267148) (lf 783720904101576748) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 3825655833) (lf 819750793317302312) (lf 3825655833) (lf 3825655833)) (node (lf 1761367) (lf 972885282054144068) (lf 1761367) (lf 1761367))) (node (node (lf 110511187370119) (lf 3195157) (lf 1153049060304551992) (lf 110511187370119)) (node (lf 57727649128485) (lf 7084252369413516525592) (lf 57727649128485) (lf 57727649128485)) (node (lf 12953575607) (lf 98967723868206) (lf 12953575607) (lf 12953575607)) (node (lf 1008925627771322520) (lf 8707691939896383438856) (lf 1008925627771322520) (lf 1008925627771322520))) (node (node (lf 149536802701320) (lf 3162439) (lf 149536802701320) (lf 149536802701320)) (node (lf 97318524510375) (lf 8265105198911463276568) (lf 97318524510375) (lf 97318524510375)) (node (lf 98531217821732469624815622) (lf 116561118134336) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1990885) (lf 130851414065166) (lf 1990885) (lf 1990885))) (node (node (lf 100615582834823) (lf 3219847) (lf 100615582834823) (lf 100615582834823)) (node (lf 93091568025198314593337364) (lf 810734797835272222) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 13758980237) (lf 738675560972320788) (lf 13758980237) (lf 13758980237)) (node (lf 15638233288) (lf 127554489745446) (lf 15638233288) (lf 15638233288)))) (node (node (node (lf 4630585349) (lf 7047159865) (lf 9003074047650059616292) (lf 4630585349)) (node (lf 8191210140077751713934) (lf 819754091852234787) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 105565532897460) (lf 12214255656) (lf 105565532897460) (lf 105565532897460)) (node (lf 122610110881943) (lf 8707493781512778776584) (lf 122610110881943) (lf 122610110881943))) (node (node (lf 13624500363) (lf 3408159) (lf 1153051261475323992) (lf 13624500363)) (node (lf 15772000427) (lf 86871619387416) (lf 15772000427) (lf 15772000427)) (node (lf 1441187618913452080) (lf 11677581358) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 1826971) (lf 6493893502061884063756) (lf 1826971) (lf 1826971))) (node (node (lf 46732801155093) (lf 3440975) (lf 46732801155093) (lf 46732801155093)) (node (lf 8781505959783715651726) (lf 864776894657396764) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 57729259986953) (lf 1008923970718318670) (lf 57729259986953) (lf 57729259986953)) (node (lf 7047258181) (lf 127553281785876) (lf 7047258181) (lf 7047258181))) (node (node (lf 1253401) (lf 13087473688) (lf 1253401) (lf 1253401)) (node (lf 134702322458773) (lf 6715398556030482104350) (lf 134702322458773) (lf 134702322458773)) (node (lf 12322920480632667160590) (lf 11141341222) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 130307900154029) (lf 108863999754296) (lf 130307900154029) (lf 130307900154029)))) (node (node (node (lf 13221798021) (lf 140753998954686) (lf 8707908129171172032550) (lf 13221798021)) (node (lf 99517413499013) (lf 12885450816) (lf 99517413499013) (lf 99517413499013)) (node (lf 1564861) (lf 14362001448) (lf 1564861) (lf 1564861)) (node (lf 53332287348821) (lf 118756383326216) (lf 53332287348821) (lf 53332287348821))) (node (node (lf 112710479093893) (lf 3457325) (lf 112710479093893) (lf 112710479093893)) (node (lf 90673421238059478307602444) (lf 8264916047727113371672) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 614467) (lf 954862082686828596) (lf 614467) (lf 614467)) (node (lf 14832803997) (lf 17181016076) (lf 14832803997) (lf 14832803997))) (node (node (lf 99516339658901) (lf 3391835) (lf 99516339658901) (lf 99516339658901)) (node (lf 4362477613) (lf 7527055294175667142684) (lf 4362477613) (lf 4362477613)) (node (lf 128107668906183) (lf 972862740790706184) (lf 128107668906183) (lf 128107668906183)) (node (lf 15369543845) (lf 96767089967126) (lf 15369543845) (lf 15369543845))) (node (node (lf 101715094462613) (lf 13087506460) (lf 101715094462613) (lf 101715094462613)) (node (lf 93696104730989123407855638) (lf 8264961087021922041886) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 14430134419) (lf 16509747227) (lf 14430134419) (lf 14430134419)) (node (lf 7449976937) (lf 129755660517446) (lf 7449976937) (lf 7449976937)))) (node (node (node (lf 10134610055) (lf 3547567) (lf 8707908134668730171440) (lf 10134610055)) (node (lf 1035927981531652258) (lf 639043) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 4094074909) (lf 864785691690139692) (lf 4094074909) (lf 4094074909)) (node (lf 103971162662587912732344344) (lf 7969741112153366380552) (lf 103971162662587912732344344) (lf 103971162662587912732344344))) (node (node (lf 43433863667727) (lf 3473723) (lf 43433863667727) (lf 43433863667727)) (node (lf 8707709976289488486540) (lf 8264961083723387158552) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 125907840344261) (lf 12214452278) (lf 125907840344261) (lf 125907840344261)) (node (lf 1585320401457348696) (lf 1153040261258608652) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 17044108140563) (lf 3195245) (lf 17044108140563) (lf 17044108140563)) (node (lf 7717953587) (lf 7822284264148849655836) (lf 7717953587) (lf 7717953587)) (node (lf 7181295691) (lf 698139315632504846) (lf 7181295691) (lf 7181295691)) (node (lf 16040911047) (lf 9076626829067826954262) (lf 16040911047) (lf 16040911047))) (node (node (lf 237595) (lf 94568939094056) (lf 237595) (lf 237595)) (node (lf 7010591510958326464662) (lf 10603839518) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 134704470319301) (lf 891803996086911014) (lf 134704470319301) (lf 134704470319301)) (node (lf 1108019665060905138) (lf 135255768875116) (lf 1108019665060905138) (lf 1108019665060905138))))) (node (node (node (node (lf 1335431) (lf 16577781943) (lf 7969822192339821985828) (lf 1335431)) (node (lf 1302559) (lf 900814494413422636) (lf 1302559) (lf 1302559)) (node (lf 31339638497305) (lf 95662746484776) (lf 31339638497305) (lf 31339638497305)) (node (lf 47834326425623) (lf 972886381565771846) (lf 47834326425623) (lf 47834326425623))) (node (node (lf 109960357789828) (lf 3277079) (lf 1153030369411907652) (lf 109960357789828)) (node (lf 31339370061833) (lf 711652306692849688) (lf 31339370061833) (lf 31339370061833)) (node (lf 12819292335) (lf 8264961095818015064110) (lf 12819292335) (lf 12819292335)) (node (lf 1007709) (lf 7305793433487435923464) (lf 1007709) (lf 1007709))) (node (node (lf 12013707411) (lf 3342663) (lf 12013707411) (lf 12013707411)) (node (lf 97318524477583) (lf 6346391615862070296604) (lf 97318524477583) (lf 97318524477583)) (node (lf 127008023044231) (lf 112163608428616) (lf 127008023044231) (lf 127008023044231)) (node (lf 1990887) (lf 6125057700878335901710) (lf 1990887) (lf 1990887))) (node (node (lf 118208171532435) (lf 702645109250031640) (lf 118208171532435) (lf 118208171532435)) (node (lf 134702591025331) (lf 954849988058611742) (lf 134702591025331) (lf 134702591025331)) (node (lf 13758931085) (lf 972862741596012564) (lf 13758931085) (lf 13758931085)) (node (lf 15906726059) (lf 17181229094) (lf 15906726059) (lf 15906726059)))) (node (node (node (lf 2483200005) (lf 1693418338057388088) (lf 8560081975002093977638) (lf 2483200005)) (node (lf 417827) (lf 12080144436) (lf 417827) (lf 417827)) (node (lf 105565532881048) (lf 1008911876090232872) (lf 105565532881048) (lf 105565532881048)) (node (lf 135804116164807) (lf 6493893499862860808200) (lf 135804116164807) (lf 135804116164807))) (node (node (lf 3020005387) (lf 3522847) (lf 9076897090125446414440) (lf 3020005387)) (node (lf 8633859947400709554314) (lf 819738698689347608) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 106115557171377) (lf 7084369478396991160372) (lf 106115557171377) (lf 106115557171377)) (node (lf 999920077649821850) (lf 8707538819708075819020) (lf 999920077649821850) (lf 999920077649821850))) (node (node (lf 83417800140907063963435012) (lf 3391829) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 35737416622125) (lf 954848888546983964) (lf 35737416622125) (lf 35737416622125)) (node (lf 57730333745161) (lf 117661971955796) (lf 57730333745161) (lf 57730333745161)) (node (lf 7852564549) (lf 17181081620) (lf 7852564549) (lf 7852564549))) (node (node (lf 31337759301641) (lf 878296495806578716) (lf 31337759301641) (lf 31337759301641)) (node (lf 9002839869819446395028) (lf 95668115193886) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 15034056904) (lf 13154607172) (lf 15034056904) (lf 15034056904)) (node (lf 1067481769849749676) (lf 130854232637496) (lf 1067481769849749676) (lf 1067481769849749676)))) (node (node (node (lf 1543577607) (lf 17248813248) (lf 9002839867066505691184) (lf 1543577607)) (node (lf 1026919682631049378) (lf 954873085252239432) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 1564851) (lf 95669054717996) (lf 1564851) (lf 1564851)) (node (lf 6510288983) (lf 135249057988616) (lf 6510288983) (lf 6510288983))) (node (node (lf 918820095354028164) (lf 3440943) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 95119232770189) (lf 7822203197156533583896) (lf 95119232770189) (lf 95119232770189)) (node (lf 1663171) (lf 116560312827956) (lf 1663171) (lf 1663171)) (node (lf 6510338127) (lf 6494001588452941152268) (lf 6510338127) (lf 6510338127))) (node (node (lf 117110136316053) (lf 3539291) (lf 117110136316053) (lf 117110136316053)) (node (lf 4362477609) (lf 6715425576528734748700) (lf 4362477609) (lf 4362477609)) (node (lf 15638012101) (lf 698136016963354636) (lf 15638012101) (lf 15638012101)) (node (lf 7047274567) (lf 127553416003606) (lf 7047274567) (lf 7047274567))) (node (node (lf 119309428007063) (lf 878297595452440606) (lf 119309428007063) (lf 119309428007063)) (node (lf 101717107957927) (lf 864777995108745246) (lf 101717107957927) (lf 101717107957927)) (node (lf 64327135158341) (lf 747687708499165220) (lf 64327135158341) (lf 64327135158341)) (node (lf 202317522370608) (lf 17181491270) (lf 202317522370608) (lf 202317522370608)))) (node (node (node (lf 13355901063) (lf 3260681) (lf 7305793459875714990136) (lf 13355901063)) (node (lf 26940786663461) (lf 14227767363) (lf 26940786663461) (lf 26940786663461)) (node (lf 12953559197) (lf 7527172396562072010796) (lf 12953559197) (lf 12953559197)) (node (lf 123709622509769) (lf 1153012773199069192) (lf 123709622509769) (lf 123709622509769))) (node (node (lf 86871016292486) (lf 3375425) (lf 86871016292486) (lf 86871016292486)) (node (lf 26941189316623) (lf 7822284261949826400280) (lf 26941189316623) (lf 26941189316623)) (node (lf 125907571875973) (lf 123157516910646) (lf 125907571875973) (lf 125907571875973)) (node (lf 193520556818520) (lf 1153051256375050252) (lf 193520556818520) (lf 193520556818520))) (node (node (lf 47830836371475) (lf 3408241) (lf 47830836371475) (lf 47830836371475)) (node (lf 12282388627) (lf 7822338307344378200092) (lf 12282388627) (lf 12282388627)) (node (lf 15772246155) (lf 747682759824424974) (lf 15772246155) (lf 15772246155)) (node (lf 15503777959) (lf 101166076067876) (lf 15503777959) (lf 15503777959))) (node (node (lf 1302683) (lf 107214463729704) (lf 1302683) (lf 1302683)) (node (lf 9076653869361651826838) (lf 117658348077086) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 134704738771141) (lf 1071947981182058534) (lf 134704738771141) (lf 134704738771141)) (node (lf 7852564533) (lf 17181818990) (lf 7852564533) (lf 7852564533))))) (node (node (node (node (lf 1597579) (lf 7986913369) (lf 1153022670682914852) (lf 1597579)) (node (lf 10551960982613777399822) (lf 107213927071788) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 4362543145) (lf 864790088797028392) (lf 4362543145) (lf 4362543145)) (node (lf 103366625961301253300994070) (lf 1044953871208480856) (lf 103366625961301253300994070) (lf 103366625961301253300994070))) (node (node (lf 1138699) (lf 3490073) (lf 8707836089169320017990) (lf 1138699)) (node (lf 89464347826477860678582280) (lf 6715326495137909162008) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 1564847) (lf 864786791201767470) (lf 1564847) (lf 1564847)) (node (lf 680011) (lf 8560181037701221892104) (lf 680011) (lf 680011))) (node (node (lf 14161436819) (lf 3539273) (lf 14161436819) (lf 14161436819)) (node (lf 131403519221903) (lf 7526983236581629083676) (lf 131403519221903) (lf 131403519221903)) (node (lf 8486466154191170060422) (lf 117661166649416) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1925315) (lf 7969786151448175050766) (lf 1925315) (lf 1925315))) (node (node (lf 118209782210711) (lf 864774695835664408) (lf 118209782210711) (lf 118209782210711)) (node (lf 103916265447589) (lf 6641602572536254922782) (lf 103916265447589) (lf 103916265447589)) (node (lf 121509793800333) (lf 747682760361295894) (lf 121509793800333) (lf 121509793800333)) (node (lf 1071986469458493610) (lf 118759067680816) (lf 1071986469458493610) (lf 1071986469458493610)))) (node (node (node (lf 10000343173) (lf 17249001695) (lf 8560118003799113007142) (lf 10000343173)) (node (lf 1466531) (lf 12214255651) (lf 1466531) (lf 1466531)) (node (lf 499739) (lf 13422362664) (lf 499739) (lf 499739)) (node (lf 135804116066455) (lf 9002677715489687502856) (lf 135804116066455) (lf 135804116066455))) (node (node (lf 3020136461) (lf 3326245) (lf 1153056760912593012) (lf 3020136461)) (node (lf 33538393350181) (lf 1008889885857480728) (lf 33538393350181) (lf 33538393350181)) (node (lf 869299194305118384) (lf 100067638165556) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 6510321693) (lf 101164465455116) (lf 6510321693) (lf 6510321693))) (node (node (lf 83418980840616371656237060) (lf 3359063) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 3288719401) (lf 6420241642551826022428) (lf 3288719401) (lf 3288719401)) (node (lf 12101532535098123517960) (lf 698134917183275016) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 16443580645) (lf 9002839851673342902292) (lf 16443580645) (lf 16443580645))) (node (node (lf 48929945329673) (lf 900805692213452828) (lf 48929945329673) (lf 48929945329673)) (node (lf 31339772796967) (lf 7527082316872943042590) (lf 31339772796967) (lf 31339772796967)) (node (lf 15034056904) (lf 14496235547) (lf 15034056904) (lf 15034056904)) (node (lf 7449960527) (lf 108864805060676) (lf 7449960527) (lf 7449960527)))) (node (node (node (lf 4764852231) (lf 3219847) (lf 8560172052492199690288) (lf 4764852231)) (node (lf 1368103) (lf 954875276826345539) (lf 1368103) (lf 1368103)) (node (lf 1466523) (lf 7527082324569524437036) (lf 1466523) (lf 1466523)) (node (lf 5973401625) (lf 6789140484234552836104) (lf 5973401625) (lf 5973401625))) (node (node (lf 918828892453707908) (lf 3391797) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 130304007577765) (lf 6715425574329711493144) (lf 130304007577765) (lf 130304007577765)) (node (lf 55531042086981) (lf 7527136373262611120182) (lf 55531042086981) (lf 55531042086981)) (node (lf 6375989279) (lf 7969822179145682452492) (lf 6375989279) (lf 6375989279))) (node (node (lf 117110136283269) (lf 3440993) (lf 117110136283269) (lf 117110136283269)) (node (lf 105564995961004) (lf 8264952078723155656732) (lf 105564995961004) (lf 105564995961004)) (node (lf 128106595131529) (lf 747682759690207244) (lf 128106595131529) (lf 128106595131529)) (node (lf 7986798663) (lf 135249997512726) (lf 7986798663) (lf 7986798663))) (node (node (lf 119309428007049) (lf 900827138461597726) (lf 119309428007049) (lf 119309428007049)) (node (lf 135802505339063) (lf 105563719991326) (lf 135802505339063) (lf 135802505339063)) (node (lf 64327135043605) (lf 891802896575283236) (lf 64327135043605) (lf 64327135043605)) (node (lf 7852679219) (lf 134154915053656) (lf 7852679219) (lf 7852679219)))) (node (node (node (lf 1677795335) (lf 3375377) (lf 9076689898154307928120) (lf 1677795335)) (node (lf 31339370061863) (lf 14362894422) (lf 31339370061863) (lf 31339370061863)) (node (lf 864795044384964764) (lf 112161729380396) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 123709622493337) (lf 7969786148149640167432) (lf 123709622493337) (lf 123709622493337))) (node (node (lf 783713206178758790) (lf 3506497) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 34637770711055) (lf 109961363914776) (lf 34637770711055) (lf 34637770711055)) (node (lf 7822338331541218279556) (lf 918839882334961728) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15101305049) (lf 91268994875406) (lf 15101305049) (lf 15101305049))) (node (node (lf 84023517438318590189256710) (lf 3539315) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 31339638579237) (lf 10469621788) (lf 31339638579237) (lf 31339638579237)) (node (lf 59928551661581) (lf 891797947900542990) (lf 59928551661581) (lf 59928551661581)) (node (lf 860233) (lf 129753378816036) (lf 860233) (lf 860233))) (node (node (lf 10478020865789331144716) (lf 109955994943523) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 31339772813353) (lf 864785690750451752) (lf 31339772813353) (lf 31339772813353)) (node (lf 121510330671253) (lf 891809493645049904) (lf 121510330671253) (lf 121510330671253)) (node (lf 134706416615636) (lf 6494001601647080685604) (lf 134706416615636) (lf 134706416615636)))))) (node (node (node (node (node (lf 1106053) (lf 134705476960436) (lf 9002758795676143108132) (lf 1106053)) (node (lf 103914386137229) (lf 1335336) (lf 103914386137229) (lf 103914386137229)) (node (lf 4362543159) (lf 1008900880973791272) (lf 4362543159) (lf 4362543159)) (node (lf 9002984002601856041108) (lf 140749300785200) (lf 9002984002601856041108) (lf 9002984002601856041108))) (node (node (lf 4899151881) (lf 3522833) (lf 8707908139066776682552) (lf 4899151881)) (node (lf 57727112241161) (lf 702645107438092312) (lf 57727112241161) (lf 57727112241161)) (node (lf 4228309039) (lf 116559775957036) (lf 4228309039) (lf 4228309039)) (node (lf 1008925627905638552) (lf 7305739390291907379208) (lf 1008925627905638552) (lf 1008925627905638552))) (node (node (lf 149534520999944) (lf 3260741) (lf 149534520999944) (lf 149534520999944)) (node (lf 91277957880799342247591950) (lf 7896161310237346398232) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 47834058006599) (lf 12885540928) (lf 47834058006599) (lf 47834058006599)) (node (lf 106994141370981130044981282) (lf 118756785979406) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 87421443301511) (lf 3506553) (lf 87421443301511) (lf 87421443301511)) (node (lf 64325255864341) (lf 123155772080156) (lf 64325255864341) (lf 64325255864341)) (node (lf 12249124504285601103884) (lf 140747891392526) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 128108541542600) (lf 101166210285606) (lf 128108541542600) (lf 128108541542600)))) (node (node (node (lf 872488965) (lf 7852597337) (lf 8707908128071660404772) (lf 872488965)) (node (lf 999886538786652302) (lf 11678277678) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 106115288719513) (lf 864791188308672552) (lf 106115288719513) (lf 106115288719513)) (node (lf 135804250415315) (lf 5460866824533992112136) (lf 135804250415315) (lf 135804250415315))) (node (node (lf 13624254603) (lf 3490077) (lf 9003056061838852423768) (lf 13624254603)) (node (lf 7181033515) (lf 7822131139562495524888) (lf 7181033515) (lf 7181033515)) (node (lf 1441187619047702584) (lf 112161863598126) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1810587) (lf 1153049057083326472) (lf 1810587) (lf 1810587))) (node (node (lf 46732801122323) (lf 3539277) (lf 46732801122323) (lf 46732801122323)) (node (lf 7010555477762724118670) (lf 783712100156768284) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 40136939708425) (lf 117661435084876) (lf 40136939708425) (lf 40136939708425)) (node (lf 1876069) (lf 101165002326036) (lf 1876069) (lf 1876069))) (node (node (lf 7896026202252887867526) (lf 954846689523949592) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 134702591025301) (lf 7822194193255813709854) (lf 134702591025301) (lf 134702591025301)) (node (lf 61028197523471) (lf 1071941933532561430) (lf 61028197523471) (lf 61028197523471)) (node (lf 7315693613) (lf 135251742343216) (lf 7315693613) (lf 7315693613)))) (node (node (node (lf 13221601413) (lf 16577847487) (lf 7969885243834116915238) (lf 13221601413)) (node (lf 88255274378863047984037892) (lf 105558351306816) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1007679) (lf 639016) (lf 1007679) (lf 1007679)) (node (lf 9076798002144061472918) (lf 101164197019656) (lf 9076798002144061472918) (lf 9076798002144061472918))) (node (node (lf 112710479093899) (lf 3375401) (lf 112710479093899) (lf 112710479093899)) (node (lf 90671650296583557193433100) (lf 7379472332187444281368) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 1153027620096901296) (lf 900818886755680308) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 15101305037) (lf 129751768203276) (lf 15101305037) (lf 15101305037))) (node (node (lf 117108525670547) (lf 3211609) (lf 117108525670547) (lf 117108525670547)) (node (lf 35737416605737) (lf 94568469331996) (lf 35737416605737) (lf 35737416605737)) (node (lf 14564270279) (lf 828747552714588168) (lf 14564270279) (lf 14564270279)) (node (lf 15906676901) (lf 1153055654958497812) (lf 15906676901) (lf 15906676901))) (node (node (lf 10330573028832560988168) (lf 10469269532) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 34638307581975) (lf 7084369466302363254814) (lf 34638307581975) (lf 34638307581975)) (node (lf 16309199059) (lf 15838961772) (lf 16309199059) (lf 16309199059)) (node (lf 16040943791) (lf 17181474884) (lf 16040943791) (lf 16040943791)))) (node (node (node (lf 10134560903) (lf 3449251) (lf 9002983982254581809200) (lf 10134560903)) (node (lf 88859811120685952352403462) (lf 117653516173379) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 4362575917) (lf 7084369473998944649260) (lf 4362575917) (lf 4362575917)) (node (lf 6510288969) (lf 1153011673687425032) (lf 6510288969) (lf 6510288969))) (node (node (lf 5301854223) (lf 3522871) (lf 5301854223) (lf 5301854223)) (node (lf 6936768500368374268044) (lf 98966247473176) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 97926681115941660810297348) (lf 109963377180726) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 14967038111) (lf 8560262104693537964044) (lf 14967038111) (lf 14967038111))) (node (node (lf 7822230220957683957892) (lf 3162467) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1466419) (lf 100066027552796) (lf 1466419) (lf 1466419)) (node (lf 8560262138234951729288) (lf 1062934733606715404) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 15638257863) (lf 1153018271696814102) (lf 15638257863) (lf 15638257863))) (node (node (lf 972878684850667656) (lf 10940039198) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 135801968418967) (lf 954849988058923038) (lf 135801968418967) (lf 135801968418967)) (node (lf 102762974726248130400518164) (lf 792724804284579878) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 16577880275) (lf 134155988795496) (lf 16577880275) (lf 16577880275))))) (node (node (node (node (lf 1597573) (lf 16577880279) (lf 8560081973902582349860) (lf 1597573)) (node (lf 990895282651873428) (lf 878297596391964716) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 35737953542185) (lf 864786790262095912) (lf 35737953542185) (lf 35737953542185)) (node (lf 65426915254343) (lf 1044942876092203076) (lf 65426915254343) (lf 65426915254343))) (node (node (lf 110511187370117) (lf 3277077) (lf 9076897063737167347768) (lf 110511187370117)) (node (lf 31338833158153) (lf 7822122132363240767512) (lf 31338833158153) (lf 31338833158153)) (node (lf 12953575599) (lf 7084369475098456277038) (lf 12953575599) (lf 12953575599)) (node (lf 778333) (lf 9002839845076273135624) (lf 778333) (lf 778333))) (node (node (lf 1543675923) (lf 3211591) (lf 1543675923) (lf 1543675923)) (node (lf 97318524510351) (lf 117657945423896) (lf 97318524510351) (lf 97318524510351)) (node (lf 98531217821735768159698950) (lf 8265105220901695832128) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1876163) (lf 134149948997646) (lf 1876163) (lf 1876163))) (node (node (lf 118207768879239) (lf 3416479) (lf 118207768879239) (lf 118207768879239)) (node (lf 93091568025198314593222676) (lf 819741997224230942) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 112713566560397) (lf 747682760227078164) (lf 112713566560397) (lf 112713566560397)) (node (lf 7449976939) (lf 130853024677926) (lf 7449976939) (lf 7449976939)))) (node (node (node (lf 1409392645) (lf 1693418338862825560) (lf 1153055656032239652) (lf 1409392645)) (node (lf 303139) (lf 98961281540148) (lf 303139) (lf 303139)) (node (lf 864792845495992472) (lf 900825483422728232) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 135804250415303) (lf 78074452492296) (lf 135804250415303) (lf 135804250415303))) (node (node (lf 7453250302387237781643) (lf 3440927) (lf 9076897081329353392216) (lf 7453250302387237781643)) (node (lf 11745452171) (lf 774702701744554008) (lf 11745452171) (lf 11745452171)) (node (lf 106115691389105) (lf 116559910174766) (lf 106115691389105) (lf 106115691389105)) (node (lf 1728715) (lf 81373255860236) (lf 1728715) (lf 1728715))) (node (node (lf 29139004465157) (lf 3457359) (lf 29139004465157) (lf 29139004465157)) (node (lf 8781505959783715618958) (lf 900805692213231644) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 57730333745221) (lf 14362001486) (lf 57730333745221) (lf 57730333745221)) (node (lf 7047258149) (lf 129752305074196) (lf 7047258149) (lf 7047258149))) (node (node (lf 13745439023113) (lf 711654507528044572) (lf 13745439023113) (lf 13745439023113)) (node (lf 6936804533563976614036) (lf 7084333437505344225310) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 12322920488879339945998) (lf 11812429872) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 130307497500845) (lf 118759604551736) (lf 130307497500845) (lf 130307497500845)))) (node (node (node (lf 7231862348606289805445) (lf 140753462083774) (lf 9003056034351061729318) (lf 7231862348606289805445)) (node (lf 125906229502117) (lf 13087801408) (lf 125906229502117) (lf 125906229502117)) (node (lf 1548467) (lf 15033172008) (lf 1548467) (lf 1548467)) (node (lf 48934106603593) (lf 127552476479496) (lf 48934106603593) (lf 48934106603593))) (node (node (lf 112711552835717) (lf 3522861) (lf 112711552835717) (lf 112711552835717)) (node (lf 97318390292645) (lf 94568200896536) (lf 97318390292645) (lf 97318390292645)) (node (lf 680003) (lf 1008905279020580916) (lf 680003) (lf 680003)) (node (lf 14832738461) (lf 6125057699778824273932) (lf 14832738461) (lf 14832738461))) (node (node (lf 117108525703317) (lf 3440987) (lf 117108525703317) (lf 117108525703317)) (node (lf 4362477613) (lf 783712102304301084) (lf 4362477613) (lf 4362477613)) (node (lf 119310502125705) (lf 1044920334828765192) (lf 119310502125705) (lf 119310502125705)) (node (lf 9003074085041038983332) (lf 101165136543766) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 119307280507029) (lf 107212987236382) (lf 119307280507029) (lf 119307280507029)) (node (lf 93696104703966975552176150) (lf 100066161770526) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 16309182611) (lf 16510050422) (lf 16309182611) (lf 16309182611)) (node (lf 7449976881) (lf 130855172161606) (lf 7449976881) (lf 7449976881)))) (node (node (node (lf 11208351879) (lf 3383707) (lf 9003056039848619868208) (lf 11208351879)) (node (lf 1035923583015338118) (lf 1597518) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 4094009373) (lf 7822284272944942678060) (lf 4094009373) (lf 4094009373)) (node (lf 123709622509781) (lf 8560036922513145774088) (lf 123709622509781) (lf 123709622509781))) (node (node (lf 96217938911371) (lf 3506491) (lf 96217938911371) (lf 96217938911371)) (node (lf 8707709974640019669132) (lf 100065759117336) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 112713432342661) (lf 116560447045686) (lf 112713432342661) (lf 112713432342661)) (node (lf 1585320401457348696) (lf 9003056020057410568204) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 30238650343447) (lf 3342701) (lf 30238650343447) (lf 30238650343447)) (node (lf 12282405043) (lf 8265006121918684200988) (lf 12282405043) (lf 12282405043)) (node (lf 5302214667) (lf 698140415144149006) (lf 5302214667) (lf 5302214667)) (node (lf 16040911015) (lf 1153040261929697302) (lf 16040911015) (lf 16040911015))) (node (node (lf 253979) (lf 107213926793256) (lf 253979) (lf 253979)) (node (lf 9076653869361651925158) (lf 7896161313535881281566) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 117112149942421) (lf 972868789379727398) (lf 117112149942421) (lf 117112149942421)) (node (lf 2007157) (lf 17181802604) (lf 2007157) (lf 2007157))))) (node (node (node (node (lf 1597575) (lf 16577650871) (lf 8560118002699601379364) (lf 1597575)) (node (lf 10551816850382935736334) (lf 918828892922937388) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 3825639465) (lf 1008901980485435432) (lf 3825639465) (lf 3825639465)) (node (lf 52232641372183) (lf 1044943975603830854) (lf 52232641372183) (lf 52232641372183))) (node (node (lf 900803497552822404) (lf 3293463) (lf 8560262135479863541828) (lf 900803497552822404)) (node (lf 57728186064937) (lf 6346391613663047041048) (lf 57728186064937) (lf 57728186064937)) (node (lf 12819292319) (lf 100067235512366) (lf 12819292319) (lf 12819292319)) (node (lf 778323) (lf 7969876220142187741192) (lf 778323) (lf 778323))) (node (node (lf 14161191059) (lf 3375433) (lf 14161191059) (lf 14161191059)) (node (lf 131403519221927) (lf 6641539521041959993372) (lf 131403519221927) (lf 131403519221927)) (node (lf 1035945575462789314) (lf 1008916274136858696) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 1892547) (lf 6493992582353198022670) (lf 1892547) (lf 1892547))) (node (node (lf 118209782145171) (lf 774708756306296856) (lf 118209782145171) (lf 118209782145171)) (node (lf 99517816152213) (lf 963857187447570462) (lf 99517816152213) (lf 99517816152213)) (node (lf 15906611405) (lf 1044920335634071572) (lf 15906611405) (lf 15906611405)) (node (lf 16040943819) (lf 101166881374256) (lf 16040943819) (lf 16040943819)))) (node (node (node (lf 4630683653) (lf 1693417238545760312) (lf 9002803832771928522790) (lf 4630683653)) (node (lf 1351843) (lf 13087703092) (lf 1351843) (lf 1351843)) (node (lf 516157) (lf 12885426216) (lf 516157) (lf 516157)) (node (lf 118211661586583) (lf 81372987424776) (lf 118211661586583) (lf 118211661586583))) (node (node (lf 24740957888523) (lf 3178789) (lf 1153055660595642472) (lf 24740957888523)) (node (lf 1417261) (lf 864774695634141208) (lf 1417261) (lf 1417261)) (node (lf 141300197728441) (lf 7527091336166825705524) (lf 141300197728441) (lf 141300197728441)) (node (lf 1810525) (lf 90169349013516) (lf 1810525) (lf 1810525))) (node (node (lf 83418980732527781374738436) (lf 3424597) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 3288719405) (lf 963856087935942684) (lf 3288719405) (lf 3288719405)) (node (lf 12101532535098123534404) (lf 123159530176596) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 7852564517) (lf 6789194534027151147028) (lf 7852564517) (lf 7852564517))) (node (node (lf 48929945346057) (lf 810737553593761820) (lf 48929945346057) (lf 48929945346057)) (node (lf 9002857884217955877012) (lf 6715425577628246376478) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1671368) (lf 13154345028) (lf 1671368) (lf 1671368)) (node (lf 130307833036972) (lf 134152767569976) (lf 130307833036972) (lf 130307833036972)))) (node (node (node (lf 2617319431) (lf 3162371) (lf 1153022671488221232) (lf 2617319431)) (node (lf 1026915284114751620) (lf 13423108168) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1564843) (lf 6715425585324827770924) (lf 1564843) (lf 1564843)) (node (lf 53332287348761) (lf 17180983304) (lf 53332287348761) (lf 53332287348761))) (node (node (lf 918828891447050372) (lf 3457327) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 130303739125925) (lf 7895990173451506008088) (lf 130303739125925) (lf 130303739125925)) (node (lf 1728707) (lf 8265105214304626065460) (lf 1728707) (lf 1728707)) (node (lf 6510338079) (lf 8560081960708442816524) (lf 6510338079) (lf 6510338079))) (node (node (lf 99516339626117) (lf 3318163) (lf 99516339626117) (lf 99516339626117)) (node (lf 401449) (lf 7084360458003596869660) (lf 401449) (lf 401449)) (node (lf 13490495625) (lf 698139315498287116) (lf 13490495625) (lf 13490495625)) (node (lf 7047274535) (lf 129752439291926) (lf 7047274535) (lf 7047274535))) (node (node (lf 101715094446217) (lf 819744752982736926) (lf 101715094446217) (lf 101715094446217)) (node (lf 101717107957911) (lf 7822284265248361283614) (lf 101717107957911) (lf 101717107957911)) (node (lf 64327403610181) (lf 792723704772952100) (lf 64327403610181) (lf 64327403610181)) (node (lf 202317522337840) (lf 127557845188696) (lf 202317522337840) (lf 202317522337840)))) (node (node (node (lf 13356032135) (lf 3293449) (lf 8560172056890246201400) (lf 13356032135)) (node (lf 31338833174565) (lf 14228676692) (lf 31338833174565) (lf 31338833174565)) (node (lf 12685058221) (lf 900814488709169196) (lf 12685058221) (lf 12685058221)) (node (lf 123709622509721) (lf 6789194527430081380360) (lf 123709622509721) (lf 123709622509721))) (node (node (lf 95667109314694) (lf 3408193) (lf 95667109314694) (lf 95667109314694)) (node (lf 61026184060967) (lf 8265006119719660945432) (lf 61026184060967) (lf 61026184060967)) (node (lf 125908377247941) (lf 900825483825446976) (lf 125908377247941) (lf 125908377247941)) (node (lf 193520556802136) (lf 81373390077966) (lf 193520556802136) (lf 193520556802136))) (node (node (lf 47832446984211) (lf 3457393) (lf 47832446984211) (lf 47832446984211)) (node (lf 16308953267) (lf 112160655638556) (lf 16308953267) (lf 16308953267)) (node (lf 1053954476615417994) (lf 792718756098211854) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 1908841) (lf 108862657576996) (lf 1908841) (lf 1908841))) (node (node (lf 1269907) (lf 107214597963816) (lf 1269907) (lf 1269907)) (node (lf 9076653868811560468630) (lf 123155906297886) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 119311307415701) (lf 140748629696550) (lf 119311307415701) (lf 119311307415701)) (node (lf 7852433461) (lf 135256305746036) (lf 7852433461) (lf 7852433461))))) (node (node (node (node (lf 1335443) (lf 7986913337) (lf 7969885242734605287460) (lf 1335443)) (node (lf 86441664369572064459407374) (lf 11544059948) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 4362543129) (lf 900818886352863272) (lf 4362543129) (lf 4362543129)) (node (lf 103367511432038939215151126) (lf 1062977065811017832) (lf 103367511432038939215151126) (lf 103367511432038939215151126))) (node (node (lf 1006739467) (lf 3375389) (lf 8781623065464292442182) (lf 1006739467)) (node (lf 89464347826477860678565896) (lf 7084261376612771282968) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 1564831) (lf 8265006131814288850990) (lf 1564831) (lf 1564831)) (node (lf 104576584825608356753915930) (lf 8560262102494514708488) (lf 104576584825608356753915930) (lf 104576584825608356753915930))) (node (node (lf 7748434236364146507923) (lf 3375437) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 96218744414351) (lf 711654508266242076) (lf 96218744414351) (lf 96218744414351)) (node (lf 1035945575395639430) (lf 123158724870216) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1925283) (lf 9002803819577788989454) (lf 1925283) (lf 1925283))) (node (node (lf 118209782145159) (lf 900827138058944536) (lf 118209782145159) (lf 118209782145159)) (node (lf 103916265447573) (lf 7084324430306089467934) (lf 103916265447573) (lf 103916265447573)) (node (lf 130305886822541) (lf 792718756635082774) (lf 130305886822541) (lf 130305886822541)) (node (lf 1941613) (lf 127555160834096) (lf 1941613) (lf 1941613)))) (node (node (node (lf 11074084997) (lf 17249001663) (lf 8707691956389057855526) (lf 11074084997)) (node (lf 1351717) (lf 12215148598) (lf 1351717) (lf 1351717)) (node (lf 1007677) (lf 13690830888) (lf 1007677) (lf 1007677)) (node (lf 9076798002144061571270) (lf 82472499068936) (lf 9076798002144061571270) (lf 9076798002144061571270))) (node (node (lf 5167620109) (lf 3162407) (lf 5167620109) (lf 5167620109)) (node (lf 26941055082509) (lf 10200875032) (lf 26941055082509) (lf 26941055082509)) (node (lf 9445602264933595545776) (lf 864790089736650804) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 6241820749) (lf 107761535320076) (lf 6241820749) (lf 6241820749))) (node (node (lf 86321931657363) (lf 3408215) (lf 86321931657363) (lf 86321931657363)) (node (lf 3288719401) (lf 6641602571436743295004) (lf 3288719401) (lf 3288719401)) (node (lf 13490512069) (lf 10402988040) (lf 13490512069) (lf 13490512069)) (node (lf 15638241477) (lf 1153022669609173012) (lf 15638241477) (lf 15638241477))) (node (node (lf 48932092846101) (lf 85767142006812) (lf 48932092846101) (lf 48932092846101)) (node (lf 34638441930791) (lf 810734799580200990) (lf 34638441930791) (lf 34638441930791)) (node (lf 1728595) (lf 14496784472) (lf 1728595) (lf 1728595)) (node (lf 7449960495) (lf 118760409858116) (lf 7449960495) (lf 7449960495)))) (node (node (node (lf 2617434119) (lf 3260675) (lf 7969885249331675054128) (lf 2617434119)) (node (lf 30239724216359) (lf 13690830883) (lf 30239724216359) (lf 30239724216359)) (node (lf 1400987) (lf 810742496161595436) (lf 1400987) (lf 1400987)) (node (lf 6510288981) (lf 7969732104954111623176) (lf 6510288981) (lf 6510288981))) (node (node (lf 1171471) (lf 3424565) (lf 1171471) (lf 1171471)) (node (lf 103915728511117) (lf 7084360455804573614104) (lf 103915728511117) (lf 103915728511117)) (node (lf 46734412128261) (lf 864791189248278582) (lf 46734412128261) (lf 46734412128261)) (node (lf 15101321431) (lf 8560117989505461846028) (lf 15101321431) (lf 15101321431))) (node (node (lf 6641530511650192507012) (lf 3473761) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 11879694508) (lf 98966515908636) (lf 11879694508) (lf 11879694508)) (node (lf 15638143177) (lf 792718755963994124) (lf 15638143177) (lf 15638143177)) (node (lf 7986798631) (lf 17181098006) (lf 7986798631) (lf 7986798631))) (node (node (lf 828746454143238280) (lf 86866653634590) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 101717107859607) (lf 900806792127774750) (lf 101717107859607) (lf 101717107859607)) (node (lf 102762974726248130400632900) (lf 972867689868099620) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 111830139851395719213236274) (lf 135254426697816) (lf 111830139851395719213236274) (lf 111830139851395719213236274)))) (node (node (node (lf 2751537159) (lf 3408145) (lf 8560262128882793775160) (lf 2751537159)) (node (lf 26940786663433) (lf 15033720928) (lf 26940786663433) (lf 26940786663433)) (node (lf 1564735) (lf 954857684640317484) (lf 1564735) (lf 1564735)) (node (lf 119311307448473) (lf 8560081958509419560968) (lf 119311307448473) (lf 119311307448473))) (node (node (lf 1006739465) (lf 3522881) (lf 1006739465) (lf 1006739465)) (node (lf 61027123585063) (lf 112160387203096) (lf 61027123585063) (lf 61027123585063)) (node (lf 8412634141899923931268) (lf 7822338327135587500096) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 141302345474265) (lf 96766553096206) (lf 141302345474265) (lf 141302345474265))) (node (node (lf 84023517546404981246148614) (lf 3375481) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 29140480991253) (lf 7896161312436369653788) (lf 29140480991253) (lf 29140480991253)) (node (lf 12249124504285601153092) (lf 972862741193359374) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 860201) (lf 134151425392676) (lf 860201) (lf 860201))) (node (node (lf 10478164980977407000588) (lf 109964249595944) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 31339772813337) (lf 900814488306286632) (lf 31339772813337) (lf 31339772813337)) (node (lf 134704470204565) (lf 972874286937866288) (lf 134704470204565) (lf 134704470204565)) (node (lf 134706416615604) (lf 6789149506826970382372) (lf 134706416615604) (lf 134706416615604)))))) (node (node (node (node (node (lf 1138821) (lf 2023543) (lf 1153012775078117412) (lf 1138821)) (node (lf 121506572181645) (lf 548904) (lf 121506572181645) (lf 121506572181645)) (node (lf 31339772715033) (lf 11543085096) (lf 31339772715033) (lf 31339772715033)) (node (lf 9003002017000365523092) (lf 1044936279022436408) (lf 9003002017000365523092) (lf 9003002017000365523092))) (node (node (lf 4899282953) (lf 3522835) (lf 9003056044246666379320) (lf 4899282953)) (node (lf 31339370061861) (lf 6641530511643681980440) (lf 31339370061861) (lf 31339370061861)) (node (lf 4228309023) (lf 117659287601196) (lf 4228309023) (lf 4228309023)) (node (lf 977398781112287384) (lf 7969822176946659196936) (lf 977398781112287384) (lf 977398781112287384))) (node (node (lf 149536802717708) (lf 3293509) (lf 149536802717708) (lf 149536802717708)) (node (lf 91277957943850287122169870) (lf 8265096191712208519192) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 98530627489893313900199942) (lf 7896161332227578953792) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1892581) (lf 127552879132686) (lf 1892581) (lf 1892581))) (node (node (lf 100615985504407) (lf 3539321) (lf 100615985504407) (lf 100615985504407)) (node (lf 64324987297813) (lf 774706000279437342) (lf 64324987297813) (lf 64324987297813)) (node (lf 13758980293) (lf 698140415546802196) (lf 13758980293) (lf 13758980293)) (node (lf 128108541542600) (lf 108862791794726) (lf 128108541542600) (lf 128108541542600)))) (node (node (node (lf 1409359877) (lf 7852597305) (lf 9003056033251550101540) (lf 1409359877)) (node (lf 999903581552459926) (lf 11677491246) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 106115288703129) (lf 100060793061416) (lf 106115288703129) (lf 106115288703129)) (node (lf 119311441748119) (lf 76974940848136) (lf 119311441748119) (lf 119311441748119))) (node (node (lf 11476787339) (lf 3522845) (lf 9076843038133824847960) (lf 11476787339)) (node (lf 11745468587) (lf 7895918115857467949080) (lf 11745468587) (lf 11745468587)) (node (lf 1441187619047702576) (lf 954858784151945262) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1827027) (lf 78074720927756) (lf 1827027) (lf 1827027))) (node (node (lf 29139004497941) (lf 3359055) (lf 29139004497941) (lf 29139004497941)) (node (lf 8781505959783715651750) (lf 810733698323644444) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 57730333745223) (lf 123158993305676) (lf 57730333745223) (lf 57730333745223)) (node (lf 7315726437) (lf 108861583835156) (lf 7315726437) (lf 7315726437))) (node (node (lf 7896026205551489900678) (lf 10939990040) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 103915996881045) (lf 8264916051025648255006) (lf 103915996881045) (lf 103915996881045)) (node (lf 12322920488879339946054) (lf 1098963531296833558) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 7315497005) (lf 17181311024) (lf 7315497005) (lf 7315497005)))) (node (node (node (lf 11074183301) (lf 140753999085790) (lf 8560262118987189125158) (lf 11074183301)) (node (lf 88255274414891845003001860) (lf 12885426211) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 417835) (lf 1008922871206674472) (lf 417835) (lf 417835)) (node (lf 9076798001593970114710) (lf 107761266884616) (lf 9076798001593970114710) (lf 9076798001593970114710))) (node (node (lf 112711552835723) (lf 3457321) (lf 112711552835723) (lf 112711552835723)) (node (lf 90673421184014633310388236) (lf 774702704026288152) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 565315) (lf 109963242962996) (lf 565315) (lf 565315)) (node (lf 15101304989) (lf 134149814779916) (lf 15101304989) (lf 15101304989))) (node (node (lf 117110136283283) (lf 3277145) (lf 117110136283283) (lf 117110136283283)) (node (lf 3288703017) (lf 6715398554930970476572) (lf 3288703017) (lf 3288703017)) (node (lf 15638012103) (lf 882790748243132424) (lf 15638012103) (lf 15638012103)) (node (lf 16443547845) (lf 90170020102166) (lf 16443547845) (lf 16443547845))) (node (node (lf 10330573028832560971784) (lf 10940022812) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 65424633159703) (lf 7527091324072197799966) (lf 65424633159703) (lf 65424633159703)) (node (lf 14295916691) (lf 15973179502) (lf 14295916691) (lf 14295916691)) (node (lf 16040911023) (lf 118760544075846) (lf 16040911023) (lf 16040911023)))) (node (node (node (lf 11208302727) (lf 3482023) (lf 9076770958549554233392) (lf 11208302727)) (node (lf 100617059360903) (lf 117660831105102) (lf 100617059360903) (lf 100617059360903)) (node (lf 4362575901) (lf 7822239236948668891180) (lf 4362575901) (lf 4362575901)) (node (lf 6510288921) (lf 6494001586253917896712) (lf 6510288921) (lf 6510288921))) (node (node (lf 5301985295) (lf 3359035) (lf 5301985295) (lf 5301985295)) (node (lf 8707709976289488486564) (lf 7084369463003828371480) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 97926681115943859833552900) (lf 918834384776822838) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1826975) (lf 8707836057283482812428) (lf 1826975) (lf 1826975))) (node (node (lf 7822230220957885309060) (lf 3309923) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 3691421747) (lf 7527136358968959959068) (lf 3691421747) (lf 3691421747)) (node (lf 1663051) (lf 1071941932861472780) (lf 1663051) (lf 1663051)) (node (lf 15638257831) (lf 7305739397988488773654) (lf 15638257831) (lf 15638257831))) (node (node (lf 972878684850651272) (lf 10603749406) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 135802505322663) (lf 963857187447881758) (lf 135802505322663) (lf 135802505322663)) (node (lf 119311307530437) (lf 828753601303609382) (lf 119311307530437) (lf 119311307530437)) (node (lf 16577880243) (lf 135255500439656) (lf 16577880243) (lf 16577880243))))) (node (node (node (node (lf 1138823) (lf 16577880247) (lf 9002803831672416895012) (lf 1138823)) (node (lf 990895282651873420) (lf 810742501865848876) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 35737953542169) (lf 900815587817930792) (lf 35737953542169) (lf 35737953542169)) (node (lf 48934106488855) (lf 1062957274601717828) (lf 48934106488855) (lf 48934106488855))) (node (node (lf 83572078723204) (lf 3162391) (lf 7969885260326791331908) (lf 83572078723204)) (node (lf 57728185999397) (lf 8264843990133075312664) (lf 57728185999397) (lf 57728185999397)) (node (lf 12953575583) (lf 819750794927980590) (lf 12953575583) (lf 12953575583)) (node (lf 761939) (lf 9076626821371245559816) (lf 761939) (lf 761939))) (node (node (lf 82814444134824463330082835) (lf 3260743) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 131403519221931) (lf 123155503644696) (lf 131403519221931) (lf 131403519221931)) (node (lf 127008023060679) (lf 117660629778496) (lf 127008023060679) (lf 127008023060679)) (node (lf 1876131) (lf 135249460641806) (lf 1876131) (lf 1876131))) (node (node (lf 118209782161559) (lf 3383707) (lf 118209782161559) (lf 118209782161559)) (node (lf 101716973740197) (lf 864777994169024542) (lf 101716973740197) (lf 101716973740197)) (node (lf 14832738501) (lf 792718756500865044) (lf 14832738501) (lf 14832738501)) (node (lf 16040960235) (lf 134151559610406) (lf 16040960235) (lf 16040960235)))) (node (node (node (lf 2483134469) (lf 1693418338862825528) (lf 6789194543922755797030) (lf 2483134469)) (node (lf 319523) (lf 954862087988478004) (lf 319523) (lf 319523)) (node (lf 101717040857240) (lf 105558351282216) (lf 101717040857240) (lf 101717040857240)) (node (lf 119311441649815) (lf 6051171642093026263048) (lf 119311441649815) (lf 119311441649815))) (node (node (lf 1155085) (lf 3473695) (lf 1153055659521900632) (lf 1155085)) (node (lf 15772016811) (lf 783709901133512728) (lf 15772016811) (lf 15772016811)) (node (lf 141300197744825) (lf 117659421818926) (lf 141300197744825) (lf 141300197744825)) (node (lf 1728667) (lf 6789068428839538032652) (lf 1728667) (lf 1728667))) (node (node (lf 46732801187861) (lf 3539279) (lf 46732801187861) (lf 46732801187861)) (node (lf 8781505959233624260750) (lf 918820090991149084) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 48933166948361) (lf 15033172046) (lf 48933166948361) (lf 48933166948361)) (node (lf 7315693637) (lf 134150351650836) (lf 7315693637) (lf 7315693637))) (node (node (lf 31337759301653) (lf 89620666974236) (lf 31337759301653) (lf 31337759301653)) (node (lf 9002857885867424759972) (lf 7379481342685233922078) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 12322920488879339913230) (lf 11812167728) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 130307833233612) (lf 127555697705016) (lf 130307833233612) (lf 130307833233612)))) (node (node (node (lf 1105927) (lf 135255903944894) (lf 1153049059096592422) (lf 1105927)) (node (lf 125906229436549) (lf 109964249645128) (lf 125906229436549) (lf 125906229436549)) (node (lf 1548459) (lf 7084333445201925619756) (lf 1548459) (lf 1548459)) (node (lf 5973401685) (lf 129751499767816) (lf 5973401685) (lf 5973401685))) (node (node (lf 112711552966797) (lf 3359023) (lf 112711552966797) (lf 112711552966797)) (node (lf 97318390292621) (lf 7084333434206809341976) (lf 97318390292621) (lf 97318390292621)) (node (lf 1614019) (lf 12080234548) (lf 1614019) (lf 1614019)) (node (lf 1826911) (lf 6493992581253686394892) (lf 1826911) (lf 1826911))) (node (node (lf 99516071190661) (lf 3473755) (lf 99516071190661) (lf 99516071190661)) (node (lf 401453) (lf 7822203199355556839452) (lf 401453) (lf 401453)) (node (lf 128106595147913) (lf 1062934733338279944) (lf 128106595147913) (lf 128106595147913)) (node (lf 7449944167) (lf 108861718052886) (lf 7449944167) (lf 7449944167))) (node (node (lf 101715094462601) (lf 774708756708950046) (lf 101715094462601) (lf 101715094462601)) (node (lf 93696104730989123407757334) (lf 7379562407478526738462) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 8929188018558074372242) (lf 16509788278) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 7449944113) (lf 134153707094086) (lf 7449944113) (lf 7449944113)))) (node (node (node (lf 13355835527) (lf 3178761) (lf 1153049059767681072) (lf 13355835527)) (node (lf 1035927981061849222) (lf 963886881576763476) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 12953559221) (lf 8265006130714777223212) (lf 12953559221) (lf 12953559221)) (node (lf 119311441764553) (lf 8707610875103090622472) (lf 119311441764553) (lf 119311441764553))) (node (node (lf 96217938911367) (lf 3522875) (lf 96217938911367) (lf 96217938911367)) (node (lf 8707709976289488437388) (lf 7527136356769936703512) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 125908377215173) (lf 8265105215404137693238) (lf 125908377215173) (lf 125908377215173)) (node (lf 1585320401457348696) (lf 1153049057351761932) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 47830836387863) (lf 3285391) (lf 47830836387863) (lf 47830836387863)) (node (lf 12148170899) (lf 105563585773596) (lf 12148170899) (lf 12148170899)) (node (lf 15772262603) (lf 10403037198) (lf 15772262603) (lf 15772262603)) (node (lf 16577781959) (lf 91270471270436) (lf 16577781959) (lf 16577781959))) (node (node (lf 221203) (lf 95668450738216) (lf 221203) (lf 221203)) (node (lf 9076653869361651925142) (lf 116558836432926) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 134704470319253) (lf 1044926383417786406) (lf 134704470319253) (lf 134704470319253)) (node (lf 7852679253) (lf 134156391448686) (lf 7852679253) (lf 7852679253))))) (node (node (node (node (lf 1204363) (lf 1112522164304265398) (lf 8707691955289546227748) (lf 1204363)) (node (lf 10551960965571011592206) (lf 918841537910636588) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 3825639449) (lf 11677319208) (lf 3825639449) (lf 3825639449)) (node (lf 65426780905495) (lf 1062958374113345606) (lf 65426780905495) (lf 65426780905495))) (node (node (lf 109961364447366) (lf 3408153) (lf 9002983993249698086980) (lf 109961364447366)) (node (lf 57727649128457) (lf 6420178589958019465240) (lf 57727649128457) (lf 57727649128457)) (node (lf 1564855) (lf 7379562416274619760686) (lf 1564855) (lf 1564855)) (node (lf 778315) (lf 8560172030501967134728) (lf 778315) (lf 778315))) (node (node (lf 12013723795) (lf 3424585) (lf 12013723795) (lf 12013723795)) (node (lf 105015240155279) (lf 6715326497336932417564) (lf 105015240155279) (lf 105015240155279)) (node (lf 963880284776317062) (lf 13422411848) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 1892515) (lf 6494001589552452780046) (lf 1892515) (lf 1892515))) (node (node (lf 100615985488007) (lf 810737553325326360) (lf 100615985488007) (lf 100615985488007)) (node (lf 134702322573477) (lf 1008893184392364062) (lf 134702322573477) (lf 134702322573477)) (node (lf 14832738445) (lf 10403102742) (lf 14832738445) (lf 14832738445)) (node (lf 16040943787) (lf 107763951239216) (lf 16040943787) (lf 16040943787)))) (node (node (node (lf 4630814725) (lf 1007731) (lf 1153018272770555942) (lf 4630814725)) (node (lf 1368227) (lf 864791194952532022) (lf 1368227) (lf 1368227)) (node (lf 499763) (lf 963880277192015912) (lf 499763) (lf 499763)) (node (lf 135804116164759) (lf 6493920521460625080328) (lf 135804116164759) (lf 135804116164759))) (node (node (lf 1946263557) (lf 3195173) (lf 1153056760107286632) (lf 1946263557)) (node (lf 26941055131685) (lf 900803493189976088) (lf 26941055131685) (lf 26941055131685)) (node (lf 141300197728433) (lf 7822239241346715402292) (lf 141300197728433) (lf 141300197728433)) (node (lf 6510321749) (lf 91268860657676) (lf 6510321749) (lf 6510321749))) (node (node (lf 83418980840616371656237074) (lf 3473749) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 3288719405) (lf 1008892084880736284) (lf 3288719405) (lf 3288719405)) (node (lf 12101460469257547055112) (lf 123159664394326) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 6778560549) (lf 9002803822876323872788) (lf 6778560549) (lf 6778560549))) (node (node (lf 48932092846103) (lf 864776894657355804) (lf 48932092846103) (lf 48932092846103)) (node (lf 9002857885867424645268) (lf 7084360459103108497438) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1835212) (lf 13288824902) (lf 1835212) (lf 1835212)) (node (lf 130307430383788) (lf 135252279214136) (lf 130307430383788) (lf 130307430383788)))) (node (node (node (lf 4764803079) (lf 3187075) (lf 7305793455477668479024) (lf 4764803079)) (node (lf 1026919682161262724) (lf 13422362691) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1564827) (lf 7084360466799689891884) (lf 1564827) (lf 1564827)) (node (lf 5973401673) (lf 6125057697579801018376) (lf 5973401673) (lf 5973401673))) (node (node (lf 918828892453707914) (lf 3506479) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 103915728511141) (lf 8264925054926368129048) (lf 103915728511141) (lf 103915728511141)) (node (lf 1613893) (lf 117659824472116) (lf 1613893) (lf 1613893)) (node (lf 6376054863) (lf 8707655913298387664908) (lf 6376054863) (lf 6376054863))) (node (node (lf 117108525670533) (lf 3375457) (lf 117108525670533) (lf 117108525670533)) (node (lf 532529) (lf 7527082315773431414812) (lf 532529) (lf 532529)) (node (lf 128107668906181) (lf 10403020812) (lf 128107668906181) (lf 128107668906181)) (node (lf 7449927751) (lf 130851950936086) (lf 7449927751) (lf 7449927751))) (node (node (lf 119307280490633) (lf 864777994370547742) (lf 119307280490633) (lf 119307280490633)) (node (lf 135802102669491) (lf 7896071241543333707806) (lf 135802102669491) (lf 135802102669491)) (node (lf 48933972254741) (lf 828752501791981604) (lf 48933972254741) (lf 48933972254741)) (node (lf 202317388120112) (lf 129756868477016) (lf 202317388120112) (lf 202317388120112)))) (node (node (node (lf 7305658333200028598407) (lf 3326217) (lf 7969885253729721565240) (lf 7305658333200028598407)) (node (lf 22542605918217) (lf 14362632278) (lf 22542605918217) (lf 22542605918217)) (node (lf 12685058205) (lf 109962706092076) (lf 12685058205) (lf 12685058205)) (node (lf 119311441666201) (lf 7231916385199915925512) (lf 119311441666201) (lf 119311441666201))) (node (node (lf 95668115988618) (lf 3440961) (lf 95668115988618) (lf 95668115988618)) (node (lf 61026184060943) (lf 105563317338136) (lf 61026184060943) (lf 61026184060943)) (node (lf 117111747289221) (lf 7822320312737077985344) (lf 117111747289221) (lf 117111747289221)) (node (lf 15101321433) (lf 82472901722126) (lf 15101321433) (lf 15101321433))) (node (node (lf 47830836371463) (lf 3482023) (lf 47830836371463) (lf 47830836371463)) (node (lf 8929043885775664726162) (lf 954848888547295260) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1679437) (lf 828747553117241358) (lf 1679437) (lf 1679437)) (node (lf 860263) (lf 118758262374436) (lf 860263) (lf 860263))) (node (node (lf 1269899) (lf 105564055535656) (lf 1269899) (lf 1269899)) (node (lf 1515577) (lf 783720896249823272) (lf 1515577) (lf 1515577)) (node (lf 134704738771093) (lf 828759098861748272) (lf 134704738771093) (lf 134704738771093)) (node (lf 134706483601589) (lf 17181868148) (lf 134706483601589) (lf 134706483601589))))) (node (node (node (node (lf 1597587) (lf 7986815065) (lf 8560262117887677497380) (lf 1597587)) (node (lf 105014031999119) (lf 11543273516) (lf 105014031999119) (lf 105014031999119)) (node (lf 3825541145) (lf 954862082686615592) (lf 3825541145) (lf 3825541145)) (node (lf 103367511405016791359471638) (lf 1071986464089030764) (lf 103367511405016791359471638) (lf 103367511405016791359471638))) (node (node (lf 80396297311661228071944203) (lf 3391773) (lf 9002983994349209714758) (lf 80396297311661228071944203)) (node (lf 1400875) (lf 7379409281792660979736) (lf 1400875) (lf 1400875)) (node (lf 1581121) (lf 105564793733166) (lf 1581121) (lf 1581121)) (node (lf 1827037) (lf 9002983960264349253640) (lf 1827037) (lf 1827037))) (node (node (lf 1220629) (lf 3391821) (lf 1220629) (lf 1220629)) (node (lf 131403384971431) (lf 7822131141761518780444) (lf 131403384971431) (lf 131403384971431)) (node (lf 1646665) (lf 954875276826361932) (lf 1646665) (lf 1646665)) (node (lf 1990851) (lf 1153040261392826382) (lf 1990851) (lf 1990851))) (node (node (lf 6715326495144419672198) (lf 918823944382414872) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 134702859493557) (lf 7379472335485979164702) (lf 134702859493557) (lf 134702859493557)) (node (lf 8707854107422429315212) (lf 882790749182656534) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7315742765) (lf 129754184122416) (lf 7315742765) (lf 7315742765)))) (node (node (node (lf 13221568645) (lf 17248936159) (lf 9002839861568947552294) (lf 13221568645)) (node (lf 29140078370853) (lf 12214362166) (lf 29140078370853) (lf 29140078370853)) (node (lf 516147) (lf 116553870327848) (lf 516147) (lf 516147)) (node (lf 8191327264458147414166) (lf 90169080578056) (lf 8191327264458147414166) (lf 8191327264458147414166))) (node (node (lf 5167751181) (lf 3211559) (lf 5167751181) (lf 5167751181)) (node (lf 59926672416805) (lf 6641602569237720039448) (lf 59926672416805) (lf 59926672416805)) (node (lf 1153027620231151800) (lf 7822284277342989189172) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 6241820701) (lf 108861046964236) (lf 6241820701) (lf 6241820701))) (node (node (lf 99516071190675) (lf 3424599) (lf 99516071190675) (lf 99516071190675)) (node (lf 4362477615) (lf 7084324429206577840156) (lf 4362477615) (lf 4362477615)) (node (lf 119310502125765) (lf 738675560167014408) (lf 119310502125765) (lf 119310502125765)) (node (lf 15638241445) (lf 7969885233938512265236) (lf 15638241445) (lf 15638241445))) (node (node (lf 48932092846089) (lf 954852741669879836) (lf 48932092846089) (lf 48932092846089)) (node (lf 31339772698647) (lf 7822230222052832739358) (lf 31339772698647) (lf 31339772698647)) (node (lf 5839167571) (lf 14496522328) (lf 5839167571) (lf 5839167571)) (node (lf 7449927759) (lf 127556503011396) (lf 7449927759) (lf 7449927759)))) (node (node (node (lf 4764917767) (lf 3285391) (lf 8560181059691454447664) (lf 4764917767)) (node (lf 88858040197222780681601030) (lf 13691543628) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 855787295240175770) (lf 7822230229749414133804) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 53332287332377) (lf 8560027915313891016712) (lf 53332287332377) (lf 53332287332377))) (node (node (lf 2080497675) (lf 3359031) (lf 2080497675) (lf 2080497675)) (node (lf 130304007577741) (lf 7379508360984463310872) (lf 130304007577741) (lf 130304007577741)) (node (lf 97926681115943860034904130) (lf 7822284278442500816950) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1843423) (lf 8707691942095406694412) (lf 1843423) (lf 1843423))) (node (node (lf 7822122132367603810436) (lf 3490145) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 105564995961004) (lf 7084369465202851627036) (lf 105564995961004) (lf 105564995961004)) (node (lf 14564270217) (lf 828747552983023628) (lf 14564270217) (lf 14564270217)) (node (lf 6912794663) (lf 7969732112650693017622) (lf 6912794663) (lf 6912794663))) (node (node (lf 972861642219094152) (lf 107212987547678) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 135802102669479) (lf 109961766567966) (lf 135802102669479) (lf 135802102669479)) (node (lf 102762089264516544363790356) (lf 1044925283906158628) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16577896691) (lf 17181638744) (lf 16577896691) (lf 16577896691)))) (node (node (node (lf 4899020807) (lf 3440913) (lf 9002983986652628320312) (lf 4899020807)) (node (lf 57727649128487) (lf 15033172035) (lf 57727649128487) (lf 57727649128487)) (node (lf 4362592311) (lf 1008900880974069804) (lf 4362592311) (lf 4362592311)) (node (lf 123709622395033) (lf 9002803816279254106120) (lf 123709622395033) (lf 123709622395033))) (node (node (lf 3288457229) (lf 3547567) (lf 3288457229) (lf 3288457229)) (node (lf 61026049777679) (lf 954846689524039704) (lf 61026049777679) (lf 61026049777679)) (node (lf 8412670170696942895236) (lf 112163071557696) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 17248821469) (lf 101164599672846) (lf 17248821469) (lf 17248821469))) (node (node (lf 87421443301523) (lf 3408249) (lf 87421443301523) (lf 87421443301523)) (node (lf 33538930286629) (lf 8265096193911231774748) (lf 33538930286629) (lf 33538930286629)) (node (lf 12249052438445024641036) (lf 1044920335231418382) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 7047028777) (lf 135250937036836) (lf 7047028777) (lf 7047028777))) (node (node (lf 10478164998020038606868) (lf 13086867496) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 3825655861) (lf 918828887084204072) (lf 3825655861) (lf 3825655861)) (node (lf 9003002018649834406084) (lf 1044931880975925296) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 134706416484532) (lf 7969741127546529169444) (lf 134706416484532) (lf 134706416484532)))))))
set_option maxRecDepth 524288 in
private def p37876 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1aca8c5c5412301222e4c5888a9b07360c35951898e96012c27e490792aa241a8c3c98b116d46163ef88168a2f18bc2a28516a307151c8c0c76522e945fe31785450a3545f6089845e9177011c1d5816290c7218c45d40ad83ee02b28bdc3110616117a4a3c96f128d45e605480f2a2ef134428b517589a214628b9c76b22d71dcc193515d89a245aa435c8b30de221ac4b148a9a2ba22a28b8c5a922df219c457516d84e21db43b8884ea2d71dcc28c51698ee209ba8b3c23704e1459608b819ea2c704440cf50cd8d8e43328b0c4790419457e36986bb0b521bc4493c92722bb263c4ab515b82ae051401051598282054401051578e321ff2106c6cb041945563648600a2a7045c22f51518ede453e268851ca29b13443b9851ca27b07c489e488d846e1dcc138485f90be223409c514b8e561cbc3eb513b83e244ea8a4c98f124d451e4b7888ca28b1f7c3fd51439316240a8a0c77304dd24ee4c7893a925b227c4ac486790ce24b2464c98d119144fe432893ea27b1b3489dc473041d44e64838955117144de2388a12928b240c4c58944a19f1b3486748dd91ba260c450513583e607dc07951338efa08fc80651318f1e1ec2897c2a7064d44b63b18780a25744ac41288271f5944ae7d788291fa91e2e7d78fd510463f9a3c4c7890e0e1e2a894cfb51fb620ac7f2512786aa448e0418e4292eb219c4ba511f88e212ea889c42721a5441622c832ea1e7032c1074bb9847208ec22f4ac58d2222142d6886b125d284e15382ea90db15c43594841908216c438086f90d8a21445628bb919f2284c879911319ca106c233847f094a23e4433897510da201c42787b906ae43ee3be87d4953f206c40c8fd490db11fc20d8467094a23e4433888111e621b446f82a7223e448c0b4910521f2089c1b283c904b62a7c19788390f8e3edc3c4838f1fce2be613c8f7e953f05a406e9125224e10c47d68e45036a2be487d8a9ea24f077c1c881e4a24b018c049800701e5441620d911f054e07cc6d88dcd086220e41a88dad224a0c4c8828d6ea24b07dc0f98dab065e037407980630212077c13b83a11b51448e15383cb079e0d9412d90f92246365a88fc42b0efa3ebc88f8fb6a24707cc0fb8dcd10720cbc890c06b01e5447e3b18788a23b23d4252511588fe43a2889c5b11875442e47a889f931a227a879c46706ae339463b910b08fe101405d81f30452128c06e888391f6041c434c8691105284e67c8bb914262dc263ac80718b31ee44274a1398b2433c63a841d035607c48878a13085a442c113822901ba03b40778357095223e44338881222643cc0835113883a3eb433181112226055c68c4a13a19e31d40f8910f08ee083c25580af018a032c0a18a1298eb119463b4a13a22a284c0108c75223303bc1145115883a0d3425488f910ce2204083910b01ba08a262ccc5915f607c488791190416162c06586b32216445488dc119044d44660f8813d0292445288bc8f511b7263446d5115a216089c114818501da444e52a8020a21f134c26a86b2a21b0d9c1c551038c9e16fc2f050f58b7e1872873c0cd04960bb25dccbb919f131d65cf8c75220643ea62ccc5921f92ee687390f5221a10445dc90fd2217442c888848317bd2ee662c910f177144461ab84a698b3119462c510da1ea4432887c4770956052c57d510d86ae12a4885cbdf221323cc43688a90906441e0f68d170db6039410d50e7a1ea10748738d1718ee2f7c882846521f5441668b80e517bd440e5cf80e518e944063318fd6a1cf433c87350ff86da43e287ec46716e1439e1ab84a911e621b44548d1716e22f7c0f580e50906439a662c0e521b52ee65dc8cc501ca43ee36d90daa1f30a9c23a845ea1eb0d5c0f98227033633d41148afb1a36107432d8f9b1f5a0c6c87a50f7823e070a87ac3e1109d43ce057820aa1ab1a3486a4adf883a104456f50f188ee052c25550ef841e082c23b8162a1db0c1c22383caa1d709747c150e986ce0f2a873c6db04352b165628d16979f054c0f34ac5979e2b146514cf583e6061c1134ac586862b141b08fa0958b20e45628cf899431d845d7c73b0f012b161a18481175e129c254846108c61194233841d158a2dc25d7c34301ce23e4433888112ea041c37a87d3015e1e745d7881f103236f47ed8f0501ee089c03580f5000e006c05486b30b3e17ac5eec74709fd2ebe1b08fa492cb22d445ec989117921062d88965093a126c42080f719422ebc5ee80e70f863c2a650c357093e33d465080e306c23bf267ac0e51e162f3e3e18ca292cb214424e849b108233d45e78c9701ca1f0c78580f781ee003c07c48fd90d623f246cc86b11b1215e42b89650e0943960c581e498b3433c63b48d592ee2352562d0cf09562b140a58c58919f263c46750e382220082870c1f30451437e2e18602a1bb018c07950db83da0d5c24184a70436436647990d7931e22a2458c9611161435634885aca1a711bc25d50d188ea0b9a867c1f1019e433623c820e914b120423381eb0666129c05d88fb040221a445250cb83d602ec10090c9820e431e44f898d10f9431636986f0841b07c40a6820ca1871c6438881f3044e06240c38816895707c410644a9895610d425450c183d61aec23381fea17f07b436a848304311bd61a087c30fa91bce37a868d0de542f6201847f0951) (ReplayFast.packedGroup 6 0x4aee1ce839108bd0f6e1eb83db24e5494e25983628a971d94268854b24a54ae618991a6a56f1c5438b8020a56b0f5422f52b385e203d292ec4c9078e4974944862b8c562442958c59d09f9166e2cd858d0d6518ce31986b2a55f1b8c42652ad861a0b4405382b2a557072c21752a9831e07921f3c3e307ce117a953c73925254a963b28541247d4a8e05080f4a5431c2c3c1529f8e721e0a94ec78f0f654a6e24d845ea5330f7c1375297898e00ac27252958f1e1f228ccc1cb2331155e2678556a5271d8c3c15267a4ce1eba948c739251547be157845e920747bc481528f805619122abc0490aad4a3639d928b8ece1e0a944c22f0ebe098a943c76723414a1611b826ea5071274373884a8aaf155c27f528185e6098293fc2f101f549f6488862b04c149ee264875b0c1a142a93cc1db012d49de24e92758dce46ba939c2dd059e117a938d143121949be1d28162a4db205c3b491ac8c57255446046278c56189c359526b85ea0982934c7b124cf1c643fd4645898e1ccc2ea84e48c87190c3538644a2bb01d48ae52658ce2498e2e18640a4c31f7c3a38722a4bf175c2724bdd899e2f7292ec75b0c2e142a92dc08910eb255443a51cd83a247321f9c76f00d2146a1f8c3f108a60fca92cc039242d470e11691c2a4af1fec1b887fea4ab124488952538c5e146a928c009000a067a927c00503414936117828104c247cc044451589a21452925c96f112549262b18096876f01bc28c43b3876e11341d9514180ea4502923c1890dca1902922c14d0d96180a921c62d0a2949062a9923f8e7a1e0291eccc32477118c2328c62a4731a7c91bc497109548d601c808f001e03520d3c1a71e4a06ec7d641a7837206fc79441a3834e00440d15233a46648d47bc828d1f5d48d614882991ee548ce7268e45051e38fa918c23500860942917c4830daa46ca916c41f08362b72402c11102b91ffe402870b0ffd1ede00b80c521dd1ed63db87090f6948ae2af8702919725dc46552298fea342a466c8ff1199489e1508306a44b1d2c12c52238bda1aca910c0a101a1487e3ef87fca43b1f7c3a387fc8453114422586e104513bb61ed8ee587ae117a770c49307d53b7608881a09db73b9476d8ee11db92a3632e8a8c9dd31d0c8984ee59dda3ba44138ee49ddb20ac4148eec9dc320947704245845a00bc1618244a43704440b15219814203c290bc0a101a948565dc845f0fce0dda88dc1f322361aca2c2c48d0b09484e07a82a901420bb2908c4cf0d861b14280520f88e2454e24884c0844f454c11348ef889223fc47748e39306238a107c1f1041d483605080d2a41707dc0f880d2a41317143f55207814203ca902c39102b9480e11c82a90041480624684baa3ff004c39150ad8ebe14262648508a11b4234413882521014236846882b215947f60ea8432a3f71324030850aa3f30db422f51f7903a206c83e51f5846e1db439151f3917a21ba8f8c76d00ce09b245bc8b723df262c43845e78bce1aca8f6c83f0d65242e485898910dd47ae008801701e547a61538324926b260c49a4559899e156401f84fea3cf1c8c3f286b2a3cb1ba442951e38aae1e028f0c7610f05477e3be8faea3bb08b489c8248a3b71b4c37551d992b21bba8ebc4810949260623384a490cb21944c051d5898e138a8e9c989121547468e891d31f1609cc7bc51d3851609fc7b751d19ee23e7413c8f82a39f08b412251cd80ca02428e5c7610f0147266e68dbd103e37028e3c7c9054e117a8e2c7e10d65470e1c0872d0066091a8e0c2a7014e03c28dfc11102bd46f60c486e50455036e373849d1099035e06b800701b533d624a8cf4a36746cc37751bb8dc6205442551b983da121c0b68218a36f07b424480eb043546d637891b3894e46c64af896111f546be0f98226a35b1b7c8d64585854e0d6419545818b021a442c251ad90a246ae248884ca3531b640f6816f042e131630e8167a27e22b20b0c1610012059a261c235007a1d241d182568133131422584c2812f02640028096a32f019404b5193809213ea42dc87110b3000c42d8858a2ff1e542ba511f814a162c06a451d80e614727c3c359223d3c0e4ad88999306226228ec4d10c761dbc28e45178936213a138c73d09f103e639f878480fb014c02a805700a2013c081807d1e063d3c7cc8f87062608dc8d38fc901f21dc47e888211f560f7413440f9a34e3f2411b91a104e23eac1f488211fa101fe396824480fb040c029805500a2013c268807d1b2e3bdc7a48f4b06261dcc07c851d111a1b9424a822680fb040c03e807b00fe0154028804f2326145c3b9917f2342465c8d591a723523c1a8cbc773234245fc189919723533c144158efea34308dc8d4517f89a245fa8c9c4d11f061dcc8c95197846e1dcc1898f070a8e465c8d051ab911a1dcc26880f9033614728d4c3dd04dd465e8cb826e8bf3125c42445eb8bd617e435951a7846e1d9c136431d814e0c7407851a58e761e0a8d1c37508bd468626885470eca146a8cfc36d07d946760248162a3370ad41af5199822206928cbc18f156d145e0278517232e3e2228bc4d10a2d465e02791831f1613448cc851d0ede465a8ccc04f23063e2c31d9197903e3e428cac53d22e9464e8c191750a3a3e742a2863b1f36207c7d25191899e08d40258020a31f16442db518d8b86)) (q (ReplayFast.packedGroup 6 0x23a9b4c14b08ee1b342555367863603d29b2c31b25454c1e01b84e5048e174498353378eaa0a14130437d90e221bc8c388bd048e473c130826308d20df4150848510ba23841e552b380aa0a1497844af90a612bc4275167917a44a49448017266d44a63af8061117a4acc1304f6186461db48b34f5f864644a22f8cf5f0c1e3d822e6c5cd0fce04722f4c5f10bd1488e02f9222a6c7109425d53618dde21e44ac535f86da0eb29aec77104d94d6e1578722a6b317f428053578e221eba9aac79701460aca9a9c48f09814d463b09294a69f1ce48f0534d8d9a4ca29a5c49708bd4d2687f8430a68f12e41b15345913e43029a1c3d503494d061d285fea67f1dac8a7533d8d86180299dc49d26731b9c87053378772069299ac14702394cce39984e4a66305c4285532f85e60982996c03f0e7a13f2995c36d075d4ca623984aaa043123c1114f618c2e40827afcf5f0c1a3d8292ec3bf24b94c9e39e91caa64b019c04953238d9a082a990d2710a154c7e3738224a63b019c895531b8dc2089298bcf751eee183c7a3530f8bfa2f7296cc06922ed44560349114a59715c405652818ea6142293ec05905e61d5413052618ed6146a92ed0ad0c5718ac944524d8e721e02902c6e121c147de4288098a2db1b1c105512b862a44a63b6826ca2331dcc28d51158eca146a447c1b1111d43ce02a924ca1df07c487750cb88da432a271c4c709c5263e3ab927c931b01849654989846e45b24c1d12b225125ee267931692ef00e4047496980aa4a024b3c4cf24c12586030925c92bf018496c4955822648124a9c81923ed01fe116807e83ff07ac0ff421583da085210dc1ed0435253e36690f2848708b41214249845a0922123c22d048d08060f58200840707ac10141fb83d607ea0fec1eb03f9137e26384de89c3131c27044e7898e139a4a6c3f9222908760f6821c843307b410c421783da085a132c22f04c9097e117825e8a1713242854261845e09824a5c4992231141e26485068a1b132428648ff8a5a4c3a087c8ff021d239647f88e4916723fc45948a791fe229a442c8ff110923c64b0895e9137258444d486191e2218243bc8f110ed24464aa8910912b255444a409f92ee027a491c977124524664bb8918918f25dc463488192ee220248bc983122d21e64c6887890bb263442e491f931a247a443c98f110d237e4c788de90ab262442a47dd92f61f72382c9690e0925264b387048d3b254c34e48eb929a1a72474c94f0d39221e4a4869c90f3252c34e444991d6112242ec8e90891043e443810e813f21e404f400390ba000a42ac855000521864308002a4d31d0493452c983e24b2298cc76b0a294b7602d92dca493076c924528980c24a221f9c4d107e50ede26883b6a44b08d491251f1846e47c2122c731048942b603090aca37b07cc8de517f89a645fa8dbc6db236d470e14791c2a327133c8c94f87891a3e1a138c4cf04e1468603891a0863b01b418e50cd83e2433208ec1f502390ace11c82b284db08dc136426b846e09aa2bac4d30ae908260f88208841707c4105421183e2084212cc23504b1095e11a825684a708d41294255846a0952134c23704d113ee26784fa8a03133c280451b89a2146a1bbc23b06ed173e26a85ce84a308d4128422583e60892115c1f30455088e0f9822289fb133c27e44f9899e13e28b4c07122d14b9e3b792e6a50f01c4943479384721e4a95cc06d257146ee24b91ba911b01d44465189899e462298bc59309f94c5622c845507d94c4e010871504d94c462e1863ca4df05fc0105197839e465a177c11124dd0ba6174844f05dd25462a1917491db1a7422488ed12a1497e296925ea61f00d492f530d80d24c2e3b591748a9b1534268862d07e54ac63a192b0a6130d8487c8362a1ff124c87f48ed92c223b2983c37902c54c160339298918723c446153038d4218f2980c3d308bd138e01880bf09c54bfe04792fd800e03d28b4c23707d245a297dc85912194be611b83df0ee209aa137c23704de09b41e9917a8f6f1b343db5299846e4a62921c76f24854bbe2ee92ad92b224ce4c68932a4bf131c395925ea4471324977514d80ea45322fdc5fb2445139626384e484c708bc13147938f264ab297bc3dd086149f611792dd05fe49f297ac76925294bce3a09144a28308dc8a052f1804e06ec04452ef8c1e142a935c22f24d524fe34e893f130625328a0c3dd22814bb6037914ea5331dc494c52eb8f221aca974c903011105f608681b102f94b560ea92d48c6718e4319454b80e6152a2f4c5e90d654b9e26880730c76146a972c6c90c05262e3b2851989a201a428c496b931625aa4b7c01701f5155e39e855691cf147c3c445578bea155a449c98f11ce1122439c89312de21ca8f1c73d23c54b8e23a83b4a50308bc13e9280a5431d8c95052e18ac61e22965c60f25954b7e3e48719102d4b763ab85a50a114b6e38c87c8a5971324140875f25964b661df9288a5af075c96ac03b01214b4e26887650a9e1462968c23722814b3e0e480948c1300ec04746058c0a1a8430452cd8e76478227fc4cf09fd4b2e315850aa5931b2c10552c78e121f22962c45906494a869508816a5870bc41ae52c18ec6469295fc44f064948fe3b3855b247d223e01a85d7021a13940be89011312223a958c4cf008a4ac295ec30d08bd) (q (ReplayFast.packedGroup 6 0x5bc10b55298746094aa93c0c1040154963a187410bfd548e47188f6aa431e54359551f847208dc192551d8d9602a4359551b8d76513aa8cc19303320082a8bc6430c8e170c34548098b8619bc30047ef90121fbc4185515868e020c0855513892a1b940cd91ae90031c4c3838800aa231aeca76550f892a061c111550d8dca0624112550b8b5225064338940aa131b940c491aeaa0f12540cb8222aa0b1aeca769503925a1bbaa80c6d329ff1aeca7694fd925a1bc2a7dc0e5043653e645486f2a9ef1bcc08394f5910a258aa79c6ad0d521902a78c21b059722a437742c7859610e416354ef8ce25372a76c46d01760802a75c6250d6553a62df86510bc1539e28b93ed0d65539647a84a2865b1b8c4254329865a115419454e3829a4b22a5cc477297152561a49494a9c316fc44354df908216d2a60c815298153760a68600a9b706340f254678822519aa6cc49b1099535e232834d0945535636390f0a9a70d9c0729482a9a31fd468c54cf89222144a6354cd86ce520aa65c77104d504762e5811ca99308fc20a877d226612e480a4ef3817e3bcaa42c6c708e612ac24888510dbe521425f54c788de109c25f54c580da09a2a61d2e722320fb2a60c18f07dd50ee33d943aa97f1b7c38154bd8efa30eaa5dc6e3235552e60a58208a96f1d1412a54b581d6236618388d90b5944ce1a49132a9670454a58c7e50b9d52be3f39416a95b1ee48d648b191620c1aa55c07104d152a63a28252916322c446b54398d8650e2a53c32710720fb2a52c8cf060d528e35b865d0dd5528632e85e0a93f128c21f838aa93b15a42c1549b8dbe213aa4cc80b0795525e1338ee0a6c7122c9b149858dd623c44c254958efa1f5aa49c065012552461b683b0a91f219c2d6548d8e8613faa45c8df10162532a44c77d1065521e36390cd09560104061813d004152160ec8702a907121c36c8179101608741e5948191c622b2a3fc74709f951f63b6826aa8771b7ca1d547b8d8e12aaa3cc49b06493c7607b8f1ca8ef171c08e547584ee40ca49cc8a7127151ce47e8986a8e30b94a37c74504ad51b63be83550fad51ae0a583b0a88711c41ac9442a8d3170c31f54678fea20c2a32c25d0791518e36e86750e0551862b485aca8bf1df4417545d80da0082a16c70b2859516e2389448a8b30e943ff5457a2de16b2a2ac6e119e9514e32986f2a8a31dbc28a544f824e07faa26c7990ae9512e1da845905cd5126248885109814b6e936876925b5511e0ac84aaa88b124425f5443891a1302310c5050c4151063639328a87f05c41e5543d86ce224aa1cc6dd287150d6a1a857ea8771b0c38154398cda1c0aa1bc76704d5236646c892ea86b248c45154338ede1462a18c74904a550be4328834a82b011ca0a542d8e321eba869c48b0842434aa15c04704a150a676f8ee710523bc2a13c73f04a55096363913aa847094c1288707000a09b2a10c6c7041d507e0399176a83b122c21284bea22b086c485c1070893220445743c580aa14a43af80891216142a1e1c73727410aee0e48edc856f00f412a4287850e4e820bac54f2229027e11684c910e221bc8c388bd23a6473c94485090a160aec15b83c5078605d422488590ada027a871c06b21c5506e3af8260a833125c93a541782260dda7b0c06d1ec122ee2fb88ba92df01ac4b781a8a82b04540ae541380fa0222a08c30711aa1122a07c6df10955036037930aa8171d8407c5409805606fc322d2e90c89501e01392f11206497a999c5db266523a635e85ad10ce23a27afc06d1ebd50161bc8246a8071c4c96d5401804e14bc9c353ff808609529fec74b009609528c0c54723014f6e3a593da916f22dc12353cb808e4f2a983c737260d4fee37290e0a7f31f8c1bb53f78e7e47829fac04509f54fce38085b6a7e31cb49d053ef8e96012c28053ed814a45fa9f5c2cd27d31e5c15953e7805602229f2c1150b9d4f8e259845ea7c30c4c1ae53df808e0eac9cc53dd8746095a9edc04b09fd18a62c3858f0c4718a431186b2a7b3161c35953d786264a8a4bdc53d12f54f4639593d0a7ab1cdc8ea91cf0aee0ad490b53d38e7a154c4bd530f80924c3a4bdc04512f54f4627291d50d7a16fc9e7c583124623a29e6c735274149ae3ac926aa7971cfc9e4c3a104ad4f161c193c4a30301cc8c053c78e6e47529dac76527694f1639a8246a7871cfc3c153c18aa61e129dfc56f0f354ef61b683eea777175c9c053b98eb209829dbc55d0f114ed62a383b6a76701c49bf426fa76209bc383825704aa0e3c166917b08be0f6413453b185ae0e6c12847738ee609b29d7c2cd08bd4eb616b82cd071e117c18b84ad06c14eae036937ea753109c1b153a7877e2aca9d2c03d01254e8e03180a122514e8601782bd239d4e7e01a8381048d4e7602e83bf04c54e6e38085b8a7331d2412b539786da124c1f753958d3e19029c9c70704a94e460c1811ca71f01940e78094a71b1cfc12a538b806e1cdc9c38381271324244318246a70f175c272538580ca023a9c1c28b0a5a4e0639b91cf227213929bfc7670e7e4df6942826d04ae43fc12a537b8e96095a9bcc03f0aaa024a016c10d013a00b497d537780ca073c04752fb89924bec9115375807a09429b9c067011d4dc6034854f01254b4e03492d2a6df15dc2da536d807e156c049536b80c6) (ReplayFast.packedGroup 6 0xb6ca5b4d8d8d5e1a9430086ab02d218fc6f68deb1bd23634a98c60f0bae06c45824a0d839e28349bb490392064bc29eec74927b954be4b291ceaa3f117422881f103ee034c06b804305cd4fc602080d0a68300e4049525f83ea07dc11b80750041387618d80f69c0b19fc33a85149beb381413e8df49b8f4364252477380ea1dca6b0c4570d5621326adcdad1b8209fc6d54d599ab2379414b8dee9ab309f41428dfe9aa70a4c6f34d3b8ed64a524fcc8e91a992636294898c93df06d430783c4936726bc6d68d5701fe040c6b780631a7926be4d99341136226ba1e1c0370e6e4fc41e149b18e8600fc2aa8d60935f54bc6d6845d08a226c411a823705ca383c4f589af057a44d411b8d5b08ae547c6a982f313dd26be0f889af046a02ec6ac49b193f2114422e9341136200f4172803b004654c4a978dad1c3a355c6d98d89057a4adc45c890724be36f42af8bfd1a764c2c6e34e1d807a36a24fcd341136200f4a988dad051636a24d8d531268236b40fa81f7004226c414a828b04fe023c3868c731b5236ac6d8825708464a124d8c70d1362095c9a08dad08ae023c1ab89f8936307c44d8845d08a20b9470e80bb1aad54c66e0952fa68254b62b08788a7e344e48ea4a1b807a286a700c45d08ae38024fcd11313f14f0635584572532213a8abc763109d38061938e009c27455c3d84e0b9c2614a42928e0a9c2738242978e12a2d71e3c3a287b09a9300343914d478a3e4c2c47485330a6214ac9e048e99a92148c6a340fb88ba115c0fb81f301f645ac1db45798b7e15e44744dc78f9e371a9e0ce0b13a238229a0cdad268234f22f9c5510b2217cc27c5341a26a04040818d52a6271f3c6d652b785164fc293fc049100947d61a182609c3f015c2854e118f1e47d26f8c2791ba937860fa81f10d4a1abc0af934102b9364e3a18d609b231c443d94d7b8e561cb46fc804b1ba935a63a185511ac3164427e4ca180ae0a346504d55850232860df808898e707d40fb92b6942b35ec12249b39b5a26cc6e249d18a8a4c2a4d9c9b308a2117417586b10d4a1abc4e88df1142a32846aa803f0076167c3008c731ac21584a984d61858215ec63c8d6901fe44d46b54c738d5e1a9401f803b0c021ac42cf8a15058235842bd8c791ad2364c639930b1b2135a62eb8dbc9ac300fc3e887891c1931ce35886a509ae14842cf8c729aab37c469e4ca188a2117417589b313a237c469e8a15007e36cc35286b1007e167c01d82c10af632842bd86a50d62167c2af930b18e6364429193b71b2932862af930b18e6328469dcdb70a463702650c03f007a00ec65081f116821144352845b0d5e0ed43038c5b025e31e250acd3b007e00f401d8de10fa2358c50a87610ac22eba50acd551ab2358422886a508b61abc6b483b50c0e28526f8c1031aad36063e88dc09af722e443a94129a9f35ec6a78dea9acf1d849204d6583ee07cc6a7c32301f528562ed838718bd28361ee925094171b54a7849d18f9a371a4d9c45108ba0bac50d8a0d08a2117417581f508ae07dc6c08d4f1bc228544e88327046e00844d98a0b0f9a359a505c57b1c2126ce6f081f1136602f46b249d19bc207d40fb8a0b13a2387c17a8df1232308dc98949d1941607dc0f980fb03ea07dc6f982370042133c4e84e11899e1f347084de19bc254b46b24d4f9b022834228845d05d61ac40fa84570d4a07dc2cf84cf004208dc1938e011be6282c6f08d4f1ac9378615e82c11bc137ce8c882f705e637ca8c8c6b10d561a943578d7305ea360a700c1f703e603ea6c0ca0d08a2117417586b103ea115c35281f703e638046ae8e031baa4644161859f099e008411b83271bca282c17f80fb1ae92836228845d05d61ac40fa86a503ee28347008d5d1b02375416191910b3e133c01082371bca1c5c38789eb04f24f046ff51919baa0b0c0fa81f7142a15ec6fc84cf004208dc3878de509fa15546a1827713d53606228845d05d6286a6a7cd5b1aa6356417982bf1415286e0fa81f7232128366a7845108ba0bac0fa81f7141a0afc16091911ab128366a7845108ba0bac50686b10d4a36042cf91351435464612a82350e1a008250bc483094928560fa81f7142a285c0104a1b88ba07d422b81f703e60c9450589d1004228644e79191142927460f98a1b142e27448c8c0eb1af215ec6a94e1d83ea07dc4f589ed00413606228845d05d628340fa81f7099e46440108d8113d6383c2ad8e179c2e09cc1448d409c2f374c13e8d3e9c1f383c145827f1ba5383e6ef82731bdd3606228845d05d607dc0fa84cf004228347078d810e2e1c3c14582730f0a37ba707c1f703ea46446d44d8183ee07d426789eb0041353e228845d05d628340fa81f71aca37c46a78021046a378415e827313d5353e228845d05d628346f88d6503ee07cc26784d11c1e385c018875f00c236046f082bd0e6e09cc8e78d4f1169360638682549a9f22f4997826124fe3602506c1f503ee08dc010870d141a35946a782551bc1353e386876d057a54bc70e953305121e142b08d4eaa670af44f6552f851627b2506c6a50d62133c2cf952f057e285ca998a0d0e1a4782a99c70d099e15ec3e891e11c1954be38684cf2a5e0b0450b857b04aa3762a98c7d11c1954be12a8d58941b1f446b14a0b83ea07dc5068a0b004154b615f8d58aa57)))) (q (q (ReplayFast.packedGroup 6 0x259601b8737278e13942bb85d124cd1ac601b8737239d17f60379134805b00b46e28ca71365168e00a91fe8b43475489c91ce8b3b154c6c9402d805a36b206cc0fb0372496c45c402d81b200b43b3859c805b00b400289af1b8a036439c85fd000a38040808d72805b168400289af008a03640168dc504b601543588e0b12ca38046f985a310de22f493582610ebe38622d1c005135e010401180890202168c0dd8d7c92cb00144d787390bf91ac66e286b101b117f63c785fc8d6300144d7855d0b3216d22fec7af019a1ec22d0c0d90eca167694f8dc481f71cdc9cf40d980f237144d980d90a3e4ac46398dc10a5614c47048d5f000a351c07d897a895f259403f41e9846a010c01040d99b8226cc6e280d9095e00ac01486b103d112be06c89b31b8a12bc2d085fd0b3a1684268925f1aca01144e845fd9366036425785a11b8a1ac46fc85fd13a337e44bdc1011af11ac63a1897a8b4316846e244af9366371425785a1800a329a257c5a101b23714257859d88ba115c69d9135064912be2d080d9136600b422e8457064e16746f28e0300aa357c0208d8f280e37f42a280fb095e303a2cec1010b3917f606e859d8f9e16722d0c0d9136636b42fe8075020216822fec4d124be010c02080751aca168c0168dc503e216644e880d7056a17f40288101280e37f22fecd71277635f22d1cd8f020235aa2d0d3130b3b1ac435586a50d5e44d46c145098256091a0f4ca1b1bb103664d985a103d21424011802b0052009c6e281f103ee166406c82e31bb2362c3a185011ad217f46c68ddc8a13357c6e2859d0b3214222cec0430082001401682b50b3a461c03f8da88b3b16740fa81f310e224340448101035636dc3a9850b0c1644d40d08d6b035a35b22cec1f703e6015c02a80511a9d14260f880d683d337ec02b8dc503e207dc2ce8dc5194e1d4c69c80af005a07a40f88045008635ec6fc8dd50b46035c15a807f116a22e48e989070a12142c8ea85690dae4f422d1c5991b8916864d98dc51aea37ec7018057194e008c3a98d39015e00b46e281e903e201140218df91baa166406b82b500fe22d445c91d3120e142428585a30b424f426bacdc50d621aac35286af02021f3c6c18ca71ac7001489a459d804600ac0148df91baa167417180d89abf329c6e24d5d8f1e16443d74d538e5647524b4c75f12d131ce6ff85311bf112be17f8d74805b3714639802d1bb612bc50d89b2895f12bc6ff82911ba912be14b82891bbd00b6953929f0ece1d8439c802d1a7a354c3888d5d0f121aac25785b10f5d35760168d3d253e1d9c6fa4d539aba354c6f24d5d84fa0a046fb4a1b8086286a6a5ce171bca375413b8d4298e737146a58c729aa301cc31e4d4b8e724a4c35584571be131ce6e28dc9005a357c639874505b654a46ae8d631a9a352c4128d509ac737041428daa9abb37146398d5f1bd200146d14c73805a34f40168d9f1aee3574002806d1bce03f46398d629abb00b46cf8d7703e235746f380fd1ac60b7c2cc80d69b1b20946f14d77852236a26afc02d1abe35dc6c68da49aef35146cc8d4c9abf00b46bf8de905b6010c9f08d3d1aee357c07e8d629b3715dc3da4d5f853203f46af4d7f9b3635346a082831a8935de6bf82991aed34fe6e98d3f1a8209d46a24df1a69e213a639c1f103ee31ca6f7c739269e37ae949884e9b4744ac9e04d9f9b46367c6a64dd7902a0fd26d3cda71a7937266f58ddb1bae1d1416d93b71b820a1414c8dab1b624a64a948dcd103237226ebcdd71bb537ae6ed80051bd2375a6f3cd7f052235c26edc02d1a7936866d882991b81366e6cd8da09baf4edc6d34dd39bae0a341408dd29baf379c13b8dd69b4f36a41488dc09b4b381c1488dd69b1b0a646c64da39b4637bc13b8dde9b470a141488dd29b43381c1428de69b3f350413c8d3e9b3b38542928e0c9b370a641408dee9b330a3c14c8d3e9b1b35341468dde9b0f063c0f04d5d83ee07cc18980f09ab707240474c7385be034250dc74505c60952016cc73005a4a446d5402d805a36c413d8275143531ce0168db11b820a3c14a8a1b9b5237b46d6402d805a076c50d8c7325324a448e44ca78b32482a639ca1b005a329c3c4808d18e64a7a50dc02d0116019c50d8ca79ab6376c6f68da894371ce49a7912d08ae013e355884e805b117422b86a50d5e00b46f5804f00c6019c0348065064a366c6ce8d6d1b4209fc13982f31b4636649a793cb098636946ae8d871b4e181c2d28d9f0bb6329a027cdeb005a07d40f989af007202546398a1b1b1a365c0d0819f07c2013a6c6cd8d234236646ce828b1b45286e1718a1a9bd737b401681f503e6365c03281a1033e0f841ee8da91bd6376a6f6c03d1bd137ae3c4804f8d561abc2a785630c7900b604b802d007600fc2af85490d561abc0b4863f0d4a18046db804f1b7937860fa81f70e361c740104ddb9b5609e46e04d8d9c1e37fc6f88de49b131da43e44d5d8ab61e22027cd892a6236ca016c9b102d21aac35286af012e023c28f855f0ac21524027806300ce18fc6f086011b1a376c3a28de904aa0b8c0168e0d1b2a3854a988e1a805b08bc3aa827f1aea35746fe8dfb005a363a6edc6af0d4a180435581690c7e37ac6f68ddb2a62377413c8e1a9bb7385413c8dda9bdb376413c8e0c9bd7365413c8d8a9bd3) (q (ReplayFast.packedGroup 6 0x1ee44039406abb31a8431f55d7808a1802aeacc1501c62e5aae9c49d0dce565aae8c06300d6077aae7c1d3235d57362419486ab971dec3eb55c9855a117a09dc18d0a22190a09bc8f90941000609d8001026d571e35086ad0b3d56de44f834b2b6d56be0a9836f2b5d571620d84a8ab8708ecaad55c189361b9c6ea831b21c156fe35a90f0ab7b0aac22f55bb90d20422937c18524dd56e60318092aaab033caaa55b791ea129aadac49d2b67037499c55b188ea117c1d6824b240556be0bf9476a92714142d4524583ce524c0f043c98ce2170c92242f9888e0be41e455ad8912086aad5d0ff10a63742ad4c35521f5569e0fa836f21f10f46180844707a1558e0779562ab4b214c94155a39e32531481755a188163bfa681c0e51a05560e1b681f108ee052c84683ad0e92552412a85170086560a9c1c0e309124e0aab6cd79030e55b4136559f9dfe53147c2559d9196228aacdc0f71dfd566606e931eab2f564ca5c559584964832ac9d0e10142549aac8c475092e0db40f8814b211a117c1d6824d05a6084436587fb0e26203c1f683ef2b1f01c4136558d8dce33d2ac5d0e1014e549aac4c7fb0761561e0a18155004156163fd83b2ab071a7c1085581883a1014575557fa216129aabec483083a371c6c1557b883a3aeaabcd0d9043555de20d841d157555d600d80f2aae754648d755718286173aab7c5712a4d55b6036931e931326240369338a58f1c1c963556b82e2070aab4c29f08bd559e58581791551559622c844f075d558e0768020a23746bc88d81a499df2bac677816f179531fe7f4882b1fbd2e9e63f80e5174d55860238254aabf25d447c489b913623eaaaec5510b3d556e1b78020aab3310c0728b96aaaf11d487c8bb906e21c8a458d1b7091222c2aaac6cd04214f5e40993d69c1f1b3423b8e0f129e12ac4a587b72aa7050c010555186a20d2c602486990d223eaaa7c3272a820caaaa6c56f0ae20acaaa5c2ad065d552624d8813101e4d6e5dc935b08bd551e19f834b18a15516021938caa87037499c8be8a53301b494c554180da4a12a9fc20f0956010490b553da21612a2a9dc25d06763e0a7c7cf8b1f2220647c75539803603d2a9bc45f071e0b92a9ac37108bd54ce3858707102d54c607b8be91e2154ae70e8f10aa53117c5dc82ab0e4532a607b8ca8a83711d4a0d4ca99dfa2fa65f48ca901ca2ec25f4c0e301ce2fa2a93d1af21c201ac07a53af88ea0e3c9d7551d802e0692a85c5990b6d53ee031931ea9df0d5461954dd9c863e0ca60c06704d10c0e2238302a96f05a41e554a186be3e9aa4cc0a70565521e07286db043551ae9418d8901b551767e285a11f01513e3379468a88f13a433e8604a8370b9ca09c38f08bd501e373849d109d4fe63e38722a7c30e3c17653d7901e1c8a6f3c6cb1bcd4f4636c8cc4a78f1ee43ea53c1883630829dfc0e71df94eee05f8106a73f0aac9df53878cfa53729c1c6d904354e0623c80cf05d54d661b08fa6a687038c0b68214a66f1ee406d533391fa129a997c49508bd4cb6155879aa64305a4a4c531388ee383a983c17925671b6410c415988ea05640678210a54f1df47f4529189d21812947c39505d949f617482ed054e0d82933c0830389497e18388cf11e5496e23b84aa9bcb1b2c6f243cf8a460f3a09cc0330271490e0f8951c9aab1b4ca7d4ca180aa355250ac529194100be0178a14a46f1adca5052258a5a501a905c03727051ede00387b69af71b446bd51ff892e530288cc5c329dd23a636c952a8e871d0c474508d88ee51aa83fc46b289d3c5e01294129e2b14cc9594e33806e4e02718c035270d20de08b934283df0164997410f83de043a3eec8370fb937de2368df69c5f01b49eb4d6980d235a270dc037278d3866030941a9c2f14bc9474e15806a4cca15dc0650575383e36594469c1b09fc93e4e0b89a2490a704c48f2409381e84688191042207c83f494f83e2253a4a5c1f31295380e239820c82270e640894d5f8e8e357a700c55b265937fe03a91189bfb012c9124dfb891e54226fcc6b90de137de36095269beb1b8433d87029be71b04252910b2a4d37c635d846b0cce1bbc496951a9bd3462495882e49bcf12ac10780a122b5379650d874504ae378e0ab82109bbf1b7c91b4ddd8d7e53b26bac6c11ae9376e23c94869bb30db40c384231af24c7c1918dd590a6036a6e9c6d11b931aec3774da5883a12a26d1c487081605b410a88af115a235447190ec898b131410c4d93880212a26c6c21b089204226c5c4770419360e36c816f043135f61a790ca9af7192c87a469d8ad21af434e4d79830e12541f54d77864e0cac050945c9aeb02f41004d738e8238421e7c02b0e561d4c1e7808910e221bc8a191d309ca193c70f43cf8ea600ac39586630cb64c8427243cd879e10fc1e64d718db645c410b4d6d8dae16fca85861a827317641c381388227044c9fc4d6b80aa4cda6b4c549268135968a19187260d357e02493589317156c4c54d4f806e1cdc2724d4780ca04440e481a49a7338c41398e2e994f3c5478b82771c6507a60fa81f703d131ce3a0926693a3355c07e8d6e8e8714ac2988e088be71d0c2f9402d805a34f44d989d11abd168639b85a092f71cdc01b897a981f05b46cb49d1800a00e44d745a1806e16824c7c061131d25ee99983872711) (ReplayFast.packedGroup 6 0xec411e811f2af5592e20f8083038d55eeb2581faa4ab2314248846f06ba12ea864c6d7229224ec2d6869b0c392fa6462925517d22db414f9547151e10748645219a21636925f4d2552c9a594c05d8be9093a1b9c5878d112b2655ea5f4d2552c9a23145f4965301762bd475d8eff2432595e002922097d3037499d8be8ac9b0a7c68855f986da57e260ac0831829495692a8b84ab67123c870525599620d0c92a9653017656ccb2691491a5e1f0c86a8d7cab67123cad95655883e07129a1c6e5033608aa92ad25508de32c424884bb06622fd4b298b850542122407180bb2c9a435c4679343042a0c040b4825b2245594e4628c88a3831f0c45846cf8912435c467821b060e1b3c8e05651901616fc32781790c39593e1b691feac9b21ec083485b90b60222b25d59d05894956462835d24a9592664480bb1709591e7348e57051e39b2b22c69f0c01590eb078e451f0a0a147d74c5198a20cd419d8c0498a330541a38c50a2af1b9c88747618ec2455ab20c0e7020d58f61ab84a8abff442c25250c7a18e042aaeec6bf2c7953be23395dca8eb0d5ca774ffb92ee00e4aff4e599cb24034a3a8e7c9cb3396414282911ff556062438d8c95d756045758c32ac7f1afc233963d825207fab1dc2791f0958e60318067064955de0c5949695eb55dc619841f15e958de740903704ee404272cce5904f2399ab1ac12929d158ce24784be95d7102420f8aeaac6302f40fe55d585260a5c13e903a898b16fc26255ab81ca0422a9dcea505163992a7dc3a1041146868d095410445448e1b683ea9927021433481c497970194a7d4bb1a2462f2c60a8c9315ae2ec40b68f4b1e9209cc7a3512380ca01acb188c152c662b5a5e5c3432246018c77e95d501c654ec5e55123a2460d0c55d8c292b562e5ab19c0831c82390c1398e3eac63448c1a195d51df958be373962ca24754ec19d912315d558b68d7806b21c158ae23a815501920822b14c08f12ee00ec10456279f063bf417f8fa0a89f205c41d944eac4b1fec1d7562380ca067a6f5d1e11bd5588601c809082b31b2c0ac561fa6724a0cb0f86e700d646bab0fc0db0ed2578ab0ecda11a79586e3c191e10ec62122b0cc7891e0d585e3bd87d4ac2b101c0b68f4d1c8a4e169289384ac27173c3595611ac220a341408f6eac23390413a8e3eac1f583c14182811c99583e7c582991c813f667eb8fd90f963f52b06c39508bd582e1b7845eabc74a5490952ff80c64bfaad1d0431ce60a3480354dd851e3dba9acc475049605541d651c18f722132506c065034923169ac8d112382109c2108b0f189a020c4628a0d091a5372506cc4d06aa4d6468891c1084e2c3c2108cf32b462fd40b688c5189a020caf18e43141a3d2aad1cc4d06aa07ccad182a726b234448e08427084223146268b0f010611d4af18e4321f2019c047838f2c1300e417255e3ab460a9c9ac8d112382109c21088c5189a2c3c041912f064a1ee406e877d2b6304243ea888512f1568e9ac8d112382109c21088c5189a2c3c04194dd9962577c19d94dc918b3134587808319e60fdc19884b906b212b465895df090a1df414d88c521ae233c46f90ed26854706ad193591a224704869558380e244aa8e0d58317ea4d6468883591962038cad1848b06da313423a877d23820fac1f7881304da01b46b78f0708be4a2c166873b2ac947061b68a8108ea470420f8b0f0302062cad881f701e235baad8c47508be56c40a79202a38336c477f845f00d64702ad1d58317ea578c9ac8d111f0e33cc6268cb12bbe038c19d84092b45578eac18cf3189a4d6468883590812578ab03d47d29962122b02c0090349560e9ac95831a2211d424784baac03019c9ae5583ac024d64688835906da123c0f984752b0558069ac8d11091e11d4b0084baac07019c94256019a2231341ac95df19e626242048f84abff003c06955fd883a3e529acc49f26b1423624d908cabf7126487c50f58ca243d2afcc19b07dd57de0b683caabd305a48d7488da996223413480710c854d661ab9358ab5705b47a55359a6b256acaf455f590a63e9aaf4c29f08624d64ad5829f2b02214c7dc5343961e32c45fa934319e5577eaef8cf2a6b3214c9ac50ed8dce036c94191af21c21ee4403816901ba43b2af3c0971ca9564640a884eab07117c373958aaaaf23cc25453d18846361a99bc7c70a2d42363e387c52aad0c7e43d887d2292227c2d6869104010a7e14f933727a20db40f884770926117c87f814b08460eb48468749150255241f6831f2b054f4699b829f08460db4ac88c8908ca57a26ecd48701ca242a14fd337053e108c1b68b851bb247fc2338bf51a6e4f44697557faafe35d2ab6c36d030e35e41f787712ad90a7e1ab933708460db45c28cb110a6125c8ff8467090234dc6e895e9094e11d4479845f21ae233c14f95e6a96f0d94a5b533786ae33cc4298c4d08fe1df46c98d2f11e623e486b8975290e1f5499b8bf4abe7126c3e383272be31dc4a0355ef8efa3e72864c35f1f29262624e86e713111ef605e90c8854b0a943de8306abdb038c86d55eb88aa0bb2af4d547196232248ff8481054234dc25388f321ae233caf3d38317ea061c6bc931f04b6037418055e59a5e23cc86b9486abc732c45fa95df01c6567aaf0c4671ae9577e626825d1961577635f8200abb7))) (q (ReplayFast.packedGroup 6 0x371ca4356f5882212a2b79c9752c2d548e1fc9522adc71b24b71859eade30b943c787450f5d5a2623596889f433e7c7d087cb1f395a26b4496a0addf031c17656ed8032004c07847c18f821ddc3ea56eb9016193c41856e9802e004407a496d918625b2b73c07903bd5b963dc9616adc713a42dc56e187fa0f2ab6fc7090ff9163636486b30b1a181ab6ec7f51a6950f6242943caad7196cab556db8fc61ff246ec8dd20fd5b6640a9264ad731fa42e5837699c33384b5c8cc099c310441ff8ce0adaf039466656d5823e0e22b69c37507d95b462a48090ad9f005c00480d2ad9b005c06956cb87fa0e22b64c343020d5b1e19f957f88ce55fa5bfc12b16fd5a260979688ad8b00e406956c386e60fbab60d6bd1f4d340e0b781c29107220c2544c6f98de3e9a5eccd0317b15afe07288e8ad7b036c18d933aab231b04a4e47f1892e5642382c7f10fe61c12b5dc7f507155ae62028cb8ad6f10442505343892a4d0aaa9d55311415ad620884a4ad67171c2e28376ad6311fca6b53e986424fa2096c04124410486090812d10c1384e3a08e12ad5f0a9c50982e700865ab639f8256a62b34bc072810710f621f486b88c9290e1104162430986164c52182c30908820c12b55c73b0c095aa639d87830e261ff2b53c73f05d13c6607b8f18ad4b105420f8ae2aa47548c4a656a38ece5502a91d52309415a8623586bf025e07fab4fc47f09495a763ce946cad3700ec0ae5307890e4c1ab4cc7070ff95a5ea65947d109d5a560bf8376ad27045c1bb5691913e07fa9bdc04b26f552060bc86d90796520410c568f8e761ff2b46c06301e910062008cb9081a3382200c3fb08023302b45c48d06b212f2b44c8dd07155a1e0048011011d5a1617582e72d07010c9cc567f8a9218fab1dd63b1f5d594e26a84cf0bfd4fe63e293f8ac0b2314b0280d4abfb119416450d5800a057a707c3b1008e0eba195c32b064e01b490348c5801e001406a42b38176242a14fc01b001a034211ec2b3118a08f40f98a7d15023224697834f2bfa34446ea829f0dce4cec3dc80dd0b6e383cb248b8521aa041aafec2b3047a2314644834f2bfa11bc2138c4d2ca61df464e84b91c863e742b085b8993b4cec24c8c9d0981585627b815b22a9583e364859f0d5a181aafec2b3047a2314644960f1a220a7c1a58b0f26765794afe560f856608f424c81f308de12ec62686e726760c6c186940708be54d43be836d19e610247d785b90ec2158440b8e451bf6594aaf2c31b1ba955262828fc6993b0c6c06d423d847a344414f8b0f17ea2314644834b08ca120c20e95e5094108f6159846f091a585421090d3189a1df411e8b0f2ca6107c7228faf0ac2025a11ecc4d0efa0cc41b688c519122a0453e82b32cfe59245c2823d04ce45ec0fb81f51aae00840a78c9c847b0db489183ed10265a0c9e18db11f5e08f439d9548a78758449e1960ead070724b38d663007a0eb2b0acbf5118a33ccb0a84272ca659c4ac08d2eac2b33cc159848d08de231464484bb06623134b0a84092d064da469387b50f4e3ec2b41ccf317ea2314b24890b1a5d58566268cf317ea2c3cb299614ad03147c70d567f82963274a5c567d8e261e0ab37c2831ce5554639f873b076531beaa8966f18dd560636d80e52b0159ee0b8816d17e159e62248214acef1c643888816a1ab21ec865914921a959d633785c32ce713a48aa567199120d1c62649878e821ec2472c8e5130d59be1a38c32acdb093c1d9566b8ee2205ab34c239046e0c9ab32c6e3109d598e1d6965b04a959864668978acaf170c33786c909d217fa485c0e5121632a2b03c7110f6157d60cb81910041550e2ae85b89953121ca434c518082010c1d94c4786560c945f4c76d25090ace4628be918a20acc210835b0846594c7218c4708ee58a45e58ca8988f598c62342b3918a31441598ef786be57d271fc6c923190ace15988c517d23144237835d1d7238fc104913d07421ed47b88f9f0586322271fc8c506ba31441598c47ac923ae260ace4d1c8209e471f42b3918a0acc1af88c518a232a43738bb1893a564a56bc00501e90ace4628be918a2109c24882b30972550c5d893132cae4cec60a8e2d2cc22b5c1508b0f010630a46238c43172e198c458816d1e0a1ee477b86850c62212260acbe9084e124415984b92a86581c60a56578142599c07b4c1592ee018caef8efa9763550cb318bb12ca638b25d8d65725450ace2488be9084e11bc4628c511b5a2ee4b328c15129e1b3406284ab0742050c1c8845f05661c6c388802104d62ec4b33c6e72a4d30565f48427118a314491a8c14accb2fa421388c518a2598c60ad6531c852b5e60a8ad6a7d3029c9f45653aca62c3ab31c9770072003c06856619596020c6024d318cc634c2accc1692b31597e5e58090a87f202ca1f565d8b961aca92ac465094d2fa65f4925510a555a645695539132070a9ffd31308ee07c43669369129e1edcaa9925a993b596c9ff83ac97d323145f48c9d2ad20a7c1af8b0f083a4152b2dc3ad0e920ec2ab4cbe91a21551e23b81550766010c104532f86da4cba64ed5472ad232728e0c2a123812fa65f484772889596686b88e8898b1b6432884c4aca7020c626554daa9a117ab26c03b02bd55a619f833518dd08f6ab4823cab3b5674164557b80d6067a11ec46d075e) (q (ReplayFast.packedGroup 6 0x5d2624184a6ae8f1aec35c8b74a4131fdc904563bac763dcaba2c15302b6023aba1d3fd0c020eac2ff5741a80e127497391aeaa5311d4a94573f83060782b9ec6bb0d6e2e02b9dcce3260e343ab9ccfd51f120a0c7d65737913e37dab9acf7305863ec2a25c47528955cce01d83b4978b2f1420d840517195b4e24b880f2da55cc608080ff1c4d5cbe233846516892c163338b04ae5b01a49d2572b91520862165c6d50596086258dc0bf01762c6aabcc4832af15ca69eb884e960b194c32e8b04ac8f00f4adc54138736504a9a5c36d269540eea999144a02b3194a828b5ea0032acc2028ab49ffb400480a8ffd04f20a44b235015a0020a6414196469ffb396c1428ffca003400480a8275051a591a80ad03b04ee3a22800d01520020a0472f501fa03e5ca413c82911cd55ca672e82851ffd407e80f8e9d04ee411ab93c6670cca2adab92c631235d40ce3a387faa05f05bc7a84e67ae4a40bc81982991ccd5c96b928e7d050639d2b92c28505024142683c6530cba341aaabd0d72aad5c8e0c486770c7d5c86035806d22455c7e1a58b86ae3309d47b855bbab765c62b8ec6b919fd5c6e23b81f12ab72ee4aad845e992f1dfc29c42f7981a1dfc64b42f385ee0bcc7c65719ae320cec19a8bfaae33313c1a38c0cae2f1c4c38387faac4b08d411d9624954b199c32e8aa4ae2b19745f75713ae260cfc1a88b88ae272eb419d8b8eac4b1c843879624ae23197455c56dd8daa120cb6bc6f11152086ab52cb8f068e2e72b24c6672c91282e2448a0a978b2e3c2048bc4ad13120492a8ba899ef199432e8cf6acf71ae435b8d22ac93197457954f18daa120ca78561f9ea2392c0d68f28ac370ec43ef9589acb65622addc34b067e0d445fb55678cce20caa7dc47729f55566add84a8aa3b1b4430c5315801e547290ac71f0e2a205a7bec011000a059210ec6d902f208726a4cdf7221649525d3c7f52d11234632d816f2ad2360a1efd2f928fa211a1c0c3812bee0f7a2fcc18b04ce0fc21c0c381047a12441ef847309820f7cafb83df11a212442fc8d4908e648e42178e03242a559caac8ba70efa08fc7bc961b0e7651d47be521587be11cc0f888d1092217e490a8f10a47348c4a158208a42b03dc70e830d23d648544244ee588be0f4c19245f987be11cc24884c107be07c4468847309223524b0f85f906b23b94187845f07ae48e410792311f023c44ab38ba7047e5562772c3df066211cc46891ab0d3e083c0578f112ace2e9caac8469047e4c522fcce1d061a3b942fc561f89220f7c23984c107be0d74afbd0cf0b6d33bea57845e95d72bac677515388e6454a1fec48707f9578e3e38816aacf5b5c5e05523a47a436aa3ad6dd19b14466365911881b300ac06c50558d96083a6a4c3df08e651122d1d6ed0b461c8a57ac06b034103c6078957a95d759ecab348d187be4a0c06d86e7093a1da46a495f7267646bca3a8a8115d633d4a84817f102e1f9c468847719c210ac82a4aeb87be3524afb9475093a1b9c8d7928315d62bd41f0905491a307c45dc845f0f2e23449f44aeb9a920f7cafb86e715021274b1681f115d64154216847717724ffc2db54118d9618026a4cd4928212346468946581920524104469387ca1a4a955c47f2a45352694180db0ed2127437383df03e211ccb19933b2c5a5af46a49465275e578a6a4d28308e658cc24e86e7235e0f8499d80db03e21a4c22f93e924e64aac10443df87be3524a3a8fa6aa633ae472180fd1df92b5e0038ad6a787073c8d74d4987be483cb244bd9800e00140794401ad0e28321f1c03d011d0f7e20083e3189a0d84b5e823d0856126cb2482a707ee0cc46e883df10923fe43dc87c7062a0c6c3e28f931e222f6425488f912ea4f0c7c082d708be35247fb88190fa94f0e13c87d487bf0f7c1eb8f9308be0b5c7c0827704f25c42200d64908020b341ac84712a624f0c248823d1ba2117c3f383770012095c3838709102e36249575531ac92100416683e306b211c42488dd108be0f5c9e1d2832a6103c600b801101e1479e88791e68803592420083592a6110061ac84710922587a1f1cc4d2c925c4c16b82d9059a51141b0849b046a08f46e8845f1f721004b52837307c6212c42486a90f8e0c5418d93c307e202b401e818b00421c3412b43e390260f8c9e18f93007a0a0c12b873f1fd15c4e6268fb91f020a3414797119caa54b47f445a38b46006c0785411ad7a0d826a4c2350fc64f743a48d4898df11c4a2248d38aca16e2468d5631b111a4e08b82c487030d8c63742c58fce0dda101c36708d607ac1508485060e504446888d30d26227c46488e304060b141c083caac9308f466c8c4d06aa08f45c28c892c9211ac11f93151d7248c47b853159912519498a8bf4a903121ca405465ad7a0d72181c25d08120c0ca3257038d9a0524b8155738dca55caaaac4792aa93b860b48ee0ae1f1e247f44de38d9611e40648de296ff049c5bf570d8dca498ab85d431295248c46fe942b2c1d5c2611f8f70ae0f35e4189950eae0b118c1c542a3854602cc16457038196082ab80c12b07155bfe3ff8ff689b316fc26c85dcaadf1aa4ab756fd825653a21fec8ad11c60ff242ec2a108d22172afbc47326a50ff61b383fd2bed5bee2af92d6915722ac46d838a9a4f349c3d38c88adf3103ca9e907eadef) (ReplayFast.packedGroup 6 0x3438f84cf0be212e425689f50aca26749bb842514a649b4a5f869f109527d63c38a5893b71e1c70489db0f0e293c4f9c0e51e2126762688015001a133c04785648be3134400a800d099e26742b285f1011d27367a78f508be30fdc38f8427084a073c0ea97b5302a294c93685f1139a27d44ff8a0129a627ca2f8c0150e2a4a14386800d04ae134453a8a7b0c9e3d8c82385f12039411e1458273208d3d8e7b1905c94a7134426a89fd8dba18fa4cec7870e2a1c3400a800d133a109c21289fd04ae4a148e8499db002607c3c3899d13fa020c386800d04ae5fc43c3899d0e1a1c7c3318a530ffa5e92c0fc46f28916076371863ea7f7123c9fd581b8e361c342ca87ae8f6716643d957ff884e48028f4c48d23d155d600a95748f0f1e1cc0e85273036133cbff8fbeb03b606c26884cf1f75606e3c385210a5a1344bff8fc8b0331b84c0bc6c70e05605626784d526795f2639897c8b0270afc35858118b6a16e436297f2b01f0c8c07a580d8932542284ac69f09551e1e2688fc70a3e1c543868787099e3f542918fbca123425429485330a5e4242c05c6e30d653a5e29085271d2d139e01b84e69d3714b474d58099f7a3f1c2928e4aae571b54243972ab00f1b1406958058d8e5fcac01c6ff0d65600600a800d01295ffe28f87150e1a1e02bfec4232aa150d605e9434aff71f0c87dc33d21f55fe645089350bbd130623784c0afef1c543868782afeb194c53757a5899e1354bd257f38dbe443a980c7011ba2419e37b86fb221d3d8e83386171ec536461ec9300983f1c1c6c84b338256049c5994b27983e2c9c0948ab0a5ab019c96a5331917a474c9988262ac8b170cb229468afe33a7472e828b1cf55fbe3708702afdb3e6c72581011e095fae2398de6afd31d0490f57e7807e2f72018c72f00613d3ebf38f4f0c223f42bf3c60f0c1a3d6abf2c82121415f8e7cd8f9d10563e52993c55b264d30e63be877b18715f8601b84e4afbf210438152e5a7924b92beec08f0126076c33e81d72b11356e0328d5aafb70bc46b5457b8a925cb2018c0310af5351e1dc860b1a8d5f6602b802703720222bebd68702c54f2602393c8afab157c0eb8096afa70d5450057d191860992be7c72b0a624a5a315c62b23f54ba697492968af715ec8ea53e78a624f9abe6c62f283d5f2e9ed85b127dd5f2615f91ceaf431b0cbd053a580ce4e92be3c74721bd5f160af94c702c95f0e2398208af831cfc16d8252af7f305414882851edd5ef609495532bb95eee24186d52369470607591c0ae53124cb9457b981ca5b72bdbc4052d3d5ed6370848f235d5ece015872f09c9139e39b84e6ad070e8cb4152cf80ca00ec96755a3a30e4f1222bc45b08ae0faa31cc63928a13996ad1828104ea3992bd8c0630121551616c9544af5f182c8fdc75f23f55eb67b98f8504ee3912bd5c03704915ea63628702af4f1b242cf57a58d8617fa745c47320a939be35686a30bfd3986bd28e611d1609d473757a5af4a0a341409002af4b405c13b903ca3bb1b242ff44e7a3ba139a86ac01121a95e8e3d38c06af4317fc3538702af3f199c3795573a55a1bb2a92c48f2ae5437e361866d21bd4f8623a845927c14baea9292eb0f5d5e761a69254af371264373933b235e05fcab157998fa625d44ae5797a3621bcabcac3f909455e4e24d8848af235dd4a2956b588c65ad2a2bc0eb28ad5e3e36886530ddd5e3623581feaf1701b48d356518db25942b18c6c12c614e1e3659386879f015c1e74a15805228523dbc1f10f6d5e162339784843b121c10e578388e658ca6fac6c31be9546e235951aacd31174016879d08a20baa04fc061013d0df6019837ca2cf01ac8b353d5806e4f526bbd6691aed25963a08964a5f7017c97d488f898e223aa61c07329855d562339782a0635d5481857898d76272abc3c46d04015e162368c70af0757fc1005391827e4e42505c0e314155e062418d82aeff01c476e47eb86e21fdc3f5498189062602ad6c0e32b595cc6007800501a15caeb9586f0aa631b54a7e4ea792b21bc2716d5312e6238b40818ea68f3745a431e42b185621e6a83ace830a463a1274cd0750a4a41e274ad0951d2a3a6474e577d8d5a1a8c301577b8696301abbcc45308960ebabbbc6f32eeb46c42544017802e002406a5773822a057abb4c2352ed1565623a82e72b2a0baabb8c6b9187948062379200aedf029c22f566380120dbc0a39662a66b171c99a576d810a0712bb5ce431f3a0a147c1520986e24822997c1f3265d37ce2368df29ccf561c2554295852a399ab93d2332e4d5d9e2338200a12b5d9c84a852521315da611c82e69d33148c74c57678a5614c484757658d721adc67e571faa0a2c62b52d6a506a25c7abb1c6b714e931466289216aec31e7401653918b964e42439c87302f52ceebb08b3f067e2ceabb0c34b066a2d22bafcbc5095155460c79122a4af554492b575d8e761cfc1d7575b8d6e342abacd0d924a92fb6329865d17d95756a898430a4af095492b5031a01640c413b8e7a852b5754bac827f052a39a2bacd5d51cda09ec744575788ee570c1d883af046a561abaad7551cd609cc72e5755851209f47ff5257acc6495c1d95753ae5e285aba8c47f23655d3e05e8b12ae9b1b544358216acb359644ab574b86da125c1f5533586de4cd29c8c36f2721))))) (q (q (q (ReplayFast.packedGroup 6 0x10848cf401f8cce134a006c70d04b20a7c38a800d091a0d6415387872a9d003600f8015001a006c8c8470d93e20a7c12c89cb14520a7c12c89cb0e361c54386871f0b46258414f89ed1e1525864b080e313bd27b63e18a6c939712341ac912e85ff3e447f882ff1e1d0bce179962684b309644ce8a8113962884a808a6c865310849de425984b20ca44ce89ed0d9a60f4540801f002a006c8ab86e3135603cc34281a114de27a24f6c99d0b6d096623986cb0956047c98997f7002a0ca4006808f0e1a09644ce89ed002a00340478a8109a2133c1fb85b91b3a159432489ab0de6256c44c81c7010628226cec70d0e3e1ff42ae96529b0355d47c04a758e1a1c7c267981a94c71974bfa4a419d7e3dd41618fca93e702ec7654329933a2a044f88a4108e60ca45408a4130661c543868783001a09542db86cd0956260cbea89eda4662822194c9f113da1c5414f80150036109494289f3097203cc1944a4193d21b5452089ca93e30a7ca0386e7305127b638a870d0f06003412a829f0e36007c00a871f00360d748c8983f0b4647444f689f1066a589a52cc6532a09290635d94fd308527ce14f8491109a4854424c4911091274e2399362933b0a7c8d6496181ce03944e9493f851209cc1458e6c907f24fc87a4787884a3e1a37ed02904fe401a269d7a52a350a7e4f98787001a006c14f899d01a2134a14fc6fd053e27cc3c3864915021bcc4b188fd149a27a4510874389065e7237ec6fd0e860a7c4f987870c921b9c41f8a8112c260f452c8fec92c31bcc4b188fd12b2227c8ab86e71b3a1b2451089cb149a1194bc197b719ea290241fd15713e61e1c006801b133a601c26946fd8e860a7c4f98787107e258437e885292c3443c6e28a5903e236023a1c9f30e361c343d8429f8e8625844f98787053e19242698a631501134e36f86fb0e361c343d884d3099e443c2cf8a591b89298e53a86f312b2227c5108ddd1395296651087a714c51d0e4b089f30f0e192438d87150e1a134400a800d099e1ec414f91531b3a2a04361867b0cf22964bf980910f021d0a8a9c4d3099e5e9a6c0c00d09a6133c00d80d10b3d25864ce8961307a16da4b0c71b0e2a1f244ce847303e212444f987870e1a007c006871f0dc61b9c41f88431b020c5418798110b6e095422f851f0abe25843429369283a0dda4b0c7150e1a1e0c00f80151c0606842688fe91eba3fe47e98f932f7e25826c0c83f22a527ce4f9899d2bed27e60168d811b591d0e3a189f8a0cf120425349f393e6272a51ac47128cd27ce51a85b713e6419c3c349f3946a1c6c38687af0e2a1f2400d800d01a60a9c3c380150e3e116c22882ed04ae5f744f9546786b2512251ac71b0e2a1f243c38649146a11c41ac944915021aec53690c512ba25d4a3397990b2e284abccc79d28da2822a33c6bb14da43144ae897512b2227c26984cf22ae27a46aa8435040202bc504969d0b3d28d63248a3526022a0251ac6e90d7629344298a6d08ce0d5cbdc86f30da646cc4f4895b08fe07cc8ab928310ca2904364880721fe29d4a338a34a3d35e643794d9dafe2272a4fccd9d13f1472632e86f294cf0d648f449e188e612ea3c3c78714b2613c38d87150f925f4c18d933b0be22a048e498150dc620fc7ef8f110ca6299c07289e0b02b17c4540933b30a6197453689e901ca3c128e4c7150e1a1e0c8e457d3b02a613cc2885610be22a04329865d2392614c371883f2fa63e9ac29d10f0d9229d28e4cdd110724722c28d84f0ac236f47cd8fd50fa23f5c7ef8595107e443ac27c5f10b6d613624184672221612e1ab8108af075e0c860502f8d76119cbdd4a6f94de19548174a6f94ce29bc072865f1e09612686489570dd5611e491895cb08b249c37551b1a3621292c21d51114415cdeb9b8958b05333d4c14515783e6455ac20c6bb219560fe24e86e70036549a90ac6e3242960f60f886cd221d60ee3648606b073108425f583791525e7ac1ac49108bd60ce386871f0ffa4c4c3fd50758fea440a74cd6a112721782744d0751d323a22458c0eb116160c61d28600b05f047c994582da8e620d2a08c4cf09aa5042c02c46f300960ae3e49406b0531c5438f8817304f1274a8458258dce1aca83ad0750a5614c483958238a4a3932a40c36707fe202ca405821a01e401413e8e62b02b1c5438684d1099e6052c0fc75d04c95c8e3729722b0371ff430258158f061592c02c36d08420ec2c00c36d0842122c1f557f194c628846fb97a5925a1bcabc1ca75025226aa1d7c3b503b20ebaabace5504ee3e4aa69d46122922272a14cfdf1f8a175c7995367ac225eb253dca4d14f6197453a4a7b89a2133c3338653135629ec88c81532c8a06240c789cb02d227a45208467217e4364bdb513782d206b411580dd0209411e07a933a94a71aac3814a4f8f4e3b12500c0f30b0917c6bfb85f093eb1244be249f3a26a27464e88d3c933b07c4c02480386b244da2f8c5f1149a2674bf981f313d2200c536499d86ae005400d86ff13e64cec06d93671f4d200e00a801b042603940798d6f2fe517c62f8870d001a1c7c428899d13ea3824370848f2f06483438184bf0d86606c238846f1006298c4e58a21017a1e9ca1449f590a227ce00a801b01e627a44f98a6c93b72144a5f499d90a21b142d8870313b61b84aba45f189a2) (ReplayFast.packedGroup 6 0x223c929835b139e124c50c935b0865283e4f5800b003260440688a0f3052603c1b14a0f8016006406880d513d608dc00982352c22603c4bb8a1126d21034507499f940a5eb44ca800b00320d1cc0880d103e25c644cf8362ae335c64c145811846e08d475a8eb704ea3aeabd6c995077260446ab8a05068e223cbd68362b0236044502581586c63e8ac08c00b00320344c0783b9068e0d8c447580f83e2267a4cac9951409601e07e8e549df33be41618f08aaf355e42544f7b836e392a7b7c2c11ef60af47cf42c185860b047b84d7994621fd453849b988960faa4cacf6f1329267e2458473177126561dc8995068e267c4479828933f2654c0d899f084a0d8a4cfc0bf0016004c04789b90866122c259899f010634f45dc499f815e601c89e899e937302ec1a380af30221084c07981513712656005801326e235e44e7981b1432023c4ca80831a7a5eb4508980f08655eb624584b3177128661988423084a283c508848308c6128447990d7290e28626bcc2370016004c11d823524a65eb46bc808ea4a712540f9925317714dc61dc982906aa223e11b8f83046a3dc411b91d10016004c13b8e4326ee4924049808f26e24db47a58f9b0a3e07547cc8f9700ba183c7918737111d60a611b82351ee63e141398f949edf002c0098235046e58440498f6f0016004c11a82372c22024c13a828f0ac23e2ab8cc237046a5c647c14f6f9ede0a0c2b08f78b03708dc0058013046a58ecbd685610125603e24f83513022002c009808f301d60560098477297258a4c075811815e08dc11a807901065844bd68423300e265423b820f017e1b344cf580f86c6390ac03c99101762652b70c3672dc15fde90a933aafeb020c1aa810aafe70424a7a86f09d273a5c74957f1801e001406950e982f20ffc405848721d1371e6e38218a92f0db4a4b57eb82a6437a1d8c36d08460ec2baac6c1017a5d52bf0cfb71f5a207c7d757dd89324812a69d4d31ae95f5636b97d38a0a16babd3c16f0caa0b2abcec5bd0c0d5e6e08884aaaf331264afa57898ad222044918867020a15fc2d4807909ae140c2b257878e764512bc1d4f502115dd632a86eeab6f11cc36394212b6e12aabb5c6e71bcf4384b168de6aec71b44a9257579022203439157298caa374a506ca0d00124732adbd7b52ab63822a74c467017656dcbc34935a9d224d46c1571b8c9616fc37692ad0bc126ae1538325142626ac17256d38dbe2144248884aaccb185c29c527f8c0649fc2ff489b838e226c25256538dc2252aaffd0d7217d57d63709205001a46baae1c55f1ca955a6ab48218a8af515c8db552fabfe5772a5fc6c7297d3a6635f812f1d3113160b784c4926b24d445642e1805209dc02a952f04c50b5616a82e108bd561e046808b004155d613e926aaac701b4c07555b814201040065539a1c2112c10754ed869654f4a76553188663e52284c0332286461c28497e0aa5301bc8bb55258d6e1bbaa8cc0e50ad235c2a68c6dd262147b69a58816a1c716248f6400d801a438aa33c00d2fd550460069728a7ff0034bcd53f9801a5492733c00d1ccd4f5e0069756a7ab0034a94537f801a570a9aec00d2ab54d6e006971aa68b0034ac35301801a57d2937c00d24dd4b9600693f8a49f00349ff5215801a558a846c00d2119480e006935aa33700349eb4de7801a379a6bbc00d1aed35ce0068d729bb700346ed515b801a54628acc00d22b13dd6006915a91ab00349014723801a1c8a010c00d004121ce02981ad021a21cc7ba41378902235409b519189864b924a8c06912a1455e023937e9207240ca005153a2a639242908e46a2a714bc2948fbaa21f17d48ce4feda6ba0fbc1344f758052014c0444d658222072401d8d649d7f01049ea4e6d8ffe48743004e4199921e9c6314e1180ce4b5a6e2c7672c05306e13c80291ad601fc178919a966730642028c1a964f53446634a81889612aa53dc4670d7654c41004a758b8619b42ff4a63825207f2510c357236927fe248966493e3116422783ac93d308fc16349c393862ad42088ab09387105c20e8c1a935f2ccc59349ab801a1d1470841e9801a07a44d745f18012493a26ac00d2da64fe2268d76b09a2393413e8f8a89a30a5c13f8e40868b10341a284a8801b27c44f48a21090617c4540800d0de6258c47e8d5506ae12a420d89fe899f0f2c21b84a4801b27c44f486490be22a044d584cf14c60034268814d282100362f88a81099e298c36a8a210d76003408f94fd2181003632485f11502003453d8a7489a317c454086531385133e2f88a810daa192451084d109aa1b8c31f8169217e435c4ab84cf2f121bc2267c5f1150226ac26791192ec61bc26cec11f218129be20d8a6d86a212a2526c6171f8d28a623397b693e327c44d5c9ab150217c698085f0944300345264a0986ae5dda500c4831aa926ae4d58a010de526ae33389aa94030034526896311fa58f420e89aa93db10744efc357133b5dd4bcf4961a68a256238fc463081e129238ac6df108d036614680d885e7125c426429f8dc651a212cc6e30c79006e06e82f2802b0d540418108801b003499d829f001a07cca03801b002a54e200dc25908e20a7c38a8015054e272c1f39284801b096414f8015003628044ce800d150228a44d589e914da199c38dc4891aa90ca624583288e1b)) (q (ReplayFast.packedGroup 6 0x27524fbc5c70c0127564ea84a9083a2af24eac20d19ea1184bdb8c2a8783120434686910b5a2364497843926650bd68d886ee847308e411d9834803b0bd47f9801d0962305200ec2f5046e3e342258013003a127424b883d1fe2275451e83c1078e3ecc7ab819f039612ac363885293ab0bd424b849b10a608dc7c681cd144628dc12e89f685eb305438e871706321f2200dc01b2c4e3c2c17a8efa936b09cc145904e934f0fe41b3970493472be47c849918daa21ae4359194875b5bb411c823b0daa038caf68d6f1dfa3c4423083ad08bd232e23295ec91430cd40739840911f11ac6ba47fb8dbe21323dec7bd2bc10eb62588852873f073453e42c189723e4a0e6c00b003a0734160839f0cda057c1d689910cda35e438787210ff63cba1d6c2c1039a0e7c33683ad07ee223c4e343ad8e1e002c00e8721046a057cac2439f873e0b040e689c7047608d44d388a1083a268c46583ad023e119c11b823b094a23cc47a90d7113e07fc3468a69133e27948dc91b71b8e28f47708a249197271c0e682c1073e269c20e89a3046e08ec2258475143a232c51e881507d9268e4d3870f0016007439087fd02ba28c486f81271af23cea465c4510582269c20e81cd11420e7c36e89c708ce1c5c009969f1be654bc47b8a5f14e2226436285c30d6639bc8ba8a5528d218f43348169100e4d6c0e2852b20ed0e7e1fb82c1039a271c387800b003a1c841cf87fd02ba437c447c88f134d0e7e16089a7039a0e7c40388cb0d86170ca6889b5306229d2465c3f7039a271c447c8a12a5e29c21cfc88f07ee0b040e689c70e1e002c00e8721134e2284a97839f14e21ff40ae90de9143120c23f89e51bae28f21cfc9a707ee1b7423384a52a5e23d4538889f0b8619040b4839f033627946e3868d142207fc3f695ac873f1b741fb89a72a5e29c42e186410d8608e4009801d033e07cc4cf849d0d664aec1cf977c911f0fdc16081cd138e119c005801d134e223c08f815d073a20544cf8a3d13aa27940b68a291b8e23d43469690911f0fdc4d3888f14e21c3c39090df0ffa0e7c4d38467102a267c51e89d513ca05b46e386db14d1223ea97847f102a28f2160c1cd138e19d416083f7111e108c46588a10d86170c0a997eb0c021fb44d188071423119c25288f7140a2194a2f49a38cea26d4a6848a194e21c3c39087fb039a0b044e3888f0846232c1fb84670d7e129447a889f03fe047c45094e91439232e23e950913a9223e1fb870f0e421ff44478a7108ce28c4b508ba7113e10fc88e488f8cea1b743618a7521be072c4da94688583073416086750e1e1c843fe87170f06260a160c2c1089611d411b81cd2aa21c7438787b1001608d400c8a3d143a1014b9a888e914308ec11a92e2875f1a9452941cd94ee271c23381cd1462228446583af14e2193c50843af94ee0ebc32b85b114a90ebe2088a77046e08ec1d789e50906520436c8dc7147a05a424b83f5100e28143be935a875f19ec1d78df4919722840e68a310e1e1c843fe8a77138e002c00e89a702ba268c09388cb142219e49484a11946235e453885bf1d31232e38b870f14aa1e043bd8f2a9143271c50889c714ee07345188a4113ca232c22584110dbe227445088df11323ad44d389a3024e57a40e14eb594621044a2a8a3d24ea11fc1b39320948310442338a11113e23d450b4a11abc2297a465ca5f0822267c4f28483290228f424b8bb9119637cc50e48cb88ce232c44f88f509420cc4bb097689197297c36084670e3a1c3c11c8235040202bc50841cd839a11d44cf89e5090629dc4e384670472004c00e83571196269c0d0978102de435c6cb88f3269612842018a3c9197267c4f28a770db2120c16083f708463ae46e341cd938e287446581cd134e107453b84672afa27944d1871d0e2e1c3c00982350f623ad4057914f14d229042d8850514a93ad64e38a1d069a12a447a889f11ee226447c88811196119c0fd849d0dbe16c452a91372ed9232e1a6846714be37dc0608d491146110446590350591073653b81cd0e0216c41d7865714a90ebe53b87170026453c53495491081073636f87170e1e1c8411d82351ede19ec3fd83af0896212c40b8eb5084607341d94f6f8dbe5ea275cc17914790b0611d8235058139be005801d09d259cc73783a902b93ad611b823b046a108c891844b05830eb40a99624857f3dbc76282c11d6a0afc75c42bd857a482abd6c6d523715c6632d880b1061267e0f9899eaa5f119ca974dd7892a08dc11d819b1bad584647d88f10de12756241847f13a956b608f90dea6e302ec0fd4a2f8cbe54924dfc83128e612a24d1c9a70cb629da4cfc49d177126464cf89911345267e4cf89bf145d4d6e25294731065494e11f900ea32b1b54ad651538aaa157c3024f639e9e3d8a81ac7a714bd397e7698e2904ee3b3a713c27f1cbd265ec108997206a09dc73f4c15940a286638b870f046e08d43c191d0932f0a241398e709323265c097899094231ebc17649bf824e26fa507d153301127aebdf8c151f1609dc7bc49cf81ca041a4dac717002646524cfc129025626d24cac6bd0ad24f3a447c0d11d750d6e4ca82370016004c11a8019133e27ac50783f706b6034475a8eb726e209dc9298e27139e2864047435b932a267c50783f713d6002c11c801300320ee4c078a1106a2) (q (ReplayFast.packedGroup 6 0x3dfc14882791ca64b547c8422d8e964f22099c2990506394c7c8803f264902d6be68f5a804f009c2a8805fa7363fe2025c51f24f1009e60f8fe71fba04cc7db804b183e3f9c6ae8fa5016a3f440998fb702fa3f7402f8e531e62009c6e58dcf0e5a0a441168f9100aa3c541be887110de05a48c388bd03be091c1318379077210b425c8ff8845b307c7f3805f1ca60a4405a8fd102663edc7988fdd037614cc8a081df0a7a2ada0bec7550e9e3e447f88075225504ce60f91b11fcd02d67ee8c1f1fce447460f8fe71e623f7402f8e531aba3e9405a804b9efe012c9ee8d9a816b0fdc02b87530a0606ec29980271b96373c3968291011221c44378ff9230e474c25c82471c3e488c1bc8f4f06fa3e441ee842a80bf3f746ae8fa5183e3f9c798803f23ea3dfc396920b23fa3f443a9882b1f6e3fe492e84b9121a243c489888b230e492c461805f1eb6073c97b84311f220ee413c928880bf00cc116810d00be06c4307817d25f60ee404d842b06f2092409982b5016a07e40688ec8a4bb307c7f38753007e488c7ad8555271d49268ae8f90a3fb00fc2a191fca41700fc60f8fe70a3e149c7e891fd80d2024a8facc1f1c1a3f9a10fc0f5043e5dba706cfdd223a130c6cdc8251fe9357660f8fe71c1a3dfc3e78ff11b361d2c6ae51cd8a7a0eda706ce0d1e1e307c8e68e53013e3e447f381030f9e3b247f880a12ac547367f389b11b35383670681010aaa394a8e0c7d11fcd383660f8fe701fe38347645129a2ba3f42706d2b11b371f447f541efa6fa1db40f74d65a7a6351e07e8ec89a7701e49528077186f1d9c9204c1f8aa61e224cacdcd19424eb47db4969a51a3fd22f9d3b71fb915e6031936c83df1f3c7f8409f813e3f440f78e5300d237cc7f891830f9e3f9a1e1c1011e1d07be0f78fe7013e3f4408093b51e1d07be04f8fd10fa207bc3e78feb05e234ec7f84287a54a3f420f7c2731ad622f46a3409f84e6018404f828703de394c29285291f863f749e98ec91ace3fc493587cd117e3fac8c385f3279a3fd20f7c2870a3e027c3af806104e60f0c7e180370e6e14847ee92491f6e07bc45f918727425f2435893c51d923fac15a8ff50b32307c5d741ef84c207bc9ce82f11e1e3d6c03192fd23990f0e04f873d050e147c030827313624f4c7f58ec9048a22d445e926b23963fc2143c09f0ebe018413983c31ca60a1c7e189b127a63fac7648245116a22f48fa4287813e0f0c72985610a0609cc1438995232e3eda1e1c3c302063b221e1c029013e09cc9e98fc30e6e0f0c45a89012f92473c70d8feb056a366a1e1c75f00c222f413081ef05e23c3c05080f7225201ac93b409f9fce30dc1e18e530206027a1e1cfe7186e1f3c1398dcb1b9e25a495b88b511721f4445e91d3120e3fac70690ad23f626c436b8fc3078615e46a74c379fce1d7c139851f0a56148c7298fc312d200fc04992b700c622d478788bd03dd25a67f38ec9013e147c29585230a4e394c7e18fdd0072164c04997f1118a4fd436584790bea12aa04fcec90e5a1d7c03082731b96373c61b8e530052351c45e89691ad63c3c17880a101ea01ac7ad9331013e02226a3c0290e5a22d41a791ce986f1cb41398c37116a24043e88feb13623f0c01b86b11a9e091c15a85d10fea49a47fa4c37917a4e8c7068f0e932b265479880fb271622d445c8fdd23a6241c8fd8d4f0c1617440e88686932b1d7c0308d65117e24341318d4723f50a1e7e88273050e49247ee86158c863d3c61b42879eb61cdc1398dcb1b9e3edc4af925d077e22fc3159143230e184c30a8d4f1c36604c1438994a36320ac7ee5137897244dc787931d1fe23f0c7ee851f1fa24b7448693472286461c15a88ff1d6a3cc41bc91fca26f0c4c1b051239c661ac47c8864f116a474c8fd511d90563eda88dc06b00de3d3a876c0a50b1645fa2cdc1f10dc6170c2cd91188bcf163c2c385e68d0700ac97446238d66188c37b86828c8b00ac2978644a17f14bca045035801200140d24ff3aa3624b4b944c418da61b446204fb388ce46ca77dc6e31df53e3623388f311ea435c44f90bf036207fa531c6bf14c53dbe0f995fa9d2f14a474b4f0b866e470277dc18f2db13b9602a95749ab700ec6ad4ee18cda534275cc4712d151c36245870c94eb1b0c53a4e118ac6384275ac7372f5539be39d921e9ccf1eac9cf4df38a924c3204fc273013d375e24290ec9af358b488d4c5989263b92181c48506050f4624283d0982b4c54b024af988ee399a53bc463255529c6205943e94bf102cab54a558dae524a17cc48505f1294e373974094831b8cbab884a946f0394abc8d55037e3632518c4112f2127560a69554899f133c62589d51732194c5188c35090635546224a31899e312c4ea8b990d6e312435d8b391c062af462288ad81ca5964a2944cf93aa2e6435d8b390d6e31243468691099e30d47018abd0dc6124462280e50cce1bcc6aa8957090e452461585ad102a3162267c9d51732120c35b8c490b861a3434886e3188a355407294870c9222bc45690d710ce238c47985a90a0618f4a348807102a05a46158405099d288e42991ba93ab1adc6248a050d762ce44ea8c3508e6123cbb549d58d6e312450297710d762ce424e86e713aa2af4b8193ff1423564ca7149d58d762ce435b8c4906ae1b9cbcf896311fa) (ReplayFast.packedGroup 6 0x1d641788ff126a23fac0188ec92a8a4ed41e18fa4813703647bf80271f220a0402a80251f8600ac6e6895f1c324a247ad82f10772026c4898877194204540448fdd1e6206ac023811111763fd439992970ba2058c1ca83a701d2043e06c8f7f004e3e44140805503b21574a0540e980d6087c078409b804e3e44140928907760ee470c82f112be3d6c06c8f7f23f642b4305809b1fd64d4417f940712dd026e36b8055004a3f0c015822f1b96373c39797b323aa16fc35e8569013623ac438913f1942187204dc5690dae3d6c11a80251f86131c6e58dcf0b7e136c35e88eb227e18747188f31021e011c42c809b01d2003478740d9804e3e441408055004a3f0c0158dcb1b9e1cdc0ba80d910e221bc8a19187117a474c70d8d4f0d62091c9e286bd06f60dfc11693b51fa2386494491fb215a0a841de85bf0dae15a4476422d9fea1cec15a80251f86386c2bb8d4f23a622f40138f910e6e08bc2638dcb1b9e3c3c0ec929d1fd600c415c87a11d9223148c18fd10ebe38648fd885705f616fc47787dc821f1704087869c83b33e447f882ff277103660138f9100aa00947e1817501b23cc4140802b19423f740128fc30e6e15740ec8247278a0de47fa8baf0bee20020ecc8b9120e4dbc70d4175804a3f0c28f852f00be3f7208ac5252fb1009e0128fc3004e3cc4a968e5302ea3dfc0ec8fa525723c3c02881151f6e239c06c411582ea3dfc08a952d1ca6009c7989287048a4edc9468f5b120a3f747fa810d228e04e20ecc1751efe54b472980251f86009c798810105123c3c9da8fd10a4a25ec4b44175aa5a394c6e681751f4a040c0808ec91e1e010c9d54175aa5a394c95c95451a8e3c3a08ad52d1ca6009c79881b9035a3edc9438f5a804f009c3b380251f8605d472981150aba151c7ee8fd11e9e015c943958f1f6e08b485f91a51fe904562f981751ca600947e180270c1637fc7e885250ece49347f582371b9a3d3c94380712b1e3edc8ab8115045a06fc7bf8f0f005e07620bac0270c1638442b081751fba4b3c7a74027804e4f2c7bf826b1ca6158496a426b804a3f0c01b92871eb6014c12289051212251c43b93b7251a3f747fa852f036a1754044866b05121ba47d28ff90972214a122c0251f864edc9468fdd1c2e3fd2013c0270f1104567db822d22521d9c0128fc3005614940808fa5062a03e47f887851efe4b7439d890d2b463fd2013c0270a8e3f42013c0271ca63edc3b38503022a5e2c8d3958f04d63c3c7ad9507036615740f2864315aa2a9c0758b00822b009c72980570a3e3edc0128fc31b9a08b408a806d25723d7c8ab8fa51fe23dfc3ab850b020624347649143230e3afa08ac1151e1d08b66e6828d05263dfc7d28047271a5ab4188839521f104560138e5300ae147c7db80251f8615747ee81150a0e2434489914310ee385c50a8ff527be3dfa08ac5a51fe20c540808fa4804f158401d9324804b009472981151fce009c91f8f90804f009c08a8fe70aae3f740128e530ab608b47e8825b00c21d7c9678f5b1e9e15e49938f0f1fe20bfc04b85a503aa14347db8913077e5f4208ac0251ca6155408a422d804a394c4c58543022a3f9a012c22d1fce0a1c7ad80251fa201cc8c54025804e08b47f382451efe4f2c7db8dcd00920a1c7ad93b31f220a0408885571fba06fc11a852906fa3c3c035955b001a3b2405480251e2e0f14437860b117a4a241dc81a9044217ec2a993da86fb09147bf822d1fce37340138049050e3d6c9d98f910aae3f7429493cb1f6e0a044c78d671fe10a1e013822d1fce155c7ee82451efe4f2c7db8dcd02d20a1c7e8898d1f22455c0368d3a850f009c1168fe70aae09147bf93cb1fba3edc2a0930f10523fd2122c22d1fce0a1c1168fe7048a09dc61b8f90848b009c1168fe70aae3f742948057005209147c8837d1eb606d4044887110de461c8e992230eae3fc41c18d651e1d0e0e95c83231f4a4d44be48fea86fb09147c88027045a3f9c2ab8fdd250e3edc1be8ff50aa64c3a122c027045a3f9c2ab8fdd0a520e0c014873d009237344f7875f1eb64f4c2a9859d0b0e3b2427f8feb0bf61cc412282c3005e22d417081ab117a0ee407e8e191e1e0bc411080f08707009c1168fe70e7a01242a984fc86fb1cd40148a1507060a3445b422d804e04541be81150a3e009c2a885930b223f747648feb045a3dfc148802f035606d41ce8f5a86fb357c7fa882506f90e76088804909d2164c2c790ef237d0df62a88fdc845b009c3a593c91f6e46c42a8811483b3556c7644133852e44ac7d24115804e4c3c7fa8827004e4c3c7fa81151efe4f6c2fa8248822b3edc1168e53022a3e44099852b225104ce0998c3a822b009c9878ff5022a07641244115804e4c3c7fa8115049320947ee4115849208b47298027009237342fa919309fe1c1c08a852b1fa218a428d4115804e01242fa948d1fd6464c1168e5300aa1d540998dcd156e0df42c985870b1e04547648623048a3f4445a933102223d6a124c22d1ca604cc013801104923f440398f5b073a0df47ee439d8a6606d455b437d809217d4887919302be0e742c9858f041d092600880550eaa00a40998027261e3fd4394852b156e0924787806b1eb606d49988fdd116a5014887424981fa3b242c985b4845b009c0ea80968267009c0998fb7045a)))) (q (q (ReplayFast.packedGroup 6 0x364729809d00023f9c0128fc300a2489479888251fea027c7d2890910ee218c07e93e71d9206fc0da80411f6e3d6c7fc93dd228212e47bf8c1b1f21045684a91ae813f027c7c880011fce1f3c7f8876d022a3fac3c7811d06461f2208ec0d90786394a08ac0012381027e04f8f7f01b2394c0008fe70fa23fac08181011d923c3c02182e30b32485a06cc05f00023f9c06c8fa5022a3e4404f8f7f0abe383208ac0d91f4a017c0008fe71b9a1f3c3e88ff11fd63fe43c7855f1fba20947fa87411ae61f843d780f98b2a438a06cc09d00be00047f380251f86157c2a48fdd1fa220ac4128fb71fea3fe425c84c306c63dfc15a913722450276000877d1fcd026e0008fe70eaa492202fc09b1ca6017c0008fe7004a3f0c015914326de354a02fc09b1ca600047f38dcd117e243404e8fa500be0a6414282911f6e3e447bf915d1fa203e47f8813301b2003c002947d27624fac6c840f99b9a4b74787831300da4bf4137405f813a3e9445f88710136394c0128fc300023f9c395805f1fba0f3c412882b1fa23fd47db8ff902fa12e402a93e7120606ac0da8f311eb60e948a0842d1f220ee4131405580aa014c7c891411eb503660008fe705e20c546b58f90813b243443880251f86026c72980011fce0a5c3e781011fe23c3ca068fd1079e015c3a98fdd0a164f9c30581ab0d121c047fc409b804a3f0c0008fe70e56131c06c8f9100ce04547e8875301f2026c7d2811d13f64b5c798803502ea24343e78ff126821db47af8ff91d924a141368f0f0e02016c04e850b0c161a0434485d129c6076c0e884e5165a4e5c4848121183905d60128fc3023a03647c8806725ae3cc404d8fa501f200047f3872b2286461c70a8ff502ea3edc0ed84c3156e14247bf417580ce00047f38dcd23863dfc01e874903dd047604d8fa51fba047407c80011fce045430a938f2239026e0008fe701b23e4498e809b1fba20ac7db8ff90972214c36f884f0a2e0f64a60409b804a3f0c0008fe701b23e4498e8ff101f21f2c7f593a51efe019c96b8f3112f63fd493c809b1f6d03e60008fe702ea3dfc1478fb701f203647c880011fce05d47bf828f1f6e4b5479881151fa21d4c0128fc311fe24048e99223232e3d6a0bac0d9274a3e4208ec0011fce00947e18039007600f47648f311efe175c15e411581b24922087c373023903e693c8fdc81b303647bf80011fce03e41418fb709863fd493c824881f303647bf80011fce03e47f58ded0e8a3e943e78ff10f1e043c78780ff1d920b8c3d9410f81b2591c7bf40f981b23dfc01e80011fce00947e187d11f4a15ec04b95b91fa2024c78780f9228600c476482d9118a5cc49b4825081f3018445f890d1c32039c94040d980023f9c13c8c3a813700047f380251f86470c45c890712c9009e0e88a0c80030004a968e52800300947e180010a5e17ca000c0271f2200947e185f30002026c79880d927ee3dfa06cc0550e6e09dc481409b800217cc04d8fb7004e3e449e58f7f259a03649a78fea81b3027c7d28277004a3f0c39b864900aa00ac6e68ff50baa385c3228e33120224240d581b5056a0b0c45e88631eb63b24123811100820de40ae816306ba081410382f106320c3c2ff825f08be17141dc9416800317cc04d8fb7004e3e4402a80251f8603647f5872f021e3e9400080f927961c3c39d8f7f1fea09dc2ea8e170c8a38cc48081b5058622f47ad8ec92ab60762087c5f301363edc0138f9100aa00947e1827d013e240c7bf93cb1e6103e67f880d91fd61e340128fc30e5e009c7c887590be6026c7db8055005608bc2638dcb1b9e00049e58f7f04ee03e47fa85d51c2e19147198901121206d445e885710c6098413187db048e0bf442e88e12dc103e604d8fb7000259f41d2968e8003026c7db8ff101b23fac3c680251f861cbc0138f910eb217cc02a822f098e3cc4481940104ee24047bf88570fb200047fa83a32d1d00060138f910be600947e180d91fd61cbc79894011202474c02a890304ee3dfcaa28ec9121221dc07e8f0f276a3f448fd911b120a451c32487ed0c0a0004b568007280e03ca000d5451d92009c7c880251f8600ac2f981bb01fa3c3c2eb809b1f6e0de44ca800081b317cc324809b1f6e009c7c880251f86036413b827d1efe3e949e58a1b2f820b6c7988ec906f20e8c2eb81bb1fea181470a8905228e000600080bb27522b2206ccff10be6026c7db80271f2201540128fc301b23dfc9e58f3112064bc4399886f1fea22f41d18ee52f823e9206cc0271f223fc43ac85f301363edc02a80251f8600ac6e6809f0e6e3e944818f3101b23b2407e8f0f276a1e4c7e889ef1eb6072c07c82b5239e22d48e9811481f301ac1ae836305e20c5c259826108be230441b89112f5d036616f804106c616641ae9217091a552c06a409b804e3e4402a80251f8600ac6e58dcf050203647bf80f9013622fc460914310ea244465080891fba06ac0dc81b31e623d6c088854b11763f447fa91fb215a1ccc36b91d5252e15a435e85d3107d03e606c8f7f004a3f0c28f85251fa21d9407c409b804e3e441408055004a3f0c015809b120224248e98877194202247ee81ab0366043c7ad854b1fa204568fd860b22cd026e04d8fd1022a46047ad411581363f4406c8f7f004e3e441408055004a3f0c1df939d04be) (q (ReplayFast.packedGroup 6 0x15f42bf87a7015e433450f471d9b6a36e49528dc28e2f17dc4e4464586ae55fa2d1c9c914e619144d445458b6229842a283570b461b842d884c70bee272424e86c7235e43843878a1f2a7e02fc3d384770b0228cc492841111fa2334afe844108ca128a387c6c708f2433417f84aa8b47168c4f346b189e2202234ec19b102a5c32347c7f51d31191626384cd0d7e04a4bfc963e8c530c8c1fa462386da108c8ff461589aa24f430d4611927257722d5c6790e0515165258a6b0b6229848d687b90b46131c26484cb0a8a1b0405e857f123a45242d580dd1c12279a2a2c8510b4618444d694bf098e13242a885452125184615c89c88bef131c26595e10d8250d22fac4c909961b6c8b8821a8be752fc4de45a38bea29e42f985a3099216c45308a6b2a3205b48dd8a3e8beb168c26484cb02de29ac0728d708be7214452585a3083a29ac2f2c6db01ca174e1ab95788b4726a453585a30db607b426684c9099603942d48929125e21e44598445290d168e36d85d30b4629ca2f1c8150c85175626484cb295a169a2d1c6c30dbe168c2d8870314c22144525835709061754abf89c88bab53548b0923b198a29aa2d1c67f135219cc33c85a314f219242d28a730ba71af42d88a608b4b1b642ce8943116607b426a84451b05168e33985a30db61b6453245a3927a192453c859d899a13240b7861a8af71b94a3445798106104c0e3455788de47e22a5c5e30d1e17922a1c76f12a1150641c832e8783039c24086d3078246d48628439294a255a28dc235045514368458ea50502413a284c0e5042e141e454945289b724b44474301890a097419d830089ab132c2668878898754b47254453880a102c1ff8adc87b30184290927b24e2353a1e7c0412d9a057a1e2c6e1048a46ba0bec03702f90f0e1a78975118e22043be80832a2a107ca3682c305390ef67408281206d0eee13b828d20810eb6308860d1ecd0e7e1cf8e8704ee404a1cfc275050239721cecfff051a40e21c1c02102ba058c061905486ff011cb56437d88f2083a1bdc2a7065d0d6e2299104862f3d9c7b5860d1ed10c463a087910399002e0058a4085ff002caad42fd8016561a17dc00b2ead0bbe005979885c7002cafa42db80165fda15ec00b1bcd0ae600595b6850f002c26a400d80160032137c00b28cd09b6005941084d7002c9ff426180164fe212fc00b15f1092600591e6848f002c9a2424580164c0211dc00b24dd08e600592e4846f002c927423580164852117c00b233508b6005915a843f002c8ac420780163dd20f7c00b1bb507660058966839b002c3914021801600820becd4f0e6e4e220bacf8304ee390a099c69f235d002e502800b1431048669c827d05123c4a08ec80b000103663e180eb07825b72068d1b921b242f205ace652086406c13b8e90813f3fa413c8f9280ff09d4827401da116410c13c901a8033412481182771d41004e23a934a80170cc40058a49002600644e381cd073e119c35d97bb2b82279200cc00b0026126c0f88bb908f20d8a009c00b0662004c00c801d208e29f45128a49075a279200ec00b06be2894524823b039a43340f89273003a1f0c534400b8e3a1c5c38787210922002c2388359133e28942d189e501c601fa005c00b14fa0cc438e870f002600643d88a1d013e27941ad8a3d090e03cc11a8a691bb2039477c409f83e608e499d847301ba61044e3405f863646b2005c05f10a2374400584710471002e4e3800b0032287406889f2813b4cec06e95588137126c3fd407f9ade2ee202fc47303e208e202bc5c30cda190202acf11300e3b2a025d3fd008e1812018d2d10f350096125937e800300947e180011fce00c428f85230a623f44729804b22ba15ec4d1404b80023f9c0128fc3006214c472985231fa2012c2bd8f7e8097012c7db80310a3e00947e180011fce148c7e8809b0a62394c034852d1fba45747c892d71e62470c45a88bd273a02d2025c0011fce00947e180310a62394c296804b1fb900c604f8fa5004a3f0c06c8e53005602746e680311fa2015c03f808903563fe402a81211f6d015606c8e5300623f4402b809d004a3f0c015807f011206ac0008fe70ea6047448091d31c3e182c02f856500aa16c434297d9104e3cc42fb8ff4824312e49a3843326920d8208ec0011fce036472980251f8600ac6a9857700ab036401880250002017c02a856480ff00047f38031004a036402f85651f86394c01588712286354c2bb8055a7e63fe2018c09f1f4a00047f3817d00be15147ee80251f860364729802b013a00047f38031117e23048a188752f9e20ac3318fb700aa0222018c05f0a8a3f740008fe7013a036472988251fea01fc787806f006204747648f17035606fc0da81bb1f6e3d6c7988055074a45040888f911ad6098c17883b901ea03dc8cc8007044218d40b192431009047604f8fa501b2394c0008fe71c5e4a8cbed8f908063027c7d280251f860364729802b00023f9c43891432f9e354c2e8857718e63fac01887cb1d924d947f8407f80be15147ee80011fce02740128fc301b2394c01588251fea01449128f31023a5f3c6a985d10aee0484438918710563edc6398feb00621e9c764807f00824f747bf412181b2394c04e80011fce00947e18051244a3cc407e93e71d9206ac0df81b500823edc1778f5a823b) (ReplayFast.packedGroup 6 0x29845398a6b094a127c2f985d4894b29ac52584c7094a609c50089e6894b292c10c89a9094a288c51f44a588fe5e5c38f84a5146611940ac8a1e8877110c21d89c8898f0fdc2028411083a28fc519964f135110ee3aa8a4b098e13243ac89e70daa186c21d8dbf1b6a36e42028411083a14fc51f8a331352457424b97fc8eb31d545259827135210743ab843a8eab127c26384c90b46186c4f385d5304e49dc3ac862f0eaa3eea3acc4cd099636ec9b087578da629aa3aac2190aa21a2a2d1c4c7099236fc6da8db90a7e168c3bd8a568e670bfc8d7472d8cde180a221c44314f117ce07285f310ce25743794729893a2054afc464d90a6212a30fd5932279186e26684cb03da1b549b045f38992132c2d2c6d30b51110e4e484430b4a086426384cd14c229fc36886b90be6047c0a68a732ae6177a2f9c21914fe1ae436884c7099617cc3768959123e15fc05f8a1f08f208222f9c21914fe1ae436884c7099602bc2f945a588861694109861b1c061d5452545a58c36279cb8185a529c5186e2c786d10c36279c53993690d6e433c5198a1f08d2187c51f864d14960d2cba8464dae061adc36684c7099a132426593292276047c0628a6b0bbe08ec4989021229203742d4461f8d6e1324265950f14d60374c2285a88c37163c53986b703da1b4430d84450dda255c86b948714d5186e35b86d1099a132c9b04615893208d411145a5818a08ec93b44438b4a26a221ec411141110ee26684cb0dde110c4ab843d0876221a2d2c5a502de14d44f34443899a132c17a8443088a4d822f9c6ef308e15fa2eac9e71496169e373854a8b4b163c26484cd0da2186c89f895b0de5163e10c8a7e8afb081c964454b88e6123c15e4545891e04cc994453582d249da1e6c25d079913e609585348433163c10c85d109f215142d2854b138218542d3454b8baa163c10c85d109f215148d696d30f72201c2a5857d0be61856a4286868be7163c8d687b90baa5b4c403854b0b4a26f22bec5a50afa17ca2eac5a50afa08642a286490b4e1934a5f89ba8b4f16942be84f9297e27022d2c5a509f229e22d2c5a70baa1b6410c86bf0b1e131c26684c92da6201c30c893d126616944d485df299e04bc51945d58c9e08622d3c2190a8a169c4ec864f0ba9169e10c858f0c9a169c2eac58f1c12037410c84c909965ed40b48d6d0d7e131c26696d3100e187c49e89330bbe04a409789a1299e28b22d3d1ad2da61ee4403854b13b915f6428858e843308645258a730d8613e436f91ad2da621443dc88070e0619245358a790a97133426484cb0dae169c4a086188a6f1bdc3639329284a07c48d690ed0bd113e62a58a6109f219b4539861509f2192426384cd0d7a14dc49b85df023e51042be89c88a6f1cb430a84f90cea192426384cb1232248c29b857f015e02f4a1289928a9713e433685450a9619d4528877b134a021404b87891c99152e2a5857d126e246427c86750c92151452b8537135115f635f84f90cea192426384cd0bbe04a44d4454b939218543629329023e509405782b909f219d43248545098e13342ea85df0a961a344f38a5713521fd429b857d1466245419890d721a646e451f45d59262452430a82b914d6279c36d85d48c2b086452282190c2a275c27c871da4ee18c438092828c2b086427c86490cea266c2a28a430dba1b6c26484cb0e52245486b91492372169c51c87b90fe113e627c858f8432292a27cc4c70a8a13e42bb872d10a23f7c7e2943904e213ec7f4803f0a66395227cc8510dba15142638fdf1f8a1c0ca1c858f09f2464c52d87471e6617647fb45f7899a132430a45a3898e132438e45358fea152a10cc2190a6a29822ceca291331086610c872d0cae19a44d48a79304e1d5a10cc219219e287c1a6859d123623f42d18da51351168e2ce891b11fa08648678a1f069a1194a6a9703146610448eb84a3144e120c13589e68b3b1ca439642198bee05a426684c90f0a1d642ce85a30cea279c53c84830db21ccc10c47858e5a1dec36f85450eae12743b287848eb31cb43bd86df0a8a12743b287588f0b131c2649099211e1cf43b087808ecb4ceca068a528eb3131c2648fc71f763f243b091e28b3b19ec336859c8eaf279c3aac4830be917de2fb841b140d17de93b85f70e5a27244f384670eaa285a2fbd2770e5a1b1486789e70906287c232875714664da492d89a9023e10742fb4757a19e287c396927713ce120c20894d70eab23e448c87288e9f195c7e3474b8dbe1cde36297de8e53131c264872880af1b7402b4735843e008427b86008e67059c30d45f593ce17d453547318c7e1dbc1db42ef88f2433406184ab01920bba2fac0e50be91cbe3fa8fda8e2f201c30c4537898e132404285368b3b26a453c859d13cd17de042889a8afb021426384c9021614dc48b887e8a6b1cb426384c90ef615f44d4841d0cd214d448d88fd2c7915f639685f70e2e1dec24194d5146610442be8a7322c2287c3d3834d29ae557c3eb457d8ef6131c26486bd0cc215f429a891712411cb62a28a568b3b1b642ce81672f011ca63bd85348bef279c2fb84c713921ca42be86bd14e61cb450f87a7017e1602396c6e108f2127415e47298bee27244f3854514ae1c8c50f87a7069a247c4b995ca8e471b1c23c90cd018612ac0648721893a0b8a2bec4c70996))) (q (ReplayFast.packedGroup 6 0x25bc1354993878234b24c7c6c50df21aca4c6c0650351262e01f81e692f75fc490349738dc2123442896bd2fde573c04c496f88f251924b4d70304d5259e396913c92cb21041bb48b58daa22d24afc3592ffd03e61ac82a708e2123406981f326c6510c889845f04d657cc2db8009019a553c1bb88030fd203e2454d0c5115232a24a1c49d0dce28421efc77d082a20d2160c4b907be0b02488cf85286e3eba424d37b0b3d0f4612e830507a21ee44038848917b0a64b37485ba6ce216cb2142d7859a0b5c22f479388e21e4c069485b8e7e37aa3c9d27702fe123c373962d267656340f981550f262354ac9845f2f86505c16288418e261c64c15415582920324be140d384b6034c1988357069e343ca2d8c8681a72c340aa8d0f01a62fcc20e848310ee12a2069c1551a1e096c58680d310820374bee4841883a22f4aac415584b6034c0aa8bf3235a214429b87b928862e0c6968c8701ca1b6c05d871f9afa2b144e7415590a25b02069c71f195e0554240849f01a62c3412d8d2d01ce21045c18467094e23e4440885b0b62346a420d0cf29411c7e657825b01a634b407387c3161a244442041559a1e096c0aa8caf17e6038c428858e82ab096c0698b0d1c1203746578d2d0b621f0c4888d1a81a7034c687835701a6343c0aa8bf3161a250c2418d252afe2e0c38f8c87017e25466ec8d2c8e3f07c4241895119e243fc66b88770e3d254648d80d092872fcc65780e3083a55e448dc6db1a5905560698d0f06ae2c340698d0f1a4a05544a18b8282ab096c5868d2501a6343c3678caf05de5f74643815501ba02fc66b840f11051b3e3ac8b8309024cec93b870f190e02fc92a88f911021b3a069cd2501a62fcc12d91ad0f7214dc5c1891b12930d54625491b817a34b4072891b086a3762367d6411a5910e643d887d0d9e227c21c8d7481a7349412d81f30572123c70497b5170602f442896d31d96035c05080d308e2516c81a83db097d251e23a889a92874864af049418f3a5652177c6c705dd216e04281088eaf1d5c27f40a5814a216a382c0a50e09000e052800290c302944304855814a215249ec0a51291215e0528856927313c4302493788f21e82498c77b106524862468471054e4ad47c3491b8db6534a48ac6db01ca534a488c0850ef656c2487c5530bfd240e19587b928c123be0da8f5c919b1c047de425b919a096c3aa43c186ae1f0c1e048ed867e1204150925f29ad23ae0dc90c091cf569c87f81a491c308bca0348cd84b62c344f68d0e84b7096c69b48bf8ffe3f6a45bc4e90d125df244dd53523d9096e12d8b0d0dce22fc33388b719ae007c5c1854b113522debcf895d12ea123c0f988b7190e0f0c62548b7854e0d6490088b7283522fe12d8b0d195e0d0cbcf895d11024cec06e8109117b020c62548bb99ae312c2398c87247208fc7b887fb1f0122deb4e8c4a9137335c3ff8d330d0a1cba12dc25b11362c2c6868bf1047a3354241871f11e6435ca438d2a916b1b4c5f3489b84b62c345f98d0f0daa120c1ab8a371a59221e241834b24aa21de47990d710eb521c696486f94f640bc07f96dc84b7096c69b47fb89723dca12dc7fb04b62c3242ecb83190e1aec6be80e51a59216658286851f3520fe5c18caf190e2284696425b98960d54041979f083e1df44ae88c712ea0f0c14d87d5190e096c3dc89ca8ff72c345f98caf0fc360dc8ca47dd86da5c1a3edd4c504d201c48104537a882509436381f10dbe46b4b698851297e43b429b94b30d651f66194977f0e191ece24c97dd235e05fc11a47a18d8e508425580410f35055623b94210d8e496c0aa879b2a7e305498d479b892a0f1405092048f2758aca5c80a1047503ae36d87c301d646dc8b7946087fb0ff48dc47578012173a2fbc6851fbd1756238934b084208bc12695648b3b10744ce40d9868203622c7c0f71e21150e91c8f7089ab5cdc6fc44cd8ef61bd2265c5c52d1d13263b492de814b132c26480a50b1e1334329854314ca168c99d84d48a87133432484d50baa1a742c78667093a150c05286bb0992132c2fb86d322be1bc406e8963237a23f42ce899a8bef163c266866709aa1274a8489a08bab163c26684d5093a17522fac76f0f2514fe17d853e8b4703748af44d589aa279a2a1c4d513ce17d42c78dfb0a8617d493b81691bf602942c786bb03d629e42d186d10bed17d62c789a90cce13362c78757014a163c35d81eb099a132c2d1936089ab084c26a84450be9135605281eb0b1e1aec36a84d51d4d1756a8485d48f27453c28e879180de4c7a3c7c46702f21b646e3478d892e203c427478586ce0ffc5d344c7a80e170c373931f098e19023acc4812d8d086609384172219029610c80a514fd1d5642983808e67123c372873327f508ae372822d045517ce88b89a6814b02944e4443b88c65eda052c43b014a17ca396c0c5019600822f9c65d14e5029621d80a50a87194c53c40a58be61924396911909e2150c0c681830042170c36581f10dc61acc05294e28e5b199452b4543a2320534371926528d2150c0ef46b18d96066411682070d61186e98f857b00de02a411a80f48be7199c4d445d58cce19744d244a5a27a0bfc99444438d96170c396443b843229fc22189c9094a10ea29fc6e30b861274116940704565c34263c6470cde5032252c6b70d72) (q (ReplayFast.packedGroup 6 0x288c694878519d52ade4298ab6990f1ba451f8ad5190e19bc34e85c31942326c3698cd510a64cec06e8ab701b6312cb914cd5925e23f421d8b64990f328451f8c86996720541f84c87990e2e02650ca3f16b9169628185a4993728fc5bd4c87882219745044c4b8f72140c2d74c3fa18a30de4b188fd183f1044b1e4c1d8d7621ba60dcbd5176e5a8458c4bf388c63312522d0c5148a1bc25f8c6bb16dd2f9e2918fd297732e4cbdc8c3e974f038c64d4b0ba40e2be606689fa8e6306243728731248d2b5637485b8958b18c493b40438086483255bd513085a114c7dc4aa7aa262d7a53fc4f10ac929f60c1818d134a2354b774a7994f229f4291982294fb3f242988e4894f33eec7df852b1c8d29ce0fa965c94d700fc02481de93f727ec063802094d33c1407e8ec094cb362494a82ab05d52986153929a94b7120cb5a4a5788f20b1c46a81490421294e40c8fb494a3214c7ef4a4b8e0e1c2c3848377238d292636a96d694731e5451bc0a90ae9114e51c8453146d291636a865d17c9290e6c4884c9473114c51c4a41833a06540104a3fa19e28f637485b6947310742088ada943b3d7c50e4a3795ce105c6594a33a452330a516c40b184928965129118944f1a849ca4443901248742214a25a8fe0f2250fc459251d28761b683f48f571eb43d581cc93f727ec0104849a8de212250dd6ad26f6159245ec8bd0a1928663d684eb2b8d2856bc186f29423157c2a8804c8a37126428d4a0da6f64e642ff4a078de653d40854a0589ea47724fdc8d5259527ce8ae940d225d27be06189a493cf0d446c949a5831a2692163c0c3058d279632e8d0093bb063431f806903bd2766333865d15fd275e32e8d1e939301a4b6849c788aa58b446a49c18dca126487091af032608d24dec65d17a904ee33b813a937751f4a6589fe935b1ee440389fe935337bcb5749a7ac72481a4d2c1830041268e20a877d285d26860c1813d03c1267633b899c933f235422f499d80420bf4a6d49278a2218fa38fc6d30e3e249ca51437d818602b4351837c933719746854999802200140b1499384720caa4b9c5890b6d254601d97d692933c0c2bc491b960a34c458548ed882237745d3889f087e539243ac6db10e922ee20e88b1aa7a58fa443c0e52af11e96c2385808bef2c142fb42c781920082120c7a504820b1a43bc07d014921d62328cc4859302fc3d382c890d71f0c91348698fca04642e747d792c623f4b7a47bd900a3c923d1c7f502565c123c9c7790f461f5a38fc6d301ce0f9e3e1946081a72524069411587ce1f9cb3540f982fe04f408a40d390d6343c07c8c870f262e0c05d87bd235a1ee469680d317e61b6c101c0e50e3d034e06980f9190e1ef43c98b8310d6343c1018caf299e335c42880bb12e637d4b5e86c50ffe34cc06b87f51db1080e8d687b901760a84434820317e622c46964203a99e335cb698807235a1ee4bda945502d2080c678486b8f262e0c07c8c87017621ac5f9848312a121ae06980f9190e1ef43c98b830176515499d8cf110bb037420288828f271ef406994850f2520fe25c902c8f27343c06987bd29aa335c07c8c87082212a447988f921ae22043c9886b267609ac06e9703277634923c9c7931a1d1ef669b80f9190e1ef45c186bb1afa217406e883e8f7b034c07c8d370f7a312c7018d330cba321c379895d12ea51b43d38d2526d2335c20a88ba90d30374071883fa6762fca3decd371a1e03e464380d3107e1ef45c19511113a435c434886b97e6120c43a48698f7a2e0ca88889f11ea1aec23290cb01ba5edc98f818719e11ef623287bd0dce33d4696826b19e21b4cb81847f1a4a1ae48da483f81f220fc3c9c0f9190e1e4c3dec88717e51e4e65780f9190e034c3738cf524ee4cecae98cf102d2037466b840511da576c53b46cfadce042a07cc0d301f21b3c23891ad10a25b4ca21941d09911b3e68786cf01a603e4153849b0f262e0c3de8bf3090621dcc2647bd81a603e4153849b0f262e0c3de8d2528aa5f742d88cf101ba346c2029559010e312a3dec6450f7a120c06e97dd17e51e4e0f886c729aa11e410684ab19ae117c699811f08221fd41b284a9222e5c12367cd0f01a603e465787931706119c3678bf301c6246c86d47938d9e2fcc071848129aa433466b80af08c65b2443484a68d9f49dc99d870f1706119c24086cf094e349447c85b112ea346c3bd86f51a591cbe235820085ab197439742c1900e29da07ccd3701a61e4c4358471219e2e0c35d82c1091a0a9c1ac895f19ae11ac07c8bf30daa1bc44ac895d113e25d4100978d2d4202bc08f8d3310060b944d9879d0f5a0b543eb96db0ef6511c68d40f990d603e4160cd370f26433c5c186bb195e0b044c88bf28583034c4358caf0dce56346258cf1131209742048f8305823e12435c7931a6e343c435899303e6433c5c186bb08ce34b436990c5236a258c23f88fd19e212a487f841119ad21ae4358d3693272fcc81790cf170521ae6878993195d1e4e69b80d31a4a26643c98bf310d632bc4af8cd72bee2e0c05e888f114622044e78d2c90d71b5435c886a8f27034c692899901f2034c6928999189632bc3c98b83017a1b9cac6933b19e2531412e8bb11d6d266669b86b91a1e26645f997b91a59266635c8993195e26545c195e1113e25648628d2c932b) (ReplayFast.packedGroup 6 0x1dcc44685e3831e178a4b9c5b712e6162c1744ad38cba2a944c88ad29433190c31f8a190b51306e045808d0c7e172c4fd4c0997125eb46054be78cce5c425d3c6f312b622645d389af03852f8639c96a697a31a8434f863e97931eb42d44bc78cce25225dfc6e30fe12eee2478dfb2a2610bc25d4bb98ee622340ca8642976b134c59c4bad981226445c54ba78816105c60c40918b862d3c5a38090969f00fc01d8600968f01940349468962f1aec2d24751ae7a1d440ff84352e2a521c8ca8caa8d17157c3454af3877e18aa577cf0d1f4604047284a659cda180a0cfd2512fe2067a021c80300860b9a4ebc0e314c9266e7ea8f8904fe3e6a0cfd6cd033d22f681b906f04f240421cfc1e71abe15921cec99b073e0e7203fd63b00fe0a0ca6e407f9ef209d47c5401d803a01fc141828f200d143628688bd1d220a14821407f80fe40a2313c7ab13ad098624786e503e646bc13080a90c4d2b6e1ac82a708e251c44014ac5834e38d472281bd1c952ade7d68e4b05023e22557c70726ad2a9e35784e695430a9cb1c8093007a5822549cfd505063e22532c0e5195529160fa917c927f020c49f4a2b8d722bf24dbc0e301ce2a8a49fce59127e389c72b499b873e39aa13dc27b1ce52526557899115251d1617293c905d70bac3a282e48ddb0194b14465fa3461eaa273d6b908bd0df6154837c875704ac32f89490dd902c61d580b084872f9c7f440b189ce47940588a3d15aa3744371824329b1139e8f284e7140a266c4db8fde940b03dc18c8f1093cb1b940c4851a86330c645d38bd2863303940738bac848742342bb82a708ea0ad4392824d0f5a0b9c4eb82ed018e3e0428f8dd106f2182c18c831526ba3e4c2888fd323f624348a191871c36090c7e2809f264e36024ebc47521cd06560ce819513f526de56292829283054cb3a493d944e53cc321864114e6144428789fb0f56033427695c690df49448df45a9907216a2394c7f91409160e2e1863d00e6498a273c583075728f42bb85c30ba202c41bc82b50dd2214c56a965709d23f14273866f2ce60eac7c045838dd2160c39486bb10de1a5c4b188fd10a646ec1ab975e8d2b1a54a514697948a1bca2c1c7290b061aec8628959113e5d9c057869701621ba415381f308ea4cec53080ef01da009449e46978e52119c35d8583218a258c47e951306ae048c253847f14de302a2c1c6e9147e2794153872908ce02c499d89b72a26160c4ac8963113e23f4af097b719cd160e06e86bb0de61bc434b89d71aea02f445188811246041c2c183311281279639484672a2627944b188fd222211fc2408c8e93cb544c3948467145627943794a2b8dd202c439486bb11ea227cbb380af08ea214c94180db10220d8453249e586ae129c23f84810cba3242394c0b1147e326c39489e52e7a5ee24f2cb1f0cba0d5c504859d080a2a0c3118b168e5328f405886e90e5226de24c82a703e611d499d8a612b4e03bc0768235004a033449ed5e505c91ca664d86d3016228fc1ab893d2946258c47e8729095124f61e08b4e8e530fdc202872907822d1a3f7c65d17011d4632e8b1f232a2d3a34ec6f30bbb19745bb45a99cce0bea2d2c66516e104c636985690b5102c656a8a3f016228ac09885a50bba2dbc35d90c512ae256486b889f111e5e34a8d811f2cea2f445778ca91df6336a2eecbd316d21b5435d94fd111e5e3467d811f2ce9169656a8131145602c42d285dd0d7643144ac889f111e5e3408f967519fd177651f80b116dd16960588a2b147e2da400f982715e104c651580b115aa28fc09885dd0b4a192433b86f312ae256486b889f11b6306ca438435087e1a7426996a115e51a765b58a8b0fea105cb8045a58da61a7435d90c512ae256486b9149113e5a8460d80e519525d342d28cde8d3b1b4c5b58b190d6e03948628a492e9a255c24381690dc6452455b8b5e8bbb34045e98b692d421b5444f8959294504c651580b1147e1a7409886bb218a256444f96a11a1504c651f80b114561a743698ad516d61adca51865d12ae25644ad91491266219428f933b01ba2a9c3fa89b707fe1fbc4188835100e1d44a0387b90b5a51843bc869b0ad624f42f085dd120e04c48ea469d9a022da435b96a1113e25644f286ef0fea1a5474c45a582d21a722bdc0dd0b4a15ea515c0b119851a763718ab682470cfc83340b195aa28fc05881230d7621bc34e8a2b15b643144ac8963113e23f4af090c12a3610ec08f967515423bec5e34adb8d7621bc208801f15463bec5e4847f14525d5447a8ca117c128ae35d886f145643144ac8963113e23f4b50841114da2ee2515c78517c91a7635d886f08ce2ef4862895912c6227c47e95e1218228a45dd811f176a59d45df95dd153219dc6c383f714da2e2a091cb5d16f61044b1e88f321ae573459040b1990e1aec34e90c512c623f44ac889f2bc202c456a90c1023e59d460f8a292a2632d2058cc870d3a02c435d8c3e8163321c35d869d218a256444f90c12ece258c47e895d1102255c8a486d308ce1b9456a851f267603745148adb035619dc0c48ab7016e02c45158cb70cba048c504984b083621da56dd513196e577456d4ab7902a1fc462586428f0b5a8432e97a48d3b1ba46678c8715aa2adc33b87850d3a1044675847f14525d5447a8d211943227c6ce96748f0b)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x329a1bac375111908662358218874f0e9cb0649f988ea287a4f9c64b2ec513e633184f88aaf122c2ab43c5892a0f124ddc05b01a526be031897693570d64900499f9f0e0a9c24683592cd211c4a9b4993893a375a4b9c6b72e3525562418dc69293102cb8c493d835626ba493c0ad004121be35d846705e9212635d86b916951fc615482ab0ae9000e8a380028f5b093486847738da61b545e9433389020ccc92a4753817e0cd4b20457389e20132158c57305611d460818e448e8b3dcc6fe8fa889871b8c3f888150985139e273980a8d2f19bc93144c7833620542634397805a0e5cb3445a19c0e42921ded069209209cc811427b877a0a4c13d44df891660e204fcf811b02158c04f43758ee64be41ee864285db0a4480842c59f363e2413e8e4a811f2d1c5a7808e832b0b144cf40b1a31237a4173405b81620654a21805a85bf0a5c1449028834f55540678744821f1b2427a860080b70dd456a80b1032a28f416f82ed01ee016c8678677011a022c4fd93910306069c3a8810f02821ffca968982821f172c03c83312cea043cb9e869729822574440810b015e1524a96863f003a1a7c3548848834f19dc0ea96752a5a4a9c0d3405b85da03dc16f8ad5016228f40ca860b2d0e016c7dc855f2a5a31fa02dc51f0aee12b48678f110a9215542af952d1fa63f147f4805b0e561d4c285890d2286137c8ea85d12852008cbe242ed85be02c46fd92ff27f50b7e56a851f0162065451e847105da37ec33b80f70b4201540f282d905be033453e47518cee1b8c248884b109a362438491e10ea2250490f96568ea331248a2865d215e42a441390828b4315dc15a842500aa223416c85930ea10bb656a80b1032a28f43d680f718de147c2bb82b5095a433c6e88e5500aa0b6406692730b263e044aa8fc52cea1684b9e82ed05223f7c9db8fe88f5b2b5428f80b1032a28f42bb84710dd2123c9fd84bf091e1b940f98471056a564c8d79513298a03a421793e1275e463c3a8cd8128b9191e24584250979172631b980a8b2f124400545958916468a1bac195241e02c2196c1cf039601344d242699b120cb20cac0b1032a09a451e83751bf60d6415384710b2a272c036920705d616a44ff4595832a02c41348a3d06ea0c8c4af8dfb091a0d6415384710dc620e45ec8adb018e26942ca86af09ce10941f845958c8e190433b89f286eb299c2c2848d06b211c42ca842504ce47fc1ba837315f226aa2cac359091a1614533876d054e165c3d585c9188e4b440c685948b2f0d642c28a6712be1234153847110060b9c06680c7134a311c9688257002216543578a4a8b2b1b8c41c864680870d641538471008509a60588195091a0d6423886e30b2a434c4d489f9016206541ac85950dd228f437187f1102a1f1c869848d08e23e1c4d490cf2a260ee4153860b14c2468c1348c591b2208e43d5851f17b20bacb428955240e595cb1c851109a23e3c55e862b135e3c9a2caca3d0dc602c40ca848d06b20a9c2388f870b2a165c0fb86af03ea36b44d9832b019a20e401096391a7a04046b785fd00d6191a2cbc47106b212347c38595054e165ca0d94132a6a1eb44c982e48b2f10bc7c34595854e07cc4e080cd2a6e10ba261c32307e10f4e01689b3072f1e74a8f42699f0e0d6415384711dda248462c8d912a2e50344e5426197861fd45f74195816206546fd80f715aa19dc23886e90dc612442db90cf04c212ec134973d0d2e255c4ac90d7113e0e5c1e9854918350f4ebf681df023e1d421cbc18d0306073c4fd80cd1c5909a633b85c32cea05440a081cb124e27ea130c677183e433c2488dfb09720984b9e81a70d2e255c4ac90d7113e098486786e30cee0a0442d87510116023408f973f13f50986b3a81510282267400789fa834f133c624865d1e0a305c4c8819d81ce2e420cac0b108e2069c0ca80f72dd22b5c0f986e5091e564c5dd89c72a6e12ea0cac1a7016211c41cb848b0976434c9fd86e90b6e433c56a86e30fe22054a0184c3032a1dcc1e983dd0eda191c13487c8832b098449e819d032a0334716856107c64742261c4cf178e25245da8bac872f02c49fd86e90b6e433c0d38ad508e21b8c24889bb097610bc1cb82610986165473389ff05f6203440887ad049a47444b982e90a8e165c0668a73289e5e1c0af944a8b2b20e4a01893c89871b8c2db90cf270a38b4268950b0ec21e0c126873b2cae21bca254397899e2f1c4a486f312ae435c604899106864efc5c842ed8cce2b4a134c6af2b7909862af855d09a1069e56a80b10dd212e425881a704c203dc97f86e52c5a544c134885a84c316dc25884b927f6098437188150fe20bb4895931d0eda00140ce87c917724ef4384855d187d0bb640a86e310b60fc40ce8a9284c316dc25884b90dc626ec42d84c30a9215849c28a1905b201fa0d3c6e90b6e433c05884b109720cc42388b8d01ba03dcb748ad703e61b94a939593235e544c4e380a901d238fc5f3815f142a2f9c379895d12ea05a4a8990cf08e22af40d38ba704c218c42ca800113fe0bb43dc83970faa20845294b8d89724fec2678bc712921bcc371895721ae2ed45d68b8d102a1fc4625958306512e36604899117222e3407395a0989720543864c3f84ae48ca549c56107c601fa261c55f0aba590a140cfad1f122a4c14084c2983f) (ReplayFast.packedGroup 6 0x37fe98985f69bef28f4399c6cd26521ccc1074dedaf4a544229fc4f709ea14fa6e9cad9025232b25becad90caa32ba546c66715192c5e126935e943b194c32e8b7c914b38fc2b78268867f12749a18bbf102a066c50e42a985524b2a091c1231916048c24e86e7114a565c1ab833e914b22944dd865316a2374c4a1c96311fa29bc60b48a5893a1b9c452959718a60d2c19f48a596a2314ca808caa867f167456c4123962e0cfc091896311fa12a445284052b1a32ea091cb1702460cfc4528ded0d6e250c6694ded914a5e3cc1380d2914b16745724123893e37b44dd923d024623ec47888a51bdf1aec5ae48a5a18a2d644528c5c9bdb1b4419f84810ca6373c5ae4de98f86202cc244ddb8ca6034a5bbc64b2a050f066ed86bb0d6e0f045bb4ddb9bb619746f486f312c623f4091846707822d0a6f4d7970665376e1e08b77114a31f258bcddb2ba62c5c4dd86d1067e12043298dcf07822dea58bcddb067e1204b9784a711ea23ec44f88f11bce4314a2986f32e8e5cf40698941162d379e640951116f5376e19f859d07822c0a65accb524ed08960a594b924b60324061869f04760894b4681dc98a34da462894b89baf11945664dcf8d763eca6b9c48f03e60f541f084b508be4fa4a034775a1d22394b7547358d921cd214acd7320121dd49ba94230529373694a87072261371e0c096c2850b371c7319027050a40126e5c009000a06a26e3cdc704f20a447384dc7a09a09dc75142759b8e372c14782752095372e81282832005371e842901704f240f26e1cfd71c9e06ec7964dbf9e523c840da8e349b77012427e4db980e606826dac0011e52207c7954d9da06a20126b6c1ab1ad9366e002815c8fe31fc43594d9383ca0e940ef4d8780e207923acca6f08361d624dcc44d137105061b9814128ed3606210836d2eba1e0c94587630e19188632b86209ae74144a139008922312e44884d6d8cb6246a498c6571261359e2b8802087eb10449e0421da58a0fd20b3d65102ce08726b2c80123492b4646f894c8f7f10448eb47bb827e053c01047058f7e1eec3824a978ce24c423c7c4050f1d224e2df864f0d1d08ce1188233112526de2178098929726dc56880e5152d15f654181791511092e1258020840f170c33686c30dc2252cbee80ed1382081caeb857c9abb1af48814d4f9472501a6a4c6d729c1351e1a08337158534b6426884b28061da46c488170c4a548257cc6db15f12b3e3618602953f2f64bd845858b0a0cac5ec8ada93d30d3ca36966113d1294e117884e946b0db41da49c380022a7c7ed881f1fc9220e0008fd510323f6a3d0ce9521223a4a3acc77d305910e64e1841524590f461ab8ace81832c3c0608afd0a6e2a4405e83d101ae1ed45298ec487a32bf429b8a91017a2144b69849108e228d456c834308722aac70497b501ba05a425f96c907c221ec55e8aed119e237c1e8453790a25b4c36f91ad03e21b1ca128537302e43b4a75443981c60d0c05e84392d91030657e8af7161e34b424b83571a8e2aac3ac8acd14a6030405f8a910f42481423b80dd15ca104444147599a922b643ac8937152135260f982ef21fe2a4457295e1082254f26a3c35715fa120c6a38acd017e37645814d4795fa2c0c1ab84832afe2a440f880eb0db6039456c957921fe10445724d3b8efa4f1a696cd2d15ed142e3bb877b0a1534b6576847f0dbe2bf41ab957f152234b4555849d240a46bc20280dd0e1e220c05f8acc9a5b2bb423f8d2d21ae34e6a438b029a6705a440a80569a6307c423c8a609a5b23cc4f38abc9a570b1c8664cf199e241fa68fc0830676285268dc7b51fad33ee67d889c9a1b11bcc1c4d03913214d40e14cfb927643d2678c1272aa5339e368977499b711941a697ba99ab1e9c638476d9b121f243b6870c996f1b9c24e958a996b549c653c2a900264c52650c42126bd23a6238824d08424caa18cc31911d1326e0419654992310d46ba45f78dd217da0a2c11f02ae05140e181690a35323e1449022990f01e442d4c7fa1fe37445a58852849b11d499782a9092e0db40f995bd049a092c1178245280e287498f45d585ea2f6a194c49708ea0db40f8845f055256f421093590baa4f5c1948071233d31be20f8c6e98eb091493b4c6f92b621944ae89750efa43ec63a956698b31da444d42af855a0aba61fc11f174d307e5228162880f05c42034c1b82e2202c30e4ba78caa340a2bdcba712b90bd624497a6836f15ec98f41af88ce1aec36a8483036e1bbc17a81af059530261a684a8880f020c20381c4978f0d24b844a4f817e293a4b9c40b08d20d9c09596ba837b28e40de8574818311946a4844101810abe24991f8837b0abc19341b788ce06f44b98a17113a06dcaff41bda182119c4b981bd142d2eee5378b8697731d0c59e4bb588622f147dc4bad9386104c9164ba792ea52525c8c7a729292e363698bea969710844d54af9866e0a8424485690f8652d2060cdf701825672564c6670cba2b22569c0bf2e9d2ae62ae9232956310bc4f047998f3215d2549c7f902b659b253ece431e4606b47a54a538f4e2b32525c7a71751287e3d38c6894332a1455c812f15611e663cc845e93f71b4c6fc4961ae4a3f7a0d7c1af12c1069e23c81a68f4710743d142c9869e0b223c7c4870f1d25ce35d8f8c911b1b444b941218242)) (q (ReplayFast.packedGroup 6 0x2f6a112c22501a51c7e38f8bea84bb15dc51e4225844a097219bcf0b16050896112825b011228f43718337092211bc02d86e901ee038c6b78e3f2a9a16e4488d6750732595a19bc05b09121b54071821b21ae255ca518d291e16321212ec22504b6022419b84910c46531c8898bcd17321df4204825d122126265d48ded16410cde112825b01120cda4b5d67517bd0cde02d833712cb2ea4285cb212a022faa19bc05b09221b8c19b8a950cce1bcc6378b86866f4c4c5f58bef066e142a4a1c65d18f923a63328d1691c3197464248d9a946342a424c6bb16411f6e32e8ba48edb40bc5bd471b8d6e2fba315c65d16d5036606c8b7a89ab1c6c68244418d6e34a2165c341066e2e72112c0d300b6089212dcc8b02b3056404482cb04b50c663dd81e685972ecc36a82cb0ca6199432e8caf194632b44a08e03194a2d4426a89bb18a50b2e5d986d50de6255c86b82cb16a2541462989bb260e32542378c171b021df465580f701ca3c1a165c49102965f0c0579369194a43c435a81f10de6257444089591192109c4f08331021601e40ee816905965cac2208435192a0b241b6927318a5096e18c825b0ca632ba12dc0891766327c241825a86534edc7ce431982b202245d986d5193e0c64332865d194632b44a083288633327c36a8319065332944a18df88633120c36a936916a221bc20d8c1682b3322c04481590631096e6aa8caa82b328f456c8bb302b2096c02d8b7d137605bc379895b1132326c60b425b92d62b620acc25b00b626ec0ac955516fa1b44315811f0dde255c4ac90d712662ecc9838c950c561db43f683288edb440c656425b95b22ecc36a86e90eda096c0b7850919551db63338bb30eda3254a7c97ac8edb07c42ab8bbf26aa44f2315c6b719590f467f6980086330d843748089044a26ec31588531f4e0f44b8986f312ae435cbc083188c57182c5be42258dd223620fecaa501ca2762091c80b1969022609180890eda322c47481fd091e444c1988dfb01a6109c31582252ada1f6c4248b510da2123c373933b01ba1bc4bf9895d00f2220442d8107017a30420fed5d3169223a464c80bd0d7223844dd86d10ca637244ab895911be227c10081fd086a10dc08f8a55191a202c4b280dd263e05a41e5840918192596a7b8355181923864708c4e91d3327c2479113066237ec06984272b1a4da45a8933b01ba262437386d10d76305c64397f291c337a45a4476d8112322c4b2808915b228f423786e9138e096c70a896b0caa1b44373846f091e07cc3748b510d765ca44ab895912b624ec499889910ca2c5c5d88c9506da23a4ade87f90eda23825d8c6c91836297c4a485bd023e1fb45b0c8b70d652c5e6568dd32c6a297c3f688e91929271e02d873312d7314c5a8979f125a54424b2c0890246327a435c33710d521c63899698866b1b9c24e86c9116e35e2044cb1716c20cd409189c7137602242b5c4712b1a49dc0bf849d0dce58b499d81f3196e2b5c22f819512c9022615a81ab16aa32f403ec6bb0da21bc44ae89750686194c44089572292039c3e183e72c82382487d87d50fa616b4be980b700fa0224393856b10e225ac3d449c78dce12740f9896f08f203e467a962d1762271c0ca820908be501ca0194169c231aec6be4de98d76329eada8d7c8fd31fa41bb4c5b817a02ec62d4b61866a2b9458b8335147e1b9c24e89bb16c231bc6114b79815e1e7470c4b61ae522d7258bcb17066a318c5ae9501199d2cc6a808cbc962f1b9c24e8a3d0c3e0cd40918cc28a17039c28548d796ba541463143cd891e278205ac0b5284e143219dc5f5267e501a19ac33b304e0cd446b849d2226563421380d30da249dc0b4933b01ba0cc44c48225093a1b9c0d586e9162e0f3435d97f300f22f3c472c67d0b710f3632988e5099e0f345b24b178ca61b44b9e978f12ae233c8a497f329ee01e442d8c450f86329cbea83050b5e202c78b91f32511239632986d111ca2cc4375895d12ea5fea46bc33511ae0cea52ac47508462c5a46bd82711ad0be640582f88e2f1414bea8a550f721a6c38b9406866b0cec19a862b893a0d7488943358676048c373849d2b2e0cd2285c7c30da61974a51895712ba233c8a4897507ce16bc8f4830521f61f542d680610ef21dec285856b0c562434242896b10d61ea259acd7d18d50cd619a8d04966323943698b351bd22ca2472cb6116f22cc41e6c77d0799235e23a86e910a6235a452c7c3066e47a2264c6e7093a07cc06d9283114a132245bc6ad116d0f364058409079a23944194cb588125222450cacd1bda2a4219dc33b0dce12740f988a100b632d245bc6c9116e181a68fc0e70b59228670a86e7093a07cc99d9277196e549c2ab80a9262a28f471f8e112676037470b8ac91a3e228270cc5672dc5385e70b87c313b21bcc4968de69c2f199c3798959113e54446f38b650607121418148a197ce1bcc4ac889f180e379c4508b389c2b11bc373849d03e64cec6fb92772c5a32dcb748557034938465668a9111422c0a653c0e721910cee373849d03e61ba493b952706762366add8ef691af12740f980db250636243b482ab11350cee02d8ca6866b2dbc4508c7086070cd415086d301ce489c46c88d70d2223c48ed4301a71a4d9a17cc8df119e0cec204830305f20c02706c65d2a093826073978323b5) (q (ReplayFast.packedGroup 6 0x434c0d18379035e480402c80d3262624b4146898902de3d2c13d83a11e8e0a2c14482731ea638f46e28f4884f7027c02c931304ca034c869828d0dd21a242af827a851b514c4ab90d715564c1c200427b834629f40698355125909961bc81af0936016436485d10dd2170c371885304ca12e40ba87292e863eb46f58f7715aa3f54147851f09d205f47de426586f206bc02c920115aa097eb2b83a52ce9056e8f58af4804717441bc80230be2056c2708f5d1e662414086816f10bd07f624684c082eb19bc56a40598aee027c1bc81af05e2126c0ba825f0bee2b5495786e30a3e387418783150f8a212c7888f930016016439284eb1f8a09940fe8fde84cb182c6e8862d0c623f4c7ae91fb0ebe243448991431186386c8ea82651f0200d41df9413074e3cf212fc379035e05d424d85f71f4e4abc37191bb0f8e212c260825f117a3f7a12fc5f70c16027c31686311fa63d7456a851f1f4e10c47dc88e71e222f64aa0936b1f2609ec5794175813e0de40d786e902ea0cc412f8aa5160a214c3ad89d908de0c74366820f015e242c3338aec84bf1ba404f817506c611bc25c825f0d9a496c10780af06521a140698fad051a1f642c582ca851b1ba434280af066224b4503828d05323ddcaa28fd486530d8c12f8379035e1b8c18e899b03e20cc41bc81af0936281c03c885b06160e9c91987890aba3eb41468f7684bf1ba42a888a10106107c12f431d977e0c54625425f9f5a1a2c722417586f206bc24d86e90652214c23784bb17ce2b241a38dad013e2a943ad89d90d9a496c12f80e525760e8477e831d1ee2018c0ba43298dd2295423b86cd24b6083c057885321a60ca41aa899a8653434c4cd847706f206bc24d84bb07423dc47cd8a0705220ca252aca5507ee1ba4379855112b622644508b7d0106071c0b4811f06aa3e6c3458a7c94ab0de40d786e92402214a4dac6e30c8218f4c0581690a06159c6b8492d8da2133c377895721ae2e64983892d02de2aca4cdc09f0de6255c86b8b990daa266c10d84871855266e0728c44925b1b54b958c2701ca085a12fc6cd0f6e097a473c1012b8522f6b24834b1591226e0d993a6807b226c01e952d00fd226eb219543156d1bf645e86fd136a22f21a4c35306922b0a42cd69112b11e8674a87a121223a5c74d42eda2e64bb2122c24520d10b7e17682df2a750bb683782ed1d011faeb9e8b3918923104bc28201125a5492317c03d2e6510065748a892a022b02122cc8f1d41088614b8682813f088404f83792d7a06ba11bc36d08de45ecc00422f8dd218ba0dcc49903e61fac06d409f8372088404f860b1bfd06e6110809f0c160de40d7849903e6216406d92830f8a1f1c99d80ed0642226c93b84752d8217dc0dc822f048a0f8454941b981ba10c420090351f72395400682931e6606e411b485984420de40d7849909811fae94183210f8e226a29fc2390b8a14fa110c22114790cd681a927684431ba41108852846f29545424221a4ee027c3058379035e12640f98221267603b4077830d08de4d742ab903484430de40d7933b01de08dc110846f013e182c24c81f30dd212ec8699199106e40d420091ef0fd6166419a8a610ff20e8c4c392211bd60afc2688c068fd7027c30590d3206a0de40d780ef093207cc3748685160a216472588e72442040c760462f8a3e16e229fc8390fd608e21dec6e72b650e46bae8dea813f28f404f80d28503170c0f986c9301615bc29f409f8c5e11bc6fb89bb06f206bc24c81f30dd22a3407680ef0b720e4414094bb067e1f141908f610636165c9ae824f0dd216e43ad8551013e0ef21c8c66f2cea2a7458b42c5869e2d12140c46f1bee0de40d7875b0dd20cfc2dc86e5093215442cc8391050212e48d782c513350e461c892768b330c8caf895408aa31d6c37989590727227c59c9511180d0e462a8855d01da11bc24c81f3045a18c4a038321063654d422f84bb04720e441c9838f0e9a16645084b7da4ce228258bc14700412a369fd862e858b158494382c485034804189828094ab384455649c780e60cea4b0c2ad25951d6e56489d92a022a32317c9c706f206bc06986e9147a270401184990aee214c31786490cba2a74584462f8dca46bc4b08fdf000218bc7e9875b14a9271e1bc81af01a61ba442989c6953b170cb0a4a558b7215742a8851f0abe3fa47e28e551aa649c470f49c78dca1264941866712c106be0d78089044a141c12d483b8d762a42283d45312ae435c9c18aaa89bf141c983433d88de137a0d7c225035e096c0448655067a1224a7c8d82867b0cf4210846f1b022e6420f91de867b182c0d18bcd02e2102c2ea833d173117567ae8f4d09723d2a165c1f106da203c41d961b2ae21aca0d7c22504b6022416581af15ee175424086d10682194c6e78a908bab2bdc9898341161227cc4b188fd0952106c55e41af8baa28fc4e381af01b1271e32a86d109020d046e78b208bab28fc5f885d485eb2a749838ae68597089412d8089138e0b2c6a38af709025cbc25388f321ae2aac8db8b028597271c16586bb10922fc45a2834109125d64bc042cb85ea0b2a4e3ca551a8e271c2448af7162e4c4c5844b178da21adc3258dd7236529564e393130912360c86b895711e60bd44f9975b066632124e3caab05964c4c38d42cb8596339c4b188fd2d12) (ReplayFast.packedGroup 6 0x6e60dc86d50dde255c86b82451a0a32a467142458daa1bbc4b188fd14d904fe005842700322e3409f422182f225520bec0d30ca61b4409f817d03735d6c500844082fb1b4409f86ef12ae258c86b88fd260e338c11095c4827f5a9438d86ef12c623f4ae28bda82030114a3f409f88ca301a017c4cf01a605f4377895712c6435c47e802f184a4c1c5c7402f89525a9450b930708ca2fe2011c36d2aee00f43dd40178016005c0f3814b029e04fc5e781e500320404237809f0096126c01786e300460634942885a805f06a4017807106010406005801703ce052c374885306c639547dc8fa70526012a04fcd810016188c1b69577007a1eec9af93fd0762005cb8b914f0aca2b5200bc1010032002c374809f26d2052ca5c88c5002e07740d486770b75027e08086490032002c04f81530ce219f40ee80d30f1200bc122409f813e11bc246800b2226040400c804b03721b8c011867710b64a143c4830b031a48cc0ee961d074d06e600586e90d02093c2ae92332c8655841ca83152a6606e2127c1dd005e372c92b409f8c92006404f42458da2133c377895721ae2e649838c2a8203002c1b695770926192400c809f08de444c6c0803d0c461eec0ee83b126be596c9fe81010cfa1fdca61823914f230ecb219169037345ec355851682030db4237965b0926586cac4919f06121c642ca83150d5609b204fc6e910a60d8c72a8fb91f4e5a9414984cf186a0404a78403d83ee0aba017d2332c8601c40d4928500124e4a00cd33b0dd200f4ad2800b003200bc5e586e709324f0c07687bb013e0624122828d007200fca19873105ea59148a287412b8e16ca04fc03d00322f2c00580ed0f761ba4ad286e709324f0c04f9533056e0ecc4f887df0639027eac6800a8097311459c9501180d00be0e89276803300f400586e9003211dcc13933b10a606e200cd33b00160c64374803d2b4a093c139849901da03bc94c87bb003256bc11a802f00960b2c2e180d70ae61cc2025c3f70dce54cc2fa804b0ec244b48c289388097034c1df8a7f0dd2133c1c987a109ee16ca017c3a300950066077800b01da1eec18c86e9007a569494c824f04e6126410981f310a637541b18321282600bc95087890c16062428f801905be027cb1b42df8cba3122017c03d0dd23754005836310a65694127827303560b7cc068c490dd2214c06995330c9644c4750822f21561fac0179022877f194c80f4393985a2ff4a768b2c8633002c127831926750ca606b80ac863303b4077831884e70db40c384232aee4c7c0f380ed0f75093e373803d0932002c374933b2b9e093c23b820d304e33d4628903b2b49093e005958d0dd200f4ad2800b267603bc07687bb0dce1264ae7824f076627c43ef8273063b205c1b195f284e71ba433b85b8849f1ba401e95a50dce126412795331bd61ba401e824f01a61b44005933b0b321b9c24c95cf0c92214c28684cf16721bbc4ac8963113e23f4a888272849f002c374803d2b4a0914406824f0472375200ccea11eda3d0c811801910e509169c889e480330914189801885eb053c0f1828d2c8e0eca165d5af0ce22a744f2428d8cee02340f1428b8d6e27cc2df92ee84e72fec5fc8a291645099632e8cfc813f0d1c1a8865d18d900f624c800b084e444c3ee800b1bf61264069846f084e444c373826b26760c6c18994072a6600f410691452a8d00f600480070016109c374803d1672216c17e85b8807b1b4437494ff0ca600f4603400b8dd216dc0058379035e099404f90ff23ca374204fc1a7001626ec04f826500b6068c86782731eba514c2be895721ae0bd460e8bb484e74794132c00b1376069c1bc81af054e027c24683591696510c4cf832b28a620e44ab800121ae09949838aec84cb202c54d41a780160de40d786e918fe1ba40d388530016027c4dd805b03463d740b78bb4834f002c1bc81af0936569c51e82a7013e1ba44d583592886069c4cf80cd018e35dc4dd805b004220e43e38655034658e413292090a7e1eac3d6426582be1a14b0f425f97b2485a11bc6b71611088663483471855002e0058a3c83fb2e0c9838b6482fb1b4445a4175a5a2580c3b8864280b346fca4840238f8e20444ff400b86f206bc02c849b02fa008c324865301a64abc2e187c50e52002a011c17d00b22b542748fc5262615dc7ef817500460d8c1bc81af0936027c686823680470de40d7849b06f206bc0fe8fa701a63f7c56a851f2626174404f96a5004608dc12f82651eba05bc0bb93b70abe3fa472a872b04410996b52937707ba39547c9827d020630d453d8b3884bf3e9c56a809f11ce3c44b90936b240e39540818eca846f034c0d1828b1eb905f61bc81af0936016437482370c92376c2e186e3153a1ca442982551bd6097c25c817d012e5c9a0bec46f0b861ca454e86e3093617441bc851f1222595c27487f7047227fc40882fb240637846d88dc11b6636a45a38d9902f9097e3748853046e0de40d780590dd2480432980d304be16e211bc6e910a6099406986d100b24c4c04f8379035e1ba423782730972598c1468d8105960c7411b8da11a7a36f42af8688863b068413380652c850b2e267839323b10a3619881a3125a0a34145841f0ba909ce02c826501a64c4c04f90d3034609cc7a8828b851a05bc4c4427baa661ec2139c09f04ca)))) (q (q (ReplayFast.packedGroup 6 0x1b9c18e40ef802e034c368824f0dd2192499d80ed01de569410f86f30476255a199d5c722a90c8636486030c0a171c27b851a847724ec93b88070d9205a40c3823b0c3a54cc27b85bd243e181a18ed27703e606140bf869305be47bc22f86ad055a087c11d84f70c0a39bc4c396e3063300e4469430b830e5a5216fc6c90d6615c439a418985be19c42e186e5031218fc398806f01ea595c2b880a11c265b8a16fc6710b861b940c4863f093246f4398806f01da0b7a184c4db0de10c06b59811322a90bd61ff880b12610b7e10f9672855f522c479429382d22b42127c6e9049e16dc93b817f093a1b9cb16982703e61b344b4956f0e5a1acc89d94b12b490a3637592ad20e909ce20894ec849f093c642824f04e60a340698dfb05262daa146c24f0da229645c04273849e005c13986bb051a31f4862896311fa29bc601428d8d765404a768411199509ce1278b8084bb10444b188fd1811093e127825d04e61e14146427384ba09cc3c2808884e70974127818926761adc15796a1113e2564862827312861a54347427388ce09ca157c46701ba0abc1a59840855f1adc00b8c5d0da619745108a0908fe0fdc2618c5484bb093c6fd8017055e2d5435b862b0fea0972157c2af0112093c6fd8b3b0d6e1f5c86283c116990abe1ab86b7049e4cec0c482af082212a447d88f1218a1a72157c017167a2d641a584650da643148da896308fe23f45a984a907ee130a127c017049e034c368864b13e6256444f96a111ad093e35b849d0dce2874ac691af01a605a412742458fea0912149d5011a010a3600b8dfb1662315a139c34b11d909765b490c512b621941ef82b6849f1b443758957127635ec4058b64848b0ffcb75414f829e02340f341b98f4e15ec375401784ba093c1bc8017011209145908379002e022412281b9044909161bc8017044a194c122424f9b16002a122c00b04ba362c14686bb049e0de400b815917e2091419988f321ae46dc5bd424f86f2005c112865306f2002c12e8e03002e056414686bb0912093a12ec379002e0224005827305262c849b4825d17c50a4e1bc800b055e005c112829305190abeadf973c8527182c6ed428d86f2005c505815884e70de400b82250da2182c044827317da54141bc801701122ea2139c379002e08940ac86bb03af194c50541b983f2194c4c4417d96ca137c5c1414b8ca6349209fd30704e5027e23f8bcc803329bc5cc401782fa4c4c0be814b013e006409f81b9002e194c06986d5001653fc2d281d712825d1a0ebcb7b11522d920dcc00b02a619246ed93d117e20a3416f4019801605f40a9814b013e00640dc801703ae091635d8b4483af32044548c68837319240058bf10ca6034c9e882ca803300645d4417d80161ba40be93690b6d05f60a5817d0372005c0eb865d2e7a34a41369501090e2d8a0ebd73d03ae121c136894283af197463340178016091400b41b982fa5cf40a5809f0526341c311800a82fb05f40a5c14b2626002c0a58153013e005c00c81b908de109cb38836d055e1b540eb950503fb2d94243824e83af31a42438d55190106e60dc86d5061106e65ce8b190ee654120a5c09f002e002c18081d703fa052c6718c35081206e20a5c00b029601e424691132f860cc417a41fd829611dc1b684232ce1075e18086d5013e005c005973d0dde255c86b830903fa075ca8286230daa5cf4377895721ae2d946548b7a83af027c18086d50612123400b973d0dde255c86b81fd0016109c2378c07061659c40eb92011b7a45ecb9c86e307210c2e18086d52e7a1bbc4ab90d712b2227c1b68c691952379a0fec6d50016034c983824503fa54146344245884e11bc122430996de54146384301813e005c03c8019055e002c0a58b9917522f6c1a397c305eb02bc50342af80322622122c36d004659c204fc24526260abc04f800b048a052c23b80170ca6034c9c882f50d6a1adcb3d82110e5a19940458d1885eb0bd447084652f750abe04f8245262605f600c9714813f0abc122800b05ea56fc0be922f0836027a17ac3512ef50abe0058245029611dc24f801700325a94bbb83f7178a0db4b384245ae5e04fc2418c1d048a129c47990d72b9a2dea127cd5516f509161a8834b164500be5698b1b1741005e00580170846109c1fb8019005e1924122814b21e24c4c0ef86b502d25c54157972b049d0abe36a895508ca2382122c02f0c92002c00b8423084e0fdc09f86d5048a054c0ef8169055e002c0a981df02d22fc4165972b05bf2d7ca808cdc859731944548c6a856f2fec5959501185d0abeb978954848b04fc017800b002e108c21383f72e7a0914149c24f051b121c1368d04848b5cf436a86492e5e5d4c4aa88f502d2227c0ef811f21825ee42ee413f80322592017c00b002e109c1fb828d005e43c498986b502fa04fc61a417d8daa1bbc4b188fd048a5dec254402f805e002c00b84270dd205f414686d50016005c211842707ee5cf4377896311fa5d4c0dc8c34851b002c00b842707ee0064b52977717b505f63388a50805f002c00b842708460fdc00c8ddb01a61b44017817d26260a341498bf10dde255c86b930720290a4e368972f09062554437817916c90a36b5288490dde258c47e95c52e3e2e72139d5cd19d509b60728a48849f197466f413f8016109c21183f7027e) (q (ReplayFast.packedGroup 6 0x583cba381b916e90906087802b1c0603bc285423b85fa439401041878cca1b444c282f480a31df411f94c9205100ae0158c850cba014401581870fea1b54a51895b10ca0f7c6034187805608ea028c0ef175200ae00b802b021e01446698473247231240528f81024b08fc20a87fb178d0146077802b00a21b54a7f8b80814b334c11f8c4880a32c7ca808be48057005c3ff8385021e090456a802b0cee0b5433b86d50cba0d3c7ef8f9b097226841a281868057005c0878241070a034c32589f312ba22041c88ad5051a1ed44f9895721ae4c1c32586d5021e11cc35b8017247200ac2128250805727cc4ae888112b224cc32586b7021e06ac165802b017e5cd420a8c3c80570d3c28f810b020e01e4015805101be0c64501812501490a36325828c87231b541a78187227a02bc4e78cce851b11cc36684ab023e0a321c2c0170ffe043c12080ef17860d3c3fa8bc308e648e45cc8135028220fc8074345ae0644f4062899c8483090436a83450f0a090436a83450d6e1fbc37887f512b621941ef8b38868b005c7068b5c848303bc00b8bc308d22c84b8a8240863308fc5e38f771f0212e455c430992ba256c4ba88650faa26b4416428d8d6e1b4414642418d6e04bc1208988856f021c64b428b948a0592132d42b26ea079a128cce9037230aa120c6d510b21bba0c3c187199108c611f902a830f1ae40dc8c228283105411f877d2032509c843410f830e31c40a081f1021e1b2c12082310daa0d1435c80bf0de2256448f865301a6170c88c84d70afe159cc0542418356043c2e8834504621bcc4ae897512b2247c05f87a7069e2e442c094f7140e1e4cae58384846303bc0c38bda821f061c08780ef0356005cbb2823119ee26f428f86d504ca197465f86f112b22574464888112ea02fc3d3834f172209440858107048201443414231830e043c00b86e9068a0c6411841258fea1704092923684630d140c3810f2eca03bc0d5801701a60adc3778959126628cc5ed8cc31a160a2c4468469024a0c2426e8230870b03843414231817e1bbc4ae888112b223243d3834f03720b240858107054608c407080a4868b061c0878cfe86331ed442987a7215619c418c431d8fea0ffc3ba43198ffe28cc85c43098fea136216fc0e51a090b2e4f98959126616fc00b828b0bbe0e141c38744856f1b4436a8bd684a31e946fc418784a2061c0878c7b0d721b54b088a5b047509460c380ef1751061e0c38251030e03bc00b8bc317320d1447d88f113f62faa0c3c10f01de005c5f186d5199210441a581872af109ee2f9817684a31ae466d421b89022eca0c3c0e51a4105de23f9794826b2f0c11f8b98821f043c0c38c70821f061c0a086cd03e203bc0bb86e3026a053433885c31c7e3414087856f17b6039417d89b4826b061c09a975b218a34120bbc251026b255c0c380ef026a435c3748d0517b632a45118ce2826b03bc0c380d30da22f6c4ae888112ae435c0a081f91a0a039410b817702e6086c0a685d103561ba41a78a47139e02cc05c8855111204d442986530b7219f47a1421b81a603bc0c386d117b6255c86b8d0501ca085c0b98177290e11140f6895d2eb6342c6a4856d01a6061c685864b1a0a03bc5ed89751102005c374834f148e273c05c8855120228cc145914b0b72147c2714187830e086c241827b11e6435cae68c808437050410d814d030e03bc00b8b9b08220adc1ab86f32f2219940699675173d0ade00b8c37173509ee00b923b2221086e0c380ef04f6086c15b427b802e255c4b190d711fa0adc24195cd04f50ade00b8b9b0fb610f210dc6d5043623cc86b95cd294631f210dc6d514b6005c10d427bad6a31720c3c141030e1d0c47988fb21ae23c413d814d2b9a1bcc474865305bd09ee0c386d50e8623ec47888f321ae5734a518d2884a3514c0694003800604d20c3c14101de005c1a58bc3030e104451884a901a623ec47886f317de19940a6896a830f005c5e187d7239105463c28d0a8283061c35d81510282037459a950118e1061e0a8801716aa2cfc077814117b2061a0eec1e503ba19f40b24187802e0d8c15b8251178d05460a88141030e037435d96dc8437528c62f4187830e05460a886d502820374241821b21ae23cc00b96b5177105460778017162a21240a8424f8daa0c220a0ca3d01de1ba400b824f06321aec13d831d18ae31ac1658991218a03942358c4f12b25d3444f85b902d25a8410081ff18da02bc08f867d0282258417e81de863b03bc3b994fe8633093c0778b3f16322da4072834f06c63bf2127c24f183a061a16fd67501a5061e35d80ef002e061c35d950104e62ef2127c017049e1b5416f8b3d17e62d0a16fc875069a1db213dcb9d2a022f4a12ec1f705bd08ee00b8c62830f03bc11d8186849f03bc590423b92c623f40778bba84431e247ea418987f208820c3d0c5174505460778b1d218a03bc12e8b1281df28f4077927702fe1b9c24e962d267656346fd824f030e07cc00b86e9138e08ec16f86ad02a209ac91096e31b9a501c861827a82a317140a884f70c0a5a3c70983192b8d03be12786e7093a061c00b86e901de062499d4187a9c625a4ac940ef847603bc069824f0dd256941af95bb0bea214c264906120d2061c3078f648477093c37488e481df005c12786e901de56942fa847b093a) (ReplayFast.packedGroup 6 0x46c5b0405183e611c453083590dce49dc7c3830b03a61a4c0f187e31105012e00a86e7092200ac02580d3051a2a440158acd2a022c0a025c02b06f21ba430586d1035e11cc15e81ea802b05640288015147a26ec7f982a706b211c41bc804b16420ecc067938117de3794172404b9fe628f40b790cf01de2dea00ac04b01a6014400a8ba92f3e08bc4ae4015af3e255c86b97ad002a31a451d8ceb069e11a4bcf895d1102256446d895721ae105c33386d501ca3554ad589cf042e10fc0d6808100a602cc0b5838907162184161870523d10056bcf895d11022efc3dc81151902301c0728014822b5e7c4ae89751102256446d84170cce11a41a783c30fa6311426780e51aaa56ac4e7974d087e06b416183888097014432a86f312b622644ae804b066e014420b8a3d0d9a60bc5d3404b80a2061c069896500961b543338df103f9012e8dd86d5147a0de4025811508025c2c6f881251689061e0288ff30caa1bcc4ab90d716425afc5bd4051947a061c867818700561b3418c80d3159a2aac1a786d500562b3437186cd08e60de42488211157a01443be87891bd61cecb2b823716121bc432e87f506110c660c3847306f208440158acd157a194c02887892a5a0c620c3c18714790ec6548888f15f9061e1bc81590922061c41d84db13761b4454886f112b2227c39783b1015e2bb41d587c70589136e0c38aab030e1b540d7ca9129fe2b320c3c379005626ec36884db10921bc44ac895b113e21940d78bcd048a061c5908bef02fa2f7a0d7c4db109200ac4dd86d10de225744ba83b9035d136e01589bb0ca600ac4dd86f312ae257486b8975260e06be0ac802b035e0de424882c50f721f1c41c840d2b5230aa206c4250bf2371c58583ab854e0d6423888032cd2197a162c2a706b216120d7c02b288605662488159147a0eac373861f011206ac0d784db1376007c5a882c50cce105c20681610ffe2e0409587f51e6e3cec25c8f44881b10345a244db8922056451e83ab0dce187c04481f31fe619545a8841707661bcc5c0895712ba256c3649149110224644ba889910ca066c5b884e916f60e461a187c32c820e443e980af0ace1e74ae386b2881b1bcc4ae888112ae45241a186e916f61f0cb2088a516f20e421d5c3ab04b605640d581af0fc22f0a1d5c3ab02b2016c0698ff30caa28f4379895712b6435c44c840d1642555408f84d7ac962e62206cff3232a2d4420b8c3f2aa90eae0ac979f12ba0eac62983c3182d0eae0ac979f12ae435c4ae9195066f2ea4117c3c31731066e0428c930ef659944984159866e056404486e70336016c06986d10756433c2a5822f160a1bac4ad886516121fd41ef8abc8757066c02d8337056a034c56c8a9100fa2c0a19bc15901120de42b5819a85ab49dc0bf86e72c5a4cec0f98cb715ae117c0ca8841061505660ac8ad90336016c069850702b3066c02d80d30da2056470190cf2cf60b5412d8cad0c961bac60b895b0fea268a16ace03219e59ec4c88bef0e3e2f8a0acc19b00b6034c16a8b5104b61aec2068cad0d76096c36886f112b2227c4478ca502b21ba40be85b885ab066c02d80d3056a0b5435d899100fa2faa16acb2116f60b544c8419b866e0224373802b002e1ba40cd828d0a9607ae34287ff160a0eac7ed419b80560cdc0448acd15b22a440f582a108d23844a7f951101ba1a64368889d263e2c34a1e819b15d90cde26b84db00560cda26dc02b15b1136654887851611135e0158aaa8993252c2c74337866e2b32261cccf115a2f0a23dc0e701c62faa224d789115d043e087835a880334a4642840117010846918942b042103e60f984792c5a25bc07c819488870d0c1a7835517ed110607281070892085a0d0c065034110363688b772d4110060728e1087fb2bdc1fe8ce28783118c206835109410c0e6828ce3060631c2105d2312856082a111d177283e01bc11143bf9b9629aa1d9c6d1145e1adc3fa92ad2df90ec626f8aaa87571fd458443a7835e022454c43a39976137c66b43958856079a1c9c8390c810b563e1869105a9036606c8b5084bb097439a40238846008a1c8c6d31a3d0e1632d8c1a868b1b5c31042f588de360216ac6db28ad05de231817685971664a6242a98d7e58d2146c4731bed093e23187be848311cc399422f9456030205cc2b50171069e0d581a6835f0de40d7422586f2089208dc11b0fd1031e06382a882b30de40ac41e3893626a20dcc6cb0885045635b83aa821f116408a40ef8da21422015c0b90056043c0778e030372078c1178017168a2ea41278c62845f02e40dc8c7a83c71aec35c8b40837306e435d802b0172005c11781e312b2227c631817d8cfa13a4bc6872f023e02bc0be94470e820cca0f1c6bb03c508be11780b918ed078e8628c80837302e4087802b1c062d120bec67d288e59cc2e287fc8173090405c86d529fd02e6087802b1c0602e43da80d7149e2dd205cc10f0056380c162801716ba06e41208b7b1c0611a433e851f01723becb3a965716ca047c3f682508173039423489c50daa06ac069817d0ca61424a2984251aaa53dc50a816902e6256421f80b9016601e443b81e311b608fc20a96d484a30ffc1b388ab195106e612086d529fe043c0158e03002e2d743c48b3904821b54087802b1c06005c2d280511bfa52a4918942b2862))) (q (ReplayFast.packedGroup 6 0x1860058bf500b71b64af640518dae1f0c073886b07ce1f4c18290fb0faa0a942d787c10e4e1ea4030896d04c500f601e805b219e01441ae89d280b7002c01e83791a222f6c64f80e3219e56ec1af85b119f2195c02d867b01ee3c6a02dca330ffe3c72028c00b1c0614dc5fa8cb11a6a33cc0718166807b0de401e80510a6e16da028cbdb193e33fc4eb800b1a221b1c36b8af907ce31c4494847922c224cc2558d0b1466047c6ae403d8016341429b8d2e8057002c679831d17e900960388a66803f0a9c23a8f6f004a0b9200bc6851e5100561ac89d28017014400f80170936569c005803d002a016c15384750dd201f40158051003e005c24d95a7001600f400a89bb28a6255c4b190d711fa0d5c254813f178900ae028801f002e126cad3800b007a005402d82a708ea1ba4015807d83e654d442995a52bc6036a015c015003e002c00b805b1376014424d95a7007a0204015978e807b11d4211803d00460db49af9577049500ae4ab90d70165007e015807d0112007c0158def00fa26ec36886f112b2257444f88810172036432a933b01ba2d7450488eb3095036605c801f005637bc4dd86d100a201f4378896311fa25744ba8959113e0bc400a86e916ba0d5cbb384a9016e375499d87b901ba0c6c19188530faa585cbf990370eee43ca05cc0b9003e2f0a05cc01f005601f460e8b5c80973324af08b5c805728fc015801f00fa27b402540898056007c1ab80b9011254042ce8abe8173167454340898b3a2b8203ec01f002a330a028c05113da007c028808900fa0e9c1ab802b13765e4420d8b9880fb007c12d8051011201f405c90cf183a036205cc25b00fa26ec02d80b92f1e1ae40a586f28173096c03e89bb12ae435c9c1407d8daa005c01588cb157d014600f825b0112005402881a70fc22eda028c11500a2007c12d8089002a04741d380b900fa2f4a08ec11500a21aec00f81d704b5045600f8015044a26ec0158adc80a328f400a8b6f003e433c02840d981b22c82077c47b1765033e22792ca81675cec5ed409f8906027a029c4830435007e00f8053082e277a00fc053082e199c00f81f1147a005437480b30dc6033c5ed80ef2b4a288c4038ce300b631c4379895912b6236c44c886512e620c468587ed0b8638fc0a28571050260ea077c053002a199c05980cf17b6327c0778d0b0256105c68286d311b2340c4ad40ef802a131c02d8d050f860c0a067c6e300a606ac00a86e90daa033c64f849b14460ff4403864c819f005426a40b380a6105c3338a3d003e1b340f881ab002a1ba468786d10766342c06786e71a0a02cc64f94532b4a255c4ad8807127622644328145106255543f688b70d6616f42e3861d0c3205a428283210a3633e4065955d142245ac6ea40b3802a28f43738d0f0da2199c36681f11a0a514c4ab895d229224ec4408975016633e42748390819f00540298d0f17b605bc00a8bdb01de341200fc0530cce007c2078a08803f014c00a801f16dd014e02980cf002a045457b40cf819e045602d80d30ca610f2067c01500b6034c1bc86e90ca60204bc7895712b224ec44f80cf193e04544ca95a51a0a2dbc4038151111e33fc0be8cf90a0a0d14a8e81690d36168c98f4115802a016c06980812f1e2564499895722922f6c08a811d19fe34140f686d101ca09b40778569026211143098878823b55544ea811f20ea342a08ac01500b6034c040978f12b2227c1bc8b6f02a2223c67f817d19f23414bc7801512ba2464329850501f30adc61a40cf802a020402d80d30ca60de45058bdb0dce12740678cf501f2047467140cf802a194c5058bdb2f1e256444f895712764524368837916de05444478cff02fa33e468280b381ce1c5a040d71d2eb627545f84053810200540158af708222b34029834b095223cc47d914911e228f437381f11606514c37990c501a619243328691046e06dc57d8e3f0ae21ac2040c01500562bdc5558a5b11e6435c00a8af7090634e2029c02b15220054015883b15ee09cc566401582b21244029805b01021b9c00a8b4b12be569cad983350469005602986e92bee056400a80530102016c06980b30da237bc378895d12b62b9444089191132219451e865508e207cc5308b5d019e046c65d840b14be25240cd811f02521fb46638cd309d260ea067c2a706b257cc24883ab184602bcbfa40b388e207cc53082a706b257cc37384912b1a49dc7c391a10d26073c0f184d10002202c60c408180a60564040895f0015020600a805300b6034c2618081147e014a040c01515ca014c02d80d30da200546f786f112b2227c0ac835908e212445ae8bc3199e194c1d18d550c8e10d41628d750f8e20e42068cc880a70054028801718c65e7c4ae83c318450146015804b802e2b9200ac015009628f40408053137628f404081591fe61954379895b10ca22644ae891912ae24ec1ac82a72be61b4424884170766066c5c08b710d9213a40288b6507562ce4057808306aa281a040d33b0d9a129493b40538096199c26986f312ba2d141e18b3880a3252452f83850fda047cbce404b8dd2012cafb804b1376005402d80532e8e5e3c4ac889f06f2056432980510761014e0ac8359054e57cc0f9847114c21b9c1bc84910dd2194ca298959113e014441d8a9109b25e3439786c9023e02bc17583ab2db6) (q (ReplayFast.packedGroup 6 0xc06986750dba035401e413b827604f206ac14d0b8644640dc853d0c7900f63ff800301a601f433a803d031e10ac4c1403d80fa000c069867501be077c0f2814901aa5084227842b102a00f4a79892681ab000c069807d0cea07940ef8149002a081406a80a3085607c400180d300fa19d436e86c70e06077c098814d0ffe079400a84971b22082c1b183252b76396408e8fe520e2207c832413d8b42381c8438823216504ee3f689531c0e429c4149088820305341e494e30ce24464080970303be4c8c06289a4819f1b343968021019e083a09ace511f46040c7634131907a205467740e18b264fd2059c00b07ea330420a8c32802b014c0aa800301a637ec23c80b3054e123400a9443154e2b6c06189a501c20b14371839281c3014c00180d31c0619d409f40b380a60554867800301a637ec05981ef01c216d208ecc490fea308a070c00301a60634008800f02761444045899d01ee038206fc13d0306077a059c00b0282047402981550006034c7018491102a04d43ff94750166037c25c838081bf11e40f889a1133a003c0ca40b38006034c40a86e300a61244b4b815508f207c490788390262065406f813d030618fc0ef854f016504c600581310116265c626414180a6000c0698e03027f19dc09ac00b0ffe51d409a411d8016014c0aa800301a637ec70187ff28ea04d433b813b023a04f401080f706f904d60058c390f123f92098c5110116286a08ec96f08f212ac10489ef144d038697c807681bf11e435085cb14ae2a9a06cd4171a6102ce7f28fa30f9e3fba029c07d0006034c0f78011001e25bc867803d0b6a10ac4ce403d902a04ec2da403388c609ea015c00b0701000e005800329aa08f2001c02b0a6e000c01990cf00a648f401e896900062f0c36c8cc5199d014e0018cc2806716d4029802b0cfe000c66180d90166538c0578ccf17860d5c01940d9805619fc01e945504d6052404683948167000c72087b51fae193c6694053805600f430586c708f212ac86681f10dbe2984029811b295e1acc876851680a707c423c8a6109361b7c0f7801122c24334153867f0d8e014c8d183d70b9e539a052c6e10f65027e63887a719fd014e0f790cd12de030c008823a8067120c6ec4003800614dc01540038056000c02980330cf602cc04f94e3015e0834230814d082202945e6835706ce202c0bb88f311be0f2c0b4842b03c102ce01594e322c219ec0a6803d0c1625a4bee965304d616d492c833b008a29fc30284cb270d029620886d9142e255447c816906ae22043674053805600cc33d94e322c20534001803d0c16338c638880b00a62f6c4b497dd2ca609ac3da8cff0b6a496419d80450f4e29fc3028e6f1fd5014e1ff836705be520a019c02b00061ffc01984630822014c0528ced17de202c05940a58fea16fc01e8357014a03645e68c6912d233a43da8ceb143e02fc35e86d70ad2388c71093ce81b30914a398176814b118c36382ef08f22f34255811f04f5014e23186d900a6062467640538db2104418e8357110e33aa019c03d19c6342c122831d12fe2f6c48f899512d231c467f8d05017e1e9c029400381b200ac36f94550d8e00f430581f90356104408e80a50ba2053433d94e3015e0d8c105841108c60d5c0018ba9026a2e6480589e90cae292c39b8be280070d5c0f686d90906436c50b89551b5e3dc479180e101be23cc0b982330066000a052c0d90056182c01e8411023a1ffc098834b0d8e0d8c1058fa31ee21fd40524131990a0d5c3fa9814823b1b7c24986c703e211e415381ef219a433c8b0896f14c2468c007801104ce062c2e786b327da15d4897851706b61c2416c83db00c601bc6f585011ffa0794744867f18750366015803d01b231c436f84930d8e04740a6867b06c6082c61a91331bd61d8492096aa823b00ac06c8c71069e1b1c3ff8a3306c6082c9298c3481b31b1c23c90cf22c212ac67f8a331a16047c35e864f220624cc4bf83df186900ae005802b19b102060058cd88057047406c803d010204c44b4802a8263002c23992391c06313464487b51a4e51d43ff8230823b036401e8081132a00ae0058e03005634d206cc081007a10943c38e030016313464494750ffe0502040c00b007a02044ca8d112b4a3224ac69277100e0d2c679816914ed02060058bf51a22120c23184112dee34ba01ec03d01b20204a6a8c8a8103036429b80d90c16020406c94d5007a330c5e186d901c64e0c4578881023a433ca91411da9aa332408e8c630ea6333a08ed4d51786038c86680af2d9104560058d1081b300f405cc00b19b20226005823c80c3112ca9f403d807a022415c945500c2325464f880b08c60fe4059c47f06ae128c479829324ed02260058cb100c300f4030860b010349dc0bf849d26761b1c37081f12b26549ca7180a90d6652c442085ce80c300f4030800b08c6127c1bc958d24ee33cc67081691016253447188f723ad01f6005875480c300f4005958d24ee4cec6888cf302d20614137848506ce0ffc40583cb1a6a237c4be824480a71af4a4e403d80a600f45d986d908c6275c86d4053807a118c030834100a601f436f824f11e623d447c88f7119e4524464897510ca02045f791610cf62ea415082c917c61cdc2668bea810309140288bea80fb00f4231834100a64e0c86b88f32d6d) (ReplayFast.packedGroup 6 0x8261048247832e034c00193290a8a1b3460a420981a6000c02085a7243649da0cbd2772676034c0018191032e259c06082b904de0824be182c724b21a145628421060508260cb826f01a6000c0c8896701820ae4239830305d6091a099c209041e466409943038d0a35b415088be844f123c23981f1044e123c239869f148a4ca217dc367024e5b2a059c08901650bae053932e85cb0834a6681fc85c315842da42df8ab600fc27f426d8a5a23fc4a2826c85933f543078fc884ef3e0c72184d104ee37ac39f8f70857b0ae40c4400b80162dfa060c00b01810ade0058c38854b002c57542a1801651d214ac00b1a4d0a4e00595de851b002c554427b80162b2a139c00b196109b6005866a84c7002c65c425f801633ca12dc00b160d093e0058d088497002c69a4245801634da11ec00b178108de0058c608467002c571423180163342117c00b198108960058a8e843b002c587421b8016322210bc00b190508460058aba841b002c610420580163012100c00b172d07f60058c2883df002c61941ed80162db20f5c00b16b5078e0058b3683af002c69741d38016310a0dcc00b199906de0058bf4835f002c68e41a7801634520cdc46d26e1043e0878516832b2dbc05e8cfe831b19e4302418ba0fa09e481c41878cfe07920c2c7010ac905f607683c482ef39540d68f3282d739544778fde82a31d74170414d81425b1207cc2a72de2284a04fcd050016053467c809f1a1e2f6c688850501ca1b7c07c97d50f721f0c64f81770a2e1c04a28874e81f3027c687814d19f2141449589170cae03e20a6c00b17b6027c68786d91a2216c467f8d0501d6039464f814d28c205dc380817d15ee05bc32d8f5102b63c120a6c929125e227c45996bf290e2bdc21a80031aea2dba04fc00b17b634440b58cf90b6233fc68280eb01ca1b6c64f809f02ee46eca308ce3125e22cc654409f80162f6c6888d0501ca16c467f86ff02fa2bdc0a68b6f02a231c43da809f017e3c2412f8ec482a3002c5ed8d0501d6327c24d8d110ce60a9c23c90cd095603240618a45004214440a8848719c62054520864282a302bc36d80e5290e3764457833110ce240a0a6c00b1a22341436d80e50b6233fc33986c1017a0544100814d086a154c224948682fb002c688818902fa1b045b7417d801634440c48b6f017a05446ba8435032a37620b5c51f0b6a002c6888bdb030a061c0c5819b0e022bdc04282a70a3e1b7468280e502fa0cc40b5849b0ef619a47ea818d1c963c148e589a717c1066e57b80850a3e579a0c5cbdb1a0a062c0cac3551869063624d82a70a2e3f8c1958be10b5105ae005849b1a221b743dc87cd0a2e2f240b5418b83161ee45df8ce32b02021c61a418b80161b6c0728d110cea585c4b890d7229232a42d78ce30a06178a0c3cbdb193e0d0c68291b70f865bcc4574185801634440c38d0b03162dbc0c4818515ed062e0058d1118e202ec1a78d050db6242c2208d3319c5061e0058d11030a2bdc0c4818716dd062636390f10079061e63886bf05be35f20c2cc71069e34140bec0852b0256ac6718885177e25e4b724177801634443dc809a82e7204499b416b801633e4688877b0dba3f5c7f086610ec21e045d7873d14ea342a0b3c6d902de19442628935103a55a20acc6e1240a490c17141558e1e49da0a8c8a31246220444e91490ad2527407286db139e1f342d6414d801602f46888a632c62342c08f86c30b8619b4300414b82962c8c05f8b2e829702ec05e8bfe828b126ca0741419f2a1d4475d413f8016313209ec6c724b504d60058b8482033d3c526800081ab1d8492040618006034ca8680612a1100f600180d3304e035401e807d0006034c08086c70cea170ca718b4f0b362892080c00301a601f433a803d0202035421587890ffe260a080cbbf1be6178a06ac03d00fa000c06986750dba1b1c3818015011a15842d885490aaa03549ba87b50ffe1d342f1842b1342267409d80df90720ac417d403d8006034c03e80df020200f433a86dd026a1cdc07b849b027a28cc1ab813f0ffe260c1fb84a911e6435c0a08bc3095223cc86b95cd199d05063fa8bef2b9a34a209ec07d0006034c33a86dd007a04d407b849b0e6e037c08087ff027a04fe9da87612482283a09ec00301a619d409e41358b6a037e03e803d002a2f6400180d30dba16c490b916d0d8e19d407b849b01aa1ffc0f880df027e06340c781cb22f2602c31b884f1c3a3d8409a885b0239037e03e803d002a2f6400180d30dba16c490b916d0cea1b1c06a87ff03e2037c0c681cb22f2172409d40df80fa00f400a800301a616c4363953f089a19d407b81e501be10aa098cf9b104a3e7206fc49b177e205431440cf8db6221a01ec07d007a16c43c4800301a601f433a803d2e06037c067818d03ca04c4215413d9ca23f942998fda8263000c069807d0cea00f4b8180df019e06340f285b102021ffc3638015092e20543218363027a457410e403d8b6a000c069803d027e063c215800301a600f409f818f00fa19d436e86c701aa005438181e70292269409883631c5904c63ff81f1040a447c051813109ce126cadd835f2fda52ac0a0811d1052206c14a83bb1ce90506829882320e104fe03e800301a6151c33a81e50c862054215413d84160dd4add8fa31cb2047201ec5b500fa))))) (q (q (q (ReplayFast.packedGroup 6 0x196c2bc8c3a844f06bc24c86e102e62becb7c88bb0d823464689866d0b86131c113863f0c7a33940b482c0876f06bc1778c7687670d84177836284b70ecc85a825b21750ece1d98819104a42c21d9d0b7103642a212dc81f215d08c605f8b56844b02fc5b980bb18f107ae0d680c0834f1aa4381400b80160894119812f04b5002e005823103d502ce241849f06ae0ecc05984a911e6435ca4381a68767120c3228b7106ae127c0c480c1083a12a447990d7220d0ec60c3830d265e40d21d6c85128750eae3078fce80a7535402943a7891e1b840f986c510a2327469643a38cda1cda1cbc4fd2f8e13ea1cac7ff13850e4e0388be922d25e4ca5543238936526a16acbdd0e8e07642f5856f09f90b1609f841501010a4e16282d5027e0224015835505260c8c139877d1f3a50dc875825e86470d5419195ee8527049425c8359036e0204149825f01c60fecacf42c585aa04fc0448425058a0e4c09281b70102038c20a959a87270d540db808104e6038c20a8f18858b00ac24582d501120b143e38839081a16da162c48b05890c8e1ac84712d5e4d3c39c832285ab56341c983590112123c23882d48727123c09f802b08e24d8c25d86e726764f0c165835504ed0e461b6848b07a109de24884b904ed0e262378ca0870b06ac77f8f051e023c1c0ea826d1de90e0633a81de86fb49dc035933a86eb0dd4117846703d50dd6231846b03d9074e10095cd03a502ae055845e84331fb446e8218869706ac0fc81270f790d1605485e88683435c4798a5a866f01f401582f1024a1b9c24c833724ee0c0c6b984bb089a113ca53433783e6248493b4323a516272a190cb8b025e2c4218ed17322e90c663fa8b80862b113ca24430f861e105c20a8210861f083420f8232851b08f4100841305190c2e3bd94bc86135aa47d140958be20252122c1610ffe002c79740d1af4630f204ec11508320d4c0eb809d036e1b6c25480d111e6097c86b97811446091204ec11506a61064041809c860f4c0c381430586ae5562118c129046102fe05e80bf168909b62eb826c860745a47af884e85d74b1c8f0418b8316404a173c41d14590b9623a8a3485c3170c97542b98862004c21942b7875a41ea159c49714a506fe22595ea836306fc7a841ad9b7e06c40d681bb1ea106c672581b11c790aae70593190e290a6615b970e852b21c48ba427f87c2270a137c45d0fe109963c48853056e3fa2129c41711a1081e2e186dd093a081c902962d248603d2125c6df08aa0a9c1558a43281d058e2e185cb02c5091e23b9421027a4cec17f927684834ed498f92e700e64c2ca034137888e10dc09b8306844f0edc8ba8515018e0014115420b898226da0fed1ad25b65b4a0f4cfc70e023f4a0cbc6c30b5502d6b018d87250900768d6830f062a214436f848d281e0d640f481970d8a16c43818789003a10940fe81db2a66094c6cf401d8dbe214436287030b621e24246940f097e113400e83eb03a202d20cbc1970cfe16d200ed53304a600720cbc35903d246b4187831510a21b7c246940f0e061a940cb81fd8966109422f87e724d907a68d687c5061e0c5436f848d10a2503c1ac91bb287219d42cb880d0ffe1c0c35086a50d8a1ed42da81e908be12cc132885b01160b849bc874c83d3505c349967f03bd065e13280b505c20072092c27306b204fc10d80890056065c09241e3811200ac092c1250101065e0cb81dd897200aa0cbc359011200ac25b9239032e086c09f93752856509c9188081052a04d4b8580bb049604bc7588eaf053238920cbc359011252a49ba9427027e393c7d882991fc1061e0f9830d2c1608d20a1d367234e48ca036d6872d35017e3839606809f292c5f1402d809e114424684bb009e00b43ce805f08ba11440cb83972cd20b9c4d7968303d201ac0368187169607740a18d3c83bb1144a244187acd20334016879d08ba114417381f503e21abcb57937b02ba061cc1d81dd127a28620eec02d1b1e1f446ca419783ee07cc079804f03e25cc44d94143832e36b413e8daa809f0c6c0fe913500be0c4c1ac8143091a0c6c02781dd066201aca4b91ad03c50776228845b03ba0014707820b258235fa0eed36b03b9082e304967082870c6c189845b03ee07cc246814303fa44841f541fd897235820a1c05f085e050a0cbc1f30422080460781fc8287017c1898359028607cc0fa957b03ee43746d88d3d1b56226c6cb414383ee07cc86e842f0285061e6a58197000a07a202fc05f030e1e2415b8dc080bf114402f944883c707c40f981d303c607f410282b30401061e228848d030e12ec2138187005a1e740fa81f705fa117422881f101ba358c010806d00de065c10582e7244226ca105c425084e0fdc0fa81f705fa07cc50d86770cfe06dc17280d2832f352cb568d591a9a350413f8d42830f07d40fb8d63004201ac0c384b900561aac352867f0e05061e0fb81f505fa061c0cb41dd9a7e4e346bf419783ea07dc17e81f1011207720a1cd3f284e35fa012c025057209042db4025891e034c0018197004a49dc98a966682670e841054025832e123c23981431f0e0a9c09980c9044e185416382350049050e0a1819701a6000c99d927700d60c3411381a48287065c2478473079a050c09942098c9e096a099c20f02661a7cb164143848e0104104814305b5) (ReplayFast.packedGroup 6 0x34c08281b9039e076c21182f7037e065c15942f78846076c0e7952d01a60b240ea883905ee454cbf48375070a183c7ec43859eae1f2c7aa43759f961f2c7e642f78846034c08281cf03b60ace13087ff033b3f6c1d58f58820b04143c4819c837f1b7c0dc419d83721b7c0df89b1020a067496c803f0372073c0ed83f726f216d499280d300221b142c9858702020accbe594b1070a1acc228927c856704140ed81b9033a06fc2da86c50e06073c96c80d302020b242c38593007e4c94adc89b1041a0fdc27a82b30d664644228927d07090ace27a883901a60fdc35782b3084620f41ba93fd07360e3c9d78a6100360bdc1f38b250f1e302a1bac38508ea49f2159c3f726f610ac1c2932d056506fe0df81050f1106fe0ce810503b64b641e0419d820a1e240dc86dd039e076c0ea83f706ea518c0ce803f088e26c4adc859326f24c940348b470c865f2c1c283c924fa06fc1b0844f0a810e161b182bf23a230042f28bfa833b04140ed8789078214648ae860b04260fdc892972d070a05cc0ce43c187823f247ea83f91f7d06761b091d10339111e01f839687830f04200843b1f750f067e383fb1f790dd63508a27286627f2082c20d03720fdc0828b6f0bca2dea082c5b100f20dd467f8d05017a0394082887b10fa435c44f83879922521a1bac5b109062604baa88f321ae573469043418dba48ac2a495d884f31b0c9bc8808834f1a8c0d340578dba015ca344265a0b6417c1fc9062847b41642009056841b06240dc420186aa0d0c60641ef839e06e437091af09322b5c98d41d38f6a3b4c7678ed71daa09e406841b9839e49dc1fb81cf03c6108c21281d3007a0dd40f7822f047a0d4424181b9094107be0f18423084a099401e81db039e074c04581d503de07b410080d31126093c1068813101e453c1a0855b2d1e18121a0c77d05930b247a9420d82024b4c8a78871138508062118425007a07b40ed81d51df6178c40a824f25a604bc6da41ef839e078c211842503a606dc24183c111e6435cae681d683a708340f7927704020d040e9426583c6109413241e3811210ac149820503c50c263ff82a11f45078e213829326ea04fc0ea802b0972078c11b877d088e3c8c7ce83870611078e213829326ea078c09f44478efa54b480644458a3e139202dc53900b5110629d805a887f14bc02d443d8a62016a21dc52d00b5021e043805a886f198402d44158cb2016a207c65700b51036295805a881314a402d44018a4e016a1fec52500b50fee291805a87f3148402d43f58a66016a1f3c77f00b50976338825c848b45cc122439188420e420acc02500f9055e0ab815885f711ac17d43df83562eb20bec17d2fb909062a3824087b718dc43442df8e7a0b7a0b9c6e302e506f605481bc87af00446cd43d18be2201216ac047282a283202bc6c30dba015c2e190df0ede18048ba800505a903be4eb80ee876f433c060409d843a027409f425d8b86160c931818304b90ba617483b706aa3962080c10113990f361538471091a117a1e4d7cb05d10f163d38ef287871e64359419d878606745c443c381c6039460943078dba0c1a1ddc7b5076f03440a58ec4810b021402d43ad8b1638fa1d1c7b5005e013c762423198b608c2173c05b0ef63fa204ac06501290b060f38ac501810a6602d87890f4107ae0ef81ea835f06bc87f8bac8487016c1218fc4848b45349768324846b141402d4205869e0d54102422b854209120dcc8f321ae57340dc422788162d7a0d7c1af083e106c2048ae6835f0b9c80040af8cd2016e02d80af19f1055667d95dc818f4fc42c640af818e02bc57d4137817a5642063c137299e04dc06383ad0ffe2c9c7fb41378532031e42881ae81674b0c09240af98761e2418580970106393202dc357018e120405790fd094e23cc47c88cf2292237c4ba805b15f602cc0698d17083a12043e1805101ce04dc53840b386ae02bc5b8805b15f622ec68c80c7090243f425388f5113e35d468981af0dbe0e8a02dc0c7090202bc5b890fd06ae129c47a889f1aea06bc02d874b1a25016e063848106ae02bc87e84a711e6237c46781af0cea034c059805b17bd02ce0d7945519ca10143808992815f06bc057822b29be6062057c49f035e02bc1ab80b3219e0d7c11340b3893e06bc0c480af06ae030420e80b317be091c99d815506be54c2113c7011f4d031e65180af9a2e02bc43a80c6816702cc68940af97be06bc063835709361b7c24f822716e2091c01e97dd235e2b7c06e8169095223e447b888111322bec9dd81071a2602bc39b916d0c9243da113c0c706ae02ec1138afb1b4a23e41e18c3a833307cc36f866d1c7e064c0cc8a9d1acd089e0d7945519ca2174bee40c7818e089c5b8822b97be127c0d7818906ae2bec20e91090951089e11380c717bd089e884984c818f07cc1db8b7118ee089c06390ff198d031e5b88227035e12643708ce508fe101451488f311be031ca8491af01a605a440583cb06ca3dbc66340c796e2089c672847f080a5d5451488f311be06bc24c86e10582034c0b98cc72b4e0eec11a822b018e344a1ddccc71a260dc61538f6f06e2189a160ccc71ede0d945388afa855f1264ad38f6f296e146a113c499035e1b8411394552a1233948d780d3087605a4157422786ae089c0698afb06ae049c6d288f71132)) (q (ReplayFast.packedGroup 6 0x2c2408f866d0b860664b39805682472144167846f074d014610e80c10b62014419f8aed0182087423a812315ee10141238a9108ce5a7c47c897511e6237c1ab847f0dce0c2c3ea87b9280e201c4088b030dea2b641b882ae824721441d382ce80a32c34028817915ee2af40f989e711e623dc5818865057a2b640918203081d0af607382f880a305e457b8abd08362c340f98aed21fe2b64240833909522c0c47c897511e645244678050824743fc55e812315d907a610e80d304061d942078b03046a07a2101c2dd043905e6581821d02f2034c36b82bd2f6a080a0bcc21d057a5ed442891ad02f22a54072952b2f6a05e40608aad0efa0d5483785b10f11080e1a78537235a2a4455587b90176080a15ec0d31606087415e82dd8b620302167c6c52fdd0af615e88510b710af611a941f1fa508e6153849321fe307a0bcc0c10b62132406086c50dbe1c0c0a28e0b04723f4c6e882bd01a6068c11a81791eb90af6312980b0b0e04b211cc6df01821b1438191bb05e6377c343880f057a164c2f384f52cd208e470e894b1b090af636f82f323764c64096c097025909962c385fa82f32ba40bc8aa2847b099411e83fb0876417215bc44b257d093e7cd860d1f3108de0418e431a7a0b6416e82cf1b2227aa117c0890079085e56b834a83db5becb3f41bd8bd640ca0a0c00901c30d5407041398876391a096c78901fd04563c483c082075c5c09d4009828202c4198800923ed029600097e1104620847ea4027a3d60592004c3310162516c0588027027202940bd8331091a444c3ff8115004e00241988e5115de040cae892071d8d02960bd80a50662123488981bd03da1ffc7288aef020604b476341ed8162009c09c41bd816212340138139022b0cc48898114814b0cc4058848d2226009c7019441284a05244f080150ffe05ec052811586aa0472052ce511fb62bbc90b85b10b2610fc7e04027804e19fc0528089022a0d5c1174115804e19fc33e867700060294069835703da224c12740a5804e19dc001867d0cfe0a4c069834f042e2d140448893046d009e08a80a5004d0456013833123ee19d4013867b00120cc421281db235a5b4ca2486df0ed254ccb3b84510df644b412490ed1c5a2f64a9484ff01fd000e00180d281ff0bdc7238e4d07f63922013c02701c30d5c61a4027804e021c3c483e71c99009e013801f040211d419881bc804f045433d80090ffe009c07091251e19038607f8ec701c235a43c48fc11f9e0fec7f24115822a0d4409f41bd89362a82004c009037a08061ab8200837b00240a0c44301620cc4a2d4009801202c61ab8115014b0a4c102402786ae28ca00fc355069e0d5c5fd4009814a0024bee80ed09325424b2994550dc207cc19882cb004e16c40de801f0ec237ac8d2870b09e654cc0a286ff0d66173c10f818c803f02c4a2a84992a12009c33f97dd01da029400482fd0b62594c19d82cb01a60cc42b28a7f09a2011402482b703ce10ac00f87b501a2193c7eb4027aca61264a84833b01a60c5cb2984992a1202c4a2a833b2fba0b2c37091af014a0af419882a72be6009c1b885b4804f1e24069833108560ba4324867b004e0adc26881410b7e04745998e9908222caa174c3c10092262a058c3310932029400497dd01da1b848d7950928aa0af4058867f0b620bf4a2d80d706a60ba418a82ec86a7444ca138553009a072c8fb42e981ae1ed42b293fd00920b04a2484b507260ba2058c4992a120cc406980a50dc2088c3c48317054e3e1c23895cf078202c402284f70b220f2218bc355069e1e24600830b046a3f220a0c1411c890bde17b8fbf07fa3f2217bc40d087a3eea0a0c07902823eac02283fd1f510ade1ab835518610ab60509207138203d214ec6dd1c7d01ae07b80f500d65ed214dc00509fd09e618b827920ee185c84042798c1e0ada12bce451f5a06d47a641ef810e021410841d98d8e000ca3180d283ab05ec7ca41cf8e3252620dfc565078106e699e8acf0ed207620cec471283905ee0dc805d020a07d4045808d084e10940e781db03aa05ec24891ad2da621440868be924da54cc95085cd0fce500c12b82fd055a117c25986fc82f706e402e8105084e10940e781db235a5b4c42886df021a1da46f9819701a6461408e819c82731b0c4ed410da35a276c6f986a113f9041602e81b903b616d436289da80bb06e40e781bf00ba4c6c0f795b880bb06fca9681050372073c0ed81d507ee06ac03c830b1b823cac7ea8f5304f2015c2078b9517ae0434537835311f223dc7ce88c710ca0d8414e829b05e2017409c817a84f30434185807904f22f545c98a6f06a623e447b8f9d118e21941b0829d05360bc402e8139081e05ea09cc05d021a224444a888b118204e441783c7303d09e62ec85d71fca5f9c7df420d944e518a0dfc08b2a5a041410681b9039e076c0ea81bf0b6209e41fb927717b60bdc211881507290bde5e68b2108fe5d545f141bf839e076c06981bf0a9204020dfc1cf24ee152498281f501160234a968105041a06e40e781db037e54ccb3b842b0b621ebc15982f7107220f41ba845911aa0a9c98493352e2645140988fa283eb07dc0fa82fc86eb11d422f941b27c20d840a6835a85ef11d436f80d3075e065c8a2819d04960bdc24d971306c204c217bcc5910990ace06b83a2837f) (q (ReplayFast.packedGroup 6 0x210c91540778016095c03b86791c15026e00584790d8e083c04483df002a10cc4d7831b01361c0412b409b8136002a006c00b08f21b1c10780c303e20a9c2498015064e0c940068a3907e208e441c88430bd21c0a044c537001501f623783b480f32abc94f402b87ea417a005c00b043a01f414980b300fa00ac21280b101720de41628f94805701f414980b300fa0a4c10d807d00f204d412f802b016202e405d81d707fe242c7ca81b702f61b9c99d813f059609da03cc0b100fa02e41bc804700c2380c15087ff092239fc0f189e080bf56641824039810a042a005c07d007203b402f834f068606ac0db827303e6002c10d83cd066a0b6c08b927680bf03b402f80cd011200e40d580791e4606dc0058d9d24ed01e6076808900be02e409a8039035607740db800b24ee01e481a834a81db06ac02f82130072034c0b78089017203340768109024a122412941099e960f4479140ed86aa04fa02fc0890072017c01281ab054a068c03c842f1e99017e044805e807300e407681b6807300e42db40ed80fa03b4044805f01da20545df86e3011206ac05c81d7045603942e185b70d9216e433796750d2e595c16a89b5027e356c9668da681db06ac04480ed026a033405c822b03ae11ac2db85b92cae1fb4128825e81db06ac044807d0922011c55840e39c7a3dec12b40478a6e011a04ec1c903d9011e015804701660a4c044812503ba0cc40308473004a05a43768e45051a038c2449679021101e620b840b04c5018629b806100060272030c06100f219dc29b809d827e020c10e407980f214dc04481ef010e02c414980b3023a1ffc04e407980c214dc701866f03dd018603080830a6e04fa030c1930a6e01e407680c1219e02cc06090cf04f64d34366848b01122784108813300c1064e29b85b70326081421790cf0a6e02cc0d842058a6e02220d8c49113c1064e86785371c064da405882a10ffe02cc7d1417980f2095c0d981b081db000c21292a880bf04fc239805f0166433c0158293018212e4023830f01061bb4722405f86aa122c4e980ed00be11cc0f889e10612433c6f18e8b01825ab416982371dda025c9bb855f0a92190c7b180d281db017c18490cf1bc603040418e432a5a4dcc8e8405f840a03b402f877d01063e743c485611c8503b62398542813b1e24185906c808f49dc25c812505e20cc41ae8089219e0a4c18780c10baa011c0db80e302de3bfc0698cb31ebe2efa040c5cb13f901b697a96d306c1005e00b8f711d56397c14896a31da9005e14b827d05123b3475496a31da10056a6a8014801701f4373800b004a04d4263958d02f20224036802b01720c3c00b84b92b66085c93b401780fa009400584c72b1a05e4044806d04e60d0c01580cd2676005c25a927706fa3c8c0c88d7315ae0e0a00bc089002d01b603e86e7066e56ca030c061068e3dc200bc13f010206ac066808308260d5473a806d1e69002eac6809d2b1a022401281610016544c076801682b3118c44b889911b623dca4f41578bb61102096c235213103b66b682091235032e4289444818b17bc9f240ab81560f0a030c21100bf08cc11f827a80a70564029802500be4da401e405f80a61b3402f84ab129e5084062872080bf014c370844b2c5a46bc06586e1089646bc23b822900a6433c366802503e24c8c08881570b620b8c03080070f6e03b40548315047a56ec71f805f249a088a030c0530dc2112c8d78477264604440ab85b12c5a113c11480f50dc258b418e812c80a700940c9822f00a61b1c030422f832600941174193832602241238193818200940708159032610a417183df1f290b8e01283b2832703040ac8317004a038449b83630f6a390c7cf808301a1032e36386e101961cb42c5879b0222064c5408d78847b508422586e10d8e54e48b681f305c60d148774223844608f20abd19d0bda055a18bc31700ca356c4bb916c862f1b8498d91af00c6112cb1440cd819a04d218ac0a90142167a180c63328a10be638083c085ef0c2c7ea42819a421e9c640400f9b7617ec3838281001e45d2176d5572f010b76a0f81de859f36f46d9843f02710a66a0f8298857b4c64a28884e855f0c645ae40318dba4b4401889fc815702ac3594227844e10642018b2885031c2427a857484832d143d38b74840f04a40958b1483d32e0409381c599a604a45ae41999c96100472441399c9a04e47254123815e392a06acec11d7a10ec76140cd824e02e2063c0850389011e0db816d04bd011638c94172b7900e6044982700a202e402386e7093a58b499d82ad00720334022959302e649dc17f80a102b207cc11585c3018e59d43b28baf01fd011ec1381590dce12740f9808901aa38fcab785b9304e056437381f300fa011c71f808901a9011e2b7982701120bc409289c109da544c0ac81f301aa595cb3a866f0602011c1e68987057e086a06ac7ff001605841508f2e80af271c3c8833a80a30144572821d03d2080c185805716121ffc21b87f50e3a1b9c24e90a50482035484f909707fa54b474f405783d2080c185805115ca087437381f3018219b42e18e3f040e131c2b88a9115da0a04235836707fe29d48aa87ed10e2047c1eb9175071618f446d880712fe20ba028c1e900a22b3410e8247152207cc060833f15da048c57b84052d6223d444f8ddd0336) (ReplayFast.packedGroup 6 0x2b6a187d68122723ad2184c0b10d0d0c061b1837b06c103fe6a7933a81630c040c980b102f2058c04b80ff01e6098a183c30b1d4902c60b181b10162179c3c4830b1b810c060b18788853704cc3c44267823e370a007c63905361dbca28800f22ea0014133429b8172161c180400f801e464a10ec15102f208748bb870705350b8e2e1977280570b8c183840900550c1e73c84011cf90be66de84011b6d0b860db8135231904e609c82e1087a0fd47de42f19fd2395421e8fc485d339341748fd485df026c2fd42e988123f22171d0631cf6103482e42e185c204e2059c0b320b6418c21f8e7c84a704e417083f5087a094a170cfd5087e3efa0ccc19907ea10347e342df836e04d404842d9979e5c5a165c763048d0a2601a850302a202e408781050b862d3c14f8257047d0a0e6fd80f704db0544087817b011a09ec08680cb01121a8c4d2844f08e20ca2082c78902a2041401a8503078104160828151007e2f7416f898284af06dc4d28637059505d605c815104f5045610485c30b6a161c12b40fb82360262034c0b90b6900d60348034804705440bd81e102ea008cb00409382f6260a034c2d902a201a40458114806b05440bd80350076078404680930c764b4c185878a812702343c4817b011a05441744035812615242b082891f9206ac305815102f60b640e4826d006a20ac84740358356182c0a8817b05b2072413689a5012602744158f3f05c64114141803501f640740a88821104e4284851909f0e920b8201ac0350e5622e448384450bb6208484f90a121464bcc41c909b0f964272171c151039206ac305817b05b209b441591692fc909b6839907720f209b479c4289812615240bd82e305123eaa16dc3a90ffd0a260a882890a920b6404e82da85c7024c2a485611f910b8697980de85b7190c41c882b213a209c3e5909f25e6426a04ec1b702a204d42e18b47169e0a1c04e809285b306dc0a882d9168e4de216cc2d923fa05ec7d542d985be47f47e4882b05be05448fe803f213215545ee8827213d0b567758ee310563bba169c0d102963b5a158d52105610b2e05c81f710d904de09b891d124a435c4538386855706dc15542c788ce5d22162c5c3050d089611287f504610aae09a82e0854b097c2a38bd08543026c15e429d8412046c21542978136213a081c76f0205002e391800a81030204005406d80da002a065c0cb00150a4ec01800a85230e0400540318062002a146c2f9001506e60dc800a85130d0400541d983b2002a106c20d00150a1e99e800a84fb0a74005410d821a002a13dc9db001501ae035800a831306240054279959e002a0d3c1a7001509de1d7800a84e70c1c0054267872e002a131c2ab0015007600e800a8497092c0054197832e002a12fd463001507f60fe800a827b04f4005417d82fa002a0c2c185001506360c6800a828b05140054257931e002a129c8cd00150946bf5800a848f5b4c005423f9dc2002a11eca75001508e6a2d800a846f437c0054233a882002a117d7b5001508aebd0800a845337d400542239bbe002a10ece050015086ea6a800a842f533c0054211a842002a107d42500150826a1c800a840b512400541efa2da002a0f6d26d0015078e908800a83bb48ac00541d7a35a002a0dbc6dd001506c637b800a832719b400541798cf6002a0b1c6790015054633a800a827f19cc00541358d86002a099c67f00150496370800a82372144005410f8b62002a084c703001503ce380800a81db1bfc00540d98df6002a064c6f90015030e363800a81731b1400540b38166416421e8e7a81670fd421d8e7681371b7c00540758646002a038c349155a0d3455a4029ad1e243a00ac3a50bfe5932006c00b0d8e11e4255800b002a11e4153800d09262914695400d802a0034942871301b10056867800b002a02cc4cc8089001a099c229842900ce01c403a802908f207c4060809b0cf2030a04dc0d3019209e2014c00b08f21b1c255800b001a005405c800500ea01c44cc81630cda27f2006c00b002a0edc0058015001a022421684530052026c23c82ef03e21b7c53082570236068c3498d5122c9038ea3d800a819352bc53040c3810a3912014c00b08f21b1c10780c3002a433c06084ab0136003404482a705de0ad41788453085a391404286790aba2664079947905b200a205cc00b08f20a9c363849b041e291416340298ffe3ff408e90191d1a421c81f8029095e35aa04dc00b002a11e4363809b012e19e44a884aa8137002c006801508f2026c05c962900c601a400580150112003421480c8819b3eb47a6860f1f550326005808901a6005423c81f1297e1b7c530810f08a620e413c40b98016003404d80150dba02cc01d8163139218fa059c00b08f251ea04dc00b002a11e417786c72f36588a006c00b08f21b1c00684aa80ef05e4071400d8016003406490cc801b433c005801501820224219847905de1b1c10780c3001a0b6403b86ed0222486c52082ff1b7202c404d83e51a6102c600586790b69026e00582a709260cbc2e884790d8e083c0618089002a03041ef843307720ad40f8917f01361be414385fb0e4a02c40008f8502a23dca058ce5b1cd23a147478e8707b23a0a04dd40f001501de005808907be005421981f1092611e436383f107d60dcc11c838301360d6c03b80971072)))) (q (q (ReplayFast.packedGroup 6 0x12004c1330485001e0a8803504be140c5e8400584864b1c2ac4003800a000c08d80cb013211c41ae40058006109400381fc8007000c0798179091a531c3ff80050012076c04c8ff7003a0472004c00302f203cc099800704c61ffc07980091fca3f3c2068e54801304740438e54800b0a6c001c009000e0014001817b0236075c13d821701964c74a9680b908e2035c3da9375002e09d40a582d4802f01fc0684009800a05ec07d4005800e005c01380290082085c04481d7048e09ec11c8ee92a6602e46fe80d703c600145f480091cb20b4a020c425004e03ea014c11b000e005c0df802701321094248820503fa113c1224027804e16d405c827a804f046c00b8027021e06fc014801b084e531c9f7839f2ef100a613b80292b1a08bc1de848f045205fc01680412d7a2b5a020c017004e043c0df8007000614040b2870b03ce5a4c9f14029834e005c013810f037e001c0018029084a0674a0e839f03ce079406b8dfd089e01240c0823b015a03dc1898ffd02963b6a014c017004e06fc00382472a6609ec1df81e2804f001c0018027021e14f4014804103d6091c213800722a2026c0cb8f7c808b1c64b6f4041895a12cc212842704ee001c00b81cb00e614748a787132d26117c01683bd03520464143880104b500b6053830d00d500a60138007229a005c0f381e5022201cc28e914f005206a411481028053122c1f6844d2839009e087800709720794039914f0e221c4c28e81e7022212dc258914d019203b401381a903e60ef451b86b30b9e006c10f94172edd009e00b870d10e204ea00bc247004e005c3c4810f05d610940f283e903ce001c0018f8705ea0b6403c837f008a035c730811b029608ac08e8ef0804f001c95040178ec64902003c0270f12009c0a88007026a006c2e185470aa600a412c87df0479001e01381510082109c00396ad0112005c25c84b3095a09dc1528153062a03bc34995c906b9005e01385610082109c21280b5000e043c03c8d651bf606dc00b811d005a075c24882051bd60adc963402d805a48340688046802f009c2b08041084e109405a80072d5a35940878dfb00c2265c06e802d241a089400b80091c5102d63b39287250a3df41484007804e01042138007016a509c08d80ef821e05440ec82a501ae154c196406180c20adc10240b5804e046c18a406181de0482020c02705960224020802702a215840f281e70306085c0b24041804e1e0c39f81510ac207940c780b5021e01e416c81e7029e05240208295008a398408e804782963bc2022d36701a1009e013804702f6011407d4047806a140c0a881b7026a006c2e18a97053e07245324045804e01140eb826d06360a0a022c105004f009c100842702a2002402280471f46390c7cd8f9d0ffe48741fa85c30a7a0962023c009008a054409840458402109c013937b084a054425c825f04121a84018804513d60472022c201084e12e410496fe804f01841288291040205440df842502ea109c14e945925a200240238027097212cc2568277041a52bc22f825705a20b34022874d0b2d095e06b942b050a0eea013c25104021094004804700c20a44213829d28b237ec0138aee80c308042128427053a095c08e404780c2011c721425784a20a44100842502a206fc968842709a227ac25c84ad285609dc10694af05ad09460a88250840305440f2820104a306fc31d8246840305440f281e702220804107c13504f50806024811b011227d20a9c2732302083200dc21702a6006a0f5c1eb03ef05ec0f041d3955e4f543da41c58296074a0a9c153041e043c0bc8135036e097c12885c3058a4e444ee87f909e214f4010825903ee0aac06f401b82f2083c00d849706da108c5e781f50ac24c24bf1820121fe007a0a0c1c51f35006e0bc820f02a6050400d8bcf03c2053c04593790ac20c5c4c6826b06c25f8a0e2c82b1f39006e1078141026a05e404d810901a6054c08783f702f6077c00d80010a3a20e40e291692542205c41e8a7f155e3e841b08363060209acad395d10351006e00d880b1855006e403816901361df44058ce314da23cc47c90d712ea1f543dc9407109e145c23e836101ee52ac959801b1755083e14c817902a6095c0bd820e84af054c0bc81df05ba1e242da829909ee032416f825704b90b7ea0f819983320ba216ec78902f2054c09a825f05be05ec16e8fdf1fd210047e943198136042216fc29902a605e410742998f12054c0bc82c505324b6409a82870d4e0a34084429982f2054c162829903bd018e03182ac817f0b7c05f80bb16e90b7e05f8c7a859f064c16f40918f12024214ac4710195084695d8160841f079c01f924483d30b1414f92cf037d009e5ec8026838b17143ef82788023004400284ff09f61c2c2c39612828f04a458a40b3838a0de409581e88123064c08782cf037e0b1404885c3026a06dc359858b028e01bc1eb8583041e064c08781bf22ba082486782110896113c41c832f06be56ec0594147832608f414a81be812308f43fb85c3032604d40a381530e522a740db810f01221e240df8319059e1aca18cc56f0ae207342898020862f04d40a389f685b35aa48d2842705b10c56a2182eb85d6075a016c0f7062a11c4246802d06b20a9c1958317269e5aba18bc2a706b212344d5934f28350c5607b8bd9133e) (q (ReplayFast.packedGroup 6 0x1c0388ec10f120012038c0bb00223202011c5b5002207e40aa80910b0e008c05780951d8236f413e80bb033a31f41ab80c6804716d4048858700220554563807115e202ec0118d571d822bfc207827d16010246008815502ca0c2c0488ac7017654b406a4091815e088202acf9b01e63e9a008c0110122030402a841d09065d546904055802234140fc8213023603e410980f70022024406081f9140a0454675816d1eba067c9c28054822b03048dd80d302de3d7411183e1052903e61258179048e12442388eb906b203e41e9897b2fe23bb4623409180220244066c4830c8a3482048c0031a0900460878011000e048c0038b0280231e2400282f6801f063c13e81150b120ccc0b2801101210016057840f086e034c0d481650332164c2c3800504fa17f44e84005817206a40b285870306066457f830b1b82003c09989c3000a03320d4c289059e2bfa0d3c46721b506865348e4a833b2da405d8c6a82eb47acabd409b913e35d2010c23f0b8604d40ba8511039a0674010408f8136023a045c09b0115011e04d8046833b026c1584197813606f20c7c09b075902ae04d80aa831b026c137418981360c0a0c3c09b032d060e04d8a728303026c124417f813635e20bdc09b2a4105e604d91aa82ef026c320416783e205da09dc26b06c1025606984150129023604d808d02760f6c149413981364cec24e80ff218628da099c09b0172066409c863527b1048e04280971caa03cc09140e9821e021a065c007021e1d940b34095810a084c0b78e4b012a3d42058c0b104f501b604d837d045e0ef40f9811b23561244001846f098204cc06580e906ba4a8c03693e082ef43fc00641758a1e16d20a0c1410101027696c809c82cf1e240cc402b8f1200aa0b2c7890271055e09f815586161e240798fe8825b026c1858789081e0af40964153821e054608d80b4829f043c05a41498326083a048c2cf0121033601e80cc803b007493b4147826a49fa0a2c193055505060c981e8800b00146c9413b82c629fa099c11b193904c60018cfe807b086c001803c825f04d42ff412989320ec2092c0030415048624c8186818b08dc11e819309e214f440280c4802f005c1bc80b30ffe000c0b087f51e5d005e1bc80b31a462e046248083002d04767ae817102de2f32088c23500b5017e02f81c0821317fc0c685c7020b0044b4d41038aa609c2080d309086503ee003868680e701cc0a340efad0e0682076d5d51f59023e09a85c3011d030e06190ee819b077c53581648193064c0d58085015e0c2c16787891d39031e20e84a911f223dc48c889910ca198c042830b038e055c41a40a38db205bc32d81290d7e059c21a80a32f7a20740aa40c585c6607205ac78905cd02b60bb8f5c814f026c17940a581361aca01fc03f2cbd028e30882a8813b1e24040408ba38a1d1c35985eb0ead020602e83c080ff1f7c0f640798b121ed2039c12b025e2a0a035c11f027901a6a01809b0f19018604d8dea80bb001c184404789720422020c0af018d00d601a800315ca026c08d80470412065c0208bc319ae0c2c042816f1ea6025472640498db20394b5f91a9115e1a6ca474047806a000c5728041008e02bc18580b11fa9011e09280350236065a020c035026a1e242ae827a806b0224001816115ca02cc08d8f3280530584013c11d127a3cba00ac1ab086200540418355004e00a47218497013637ac39f8c7b0f6a06ac91a82be805331ec3da81ab086600540418355005248d43be8ed520d602ec161824129f63dc2014c77d1cf9009e0d58431086657bc15a849701360de43c48deb0e7e1cf47b8830f1f2d005604181ab004e10c41b083630866124c1b682a7006a025cb4380291c02158c04d87611bd6004c69891a50e7e1abc352801505c900d61538d3d002500a61b18361035610cc153843100261df46e0402789724a9c25c80832a5a3952011c2c7221653ba00fd52d000e05040ea401da80e4cec06d83db015203b4c12401b849e0002008c1c90009001e14d8007026603cc00882f102660872008c0f3000e04cc0088e54800f074400340119fd210347e940058022043c002401786aa005a002c01d000e00442b0817b13060294002903b2a66006c90f4005800a0044003817b0ac2260c0f081f5014a007404d87df018a20e4069881301da152435980cd05920c444158fd8803b000c0038011011a15840bd81e11306357c00e93df014a06240fa808b000a00d404e850305b6020417e81650732008c0018189107a117c98488d50146007c0e2401d8022001c0bd81e113064f7c052808b00fe1dc49428815000e00440bd81e113064f7c0698549019a0b241479316802f02f4863963080230044281803525b100460028007019203b42da828901a654b41648101051a0be40fb85870d660994a59400781e6001600380050a9204cc00e80d2800b001c2da80b9000a005c0bc81db0362009c2ac953326f2019c22b8010804f001c3c492d9048500767ef8fd30c1e3d7200bc5b5001302e418c4005828a001409a800300ba001c06981d901b2078401d800923e237cc08087691b12500c4228797102e26e4ba5828a8013001c00280d9026a1a7c06980690a920404001805d2a5a0bcc81d8982800b001c04d810903ba54b40bc8005108e0bcc2a695330ab20022002c1791be6) (ReplayFast.packedGroup 6 0xf3c93e4039a83205a424a962f0cb6002c0d5803908ea0db402483dd049a4b8c07083f708ea00540d5811f079e18241d081c324fa2264557929f11ee27ac2548b2a80930db470780588073002c00a82af035610cc21c8fb48067002c0d5927706fa069408b80331ede1ffc00a81ab055e10b42298fb4806706ac93b931506fa411a00ac009021e001402580d30092119c20e963d11ea227c00a81ff0d1a1a440fd80b700b60024af088f71132236c479914906ae00e415a8be314ba131c0108d2119d2332402f803305f61fcc04180fd239e16b443187048097012420e963d11ea227c00a80092bc223dc44c865b2c96043c61e40158012043c0028127023e016c0048049083a58f447a889f2bc223dc44c803903f22f8c02584750042034c32d8c3d0eb2005420387ed292233a202dc049083a58f447a889f2bc20d5c4588d23021e0022024c00517b649dc004810f000a2f6c02480390012016c2638ce30b8604fc0fc81ab19fe00843608cc30432051a02dc0e10012342c087800517b607e40ca8a631146220403140498072012400282a7196e2f6a024c009021e00145ed804901a6196c24e81f3007206ac67f805b198611d4009845f19c60dbc0b880772c5e069202dc6c1082e14d46784049800a034c5ed849d001207cc01c80db25061da412589471986224c0c38d0a804312740b1847503e604d42e184c7028a0b840c680ab2a6a0dbc024807509e213bc02d802080eb170c14381130479016e0f982e102c613c4277861b01be08b2024c1f3093a11d409a80ab01b64a0c9f6817b13f206e201cc04918e201d4087804918e20d3c05d805b061602bc0428039019221fc06989170222341203ac7b503f2035c05d8cff19aa3b1202dc00500b601245ed8d0b0d7e329a02dcc710093001420e83571162016c5f7963d009223e444080bb00c74cec06e810680b71074b1e88f5113e01240cd835711f2220405d803903f2058c08780d7021606ec7604049af0a1074b1e88f5113e35d41ab88b1190a31ec024810f015d0126087841d2c7a23dc432889911f2246418580850082032402d88330c2e034a004c0af0f12008a002c04900c6043c00280090356039410980af010a01d404840638092046c004809500c633fa024c009012a084c04f814f03ae1ee4123880700c600240d5804903f200140728213010e045407c8ce9194a0d0c6d1408780c601240fc8c7b017e0d3c002804901ca1b6c88a89cf086a0c7a004c049000a039436d81a7001101be0488f1e8013018c043806f0012018c04381310616001c0028213013603dc24d80a30f120a240b98253239a066204dc00501ca5862043c00315ed0026004814f0181002603180090261018e0248005017a04dc03187cd139e376443e84350135018e024800501ca1b6c48a9461086a24bc45994868013001c00440038006054c0604049810e02840318049013a054454540a3825a034a040c7890542020204ec09d010f0284002804901ca1b6c24183571b1a021c59c40a1809200140508357019e106c59c40a180c6080c04ec04900062dba037c10f0261018e109800500de03dc0728063061602bc048970e80c7084c002806f01ee018c02480e5027e043c04e811b048e075c6c28f1f1b12198c3ca82e11701027604a806f009200145a480eb16cd01be037811b029e046c024821301f22d1406b87b5078a2dd2037c09500922dba031c0d30356196c0b780a1000a05bc07281ab04263d740ad8f10809300f403180d300de196c0b7809d0092028600280e5042601dc0ad8090813b018c069806f02de196c01e8213034601dc7ae406f807a02240378af6812303cc782407781e63d42031c09d00c501be01e80c1000a039436d848306ae36340748abc80c70014044803d01ca1b6c03180c1219e024457b4063812a022400280e500c63c440798f050cc6342a031c089014200f410991eb17b2030c156806300de055c17f8089007a01dc321881508610286002803d01ca1b6c10980e303de04f423087ff21b628cc7868ff701e62bdc5ec80a100c644840d6409d811200f4109809d0182025404f409d821e064c0f8800e80eb2a7c03a4095800a039436d841d0ba5012600291bb0446029c06988070f72196c02440919bae436a03ac0f31c95008e1858fe9061603cc7ea4011830e02d2002c00504262dec01e8b0300223414241841d013a58f406988f30046435c09f807501ee275c04a821480eb0044682800516f600f4581841d2c7a23e44ba88f311be0d5c24180911902059c6988ceb06ca05b41e58807188a34ec03a409d883a0d5c1764095883a0c140da8f048123004415a80051a0a2dec23283570e8600f447c8b0312ea55f420e80d30046024401e810f26260a043da87d31f621ee45df842c812300446828465000a2dec01e8b032afa034c011813f056a34a40489101021e1ed2048c00516f600f458180111a0a1194abe80d300460ad4087828080470d5c06380c91a510046002808916f500160028011026a008c038c16304f5008e0a8800480230014001801103f234a46408ddd0176008c58180a30cc6034c087813f01ae3b02011c8a311022c0c640808501760d3c0854005800a043c0668d04800b00440fc85b5000a5cc42c980232c4205540b240238b6a164c003816505120272002c5b50046))) (q (ReplayFast.packedGroup 6 0x292013c1350016123c00981ab0d5a170c0bf4025826a002c247962f03e6004c0d58149206a05fc98a944d26b90086008800d0016011c5624013802604d4058800a8027004c00580250ffe0044119800d0356449c0144013804a002c010848b2c5e544c11783bd03e606ac009803308e20d640138837005a117a013c00d0286009a019c00b004200940198037082e00d201bc00b002208cc0598f24804f1ffc00580110466009a019c00b091658bca89822f077a07cc0d584b3106e4af41ae4013804a002c010848b2c5e08bca8983bd03e606ac00984b3106e117c16b830d06b9004e00580110466003456280fb021e005c009402580160084a89822f077a07cc00881ab08de10841c4836d21a6155c094824d039e5622010c00b0042434c002802117de0094019800500160044119800d1622020c1aa8e36804300145f7800b002208cc0068021004a00cc58a8b110efa1fd40418e3b1aca38e2019c005004a198c008800d1e5238d40428083027e2e2c4498b94804b001400580110466081a010c0250016122c008800d08de6014210836d2e2e586c1f7870d0042563c0418d4522f5009620f8021800a2e62008c00b023600840d5802500220582012c089001500860058089004200940c380210066034c0058421035643548cc822f023900ce0108025021e06ac005846f2c660084012818721aa3b7401989ab072207f2019c021004a061c0d583cf001611bcb1990d51dba0014006802f009e1ed47598e2b03663b7a012c05d004900860108085001a1e241834025810a02bc0068ea08043061c005846f0356435401080252c660cf48b1402583564354005846f0842458c0f983bd091e4d4c0168210804304fc0b5800d80160094010800d03565a1c0198163011e03bc01b8041007602240ae4041804200cc0129152806f00dc8a9980100ce5d1201bc163048e07b42aa87e5025d00ce0058247000a002c006802517de00cc1198037035603bc02092e1008a098408d80051e8a42d43be8320808b00cc01b81ab004a002c237980503da59dca9981d70e261f9cb01862f00fa4dac12a8a671b11010601280d300160034020980502360472020c005001608cc0068bef0cc600940d58040806f00140058033046600345f78663004a00840d5813f006e010613080731e8100de010813f001a002c012803303565a1cc029623021900ce0d59687006e002a012c021001606ac019813f2d0e023c0128037807602240af4025800a00340d58033004204fc0478bef0cc600940058233228a4bcc384811b0922075c08782691ff603e4027802f1dcd00ce010800b006604d403840338016009403f848b0ffe11bc01998010842046c0eb931d097900ce00580250ffe01fc00681ab00ca0aec1f18388804b091c00540218356025a00ac00b004a1ed472082311d89004e01a800a801b002c123811b091e08bc1de81ab25fe5af404c83e10249002e0068053001a4cec01980130aaa002c019801309e201040108163001a07cc93b817d18ea154c03480a905de065c13f82c0802700340058021098e015c069865b006e00cc0b1849d03e600540d58013008a061439f9277167206241ce903107aa0402022c04100921ed402240498066002c0b1800d0042131c5e5856124ee034c32d849d03e600540d592ff054e2ce40d7818905720f8c0c54013809201040108033001a12740f9800b24ee0644025836d00aa074c0228f6f196e004a02ac80f2411012e0b18135021204143fe85c5050d0126006800b0042131c02b8037006612740308184808b0104005800d0042131c069865b0066058c00a82411fad01060878032804300cc087800b001a04d40d58021093a4cec0bf8a372cee03fa010c00b006600340d5802103e60b84062933b0073011451b4021801a07cc0058145007200cc00a802104823ec40d584308073005411340378016061c019c00d001606ac05780850f1200cc01b830b1d3a03cc75240378f1200fc5e5814124c20fcca0340338192002a006c00517b6001400a8b2100164c4c01980d30cb6002c0048163001a00145d980f7006e039c0374037800a2faa006c005001600240b1800d021e013c68d4033800a10741ab800b001207c4b1e88f912ea04d42e18033102a2efc11f87b90ed605ec3e4800d0fa6043c0274033800a07c400582e1083a00240d5842d006600340878079009e3ec2019c1ab085a10741ab83611f29002e002801500162fbc01b8033000a198c590806b000a1074b1e88f71132135a01bc00500162fbc1308bdb000a198c20e80370d7a2f0c1ab963d025600244df88f502b2070c403893302d241d42f080d30b7a04fc0bb4037800a107433183572c7a1d6400488f511ee232446d89331132219441a89e317861ddc3bc812b09f21e8c231838d038e0da41b59681006e01ec480890910aa215c43191cf0f3e0a8a019c00517b6002e0298033083a00540058b452c7a23e44408009069e2e04331805506be126499c810f01ba02fc083400b8072107400580490a6a0102024c89911ee58f2005c10f001500ce00a8b6e801700540058039083a0d5c5c086630066031c09f81ab01d900e600a800b16dd00ce069800b03e60054019849528324ce401c87ff2e2e31cc23a836d049a01249af83dd234a49f40a68b39261224fa024c00b0356) (q (ReplayFast.packedGroup 4 0x140048050801b07cc002c003000a2f6c0048005001a00f4555400d800a2c84006810f000a004400387890616008c6e08437081e2fbc00780d2802300140048aaa801b00145f195e1113e23d400c400b81c2000e00180098016003411780130356123cb178021001204fc0d2811702324c540b181f3002208cc07980d9021e005cb6796670156510c2378014801b0084006813f001100360098011001a002c0d581a3023602b2010c0050026002c0088233001a06ac0d68025004e067c0148021026a2fbc331802d005e3b02016c005004a00a4010813517de198c0068011002606b40d5800b0466009c0cf835901e20682014c00b047200140058011046600941598027804a003400881ad002606ac05c810f004202bc0ba97ec804b0034012810f015e02147254025801600441198025002e009c237847101ae0052013c00b091e0ef40f9800d002206b40098027005a117c08b8029285a01b41bb4029804e002c247962f077a07cc0068011158a004c11981ab0052010c21793af242500a60068011158a004c01380210d4206b4005848f2c5e06ac0f983bd005a117c41b80310466009400b80d7002a504c1ae8121009a040c4f5814b01a2099c7564027840a002a012c00b077a07cc0068011035a2b1409a8319096a009401382790072) (ReplayFast.packedGroup 3 0x20014c1380088003001400580070006034c24e933b06fa00044038297267e006c18d83608003000400785b5002254cc949800500060034004800f24ee005400980570272023409d4015802200240078005001a002cb3b95330f5e004c41c8015026a04e40c087631f410056009801510720034002837d2676007407a401580220014004800d0016001c007801f2a6649dc1358057027200ac949808c80270044002800b250659dcb60946a80230024ac68004800f001c004400f801e0034002810f093a609c04080b90b0e022c3c480070126032a007c005021e1d9405a8789051a03cc01f81988013)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37876 : (runProg 6 (evenMask 217) (s37876,get4 s37876 0) p37876).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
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
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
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
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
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
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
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
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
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
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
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
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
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
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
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
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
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
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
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
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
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
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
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
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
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
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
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
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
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
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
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
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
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
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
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
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4145 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4181 := (m.poolC true [13, 61] [16] 0 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4245 := (m.poolC true [14, 61] [16] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4273 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4305 := (m.poolC true [19, 61] [16] 0 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4421 := (m.poolC true [25, 26] [16] 0 0 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4505 := (m.poolC true [26, 61] [16] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4545 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4613 := (m.poolC true [37, 61] [16] 0 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5907 := (m.poolC false [23] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6303 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [60] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6315 := (m.poolC false [15, 34] [60] 0 0 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6323 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6327 := (m.poolC false [15, 51] [60] 0 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 58] [60] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6677 := (m.poolC false [53, 57] [12] 0 0 (by decide))
  have Z6679 := (m.poolC false [53, 57] [60] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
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
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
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
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h8 h16 h56 h60 h62 h64 h72 h80 h84 h103 h104 h120 h124 h126 h127
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u40 := (R u104 Z2030 104)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u125 := (R u127 (R u109 (R u93 Z3147 93) 109) 127)
  have good : Claims4 f s37876 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z2996 u124 124),Z7495,(R u1 Z5 1)⟩,⟨(R Z695 u16 16),(R Z4292 u84 84),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1418,(R (R Z5319 u84 84) u103 103),Z1418,Z1418⟩,⟨Z2184,Z6474,Z2184,Z2184⟩⟩,⟨⟨(R u8 Z152 8),Z3395,Z7716,(R u8 Z152 8)⟩,⟨Z997,(R (R Z4704 u62 62) u126 126),Z997,Z997⟩,⟨(R u29 Z1555 29),(R (R (R Z5486 u62 62) u103 103) u126 126),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R Z2289 u124 124),(R Z6828 u64 64),(R Z2289 u124 124),(R Z2289 u124 124)⟩⟩,⟨⟨(R u8 Z359 8),Z3632,(R u8 Z359 8),(R u8 Z359 8)⟩,⟨Z1169,(R Z5030 u103 103),Z1169,Z1169⟩,⟨Z1763,(R Z5725 u103 103),Z1763,Z1763⟩,⟨(R u104 Z2478 104),(R (R Z7072 u16 16) u80 80),(R u104 Z2478 104),(R u104 Z2478 104)⟩⟩,⟨⟨Z541,Z3860,Z541,Z541⟩,⟨Z1321,(R (R Z5176 u62 62) u126 126),Z1321,Z1321⟩,⟨(R Z1947 u40 40),Z6150,(R Z1947 u40 40),(R Z1947 u40 40)⟩,⟨(R (R Z2675 u120 120) u124 124),(R (R (R Z7410 u16 16) u64 64) u80 80),(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u60 Z3061 60),Z7550,(R u65 Z34 65)⟩,⟨Z768,(R (R Z4364 u62 62) u126 126),Z768,Z768⟩,⟨Z1440,(R Z5347 u84 84),Z1440,Z1440⟩,⟨Z2214,Z6677,Z2214,Z2214⟩⟩,⟨⟨(R u65 Z221 65),Z3454,Z7780,(R u65 Z221 65)⟩,⟨(R u29 Z1044 29),Z4928,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R Z1627 u16 16),(R Z5543 u103 103),(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u109 Z2314 109),(R Z6868 u64 64),(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨Z465,Z3674,Z465,Z465⟩,⟨Z1190,(R (R Z5071 u62 62) u126 126),Z1190,Z1190⟩,⟨Z1820,(R (R (R Z5794 u62 62) u103 103) u126 126),Z1820,Z1820⟩,⟨(R u113 Z2519 113),(R (R Z7173 u16 16) u80 80),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z560,(R Z4091 u103 103),Z560,Z560⟩,⟨Z1347,Z5213,Z1347,Z1347⟩,⟨Z1989,Z6258,Z1989,Z1989⟩,⟨Z2744,(R (R Z7430 u16 16) u80 80),Z2744,Z2744⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R u127 Z3246 127),Z7586,(R u65 Z66 65)⟩,⟨Z901,(R (R Z4508 u62 62) u126 126),Z901,Z901⟩,⟨(R u29 Z1474 29),(R (R Z5391 u84 84) u103 103),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2238,(R (R Z6780 u16 16) u80 80),Z2238,Z2238⟩⟩,⟨⟨Z267,Z3505,Z267,Z267⟩,⟨Z1111,Z4954,Z1111,Z1111⟩,⟨(R Z1656 u80 80),Z5603,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u45 Z2338 45),(R (R Z6939 u16 16) u80 80),(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨Z489,Z3721,Z489,Z489⟩,⟨(R u56 Z1210 56),Z5093,(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨Z1847,Z5978,Z1847,Z1847⟩,⟨(R u113 Z2553 113),Z7275,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R Z586 u16 16),Z4167,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1369,Z5242,Z1369,Z1369⟩,⟨(R u45 Z2090 45),(R (R Z6326 u16 16) u80 80),(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨(R u56 Z2794 56),(R (R Z7450 u16 16) u80 80),(R u56 Z2794 56),(R u56 Z2794 56)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3327,(R Z7659 u64 64),(R u1 Z104 1)⟩,⟨Z959,(R (R Z4615 u62 62) u126 126),Z959,Z959⟩,⟨Z1500,Z5438,Z1500,Z1500⟩,⟨(R u60 Z2256 60),Z6801,(R u60 Z2256 60),(R u60 Z2256 60)⟩⟩,⟨⟨(R u8 Z305 8),Z3574,(R u8 Z305 8),(R u8 Z305 8)⟩,⟨Z1139,(R Z4983 u103 103),Z1139,Z1139⟩,⟨Z1734,Z5658,Z1734,Z1734⟩,⟨(R u109 Z2412 109),Z6989,(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨Z508,Z3763,Z508,Z508⟩,⟨(R (R (R Z1252 u72 72) u84 84) u120 120),(R Z5130 u103 103),(R (R (R Z1252 u72 72) u84 84) u120 120),(R (R (R Z1252 u72 72) u84 84) u120 120)⟩,⟨(R u104 Z1863 104),Z6062,(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨(R u113 Z2602 113),Z7318,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R Z614 u80 80),Z4232,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨Z1396,(R Z5277 u103 103),Z1396,Z1396⟩,⟨Z2159,Z6382,Z2159,Z2159⟩,⟨(R u113 Z2927 113),(R (R Z7474 u16 16) u80 80),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u60 Z3003 60),Z7501,(R u65 Z21 65)⟩,⟨(R Z718 u80 80),(R (R (R Z4308 u62 62) u84 84) u126 126),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u60 Z1422 60),(R Z5327 u84 84),(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨Z2188,Z6534,Z2188,Z2188⟩⟩,⟨⟨Z165,Z3412,Z7721,Z165⟩,⟨Z1001,Z4909,Z1001,Z1001⟩,⟨(R u29 Z1567 29),(R (R Z5501 u62 62) u126 126),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R Z2293 u124 124),Z6833,(R Z2293 u124 124),(R Z2293 u124 124)⟩⟩,⟨⟨(R (R (R u8 Z378 8) u16 16) u40 40),Z3641,(R (R (R u8 Z378 8) u16 16) u40 40),(R (R (R u8 Z378 8) u16 16) u40 40)⟩,⟨Z1173,(R (R Z5040 u62 62) u126 126),Z1173,Z1173⟩,⟨Z1788,Z5733,Z1788,Z1788⟩,⟨(R u113 Z2507 113),(R (R Z7077 u16 16) u80 80),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z545,Z3866,Z545,Z545⟩,⟨Z1328,(R Z5194 u84 84),Z1328,Z1328⟩,⟨(R u104 Z1953 104),(R (R Z6174 u16 16) u80 80),(R u104 Z1953 104),(R u104 Z1953 104)⟩,⟨(R (R (R Z2679 u84 84) u120 120) u124 124),(R (R Z7416 u16 16) u80 80),(R (R (R Z2679 u84 84) u120 120) u124 124),(R (R (R Z2679 u84 84) u120 120) u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u60 Z3068 60),(R Z7556 u64 64),(R u1 Z38 1)⟩,⟨(R Z774 u80 80),(R (R Z4416 u62 62) u126 126),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R Z1460 u84 84),(R Z5358 u84 84),(R Z1460 u84 84),(R Z1460 u84 84)⟩,⟨Z2220,Z6719,Z2220,Z2220⟩⟩,⟨⟨(R u65 Z233 65),Z3460,(R Z7822 u64 64),(R u65 Z233 65)⟩,⟨(R u93 Z1076 93),Z4932,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R (R Z1631 u16 16) u64 64),(R Z5561 u103 103),(R (R Z1631 u16 16) u64 64),(R (R Z1631 u16 16) u64 64)⟩,⟨(R u109 Z2319 109),Z6887,(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨Z472,Z3682,Z472,Z472⟩,⟨Z1197,(R Z5076 u84 84),Z1197,Z1197⟩,⟨Z1827,(R (R (R Z5821 u62 62) u103 103) u126 126),Z1827,Z1827⟩,⟨(R u49 Z2524 49),(R (R Z7195 u16 16) u80 80),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z564,(R (R Z4115 u62 62) u126 126),Z564,Z564⟩,⟨Z1352,(R (R Z5220 u62 62) u126 126),Z1352,Z1352⟩,⟨(R Z1999 u40 40),(R (R Z6294 u16 16) u80 80),(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨(R Z2759 u62 62),(R (R Z7434 u16 16) u80 80),(R Z2759 u62 62),(R Z2759 u62 62)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R u127 (R Z3259 u125 125) 127),(R Z7617 u64 64),(R u65 Z70 65)⟩,⟨Z908,(R (R Z4546 u62 62) u126 126),Z908,Z908⟩,⟨(R u29 Z1483 29),(R (R (R Z5401 u62 62) u84 84) u126 126),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨Z2242,(R (R Z6784 u16 16) u80 80),Z2242,Z2242⟩⟩,⟨⟨Z290,Z3528,Z290,Z290⟩,⟨Z1119,Z4959,Z1119,Z1119⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5623 u62 62) u126 126),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u109 Z2360 109),(R (R Z6944 u16 16) u80 80),(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨Z496,Z3733,Z496,Z496⟩,⟨(R u56 Z1214 56),Z5104,(R u56 Z1214 56),(R u56 Z1214 56)⟩,⟨(R u104 Z1851 104),Z5994,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u113 Z2557 113),(R (R Z7294 u16 16) u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z593,(R (R Z4183 u62 62) u126 126),Z593,Z593⟩,⟨Z1382,(R Z5250 u103 103),Z1382,Z1382⟩,⟨(R u109 Z2121 109),(R (R Z6338 u16 16) u80 80),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R (R Z2836 u103 103) u120 120),(R (R Z7455 u16 16) u80 80),(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3337,(R Z7672 u64 64),(R u65 Z118 65)⟩,⟨(R Z983 u84 84),(R (R (R Z4642 u62 62) u103 103) u126 126),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R u29 Z1505 29),(R (R Z5452 u62 62) u126 126),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u60 Z2262 60),Z6807,(R u60 Z2262 60),(R u60 Z2262 60)⟩⟩,⟨⟨Z316,Z3591,Z316,Z316⟩,⟨Z1144,(R Z4994 u103 103),Z1144,Z1144⟩,⟨Z1749,(R (R Z5678 u62 62) u126 126),Z1749,Z1749⟩,⟨Z2435,Z7019,Z2435,Z2435⟩⟩,⟨⟨Z512,Z3774,Z512,Z512⟩,⟨(R u29 Z1260 29),(R Z5140 u103 103),(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨(R u45 Z1873 45),Z6090,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u113 Z2612 113),Z7346,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z618,(R (R Z4248 u62 62) u126 126),Z618,Z618⟩,⟨Z1406,(R Z5287 u103 103),Z1406,Z1406⟩,⟨Z2166,Z6410,Z2166,Z2166⟩,⟨(R u113 Z2939 113),(R (R (R Z7478 u16 16) u64 64) u80 80),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u127 Z3042 127),(R Z7511 u64 64),(R u65 Z25 65)⟩,⟨Z722,Z4326,Z722,Z722⟩,⟨(R u60 Z1426 60),(R Z5331 u84 84),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨Z2199,Z6554,Z2199,Z2199⟩⟩,⟨⟨(R Z189 u72 72),Z3424,Z7735,(R Z189 u72 72)⟩,⟨Z1005,(R (R Z4919 u62 62) u126 126),Z1005,Z1005⟩,⟨(R u127 (R u93 Z1583 93) 127),Z5525,(R u127 (R u93 Z1583 93) 127),(R u127 (R u93 Z1583 93) 127)⟩,⟨(R u45 Z2299 45),(R Z6838 u64 64),(R u45 Z2299 45),(R u45 Z2299 45)⟩⟩,⟨⟨(R u65 Z434 65),Z3649,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1179,(R Z5057 u84 84),Z1179,Z1179⟩,⟨Z1800,(R (R Z5745 u62 62) u126 126),Z1800,Z1800⟩,⟨(R u113 Z2511 113),(R (R (R Z7081 u16 16) u64 64) u80 80),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z550,Z4050,Z550,Z550⟩,⟨Z1336,(R (R Z5200 u84 84) u103 103),Z1336,Z1336⟩,⟨(R u104 Z1962 104),Z6198,(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨(R u113 Z2713 113),(R (R Z7421 u16 16) u80 80),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R u60 Z3075 60) u64 64),Z7571,(R u1 Z42 1)⟩,⟨(R u49 (R u1 Z849 1) 49),(R (R Z4462 u62 62) u126 126),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R (R Z1464 u84 84) u124 124),(R Z5366 u84 84),(R (R Z1464 u84 84) u124 124),(R (R Z1464 u84 84) u124 124)⟩,⟨Z2225,Z6735,Z2225,Z2225⟩⟩,⟨⟨(R u8 Z249 8),Z3465,(R Z7832 u64 64),(R u8 Z249 8)⟩,⟨(R u93 Z1088 93),(R Z4939 u84 84),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1641,(R (R Z5579 u62 62) u126 126),Z1641,Z1641⟩,⟨(R u109 Z2326 109),Z6911,(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨Z479,Z3707,Z479,Z479⟩,⟨Z1201,(R (R Z5080 u84 84) u103 103),Z1201,Z1201⟩,⟨Z1834,Z5838,Z1834,Z1834⟩,⟨(R u49 Z2529 49),(R (R Z7200 u16 16) u80 80),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z569,(R Z4128 u84 84),Z569,Z569⟩,⟨Z1356,Z5230,Z1356,Z1356⟩,⟨(R u104 Z2067 104),(R (R Z6306 u16 16) u80 80),(R u104 Z2067 104),(R u104 Z2067 104)⟩,⟨(R (R Z2782 u120 120) u126 126),(R (R Z7439 u16 16) u80 80),(R (R Z2782 u120 120) u126 126),(R (R Z2782 u120 120) u126 126)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R u127 Z3300 127),Z7637,(R u1 Z89 1)⟩,⟨(R Z930 u84 84),Z4563,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R u93 Z1487 93),Z5426,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2246,(R (R Z6790 u16 16) u80 80),Z2246,Z2246⟩⟩,⟨⟨(R Z294 u72 72),Z3538,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1125,(R Z4971 u103 103),Z1125,Z1125⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5633,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u45 Z2383 45),Z6953,(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨Z500,Z3739,Z500,Z500⟩,⟨(R u8 Z1218 8),(R (R Z5113 u62 62) u126 126),(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨(R u104 Z1855 104),Z6018,(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨(R u49 Z2577 49),(R (R Z7300 u16 16) u80 80),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z600,Z4196,Z600,Z600⟩,⟨Z1386,Z5259,Z1386,Z1386⟩,⟨Z2136,(R (R (R Z6346 u16 16) u64 64) u80 80),Z2136,Z2136⟩,⟨(R u56 Z2853 56),(R (R Z7459 u16 16) u80 80),(R u56 Z2853 56),(R u56 Z2853 56)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3352,Z7685,(R u65 Z128 65)⟩,⟨Z988,(R (R Z4666 u62 62) u126 126),Z988,Z988⟩,⟨(R u93 Z1528 93),(R (R Z5462 u62 62) u126 126),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨Z2272,Z6815,Z2272,Z2272⟩⟩,⟨⟨(R Z347 u72 72),Z3613,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1148,(R Z5004 u103 103),Z1148,Z1148⟩,⟨Z1753,(R (R Z5696 u62 62) u126 126),Z1753,Z1753⟩,⟨(R (R (R Z2459 u16 16) u40 40) u64 64),Z7028,(R (R (R Z2459 u16 16) u40 40) u64 64),(R (R (R Z2459 u16 16) u40 40) u64 64)⟩⟩,⟨⟨Z522,Z3826,Z522,Z522⟩,⟨(R u93 Z1287 93),(R (R Z5155 u62 62) u126 126),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u109 Z1906 109),Z6114,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 Z2616 113),(R (R Z7399 u16 16) u80 80),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z4260 u84 84),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1410,Z5298,Z1410,Z1410⟩,⟨Z2175,Z6430,Z2175,Z2175⟩,⟨(R u60 Z2950 60),(R (R Z7484 u16 16) u80 80),(R u60 Z2950 60),(R u60 Z2950 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R u60 Z3054 60),Z7519,(R u65 Z29 65)⟩,⟨(R Z747 u16 16),(R Z4338 u103 103),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1430,(R Z5340 u84 84),Z1430,Z1430⟩,⟨Z2210,Z6586,Z2210,Z2210⟩⟩,⟨⟨(R (R Z193 u72 72) u84 84),Z3434,Z7776,(R (R Z193 u72 72) u84 84)⟩,⟨Z1009,Z4924,Z1009,Z1009⟩,⟨(R u93 Z1593 93),Z5533,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u45 Z2304 45),Z6849,(R u45 Z2304 45),(R u45 Z2304 45)⟩⟩,⟨⟨(R u65 Z447 65),Z3656,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1183,Z5062,Z1183,Z1183⟩,⟨(R Z1814 u103 103),(R (R Z5772 u62 62) u126 126),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2515 113),Z7107,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z556,Z4075,Z556,Z556⟩,⟨Z1343,(R (R (R Z5206 u62 62) u84 84) u126 126),Z1343,Z1343⟩,⟨(R u104 Z1966 104),Z6238,(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R u113 Z2726 113),(R (R Z7425 u16 16) u80 80),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u127 Z3242 127),Z7581,(R u65 Z62 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4471,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1470 29),(R Z5377 u84 84),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2232,Z6758,Z2232,Z2232⟩⟩,⟨⟨(R u8 Z259 8),Z3495,(R Z7847 u64 64),(R u8 Z259 8)⟩,⟨Z1102,(R Z4945 u84 84),Z1102,Z1102⟩,⟨Z1650,Z5593,Z1650,Z1650⟩,⟨(R u45 Z2331 45),(R (R Z6934 u16 16) u80 80),(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨Z483,Z3715,Z483,Z483⟩,⟨Z1206,(R (R (R Z5086 u62 62) u84 84) u126 126),Z1206,Z1206⟩,⟨(R Z1843 u40 40),Z5907,(R Z1843 u40 40),(R Z1843 u40 40)⟩,⟨(R u113 Z2549 113),Z7239,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z579,Z4146,Z579,Z579⟩,⟨Z1360,Z5237,Z1360,Z1360⟩,⟨(R (R u104 (R (R Z2081 u72 72) u103 103) 104) u120 120),(R (R Z6315 u16 16) u80 80),(R (R u104 (R (R Z2081 u72 72) u103 103) 104) u120 120),(R (R u104 (R (R Z2081 u72 72) u103 103) 104) u120 120)⟩,⟨Z2787,(R (R (R Z7443 u16 16) u64 64) u80 80),Z2787,Z2787⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3319,Z7645,(R u1 Z100 1)⟩,⟨Z934,(R (R Z4584 u62 62) u126 126),Z934,Z934⟩,⟨(R u93 Z1493 93),Z5433,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨Z2251,Z6794,Z2251,Z2251⟩⟩,⟨⟨Z298,Z3543,Z298,Z298⟩,⟨Z1133,(R (R Z4977 u62 62) u126 126),Z1133,Z1133⟩,⟨Z1723,(R (R Z5645 u62 62) u126 126),Z1723,Z1723⟩,⟨(R u45 Z2395 45),Z6979,(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨Z504,Z3759,Z504,Z504⟩,⟨Z1229,(R Z5119 u103 103),Z1229,Z1229⟩,⟨Z1859,Z6046,Z1859,Z1859⟩,⟨(R u49 Z2588 49),(R (R Z7304 u16 16) u80 80),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z607,Z4215,Z607,Z607⟩,⟨Z1391,Z5263,Z1391,Z1391⟩,⟨Z2152,Z6362,Z2152,Z2152⟩,⟨Z2893,(R (R Z7470 u16 16) u80 80),Z2893,Z2893⟩⟩⟩,⟨⟨⟨Z141,Z3366,Z7699,Z141⟩,⟨Z993,(R (R Z4687 u62 62) u126 126),Z993,Z993⟩,⟨(R u93 Z1534 93),Z5474,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨Z2279,Z6820,Z2279,Z2279⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),Z3617,(R (R Z351 u72 72) u103 103),(R (R Z351 u72 72) u103 103)⟩,⟨Z1161,(R Z5013 u103 103),Z1161,Z1161⟩,⟨Z1759,(R (R Z5715 u62 62) u126 126),Z1759,Z1759⟩,⟨(R u104 Z2469 104),(R (R Z7068 u16 16) u80 80),(R u104 Z2469 104),(R u104 Z2469 104)⟩⟩,⟨⟨Z531,Z3832,Z531,Z531⟩,⟨Z1307,(R Z5166 u103 103),Z1307,Z1307⟩,⟨Z1931,Z6130,Z1931,Z1931⟩,⟨(R u60 (R u56 Z2639 56) 60),(R (R Z7405 u16 16) u80 80),(R u60 (R u56 Z2639 56) 60),(R u60 (R u56 Z2639 56) 60)⟩⟩,⟨⟨Z671,(R Z4272 u84 84),Z671,Z671⟩,⟨Z1414,(R Z5315 u84 84),Z1414,Z1414⟩,⟨Z2179,Z6454,Z2179,Z2179⟩,⟨Z2992,(R (R (R Z7488 u16 16) u64 64) u80 80),Z2992,Z2992⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z2997 u126 126),Z7496,(R u1 Z18 1)⟩,⟨Z696,(R (R (R Z4305 u62 62) u84 84) u126 126),Z696,Z696⟩,⟨Z1419,(R Z5320 u84 84),Z1419,Z1419⟩,⟨Z2185,Z6478,Z2185,Z2185⟩⟩,⟨⟨(R u8 Z158 8),Z3397,(R Z7717 u64 64),(R u8 Z158 8)⟩,⟨Z998,Z4904,Z998,Z998⟩,⟨(R u29 Z1556 29),Z5489,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨Z2290,Z6829,Z2290,Z2290⟩⟩,⟨⟨(R u8 Z365 8),Z3633,(R u8 Z365 8),(R u8 Z365 8)⟩,⟨Z1170,(R (R (R Z5034 u62 62) u103 103) u126 126),Z1170,Z1170⟩,⟨Z1765,(R Z5727 u103 103),Z1765,Z1765⟩,⟨(R Z2484 u80 80),(R (R Z7073 u16 16) u80 80),(R Z2484 u80 80),(R Z2484 u80 80)⟩⟩,⟨⟨Z542,Z3861,Z542,Z542⟩,⟨Z1322,(R (R Z5181 u62 62) u126 126),Z1322,Z1322⟩,⟨(R Z1948 u40 40),Z6154,(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R (R (R Z2676 u84 84) u120 120) u124 124),(R (R Z7411 u16 16) u80 80),(R (R (R Z2676 u84 84) u120 120) u124 124),(R (R (R Z2676 u84 84) u120 120) u124 124)⟩⟩⟩,⟨⟨⟨Z35,(R u60 Z3062 60),(R Z7551 u64 64),Z35⟩,⟨(R Z771 u80 80),Z4378,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1442,(R (R (R Z5350 u62 62) u84 84) u126 126),Z1442,Z1442⟩,⟨Z2217,Z6679,Z2217,Z2217⟩⟩,⟨⟨(R u65 Z226 65),Z3455,(R Z7781 u64 64),(R u65 Z226 65)⟩,⟨(R u29 Z1050 29),(R Z4929 u103 103),(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨(R Z1628 u64 64),(R (R Z5549 u62 62) u126 126),(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u109 Z2315 109),Z6871,(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨Z466,Z3675,Z466,Z466⟩,⟨Z1193,(R Z5073 u84 84),Z1193,Z1193⟩,⟨Z1821,(R (R Z5800 u62 62) u126 126),Z1821,Z1821⟩,⟨(R u113 Z2521 113),(R (R Z7190 u16 16) u80 80),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z561,Z4094,Z561,Z561⟩,⟨Z1348,(R Z5214 u103 103),Z1348,Z1348⟩,⟨Z1994,Z6270,Z1994,Z1994⟩,⟨(R u56 Z2746 56),(R (R Z7431 u16 16) u80 80),(R u56 Z2746 56),(R u56 Z2746 56)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u127 Z3254 127),(R Z7587 u64 64),(R u65 Z67 65)⟩,⟨Z905,Z4515,Z905,Z905⟩,⟨(R u29 Z1475 29),(R (R Z5392 u84 84) u103 103),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨Z2239,(R (R Z6781 u16 16) u80 80),Z2239,Z2239⟩⟩,⟨⟨Z281,Z3506,Z281,Z281⟩,⟨Z1114,Z4955,Z1114,Z1114⟩,⟨(R Z1657 u80 80),(R (R Z5606 u62 62) u126 126),(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u109 Z2356 109),(R (R Z6940 u16 16) u80 80),(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨Z491,Z3724,Z491,Z491⟩,⟨(R u56 (R u8 Z1211 8) 56),(R Z5094 u103 103),(R u56 (R u8 Z1211 8) 56),(R u56 (R u8 Z1211 8) 56)⟩,⟨Z1848,Z5982,Z1848,Z1848⟩,⟨(R u113 Z2554 113),(R Z7277 u64 64),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R Z588 u16 16),Z4168,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1374,(R (R Z5245 u62 62) u126 126),Z1374,Z1374⟩,⟨(R u109 Z2110 109),(R (R Z6327 u16 16) u80 80),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u56 Z2797 56),(R (R Z7451 u16 16) u80 80),(R u56 Z2797 56),(R u56 Z2797 56)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3328,Z7667,(R u65 Z115 65)⟩,⟨Z960,(R (R Z4616 u62 62) u126 126),Z960,Z960⟩,⟨(R u29 Z1501 29),(R (R Z5441 u62 62) u126 126),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u60 Z2258 60),Z6803,(R u60 Z2258 60),(R u60 Z2258 60)⟩⟩,⟨⟨(R u8 Z308 8),Z3575,(R u8 Z308 8),(R u8 Z308 8)⟩,⟨Z1140,Z4986,Z1140,Z1140⟩,⟨Z1735,(R (R Z5661 u62 62) u126 126),Z1735,Z1735⟩,⟨(R u127 (R u109 Z2420 109) 127),(R Z6991 u64 64),(R u127 (R u109 Z2420 109) 127),(R u127 (R u109 Z2420 109) 127)⟩⟩,⟨⟨Z509,Z3764,Z509,Z509⟩,⟨(R (R (R Z1253 u72 72) u84 84) u120 120),Z5131,(R (R (R Z1253 u72 72) u84 84) u120 120),(R (R (R Z1253 u72 72) u84 84) u120 120)⟩,⟨Z1864,Z6078,Z1864,Z1864⟩,⟨(R u113 Z2603 113),Z7336,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z615,(R (R Z4245 u62 62) u126 126),Z615,Z615⟩,⟨Z1401,(R (R Z5283 u62 62) u126 126),Z1401,Z1401⟩,⟨Z2160,Z6390,Z2160,Z2160⟩,⟨(R u113 Z2928 113),(R (R Z7475 u16 16) u80 80),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u60 Z3009 60),Z7505,(R u65 Z22 65)⟩,⟨(R Z719 u80 80),Z4314,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u60 Z1423 60),(R Z5328 u84 84),(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨Z2189,Z6542,Z2189,Z2189⟩⟩,⟨⟨Z176,Z3413,(R Z7722 u64 64),Z176⟩,⟨Z1002,Z4910,Z1002,Z1002⟩,⟨(R u93 Z1580 93),(R (R Z5519 u62 62) u126 126),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R Z2294 u124 124),Z6834,(R Z2294 u124 124),(R Z2294 u124 124)⟩⟩,⟨⟨(R (R (R u8 Z379 8) u16 16) u40 40),Z3642,(R (R (R u8 Z379 8) u16 16) u40 40),(R (R (R u8 Z379 8) u16 16) u40 40)⟩,⟨Z1175,Z5042,Z1175,Z1175⟩,⟨Z1789,(R (R Z5736 u62 62) u126 126),Z1789,Z1789⟩,⟨(R u113 Z2508 113),(R (R Z7078 u16 16) u80 80),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z546,Z3868,Z546,Z546⟩,⟨Z1330,(R Z5195 u84 84),Z1330,Z1330⟩,⟨(R u104 Z1954 104),Z6178,(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R (R (R Z2680 u84 84) u120 120) u124 124),(R (R Z7417 u16 16) u80 80),(R (R (R Z2680 u84 84) u120 120) u124 124),(R (R (R Z2680 u84 84) u120 120) u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u60 Z3072 60),Z7558,(R u1 Z39 1)⟩,⟨Z776,Z4421,Z776,Z776⟩,⟨(R (R Z1461 u84 84) u124 124),(R (R (R Z5361 u62 62) u84 84) u126 126),(R (R Z1461 u84 84) u124 124),(R (R Z1461 u84 84) u124 124)⟩,⟨Z2222,Z6726,Z2222,Z2222⟩⟩,⟨⟨(R u65 Z239 65),Z3462,(R Z7826 u64 64),(R u65 Z239 65)⟩,⟨(R u93 Z1077 93),(R (R Z4935 u62 62) u126 126),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R (R Z1632 u16 16) u64 64),(R (R (R Z5564 u62 62) u103 103) u126 126),(R (R Z1632 u16 16) u64 64),(R (R Z1632 u16 16) u64 64)⟩,⟨(R u109 Z2321 109),Z6889,(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨Z475,Z3683,Z475,Z475⟩,⟨Z1198,(R Z5077 u84 84),Z1198,Z1198⟩,⟨Z1828,(R Z5823 u103 103),Z1828,Z1828⟩,⟨(R u49 Z2525 49),(R (R Z7196 u16 16) u80 80),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z565,(R (R Z4116 u62 62) u126 126),Z565,Z565⟩,⟨Z1353,Z5223,Z1353,Z1353⟩,⟨(R Z2000 u40 40),(R (R Z6298 u16 16) u80 80),(R Z2000 u40 40),(R Z2000 u40 40)⟩,⟨Z2770,(R (R Z7435 u16 16) u80 80),Z2770,Z2770⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R u127 (R Z3260 u125 125) 127),Z7618,(R u65 Z71 65)⟩,⟨Z926,(R (R Z4547 u62 62) u126 126),Z926,Z926⟩,⟨(R u93 Z1484 93),(R (R (R Z5406 u62 62) u84 84) u126 126),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2243,(R (R Z6786 u16 16) u80 80),Z2243,Z2243⟩⟩,⟨⟨Z291,Z3531,Z291,Z291⟩,⟨Z1121,Z4961,Z1121,Z1121⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5625 u103 103),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u109 Z2362 109),(R (R (R Z6945 u16 16) u64 64) u80 80),(R u109 Z2362 109),(R u109 Z2362 109)⟩⟩,⟨⟨Z497,Z3735,Z497,Z497⟩,⟨(R u8 Z1215 8),Z5106,(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨Z1852,Z6002,Z1852,Z1852⟩,⟨(R u113 Z2558 113),(R (R Z7295 u16 16) u80 80),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z594,(R (R Z4184 u62 62) u126 126),Z594,Z594⟩,⟨Z1383,Z5253,Z1383,Z1383⟩,⟨(R u109 Z2122 109),(R (R Z6341 u16 16) u80 80),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u56 Z2841 56),(R (R Z7456 u16 16) u80 80),(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3339,Z7673,(R u65 Z125 65)⟩,⟨(R Z984 u84 84),(R (R (R Z4643 u62 62) u103 103) u126 126),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R u29 Z1506 29),(R Z5456 u103 103),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨Z2264,Z6811,Z2264,Z2264⟩⟩,⟨⟨Z320,Z3594,Z320,Z320⟩,⟨Z1145,Z4997,Z1145,Z1145⟩,⟨Z1750,(R (R (R Z5685 u62 62) u103 103) u126 126),Z1750,Z1750⟩,⟨(R (R Z2456 u40 40) u64 64),(R Z7021 u64 64),(R (R Z2456 u40 40) u64 64),(R (R Z2456 u40 40) u64 64)⟩⟩,⟨⟨Z513,Z3811,Z513,Z513⟩,⟨(R u29 Z1261 29),Z5141,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R u45 Z1885 45),Z6102,(R u45 Z1885 45),(R u45 Z1885 45)⟩,⟨(R u113 Z2613 113),Z7351,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z4254 u84 84),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1407,(R (R (R Z5290 u62 62) u103 103) u126 126),Z1407,Z1407⟩,⟨Z2170,Z6414,Z2170,Z2170⟩,⟨(R Z2942 u125 125),(R (R Z7481 u16 16) u80 80),(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u127 Z3043 127),Z7515,(R u65 Z26 65)⟩,⟨Z724,Z4330,Z724,Z724⟩,⟨Z1427,(R (R Z5332 u84 84) u103 103),Z1427,Z1427⟩,⟨Z2204,Z6574,Z2204,Z2204⟩⟩,⟨⟨(R (R Z190 u72 72) u84 84),Z3427,(R Z7740 u64 64),(R (R Z190 u72 72) u84 84)⟩,⟨Z1006,(R Z4921 u84 84),Z1006,Z1006⟩,⟨(R u93 Z1590 93),Z5527,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u45 Z2300 45),Z6839,(R u45 Z2300 45),(R u45 Z2300 45)⟩⟩,⟨⟨(R u65 Z440 65),Z3651,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1180,Z5058,Z1180,Z1180⟩,⟨Z1811,(R (R Z5759 u62 62) u126 126),Z1811,Z1811⟩,⟨(R u113 Z2512 113),Z7082,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z551,Z4051,Z551,Z551⟩,⟨Z1337,(R Z5201 u84 84),Z1337,Z1337⟩,⟨(R u104 Z1963 104),Z6206,(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R u113 Z2714 113),(R (R (R Z7422 u16 16) u64 64) u80 80),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R u60 Z3077 60) u64 64),Z7572,(R u1 Z43 1)⟩,⟨(R u49 (R u1 Z850 1) 49),(R (R Z4463 u62 62) u126 126),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R (R Z1465 u84 84) u124 124),(R Z5368 u84 84),(R (R Z1465 u84 84) u124 124),(R (R Z1465 u84 84) u124 124)⟩,⟨Z2229,Z6736,Z2229,Z2229⟩⟩,⟨⟨(R u8 Z250 8),Z3467,Z7840,(R u8 Z250 8)⟩,⟨Z1091,(R Z4940 u84 84),Z1091,Z1091⟩,⟨Z1643,Z5587,Z1643,Z1643⟩,⟨(R (R u109 Z2328 109) u125 125),Z6927,(R (R u109 Z2328 109) u125 125),(R (R u109 Z2328 109) u125 125)⟩⟩,⟨⟨Z480,Z3708,Z480,Z480⟩,⟨Z1203,(R Z5081 u84 84),Z1203,Z1203⟩,⟨Z1838,(R (R Z5841 u62 62) u126 126),Z1838,Z1838⟩,⟨(R u49 Z2530 49),(R (R (R Z7201 u16 16) u64 64) u80 80),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z573,Z4132,Z573,Z573⟩,⟨Z1357,(R (R Z5233 u62 62) u126 126),Z1357,Z1357⟩,⟨(R u104 (R (R Z2078 u72 72) u103 103) 104),(R (R Z6310 u16 16) u80 80),(R u104 (R (R Z2078 u72 72) u103 103) 104),(R u104 (R (R Z2078 u72 72) u103 103) 104)⟩,⟨(R Z2783 u120 120),(R (R Z7440 u16 16) u80 80),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R (R Z3316 u120 120) u124 124) u126 126),Z7640,(R u1 Z90 1)⟩,⟨(R Z931 u84 84),Z4564,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R u93 Z1489 93),(R (R Z5429 u62 62) u126 126),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u60 Z2248 60),(R (R Z6791 u16 16) u80 80),(R u60 Z2248 60),(R u60 Z2248 60)⟩⟩,⟨⟨(R Z295 u72 72),Z3539,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1127,Z4972,Z1127,Z1127⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5636 u62 62) u126 126),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u45 Z2384 45),Z6959,(R u45 Z2384 45),(R u45 Z2384 45)⟩⟩,⟨⟨Z501,Z3741,Z501,Z501⟩,⟨(R u56 Z1219 56),Z5115,(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨(R u104 Z1856 104),Z6030,(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨(R u49 Z2578 49),(R (R Z7301 u16 16) u80 80),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z601,Z4200,Z601,Z601⟩,⟨Z1388,(R Z5260 u103 103),Z1388,Z1388⟩,⟨Z2144,Z6350,Z2144,Z2144⟩,⟨(R (R u56 (R Z2864 u40 40) 56) u64 64),(R (R (R Z7460 u16 16) u64 64) u80 80),(R (R u56 (R Z2864 u40 40) 56) u64 64),(R (R u56 (R Z2864 u40 40) 56) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3355,Z7688,(R u65 Z129 65)⟩,⟨Z990,(R (R Z4667 u62 62) u126 126),Z990,Z990⟩,⟨(R u93 Z1529 93),Z5464,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨Z2273,(R Z6817 u64 64),Z2273,Z2273⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z3614,(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨Z1154,Z5005,Z1154,Z1154⟩,⟨Z1754,(R (R Z5700 u62 62) u126 126),Z1754,Z1754⟩,⟨(R (R (R Z2460 u16 16) u40 40) u64 64),(R Z7030 u64 64),(R (R (R Z2460 u16 16) u40 40) u64 64),(R (R (R Z2460 u16 16) u40 40) u64 64)⟩⟩,⟨⟨Z525,Z3827,Z525,Z525⟩,⟨(R u93 Z1292 93),Z5158,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u109 Z1917 109),Z6118,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u113 Z2617 113),(R (R Z7400 u16 16) u80 80),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z4264 u84 84),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1411,(R (R Z5301 u62 62) u126 126),Z1411,Z1411⟩,⟨Z2176,Z6434,Z2176,Z2176⟩,⟨(R u60 Z2961 60),(R (R (R Z7485 u16 16) u64 64) u80 80),(R u60 Z2961 60),(R u60 Z2961 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R u60 Z3055 60),(R Z7521 u64 64),(R u65 Z30 65)⟩,⟨(R Z748 u16 16),(R Z4340 u103 103),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u60 Z1431 60),(R Z5341 u84 84),(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨Z2211,Z6630,Z2211,Z2211⟩⟩,⟨⟨Z194,Z3437,Z7777,Z194⟩,⟨Z1014,Z4925,Z1014,Z1014⟩,⟨(R u127 (R u93 Z1594 93) 127),(R Z5534 u103 103),(R u127 (R u93 Z1594 93) 127),(R u127 (R u93 Z1594 93) 127)⟩,⟨(R u45 Z2306 45),Z6850,(R u45 Z2306 45),(R u45 Z2306 45)⟩⟩,⟨⟨(R u65 Z452 65),Z3660,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1184,Z5064,Z1184,Z1184⟩,⟨Z1815,(R (R Z5777 u62 62) u126 126),Z1815,Z1815⟩,⟨(R u113 Z2516 113),Z7111,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z557,Z4079,Z557,Z557⟩,⟨Z1344,Z5209,Z1344,Z1344⟩,⟨Z1968,Z6242,Z1968,Z1968⟩,⟨(R Z2731 u125 125),(R (R Z7427 u16 16) u80 80),(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u127 Z3243 127),Z7582,(R u65 Z63 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R (R Z4505 u62 62) u126 126),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1471 29),(R (R (R Z5380 u62 62) u84 84) u126 126),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨Z2235,Z6761,Z2235,Z2235⟩⟩,⟨⟨(R u8 Z261 8),Z3496,(R Z7852 u64 64),(R u8 Z261 8)⟩,⟨Z1106,(R Z4947 u84 84),Z1106,Z1106⟩,⟨(R Z1653 u80 80),(R (R Z5596 u62 62) u126 126),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u45 Z2333 45),(R (R Z6935 u16 16) u80 80),(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨Z485,Z3716,Z485,Z485⟩,⟨(R u8 Z1207 8),Z5088,(R u8 Z1207 8),(R u8 Z1207 8)⟩,⟨(R Z1844 u40 40),Z5954,(R Z1844 u40 40),(R Z1844 u40 40)⟩,⟨(R u113 Z2550 113),Z7245,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z580,Z4151,Z580,Z580⟩,⟨Z1362,Z5238,Z1362,Z1362⟩,⟨(R (R u104 (R Z2082 u72 72) 104) u120 120),(R (R Z6321 u16 16) u80 80),(R (R u104 (R Z2082 u72 72) 104) u120 120),(R (R u104 (R Z2082 u72 72) 104) u120 120)⟩,⟨(R u56 Z2790 56),(R (R Z7444 u16 16) u80 80),(R u56 Z2790 56),(R u56 Z2790 56)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3320,Z7646,(R u1 Z101 1)⟩,⟨Z936,Z4595,Z936,Z936⟩,⟨(R u93 Z1494 93),Z5434,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u60 Z2252 60),Z6795,(R u60 Z2252 60),(R u60 Z2252 60)⟩⟩,⟨⟨(R Z299 u72 72),Z3564,(R Z299 u72 72),(R Z299 u72 72)⟩,⟨Z1134,Z4979,Z1134,Z1134⟩,⟨Z1729,Z5654,Z1729,Z1729⟩,⟨(R u45 Z2397 45),Z6985,(R u45 Z2397 45),(R u45 Z2397 45)⟩⟩,⟨⟨Z505,Z3760,Z505,Z505⟩,⟨(R (R Z1248 u72 72) u84 84),Z5122,(R (R Z1248 u72 72) u84 84),(R (R Z1248 u72 72) u84 84)⟩,⟨Z1860,Z6050,Z1860,Z1860⟩,⟨(R u49 Z2589 49),(R (R Z7305 u16 16) u80 80),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z611,Z4216,Z611,Z611⟩,⟨Z1393,(R (R Z5266 u62 62) u126 126),Z1393,Z1393⟩,⟨Z2156,Z6366,Z2156,Z2156⟩,⟨(R u49 Z2902 49),(R (R Z7471 u16 16) u80 80),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩⟩,⟨⟨⟨(R u8 Z146 8),Z3392,Z7703,(R u8 Z146 8)⟩,⟨Z994,(R (R Z4688 u62 62) u126 126),Z994,Z994⟩,⟨(R Z1552 u126 126),(R (R Z5479 u62 62) u126 126),(R Z1552 u126 126),(R Z1552 u126 126)⟩,⟨Z2281,Z6822,Z2281,Z2281⟩⟩,⟨⟨(R Z352 u103 103),Z3618,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1165,(R (R Z5019 u62 62) u126 126),Z1165,Z1165⟩,⟨Z1760,(R Z5717 u103 103),Z1760,Z1760⟩,⟨(R u104 Z2472 104),(R (R Z7069 u16 16) u80 80),(R u104 Z2472 104),(R u104 Z2472 104)⟩⟩,⟨⟨Z534,Z3841,Z534,Z534⟩,⟨Z1309,(R (R (R Z5170 u62 62) u103 103) u126 126),Z1309,Z1309⟩,⟨Z1943,Z6134,Z1943,Z1943⟩,⟨(R u60 (R u56 Z2645 56) 60),(R (R Z7406 u16 16) u80 80),(R u60 (R u56 Z2645 56) 60),(R u60 (R u56 Z2645 56) 60)⟩⟩,⟨⟨(R Z692 u16 16),(R Z4273 u84 84),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨Z1415,(R Z5316 u84 84),Z1415,Z1415⟩,⟨Z2180,Z6458,Z2180,Z2180⟩,⟨(R (R Z2993 u124 124) u126 126),Z7489,(R (R Z2993 u124 124) u126 126),(R (R Z2993 u124 124) u126 126)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R Z2998 u124 124) u126 126),Z7498,(R u65 Z19 65)⟩,⟨Z714,(R (R (R Z4306 u62 62) u84 84) u126 126),Z714,Z714⟩,⟨(R u60 Z1420 60),(R Z5322 u84 84),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨Z2186,(R Z6490 u64 64),Z2186,Z2186⟩⟩,⟨⟨(R u8 Z159 8),Z3399,Z7718,(R u8 Z159 8)⟩,⟨Z999,(R Z4905 u84 84),Z999,Z999⟩,⟨(R u29 Z1564 29),(R (R Z5492 u62 62) u126 126),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R Z2291 u124 124),Z6830,(R Z2291 u124 124),(R Z2291 u124 124)⟩⟩,⟨⟨(R (R (R u8 Z375 8) u16 16) u40 40),Z3637,(R (R (R u8 Z375 8) u16 16) u40 40),(R (R (R u8 Z375 8) u16 16) u40 40)⟩,⟨Z1171,Z5036,Z1171,Z1171⟩,⟨Z1770,(R (R (R Z5730 u62 62) u103 103) u126 126),Z1770,Z1770⟩,⟨(R u49 Z2505 49),(R (R Z7075 u16 16) u80 80),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z543,Z3863,Z543,Z543⟩,⟨Z1323,(R (R Z5185 u62 62) u126 126),Z1323,Z1323⟩,⟨(R Z1950 u40 40),(R Z6166 u64 64),(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R (R Z2677 u84 84) u120 120),(R (R Z7412 u16 16) u80 80),(R (R Z2677 u84 84) u120 120),(R (R Z2677 u84 84) u120 120)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u60 Z3066 60),Z7552,(R u1 Z36 1)⟩,⟨(R Z772 u80 80),(R (R Z4414 u62 62) u126 126),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1445,(R Z5352 u84 84),Z1445,Z1445⟩,⟨Z2218,Z6714,Z2218,Z2218⟩⟩,⟨⟨(R u65 Z227 65),Z3456,Z7820,(R u65 Z227 65)⟩,⟨(R u29 Z1057 29),Z4930,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R (R Z1629 u16 16) u64 64),(R (R Z5557 u62 62) u126 126),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u109 Z2317 109),(R Z6873 u64 64),(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨Z469,Z3679,Z469,Z469⟩,⟨Z1195,(R Z5074 u84 84),Z1195,Z1195⟩,⟨Z1822,(R (R Z5805 u62 62) u126 126),Z1822,Z1822⟩,⟨Z2522,(R (R Z7191 u16 16) u80 80),Z2522,Z2522⟩⟩,⟨⟨Z562,Z4095,Z562,Z562⟩,⟨Z1349,Z5215,Z1349,Z1349⟩,⟨Z1996,Z6278,Z1996,Z1996⟩,⟨(R u56 Z2747 56),(R (R Z7432 u16 16) u80 80),(R u56 Z2747 56),(R u56 Z2747 56)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u127 Z3255 127),Z7598,(R u65 Z68 65)⟩,⟨Z906,(R Z4523 u103 103),Z906,Z906⟩,⟨(R u29 Z1476 29),(R (R (R (R Z5395 u62 62) u84 84) u103 103) u126 126),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨Z2240,(R (R Z6782 u16 16) u80 80),Z2240,Z2240⟩⟩,⟨⟨Z282,Z3508,Z282,Z282⟩,⟨Z1116,Z4956,Z1116,Z1116⟩,⟨(R Z1658 u80 80),(R Z5609 u103 103),(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u109 Z2357 109),(R (R Z6941 u16 16) u80 80),(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨Z492,Z3726,Z492,Z492⟩,⟨Z1212,(R (R Z5100 u62 62) u126 126),Z1212,Z1212⟩,⟨(R u104 Z1849 104),Z5986,(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨(R u113 Z2555 113),(R Z7291 u64 64),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R Z590 u16 16),(R (R Z4181 u62 62) u126 126),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1377,Z5247,Z1377,Z1377⟩,⟨(R u109 Z2115 109),(R (R Z6330 u16 16) u80 80),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u127 Z2828 127),(R (R (R Z7452 u16 16) u64 64) u80 80),(R u127 Z2828 127),(R u127 Z2828 127)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3333,Z7670,(R u65 Z116 65)⟩,⟨Z962,(R Z4627 u103 103),Z962,Z962⟩,⟨(R u29 Z1502 29),Z5443,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u60 Z2259 60),(R Z6805 u64 64),(R u60 Z2259 60),(R u60 Z2259 60)⟩⟩,⟨⟨(R u8 Z309 8),Z3579,(R u8 Z309 8),(R u8 Z309 8)⟩,⟨Z1142,(R (R Z4989 u62 62) u126 126),Z1142,Z1142⟩,⟨Z1736,(R (R Z5670 u62 62) u126 126),Z1736,Z1736⟩,⟨(R u109 Z2421 109),Z7016,(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨Z510,Z3765,Z510,Z510⟩,⟨Z1254,(R (R Z5136 u62 62) u126 126),Z1254,Z1254⟩,⟨Z1868,Z6082,Z1868,Z1868⟩,⟨(R u113 Z2604 113),(R Z7342 u64 64),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R Z616 u80 80),(R (R Z4246 u62 62) u126 126),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨Z1402,(R Z5285 u103 103),Z1402,Z1402⟩,⟨Z2162,Z6402,Z2162,Z2162⟩,⟨(R u113 Z2933 113),(R (R Z7476 u16 16) u80 80),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u127 Z3037 127),Z7506,(R u65 Z23 65)⟩,⟨(R Z720 u80 80),Z4316,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨Z1424,(R Z5329 u84 84),Z1424,Z1424⟩,⟨Z2197,Z6546,Z2197,Z2197⟩⟩,⟨⟨Z182,Z3417,Z7730,Z182⟩,⟨Z1003,Z4914,Z1003,Z1003⟩,⟨(R u93 Z1581 93),Z5521,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u45 Z2297 45),Z6836,(R u45 Z2297 45),(R u45 Z2297 45)⟩⟩,⟨⟨(R u1 Z408 1),Z3644,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1177,(R (R Z5045 u62 62) u126 126),Z1177,Z1177⟩,⟨Z1791,Z5738,Z1791,Z1791⟩,⟨(R u113 Z2509 113),(R (R Z7079 u16 16) u80 80),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z547,Z3875,Z547,Z547⟩,⟨Z1333,(R Z5196 u84 84),Z1333,Z1333⟩,⟨Z1957,Z6182,Z1957,Z1957⟩,⟨(R u49 Z2682 49),(R (R Z7419 u16 16) u80 80),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R u60 Z3073 60) u64 64),(R Z7565 u64 64),(R u1 Z40 1)⟩,⟨(R u49 (R u1 Z840 1) 49),(R Z4439 u103 103),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1462 u124 124),(R Z5363 u84 84),(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨Z2223,(R (R Z6733 u16 16) u80 80),Z2223,Z2223⟩⟩,⟨⟨Z244,Z3463,Z7830,Z244⟩,⟨(R u93 Z1082 93),(R Z4937 u84 84),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1637,(R (R Z5570 u62 62) u126 126),Z1637,Z1637⟩,⟨(R u109 Z2322 109),(R (R Z6902 u16 16) u80 80),(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨Z476,Z3684,Z476,Z476⟩,⟨Z1199,(R Z5078 u84 84),Z1199,Z1199⟩,⟨Z1832,(R (R (R Z5826 u62 62) u103 103) u126 126),Z1832,Z1832⟩,⟨(R u49 Z2526 49),(R (R Z7197 u16 16) u80 80),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z567,Z4123,Z567,Z567⟩,⟨Z1354,Z5224,Z1354,Z1354⟩,⟨(R Z2001 u40 40),(R (R Z6302 u16 16) u80 80),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨Z2779,(R (R Z7437 u16 16) u80 80),Z2779,Z2779⟩⟩⟩,⟨⟨⟨Z87,(R u127 (R Z3261 u125 125) 127),Z7620,Z87⟩,⟨Z927,(R (R Z4548 u62 62) u126 126),Z927,Z927⟩,⟨(R u93 Z1485 93),(R (R (R Z5410 u62 62) u84 84) u126 126),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2244,(R (R Z6787 u16 16) u80 80),Z2244,Z2244⟩⟩,⟨⟨Z292,Z3534,Z292,Z292⟩,⟨Z1122,(R (R Z4964 u62 62) u126 126),Z1122,Z1122⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5627 u103 103),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u109 Z2364 109),Z6946,(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨Z498,Z3737,Z498,Z498⟩,⟨(R u56 Z1216 56),(R Z5107 u103 103),(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨Z1853,Z6006,Z1853,Z1853⟩,⟨Z2574,(R (R Z7296 u16 16) u80 80),Z2574,Z2574⟩⟩,⟨⟨Z595,(R Z4192 u84 84),Z595,Z595⟩,⟨Z1384,(R (R Z5256 u62 62) u126 126),Z1384,Z1384⟩,⟨(R u109 Z2128 109),(R (R Z6342 u16 16) u80 80),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u56 Z2844 56),(R (R Z7457 u16 16) u80 80),(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3341,Z7675,(R u65 Z126 65)⟩,⟨(R Z985 u84 84),(R (R (R Z4644 u62 62) u103 103) u126 126),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R u29 Z1508 29),Z5457,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨Z2269,Z6812,Z2269,Z2269⟩⟩,⟨⟨Z340,Z3595,Z340,Z340⟩,⟨Z1146,(R (R Z5000 u62 62) u126 126),Z1146,Z1146⟩,⟨Z1751,(R (R Z5691 u62 62) u126 126),Z1751,Z1751⟩,⟨(R (R Z2457 u16 16) u40 40),Z7024,(R (R Z2457 u16 16) u40 40),(R (R Z2457 u16 16) u40 40)⟩⟩,⟨⟨Z518,Z3817,Z518,Z518⟩,⟨(R u93 Z1281 93),Z5143,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u45 Z1886 45),Z6106,(R u45 Z1886 45),(R u45 Z1886 45)⟩,⟨(R u113 Z2614 113),(R Z7382 u64 64),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z4256 u84 84),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1408,Z5292,Z1408,Z1408⟩,⟨Z2171,Z6422,Z2171,Z2171⟩,⟨Z2946,(R (R (R Z7482 u16 16) u64 64) u80 80),Z2946,Z2946⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u127 Z3044 127),Z7516,(R u65 Z27 65)⟩,⟨(R Z745 u16 16),Z4334,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u60 Z1428 60),(R Z5335 u84 84),(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨Z2207,Z6578,Z2207,Z2207⟩⟩,⟨⟨(R Z191 u84 84),Z3428,Z7748,(R Z191 u84 84)⟩,⟨Z1007,Z4922,Z1007,Z1007⟩,⟨(R u93 Z1591 93),(R (R Z5530 u62 62) u126 126),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u45 Z2302 45),Z6841,(R u45 Z2302 45),(R u45 Z2302 45)⟩⟩,⟨⟨(R u65 Z441 65),Z3652,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1181,Z5060,Z1181,Z1181⟩,⟨(R Z1812 u103 103),(R Z5763 u103 103),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2513 113),Z7083,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z554,Z4062,Z554,Z554⟩,⟨Z1341,(R Z5202 u84 84),Z1341,Z1341⟩,⟨(R u104 Z1964 104),Z6210,(R u104 Z1964 104),(R u104 Z1964 104)⟩,⟨(R u113 Z2719 113),(R (R Z7423 u16 16) u80 80),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R u60 Z3078 60) u64 64),Z7575,(R u1 Z44 1)⟩,⟨(R u113 (R u65 Z866 65) 113),(R (R Z4464 u62 62) u126 126),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1468 29),(R (R (R Z5371 u62 62) u84 84) u126 126),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2230,(R (R Z6749 u16 16) u80 80),Z2230,Z2230⟩⟩,⟨⟨Z255,Z3488,(R Z7841 u64 64),Z255⟩,⟨Z1095,(R Z4941 u84 84),Z1095,Z1095⟩,⟨Z1645,Z5589,Z1645,Z1645⟩,⟨Z2329,(R (R Z6932 u16 16) u80 80),Z2329,Z2329⟩⟩,⟨⟨Z481,Z3710,Z481,Z481⟩,⟨(R u8 Z1204 8),(R Z5082 u84 84),(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨(R Z1839 u40 40),(R (R Z5845 u62 62) u126 126),(R Z1839 u40 40),(R Z1839 u40 40)⟩,⟨(R u49 Z2531 49),Z7227,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z574,Z4138,Z574,Z574⟩,⟨Z1358,Z5235,Z1358,Z1358⟩,⟨(R (R u104 (R (R Z2079 u72 72) u103 103) 104) u120 120),(R (R Z6311 u16 16) u80 80),(R (R u104 (R (R Z2079 u72 72) u103 103) 104) u120 120),(R (R u104 (R (R Z2079 u72 72) u103 103) 104) u120 120)⟩,⟨(R (R Z2784 u120 120) u126 126),(R (R Z7441 u16 16) u80 80),(R (R Z2784 u120 120) u126 126),(R (R Z2784 u120 120) u126 126)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3317,(R Z7642 u64 64),(R u1 Z91 1)⟩,⟨(R Z932 u84 84),(R (R Z4582 u62 62) u126 126),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u93 Z1490 93),Z5431,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2249,(R (R (R Z6792 u16 16) u64 64) u80 80),Z2249,Z2249⟩⟩,⟨⟨(R Z296 u72 72),Z3540,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1128,Z4973,Z1128,Z1128⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5638,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u45 Z2386 45),Z6976,(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨Z502,Z3756,Z502,Z502⟩,⟨(R u56 (R u8 Z1220 8) 56),Z5116,(R u56 (R u8 Z1220 8) 56),(R u56 (R u8 Z1220 8) 56)⟩,⟨(R u104 Z1857 104),Z6034,(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R u49 Z2579 49),(R (R Z7302 u16 16) u80 80),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z605,Z4206,Z605,Z605⟩,⟨Z1389,Z5261,Z1389,Z1389⟩,⟨Z2150,Z6354,Z2150,Z2150⟩,⟨(R (R u56 (R Z2865 u40 40) 56) u64 64),(R (R Z7468 u16 16) u80 80),(R (R u56 (R Z2865 u40 40) 56) u64 64),(R (R u56 (R Z2865 u40 40) 56) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3357,Z7691,(R u65 Z130 65)⟩,⟨Z991,(R (R Z4668 u62 62) u126 126),Z991,Z991⟩,⟨(R u93 Z1531 93),(R Z5465 u103 103),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨Z2275,Z6818,Z2275,Z2275⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z3615,(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1155,Z5007,Z1155,Z1155⟩,⟨Z1755,(R Z5709 u103 103),Z1755,Z1755⟩,⟨(R (R (R Z2461 u16 16) u40 40) u64 64),(R (R Z7038 u16 16) u80 80),(R (R (R Z2461 u16 16) u40 40) u64 64),(R (R (R Z2461 u16 16) u40 40) u64 64)⟩⟩,⟨⟨Z528,Z3829,Z528,Z528⟩,⟨(R u93 Z1293 93),(R (R Z5163 u62 62) u126 126),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R Z1920 u103 103),Z6122,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2628,(R (R Z7402 u16 16) u80 80),Z2628,Z2628⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4268 u84 84),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1412,(R (R Z5305 u62 62) u126 126),Z1412,Z1412⟩,⟨Z2177,(R Z6446 u64 64),Z2177,Z2177⟩,⟨(R u60 Z2962 60),(R (R Z7486 u16 16) u80 80),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u60 Z3056 60),Z7532,(R u65 Z31 65)⟩,⟨Z750,(R (R Z4362 u62 62) u126 126),Z750,Z750⟩,⟨(R u60 Z1432 60),(R Z5342 u84 84),(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨Z2212,Z6654,Z2212,Z2212⟩⟩,⟨⟨(R u1 Z195 1),Z3451,Z7778,(R u1 Z195 1)⟩,⟨Z1015,Z4926,Z1015,Z1015⟩,⟨(R u127 (R u93 Z1595 93) 127),Z5537,(R u127 (R u93 Z1595 93) 127),(R u127 (R u93 Z1595 93) 127)⟩,⟨(R u45 Z2312 45),Z6863,(R u45 Z2312 45),(R u45 Z2312 45)⟩⟩,⟨⟨Z455,Z3671,Z455,Z455⟩,⟨Z1186,(R Z5065 u103 103),Z1186,Z1186⟩,⟨(R Z1817 u103 103),(R (R Z5781 u62 62) u126 126),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2517 113),Z7115,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z558,Z4084,Z558,Z558⟩,⟨Z1345,Z5211,Z1345,Z1345⟩,⟨Z1969,Z6246,Z1969,Z1969⟩,⟨Z2734,(R (R Z7428 u16 16) u80 80),Z2734,Z2734⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u127 Z3244 127),Z7583,(R u65 Z64 65)⟩,⟨Z883,(R (R Z4506 u62 62) u126 126),Z883,Z883⟩,⟨(R u29 Z1472 29),(R (R (R Z5388 u62 62) u84 84) u126 126),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨Z2236,(R (R Z6764 u16 16) u80 80),Z2236,Z2236⟩⟩,⟨⟨(R u8 Z262 8),Z3498,(R u8 Z262 8),(R u8 Z262 8)⟩,⟨Z1107,(R (R (R Z4950 u62 62) u84 84) u126 126),Z1107,Z1107⟩,⟨Z1654,(R Z5600 u103 103),Z1654,Z1654⟩,⟨(R u45 Z2334 45),(R (R Z6936 u16 16) u80 80),(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨Z486,Z3718,Z486,Z486⟩,⟨(R u56 Z1208 56),Z5089,(R u56 Z1208 56),(R u56 Z1208 56)⟩,⟨(R u104 Z1845 104),(R (R Z5970 u16 16) u80 80),(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R u113 Z2551 113),(R Z7247 u64 64),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z581,(R Z4159 u103 103),Z581,Z581⟩,⟨Z1365,(R Z5239 u103 103),Z1365,Z1365⟩,⟨Z2083,(R (R Z6322 u16 16) u80 80),Z2083,Z2083⟩,⟨(R u56 Z2791 56),(R (R Z7446 u16 16) u80 80),(R u56 Z2791 56),(R u56 Z2791 56)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3323,Z7653,(R u1 Z102 1)⟩,⟨Z941,(R (R Z4613 u62 62) u126 126),Z941,Z941⟩,⟨(R u93 Z1496 93),(R Z5435 u103 103),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u60 Z2254 60),Z6799,(R u60 Z2254 60),(R u60 Z2254 60)⟩⟩,⟨⟨Z300,Z3566,Z300,Z300⟩,⟨Z1135,Z4980,Z1135,Z1135⟩,⟨Z1730,(R Z5655 u103 103),Z1730,Z1730⟩,⟨(R u109 Z2409 109),Z6986,(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨Z506,Z3761,Z506,Z506⟩,⟨(R (R (R Z1250 u72 72) u84 84) u120 120),(R (R Z5125 u62 62) u126 126),(R (R (R Z1250 u72 72) u84 84) u120 120),(R (R (R Z1250 u72 72) u84 84) u120 120)⟩,⟨(R u104 Z1861 104),Z6054,(R u104 Z1861 104),(R u104 Z1861 104)⟩,⟨(R u49 Z2590 49),(R (R (R Z7306 u16 16) u64 64) u80 80),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R Z612 u80 80),(R Z4223 u103 103),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1394,(R Z5269 u103 103),Z1394,Z1394⟩,⟨Z2157,Z6374,Z2157,Z2157⟩,⟨Z2916,(R (R Z7472 u16 16) u80 80),Z2916,Z2916⟩⟩⟩,⟨⟨⟨(R u8 Z147 8),Z3393,Z7712,(R u8 Z147 8)⟩,⟨Z995,(R (R Z4702 u62 62) u126 126),Z995,Z995⟩,⟨Z1553,(R Z5481 u103 103),Z1553,Z1553⟩,⟨Z2283,Z6823,Z2283,Z2283⟩⟩,⟨⟨(R u8 Z354 8),Z3619,(R u8 Z354 8),(R u8 Z354 8)⟩,⟨Z1166,(R (R Z5027 u62 62) u126 126),Z1166,Z1166⟩,⟨Z1761,Z5718,Z1761,Z1761⟩,⟨Z2473,(R (R Z7070 u16 16) u80 80),Z2473,Z2473⟩⟩,⟨⟨Z536,Z3858,Z536,Z536⟩,⟨Z1315,Z5172,Z1315,Z1315⟩,⟨(R Z1945 u40 40),Z6142,(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R u60 (R u56 Z2646 56) 60),(R (R Z7408 u16 16) u80 80),(R u60 (R u56 Z2646 56) 60),(R u60 (R u56 Z2646 56) 60)⟩⟩,⟨⟨(R Z693 u16 16),(R Z4276 u84 84),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1416,(R Z5317 u84 84),Z1416,Z1416⟩,⟨Z2182,Z6466,Z2182,Z2182⟩,⟨(R (R Z2994 u124 124) u126 126),Z7490,(R (R Z2994 u124 124) u126 126),(R (R Z2994 u124 124) u126 126)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z2999,(R Z7500 u64 64),(R u65 Z20 65)⟩,⟨Z715,(R (R (R Z4307 u62 62) u84 84) u126 126),Z715,Z715⟩,⟨Z1421,(R (R (R Z5325 u62 62) u84 84) u126 126),Z1421,Z1421⟩,⟨Z2187,Z6510,Z2187,Z2187⟩⟩,⟨⟨(R u8 Z160 8),Z3410,Z7720,(R u8 Z160 8)⟩,⟨Z1000,Z4908,Z1000,Z1000⟩,⟨(R u29 Z1565 29),(R (R Z5497 u62 62) u126 126),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R Z2292 u124 124),Z6832,(R Z2292 u124 124),(R Z2292 u124 124)⟩⟩,⟨⟨(R (R (R u8 Z377 8) u16 16) u40 40),Z3639,(R (R (R u8 Z377 8) u16 16) u40 40),(R (R (R u8 Z377 8) u16 16) u40 40)⟩,⟨Z1172,Z5037,Z1172,Z1172⟩,⟨Z1787,Z5732,Z1787,Z1787⟩,⟨(R u113 Z2506 113),(R (R Z7076 u16 16) u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z544,Z3864,Z544,Z544⟩,⟨Z1327,(R Z5193 u84 84),Z1327,Z1327⟩,⟨(R u104 Z1951 104),Z6170,(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R (R Z2678 u84 84) u124 124),(R (R Z7414 u16 16) u80 80),(R (R Z2678 u84 84) u124 124),(R (R Z2678 u84 84) u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u60 Z3067 60),Z7554,(R u1 Z37 1)⟩,⟨(R Z773 u80 80),(R (R Z4415 u62 62) u126 126),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1451,(R (R Z5355 u84 84) u103 103),Z1451,Z1451⟩,⟨Z2219,(R (R Z6716 u16 16) u80 80),Z2219,Z2219⟩⟩,⟨⟨(R u65 Z232 65),Z3458,Z7821,(R u65 Z232 65)⟩,⟨(R u93 Z1070 93),Z4931,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R (R Z1630 u16 16) u64 64),(R Z5559 u103 103),(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R u109 Z2318 109),(R (R Z6886 u16 16) u80 80),(R u109 Z2318 109),(R u109 Z2318 109)⟩⟩,⟨⟨Z471,Z3680,Z471,Z471⟩,⟨Z1196,(R Z5075 u84 84),Z1196,Z1196⟩,⟨Z1826,(R (R Z5809 u62 62) u126 126),Z1826,Z1826⟩,⟨(R u49 Z2523 49),(R (R Z7193 u16 16) u80 80),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z563,(R (R Z4114 u62 62) u126 126),Z563,Z563⟩,⟨Z1350,Z5217,Z1350,Z1350⟩,⟨(R Z1998 u40 40),Z6282,(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R u56 Z2750 56),(R (R (R Z7433 u16 16) u64 64) u80 80),(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u127 (R Z3258 u125 125) 127),Z7612,(R u65 Z69 65)⟩,⟨Z907,(R (R Z4545 u62 62) u126 126),Z907,Z907⟩,⟨(R u29 Z1477 29),(R Z5398 u84 84),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2241,(R (R Z6783 u16 16) u80 80),Z2241,Z2241⟩⟩,⟨⟨Z283,Z3512,Z283,Z283⟩,⟨Z1118,(R Z4958 u103 103),Z1118,Z1118⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5615 u62 62) u126 126),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u109 Z2359 109),(R (R Z6943 u16 16) u80 80),(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨Z495,Z3729,Z495,Z495⟩,⟨(R u8 Z1213 8),Z5103,(R u8 Z1213 8),(R u8 Z1213 8)⟩,⟨(R u104 Z1850 104),Z5990,(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨(R u113 Z2556 113),(R (R Z7293 u16 16) u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R Z591 u16 16),(R (R Z4182 u62 62) u126 126),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1380,Z5249,Z1380,Z1380⟩,⟨(R u109 Z2116 109),(R (R Z6334 u16 16) u80 80),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u127 Z2831 127),(R (R Z7454 u16 16) u80 80),(R u127 Z2831 127),(R u127 Z2831 127)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3335,Z7671,(R u65 Z117 65)⟩,⟨Z979,(R Z4628 u103 103),Z979,Z979⟩,⟨(R u29 Z1503 29),Z5447,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u60 Z2261 60),Z6806,(R u60 Z2261 60),(R u60 Z2261 60)⟩⟩,⟨⟨(R u8 Z310 8),Z3589,(R u8 Z310 8),(R u8 Z310 8)⟩,⟨Z1143,Z4991,Z1143,Z1143⟩,⟨Z1737,(R Z5672 u103 103),Z1737,Z1737⟩,⟨(R u127 (R u109 Z2424 109) 127),Z7017,(R u127 (R u109 Z2424 109) 127),(R u127 (R u109 Z2424 109) 127)⟩⟩,⟨⟨Z511,Z3773,Z511,Z511⟩,⟨(R u29 Z1255 29),Z5139,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1871,Z6086,Z1871,Z1871⟩,⟨(R u113 Z2605 113),Z7344,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R Z617 u80 80),(R (R Z4247 u62 62) u126 126),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨Z1404,(R Z5286 u103 103),Z1404,Z1404⟩,⟨Z2164,Z6406,Z2164,Z2164⟩,⟨(R u113 Z2934 113),(R (R Z7477 u16 16) u80 80),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u127 Z3038 127),Z7509,(R u65 Z24 65)⟩,⟨(R Z721 u80 80),Z4318,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨Z1425,(R Z5330 u84 84),Z1425,Z1425⟩,⟨Z2198,Z6550,Z2198,Z2198⟩⟩,⟨⟨(R (R Z188 u72 72) u84 84),Z3422,Z7734,(R (R Z188 u72 72) u84 84)⟩,⟨Z1004,Z4916,Z1004,Z1004⟩,⟨(R u93 Z1582 93),(R Z5524 u103 103),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u45 Z2298 45),Z6837,(R u45 Z2298 45),(R u45 Z2298 45)⟩⟩,⟨⟨Z429,Z3647,Z429,Z429⟩,⟨Z1178,(R (R Z5049 u62 62) u126 126),Z1178,Z1178⟩,⟨Z1799,(R (R Z5741 u62 62) u126 126),Z1799,Z1799⟩,⟨(R u113 Z2510 113),(R (R Z7080 u16 16) u80 80),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z548,Z3881,Z548,Z548⟩,⟨Z1335,(R Z5197 u84 84),Z1335,Z1335⟩,⟨(R u104 Z1961 104),Z6186,(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨(R u113 Z2708 113),(R (R Z7420 u16 16) u80 80),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R u60 Z3074 60) u64 64),Z7567,(R u1 Z41 1)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4442,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R (R Z1463 u84 84) u124 124),(R (R Z5365 u84 84) u103 103),(R (R Z1463 u84 84) u124 124),(R (R Z1463 u84 84) u124 124)⟩,⟨Z2224,Z6734,Z2224,Z2224⟩⟩,⟨⟨Z247,Z3464,(R Z7831 u64 64),Z247⟩,⟨(R u93 Z1083 93),(R Z4938 u84 84),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1639,(R (R Z5575 u62 62) u126 126),Z1639,Z1639⟩,⟨(R u109 Z2324 109),Z6906,(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨Z478,Z3688,Z478,Z478⟩,⟨Z1200,(R Z5079 u84 84),Z1200,Z1200⟩,⟨Z1833,(R (R (R Z5830 u62 62) u103 103) u126 126),Z1833,Z1833⟩,⟨(R u49 Z2528 49),(R (R Z7199 u16 16) u80 80),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z568,(R Z4126 u84 84),Z568,Z568⟩,⟨Z1355,Z5225,Z1355,Z1355⟩,⟨(R Z2002 u40 40),(R (R Z6303 u16 16) u80 80),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R (R Z2781 u120 120) u126 126),(R (R Z7438 u16 16) u80 80),(R (R Z2781 u120 120) u126 126),(R (R Z2781 u120 120) u126 126)⟩⟩⟩,⟨⟨⟨Z88,(R u127 (R Z3263 u125 125) 127),(R Z7622 u64 64),Z88⟩,⟨Z929,(R Z4560 u103 103),Z929,Z929⟩,⟨(R u93 Z1486 93),Z5420,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u60 Z2245 60),(R (R Z6788 u16 16) u80 80),(R u60 Z2245 60),(R u60 Z2245 60)⟩⟩,⟨⟨Z293,Z3536,Z293,Z293⟩,⟨Z1124,Z4968,Z1124,Z1124⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R (R Z5630 u62 62) u103 103) u126 126),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2382,Z6947,Z2382,Z2382⟩⟩,⟨⟨Z499,Z3738,Z499,Z499⟩,⟨(R u56 (R u8 Z1217 8) 56),Z5108,(R u56 (R u8 Z1217 8) 56),(R u56 (R u8 Z1217 8) 56)⟩,⟨Z1854,Z6010,Z1854,Z1854⟩,⟨(R u49 Z2576 49),(R (R Z7298 u16 16) u80 80),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z599,Z4194,Z599,Z599⟩,⟨Z1385,Z5258,Z1385,Z1385⟩,⟨Z2133,(R (R Z6343 u16 16) u80 80),Z2133,Z2133⟩,⟨(R u56 Z2847 56),(R (R Z7458 u16 16) u80 80),(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3351,(R Z7677 u64 64),(R u65 Z127 65)⟩,⟨(R Z986 u84 84),Z4652,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R u93 Z1527 93),Z5459,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨Z2270,Z6813,Z2270,Z2270⟩⟩,⟨⟨Z343,Z3596,Z343,Z343⟩,⟨Z1147,Z5003,Z1147,Z1147⟩,⟨Z1752,Z5693,Z1752,Z1752⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z7026 u64 64),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩⟩,⟨⟨Z519,Z3823,Z519,Z519⟩,⟨(R u93 Z1286 93),(R (R Z5146 u62 62) u126 126),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u109 Z1905 109),(R (R Z6110 u16 16) u80 80),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2615 113),(R (R Z7398 u16 16) u80 80),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R Z4258 u84 84),(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨Z1409,(R (R Z5296 u62 62) u126 126),Z1409,Z1409⟩,⟨Z2172,Z6426,Z2172,Z2172⟩,⟨(R u60 Z2949 60),(R (R Z7483 u16 16) u80 80),(R u60 Z2949 60),(R u60 Z2949 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z3049 u124 124),Z7517,(R u65 Z28 65)⟩,⟨(R Z746 u16 16),Z4336,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u60 Z1429 60),(R (R (R Z5338 u62 62) u84 84) u126 126),(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨Z2209,Z6582,Z2209,Z2209⟩⟩,⟨⟨(R (R Z192 u72 72) u84 84),Z3433,Z7751,(R (R Z192 u72 72) u84 84)⟩,⟨Z1008,Z4923,Z1008,Z1008⟩,⟨(R u127 (R u93 Z1592 93) 127),Z5532,(R u127 (R u93 Z1592 93) 127),(R u127 (R u93 Z1592 93) 127)⟩,⟨(R u45 Z2303 45),Z6842,(R u45 Z2303 45),(R u45 Z2303 45)⟩⟩,⟨⟨(R u65 Z446 65),Z3654,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1182,Z5061,Z1182,Z1182⟩,⟨(R Z1813 u103 103),(R (R (R Z5766 u62 62) u103 103) u126 126),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2514 113),Z7095,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z555,Z4070,Z555,Z555⟩,⟨Z1342,(R Z5203 u84 84),Z1342,Z1342⟩,⟨(R u104 Z1965 104),(R (R Z6234 u16 16) u80 80),(R u104 Z1965 104),(R u104 Z1965 104)⟩,⟨(R u113 Z2720 113),(R (R Z7424 u16 16) u80 80),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u45 (R u29 Z3124 29) 45),(R Z7577 u64 64),(R u1 Z45 1)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4470,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1469 29),(R Z5376 u84 84),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨Z2231,Z6752,Z2231,Z2231⟩⟩,⟨⟨(R u8 Z258 8),Z3489,(R Z7842 u64 64),(R u8 Z258 8)⟩,⟨Z1096,(R Z4942 u84 84),Z1096,Z1096⟩,⟨Z1647,Z5591,Z1647,Z1647⟩,⟨(R u45 Z2330 45),(R (R Z6933 u16 16) u80 80),(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨Z482,Z3712,Z482,Z482⟩,⟨(R u56 Z1205 56),(R Z5083 u84 84),(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨(R Z1840 u40 40),(R (R Z5855 u62 62) u126 126),(R Z1840 u40 40),(R Z1840 u40 40)⟩,⟨(R u49 Z2532 49),Z7235,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z575,Z4145,Z575,Z575⟩,⟨Z1359,Z5236,Z1359,Z1359⟩,⟨(R (R u104 (R (R Z2080 u72 72) u103 103) 104) u120 120),(R (R Z6314 u16 16) u80 80),(R (R u104 (R (R Z2080 u72 72) u103 103) 104) u120 120),(R (R u104 (R (R Z2080 u72 72) u103 103) 104) u120 120)⟩,⟨(R (R Z2786 u120 120) u126 126),(R (R Z7442 u16 16) u80 80),(R (R Z2786 u120 120) u126 126),(R (R Z2786 u120 120) u126 126)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3318,Z7643,(R u1 Z92 1)⟩,⟨(R Z933 u84 84),(R (R Z4583 u62 62) u126 126),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R u93 Z1491 93),Z5432,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u60 Z2250 60),Z6793,(R u60 Z2250 60),(R u60 Z2250 60)⟩⟩,⟨⟨(R Z297 u72 72),Z3542,(R Z297 u72 72),(R Z297 u72 72)⟩,⟨Z1132,Z4974,Z1132,Z1132⟩,⟨Z1712,(R (R Z5641 u62 62) u126 126),Z1712,Z1712⟩,⟨(R u45 Z2393 45),Z6977,(R u45 Z2393 45),(R u45 Z2393 45)⟩⟩,⟨⟨Z503,Z3758,Z503,Z503⟩,⟨(R u56 (R u8 Z1221 8) 56),Z5118,(R u56 (R u8 Z1221 8) 56),(R u56 (R u8 Z1221 8) 56)⟩,⟨Z1858,(R (R Z6042 u16 16) u80 80),Z1858,Z1858⟩,⟨(R u49 Z2587 49),(R (R Z7303 u16 16) u80 80),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z606,Z4211,Z606,Z606⟩,⟨Z1390,Z5262,Z1390,Z1390⟩,⟨Z2151,Z6358,Z2151,Z2151⟩,⟨(R (R u56 (R Z2866 u40 40) 56) u64 64),(R (R Z7469 u16 16) u80 80),(R (R u56 (R Z2866 u40 40) 56) u64 64),(R (R u56 (R Z2866 u40 40) 56) u64 64)⟩⟩⟩,⟨⟨⟨Z139,Z3359,Z7698,Z139⟩,⟨Z992,(R (R Z4686 u62 62) u126 126),Z992,Z992⟩,⟨(R u93 Z1532 93),(R (R Z5471 u62 62) u126 126),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨Z2277,Z6819,Z2277,Z2277⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z3616,(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨Z1158,(R (R Z5010 u62 62) u126 126),Z1158,Z1158⟩,⟨Z1756,Z5710,Z1756,Z1756⟩,⟨(R u104 Z2466 104),(R (R Z7053 u16 16) u80 80),(R u104 Z2466 104),(R u104 Z2466 104)⟩⟩,⟨⟨Z530,Z3830,Z530,Z530⟩,⟨Z1304,(R Z5165 u103 103),Z1304,Z1304⟩,⟨Z1924,Z6126,Z1924,Z1924⟩,⟨(R u60 (R u56 Z2633 56) 60),(R (R Z7404 u16 16) u80 80),(R u60 (R u56 Z2633 56) 60),(R u60 (R u56 Z2633 56) 60)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4270 u84 84),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1413,(R Z5313 u84 84),Z1413,Z1413⟩,⟨Z2178,Z6450,Z2178,Z2178⟩,⟨Z2982,(R (R (R Z7487 u16 16) u64 64) u80 80),Z2982,Z2982⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R u60 Z3060 60),Z7546,(R u65 Z32 65)⟩,⟨Z767,(R (R Z4363 u62 62) u126 126),Z767,Z767⟩,⟨(R u60 Z1433 60),(R Z5345 u84 84),(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨Z2213,Z6674,Z2213,Z2213⟩⟩,⟨⟨Z218,Z3452,Z7779,Z218⟩,⟨Z1042,Z4927,Z1042,Z1042⟩,⟨Z1606,(R (R Z5540 u62 62) u126 126),Z1606,Z1606⟩,⟨(R u109 Z2313 109),Z6866,(R u109 Z2313 109),(R u109 Z2313 109)⟩⟩,⟨⟨Z459,Z3672,Z459,Z459⟩,⟨Z1187,Z5066,Z1187,Z1187⟩,⟨Z1818,(R Z5789 u103 103),Z1818,Z1818⟩,⟨(R u113 Z2518 113),(R Z7157 u64 64),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z559,Z4086,Z559,Z559⟩,⟨Z1346,Z5212,Z1346,Z1346⟩,⟨Z1975,Z6254,Z1975,Z1975⟩,⟨(R u56 Z2738 56),(R (R Z7429 u16 16) u80 80),(R u56 Z2738 56),(R u56 Z2738 56)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u127 Z3245 127),Z7585,(R u65 Z65 65)⟩,⟨Z894,(R (R Z4507 u62 62) u126 126),Z894,Z894⟩,⟨(R u29 Z1473 29),(R (R Z5390 u84 84) u103 103),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2237,(R (R Z6779 u16 16) u80 80),Z2237,Z2237⟩⟩,⟨⟨(R u8 Z263 8),Z3500,(R u8 Z263 8),(R u8 Z263 8)⟩,⟨Z1108,Z4953,Z1108,Z1108⟩,⟨(R Z1655 u80 80),Z5601,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u45 Z2336 45),(R (R Z6937 u16 16) u80 80),(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨Z488,Z3719,Z488,Z488⟩,⟨(R u8 Z1209 8),Z5091,(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨Z1846,Z5974,Z1846,Z1846⟩,⟨(R u113 Z2552 113),Z7258,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z585,Z4162,Z585,Z585⟩,⟨Z1368,Z5240,Z1368,Z1368⟩,⟨(R u45 Z2084 45),(R (R Z6323 u16 16) u80 80),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u56 Z2793 56),(R (R Z7447 u16 16) u80 80),(R u56 Z2793 56),(R u56 Z2793 56)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3324,Z7654,(R u1 Z103 1)⟩,⟨Z957,(R (R Z4614 u62 62) u126 126),Z957,Z957⟩,⟨(R (R u93 Z1499 93) u125 125),Z5436,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨Z2255,Z6800,Z2255,Z2255⟩⟩,⟨⟨(R u8 Z302 8),Z3572,(R u8 Z302 8),(R u8 Z302 8)⟩,⟨Z1137,Z4981,Z1137,Z1137⟩,⟨Z1733,Z5656,Z1733,Z1733⟩,⟨(R u127 (R u109 Z2411 109) 127),Z6987,(R u127 (R u109 Z2411 109) 127),(R u127 (R u109 Z2411 109) 127)⟩⟩,⟨⟨Z507,Z3762,Z507,Z507⟩,⟨(R (R Z1251 u72 72) u120 120),Z5127,(R (R Z1251 u72 72) u120 120),(R (R Z1251 u72 72) u120 120)⟩,⟨(R u104 Z1862 104),Z6058,(R u104 Z1862 104),(R u104 Z1862 104)⟩,⟨(R u49 Z2591 49),Z7313,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R Z613 u80 80),(R Z4224 u103 103),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1395,(R (R Z5275 u62 62) u126 126),Z1395,Z1395⟩,⟨Z2158,Z6378,Z2158,Z2158⟩,⟨(R u113 Z2921 113),(R (R (R Z7473 u16 16) u64 64) u80 80),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩⟩,⟨⟨⟨(R u8 Z148 8),Z3394,Z7715,(R u8 Z148 8)⟩,⟨Z996,(R (R Z4703 u62 62) u126 126),Z996,Z996⟩,⟨(R u29 Z1554 29),(R Z5483 u103 103),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨Z2286,Z6826,Z2286,Z2286⟩⟩,⟨⟨(R u8 Z356 8),Z3620,(R u8 Z356 8),(R u8 Z356 8)⟩,⟨Z1167,(R Z5029 u103 103),Z1167,Z1167⟩,⟨Z1762,(R (R Z5723 u62 62) u126 126),Z1762,Z1762⟩,⟨(R u104 Z2475 104),(R (R Z7071 u16 16) u80 80),(R u104 Z2475 104),(R u104 Z2475 104)⟩⟩,⟨⟨Z539,Z3859,Z539,Z539⟩,⟨Z1318,Z5173,Z1318,Z1318⟩,⟨(R Z1946 u40 40),Z6146,(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨(R u60 Z2648 60),(R (R Z7409 u16 16) u80 80),(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨(R Z694 u16 16),(R (R Z4284 u84 84) u103 103),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u60 Z1417 60),(R Z5318 u84 84),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨Z2183,Z6470,Z2183,Z2183⟩,⟨(R (R Z2995 u124 124) u126 126),Z7494,(R (R Z2995 u124 124) u126 126),(R (R Z2995 u124 124) u126 126)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37876 ok37876)
