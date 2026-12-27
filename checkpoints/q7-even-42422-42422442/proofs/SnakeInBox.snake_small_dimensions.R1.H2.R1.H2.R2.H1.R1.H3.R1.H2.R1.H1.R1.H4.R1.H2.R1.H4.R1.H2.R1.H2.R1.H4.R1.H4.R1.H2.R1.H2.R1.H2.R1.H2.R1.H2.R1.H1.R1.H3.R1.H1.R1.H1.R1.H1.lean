import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1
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
private def s20471 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 8855247890182446678046) (lf 57349) (lf 57349)) (node (lf 31338833174565) (lf 134154915053656) (lf 31338833174565) (lf 31338833174565)) (lf 16443449555) (lf 7986815033)) (node (node (lf 92919001325701) (lf 117659421818926) (lf 92919001325701) (lf 92919001325701)) (node (lf 31339638464533) (lf 9003056044246666379320) (lf 31339638464533) (lf 31339638464533)) (lf 1558297154291384394) (lf 3260709)) (node (node (lf 1225023080250851336) (lf 7305658325498614562824) (lf 1225023080250851336) (lf 1225023080250851336)) (lf 16980091053) (lf 15638241445) (lf 3383707)) (node (node (lf 48929945346057) (lf 1228822) (lf 48929945346057) (lf 48929945346057)) (lf 128106595147973) (lf 1135039063399416036) (lf 109961363914776))) (node (node (node (lf 4630683653) (lf 94569274638376) (lf 4630683653) (lf 4630683653)) (node (lf 128104447385737) (lf 127554489745446) (lf 128104447385737) (lf 128104447385737)) (lf 1098999269854691476) (lf 16980484285)) (node (node (lf 13624254603) (lf 9298122882434240004148) (lf 13624254603) (lf 13624254603)) (node (lf 9002839869819446395028) (lf 7969930297422576746566) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 1810589) (lf 3375425)) (node (node (lf 14161207443) (lf 8560172030501967134728) (lf 14161207443) (lf 14161207443)) (lf 1441187619047702584) (lf 16040927463) (lf 7084261372214724771856)) (node (node (lf 828746454143238280) (lf 108862657576996) (lf 828746454143238280) (lf 828746454143238280)) (lf 8560262142083443769480) (lf 16040911023) (lf 6641602571436743295004))) (node (node (node (lf 4764803079) (lf 8855337967672552390696) (lf 4764803079) (lf 4764803079)) (node (lf 11068316684945203691532) (lf 130855037943876) (lf 11068316684945203691532) (lf 11068316684945203691532)) (lf 135804116164807) (lf 3260675)) (node (node (lf 702640716170477700) (lf 117660629778496) (lf 702640716170477700) (lf 702640716170477700)) (lf 105565532881048) (lf 1585320401457348696) (lf 3391835)) (node (node (lf 10537345173) (lf 9076770936559321677832) (lf 10537345173) (lf 10537345173)) (lf 1468229558448218118) (lf 132506789404873) (lf 1179664)) (node (node (lf 105014031999119) (lf 1933420) (lf 105014031999119) (lf 105014031999119)) (lf 14966907023) (lf 7986913395) (lf 109961632350236))) (node (node (node (lf 1122313) (lf 7896071249239915102252) (lf 1122313) (lf 1122313)) (node (lf 61026049777679) (lf 127557845188696) (lf 61026049777679) (lf 61026049777679)) (lf 5973401625) (lf 3162391)) (node (node (lf 96217938927759) (lf 6124994647185017716744) (lf 96217938927759) (lf 96217938927759)) (lf 4362575901) (lf 1990887) (lf 3285391)) (node (node (lf 87421443301523) (lf 1163278) (lf 87421443301523) (lf 87421443301523)) (lf 44535120453641) (lf 16040943819) (lf 7084306412609045069848)) (node (node (lf 125906229502117) (lf 129755526299716) (lf 125906229502117) (lf 125906229502117)) (lf 16174948553) (lf 16980549813) (lf 92369580261406)))) (node (node (node (node (lf 1204357) (lf 117658348077086) (lf 1204357) (lf 1204357)) (node (lf 57728185999399) (lf 134156257230956) (lf 57728185999399) (lf 57728185999399)) (lf 16443400341) (lf 7852466233)) (node (node (lf 110511187435657) (lf 117659824472116) (lf 110511187435657) (lf 110511187435657)) (node (lf 101716973740197) (lf 7674737355146901635140) (lf 101716973740197) (lf 101716973740197)) (lf 1827027) (lf 3227943)) (node (node (lf 79724123619464) (lf 107761266884616) (lf 79724123619464) (lf 79724123619464)) (lf 4362592287) (lf 16443547845) (lf 3539327)) (node (node (lf 48932092846089) (lf 118757322850326) (lf 48932092846089) (lf 48932092846089)) (lf 128106595147913) (lf 1135039063399366828) (lf 6198817663272125448220))) (node (node (node (lf 11074084997) (lf 7084333443002902364200) (lf 11074084997) (lf 11074084997)) (node (lf 1044928033423917192) (lf 8560262118987189125158) (lf 1044928033423917192) (lf 1044928033423917192)) (lf 1761367) (lf 16980517089)) (node (node (lf 1155085) (lf 1638472) (lf 1155085) (lf 1155085)) (node (lf 4362543157) (lf 9076734941847163109446) (lf 4362543157) (lf 4362543157)) (lf 6510338079) (lf 3506497)) (node (node (lf 29139004497941) (lf 7674737322161552801800) (lf 29139004497941) (lf 29139004497941)) (lf 12953575609) (lf 16577847527) (lf 7084306408210998558736)) (node (node (lf 972878684850667656) (lf 129753378816036) (lf 972878684850667656) (lf 972878684850667656)) (lf 1663115) (lf 62129856946257) (lf 8855211860285916020764))) (node (node (node (lf 4764917767) (lf 7084333445201925619756) (lf 4764917767) (lf 4764917767)) (node (lf 130303739125925) (lf 118760544075846) (lf 130303739125925) (lf 130303739125925)) (lf 135804116066455) (lf 3514795)) (node (node (lf 774704907479523460) (lf 9298122889031309770816) (lf 774704907479523460) (lf 774704907479523460)) (lf 516157) (lf 15101321433) (lf 3440993)) (node (node (lf 99516339626117) (lf 1146892) (lf 99516339626117) (lf 99516339626117)) (lf 15503794375) (lf 132506789388457) (lf 138548129792016)) (node (node (lf 122058542669966) (lf 107764488110136) (lf 122058542669966) (lf 122058542669966)) (lf 999913480043151502) (lf 16309182643) (lf 105563585773596))) (node (node (node (lf 40134926082057) (lf 131952938975276) (lf 40134926082057) (lf 40134926082057)) (node (lf 1071961176664260774) (lf 135254426697816) (lf 1071961176664260774) (lf 1071961176664260774)) (lf 15101272279) (lf 3375389)) (node (node (lf 11745222795) (lf 1114120) (lf 11745222795) (lf 11745222795)) (lf 8389107765) (lf 7315726437) (lf 3424633)) (node (node (lf 118207768879239) (lf 127552879132686) (lf 118207768879239) (lf 118207768879239)) (lf 48933703852101) (lf 68726792478765) (lf 94568200896536)) (node (node (lf 1026919682362613892) (lf 127556637229126) (lf 1026919682362613892) (lf 1026919682362613892)) (lf 16174948497) (lf 974963) (lf 8855193846986918133790)))) (node (node (node (node (lf 80273610948740) (lf 105563719991326) (lf 80273610948740) (lf 80273610948740)) (node (lf 57727112224777) (lf 127554355527716) (lf 57727112224777) (lf 57727112224777)) (lf 16443449541) (lf 1693417238545760312)) (node (node (lf 7379382255801213173892) (lf 105565196386356) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 103916265447589) (lf 9002902928456405270596) (lf 103916265447589) (lf 103916265447589)) (lf 1810525) (lf 3277107)) (node (node (lf 114358941237384) (lf 127552476479496) (lf 114358941237384) (lf 114358941237384)) (lf 516127) (lf 1892455) (lf 7895891089861657165840)) (node (node (lf 101715094462613) (lf 7305658333195195957270) (lf 101715094462613) (lf 101715094462613)) (lf 128106595131529) (lf 7449927727) (lf 7084261378811794538524))) (node (node (node (lf 13221601413) (lf 8855247895680004816936) (lf 13221601413) (lf 13221601413)) (node (lf 11745468587) (lf 129754720993336) (lf 11745468587) (lf 11745468587)) (lf 65426780905495) (lf 16913400032)) (node (node (lf 86321394720907) (lf 1835104) (lf 86321394720907) (lf 86321394720907)) (node (lf 4362543145) (lf 8560262142076933308496) (lf 4362543145) (lf 4362543145)) (lf 15101321431) (lf 3227973)) (node (node (lf 86321931657363) (lf 9002902895471056437256) (lf 86321931657363) (lf 86321931657363)) (lf 1459221259681832964) (lf 16577781927) (lf 95667175669776)) (node (node (lf 103364630315148) (lf 118758396592166) (lf 103364630315148) (lf 103364630315148)) (lf 14966988999) (lf 16175194345) (lf 7895990175650529263644))) (node (node (node (lf 11208302727) (lf 98967589650476) (lf 11208302727) (lf 11208302727)) (node (lf 846771849111306380) (lf 134153707094086) (lf 846771849111306380) (lf 846771849111306380)) (lf 9076770979996205891734) (lf 3162383)) (node (node (lf 25840603750407) (lf 131955757547606) (lf 25840603750407) (lf 25840603750407)) (lf 1548467) (lf 15101272273) (lf 3539297)) (node (node (lf 6641530511650192507012) (lf 118756651761676) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 1035945575462789254) (lf 1080992019110461608) (lf 9298059812248247402512)) (node (node (lf 10773348927599102173188) (lf 127555697705016) (lf 10773348927599102173188) (lf 10773348927599102173188)) (lf 1071978770662473870) (lf 8389566517) (lf 9298059818845317169180))) (node (node (node (lf 92918464454791) (lf 98967723868206) (lf 92918464454791) (lf 92918464454791)) (node (lf 1466419) (lf 130857722298476) (lf 1466419) (lf 1466419)) (lf 123709622509721) (lf 3359007)) (node (node (lf 6420178585566483398790) (lf 114358336749576) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 12953559221) (lf 7852630117) (lf 3375485)) (node (node (lf 7895918115861830975622) (lf 1212436) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 48933166948361) (lf 13429734148749317144620) (lf 9297942723055982067736)) (node (node (lf 96218610196615) (lf 118761215164496) (lf 96218610196615) (lf 96218610196615)) (lf 1522279351986053138) (lf 16577872102) (lf 94568603549726)))) (node (node (node (node (lf 2483101701) (lf 9298059819944828796958) (lf 2483101701) (lf 2483101701)) (node (lf 128105521160359) (lf 107763280150566) (lf 128105521160359) (lf 128105521160359)) (lf 14832672917) (lf 1711436585662906428)) (node (node (lf 7379454317793767399556) (lf 8855337974269622157364) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 134702322458773) (lf 9002947964452679057476) (lf 134702322458773) (lf 134702322458773)) (lf 1843421) (lf 3391803)) (node (node (lf 10134659219) (lf 135249057988616) (lf 10134659219) (lf 10134659219)) (lf 105565935485086) (lf 7449927719) (lf 7084252365015470014480)) (node (node (lf 101715094446217) (lf 91270471270436) (lf 101715094446217) (lf 101715094446217)) (lf 8560262142083443769540) (lf 16175194343) (lf 92369446043676))) (node (node (node (lf 7231862348606289805445) (lf 131952670539816) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 15772016811) (lf 114362363281476) (lf 15772016811) (lf 15772016811)) (lf 122610110881943) (lf 138554573062336)) (node (node (lf 95117487743109) (lf 131955757547606) (lf 95117487743109) (lf 95117487743109)) (node (lf 106115288703129) (lf 9003074076237361938520) (lf 106115288703129) (lf 106115288703129)) (lf 14967038111) (lf 3342663)) (node (node (lf 10537312403) (lf 8707800026287440527368) (lf 10537312403) (lf 10537312403)) (lf 13490495621) (lf 7584161865) (lf 7084360451406527102992)) (node (node (lf 990895282651824268) (lf 1622086) (lf 990895282651824268) (lf 990895282651824268)) (lf 16040730767) (lf 132507057856721) (lf 98966515908636))) (node (node (node (lf 13355835527) (lf 117659287601196) (lf 13355835527) (lf 13355835527)) (node (lf 8707709974640019669132) (lf 129756331606096) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 53332287348809) (lf 3522833)) (node (node (lf 9731956875) (lf 78074452492296) (lf 9731956875) (lf 9731956875)) (lf 1466539) (lf 1892581) (lf 3211625)) (node (node (lf 47830836387863) (lf 118756651761676) (lf 47830836387863) (lf 47830836387863)) (lf 57729259987013) (lf 7449976939) (lf 85772107743256)) (node (node (lf 125905692598437) (lf 108864805060676) (lf 125905692598437) (lf 125905692598437)) (lf 62127843385361) (lf 139104664576181) (lf 8855401011470265925660))) (node (node (node (lf 110512261111943) (lf 138550143057966) (lf 110512261111943) (lf 110512261111943)) (node (lf 16308920467) (lf 8560262128882793775160) (lf 16308920467) (lf 16308920467)) (lf 14564270233) (lf 3522847)) (node (node (lf 44531361898505) (lf 134149546344456) (lf 44531361898505) (lf 44531361898505)) (lf 12685058221) (lf 6778560549) (lf 3473789)) (node (node (lf 963857191810515078) (lf 127553281785876) (lf 963857191810515078) (lf 963857191810515078)) (lf 57729796874249) (lf 139104396091621) (lf 105563317338136)) (node (node (lf 1035923583082487942) (lf 134154378182736) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 16309215443) (lf 7986913385) (lf 98966650126366))))) (node (node (node (node (node (lf 1161938600137375748) (lf 105563719991326) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 22542605918217) (lf 135254426697816) (lf 22542605918217) (lf 22542605918217)) (lf 14564352149) (lf 7986683961)) (node (node (lf 110511187370117) (lf 131953073193006) (lf 110511187370117) (lf 110511187370117)) (node (lf 64325255864357) (lf 9076843020541638803512) (lf 64325255864357) (lf 64325255864357)) (lf 1827037) (lf 3309861)) (node (node (lf 1225023080250834952) (lf 7674593206973476683784) (lf 1225023080250834952) (lf 1225023080250834952)) (lf 16980091037) (lf 16443613413) (lf 3408255)) (node (node (lf 31337759285257) (lf 101165136543766) (lf 31337759285257) (lf 31337759285257)) (lf 114912455614601) (lf 1080994218402152620) (lf 7896107267041817853976))) (node (node (node (lf 4630814725) (lf 94569274638376) (lf 4630814725) (lf 4630814725)) (node (lf 128105521160329) (lf 134151559610406) (lf 128105521160329) (lf 128105521160329)) (lf 1098997070428668052) (lf 1139544861982818492)) (node (node (lf 11476787339) (lf 1572928) (lf 11476787339) (lf 11476787339)) (node (lf 9002857884217955877012) (lf 8560226107782356140102) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 16980353181) (lf 3408193)) (node (node (lf 945853788350218387) (lf 8707745983091911983112) (lf 945853788350218387) (lf 945853788350218387)) (lf 175926223028284) (lf 16577798375) (lf 7379409277394614468624)) (node (node (lf 972861642219094152) (lf 114360215797796) (lf 972861642219094152) (lf 972861642219094152)) (lf 8560262142083443753096) (lf 1080995317913796782) (lf 94568469331996))) (node (node (node (lf 1543626759) (lf 131952670539816) (lf 1543626759) (lf 1543626759)) (node (lf 11068532865973856059428) (lf 134153572876356) (lf 11068532865973856059428) (lf 11068532865973856059428)) (lf 118211661586583) (lf 3326211)) (node (node (lf 774698310208405636) (lf 123158187999296) (lf 774698310208405636) (lf 774698310208405636)) (lf 101716906541208) (lf 1585320401457348688) (lf 3318163)) (node (node (lf 99516071190661) (lf 9076842994153359736840) (lf 99516071190661) (lf 99516071190661)) (lf 12027736550504451858438) (lf 132506789404841) (lf 117657408552976)) (node (node (lf 104464276177038) (lf 1949806) (lf 104464276177038) (lf 104464276177038)) (lf 16040648847) (lf 16577896691) (lf 1277980))) (node (node (node (lf 40133852209157) (lf 9298023798844391161900) (lf 40133852209157) (lf 40133852209157)) (node (lf 96218744414351) (lf 129756868477016) (lf 96218744414351) (lf 96218744414351)) (lf 6510288969) (lf 3211543)) (node (node (lf 10671497359) (lf 7305586267904576503816) (lf 10671497359) (lf 10671497359)) (lf 8389140541) (lf 1990891) (lf 3482023)) (node (node (lf 118207768879251) (lf 101164599672846) (lf 118207768879251) (lf 118207768879251)) (lf 57730333745223) (lf 16040943787) (lf 7379454317788934766616)) (node (node (lf 810742502202318980) (lf 134153572876356) (lf 810742502202318980) (lf 810742502202318980)) (lf 14027399313) (lf 16443547829) (lf 7084306415907579953182)))) (node (node (node (node (lf 1138823) (lf 131951999451166) (lf 1138823) (lf 1138823)) (node (lf 57727112241161) (lf 135255768875116) (lf 57727112241161) (lf 57727112241161)) (lf 14832836805) (lf 7047159865)) (node (node (lf 110512261177481) (lf 123157382692916) (lf 110512261177481) (lf 110512261177481)) (node (lf 101716973740181) (lf 7969885260326791331908) (lf 101716973740181) (lf 101716973740181)) (lf 1827019) (lf 3326247)) (node (node (lf 936828446616682632) (lf 108860778528776) (lf 936828446616682632) (lf 936828446616682632)) (lf 532543) (lf 16443547813) (lf 7084234350616960499728)) (node (node (lf 10330573028832560988180) (lf 127553416003606) (lf 10330573028832560988180) (lf 10330573028832560988180)) (lf 128107132035269) (lf 1957999) (lf 6346391615862070296604))) (node (node (node (lf 13221568645) (lf 7379481348182792060968) (lf 13221568645) (lf 13221568645)) (node (lf 1044936279962468488) (lf 114361557975096) (lf 1044936279962468488) (lf 1044936279962468488)) (lf 65426915254343) (lf 16980517057)) (node (node (lf 24740957888523) (lf 117661166649416) (lf 24740957888523) (lf 24740957888523)) (node (lf 31339638497305) (lf 8560262136579375169606) (lf 31339638497305) (lf 31339638497305)) (lf 778327) (lf 3522881)) (node (node (lf 29138736029701) (lf 7969885227341442498568) (lf 29138736029701) (lf 29138736029701)) (lf 12953559225) (lf 16040911047) (lf 92368640737296)) (node (node (lf 972878684850651272) (lf 1359910) (lf 972878684850651272) (lf 972878684850651272)) (lf 14027415751) (lf 62129856913489) (lf 9297933718055750565916))) (node (node (node (lf 4765048839) (lf 95669054717996) (lf 4765048839) (lf 4765048839)) (node (lf 130303739125901) (lf 127556637229126) (lf 130303739125901) (lf 130303739125901)) (lf 9076798002144061571270) (lf 3547567)) (node (node (lf 1171471) (lf 117661166649416) (lf 1171471) (lf 1171471)) (lf 516147) (lf 15101321425) (lf 3473761)) (node (node (lf 10537312389) (lf 101164465455116) (lf 10537312389) (lf 10537312389)) (lf 13490512007) (lf 128108474212521) (lf 7379562399781945344016)) (node (node (lf 1351717) (lf 108863999754296) (lf 1351717) (lf 1351717)) (lf 1071971074081079438) (lf 1108019665060905138) (lf 9298023790048298139676))) (node (node (node (lf 79791760605864921497911300) (lf 138550008840236) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1071952929991475342) (lf 129757942218856) (lf 1071952929991475342) (lf 1071952929991475342)) (lf 14564384969) (lf 3391773)) (node (node (lf 10671480967) (lf 101164197019656) (lf 10671480967) (lf 10671480967)) (lf 4094009373) (lf 7852597349) (lf 3449251)) (node (node (lf 118208171532435) (lf 114358739402766) (lf 118208171532435) (lf 118208171532435)) (lf 57729796874309) (lf 68727060930605) (lf 6641611576436974796824)) (node (node (lf 1026919682631049348) (lf 129755660517446) (lf 1026919682631049348) (lf 1026919682631049348)) (lf 123709085524113) (lf 974951) (lf 9297915704756752678942)))) (node (node (node (node (lf 1089541) (lf 7896071241543333707806) (lf 1089541) (lf 1089541)) (node (lf 57728185999369) (lf 134151425392676) (lf 57728185999369) (lf 57728185999369)) (lf 14564237461) (lf 2072701)) (node (node (lf 7379454313395251101828) (lf 7896071253637961613364) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 103916265447573) (lf 7969930296323065118788) (lf 103916265447573) (lf 103916265447573)) (lf 8389402717) (lf 3326259)) (node (node (lf 114358941221000) (lf 129751499767816) (lf 114358941221000) (lf 114358941221000)) (lf 12953575599) (lf 7449944167) (lf 6198808649475800924176)) (node (node (lf 101715094462601) (lf 118757322850326) (lf 101715094462601) (lf 101715094462601)) (lf 128107668971721) (lf 13503521126143666995246) (lf 7379409283991684235292))) (node (node (node (lf 11074183301) (lf 109962437656616) (lf 11074183301) (lf 11074183301)) (node (lf 11611234443) (lf 134152767569976) (lf 11611234443) (lf 11611234443)) (lf 119311441748167) (lf 16913400000)) (node (node (lf 95117487743115) (lf 1966192) (lf 95117487743115) (lf 95117487743115)) (node (lf 4362543129) (lf 9076843033735778336848) (lf 4362543129) (lf 4362543129)) (lf 1843423) (lf 3293509)) (node (node (lf 99516071190675) (lf 9076689871766028861448) (lf 99516071190675) (lf 99516071190675)) (lf 1459221259681832964) (lf 15503777959) (lf 95667175669776)) (node (node (lf 120956816359564) (lf 127554489745446) (lf 120956816359564) (lf 120956816359564)) (lf 16040730823) (lf 132507192074449) (lf 9297942725255005323292))) (node (node (node (lf 13355786375) (lf 105564659515436) (lf 13355786375) (lf 13355786375)) (node (lf 1062952877763674276) (lf 135253218738246) (lf 1062952877763674276) (lf 1062952877763674276)) (lf 9076798002144061472918) (lf 3244303)) (node (node (lf 9961448974183116652550) (lf 138553498501216) (lf 9961448974183116652550) (lf 9961448974183116652550)) (lf 1548459) (lf 1013431976714764496) (lf 3195235)) (node (node (lf 1237015) (lf 129751768203276) (lf 1237015) (lf 1237015)) (lf 1646665) (lf 1049465172316979368) (lf 131951059927056)) (node (node (lf 10773348927599370608644) (lf 129754720993336) (lf 10773348927599370608644) (lf 10773348927599370608644)) (lf 1712209) (lf 7852564533) (lf 117658213859356))) (node (node (node (lf 110510650499207) (lf 105564793733166) (lf 110510650499207) (lf 110510650499207)) (node (lf 1378164161628233746) (lf 135255903092846) (lf 1378164161628233746) (lf 1378164161628233746)) (lf 119311441666201) (lf 3408159)) (node (node (lf 1187857) (lf 118756383326216) (lf 1187857) (lf 1187857)) (lf 12953559213) (lf 7315693637) (lf 3391869)) (node (node (lf 963857191877664914) (lf 101165002326036) (lf 963857191877664914) (lf 963857191877664914)) (lf 57729259970569) (lf 139104396091627) (lf 98966247473176)) (node (node (lf 127005338443943) (lf 127557308317776) (lf 127005338443943) (lf 127005338443943)) (lf 1761491) (lf 16577872086) (lf 95668115193886)))) (node (node (node (node (lf 4630585349) (lf 117658348077086) (lf 4630585349) (lf 4630585349)) (node (lf 128104447402121) (lf 108862791794726) (lf 128104447402121) (lf 128104447402121)) (lf 16443285653) (lf 1711436585126035516)) (node (node (lf 1006739467) (lf 131953475846196) (lf 1006739467) (lf 1006739467)) (node (lf 6936804533563976614036) (lf 9076734940747651481668) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 16980386013) (lf 3506491)) (node (node (lf 12013707411) (lf 7305793433487435923464) (lf 12013707411) (lf 12013707411)) (lf 1581121) (lf 7986798663) (lf 85771570872336)) (node (node (lf 119307280490633) (lf 1343524) (lf 119307280490633) (lf 119307280490633)) (lf 7969930299079227113608) (lf 132507192058031) (lf 92369446043676))) (node (node (node (lf 1006706695) (lf 138549740404776) (lf 1006706695) (lf 1006706695)) (node (lf 1053937981860438154) (lf 118760409858116) (lf 1053937981860438154) (lf 1053937981860438154)) (lf 135804250415303) (lf 3195139)) (node (node (lf 95118293082253) (lf 138552827412566) (lf 95118293082253) (lf 95118293082253)) (node (lf 101716973658265) (lf 9076897081329353392216) (lf 101716973658265) (lf 101716973658265)) (lf 1826975) (lf 3178833)) (node (node (lf 12147925139) (lf 9002947931467330224136) (lf 12147925139) (lf 12147925139)) (lf 125907571875973) (lf 7584161833) (lf 98965710602256)) (node (node (lf 1288081172555022350) (lf 1704016) (lf 1288081172555022350) (lf 1288081172555022350)) (lf 16040681671) (lf 16175177937) (lf 8855247889082935050268))) (node (node (node (lf 11208417415) (lf 138550008840236) (lf 11208417415) (lf 11208417415)) (node (lf 1062952877763625100) (lf 130855843250256) (lf 1062952877763625100) (lf 1062952877763625100)) (lf 6510288983) (lf 3178773)) (node (node (lf 87420906365063) (lf 81372987424776) (lf 87420906365063) (lf 87420906365063)) (lf 104466222563498) (lf 1925349) (lf 3342697)) (node (node (lf 47830836371475) (lf 134149814779916) (lf 47830836371475) (lf 47830836371475)) (lf 40136939708425) (lf 16040960235) (lf 86871619387416)) (node (node (lf 99517145063557) (lf 114362363281476) (lf 99517145063557) (lf 99517145063557)) (lf 62128917192721) (lf 16443662517) (lf 6346436652957855711262))) (node (node (node (lf 84122371432581) (lf 7379562416274619760686) (lf 84122371432581) (lf 84122371432581)) (node (lf 133052988022930) (lf 8707836081472738623544) (lf 133052988022930) (lf 133052988022930)) (lf 123709622395033) (lf 3178789)) (node (node (lf 44531361882121) (lf 90169080578056) (lf 44531361882121) (lf 44531361882121)) (lf 12685058205) (lf 15906709733) (lf 3506557)) (node (node (lf 1253401) (lf 129752305074196) (lf 1253401) (lf 1253401)) (lf 57730333745161) (lf 132507057823917) (lf 1245208)) (node (node (lf 126455112851590) (lf 127557845188696) (lf 126455112851590) (lf 126455112851590)) (lf 14430134419) (lf 7986913369) (lf 7084360459103108497438))))) (node (node (node (node (node (lf 1106053) (lf 109961766567966) (lf 1106053) (lf 1106053)) (node (lf 57727112241189) (lf 129757942218856) (lf 57727112241189) (lf 57727112241189)) (lf 16443400389) (lf 7852597337)) (node (node (lf 110512261111941) (lf 138550143057966) (lf 110512261111941) (lf 110512261111941)) (node (lf 64324987297813) (lf 9003074058645175894072) (lf 64324987297813) (lf 64324987297813)) (lf 1810643) (lf 3162407)) (node (node (lf 79724190736521) (lf 7969741112153366380552) (lf 79724190736521) (lf 79724190736521)) (lf 1564735) (lf 15906676933) (lf 3441023)) (node (node (lf 48929945329673) (lf 108861718052886) (lf 48929945329673) (lf 48929945329673)) (lf 128107668906183) (lf 1135039063399415980) (lf 131951596797976))) (node (node (node (lf 9463472261) (lf 9297933724652820332584) (lf 9463472261) (lf 9463472261)) (node (lf 828755251310133384) (lf 7674728331454972461094) (lf 828755251310133384) (lf 828755251310133384)) (lf 1098999269451923604) (lf 210014640521278)) (node (node (lf 13624270987) (lf 117660629778496) (lf 13624270987) (lf 13624270987)) (node (lf 9002857885867424645268) (lf 8707800060372300988486) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 6510338135) (lf 3440961)) (node (node (lf 1220629) (lf 9002893888271801679880) (lf 1220629) (lf 1220629)) (lf 175926223028280) (lf 15638257863) (lf 86871082516496)) (node (node (lf 972878684850667668) (lf 118758262374436) (lf 972878684850667668) (lf 972878684850667668)) (lf 1663051) (lf 1974385) (lf 7084324429206577840156))) (node (node (node (lf 2617368583) (lf 138549740404776) (lf 2617368583) (lf 2617368583)) (node (lf 11068532865973856059404) (lf 135253084520516) (lf 11068532865973856059404) (lf 11068532865973856059404)) (lf 135804116164759) (lf 3416479)) (node (node (lf 774704907479523466) (lf 131954281152576) (lf 774704907479523466) (lf 774704907479523466)) (lf 105565532782744) (lf 1585320401457315920) (lf 3375457)) (node (node (lf 10268876933) (lf 78074720927756) (lf 10268876933) (lf 10268876933)) (lf 1468229559387742214) (lf 128108608430249) (lf 123154966773776)) (node (node (lf 122056462221454) (lf 1998964) (lf 122056462221454) (lf 122056462221454)) (lf 16040845455) (lf 16577880275) (lf 117658213859356))) (node (node (node (lf 40133852274697) (lf 109962706092076) (lf 40133852274697) (lf 40133852274697)) (node (lf 131403384938639) (lf 130856380121176) (lf 131403384938639) (lf 131403384938639)) (lf 6510288921) (lf 3277079)) (node (node (lf 11745239183) (lf 90169080578056) (lf 11745239183) (lf 11745239183)) (lf 4094074925) (lf 133056612319460) (lf 3277173)) (node (node (lf 87421443301511) (lf 107761669537806) (lf 87421443301511) (lf 87421443301511)) (lf 48933166964745) (lf 1071986469458493610) (lf 7895963151853741735960)) (node (node (lf 1026919682631073957) (lf 114362497499206) (lf 1026919682631073957) (lf 1026919682631073957)) (lf 16175079633) (lf 1135041812513980596) (lf 7379454321087469649950)))) (node (node (node (node (lf 1204359) (lf 138549069316126) (lf 1204359) (lf 1204359)) (node (lf 31338833158153) (lf 91270471270436) (lf 31338833158153) (lf 31338833158153)) (lf 16443482329) (lf 1693418338862825560)) (node (node (lf 110512261243017) (lf 131953475846196) (lf 110512261243017) (lf 110512261243017)) (node (lf 134702591025331) (lf 8560181070686570725444) (lf 134702591025331) (lf 134702591025331)) (lf 1728715) (lf 3391789)) (node (node (lf 936828446616682632) (lf 114358336749576) (lf 936828446616682632) (lf 936828446616682632)) (lf 4228243487) (lf 15369543845) (lf 7379382255796850196496)) (node (node (lf 10330573028832560971784) (lf 134150485868566) (lf 10330573028832560971784) (lf 10330573028832560971784)) (lf 114912455598217) (lf 7584210991) (lf 6641539521041959993372))) (node (node (node (lf 10000375941) (lf 9297942731852075089960) (lf 10000375941) (lf 10000375941)) (node (lf 1044936279962452104) (lf 118759604551736) (lf 1044936279962452104) (lf 1044936279962452104)) (lf 48934106488855) (lf 16980385985)) (node (node (lf 24740957921293) (lf 138551887888456) (lf 24740957921293) (lf 24740957921293)) (node (lf 3825639465) (lf 9076770970644182138950) (lf 3825639465) (lf 3825639465)) (lf 6376054815) (lf 3547567)) (node (node (lf 29139004465157) (lf 8560181037701221892104) (lf 29139004465157) (lf 29139004465157)) (lf 106115624304824) (lf 16040911015) (lf 94567664025616)) (node (node (lf 1279072875734867988) (lf 101166210285606) (lf 1279072875734867988) (lf 1279072875734867988)) (lf 16040730827) (lf 62129722695761) (lf 95667980976156))) (node (node (node (lf 9597689991) (lf 9297942734051098345516) (lf 9597689991) (lf 9597689991)) (node (lf 130304812884133) (lf 129755660517446) (lf 130304812884133) (lf 130304812884133)) (lf 8191327264458147414166) (lf 3178761)) (node (node (lf 25840603766799) (lf 131954818023496) (lf 25840603766799) (lf 25840603766799)) (lf 1414164371881738282) (lf 15101305049) (lf 3490145)) (node (node (lf 12147990677) (lf 108861046964236) (lf 12147990677) (lf 12147990677)) (lf 15503909063) (lf 132506789159081) (lf 105562780467216)) (node (node (lf 29140078370853) (lf 114361557975096) (lf 29140078370853) (lf 29140078370853)) (lf 1071978771065159822) (lf 2007157) (lf 109961632350236))) (node (node (node (lf 79791760605869320014209030) (lf 9298122878036193493036) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 1071961176664260750) (lf 130857453863016) (lf 1071961176664260750) (lf 1071961176664260750)) (lf 14564384921) (lf 3490077)) (node (node (lf 11745222791) (lf 107761266884616) (lf 11745222791) (lf 11745222791)) (lf 8389107757) (lf 7047258181) (lf 3187075)) (node (node (lf 118208171532423) (lf 118756785979406) (lf 118208171532423) (lf 118208171532423)) (lf 44535120437257) (lf 68726792429613) (lf 95667712540696)) (node (node (lf 10847144907794660253702) (lf 134153707094086) (lf 10847144907794660253702) (lf 10847144907794660253702)) (lf 132505178546321) (lf 974935) (lf 94568603549726)))) (node (node (node (node (lf 872488965) (lf 8855301933377975222302) (lf 872488965) (lf 872488965)) (node (lf 101716168335525) (lf 8560262117887677497380) (lf 101716168335525) (lf 101716168335525)) (lf 16443449493) (lf 1711436585663037532)) (node (node (lf 7379454317793297612932) (lf 8855301945472603127860) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 101716973625493) (lf 8560226106682844512324) (lf 101716973625493) (lf 101716973625493)) (lf 6510321693) (lf 3424565)) (node (node (lf 1543675923) (lf 130851011411976) (lf 1543675923) (lf 1543675923)) (lf 12953575583) (lf 7047274535) (lf 6641530507245635469328)) (node (node (lf 119307280507017) (lf 8707745990788493377558) (lf 119307280507017) (lf 119307280507017)) (lf 119311039013001) (lf 16175194347) (lf 86871887822876))) (node (node (node (lf 13221666949) (lf 1376296) (lf 13221666949) (lf 13221666949)) (node (lf 15772000427) (lf 135252279214136) (lf 15772000427) (lf 15772000427)) (lf 119311441748119) (lf 16913268928)) (node (node (lf 95118293049483) (lf 2064508) (lf 95118293049483) (lf 95118293049483)) (node (lf 3825541145) (lf 9003056061838852423768) (lf 3825541145) (lf 3825541145)) (lf 15101321375) (lf 3162439)) (node (node (lf 10268876947) (lf 7969930263337716285448) (lf 10268876947) (lf 10268876947)) (lf 178127595151364) (lf 9076870068535266164902) (lf 9297942718657935556624)) (node (node (lf 120958896808084) (lf 1507384) (lf 120958896808084) (lf 120958896808084)) (lf 14027382927) (lf 16175194321) (lf 98966515908636))) (node (node (node (lf 10134610055) (lf 109962706092076) (lf 10134610055) (lf 10134610055)) (node (lf 1062944631225090188) (lf 118761215164496) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 9076798001593970114710) (lf 3408145)) (node (node (lf 87420906365067) (lf 76974940848136) (lf 87420906365067) (lf 87420906365067)) (lf 1564851) (lf 843877) (lf 3260771)) (node (node (lf 17044108140563) (lf 90169349013516) (lf 17044108140563) (lf 17044108140563)) (lf 44535120453701) (lf 1080992019110232232) (lf 138548129792016)) (node (node (lf 99517413531813) (lf 130854232637496) (lf 99517413531813) (lf 99517413531813)) (lf 62128917192777) (lf 13724936101522781798452) (lf 131951865233436))) (node (node (node (lf 92919001325703) (lf 1425454) (lf 92919001325703) (lf 92919001325703)) (node (lf 12148170899) (lf 135256305746036) (lf 12148170899) (lf 12148170899)) (lf 15101272265) (lf 3440927)) (node (node (lf 9346855575561) (lf 127552476479496) (lf 9346855575561) (lf 9346855575561)) (lf 12953559197) (lf 7315693605) (lf 3416479)) (node (node (lf 963853893275631750) (lf 114359142055956) (lf 963853893275631750) (lf 963853893275631750)) (lf 57730333810761) (lf 132507057873069) (lf 7084360455804573614104)) (node (node (lf 95668787273862) (lf 129756331606096) (lf 95668787273862) (lf 95668787273862)) (lf 1990867) (lf 135805928259798) (lf 7084333437505344225310)))) (node (node (node (node (lf 1409392645) (lf 131951999451166) (lf 1409392645) (lf 1409392645)) (node (lf 101716168319113) (lf 114360350015526) (lf 101716168319113) (lf 101716168319113)) (lf 1098999269854691524) (lf 16980549869)) (node (node (lf 9597722763) (lf 138550545711156) (lf 9597722763) (lf 9597722763)) (node (lf 9002857885867424759972) (lf 8560262135479863541828) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 15101304989) (lf 3522875)) (node (node (lf 14161191059) (lf 7674728314962298044424) (lf 14161191059) (lf 14161191059)) (lf 1441187619047702584) (lf 7986798631) (lf 9297861653864642740240)) (node (node (lf 119309428007061) (lf 101166076067876) (lf 119309428007061) (lf 119309428007061)) (lf 8560226109437932765320) (lf 16175194287) (lf 9297915703657241051164))) (node (node (node (lf 1543577607) (lf 105564391079976) (lf 1543577607) (lf 1543577607)) (node (lf 1417261) (lf 127556503011396) (lf 1417261) (lf 1417261)) (lf 119311441649815) (lf 3219847)) (node (node (lf 95118293049477) (lf 138554572243056) (lf 95118293049477) (lf 95118293049477)) (node (lf 106115288604825) (lf 9076897090125446414440) (lf 106115288604825) (lf 106115288604825)) (lf 1843297) (lf 3211601)) (node (node (lf 86321931657349) (lf 9076734907762302648328) (lf 86321931657349) (lf 86321931657349)) (lf 125357748953220) (lf 7047028777) (lf 105562780467216)) (node (node (lf 1288081174635470870) (lf 1769560) (lf 1288081174635470870) (lf 1288081174635470870)) (lf 13624729743) (lf 16175145169) (lf 9297969746852769595420))) (node (node (node (lf 13355901063) (lf 7379562415175108132908) (lf 13355901063) (lf 13355901063)) (node (lf 1433647) (lf 134154378182736) (lf 1433647) (lf 1433647)) (lf 5973401673) (lf 3195157)) (node (node (lf 96216999387271) (lf 81372987424776) (lf 96216999387271) (lf 96216999387271)) (lf 4362575925) (lf 1990885) (lf 3244397)) (node (node (lf 10256524826167014998022) (lf 7674674273965792755724) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 48933703852103) (lf 15906726091) (lf 86871619387416)) (node (node (lf 125906229469349) (lf 118760409858116) (lf 125906229469349) (lf 125906229469349)) (lf 1513271052884049936) (lf 16980549861) (lf 6420223629252828135454))) (node (node (node (lf 92918464454789) (lf 105564793733166) (lf 92918464454789) (lf 92918464454789)) (node (lf 1482805) (lf 9002983986652628320312) (lf 1482805) (lf 1482805)) (lf 1008925627905540248) (lf 3195173)) (node (node (lf 10035389073414974177288) (lf 7969732104954111623176) (lf 10035389073414974177288) (lf 10035389073414974177288)) (lf 16980091061) (lf 16443580645) (lf 3539325)) (node (node (lf 13745439023113) (lf 101165002326036) (lf 13745439023113) (lf 13745439023113)) (lf 114912455614661) (lf 139104396091565) (lf 117657945423896)) (node (node (lf 126455515504774) (lf 129756868477016) (lf 126455515504774) (lf 126455515504774)) (lf 16309182611) (lf 7986913337) (lf 98966650126366))))) (node (node (node (node (node (lf 1138821) (lf 1294366) (lf 1138821) (lf 1138821)) (node (lf 31338833174537) (lf 134155988795496) (lf 31338833174537) (lf 31338833174537)) (lf 14161584277) (lf 7852597305)) (node (node (lf 92919001391241) (lf 105565196386356) (lf 92919001391241) (lf 92919001391241)) (node (lf 93091568025198314593337380) (lf 9076897063737167347768) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 1810635) (lf 3211559)) (node (node (lf 114908697043081) (lf 101164197019656) (lf 114908697043081) (lf 114908697043081)) (lf 4362592303) (lf 15906676901) (lf 3506559)) (node (node (lf 48932092846101) (lf 114359276273686) (lf 48932092846101) (lf 48932092846101)) (lf 119310502125705) (lf 1135037413930598572) (lf 138548666662936))) (node (node (node (lf 10000343173) (lf 6641611585233067819048) (lf 10000343173) (lf 10000343173)) (node (lf 1044936279962468516) (lf 7674737338654227218470) (lf 1044936279962468516) (lf 1044936279962468516)) (lf 1098999269854576788) (lf 210014103650366)) (node (node (lf 909820592747806859) (lf 138551351017536) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 1515577) (lf 9002947965552190685254) (lf 1515577) (lf 1515577)) (lf 794719) (lf 3473729)) (node (node (lf 29139004465171) (lf 9076680864566774104072) (lf 29139004465171) (lf 29139004465171)) (lf 175926223011896) (lf 15638257831) (lf 92368640737296)) (node (node (lf 7969822186296669536392) (lf 127554355527716) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 1925323) (lf 62129856946281) (lf 94568469331996))) (node (node (node (lf 2617434119) (lf 95669054717996) (lf 2617434119) (lf 2617434119)) (node (lf 95119232770189) (lf 114362497499206) (lf 95119232770189) (lf 95119232770189)) (lf 135804653068487) (lf 3449251)) (node (node (lf 774704907278172292) (lf 138551351017536) (lf 774704907278172292) (lf 774704907278172292)) (lf 864792845361676440) (lf 1585320401323098192) (lf 3408225)) (node (node (lf 12147957909) (lf 78074720927756) (lf 12147957909) (lf 12147957909)) (lf 14430052551) (lf 132506789388489) (lf 131951059927056)) (node (node (lf 122058542669974) (lf 2015350) (lf 122058542669974) (lf 122058542669974)) (lf 1071978771065159878) (lf 16577880243) (lf 138548935098396))) (node (node (node (lf 40134926016521) (lf 117659287601196) (lf 40134926016521) (lf 40134926016521)) (node (lf 855780147877691534) (lf 134154915053656) (lf 855780147877691534) (lf 855780147877691534)) (lf 5973286937) (lf 3424537)) (node (node (lf 10671480971) (lf 91268592222216) (lf 10671480971) (lf 10671480971)) (lf 4094074909) (lf 1876069) (lf 3252619)) (node (node (lf 118208171548823) (lf 118756785979406) (lf 118208171548823) (lf 118208171548823)) (lf 57729259986953) (lf 1941613) (lf 94568200896536)) (node (node (lf 1026915284316102788) (lf 118760544075846) (lf 1026915284316102788) (lf 1026915284316102788)) (lf 15101206673) (lf 2023543) (lf 92369580261406)))) (node (node (node (node (lf 1204363) (lf 7379562407478526738462) (lf 1204363) (lf 1204363)) (node (lf 57728185999397) (lf 7969741127546529169444) (lf 57728185999397) (lf 57728185999397)) (lf 14832836757) (lf 1693418338057388088)) (node (node (lf 6198790635083801870468) (lf 138550545711156) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 99517816152213) (lf 8707755023276515573828) (lf 99517816152213) (lf 99517816152213)) (lf 122060556353738) (lf 3457325)) (node (node (lf 114358941237388) (lf 118756383326216) (lf 114358941237388) (lf 114358941237388)) (lf 516143) (lf 9003074085041038983332) (lf 83572547584016)) (node (node (lf 84122774184073) (lf 135249997512726) (lf 84122774184073) (lf 84122774184073)) (lf 128107668906181) (lf 7449960495) (lf 86871887822876))) (node (node (node (lf 11074117765) (lf 7084360464600666636328) (lf 11074117765) (lf 11074117765)) (node (lf 3154485291) (lf 127555697705016) (lf 3154485291) (lf 3154485291)) (lf 65426915254295) (lf 16175079617)) (node (node (lf 24740957888517) (lf 1753174) (lf 24740957888517) (lf 24740957888517)) (node (lf 3825639449) (lf 9076843028238220197958) (lf 3825639449) (lf 3825639449)) (lf 778271) (lf 3195205)) (node (node (lf 10182836929063844724740) (lf 8707754990291166740488) (lf 10182836929063844724740) (lf 10182836929063844724740)) (lf 178125716103172) (lf 16577781959) (lf 94567664025616)) (node (node (lf 1279072875734867980) (lf 114360350015526) (lf 1279072875734867980) (lf 1279072875734867980)) (lf 14027415695) (lf 16175194349) (lf 95667980976156))) (node (node (node (lf 10134560903) (lf 7084360466799689891884) (lf 10134560903) (lf 10134560903)) (node (lf 130303739076749) (lf 130855172161606) (lf 130303739076749) (lf 130303739076749)) (lf 9076798002144061571222) (lf 3326217)) (node (node (lf 25840603750411) (lf 138551887888456) (lf 25840603750411) (lf 25840603750411)) (lf 1564861) (lf 15101305041) (lf 3514795)) (node (node (lf 12147925125) (lf 114358605185036) (lf 12147925125) (lf 12147925125)) (lf 14430036103) (lf 1080992019110461640) (lf 109960827043856)) (node (node (lf 10773348923201055662084) (lf 118759604551736) (lf 10773348923201055662084) (lf 10773348923201055662084)) (lf 1071978771065127054) (lf 7852679221) (lf 8855337961075482624028))) (node (node (node (lf 84122371432583) (lf 98967723868206) (lf 84122371432583) (lf 84122371432583)) (node (lf 1071961176664227982) (lf 135255500439656) (lf 1071961176664227982) (lf 1071961176664227982)) (lf 123709622509769) (lf 3522845)) (node (node (lf 11745353871) (lf 108860778528776) (lf 11745353871) (lf 11745353871)) (lf 8389107741) (lf 7047258149) (lf 3219847)) (node (node (lf 711652314142883974) (lf 82473304375316) (lf 711652314142883974) (lf 711652314142883974)) (lf 57730333745221) (lf 13429788193594314408036) (lf 95667712540696)) (node (node (lf 1324114368224616454) (lf 135253218738246) (lf 1324114368224616454) (lf 1324114368224616454)) (lf 1080987069898621072) (lf 135805928259798) (lf 7084324430306089467934)))) (node (node (node (node (lf 1409359877) (lf 109961766567966) (lf 1409359877) (lf 1409359877)) (node (lf 101716168335497) (lf 9076843009546522525732) (lf 101716168335497) (lf 101716168335497)) (lf 16443482309) (lf 1711436585663037500)) (node (node (lf 7379454317793767399558) (lf 109963242962996) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 134702591025317) (lf 8707800059272789360708) (lf 134702591025317) (lf 134702591025317)) (lf 8389369885) (lf 3359035)) (node (node (lf 3422740499) (lf 134149546344456) (lf 3422740499) (lf 3422740499)) (lf 12819226783) (lf 7986864231) (lf 85771570872336)) (node (node (lf 119309428007063) (lf 8707754997987748134934) (lf 119309428007063) (lf 119309428007063)) (lf 128107668906121) (lf 132507192090799) (lf 9297870667660967264284))) (node (node (node (lf 13221798021) (lf 117659019165736) (lf 13221798021) (lf 13221798021)) (node (lf 11745452171) (lf 108864805060676) (lf 11745452171) (lf 11745452171)) (lf 122610110881991) (lf 16107962560)) (node (node (lf 86321394720901) (lf 123159664394326) (lf 86321394720901) (lf 86321394720901)) (node (lf 106115288703145) (lf 9076843038133824847960) (lf 106115288703145) (lf 106115288703145)) (lf 1827031) (lf 3211591)) (node (node (lf 99516339626131) (lf 8560226073697495678984) (lf 99516339626131) (lf 99516339626131)) (lf 15369576645) (lf 1908841) (lf 98965710602256)) (node (node (lf 120958896808076) (lf 1605700) (lf 120958896808076) (lf 120958896808076)) (lf 14966988943) (lf 16175177961) (lf 7379508363183486566428))) (node (node (node (lf 11208351879) (lf 1409068) (lf 11208351879) (lf 11208351879)) (node (lf 1062952877763674252) (lf 127557308317776) (lf 1062952877763674252) (lf 1062952877763674252)) (lf 1777753) (lf 3457297)) (node (node (lf 96216999387275) (lf 76974940848136) (lf 96216999387275) (lf 96216999387275)) (lf 1564843) (lf 1594336947366314084) (lf 3342691)) (node (node (lf 17044108140551) (lf 114358605185036) (lf 17044108140551) (lf 17044108140551)) (lf 48933166964805) (lf 1080992018976014504) (lf 85772107743256)) (node (node (lf 95119098552453) (lf 134152767569976) (lf 95119098552453) (lf 95119098552453)) (lf 53331750363153) (lf 16980549875) (lf 138548935098396))) (node (node (node (lf 110511187370119) (lf 117659421818926) (lf 110511187370119) (lf 110511187370119)) (node (lf 16308936883) (lf 9002902921859335503928) (lf 16308936883) (lf 16308936883)) (lf 15101272217) (lf 3490079)) (node (node (lf 44531361898509) (lf 129751499767816) (lf 44531361898509) (lf 44531361898509)) (lf 16980123837) (lf 7852564517) (lf 3441021)) (node (node (lf 963857191877664902) (lf 118757188632596) (lf 963857191877664902) (lf 963857191877664902)) (lf 48933703852041) (lf 139104127639725) (lf 98966247473176)) (node (node (lf 126455515512999) (lf 130855843250256) (lf 126455515512999) (lf 126455515512999)) (lf 1728659) (lf 16577773782) (lf 95668115193886)))) (node (node (node (node (lf 2483134469) (lf 138549069316126) (lf 2483134469) (lf 2483134469)) (node (lf 128105521160357) (lf 118758396592166) (lf 128105521160357) (lf 128105521160357)) (lf 990910679371776148) (lf 16980484317)) (node (node (lf 11476770955) (lf 8855401024664405458996) (lf 11476770955) (lf 11476770955)) (node (lf 9002857885867424759956) (lf 9076843027138708570180) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 2072797) (lf 3350935)) (node (node (lf 12013723795) (lf 7969876220142187741192) (lf 12013723795) (lf 12013723795)) (lf 1441187619047702584) (lf 6912794663) (lf 86871082516496)) (node (node (lf 119309428007049) (lf 107763145932836) (lf 119309428007049) (lf 119309428007049)) (lf 8560262138234951729288) (lf 16040943791) (lf 6420241642551826022428))) (node (node (node (lf 2617319431) (lf 109962437656616) (lf 2617319431) (lf 2617319431)) (node (lf 59926403915789) (lf 129755526299716) (lf 59926403915789) (lf 59926403915789)) (lf 135804250415255) (lf 3227907)) (node (node (lf 6346382602072256233604) (lf 109964048269376) (lf 6346382602072256233604) (lf 6346382602072256233604)) (lf 105565532881064) (lf 12986944728738600517712) (lf 3342675)) (node (node (lf 99516339658901) (lf 8560262102494514708488) (lf 99516339658901) (lf 99516339658901)) (lf 1630279) (lf 108807456308923179341512744) (lf 109960827043856)) (node (node (lf 1288081174635470862) (lf 1900648) (lf 1288081174635470862) (lf 1288081174635470862)) (lf 16040681615) (lf 1085498367919587536) (lf 105563585773596))) (node (node (node (lf 13356032135) (lf 105564659515436) (lf 13356032135) (lf 13356032135)) (node (lf 61026049810447) (lf 135253889826896) (lf 61026049810447) (lf 61026049810447)) (lf 48934106505241) (lf 3277077)) (node (node (lf 9731956871) (lf 82472499068936) (lf 9731956871) (lf 9731956871)) (lf 4362575917) (lf 1925351) (lf 3211631)) (node (node (lf 10256777027746147745798) (lf 9002947933666353479692) (lf 10256777027746147745798) (lf 10256777027746147745798)) (lf 57729796874311) (lf 15906726059) (lf 6641584554839210524696)) (node (node (lf 99517413499013) (lf 127556503011396) (lf 99517413499013) (lf 99517413499013)) (lf 15101206729) (lf 139104664461493) (lf 6641584558137745408030))) (node (node (node (lf 110510650499205) (lf 109962840309806) (lf 110510650499205) (lf 110510650499205)) (node (lf 64324987412517) (lf 9076770962947600744504) (lf 64324987412517) (lf 64324987412517)) (lf 778333) (lf 3227941)) (node (node (lf 1225023080250851340) (lf 91268592222216) (lf 1225023080250851340) (lf 1225023080250851340)) (lf 12684992669) (lf 15638241477) (lf 3359103)) (node (node (lf 48929945346069) (lf 118757188632596) (lf 48929945346069) (lf 48929945346069)) (lf 119310502125765) (lf 139104127590573) (lf 105563317338136)) (node (node (lf 1384489) (lf 130856380121176) (lf 1384489) (lf 1384489)) (lf 14564352197) (lf 7986815065) (lf 7896017198347805163550))))))
set_option maxRecDepth 524288 in
private def p20471 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1a7c32146578dc6195a34ac6eb0d29120637a84808d231bd434846418dc2190226bc6d709ad1a4e36a84d689031b0424043f18d7e0fc2166c69b05991a4634c82cc84e71a4c13946418d2209ca001c641000518fe31f80028c87190c0014b6f88d22dba00fc4f5003d1816025860497630c4c5804ae585de2b925d7c05b1659164e29785928adf017c2b74bad87e6112a5d5c16100212ea62818b4c84b70ea4247425584aa0b4c12d4b7f890e0f321c3c38708762dfa5d3c02b07312e96241848707912e8e2828b949743014429681fa8d171a7c3454b9f8a5217ba5cec55b157d2ce62538b389737123422a44198a6207da18ecaf50639101e20c8406972309840f64b8f80b62d4a377c0e900211bb6050848e8db71574247464f8c9e1b6c29f46df822a05fc0af4447888e2e421c2c05d07091b4e201848e87830f04247459380ba11241a843cf8b26135c36f86ef0da50f2e1e5848b079d194637686508e03066c01380948d2f1c0434b82cc89ab14945c7434189aa0d02213c19b004e0242211c423090a109a2a8c5230aa12e66246848b08952e5e16982668cc31bb43304b9580620cf2149c29305160b6a5c9c5c70be12de62e382da870b14941c28b78971f13fc5c74b918882123a1c0c525070213fc2a94b8f8702153a599c19116652e360728110971719ac3394b8984720b6a28dc51f03dd0d0e28d842b06852e1e1f98454970b14a4582845389c6168a21cc439086a123a228c4510912114a5c1c46d082d2e060ca804f01292dfe2978b7d80a60d425bdc025020a17da373c4fd0aa51a2634486538dce194a5bcc43d06a12dde004800502dd05c600281708ccb1b843324b7587ce2d0a152c1db029e0a8615282d105412dce25383110c4a2b3c0de4b71896e0d1c2254b6f89322db625884d2962f017c58b4b6b828212842104177871613fc2a7417382ee00340b9420f841e2dac4d3820d13a12dae10882131339083e47a88eb041e23925b4c02f03c51dd618484a916790ad615a82b10ee92d9e08c81508b13126423a84d28b0b162426d85848df31be4347c6e30d1d2d961e783c7014a03c25b1c50d03d506ce25081b2880f101c24740bf813a02fa2f2c5c30bc92d862e185090bc912d625a81c896bf039c0084b5d8932134a5adc4d909b6168a36dc69f0db5007e00f823f039d2d6625081b696af053414f4b55813a03c252bc4b7091d17de04e80c28be717cc27085f68b4f296452d85a714ad2bce579848e957704e455d4b538a6207f258dc31316351c262418487078d1a7638482cd0d5a1a7255dc4a103692a1e129825b0466030232fc3170cbd29fe18985a2946b02740604a2f946a28ba326c233002101b628d80410682193403646e586260cb2340c0df0221182e1fa85ca8c0b147c1a045d58baa181c3028a7e8bab2a1c3058aba83a713dc0e985d50d021b843724a798bfa17ec53c4b5189660f2235ac04d0191193635a86ed0c992d3e1188266969b18742c046f38a421542374c68303a5191637986450d8e1302323c6470dd12d2e37686b49693266c4df820513552d1e0278090968b10042474b438966134a064c231014603c2062c0c5000e032259ecb3d09812d062ee85d709c92cfe2618b3d8646026636686cf0d51025e04c8005012d18f61da844c8c77000c31e863a967702840614b3989862cde3138b358dfe1b12333c6eb0ccd28be5308a2f0c0629ba51aca35145a18045344a358c1617fc51a44ef89de073a20bc3f3089d10162028417091d2cce08c81748cbb08c412844438dde19721d8c3ab0762110c2474b318a1a00dc19e467d8dde19f2359c11b05b519c635986708cf3075c008464b8cf2130c32586d096432c843384b2f8b1609b2596c53103f52cae08f816e965304640b74b27893a2b12592c0ef04d92c8e17f832496431c043624b1f829604e40084b1d826a05140084b1b846209b2192c4a106492c6636184c28d6326ec4b083b51371197e25d80ef039115be29981fc89e71b8432f4001800213cc19886b10add1b7637386dc8d5f1bbc3574b178a6607ea358c6dd0dce1ac258ac66b0d8d1a3637a868c8d872b6436346b38e021bc2341c6b30d861a0a589c2f315f52c462518303036d21ee185830f10f50ba62e882e90c3114ee29d81cd14212c3e1188268961b148c2a74b0b89fa1794270854e961313642f845578aae181430389ce8aaf274430489fa8aab155426c855693af275c500860b140d2c1e32486fa960b14a42f84aef85d62bba581c6ff0de12c06179832c95ef0b9c57b4aff857a0cb257ec2b915952bee118825695f317ec2fc89fa95ef125c2e8861895eb1a8c335c6f50cd52bce09081c695e315ac1224aef892e15ac30d4aed84620be416d4aeb892e06b2574cad90d452b9e17d813f03692b9624b861895c7051c0d54ae18cf61a16376868495bf1c2418f86ab8c961aaa56ec11900212b6e1f9842095b31bd43794ad786120c8c56ac1bf15a71a84568c7010ce12b3e38386778d9e19da37fc7010dfd2b3615b8acb85e20cb2564c323158f1bfc38086a0958b0bfc0db4ac3860e19b61708323015a1aa40d786498c9219b232ac0ad035e03fc33586f50ca90c9e18184a3064b05040da42c9864e0b241924ac1892a0b840d644c789520c240de44c5811a06aa23fc4c708fe131255fc3a7078d) (ReplayFast.packedGroup 6 0x14bc22083509a03129c2604b2785fe2c9a67fc0bb18d133f636284c099f7129424a84c099f30acc1644cf785ae0b3c1294cf585f60c92679c09b19e3007465f44ad895a05640de4cef81c6042a676c4a909862ce4362858b15a22c6c06581be99d712ec674c0e30391339e2608ce5966a189260cc26904da027460c4ce385f2303414e4ce1892e06ba66fc05716a5337632581be998f0e0c6634cdb887617ca66cc031018d1ae6025851f0d71335e01780c699ab156c2d785a296332c6430d4ccf805e333a669c033084533460c7808e999f141c12781e6999b17841514ccb95c2073a664c02f04a5331e08380250125331601680c69047208c39541ed84c214640f64823904602b43cd4cc3895e06fa29fc4e9041614fa660c2e1092a1dd25f5c49705de186a569cad306411a9e02f8bea8d1f1a3c3534cbf89e604ba60ac4af182932f627d858309be153a14cc033053132ee236835099730f8c0894cb783be094265ac61d083932ce26f8586996300ac013841e8b6714842d94caf89523252656c309064113b61b984ec9957051c15d81a699531414281841c977f0f841a380ef177d15862b0848e994f12546084ca5962200b463d4ca382d605b40084c7d87e611ac20f4299853231f2650c23704d9177e2bc857309c917662ec85df09c9327e25c81670389327625c8167038d326e24a8c8c993312546468b150981325e24a8c8d162a130a07fc47f01fe196632c86d089171234245844e992b06fc590cb2109810506236814099271bfc568831118da06fc2c580cb07a1324625b8b9b07a1323e1f984b7068e11ac5b8844d16e7179c0a98b72991b0bac05681ae99172a5449b835b1545322606f834f0795321e0388110990b1a8c18f4c7b894631ea641c2df04893206043811298fb142c0f5426f894631f2135c26f05ae09aa634c2fb18d131fe072859d04d905060a0841e98fb04fc63dc303036931e6563862498ef124c1744aff86262bfa63ac027012531ce17a832498e3015c0fa4c6f962e0f2a636c311095e189a635c3a9014d31a609f81b098cf141c0f34c21824a3082632c31315f9114e270845298c707c41614c6180b62ca262fc5c717e92cbe0658b2e98bb016c0fa4c5b8a52168a62cc1e50a16141c3114245845e091262bc3e90221315655d801098870ea46214c538af615d42724c5180f6044a61dc4ab1875313e2f68c4d86161892625c1d504ea0a6a61bc2ff017606c4098813d00de021c3268c36988b02e46224c4983aa0a6a623c58d0c4d31160598010988703640534c4183aa089261fc14708412c9e24e8b2696eb12645ba4b27964e06d401680b5026200420fbc52d03ed30f625983e509a530e617f8c389443080c5104c3b8bda189261cc49d17f930de05d81b104ae094409e8c32986b095c1288c338a0e07a2618c1d5185a30be30e8252985b075414e4c2b87e61132614c3e90225309e05d8b10984b0ba43db4c23869a1392610c5cd053d307e23b84d2983b126460dc47716e9306602b801091c3137447044b5862e12d260bc45b08fd30561888625159e06fa609c2bd162d304609481ac981f0a8c606c2d904a5302e19682d704a530260a681b496072c0c30c4c078c8e1c12602c49d1775300e244841c896b038425a4c018a1607925ffc6f70c8e18425fec0bb036d2fee12882350b0126462108901883a238e01a86e091c3138c2c040498066078a023c50103c9010602080470096012447040478082240402388e2808300f401f804113212fe62808bb38052079a1c4c38917652b7602a8adc97ef04642274bf5823609ea132c05704c91b3e02b86ce97e700bc0f345b38b6605da5f8c4b90391193e02d81fa8a2708ec16d406b842a2c5a00ac0150a2603ec2d5864f00d510de1d58433886e10cc2474bef89fe0e2c5ca43c1877a0f020e8c28303a12fb627e854e83a313dc0e84beb8a6607e25f4c195168d2f9e1d78a5697030e5c014822117011b665e486d897cb13640f34be385f22bea5f0c14715b52f7e0b1812297bb0c4c5664a5787e6295a5edc48909a5275e01184f913ad2f661fb81228ca71484329468380520952199c4f9039e1a0c1994bd785e60cb416b825697ab00ac1c6809297a714340f34bd18052078a5e7c4b708952f2633e81d08da712f431b426584ca14b40fe46cf84ca1b3a35dc40f0da51abe2af8bc886630f7435e86bb0d5e2d2c1984239847213925e6c489091a0f325e5c4df0b01158e2b18bc9813e08ea5e3c3150d992f1625985889787126420f471188ca116c3884bc18276048a455c8ab02b2201231fc63f01a52efe2ce83ca977b148c2a94bbb85ea06d25dcc0a10181194e2d8854e8c7f194c31f4bb7867a1424210463b813618ea5dac4d906792ece02986be95e300ac3c1434189760712197c6af065d0cc61a0833094f3013c0ba46eb801205d2276c6eb09da008436c89d78d5e0cca3c1c4ff06791bd622d84650f051bae276853e8dc714ac1a846b98d721812370c50506791b5e244848d07911a26058801083db034c34481ec8d731ae434581ec8dab16c42aa46cf8a5a07e2279c4f300051b3625d81c88d8314cc1a846bf8a4a0d42356c5310be1195617586548d3f0bb457845578aae275a28dc04b0a351a6e2fc8a788cdf1ab433746598d5a196234cc6cf0d9909ce34f82728c87)) (q (ReplayFast.packedGroup 6 0x5640c584ac84ff09fc308420d89760c546744141894205020f5c04d041a02420d8c50703d504f60068d96817b02f409e81b081eb252447480f512c1258e014808e801b003c00680f087730f0c1dc83989297258c4a588ea9a3f047c2e3827a83eb07d468f805b034137ee6be8a569a6f12e469b4df982a6179c065858b091636fa0a5c4a105fe02f40a54df780b62caa691c30f1a4537d60e6899a8c2f15ac30b44f7896e34220e7c4f7039d37ce2508a568c2f174430b4df1872a109a6dfc4b71b7e33fa6f7c479098937b618082da9bd707641134de98ace09522e4c5c907f609ea5bfc48316fd17162f985c5089936ae1858daa87070e0c0484de787fa172a13cc27905b5379600780090181378e00780c0965f2b4437f8b2e9bc30fd42104ddf85ba37526eec49f07e611b41e0844c9bb7075c040822c9bb300940604c1189b2168a24bc4971821375e6e686a09bab0c2c6e845d38d421bfc61d45c38b8617c22e7c5cf0ba6135a6e9c4bb059e07226e3c5c71b8d374615483209b9f14040f44dcd95a2330a6e5c4b7170530466088af6965f0c445974dc98cd606b26e3c00904f5304637d8649182137161c1844c9b8700bc016829a9b8303e4474424385be090a6dfc3d1068e0fba6dec55d07a136ee0058005018536e625783110379330e1888cc29b6f0f842a08349073936d60f3802905352fce09f8bf318d12d1e5bb8b469b672ca40da46e585e21b926d8cd2509c933ce06181b895d70bbc5758cf3198d36be1a38d67896e359a6d6c58b019609aa637cc6f04d536ae56f86269b5308dc6354da787f605ba285c3a714ad079e14d850b03cd36960f9826a8b3f167c2d084e49b47362402d82669b4300b401782a09b1336241364d7d875234b24a3cd7d128e03d407c89569907320c5ab4d9f87e61094210846b17452d5e16f83228ceb17845ab418b8cea199c0c54c23879a0f2c1d38c2297e7142c5f9829a8a170a6c285829e9b3b179c22a4d9b844e08b402881fc9aab050c6aa4d9986160c8a6cbc05502dd365609d829e9b272ba41914d918cf61a140f74d8f862a07226a0c5e30bb63442565c3151595344e6a08d1294430c5457e4513814a0e9c2894209841223ac4d6820b13a128462be8636941b2d540028a3491f723ec5088a21122123ee47d820b042228326c6c5410b7d362e026805104cd36262d081fb04cd23ee47d820511fd361e17c81df1ae5252e07a894a814f02d40534d8596be0d022b2cc530aca139245bc5ed116d360e1ac89289b03071c02a81c892d726ac4b08261138519c6012808e8c2b19c430a494791b2251c07d896a9aff120c24383d09afb236446b80f7121935ee027816e9af3150c2724d7781922d5412b4d2f868e12dc1e349b385b209424ccc0250121239e25b8d2e84270134049820d800e03c2103cb77009e023a100c201041a081c4cc420191ce080447242098426082410388f4842726cc10988e69aeb0c3c61d4d598976071c6ac81c8959f0c345674d73804a09426b8c0550191338e0f08ce2974309b45d082669adf01440fd4d6d845a089c0288b52959f16346918acf18d935ae13882a29ad308c4592c3171649345e2508d16883310640fb856f03ea31c402d8c909acf1b5c2264d65883215bc0fa805b08a1358e16c82a29ac30b8c30c4b258b3a2c926afc5e719a9357624f8622985f30bc1504d5b85aa31e212cc2f904b20a6a6acc16116bd34be697844c99071a3c6414d57868e0e6a6aac1db0541354e24f82fd0bc2188a6a8c04d00aa068a6a7c34707952cbe6368b2f19852c1e5838cc69a9b08d416d4d23895e348a5d5c1651755352e0b08bd896bf03ac5af4b6b88da0fcc5b54d49892e186a6a3c30d037d1bbe07686ee95db09d45764d45892e0bbc6a081ac9a87115c0d44d41960e2b9269fc1df146934f65aa80050bed08ee55f83cb01ce08ea0a4c1370292004257acaf5064534ee1508bd308452d5e17d8b569a73051c1504d379946071a69ac13300212bce0e38af302e934ce13b85ca8acb0e9c2b24d3184ea0042697c48d078d09a61348d2f04d934b60da8d2d036d2cb602b8b2c9a5f015c0fd4d2d805a030a695c2c503aa08a2694c949137603dc4b04d2781f62522692c27705b5348e06681be8dbb137426c85f48cff1b7433f4d2185b608d42724d1b85f2346a68fc05103e934761fa84248147028c11d4d1b84a6346614482da9a2f05340dc4d038942340a68ac3f5083929f617d8a7c9a27125c646425985b20962688c5950b321392687c2fb036934360ea822c99ff12dc1e64c378462094a2cbc5970b36139229fccff186d00561bc801483db01140f645158a2a14fa623c30f188d05061f9814099f303746434c1185ce3042616c2f918590cce011833299c3047c0ba46f588c61bd266ac4af19f1331e1778ce098c3014c6634c098a5233525fec19118c12fe617f8bfc94fb128460445d58baa17e430085ff14f92f4e01b8bd295e308845fc439187222bc2360c05f0d812d8e01b8b629a130c4456886ff1a11342e18a8c9c9a1312bc67c81bd0bce054c2274ca7892a0b9c23284c1162a329a683cb3117460942682c1b7194a030a681c1b5036e027458f414b829606e267cc3110c49308617784970cd62b640d68c2115c931e617e81470bc20a7a255c4ab061617b463c8cf88883) (q (ReplayFast.packedGroup 6 0x84437a876316922c5c6d340c9874201641a480c91b61161e53e8e4e81f703ec4de438f81fe0ca415c82f1097a028c53e85b70a6a161c5f18007141a35dc543825700b2078414b8295046a1c241c7847d07e61f8a1c7c541071e3474272458794fa2f8c0038d77150e016470481e105120a5c14a87090a8237846904535818a13ac3a040f188c603c207fc4bd014629f406586351aa6178424f84e90b6e16ec06284eb01de1e2422b80ff028e354421081a30a270fcc1fb817881ff115c07dc4631c9a03c6232870c81df125438d40a3897a039c53e80a3028e0ae431a8d5309d216dc2dd80fb08f20e8c0d183391755028e53e80ef0976032c25e80a307a60f842dd85bd076a0ebc6a9863505e20ca415b81c718e203fc078847d087e14d40e0c1c104770954543802d081a303a0e0c1e10381082e47489bf041626aa07fcd5314fa03c422b8e2101fd03c670480f0814703bc25d84bd014613a431a8329056e071c6388513047616dc2c3847d087a10fc29a8c5304ee387a2c3c57b05f203ac23585f3166633843ee81c10b0d1f761a485348477144c25e80a309d218d407782b718e212ec19481c714fa16fc1c2823b0e120f1c24687dc8a2712ec25e80a309d218d419481c7056e29f428985b7104638240778c7101e32d2407849fd86e62a4a411c57b05f203ac1d08349068e07045998ce10b0f38a4151451385f212ec07580e70b7e08ec70d8e09078e095454380311b2908ee17c85410a8e070412a8a8704a600b416c8c0f0bb634820e0c2f901ce077c144829719462d7c6a685f31bcd028e25d8a7d01d6039c07784bd01460bc43158329056e071c0e0882313fa11f421e823b078e2afc28985871c0a0a44062828b0a0a00e24fec4bb038e03ac235817513fa2ccc6708009077a319c20682a29047070405180ef056e31c425d8329038e0bc42df83850e120f1c4fe848d08d61f763f189bb11d226ac4cd82030e55070605180ef056e31c4194862b05e203ac07381c10b6e38942afc3a3168a0ce42af8e048383028c07782b706520bc453e80eb01ce16fc06284eb1c9612ec1f981c11c360f1c2258823177907062a084bb07e60d1c5b8823b1a4a17c2051ca7d01de12f431a82fd1aa616dc2b980c501460b140e08bc101f5070607580e716be38141fb81c10fb9393e06284eb01f639361d083471c971c444de4e498c6a13a62be8d52840b0814274421191e627ec4f889a504221caa5f1c2f901d208c45f18253005e0302723c5f108a9391617081ae89d327c447989fb06f213a2721cda10bed366616f8d989c83118c43247899c5e1c92358c4630f9919561eb8e2f102d040623f8caf0d8e1fac610878881ff23a44df86b101fe0d9c3a740ff88fe1b2c32b80ff0202195403388649c7f330c392465588fe1b2c32b810100ce19543e6472b8e5620fa682c4a3162202746824e3d87ae11943c04e3b89fa140414e4da7896e015c5968419089611440778da693fb12ec07780eb038e0f1c67085128db3129c26086d10d56228c1858b3d16ae145617087a289d327ec47989fd13622694274851500321b6271cc3130add339e2538ce7182a38de18787f29c6b0bf42ec86229c670b5c0e34e31894e339a6f3cde709c938be1888cae9c5b38546564def82a62c823f1c2950fc535e615d81471bdd2f0619c8bc09aab0aec0ed8d55045a178c2ed8d7897bf0fdc5ef4e2796620a826ffc4a90c9606ea641cc2b0de92f060a781db007103ee06289bf129226ec474837901f61d3a414cdc3018d1f8e5988e268fbb09d45e0479d892612543ce47db99060b2c3ed8de9061a20a23edc7db0fc637fc3ee4c83995e1f6c3f18c830fb92ece2838bb297bf09d45ef4cb389b232ca70dc5250702154c2f18423029e386a715c275027605cc0914e298bb6314a713c2970849382614a8e089c4b26f44df88e91356082c3b14e238bc60a72710c493092a1f5a70fc5db0c15387624987549c3704ec0084b4587460cdc2c34823890e12342f184ff083903c63b189bc800f001c00280f0881b10345a240ff904603fa6cac487091a107c0a7813b16bd34d62ed8d949a430be46904a03835606a40998178915700b469a406d8dea05cc4f389dd13f6262450188f306b222ac0364e1995422ac41b38934981f0be46074e17804e0a8a70ac2e105be0b8c3d548d581ee03e446a4dc180a600a4049496192c237044dd4e138d4e384a590c4a9164206f2709c0c51a5225ac3994d19815a1e52514c30915a90a461488d18941f214c39e890599321efa47ecbd312c60e8a395c3d70e55081651488fd040a084448248fd91fa082c5074a29942a24fc1018a288ec7119423187628c0f27cc4e6860713f1349e16c82d3054513ae4dd8d2711d1005627580149ac72a1c12a8253005a358a708c16708e61132707c493103d38362498d609c170fcc52b83ab0899382659882970845231e24988c69c0f0f5c4674e059a620b6a6c9c2e31b263582701c4a906123372407c463101d37fe18382df045e37fc5ab4e01861a32ba6ffc6970d4137f61eb887e81770fa405d81129bd312a41848c94945b12341e8497f920e243c0c1897e92fb16f42ab4907945a241c0c2897c9b2f038c64f4d49879a123c1fa859e95bf0c2c56f8c3a99d3021c088446185de19ac56c8cc71a9202a46f4418b88c2) (ReplayFast.packedGroup 6 0x3241d486bb081b103414f410181f6028c08082bb0f120f2c4b08c6f0d4e082c393478982020ae43c446e7818a03d43a0410181f6005405184bd020208ac41186e70c69208e07d81010456343400a805f01460bc4315832d060a38e46bf8ae7018a388422b81470342054c07a8b210e3d040607d80a302020f2c4b08b17104504060808789897a18d4372c5bb1aa5040607d80a30dca04041e586a7041207d64b0872682030bc419682d50dca18ac07d801500be0f4c22b8a7d028e38840fa820902021c9a373c46d1aa611e42dd834b8d820f2a09dc0cd1a8d04063f0847f0d8e04ec066830d020104ee3d68c2110f103ee05185bd007725843a04015814600ec00a85b10b6a258407d401580762b8c01d801512020d2c68686e5014604ec1f089bd0ec61bd46b282088697005417c803b12020cb416b82d500be028c2de85b70e7e38ec129852503aa154c1a3834b140604ea0fbc31905b500ee051803b0f121cfc373859d12020adc15c81f71c491b9e051803b0f1229f402f871112020ae44de80f10dea03d425b844d07a22ddc5dc44e3971e08a201dc015097a1b9c27185b5014600ea271c015097a138c373c2b91c91138e37384e312020adc58b8e249203005447ec4bd1c911b9e2718015014612f41f085bf0afa23f2271c0a3097a16f42d885b70a4a2dfc271890105720aec31a86e70fb924062d885bd014604ea271c0150b6e028c2de85b116fe12f42a3823509c638d447ec635057204ea39fc5bd0e7d1e261f083a10e7f16c41e54205896e113200ac01515c60812388c4891459178e02e8350840b005405185a504fa12f42f185af0b6216d46a9863505e20cb44b0820501e223cc4f889fb06f21cfa102c3a11c7208ac10245e3802a028c25e8a7d0bc61c441e985bb018a354c31a8e2105e20cb418289bd01e2252c25384c30d8a1bfc30186248e23028c53e85e3137a03c406289468bc70f841e58347137a258438845658842107c2f18b94829333fc1a840158146169413e801505720adc0a485af0b6216d42ce81f712c2081407889bc840b0e841a3834b11fa1c441024149802a0ae415b80a302760f842de8e25162e26f437a84b707e630ac5d7844a82770f2c01dc9bd12c203c41a38710802b017c05184bd0c6a354c2f0849f0b6e16ec2d78015027626f424484b7187e1bd200aca7d018a251c07783cb068e05240ff82bb0e221e244f889fb13fe23cc5008951007600520a4c3cb14fa31bc709405f80be12ec05184bd02910a5651e835b149508d627282350ac90526274814880bf028c25e805f0b5e354c25d814880bf028c25d8d8f00bd01ae488890906b2242a02fc0a309760a5403584bd0c6a354c2f0849f0b6e16ec1e683cb091a017c48081471c4e1092480c4bb08fa10f40e2405f89760f341d4848d0796127c2f087e300be031432f856f045223ec4a38726852b028c25d806b027612f40a4cd8f0c6904ee6a985e1093e16ec2d783cd091a240409d406b814612f4035413b891a121c210406b8976363c1f084bb0c6a354c2f0849f0b5e0f341e5848d068e0d2c035842106fe1092035c147027605d41a0405f85fa09bc14a8b2504d60b64035805f02920a8a14ac56f058a08a414a81db19e52b2e17581ac8fbb0bf431145c599ca130a2bac4a7189914d61d483c8853b0b54167829c842311fc0e0c0990591030e00780090185028e051859d078616642ca83c50a6a07042da85af14fa354c17c8d7700aa1f7400380cb166628347108a8705b20784272860b0b8a115c10841c18a6a0be42ba8315065a028c1e28575062a071c15c85350b5e0be453e80eb0b320f0c1df85b50b622bcc0e08d4115952bce1d0839d08d6102c5794bbd8b5e03fa565ce0915952d16636871e96670be41298d3f04ad2b2e17c8d6290c7128c3114845897a18d23eec5e30bb613922c3c479074114d605185b50a6915d605185af097a03fa1dbc30b1671028e1db87dd0b76028c53e8be281470edc3ee80a30b7613a42c384bd0ae91f7605184bd076e13a431a8bb1076e161c05187dd0b6e343453e8a0d18e213ac411c2090e4d1f761db8587014612f427485758c6a29f45068bd6876f161c051853507c20edc2dd83b5075e354c25e86350dca15d238ec493108915d625e8d530c6a0bc40658d3d071e0cb416a871d053e1034571813d190615d238ec1470d7604f464189bc8a6b29f429a46558926125438e45759c42195423f86c50d8e2b4433585748cab19543a0470d85de218a2c3c0a31596161a36cc3d70f99079e00482750276079a2c3ca7d014612f431a8d530bc213a42db85bb1c8613ac2c3845701de1b622c3c5e109d2390c27580fb95c603ea1c7c2fb1a2d03fe6a98634819303040ef8c0d1b85028e06584bd014629f407f862b05720adc06483d307c20edc2dd85bd076a38841c7845708fa11fc36286c715a219ac2ba8be3027a2e1c2f38ce68aeb38843e18e3f191a330c3f6438f9c1226f437a87631b4e2d22064c0a3097a29f407f82b9056e0ca431582f101960e3c2df80c908ae15d4710858708fa12dc108809d141a03045878b77165a2c5c5c3458788ae032c717871f09d6027450680c104960ce46db82688aeb028c07f82f10c560ae419482b7071e032422b8a7d01963884062821189d61e22064c5bf0b0e15d42bd80c91c12)))) (q (q (ReplayFast.packedGroup 6 0x12e47084b37811206aa20fc49f083d2cce18786e68db728044e782831349080610086da964b2cd425f4b19844207a24a5c94b14912c1e18a8bf095e70bcc6054adb86262d3a19ac023066928b64ee89e706b623ca501c317039127be267848e933b0dcc6c1499386160c824c7c0a9160e2faa4a5ca690862264a14ac4d909be160a035c29500d5247e176856b0926186a480c2f51a052336281861d0bc91fa629e85390fd110b62168985085e27ba216c42d0856263a43bcbb7083d20de19682f70c6120a62ad8c110b01208e25e86308fc7013c66847db8bda20da3cec5ed10ed1e2628485468efb1d4c2b58754851f0a3c5fa45718b52156411f85708e4f1b041d58a5689130c2c24984888e1b163459c46f5861212a459f403b85da15ac01d433589f20cd2374c04d01210d165a583448db726744d6820311d51abe57a8ac08d3b0bd45ac4487891a121c20e46818ea60f5c4664655894e171219ac6e9066915ce1ea83db0e9d158e232847e8abf0c5469b4547893211a456d453199521b6c2c0450f971606f2274c3df168512be6eb82c889130b8c6808e310d8e1b4456c86ab1ac217f4190447d8d32118c23f441b88fe02646ea41c18382305a206c31118750f1616e8dd0869308bc34e8c46866f129422d84c086630b9c0d6414982920f2a18ec30f1c610a5614a837306ce28da14bc2e1063904d609a8d4a81d303a46d442898032268a132c31119d903262578c9281470be4618405f86aa0cc201dc4931631005653e805f11fa00541f481f9007501b617080a2807712f402f8635007616dc6a9403b80be00541f484bd0222039418c863501b2044c01d85bf0b3216542b1840d018d00ee02f80c900760b140ff801507d212f408880e5063218d417e80d9022603cc2b985790d5e031c692829100622ddc27282291b6e14cc298806d096e2e1a036c4bd08fa01b202fc0c9002a0fa4178820d056e0ca4089811101be099402f8297019200ec00a83e90b6216dc19b85410a8e0a2412982d908ae311469083fd1c560d1c5b882050b862ca4607433788ae1df437a828909ba136427e84b70be2311460783fb17ed0a5e22b801507d204440728c7101be044c01d820b0ec60e841e183490b7e3114125827918a5017e315801507d2032408982651c42044407280cb0652083417883371c5e0a2440684610d8e017a144c289048e0b6a132c29708ae032415b801507d2044c13285b10222036406f820d0076031c0188b77078a355c28743c588ae1bd470d88e6852f00541f481110226032c054820d0c560a5a19bc78f1c021eb214bc05f1c421b1c717866b0fda03fc3c7426581920adc00a83e90222039463880d901be032c0898329041a18ac178803b04ca16fc1e18cd716921e7432a4265999e2d243ce826508ae157c3b140c9802a122405d848909d2032442241f981c60442064c489002a03242d885950b32167401d83e902261a0405980b9041a343417c81f904120a5c3938763188a34c419b8d3509c90a5e68681f90412388408880cb04c9032600a84890176122427484bd0c6a0054244829701ca037c20d80c90a8607f462040c9802a122417c841b0b6e1c3414b80df00760f1419682d501920fa43be854105f2311469a82348efb115c2a986f50a4a148c25b88e7188a048422540c98912106c2db8015052e3884065820d1c5e1e3c25384c10d8e0324406441b802a0a5c07280cb041a122417c803b07d216fc6868e21078a093c196829d18e20b54104829b08360994393c45707461d8a386c4fd19c51b9e2538b3709811aee21e85e28cab099422b83a10ec5122600a83e90226044406c848914fa354c30e8da1018d122624488448c17247c1b5893e8a1f116c232877c8913005414b80d905e20f1419682d5091112b61768618891329f44144265894e1f841888c9481ff0bac0d7403b897a00ec2d78265057203fa132c26515c50f16614801484cb00ec2d88297078a0aec132822a878b00ec25e83c505722ef2206c2fd006200bc2ec850f1b610f1614b803b078a0efc2d784bd091203fc17c8afd05aa051c206448980760a5c00a80d90b5e0fa425e80ff05e22bf408982d517e620a218ec2eb0e190a5e62b80148477002c00280c681470c740d7403b897a00ec31a80a3002a0fa4089826f022202740a385e109d23364211413382662f7a0fac6ff1ae9028e00a83e90222039407180cb0226027405484bd007618d41378457028e354c2f0847909d2127c2b385b70ae62e8c0638425005e12242468d55078e1a9c5a487db092a1e6a01dc2b900762b8a02fc4a71c42130201dca7d002a0fa408882f105720cb43158e2108ae032c182820d195e201a00aca7d007616d42c5801508ae017c05184bd12c22ef43158655094e130436286ff168907860668e008203186c37d86991a0103ee18484ac819319ac66380a905f2095c16c8c208077028c25e81f5014600ec17885bb0146005422b80c9097a04041f08a7d00be0f4c23f86e70d8a1bfc23e84b701f61aec1d58cdb069a08ec144829703c2182c11a46bb856e2c6c20c8a7d096e0fcc1788d7f0fc62a1c5a48b770fc2357c5c340c9814612f406481f58c6a1b9401d40c9820203ec05182f1065a03241e58e39041208ac0fa40c985e20cb416a8015014612f41f085bb08fa29f425b86e717ae) (ReplayFast.packedGroup 6 0x37562358cac98bf0bfc25081b5139e18dc31a84150afa218a508ca1110c504c616b8d810c9902f66328bb1062602f41188c7b162237b40988191033a317c05a80111ba30d3c2284dc382c600426c2cb6502d2239a376c6ed05fe03ac68146ed82961bb209acc9d05aa059c09a8d8486770f8419d4b3598220f6c59a8562985f20bc6174c1f8ac62cd460846658c3a108a0afc15f00071994001466d861612543364611850a184259cc2e7035d2b9602781789427127425983e5183d1be618586f8817b0bfc05e46f985c60c8c35086ff1672284a34fcaef0df21a7a134c2310b6a16ec134825309b207a2066c30f092603345728cca9b7b0f5c64b4ae5982a19cc6578ad915c9192e254864b199536de23086a299db13444ee4c958a9a16fa59cc4a719da1222053c3a9014d15a62538b3e879f0bb436286c70dfe2b641e78c6c89e30bb4188849309862ce436286c70dfe2b641e7ccd5095a186c2e0851709e215a41e740f781ee32526d8cb1f03692fde5978bf6967f119464c4ac98ba20cd2511c30b1592311a108c2b3042112ee18a84bb1a0a072240cc307167d0c8635086c50de20c8451186091c19198e0f18c01103118ee6dc8cc30ba2010c24b8af71a8a1bec08a812d0c92057c663863b0cc5122e22b848a95cb17ec57244f787e613da6d6c5fb0c31360e18a84b91b062c1a6d4c3a9080d369e2b984c28917122c67f4da189fa13ec4314d9d869e081256acad5064933b62fd8624995b189431385e70b1632b2376c4b907e612840e28ced0dda328a6caca5719120ea458f4d93897235920dcc1b90946367c431414d829a339c0dc4d8f89722c1c18a8b1118f6360e67981c69acb128c07181c519da32940588ca281ab036c06a80109ab30c546ac46c389261b0c1744c2985ea0c546144b6d89622db26b1c33d190518f664f816707e618f26b0c3a914ad34de0b38d3688df11bc1dcc49b0c650cee1a3820511ce359c1fc83fb0b620ee4688833b16bd32b61a38b991a5d313656886770d421c1c65686031899357e25c8c2a842311941084691861608bc16f86909aab128458f842491a7381c4694d5183aa35b26a6c0590d7d275e24d86228687012c1ab89d70685352e29185c29a8f16e45864b0386160b8c24484930642180c3048b030ae934161818d0496b300440a880b516b12c9e1ed8c968ab7156c6de4107820e00940268a35164e3342338c1050ce135062328b3c855b0ab415a403b87b600ea686c5ed138d334e0a98d9c88f711ec2744b6d87e611a422741d983b230da40ccbd319a51e4e3c98d13103111be2378b6c8c7f010c04d863e93af275c35b4bff832a343230bc2af0ba22ffc30b48638606218a33fc009000a05d22b8c4f5003e19fc2b84d3f85c22cf25f9c2a916fd07be25e81ee92af2fcc4ab4a7b88da29ea673c49f19cd313e2538c4e933b0dac4ce47e3804e1f8a671c46919c5320e24c8c829a7b13f42f24b198a022c6269bc4b71bb9308e25b8c22846b344411a461785ca185a69ac3f308d60932692cc171a031b1437f840c96ff2dfc2604ad5859e33aa07bc2e1061212a4340832301ee2b525a7c301169d1abe17086ae93ef005445849af868e3402130c9af04c227da66dc19705892b7e1588ade96bb11dc5ae4ae989260b8c1548ae905d11b0e361833698072d7424c8c0292a72ae44a9823f12913216170806c821b330c6d68c6c80db12a424a832100da1a8435480a915a21a640df84c301960f4c0864be189521194511c4930981284e2498d928373128c0dc43eb87d616224a5c38d072a108a216c42d1295080e5098a230406245a516ccdb14591a463488c84945328a41644ab9938208fe11f899a950b02040eb822494f717845f045fd8bfa29ec2fd8a848bfb17f43018ab88efb1df43974d21801600140604ad395a606f268ec58b1671345e071834083870c5c07081c297ef1b145fb4c29839236046814ac786160acc61d8ac71851343653c800917d1332e254813a849b0d1c10241ef863618da01fcad1098d006600c8203007e332c0f742498492093416d4077810601dc0084d018dae2dc2679c09d005a2b72676c1c9059e06da673c5e11b3e354a672c55b0a561392671c4b1175933862de8554963300a458c4cdb99b623bc1ab88ec99b70dc41b289d88203124c0804cd9913a21442b5889a99af085c1334345868a19ea668c1071331333e013804f031e024264ac30905c21254649caf5035d320e1f984690839260e1ed8b3e8cf3095c129809d0cf120be16c82d305351a2605b86888ec3260c475817d12e51d7e417876105521d7a417c2af056620ba0b8c00902e1106e16e841a98af116c7184c5385822732620c465187f0acc04cc4951a0202646144b2587aa2c946234a038972280a618c36d06aa23ba614c2e113253086065896a9823129c623470d861e1c32587c313161d27ae1798afe929b25344d0823f13d50d261878348981b03941354bf788ca13025f9c23f14b12fc62538c9892370d7c1bc891a97d7066c0da4955839a2552501c0e114052f8e1848b5697bf127c31c4bc1882a31ea5dec0cb19852ede04481108deb0bd41964681892a0b8437a45738ae61a025d7c36712392dfe04c8320969f15f461b4ae995d232b22e9c30b0ba506e618181b89697178424f84248ba70b742e98dd4968b)) (q (ReplayFast.packedGroup 6 0xf4c23f86c90cce1b2c32b86c715b211ac00082b7057a0a9c0818061042e087412a80a919a203f41a78d21184235fc5dd8843024a06343b882e90ed5040e0008b0708d60af40ff823d01ea040c6bf814b042a103c6488b530d5a001426e833d00d60cca21bc31d10fd0cce4db83331335103e35c8bfd1775052e0ff8229166201ac0a5410381ea02a41e9845703fe10ec21b89c7081e102c4b88103136e270c4df851709d91bb63da86b7998e223a271c08508d61bb2227c5e7019626ec1eb8c15102d091e042846b120d04c65d484248183193433c40b5896e0f241d48dd8810b000419480b50d6e02142dd85bd07c20fcc15e82f3018204c41da813d040904c625c8d81038e05ac33c813103ae0ed412a844b19a2138a060c3f305e60af458380c1043a1c6412a40c1896e03d469086b911fa08142278229069a17c41238b78810b0fcc00080b506520af4376808513aa258403c80c104991bb650689ba8d6f02d400084bd0d6e0fbc1f984b7049a2dc437683af091e127c31846ed856e0af41798b0716ee2d9c35c80f5043a252c4668a868d732ddc69089ce8d6f0fcc0008329057a241c04289d5068e2dc45c283ca8abf12dc0e3816b16bd021617984b9160e071c0b58085036b2c1c275809d0abe00c46ab4085810a08740988ca3013a09420a5c96b13561ae44dc40b580020bcc05a8329056e0af41f984a102962aec37681b5036e2d6455f85bd096e367435b8b8f1a3e35ec16d824704512afe1f98001057a367402a8d7b12c128361eb88a8816b000419482b705e6241c41184a318f62c4405a83f3163e01e41268b71171e347c6f68247049608a46a5862293ab04f4126402f962600bc12949cf9bc605ba4bfca0d000e30d2483c4bd07de15cc4dd48dd80ae0134115418983ae089a0c3c97f120e06240c388dc939713645e549ad8462362c04980291ae5266605083c892e72fec12a48fd8ade2d4c228488792c234a46908998910b124c3c345618ac2168a43dcb5500aa3742407c4b7101e0b6a2e4c5c905b5210e2498884901f1724225844f069e2caa3e8c3db10851de62a48dea8e9711cc126473986f60dbc48e4721893e29ea1ccc39900560e8238cc025150d1c2e1a3801507c22e9c19d46b787e6112c02e841681832ddc0b7800f018234a2000c00111fa1b4a302c78f19961eb220dcabf0e1238d2197c3db0fa90b2623187d081e3124c24a87ca804314042a740018da600041f0846b07e6093420d84bd004218d42be849f0602188c2ee85d701e10086000846b07e612dc1a3844b049a1b4c1a98d69168a2e3c1608773135a0cec4e5860500260ce435b832f1391000620d800100420b2407787210e721c643a584a9194e130438587238d8a108623684f685930b244de846d0b890b26010800107e61b4c22b880f059215f424f83010c4617742eb8235069a2dca164c0210836000440784a908ae38842e58dd68043106c16480ef0042000425384c10da21aac64542c988360084443847f0da21aac4de846d0ee60b22010c3f300421b4c2be8301093e188c2ee85d7046a0d3422b84b708961ab42f38c2b1a22000420d80f107a6095c2108b4f15f600bc1354257892a1ac2078c235069a344425b8c23199201545b240218002008439d84630ea22ba43914021883600041f984b70042388422b805f88c621ea010c4bd07ae234c44b8ae9102d0006369800101e221142be849f0602008431185dd0bae08d4688834d00be172c3a640f18da6115c422857d093e0c0431185dd0bae08d41a68d851abd017e1e58d370ef1000636980f100022114010c3f3096e15f424f848f075e008423681671c15008625b89cf04ae0712000c0f10da6169420d88450c2615f424f83010c4617742eb82351a220d341e58d370ef2273c1608773110e105420889cb13a627544b989c90ab20d54010800100bd03c625b845701e2211424f8e0b1b0b059c2e2c2c10ee626d2210c4630b8903c622b83f3096e3614078816718560d341a784211089361622b86d3108a15f424f83010c4617742eb8235069a357c0b382c11b091d2e231874a9b0b38f43b989cc99930c042be859d169e2bec1e5802f805e28d2443c3d70f9a225c15480988a6b11cc4434257896e10e41d483af1946072416782d71992095a19dc3e1068e12dc19d8ca301ce14d2210c49f0842123a66ec02b0dc1108624f83a707522d0458e842087770eec219487b894e130c3628d09102d1716253887b0b892066170881899171cf439b871f06120f12629cb410371273e1608773139d00ce12b8255006619324f8c4bd07de15cc4f842ff85fe06d25e0c4a919b91de662987738ee61de2443c3e1068e36123b9c2b305521dca3bcc779055e221a508c3db1189106e42283f30946106c25e8a110dda295c1d38b41069a1c945e08b7284f709ec27081fa975f0fcc1024659991626745d78a88820711fc32c81028b970f5c45f43f987f2172a62fc3c108a92c8e36886ab07892b160b48dc28837317c59188a314fa0bfc25e8ddd0922124c56281b5016a0fcc6478b1f069e2dcc22b84151422234c20d889c9bbb0c4417f83f309422aec0a581b516b212dc1a78b7308ae38c459085e702a62e1a5b9c4b7040a2dcc2254dd7898613dc362438380a60e0a62fc6ed164629f440184bd0eba0acc23282c118bd) (q (ReplayFast.packedGroup 6 0x1152030c27900432cac3568454801b12dc40785c90b8e347c2f8834d0899001e00080a51a16001c010800d05e612f41f080610c6231cc69a849f14f6029a030c021000e0f840528473001a12f420c824700c205a40b18631106a03d4060808e81eb064c0c8820b071631f2060c3a900ee02d658e81aa814b001c01083e10149029e6b8897e814b001c25e8631014a0ebc04740a5801a106401080070002003441a80a7097a18c458382f3048e02945bb8207065a082407a820105aa373c33a86b8814b029c0528246814f0e541c9820a814b0b0c10380f514fa1ae2051c13d1a69023e24f8a5680c30d1c2428d7f170a2dc202fc3f3083d015616c81230c9900ce1d0839b09fe1bca003c021001a0004179805500c2017c02680330ce2023c4b1800704aa02942db807988d61c2a02fc00100c2003402a802105e612f44fb84eb014a017a030c00d00aa008400084bd00c2028c0268347096e0bcc685808308e61ad45aa8d7716ca09446198c0905722bf422882d50fc601e414f40a380aa0184026800d00020bcc25e8671011e258c003802704aa094405282d9054601e630e863080c3003402a8c7100020084030820b08d613ac6ab81b510f613fc2a840618fa226ea02ac021068e003400081031a52258405a8bbb0fc634d2019c4b705e6342c29a85af1aed008600084bd004200cc31583ee806700841e98001001a01e401982f3097a18c44fb85bb0b7a02946bb806100ae082a010c00100aa18ac2b9800d000201543158555096e01e401980a70146082c27588f113e600845aa836700b22792053c00100aa003403c803305e613ac0528d8319cd0156000800d00f200cc17984bd0c6227dc4dd84eb014a2d54003805700b20154060872b041616c46e780a711ce1c24100819d1775030603c800105e6003425e80330c6227dc05284eb16aa015402c8057000e26ec1eb84b7170e179c060820b1b9e34f410188d30ba2225a060c71d0ec60c7441540a78b6e373c54340a5862a342c161832c81471a9c367805716c9021626e8b0880f3003400082f3096e021404b8d0b083202941e980790c5616ec2de85b501460f446bf87110752029c0308b49005207a456284dd09b2391a053c2b915ce37645eb407980020bcc006808500f2029604b8d29004a024c005804f00a62e946b38beb1bb1028e6308dc104a902160068001097a2c1c4b083d300f218ac4fb85bd00c210641054061894e1c740304079897a0fba030c4c30d8e2b640308c77105a192c3f54061904e192c3ef40338426342c04b40219056210456787e4801b008400082f300c20cb418a82d7096e0d1c01983e10a9a01e400688dd0cf216bc5b2407987c200041a384b705e634a44b08103079202d403c83a91b6100ce010800105e601841968315097a18c4019805f17ae187c5f3800d09d60134046816f1a69017e5aa80551a6900ce25e86310042017c019846b048d00ce010800100c20bcc1968315010a013c046838d072a2ca463d86b90065021607a808508e613140168ac5093e3582042c347096e1ae463d8b2900b60fcc2358df30456112c2a2838b0b86121a02fc34708d60212010c00105e601841968315096e017c05280210c56028c02681eb1aee15ec2db8b8308da102c2ab40a380020bcc030832d062a029402f8021014616ec2de88dd1aed028e030805f014a0004179832d062a12dc2758b5500b2113c5c3402180020bcc196831505ae0b5425e8631014600840268d7716aa1874128857307de2c643034021896e0082052c0a508da029c052807500020184483862b00be12dc47e81a50ef2105c58e840b075225f41e685b10aad029600082f300c20cb405389070c56017c25b83150312014c5c385e7014a12dc19940a780020184483862b00be12dc179832d062a258421b85b5091a0eac64882050bce029622b824c80bf12dc00082f300c20cb418a80a500be001c0068055018216bc2dd85b716ca10f42248a2e80bf029425b800105e6018419682d504ae052c56283a9086e063c624800100c20294179832d04ae052c25b8ac5075210dc5f482d718d602a4053862b062a0fcc5068e2100be085a21bc9610b7a16d41158e3907a1095e1968315168e258407a85bd0b6a08ac35c8e3900b635fc6d940a580020bcc030832d062a12f43188257000e003402a80c10022187c0528a5684af000403082f3065a12f43188315060a10dc6678b4718f602045628195075227c46df857304ae347221bc3ef12c1062604881d7004a09542db81891ada15bc5c3402181fa2e1c66f822b0a460082207c3f319620ccc048424d894e093466a8e370c49093638386770d3209346fe847e8817170c2f285431aa100ce24f83f318fa107408c861d00650cce0278053185509366658e0f0639091e1a38451049a2e14388421788fe1b143638ad10cd6085a10ec1d5185d03f62b780fc842f1bb459c86048297376c542856f0e7d040e1a38ba481fb0084292822a810b12dc1e583c917320e9c62d402184560084112406180020ca404282470c56138c2dd85bd0b6a115c1e9847f0d8e00042d2846b056e0af403083b5075e03f4026821d19a2095207ecad908d6115c07e8a57092212842058a3500d6075c4678461184903f625b83f304aa295c0eb8b310922157c035813d08aa179c21b406188ae) (ReplayFast.packedGroup 6 0x1c0e4870f00020c3c3b484b702de1d6410b84630f02323c614875c842f1da4187816f042e1d620b7c4a7191a326464b866908ae0f4c0b741c9800202440e4874108ca085e25384b709821b14568813b1852201a0e4c091000e1d0442b85690f85024643a8001041a024425381c90922125410b881d1c1e1d743ca84651822053417b8bf9036e1c0c38287070ffa1fc4054868d0c8e1a64157822f05ca0d241228563048216b413f42178122085c3c28c11191e1c1c3c081eb08f9085e04888b318221c1c34c856304230f5464788a883930c3c000820d0122084440e81c90eb9084604882170f0a3044386870707a607ac33b86990421085e048830f039222ca048c09110e905ae64788ce812302440b58000842b118c3c0416b8c5622d2048c3e900021dec106880709260c3c0b584a108ca2eec04886e682d7124c0c48ad9061e129c214846502d62f8463b8e011c622c842c5825f0d32032c2f4815519fe0e9424083f104e60b3417787c2842312a418681bf037a130406581530421084e1a380c88423115c6d7420b875a37ca102c9cd0c0227ca100c0c9029737cc1d4849f0a160d341a78b41029507a65ad865283730f846ea40c98dfe2b4425b80c91b7233542468cd2831b17646994001800221120b7c1b91c7905b640e83d5102d041e0838b7a827b114c09e415785f2312a095c20d097503ae27d8d4680f3001c4574063896e382a02fc30915a5000636980eb00be228c00083d3040a018c251830302de37cc0038d7c80c70acc232807903d208042548c3f0f5e018c0658a2880c7119461f849f07e612a415984b702da081c3d382df1b321a445698dab095e1a843528271022e055c2c585910b1e033c37f8d090cce0f2c1e6857508760d341d385e907f213942ef84e71aa6135c3dc86430256018c0c64207860215f4311416d8bae17740b642058da603ac451805f00020f4c3c0875d07ae118c3878cc102de1d62075c8a3040a128c18180eb1b2637ea102c77b040731043e1420198821f320f5c78107aa1e1202fc8a300be1dec1a384b700020f4c0f584a3060608040038d0516222664696420180020f4c451877b00be1b4c0b781eb991e07a66208794839316340b54079860e0c243fb405f8da601e402f402f9a9e00bc29489ae80f311ac03c41b98dfe32b20cec493033906d6003872e833b0b8c6a04197892a0b845bf418989521c0c33986c719aa31b46dc8cc30982179c2c581530196122a0b7c4a30a1606241818c891a0605ba0b5c4650dcd0006000821102d50006000876e832712543d7416b800221f20a5cb1f037100060a582110001052e000814b094e05ac24a88c710221f24186846508fe1b1456886ff1a46330c62386270e9a032c462858b07d205ba0b5c16b0c961b4c3a683e9137506262cc8b410b5e218a0b7c4a30a160f2c6ca834d18a505b66888c2282d7052c40140018efe0c1c0a5875b000212544428759029a1ddc0b583c480031dfc0a5875b0952130c36886ab1b32380c3698767076e162c00083e901960f2c2b7826082d712a435086a915a21a640de847f02a6118c69a878082c7045431f414b908a052c451805f097235943b68465187e1eb20a5c05f0972359445182110eae125425388190ead03ae61380008147043c08980df012902462c58d9480f30d1c1f480e306761cfc1cc405f80be01e405185c500be0d1c25e80910da501e62e2805f068e12dc25e86d307c218d403c85b10b6e150420d409187c20f2c5d286350b3216bc2ca8e3480bf001c25e86d300be171400a863503d60bf404886e5110e1d02048c4a3194a06dc6dd8090811f0c0c2518ca5036e2cec047405f8da612dc25e805f0b8a005431a82fd02c603ac0488029004e052c0e34163896e071202fc6d3097a05ac0b18b5f0b8a005431a8ccf0056017c21a8b4a82c705b436984b7097a171400a86350122333c01482fd0392052e16a8ccc827b2d6c6724103844e08ac014809081eb03d4046854d0ade161a07ac08d0a9a0032003c0070e8103b6292844a817b00a405e40c18baa2ad205ec027105e361a053c0cb02a637fa052c58d166501865988d0704a500be1a384b71a9e040c36b856080432b143a5400d857a08aa003c001000e003425e802f05e62bfc5d88c6504620c4c2e484b7004216745878b17165a11540cb844a804303b41798aff096e319411883130b9218c46f680bd0042187c24783bf161e2cb413d816318bd00be1798aff18ca08c418985c916362b6c6c4852d0c9e35bc002896104d21d2c1f7402184620bcc017400d800e197c000800d014e12f40008007001a0d1c32f8313046218c46f683f3096e02940768b2b08aa171c5828021161d0036003800117620c4c17984bd001a16745878a0d00c226b44fb82c280c3085461b85bb137500360008007001a197c5d8831304620bcc25e863107de221c16d80611a360a44149828d0c3e367c128406185e60c4c11882db01da2cac25b85c9093e0f0462f8dc700c1003625e800d0c62167458d80ed12010036179831304620b6c32f8bb1194a128c5888c7b05161acc006806107763062053c347096e0c4c11882f307c216743848d2f16362c3c24680ed05b62cac01085c718bd018625b831304620bcc2e4848f014a03b41df86ef00c22c3a052c4b716362b6c2d08df71726))))) (q (q (q (ReplayFast.packedGroup 6 0x8720b2c1dd1c45058604c81b502c208346cb85f3138e17b44524161836a02640b081651a16024445741658e7a05841878165059a01e20b2c30f02c2059445782cd892a064e2f68c5682cb05840b381651a6a172a0b2c4a7192e214a0b0ca2119ea1efa048c45b092a024204cc09910e202640c981b5059a058404c816485af118c0cb41618132064c0da8161092a0b5a183c45b01210b3656a87b882cb0b842538a231119058668b83e902c2059416686890f690b5e170830707d20b340548c92859b33ac16b8d1719de310c16641ef8be61e744e340998132064a06dc07d022502660f781b50132036c6cb8323033a1e8a191c2df0f8a2b7c3cc80870029026604c81438be603564e385ed115d02661a680d5193a059c191814305aa0b3c1558457054e02621c6c5ed11710d3617c80d5193a02e40ef82d704a1036e5738c69016e02c406d432381aa050c06a816700f6068a0c9c34d10de064c19181b504de03bc3908399115d0c8e0c9834d0df21cd20c9c34d071a0c8c03c81b504de064c1cc4323864609bc0da4323836a0e4c3cf82df06160c8c35086ff18760e521c9c66d10950e361a6838d00f2116c18585ed108638c21c6c3a5074e33d41c6884d09260e4a1c6c30b05be0e340008493115e12ac3b843a78df21eca1d2c4950cda0e4e047884c869b0d341c98736869b0e941c9834d06060c940da434d860e0d3403c84a508b60d243dc439987320cda1a6c34d0f710e961c986f911390e6636286ff189d0e5639088ae87270d3c0da826f060e1c8445784a508b60d243e140bf804a02fa1c6c32300021aa44578699066d0e2e19b88ae869f0c6c422434d892a2b0c4284349892a34fa05ac46d01690c5e1978316867700240028178865f0cbc39c824c865f0da41ba8377124106064bb896f0302236a18ec9371c320d8c49443178c1624d218ac9f5140a0dac4f042fb8bf2271a172c52507950b6e24f85d7040d09fe15c827e838f022465c40d5993e04cc06a40db9756121424181c7038a0b5406d80d51156048a166c07b17550ad65de810e855b0fb408842ab83420a4e0438db485231674606428d811201ec370428b81ae328213fc2f71ab60cb213dcc650c6d090e1178d990d1e090a13cc5f3116e271a0cec19d01c602e403d810881c308c4070427381be0042037c0b3188a2b1403781a884e303940e1c3e3176d06766758d1705ae05840b28bab188a310a070c1c3062e03840b08165033a3114138407387c601ca138c087021108ce1198c4284d311b45d642598542187412c4265988a1a0c089426381be321a130c30b15e9097e6ba825e836f0b5c030413785f6343c09b8689036d097e6dc8cc3022a03440af4257860215fc27e8622849b2a545588371126d0856156875e84270454575421182b2201a101c741015a215a100c86b191a1d520dac1b5000222ba0f5c2d905a60a7a0dac00102c506760708da30385058e2f98d0c80e7037c03940c99aea1fca048c5ed06390006000877a811f0b8c18584a709122c0c19086a30dfe2b646d685748003024400080070192023c42240018002280c064819d184e201c0b182b30192215c16f899304021a820cec163094e0c2c0ce88b482c70244451415587aa22fa0a6c2df0a29032604882031145024606480910f0a129c0a680070e1e1da41ed803b192e1e1c3ac8d8f0eba08043628c8f042a11fa0a6c0c90122000425e8155029a1d620aac0c90002280c3ae831101e6129c048825d092a055413284c317821da436286c705d62b4433581ad035e36e400e816282ab1d7464781ea8193000432f88070122032412b846502aa024425e847f0d8a080431840c9894e095c00380c90f2a1fc459f872482ab323c2b940c98122095c23284bd000e0314000831304ba084423f86c515a21bfc59780c9042636e4661810d04c60d1c4a78155110e06d4126871a84af12f4048800104ae05360a6863084af000412b88070423024410888b284af201c079825d0622119423f87c30d8e12543358265164232bc42b80ff02aa0936057863e812302443bd416f95ee1bc4568863a8123000432f816f01221d044038c8f141905be126816f000109360488001049a280c3a08bbf1419093631580010b4a3884403824d10ae22d412e83cf17c109361188e21094e0c4c5fb4091849a12e461484a70122001c3a08857192e1f0a126c62b094e024400380010b4a097440388b509e2215a048c00107d2167464481c90121076e0ed822c80e701cc08842478b363692122c61d13f1084e10983ee8483035c06e8010844f2f8c3d0421785be1e2a105c75f05560ad20a6c3130dea053416183130dea072463180dd19f2082c13541c985ea1a7455d868882df0c4c37a82f514fa1a7455d82c30d12318c06e8cf90b6a09aa0b5c4c307a603942ce8c6e8123024418980e50b3a0fa4650814b821e044401280c681230c4c1188c7e800321d4048800102de12540e488850e1e1d646c783f30eba2b3c3c2814b02d6115c5b941c982de024400081c9042e090425b8c29044e2cd440e42279a462b4436282268483085c70e87531b1e304439287070d32089e64785730ac5085e24a80ef065e307c3ea41c9800205bc25b81c9185211940488741100e05ae000816f0926348c56886c508fe0f5c315816a839318ac710416f8122) (ReplayFast.packedGroup 6 0x574457810d066d05760cb8845032e388417881b508da04340ae8017019a0aec2548147098613041e9816505da057c37884ad0c3617342b38d39053e108c0ee82771662165c64a4165836a033400b846d0576065c254814702be19a418881650cee1c1c23181b9115905966dc8153034e023410082c882bf10840da410d89521b140af88af021a116c507410d802e06d415d81470219057e3628ad1002e06d423682bb028e06940a98db8821b0c4c17886ff15a22cbc08681f302c905760cb813f01f20e2c0cb813f095203e42608463191e215207cc6c50dfe03e420688ae81f31c8c0da40cd802e065c0e0815f02ba03e40f388af066e124c0668c1683cf06d40f38153098e2b443508be282bb06d4639815d115e231c19b415f8da21aac07c8be301f206d40e08c73032e057a0aec1b518e611b4463815c81f3065c25480f9061222cc42d872d092607c20f3c38f09420aec0a3846d07e6069c0468564838306d400b8197095207046bc8e211b4d07060da80170576065c0a386c515a2070418d8309098e054c0d2846d115e0e6c0c941c181f21b1c0cb84a915b219ac0e0839919362bbc3a341c18f8e247c459416582ca176c0f540f981f2214a0cbc5e1036a051c00b82bb054a31e469c81eb05aa09dc13a81dd0b3e1bbc13641618356068422b8dee82bf12a4453873d007622ca0aec74d095212f450884c30d8a2b4437f83111b72189c32a8df9198504ce254849509821b1c33586c515a206d4315817b026605741848de9098e2b047228043022a007404d819302bd057607a8860826712a424a84c10d8e19ac3628ad1036a18ac0bd842910a637a42638ac11c8a010c08a801d0136057a077c65f100d034e07b8495061212a45ab86af0d421a8c568866b098e06fc07f8043022a02bc055812f01a6194432d40e98c12186203bc30905de12a42608de902c22c8202fc4a700bd005e0da801700ee0bf40a38d530bc22ecc1508d270546067c16a827508462e8401586ee818736e431f8cc280ef29f40ae80c3002e06d40cb88af026603a423180770ea103a60da8147069e030c0ae8197115e1d3415c84571a76173432f80e90e4a03bc25684f70de1065e22d80c282bb29f40da81470186115c00b84bd01d20574254884505e20ae40f38d3b0b9a065c03b82c911a6325a0cbc1b5092612b468986fb0d32130c1eb80770f99057607481b5028e030c22b834f002e197c40882f10572079c69d85cd08c601dc3c940e981860d3c00b80f901d104fe24984950f5503a60da845b08c622bc42e813300ef01dc06280e88187030c1a780f90e99030e53e834f0cbe030c07ccc650369030e06184a9120a217a061c7ef17e21e42037c5cd1a75017e185821680b734643f84017836a005c390806e807b385402f401780b622bc037845b036a09bc15c88af094a0a9c00b8a0f094a0c240cb8717145223a407c81c0802f051c15c817b04fa26f44b888e919b6005c4c08115007a04bc32d866102b901be0da805b0572211202dc1b515c6197c0da805b0e42051c6a985e103420a8419d8c6680b7005432f81b5097a016c09f8c691b76030c0d08179087e11cc4e3855500dd016e00a84570cbe06d40a3846d08f20684457855500b6129438e84c10d8e2b6441d883910422bbc3cc405b841e082402d817903f600245f2439b8d8a1bfc62780f087331d240668c9710b508e64e38987086227920f8c2e31305076e3df813b10a5063611581f103b608ac0088d311c0a07cc5c4823907fa06321cacba102210b666e486c684ff0d8455542138052385a0edc07d03b50816214816282cb0b640b2823882770bac24a81ac822f08c417c8cb6819b22f41ed874880030004457407b822e12f40da827f0c6101be2b983ef0409000608b8001057204cc17880cd15fa0b54236814704262b8c0d2807b00dd03361ca800102f603241cc830d022e001c3158c731c420e6c0668755068e118c647874e819b12a409d86730cd60334100439b8e36192c64786d8872b0e54000410185da04021ccc091100d084e236814704250e5625e87210c610e4e67981a8822f045c457434785de12a46578b210982058658a812a822f05844224101845e0c3425484c1164238c437381010d8a17ac2f4858f0ada1a5c34981170c810c8e24984950f2d085e59e8349042d0c1e254814d14450a4e1f984b7068e0f8c044839b067200841d480d9079105863908000819300dc437406f958a01bc1194037836a058415c82f10192124c04887f3095200dc0a3829315fa0b54182829b053e07bc0ef85cd026611b403781a517ae054c2b3861503790a4e15c814705e22bf40f782d508da084e1498ae2806f024406487f3092600dc03c80f59a020cda01bc091036a03240b0821310961fcc25483070646115c39981470572325c68983d30b9a34e4211850d006e2f4c07a833c864712a464c8730860f31cc3d74213812203243f984a9108e220c01d873282c30324249808f10e504ae0218213035903260da88790e4207ba04cc6c50dfe0322048c091013206d443e8d0b03dd0246048820d064502460488079000e058a048c32302c206d46858307025622bc04887b4825712f40958630860f0c8c3158393036a0c8c68588af1c420c1a1c9c32318e606d21a6c0ad10a10c8e0b08099112108760a382f90576)) (q (ReplayFast.packedGroup 6 0xc017803d018a005c40884a90e9a02b464b89450b962354448808d010620f40f18954815f064c3a1403d8f9200be036802f007a03dc33687f0807b000c01e84a9005e125400b873b019a130c1e98495015e080c72240af895219a43358ad10dfe1b1c0c484c70aea13042178742807b01b40018724805f000c036802f018a00f400b87a317c61a843dc8ad10dfe131c2ba81530bce174c6e588ae807b016c4a4402f8e2e000e00184a701a61f2424a800b8622064c460846d052613dc45f86c50079000e005802f01ce043423c829306a60c2c2d280f302f6005c0a680f1092a04ac3ba800308b6219a001c4951b321a0435786a10d460f74568866b0d7a131c7228443022a02bc001812e825703242e9888081e303c43dc410d88f20a4c03680170ffa174c40d40e7801600dc00b814d0f86125407387750202000c720410188c6225a073c4a906160324073887e81e3174c3e9403780da034440b87f1006e129c01e400b805e01ac1f482910b3a052c1e5800b075214cc0a440e785520b5a017c02f118a03c4073802f01e61f240868457092a21f4386815505260402086c495014a2124061c4a9092a130405280c281f32f3409e86d681e300bc46280f901e2039c017885f092a097425480f30186130c0aa8c8f0203116c46040c38d8a2b446dc86c70cd6125409d80ff015e030a07cc02f01ce03c424a84a909821b1c33586c504ba03cc00b810101f2213a080c6c70cd61b14568849504ba03cc09d80ff003a36e4061c115018503e659c8331025a049c061cad1018503c601787be81df05a46ce40e7805e034e0368810808702943fa402f805e21a402180e701a600bc07780171106000c44d40ef8f5236643508ad1098e1bfc22b84f70aea10bc3ec402f8086039c06980ef05c2115c34083d307aa116c25480f1005e288c44040f1860e21fa077c4a9002e03bc3d0879f05ba288a077cbe30d420b7c254845708b6288c27b87b081a7039c02180ef01a6115c22d846310ca0a4c43340d3892a097418484a901e605ec0698be30d5e1a84351812d024e2b4433584c7037e18fc72240ef88ae116c3e982930d61039e073804281d301b43f840e788ae01b422d80cf90360a4c231881680bf01b43f8806d0132033c6cc4043808612543e1404380be12a426086d10d561b1c3358309164237a40bd83c50085017e036805f01a312543ca405f80da017a067c6a90d3233ec23f881b02da02ae23682928087010c00b82271582391400e8115025e026c279400385c2125418484a91b32098435086af035e2b4437f812d024e02ac26381bf0c4a10bc06880030dbd03361848b22813301b43ca406b81120ab2023c039008e01aa03bc4bd11a61d52037c3390846300401c406d840a01b468588ae80db0814457846d07e6059c6ce8017193e039c58e81a3034a04d404082be807f365c457803f041a228a01fc65f0ba6024201bc6d10d5636644084017836a33d401f8495006e09f400b80910f2900fe13e80170002116c13e8017012200dc00084a50132130201bc27d002e000422d81b519ea01bc036803f04fa005c01b800101e204fc6cc81f50d4101be0da8cf504fa005c00084a509821b4435586c70cd600dc1868b2102b632bc06880cf00da00fc0da817b00de366403b81010f9501de5658cf101fd01be13e81b502f601bc3d584890f4901be14b81ad19e206ba036c27d002e000422d81b518e600fc710827d036a0ae41788017006e0c340a38b2102a601b415582d5065901b613e8017006e06d4639803f02f60c340f08749068e01b201fc27d002e0004037845b007d01be13e81b519ea01bc6a985670bc20bf400b8037061a051c24a87bf0f4608bc6cc82df04861a8434b81cb1ad500fe13e81b519ea01bc00b8037061a0004252817b195e130406786c50d8e1b44568866b0d5600fc6cc87bf03b603fc0578140807f06d467a803f0f4501be0da84bd0c560ae463c82d5106d01b60f08716807f09f400b8001006e0c341664017802e03ba01ec4630981005e00b81b519ea1f0a00bc01702be09f40ae81b4802f03340af82e1092a0c2413e81b519ea12a40bd80e9002e00fc42d82a700ee38b401e84570d4201bc086401782be0b84184801701f206d40a385e11aa604cc22b8d3b08460a9c146806c81d303340af82e1092a0c2400b80f9095209f40da817b010e0594036885b00ee04ac07440cd82be09f40da80cd02bb125418484a902f62d5c35086a315a219ac26381bf158239140218115015e02ac65f40cd81f2005c13e81b508da057c2548cf506121c8406684c702a6063424a817b02ba05aa0c6c087195503361708ad1019904ae37886fb15a219240954165810e0aec17e8d5318f216bc2db85790be60b54145818c82bf06d463288a2807f04fc70a8309095209f40da814702f6057426084571a7617340af861900de00fc378415f866e21b20aec13f1c2a1b1436386d115a219ac35584c702ba38b4158882482bb0c24254810d064105060df81bd0086045465f403f821a00fa037c1b5028e19ac33786a30dfa38b470682a700dd04ae0de810d95a204ac0df40f9836a12f413d40cd8642216a00bc197002e22bc07c8337092622d200bc10d071e06d40a380170942033423683f302822dac01885f70aca091c2e18b70821b065c1a781971c42) (q (ReplayFast.packedGroup 6 0x244369401d807a0244039817b01e6118c106803f094e12541888b21195e13040c986c50d8e0004335801d01920294446403f88c601cc24a810d101500f6253809100e612540bd80f308c600fc26086c50d8e1bfc335803d06222c84657840d0002007406480af014a225200ec6ff15a2125459c8331013600740938098807b129c26086d10d561b1437f80431bbe313c03d803c8087010c40a409191520244001819d014e18ac059807302f6118c0648495061e064c000888f068e1fe2059c07308c6125425384c10d8e2b6457b88b4815f1254170877508b2000408040a7814e118c0648003033a01cc24a84a7061e13040c986c500021fe41a484211125029e001819d00e603cc231849502f6129c26086c50d8e1b4456886ff0cd61aac59c83311bbe00740938811198636e404d809984be18fa039c00300e61f0c29f80ba81230fa42ce80e519d231ba03bc03704e501ce4118003184e1f0a010c3fb004101b60c9800080d7071c0398c44805f12e4017405f88ae0cba02bc3e703f1011e05c8116800309f40004037816608ca017c46d0c79005e07080908007005c0018c73005e01b401b87f10622011c02b872f07ae219202bcc8f0326219a023c017000631cc03687f1095200bc26186c50842349443340378006005c639802f006e011c23c829301ea219a023c01710ca00dc00b800318e600bc07a84a908c61304362842110b100de00b80e8805f12543d3401780ae12a401780a7002e326422d8036802f017c0238057005e005c01b873b0d861d5202fc0470006015c053802f0c5612a402f8b271932116c64788d080bf12541888c8f015d011e0178057014e125423c82930622064c4574037991e22ba017c0570952005c01b802f008e1d3c64d8c990cde1bf4035805f15ee0402035c037008e00bc02b84a900061d3c64b862b0ae5017e254875100ee325a023c057005e011c254849502f6017c24a846306220d1a02fc4630c8a2bda023c057095200bc6de80370eaa01ac02b8037005e12a46de8747005e015c25484631b7a030a017c00318e61f3402384930c2600dc02b84a9000631cc036801700be1b1c56c82e9005d017e26183d70e35011e04c80468093255c4d14047800631cc3e080571166118c1ea847f0d8a349421088ae806f015c2548003014e125401b82bd010e01241e98c8100be33a201bc057014e0bac24a84a9002e011c01b80cd01a2033c33986c70982130c22b83d315ee174437b86fb1a8a1a54324812501fe02a408780cb037606fc0a982cb034a0a9c14381cd10650346331846d0d86232a066c047002e225a01bc047006e000c31588ce808f029c01b8017008e0332067c2eb0cd62b6407f823f0c35033602b84950952118c26086c50d8e2b4433580ff01522ae42dd82b4814f000c63987c28133000c3158c730f8d017e05480cb01fe19a43358ad10d8e06ec26081531a85012624a84a909861b1c335813b01fe049405481a1014e0422023cb6900922d8c0f181e517a2198c023800509b232ea01bc037010e000c15e805718e612f441b83050f86125417580e702c2115c092805e806f208c0018057002e0bdc24f855518b2026417580371bea20fc24a84a908c6017c26086c90c8e033429c8838819b269c1408610806f02642aa80f3019a118c01b80c31061033644c8101018500de07984630a7a27ec23680368133155463980990f3631cc0e6853b0f9e14f4066846308da2852066c7d90bda17cc50b40998aaa1eec3db806f8a7226fa02bc05701a201bc0018c7300da0c8c04c80cd05d21bec3248c9b0e490336068806d103d02660018c73013101be03680ce80d718ac001405780ae000c03680cd011211e41f6806b022603c415e87e1002e033423c80890006015c03583ed022603c415e806f00da37d43fe40cd80da2014231800318e601b40688323002e129c26086c715b203343fe40d1800618ac02bc06d101601b40018c7300ae129c0964057800631cc00b84bd025e0af40688479098a0514318883705ee127c189811500ad0346097808700060af40ff8c7300da005c25e8631106e0bdc18980fd00ae2d8c0688817145a115c07b412f897a04bc318406f83c62da4024806e825f000c036801705ee127c62c87fd1bea1f9a096c71f164e1e3a095c5fd1415015e043822d044a149c0fe80570476042208ac2990362188a086c4a7164a1fca07bc81d0fce029457f87f6805f1ef438a87b70f1a0f5c01740f181120e4c59b40e7892a12a40b081a9024a054c287813a80bf12a416c84c080772cbc67e4037892a12a426086c50dfe1034061889e805f12a401d864b09e1002e252800a8007000c19388448017116c5f940038006032c0178037001601b4408849501a6017c42f40d39b9a19a202fcc8d0e99002e02f8037092a00bc254800a80bf00bc06940378f9200be00180cb005e0b8401b84a915ad00de03687ed00da00bc01b8495002e039c33586a300bd039e646872480bf377c3fe4037805e000c01b84a901960c240df84951bd20b842548c4c806f01b402f80cf06160f1435086ff006e129c2e981b91035033e00b87fc80bf01b43f8806d005e12546cc86a90d32017c22b8337019d0336174880c807b200460880c8805f000c065809909520c240df8ad10d42005c6cc83c50f41000e017885f00da) (ReplayFast.packedGroup 6 0x33606b87b8818301f40388010817700ac05d40bd8356061c3bd40b9823a0484045c1a3018101fe2eb8d1480af06843bd87730ec100ee01d83a3115100e602b80b9007203ec06d4077829e034201cc0fb00ae02e403b8039004231443bd862d0416077c045407780720a9c07d8057004202e4628877b0c5a02f4105403981f6015c05c8039004e044a01cc057017203ec01c802b022500e6010830100ae02e431480fb0c5a3144066825500f600e403f8077058e187410940cd817203f203bc8a90aaa01da045c08b006a0382045c14f007101de4e489cd06d6274202bc0fb00ae043c03b802101f6015c099862d0c5203fc5a18113027e187407c811b0336051406689bf026a22a404582c4819b0e5c0664145822626d45a1819b01be12cc0a285890e010516616877281f3008409f861d0afe03ec07f8133096618a407c413f8042015c07d811301fe2d0c3148255027e050609e82210aa904fe0898397027b22cc037c9c100de26fa02bc021096603ec2c480fb004203fc09e8b43020a0c0402b89d7026604bc20083c0825f22a407d812f137504f607d802100ae04cc2598629027e16244548555027904fe07d81110042015c0998629011622a409f813d827a26fa09fc02101f618a407f8257027504f629b831500de22ca09ac9b706d626ea037c5ad1375015e0108c390afe04d402b807901f600843148bc50276008407d8bc500de22a202bc021027a092c31680fb0602015a072c3c10221015e02b811101ca01dc18c86b2825f30c4097413d81fe008431480fb096604cc2bf861d01f104ee32982e50a9d03e6212813b091a01dc07c413b87ee109207ccd4901f104d60108629116504ce1808021017612cc1f540bb8dc202ec19e40f180a60eac0788350825f23b41b089d8825b17b43a1406980d222a2044c3a1011222a2059c39d016622a2094c4251aaa3312057c129015d049e12289f4824b0fcc298411788ee1dea08acb5d0ef5035e1a6873a80b7016c39240c181821dea069c789067903462f08d26819f0bbc6db831e808f0bdc6ae400f8626003c1188bb116ea11dc26880cf05862bb402382410729033e5ba84d1001e2ec41188313022d003e0678c1d07ce0c4c00782d3065a29f40e48cf90585033e1f3800f046e0452066c2230aa9022606680d1019e034c495400f87ce126460d80d7180a0224007811581ca052a044cb6f01ae0c4c316862f022a2f7408b84b502e61dec2c2812501121d841578cd8824b33e4045807d04820044133810f01421b045a840dd941629cc2d48a5e81af040424c8313005a03740e480c7001e035c6c48bdd1836054206ec31301ba08ec1338a7d05ea1bd41928c62822f039466b8b8c822b0c4c07283e70729043610888ae821329ac2d48a6c820303941f3810e81ff126c01040fd8052044a07dc3e7004103d607a8d6281ef14645c840f5990600d42a340f3856e0a6a078c49914ad00be01084b9005e2d72074c2c11b35039e3ca80fb0fa50386162825881a703441af893e81a30334067837506ba24b2067c37906ee09fa066c31d1c320dec1b28aa2819712145ed40c98936095a059c0b30cb2267448d40c388ea2cc2060c181018205f40c28988818323cc0bf88de806700cc38440bb8a12275a059c65901660db41aa892c816724841b08a8c815f0abc0c540ab8c2618ca054c1630e85029e0188782814b0ee42694099893211ea048c77d0c5a002a047c159101502264e988f7030625ea02ac05505a2094a03dc2d1136500f60428b0c803b007401e4079813a04146ec4073896e09a2000c00104f101b61de843280d7000460e88b080bf126461e40439466180c53a403f807e03042ea8a810c062af201fc5cd0d36175455b8609150500f65008a070bfe271a01dc31700be00ec126836d153900ee1bc89fc801700043a2400794fa31cc0038a130015001e00380011115001e63985d3000d008600088b080170c9c31940078002230a001cbf503ed000600581b50006001c2f98d0d0006000403c401d95f2271a00bc49f00c500562ce829101ca0d2a005c1b500030074138801d002a002c064830d00e612540018193000200dc03580090042222200ac01d001612a403984950622070c0e380cb015206fc5c58b3880170054001800b003a00dc106806b0012008440440158bda10a42f9845b003a11e4534400b8da600740448073092a0fb400584a9002a18ac08981110152032c00b80c9061a06fc657867308b619ac00086b6802f034c59c4015801601cc1888015002e0b340008890802f002c00b8015062201cc166800100e6007424a808f0156228200ac01700160c44039801d0112005424a8193191e05bc4644017803a0fb4001857d093e0b6c10385dd046a34446c6401585523212005c01d07da000c0448073007a002c08980a90076005c00a87f88077125459c866b0cde1b1c37e833715ee00ea01ec62b0017000c00e808900e612540058017007a0c2c00a819301561ffa01ec0c90ff60c3c036400b800600740398495033a002c3fa830f0156064c409400b8006067403982e7092a0c2c00580ab101100ee45d8d0b10190076454801d012200f4001823117620a9c4f58313094e0384039849508c600ec3f4880b07aa12fc36486470c1e179c2f6880901ca12dc6d18b828077129c24a803a807b)))) (q (q (ReplayFast.packedGroup 6 0x13f44eb86331816070a05fc6331346257c4ae8283017e05da023c4fd09f6011a021c4fb09fa065c0d681af07ce040407e8da10192031402180cd12b618244ac404389fa140400c808513360a0c0218a668203152431981ad035e0f9c0cb854b0032140427f84fb09fa136426e8c83084622bc2f781d102ee1b6c4e3842b085e05c41418101199e26320b8c17113420e2447241d18032140427e80be835f06b427f84fd180506b627d84fd0a92011e31880470c6d065e00c89b482ef18cc5798cd882e31b6c0c1899e82a30a0c4fc40238a02002c4d1801909fe13f40ff81510d0e19f40118a3882a3002c0ff81368037006c4814137943a146c5234115815628e2011c0231456074452e4109821223cc676815113cd04260bb818302ba2762080c9e311f2060c50040e7832a05c45f440cf89a20082057c0af152d006e5128151144d006600589bb0042152c27f85010446006c1da84d1003206b4524401b8a02266c10c822309fe13ec27e854b09ce07fc01084d10032299c50f8a63121e28ec00d8151149225b40cb83b314c902be5528151127102ae478815113c9002e2a4800b1165021e476815913b1012e2d481dc801702bc3098549015618e4055800b015e152c1e9850109fe13ec06780e710ae04043bd80870222076c6a68471009504061e9853702de185c08082b3147e28c40b58223122504064488263026e1f240808ab9035d04063e4887d131e0402073c0cf015e140427f84fb09fa08f44d48a0915922782067c0ab001602bc1e9850109fe13ec27e856b1336215c67b8c3919d6033c3e484b316ba1dec24b8335136d033e035877b05660b8c61c830b063e033c64186a115a2039a055c4ff09fa02ac06ecc83004102fe14e8acc815722bc010800b09f6152c26c84dd0bde0f4c2f680dd001e0422005c0af0a9605b41e984ff09fa1524055800b115e13ec2a484db09b213742f785ed1416024417981d90b460372005cc83001502be01080af0c5a22d204fc4b30a92136c26c807d043602fc063809f01420f342d18a7f04cd02be010854b02da02bc3a684ff09f613f43aa80fd0e76174c64188ae815f13ec27f83d3096613f408a88a701fa36844eb88910f920b3c675881106222d743bd80af1906230208ac3d309fe12cc2a58115056626d44db822302d623a20efc1db0b5229040b5891483bb29040a48a4e83b7076c0a481591245076e547816b125d07360d884d1030d072e0b388f4826f127409b409b81362a9c49d8151153107262f68c3b180e18320e3c61d1321070e45988b50ad6215a0e0c9a30512008c48e409b81362a440ac8924813705ac04d41bf82be23c20dec37f0826034c1a840eb81d623c20ddc8f302b623ba0dcc8f5033e23ca025c04b147629540b5890e836306c40dc89df029227a20dcc16702aa27620dac161023629820d8c9e513b6053c4f940d780b2035a0d7c22f0d3d06b648781511475069e1678b96834337c46e2419f82fe23b20bbc8ef029a23b2003c007115d059654d8aa902a224f2075c9f30302276a04dc931029224ea000c46d08ee0002025c04b02ca03e4484404b921a060c51c40199336026c0cf81ff044608640d380eb009605740c18a530342286c51b84fd0a3a2fbc2de8bed09be2d34526894d09ea0062025c1a711fe242c48c83430bf6242448b84ff17de16f45f688d709be012c5a689128097147c0258d91003d03ae0d38161133603ac0bb88ff1216244c025851f029a24245f788d7068a007a0bbc52302ba060c51b85bd02ed069e0d3890d02ba291a0d3c15302ca242a0cfc16f034e067c0b2815d19c2291a0cfc90b02a6067a0d0ca510bf6294a04dc16f01360e040d381a102ca060c6708a38834f02643bd41a1921203e40cfcce11219026e292899b03fe088c10c819f11fe026c48480f9004613e448683b511b216f42a784fb09fa244c48b8197076624520cbc519008a1564343868b0b9e2f2204dc4ff172a068448684d511ae026c1e189150ae216dc489409b91ae23644a3809b03da065c48a41a189aa2fbc1da85b30b72235c46c89151226007c5708044833f08640b28183033e286450e85bd09a9067e0c18165033e28e429285bd17da290c2fd8a4502de14942de854f09ba2fb4243877b057a17d42238c8317bd067e26a84ff032e16f42db8b951336296427a8a5b0a32012400c410b8a560f0c1a8823b021506761cf8186832f13fc329413380d61dea04cc0210132017e02f813300be15544df4133823604cc41c418d82361d1a0c3c18d030d064e01580d2831b06340ad817f13b106364f3814f13b9017e010819f00bd062e24c8876831329bc534815b14a5061e51e8a4b029a29820c1c371115106061b988a882ff0dbc454406780ce22a20b7c467115105b61ec88a882d70db4454416786d622a20b2c3771151058e22f88a882c31174454415f86ce22a20aec3651151056e1b188a882b30d84454415586be22a20a9c35d115105461ad88a8829f0d64454414d86ae22a20a4c355115105161bd88a8827f0de4454413586ea22a2099c53d1151046e29c88a8821316c40f440f385e203ca07bc17b041500561f4801480ff127c03f40bf820a02fa022c04501ed03f607f87dc81f30da4454406580ca22a2070cd2b0581036e2d381090b4e16ac2d68a7081af1494068c06d06a1) (ReplayFast.packedGroup 6 0x4c099801f1396000c06785250a5e159c00e4013800605c406780130031007609382fb13e5006600f80bf13e6046c45940138032004c088401981be0342009c0c516f9000e02f8003033e02144e580bf017a00640098003033e02144e580bf11c2161401783b507662c6c2b7801d00a608a4115808b051e0ca4124401d8026000c0cf8085139623842f8801903ce0d4200cc0130006067c04289cb012205dc00c40138006067c04289cb017e00fa001c05f01ba000c05f807b1396032c07f81c6800700fc001877b01ba01fc02f8091005e07fc1da83b3003a08f409a8077035a0fcc39388af02c607ac4d889ff13f6060402281b90d0e0e0c33e8013005213bc4d2403f80be061a001c0dd00be02f40bb8003007e1874083841c807f037402f80bd000600fc0bb816d075e041c247403f81ba017c0ce80bd02ee05b42ad85810a0632a4211819903f9000e06e86330006017c06e803f0179000e02f80dd017a0ecc1d583b5005e05dc0b680f1010201d41a884e113960a546d2848f0c3a1884211821d07ee063c32681c5000502f601d80f903ba014c1a889cb01fe076a03fc0fb0121017e5988505174602f406e805f010a0cac4b9858480bf03743198b3111c61b8466e80dd00be184c30e850501ea0424045807f0bc604de53081bd121d01fe59888e30dc2037402f86130c3a141407a807f052904964a08ab702be2ab2084ccbd00ff08f403f40dd8b76024202fc5050c66187407a805e817b238c66e80bc80ff004c2f989c7140226944bb85c1050a074a03dc0bf139618742928177019e01ec20e403f803a18740678177132201fc2bb857f09ca00fc03d819c807f1494067803f019e07ec0dc401d819e32f414a85850c3a01fc06e85ef0039041e067818700f70fdc01780cf008632f405f89cb0e22187431084230212013403d80270c9901ee110810704a101de0bb80cf02da32d4298405f82c222ba017c55500be033c0178061826e00fe51e8a6103062442017c02f02ea017c0678b3100c21614042803e80c3238c05e80610656188431940618dc22e8c47180bd0a0a01844b98077037500fe370800511c6022c05e80b9057e1c84092402f82ee05d432f805f007e033c471808b030a02f462e8ba30a0a2cc40b6802f0aaa06dc1d781f3080a0fd403d82950bea23ec3ed818880f701ec19582f9057d01ee03d8973054606ee04282be836f14142ad8dd30d9a06dc2c14185876a00646e986cd036e0a5201fc02f0aaa033c0ce83b50be60d045e386330c3a108c0c8803e82eb017c067877b030a05d40f880fb00ca06320bac18500be05dc06788e30dc20024002808b03760ec40ba41f18aaa06e20c2c77b00be155406788f513f606140f888e312f1017e07d8cdd02ee033c02f8ccf0402006433289ca840333742aa80cf030d017e04b805f19ba155406781a518ea014c0c341fd8e220fcc1fa8409173e00fa0fdc145030207aa0f8c9fb0306277a0ddc1bb028a06f60af89e682ff012437041538b6e04cc05f414f83b206b420740f981f2053a077c3891a9a0442048c1ad03b502360788091011a020407780d2829b0764562844504b504d64b2896702fe25a2078c1dd012204d404681c303b20fcc0f8818f082e14bc078413583860fcc0f8818f175d024609a81d9038606f40d681dd07e60ccc65881f10122024a09ac1d9038606f40ee833317a903e607c813503f503e60a6815301f22a320a6ca95029a2a8a0fdc14f02b605fc54441f984aa254c42b40ef87e6070c0ec80ef1b522c72092c1d9024903b60ec80bf007a03b20fbc3f303e104960d6812483eb079c06e852f0b8502e619d81790172062a0a7c14f15262a2c0aa8a9c829f07d4550814f156107d60a48167155506f607d8150804306f40104109821200820f9c9ef004107360e680208327064c010418b831600820f8cbc30041045e08b8020817702ec01040f181e20082069c0d3004103d607a8020801f003c01040c381860082065c0cb004107b61f58020814b029401041eb99da0082083c107004107a6237802083cf2db401041e599c600820f1c54700410786274802083bb2dbc01041db968600820ecc4b1004107462648020838711c401041af896600820d6c499004106863148020833f18bc010419787be00820bbc4cf004105c6266802082db132c010415196ba008209bc137147606044874137828a067a099c2950072272a095c12b026624f40b38942826706040b58ab282572a7c493813f1535040602480b281fb0adc31940c988ea0082062c4690041007e00f8740817f1554005854e809300ac02440af80fa012204fc145149502460c781a0810b18b401040498062044a023c3e50041010e36a800b0ca5008e0ed80ae803f05b445940198762178a005c1ad09f6002c00f89f509a213f427d801f00320214095401f8032002c28084fb09fa152402180cf1346011c00f86331b42032401180fd018a01240a889cc809322444e682b30265008e0248856803f040427d854b0a9213f402180cf0016011c2668501134600640ff862d05e6027c05f801f0cf61a14011809109d634a410d80d7026d008e04f85490086152c02380cf099a044c087821b01ae008a04fc5490086152c005804709fe033c08082f305ea1334062809f0222035c08a410189f6140400c8549008e)) (q (ReplayFast.packedGroup 6 0x96c05a4009835a00040f080310006354c3198001028e0ae457181a5009e00240c58d590a250026000807f0012020400e8a2115c9017e0d681e080b31d5443580ad0fad015e062814e80ab06bc052405381920782025c1af03d900c60238030806f17cc2f68037024900c60008090805f011c0ee400f805e003c0ac813f13d100be4f281bf13e500a604788b8804b26144c58155130d00761f980c5035a07646588333012500160028001018a032400e8025138e04b403280670bda1d92012c0c50be5007600080c9000a025c00e88ed004a033c0cf88f10aaa072a012c0c90002001404b801d11da00a453e80250aaa23d40b380cf01d500a6163821511d5009600080c9000a025c00e88ed004a23d40b3804701d5009600080c9000a025c012804711e1009600e80010192001404b80c5005e1afc29285b71a42154c28081f8803b00a40cf80c9018a001445781d108260ffc000877b006200940348065003900960028741000a0ffc20981d1019200c400080cf012e012c012815511ea029c2754031835a06cc17f848f00622cea012c3ff035a23bc1e0894700620092025c0010192001404b80cf11e100a606480cf0002001404b877b003e23c42aa8065031a27ca012c3ff035a2ee4247400f91ea05544774005800a03ec4dd4005819203ec00181d1000203140d68029000a10441ff8413166201243c1848f01420094028804b001e04141df80110015012e0cf804a80a329f460780c680971dec16380f70095003e07d8001019200140888049012a014419e802509b60f2c26c800f0c66168c0d380ba801f136c26c800f0b4500961ff80fb019206b401080e4800b00a40648001000a0094082809500a6015439f855480ab025402980fb0361009606480fb00060314088802501de0f0c008804c804b032401740058052032407d80c5016e009400280ef005f021c0a4816b11dd001607d80c90006001401780c502020044085804d8b7e002a014c0c90002013407d81130052000c0fc404d81f6028a025c3d300921e0c19e86dd138e27440aa85f914ed011607d86e3000616fa021c05307761b8a01fc1af0756101a010c0530056008201bc0371266056c4a1403782ba0514557402d8a4a02fa013c0fb03b9006e00d81368047148405f401b8036057404f401b9216056c4884011807203fc0898111013a00442098403082a02cc02c8128802303140898111013a00e463d80c70476012408083510786136426f852f0342160c09580db0719002e06780110222043c1e58053004a008400d8555001604ea010cbb50041006e0088003019e04441e580db070e03141c6801a802300dc0678011002701243c14011804e033c00888b3009626ea008c0110aaa0364009802703a2033c1e3848d0002038c001802315e20304016811f0aaa05c42128b0b01e618ca01bc0cf0006036c459402782e2035c06780030279004620184130026038c06c81d102e2033c0018011004e066c56e83c1027a00b63bd803d08aa22cc08689870096265c0a489948023036406f8113005a004409c80c68027036406f8171019e000c0178011002600dc01f811d0782000c067841303a20474059803d08aa02cc01e89c71376077c1c6403f8006033c06f8037005e004c06c801103a205c401f80c300820f1c059848d0aaa048c0ea821f05aa2c0402b404187ee0f0201fc3f700aa2f6201bc10502820952017c00904c9004e06f80e301b205c4067800315ba004409083c1002600bc2aa8783006e03f40ab403796161092017c0cf0166034c00081728027041412a8b81018606c2001c003019e05c40e88013003200fc37080410266054c35d80b3009e010c1d48011023200dc02283a9077e052c01c802f0c65011600980190082054c01f86e10006033c09986bb016605c40e880430752157424683cb15ba04c2021c195091e10e40908a78808300fc37080190026000c067801f17d201041c280ea808300fc009800317d2006400f86e1019e045201fc00300260004062867e806f31ec17f85848033000c06285b7006e000c06781b10032004c33f86e0806f00640098003087a017401b86eb0dc100de0018171002601740d086bb1966006421e85330b2616bc01f8015006e19fc00881210782271c4b5879c807f000c009805d03421aec6598019087a14cc2c985b7033e033c5ff80e10256040c10487da803b1c4c56387288037291452f816714dd004e00d80130b5e16dc00180cf0362007406286c112d609ac0f7401d8006033c0b880130b6e006c0d8806d002616dc00d8003019e06c402c8171115e0f042208d0c8037000c0678ba319ba05fc06284eb0151004e00180cf0026006c66e817f003e00744c3401b8026000c067801b02a606c2017c039001e20a200dc0130006033c00d8cbd0361006e00180cf0026006c1e580430361006e0098003019e006c2aa80b30002025a00dc01f0026000c0e880cf0036141c12781d7005e02cc2758b0d008605941e38b9b025900be00086e88037004c00180cf003618844e580bf0361006e11e81ff0036000c0b8804d084e0bfc03c801303a2033c0d8865d00862d9471982508037000c067801f002607445ce80b309f602fc29385810a22010400d861d013636440e081cf1345007605588f113b6104c4ba817d022d006600080028027) (q (ReplayFast.packedGroup 5 0xec40a6800f0035003600f801900e5001600288af02c21dec00089bc8013065c008400380060034004401f801a00b200ec00d00a90066006803c802f00344594015801a18ca001c0030e81002e00581e68027031400b4011801a07a2007c1ad196100360178142801706b41d881e48013000c1f980c502f601940b7811b00ae03b449f40038096000a002c1ad00a5000e07d807f00120014001807d00e205c400780c10086010401380ef008a002c01c800d0295003e001807f02e2001400f80fb01b20ea402183cc8007003c00280fb02220f0c03f801100060132007c0fb000a009c077400d96220c0c0588c54800b003400280bf0266008c00480fb0796003c110810503f1001607d80050361003607d80050362002407d85b7001a0074089400d801a003e002812e801b041439f400580fe0014006801900fe104c07d804901a6005419e400d801a01fc209801301f601240bf80d3067a036c26c84db0b46197c67c8351001d0066006807f082603ec02480d30719003600c802b00fe004c20981930822008419e86dd138e00344f685f913d10066009801f00fe03ec0b88019022216fc1ff83bf091d007e0e8807e802703ec009400f819e003c0e68005015e00043bd86e100de05cc0148024801f000406781cd115e003c073802b0dd2007c19e823909ba2e7c1e540158dba271a006c1ad00fe0744002801507fe123c0cf84130822003200ac33f002a16c402381b0802b0cfc02383cb00fe001419f8047020a00540d885b7003b08840fc401580fe07440d683ff091e011c00c8391077e16fa006c07d0062011c00c8391067a2cc42df84d9077e043c050801500a203a2004c00500fd001e0008009003a0034035804f115e001c6f28079178e17cc572842d071228ba004c01d001a22bc01880090102020c2aa81b51165002600e800d009e22bc02f800317ae00240b08950801301ac01888b3023600744578161000e021402c8009019a17446ac81c90622016a006c067001a00cc0cb8089182600d2019c067003a1b0401b88ae801b019c0068031007600cc00d403b807601740d1803f0121017602e8bc7076a024202ec035032201740d7801d0172065c0a84035807600740d581a9006a046402e8d5902f100ee033803b032e019c0304033832e00cc0f0406780ce007406a4067812200c40cb803c803b00c40e1801d00c60fcc0764063832e077200ec08d0039013e15e8098803b070c042801d0572013c03189c511d226f44df8b61028a07741f9837d179d018e2e6801d038606b40ee81e30322018a027c1c3033a07d400e81c3032207da00ec1c3035205a40ec81ad07e6) (ReplayFast.packedGroup 1 0x286018c0008003002d0006002877b000e0004004801d02ee00540068007001200041f980130016))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20471 : (runProg 6 (evenMask 217) (s20471,get4 s20471 0) p20471).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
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
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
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
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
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
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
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
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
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
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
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
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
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
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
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
  have Z1413 := (m.sepC 27 (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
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
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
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
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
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
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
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
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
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
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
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
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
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
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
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
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4477 := (m.poolC true [26, 37] [16] 0 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4480 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [12] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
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
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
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
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 58] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  intro h16 h24 h27 h38 h60 h63 h64 h80 h88 h91 h102 h103 h106 h124 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u42 := (R u106 Z2136 106)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have u17 := (R (R (R (R Z4477 u27 27) u38 38) u91 91) u102 102)
  have u81 := (R (R (R (R Z4478 u27 27) u38 38) u91 91) u102 102)
  have u33 := (R (R (R (R Z4479 u27 27) u38 38) u91 91) u102 102)
  have u97 := (R (R (R (R Z4480 u27 27) u38 38) u91 91) u102 102)
  have u13 := (R (R (R (R Z6301 u16 16) u24 24) u80 80) u88 88)
  have u77 := (R (R (R (R Z6302 u16 16) u24 24) u80 80) u88 88)
  have u125 := (R (R (R (R Z6304 u16 16) u24 24) u80 80) u88 88)
  have u128 := (R (R (R (R (R Z7433 u16 16) u24 24) u64 64) u80 80) u88 88)
  have good : Claims4 f s20471 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z5243,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z991,(R (R Z7471 u16 16) u80 80),Z991,Z991⟩,(R u106 Z2165 106),(R u60 Z3061 60)⟩,⟨⟨Z181,(R (R Z5553 u38 38) u102 102),Z181,Z181⟩,⟨Z1321,Z7720,Z1321,Z1321⟩,(R (R u45 (R Z2312 u13 13) 45) u61 61),Z3493⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z6809,(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,(R u93 Z1535 93),(R u113 Z2552 113),Z3881⟩,⟨⟨Z574,(R (R (R (R Z7295 u16 16) u24 24) u80 80) u88 88),Z574,Z574⟩,Z1847,(R Z2781 u102 102),(R (R Z5012 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5315 u27 27) u91 91),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1031,(R (R Z7572 u24 24) u88 88),Z1031,Z1031⟩,(R u106 Z2185 106),(R u128 Z3199 128)⟩,⟨⟨(R u65 Z227 65),Z5641,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1357,Z7769,Z1357,Z1357⟩,(R u109 (R u106 Z2362 106) 109),Z3614⟩,⟨⟨(R u65 Z447 65),Z6842,(R u65 Z447 65),(R u65 Z447 65)⟩,(R (R Z1629 u16 16) u64 64),(R u113 Z2602 113),Z4773⟩,⟨⟨(R Z612 u80 80),(R (R Z7402 u16 16) u80 80),(R Z612 u80 80),(R Z612 u80 80)⟩,Z1869,(R u103 Z2832 103),Z5089⟩⟩,⟨⟨⟨(R u1 Z92 1),Z5378,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1116 u24 24),(R (R Z7648 u24 24) u88 88),(R Z1116 u24 24),(R Z1116 u24 24)⟩,Z2229,Z3323⟩,⟨⟨(R Z295 u102 102),(R (R Z5719 u38 38) u102 102),(R Z295 u102 102),(R Z295 u102 102)⟩,(R (R Z1462 u91 91) u124 124),(R (R Z2458 u16 16) u64 64),Z3735⟩,⟨⟨(R u106 Z498 106),Z6867,(R u106 Z498 106),(R u106 Z498 106)⟩,(R (R Z1788 u33 33) u39 39),Z2660,(R (R (R (R Z4840 u27 27) u38 38) u91 91) u102 102)⟩,⟨⟨Z767,(R (R (R (R Z7429 u16 16) u24 24) u80 80) u88 88),Z767,Z767⟩,(R u103 Z2021 103),(R u49 Z2895 49),(R (R Z5128 u27 27) u91 91)⟩⟩,⟨⟨⟨Z141,Z5458,Z141,Z141⟩,⟨Z1167,(R (R Z7667 u24 24) u88 88),Z1167,Z1167⟩,(R u60 Z2252 60),Z3422⟩,⟨⟨Z334,Z6766,Z334,Z334⟩,(R u29 Z1503 29),(R u113 Z2512 113),Z3823⟩,⟨⟨Z539,(R (R (R (R Z7070 u16 16) u24 24) u80 80) u88 88),Z539,Z539⟩,Z1825,(R u113 Z2719 113),Z4941⟩,⟨⟨Z927,(R (R Z7448 u16 16) u80 80),Z927,Z927⟩,(R u103 Z2062 103),(R u106 Z2991 106),(R (R Z5196 u27 27) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5252 u27 27) u91 91),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z998,(R (R Z7480 u16 16) u80 80),Z998,Z998⟩,(R u106 Z2172 106),(R u60 Z3068 60)⟩,⟨⟨Z185,(R (R Z5592 u27 27) u91 91),Z185,Z185⟩,⟨Z1335,Z7733,Z1335,Z1335⟩,(R u109 Z2318 109),Z3501⟩,⟨⟨(R (R Z400 u80 80) u88 88),(R (R Z6819 u24 24) u88 88),(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,(R u29 Z1556 29),(R u113 Z2556 113),Z3886⟩,⟨⟨Z585,(R (R Z7300 u16 16) u80 80),Z585,Z585⟩,Z1854,(R Z2786 u102 102),Z5057⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5329,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1038 u88 88),Z7612,(R Z1038 u88 88),(R Z1038 u88 88)⟩,Z2189,(R u128 Z3304 128)⟩,⟨⟨Z247,(R (R (R (R Z5663 u27 27) u38 38) u91 91) u102 102),Z247,Z247⟩,⟨(R u60 Z1426 60),Z7774,(R u60 Z1426 60),(R u60 Z1426 60)⟩,(R u45 Z2386 45),Z3618⟩,⟨⟨Z471,Z6848,Z471,Z471⟩,(R u128 Z1639 128),(R u113 Z2612 113),Z4788⟩,⟨⟨(R Z616 u80 80),(R (R Z7406 u16 16) u80 80),(R Z616 u80 80),(R Z616 u80 80)⟩,(R u109 (R u103 Z1912 103) 109),Z2843,Z5098⟩⟩,⟨⟨⟨(R u1 Z103 1),Z5420,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1128,(R (R Z7653 u24 24) u88 88),Z1128,Z1128⟩,Z2235,Z3337⟩,⟨⟨(R Z299 u102 102),Z5741,(R Z299 u102 102),(R Z299 u102 102)⟩,(R u29 Z1468 29),(R u128 Z2467 128),Z3760⟩,⟨⟨Z502,(R (R (R (R Z6934 u16 16) u24 24) u80 80) u88 88),Z502,Z502⟩,(R u103 Z1797 103),Z2667,(R (R Z4847 u27 27) u91 91)⟩,⟨⟨(R (R Z774 u77 77) u80 80),(R (R Z7434 u16 16) u80 80),(R (R Z774 u77 77) u80 80),(R (R Z774 u77 77) u80 80)⟩,(R u103 Z2025 103),(R u113 Z2939 113),(R (R Z5139 u38 38) u102 102)⟩⟩,⟨⟨⟨Z161,(R (R Z5477 u38 38) u102 102),Z161,Z161⟩,⟨(R Z1196 u88 88),(R (R Z7671 u24 24) u88 88),(R Z1196 u88 88),(R Z1196 u88 88)⟩,(R u106 Z2269 106),Z3451⟩,⟨⟨(R u103 Z342 103),(R (R (R (R Z6781 u16 16) u24 24) u80 80) u88 88),(R u103 Z342 103),(R u103 Z342 103)⟩,(R u29 Z1507 29),(R u49 Z2523 49),Z3860⟩,⟨⟨Z547,(R (R Z7076 u16 16) u80 80),Z547,Z547⟩,Z1829,Z2743,(R (R Z4957 u38 38) u102 102)⟩,⟨⟨(R Z933 u81 81),(R (R Z7455 u16 16) u80 80),(R Z933 u81 81),(R Z933 u81 81)⟩,(R u103 Z2066 103),(R u63 (R u60 Z3000 60) 63),Z5204⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),(R (R Z5259 u38 38) u102 102),(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨Z1005,(R (R Z7506 u24 24) u88 88),Z1005,Z1005⟩,(R u106 Z2176 106),(R (R u60 Z3078 60) u64 64)⟩,⟨⟨Z189,(R (R Z5599 u38 38) u102 102),Z189,Z189⟩,⟨Z1344,Z7738,Z1344,Z1344⟩,Z2329,Z3559⟩,⟨⟨(R (R Z404 u80 80) u88 88),(R (R Z6823 u24 24) u88 88),(R (R Z404 u80 80) u88 88),(R (R Z404 u80 80) u88 88)⟩,(R u63 (R u29 Z1569 29) 63),Z2575,Z4745⟩,⟨⟨Z594,Z7323,Z594,Z594⟩,Z1860,(R u63 Z2805 63),Z5062⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5348,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u93 Z1070 93),(R (R Z7638 u24 24) u88 88),(R u93 Z1070 93),(R u93 Z1070 93)⟩,Z2209,(R u128 (R (R Z3311 u124 124) u127 127) 128)⟩,⟨⟨Z275,(R (R (R (R Z5675 u27 27) u38 38) u91 91) u102 102),Z275,Z275⟩,⟨(R u60 Z1431 60),Z7797,(R u60 Z1431 60),(R u60 Z1431 60)⟩,(R u109 Z2409 109),Z3635⟩,⟨⟨Z486,Z6853,Z486,Z486⟩,(R (R Z1735 u33 33) u38 38),(R u113 Z2616 113),(R (R Z4814 u27 27) u91 91)⟩,⟨⟨(R (R Z718 u77 77) u80 80),(R (R Z7416 u16 16) u80 80),(R (R Z718 u77 77) u80 80),(R (R Z718 u77 77) u80 80)⟩,(R u103 Z2008 103),(R u128 Z2871 128),Z5109⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z5434 u38 38) u102 102),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1142 u88 88),(R (R Z7657 u24 24) u88 88),(R Z1142 u88 88),(R Z1142 u88 88)⟩,Z2239,Z3382⟩,⟨⟨Z317,(R (R Z5803 u38 38) u102 102),Z317,Z317⟩,(R u93 Z1485 93),(R u128 Z2478 128),Z3764⟩,⟨⟨Z506,(R (R Z6939 u16 16) u80 80),Z506,Z506⟩,(R Z1815 u97 97),(R Z2676 u124 124),Z4866⟩,⟨⟨(R Z907 u17 17),(R (R Z7438 u16 16) u80 80),(R Z907 u17 17),(R Z907 u17 17)⟩,(R u103 Z2029 103),(R u60 Z2959 60),Z5155⟩⟩,⟨⟨⟨Z173,(R (R Z5512 u38 38) u102 102),Z173,Z173⟩,⟨Z1254,(R (R Z7678 u24 24) u88 88),Z1254,Z1254⟩,Z2275,Z3460⟩,⟨⟨Z347,(R (R Z6785 u16 16) u80 80),Z347,Z347⟩,(R u93 Z1527 93),(R u49 Z2527 49),Z3873⟩,⟨⟨Z560,(R (R (R (R Z7190 u16 16) u24 24) u80 80) u88 88),Z560,Z560⟩,Z1833,(R Z2757 u38 38),Z4977⟩,⟨⟨Z968,(R (R Z7461 u16 16) u80 80),Z968,Z968⟩,(R (R Z2107 u33 33) u42 42),(R (R (R Z3047 u91 91) u124 124) u127 127),(R (R Z5213 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z5275,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1024,(R (R Z7568 u24 24) u88 88),Z1024,Z1024⟩,(R u106 Z2180 106),(R (R Z3181 u61 61) u64 64)⟩,⟨⟨Z193,Z5613,Z193,Z193⟩,⟨Z1353,Z7745,Z1353,Z1353⟩,(R u109 (R u106 Z2356 106) 109),Z3591⟩,⟨⟨(R u65 Z434 65),(R (R Z6827 u24 24) u88 88),(R u65 Z434 65),(R u65 Z434 65)⟩,(R (R Z1604 u91 91) u127 127),(R u49 Z2588 49),Z4757⟩,⟨⟨Z605,(R (R Z7398 u16 16) u80 80),Z605,Z605⟩,Z1865,(R u103 Z2819 103),(R (R Z5076 u27 27) u91 91)⟩⟩,⟨⟨⟨Z87,(R (R Z5359 u27 27) u91 91),Z87,Z87⟩,⟨(R u93 Z1083 93),(R (R Z7644 u24 24) u88 88),(R u93 Z1083 93),(R u93 Z1083 93)⟩,Z2222,(R u128 (R Z3316 u124 124) 128)⟩,⟨⟨Z285,(R (R Z5694 u27 27) u91 91),Z285,Z285⟩,⟨Z1451,Z7824,Z1451,Z1451⟩,(R u109 Z2421 109),Z3651⟩,⟨⟨(R u106 Z492 106),Z6858,(R u106 Z492 106),(R u106 Z492 106)⟩,(R u106 Z1753 106),(R u60 Z2645 60),Z4827⟩,⟨⟨(R Z722 u77 77),(R (R (R (R Z7425 u16 16) u24 24) u80 80) u88 88),(R Z722 u77 77),(R Z722 u77 77)⟩,(R u103 Z2013 103),Z2878,(R (R Z5118 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z5448 u27 27) u91 91),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1146,(R (R Z7662 u24 24) u88 88),Z1146,Z1146⟩,Z2247,Z3399⟩,⟨⟨(R u103 Z330 103),(R (R Z6736 u24 24) u88 88),(R u103 Z330 103),(R u103 Z330 103)⟩,(R u93 Z1493 93),(R u113 Z2506 113),Z3794⟩,⟨⟨Z519,(R (R Z6975 u24 24) u88 88),Z519,Z519⟩,Z1821,(R u49 Z2682 49),(R (R Z4912 u38 38) u102 102)⟩,⟨⟨Z922,(R (R Z7444 u16 16) u80 80),Z922,Z922⟩,Z2049,Z2979,Z5179⟩⟩,⟨⟨⟨Z177,(R (R Z5530 u27 27) u91 91),Z177,Z177⟩,⟨(R u93 Z1299 93),Z7712,(R u93 Z1299 93),(R u93 Z1299 93)⟩,(R u106 Z2283 106),Z3467⟩,⟨⟨Z360,(R (R Z6790 u16 16) u80 80),Z360,Z360⟩,(R u93 Z1531 93),(R u49 Z2532 49),Z3877⟩,⟨⟨(R Z564 u91 91),(R (R Z7196 u16 16) u80 80),(R Z564 u91 91),(R Z564 u91 91)⟩,Z1837,Z2771,(R (R Z4991 u27 27) u91 91)⟩,⟨⟨(R Z985 u81 81),(R (R Z7465 u16 16) u80 80),(R Z985 u81 81),(R Z985 u81 81)⟩,(R u109 Z2121 109),(R u60 Z3054 60),(R (R Z5235 u27 27) u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),(R (R Z5247 u27 27) u91 91),(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨Z992,(R (R Z7472 u16 16) u80 80),Z992,Z992⟩,(R u106 Z2166 106),(R u60 Z3062 60)⟩,⟨⟨Z182,(R (R Z5555 u38 38) u102 102),Z182,Z182⟩,⟨Z1322,Z7721,Z1322,Z1322⟩,(R u109 Z2313 109),Z3495⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z6810,(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,(R u93 Z1536 93),(R u113 Z2553 113),Z3882⟩,⟨⟨Z579,(R (R Z7296 u16 16) u80 80),Z579,Z579⟩,Z1851,(R Z2783 u102 102),Z5015⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z5318 u38 38) u102 102),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1035,(R (R Z7575 u24 24) u88 88),Z1035,Z1035⟩,(R u106 Z2186 106),(R Z3209 u125 125)⟩,⟨⟨(R u65 Z232 65),(R (R (R (R Z5654 u27 27) u38 38) u91 91) u102 102),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1358,Z7770,Z1358,Z1358⟩,(R u109 Z2365 109),Z3615⟩,⟨⟨(R Z455 u77 77),Z6843,(R Z455 u77 77),(R Z455 u77 77)⟩,(R (R (R Z1630 u16 16) u24 24) u64 64),(R u113 Z2603 113),Z4774⟩,⟨⟨(R Z613 u80 80),(R (R Z7403 u16 16) u80 80),(R Z613 u80 80),(R Z613 u80 80)⟩,Z1870,(R Z2835 u127 127),(R (R Z5090 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z5386 u38 38) u102 102),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R Z1117 u24 24),(R (R Z7649 u24 24) u88 88),(R Z1117 u24 24),(R Z1117 u24 24)⟩,Z2230,Z3327⟩,⟨⟨(R Z296 u102 102),(R (R Z5720 u38 38) u102 102),(R Z296 u102 102),(R Z296 u102 102)⟩,(R (R Z1463 u91 91) u124 124),(R (R Z2459 u16 16) u64 64),Z3756⟩,⟨⟨Z499,Z6872,Z499,Z499⟩,(R Z1789 u33 33),Z2661,(R (R Z4843 u27 27) u91 91)⟩,⟨⟨(R (R Z771 u77 77) u80 80),(R (R (R (R Z7430 u16 16) u24 24) u80 80) u88 88),(R (R Z771 u77 77) u80 80),(R (R Z771 u77 77) u80 80)⟩,(R u103 Z2022 103),(R u113 Z2921 113),(R (R (R (R Z5129 u27 27) u38 38) u91 91) u102 102)⟩⟩,⟨⟨⟨Z156,Z5462,Z156,Z156⟩,⟨Z1186,(R (R Z7668 u24 24) u88 88),Z1186,Z1186⟩,(R u60 Z2259 60),Z3424⟩,⟨⟨(R u103 Z335 103),Z6770,(R u103 Z335 103),(R u103 Z335 103)⟩,(R u29 Z1504 29),(R u113 Z2515 113),Z3830⟩,⟨⟨Z542,(R (R Z7071 u16 16) u80 80),Z542,Z542⟩,Z1826,(R u113 Z2720 113),Z4942⟩,⟨⟨(R Z930 u81 81),(R (R Z7450 u16 16) u80 80),(R Z930 u81 81),(R Z930 u81 81)⟩,(R u103 Z2063 103),(R u106 Z2992 106),Z5197⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z5254 u27 27) u91 91),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z999,(R (R Z7481 u16 16) u80 80),Z999,Z999⟩,(R u106 Z2173 106),(R u60 Z3072 60)⟩,⟨⟨Z186,(R (R Z5593 u27 27) u91 91),Z186,Z186⟩,⟨Z1336,Z7734,Z1336,Z1336⟩,(R u109 Z2319 109),Z3506⟩,⟨⟨(R Z401 u80 80),(R (R Z6820 u24 24) u88 88),(R Z401 u80 80),(R Z401 u80 80)⟩,(R u63 (R u29 Z1557 29) 63),(R u113 Z2557 113),Z4740⟩,⟨⟨(R Z588 u16 16),(R (R Z7301 u16 16) u80 80),(R Z588 u16 16),(R Z588 u16 16)⟩,Z1856,Z2787,Z5058⟩⟩,⟨⟨⟨(R u65 Z65 65),Z5330,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1040 u88 88),(R (R Z7635 u24 24) u88 88),(R Z1040 u88 88),(R Z1040 u88 88)⟩,Z2197,(R u128 Z3305 128)⟩,⟨⟨Z255,(R (R Z5666 u27 27) u91 91),Z255,Z255⟩,⟨Z1427,Z7776,Z1427,Z1427⟩,(R u63 (R u45 Z2394 45) 63),Z3619⟩,⟨⟨Z473,Z6849,Z473,Z473⟩,(R u128 Z1645 128),(R u113 Z2613 113),(R (R Z4790 u38 38) u102 102)⟩,⟨⟨(R Z617 u80 80),(R (R (R (R Z7411 u16 16) u24 24) u80 80) u88 88),(R Z617 u80 80),(R Z617 u80 80)⟩,(R u103 Z2004 103),Z2846,Z5100⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z5422 u38 38) u102 102),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1131,(R (R Z7654 u24 24) u88 88),Z1131,Z1131⟩,Z2236,Z3339⟩,⟨⟨Z300,(R (R Z5755 u38 38) u102 102),Z300,Z300⟩,(R u29 Z1473 29),(R u128 Z2469 128),Z3761⟩,⟨⟨(R u106 Z503 106),(R (R Z6935 u16 16) u80 80),(R u106 Z503 106),(R u106 Z503 106)⟩,(R u103 Z1798 103),Z2670,Z4849⟩,⟨⟨Z883,(R (R Z7435 u16 16) u80 80),Z883,Z883⟩,(R u103 Z2026 103),(R Z2942 u125 125),Z5146⟩⟩,⟨⟨⟨Z164,(R (R Z5479 u38 38) u102 102),Z164,Z164⟩,⟨(R Z1197 u88 88),(R (R Z7673 u24 24) u88 88),(R Z1197 u88 88),(R Z1197 u88 88)⟩,(R u106 Z2270 106),Z3452⟩,⟨⟨(R u103 Z344 103),(R (R Z6782 u16 16) u80 80),(R u103 Z344 103),(R u103 Z344 103)⟩,(R u29 Z1508 29),(R u49 Z2524 49),Z3861⟩,⟨⟨Z551,(R (R Z7110 u24 24) u88 88),Z551,Z551⟩,Z1830,Z2749,Z4966⟩,⟨⟨(R Z934 u81 81),(R (R Z7456 u16 16) u80 80),(R Z934 u81 81),(R Z934 u81 81)⟩,Z2074,(R u63 (R u60 Z3004 60) 63),Z5206⟩⟩⟩,⟨⟨⟨⟨Z35,Z5262,Z35,Z35⟩,⟨Z1009,(R (R Z7509 u24 24) u88 88),Z1009,Z1009⟩,(R u106 Z2177 106),Z3158⟩,⟨⟨Z190,Z5602,Z190,Z190⟩,⟨Z1345,Z7741,Z1345,Z1345⟩,(R u45 Z2332 45),Z3561⟩,⟨⟨(R (R Z405 u80 80) u88 88),(R (R Z6824 u24 24) u88 88),(R (R Z405 u80 80) u88 88),(R (R Z405 u80 80) u88 88)⟩,(R u93 Z1581 93),(R u49 Z2576 49),Z4752⟩,⟨⟨Z599,(R (R Z7336 u24 24) u88 88),Z599,Z599⟩,Z1861,(R Z2810 u39 39),Z5063⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5353 u27 27) u91 91),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u93 Z1076 93),(R (R Z7640 u24 24) u88 88),(R u93 Z1076 93),(R u93 Z1076 93)⟩,Z2217,(R u128 (R (R Z3312 u124 124) u127 127) 128)⟩,⟨⟨Z276,(R (R (R (R Z5676 u27 27) u38 38) u91 91) u102 102),Z276,Z276⟩,⟨(R u60 Z1432 60),Z7806,(R u60 Z1432 60),(R u60 Z1432 60)⟩,(R u109 (R u103 Z2410 103) 109),Z3639⟩,⟨⟨Z488,Z6854,Z488,Z488⟩,(R (R Z1736 u33 33) u42 42),(R u113 Z2617 113),(R (R Z4817 u38 38) u102 102)⟩,⟨⟨(R (R Z719 u77 77) u80 80),(R (R Z7417 u16 16) u80 80),(R (R Z719 u77 77) u80 80),(R (R Z719 u77 77) u80 80)⟩,(R u103 Z2009 103),Z2872,Z5113⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z5443 u27 27) u91 91),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1143 u88 88),(R (R Z7658 u24 24) u88 88),(R Z1143 u88 88),(R Z1143 u88 88)⟩,Z2240,Z3385⟩,⟨⟨(R Z323 u39 39),(R (R Z5809 u38 38) u102 102),(R Z323 u39 39),(R Z323 u39 39)⟩,(R u93 Z1486 93),(R Z2483 u80 80),Z3767⟩,⟨⟨Z512,(R (R Z6941 u16 16) u80 80),Z512,Z512⟩,Z1818,(R Z2678 u124 124),(R (R Z4872 u38 38) u102 102)⟩,⟨⟨(R Z908 u17 17),(R (R Z7439 u16 16) u80 80),(R Z908 u17 17),(R Z908 u17 17)⟩,Z2030,(R u60 Z2961 60),(R (R Z5159 u38 38) u102 102)⟩⟩,⟨⟨⟨Z174,(R (R Z5521 u27 27) u91 91),Z174,Z174⟩,⟨(R (R Z1278 u17 17) u27 27),(R (R Z7683 u24 24) u88 88),(R (R Z1278 u17 17) u27 27),(R (R Z1278 u17 17) u27 27)⟩,Z2277,Z3462⟩,⟨⟨Z353,(R (R Z6786 u16 16) u80 80),Z353,Z353⟩,(R u93 Z1528 93),(R u49 Z2528 49),Z3874⟩,⟨⟨(R Z561 u91 91),(R (R Z7191 u16 16) u80 80),(R Z561 u91 91),(R Z561 u91 91)⟩,Z1834,Z2762,(R (R Z4979 u27 27) u91 91)⟩,⟨⟨Z969,(R (R Z7462 u16 16) u80 80),Z969,Z969⟩,(R u109 (R u106 Z2110 106) 109),(R (R (R Z3048 u91 91) u124 124) u127 127),(R (R Z5223 u27 27) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R (R Z5279 u38 38) u102 102),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1025,(R (R Z7569 u24 24) u88 88),Z1025,Z1025⟩,(R u106 Z2182 106),(R (R Z3182 u61 61) u64 64)⟩,⟨⟨(R u1 Z195 1),(R (R Z5621 u38 38) u102 102),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1354,Z7746,Z1354,Z1354⟩,(R u109 Z2358 109),Z3595⟩,⟨⟨(R u65 Z440 65),Z6839,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1606,(R u49 Z2589 49),(R (R Z4759 u38 38) u102 102)⟩,⟨⟨Z606,(R (R (R (R Z7399 u16 16) u24 24) u80 80) u88 88),Z606,Z606⟩,Z1866,Z2820,(R (R Z5079 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z5361 u27 27) u91 91),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z1091 u81 81),(R (R Z7645 u24 24) u88 88),(R Z1091 u81 81),(R Z1091 u81 81)⟩,Z2223,Z3319⟩,⟨⟨Z287,(R (R Z5696 u27 27) u91 91),Z287,Z287⟩,⟨Z1453,Z7830,Z1453,Z1453⟩,(R u109 (R u103 Z2423 103) 109),Z3689⟩,⟨⟨(R u106 Z495 106),Z6860,(R u106 Z495 106),(R u106 Z495 106)⟩,Z1754,(R u60 Z2646 60),(R (R Z4829 u38 38) u102 102)⟩,⟨⟨(R (R Z746 u13 13) u16 16),(R (R (R (R Z7426 u16 16) u24 24) u80 80) u88 88),(R (R Z746 u13 13) u16 16),(R (R Z746 u13 13) u16 16)⟩,(R u103 Z2015 103),(R u128 Z2880 128),Z5123⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z5452 u27 27) u91 91),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1147 u88 88),(R (R Z7663 u24 24) u88 88),(R Z1147 u88 88),(R Z1147 u88 88)⟩,(R u60 Z2248 60),Z3412⟩,⟨⟨Z331,(R (R Z6749 u16 16) u80 80),Z331,Z331⟩,(R (R u93 (R Z1499 u77 77) 93) u125 125),(R u113 Z2507 113),Z3800⟩,⟨⟨Z525,(R (R Z6979 u24 24) u88 88),Z525,Z525⟩,Z1822,(R u113 Z2708 113),(R (R Z4925 u27 27) u91 91)⟩,⟨⟨Z923,(R (R Z7445 u16 16) u80 80),Z923,Z923⟩,Z2050,(R u106 Z2982 106),Z5193⟩⟩,⟨⟨⟨Z178,Z5532,Z178,Z178⟩,⟨(R (R Z1304 u81 81) u91 91),Z7713,(R (R Z1304 u81 81) u91 91),(R (R Z1304 u81 81) u91 91)⟩,Z2286,Z3488⟩,⟨⟨Z366,(R (R Z6794 u24 24) u88 88),Z366,Z366⟩,(R u93 Z1532 93),(R u113 Z2549 113),Z3878⟩,⟨⟨Z565,(R (R Z7197 u16 16) u80 80),Z565,Z565⟩,Z1838,Z2773,(R (R (R (R Z4993 u27 27) u38 38) u91 91) u102 102)⟩,⟨⟨(R (R Z986 u81 81) u91 91),(R (R Z7468 u16 16) u80 80),(R (R Z986 u81 81) u91 91),(R (R Z986 u81 81) u91 91)⟩,(R u109 Z2122 109),(R u60 Z3055 60),Z5236⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R Z5248 u27 27) u91 91),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z993,(R (R Z7474 u16 16) u80 80),Z993,Z993⟩,(R u106 Z2170 106),(R u60 Z3066 60)⟩,⟨⟨Z183,(R (R Z5557 u38 38) u102 102),Z183,Z183⟩,⟨Z1327,Z7724,Z1327,Z1327⟩,(R u109 Z2314 109),Z3498⟩,⟨⟨Z380,Z6811,Z380,Z380⟩,Z1553,(R u113 Z2554 113),Z3883⟩,⟨⟨Z580,(R (R Z7298 u16 16) u80 80),Z580,Z580⟩,Z1852,(R Z2784 u102 102),(R (R Z5025 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5325,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1036 u88 88),Z7589,(R Z1036 u88 88),(R Z1036 u88 88)⟩,(R u106 Z2187 106),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩,⟨⟨(R u65 Z233 65),(R (R Z5657 u27 27) u91 91),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1359,Z7771,Z1359,Z1359⟩,(R u45 Z2383 45),Z3616⟩,⟨⟨Z459,Z6845,Z459,Z459⟩,(R (R (R Z1631 u16 16) u24 24) u64 64),(R u113 Z2604 113),(R (R Z4775 u38 38) u102 102)⟩,⟨⟨(R Z614 u80 80),(R (R Z7404 u16 16) u80 80),(R Z614 u80 80),(R Z614 u80 80)⟩,Z1871,Z2840,Z5091⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z5388 u38 38) u102 102),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z1119 u24 24),(R (R Z7650 u24 24) u88 88),(R Z1119 u24 24),(R Z1119 u24 24)⟩,Z2231,Z3331⟩,⟨⟨(R Z297 u102 102),(R (R Z5721 u38 38) u102 102),(R Z297 u102 102),(R Z297 u102 102)⟩,(R (R Z1464 u91 91) u124 124),(R (R Z2460 u16 16) u64 64),Z3758⟩,⟨⟨(R u106 Z500 106),(R (R Z6886 u16 16) u80 80),(R u106 Z500 106),(R u106 Z500 106)⟩,(R (R Z1791 u33 33) u39 39),Z2664,(R (R Z4844 u27 27) u91 91)⟩,⟨⟨(R (R Z772 u77 77) u80 80),(R (R (R (R Z7431 u16 16) u24 24) u80 80) u88 88),(R (R Z772 u77 77) u80 80),(R (R Z772 u77 77) u80 80)⟩,(R u103 Z2023 103),(R u113 Z2933 113),(R (R Z5132 u27 27) u91 91)⟩⟩,⟨⟨⟨Z159,(R (R Z5464 u38 38) u102 102),Z159,Z159⟩,⟨Z1193,(R (R Z7669 u24 24) u88 88),Z1193,Z1193⟩,(R u60 Z2261 60),Z3427⟩,⟨⟨(R u103 Z336 103),(R (R Z6779 u16 16) u80 80),(R u103 Z336 103),(R u103 Z336 103)⟩,(R u29 Z1505 29),(R u113 (R (R Z2521 u81 81) u97 97) 113),Z3847⟩,⟨⟨Z543,(R (R Z7072 u16 16) u80 80),Z543,Z543⟩,Z1827,(R Z2731 u125 125),Z4946⟩,⟨⟨(R Z931 u81 81),(R (R Z7453 u16 16) u80 80),(R Z931 u81 81),(R Z931 u81 81)⟩,(R u103 Z2064 103),(R Z2994 u124 124),Z5198⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5256 u27 27) u91 91),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1003,(R (R Z7489 u24 24) u88 88),Z1003,Z1003⟩,(R u106 Z2174 106),(R (R u60 Z3073 60) u64 64)⟩,⟨⟨Z187,(R (R Z5594 u27 27) u91 91),Z187,Z187⟩,⟨Z1337,Z7735,Z1337,Z1337⟩,(R u109 Z2322 109),Z3528⟩,⟨⟨(R Z402 u88 88),(R (R Z6821 u24 24) u88 88),(R Z402 u88 88),(R Z402 u88 88)⟩,(R u29 Z1567 29),(R u113 Z2558 113),Z4741⟩,⟨⟨(R Z591 u16 16),(R (R Z7304 u16 16) u80 80),(R Z591 u16 16),(R Z591 u16 16)⟩,Z1857,(R u63 Z2796 63),Z5060⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5338,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1041 u88 88),(R (R Z7636 u24 24) u88 88),(R Z1041 u88 88),(R Z1041 u88 88)⟩,Z2198,(R u128 Z3306 128)⟩,⟨⟨Z261,(R (R Z5670 u27 27) u91 91),Z261,Z261⟩,⟨(R u60 Z1428 60),Z7780,(R u60 Z1428 60),(R u60 Z1428 60)⟩,(R u45 Z2395 45),Z3620⟩,⟨⟨Z476,Z6850,Z476,Z476⟩,(R (R Z1653 u80 80) u88 88),(R u113 Z2614 113),(R (R Z4801 u27 27) u91 91)⟩,⟨⟨(R (R Z694 u13 13) u16 16),(R (R Z7412 u16 16) u80 80),(R (R Z694 u13 13) u16 16),(R (R Z694 u13 13) u16 16)⟩,(R u103 Z2006 103),Z2852,(R (R Z5103 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z5429,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1139,(R (R Z7655 u24 24) u88 88),Z1139,Z1139⟩,Z2237,Z3351⟩,⟨⟨Z308,(R (R Z5757 u38 38) u102 102),Z308,Z308⟩,(R (R u29 (R Z1483 u13 13) 29) u61 61),(R u128 Z2473 128),Z3762⟩,⟨⟨(R u106 Z504 106),(R (R Z6937 u16 16) u80 80),(R u106 Z504 106),(R u106 Z504 106)⟩,(R u103 Z1808 103),Z2673,(R (R Z4850 u38 38) u102 102)⟩,⟨⟨Z894,(R (R Z7436 u16 16) u80 80),Z894,Z894⟩,(R u103 Z2027 103),Z2946,(R (R Z5148 u38 38) u102 102)⟩⟩,⟨⟨⟨Z166,Z5497,Z166,Z166⟩,⟨(R Z1198 u88 88),(R (R Z7674 u24 24) u88 88),(R Z1198 u88 88),(R Z1198 u88 88)⟩,(R u106 Z2272 106),Z3456⟩,⟨⟨(R u103 Z345 103),(R (R Z6783 u16 16) u80 80),(R u103 Z345 103),(R u103 Z345 103)⟩,(R u29 Z1509 29),(R u49 Z2525 49),Z3866⟩,⟨⟨Z556,(R (R Z7111 u24 24) u88 88),Z556,Z556⟩,Z1831,Z2752,(R (R Z4967 u27 27) u91 91)⟩,⟨⟨(R Z959 u17 17),(R (R Z7458 u16 16) u80 80),(R Z959 u17 17),(R Z959 u17 17)⟩,Z2075,(R u63 (R u60 Z3005 60) 63),(R (R Z5210 u27 27) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z5264,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1017,Z7546,Z1017,Z1017⟩,(R u106 Z2178 106),(R (R Z3179 u61 61) u64 64)⟩,⟨⟨Z191,Z5604,Z191,Z191⟩,⟨Z1347,Z7742,Z1347,Z1347⟩,(R u45 Z2333 45),Z3566⟩,⟨⟨(R u1 Z408 1),(R (R Z6825 u24 24) u88 88),(R u1 Z408 1),(R u1 Z408 1)⟩,(R u93 Z1582 93),(R u49 Z2579 49),Z4755⟩,⟨⟨Z600,Z7357,Z600,Z600⟩,Z1862,(R u103 Z2816 103),(R (R Z5064 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R (R Z5354 u27 27) u38 38) u91 91) u102 102),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u93 Z1077 93),(R (R Z7641 u24 24) u88 88),(R u93 Z1077 93),(R u93 Z1077 93)⟩,Z2219,(R u128 (R (R Z3313 u124 124) u127 127) 128)⟩,⟨⟨Z281,(R (R (R (R Z5678 u27 27) u38 38) u91 91) u102 102),Z281,Z281⟩,⟨(R u60 Z1433 60),Z7820,(R u60 Z1433 60),(R u60 Z1433 60)⟩,(R u109 Z2412 109),Z3642⟩,⟨⟨(R u106 Z489 106),Z6856,(R u106 Z489 106),(R u106 Z489 106)⟩,(R (R (R Z1737 u33 33) u38 38) u42 42),Z2626,Z4824⟩,⟨⟨(R (R Z720 u77 77) u80 80),(R (R (R (R Z7423 u16 16) u24 24) u80 80) u88 88),(R (R Z720 u77 77) u80 80),(R (R Z720 u77 77) u80 80)⟩,(R u103 Z2010 103),(R u128 Z2874 128),(R (R Z5115 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z5444 u27 27) u91 91),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z1144 u88 88),(R (R Z7660 u24 24) u88 88),(R Z1144 u88 88),(R Z1144 u88 88)⟩,Z2241,Z3393⟩,⟨⟨Z328,(R (R Z6716 u16 16) u80 80),Z328,Z328⟩,(R u93 Z1489 93),(R u49 Z2490 49),Z3771⟩,⟨⟨Z513,(R (R Z6947 u24 24) u88 88),Z513,Z513⟩,Z1819,(R Z2679 u124 124),(R (R Z4874 u38 38) u102 102)⟩,⟨⟨Z920,(R (R Z7440 u16 16) u80 80),Z920,Z920⟩,Z2047,(R Z2971 u42 42),(R (R Z5161 u38 38) u102 102)⟩⟩,⟨⟨⟨Z175,(R (R (R (R Z5523 u27 27) u38 38) u91 91) u102 102),Z175,Z175⟩,⟨(R u93 Z1286 93),(R (R Z7685 u24 24) u88 88),(R u93 Z1286 93),(R u93 Z1286 93)⟩,(R u106 Z2279 106),Z3463⟩,⟨⟨Z354,(R (R Z6787 u16 16) u80 80),Z354,Z354⟩,(R u93 Z1529 93),(R u49 Z2529 49),Z3875⟩,⟨⟨(R Z562 u91 91),(R (R Z7194 u16 16) u80 80),(R Z562 u91 91),(R Z562 u91 91)⟩,Z1835,Z2764,Z4980⟩,⟨⟨(R (R Z983 u81 81) u91 91),(R (R Z7463 u16 16) u80 80),(R (R Z983 u81 81) u91 91),(R (R Z983 u81 81) u91 91)⟩,(R u109 (R u106 Z2115 106) 109),(R (R Z3049 u91 91) u124 124),Z5224⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R (R Z5281 u38 38) u102 102),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1029,(R (R Z7570 u24 24) u88 88),Z1029,Z1029⟩,(R u106 Z2183 106),(R u128 Z3195 128)⟩,⟨⟨(R u65 Z221 65),(R (R Z5623 u38 38) u102 102),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1355,Z7748,Z1355,Z1355⟩,(R u109 Z2359 109),Z3596⟩,⟨⟨(R u65 Z441 65),Z6840,(R u65 Z441 65),(R u65 Z441 65)⟩,(R (R Z1627 u16 16) u24 24),(R u49 Z2590 49),Z4766⟩,⟨⟨Z607,(R (R Z7400 u16 16) u80 80),Z607,Z607⟩,Z1867,(R u103 Z2823 103),Z5086⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z5364 u38 38) u102 102),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1095,(R (R Z7646 u24 24) u88 88),Z1095,Z1095⟩,Z2224,Z3320⟩,⟨⟨Z290,(R (R Z5703 u27 27) u91 91),Z290,Z290⟩,⟨Z1456,Z7840,Z1456,Z1456⟩,Z2435,Z3690⟩,⟨⟨Z496,Z6861,Z496,Z496⟩,(R (R Z1761 u97 97) u102 102),(R u60 Z2648 60),(R (R Z4838 u27 27) u91 91)⟩,⟨⟨(R (R Z747 u13 13) u16 16),(R (R (R (R Z7427 u16 16) u24 24) u80 80) u88 88),(R (R Z747 u13 13) u16 16),(R (R Z747 u13 13) u16 16)⟩,(R u103 Z2016 103),(R u128 Z2883 128),Z5125⟩⟩,⟨⟨⟨(R u65 Z129 65),Z5454,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1148,(R (R Z7664 u24 24) u88 88),Z1148,Z1148⟩,(R u60 Z2250 60),Z3413⟩,⟨⟨Z332,(R (R Z6752 u24 24) u88 88),Z332,Z332⟩,(R u29 Z1501 29),(R u113 Z2508 113),Z3813⟩,⟨⟨(R Z533 u27 27),Z6984,(R Z533 u27 27),(R Z533 u27 27)⟩,Z1823,(R u113 Z2713 113),(R (R Z4928 u38 38) u102 102)⟩,⟨⟨Z924,(R (R Z7446 u16 16) u80 80),Z924,Z924⟩,(R (R Z2053 u38 38) u39 39),(R u106 Z2989 106),Z5194⟩⟩,⟨⟨⟨Z179,(R (R Z5533 u38 38) u102 102),Z179,Z179⟩,⟨Z1307,Z7715,Z1307,Z1307⟩,(R Z2293 u124 124),Z3489⟩,⟨⟨(R Z375 u16 16),Z6799,(R Z375 u16 16),(R Z375 u16 16)⟩,(R u93 Z1533 93),(R u113 Z2550 113),Z3879⟩,⟨⟨Z567,(R (R Z7227 u24 24) u88 88),Z567,Z567⟩,Z1845,Z2775,(R (R Z4996 u27 27) u91 91)⟩,⟨⟨(R (R Z988 u81 81) u91 91),(R (R Z7469 u16 16) u80 80),(R (R Z988 u81 81) u91 91),(R (R Z988 u81 81) u91 91)⟩,(R u109 Z2128 109),(R u60 Z3056 60),(R (R Z5238 u38 38) u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R (R (R (R Z5249 u27 27) u38 38) u91 91) u102 102),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z997,(R (R Z7476 u16 16) u80 80),Z997,Z997⟩,(R u106 Z2171 106),(R u60 Z3067 60)⟩,⟨⟨Z184,(R (R Z5587 u27 27) u91 91),Z184,Z184⟩,⟨Z1329,Z7730,Z1329,Z1329⟩,(R u109 Z2315 109),Z3500⟩,⟨⟨Z392,(R (R Z6818 u24 24) u88 88),Z392,Z392⟩,(R u29 Z1555 29),(R u113 Z2555 113),Z3885⟩,⟨⟨Z581,(R (R Z7299 u16 16) u80 80),Z581,Z581⟩,Z1853,(R Z2785 u102 102),(R (R Z5027 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5327,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1037 u88 88),Z7597,(R Z1037 u88 88),(R Z1037 u88 88)⟩,(R u106 Z2188 106),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩,⟨⟨(R Z244 u77 77),(R (R Z5661 u27 27) u91 91),(R Z244 u77 77),(R Z244 u77 77)⟩,⟨Z1413,Z7773,Z1413,Z1413⟩,(R u63 (R u45 Z2385 45) 63),Z3617⟩,⟨⟨Z465,Z6846,Z465,Z465⟩,(R (R (R Z1632 u16 16) u24 24) u64 64),(R u113 Z2605 113),(R (R Z4787 u27 27) u91 91)⟩,⟨⟨Z615,(R (R Z7405 u16 16) u80 80),Z615,Z615⟩,(R u109 (R u103 Z1911 103) 109),Z2841,(R (R Z5093 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z5419 u27 27) u91 91),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1127,(R (R Z7652 u24 24) u88 88),Z1127,Z1127⟩,Z2232,Z3333⟩,⟨⟨(R Z298 u102 102),(R (R Z5723 u38 38) u102 102),(R Z298 u102 102),(R Z298 u102 102)⟩,(R Z1465 u124 124),(R (R Z2461 u16 16) u64 64),Z3759⟩,⟨⟨(R u106 Z501 106),(R (R Z6889 u24 24) u88 88),(R u106 Z501 106),(R u106 Z501 106)⟩,(R u103 Z1796 103),Z2666,(R (R Z4845 u27 27) u91 91)⟩,⟨⟨(R (R Z773 u77 77) u80 80),(R (R (R (R Z7432 u16 16) u24 24) u80 80) u88 88),(R (R Z773 u77 77) u80 80),(R (R Z773 u77 77) u80 80)⟩,(R u103 Z2024 103),(R u113 Z2934 113),(R (R Z5136 u27 27) u91 91)⟩⟩,⟨⟨⟨Z160,(R (R Z5475 u38 38) u102 102),Z160,Z160⟩,⟨(R Z1195 u88 88),(R (R Z7670 u24 24) u88 88),(R Z1195 u88 88),(R Z1195 u88 88)⟩,(R u60 Z2262 60),Z3434⟩,⟨⟨(R u103 Z341 103),(R (R Z6780 u16 16) u80 80),(R u103 Z341 103),(R u103 Z341 103)⟩,(R u29 Z1506 29),Z2522,Z3854⟩,⟨⟨Z545,(R (R Z7075 u16 16) u80 80),Z545,Z545⟩,Z1828,Z2734,(R (R Z4954 u27 27) u91 91)⟩,⟨⟨(R Z932 u81 81),(R (R Z7454 u16 16) u80 80),(R Z932 u81 81),(R Z932 u81 81)⟩,(R u103 Z2065 103),Z2999,(R (R Z5199 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z5258,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1004,Z7494,Z1004,Z1004⟩,(R u106 Z2175 106),(R (R u60 Z3077 60) u64 64)⟩,⟨⟨Z188,(R (R Z5596 u27 27) u91 91),Z188,Z188⟩,⟨Z1341,Z7736,Z1341,Z1341⟩,(R (R u109 (R Z2328 u77 77) 109) u125 125),Z3531⟩,⟨⟨(R (R Z403 u80 80) u88 88),(R (R Z6822 u24 24) u88 88),(R (R Z403 u80 80) u88 88),(R (R Z403 u80 80) u88 88)⟩,(R u63 (R u29 Z1568 29) 63),Z2574,(R (R Z4742 u38 38) u102 102)⟩,⟨⟨Z593,(R (R Z7305 u16 16) u80 80),Z593,Z593⟩,Z1858,(R u63 Z2802 63),(R (R Z5061 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5341,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u29 Z1044 29),(R (R Z7637 u24 24) u88 88),(R u29 Z1044 29),(R u29 Z1044 29)⟩,Z2199,(R u128 Z3310 128)⟩,⟨⟨Z264,(R (R (R (R Z5674 u27 27) u38 38) u91 91) u102 102),Z264,Z264⟩,⟨(R u60 Z1429 60),Z7785,(R u60 Z1429 60),(R u60 Z1429 60)⟩,(R u63 (R u45 Z2398 45) 63),Z3633⟩,⟨⟨(R Z483 u42 42),Z6851,(R Z483 u42 42),(R Z483 u42 42)⟩,(R (R (R Z1734 u33 33) u38 38) u42 42),(R u113 Z2615 113),(R (R Z4804 u38 38) u102 102)⟩,⟨⟨(R (R Z695 u13 13) u16 16),(R (R Z7415 u16 16) u80 80),(R (R Z695 u13 13) u16 16),(R (R Z695 u13 13) u16 16)⟩,(R u103 Z2007 103),(R u128 Z2868 128),(R (R Z5106 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z5432,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1140,(R (R Z7656 u24 24) u88 88),Z1140,Z1140⟩,Z2238,Z3359⟩,⟨⟨Z314,(R (R Z5759 u38 38) u102 102),Z314,Z314⟩,(R u93 Z1484 93),(R u128 Z2475 128),Z3763⟩,⟨⟨(R u106 Z505 106),(R (R Z6938 u16 16) u80 80),(R u106 Z505 106),(R u106 Z505 106)⟩,(R u103 Z1809 103),(R Z2675 u124 124),(R (R Z4859 u38 38) u102 102)⟩,⟨⟨(R Z906 u17 17),(R (R Z7437 u16 16) u80 80),(R Z906 u17 17),(R Z906 u17 17)⟩,(R u103 Z2028 103),(R u60 Z2950 60),Z5153⟩⟩,⟨⟨⟨Z172,(R (R Z5509 u27 27) u91 91),Z172,Z172⟩,⟨(R Z1199 u88 88),(R (R Z7676 u24 24) u88 88),(R Z1199 u88 88),(R Z1199 u88 88)⟩,Z2273,Z3458⟩,⟨⟨(R u103 Z346 103),(R (R Z6784 u16 16) u80 80),(R u103 Z346 103),(R u103 Z346 103)⟩,(R u29 Z1510 29),(R u49 Z2526 49),Z3868⟩,⟨⟨(R Z559 u91 91),(R (R Z7173 u16 16) u80 80),(R Z559 u91 91),(R Z559 u91 91)⟩,Z1832,(R Z2755 u38 38),(R (R Z4970 u38 38) u102 102)⟩,⟨⟨(R (R Z960 u17 17) u27 27),(R (R Z7459 u16 16) u80 80),(R (R Z960 u17 17) u27 27),(R (R Z960 u17 17) u27 27)⟩,(R Z2082 u102 102),(R (R Z3046 u124 124) u127 127),Z5211⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R (R Z5268 u38 38) u102 102),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1023,Z7555,Z1023,Z1023⟩,(R u106 Z2179 106),(R (R Z3180 u61 61) u64 64)⟩,⟨⟨Z192,(R (R Z5608 u38 38) u102 102),Z192,Z192⟩,⟨Z1348,Z7743,Z1348,Z1348⟩,(R u45 Z2339 45),Z3589⟩,⟨⟨(R u1 Z420 1),(R (R Z6826 u24 24) u88 88),(R u1 Z420 1),(R u1 Z420 1)⟩,(R u93 Z1593 93),(R u49 Z2586 49),(R (R Z4756 u27 27) u91 91)⟩,⟨⟨Z601,Z7365,Z601,Z601⟩,Z1864,Z2817,Z5071⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5357 u27 27) u91 91),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u93 Z1082 93),(R (R Z7643 u24 24) u88 88),(R u93 Z1082 93),(R u93 Z1082 93)⟩,Z2220,(R u128 (R (R Z3315 u124 124) u127 127) 128)⟩,⟨⟨Z284,(R (R Z5693 u27 27) u91 91),Z284,Z284⟩,⟨Z1450,Z7821,Z1450,Z1450⟩,(R u109 (R u103 Z2419 103) 109),Z3644⟩,⟨⟨Z491,Z6857,Z491,Z491⟩,(R u106 Z1752 106),Z2628,(R (R Z4826 u27 27) u91 91)⟩,⟨⟨(R (R Z721 u77 77) u80 80),(R (R (R (R Z7424 u16 16) u24 24) u80 80) u88 88),(R (R Z721 u77 77) u80 80),(R (R Z721 u77 77) u80 80)⟩,(R u103 Z2012 103),(R u128 Z2877 128),Z5117⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R (R (R Z5445 u27 27) u38 38) u91 91) u102 102),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1145 u88 88),(R (R Z7661 u24 24) u88 88),(R Z1145 u88 88),(R Z1145 u88 88)⟩,Z2242,Z3395⟩,⟨⟨Z329,(R (R Z6719 u24 24) u88 88),Z329,Z329⟩,(R u93 Z1490 93),(R u49 (R (R Z2505 u17 17) u33 33) 49),Z3774⟩,⟨⟨Z517,(R (R Z6974 u24 24) u88 88),Z517,Z517⟩,Z1820,(R Z2680 u124 124),(R (R Z4909 u27 27) u91 91)⟩,⟨⟨Z921,(R (R Z7441 u16 16) u80 80),Z921,Z921⟩,Z2048,(R u106 Z2978 106),(R (R Z5163 u38 38) u102 102)⟩⟩,⟨⟨⟨Z176,(R (R Z5526 u27 27) u91 91),Z176,Z176⟩,⟨(R u93 Z1287 93),Z7702,(R u93 Z1287 93),(R u93 Z1287 93)⟩,(R u106 Z2281 106),Z3465⟩,⟨⟨Z357,(R (R Z6788 u16 16) u80 80),Z357,Z357⟩,(R u93 Z1530 93),(R u49 Z2531 49),Z3876⟩,⟨⟨(R Z563 u91 91),(R (R Z7195 u16 16) u80 80),(R Z563 u91 91),(R Z563 u91 91)⟩,Z1836,Z2769,(R (R Z4982 u38 38) u102 102)⟩,⟨⟨(R (R Z984 u81 81) u91 91),(R (R Z7464 u16 16) u80 80),(R (R Z984 u81 81) u91 91),(R (R Z984 u81 81) u91 91)⟩,(R u109 (R u106 Z2116 106) 109),(R (R (R Z3050 u91 91) u124 124) u127 127),(R (R Z5226 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),(R (R Z5283 u38 38) u102 102),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1030,(R (R Z7571 u24 24) u88 88),Z1030,Z1030⟩,(R u106 Z2184 106),(R u128 Z3198 128)⟩,⟨⟨(R u65 Z226 65),Z5639,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1356,Z7757,Z1356,Z1356⟩,(R u109 (R u106 Z2361 106) 109),Z3613⟩,⟨⟨(R u65 Z446 65),Z6841,(R u65 Z446 65),(R u65 Z446 65)⟩,(R (R Z1628 u24 24) u64 64),(R u49 Z2591 49),(R (R Z4772 u27 27) u91 91)⟩,⟨⟨Z611,(R (R Z7401 u16 16) u80 80),Z611,Z611⟩,Z1868,(R u103 Z2829 103),Z5088⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z5373 u38 38) u102 102),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1114,(R (R Z7647 u24 24) u88 88),Z1114,Z1114⟩,Z2225,Z3321⟩,⟨⟨Z294,(R (R Z5708 u38 38) u102 102),Z294,Z294⟩,(R (R Z1461 u91 91) u124 124),(R Z2456 u64 64),Z3706⟩,⟨⟨Z497,Z6863,Z497,Z497⟩,Z1765,Z2651,(R (R Z4839 u27 27) u91 91)⟩,⟨⟨(R (R Z748 u13 13) u16 16),(R (R (R (R Z7428 u16 16) u24 24) u80 80) u88 88),(R (R Z748 u13 13) u16 16),(R (R Z748 u13 13) u16 16)⟩,(R u103 Z2019 103),(R Z2889 u88 88),(R (R Z5127 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z5455 u38 38) u102 102),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1164,(R (R Z7665 u24 24) u88 88),Z1164,Z1164⟩,Z2251,Z3417⟩,⟨⟨(R u103 Z333 103),(R (R Z6764 u16 16) u80 80),(R u103 Z333 103),(R u103 Z333 103)⟩,(R u29 Z1502 29),(R u113 Z2511 113),Z3820⟩,⟨⟨(R Z536 u27 27),Z7013,(R Z536 u27 27),(R Z536 u27 27)⟩,Z1824,(R u113 Z2714 113),Z4939⟩,⟨⟨Z926,(R (R Z7447 u16 16) u80 80),Z926,Z926⟩,(R u103 Z2061 103),Z2990,Z5195⟩⟩,⟨⟨⟨Z180,(R (R Z5542 u38 38) u102 102),Z180,Z180⟩,⟨Z1316,Z7716,Z1316,Z1316⟩,(R u45 Z2297 45),Z3491⟩,⟨⟨(R (R Z377 u16 16) u24 24),(R (R Z6806 u24 24) u88 88),(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,(R u93 Z1534 93),(R u113 Z2551 113),Z3880⟩,⟨⟨Z569,(R (R Z7231 u24 24) u88 88),Z569,Z569⟩,Z1846,Z2778,(R (R Z5003 u38 38) u102 102)⟩,⟨⟨Z989,(R (R Z7470 u16 16) u80 80),Z989,Z989⟩,(R u106 Z2164 106),(R u60 Z3060 60),Z5241⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20471 ok20471)
