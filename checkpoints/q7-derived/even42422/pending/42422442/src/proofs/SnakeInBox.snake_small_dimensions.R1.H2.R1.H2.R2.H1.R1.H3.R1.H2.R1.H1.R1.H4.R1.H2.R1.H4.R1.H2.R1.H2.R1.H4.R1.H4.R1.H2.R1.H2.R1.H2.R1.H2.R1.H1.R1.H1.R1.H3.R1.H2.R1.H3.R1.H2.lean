import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1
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
private def s22667 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 107215269298240) (lf 57349) (lf 57349)) (node (lf 8486285992611741450374) (lf 7896071250339426730030) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 57729259986953) (lf 1130538759554515012) (lf 57729259986953) (lf 57729259986953)) (lf 3547567)) (node (node (lf 79791760533807327459983364) (lf 105559559241744) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 1062952877763625100) (lf 85221278351368) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1728715) (lf 8560117987306438590472) (lf 1728715) (lf 1728715)) (lf 3350935)) (node (node (lf 12013723795) (lf 85767544553500) (lf 12013723795) (lf 12013723795)) (node (lf 65424767508503) (lf 738675560972320788) (lf 65424767508503) (lf 65424767508503)) (node (lf 16443547845) (lf 101166210285606) (lf 16443547845) (lf 16443547845)) (lf 3441021)) (node (node (lf 237595) (lf 6641611585233067819048) (lf 237595) (lf 237595)) (node (lf 499757) (lf 891802896575283236) (lf 499757) (lf 499757)) (node (lf 2105577) (lf 1044925280483147812) (lf 2105577) (lf 2105577)) (lf 89620801306654))) (node (node (node (lf 7158066364012550996100) (lf 756688302966505488) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 57727649128485) (lf 864790090944610356) (lf 57727649128485) (lf 57727649128485)) (node (lf 1630351) (lf 138004682965102) (lf 1630351) (lf 1630351)) (lf 3522833)) (node (node (lf 80396297311661228071944203) (lf 774702703892070424) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 855780147877691534) (lf 140754333794312) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1810588) (lf 17181016076) (lf 1810588) (lf 1810588)) (lf 3260743)) (node (node (lf 86321931657349) (lf 6420223629252828135454) (lf 86321931657349) (lf 86321931657349)) (node (lf 3825655849) (lf 10403102742) (lf 3825655849) (lf 3825655849)) (node (lf 15638257863) (lf 2097200) (lf 15638257863) (lf 15638257863)) (lf 95668450738192)) (node (node (lf 10551816850382935736334) (lf 92364614467624) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 4228243487) (lf 1044926383417786406) (lf 4228243487) (lf 4228243487)) (node (lf 7852433461) (lf 140748628820006) (lf 7852433461) (lf 7852433461)) (lf 107213658783784))) (node (node (node (lf 10000375941) (lf 86865042718736) (lf 10000375941) (lf 10000375941)) (node (lf 128105521160357) (lf 6443073590) (lf 128105521160357) (lf 128105521160357)) (node (lf 122610110881991) (lf 1130538762775740532) (lf 122610110881991) (lf 122610110881991)) (lf 3473695)) (node (node (lf 774704907278172292) (lf 83568521445400) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 11215908654132681343016) (lf 118757658820620) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 843843) (lf 828740400520232974) (lf 843843) (lf 843843)) (lf 3473761)) (node (node (lf 87421443301523) (lf 783713202218582046) (lf 87421443301523) (lf 87421443301523)) (node (lf 516157) (lf 11007123492) (lf 516157) (lf 516157)) (node (lf 7315742763) (lf 127556637229126) (lf 7315742763) (lf 7315742763)) (lf 810731500307120152)) (node (node (lf 1351717) (lf 810742496027377708) (lf 1351717) (lf 1351717)) (node (lf 106115624304824) (lf 127553751547952) (lf 106115624304824) (lf 106115624304824)) (node (lf 16577872086) (lf 129756868476976) (lf 16577872086) (lf 16577872086)) (lf 107214061092910))) (node (node (node (lf 4765048839) (lf 94564442800144) (lf 4765048839) (lf 4765048839)) (node (lf 59926672416811) (lf 117653516222540) (lf 59926672416811) (lf 59926672416811)) (node (lf 14564376728) (lf 135249057988616) (lf 14564376728) (lf 14564376728)) (lf 3391789)) (node (node (lf 10671480967) (lf 756690504405811228) (lf 10671480967) (lf 10671480967)) (node (lf 93091568025198314593337364) (lf 747682759824424974) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 7315726437) (lf 127553416003606) (lf 7315726437) (lf 7315726437)) (lf 3342701)) (node (node (lf 1261038683667218452) (lf 864777996316704798) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 1466539) (lf 15570526312) (lf 1466539) (lf 1466539)) (node (lf 1648378493627318318) (lf 135255768875116) (lf 1648378493627318318) (lf 1648378493627318318)) (lf 85766403702812)) (node (node (lf 8412490009117514285188) (lf 94563637755948) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 97926681115943859833552900) (lf 1071957876786708536) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1711431637323710524) (lf 140753059381352) (lf 1711431637323710524) (lf 1711431637323710524)) (lf 98966986031156)))) (node (node (node (node (lf 1204357) (lf 13086851144) (lf 1204357) (lf 1204357)) (node (lf 26940786663461) (lf 963865983540887598) (lf 26940786663461) (lf 26940786663461)) (node (lf 1925323) (lf 1044943975603830854) (lf 1925323) (lf 1925323)) (lf 3260681)) (node (node (lf 79791760605869320014209028) (lf 6443073552) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 61026184060971) (lf 1130511267736879112) (lf 61026184060971) (lf 61026184060971)) (node (lf 1663131) (lf 140751984984072) (lf 1663131) (lf 1663131)) (lf 3473729)) (node (node (lf 15944596496403) (lf 864776895999770652) (lf 15944596496403) (lf 15944596496403)) (node (lf 65424633159703) (lf 137998641790996) (lf 65424633159703) (lf 65424633159703)) (node (lf 7449944167) (lf 130853024677926) (lf 7449944167) (lf 7449944167)) (lf 3359103)) (node (node (lf 1302683) (lf 7895990182247599030312) (lf 1302683) (lf 1302683)) (node (lf 12953559197) (lf 1062939682415673380) (lf 12953559197) (lf 12953559197)) (node (lf 7986896979) (lf 9002839860469435924516) (lf 7986896979) (lf 7986896979)) (lf 86867056287774))) (node (node (node (lf 2483101701) (lf 711654505045000208) (lf 2483101701) (lf 2483101701)) (node (lf 31339370061833) (lf 98962489573428) (lf 31339370061833) (lf 31339370061833)) (node (lf 5704933395) (lf 1130533264412213352) (lf 5704933395) (lf 5704933395)) (lf 3408153)) (node (node (lf 7453250302387237781643) (lf 783709903683698712) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1071961176664227982) (lf 698140415009931276) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 778327) (lf 82472901722126) (lf 778327) (lf 778327)) (lf 3457357)) (node (node (lf 6641530511650192507012) (lf 7895963155152276619294) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 3825639449) (lf 137998776008726) (lf 3825639449) (lf 3825639449)) (node (lf 16040911015) (lf 127555697705016) (lf 16040911015) (lf 16040911015)) (lf 10939367440)) (node (node (lf 855771350710796430) (lf 963862685006069800) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 12953575583) (lf 1071947981182058534) (lf 12953575583) (lf 12953575583)) (node (lf 16443654324) (lf 1108004266729979942) (lf 16443654324) (lf 16443654324)) (lf 810742501865848876))) (node (node (node (lf 13221666949) (lf 774711497837576208) (lf 13221666949) (lf 13221666949)) (node (lf 1044936279962468516) (lf 105558754000960) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 118211661586583) (lf 78074452492296) (lf 118211661586583) (lf 118211661586583)) (lf 3195173)) (node (node (lf 774704907278172292) (lf 83569326784536) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 3691421747) (lf 1130533258238197772) (lf 3691421747) (lf 3691421747)) (node (lf 1990885) (lf 140751985033230) (lf 1990885) (lf 1990885)) (lf 3162467)) (node (node (lf 118207768879239) (lf 810734799982854174) (lf 118207768879239) (lf 118207768879239)) (node (lf 516123) (lf 1269808) (lf 516123) (lf 516123)) (node (lf 7315742797) (lf 15571026024) (lf 7315742797) (lf 7315742797)) (lf 83567984271384)) (node (node (lf 88255274378863047984037892) (lf 864785690750533676) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 565315) (lf 130852286480432) (lf 565315) (lf 565315)) (node (lf 7986913385) (lf 140753058463792) (lf 7986913385) (lf 7986913385)) (lf 95668450983982))) (node (node (node (lf 13355786375) (lf 95662343831568) (lf 13355786375) (lf 13355786375)) (node (lf 59926403915789) (lf 698134917183275016) (lf 59926403915789) (lf 59926403915789)) (node (lf 778323) (lf 8560027915313891016712) (lf 778323) (lf 778323)) (lf 3178801)) (node (node (lf 9346855575561) (lf 774704902646890524) (lf 9346855575561) (lf 9346855575561)) (node (lf 134702591025317) (lf 882790748645785614) (lf 134702591025317) (lf 134702591025317)) (node (lf 7852630117) (lf 9076545764274534137878) (lf 7852630117) (lf 7852630117)) (lf 3285391)) (node (node (lf 119307280507029) (lf 86867861667870) (lf 119307280507029) (lf 119307280507029)) (node (lf 2056363) (lf 15973179502) (lf 2056363) (lf 2056363)) (node (lf 16040911023) (lf 135256305746036) (lf 16040911023) (lf 16040911023)) (lf 85767544397852)) (node (node (lf 30239724216359) (lf 94564443127852) (lf 30239724216359) (lf 30239724216359)) (node (lf 125357547602052) (lf 140754334187576) (lf 125357547602052) (lf 125357547602052)) (node (lf 210014103650366) (lf 1153056760912593012) (lf 210014103650366) (lf 210014103650366)) (lf 13086818358)))) (node (node (node (node (lf 1204359) (lf 5637767203) (lf 1204359) (lf 1204359)) (node (lf 31339370061863) (lf 963865984212058158) (lf 31339370061863) (lf 31339370061863)) (node (lf 12249052438445024641036) (lf 1071965573368102982) (lf 12249052438445024641036) (lf 12249052438445024641036)) (lf 3195149)) (node (node (lf 83572078723204) (lf 702645111196188696) (lf 83572078723204) (lf 83572078723204)) (node (lf 25841409253391) (lf 1044920334828765192) (lf 25841409253391) (lf 25841409253391)) (node (lf 6510321741) (lf 91268860657676) (lf 6510321741) (lf 6510321741)) (lf 3178821)) (node (node (lf 46732801155093) (lf 85767544700956) (lf 46732801155093) (lf 46732801155093)) (node (lf 93696104730989123407757334) (lf 138003206012948) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 7986864231) (lf 12348489776) (lf 7986864231) (lf 7986864231)) (lf 3473791)) (node (node (lf 10478020865789331144716) (lf 92364077449256) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 1564735) (lf 91269867372582) (lf 1564735) (lf 1564735)) (node (lf 16309182643) (lf 9076897052742051069988) (lf 16309182643) (lf 16309182643)) (lf 878296496611885096))) (node (node (node (lf 4630618117) (lf 85766739034128) (lf 4630618117) (lf 4630618117)) (node (lf 89464347826477860678582280) (lf 105557948629046) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 64327135043605) (lf 1130538761970434152) (lf 64327135043605) (lf 64327135043605)) (lf 3391773)) (node (node (lf 24740957921293) (lf 810731502253277208) (lf 24740957921293) (lf 24740957921293)) (node (lf 26941189365777) (lf 1130493675819008012) (lf 26941189365777) (lf 26941189365777)) (node (lf 14967038111) (lf 101164599672846) (lf 14967038111) (lf 14967038111)) (lf 3490135)) (node (node (lf 810733705035423876) (lf 774706000950558750) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 106115288703145) (lf 1130512368188047382) (lf 106115288703145) (lf 106115288703145)) (node (lf 9076870068535266164902) (lf 135252279214136) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 10939531280)) (node (node (lf 8191210140077751713934) (lf 783720896786710572) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 35738356228145) (lf 140754334040102) (lf 35738356228145) (lf 35738356228145)) (node (lf 2023543) (lf 1153055656166457382) (lf 2023543) (lf 2023543)) (lf 107213927022636))) (node (node (node (lf 1543577607) (lf 92363808899088) (lf 1543577607) (lf 1543577607)) (node (lf 1400875) (lf 963875879145537600) (lf 1400875) (lf 1400875)) (node (lf 8191327264458147414166) (lf 91268592222216) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3162407)) (node (node (lf 25839664226315) (lf 6198817663272125448220) (lf 25839664226315) (lf 25839664226315)) (node (lf 1089970077883973778) (lf 1107970729880502284) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 1892547) (lf 129752305074196) (lf 1892547) (lf 1892547)) (lf 3178857)) (node (node (lf 7895918115861830975622) (lf 86866519310366) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1548467) (lf 13154607172) (lf 1548467) (lf 1548467)) (node (lf 7315497005) (lf 16510550134) (lf 7315497005) (lf 7315497005)) (lf 756694358065217564)) (node (node (lf 125905692598437) (lf 963864884029079596) (lf 125905692598437) (lf 125905692598437)) (node (lf 1614019) (lf 17181925424) (lf 1614019) (lf 1614019)) (node (lf 1693418338862825528) (lf 9076897063737167347768) (lf 1693418338862825528) (lf 1693418338862825528)) (lf 107214061436974))) (node (node (node (lf 11208417415) (lf 98962489376784) (lf 11208417415) (lf 11208417415)) (node (lf 95119232770189) (lf 1130484879457419272) (lf 95119232770189) (lf 95119232770189)) (node (lf 1827037) (lf 972868788104249352) (lf 1827037) (lf 1827037)) (lf 3424565)) (node (node (lf 10035244958226898321416) (lf 7084333436405832597532) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 9002857885867424759972) (lf 1044920335231418382) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 7852564517) (lf 11006246948) (lf 7852564517) (lf 7852564517)) (lf 3252619)) (node (node (lf 101715094446217) (lf 6420241649148895789096) (lf 101715094446217) (lf 101715094446217)) (node (lf 4362575925) (lf 2097179) (lf 4362575925) (lf 4362575925)) (node (lf 17248936173) (lf 6789149506826970382372) (lf 17248936173) (lf 17248936173)) (lf 963877533110681628)) (node (node (lf 88859811120682653817520134) (lf 7896017207143898185774) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 98531217821732469624815622) (lf 138003206406212) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 3187075) (lf 6442893347)))) (node (node (node (node (lf 1335435) (lf 117653516222531) (lf 1335435) (lf 1335435)) (node (lf 57728185999399) (lf 98962489393204) (lf 57728185999399) (lf 57728185999399)) (node (lf 1663175) (lf 140754334302278) (lf 1663175) (lf 1663175)) (lf 3244303)) (node (node (lf 92369178402948) (lf 7895918115857467949080) (lf 92369178402948) (lf 92369178402948)) (node (lf 91276186993368266130636814) (lf 1071941932593037320) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 6241820701) (lf 127552744914956) (lf 6241820701) (lf 6241820701)) (lf 3293509)) (node (node (lf 83418980840614172431630340) (lf 963856087936303132) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 3825655861) (lf 1071941933398343700) (lf 3825655861) (lf 3825655861)) (node (lf 7986798631) (lf 15838576688) (lf 7986798631) (lf 7986798631)) (lf 89620801110032)) (node (node (lf 990895282651873428) (lf 864783492532666408) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 532543) (lf 1130511269750145062) (lf 532543) (lf 532543)) (node (lf 7852679253) (lf 118758396264486) (lf 7852679253) (lf 7852679253)) (lf 107213658439720))) (node (node (node (lf 9463472261) (lf 756691601501437968) (lf 9463472261) (lf 9463472261)) (node (lf 101716168335497) (lf 105559559241782) (lf 101716168335497) (lf 101716168335497)) (node (lf 1761367) (lf 1130537662727225452) (lf 1761367) (lf 1761367)) (lf 3522845)) (node (node (lf 80999653353768227677749252) (lf 83569326604312) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 35737416605737) (lf 1130504670935449612) (lf 35737416605737) (lf 35737416605737)) (node (lf 193520556818524) (lf 130851414065166) (lf 193520556818524) (lf 193520556818524)) (lf 3318163)) (node (node (lf 30238650327059) (lf 7895981169550786134046) (lf 30238650327059) (lf 30238650327059)) (node (lf 105565532881064) (lf 1130533258909286422) (lf 105565532881064) (lf 105565532881064)) (node (lf 15638257833) (lf 127556503011396) (lf 15638257833) (lf 15638257833)) (lf 756694357796782104)) (node (node (lf 1351843) (lf 7895990184446622285868) (lf 1351843) (lf 1351843)) (node (lf 1441187619047669808) (lf 138001863180336) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 7986667575) (lf 140749836845104) (lf 7986667575) (lf 7986667575)) (lf 94564442800163))) (node (node (node (lf 2617368583) (lf 94561624227856) (lf 2617368583) (lf 2617368583)) (node (lf 11611234443) (lf 963875879816708160) (lf 11611234443) (lf 11611234443)) (node (lf 9076798001593970114710) (lf 108860778528776) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3309863)) (node (node (lf 9961448974183116652550) (lf 7895918118056491204636) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 64325255864357) (lf 1130485979371716622) (lf 64325255864357) (lf 64325255864357)) (node (lf 1925283) (lf 140747420860436) (lf 1925283) (lf 1925283)) (lf 3178861)) (node (node (lf 31337759301653) (lf 864777994706092062) (lf 31337759301653) (lf 31337759301653)) (node (lf 1564851) (lf 16845946950) (lf 1564851) (lf 1564851)) (node (lf 130307833233580) (lf 134155988795496) (lf 130307833233580) (lf 130307833233580)) (lf 878297595318222876)) (node (node (lf 125906229502117) (lf 7896071249239915102252) (lf 125906229502117) (lf 125906229502117)) (node (lf 1613893) (lf 138003206307896) (lf 1613893) (lf 1613893)) (node (lf 208914994790492) (lf 140751985475652) (lf 208914994790492) (lf 208914994790492)) (lf 98966985867316))) (node (node (node (lf 22541666230281) (lf 5637586960) (lf 22541666230281) (lf 22541666230281)) (node (lf 846771849111306380) (lf 738675560167014408) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1810587) (lf 118756382998536) (lf 1810587) (lf 1810587)) (lf 3277113)) (node (node (lf 1225005488064790536) (lf 7896017197248293535772) (lf 1225005488064790536) (lf 1225005488064790536)) (node (lf 9002857885867424645268) (lf 1130534357884059662) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 15638241445) (lf 134151425392676) (lf 15638241445) (lf 15638241445)) (lf 3219847)) (node (node (lf 828746454143238280) (lf 774711499985092648) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 4094074925) (lf 90170355744804) (lf 4094074925) (lf 4094074925)) (node (lf 2105583) (lf 9002758795676143108132) (lf 2105583) (lf 2105583)) (lf 756694358199435294)) (node (node (lf 127004935774343) (lf 963865983540707374) (lf 127004935774343) (lf 127004935774343)) (node (lf 127008023044231) (lf 1130533261996294212) (lf 127008023044231) (lf 127008023044231)) (lf 3293443) (lf 105564055633984))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 963875879145439267) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1035920284480454790) (lf 864786792409727022) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 57729259970569) (lf 140750642962500) (lf 57729259970569) (lf 57729259970569)) (lf 3178761)) (node (node (lf 79791760605864921497911300) (lf 5100863504) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1433647) (lf 137997836484616) (lf 1433647) (lf 1433647)) (node (lf 2056403) (lf 972885280778911752) (lf 2056403) (lf 2056403)) (lf 3375425)) (node (node (lf 14161207443) (lf 963856087936057372) (lf 14161207443) (lf 14161207443)) (node (lf 30239992635415) (lf 747682760227078164) (lf 30239992635415) (lf 30239992635415)) (node (lf 16443547813) (lf 14496874534) (lf 16443547813) (lf 16443547813)) (lf 3473789)) (node (node (lf 253979) (lf 783718697763455016) (lf 253979) (lf 253979)) (node (lf 499741) (lf 1130512369127571492) (lf 499741) (lf 499741)) (node (lf 140753462198504) (lf 1098968476816900132) (lf 140753462198504) (lf 140753462198504)) (lf 864780749256523806))) (node (node (node (lf 1089541) (lf 783709901133381648) (lf 1089541) (lf 1089541)) (node (lf 31338833158153) (lf 98961684234292) (lf 31338833158153) (lf 31338833158153)) (node (lf 1958031) (lf 138005085618292) (lf 1958031) (lf 1958031)) (lf 3277077)) (node (node (lf 9597722763) (lf 7895981166252251250712) (lf 9597722763) (lf 9597722763)) (node (lf 1071961176664260774) (lf 698136016963354636) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 6510338135) (lf 9002749775282748817420) (lf 6510338135) (lf 6510338135)) (lf 3293511)) (node (node (lf 99516339658901) (lf 6641584558137745408030) (lf 99516339658901) (lf 99516339658901)) (node (lf 3825655833) (lf 16845553686) (lf 3825655833) (lf 3825655833)) (node (lf 15638257831) (lf 107764488110136) (lf 15638257831) (lf 15638257831)) (lf 98966985670672)) (node (node (lf 10551960982613777399830) (lf 92365419773992) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 516143) (lf 1130531060959739942) (lf 516143) (lf 516143)) (node (lf 7852433461) (lf 972878685722312742) (lf 7852433461) (lf 7852433461)) (lf 783720904101576748))) (node (node (node (lf 11074117765) (lf 864777994168942608) (lf 11074117765) (lf 11074117765)) (node (lf 128104447385737) (lf 6443139126) (lf 128104447385737) (lf 128104447385737)) (node (lf 135804250415303) (lf 140754334679156) (lf 135804250415303) (lf 135804250415303)) (lf 3490079)) (node (node (lf 85771370446980) (lf 83569326751768) (lf 85771370446980) (lf 85771370446980)) (node (lf 11215841098488869093392) (lf 1044920335097200652) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 843811) (lf 118756785651726) (lf 843811) (lf 843811)) (lf 3490145)) (node (node (lf 118207768879251) (lf 7895990176750040891422) (lf 118207768879251) (lf 118207768879251)) (node (lf 499739) (lf 16845668388) (lf 499739) (lf 499739)) (node (lf 16040960235) (lf 134153707094086) (lf 16040960235) (lf 16040960235)) (lf 83567380447256)) (node (node (lf 29140078370853) (lf 810742496564248620) (lf 29140078370853) (lf 29140078370853)) (node (lf 140750441922748) (lf 138004279394352) (lf 140750441922748) (lf 140750441922748)) (node (lf 135805928259798) (lf 130856380121136) (lf 135805928259798) (lf 135805928259798)) (lf 864786796906020910))) (node (node (node (lf 9597689991) (lf 810743593928343568) (lf 9597689991) (lf 9597689991)) (node (lf 26941055082509) (lf 6443139148) (lf 26941055082509) (lf 26941055082509)) (node (lf 1777816) (lf 17180983304) (lf 1777816) (lf 1777816)) (lf 3457325)) (node (node (lf 11745222791) (lf 756690505747988508) (lf 11745222791) (lf 11745222791)) (node (lf 93091568025196665124454420) (lf 1130494775464869902) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 7852597349) (lf 135249997512726) (lf 7852597349) (lf 7852597349)) (lf 3162479)) (node (node (lf 1261038683667218440) (lf 86867861635102) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 1466523) (lf 16846225512) (lf 1466523) (lf 1466523)) (node (lf 1958123) (lf 17181802604) (lf 1958123) (lf 1958123)) (lf 107212853133340)) (node (node (lf 8412526037914533249156) (lf 963864884029259820) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 15302435010) (lf 1130534360702631992) (lf 15302435010) (lf 15302435010)) (node (lf 7986864191) (lf 140753327816812) (lf 7986864191) (lf 7986864191)) (lf 98962489499700)))) (node (node (node (node (lf 1335429) (lf 5637734467) (lf 1335429) (lf 1335429)) (node (lf 31338833174565) (lf 95663954690094) (lf 31338833174565) (lf 31338833174565)) (node (lf 1663115) (lf 1130531063107223622) (lf 1663115) (lf 1663115)) (lf 3293449)) (node (node (lf 92919001325703) (lf 6443139088) (lf 92919001325703) (lf 92919001325703)) (node (lf 26941189316623) (lf 891797947497889800) (lf 26941189316623) (lf 26941189316623)) (node (lf 9224371956932425629850) (lf 9003056017858387312648) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3506497)) (node (node (lf 29139004465171) (lf 7896071240443822080028) (lf 29139004465171) (lf 29139004465171)) (node (lf 93694038668630720082395158) (lf 882790749048438804) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 7986815079) (lf 134151559610406) (lf 7986815079) (lf 7986815079)) (lf 3383707)) (node (node (lf 1269907) (lf 783718700582027304) (lf 1269907) (lf 1269907)) (node (lf 12685058221) (lf 1130533259848810532) (lf 12685058221) (lf 12685058221)) (node (lf 16577896691) (lf 1044953871812460580) (lf 16577896691) (lf 16577896691)) (lf 89620801650718))) (node (node (node (lf 4630585349) (lf 756690501989793808) (lf 4630585349) (lf 4630585349)) (node (lf 57728186064937) (lf 963869282075836468) (lf 57728186064937) (lf 57728186064937)) (node (lf 16309215443) (lf 1071984265065775208) (lf 16309215443) (lf 16309215443)) (lf 3424537)) (node (node (lf 1155085) (lf 7895990173451506008088) (lf 1155085) (lf 1155085)) (node (lf 8781505959233624260750) (lf 10403020812) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 6376054815) (lf 675618012652552206) (lf 6376054815) (lf 6376054815)) (lf 3391829)) (node (node (lf 702645114753925252) (lf 756691605259616286) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 4362543145) (lf 1130504671606538262) (lf 4362543145) (lf 4362543145)) (node (lf 16577781959) (lf 129754720993336) (lf 16577781959) (lf 16577781959)) (lf 13086851088)) (node (node (lf 999886538786652302) (lf 92365419872296) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 12819226783) (lf 1130534359494672422) (lf 12819226783) (lf 12819226783)) (node (lf 134706416615604) (lf 140751985229862) (lf 134706416615604) (lf 134706416615604)) (lf 810742495423397932))) (node (node (node (lf 13221798021) (lf 783718697226534928) (lf 13221798021) (lf 13221798021)) (node (lf 1044928033423917192) (lf 963875879145504832) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 135804116164759) (lf 639585917098639368) (lf 135804116164759) (lf 135804116164759)) (lf 3227941)) (node (node (lf 94568470126724) (lf 963853888913047576) (lf 94568470126724) (lf 94568470126724)) (node (lf 12148170899) (lf 1071941932861472780) (lf 12148170899) (lf 12148170899)) (node (lf 1876163) (lf 9932505108) (lf 1876163) (lf 1876163)) (lf 3195235)) (node (node (lf 118208171532435) (lf 810734800788160542) (lf 118208171532435) (lf 118208171532435)) (node (lf 417835) (lf 2056240) (lf 417835) (lf 417835)) (node (lf 7315742765) (lf 15839461484) (lf 7315742765) (lf 7315742765)) (lf 83567984533528)) (node (node (lf 88255274414891845003001860) (lf 94562832269356) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 581699) (lf 138004682096688) (lf 581699) (lf 581699)) (node (lf 7986913337) (lf 1108019656671526960) (lf 7986913337) (lf 7986913337)) (lf 107214061273134))) (node (node (node (lf 10134610055) (lf 95663149137936) (lf 10134610055) (lf 10134610055)) (node (lf 90671650296583557193433100) (lf 1130480481410842632) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 778315) (lf 9002749773083725561864) (lf 778315) (lf 778315)) (lf 3211569)) (node (node (lf 26939175854093) (lf 774704902915325980) (lf 26939175854093) (lf 26939175854093)) (node (lf 134702591025301) (lf 891797947900542990) (lf 134702591025301) (lf 134702591025301)) (node (lf 7315693637) (lf 1107967979624464406) (lf 7315693637) (lf 7315693637)) (lf 3309935)) (node (node (lf 101715094462601) (lf 963857187447930910) (lf 101715094462601) (lf 101715094462601)) (node (lf 2056347) (lf 16846274670) (lf 2056347) (lf 2056347)) (node (lf 1958063) (lf 17181868148) (lf 1958063) (lf 1958063)) (lf 89620667334684)) (node (node (lf 88858040197222780681601030) (lf 963864884700430380) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 125357547602052) (lf 891820488761327684) (lf 125357547602052) (lf 125357547602052)) (lf 1720439936224313406) (lf 5100716067)))) (node (node (node (node (lf 1335431) (lf 10939433036) (lf 1335431) (lf 1335431)) (node (lf 26940786663433) (lf 864790088797044788) (lf 26940786663433) (lf 26940786663433)) (node (lf 12249124496039062568972) (lf 1130534361642156102) (lf 12249124496039062568972) (lf 12249124496039062568972)) (lf 3244301)) (node (node (lf 92368171745412) (lf 6346391613663047041048) (lf 92368171745412) (lf 92368171745412)) (node (lf 61026049810471) (lf 1130531058946473992) (lf 61026049810471) (lf 61026049810471)) (node (lf 794717) (lf 9395634188) (lf 794717) (lf 794717)) (lf 3195205)) (node (node (lf 29139004465157) (lf 85768350007324) (lf 29139004465157) (lf 29139004465157)) (node (lf 1515577) (lf 1044920335634071572) (lf 1515577) (lf 1515577)) (node (lf 7449927751) (lf 13288128560) (lf 7449927751) (lf 7449927751)) (lf 3506559)) (node (node (lf 10478164998020038606868) (lf 92364614320168) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 4362592311) (lf 137999849750566) (lf 4362592311) (lf 4362592311)) (node (lf 9224480056519836713138) (lf 1153055656032239652) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 783718705078321192))) (node (node (node (lf 2483200005) (lf 85767007469584) (lf 2483200005) (lf 2483200005)) (node (lf 101716168335525) (lf 105558217064502) (lf 101716168335525) (lf 101716168335525)) (node (lf 12544308438262509879364) (lf 140754334580840) (lf 12544308438262509879364) (lf 12544308438262509879364)) (lf 3440925)) (node (node (lf 42333143965709) (lf 864774695634255896) (lf 42333143965709) (lf 42333143965709)) (node (lf 35737416622121) (lf 747682759690207244) (lf 35737416622121) (lf 35737416622121)) (node (lf 1826975) (lf 107761669537806) (lf 1826975) (lf 1826975)) (lf 3359067)) (node (node (lf 1237015) (lf 7084324430306089467934) (lf 1237015) (lf 1237015)) (node (lf 106115288703129) (lf 138003206029334) (lf 106115288703129) (lf 106115288703129)) (node (lf 1908841) (lf 17181376568) (lf 1908841) (lf 1908841)) (lf 6442999824)) (node (node (lf 303139) (lf 7084333445201925619756) (lf 303139) (lf 303139)) (node (lf 11806208975238779568176) (lf 101165472088112) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 974963) (lf 118759604289584) (lf 974963) (lf 974963)) (lf 94563100622883))) (node (node (node (lf 2617319431) (lf 92364077334544) (lf 2617319431) (lf 2617319431)) (node (lf 3154485291) (lf 105559559340096) (lf 3154485291) (lf 3154485291)) (node (lf 9076798002144061571222) (lf 9127198728) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3211559)) (node (node (lf 25839664226311) (lf 6346391615862070296604) (lf 25839664226311) (lf 25839664226311)) (node (lf 1482805) (lf 140747891376140) (lf 1482805) (lf 1482805)) (node (lf 1892515) (lf 134150351650836) (lf 1892515) (lf 1892515)) (lf 3211625)) (node (node (lf 963853893275631750) (lf 86867056181278) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 1548459) (lf 16845930564) (lf 1548459) (lf 1548459)) (node (lf 13429720636300764741676) (lf 2097368) (lf 13429720636300764741676) (lf 13429720636300764741676)) (lf 774708756574732316)) (node (node (lf 99517145063557) (lf 94564442882092) (lf 99517145063557) (lf 99517145063557)) (node (lf 1630403) (lf 882806692436803640) (lf 1630403) (lf 1630403)) (node (lf 206716105818168) (lf 1153055657374416952) (lf 206716105818168) (lf 206716105818168)) (lf 98966985687092))) (node (node (node (lf 13355901063) (lf 105557411676176) (lf 13355901063) (lf 13355901063)) (node (lf 130303739125925) (lf 1130485978969063432) (lf 130303739125925) (lf 130303739125925)) (node (lf 1810643) (lf 8560036922513145774088) (lf 1810643) (lf 1810643)) (lf 3359031)) (node (node (lf 1224988445433233416) (lf 7895990175650529263644) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 9002857885867424759956) (lf 1130531059349127182) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 6778560549) (lf 101166076067876) (lf 6778560549) (lf 6778560549)) (lf 3424633)) (node (node (lf 119307280490633) (lf 774711498508697640) (lf 119307280490633) (lf 119307280490633)) (node (lf 4362575917) (lf 2097307) (lf 4362575917) (lf 4362575917)) (node (lf 1958125) (lf 972868789983297572) (lf 1958125) (lf 1958125)) (lf 89620667432988)) (node (node (lf 88859811120685952352403462) (lf 810743596881182766) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 12027736550504384708614) (lf 1044942876092203076) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 3195139) (lf 10939531318)))) (node (node (node (node (lf 1597579) (lf 6443139139) (lf 1597579) (lf 1597579)) (node (lf 57727112241161) (lf 864790089602433076) (lf 57727112241161) (lf 57727112241161)) (node (lf 1663119) (lf 127557845606504) (lf 1663119) (lf 1663119)) (lf 3375377)) (node (node (lf 1138699) (lf 711652310450946072) (lf 1138699) (lf 1138699)) (node (lf 96218744414351) (lf 1130534357481406472) (lf 96218744414351) (lf 96218744414351)) (node (lf 761933) (lf 129751768203276) (lf 761933) (lf 761933)) (lf 3162439)) (node (node (lf 86321931657363) (lf 85768350105628) (lf 86321931657363) (lf 86321931657363)) (node (lf 35737953558569) (lf 1130534358286712852) (lf 35737953558569) (lf 35737953558569)) (node (lf 6912794663) (lf 15972810800) (lf 6912794663) (lf 6912794663)) (lf 92369915805712)) (node (node (lf 990895282651873420) (lf 864783493069537320) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 4228309039) (lf 891803996086911014) (lf 4228309039) (lf 4228309039)) (node (lf 958565) (lf 1044926379994775590) (lf 958565) (lf 958565)) (lf 864783498371137576))) (node (node (node (lf 10000343173) (lf 774706000279355408) (lf 10000343173) (lf 10000343173)) (node (lf 128105521160359) (lf 6443040822) (lf 128105521160359) (lf 128105521160359)) (node (lf 65426780905495) (lf 1130537662861443182) (lf 65426780905495) (lf 65426780905495)) (lf 3359007)) (node (node (lf 81000834017446539126980612) (lf 864774696171208728) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 26941055115281) (lf 882790748511567884) (lf 26941055115281) (lf 26941055115281)) (node (lf 193520556818524) (lf 134149948997646) (lf 193520556818524) (lf 193520556818524)) (lf 3375457)) (node (node (lf 47832447049751) (lf 774706003769131038) (lf 47832447049751) (lf 47832447049751)) (node (lf 105565532881048) (lf 1130534358420930582) (lf 105565532881048) (lf 105565532881048)) (node (lf 15638241449) (lf 135253084520516) (lf 15638241449) (lf 15638241449)) (lf 774708756306296856)) (node (node (lf 1368227) (lf 783720899605282860) (lf 1368227) (lf 1368227)) (node (lf 1441187618913452080) (lf 108862053597232) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 7986667575) (lf 118760409694256) (lf 7986667575) (lf 7986667575)) (lf 94568939520044))) (node (node (node (lf 4764852231) (lf 864785690750451728) (lf 4764852231) (lf 4764852231)) (node (lf 15772000427) (lf 6443073608) (lf 15772000427) (lf 15772000427)) (node (lf 1777878) (lf 14496628744) (lf 1777878) (lf 1777878)) (lf 3326247)) (node (node (lf 10671480971) (lf 711654509474201628) (lf 10671480971) (lf 10671480971)) (node (lf 64325255864341) (lf 10403037198) (lf 64325255864341) (lf 64325255864341)) (node (lf 1990851) (lf 1153055654958497812) (lf 1990851) (lf 1990851)) (lf 3195245)) (node (node (lf 31337759301641) (lf 864777994974527518) (lf 31337759301641) (lf 31337759301641)) (node (lf 1564843) (lf 1769499) (lf 1564843) (lf 1564843)) (node (lf 1957999) (lf 135255500439656) (lf 1957999) (lf 1957999)) (lf 810737553593761820)) (node (node (lf 125906229436549) (lf 864785692898099244) (lf 125906229436549) (lf 125906229436549)) (node (lf 46734412161093) (lf 1044936279022436408) (lf 46734412161093) (lf 46734412161093)) (node (lf 208914994790460) (lf 1044953874094161990) (lf 208914994790460) (lf 208914994790460)) (lf 98961684070435))) (node (node (node (lf 40133852274697) (lf 117653515976720) (lf 40133852274697) (lf 40133852274697)) (node (lf 1062952877763674276) (lf 1130493675550572552) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 1827027) (lf 1098953083654111240) (lf 1827027) (lf 1827027)) (lf 3359035)) (node (node (lf 1204243) (lf 810733701276532764) (lf 1204243) (lf 1204243)) (node (lf 31339772796951) (lf 1130538755930636302) (lf 31339772796951) (lf 31339772796951)) (node (lf 16443613413) (lf 135250937036836) (lf 16443613413) (lf 16443613413)) (lf 3375485)) (node (node (lf 972878684850667668) (lf 774711500521963560) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 4094074909) (lf 828752501791981604) (lf 4094074909) (lf 4094074909)) (node (lf 17248919785) (lf 1153012775078117412) (lf 17248919785) (lf 17248919785)) (lf 774708756708950046)) (node (node (lf 127005338427527) (lf 95663954509870) (lf 127005338427527) (lf 127005338427527)) (node (lf 1035945575395639430) (lf 1071964473856475204) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 3326211) (lf 107215269232704))))) (node (node (node (node (node (lf 1106053) (lf 105564055797824) (lf 1106053) (lf 1106053)) (node (lf 1035923583015338118) (lf 95663954657326) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1477220814650114056) (lf 140754334285892) (lf 1477220814650114056) (lf 1477220814650114056)) (lf 3211529)) (node (node (lf 79791760605869319544422404) (lf 6443040784) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 26941189349415) (lf 1130504670667014152) (lf 26941189349415) (lf 26941189349415)) (node (lf 1728667) (lf 972886380290555912) (lf 1728667) (lf 1728667)) (lf 3408193)) (node (node (lf 7748434236364146507923) (lf 85768349859868) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 65424633258023) (lf 1130494775867523092) (lf 65424633258023) (lf 65424633258023)) (node (lf 15369543845) (lf 127554489745446) (lf 15369543845) (lf 15369543845)) (lf 3506557)) (node (node (lf 221195) (lf 7084333443002902364200) (lf 221195) (lf 221195)) (node (lf 12953559221) (lf 138003206144036) (lf 12953559221) (lf 12953559221)) (node (lf 1990771) (lf 140748494602276) (lf 1990771) (lf 1990771)) (lf 89620801486878))) (node (node (node (lf 872488965) (lf 83567984181264) (lf 872488965) (lf 872488965)) (node (lf 57728185999397) (lf 98962489540660) (lf 57728185999397) (lf 57728185999397)) (node (lf 16040648847) (lf 138005219836022) (lf 16040648847) (lf 16040648847)) (lf 3211543)) (node (node (lf 13624254603) (lf 774702705234247704) (lf 13624254603) (lf 13624254603)) (node (lf 1071952929991475342) (lf 698139315498287116) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 794719) (lf 118756651433996) (lf 794719) (lf 794719)) (lf 3342663)) (node (node (lf 99516071190661) (lf 756691602441043998) (lf 99516071190661) (lf 99516071190661)) (node (lf 4362543157) (lf 738675561106538518) (lf 4362543157) (lf 4362543157)) (node (lf 16577847527) (lf 108863999754296) (lf 16577847527) (lf 16577847527)) (lf 10939187216)) (node (node (lf 10551960982613777399822) (lf 963862685006004264) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 516127) (lf 1062940781927301158) (lf 516127) (lf 516127)) (node (lf 16443654372) (lf 8560118003799113007142) (lf 16443654372) (lf 16443654372)) (lf 783720897659125804))) (node (node (node (lf 13221601413) (lf 86867055984656) (lf 13221601413) (lf 13221601413)) (node (lf 128105521160329) (lf 117654187327542) (lf 128105521160329) (lf 128105521160329)) (node (lf 119311441649815) (lf 140754334695542) (lf 119311441649815) (lf 119311441649815)) (lf 3522847)) (node (node (lf 94567463469188) (lf 83568521478168) (lf 94567463469188) (lf 94567463469188)) (node (lf 11215908654132681310224) (lf 1130531059214909452) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 106994141370981130044981282) (lf 1044913185855242254) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3514795)) (node (node (lf 87421443301511) (lf 783713203023888414) (lf 87421443301511) (lf 87421443301511)) (node (lf 516147) (lf 11141341222) (lf 516147) (lf 516147)) (node (lf 9224444023324234301610) (lf 135253218738246) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 864780748853870616)) (node (node (lf 88253503491431971867082756) (lf 7896017206044386557996) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 140750441922744) (lf 129752774836272) (lf 140750441922744) (lf 140750441922744)) (node (lf 16577773782) (lf 134154915053616) (lf 16577773782) (lf 16577773782)) (lf 878307492130979886))) (node (node (node (lf 10134560903) (lf 95661135872016) (lf 10134560903) (lf 10134560903)) (node (lf 59926672416805) (lf 117654187327564) (lf 59926672416805) (lf 59926672416805)) (node (lf 778333) (lf 6125057697579801018376) (lf 778333) (lf 778333)) (lf 3359023)) (node (node (lf 11745353871) (lf 774704901438930972) (lf 11745353871) (lf 11745353871)) (node (lf 101716973740197) (lf 85221681004558) (lf 101716973740197) (lf 101716973740197)) (node (lf 7047258181) (lf 17181098006) (lf 7047258181) (lf 7047258181)) (lf 3211631)) (node (node (lf 84122774184073) (lf 86867056361502) (lf 84122774184073) (lf 84122774184073)) (node (lf 2056371) (lf 15838961772) (lf 2056371) (lf 2056371)) (node (lf 16040943791) (lf 135255903092846) (lf 16040943791) (lf 16040943791)) (lf 864780749122306076)) (node (node (lf 8412526040113556504708) (lf 94564443062316) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 13222035588) (lf 1130537659237564472) (lf 13222035588) (lf 13222035588)) (node (lf 210014640652350) (lf 140753462034542) (lf 210014640652350) (lf 210014640652350)) (lf 107214464090164)))) (node (node (node (node (lf 1597573) (lf 13086916680) (lf 1597573) (lf 1597573)) (node (lf 22542605918217) (lf 963865983540953134) (lf 22542605918217) (lf 22542605918217)) (node (lf 59928551710733) (lf 1062958374113345606) (lf 59928551710733) (lf 59928551710733)) (lf 3326217)) (node (node (lf 92919001325701) (lf 702645109585575960) (lf 92919001325701) (lf 92919001325701)) (node (lf 61026184060967) (lf 1130512367248523272) (lf 61026184060967) (lf 61026184060967)) (node (lf 1810525) (lf 78074720927756) (lf 1810525) (lf 1810525)) (lf 3522881)) (node (node (lf 29139004497941) (lf 864776896805077020) (lf 29139004497941) (lf 29139004497941)) (node (lf 93696104730989123407855654) (lf 1130511268542185492) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 7047274567) (lf 135251071254566) (lf 7047274567) (lf 7047274567)) (lf 3408255)) (node (node (lf 1269899) (lf 810740296735686696) (lf 1269899) (lf 1269899)) (node (lf 12685058205) (lf 1071946881670430756) (lf 12685058205) (lf 12685058205)) (node (lf 16443662515) (lf 140751985213476) (lf 16443662515) (lf 16443662515)) (lf 107212987695134))) (node (node (node (lf 1409392645) (lf 774704900767711248) (lf 1409392645) (lf 1409392645)) (node (lf 57727649128457) (lf 98962489638964) (lf 57727649128457) (lf 57727649128457)) (node (lf 14430134419) (lf 1130534363923857512) (lf 14430134419) (lf 14430134419)) (lf 3490073)) (node (node (lf 15944059559947) (lf 783709904489005080) (lf 15944059559947) (lf 15944059559947)) (node (lf 26941189365801) (lf 16845471756) (lf 26941189365801) (lf 26941189365801)) (node (lf 778271) (lf 91268994875406) (lf 778271) (lf 778271)) (lf 3424597)) (node (node (lf 810733705035423890) (lf 6420241643651337650206) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 4362543129) (lf 882790749182656534) (lf 4362543129) (lf 4362543129)) (node (lf 16577781927) (lf 130854232637496) (lf 16577781927) (lf 16577781927)) (lf 5637693456)) (node (node (lf 999903581552459926) (lf 963862685677174824) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 105565935485086) (lf 1130537658029604902) (lf 105565935485086) (lf 105565935485086)) (node (lf 134706416615604) (lf 9003056034351061729318) (lf 134706416615604) (lf 134706416615604)) (lf 94568939175980))) (node (node (node (lf 1105927) (lf 92362600939536) (lf 1105927) (lf 1105927)) (node (lf 1044936279962468488) (lf 105559559307328) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 135804116066455) (lf 82472499068936) (lf 135804116066455) (lf 135804116066455)) (lf 3260709)) (node (node (lf 1171471) (lf 83569326850072) (lf 1171471) (lf 1171471)) (node (lf 16308936883) (lf 1098963530625744908) (lf 16308936883) (lf 16308936883)) (node (lf 1876131) (lf 14496727060) (lf 1876131) (lf 1876131)) (lf 3309923)) (node (node (lf 118208171532423) (lf 864777994169139230) (lf 118208171532423) (lf 118208171532423)) (node (lf 11584834534455200006170) (lf 12349300792) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 7315693645) (lf 15973679214) (lf 7315693645) (lf 7315693645)) (lf 83568521404440)) (node (node (lf 99517413531813) (lf 94563100704812) (lf 99517413531813) (lf 99517413531813)) (node (lf 614467) (lf 138005084799024) (lf 614467) (lf 614467)) (node (lf 7986815033) (lf 140753863868464) (lf 7986815033) (lf 7986815033)) (lf 95663954444323))) (node (node (node (lf 11208351879) (lf 95663954444304) (lf 11208351879) (lf 11208351879)) (node (lf 90673421238059478307651596) (lf 1130481580922486792) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 778267) (lf 1153011673687425032) (lf 778267) (lf 778267)) (lf 3244337)) (node (node (lf 26939175854089) (lf 7895981168451274506268) (lf 26939175854089) (lf 26939175854089)) (node (lf 134702322458773) (lf 1130512367651176462) (lf 134702322458773) (lf 134702322458773)) (node (lf 7315693605) (lf 140747555078166) (lf 7315693605) (lf 7315693605)) (lf 3342703)) (node (node (lf 119307280507017) (lf 86867861733406) (lf 119307280507017) (lf 119307280507017)) (node (lf 9224227824150015983770) (lf 16846323828) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 16040911023) (lf 17181884534) (lf 16040911023) (lf 16040911023)) (lf 85767544659996)) (node (node (lf 88859811120685952419553314) (lf 810743594062610478) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 1630279) (lf 1130512371275055172) (lf 1630279) (lf 1630279)) (lf 2105536) (lf 117653515976739)))) (node (node (node (node (lf 1597575) (lf 13086916684) (lf 1597575) (lf 1597575)) (node (lf 57727649128487) (lf 98961147215924) (lf 57727649128487) (lf 57727649128487)) (node (lf 12249124504285601153036) (lf 1130537660177088582) (lf 12249124504285601153036) (lf 12249124504285601153036)) (lf 3162383)) (node (node (lf 756688309476966532) (lf 6420178589958019465240) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 61026049810447) (lf 1062934733338279944) (lf 61026049810447) (lf 61026049810447)) (node (lf 6510321693) (lf 101164465455116) (lf 6510321693) (lf 6510321693)) (lf 3227973)) (node (node (lf 46732801187861) (lf 85767544733724) (lf 46732801187861) (lf 46732801187861)) (node (lf 35737953558581) (lf 1130531059751780372) (lf 35737953558581) (lf 35737953558581)) (node (lf 7449927719) (lf 1769520) (lf 7449927719) (lf 7449927719)) (lf 3539327)) (node (node (lf 10478164998020038606860) (lf 963862685005824040) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 4362592303) (lf 1130504672680280102) (lf 4362592303) (lf 4362592303)) (node (lf 2007157) (lf 1153056755543883812) (lf 2007157) (lf 2007157)) (lf 810740302842593320))) (node (node (node (lf 4630683653) (lf 85767544340496) (lf 4630683653) (lf 4630683653)) (node (lf 92919941079177) (lf 105558753935414) (lf 92919941079177) (lf 92919941079177)) (node (lf 12544200348022960848916) (lf 1071986464089030764) (lf 12544200348022960848916) (lf 12544200348022960848916)) (lf 3473693)) (node (node (lf 42334217707533) (lf 83567984427032) (lf 42334217707533) (lf 42334217707533)) (node (lf 26941189333009) (lf 85221546786828) (lf 26941189333009) (lf 26941189333009)) (node (lf 193520556818524) (lf 108861181181966) (lf 193520556818524) (lf 193520556818524)) (lf 3391835)) (node (node (lf 30238247673875) (lf 774706002426953758) (lf 30238247673875) (lf 30238247673875)) (node (lf 101716973658265) (lf 1044920335768289302) (lf 101716973658265) (lf 101716973658265)) (node (lf 7047028777) (lf 108864805060676) (lf 7047028777) (lf 7047028777)) (lf 13087014928)) (node (node (lf 319523) (lf 783720898263105580) (lf 319523) (lf 319523)) (node (lf 1441187619047702584) (lf 138001057775664) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 974935) (lf 1044936275599491120) (lf 974935) (lf 974935)) (lf 94568939356204))) (node (node (node (lf 4764803079) (lf 92364614205456) (lf 4764803079) (lf 4764803079)) (node (lf 90068884478223274941366282) (lf 963875879145603136) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 9076770979996205891734) (lf 101164197019656) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3227943)) (node (node (lf 25840603766799) (lf 7084261378811794538524) (lf 25840603766799) (lf 25840603766799)) (node (lf 31339638579221) (lf 698139315632504846) (lf 31339638579221) (lf 31339638579221)) (node (lf 1990891) (lf 135249863294996) (lf 1990891) (lf 1990891)) (lf 3309929)) (node (node (lf 1253401) (lf 963857187447685150) (lf 1253401) (lf 1253401)) (node (lf 1548443) (lf 13288128539) (lf 1548443) (lf 1548443)) (node (lf 15906726061) (lf 129757942218856) (lf 15906726061) (lf 15906726061)) (lf 878296495806578716)) (node (node (lf 125906229469349) (lf 864785691555921964) (lf 125906229469349) (lf 125906229469349)) (node (lf 1663171) (lf 1130511270958104632) (lf 1663171) (lf 1663171)) (node (lf 2056435) (lf 972886384317087812) (lf 2056435) (lf 2056435)) (lf 864790095440904244))) (node (node (node (lf 13356032135) (lf 4832280592) (lf 13356032135) (lf 13356032135)) (node (lf 130303739076749) (lf 10402988040) (lf 130303739076749) (lf 130303739076749)) (node (lf 1810635) (lf 9002758780282980319240) (lf 1810635) (lf 1810635)) (lf 3408183)) (node (node (lf 1225005488064806924) (lf 783712103512260636) (lf 1225005488064806924) (lf 1225005488064806924)) (node (lf 9002839869819446395028) (lf 1062934733740933134) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 16443580645) (lf 127554355527716) (lf 16443580645) (lf 16443580645)) (lf 3449251)) (node (node (lf 119309428007061) (lf 7084324435803647606824) (lf 119309428007061) (lf 119309428007061)) (node (lf 4362575901) (lf 2097403) (lf 4362575901) (lf 4362575901)) (node (lf 17248936169) (lf 8560036937906308562980) (lf 17248936169) (lf 17248936169)) (lf 85768349966364)) (node (node (lf 96218610196615) (lf 864786790262161454) (lf 96218610196615) (lf 96218610196615)) (node (lf 15503909063) (lf 1130531062973005892) (lf 15503909063) (lf 15503909063)) (lf 3219847) (lf 13087014966)))) (node (node (node (node (lf 1335443) (lf 13087014996) (lf 1335443) (lf 1335443)) (node (lf 31339370061861) (lf 864790090139303988) (lf 31339370061861) (lf 31339370061861)) (node (lf 1827015) (lf 138004280311912) (lf 1827015) (lf 1827015)) (lf 3408145)) (node (node (lf 1006739467) (lf 756688306724732952) (lf 1006739467) (lf 1006739467)) (node (lf 131404458746023) (lf 1130537656016338952) (lf 131404458746023) (lf 131404458746023)) (node (lf 6241755165) (lf 134149814779916) (lf 6241755165) (lf 6241755165)) (lf 3211591)) (node (node (lf 99516071190675) (lf 963856088607408156) (lf 99516071190675) (lf 99516071190675)) (node (lf 35737953558553) (lf 140754333892628) (lf 35737953558553) (lf 35737953558553)) (node (lf 16040927463) (lf 16375513136) (lf 16040927463) (lf 16040927463)) (lf 94568939094032)) (node (node (lf 8117414155484147122316) (lf 7896071247040891846696) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 4228309023) (lf 1130512369261789222) (lf 4228309023) (lf 4228309023)) (node (lf 958549) (lf 1098969576328527910) (lf 958549) (lf 958549)) (lf 107213658587176))) (node (node (node (lf 11074084997) (lf 783713199668314128) (lf 11074084997) (lf 11074084997)) (node (lf 128104447402121) (lf 5637767222) (lf 128104447402121) (lf 128104447402121)) (node (lf 12618104422856248672326) (lf 1130538762373087342) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 3408159)) (node (node (lf 95118293049483) (lf 7896071238244798824472) (lf 95118293049483) (lf 95118293049483)) (node (lf 35737416605713) (lf 1130511268005314572) (lf 35737416605713) (lf 35737416605713)) (node (lf 23623114846) (lf 135249460641806) (lf 23623114846) (lf 23623114846)) (lf 3408225)) (node (node (lf 84023517438318590189256710) (lf 6641611579735509680158) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 101716906541208) (lf 1130537656955863062) (lf 101716906541208) (lf 101716906541208)) (node (lf 128108541542568) (lf 17181474884) (lf 128108541542568) (lf 128108541542568)) (lf 774702703288090648)) (node (node (lf 1400995) (lf 810742494550982700) (lf 1400995) (lf 1400995)) (node (lf 141300197744825) (lf 138001997414448) (lf 141300197744825) (lf 141300197744825)) (node (lf 135805928259798) (lf 140750642249776) (lf 135805928259798) (lf 135805928259798)) (lf 810743601377476654))) (node (node (node (lf 2617434119) (lf 94562832187408) (lf 2617434119) (lf 2617434119)) (node (lf 11745452171) (lf 6443139144) (lf 11745452171) (lf 11745452171)) (node (lf 14564376728) (lf 127552476479496) (lf 14564376728) (lf 14564376728)) (lf 3457321)) (node (node (lf 11745222795) (lf 6346436651858344083484) (lf 11745222795) (lf 11745222795)) (node (lf 64324987297813) (lf 16845488142) (lf 64324987297813) (lf 64324987297813)) (node (lf 1990819) (lf 91269531746326) (lf 1990819) (lf 1990819)) (lf 3244397)) (node (node (lf 31337759285257) (lf 864777995511398430) (lf 31337759285257) (lf 31337759285257)) (node (lf 1564827) (lf 1769627) (lf 1564827) (lf 1564827)) (node (lf 7449960495) (lf 17181769832) (lf 7449960495) (lf 7449960495)) (lf 878300893853155356)) (node (node (lf 6641602578041397330052) (lf 94563100852268) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 97926681079912863791333380) (lf 1130531062167699512) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 208914994659388) (lf 140751985492038) (lf 208914994659388) (lf 208914994659388)) (lf 98966985932852))) (node (node (node (lf 40134926016521) (lf 6442893328) (lf 40134926016521) (lf 40134926016521)) (node (lf 1062944631225090188) (lf 747682759421771784) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 2056415) (lf 140746615554056) (lf 2056415) (lf 2056415)) (lf 3391803)) (node (node (lf 1543675923) (lf 864776894657511452) (lf 1543675923) (lf 1543675923)) (node (lf 31339772698647) (lf 698140415546802196) (lf 31339772698647) (lf 31339772698647)) (node (lf 15906676933) (lf 17181212708) (lf 15906676933) (lf 15906676933)) (lf 3391869)) (node (node (lf 972878684850667656) (lf 7895981175048344272936) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 499765) (lf 882795697320525860) (lf 499765) (lf 499765)) (node (lf 1941737) (lf 828752495148138532) (lf 1941737) (lf 1941737)) (lf 783715955963707422)) (node (node (lf 783718705347707014) (lf 864786791067549742) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 57729259987013) (lf 1130534361507938372) (lf 57729259987013) (lf 57729259987013)) (lf 3449251) (lf 105564055699520))))) (node (node (node (node (node (lf 1138821) (lf 107215269396544) (lf 1138821) (lf 1138821)) (node (lf 1384489) (lf 95663149383726) (lf 1384489) (lf 1384489)) (node (lf 7181279307) (lf 138003206422598) (lf 7181279307) (lf 7181279307)) (lf 3227913)) (node (node (lf 79791760605869320014209030) (lf 5637767184) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 26941189349391) (lf 882790748243132424) (lf 26941189349391) (lf 26941189349391)) (node (lf 2056395) (lf 1044953869933412360) (lf 2056395) (lf 2056395)) (lf 3440961)) (node (node (lf 1220629) (lf 864776895194464284) (lf 1220629) (lf 1220629)) (node (lf 65424633258007) (lf 85222083657748) (lf 65424633258007) (lf 65424633258007)) (node (lf 1892455) (lf 129753513033766) (lf 1892455) (lf 1892455)) (lf 3539325)) (node (node (lf 1286299) (lf 783718698971414568) (lf 1286299) (lf 1286299)) (node (lf 12953559213) (lf 1044925283906158628) (lf 12953559213) (lf 12953559213)) (node (lf 7986913395) (lf 8560118002699601379364) (lf 7986913395) (lf 7986913395)) (lf 86866519416862))) (node (node (node (lf 1409359877) (lf 83569326358544) (lf 1409359877) (lf 1409359877)) (node (lf 57727112224777) (lf 98961684267060) (lf 57727112224777) (lf 57727112224777)) (node (lf 1071978770662473870) (lf 1062977065811017832) (lf 1071978770662473870) (lf 1071978770662473870)) (lf 3277079)) (node (node (lf 11476787339) (lf 6641611576436974796824) (lf 11476787339) (lf 11476787339)) (node (lf 1071961176664260750) (lf 1130484879725854732) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 6510338079) (lf 1098955282677366796) (lf 6510338079) (lf 6510338079)) (lf 3457353)) (node (node (lf 99516339626117) (lf 7084306415907579953182) (lf 99516339626117) (lf 99516339626117)) (node (lf 3825639465) (lf 85222217875478) (lf 3825639465) (lf 3825639465)) (node (lf 16040911047) (lf 14497022008) (lf 16040911047) (lf 16040911047)) (lf 105564055535632)) (node (node (lf 86441664369572064459407374) (lf 92365419806760) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 12953575599) (lf 1130533259983028262) (lf 12953575599) (lf 12953575599)) (node (lf 134706416615604) (lf 1044953871946678310) (lf 134706416615604) (lf 134706416615604)) (lf 878297596391964716))) (node (node (node (lf 11074183301) (lf 86867861291024) (lf 11074183301) (lf 11074183301)) (node (lf 828755251310133384) (lf 105558217130048) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 135804250415255) (lf 76974940848136) (lf 135804250415255) (lf 135804250415255)) (lf 3178789)) (node (node (lf 94568470126730) (lf 963853888912982040) (lf 94568470126730) (lf 94568470126730)) (node (lf 1466419) (lf 1062934733606715404) (lf 1466419) (lf 1466419)) (node (lf 1892581) (lf 1107963581577953294) (lf 1892581) (lf 1892581)) (lf 3539297)) (node (node (lf 118208171548823) (lf 7084360459103108497438) (lf 118208171548823) (lf 118208171548823)) (node (lf 516139) (lf 16845684774) (lf 516139) (lf 516139)) (node (lf 1941613) (lf 17181491270) (lf 1941613) (lf 1941613)) (lf 864774695835664408)) (node (node (lf 88255274414894044227608610) (lf 810742497369554988) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 140750441906360) (lf 138004547862576) (lf 140750441906360) (lf 140750441906360)) (node (lf 135805928259798) (lf 135254426697776) (lf 135805928259798) (lf 135805928259798)) (lf 107214061240366))) (node (node (node (lf 11208302727) (lf 864786790262095888) (lf 11208302727) (lf 11208302727)) (node (lf 59926672416781) (lf 117654187327572) (lf 59926672416781) (lf 59926672416781)) (node (lf 761931) (lf 972867688592605192) (lf 761931) (lf 761931)) (lf 3457327)) (node (node (lf 783713206178758790) (lf 7084324429206577840156) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 101716973625493) (lf 1130504671069667342) (lf 101716973625493) (lf 101716973625493)) (node (lf 7047258149) (lf 9076536757075279380502) (lf 7047258149) (lf 7047258149)) (lf 3244399)) (node (node (lf 101715094462613) (lf 963857187447865374) (lf 101715094462613) (lf 101715094462613)) (node (lf 1400987) (lf 16846258284) (lf 1400987) (lf 1400987)) (node (lf 1958119) (lf 17181818990) (lf 1958119) (lf 1958119)) (lf 107212853313564)) (node (node (lf 1368103) (lf 963864884029325356) (lf 1368103) (lf 1368103)) (node (lf 125357547602052) (lf 1130538758749208632) (lf 125357547602052) (lf 125357547602052)) (node (lf 210014640521278) (lf 9076897093423981297774) (lf 210014640521278) (lf 210014640521278)) (lf 105564055535670)))) (node (node (node (node (lf 1138823) (lf 13087014984) (lf 1138823) (lf 1138823)) (node (lf 57727112241189) (lf 95663954755630) (lf 57727112241189) (lf 57727112241189)) (node (lf 59928551661581) (lf 1130533262130511942) (lf 59928551661581) (lf 59928551661581)) (lf 3490059)) (node (node (lf 756688309476966532) (lf 702645109854011416) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 61026184060943) (lf 138003205914632) (lf 61026184060943) (lf 61026184060943)) (node (lf 6510321749) (lf 90169349013516) (lf 6510321749) (lf 6510321749)) (lf 3547567)) (node (node (lf 46731190542357) (lf 85767007830044) (lf 46731190542357) (lf 46731190542357)) (node (lf 93696104703966975552176150) (lf 891797948303196180) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 7047274535) (lf 17181229094) (lf 7047274535) (lf 7047274535)) (lf 3441023)) (node (node (lf 1286173) (lf 810740298346299432) (lf 1286173) (lf 1286173)) (node (lf 12684992669) (lf 1107975678689460260) (lf 12684992669) (lf 12684992669)) (node (lf 16577880275) (lf 9003056033251550101540) (lf 16577880275) (lf 16577880275)) (lf 774711505823563816))) (node (node (node (lf 2483134469) (lf 85765531074576) (lf 2483134469) (lf 2483134469)) (node (lf 57728185999369) (lf 963869282746941492) (lf 57728185999369) (lf 57728185999369)) (node (lf 64327135158293) (lf 1130537662458789992) (lf 64327135158293) (lf 64327135158293)) (lf 3375389)) (node (node (lf 42332338626565) (lf 810731500642664472) (lf 42332338626565) (lf 42332338626565)) (node (lf 35737416622125) (lf 738675560435449868) (lf 35737416622125) (lf 35737416622125)) (node (lf 1827031) (lf 9529851918) (lf 1827031) (lf 1827031)) (lf 3424599)) (node (node (lf 810731505810817156) (lf 6641602572536254922782) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 94298575369917379513745432) (lf 1130511268676403222) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (node (lf 15503777959) (lf 134152767569976) (lf 15503777959) (lf 15503777959)) (lf 6442737680)) (node (node (lf 999903581552459918) (lf 6641611587432091074604) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 1581121) (lf 1130538757541249062) (lf 1581121) (lf 1581121)) (node (lf 16443539636) (lf 9076897053841562697766) (lf 16443539636) (lf 16443539636)) (lf 864785697394393132))) (node (node (node (lf 1006706695) (lf 864783491727163408) (lf 1006706695) (lf 1006706695)) (node (lf 1044936279962452104) (lf 105558754033728) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 9076798002144061571270) (lf 90169080578056) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3309861)) (node (node (lf 17043571204107) (lf 963853889584152600) (lf 17043571204107) (lf 17043571204107)) (node (lf 16308920467) (lf 1130537656284774412) (lf 16308920467) (lf 16308920467)) (node (lf 1990887) (lf 127553281785876) (lf 1990887) (lf 1990887)) (lf 3342691)) (node (node (lf 711652314142883974) (lf 86866250874910) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 1564861) (lf 16845832248) (lf 1564861) (lf 1564861)) (node (lf 7315693613) (lf 16376332404) (lf 7315693613) (lf 7315693613)) (lf 878288799225069596)) (node (node (lf 95119098552453) (lf 94563637575724) (lf 95119098552453) (lf 95119098552453)) (node (lf 680003) (lf 138005219033136) (lf 680003) (lf 680003)) (node (lf 7852597305) (lf 1044953873154637880) (lf 7852597305) (lf 7852597305)) (lf 95668451147822))) (node (node (node (lf 13355835527) (lf 98961684070416) (lf 13355835527) (lf 13355835527)) (node (lf 90673421238057828838834188) (lf 698139315229851656) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 12765570287955020955674) (lf 6789149491433807593480) (lf 12765570287955020955674) (lf 12765570287955020955674)) (lf 3309873)) (node (node (lf 26939175837705) (lf 774704904257503260) (lf 26939175837705) (lf 26939175837705)) (node (lf 6936804533563976614036) (lf 118757658837006) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 7852564549) (lf 91270471270436) (lf 7852564549) (lf 7852564549)) (lf 3482023)) (node (node (lf 119309428007063) (lf 963857188119035934) (lf 119309428007063) (lf 119309428007063)) (node (lf 1548349) (lf 16846340214) (lf 1548349) (lf 1548349)) (node (lf 16040960233) (lf 747687701318516772) (lf 16040960233) (lf 16040960233)) (lf 963856087935901724)) (node (node (lf 88859811084653856798556166) (lf 7084360467899201519662) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 12027736542807803314182) (lf 118760410406980) (lf 12027736542807803314182) (lf 12027736542807803314182)) (lf 3162371) (lf 117660831105078)))) (node (node (node (node (lf 1204363) (lf 6443073603) (lf 1204363) (lf 1204363)) (node (lf 31338833174537) (lf 98961684086836) (lf 31338833174537) (lf 31338833174537)) (node (lf 12249124504285601103884) (lf 1130538759688732742) (lf 12249124504285601103884) (lf 12249124504285601103884)) (lf 3211535)) (node (node (lf 92369178402950) (lf 711652309108768792) (lf 92369178402950) (lf 92369178402950)) (node (lf 61026049777679) (lf 1130533257969762312) (lf 61026049777679) (lf 61026049777679)) (node (lf 761941) (lf 14496661516) (lf 761941) (lf 761941)) (lf 3260741)) (node (node (lf 83417800140907063963435012) (lf 85768350040092) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 31339772813337) (lf 1130533258775068692) (lf 31339772813337) (lf 31339772813337)) (node (lf 7986798663) (lf 15570108464) (lf 7986798663) (lf 7986798663)) (lf 107212852920336)) (node (node (lf 846763051944411276) (lf 92365419626536) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 4362592287) (lf 882796796832153638) (lf 4362592287) (lf 4362592287)) (node (lf 958579) (lf 828753594659766310) (lf 958579) (lf 958579)) (lf 92369915920424))) (node (node (node (lf 4630814725) (lf 85768349646864) (lf 4630814725) (lf 4630814725)) (node (lf 128104447402149) (lf 963875879145439286) (lf 128104447402149) (lf 128104447402149)) (node (lf 12544308438262509879316) (lf 1130534364192292972) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 3490077)) (node (node (lf 42334217805837) (lf 963853888912801816) (lf 42334217805837) (lf 42334217805837)) (node (lf 35737416622097) (lf 828747552983023628) (lf 35737416622097) (lf 35737416622097)) (node (lf 193520556818524) (lf 14496677902) (lf 193520556818524) (lf 193520556818524)) (lf 3440987)) (node (node (lf 30238650343447) (lf 774706002963824670) (lf 30238650343447) (lf 30238650343447)) (node (lf 106115288604825) (lf 1130531059885998102) (lf 106115288604825) (lf 106115288604825)) (node (lf 13282128667113555558440) (lf 14497120324) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 711652308504789016)) (node (node (lf 352291) (lf 783720898799976492) (lf 352291) (lf 352291)) (node (lf 1441187619047702576) (lf 107762541953072) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 974903) (lf 1107986671322202160) (lf 974903) (lf 974903)) (lf 107213927055404))) (node (node (node (lf 1543626759) (lf 783720896249823248) (lf 1543626759) (lf 1543626759)) (node (lf 11745468587) (lf 105559559405632) (lf 11745468587) (lf 11745468587)) (node (lf 9076798002144061472918) (lf 107761266884616) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3260711)) (node (node (lf 81604190059559036492267526) (lf 711654508668895260) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 31339638464533) (lf 698140415144149006) (lf 31339638464533) (lf 31339638464533)) (node (lf 1925315) (lf 17181081620) (lf 1925315) (lf 1925315)) (lf 3342697)) (node (node (lf 13745439023113) (lf 86867861487646) (lf 13745439023113) (lf 13745439023113)) (node (lf 2056381) (lf 13288824902) (lf 2056381) (lf 2056381)) (node (lf 15906676909) (lf 130857453863016) (lf 15906676909) (lf 15906676909)) (lf 783715955829489692)) (node (node (lf 99517413499013) (lf 864785692092792876) (lf 99517413499013) (lf 99517413499013)) (node (lf 1728707) (lf 1130512370469748792) (lf 1728707) (lf 1728707)) (node (lf 2056427) (lf 1044953873959944260) (lf 2056427) (lf 2056427)) (lf 878307492533633076))) (node (node (node (lf 1122313) (lf 5100716048) (lf 1122313) (lf 1122313)) (node (lf 130304812884109) (lf 16845438984) (lf 130304812884109) (lf 130304812884109)) (node (lf 2056413) (lf 1153012773199069192) (lf 2056413) (lf 2056413)) (lf 3424567)) (node (node (lf 1225005488064806920) (lf 810733699665920028) (lf 1225005488064806920) (lf 1225005488064806920)) (node (lf 9002857884217955877012) (lf 1071941932995690510) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 15638241477) (lf 129753378816036) (lf 15638241477) (lf 15638241477)) (lf 3187075)) (node (node (lf 119309428007049) (lf 774711499716657192) (lf 119309428007049) (lf 119309428007049)) (node (lf 532541) (lf 747687708499165220) (lf 532541) (lf 532541)) (node (lf 1958121) (lf 8781397866791225835556) (lf 1958121) (lf 1958121)) (lf 107212853477404)) (node (node (lf 127005338443943) (lf 95663149203502) (lf 127005338443943) (lf 127005338443943)) (node (lf 14430036103) (lf 1062957274601717828) (lf 14430036103) (lf 14430036103)) (lf 3260675) (lf 105558217064483)))) (node (node (node (node (lf 1597587) (lf 117660831187030) (lf 1597587) (lf 1597587)) (node (lf 26940786647049) (lf 7896071253637961613364) (lf 26940786647049) (lf 26940786647049)) (node (lf 1958087) (lf 138004548747372) (lf 1958087) (lf 1958087)) (lf 3457297)) (node (node (lf 2885787659) (lf 774702702415675416) (lf 2885787659) (lf 2885787659)) (node (lf 131403384938639) (lf 1130538755527983112) (lf 131403384938639) (lf 131403384938639)) (node (lf 761885) (lf 135249326424076) (lf 761885) (lf 761885)) (lf 3227975)) (node (node (lf 99516339626131) (lf 6346436652957855711262) (lf 99516339626131) (lf 99516339626131)) (node (lf 4362543159) (lf 10066550806) (lf 4362543159) (lf 4362543159)) (node (lf 16577798375) (lf 16509747248) (lf 16577798375) (lf 16577798375)) (lf 107213926793232)) (node (node (lf 1302559) (lf 864783493874843688) (lf 1302559) (lf 1302559)) (node (lf 516151) (lf 138003206160422) (lf 516151) (lf 516151)) (node (lf 958517) (lf 1107976775717486630) (lf 958517) (lf 958517)) (lf 92369916264488))) (node (node (node (lf 13221568645) (lf 810734797835190288) (lf 13221568645) (lf 13221568645)) (node (lf 101716168319113) (lf 117653516156982) (lf 101716168319113) (lf 101716168319113)) (node (lf 119311441748167) (lf 140754334629998) (lf 119311441748167) (lf 119311441748167)) (lf 3440927)) (node (node (lf 95118293049477) (lf 864774697781821464) (lf 95118293049477) (lf 95118293049477)) (node (lf 35737416572945) (lf 891797947766325260) (lf 35737416572945) (lf 35737416572945)) (node (lf 23623114844) (lf 17181032462) (lf 23623114844) (lf 23623114844)) (lf 3440993)) (node (node (lf 84023517546404981246148614) (lf 783713200205316126) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 105565532782744) (lf 1130538756467507222) (lf 105565532782744) (lf 105565532782744)) (node (lf 7449976939) (lf 14497136710) (lf 7449976939) (lf 7449976939)) (lf 783715955561054232)) (node (node (lf 1466531) (lf 7084360466799689891884) (lf 1466531) (lf 1466531)) (node (lf 141300197728441) (lf 16846094384) (lf 141300197728441) (lf 141300197728441)) (node (lf 16577872102) (lf 127557845188656) (lf 16577872102) (lf 16577872102)) (lf 95668450803758))) (node (node (node (lf 4764917767) (lf 94563100622864) (lf 4764917767) (lf 4764917767)) (node (lf 1417261) (lf 117654187327560) (lf 1417261) (lf 1417261)) (node (lf 14564376728) (lf 134149546344456) (lf 14564376728) (lf 14564376728)) (lf 3326251)) (node (node (lf 96217938911367) (lf 756690504137375772) (lf 96217938911367) (lf 96217938911367)) (node (lf 93091568025198314593337380) (lf 738675560569667598) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 8929278100447367282850) (lf 10066722838) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3309933)) (node (node (lf 10330428896601853558792) (lf 7896071241543333707806) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 2056383) (lf 2056408) (lf 2056383) (lf 2056383)) (node (lf 7449927727) (lf 134156257230956) (lf 7449927727) (lf 7449927727)) (lf 89620667088924)) (node (node (lf 8412526040113757855906) (lf 94564443029548) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 97926681115941660810297348) (lf 1130533261190987832) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 208914457788476) (lf 9076897071433748742214) (lf 208914457788476) (lf 208914457788476)) (lf 107214463991860))) (node (node (node (lf 79790579942186610048679940) (lf 105558217064464) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 1062952877763674252) (lf 1130494775062216712) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 1826971) (lf 972878683709046792) (lf 1826971) (lf 1826971)) (lf 3522875)) (node (node (lf 10134659219) (lf 85767007682588) (lf 10134659219) (lf 10134659219)) (node (lf 65424767508519) (lf 16845537300) (lf 65424767508519) (lf 65424767508519)) (node (lf 15906676901) (lf 11140464678) (lf 15906676901) (lf 15906676901)) (lf 3416479)) (node (node (lf 972878684850651272) (lf 774711501327269928) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 4094009373) (lf 1130511269615927332) (lf 4094009373) (lf 4094009373)) (node (lf 2105581) (lf 118758262046756) (lf 2105581) (lf 2105581)) (lf 810734798842003486)) (node (node (lf 1035923583082487970) (lf 864786791604420654) (lf 1035923583082487970) (lf 1035923583082487970)) (node (lf 40136939708425) (lf 1130537660042870852) (lf 40136939708425) (lf 40136939708425)) (lf 3514795) (lf 105558753960000))))))
set_option maxRecDepth 524288 in
private def p22667 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3b62357c43d08de1abc37a86b69e13143c77040a5814a122a783c4e50a1214da782c0ef01050bae2c5850105d51b5e30686d70a6d3c0e36b860c9e033a6403f4eff8cb6131434086ce8de30f4c039844d07f51b2e2b084c50dca1be436546db8df21b6a30ac6f70c291b9e37886e69dfb099c275840f1de53bee32882c2858b06d41624eed82e600ec04a46e98ac2196c34086ec87d313dc1f4467b8e1619ec1a6462782aa117a304c6270dd21822770c1b504263b82334c6691dd93be617e8ee29dbf05cc01d80908d2701843498ee29c7b06ec71e4e678376399a349cedf0cb519a606c86190d3d022634986f900c20222162c1ef058a194633486508a33148c11e85189def0bf40f84ef58902113a1f3c3d1008a0f9a043c1b5010d3bce29f8552835b06b47594ef187960c2476b8ee31dbb3b743514e6987a6147c7344eef8a261582776c51307dd3bae02a83ee9d4f1be436584c4840706ec101451989ee14f2175c2eb0b55022634e8ea2810f14647534001810e00040444ee9851a1582773c3c900560f7a1f4c3d107d13b96288856087d301241f44ee3836a146c0f84e6f8a4639ba74dc1b502b60bf474d80869dc30a2c0f74edf8d021a947514e839d06196a76ec6b90cb13b6e67a86d09db30a340f74e838d021a941f7445787a63a0a22ac45508f6115a762c5011d093b0e1848ec48d433b0c3504ed78a2e10ec1f84ed58daa0214305c6b90c153b4e0b6806501293b46295806907f53b3e01c85c49d9b13d429e4e77836639da762c1b51d8900260a9800901213b2e32a86198de21862764c009000a053a763c1b5042e07bc74c80849d8b143c02e81f09d871ba431342f9848a025a17ac2f906a20bd271ec0751c793b066b58cfd05ba335a75fc1b9008607722d7c397094e105a2d4c5af099216a275ec49b016a119c2a8826d1d771c0c331c6ef0cc53ae628281e49d6f036c01046d78d021b5a2f8c5f10da107260d9802f04d2072275ac0ff025d3ace05180e68b8b028c06245c18b82133c2e24205837614b41024eb1874e39220d6c4b3035919fe38a834d0d1e19fa33bc6f50ced39161d58e448337061c0cd4eaf8146030a756c18d030e030a755c1bd04b20082747c0551d1d3aa66f9833702513a9e17f81f08d370e9c1e045f18be21a6c1f74ea58026137a751c51b07df0f2c1f743e387a20f8a750c3cb00c20fc274fc35506ce09e274ec1bb0a52137a74dc1f11d3337f43014e97847214a403382009d2b167c2ce886e9d27020c324c6490df21812336c6f10cd93a4629b81ef1bfa1b42334c6f70cd13a3e1e583ef01061a6c37b86029d1b2dbc745c5c916d93a262e48bce9d0f10cc38086ad8dea1ab2742c3d11d0700fc1f4458f89be17542c7848a9d031af425c46f38e02174c2fec5fd0de539fe24985d887bb0f241ee4e7d8c8e33d637b869a99df39f46778d05041233d2677c221042a33ba73eccf11a2e083c67f4e7b8366072273cc065012139de16b84e70066072a053c257014e039a065c147096206c2063c0c7000e032a73ac183073a04dc0d14e65872a3992233c3810aa2177a20bc4bb076e104e36186c50d150f1e0c481ac878b104c2338416835f123c25a413188f211c40d7412d825a00240984099878e0d3c1e240978132001404b45f580920f922f9c0030bea17ca739c4bb0bd239c638486ba8c571bd43154e6f837608ec1014e6d89ce0722735c0ef00aa013c6894e5b87a6396a734c44307f5399e29182029b5317346d44e6586ee0eda33cc6e90cf10fae1e883ea8dc70f440dc804b0041112637b86e2883b106420e84490915398e57c8af70915398672e86d29cbf141402583e68d331ae434c4e5d8df2192272dc44507f5396607f804705da04ba71bc4430b8502a60c680a88c7738dc31d4e57839e0082322c421083e0a9a300c645097618043634e558ab60a9a729c6bb0975394629682029c9f06ec10241018202053a726c0ff029d392e07282a69c93095c1534e479c7212ea689ccaf0842344a722c4b3031203940d74e43837614bc10246958d2a184e37886129c6b061c71a469782321a5c311c6e90c451b7637886dc9c83162c2d24e3f8df21a4a71ec52f040538ee31886bc8cc31bfc3304e398dfa1af271bc70b0df51ac636286b09c6b0e240cd4e33870e3852718c59f06fa1772717c257054538b62db8d689c57131c2df4d279a92173c6934e298bfe1c12713c0ab0a8e3852712c5250b7d388e03c8c529c431c2437d4e1f8e1a387637e8e109c370e1c1e04e1186f6384270cc337078137c61998df09c2f06f40df836c9c2b095c13f4e138b923522708c49f0b3e1772707ce07076918c637f86309c1b07341ebc38b04f1037e06f81ae87ab0f541eb848a9c17095c1c5836c9c13060424f81929c0f1bf43424e05871a380e09181989c03127c2ee4dff8c8e37f637b86508d1b180434646c98be21b2426246678dde199a332c70b0cc937ee0c481ae8dfb1bfc37e4df98d0637de385863a9beb1c4c321c6c50c851c2638587089be70cc46f8c385078137be1c5827a8c6f1c2438586828c3b0e541ba8181055e0edc058868b032a17fe2ff863687770604058819501ea18c437f861c8333061c0cc43b987760d041dc4ded830212541ba8192897f060c2538397034512f625f8465097937ae2a283670915) (ReplayFast.packedGroup 6 0x6527f6c12305e90aa625783f7084d0a96154835b05493f5e1c68fd688cf124472384669fd71bf47c74fe98ab6079c1d382a29fcf124c7184fe584a60ac43674fe382363f8621681049fbf0e9c70c4fdd80da07f221bc4370e013f6e1d284ad0bd13f6620580a89faf048c0cb4fd5820e3eb27c5c3a71be119fe2db82c90cfe179a2f5c5d31f16179a0d3c5eb1bea069a72ac0cd1ca919d61a6867506153f4e33381e905311ab62a8849b0bc1183e24d8466886f1ab421b45f98bf2183a7e8c5570aaa137a7ddc4a91f753f3e1cc85e69f9b1c1c7c74fcb8e123f262528f869f8f168c7da4fc5895a3e1a314c4970ba618a42ee4fc385923ed27e0c1e706193ed61be8fb49f7f14a40ff4fbd8ad60a8a7ddc5b50bcd3ee637d8e309f6f09e427f81e29f6b0b8433887010bb905f619b808b02f93ece09182f29f6307341784faf870e3e227d6c59505e53eae0f4830c9f5301b40104fa787ee052422a4fa58b3a167c5114fa39f0e167438686fd1cfd3e8619185b71f0e16747c64f83847e3e0a7cfc4971c613e762ce85d89f370e942f38df503493e6608681929f2f1c347cac6fd1c613e4e1b0827a9f23125c2ce85dc9f1f16747004f8d8ba63e2e2fe870e9f130e9c1e145bb8b76179a7c3c39f0b6e179a7c2c337013118a62fe870082bf18a40af4f83807a0252358c6b10e253e06381867d082918a631886289eff011c0ee4f7d8c3e19027bdc4f3005d3de602780ed00fd3a4e01480ef1d263db2735c0851cd6000277cc4311df13dde28283e69b4701b46d14f75808607827b9c2d703893c6e2798f1a9ee312c46fd4f6f80e2080a7b6c4e7005d3dae34283b49ed31434200802909ce3d8a7b3c02b01093c3e012804f1e1d3d96222870a9ec71b5c0414f618832122e220843f09153d7e02283e49ebb09c41b64f5b89ee0f9a733c2371ccd1ade28a86b69eb30b9c0f146b58a2a1ad2278c2d909e13d5e28a802501d23d5a278c4f103953d5e14b80831eab3a640f74f5389f214f27a8c5230a793d3e29782009e9b05b473c4d7d80b235f27a5c43908b500be01782631cf53d2601a82d703953d1e21c83f29e8b017417e81f09afb02740758d7c9e87140c0f14f4188e2114a70ac38b1c293cfe0a181049e7b13e40f04f3b874e37ca79cce5d0da614da22bc4f708ad3cde030851b0d6d3cd67848646858b0164145850f05893cce28281e29e630e1c1e0835b04fd3cbe01f83e49e5b01940b5808e9e5700f40ee4f2989660f1a78dc0371e36072a793c50f043607ba6bac51b00c20a346ba4f258a52393a6d1c29f1b453c8e25c85f70d793c8614785608d2b0ea41e140bb89d60274018826701761a541ee4f1989fa0faa77bc05d1ded3c2667a8ea29df313bc1ef4d8789ca1bd26c0c28b03dd35f61458d808a3f147c29e4d7187120662349c2fd0d2535be6b78d871ae208546be4ef1813a17ca770c03f1dbb13dc1f54ed797022e0c2454ecb896606aa763ce9b09ca00d43698e3f07bd3af602c828b0a1e07ba74dc4e50a6d3a4676e8ee29cdb016c6d44d759aea3a8a22fc16d08bd37ae2c984de9b533a8c28d828b1ae9360606c8ecb03dd35d6352865b03dd35be6b78d81042235d26b7c219045635ba6d1c5290401000e31180029a4f12cc6fd470b8a5e0fea37fc52d0b7d002603580088df3014c76346f7842e3a6a1ddc37f07751bd62878e908ddf138478c46cf87023af2366cda91b451b162eb8dea8d87349c6a746b9809e3c2235ac0531dc11ace0308ef08d530f2c76b46a780c23be2347c1b31cd9064e0c081928343060c0d041a5830606920e3c1b3038d07160d981c4839706cc0e54195830206520c8c18103210f861e483e0834f060c0d341a38306068a0f9c1b503e507ae0da81ea87e30f2c1f841ef836a07ba0f6c1b503d9037e1d580de87e70f2c1f946398d1e18e2310c68f0c41028636280a08d031b14361462d8d8a18b212ac68104a917ee34085fa8c1b1a0430645f98d7217e2351c6b90d4519f637786a88ce71bbc353465d8dde197230fc6ef0c3d19c637a86708bef1bfc2fb434d8dfe0d32237c70b08dd197e38586728c231be430845ef8dee17ba262c6cf0989183e36684c488df1acc23745f78d6a11ba1a6c67d0699095632f82548143183c05040038bee000a2f7c5ef000517e62fc80028bf717ec00142f982ee0be2771c0611dc53ae60dc8eb89d2f06ec74b41c989da0722751c0611d45032e0c480ca9cef089473b45f587a217d270dc3a71c35396e0398e5a820b062c08245938baa164a100c1bb040107fe0dd81fe832f061c0cb419d830e06720f2c1b903c9078e0dc81e283bf06e40ef41e1837207820fec1bb03f90f961e883e48a8b175c2a243fb87a60fea168c1bf05a107760dc81dc835706240d541b1831206c20d4c189035138061c18e008de314ac3784e6f80e239ba721c0751c85397e1e88e5e9e3f0084268820085030504010427d84fa0d4c1404e91842a3a42768c3d308863b4278ec4fd07cd3c6e169812e8cb71a0432d4f19845614da77bc2191ded3a460da828d1d213a0e2868e829ce712947394f179db614da78ac48108b13c4e0dd852d03fd39460dd8e509e231af4355c6ff0d550f7e1e483de83e306d40f84ef7836a143c77b4f0f81d2020a786c07104093c2e28683ee9db3037401046b7836a)) (q (ReplayFast.packedGroup 6 0x1542108ed684031c74374872b040e29f410f82210402148c548472b8e561ba45b48b890392192c33687a7031a06240738ada8f57129c7f8472b8e3a0d541b3827f02561ba45b48b8908f211fc24484850d8a008c5578a6909da087c73d86471bfa1cac3d58ab300a61ada3d5c53f155e13b4011821f1cf6397436986470366002c00687b11586148c11d87ab15760f243da86c90b0a14ec26f47b58a22144c5688abf1cd22b023d5cab7155e06cc005800d06aa0d8c02484f7154a0bbc26f82d70b0a1eac4d7855f0d911ec628485370802390c55f472b86aa0d9c13f818d03122a8c4b8471d955604ac01f835506ce09fc3748b69171206340c4871d0e56072432586dd0cda3bf43d380e715d11e9e14780eb05851cae01f818d03122df420789b5051e039c56f471d807e1c745be840f0e551c76103803f04420824395840f17e61c745cb472b8e5626d238fc08d1632043c45046e98dd22da238ec52304011ba60c6818b0dc604ac01e835506ce09fc29f871d0e3e2aec53484eb0dd22acc10085070a462b0c116900c8dd3084c374471f84ce1c7c20789b512f21cae15a885e8e3f099c543871f172e0804297852317d62fcc200822d12ed1c7e146821312e11c76023803d031a062c3718023040e074c38e82670e3e2a1c58580ef0e562e5c146851500a60b0c32881ee8e57081c0c6818b0dc608cc11b8bd317e60574284872b0dde3c0c735472b8802390c5f5471f84ce061c20784eb1dfa26d447589c10dbe0a3434c83dd07c204545818a6f046e100c589471d840e14fc01e818d03161b8c55d8a6909d61ba455982371586142480646e9851a145402986e903dd04ae1aa836704fe062c1ae818d0e3a1c7c0dc81c10dc6406c395802107a61e9c3d8826702562b2c55d8abf15664044151828d1586090c53483ff0f8d1ec61e98367030e0d745638c3517ee30343d882a3174a0a343e580b70eb11ec62898031040e08d411b8a95184e03bc1ff805501063c0c74d47a796ca0d541b3827f031a062c38f81b900421cac0e0871d06ba04ac15187a68e3f1c741aa836704fe062c1ae818d0f6e2e243da8c03054606ec010871f1b521ec4561858115a536a61e8840f16a11c7e5c481870eaa1c7c5634c0397121e9e3d38c030912062c23f818d178a06ec01083d3084d300e0c6818901cd2a8e14780e715452e265c4900f158d2e26131826717112f165e2828f05162ea25e2c48908fe11e42428ae115eb0a3473147b786aa0d9c13f8bc50f6e2ad238ec35506ce09fc38e8bc5156a1cac3dbcb7904d2062c0c687b5081e2edc1e8901700411cae55a8bc506aa0d9c13f818b030e06340dc86e300422edc20787b70ece02c4395471d86aa0d9c13f818b06ba06346018af508460a84809871d03721b8c80d802107a640745598aa315762afc02c8da907fa0ffc561824314d14076133901f0f4d1c761ae835506ce09fc601842305422bd40c5818d203a099c38e87a700420f4480fc7b5081e2e5c1458ae8a03b2acc5518aaf051609943d3471d86aa0d9c13f8af5030e099c3a987b501661c72809cc03040e406c2bb9012a037062c0c681e10372132c0105019872e0ed23dac18b031a1ed43db802094fb4064104821f14f940665bb821314f1404e8098221042a2dda809cb8704122e8257ac35506ce09fc601818b031a404c0108af517ee405e26683ea95eb2e940dc8b8904122b1c7bd86471bfa2bd420f8c0c95eb146c0308af4a0270d541b3827f18062e9456383d107a62fdc60680310a3601848098b8904c613cc1048e7b0c8e37f457acd8108462bd2809cba507a6303428d83d117ee00c426581e1040e404c6138243152a03bc1ff8e8ea027081c5d283d3181a018428d83d117ee0ff480986a307dd404e030851b031a062432c8ebd03de2bd414180e69807062c0c681bb00420f441e984cb18062b1c5fb8c0d0062404c5c481e1040e08d411b8a95184e03bc201850d1d1d404e0c382632025300e1e883d30256099427687b718062aec55f80370aee2b0c28683fd202b088479ccf390d1d300e20783d10af2300a095c4cb07a60f440c3812b04ce404e3db87550e3f02cc38f412b8316061c55d8abf155e13ac0f08207046608d411b8ab714d22b0c015840300aa143429b86d50c1602140aa815d02562a923d8c35506ce09fc5638ab503160634565901103761ec401082070442132c0f08aaea0232b2c56384e106aa0d9c13f8ab503160d740c68ab305460a343d38265155e06e4371802115760f4c55f806107fa1bd23d3c18b031a1e9c3d180208f631424270818b031a06ec01083d107a62aec55f83fd0a6e1b4467a8eeb0f62403e1328aae9dd706ec0c5818d1dd6081c1168a69007a008426581e09dd706340c586e3157614240dd900d00420f4c2658abf03c20ff411a8eeb14d140360c6818b0dc62aec011803d008e29a455284031d8e14dc21886d5159a182c281900d02ba2adc11981dea01b02147bc80551546402e2108abe8f630f4c55f83fd0f61077e17481dea01302dc0ca5007829605340105005894a060424a85f6a007118c22a5001894a3f247ffce7109713ff626784c70b553fee258814703553fe62588147078d3fde24a8fee9feb12547f78ff39c7612ea310c4bd01ea18843634ff18c02069278ac4af1e2a109a7f7c37f0162) (q (ReplayFast.packedGroup 6 0x89c2868b7907de13fc4e086a5009229a455a860d000a0094040858502ae2c1a3dac7b5045e08b45d947b58f6a2f024e0c043138129f653e8b9116f20834540485d90ba29d2557cb41044e2d824e0c4ff04ea078242ecac1168a019c5578207169201244e0885c95832abc5a6821116912abe557817716b9270613a89c09577001401c8048955f081c04b4979808a3ab21aac36706aa061c0c680c3018e2386021827a90a70ffc1f746158072024a260c18b031a06ec03a80208273238442940d7836a18546fe81ef03d6035c26081390bdd23864bc80b111c12a8e25681a49533127c1c185de952b2f042008bba9523100c5f74a8b80ea3d3a543ca87172208b45d04a878426086c5e04a79895a3f146fa8e748e3b1b64161c71d058529be1468efb0d6d046610882fd1305000e001811894d301245a48aab01d603bc56d806314e9012602489e18afe2dca4eec4fd1d09184e3098b50938300f480d49af9586098c5c34883935e2aea42ecb41043a2d32418caf105162e8205bc883106202dc42e48539056214c05b8848935f098c5be497786ce0d740c6818901ce109415142dd85ba3dca475c4ad1f3523a60418e990d6d1f1e0298f010d6d1ede0c58187008e0b9c0ba81288f6b08a45ed47b3804a00ac55d47b1891211fc213472b9bfe1ada38fc029004a2aba36bc41f0e3e100c20086d68e3f2a2c1fe8a868dd72fac27e83e28dc7013c0288aef1cb62b5a0a8c15116591b7e02a8f688dbb018437a46d984423db236bc41f17d51b1602a83f082a3062c0c4844502a119be0eb82788cd701540298bbb1c7a2e422c2c207045e089c5d98f5916f113de27b8f5085bb192403f404980922d22100c8e901662772024c04916c904ae028815700fd01261aa836704fe04ac100804914ea0b7401f8b510076099c2078585081e107c4ee8b0f07fa15dc5894585883e27742c2861396ae0ff45b04585807a00ec2c2851d0c263b322c2c18711d60d541b182f70b0a2702309c18711d600ec01e835506c6023412288a105de04344e042dd804629a401f803d15762e2455782dd0aee2b0a16ec4eb04421a3c72e86d3083e2afc1fe850d0a6d012655582010256008c07782dd0cd60124084842315e1042602a84e1045a10042868f62809301541e580ef04ce008c04e866f0d8a2fcc0258049170e2c4c0d9821f0392191c325864f0bde184c30580b9021201fa362c0ef07fe02ea337c4e1045a100428686d71e1d19ae011841f01de099c604822d0cde194c33582c30506108c5758ebd1e4a2e6a337c4e10912062c23f8479090a063471f8e5d03923b5c3718beb081e100c1ee4585822a278216ec577040102ee20780ba840304ac005800d06aa0d9c13f848908fe0d7423c8363090a1b1410082a30cde081c16e821f045a08a436e8585171a30ac36c8be08dbb0d8c2428aaf15862adc36cc4f90a46394438f458588f21224095847f090a1b141b3835d04020a8c337820705ba087c11682290dba0a9c011800b001a0d5413f80ef0b0a1b64207872a8db3099c42f45858b0a2fcc2758efd081e0ffc34cc6df0d320f722c2c5130796099c29f85230dd62dec5e984f909d63bf420784df0db21ecc2c286c88dd7148c1b184851cde394437584f90e3f137c0ef85928dd711fc1f6848508b22df45928b8f081e10ec4f146dd801600341b1848500961c7c5c342dd8cde081c1b3835d04020a8c23c847f09121214362812b001600341b182dd0dba0f64375822115221c7e29184f71ca2137c76685928dbb0b74534820116d214fc1418a871dfa1b642248eef0e3d0b76095803f0cde2da416e86eb044208745f98bd305f22fba16ec36706ba0804095803d171211e4244803b0a7e19bc151828306aa09fc23f848505ba2abc77e86d90892158428986451dad0b76103835506c6088436e840f15862a942918ecd159a0bdc21882dd13851b76275853f0aa61b6422485610a0e080a337c2010256008c33786dd0dd609942768e7b0c8e11243d88a99007e2fea3d8c28306ce0d7429f85610a261c7c01f864517d51c7e1b3835d0c8a2a2a36ec35506ce09fc141835d054e1b7438f853f0f6229a477e86d90c8a11247778a8a8f6300f45a0471f953200f45c646dd89d6008c0c382651cf6191c325864f08921b7434c87b115962a64207803b11d625e438f83e08f6314fc2b08efd0a26402a38ece5d0cd51bae375804b007e29e2375ca87007a2df2337c36706ba080415382830256008c3378b890e3a13b473d86470c96112433682c306ce0d7414180ef1596191429f85610a262afa337c36706ba080415182a7050604ac1aa827f03160634371866f01de2b2c3e386450a7e2afc28980550ac20fbc35186ea8cdf011c0c6818b0dc60a0c01181890f621ed43db87c704ce0b0c335866f0db6182c77e807f161605540ab87cb9d922cb23e3cabb07fe402a3dbc18d03161b8c04186050c06181c71f8cf50cda0b0c1338abb154a13ac77c8acd1dd62b0c11b85231d991ed65658bfb04ce103c4bc81d3046627044e6831917c11ec60c6818b0dc6015480587b1084230423d8c267058619ac36d8efd0e5710845f5471d8046122423f8479090a2e245578b8d01de0b0c335866f0db6182c77e8b7d00922c04374871d00fd1ba60c5818902aa055c0a78b2484031ba41008b408e3b) (ReplayFast.packedGroup 6 0x3fba136c0b504d9158e2b1856709bd1f1e1c681988f6f073412747b5871607642b4c25704f515962b2856909bd1ece2528fa28cd3016c33442c5842a0b123d8c05510a504ae013812a8e3f0e347d9470b86f63e6237bc0251cd51bae1c58fb08dbf00cc7b94255844e1b7a0c2c0591b0102860c280a0836f06dc12a449d86fe1272335c4ad0cd516ee1cf85ba87b30e0c1ec46e980d218520efc50303bd1b8e01a8ef88d5b0e0435646d780e63d9235cc2151d791aa602f86a881bf062406f4573896615ca13ac4ff04e91ad603a870a8d67012c75c468f874a37dc384868e8d3f0ea47fc468f895a19ac0d185b10266114a24ec49d201119ae1d285e68c270e0c24f86310dfa064c7ea8e008b7712a42dd460386e60af41d9458d895a37dc384858583460c042f34311893a0c422b9c3ab01ca06c2279c4a5097107de0fb84df0baa0b3470544c3859611fa0fbc1f70ad238ba260c123066a0bd4177858d0596137c2b4847e89131c242f485e508da0c1433d402d834a3df407b4003813a00b40014485897239c42f3435186c20d440e6827a88ff0a8c15380a31f5111e61bb8f9087b3127c0ca436780da0812188c0b3032909d6021827503c90c3e1888345061d0d8e0298f26853f397478d41ef80ca03fc0b28152831b110c2e04151866e091a000c151000201a455d8ead0091032609b8b2080df02440498177049100060008a75157601bc5b2836706ba277475680c90092019c03182a103de06345a441ef80c62b6a0c6c0670c262d14145886882a3000453a40d7806e13cc73d40c99d5a29a2040c0151d490006000806f8afa2d92011c4f31e91000603b808116ca0d9c1ae806f00023c742618b610802100c5488beb1d5a001401180410dae2c2c5fd8421054e2ba407680c90f8e390c5cb40c982aa055c0a8400196c201bc03b8b6501920f4c0008023005600a401384c11e3a035a000c0c9083e01bc064800107a602040c684c1008a01040218bb703de03b42108ae8831b01bc0648001031a02045b28f1d172e25dc0298bb715d203b40418bb7178a0a7a000c06f000206360028eac8003032420f800109ca0f64064806f00ee02041b3835d054606345c88bc91d5a010c125842106c6261a0c6c977178a0634027829f05d703b4041429f8c06182c6fe86d51e4e16120c6cae1053e014c37a400181920f4c03784c1008200045a480ed031a108456a418d883e0f4c26080430a5e01d4272808101da0a7c17585090da61b547638e5d0c16063404284210dc5000604080c907a61304037804100861394000841f06ce0d7423c82a71c8511e606682eb9e0e0a7e244847f08f212142108e62800300140c486d30daa38fc72e860b07be020c000805102aa06347648afc831b063437441ef83122df458584e717f6142429b86d50c16000409581550f95063608881ca81af2df458584ff138209d40f282e7049903260378b6501ae07bc011802b0052061c0c680c904ea3c645be41ef9d5a07bc02180050102097c14f8e5d0d1e2d0214fc29f0d3a3c2c5ab429f831a062402a8053009e2e6c575829f01cd07be0c380c681af01bc040818701ae015428681ef1d5a031c011804304be2e343478e7d07dd07be2868081030e07bc75680c700460114021825f16fa139c79c41ef8a1a015404085f11e0d035e040818718223ab44bc80c70046010c5f5825f17023c1c730868e80df02045b2804914d20014026806f01ae01b433581ef05d62acc01280830c161b5478c858485d7020402480d700da19ac5b2806f03de1a7c035804d14d2143c35987b3004a009c55a8abf155215cc5658aa50dba1bdc2718ab705d62b32359c50f0092013453480810106180c6fe8f270d660a347478bba8d6702042878a691d1e304234fc049009a29a45e08ac3174230ac01288e88cd7108c06b457395862aa45598ad108021aca2a1c4e507b907be024800503de302420186ea83df10041ff8f1917e5035e03787b10ae62d92037c077009201d406b824b06ba01bc1b382a1009a00140408b65083e3c640f78ba116ee2e445598543172d07be024804d03de2f246158b8d15962fec2a1c4031d2507be38f8e9f0092013453481ef0cb2182c0418543052e25c42618883080626ba261cbc108062eda0f7c5150d6e07bc1b1c29715c9035e024806f00ea01cc0268a6900ee02041b1824d083e397c06b8bc9176e2e445728bc1156a100c7ab40d78102035c2618af715e22b846c38ae88987130c301860b1bfa1b542c286b90d6a30aa2c2cba117523c1c5cb40d78102397c3d9854301ae100c5488b97165a1edc35c8b0b0cb2182c09540d78a861ecc5618b35174220c404e80d68a872bc42018ae881af035c60d86030f6e04ac58944c39e1e2aaa1b1c36317822ad4024806f15ca01d45c8804d0102130c7ab841f1791130e2018e5f176d0d8e024806f00ea02041b1841f17890d8e1ae804900de0d9c03a82a114d2212a040cb65040e15f442e8a87155e27040248075040e15f442e8aaf13820124543806d10ba122423f84270a8615f41038363090a2a1c29487b51ede0204116821f18122bc459a8b870796015407684ff138201245618015000a009404e8e9d03c60b9c1748b130b2603f4789828301b2185c30c85f30d3e130c4298e5f17e502062be8207152a2c9c5dd8bc10cd6)))) (q (q (ReplayFast.packedGroup 6 0xe2c1d580df16ea385a067ca8108f2032c067807d0a6a08c450781e91689033e50280d512c5032e4c580d51255027e067809f019613ec098839906ee152415e8347076e1a0c38484c28a930e641bb89d309820c7c2a0c85d0e2913ee1bb809f01960e6456b83b70d0a1bf42a486830e1213041a384c392d23f1452044c18aa6274a098c123075604c47fc808d08b605fa098c38d07563f5c70185c502610d2e1ac8361098503966fa81a281970e6404f80cf06ee039415e89d3019624ec1a5862f0c6216347b540cb813e033c07282bd13a60eac260862f0e1216ec06589ea8983033c04f80e506970af41a588ee81cb0e641bb83b70d061a143848631166a16ec07284c1095a15cc5c044c187320ddc1db86850c621a0c3848f8716690d2e1bb831113c903965c3891c81970394065409f819e0d2c15f809f02460e6412b838b06ee15040e68e0d164e3fb413d82ef017e1bec38384fb0aaa06fc1ac87090d1a13041da87f50b1a16ec3c68ff9103d15061bb879f0f42265c4d3849b01be24ac2a085dd0b0a16541ac871e8a830e642a045858246269c24d879f0bbe17742a385950f6a1c7c1b282cd15bd037e1c583ab1fae380c05e80bf08e211dc06f818b004107de7ed8e551545027e1cc825707160ddc04f81cd1c1a09ec05585470aaa155c00085450bbe1bec38287070bfe1a341ec8b21076a1ddc3b9858d03ee0eac46d409f87320a0c1bb88e3132e027c57583b50e1a18f42dd89ad0ae624ac25685848ae7051c2b9434b819e0e641418a9506ee0e641db86850dfa0d2c5c74adf964e1e8456f85650a8e2b825c7c905063e34425bbc5df160338a41ec4aeb8dfa18c424f83d90bbe02ac2a38e1495bf177c593849b134d2b4e38285ff06212a561bb809f076d1bb62ca85dd1c0211947c389048ccb123470243038bae096c1b641ab830637dc33283030cf5033e0678acd035626ec1a38a0a83572aa40678acd06ee0edc34286fd0356152454a80d50dd92a565548acd06ee0edc3418df715461bb649d834712d1154e7e2893a8a930e347eb8e0308e212342ee85950e3e3fb41ac8b76878b12b454a41ab819e2aa45668377076e1a143188b350bda2baa067caa906ee06ac1e289fb128a154c06785418df61c1c0dbc58d10b9033e25681230a8206940678a0b0936060c12f83770bbe177459385490b2a2a0438f83b7058e1a0c33d8709036e3f6c33586ed1dc915061bb863d1bee1bf43418b2715020eda1e2c377056e399434286fd15a60d2e09183c483570e2c1a580cd0a821f3c3e885531fae380c05e80bf08e206ac140c1450501154e4fd8aa90aa515061a580cd07160ddc15b8e650d0a1bf42a081231c0611c42468dfb0bba0d647d64541856e399434286310d061c241a580cd06ee2e3c0838e09120a16ec7fd891c878b2c9c2f68b011b710d2e1c58aa906ee0d2c0918fd7015615045058a0f15be2a040e68b2705de2814381835107b619f42a383c495bf0ddc56583b68a830e2c701848d1fae02fc05e80ab02460ddc15b8e650d0a1a2437e861f0bba2c9c078859500ee1c7c0bc81bf059605146888adf00410d2e5548ad30aa627ea04fc49f0716097c342834b0c621bf41ec83111c02177c04f84e90a812b4e1bb82b71cca1a1431886fd15a62e3e15b8e650d0a1bf41bb8b2717112e360318092964f0e2c0e68b26971317b45808d328aa723d424f8377063e0ed4342855316f12e1e3e589ea970324ec3e588da96fb26ec3e588f4966b2cd44e940e181c23ada593c2ef05ea0d442ca85470bb50c6e32f866503d20c6c59346e1839a09222cdc4791485154e34286fd0c620e2c12f88f51c020f64188834b0b3602b42a0c541036e1b842a9434b8d0a1a0c0c08613058e19ea149c34b05260c325bdc3a103492de637e85de96ef37ec02185c496cb038c76c418b83160b2c7054b61820e048c4868b5d893e0e0c5a681928c5316743144b5799823f746cb4b5183820bba5a6ce291c0118d63318634968b03544ab4b358f962412580c32b16012cb623c89aa964f3eac1a58298964b11e45074b21920a0c445204b1983ae3aba589ceb3000a1712587c0bf00412c2e2d282f0960f16941794b03865a0c7c45c4b01863e265a57ecdf9076d2bde28185a495e30e541cb894495a7041c7048ad295df401c1e34aeb863e34ca574c59d1ad52b964e9831d1149151624d849f122d1026204854495c3095c1c58e2f054e385413d81bb014601b41aa81cd03ae080c70584d10596008256fc7f506361e82181c2990606068256dc7cb0c721c1c7c78a5685ef165417b4ad7857e0af44bf4ac185462b041534abf83322afc0cd4ad582460bda569c47912352b461cb839312ad2b3615b82bd13752aa61ca8aa8958f2b1c15e83470772298c565c6850dfa11e2563c37713a627a41c98e0f08f12b0e0368e50958301b41014abf8082031255dc19b033201042e24ab7857a0d1a55aca03133e0ad46578ab3933e280c51c8fdd155f07a415a8cfe9557029c7598e0c95530e4c4fd4aa58146383254ac0d503492a460dc82e903b237aa543c47912360c445314a81857e0adc4c549af83d236824bcc1e912ef314c67f88e980ce07f2441c32d1a6509b62a8826c90d30e4c707485d8d1a0ed21a3c3770c1e1b3c383834710a71a341db4831827612ac0d147cb893e) (q (ReplayFast.packedGroup 6 0xcfc05682f79406258406a8ab4835b0cfc0568a03035a0ad41818d20835b02b418181ad04b30cfc51c8153096216dc2e08d6c835b0cfc056899f060602b419f8a390312280c4028807071616dc17b8b751ada24342e08597035a12c41b683c704b2401a17bc383073607341c58d0f1a420d44142828d091218bc37d82f6860702b42f641ad86c20b2c56340fb8e0e1782056c555015a03ec1c583c306620ccc0d68303131627ec4568945026e337c66e82150b023382181caa50ae6018c65780cb01aa2abc4ab41ad8786019403585b881f70e2c1e18331066616ec07d81ad1d662d5c18187a1931627ec456894500f204dc62640fb87160ccc19885bb0786075c04780fb0ae706a4552889d132e15cc49545bb87863b240a7808f002e039c2dcc0fb060706a455280cb195d02b605684b302a506b62bf827c83532abc15a8e231171054e1e3806b1bf502b60c4855506621e841c583c30666054c056815f0b2e06b470b836d1d56047c0cb81a904b2165c1c5815f0f420c0c803898b115a117403c8c5a835b2d2c5a38a77035a084c4c545978716049c05f819686070964803845d1a2a0ad44cb89ad0b7217046a8415f811e2d5c01d8196815b3ca42aa833106660c4c09980ad131622b447a807902be043c50740ad815a155419883330626025c18182b5132e238c1c185678b6e2e5a181ccff18a633c4106889d00f6268a139c6fb0e1216ea056c1530312155419887a107160f0c19981d705ce023c07d81ad06da3aac056810508f60f1a056c38b0aaa0f0c198833303ae023c07d80ad1a4d040e67f8caf052e346a07dc98b115a01e46288c53042a160462e40ad8aaa0cc419981d7011e0b9c17481b902a606243d0838b0786040c28381ad06da0964755827104e6401c07d80ad056a265c4d685670b721704686828d1ac902b60668cff18a6332c68e8c931a3206d4029802709d2344c21183cb1a3614fc0568aaf00f222e2056c8e30b2e02b42fc41ad96962d1c146857916d5040e0eb81d903720e2c0c4830309be17541b682591d56401c08185c11521054e2aa83310f420e2c1e18333037e0d8416682cb05ca09ec13c81a91552054a0d4c189035a06a20a9c7a11736054a3d0c7d10fea2abc3d04b9b86263f441fa857b0ae233bc29888e30b620e0c5cbc62913552d5e01c808e968b03840d44aab83fe2a141158a928b0b11c423a842683ff2a0c5da822f1785039654581e703fe3efc78981fd1fba148c03880e5154a2aac2c280d512ae3c54190896f0b7236da555c997019632ac5ab8301198d16166258b57045e33121a8c49f07060d841a885851c19029e0538eb304fd2a9615a8a81932e032c3cfc92b0f1b16dc4754555867e2e5c0e6879f07160f045018e430aaa093c2918e4f00da01c40d4896101aa31246578cb501de32347ad8cb307fe29322aac38b078228e45cb81cd0f3e280c402880700ce2a0445f878d12c22aac06a8137195215540a7478d9e521e340e6838b0aaa2d142588aa51bf51e360e6838b007600e43c64aa5a00e3aac5524a818f3e019c5408b9707160f0451c8a03011a2e6c4b08aab01aa32f46588301195205b465b4b978f3e0e2c1e08a03133e0ad468881e703fe25dc291822f1a2d1e7e1c583c114720e2c1e08a03172e073412482470f3e22fc1918d111a020a2c1468cb11a5a15bc031830f174300e4048479f87160f045018b97039a09241238807011a022c5cd8961155603546578cad19620a3417e8cb9195215bc2aa879e973720144038140972f0e2c1e0899f155e28e2072cf1501c92e460318ad7011d2e3e1c18e090c723f325c4c06301262b5e00380e689572b5c4a240e593f628444a284ab074a16ec09d80e4970f2e1c10c821718b92e1e682822f18a12dde1d18fba82bf0e0c0af8e0895af07a456b4ad3893e0e0c2a385e115a6294a0a0c4b3078e05046fd4b4580ca054a596c323117d2c9e01c827893cb095c1508e2f019a156c4f28aa2964b0ea41e04b0f854e0a842948ae180ce080a56fc1fd1fba01c40d44ad786423402563ce0d155302f45874a95994a31e40748cc2950f093c1248a8180ce081219fc3af067d27966fa8fda934f190c3898fc48f6b3b24796477784ae130a2abc5570f690cfe3bb825707160cfc0e6827b0a8e0ddc04f8b0307320ed434186850e121bf42ef84650936179c2db8a4089870eac261481f817e09e23cfceab04f51e36706836105dd1dde04f8b0315520ddc1da86850dfa1ddc15b8b248eef027c3b9c4631a290cfe04f833f17111a262568e748cbb3c4c7df8e4303fa3f740388f148b370e4c18e83b48b0b02ac2a38b768ae704dc66f42f79c12380408382f68aab0b2c07f82ee8aa70ddc2ee45498bda2dd229ac46d0bcd13ee49d83c51375130e2b58e4a876703846fd42938526179218dc2bd04610c3e0e6827c8283050407041ab81aa06aa0c8c0b1192504c608381930322126405889e881bf049417740cf8766180c1ba88ee813f027c18985ed16e604c40678ac706260ddc1cc83b50d061c2419a8d21057e1e844cb80df1f8a24aa067c09f06260cd41bb8399076a1a1437e859b06ee0e641da86830d0a1bf459686890cba11e42db8a0f1502197c0f4831b061e033406781331d9504c6098809e846317b4690413186ee0c4c1cc83b50d0a1bf43188a8681bf) (ReplayFast.packedGroup 6 0x13ee05680c6868f3ca40328b56853302b4067829301e2178414c8af1068e13ea14cca0313b628e44b083a304a60e0414c45e1819e027c19a85e081e302b4067829306660cc40728a810ada01e4078897912ad0a4e37583310525199e4d189ba8ae7033c0568333013e0cd41498a031472267c2f68573135d10f6358843c87ab2b944ed43b389660f541d943b786e60eda320c5b70d0d130648b8f7505dd0c162bc8426819f033c44184c10bda0e345924299830603541e288eb0c7a19041a68667060a0a62260c883098217b21a3caf106e60edc3418df7068e1b3c3d089688d9f2514456868913f51306067838d09820f0230ec6fb1f2113562db862889831c7c26a80ad07221304072856d04a61b3c30e859d14c51c7e26a80cf071a02b438f83c093470e8c260471f8722130415880e489ab13540678883071a16041e080cf02460e341ac871f122e344468b85a50b9a162c68f44d5819e048c1c680ad07820d641c884c10e3e245c15885a5141627ec26a858b0aa216dc2ac8d60922f0bbc28182f2910702b404c82931a411f46205842685272b341498a0289f7276c1bb81ab1bf213ea343c3230c5119861c08f908c5f092412780671c9d03c606a83a30f422a0430d807901e118763e885d3948229e44b4456d917215b444d4293856e0ac44ed426b8e1219aa067c26b019e220a135c385164a033c47a83a3015a23bc1c082530562236c1e2863d0cc209b448b40cf893e033c135861d019e0ebc04f80ad159a22941ba81ab0d0a18c42dd89e884d702b4566837516fa18c434281ab87320eda098c39b0e12197c149867a819f02b40678adb13b5033e1c281ab164a033c1d185d30562094c09882c704a60dfc0c0867b0c5e1f2a098c0b106fe02b417882f3038209ac09845d3815a13020d5c0ad16fa18e43838f8f141d033e05685950356268c48688f5013e2b341ca8891065a033c34385fd0ba616dc4824883921a027c448890d0bda220a4d1c595035602b431a89db13760dd45668395076e25de7038e00903f0ea46fd4807821e2e3a3e8c3810d5a3aec13646ed8a5616fa0d5c385164a06aa31acb4d0f9506ae40f8595015a0e8c3e884c10356201c46d41ab8702094c15881ab078a1bec32187130dd909ae31a826a898313ec32187130981207e2ca80ad103d22761d48df0844b08946cd40fb8c7203ea40fc8f5169a2df2403cb4d17011f4659a89570c5e0e8c3d0cdf707891e7e5c38c551a02086c69446eb8dd60ac415a897e8dd7262c15d89ba8b7712642dd466f9d66001475745e19472267c5018ab3156a2abc06a81fd12c205160a28eca8b77043c0c9456d81aa1e32204c06300ce0a821d6c56d04060a8219fc62f053b1c247e241a998a606a403c88ac84b331f46d0820d1b0906b61f58e5f008a09e209dc38b03ae207a065c38b03ae2c9a056c33f015a032c1d383ab12c228e40d6813b066a16ea09dc0ad01960e9c19f8a390756258409d88bf026e06b4189899f00f21a2431f862b02c504ee19f80ad01960e9c1d58961095a28e41c8838b0b6e3f14475870d0e26033431886430812068c09d8a59095e09641d6890d053a38f4213847503310eb605680cb067e0e9c1d58961147216dc1d688ea835b02b406583a7067e28e41d5896106b20e2c0d681cd0dd60bbc2ca8b610b7729e445f41ad867e02b406583a7133e28e42f681ac8b7302f4054455587060c42255c229045a084c6d243ad819a0d9e2b582a4842f163437d40cb815a0cfc0658217095628e41d68573047217b42db8d2118c635b40768367197d12ae255838b015a0d642dc81cd05de0d6c706804104f61bac2ca8217067e032c402880715a6243408f80bd004201b42aa45b9842e12ac2b9cfdd03fa15560388eca8957032c1d680ac891303847654409820e048c48683518706382210bc33f0196280c2f68a390b6e34846b68d0f051a295c6b3859d1c4a162c6b540cb815a0ea4065833306620ef418180e5056a3482072c9fb128a29e445640cb815a0d6c1c580cb039a09ec2bf8098819702b406583a911d20392102c12302f1032e056835b0716032c0e6827b049207ee2bd8098819702b41d483910716032c4fd899712ae0ad406a84ad078a18f432086310c3e07ec1028123032e344467f80ab042e03c2102c997072222e403c802c83f724141c18b20819702b41d480ca83173f4420484de819702640c580cb0642340468882150b0234a20c5c79f0f1a12aa056c0ad0ae615ac0c5833f12c228e41cf80ad04ae0a9c06689a7154506b61908d32831707ec0d68351037602b412b838b0b2e16e42688529031611fc13c82e7032d07ee2b981ad06620ccc1a880ad04ae16e429481fb0a463ac410280cd0606122403c8a750aa91226244889a8b7302b40d6833104ae15ac560418b823e062c23b87c68ae73914056455598a629dc62e8e0b04420b94627420587162d5c1024489874a2a8c31e86430e2609647e2890486a302b42b58e2e85ef0e944f2425987062baa102c66f011d06b670d80ad867e155405681ad040a25841a882f6840b0cfc2aa80ad035a28e42db85ed1ada096410241ad83ce0ccc19888e903fa3f740388adf035a1e82181c92b113a29e44cb41ad954a25dc65780cb01aa01e444d40ad8aaa0cfc05681ad12c20c0c1a8c335117e29e451c4303835a))) (q (ReplayFast.packedGroup 6 0x20d2410c82b1042201c42a4bbb8aa21eca5dbc37720312ece786844e975306e45d444d9899a13642ac42cb85963cfa56bc04f01da29ba073c83b0572249a003c007000a039a09cc621027202cc05a88dc85670acc56b4ba98376091a5d2c17708c50c86190832b063e24925cdc4a71c8d2e5e07680eb188d122e20c848b07ee0d540244b8f9a7e345462d8d4b1a9a352469b851308021ec4270822d1e2d2e1e0348b81807a024a5bec4a70c02068a5b0c03d17192d5e4e488731fea23f25a6c125023a038259acb35169a083c1138c70969b319c10d8d72966b362c643820d1b4d2cb628085a4923f0af448f4b25841633c256fc4930aa5245e1588a00855f0abc48b4adb82fe05e4222845a8dc30cd43704985851e0a2c6844917922e2b6c56f8974922f26cc4c282bb10cd0abe48b82ae899f133c590c4c70b492c2e0dc8b07837e2c0e26e84cd16152bc623c83771c1d249e49389330576210a577cd3f18b6345464b8d4b1a9200940778108929b0e843d54321924e0c844a64aeb9fca24ca572c0b50576188256fc2ad0562213a424c4a7072e3fc2240c481084d162e179858b10911b0e2c086c290af1a0425e42af855e215c15c884a922f0af415b82bf12e1101603d84049093245c58342b3870225d2157c2af0566212256dc2b5055a216a56bcf9113350a461d08183052116ae26d84cb0b550c2e1fa8458852337dc32f867b03420a441854ad39d7e3dfc0cb4ad18a06169a2c8c59f0b21020653a808109bd2b360318ad701212b2e05f8121032d2b1e6498c5301d232ba00bc16b078d004600b801101cd0206040801b01cd038e07182a4956b07f4474807102f12ace0c88f9e955f12c4577402d81aa00b230dc61b01ed0f161d183c4955306d477f81ec93d33e7c4f44aa586ee177a551c37d02631c24098846d1f0d2a46142830a828b03840a280208b1f14ac2c74a8183ee1bea170c31705c11a561c486948d9f0dec367460386f6180c1884a758032004c0734a638b5234722c8c59d14590b462c8842d05a118ee1d383870c75295e31b8fc48e3f295c38f8a2094af0c9418c8a388ae70e942b942df85920b7a153c399054d290e0768c629417005c06141f79bee1c240fb49e58b46125c0888fb493b70dc42fd4131859204c22e9c5d31c523e7a4ddc1cf011a093a4d7ce290aa9269e0dc81bb0491268e01c80c292f30ea470c49698752220e1c383c2826316dc09843b3893e0eca2fdc3990bf520c634187b58e123eea3d0c5b7073e0c641648183095a19ac475867f0e1e033412886771f820a82290c52109bd1c7e18f8a188dd7162c7fe85be8d9f387434285fb864a0ed22f0c3830bc1042e08581130bf51ac613d80430d0f13e40f146679bee033a31dc25709f61c3431e81f68c6b18e43838e308c3b18ec71846038c721c1c70843b3876638422f0c6310dfa382416d8e008ba70dec24c81150325163624f81151f8d15b61c983b489f70e0c24f86310dfa13ea0fbc3a503ed0e761ce88308acf167c31a44fb87b2389c2ef44f5893e13567cb8fc48983012c79943d589ea169a1d9c7050bfe1c2a07dc49f070603ec1ec436780863d0a1a3c0190016030a020c04300820bba135c26b0d050c6e2db8f8c8607003c00280c48527006c00680c081bf074c06f4217895a0e940d141a9874a1632067c3a51545027e0678e45013d057e1ea831a823f0a4c01e82ee815b048c2608fd6813f047c10b8313015a027c4e98a3914862b445658602813f047c056815f023e02b404f89db12c2295c529859d0d5a064614e86fa82bf06a411884fb057a29e44b0411f842e0cc41998385019e02b40d48347023e1784629819102be019c03183668323178462989050766064208fc0ad0666033c0d4838106620d1c1d38313023e13544b6411f8606159c466811f0c39159e09b807919be1ed462943d596062cb2183cec91cf1085e10b8567060e255c4b0889b063a15b218dcb0314710c1e2b380ad060e274c18d8a38860f085c2b380ad07aa0e042e986890c7a37dc37e86830c1e0c1c0d58a528c8339340cc430787020af418345d3873a22fc27d8d110356163434143d5873a276c1ea88a506ee15ce1da8df90d1115b62f68d328acf033c19fc3850d35085e056833f013e276c51c896114a60e742f68d33042e183a19fc33f071a1a6c067433f815a0cfc6f880cf015a0e9c19fc09f13b628e44b0890d067e1f2a27dc8bf057a22921d6c55b019a0a921a3c303057606a2183ca39117e190452b42a78a8217a214cc1bd03760a8a149c2ef122e07820d4c8a5127629e44e9411f8e12047c2ad8fda823f0e740c18df70e122a8c07880cd0cf6094415340f1873e12b43358307034503961d682a6819f02b4067829301ca0e1411840e5815a033c1498231023e02b4067829306260ccc19880e507520a64238815303fa03c403b81a881e302b4067829306660cc407842999926066c07886870162224403c88e281e3025c62940e5819e0ccc05680f10cce039405a85d30ad9047e05680cf052602ac14c811f046211c42b980ad019e0a4c189833107520d1c0a981fd0353314c0d48687132e0e042b3411f815a033c149811f04610ece5ab8039001e030208fc0ab053202b4067829309f61f1c093811f075206245a58e1707651a1e452807912fd178645c8079132d) (q (ReplayFast.packedGroup 6 0x30d45948bbf175e0a342128c3c977f08fc0048b938b9a2f62594cdfd16522e4a004c44502da0022594cbb51dee2ca42e68bcf177e111c2e04c35847e090c61a8bc3176a173c5e685030b9a39045e74c358da208fc11a8243040e138c5b14c2b8bae17540dc83d10a0a137a5f5c28b084a2bca271c5d7090e0dac23e84770372138c1e98c110a0a163c5f54c1198222e545ea850f1d3530461e985d7090e17541b5847d08ee06e4608858f09be149c61585cd180130ae78385cd1879306e61b8f0717f1304627f85031822143c2e78bac98231bbc2e78c3889c7138c6088c2718362f5c5ca84231cda2b9a613c50d0a1e2e7260dc6ef1d362fe42b88c049823175c2ea81b907a2141426f852517d530265ca8bf78b9a2eba5f5cbeb17ce3b142e48be497d7173c5f54bf38b9a30925f5cec50b9a3102271c4e317ae304c78385cf17da3b1460a44e38a1a138c5f186ef186e15fc61f44e38a1a3c1c29b84e317d635d45cc4beb9aea2faa5f7c9dd183d2fae7628bac9777302c5fa83ff15252e5e27284e317fd2e3e28d8209030a37fc06b4b7b80ce08e40494b7984ca39ea59ac067007a08d404949278712065a2b6c3990926249a0acc48f09e5045e18f856c806b056407e8035022d0d9e1748366963300ac117850d1daa3a6a56dcadb1bb92bbe2118de495b732241ff8dd895af018414686b70ca319441604ac7804a084c7824ab580a6084c0414aaf8a363a8234cc40f00621a6477e44b79e2212da4a6c3a9155d249e1bb84f313221af436386fd0d1a154c2e583b48acb1bcc2a9434b859a15941a544a3894612e221bcf9f0b4610da2a2c3a3132111fe249854485330a6423f467f873e19fa48fc39f13e91f461c085dc8f6f183c473466986ee2de2165c1bb1e3d047608e82ca89173f2c35d40418af2010222dc0d512990f96714860e81bb177c05bc7050d0213ca020c04108c602da020c3e5008217b2056c4a7074a1212020c581008209343db80dd070a0f041ac8bdb0b0a381406384bd04b619a435e40418bda0e141e0835f06b20cfc2c080b701ba15fc249845b0fa21284245891f0f3e2f04056804104b5247e55a8f1302d23c52056c4bd015a1af23e8ce0502462b6c2c24041895e1284020848b0fa102b605680c704b619a63098bba85cb183c42d42c581aa2dea05bc579058a02dc2f685810f6e0e2c1e0835b01ba15fc13d8e5f04be249c71e8b8e858b15e406e82c50b020b942bf8c5b196e35346a48d151a7e247c076828f0802026c334492798b632dc6a68d151a062c6456b42c58b0203742f683af066238f468a8c5b196e352468180ed05890f9619985ec85cb0b9405b859707ca15e42c0857f171d0b9605b80dd0bda16042cb83e5030e0cc41de8e3d05ca2cd45774481895e114223dc47b0901208629784de87c7129c7f9425b958e2e5c62480ef191902de2bc882101ba15fc2c083e3016e03742c0882107c6096c577824d0afe249c1c685ed17b60f02577cd4918b632dc68a8d37080603b442848218af220842bf8581124f2e3c5778bef018d208606e85810bda0ccc1988e3d124e397c1f28bef1042011464b8d1501d632da493c4931a2a316c65b892701da2f0212dcc091b7e31e41178db28317137c12d818a921f320c4878c86924f249c58ccbf7190e085463840bb86b20d3c17840b7818e02dc65b8d37192e352462d8d4b172e100c05d4a959dea109a05bc0c7194a36fc63c8dbb152a100c05b4aab894a0e641b98416924f0a946e18c791b7636fc6618d9908060a5c10d8986908312f420983b88f8f06e449341ff871609ec58c827e81bb15e406e41d7873239ca09cc13903fd010606181d71f260102337d001108108a66298d17043633fa102d00110b104e65558229045a2f7206ec5ed027215fc2c084210f8e03741c583331c363cc4053866f00d6081206ec46301ba386c5f540dd87160ef45f5825701ba09ec0c382e497d7001c1f28b8e8f8f036c1d48df108c62fcc48f42e587160b9417387c7032e11dc7ae46018c02033a06ec38b01ba095c70a827b0086030a572c5bf08b123464688dd707fe376a493c1bd04f5247e5778b8f008a030a487c3fd1909234620084031ba918868008a308c1312442478a068ab33fd446a40e7924e156415f80e683570ddc0d54559923e20e21ddc4ff0ab10b2e21682ca8403182409e413997d604e419a80cd0bda0e144bc8581049e074c2e28df31fae0d6424984bd0d761af46fb86fd0c26080448742118d7a12f2100c60f11fd04e65f580cd0b0217b41c283331be20d641c883a9074e3f7405684930272084425e87ab0d7a184c46841398926031c6498c531a2e344c09c8401016d04e625e86c10c3e04e431080f7077601f4100490f819e234a1ddc4bd0d82187c07b807d07762b944874c0d8c1e20ea1f1ce5f07c617d428082f498133024114822b190d302663f822d1b9d300e247900097f712942334bf7842608b46d34beb88c615fc2c0842117d62fce2318b8f17df049c1f24beb818e2bba5f0ce390bb92f6e1d38e4297a70cc42f64bc98b6e240a40ac491091e20525e2c49120012086677882091ff400447f4bbb906a20cc4168bbb105d2f06800884c9323129424244aba0022642093c38d024e01140cb42118956084410a822b18dd08462558c7304223202415c495091e) (ReplayFast.packedGroup 6 0x2ffa085c5c9187502a62e48a9c80eb06e42ea85d707a601d426f852708fa11dc243836b0b1e07ac11b840301060da41af80a914fe2a7c54d83f508420aac5368297150608542da89888153020c5c34075846e100c026c50309fe13941e4842101520134039807500d229cc53f8a8f152e2a74536850f083e2a6c29f82970216075454f410b836a161c18484c50cb607ca054c4c70842140c27f84e507920d5c23b83fb083e02a401e80470086076c5478a97153a29b454d8a71033a29ac72d84430a1214fc218840f013a29cc54f8915144e204402b858702161312054c4c707f6108428184ff01522a3c54e84430b922a7a054c3d301060da4243835703721ba404a80a904fe008408e81dc846f2d8c050c1b909f21482041c083014208cc11b81b903d6140c120415b80a2056c56c424196c62db42e78b4e8107020c5ac41eb8bae17541e988208107020c0f580a1046e2a4c1198a850baa09042e785a515390906050823703d6020c5498233150a140c59040838106028411b8b6283a70d5c1af83c10bd9020e0508083185614b40e985cf0b9a2ca462041d38142020c615852d04662bec5f340838802143402a80a10466081c1748241176a2f545f282ed03a6073474d802b0daa182c04180ef01da2ae42e28ae684830ba4050827507de308c203815b167a173462084470481101e200805516310fbe2ea8af685db1754568427585d22ffc13a815502ba056c5868e59165d09d61748bff177210042868055040e0fbc35286a30c1a1b5404286f70dde009c55e8bf9161a0bb413a42e9814208cc17485cf17a90ba610384010a1a01542f882e88483175412042e98a1a3a6a120c52d0b7907562ea81f0831b17245d640a181422d1a0b0c5d50dd904d61fe86e2814304d43688dfd03d61be40508a830482081c5f98a9d0b922a7c54785d5031a38945468f37153504d60f586f9014205845448aa117a604d20b0c1eb014209040b08a9d151e17542e48a9f03aa0ff454681f18a5638da0eac2070baa3c1c7128a9a82c32fcc37c40a1848202840b0840100a63a0a0b0c0a11bfa1b44120820702c2397c5f884031e0e308420f8c0682c3397c37c8bf30142196430580530482081c0b08ad902aa118a0b0cbed17fe17240c68c008143014c12086f9040e0284201840117e607c40ea82e917722fb435b816085d30f4402981b905d21ae435b8407083e2f62203c5d7090e0dac23e84771876304c2c785c918790ba62eb848706d611f423b8bbd179a163c74441f183e204d45dc41f18d6e04d45f68161883e2ff209ac6b300960da41ab8b3e81431be42ea82e916da1be41208e5f1696014c60486d50c162b1c3698e3f0da22e5c1b18285040e1adc35c850f03e20e6c0da83130b922fdc1e4802b0a863b9c3718ad90b321b2420380a10e261792050c62d0142058409a85f298132e5c103850f0a6d2fde2ea8c011c4a2ff25f9c5d505d12f662118aec85d30ba456842418df209045b14b3f9eee3c6413f46f9967e2d8c29c81b909f214845ec8b4f0bae175461584df0df22fae2c08c188df32fac01583ff177e1be42db87e8979f16d45f946f9979e2ebc28d87e906461be4622828d0aea30f25f9ce91155d2fae2c08c0497b32cfc0f58bbb15252efe2ea85be9777160455045218bae17541e98520967f07ac299824c9677175c243836b08fa11dc6008bed07a6163a594c5050baa1692590c5cf15392c162928a9a95f717242678be487bb103c1ee4ad988063d9a3f7c40108062fb2378ce5f17751b3660e8401151d11362da89f8847f30141ff8aa083db16d43f741eb8baa08fc0f581ed089a1b3437686f108fa120c22885c08de33b4472f86f107fa2f542ea85cf0b7e2c845ff46f18baa2f5c2e785bf16423052366c1ed047e2d3c2e68b6e89c72fa42e68c44889b00f47a6823f09c61bc422681ec89c707ac0f68e5f16a60ff45ac444d97e62f6217fcc0707fa2fc20f6c24316c507ae12181ed05fe07ac60542ff83da090c61a82351e122e8a0f5c1ed0486081c61a8dfd047e2f7411a8ba3178607ac59b85d508422bcc02c8185010e141c2268c3083d7017435382fd0d6e302c0f58beb185907b661a8cf51bfa08fc11a82071652138c366850f03da2ccc7a28bd883db1ae42878afb16562b645828b3f05fe3b8c0f68b31051a109459d4b059da23a8c5984afb8a1e3d147618be71da23a8c5eb46cd846a2d1a271c207046a08fc61a8b2909c61b4c71f86cd0a0e143c5828c268d9b08d411f8c35165237f42ea86cd177e1ae457d8c0919ea081c6fe86b70baa2fdc2e385251d46304a5fbc439088e0fc46034afb840e30d46fe86b7047e2bec5738be3084a3c245eb4afb840e30d46fe86b719ea021c57d8c3d084a3a8c60b4bbf8d9a08d461a8cf5177e0fbc5ce4bbf846a08fc5ca86f117ed2c1611a83d3007a175c2ea81b91856137c5cc850303aa2eb43718b0502ca3ad2366c5d50d9a2efc604c52b089b11342e34bbf846a3022366c235047e1b345df8bf700c2173460b4c0996b201845a34bbf97ae01845ca46cd846a08fc5df8c0900121b340048c3f17262f9a61fc00905fe3092604cbbf046a08fc61a8b291bfa2d1c35c8afb05fe2b9a5dfc235047e30d45948dfd177e302435c8afb0b9a2b9a5dfc235040e30d46fe8bbf03da2d1a5dfc235047e))))) (q (q (q (ReplayFast.packedGroup 6 0x34a46ae8015001a3264018823f1dbe3d340488ccf19c2055407e81db0d7a12f40ef41db83b6178434b86fd03b6380427783e0847f103c2bf8d54846f00540068236843304f404483d3002a00346a0840318b234fc10c8d25046f05dc04842198996136c2d2813d07a602246a085cf1a8502261e980890b02351a044c21907fe160463184cb09a2348429e857d040e0914121823d0aee358c6998cfd1a1e359c275803700c21cac044421987a2160469e41f187ca12720f7c46b097507ae42b870483bf07742e9881c83bb1cd404f87e483b718c437e8351086238020ecc4cb09b620342d2859d1a9d06d62ca810716b904f6404813d093e060440784b90d7a18c437e835107b2380454c840d0bee10bc406413d894a203a074cb01153101fe074807e8273139c29b413587123e22085cd1518b603b465b40a189d604d204ac13d0d420fca044c265043a39ea026ce5f0099020e1c18e0f153101d60bb8094809b01340448075181602245f54075846e0136026810b083e2daa026cb4b0106042c5c3810b0a120284270807501060da41af804d151208b429b86d11bfa04e40f78b9882730a341b1404d82160284270807501061a6409c81b514d60d9c54e804d1c7e1b4c783815b0b9207cc54f404d80ea020c3718a71009a07c20dac07509c21a642a38083045a3c1c3698e3f036a0d9c5b680750dc62bfc03a808305ce08fa0dac07501060da41ab827f03be2b3c3718aa705ce3dfa09cc0750a6604e478386d10892042c28480a10a7e020c0da856105060a345458a7e836b020c03a80a11e0e042c42880ed0da21124284853f06d20d7c2b084210c8a0a345458ae2821702245ac40a1811202840858c0e833b172460a410b8afe3062050c0750106175c2ea81b907a602840858bf51852270427f8ac503d6137c5e180311746141c2938c2d051a06745c38a92833b084c07780531eaa2ad2085c41f01060da41af810b03de2d2c0adc215168d042e0da810b02b6076c61b415b80ea020c78386d30daa38fc30581db02b600ac0188a970dd22b220adc1db09ca01d404183df033a07840ee84c70a0630e43718b17183e0b9c72d8bdf009a056c59c419d80ea020c1ab8477007a011c0218a97162e067456486f7021e237a0dac08903722fe427f81b51675042e1e980750bae121c1b5847d08ee06e40ec821918363c1c27f81eb0b1e304461e8bf30215086603a8f07179507660ec8bc70afe2f420ecc6d11bfa06e40ec8c3709fe07ac5d586b908422be20ecc6d11bfa0764041836906be07be3228a8a83b3020c1b4835706be0a8c0ec857f04fe2e9c374828d06c62a5a0ecc075010607620edc5d7077504d601883dc823310e40f740898432046404481350112074a09ac5cf17d104661f78b6c8113076c08c807517e602246178c410a1a2e5c0f98bad026a1b4429b8215179904d60f98bad00c214342ea8cf507e210e42de852518761b745e6408983b62dbc044811900ea020c09a8241052e2c52120c27517e904d609a8b4703e7175437f413597e62e5c03a808303e615e412082ab0dba2efc5fe84c7026a07c458d42ab81062ee409a8b09052f07c42638bbe8483143471f86d30a6e08545a541f397e601d412081f3155e10e42e041f38d3a38fc0f942758dc61a4467a8bbf0a5a3a8c5d1424181060b9c0ba833c8113076c03a80830baa2fc46128bf3184602245888e2b03e102262ea86ff173e0224371423f9342168c4c641db83b604645b18bf31d15076e08c81db172630720edc1db043304645b141db847e046410c85cd03b6139403a8579176a04e45f186dd166a2e5210cc51700ea020c74d86d119ea1aa42e68b2b04321ec4542423f823206d45fa4219807a3b4a0edc5b103b62fcc27141f39886301409a8b1c83e3011c7ac41db986617246214119823207c404184f90aee01d42eb83690baa0d7c0dc858103b61e7426f8bd10a460a8c0ecc1d91761076e2c081db0a462ec41098bd083e315dc5b541d9851a261a08ccbbb07da020c243847d0aee2d8421340758232076472f80750b0208fa0edc0831ea501d603a8beb03b3076408c80750de1076608c80751cbe06c63f78a8d07fa2a2208cc075010600f40ed81d90d0e130408c8c0b05fe025c033806516622e740318aed090e11f41af817703622f5a08cc08303b2130401e868703b6018c0328067012e2d4c1af836905420ff45e18af317463074145817702310766041809703b6018c23e801500ea175c24385d5037207640f98c0b09f207c426f41f383b6019403a8b3100ce2e740318aed0106121c23e835f03622f5c0bb81f2836306c410c82fd109a249406a89830ad6109a0ecc1db02aa0b4c1af806308fa01940d8806701060da40ec83fd04ea0c4c155821904821a9c14b82fd0cae213433c82a1065e0adc4c1424186ae0d945998241165d0aae1ab8365173e2e64120c17304810a5e17e82191dee249432b85cd074a19e4335832f0e2a0ddc429427586ae0d940f9817702e62f54120cec505e507ce03a8e5f05fd07660ed806308fa01d424381d916c607c628e842682332cdc5d1811917b907661af836903b6018c03382a1002a020c2eb85d50372137c27c81d9178637c415741db81062e0203ac1db014201d472f8bf483b701d472f85d517e206d40f88c00836b17342e48bd517e6) (ReplayFast.packedGroup 6 0x584054816b02ee114c1fd85ed098e067419985a6833b058474640a9883e10840348ba1009a2d1c5568b4315ba08940ef406581522dbc5ba819d169604e40ad8b590af207942e081b1088e1b3417f806502d600fc04841b188fa120c228857f0bda0ebc5d28a7f1536086456b40a996ea2d2c0ce82e70272309c0ad804d06d20d7c05481b103da2e0c27381f30af215fc1518c13181e14fc14687a50b6e16cc55441f3809a2e0c132857f181d07b62d88b4b16ea11f424181f304ea05dc0f64275809a2e14132827485cf0d5c2bf83dc83db15fc23081ed08b201945d0427597de0bfa0f9c3fd16ea2d2c09c81b102b617242bc85ed075e2b5c61d827517f906c65ce83fd031b2e6413a818c833b2d2c09c819d16b22d1c2db8b4b0272056c5e7419d809a067453f8a7b153e2a342738bbf0dba2c120cec04d16de2d1c0ce84e709ca13845bf89dd171506765ac8bbf0dba14945b5413985ce29dc0d882e703e6067409c41b186d20d7c3228e42827307cc09c843916de2d645af843b164605bc230413996960b9c17481f3009a2d0c5b78b590a1604e476d86c4833b10040d88c1704ea0672054c1b104ea02a2174c04d044208b453d42e78472025c0bb8b5e85970cc42d4429383ca2d8a13ac5d5165908de3bc877d055a1dea114c26516cd0896243847d08ee120c1458af4843b143409c4219809a29ec1328a9683db013410c81ed1715086613282631591082e275803704ca40520f6c267156107962c08b7483bf03ac0ef41e1801a09fc13d80a31cad077e11082630e39076611481d918ba084c68241d9845a085462841d790ae1c4a081c2bd076d02261ba8116801b0ba4044800d0ada17b45748800810f0e64252849306d502066fb8709097e08647e74031909216bc1478e72805b03340434017874e38ba00acde71b5e0a346e5400d802e0e1c26884cb002a003426d802d03b216fc727810309a2135c0ec84db0996020400a8e4f00620ba40eb81df010e40043e041df802a13440ec8e4f09b616fc0eb8cad197232f4657828d0b6e1f020ecc01703ae134400a83a71c5e080c00b802d070e3f7a081c3a90d3e25e46f881ed03c616ac11b801704be0ebc0eb83d31bbe379c6d78d911b96082456b4087930a040a018c49305d100b601680870fd100b617488152001007e1bf85ba802f007c00b808703b1007e00b8462803735bc00d821d044208246d2401b87c2082c112401780620034265802d03c21a7c1d482e909a2136c25985c7002a007c006801b1c8a0b2c0f681df19f63434105820d1a62005c63041df8f32031624584bc80630034265802d03c200c404480c5046e003426581e11ad633e40d185810f2234741108d58834735ac67c857f1a3a09946af40c586663fb2018c2e903ae0f4c018874f094e0e9424984bb0d7637dc38480cf03463eec33580cd02660b9c3b8402d805a09d426884cb001a006c0628fd703ca0cdc04c85810c5d00b613a81df075200b417441df84ea0cdc26584db1be60f042d381de8483391c71841df848200c43ac875503be0ac4176402d84820a4c26b84d10996136c040831b04b6129c03b80310eb21d54158802c84eb0e9c19b84cb09b63e2c2d383bb09a2136c2df80310ec61d742db827487bb0da41ee43ef843e08241108c7287c3365c1078db4848300c438b41d785d2090440a855b03ae0f847394241848215e440a855b070a39cc1c883c287cb11c422c42418ab60f942bc88151ce60e4444183c3071209021f2c4bd0d7a1bf41f287fb0fae124471843e58ab620540eb43e1874615ac3e243df866e0eea0f6c5b703d90f76026827a848300c412043d186fe099c0ca43bb87120f021b5c377082d0d9624983770b5d0d1633e86c0865f104c1da431b80621d3a184cf950d790bf66c98dcd041236c2016c3a10059021e231808685eb0c942cf83771c623ed4383834510b90bb62cf8d1c85d31fd440e84d10996136c2d282e885b70e6416d42e98b7e167471642e78b623c5216dc371106217ea155c5b51c3e19aa14bcd831af2084c63542758b3e0c646e842438666026211bc59d046d09063b38bfb0ea908fe1bb859a847b073417a42378b3e1f7a10cc1330b6211520efc389070a1d720eec3a91ee1072e1ad827881f713b45bc40d784c603ea043c27503be077411b82431b1a08640e58061010e09d40ef823f040e0f446ec8de301ae09043238cc91bfa1adc57741cb84ea07740ef8237047a36aa043c1df03ba08dc122823d0432081c6d98d9900c2072c3238dfd19ea021c6e38d990a36018426884db1e8e170a0e5c3d103be077411b8dbb048635fc01b823f1b8213ac1228db3040e132c26d84f10396371416985ac84eb160411b40d784ca035a120c265171d08de11b8d48847f08dc2be857f1bc108de10c83fd07a234da10cc3d31a7d077e1e98d3f09a2132c29e83d11a920ff469b41dd87a20f4c0ee88d10b022b6a0eec1df0b0207720efc3d107a62b6a0eec3d307a2243a0edc31b1f0d04f63498d308113132c26d85a4806304f41e983d1011200c469a8d390802315c69b81df097a1af437e8e0103b605dc2e78d2283b700540068090806304f4044801504320ffc1fe8d4918ba08dc694803101560f6476f86310c72333c35e8707097a380416d81dc806304f410c83fd011235241ff8c5d046e)) (q (ReplayFast.packedGroup 6 0xe9c1d483910376004c00e80c106620ccc0a780c9046e12b409487930e7216dc09b8ce905160a340d34129837606e42db81290e7e04dc673820919d104a60dd82ad03d21cec09b8ce8819303242db81bb1b3e33ac0f4877d026e1cfa064c7790e7216dc09b8cea818306e400c834f160e0052024c01500320d3c0df81b90f5a01243cb8331160501261d387bf055a0d3c0df81b90092030417883bd1a4101262698207099a06ec0dc80491b09030626983a70f7e0ab410380c1041e03247668dc881930ef417440c189a6081c26681bb03723684024c3bd0a7a006a00ac019074e133426e81b9063600542d380490f5a1f4c3df8797055a070c6c14049899a13742d3801909a616fc00a831b074e0ea40dc80490f461ef43c981c30b6e3642024c4cd09ba169c06087790f1e1e540c184ad07020122060c1bb03d216dc6d7401580320e9c00a87bf0f5a030418d87f301921bec6fb83c50e49005618d8019074e134c26684dd0b7e169c00a87bd063216dc6e883bd1bd1005626684dd0b4e0c6c00c84dd09a616fc0dd85b71bd200541de8575134d035e2db80148193124c3e840c1863600641d383a90ef61df4060878109a6133426e85bf0b4e16dc6e540c185621c62058c2650bbd0126129867e803301340588389070a012406b831b099a13742d3800b0372006406040b18092035c0de81bf06da06e45a082651691012605881bd002600740df804906660e1439d87ad06da06243bd814f019101260588151037a06fc094804906d904a626684dd07120efc2d383d3025206343c78337052d04a6005801d02e204a20c6c1bb03720bf2058c3c101620e143d483890ea61eec70886fb0e123f243d640b187820e140dd81bd09ba06e4058801b01320f542ba82a3031a1ef415682e8831b070c0dc83270b3e3622058c0d7099a13740dc836f070a0e2405887510f2a127c2d383691c2206540c640b189ba269c1ea800b03720064058875b0b3e0306060818c816306e424f80b10fc212941a584b91c760f62058c00b03720064060818d080e02c41f0418d831a09a41338d82831b328c1328ca682a3035c12382eb01320e241c2815105b213340dd84dd0372169c0c6878f1b9a09946c942d9837606e41e9836904b2099463682131af50546266800b003a13740dc81511d52169c16c83d31a42099467e42d9837237346c982d919b50bae12383c285b30994175424781ae06f40df824706da091c1e081b9037629f40c384cd0016007426e8b41169209943c78df302a23aa41e985a7052f0bac6694247870a0e241df8ba9052e091c0dd81b90b02006a14bc3bf070a06ec26e81b9052e006c1ea81b903760c6c0c64297877e2ea438d419581561c142ff819483f70854634418d852e0fec6ce820d18f5035e0008e1703f60e1406b81bb037a06e467782d90f52063467b8cf10ade0ab415187bc831b1ea40dc81bb19de002c0de801d05fe082413182ad1a0e32443de856f03190bfe0dc81bb19de34642bd8d2085b3133426e85a70b3e06ec0dc8d0b1a3a082467c40d787120e1426684dd03720b643a887950f1e169c2cf80d685b30e241c282ff001600644d380c105b10bfe1c48385001600741df8ea905fe1c8a06bcd1d01ae33e217fc4cd09ba169c0dc8ec083f700040fd8e1682a306ec0dc815083f707ec1ab8389070a0bfc123c00b00320304123836a85b302642bd82d886af0e24005801901820e1426c841d134e0b6626e81b9193634ac67b835707aa1ea416c8d5e883b0e241c2800b003a06e419b8ea9193633441ab82ea83f734640fd83bf1a4107ee1c4800b003203040fd8c9305d2091a024c00b002600640c380c10091105e0de81bf070e1f1c4f0836c881b167c3f044078b3e1c8a1fdc21f041231d21f9c41d15290f8664782d919290f762e58d328637167c18d43d38b3e1ea2175c7a90e7604343a942e985d20baa1b5c795099a13742d3859f19390da62cf879483f707ec4d34357869633dc1318d18869709a41338cf0863b1f642d18812863716743ee42ff857606ec0de82bf056a1ebc3d183a71f790bae0dd81b919e634041048d1085d306ec0dc8b2519fd091e3c780b10ea1023604681cf048d0b9e2db887c858b027c442429f83ee1aea14cc00f000a030a149c23515c10a061cb82b715fa0b1213ac28f1fb508a671c81ae844b129c1624219894a08062478e471f3d01fe02782ea804b013c012807e80070d4400183d8801b00341a541f3801a25320c5c00d031507b60068b4c828b00340a241e5801a0a020eac00d0911074e0068562836300345a24141801a05020cec00d16c9038600680e0831b003414c4165801a3f420abc00d200d02160068eaa80430034010405180a2055c07e82010109058624984a5132212e41a08be081bb124c06e404d96ea01340e9415b892e10da042c02900a2021207fc0ff02ca00ec14f41399cc239da054c31d0ae501961c08934809b0a4c0f28b75009a2d2c09c806500ee092c054857902b60da41af82a3130e2d1c1468b6a815310042018b5f0af215fc5ac836906be0a8c0ad81d5015206345d740a98152108411240a9809a0da41ab827b12e208a45a1406580ca2dd40f28b4b0272107c054836906be0a8c0ad804d06ae29fc1258a9b051a15fc13d821912e102a65ba81391696175423e848300d2) (q (ReplayFast.packedGroup 6 0x193c30580231a1a04ac12a8ce31a8a1b5c6a8404f9cbe33ec0118d0d004a356c66a803300520a3c6b28529050613f41f580051c9d00a60148c6101da013c6b08f1d03be327a027c22101f60994161402983be327c01f80231a1a0f9c5bd85010051009666a806f197a347c09e8d45004a0574686402588ae31840768027009e3b7472f804519f6327c10f8263013a009406c8283151608ec69881190dbe19247bc4025813a009c30b86190c22397430380b9038a0434012413d9a3e33547ad8c9f02ba343472f813d19f50576011815c80df01bc0aece5f19f501d603a8d3080df33540378d0d1a3e3d6c2108c9f1a8a04f613180330a32318410f80ef00aa13dc11d8d3105ba04660ae83e919a901be0118d1e805300a469840539d8a00a62e78d68804700a463080231a8a014c69d84571ab6139c104841f13ba35946b0828d04ca063465e86b90ca6195436d8e5d0cda3bcc07d81c70582126c01982f480a7014c0c68cbc80a700dc0118d450052318403482090382079c02c8053193e00e420f8d650d6e194c72e80fb1ac215f40378d5080a701640118d45041204f47bd402980a634ec01480231a8a04640c040618dea04a2029c0530046351410480611ab6065435b86b91aca109465e41958052194c72e86d901f6327c78e8d60831b008c0c5c4211a8906062108cbc82330a2c0118d450412060407d8d61023215f46ad41198412143c20183631bfa04620c0c053027b191c6fe86b7025101860118d45084232f41048f5b193e0184094c41f1ac9018628a8d7c804708240308129004604f463083ff1a763d6c64f826301de15dc5378d64827b04a428d80610412060469d80370316194c72e813c83171adc0c28d65084632f20c0cee10251040e2118d64804704a40308209030231840118d3b13ba3d6c6b08c9f0392191c6fe86b70aee3592011c129030231841f682090206008c698824502d6025a0c0c029025208247848647027b03ec2be8d608253356c09e81291e6a1b6209ecd5b0a3608240e081e708020ff46308d3b1aa204a401f806f0db2018c3238cbd1bfa0612094cd5b193e04a41fe8f5f1a75046627381188253139c28d82091e120466368853681ff1ae465e402381fe335401186471aa233d4557843908bd03fe07f869d02322aba081cd4502060be46a8410399c6082409e40df86323e32059c1d30315023e1c0826c81070cd406f4049872e040a00cc32f0971004e2bd83bd134d002e174801900160e1c3e380490a8e004c3de87c90f7e0df424d85df0df61c247e487ce802706ec00983a914ea020c2b8802d05b101261c387c70376012400983a9161629d41de80839a1e0a2c65f40498f7e134c26e81e90e7e16fc53c85b70efa0ea45b7829680170ba40de81b900161f1c13e8def071e02ac094804901061d92024c12901560124041c49f0c6a0f62005c01905d2002c041834f0722151c04787c906ee126c2ef87070d1a0ed4189832516161ef2047c2b70e520ddc24d85df0e0e1a341da8313064a2c2c39140838a8e023c009838f0105023e0df81bd00021f24026808f06da0e3c3ab4083872a01241ba81810a8e06ec0dc8a9901061bec38283130bfe06541a8812905aa0b5c33d8285051235ec2b88d76811f1c8405980e880170064174808f03f6002a009c5470002385c0dd8b4716ea0a342b881a68017002c00987270f860ad40c641fb84ee02ac3e1854701d21d943fc849b0e4e0a8c15a86fb0f3607ec18983350fce2a8c3ea41fb8f3615f44d3408f85d206f40dc827905d20e3c3b2838b0faa174c3fe401985d2006404781fb0376002c0de81b904d21f1c13e834f071e3abc15042698e4e06ec0de81b90a8e1fe424d826904f20d1c15186fb1bee1c2406484c30f050a8e0df81b90bbe17641be859515aa1f52134c49b06de0e3c2ef89af0ec907ee0fd82e8811f006417481bd0372023c0fd874504d218e43838a990a8e37bc1d987d484d3127c0de81b907b21c2c05583d70fa907ee0268268811f0ba40dd808f0ad6005a047c01905d2002c00987450e4e1d941c787c7011e06363cd8091037606e42be824a811f06ec0058013040e01e4047818d04120fbc2bd8c76831b06ec0dc8c6d18ca15ec0fd401985d206340dc81bd068e09e41a78018831b0ddc0c641b5866a2c2a0c6c38f0f8e0a8c0c68313161606d20c6c1bb03190a8e2a382eb07320a8c1da84650cd21a12151c1bb037a0e641da86830d0a1c2437e85e90ab60a8c1d5878509362a92175c54706260ec417e82f10e1a1bf417542fd894a1e2c0de84c285e306ec0de85e90ab60a8c1d5831f0f010bae0df81b90bb62a942ca849b05e20c720c6c18d20310ba617487ac84eb09d406742e9802a134c26e85bf0b6e17b46b642d999720a3465642ad80ba1adc6b28ec31aad0a5e20b801484d30e9c20b42678082027a06bc5a101ad091e2db875e846f05ac0bb8452825304a43ea41e986662c2a094c1290ada1f82094c04906360c941ba8399025106d6192831f0fa5069e0de81bf16d22dac1b64195871606fc0dc82f1036a0bba0c6c6831bee1c24064404980921d7a0c4c4970b3a1592024c31f072601220a8c2c913c904a64bb83b48193033c1d68fda8183129c24984b880932bc43b5401d894a17a200cc1bb037a3ef200ac4dd0032134c2df8049002a) (ReplayFast.packedGroup 6 0x4f439b40e38166124c25284b10e86038c3a383a903ba0f1c3a6814b02321d043a584670281038e1cf84a5079e0f2c1e68f231322043c5ad8b550602111458f40b3892612941e783cd025202cc34f81148167124c1e483cd0f1204643bf8fd702121e1a022c1030926129409e80ff092612e435e86c10ce61aac07180450165038e08380e307920f2c3968405101503fe0a28493094a03fa0a2c56d0ffd040e2528103103103fe07f84b8822b3c8c2f68b7081c70f241e7811481470fdc78a405d9036125c07187e3013e1cca022c4b107920f2c0ee83a9124e028c1e3805d008a34dc2228d34816702cc3c441418e7a165c019413d879e0f340c184a71e4504e63ba81390eea40043b04129894e04a209cc48f0ed902e609c80b8821302ac08441398926126c40b4129830604a2095c3a9006d04a61e683cf09263c8a08cc49701c5045624784b70869043e1e783cd0972043c35d834308dd043e1e783cd00320d247914109896a0d142084103835e03fe07f86bc8173040c1a480b882070f3c1e583cd095216d435740ff8d5602ce1e483cf016503ee1fb809081d316a417640e387920f3c7cf85a31d0d038669b8f2f18b5036608d805481730f3c1e585b51f7612a421e40b38b3a125c21940b183a214ec12740a19bee1c2413a409d9f3e056c38284690d0206ba04dc37710d2154a03fc4931f2e3f2203ac49109e501be1628a2480cf0e3c0cd406180c2019c44681151181019e08681111221018647b88af021e288a005c00b03c10036005800c80bb002c0f9405b801602ca02cc00b03d90156005814480a7002c0f2404f80160752025c00b03a500fe00581b0806f002c0a0403580160672019c00b01c1009e00581648043002c0ab40138042002e0058581002606ec0dc8cee802b11c41e3400b804e005412f800b1a41009e690801300160ae415d8726802700cc0138035002615b42f6800b0702124c26984dd037216fc3f38fc90b6e1c346ca86fd016100d601980130461009e0198013004e201401a8730804f00cc01b8013099a13743b980270bda169c2068dcc8027005412f800b070e1f1c5a58d2100260a5a01bc033037606e401b8015070e097c3e3800b1696348414b83bd0af6092201bc4d309ba16fc0118247037217b46908cfd0016098c13280e8806b0af4005403389a613743cb85bf005f16dc011402b8b6a008a014c1c319f1009e1c681b4804b07d407140239a3e002601280271ab6008c69d8009080631841fe8d4500d200cc6a84025804e356c0118d3b0012100c63083fd1a8a107c6b2804b00d2009467d8d1f0052194c32a86db0dce35b42bf8d610a7e3bf464f8615046a3ba46864029804e356c0118d3b0012100c63083fd1a8a009467d8d1f083e3544014844519c60ab4686852f052500a60138d5b004634ec00483fd1a8a1ad4686842101fd00960148d310012008c69d80271ab60ff46a28d51080631841e481b3006e00ac0b6817319c6335407e8e7705ae191c3268623006a063c2108d1f197a009402b8c9f0bde00e404d80c2805700240118d3b004e356c1fe8d45080631840348ba1193e347c012c0271ab6008c69d800907fa351420f8d6509ca0092014c0271ab6008c69d8009080631841fe8d45083e35940348d5109ca05dc5d08d1f193e3e0c67d8025805e098c325866d0f4e0602004c0251a8a012c0118d3b004e356c272800918c2014c6b480291c7e00fc6b080a1193e015429b86d50c1600ac0274055804e356c103822f044e34c41b38cfa80a7009c6ad80231a7600a471f85cf0dc635446988cd502ea118a027c4211a3e01fc65e404b804e356c2848128804b347c0138d5b0a1a008c69d800918c208b46a88e9b0a1a015436886d519ea182c01240299a3e1b4c34e8605004634ec0048c610056009c6ad822d1e0e01fc6b28cbd084a351402a850d1aa200961f88ad90872189a004c0231a76009c6ad80091a1a00a46a2850d004a3544025804f0d3a1b4c7838d651b4632f402d8f4b07e1013e0118d3b1aa20024686806700963bb466a8e3f0dc635a403384cf0405012e0048d0d0052351468f80271ab614340118d3b046a33ec1058d61007f15fc6b64025804e356c0128cfb0442347a012c0091a1a019c0138d5b007a347c0128d50805300246868067004e356c68f8d51005200ce1108025007a33ea014c0091a1a38f40048d0d046a33ec11c8d311aa2019c0138d5b004634ec20f8d651dbe3c1c09c8cd48013009c6ad8009042a347a004cd1f001235140148e6d197900a60138d5b004634ec2728d1f0012351436e81028013347c0148009197900a60118d3b004e356c272805900c1002668f80271ab6008c69d84e5084a359437a805d19c600246a840278b0235b2011c5f50046347a012c207045601d2011c02319f614147428c61004a356c66a8027004633ec0198d610052351408480ef1eee327a014c029030100ce0118cfb00963c62011c029197a00946ad8cd5004600cc6b0803f0da6397436c8f1d193d00fe6308d5b044200fa019cc611ab6088401980fb1cba1b4c01fc18b08020872011c0231a1a356c01f80531a6208e45c640299cbe33ec0118d0d004a356c66a803300520a0c1478d65009e358404e8c6101da01ba04ec0251ab63a5c0298d3080df00946ad8e5f19f6088466a803301f6)))) (q (q (ReplayFast.packedGroup 6 0xc54164858d14cd03a624984a501d20f8c0ad83d90212240a074c4a503150306029800d14b2242c4af83830335003602980370172030400680e9057a24e44f584a702122742074c28314b2200c4ec895f094a0632006c05301d200344b78a45095a0422006c037017203a4060805301520afc07c84a50926003425d86bd0dfa06ac56f400d871e095c0918557066a073409d8e0d001a0bba07cc39906ee24a44d280750d761b1c34683b503522652074c19d018300dc05c814501f2014c01b80a90172030415b82bf1422250c4c48493094e12ec35e86c70dfa1a3456f8bb70b2a0c4c07481408183014c05c8a591402257c1128df70d762964060895e81d3048c11e4053806e02e407480530eee06d415e88ed13d603dc4f141b593b2242c0f88a5081f326e415b89d880a7014c15b88f3142203dc50440e99c8a00dc05c80e906ee0adc50880f9141903a605c8037028a02a407489d880471704079802283670e1c4bc41ab8b3e16745154037836600dc05c809f145e06ac34286fd1f3e299a0d9c087006d069e1c78aca831704244aa41818b621212081c103070206042a88fe5141a1ecc4fc418194c204a451f410393ce300c4e840e994b2005451b807f143d00de01b81b50172040c074416d923a18ec4b74103815206fc08184a502da02e47fa8383021e279a09fc493074e0a0c72284a509761aec35e86310dfa04fc1c2833303021f2c309893906c207da0c0c8d911da1dbc0c6413f892606043e581a68207124c1d38283071237c47ef85c10206008c25281b3032a391409f818b097106fe05481bf03730e1c7c581b91f16095c1c383a712d23f7c2bf81bb11c238ca0dfcf8b026b0e1c1d38135008a06f67ef81bb84ae15e42bf8ac104f6131c0f140e9813e03a451741b9830213ec1084181892623645cd8180836b00dc0ceca5914a206744ec8467094e39144af419d89261ddc4af84a709761aec3848f87146d06562db89d082f70ea41dd405392160e0c52c84a5032900de0548053006e02e407a809f02cb164453140f581ea02e209cc381021d03d62e08023027e03cc1128df70c861aec38980751f8a28fa079c5b7089900de05480b9006e11fc079809f14ca24743018a2e81e702e41d48df10b82008c07985b7147d03ce07986310dfa15540c04037815200bc01b80f513c62984090c38101f3129408740f5892613cc35d86bd0e121bf43078fc913a1014e05c8a5914022944249805308b6257a029c0b914b2280402980f71215014e7f289d9092612f435e86c10dfa187c7188a1f1fae165c05580bd01ea014c0668eca81ef155431880f38d7a01d201bc3a9008a00da069c12302f5011609080bf124d000e0228002811f0ac4129808e81a301ec07c40af893e1c2a054c165027202a405c80af117a0674455877711462adc46340af8ada02e42498139015202bc3bb8a5113b2183c2a880b50e061c1433e868103de1052057c139140202e425280af07020652057c49314a201d435e86fd015e38c450f40af808a0e8c25289d914a201d435d87090bce124c739855f0aba1b0430f86bd0dfa1aac40180f3036a03dc07c80d101a602bc52a859d1cfe153420784330b1210a42fc40f3856a0a3c4ce81b501e602ac18785471f3a29520dac07b149506c620585b8833b0adc043402f805e291209cc13902cb02e4533845d0b3a027c2d48d4e827304e472280a8827302a405c81390926400445b4139894a124c1d484bb0d761af438486fd0272220c0b281410746179c2d4845d1a9e16047094165875237cc22e81650b0235240ce8079042a316c4748d02833b40044ca41398926129425d86bd0dfa04e40a0819d1fca069e71889c4833b278c0b282b1141104e61d481651be604e20b6c8ed0702043c48c40dd81f20a3c07940a981ba05b4467896f14b20ddc0548a448337129c0cac10f14a905b62b680dd02da129445e81950d7606bc52a41959bee1a2451b418b808a0e0435d86bd0e121bf40c58fda831b01141c083a5092612ec73986bb0d7a1c2437e818b8cd61f442ef85870a2213a42a586ca82db257c44c896700ea1b1c346823f12a9056e0758848828b0af448b40dd81ba25bc4678a79148904f604f8567145d03760ad813d074e03740a288a304ae07dc0b640dd874e037412b829f0181037606e8164830338c447c416588ba345209ec0b902b604f40b2416d8d7601d4463413d817204f40adc49302b50596455849308b5057646c849f02b740044aa413d82b637dc09e415b878a1a244fc4145894a0e0408788ca81bb05140ad8a79008a0e0424983a50fda1eac739899101ba14442d9854b0a9e3a9c3728f2082b729e44e84157861203020a2c4a512720e04087896a828338c44f8413f8b6e255209ec6bb018104e609c89b90576262209cc2b1056a25f200ac5971c0a3f5c0918473017a014c00a8359020a0152094cf911c423f2208cc63d0c7e0d3433b8a90822b0cb44204113865a0062087c2291f2103c61d281831bee1c24078867a82130ddc7c38637022d02ce10b80b3019d040e5698cf081ff095c071c1f71f7102e643d802f8b8200ba059c0450b3e015c1d98e1116ba1c1407e81130bfe04fc1ec8ef10c4901762098116808b01742528045092a0f3c1e690051d01026e18a809a808b02e409c805d0926040c02280b301c6) (q (ReplayFast.packedGroup 6 0x42ad88830722124c739400180b2001c0008011000a0e1c7ef8e1b1f16095c1d380e1095e15ac00b8e3d158611640b7844e800b0e1c7ef8f8b04ae0e9c0728005037500060008a690a8e0d52008c00700b2386c1d383870ad6005c00880f504ce0cf2008c2330afe15a2005c361020a0212003c059000e00cc005838704ce15fc2c08067014e004403681d880cf0ea434f833d078101362648e2a8067001c02c84af0066025c34f865d0afe16042bc804d084e161423d840b00ce0044677803d03c6020426484c715c9019e1998e0513463cc2026c6e9170e09f2019c00700b207741338581006600462528493002100ce32e81d8802312ec35e86fd1fce260422d892280172e2434f8096800f01641c3803307820ea4003857f0b020404053400780b20e1c01983c106b6001c0e6857f1bdd001e008804d011601641c3803307820d6c0058007095e0d7c1ac80671dbe3f8400981b108163f64046830480cf00cc2d486c2809b01641c3803307820d6c008800b000e02942318069095e02a421580e8802301640198007095e0e1c1e0839100e215e420c8f150b62124c4c8400b839e2c9a003c059070e00cc1e083a9009a001c008806b0afe002a026c05900660e1c1e08067012a12bc040840b00e23d341ad8fd903620d7c1ae84af009a1284225857907e501c62c08579049a2f6c213406787820ea4183825b0b0215e4126806717b601c42c28640814b02440e7803904fa15ec07d8a871c86400a046c441087e390c046804c812b16044dd40338066016419b8462801702140054073997634740768c5e80c338c4513403380660164198833700c1019e76482990215013625080c31d5a0292019c059077a0cc419b84930afe1604060804d0b6200cc2a2809500cd00ce25783c7029600ca026c4af025e061c1c38453089e01cc75a8e43084202440cb881f049609c402641178d6209fa086cd491a06085468a410b9416053a080c06d00c6093207dc1cf049103d612b8409012600f45934095897a1aec6fb8095094e39d44f6809d13ed025604a894080cf22a410c88a6809b12bc033804d06d9038624182d106d902a607d8480812b24f404e889480cf0b44227845307ee040202fc2c9021a0b8202cc0f50bda15b4085838b00ce016412b85570ad606b40548d3d09422dcc2a48d530afa3d8407081171ab9016603380590ada04b202cc5ed0216067c21c8d5308c605547fd814700b2108c2108ce519ae359c6a380fd00be144c04a413fa00221ca096c4bd0d7637dc09f822511e204b44ff413f91aa04b44ae40f580ce03d2054c2570716385413d81ff0b060a6405440f5905603d2096c1eb1f1d045e1fe8d4680c301846a9410b8bda16a4085813f1ad5042e24984bd0d7a1b1c37e868d022d038652380f7120d01860968ccd00c2160468a8d4901c234fc1fb8421196e042c0758ba1192d03861fe840101c1011e2c0879e807f09fc13e8047010900ce019803e822f154c71883770b3a045c50b413f8b3e167450e413d87321aec0db86c6822321147cf883e80cf019c088412b88e63d02088c49301eb40042b6887281d3118c80184511c4a11ea05fc3a3123d008605e8020813b044404e4021817e008206dc3f903f214c2067c42b0b25030605f81cf04f902de23d8480814702f4040c14901e9014e05e805280cf019c06083a50102165c24989911ce62df43d585b10ab604cc0668f1508c60fdc6a9809100810206249812f09e61aec25784630d1d019e060806709260e9406d4067834e0e3c06084a7016e0204246848f0922019c0cc8a27017a046c1b8832513b6004c15386830292156c6fb8709019e19ac06685b10145020606080b7074a129c2f685a91ad612bc0408849097226447398b7d019a1b1c2d8855b02661a3478a843f0b620f742e5823714860ee2040c1a7025612bc253868f010211cc21683f701d104ee2d8855b019a3c52095c6bb09e502de24981a7074a17b40958225019e085c05b80cd0266095c0d88d53132239cc2d8855b1e2a0fdc21f8013023604141ac8e48825f0e3c239842d00ce066405f812e816f124c4f780b713fd04ae31e8df70dfa1aec03a8a4f1f3e286a060c0c1021317b4081c4631aa503062b680c1020612944ae8947091e043c1a080da8207040c4ed868b0d02056403a89648207124c4ae80b7816e3e7a07cc14902f903d60a1801281e721bc03f887881d3004c05e806681b712bc25281a71c0a04747eb8473017a004c0a483f70302116206cc31702a100ce019814d004202140d840c1834e01567fc83591ff6051c06d805501b23f82054ce670549014e05f8012806f09ac044402f8b6e28da006c2c906321632004c037015202e4006802f00a60e9c00489eb057626b419b83bb027a2472004c0b9015200dc006802f00a604fc1d383891be206ac2d48fdf0b822b4c0048cf9032a0aec13289950f6626a2029c10313d60ac4508402f801a00dc05480b9005e014c48e80c1142239140b640c1870e0ad44d6897912de0f1404f863d1c3a28ba029c02f001a02a40dc802f001a00dc05480b900a6057406088f301aa2f2447540c1894e124c1f183d901d61802029c1b30b82002407982b50b6e2652017c02f01520034022812b070e03d41d38f8b037a3eba006c03700a6003405c80c101d2247404f8a2f148a) (ReplayFast.packedGroup 6 0x10c478404f80f2013c34f80ca809f013c2b68a1b09224004509402f8b6a00ba027c0d30ada0144027869f00c1013e02884950746013c00080c6809f01542528051092a034442d8253074604740a38ff91ff6013c1ac834f019a21cc0418fc9055e213c7e9871080ab01441d1805500da1254062405580a20e8c25284951fea26442db89c880a32274028805500020324485405591ce0e04484812911f9014600a80438bda02347eb830302460e340cf8439028e3fe47fd805506b23b3c093808300860abc0fe8d8518fa336412c8ced1b7a01444cd83db1331034e24984a5000a03460048fff16ed032e00480c983ae2dda030c009092a0182063c009018b128c3da86ba8187060c09b811903420a2c1438674818303046358d8f043635e2060c0c1041e089c63a40c19b5a083464540bb8b22374a05bc4af01021162053c0df0bcd026e0e18996811f023c05387770136023c05388c90936209c04f88b104ae0e9c071889a814f026c04788c9115a02dc413809f11620ea424d83a31c621bec38087050e1219c42ff84b31f7615544678891078e22e401080a6816f232424d88ad1136209c04f88b1016b18741e2408f816a026c0478e45113622941bc83a70f4222e2047c08f016b22c404f8826811f229446488ad0b3e1ab43818663011e209a04dc8bf1192209c04f88b10936167c04d88b88167295c4ed40a98a823f3a01bc5b7006d029e164837d070e065c08388cd0b463f0c17183130382072c1dd400381fa000a04ec3410621025e1b0835305e50236015800880f301e4002802a80f30014004402b8b8200aa030c5b50a89010643b82bd139900162498033000a15b48008a32803f384437d8df70165001602084b1000a0e9c01984a5003e124c25d83c707761aec09983130e1201847c388b480c3129425d86bf0c561af437e80010066001404680a902c601e42558f3b2002018404e8a14803f12940008033003e22844128ff5111d007e24984a5000200cc00f808d1fea23fa020c0330002001414184a500821d2444b818d1141010601984a5097a1aec6fb8001000a0a0c24980411cea1fac0c689cc80cb019405a4041a0022542019c0051c8a0104019800117f6224a020c0330002129c23383a5092226442db889e806701d40198001008100ce0848033071200141d386bb1bee1c2400082170cd607dc09985b104ba118c0958abe806701d40008033008312942489001016d00ce2538033072e12440204033812e129c35e86fd00021edc07b8032812f000400283a70d7607dc1a983c10e1237dc064829b094e39d406380a704b608e404b40b788ce24c204ac4911ca500162498005012a0e042529001021e28f205ac4a5021e2592054c381094a02960878886812b0004046d0011399007e0358833094a12e435e8631003e221a016c0b5000f12440164005800a000424884a509761aec23387091f9226c2002c09508c60014257800101520e2440f808d157611cc00340958002124404a845b1fca029204ac4bd0d7a1bf400084910a8a16dc04a40a9800202a47f2849101ee400447240a98002124480080a790b207c441740a5a00224c204ac60f10b102366a98d031a2a15e41468d4c80bf0dec02f40718666034a036c001001101ae000885e80b3124c00cc377003101061bb81128067000400bc01710fd00162b68004805b119c307855108d63e02002c493000a04fa00bc46710b5001600080050022005c248802d056240044fa402d800200140088017016a02fc248807513221b0430f802d01a21882016c5b71165005e00280c5146500464e48bc513a900160008399000a00441db868b0d022aac03a848f022a2312008c01100ea1aec38481151f92227a008c115114100161cc82bd056e26d44d885b709222642000c00100b2124c002856b0eee3ac425280cd09721aec333866e800f12bc72180070901001602c8011002e090c0008059002e1a7c2528011092616a425c86bb0d7a1c2437e81110cd616dc74a8004802f040c008c58100b2005c0088df106b6000434f84930082032c337803307ee2f6c37080928023016400b838700021a7c252849300220f041c884b90d761af46fb86fd0222069473980332002156c5ed802d10c9004602c801700021a7c2528493066e197403584b9002205dc35d884b1072028468a406b8002124c32e81d9178100ce1d2849316fa39cc4c887ab026604ea00bc033002e025c02040178002124c2d484a51d2a12e40b086bb0d7a1c2437e806b002e178c08887ab00da0a3c68e406d904621ac04e886280d70164019838700cd00ce02c838700660cc40e68df306b602ec13d84cf0af618ba019c0010b523a542318d4e802f39cc7ed83a310790046086817703b1001e7218bb2800b21940508dcc800301640008faf00b2000404c80071f0a00146b38d21070e0f0c1d483910cba343c1468011019a182427987ab0d763f2c49f4011997e03ac0768ca118c61ba40b58177016d001e0008d2100b20e1c1e183a9072200140038d670cba343c1468011019a2e44631821309261eac4904011997e03b404b8c62800f0164000838707860ea412f83af013234840028d67000e32fc1038d671a422b3463180ef194210847598d4700da2b5c6874007840e0a3c0768c63048a08e46ae8d0f0a1219440c2400580b2))) (q (ReplayFast.packedGroup 6 0x263c25680a6801f00740048035008a0f7c19b8f8506b2003c00b80bd0afe3cc2007c001001600d43758f85066e0074004869f0116164400785790b02009c08082a8804f106c039400f800221c4423887d095a00c2005c035008a0074004838f0b52002c020811b001e009c02980851c6a04ac0b38fb71e61009e005801d1f4e0022007c01d0012010408d83df066e0d6406780f900a638d4798847308e2009c1fa844e8017003c01a85a9003a0024022838f008607f4049804702ea05bc0cc819708e602f4029800b016e005c16783f506b2009c1e181170af207640244047801e00d402280930b5207f40234043895e01141ef833706b2005c06780bd124e38d4798816908e60c2c013400f806a007400480450086003a024c001009100b60a4817300d2066423983e4801f003c2d4865d005a11cc6b8817502e6011e04c80010af2011c024c9971316263c06b89aa8087007400480350b520f7c19b808b01620d64067805b009614e406d4041834e0e3c0cc8197014604aa01ec0011442294c4b08a390936135201ac0010b5216442f68d6a80630c640ed402f873202a2015c2730bb900a6000809e80470004445401f800228b200cc31902610016000809b13a5000603c8005000200ac0368004802f02047f18012802b008c4f9401189ea007a002c015002200144e1807f139d004600a848f0022129c1008005200226f2008c01500220014497837d00c100560028017024200bc0188019002a16a401484930b3e38c403f8d1d0df602844fb402986f20e241d38fdf15a61e844c9859f0051005624987db002900660028121002225242498e3100321bea019c2bb19e100c6090800501e500be0908011000a00bc01884a71fea124c3b48014806300140088121005e21bc4158156805f2114027894911ae18d47fb402d87ee02da00cc7091f92254a00bc56d000a005c4df89d7002224cc2538200802f15b40088019005a005a00cc56d00220014249895b02ae286a00ac4a708b60632008ce45002a124c2528240800f167437987d0800b0b4c002856d0066124c008800706e6129c25c85af0d7a1bf41b9805d0c1e0102003c011000e01e400c86651e76129c14184b90d7a1bf430784a70fee0632008c0110926129c25c86bd0dfa0ddc09e802e8023001c79d8010805f11e44e740199c8a01e400c802f1f1615b4499402f803201e40178f8b0ada239a017c0190ada0e0c25380791f16043c4eb40198ada01e47c580191c8a12940184019892601e400c8f8b0702129c017810f121100be25384b90d7a1bf41c085df0fa21aec6fb8183072e16bc02c84bf04c219ec17d8054803301e47c5849306fe129c25c86bd0c621bf42ef83d10461000e0018216800f006472280070092005e00b84a71085001e0248043094e124c25c86bd0dfa1aec3848df700f2001c02880190bda015c3e88595005e047401a81771aa500d6091838d023e3fb404b8359007a00d4587402f80120e7401740579f8a2722028c04300a2124c25384b9053a1aea028c4a7092612e435e86fd00a23fd43e880558b3a2402028c9cf1f1e2392021c0190067129403c8e451f1600c64ae8139126500660198031094e0ddc24980190656043c42a40338062129c1b282bf057a010c4bd4031875e39140738086800f01e401883330626391400384a700a2381424684b90d7a1bf400c82b30bda318c019807d05ca21fa028c007094e01e401883330626124c25c86c70d1a2edc8008b56800f01e401883330626391407380511fae02ac4208933000e256a028c07900620ccc7228313094a039c02784b90d8e1a341dc89330ab2210a017ca35091e00bc0564019894e0e5c00c40499f1601e2018ce45067e01e42f68c631a660c8401881790266124c1d28b7c8063129c03c8107024a048c24984b90d7a1b1c31886fd0d1a00c411782231aba3cf467e4031894e0acc0188ded0092015a019c6bb0d8e1c243468fc9129e272c518804910e900c64ba89730112237200ec4390055001600280c9004500160048031000a00540118055006600041d084a70922116c028882d070602546fb8709034a007414a80f110b10146000849108b6129c0f8805680670004011801500aa124422d82050046005402a80331fae02ac09183a103060ccc1c282530c1e0e042a8805080c324c4094893680ab0004030805503e203dc41d4061800200cc1998e0502463f5c0558b1300ea1aec35e86c10e121bf430f8c0d074600742ad80dd00ee05fc0bc84450b0901564148fe511a50016002802300aa019424984a700c2116c1c180a480cb129c702848d08b602941c0806a80c3124c22d883280af20d409c882c80ab0054000806480a31bec381867b0cc60b1c5a8826e8063002402880550046015c24883770061015e0288055094e008c1bb82810149015601180510926116c03684a7002d01462b6801512b6008c0008aeb1085013e24a848f11ad00c61d080308047008c00a804f094e01444db81af0d761c247e289b080a3129c1c0810f08ce281a027c04f00a1000e02b800303250146011892c809f0e04252810f1281008e000802280870ddc0874015809e15b403c8015008627ba00ac01500871a7c0114015894a219c4fe84910086000400484b50d761af43848631002a3eec04e88f08087129443389b31fea) (q (ReplayFast.packedGroup 6 0x34008801306fa0004194801901aa04dc16480150522186a00cc0210155005616483170045004e0cf8012802300bc01583a70ad6002c0018001001a0eec19e8025003600e4048400f815a024c53c807e801316dc2cf837d003900160158009001e002c00883a7005e0e241dd80dd0b523f7c0028c5f1efe068c00f8cf8802300ac0168018801f00ac019800b002a003c1d3803100220aec1c0806d0f420192008c00b0012021c03a801100ba009c6b84031806200aa008c00b01a200440434015801600ac004801500e6032404982bb074e01a419b83bb0ace025a019c02b001200ec018c337003100b60048337066600ec0074019801616a406e8009002a02646978019015e0e9c34d83bb06de0d4c23f8a810bb9006e06e801a8057002c01a401581c20232007c00f0029006e2d48c5e800b000c016800500560c4c004833300620aec043837d0b3e006c38086710bfa0b7c11085b70ba1006e004801a80630ccc00b40058062000c01580a500120ccc03a80051e5600ca018c3af000600b60148338805700ac189806100ca0e4c028402b805e0ccc036806502e2063c6b8804f004f123426a40238736030a00cc093012a17b4004807306f2006437d8f91014100661cf85b70e1214d400c401d803a119423685dd00321bea006c07b0019007e10f806a801700a4001c0db0046007c0668f870e1a1bf40018fa10cc201340058076803f12b400f4003800600d200fc085011500761cf80a6801b007402c800d003e0e0c0138a4b1492126401580a8804f003400f802712b2292400e8059100e038445d402b8b3a00aa013c00d003e2924054801d00b216dc3358feb0e19003600e8059001a01e440380a2801b0074006801d00b2127c1c180a90d3e0274015859d0145007600f8089005a00c41d380070136010c037849b003a03fc013401d808200a47d2801d0d5900b6021801f0112001c04d804100de008624d80b4803b1bec384801c803f02a418f839315e2028a00ecfc50151003e00e800f01920314008804a801f032c2cf837d001e031c00e804b093e007c34f8049005602da00fc04b008e007c367401d85a6007401a400f80ce012c00e804705b6003c024401d800e032c009c03f0192027c55980b6800700840014009801200ba005c0090052000a004c045070e002c00e81231fae38141998009017a11d408e8081002601c40bc802d00c6162c1668e25055100be03e800d800600a400680970162015c05c83a501660b2418c866b11d6016c38780d50cee012c18683a70f42079c1bc82f700b900662db839f06320b24384865f003219ec2f2830d019209447f4400d800600bc04a802901260034050402f805e000c0698029002202b2017c78d0006035401481911c22005401b803d0c760152001c0cf00a600bc04580cd01760b4c24f838301be3f1453c800280230aac008402f80a6017c0608375011e00ba02fc0e50106014c24f8e310df61c240738b7700bd001600280ac817316dc05840af815e0ac403a8319010d02be05b8319002900be06080df005e0216254805e80fb003c046405f801e02e202ac0870c1e021200fc399017d003e00f800701c2035c071833b001d007e00f807d00a9007e0708001003e036405786330ce2167c02f40d981c2000400f83b3016101f6070801f0ba601f406c80b0803f038c02b80e100fe201c00f403b856200ea073ce450195038e01480e301cb001c02983a907060e141e0831301be18a401140e38052008c06f80c101c2035c0c440e18d3e00d4014869f01b7023c06080df0312008a05dc053019a020c0068022801f17b4007404f809e001c0344067876600fe01480148043008c24b8083019a001c26a808a800f023434f8001007e008405d802300ee126c06680df0646001a01fc08d007e1a7c231403f82f600fc19882cb01ba353a01fc08d071200a40334021811a0ea425883c70296054c1c48021032e1a542bf803e80770ad40354039807600e4493408f811e036c18f80290199023e06d80290181000e386871311d618c437e86431f1e000a028caf100a10006000808e80df000403740df80020b9a06ec0010b21036e000871e81af00040af40d380021fc2068c0010f71033e000872e819b000443e40cb800221b2064c0011289031e00088ac818b00043e640c18002220205dc001111102de00089fa8163000448240ad80022862055c001148102a60008a3a814b000451c40a380022972050c00112d9027e0008a0e813b000452f409b8002258a04bc00111b502560008956812700044a5408b8002211a044c0011499021e00089c6810b00045144083800221c203fc001116101f6000889080f3000446140778002218203ac00113a501ce000893a80db00044c7406b800225fa034c00112550196000899680c300044cf405d800223ba02dc00112190166000891280af000447d40558002246a029c001106d014600089aa809f0004471404d8002209a025c00111e901260008a10808f000450140438002296a020c001110900c60008a04804f00044ef401b800227a44e3401780020592007c0010b5202ea005c035026a000400585a90b22353a005c001001616c401a8045003a002434f800f0b521644789804d03c6147c00b831302ee030449583a5095a17aa00bc0010776006c1c8892b132e) (ReplayFast.packedGroup 1 0x600bc00080290056001c04980090129000600180010052001400b40018016067c00780030002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22667 : (runProg 6 (evenMask 217) (s22667,get4 s22667 0) p22667).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1.H2 := by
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
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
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
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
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
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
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
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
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
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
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
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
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
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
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
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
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
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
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
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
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
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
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
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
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
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3368 := (m.bitC 4 4 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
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
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4085 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4161 := (m.poolC true [13, 41] [16] 0 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4165 := (m.poolC true [13, 42] [16] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4441 := (m.poolC true [25, 41] [16] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4477 := (m.poolC true [26, 37] [16] 0 0 (by decide))
  have Z4489 := (m.poolC true [26, 42] [16] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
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
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6233 := (m.poolC false [10, 15] [12] 0 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [12] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6345 := (m.poolC false [15, 63] [12] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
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
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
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
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h16 h44 h60 h62 h63 h64 h80 h88 h91 h103 h104 h106 h120 h124 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u40 := (R u104 Z2030 104)
  have u102 := (R u120 (R u104 (R u103 Z2059 103) 104) 120)
  have u100 := (R u120 (R u104 (R u103 Z2062 103) 104) 120)
  have u112 := (R u120 (R u104 (R u103 Z2064 103) 104) 120)
  have u72 := (R u120 (R u104 (R u103 Z2066 103) 104) 120)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have good : Claims4 f s22667 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4528 u106 106),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z985,Z5536,Z985,Z985⟩,⟨Z1828,Z6564,Z1828,Z1828⟩,Z3339⟩,⟨⟨Z163,(R (R Z4854 u72 72) u112 112),Z163,Z163⟩,⟨(R Z1147 u88 88),(R Z5982 u88 88),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u109 Z2322 109),Z6833,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3613⟩,⟨⟨(R u65 Z446 65),(R (R Z5131 u91 91) u106 106),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1370,Z6178,Z1370,Z1370⟩,⟨(R u113 Z2556 113),(R (R Z7412 u16 16) u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3876⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z5327,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u62 (R u29 Z1509 29) 62),Z6366,(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨(R u120 (R u104 Z2883 104) 120),(R Z7506 u88 88),(R u120 (R u104 Z2883 104) 120),(R u120 (R u104 Z2883 104) 120)⟩,(R Z4206 u91 91)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4735 u72 72),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1002,(R Z5603 u112 112),Z1002,Z1002⟩,⟨(R u104 (R u103 Z2010 103) 104),(R Z6640 u44 44),(R u104 (R u103 Z2010 103) 104),(R u104 (R u103 Z2010 103) 104)⟩,Z3399⟩,⟨⟨Z218,(R Z4957 u102 102),Z218,Z218⟩,⟨(R Z1195 u88 88),(R Z6028 u64 64),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R (R (R (R Z2381 u102 102) u106 106) u112 112) u126 126),(R (R (R Z6945 u16 16) u64 64) u80 80),(R (R (R (R Z2381 u102 102) u106 106) u112 112) u126 126),(R (R (R (R Z2381 u102 102) u106 106) u112 112) u126 126)⟩,Z3647⟩,⟨⟨Z496,Z5194,Z496,Z496⟩,⟨(R u60 Z1422 60),(R (R Z6234 u16 16) u80 80),(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨(R u113 Z2604 113),(R (R (R (R Z7433 u16 16) u64 64) u80 80) u88 88),(R u113 Z2604 113),(R u113 Z2604 113)⟩,(R Z3994 u72 72)⟩,⟨⟨(R Z745 u16 16),(R (R Z5375 u100 100) u106 106),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u29 Z1567 29),Z6426,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u60 Z2962 60),(R (R Z7577 u64 64) u88 88),(R u60 Z2962 60),(R u60 Z2962 60)⟩,(R Z4296 u112 112)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4772 u72 72) u91 91),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1030,(R (R (R Z5675 u91 91) u102 102) u112 112),Z1030,Z1030⟩,⟨Z2220,Z6704,Z2220,Z2220⟩,Z3464⟩,⟨⟨(R Z294 u72 72),(R (R Z5014 u100 100) u106 106),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R Z1223 u56 56),(R Z6074 u44 44),(R Z1223 u56 56),(R Z1223 u56 56)⟩,⟨(R u49 Z2497 49),(R Z7107 u88 88),(R u49 Z2497 49),(R u49 Z2497 49)⟩,Z3761⟩,⟨⟨Z539,(R Z5228 u106 106),Z539,Z539⟩,⟨(R u29 Z1468 29),(R (R Z6294 u16 16) u80 80),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u49 Z2688 49),(R (R Z7455 u16 16) u80 80),(R u49 Z2688 49),(R u49 Z2688 49)⟩,Z4071⟩,⟨⟨Z883,(R Z5434 u102 102),Z883,Z883⟩,⟨(R (R Z1653 u80 80) u88 88),(R Z6470 u88 88),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R (R (R Z3048 u91 91) u124 124) u127 127),(R (R Z7668 u44 44) u88 88),(R (R (R Z3048 u91 91) u124 124) u127 127),(R (R (R Z3048 u91 91) u124 124) u127 127)⟩,(R Z4376 u91 91)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4808 u72 72) u112 112),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1099,(R (R Z5796 u102 102) u106 106),Z1099,Z1099⟩,⟨(R (R (R Z2293 u100 100) u112 112) u124 124),(R (R Z6791 u16 16) u80 80),(R (R (R Z2293 u100 100) u112 112) u124 124),(R (R (R Z2293 u100 100) u112 112) u124 124)⟩,Z3528⟩,⟨⟨(R u103 Z344 103),(R Z5079 u102 102),(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1330,Z6118,Z1330,Z1330⟩,⟨(R u49 Z2523 49),(R (R Z7301 u16 16) u80 80),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3817⟩,⟨⟨(R (R Z588 u16 16) u44 44),(R Z5263 u112 112),(R (R Z588 u16 16) u44 44),(R (R Z588 u16 16) u44 44)⟩,⟨(R u93 Z1493 93),(R (R Z6326 u16 16) u80 80),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R (R Z2810 u39 39) u56 56),(R (R Z7481 u16 16) u80 80),(R (R Z2810 u39 39) u56 56),(R (R Z2810 u39 39) u56 56)⟩,(R Z4143 u91 91)⟩,⟨⟨Z932,(R (R Z5474 u102 102) u106 106),Z932,Z932⟩,⟨Z1737,Z6518,Z1737,Z1737⟩,⟨(R u62 (R Z3183 u61 61) 62),(R (R Z7822 u44 44) u64 64),(R u62 (R Z3183 u61 61) 62),(R u62 (R Z3183 u61 61) 62)⟩,(R Z4450 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4556 u100 100) u102 102),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z990,(R Z5553 u102 102),Z990,Z990⟩,⟨(R u109 (R u103 Z1911 103) 109),Z6578,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,Z3355⟩,⟨⟨Z167,(R (R (R Z4871 u72 72) u102 102) u112 112),Z167,Z167⟩,⟨Z1152,Z5992,Z1152,Z1152⟩,⟨(R u109 Z2326 109),(R (R Z6868 u44 44) u64 64),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3617⟩,⟨⟨Z460,(R Z5141 u106 106),Z460,Z460⟩,⟨Z1380,(R Z6188 u88 88),Z1380,Z1380⟩,⟨(R u49 Z2576 49),(R (R Z7419 u16 16) u80 80),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3880⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z5334,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1529 93),Z6382,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u49 Z2907 49),Z7519,(R u49 Z2907 49),(R u49 Z2907 49)⟩,(R Z4227 u106 106)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4751 u72 72),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1006,(R (R Z5620 u102 102) u112 112),Z1006,Z1006⟩,⟨(R u45 Z2090 45),Z6656,(R u45 Z2090 45),(R u45 Z2090 45)⟩,Z3433⟩,⟨⟨Z244,(R Z4972 u106 106),Z244,Z244⟩,⟨(R Z1199 u88 88),Z6038,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u63 (R u45 Z2394 45) 63),(R (R Z7053 u16 16) u80 80),(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩,Z3675⟩,⟨⟨Z506,Z5202,Z506,Z506⟩,⟨(R u60 Z1429 60),(R Z6248 u88 88),(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u113 Z2614 113),(R (R Z7438 u16 16) u80 80),(R u113 Z2614 113),(R u113 Z2614 113)⟩,(R (R Z4014 u72 72) u102 102)⟩,⟨⟨(R Z771 u80 80),(R Z5397 u106 106),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u93 Z1582 93),Z6434,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R (R (R Z2995 u106 106) u124 124) u126 126),(R Z7616 u44 44),(R (R (R Z2995 u106 106) u124 124) u126 126),(R (R (R Z2995 u106 106) u124 124) u126 126)⟩,Z4318⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4784 u72 72),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1037 u88 88),(R (R Z5710 u100 100) u106 106),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z2230,(R (R Z6733 u16 16) u80 80),Z2230,Z2230⟩,Z3489⟩,⟨⟨(R Z298 u102 102),(R (R Z5024 u102 102) u112 112),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R u29 Z1255 29),Z6084,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u113 Z2508 113),(R (R Z7157 u44 44) u64 64),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3765⟩,⟨⟨Z547,(R Z5240 u106 106),Z547,Z547⟩,⟨(R u29 Z1475 29),(R (R (R Z6302 u16 16) u80 80) u88 88),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u62 Z2742 62),(R (R (R Z7468 u16 16) u44 44) u80 80),(R u62 Z2742 62),(R u62 Z2742 62)⟩,(R Z4085 u102 102)⟩,⟨⟨Z906,(R Z5443 u91 91),Z906,Z906⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z6478 u88 88),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u60 Z3054 60),(R (R Z7677 u64 64) u88 88),(R u60 Z3054 60),(R u60 Z3054 60)⟩,(R Z4386 u102 102)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4816 u72 72) u100 100),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1114,Z5954,Z1114,Z1114⟩,⟨(R u45 Z2302 45),Z6800,(R u45 Z2302 45),(R u45 Z2302 45)⟩,Z3545⟩,⟨⟨Z354,(R Z5092 u100 100),Z354,Z354⟩,⟨Z1348,Z6130,Z1348,Z1348⟩,⟨(R u49 Z2527 49),Z7330,(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3823⟩,⟨⟨Z595,(R (R Z5280 u102 102) u112 112),Z595,Z595⟩,⟨(R u93 Z1497 93),(R (R Z6334 u16 16) u80 80),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u120 Z2820 120),(R (R Z7486 u16 16) u80 80),(R u120 Z2820 120),(R u120 Z2820 120)⟩,(R Z4161 u106 106)⟩,⟨⟨Z941,(R (R Z5489 u106 106) u112 112),Z941,Z941⟩,⟨(R (R Z1762 u100 100) u106 106),(R Z6532 u64 64),(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),(R Z7852 u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩,(R (R Z4476 u91 91) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4593 u102 102) u106 106),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z994,(R Z5572 u112 112),Z994,Z994⟩,⟨(R Z1946 u40 40),Z6586,(R Z1946 u40 40),(R Z1946 u40 40)⟩,Z3373⟩,⟨⟨(R (R Z189 u72 72) u100 100),(R Z4916 u112 112),(R (R Z189 u72 72) u100 100),(R (R Z189 u72 72) u100 100)⟩,⟨Z1160,Z6006,Z1160,Z1160⟩,⟨(R u45 Z2331 45),(R (R Z6933 u16 16) u80 80),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3632⟩,⟨⟨Z475,(R (R Z5150 u100 100) u106 106),Z475,Z475⟩,⟨Z1385,(R Z6208 u44 44),Z1385,Z1385⟩,⟨(R u49 Z2586 49),(R (R (R Z7423 u16 16) u80 80) u88 88),(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3884⟩,⟨⟨(R Z692 u16 16),(R (R Z5354 u91 91) u102 102),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨Z1553,(R Z6402 u88 88),Z1553,Z1553⟩,⟨(R u113 Z2939 113),Z7564,(R u113 Z2939 113),(R u113 Z2939 113)⟩,Z4256⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4758 u72 72) u100 100),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1014,(R (R Z5653 u91 91) u100 100),Z1014,Z1014⟩,⟨Z2156,Z6668,Z2156,Z2156⟩,Z3452⟩,⟨⟨Z261,(R Z4986 u112 112),Z261,Z261⟩,⟨Z1204,Z6048,Z1204,Z1204⟩,⟨(R u109 Z2421 109),(R (R Z7071 u16 16) u80 80),(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3722⟩,⟨⟨(R Z511 u106 106),(R Z5210 u91 91),(R Z511 u106 106),(R Z511 u106 106)⟩,⟨Z1450,Z6260,Z1450,Z1450⟩,⟨Z2626,(R (R Z7442 u16 16) u80 80),Z2626,Z2626⟩,(R (R Z4030 u72 72) u112 112)⟩,⟨⟨Z776,(R Z5419 u91 91),Z776,Z776⟩,⟨Z1611,(R Z6448 u64 64),Z1611,Z1611⟩,⟨Z2999,(R Z7631 u64 64),Z2999,Z2999⟩,(R Z4332 u100 100)⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z4789 u72 72) u100 100),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1042,(R Z5719 u102 102),Z1042,Z1042⟩,⟨Z2237,(R (R Z6780 u16 16) u80 80),Z2237,Z2237⟩,Z3498⟩,⟨⟨Z303,Z5057,Z303,Z303⟩,⟨(R Z1304 u91 91),Z6094,(R Z1304 u91 91),(R Z1304 u91 91)⟩,⟨(R u113 Z2513 113),(R (R Z7197 u16 16) u80 80),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3793⟩,⟨⟨Z560,(R (R Z5249 u91 91) u102 102),Z560,Z560⟩,⟨(R u93 Z1485 93),(R (R Z6310 u16 16) u80 80),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u62 Z2754 62),(R (R (R Z7472 u16 16) u44 44) u80 80),(R u62 Z2754 62),(R u62 Z2754 62)⟩,Z4126⟩,⟨⟨Z922,(R Z5448 u91 91),Z922,Z922⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z6492 u64 64) u88 88),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R (R u60 Z3074 60) u64 64),Z7730,(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩,(R Z4404 u112 112)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4833 u72 72) u112 112),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1127,Z5964,Z1127,Z1127⟩,⟨(R u109 Z2313 109),(R Z6811 u44 44),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3566⟩,⟨⟨(R Z374 u16 16),Z5104,(R Z374 u16 16),(R Z374 u16 16)⟩,⟨Z1355,Z6146,Z1355,Z1355⟩,⟨(R u49 Z2531 49),(R (R (R Z7399 u16 16) u80 80) u88 88),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3854⟩,⟨⟨Z605,Z5313,Z605,Z605⟩,⟨(R u29 Z1501 29),(R (R (R Z6345 u16 16) u64 64) u80 80),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u120 Z2868 120),Z7490,(R u120 Z2868 120),(R u120 Z2868 120)⟩,Z4168⟩,⟨⟨Z960,Z5515,Z960,Z960⟩,⟨Z1789,(R Z6544 u44 44),Z1789,Z1789⟩,Z3318,(R (R Z4493 u91 91) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4651 u106 106),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z998,(R (R Z5593 u91 91) u112 112),Z998,Z998⟩,⟨(R u104 (R u103 Z2004 103) 104),(R Z6600 u64 64),(R u104 (R u103 Z2004 103) 104),(R u104 (R u103 Z2004 103) 104)⟩,Z3385⟩,⟨⟨(R (R Z193 u72 72) u100 100),Z4931,(R (R Z193 u72 72) u100 100),(R (R Z193 u72 72) u100 100)⟩,⟨Z1169,Z6014,Z1169,Z1169⟩,⟨(R u45 Z2336 45),(R (R Z6940 u16 16) u80 80),(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3639⟩,⟨⟨Z483,(R Z5172 u106 106),Z483,Z483⟩,⟨(R u60 Z1417 60),Z6218,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u49 Z2590 49),(R (R (R Z7429 u16 16) u80 80) u88 88),(R u49 Z2590 49),(R u49 Z2590 49)⟩,(R Z3982 u72 72)⟩,⟨⟨(R Z720 u80 80),(R Z5364 u102 102),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u63 (R u29 Z1557 29) 63),Z6412,(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R u60 Z2949 60),(R (R Z7571 u44 44) u88 88),(R u60 Z2949 60),(R u60 Z2949 60)⟩,(R Z4268 u91 91)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4768 u72 72),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1023,(R (R Z5658 u91 91) u112 112),Z1023,Z1023⟩,⟨Z2189,Z6680,Z2189,Z2189⟩,Z3458⟩,⟨⟨Z268,(R (R Z4997 u91 91) u112 112),Z268,Z268⟩,⟨Z1212,Z6060,Z1212,Z1212⟩,⟨(R (R (R Z2458 u16 16) u44 44) u64 64),(R (R Z7078 u16 16) u80 80),(R (R (R Z2458 u16 16) u44 44) u64 64),(R (R (R Z2458 u16 16) u44 44) u64 64)⟩,Z3756⟩,⟨⟨Z524,Z5216,Z524,Z524⟩,⟨(R (R Z1461 u91 91) u124 124),Z6276,(R (R Z1461 u91 91) u124 124),(R (R Z1461 u91 91) u124 124)⟩,⟨(R u120 Z2661 120),(R (R Z7447 u16 16) u80 80),(R u120 Z2661 120),(R u120 Z2661 120)⟩,Z4058⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5425,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R (R Z1631 u16 16) u64 64),(R Z6456 u88 88),(R (R Z1631 u16 16) u64 64),(R (R Z1631 u16 16) u64 64)⟩,⟨(R u60 Z3009 60),(R (R Z7642 u64 64) u88 88),(R u60 Z3009 60),(R u60 Z3009 60)⟩,(R Z4349 u112 112)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4801 u72 72) u91 91),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u93 Z1076 93),(R Z5738 u112 112),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z2241,(R (R Z6784 u16 16) u80 80),Z2241,Z2241⟩,Z3505⟩,⟨⟨(R Z323 u39 39),Z5067,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1322,Z6108,Z1322,Z1322⟩,⟨(R u113 Z2517 113),(R (R Z7237 u64 64) u88 88),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3810⟩,⟨⟨Z568,(R Z5258 u100 100),Z568,Z568⟩,⟨(R u93 Z1489 93),(R (R Z6316 u16 16) u80 80),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R (R Z2785 u102 102) u126 126),(R (R Z7476 u16 16) u80 80),(R (R Z2785 u102 102) u126 126),(R (R Z2785 u102 102) u126 126)⟩,Z4136⟩,⟨⟨Z927,Z5458,Z927,Z927⟩,⟨Z1712,(R Z6508 u44 44),Z1712,Z1712⟩,⟨(R (R u62 (R Z3179 u61 61) 62) u64 64),(R (R Z7753 u44 44) u64 64),(R (R u62 (R Z3179 u61 61) 62) u64 64),(R (R u62 (R Z3179 u61 61) 62) u64 64)⟩,(R Z4434 u102 102)⟩⟩,⟨⟨⟨Z158,(R (R (R Z4842 u72 72) u91 91) u106 106),Z158,Z158⟩,⟨(R Z1142 u88 88),Z5974,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u109 Z2317 109),(R (R Z6822 u44 44) u88 88),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3585⟩,⟨⟨(R (R Z379 u16 16) u40 40),Z5121,(R (R Z379 u16 16) u40 40),(R (R Z379 u16 16) u40 40)⟩,⟨Z1359,Z6156,Z1359,Z1359⟩,⟨(R u113 Z2552 113),(R (R Z7408 u16 16) u80 80),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3868⟩,⟨⟨(R Z612 u80 80),(R Z5318 u102 102),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u29 Z1505 29),(R Z6354 u88 88),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u120 (R u104 Z2874 104) 120),Z7498,(R u120 (R u104 Z2874 104) 120),(R u120 (R u104 Z2874 104) 120)⟩,Z4190⟩,⟨⟨Z972,(R Z5526 u91 91),Z972,Z972⟩,⟨Z1811,Z6552,Z1811,Z1811⟩,Z3325,(R Z4518 u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z4529,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z986 u91 91),(R Z5537 u112 112),(R Z986 u91 91),(R Z986 u91 91)⟩,⟨Z1834,(R Z6566 u64 64),Z1834,Z1834⟩,Z3351⟩,⟨⟨Z164,(R (R (R Z4859 u72 72) u100 100) u102 102),Z164,Z164⟩,⟨Z1148,(R Z5984 u88 88),Z1148,Z1148⟩,⟨(R u109 Z2323 109),(R Z6841 u44 44),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3614⟩,⟨⟨(R u65 Z447 65),(R Z5132 u91 91),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1374,Z6182,Z1374,Z1374⟩,⟨(R u113 Z2557 113),(R (R (R Z7416 u16 16) u44 44) u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3877⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z5328 u91 91),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u62 (R u29 Z1510 29) 62),Z6368,(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨(R u120 (R Z2888 u88 88) 120),(R Z7509 u88 88),(R u120 (R Z2888 u88 88) 120),(R u120 (R Z2888 u88 88) 120)⟩,Z4210⟩⟩,⟨⟨⟨Z35,(R Z4737 u72 72),Z35,Z35⟩,⟨Z1003,(R (R Z5610 u100 100) u106 106),Z1003,Z1003⟩,⟨(R u104 (R u103 Z2013 103) 104),(R Z6644 u44 44),(R u104 (R u103 Z2013 103) 104),(R u104 (R u103 Z2013 103) 104)⟩,Z3417⟩,⟨⟨(R u65 Z221 65),Z4960,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1196 u88 88),Z6030,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u45 Z2383 45),Z6956,(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3649⟩,⟨⟨Z497,Z5195,Z497,Z497⟩,⟨(R u60 Z1423 60),(R (R Z6236 u16 16) u80 80),(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R u113 Z2605 113),(R (R Z7434 u16 16) u80 80),(R u113 Z2605 113),(R u113 Z2605 113)⟩,(R Z3998 u72 72)⟩,⟨⟨(R Z747 u16 16),(R (R Z5377 u100 100) u112 112),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u63 (R u29 Z1568 29) 63),Z6428,(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u62 Z2965 62),(R Z7581 u44 44),(R u62 Z2965 62),(R u62 Z2965 62)⟩,Z4314⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4773 u72 72),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1031,(R (R (R Z5688 u91 91) u106 106) u112 112),Z1031,Z1031⟩,⟨Z2223,(R Z6708 u64 64),Z2223,Z2223⟩,Z3465⟩,⟨⟨(R (R Z295 u72 72) u102 102),(R (R Z5016 u100 100) u112 112),(R (R Z295 u72 72) u102 102),(R (R Z295 u72 72) u102 102)⟩,⟨(R Z1224 u56 56),Z6078,(R Z1224 u56 56),(R Z1224 u56 56)⟩,⟨(R u49 Z2498 49),(R (R Z7111 u44 44) u88 88),(R u49 Z2498 49),(R u49 Z2498 49)⟩,Z3762⟩,⟨⟨Z542,Z5229,Z542,Z542⟩,⟨(R u29 Z1471 29),(R (R Z6296 u16 16) u80 80),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u113 Z2708 113),(R (R Z7458 u16 16) u80 80),(R u113 Z2708 113),(R u113 Z2708 113)⟩,(R Z4075 u91 91)⟩,⟨⟨Z894,(R Z5436 u106 106),Z894,Z894⟩,⟨(R (R Z1656 u80 80) u88 88),(R Z6472 u88 88),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R (R Z3049 u91 91) u124 124),(R (R Z7669 u44 44) u88 88),(R (R Z3049 u91 91) u124 124),(R (R Z3049 u91 91) u124 124)⟩,Z4378⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4813 u72 72),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1107,(R (R (R Z5797 u102 102) u106 106) u112 112),Z1107,Z1107⟩,⟨(R (R (R (R Z2294 u100 100) u106 106) u112 112) u124 124),(R (R (R Z6792 u16 16) u64 64) u80 80),(R (R (R (R Z2294 u100 100) u106 106) u112 112) u124 124),(R (R (R (R Z2294 u100 100) u106 106) u112 112) u124 124)⟩,Z3531⟩,⟨⟨(R u103 Z345 103),(R Z5083 u112 112),(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1332,Z6120,Z1332,Z1332⟩,⟨(R u49 Z2524 49),(R (R Z7305 u16 16) u80 80),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3818⟩,⟨⟨(R (R Z590 u16 16) u44 44),(R (R Z5272 u100 100) u112 112),(R (R Z590 u16 16) u44 44),(R (R Z590 u16 16) u44 44)⟩,⟨(R u93 Z1494 93),(R (R Z6328 u16 16) u80 80),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u120 (R u103 Z2816 103) 120),(R (R (R Z7482 u16 16) u64 64) u80 80),(R u120 (R u103 Z2816 103) 120),(R u120 (R u103 Z2816 103) 120)⟩,(R Z4144 u91 91)⟩,⟨⟨Z933,(R Z5475 u102 102),Z933,Z933⟩,⟨(R (R (R Z1759 u100 100) u102 102) u106 106),Z6520,(R (R (R Z1759 u100 100) u102 102) u106 106),(R (R (R Z1759 u100 100) u102 102) u106 106)⟩,⟨(R u63 Z3229 63),(R (R Z7826 u44 44) u64 64),(R u63 Z3229 63),(R u63 Z3229 63)⟩,(R Z4451 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4563 u100 100) u106 106),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z991,(R (R Z5554 u102 102) u112 112),Z991,Z991⟩,⟨(R u109 (R u103 Z1912 103) 109),Z6580,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,Z3357⟩,⟨⟨Z175,(R (R (R Z4884 u72 72) u106 106) u112 112),Z175,Z175⟩,⟨Z1154,Z5994,Z1154,Z1154⟩,⟨(R u109 Z2328 109),Z6871,(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3618⟩,⟨⟨Z465,Z5142,Z465,Z465⟩,⟨Z1381,Z6194,Z1381,Z1381⟩,⟨(R u49 Z2577 49),(R (R Z7420 u16 16) u80 80),(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3881⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z5335 u112 112),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1531 93),Z6384,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2921 113),(R Z7546 u44 44),(R u113 Z2921 113),(R u113 Z2921 113)⟩,(R Z4234 u112 112)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4752 u72 72),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1007,(R Z5632 u106 106),Z1007,Z1007⟩,⟨(R u109 Z2121 109),Z6658,(R u109 Z2121 109),(R u109 Z2121 109)⟩,Z3434⟩,⟨⟨Z247,Z4973,Z247,Z247⟩,⟨Z1200,(R (R Z6042 u16 16) u80 80),Z1200,Z1200⟩,⟨(R u45 Z2395 45),(R Z7056 u88 88),(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3708⟩,⟨⟨(R Z507 u106 106),(R Z5203 u112 112),(R Z507 u106 106),(R Z507 u106 106)⟩,⟨(R u60 Z1431 60),Z6252,(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨(R u113 Z2615 113),(R (R Z7439 u16 16) u80 80),(R u113 Z2615 113),(R u113 Z2615 113)⟩,(R (R Z4016 u72 72) u102 102)⟩,⟨⟨(R Z772 u80 80),(R (R Z5398 u106 106) u112 112),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u93 Z1593 93),Z6436,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R (R Z2996 u106 106) u124 124),(R (R Z7617 u44 44) u64 64),(R (R Z2996 u106 106) u124 124),(R (R Z2996 u106 106) u124 124)⟩,Z4319⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4785 u72 72),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1038 u88 88),(R Z5711 u100 100),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z2231,(R Z6736 u88 88),Z2231,Z2231⟩,Z3491⟩,⟨⟨(R (R Z299 u72 72) u102 102),(R Z5036 u106 106),(R (R Z299 u72 72) u102 102),(R (R Z299 u72 72) u102 102)⟩,⟨(R u93 Z1286 93),Z6086,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u113 Z2509 113),(R (R (R Z7190 u16 16) u80 80) u88 88),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3767⟩,⟨⟨Z551,(R Z5242 u112 112),Z551,Z551⟩,⟨(R u29 Z1477 29),(R (R (R Z6304 u16 16) u80 80) u88 88),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u62 Z2743 62),(R (R (R Z7469 u16 16) u44 44) u80 80),(R u62 Z2743 62),(R u62 Z2743 62)⟩,(R Z4087 u102 102)⟩,⟨⟨Z907,(R (R Z5444 u91 91) u100 100),Z907,Z907⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z6480 u88 88),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u60 Z3056 60),(R Z7685 u88 88),(R u60 Z3056 60),(R u60 Z3056 60)⟩,(R Z4388 u102 102)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4819 u72 72) u106 106),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1116,Z5956,Z1116,Z1116⟩,⟨(R u45 Z2303 45),Z6803,(R u45 Z2303 45),(R u45 Z2303 45)⟩,Z3546⟩,⟨⟨Z356,(R Z5093 u102 102),Z356,Z356⟩,⟨Z1349,Z6134,Z1349,Z1349⟩,⟨(R u49 Z2528 49),(R Z7341 u88 88),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3824⟩,⟨⟨Z599,(R Z5292 u106 106),Z599,Z599⟩,⟨(R u93 Z1498 93),(R (R Z6336 u16 16) u80 80),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u120 (R u103 Z2823 103) 120),(R (R (R Z7487 u16 16) u64 64) u80 80),(R u120 (R u103 Z2823 103) 120),(R u120 (R u103 Z2823 103) 120)⟩,(R Z4162 u106 106)⟩,⟨⟨Z957,(R Z5494 u112 112),Z957,Z957⟩,⟨(R (R Z1763 u102 102) u106 106),Z6534,(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,(R u63 (R Z3237 u61 61) 63),(R (R Z4477 u91 91) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4594 u102 102) u106 106),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z995,(R Z5587 u91 91),Z995,Z995⟩,⟨(R Z1947 u40 40),Z6588,(R Z1947 u40 40),(R Z1947 u40 40)⟩,Z3375⟩,⟨⟨(R (R Z190 u72 72) u100 100),Z4922,(R (R Z190 u72 72) u100 100),(R (R Z190 u72 72) u100 100)⟩,⟨Z1161,Z6008,Z1161,Z1161⟩,⟨(R u62 (R u45 Z2332 45) 62),(R (R (R Z6934 u16 16) u80 80) u88 88),(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,Z3633⟩,⟨⟨Z476,(R (R Z5152 u100 100) u112 112),Z476,Z476⟩,⟨Z1413,Z6210,Z1413,Z1413⟩,⟨(R u49 Z2587 49),(R (R (R Z7425 u16 16) u80 80) u88 88),(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3885⟩,⟨⟨(R Z694 u16 16),(R (R Z5356 u91 91) u106 106),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u29 Z1554 29),(R Z6404 u88 88),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨Z2942,(R Z7565 u64 64),Z2942,Z2942⟩,Z4258⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4759 u72 72) u102 102),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1017,(R (R Z5654 u91 91) u102 102),Z1017,Z1017⟩,⟨(R Z2157 u44 44),(R Z6672 u64 64),(R Z2157 u44 44),(R Z2157 u44 44)⟩,Z3454⟩,⟨⟨Z262,(R Z4991 u91 91),Z262,Z262⟩,⟨Z1206,Z6050,Z1206,Z1206⟩,⟨(R u109 (R u103 Z2423 103) 109),(R (R Z7072 u16 16) u80 80),(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,Z3733⟩,⟨⟨Z512,Z5211,Z512,Z512⟩,⟨Z1451,(R Z6268 u44 44),Z1451,Z1451⟩,⟨Z2628,(R (R (R Z7443 u16 16) u64 64) u80 80),Z2628,Z2628⟩,(R (R Z4031 u72 72) u112 112)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5420,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1627 u16 16),(R Z6450 u88 88),(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u63 (R u60 Z3000 60) 63),(R (R Z7636 u44 44) u88 88),(R u63 (R u60 Z3000 60) 63),(R u63 (R u60 Z3000 60) 63)⟩,(R Z4333 u102 102)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4790 u72 72) u102 102),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u29 Z1044 29),(R (R Z5720 u102 102) u112 112),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z2238,(R (R (R Z6781 u16 16) u80 80) u88 88),Z2238,Z2238⟩,Z3500⟩,⟨⟨Z306,Z5058,Z306,Z306⟩,⟨Z1307,(R Z6098 u64 64),Z1307,Z1307⟩,⟨(R u113 Z2514 113),(R (R Z7199 u16 16) u80 80),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3794⟩,⟨⟨(R Z562 u91 91),(R (R Z5251 u91 91) u106 106),(R Z562 u91 91),(R Z562 u91 91)⟩,⟨(R u93 Z1486 93),(R (R Z6312 u16 16) u80 80),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R Z2757 u56 56),(R (R (R (R Z7473 u16 16) u44 44) u64 64) u80 80),(R Z2757 u56 56),(R Z2757 u56 56)⟩,Z4130⟩,⟨⟨Z923,(R (R Z5449 u91 91) u112 112),Z923,Z923⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6494,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R (R u60 (R Z3075 u44 44) 60) u64 64),(R Z7731 u64 64),(R (R u60 (R Z3075 u44 44) 60) u64 64),(R (R u60 (R Z3075 u44 44) 60) u64 64)⟩,(R Z4422 u91 91)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4838 u72 72) u91 91),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1128,Z5968,Z1128,Z1128⟩,⟨(R u109 Z2314 109),Z6812,(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3572⟩,⟨⟨(R (R Z375 u16 16) u40 40),Z5109,(R (R Z375 u16 16) u40 40),(R (R Z375 u16 16) u40 40)⟩,⟨Z1356,Z6148,Z1356,Z1356⟩,⟨(R u49 Z2532 49),(R (R Z7400 u16 16) u80 80),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3860⟩,⟨⟨Z606,(R Z5315 u91 91),Z606,Z606⟩,⟨(R u29 Z1502 29),(R (R (R Z6346 u16 16) u64 64) u80 80),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u120 (R u104 Z2869 104) 120),(R Z7494 u44 44),(R u120 (R u104 Z2869 104) 120),(R u120 (R u104 Z2869 104) 120)⟩,(R Z4170 u112 112)⟩,⟨⟨Z962,(R Z5516 u112 112),Z962,Z962⟩,⟨(R Z1791 u39 39),Z6546,(R Z1791 u39 39),(R Z1791 u39 39)⟩,Z3319,(R (R Z4494 u91 91) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z4655 u106 106) u112 112),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z999,(R Z5599 u102 102),Z999,Z999⟩,⟨(R u104 (R u103 Z2007 103) 104),(R Z6630 u44 44),(R u104 (R u103 Z2007 103) 104),(R u104 (R u103 Z2007 103) 104)⟩,Z3392⟩,⟨⟨Z194,(R Z4932 u112 112),Z194,Z194⟩,⟨Z1186,Z6016,Z1186,Z1186⟩,⟨(R u62 (R u45 Z2337 45) 62),(R (R Z6941 u16 16) u80 80),(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩,Z3642⟩,⟨⟨Z486,(R (R Z5173 u106 106) u112 112),Z486,Z486⟩,⟨Z1418,Z6220,Z1418,Z1418⟩,⟨(R u49 Z2591 49),(R (R (R Z7430 u16 16) u80 80) u88 88),(R u49 Z2591 49),(R u49 Z2591 49)⟩,(R Z3986 u72 72)⟩,⟨⟨(R Z721 u80 80),(R Z5366 u106 106),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u29 Z1564 29),Z6414,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u62 (R u60 Z2957 60) 62),(R Z7572 u88 88),(R u62 (R u60 Z2957 60) 62),(R u62 (R u60 Z2957 60) 62)⟩,Z4270⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4769 u72 72),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1024,(R (R (R Z5667 u91 91) u100 100) u112 112),Z1024,Z1024⟩,⟨Z2209,Z6692,Z2209,Z2209⟩,Z3460⟩,⟨⟨Z270,(R Z5002 u100 100),Z270,Z270⟩,⟨Z1213,Z6062,Z1213,Z1213⟩,⟨(R (R (R Z2459 u16 16) u40 40) u64 64),(R (R Z7079 u16 16) u80 80),(R (R (R Z2459 u16 16) u40 40) u64 64),(R (R (R Z2459 u16 16) u40 40) u64 64)⟩,Z3758⟩,⟨⟨Z531,(R Z5217 u112 112),Z531,Z531⟩,⟨(R (R Z1462 u91 91) u124 124),Z6280,(R (R Z1462 u91 91) u124 124),(R (R Z1462 u91 91) u124 124)⟩,⟨(R u120 Z2667 120),(R (R Z7451 u16 16) u80 80),(R u120 Z2667 120),(R u120 Z2667 120)⟩,Z4062⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z5426 u112 112),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R (R Z1632 u16 16) u64 64),(R Z6458 u88 88),(R (R Z1632 u16 16) u64 64),(R (R Z1632 u16 16) u64 64)⟩,⟨(R u63 Z3018 63),(R (R Z7645 u44 44) u88 88),(R u63 Z3018 63),(R u63 Z3018 63)⟩,(R Z4350 u112 112)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4802 u72 72),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u93 Z1077 93),(R (R (R Z5756 u100 100) u102 102) u112 112),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R (R (R (R Z2289 u100 100) u106 106) u112 112) u124 124),(R (R (R Z6786 u16 16) u44 44) u80 80),(R (R (R (R Z2289 u100 100) u106 106) u112 112) u124 124),(R (R (R (R Z2289 u100 100) u106 106) u112 112) u124 124)⟩,Z3506⟩,⟨⟨(R u103 Z341 103),(R Z5068 u112 112),(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1323,(R (R Z6110 u16 16) u80 80),Z1323,Z1323⟩,⟨(R u113 Z2518 113),(R Z7291 u64 64),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3811⟩,⟨⟨Z573,(R Z5259 u102 102),Z573,Z573⟩,⟨(R u93 Z1490 93),(R (R (R Z6321 u16 16) u44 44) u80 80),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2787,(R (R Z7477 u16 16) u80 80),Z2787,Z2787⟩,Z4138⟩,⟨⟨Z929,(R Z5459 u112 112),Z929,Z929⟩,⟨Z1723,Z6510,Z1723,Z1723⟩,⟨(R (R u62 (R Z3180 u61 61) 62) u64 64),(R Z7776 u44 44),(R (R u62 (R Z3180 u61 61) 62) u64 64),(R (R u62 (R Z3180 u61 61) 62) u64 64)⟩,(R Z4441 u106 106)⟩⟩,⟨⟨⟨Z159,(R (R Z4843 u72 72) u91 91),Z159,Z159⟩,⟨(R Z1143 u88 88),Z5976,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u109 Z2318 109),(R Z6826 u88 88),(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3589⟩,⟨⟨Z406,(R Z5122 u112 112),Z406,Z406⟩,⟨Z1363,Z6164,Z1363,Z1363⟩,⟨(R u113 Z2553 113),(R (R Z7409 u16 16) u80 80),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3873⟩,⟨⟨(R Z614 u80 80),(R Z5320 u106 106),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u29 Z1506 29),Z6358,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u120 Z2877 120),(R Z7500 u64 64),(R u120 Z2877 120),(R u120 Z2877 120)⟩,Z4194⟩,⟨⟨Z981,(R (R Z5527 u91 91) u112 112),Z981,Z981⟩,⟨(R Z1815 u100 100),Z6554,(R Z1815 u100 100),(R Z1815 u100 100)⟩,Z3327,(R Z4520 u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z4534 u112 112),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z988 u91 91),(R (R Z5546 u100 100) u112 112),(R Z988 u91 91),(R Z988 u91 91)⟩,⟨(R (R Z1840 u40 40) u44 44),(R Z6568 u64 64),(R (R Z1840 u40 40) u44 44),(R (R Z1840 u40 40) u44 44)⟩,Z3352⟩,⟨⟨Z165,(R (R (R Z4863 u72 72) u100 100) u112 112),Z165,Z165⟩,⟨Z1149,Z5988,Z1149,Z1149⟩,⟨(R u109 Z2324 109),(R Z6849 u44 44),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3615⟩,⟨⟨Z455,(R (R Z5133 u91 91) u112 112),Z455,Z455⟩,⟨Z1375,Z6184,Z1375,Z1375⟩,⟨(R u113 Z2558 113),(R (R Z7417 u16 16) u80 80),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3878⟩,⟨⟨(R u45 (R u29 Z638 29) 45),Z5329,(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u93 Z1527 93),(R Z6376 u44 44),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨Z2893,(R (R Z7511 u64 64) u88 88),Z2893,Z2893⟩,(R Z4218 u102 102)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4742 u72 72) u102 102),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1004,(R (R Z5612 u100 100) u112 112),Z1004,Z1004⟩,⟨(R u103 Z2022 103),(R Z6648 u44 44),(R u103 Z2022 103),(R u103 Z2022 103)⟩,Z3424⟩,⟨⟨(R u65 Z227 65),(R Z4961 u112 112),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1197 u88 88),Z6034,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u63 (R u45 Z2385 45) 63),(R (R Z6975 u44 44) u88 88),(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩,Z3651⟩,⟨⟨Z499,(R Z5196 u91 91),Z499,Z499⟩,⟨(R u60 Z1426 60),Z6238,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u113 Z2612 113),(R (R Z7435 u16 16) u80 80),(R u113 Z2612 113),(R u113 Z2612 113)⟩,(R (R Z4002 u72 72) u91 91)⟩,⟨⟨(R Z748 u16 16),(R Z5384 u102 102),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u63 (R u29 Z1569 29) 63),Z6430,(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R (R (R Z2993 u106 106) u124 124) u126 126),Z7582,(R (R (R Z2993 u106 106) u124 124) u126 126),(R (R (R Z2993 u106 106) u124 124) u126 126)⟩,Z4315⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4777 u72 72) u106 106),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1035,(R (R Z5693 u91 91) u112 112),Z1035,Z1035⟩,⟨Z2224,(R Z6712 u64 64),Z2224,Z2224⟩,Z3467⟩,⟨⟨(R (R Z296 u72 72) u102 102),(R (R Z5022 u102 102) u106 106),(R (R Z296 u72 72) u102 102),(R (R Z296 u72 72) u102 102)⟩,⟨(R Z1226 u56 56),Z6080,(R Z1226 u56 56),(R Z1226 u56 56)⟩,⟨(R u49 Z2505 49),(R Z7112 u88 88),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3763⟩,⟨⟨Z543,(R Z5230 u112 112),Z543,Z543⟩,⟨(R u29 Z1473 29),(R (R Z6298 u16 16) u80 80),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2731,(R (R Z7459 u16 16) u80 80),Z2731,Z2731⟩,Z4078⟩,⟨⟨Z904,Z5437,Z904,Z904⟩,⟨(R (R Z1657 u80 80) u88 88),(R Z6474 u88 88),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R (R (R Z3050 u91 91) u124 124) u127 127),(R (R Z7670 u44 44) u88 88),(R (R (R Z3050 u91 91) u124 124) u127 127),(R (R (R Z3050 u91 91) u124 124) u127 127)⟩,Z4380⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4814 u72 72) u91 91),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1108,(R (R Z5802 u102 102) u112 112),Z1108,Z1108⟩,⟨(R u45 Z2297 45),Z6793,(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3536⟩,⟨⟨(R u103 Z346 103),(R Z5090 u91 91),(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1335,(R Z6122 u88 88),Z1335,Z1335⟩,⟨(R u49 Z2525 49),(R (R (R Z7306 u16 16) u64 64) u80 80),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3820⟩,⟨⟨Z593,(R (R Z5278 u102 102) u106 106),Z593,Z593⟩,⟨(R u93 Z1495 93),(R (R Z6330 u16 16) u80 80),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u120 Z2817 120),(R (R Z7484 u16 16) u80 80),(R u120 Z2817 120),(R u120 Z2817 120)⟩,Z4146⟩,⟨⟨Z934,(R (R Z5476 u102 102) u112 112),Z934,Z934⟩,⟨(R (R (R Z1760 u100 100) u102 102) u106 106),Z6524,(R (R (R Z1760 u100 100) u102 102) u106 106),(R (R (R Z1760 u100 100) u102 102) u106 106)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R Z7829 u44 44) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩,(R Z4452 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4564 u100 100) u106 106),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z992,(R Z5566 u106 106),Z992,Z992⟩,⟨Z1934,Z6582,Z1934,Z1934⟩,Z3359⟩,⟨⟨Z181,(R Z4911 u100 100),Z181,Z181⟩,⟨Z1155,Z5996,Z1155,Z1155⟩,⟨Z2329,(R (R Z6886 u16 16) u80 80),Z2329,Z2329⟩,Z3619⟩,⟨⟨Z471,(R Z5143 u112 112),Z471,Z471⟩,⟨Z1382,Z6196,Z1382,Z1382⟩,⟨(R u49 Z2578 49),(R (R Z7421 u16 16) u80 80),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3882⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z5342 u100 100),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1532 93),Z6386,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u113 Z2928 113),(R (R Z7551 u44 44) u64 64),(R u113 Z2928 113),(R u113 Z2928 113)⟩,(R Z4236 u112 112)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4753 u72 72),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1008,(R (R Z5633 u106 106) u112 112),Z1008,Z1008⟩,⟨(R u109 Z2122 109),Z6660,(R u109 Z2122 109),(R u109 Z2122 109)⟩,Z3437⟩,⟨⟨Z249,(R Z4974 u112 112),Z249,Z249⟩,⟨Z1202,(R (R Z6044 u16 16) u80 80),Z1202,Z1202⟩,⟨(R u63 (R u45 Z2398 45) 63),(R (R Z7069 u16 16) u80 80),(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩,Z3710⟩,⟨⟨(R Z508 u106 106),Z5208,(R Z508 u106 106),(R Z508 u106 106)⟩,⟨(R u60 Z1432 60),Z6254,(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u113 Z2616 113),(R (R Z7440 u16 16) u80 80),(R u113 Z2616 113),(R u113 Z2616 113)⟩,(R (R Z4023 u72 72) u106 106)⟩,⟨⟨(R Z773 u80 80),(R Z5403 u112 112),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R (R Z1604 u91 91) u127 127),Z6440,(R (R Z1604 u91 91) u127 127),(R (R Z1604 u91 91) u127 127)⟩,⟨(R (R Z2997 u106 106) u126 126),Z7620,(R (R Z2997 u106 106) u126 126),(R (R Z2997 u106 106) u126 126)⟩,(R Z4322 u91 91)⟩⟩,⟨⟨⟨Z88,(R (R Z4787 u72 72) u91 91),Z88,Z88⟩,⟨(R Z1040 u88 88),(R (R Z5712 u100 100) u112 112),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z2235,(R (R Z6764 u16 16) u80 80),Z2235,Z2235⟩,Z3493⟩,⟨⟨Z300,(R (R Z5037 u106 106) u112 112),Z300,Z300⟩,⟨(R u93 Z1287 93),Z6090,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u113 Z2510 113),(R (R (R Z7195 u16 16) u44 44) u80 80),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3773⟩,⟨⟨Z556,(R Z5247 u91 91),Z556,Z556⟩,⟨(R (R u29 Z1483 29) u61 61),(R (R Z6306 u16 16) u80 80),(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u62 Z2751 62),(R (R (R Z7470 u16 16) u44 44) u80 80),(R u62 Z2751 62),(R u62 Z2751 62)⟩,(R Z4095 u106 106)⟩,⟨⟨Z920,(R (R Z5445 u91 91) u102 102),Z920,Z920⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6484 u88 88),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u60 Z3061 60),(R (R Z7686 u64 64) u88 88),(R u60 Z3061 60),(R u60 Z3061 60)⟩,(R Z4401 u112 112)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4821 u72 72) u112 112),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1119,Z5960,Z1119,Z1119⟩,⟨(R u45 Z2305 45),(R Z6805 u64 64),(R u45 Z2305 45),(R u45 Z2305 45)⟩,Z3547⟩,⟨⟨Z359,Z5096,Z359,Z359⟩,⟨Z1353,Z6136,Z1353,Z1353⟩,⟨(R u49 Z2529 49),(R (R Z7342 u64 64) u88 88),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3825⟩,⟨⟨Z600,(R (R Z5293 u106 106) u112 112),Z600,Z600⟩,⟨(R u93 Z1499 93),(R (R Z6340 u16 16) u80 80),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u103 Z2832 103),(R (R (R Z7488 u16 16) u64 64) u80 80),(R u103 Z2832 103),(R u103 Z2832 103)⟩,(R Z4163 u106 106)⟩,⟨⟨Z958,(R Z5509 u91 91),Z958,Z958⟩,⟨Z1765,Z6536,Z1765,Z1765⟩,(R (R (R (R Z3313 u112 112) u124 124) u126 126) u127 127),(R Z4489 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4596 u102 102) u106 106),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z996,(R (R Z5589 u91 91) u102 102),Z996,Z996⟩,⟨(R Z1948 u40 40),Z6592,(R Z1948 u40 40),(R Z1948 u40 40)⟩,Z3382⟩,⟨⟨(R Z191 u100 100),Z4923,(R Z191 u100 100),(R Z191 u100 100)⟩,⟨Z1164,Z6010,Z1164,Z1164⟩,⟨(R u45 Z2333 45),(R (R Z6935 u16 16) u80 80),(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3635⟩,⟨⟨Z478,(R (R Z5158 u102 102) u106 106),Z478,Z478⟩,⟨Z1414,Z6212,Z1414,Z1414⟩,⟨(R u49 Z2588 49),(R (R (R (R Z7427 u16 16) u44 44) u80 80) u88 88),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3886⟩,⟨⟨(R Z695 u16 16),(R Z5357 u91 91),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u29 Z1555 29),Z6408,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨Z2946,(R Z7566 u64 64),Z2946,Z2946⟩,Z4262⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4761 u72 72) u106 106),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1018,(R (R Z5656 u91 91) u106 106),Z1018,Z1018⟩,⟨(R Z2158 u44 44),Z6674,(R Z2158 u44 44),(R Z2158 u44 44)⟩,Z3455⟩,⟨⟨Z263,(R (R Z4993 u91 91) u102 102),Z263,Z263⟩,⟨Z1207,(R Z6054 u88 88),Z1207,Z1207⟩,⟨(R (R (R Z2456 u40 40) u44 44) u64 64),(R (R Z7073 u16 16) u80 80),(R (R (R Z2456 u40 40) u44 44) u64 64),(R (R (R Z2456 u40 40) u44 44) u64 64)⟩,Z3735⟩,⟨⟨Z515,(R Z5213 u102 102),Z515,Z515⟩,⟨Z1453,Z6270,Z1453,Z1453⟩,⟨(R u60 Z2648 60),(R (R Z7444 u16 16) u80 80),(R u60 Z2648 60),(R u60 Z2648 60)⟩,(R (R Z4032 u72 72) u112 112)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z5422 u102 102),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R (R Z1629 u16 16) u64 64),(R Z6452 u88 88),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u63 (R u60 Z3005 60) 63),(R Z7637 u88 88),(R u63 (R u60 Z3005 60) 63),(R u63 (R u60 Z3005 60) 63)⟩,(R Z4334 u102 102)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4792 u72 72) u106 106),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1065,(R Z5732 u106 106),Z1065,Z1065⟩,⟨Z2239,(R (R Z6782 u16 16) u80 80),Z2239,Z2239⟩,Z3501⟩,⟨⟨Z308,Z5062,Z308,Z308⟩,⟨Z1310,Z6102,Z1310,Z1310⟩,⟨(R u113 Z2515 113),(R (R Z7200 u16 16) u80 80),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3799⟩,⟨⟨Z565,(R Z5252 u91 91),Z565,Z565⟩,⟨(R u93 Z1487 93),(R (R Z6313 u16 16) u80 80),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u120 Z2764 120),(R (R Z7474 u16 16) u80 80),(R u120 Z2764 120),(R u120 Z2764 120)⟩,Z4132⟩,⟨⟨Z924,(R Z5455 u102 102),Z924,Z924⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6496,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z7734 u44 44),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩,Z4426⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R (R Z4839 u72 72) u91 91) u100 100),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1140,(R (R Z5970 u16 16) u80 80),Z1140,Z1140⟩,⟨(R u109 Z2315 109),Z6815,(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3574⟩,⟨⟨(R (R Z377 u16 16) u40 40),(R Z5110 u112 112),(R (R Z377 u16 16) u40 40),(R (R Z377 u16 16) u40 40)⟩,⟨Z1357,Z6150,Z1357,Z1357⟩,⟨(R u113 Z2550 113),(R (R Z7405 u16 16) u80 80),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3861⟩,⟨⟨Z607,Z5316,Z607,Z607⟩,⟨(R u29 Z1503 29),(R (R (R Z6348 u16 16) u64 64) u80 80),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u120 Z2871 120),Z7495,(R u120 Z2871 120),(R u120 Z2871 120)⟩,(R Z4171 u112 112)⟩,⟨⟨Z968,(R Z5521 u91 91),Z968,Z968⟩,⟨(R u103 Z1808 103),Z6548,(R u103 Z1808 103),(R u103 Z1808 103)⟩,Z3320,(R (R Z4496 u91 91) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z4656 u106 106) u112 112),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1000,(R Z5601 u106 106),Z1000,Z1000⟩,⟨(R u104 (R u103 Z2008 103) 104),(R Z6632 u44 44),(R u104 (R u103 Z2008 103) 104),(R u104 (R u103 Z2008 103) 104)⟩,Z3393⟩,⟨⟨(R u1 Z195 1),(R Z4947 u112 112),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1192,Z6020,Z1192,Z1192⟩,⟨(R u45 Z2338 45),(R (R Z6943 u16 16) u80 80),(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3644⟩,⟨⟨Z488,(R Z5178 u112 112),Z488,Z488⟩,⟨Z1419,(R Z6232 u64 64),Z1419,Z1419⟩,⟨(R u113 Z2602 113),(R (R (R Z7431 u16 16) u80 80) u88 88),(R u113 Z2602 113),(R u113 Z2602 113)⟩,(R Z3990 u72 72)⟩,⟨⟨Z722,Z5367,Z722,Z722⟩,⟨(R u29 Z1565 29),Z6416,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u62 (R u60 Z2958 60) 62),(R Z7575 u88 88),(R u62 (R u60 Z2958 60) 62),(R u62 (R u60 Z2958 60) 62)⟩,(R Z4276 u100 100)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4770 u72 72),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1025,(R (R (R Z5673 u91 91) u102 102) u106 106),Z1025,Z1025⟩,⟨(R Z2210 u44 44),Z6696,(R Z2210 u44 44),(R Z2210 u44 44)⟩,Z3462⟩,⟨⟨Z281,Z5006,Z281,Z281⟩,⟨Z1215,Z6064,Z1215,Z1215⟩,⟨(R (R (R (R Z2460 u16 16) u40 40) u44 44) u64 64),(R (R Z7080 u16 16) u80 80),(R (R (R (R Z2460 u16 16) u40 40) u44 44) u64 64),(R (R (R (R Z2460 u16 16) u40 40) u44 44) u64 64)⟩,Z3759⟩,⟨⟨Z534,Z5222,Z534,Z534⟩,⟨(R (R Z1463 u91 91) u124 124),Z6284,(R (R Z1463 u91 91) u124 124),(R (R Z1463 u91 91) u124 124)⟩,⟨(R (R Z2678 u100 100) u124 124),(R (R (R Z7452 u16 16) u64 64) u80 80),(R (R Z2678 u100 100) u124 124),(R (R Z2678 u100 100) u124 124)⟩,Z4063⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z5431 u91 91),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1639,(R Z6460 u88 88),Z1639,Z1639⟩,⟨(R (R Z3046 u124 124) u127 127),(R (R Z7651 u64 64) u88 88),(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩,Z4370⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z4803 u72 72) u100 100),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u93 Z1082 93),(R (R (R Z5769 u100 100) u106 106) u112 112),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R (R (R Z2291 u106 106) u112 112) u124 124),(R (R Z6787 u16 16) u80 80),(R (R (R Z2291 u106 106) u112 112) u124 124),(R (R (R Z2291 u106 106) u112 112) u124 124)⟩,Z3512⟩,⟨⟨(R u103 Z342 103),Z5073,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1327,(R (R Z6112 u16 16) u80 80),Z1327,Z1327⟩,⟨(R u113 Z2519 113),(R (R Z7294 u16 16) u80 80),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3813⟩,⟨⟨Z579,(R Z5261 u106 106),Z579,Z579⟩,⟨(R u93 Z1491 93),(R (R (R Z6322 u16 16) u44 44) u80 80),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u63 Z2802 63),(R (R (R Z7478 u16 16) u64 64) u80 80),(R u63 Z2802 63),(R u63 Z2802 63)⟩,Z4140⟩,⟨⟨Z930,(R (R Z5464 u100 100) u102 102),Z930,Z930⟩,⟨Z1735,Z6512,Z1735,Z1735⟩,⟨(R (R u62 (R Z3181 u61 61) 62) u64 64),(R (R Z7781 u44 44) u64 64),(R (R u62 (R Z3181 u61 61) 62) u64 64),(R (R u62 (R Z3181 u61 61) 62) u64 64)⟩,(R Z4442 u106 106)⟩⟩,⟨⟨⟨Z160,(R (R (R Z4844 u72 72) u91 91) u112 112),Z160,Z160⟩,⟨(R Z1144 u88 88),Z5978,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u109 Z2320 109),(R (R Z6828 u64 64) u88 88),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3591⟩,⟨⟨(R u1 Z408 1),(R Z5127 u91 91),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1368,Z6170,Z1368,Z1368⟩,⟨(R u113 Z2554 113),(R (R (R Z7410 u16 16) u64 64) u80 80),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3874⟩,⟨⟨(R Z616 u80 80),Z5321,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u62 (R u29 Z1507 29) 62),Z6362,(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R u120 (R u104 Z2878 104) 120),(R Z7501 u88 88),(R u120 (R u104 Z2878 104) 120),(R u120 (R u104 Z2878 104) 120)⟩,Z4198⟩,⟨⟨(R Z983 u91 91),(R Z5533 u102 102),(R Z983 u91 91),(R Z983 u91 91)⟩,⟨Z1821,Z6556,Z1821,Z1821⟩,Z3333,(R Z4526 u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R Z4536 u112 112),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z989,(R (R Z5552 u102 102) u106 106),Z989,Z989⟩,⟨(R u45 Z1879 45),(R Z6576 u44 44),(R u45 Z1879 45),(R u45 Z1879 45)⟩,Z3353⟩,⟨⟨Z166,(R (R (R Z4869 u72 72) u102 102) u106 106),Z166,Z166⟩,⟨Z1151,Z5990,Z1151,Z1151⟩,⟨(R u109 Z2325 109),(R Z6863 u44 44),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3616⟩,⟨⟨Z459,(R Z5138 u100 100),Z459,Z459⟩,⟨Z1376,(R Z6186 u88 88),Z1376,Z1376⟩,⟨Z2575,(R (R Z7418 u16 16) u80 80),Z2575,Z2575⟩,Z3879⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z5330 u100 100),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1528 93),Z6378,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u49 Z2895 49),Z7516,(R u49 Z2895 49),(R u49 Z2895 49)⟩,(R Z4219 u102 102)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4746 u72 72) u112 112),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1005,(R (R Z5618 u102 102) u106 106),Z1005,Z1005⟩,⟨(R u103 Z2029 103),Z6654,(R u103 Z2029 103),(R u103 Z2029 103)⟩,Z3427⟩,⟨⟨(R u65 Z232 65),Z4966,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1198 u88 88),Z6036,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u45 Z2386 45),(R Z6979 u88 88),(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3656⟩,⟨⟨Z502,Z5197,Z502,Z502⟩,⟨(R u60 Z1428 60),(R Z6246 u88 88),(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R u113 Z2613 113),(R (R (R Z7437 u16 16) u44 44) u80 80),(R u113 Z2613 113),(R u113 Z2613 113)⟩,(R Z4006 u72 72)⟩,⟨⟨Z750,(R (R Z5385 u102 102) u112 112),Z750,Z750⟩,⟨(R u93 Z1581 93),Z6432,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R (R Z2994 u124 124) u126 126),(R Z7612 u44 44),(R (R Z2994 u124 124) u126 126),(R (R Z2994 u124 124) u126 126)⟩,Z4316⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4779 u72 72) u112 112),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1036 u88 88),(R (R Z5708 u100 100) u102 102),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z2225,(R (R Z6716 u16 16) u80 80),Z2225,Z2225⟩,Z3488⟩,⟨⟨(R (R Z297 u72 72) u102 102),(R Z5023 u102 102),(R (R Z297 u72 72) u102 102),(R (R Z297 u72 72) u102 102)⟩,⟨Z1254,Z6082,Z1254,Z1254⟩,⟨(R u113 Z2506 113),(R Z7116 u88 88),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3764⟩,⟨⟨Z545,Z5236,Z545,Z545⟩,⟨(R u29 Z1474 29),(R (R Z6300 u16 16) u80 80),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2734,(R (R (R Z7460 u16 16) u64 64) u80 80),Z2734,Z2734⟩,Z4079⟩,⟨⟨Z905,(R Z5438 u112 112),Z905,Z905⟩,⟨(R (R Z1658 u80 80) u88 88),(R Z6476 u88 88),(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R (R Z3051 u91 91) u127 127),(R (R Z7671 u44 44) u88 88),(R (R Z3051 u91 91) u127 127),(R (R Z3051 u91 91) u127 127)⟩,(R Z4384 u100 100)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4815 u72 72),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1111,(R (R Z5838 u106 106) u112 112),Z1111,Z1111⟩,⟨(R u45 Z2299 45),(R Z6799 u44 44),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3540⟩,⟨⟨(R Z347 u72 72),Z5091,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1347,Z6128,Z1347,Z1347⟩,⟨(R u49 Z2526 49),Z7318,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3821⟩,⟨⟨Z594,(R Z5279 u102 102),Z594,Z594⟩,⟨(R u93 Z1496 93),(R (R Z6332 u16 16) u80 80),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u120 (R u103 Z2819 103) 120),(R (R (R Z7485 u16 16) u64 64) u80 80),(R u120 (R u103 Z2819 103) 120),(R u120 (R u103 Z2819 103) 120)⟩,(R Z4156 u102 102)⟩,⟨⟨Z936,(R Z5488 u106 106),Z936,Z936⟩,⟨(R (R Z1761 u100 100) u102 102),Z6528,(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),Z7849,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩,(R Z4470 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4572 u100 100) u112 112),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z993,(R (R Z5567 u106 106) u112 112),Z993,Z993⟩,⟨Z1943,Z6584,Z1943,Z1943⟩,Z3368⟩,⟨⟨(R Z188 u72 72),(R Z4912 u102 102),(R Z188 u72 72),(R Z188 u72 72)⟩,⟨Z1158,(R Z6004 u44 44),Z1158,Z1158⟩,⟨(R u45 Z2330 45),(R (R Z6932 u16 16) u80 80),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3620⟩,⟨⟨Z472,(R (R Z5148 u100 100) u102 102),Z472,Z472⟩,⟨Z1384,Z6198,Z1384,Z1384⟩,⟨(R u49 Z2579 49),(R (R (R Z7422 u16 16) u64 64) u80 80),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3883⟩,⟨⟨Z671,(R Z5347 u112 112),Z671,Z671⟩,⟨(R u93 Z1534 93),Z6394,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u113 Z2933 113),Z7554,(R u113 Z2933 113),(R u113 Z2933 113)⟩,Z4254⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4756 u72 72) u91 91),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1009,(R Z5638 u112 112),Z1009,Z1009⟩,⟨Z2146,Z6664,Z2146,Z2146⟩,Z3451⟩,⟨⟨Z260,(R Z4981 u100 100),Z260,Z260⟩,⟨Z1203,Z6046,Z1203,Z1203⟩,⟨(R u109 (R u103 Z2419 103) 109),(R (R (R Z7070 u16 16) u80 80) u88 88),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,Z3719⟩,⟨⟨(R Z509 u106 106),Z5209,(R Z509 u106 106),(R Z509 u106 106)⟩,⟨Z1434,Z6256,Z1434,Z1434⟩,⟨(R u113 Z2617 113),(R (R Z7441 u16 16) u80 80),(R u113 Z2617 113),(R u113 Z2617 113)⟩,(R (R Z4029 u72 72) u112 112)⟩,⟨⟨(R Z774 u80 80),Z5418,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1606,Z6444,Z1606,Z1606⟩,⟨(R (R (R Z2998 u106 106) u124 124) u126 126),Z7630,(R (R (R Z2998 u106 106) u124 124) u126 126),(R (R (R Z2998 u106 106) u124 124) u126 126)⟩,Z4326⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4788 u72 72),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z1041 u88 88),(R (R Z5718 u102 102) u106 106),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z2236,(R (R Z6779 u16 16) u80 80),Z2236,Z2236⟩,Z3495⟩,⟨⟨Z302,(R Z5042 u112 112),Z302,Z302⟩,⟨(R u93 Z1299 93),Z6092,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u113 Z2512 113),(R (R Z7196 u16 16) u80 80),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3774⟩,⟨⟨(R Z559 u91 91),(R (R Z5248 u91 91) u100 100),(R Z559 u91 91),(R Z559 u91 91)⟩,⟨(R u93 Z1484 93),(R (R Z6308 u16 16) u80 80),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u62 Z2752 62),(R (R (R Z7471 u16 16) u44 44) u80 80),(R u62 Z2752 62),(R u62 Z2752 62)⟩,Z4124⟩,⟨⟨Z921,(R (R Z5447 u91 91) u106 106),Z921,Z921⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6488 u88 88),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u60 Z3067 60),(R Z7712 u44 44),(R u60 Z3067 60),(R u60 Z3067 60)⟩,(R Z4402 u112 112)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4831 u72 72) u106 106),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1120,Z5962,Z1120,Z1120⟩,⟨(R (R u45 Z2312 45) u61 61),Z6807,(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,Z3550⟩,⟨⟨Z365,(R Z5097 u112 112),Z365,Z365⟩,⟨Z1354,(R Z6142 u44 44),Z1354,Z1354⟩,⟨(R u49 Z2530 49),(R (R Z7398 u16 16) u80 80),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3830⟩,⟨⟨Z601,(R Z5298 u112 112),Z601,Z601⟩,⟨Z1500,(R (R Z6344 u16 16) u80 80),Z1500,Z1500⟩,⟨(R u120 Z2867 120),(R Z7489 u88 88),(R u120 Z2867 120),(R u120 Z2867 120)⟩,Z4165⟩,⟨⟨Z959,Z5510,Z959,Z959⟩,⟨(R Z1788 u39 39),(R Z6542 u44 44),(R Z1788 u39 39),(R Z1788 u39 39)⟩,Z3317,(R Z4492 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4603 u102 102) u112 112),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z997,(R (R Z5591 u91 91) u106 106),Z997,Z997⟩,⟨(R Z1950 u40 40),Z6596,(R Z1950 u40 40),(R Z1950 u40 40)⟩,Z3384⟩,⟨⟨(R (R Z192 u72 72) u100 100),(R Z4928 u102 102),(R (R Z192 u72 72) u100 100),(R (R Z192 u72 72) u100 100)⟩,⟨Z1167,Z6012,Z1167,Z1167⟩,⟨(R u62 (R u45 Z2335 45) 62),(R (R (R Z6939 u16 16) u44 44) u80 80),(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩,Z3637⟩,⟨⟨Z480,(R (R Z5160 u102 102) u112 112),Z480,Z480⟩,⟨Z1416,Z6216,Z1416,Z1416⟩,⟨(R u49 Z2589 49),(R (R (R Z7428 u16 16) u80 80) u88 88),(R u49 Z2589 49),(R u49 Z2589 49)⟩,(R Z3980 u72 72)⟩,⟨⟨(R Z718 u80 80),(R (R Z5358 u91 91) u112 112),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u29 Z1556 29),Z6410,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u62 (R u60 Z2947 60) 62),(R Z7567 u88 88),(R u62 (R u60 Z2947 60) 62),(R u62 (R u60 Z2947 60) 62)⟩,(R Z4266 u91 91)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4763 u72 72) u112 112),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1019,(R Z5657 u91 91),Z1019,Z1019⟩,⟨(R Z2159 u44 44),Z6676,(R Z2159 u44 44),(R Z2159 u44 44)⟩,Z3456⟩,⟨⟨Z267,(R Z4996 u91 91),Z267,Z267⟩,⟨Z1209,Z6058,Z1209,Z1209⟩,⟨(R (R (R Z2457 u16 16) u40 40) u44 44),(R (R (R Z7075 u16 16) u44 44) u80 80),(R (R (R Z2457 u16 16) u40 40) u44 44),(R (R (R Z2457 u16 16) u40 40) u44 44)⟩,Z3737⟩,⟨⟨Z518,(R Z5215 u106 106),Z518,Z518⟩,⟨Z1456,Z6272,Z1456,Z1456⟩,⟨(R Z2651 u56 56),(R (R (R Z7446 u16 16) u44 44) u80 80),(R Z2651 u56 56),(R Z2651 u56 56)⟩,Z4055⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z5424 u106 106),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R (R Z1630 u16 16) u64 64),(R Z6454 u88 88),(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R u63 (R u60 Z3006 60) 63),(R Z7641 u88 88),(R u63 (R u60 Z3006 60) 63),(R u63 (R u60 Z3006 60) 63)⟩,(R Z4336 u102 102)⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z4799 u72 72),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u93 Z1070 93),(R (R Z5733 u106 106) u112 112),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z2240,(R (R Z6783 u16 16) u80 80),Z2240,Z2240⟩,Z3503⟩,⟨⟨Z321,(R Z5066 u106 106),Z321,Z321⟩,⟨Z1321,Z6106,Z1321,Z1321⟩,⟨(R u113 Z2516 113),(R (R (R Z7201 u16 16) u64 64) u80 80),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3800⟩,⟨⟨Z567,(R (R Z5253 u91 91) u112 112),Z567,Z567⟩,⟨(R u93 Z1488 93),(R (R Z6314 u16 16) u80 80),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u120 Z2773 120),(R (R Z7475 u16 16) u80 80),(R u120 Z2773 120),(R u120 Z2773 120)⟩,Z4134⟩,⟨⟨Z926,(R Z5457 u106 106),Z926,Z926⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6500,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7748 u44 44),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩,Z4428⟩⟩,⟨⟨⟨Z141,(R (R (R Z4840 u72 72) u91 91) u102 102),Z141,Z141⟩,⟨Z1141,(R (R Z5972 u16 16) u80 80),Z1141,Z1141⟩,⟨(R u109 Z2316 109),(R Z6817 u64 64),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3575⟩,⟨⟨(R (R Z378 u16 16) u40 40),(R Z5117 u100 100),(R (R Z378 u16 16) u40 40),(R (R Z378 u16 16) u40 40)⟩,⟨Z1358,Z6154,Z1358,Z1358⟩,⟨(R u113 Z2551 113),(R (R Z7406 u16 16) u80 80),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3866⟩,⟨⟨Z611,(R Z5317 u100 100),Z611,Z611⟩,⟨(R u62 (R u29 Z1504 29) 62),Z6350,(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨(R u120 (R u104 Z2872 104) 120),Z7497,(R u120 (R u104 Z2872 104) 120),(R u120 (R u104 Z2872 104) 120)⟩,(R Z4172 u112 112)⟩,⟨⟨Z969,(R (R Z5525 u91 91) u106 106),Z969,Z969⟩,⟨(R u103 Z1809 103),Z6550,(R u103 Z1809 103),(R u103 Z1809 103)⟩,Z3323,(R Z4517 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4676 u112 112),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1001,Z5602,Z1001,Z1001⟩,⟨(R u104 (R u103 Z2009 103) 104),(R Z6636 u44 44),(R u104 (R u103 Z2009 103) 104),(R u104 (R u103 Z2009 103) 104)⟩,Z3395⟩,⟨⟨(R u1 Z200 1),(R Z4954 u91 91),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1193,Z6024,Z1193,Z1193⟩,⟨(R u62 (R u45 Z2339 45) 62),(R (R Z6944 u16 16) u80 80),(R u62 (R u45 Z2339 45) 62),(R u62 (R u45 Z2339 45) 62)⟩,Z3645⟩,⟨⟨Z491,Z5193,Z491,Z491⟩,⟨(R u60 Z1420 60),(R (R Z6233 u16 16) u80 80),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u113 Z2603 113),(R (R (R Z7432 u16 16) u80 80) u88 88),(R u113 Z2603 113),(R u113 Z2603 113)⟩,(R Z3992 u72 72)⟩,⟨⟨Z724,(R Z5368 u112 112),Z724,Z724⟩,⟨(R u63 (R u29 Z1566 29) 63),(R Z6424 u44 44),(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R u62 (R u60 Z2959 60) 62),(R Z7576 u88 88),(R u62 (R u60 Z2959 60) 62),(R u62 (R u60 Z2959 60) 62)⟩,(R Z4294 u112 112)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4771 u72 72),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1029,(R (R Z5674 u91 91) u102 102),Z1029,Z1029⟩,⟨Z2217,(R Z6700 u64 64),Z2217,Z2217⟩,Z3463⟩,⟨⟨Z290,(R Z5007 u112 112),Z290,Z290⟩,⟨Z1218,Z6066,Z1218,Z1218⟩,⟨(R (R (R (R Z2461 u16 16) u40 40) u44 44) u64 64),(R (R (R Z7081 u16 16) u64 64) u80 80),(R (R (R (R Z2461 u16 16) u40 40) u44 44) u64 64),(R (R (R (R Z2461 u16 16) u40 40) u44 44) u64 64)⟩,Z3760⟩,⟨⟨Z536,(R Z5223 u91 91),Z536,Z536⟩,⟨(R (R Z1464 u91 91) u124 124),Z6288,(R (R Z1464 u91 91) u124 124),(R (R Z1464 u91 91) u124 124)⟩,⟨(R u49 Z2682 49),(R (R (R Z7454 u16 16) u44 44) u80 80),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z4066⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5432,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1645,(R (R Z6468 u44 44) u88 88),Z1645,Z1645⟩,⟨(R (R (R Z3047 u91 91) u124 124) u127 127),(R (R Z7667 u44 44) u88 88),(R (R (R Z3047 u91 91) u124 124) u127 127),(R (R (R Z3047 u91 91) u124 124) u127 127)⟩,(R Z4374 u91 91)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z4804 u72 72) u102 102),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1095,(R (R Z5774 u100 100) u112 112),Z1095,Z1095⟩,⟨(R (R (R Z2292 u100 100) u106 106) u124 124),(R (R Z6790 u16 16) u80 80),(R (R (R Z2292 u100 100) u106 106) u124 124),(R (R (R Z2292 u100 100) u106 106) u124 124)⟩,Z3525⟩,⟨⟨Z343,(R Z5078 u100 100),Z343,Z343⟩,⟨Z1329,Z6114,Z1329,Z1329⟩,⟨(R u113 Z2521 113),(R (R (R Z7295 u16 16) u80 80) u88 88),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3816⟩,⟨⟨(R Z586 u16 16),Z5262,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u93 Z1492 93),(R (R (R Z6324 u16 16) u44 44) u80 80),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u63 Z2805 63),(R (R Z7480 u16 16) u80 80),(R u63 Z2805 63),(R u63 Z2805 63)⟩,(R Z4142 u91 91)⟩,⟨⟨Z931,(R (R Z5468 u100 100) u112 112),Z931,Z931⟩,⟨Z1736,Z6516,Z1736,Z1736⟩,⟨(R (R u62 (R Z3182 u61 61) 62) u64 64),Z7794,(R (R u62 (R Z3182 u61 61) 62) u64 64),(R (R u62 (R Z3182 u61 61) 62) u64 64)⟩,(R Z4444 u106 106)⟩⟩,⟨⟨⟨Z162,(R (R Z4850 u72 72) u102 102),Z162,Z162⟩,⟨(R Z1145 u88 88),Z5980,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u109 Z2321 109),(R Z6832 u44 44),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3596⟩,⟨⟨(R u65 Z434 65),(R (R Z5129 u91 91) u102 102),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1369,(R (R Z6176 u16 16) u80 80),Z1369,Z1369⟩,⟨(R u113 Z2555 113),(R (R (R Z7411 u16 16) u80 80) u88 88),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3875⟩,⟨⟨(R Z617 u80 80),(R Z5322 u112 112),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u29 Z1508 29),Z6364,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u120 (R u104 Z2880 104) 120),(R (R Z7505 u44 44) u88 88),(R u120 (R u104 Z2880 104) 120),(R u120 (R u104 Z2880 104) 120)⟩,Z4203⟩,⟨⟨(R Z984 u91 91),(R Z5535 u106 106),(R Z984 u91 91),(R Z984 u91 91)⟩,⟨Z1822,Z6560,Z1822,Z1822⟩,Z3337,(R Z4527 u106 106)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22667 ok22667)
