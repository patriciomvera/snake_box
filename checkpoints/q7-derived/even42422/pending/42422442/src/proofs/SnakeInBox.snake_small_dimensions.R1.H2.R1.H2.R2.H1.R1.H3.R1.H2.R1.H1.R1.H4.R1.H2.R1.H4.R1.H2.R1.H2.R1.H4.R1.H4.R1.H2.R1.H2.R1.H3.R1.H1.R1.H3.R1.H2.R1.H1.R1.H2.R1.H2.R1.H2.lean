import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1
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
private def s30906 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3473719) (lf 16376070260) (lf 57349)) (node (lf 12953444521) (lf 138551552344142) (lf 12953444521) (lf 12953444521)) (node (lf 121509793800333) (lf 7896017207143898185774) (lf 121509793800333) (lf 121509793800333)) (node (lf 8855486620552901755048) (lf 78074452492296) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 110512261111943) (lf 3178857) (lf 110512261111943) (lf 110512261111943)) (node (lf 9076626847213796245654) (lf 864790088797028368) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 7852466245) (lf 8855355988668131672116) (lf 7852466245) (lf 7852466245)) (node (lf 1657386792662138960) (lf 675621317361451020) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 98966046916740) (lf 131954482479120) (lf 98966046916740) (lf 98966046916740)) (node (lf 1564855) (lf 864783491727196200) (lf 1564855) (lf 1564855)) (node (lf 1007711) (lf 9150548936441364922432) (lf 1007711) (lf 1007711)) (node (lf 140204310192311) (lf 936849887092932622) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 100617059360903) (lf 963870381587324982) (lf 100617059360903) (lf 100617059360903)) (node (lf 44535120437257) (lf 1144009971319816236) (lf 44535120437257) (lf 44535120437257)) (node (lf 7047258181) (lf 9298276023513268551766) (lf 7047258181) (lf 7047258181)) (node (lf 1148555359906676926) (lf 8707908120375079010326) (lf 1148555359906676926) (lf 1148555359906676926)))) (node (node (node (lf 7158066364012550996100) (lf 3293509) (lf 9076843027138708570180) (lf 7158066364012550996100)) (node (lf 12282388627) (lf 1135030259721961539) (lf 12282388627) (lf 12282388627)) (node (lf 61028197523471) (lf 8855301942174068244526) (lf 61028197523471) (lf 61028197523471)) (node (lf 68727060930605) (lf 8707601867903835865096) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 13624500363) (lf 3408249) (lf 13624500363) (lf 13624500363)) (node (lf 1116998273120780456) (lf 1116992771199516688) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 103367511432038389123694614) (lf 7527136373262611120182) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 16577880243) (lf 6125057699778824273932) (lf 16577880243) (lf 16577880243))) (node (node (lf 18791202838) (lf 1008913530189774888) (lf 18791202838) (lf 18791202838)) (node (lf 581699) (lf 9371756729744811786280) (lf 581699) (lf 581699)) (node (lf 16980386013) (lf 1144024264971239496) (lf 16980386013) (lf 16980386013)) (node (lf 136905775554793) (lf 972867689398337572) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 11342766217) (lf 963877535526600768) (lf 11342766217) (lf 11342766217)) (node (lf 128107668906183) (lf 963870381587218476) (lf 128107668906183) (lf 128107668906183)) (node (lf 9003074085041038983332) (lf 1130533257969762312) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3293449) (lf 114360215797796) (lf 3293449) (lf 3293449)))) (node (node (node (lf 13221666949) (lf 3178833) (lf 135253218738246) (lf 13221666949)) (node (lf 101716973625493) (lf 92364211552272) (lf 101716973625493) (lf 101716973625493)) (node (lf 53331750412305) (lf 9150548926545760272430) (lf 53331750412305) (lf 53331750412305)) (node (lf 1135037413930598604) (lf 7305793433487435923464) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 13691363460) (lf 3441023) (lf 13691363460) (lf 13691363460)) (node (lf 2056383) (lf 1080973869248479248) (lf 2056383) (lf 2056383)) (node (lf 9076770979996205891734) (lf 963870381587415094) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 136905641205941) (lf 1071957875780075532) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 303139) (lf 123151745310764) (lf 303139) (lf 303139)) (node (lf 1026930679425286276) (lf 8855337967672552390696) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 53332690018385) (lf 1144026463994495052) (lf 53332690018385) (lf 53332690018385)) (node (lf 2056315) (lf 13154549828) (lf 2056315) (lf 2056315))) (node (node (lf 3154485291) (lf 963880277192015939) (lf 3154485291) (lf 3154485291)) (node (lf 8560262138234951729288) (lf 1117002666804314156) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16577847527) (lf 138004548485228) (lf 16577847527) (lf 16577847527)) (node (lf 3473689) (lf 8707836071577133973542) (lf 3473689) (lf 3473689)))) (node (node (node (lf 13355786375) (lf 3473755) (lf 129756868477016) (lf 13355786375)) (node (lf 11437512780695877238806) (lf 136347495268368) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 123709085556937) (lf 864790089736650804) (lf 123709085556937) (lf 123709085556937)) (node (lf 132507192058031) (lf 8560262102494514708488) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 1224988445433233416) (lf 107215269134352) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 12953559221) (lf 1008923970718318608) (lf 12953559221) (lf 12953559221)) (node (lf 991321) (lf 8855337980866691924032) (lf 991321) (lf 991321)) (node (lf 69826975031351) (lf 118756651761676) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 810740302977712260) (lf 98966985883700) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 1035937878814244998) (lf 9150593959243499175976) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1990885) (lf 1080987063388209230) (lf 1990885) (lf 1990885)) (node (lf 1139548161054703836) (lf 828752501456273430) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 11142112669538808283150) (lf 1008918473160097859) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 59928551661581) (lf 1117010363385823276) (lf 59928551661581) (lf 59928551661581)) (node (lf 108807751488355205353373736) (lf 16846258284) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3309863) (lf 1071965575314260038) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 1204357) (lf 3506491) (lf 8560181070686570725444) (lf 1204357)) (node (lf 12886327464) (lf 1008923977362178134) (lf 12886327464) (lf 12886327464)) (node (lf 8117504253868195217548) (lf 9371756733043346669614) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7449976939) (lf 882786899952435208) (lf 7449976939) (lf 7449976939))) (node (node (lf 900812293645844612) (lf 3342697) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 101717107974313) (lf 963869282075574288) (lf 101717107974313) (lf 101717107974313)) (node (lf 186924762071108) (lf 1116991671688085556) (lf 186924762071108) (lf 186924762071108)) (node (lf 16175194345) (lf 882786900220870668) (lf 16175194345) (lf 16175194345))) (node (node (lf 5838659591) (lf 138551552344080) (lf 5838659591) (lf 5838659591)) (node (lf 2089151) (lf 963862685005742120) (lf 2089151) (lf 2089151)) (node (lf 1827037) (lf 9298167925027583557696) (lf 1827037) (lf 1827037)) (node (lf 9372063017957968232630) (lf 108861181181966) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 8486285992611741450374) (lf 1135007172595253302) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 57730333810761) (lf 918833285130780716) (lf 57730333810761) (lf 57730333810761)) (node (lf 7315693605) (lf 9298240000213807661152) (lf 7315693605) (lf 7315693605)) (node (lf 3195139) (lf 134150485868566) (lf 3195139) (lf 3195139)))) (node (node (node (lf 4630585349) (lf 3260743) (lf 134153572876356) (lf 4630585349)) (node (lf 1387141674136125476) (lf 1135039060579942512) (lf 1387141674136125476) (lf 1387141674136125476)) (node (lf 100949364644900102929465358) (lf 9150485876150976970798) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 110016382146554406048989228) (lf 7969741112153366380552) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 3020005387) (lf 3187075) (lf 3020005387) (lf 3020005387)) (node (lf 499755) (lf 918839882200645648) (lf 499755) (lf 499755)) (node (lf 122610110881943) (lf 9298023804341949300790) (lf 122610110881943) (lf 122610110881943)) (node (lf 66528306159669) (lf 90169349013516) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 2326540) (lf 98966985670700) (lf 2326540) (lf 2326540)) (node (lf 1630403) (lf 8264961092519480180776) (lf 1630403) (lf 1630403)) (node (lf 6510338127) (lf 8855446071655795523656) (lf 6510338127) (lf 6510338127)) (node (lf 136905775456441) (lf 107764488765508) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 12416524453) (lf 1080969471201927232) (lf 12416524453) (lf 12416524453)) (node (lf 128107132035269) (lf 900825483422728236) (lf 128107132035269) (lf 128107132035269)) (node (lf 7047274567) (lf 1130511268005314572) (lf 7047274567) (lf 7047274567)) (node (lf 3162383) (lf 127554355527716) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1543577607) (lf 3342673) (lf 118761215164496) (lf 1543577607)) (node (lf 134702859460757) (lf 1134999473395925008) (lf 134702859460757) (lf 134702859460757)) (node (lf 62128917192781) (lf 9150593962542034059310) (lf 62128917192781) (lf 62128917192781)) (node (lf 69826572574799) (lf 8707745983091911983112) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 43433863553039) (lf 92369915805712) (lf 43433863553039) (lf 43433863553039)) (node (lf 1126004373065187498) (lf 963882476215304208) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 6510288983) (lf 8265105215404137693238) (lf 6510288983) (lf 6510288983)) (node (lf 1135043461982863540) (lf 8560172032700990390284) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 1351843) (lf 138551552344108) (lf 1351843) (lf 1351843)) (node (lf 56630687948871) (lf 8265060171711282511912) (lf 56630687948871) (lf 56630687948871)) (node (lf 193520556818512) (lf 9371909871923351961676) (lf 193520556818512) (lf 193520556818512)) (node (lf 1007723) (lf 13288767558) (lf 1007723) (lf 1007723))) (node (node (lf 15772016811) (lf 1080973869248479299) (lf 15772016811) (lf 15772016811)) (node (lf 5302231115) (lf 1080976068271767596) (lf 5302231115) (lf 5302231115)) (node (lf 16577781927) (lf 1130533261996294212) (lf 16577781927) (lf 16577781927)) (node (lf 3440925) (lf 130853024677926) (lf 3440925) (lf 3440925)))) (node (node (node (lf 11208417415) (lf 3375457) (lf 9003074085033454960744) (lf 11208417415)) (node (lf 135802102669491) (lf 819750793317302288) (lf 135802102669491) (lf 135802102669491)) (node (lf 123159329734856) (lf 9150449850652492824628) (lf 123159329734856) (lf 123159329734856)) (node (lf 1144046262788374758) (lf 127552476479496) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 1225023080250834952) (lf 112161125400592) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 1564735) (lf 1144031961552699408) (lf 1564735) (lf 1564735)) (node (lf 8120901705) (lf 918839882334961728) (lf 8120901705) (lf 8120901705)) (node (lf 136905775538359) (lf 130851279847436) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 1026919682161262724) (lf 1008913530995081268) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 44535120453701) (lf 9372062974519473537064) (lf 44535120453701) (lf 44535120453701)) (node (lf 1990887) (lf 1135039055815114830) (lf 1990887) (lf 1990887)) (node (lf 9335178535360133824700) (lf 1071957876451164182) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 11142328850567594819598) (lf 1135019269370642508) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 12249124496039062568972) (lf 1117015860944044076) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 136904835915977) (lf 666609719791681544) (lf 136904835915977) (lf 136904835915977)) (node (lf 3375405) (lf 1044949475108126800) (lf 3375405) (lf 3375405))))) (node (node (node (node (lf 1204359) (lf 3440961) (lf 8560226106682844512324) (lf 1204359)) (node (lf 16107700392) (lf 1135024764781297750) (lf 16107700392) (lf 16107700392)) (node (lf 8707854109071898083468) (lf 7896026214343152943150) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16040943819) (lf 1044916486538067976) (lf 16040943819) (lf 16040943819))) (node (node (lf 1006739467) (lf 3408241) (lf 1006739467) (lf 1006739467)) (node (lf 136901614297257) (lf 1135006070465789968) (lf 136901614297257) (lf 136901614297257)) (node (lf 65426915254295) (lf 9298122882434240004148) (lf 65426915254295) (lf 65426915254295)) (node (lf 16175145169) (lf 1044916486806503436) (lf 16175145169) (lf 16175145169))) (node (node (lf 14429642899) (lf 92369915838504) (lf 14429642899) (lf 14429642899)) (node (lf 175926223028284) (lf 1144006672784916520) (lf 175926223028284) (lf 175926223028284)) (node (lf 1827027) (lf 9298276011418640646208) (lf 1827027) (lf 1827027)) (node (lf 2039929) (lf 114358739402766) (lf 2039929) (lf 2039929))) (node (node (lf 22542605918217) (lf 918839888039215168) (lf 22542605918217) (lf 22542605918217)) (node (lf 99135164195684672269221896) (lf 1080962874132037676) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 15638241477) (lf 9372081019704308629600) (lf 15638241477) (lf 15638241477)) (node (lf 3416479) (lf 8707610890496253411364) (lf 3416479) (lf 3416479)))) (node (node (node (lf 9463472261) (lf 3457353) (lf 9076734941847163109446) (lf 9463472261)) (node (lf 101716973740197) (lf 1144050653250650179) (lf 101716973740197) (lf 101716973740197)) (node (lf 44535523156041) (lf 9371864819434403758126) (lf 44535523156041) (lf 44535523156041)) (node (lf 139104396091621) (lf 891813890416492552) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 3020005381) (lf 3416479) (lf 3020005381) (lf 3020005381)) (node (lf 417835) (lf 1080969471201902608) (lf 417835) (lf 417835)) (node (lf 135804116164807) (lf 9298059833138968330294) (lf 135804116164807) (lf 135804116164807)) (node (lf 8121131061) (lf 8781397853597086302220) (lf 8121131061) (lf 8121131061))) (node (node (lf 1237135) (lf 109962102112300) (lf 1237135) (lf 1237135)) (node (lf 5167980613) (lf 8265006128515753967656) (lf 5167980613) (lf 5167980613)) (node (lf 8523604047) (lf 9298276015816687157320) (lf 8523604047) (lf 8523604047)) (node (lf 136905641107641) (lf 127555698065512) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 128105521160357) (lf 1135012667535679552) (lf 128105521160357) (lf 128105521160357)) (node (lf 128106595131529) (lf 1008911876090232876) (lf 128106595131529) (lf 128106595131529)) (node (lf 7449927719) (lf 16845471756) (lf 7449927719) (lf 7449927719)) (node (lf 3408145) (lf 936849888703545382) (lf 3408145) (lf 3408145)))) (node (node (node (lf 2617368583) (lf 3539285) (lf 129756331606096) (lf 2617368583)) (node (lf 9002857885867424759956) (lf 100059182366736) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 53331750363153) (lf 9372026949020989390894) (lf 53331750363153) (lf 53331750363153)) (node (lf 69826438324271) (lf 8560181037701221892104) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 9961593105863866925062) (lf 98959536447504) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 532541) (lf 1135019264605519888) (lf 532541) (lf 532541)) (node (lf 6510288983) (lf 9298167919530025418806) (lf 6510288983) (lf 6510288983)) (node (lf 2023543) (lf 108861046964236) (lf 2023543) (lf 2023543))) (node (node (lf 1351717) (lf 1008901984982138926) (lf 1351717) (lf 1351717)) (node (lf 98531217821732469624815622) (lf 1080956277062484008) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15101305049) (lf 9372026965513663807564) (lf 15101305049) (lf 15101305049)) (node (lf 2056427) (lf 13959856208) (lf 2056427) (lf 2056427))) (node (node (lf 59926403915789) (lf 1135017065582231619) (lf 59926403915789) (lf 59926403915789)) (node (lf 15772246155) (lf 117653516173356) (lf 15772246155) (lf 15772246155)) (node (lf 66528037642313) (lf 16845946950) (lf 66528037642313) (lf 66528037642313)) (node (lf 3178789) (lf 972885284000301124) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1140924423) (lf 3490145) (lf 135255500439656) (lf 1140924423)) (node (lf 135802102669463) (lf 95662746484752) (lf 135802102669463) (lf 135802102669463)) (node (lf 1728595) (lf 900818886755680308) (lf 1728595) (lf 1728595)) (node (lf 1144045712696983726) (lf 134149546344456) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 14161191059) (lf 5235040272) (lf 14161191059) (lf 14161191059)) (node (lf 4228309039) (lf 1144037459110920208) (lf 4228309039) (lf 4228309039)) (node (lf 136904298930377) (lf 9298077853035035983936) (lf 136904298930377) (lf 136904298930377)) (node (lf 136905775440087) (lf 6125057700878335901710) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 56628540203047) (lf 864791194952532022) (lf 56628540203047) (lf 56628540203047)) (node (lf 48933703852103) (lf 900815587817930796) (lf 48933703852103) (lf 48933703852103)) (node (lf 1925315) (lf 1144052852273938510) (lf 1925315) (lf 1925315)) (node (lf 14093884496544902529086) (lf 107762206408726) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 12819226791) (lf 117660831105102) (lf 12819226791) (lf 12819226791)) (node (lf 114912724082829) (lf 1135039055815114796) (lf 114912724082829) (lf 114912724082829)) (node (lf 136904835899561) (lf 7674476113383164837896) (lf 136904835899561) (lf 136904835899561)) (node (lf 3359023) (lf 13960151120) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 1335435) (lf 3547567) (lf 8560262135479863541828) (lf 1335435)) (node (lf 7717969971) (lf 1080987068958376032) (lf 7717969971) (lf 7717969971)) (node (lf 44535523106831) (lf 7379562416274619760686) (lf 44535523106831) (lf 44535523106831)) (node (lf 1941613) (lf 8707538817509052563464) (lf 1941613) (lf 1941613))) (node (node (lf 11476770955) (lf 3252619) (lf 11476770955) (lf 11476770955)) (node (lf 136902151184553) (lf 918834384642424848) (lf 136902151184553) (lf 136902151184553)) (node (lf 103367511432038939215151174) (lf 9298167918430513791028) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16577896691) (lf 1107966881589805068) (lf 16577896691) (lf 16577896691))) (node (node (lf 963870385950048390) (lf 900812295390167080) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1581247) (lf 810740297138339880) (lf 1581247) (lf 1581247)) (node (lf 2056403) (lf 9298077857433082495048) (lf 2056403) (lf 2056403)) (node (lf 66528306077785) (lf 936831195797913622) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 1333088032240467976) (lf 105558351306816) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 110514274869385) (lf 864791188308672556) (lf 110514274869385) (lf 110514274869385)) (node (lf 15906676901) (lf 1130493675550572552) (lf 15906676901) (lf 15906676901)) (node (lf 3547567) (lf 1107986674409717796) (lf 3547567) (lf 3547567)))) (node (node (node (lf 10000375941) (lf 3539277) (lf 8707908146763358076998) (lf 10000375941)) (node (lf 134702322573461) (lf 810740295393411088) (lf 134702322573461) (lf 134702322573461)) (node (lf 53331750412361) (lf 1135002771931119662) (lf 53331750412361) (lf 53331750412361)) (node (lf 9298240007368016167116) (lf 1071957875511640072) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 112159649513604) (lf 3539325) (lf 112159649513604) (lf 112159649513604)) (node (lf 1548459) (lf 918844280247222288) (lf 1548459) (lf 1548459)) (node (lf 135804116066455) (lf 8265060179407863906358) (lf 135804116066455) (lf 135804116066455)) (node (lf 136905641320629) (lf 936849886958714892) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 1826959) (lf 112163272884268) (lf 1826959) (lf 1826959)) (node (lf 112713432342661) (lf 7527172394363048755240) (lf 112713432342661) (lf 112713432342661)) (node (lf 17114587351) (lf 1008918473160114252) (lf 17114587351) (lf 17114587351)) (node (lf 1121531563521802424) (lf 891820488291565636) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 15637749897) (lf 918844288233209928) (lf 15637749897) (lf 15637749897)) (node (lf 128107668906121) (lf 1144019866924613676) (lf 128107668906121) (lf 128107668906121)) (node (lf 16040927463) (lf 2056340) (lf 16040927463) (lf 16040927463)) (node (lf 3358995) (lf 8560226090190170095654) (lf 3358995) (lf 3358995)))) (node (node (node (lf 4765048839) (lf 3490135) (lf 8707908156658962727000) (lf 4765048839)) (node (lf 1499191) (lf 5234851856) (lf 1499191) (lf 1499191)) (node (lf 101553310987325458780586000) (lf 7084369478396991160372) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 69826438094895) (lf 8560226073697495678984) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 9346855575561) (lf 100060054863888) (lf 9346855575561) (lf 9346855575561)) (node (lf 8389107765) (lf 131948912164880) (lf 8389107765) (lf 8389107765)) (node (lf 6510288969) (lf 7527172407557188288576) (lf 6510288969) (lf 6510288969)) (node (lf 69827109511223) (lf 9076734909961325903884) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 88255274378863047984037892) (lf 864790095440904244) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 127007083520135) (lf 9150548923247225389096) (lf 127007083520135) (lf 127007083520135)) (node (lf 843877) (lf 1080981565829988430) (lf 843877) (lf 843877)) (node (lf 1711436586065690684) (lf 1062977065341255784) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 11068532865973856059404) (lf 112155421147203) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 42336231399437) (lf 138546787237932) (lf 42336231399437) (lf 42336231399437)) (node (lf 108807751488355205487820840) (lf 14496522328) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3162407) (lf 13154844740) (lf 3162407) (lf 3162407)))) (node (node (node (lf 2751602697) (lf 3195235) (lf 135256305746036) (lf 2751602697)) (node (lf 135801968320663) (lf 1116988373152940048) (lf 135801968320663) (lf 135801968320663)) (node (lf 14430134419) (lf 9371846808334429126708) (lf 14430134419) (lf 14430134419)) (node (lf 62129856913489) (lf 6124958620587021942796) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 98966046916740) (lf 123156241842192) (lf 98966046916740) (lf 98966046916740)) (node (lf 12953575599) (lf 1135043453861691408) (lf 12953575599) (lf 12953575599)) (node (lf 1117015867454570696) (lf 1116998268757852224) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 140204310421687) (lf 7674593210272011567118) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 88859811120685952352403462) (lf 900819985864613942) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 48933166964745) (lf 1008901980485435436) (lf 48933166964745) (lf 48933166964745)) (node (lf 8929278100447367282850) (lf 9371954913417183887446) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 140204310388927) (lf 8781587010278994346006) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 96218744414351) (lf 136347495546947) (lf 96218744414351) (lf 96218744414351)) (node (lf 130306155323589) (lf 1144052852273938476) (lf 130306155323589) (lf 130306155323589)) (node (lf 132506789159081) (lf 6124958618387998687240) (lf 132506789159081) (lf 132506789159081)) (node (lf 3424565) (lf 15570763880) (lf 3424565) (lf 3424565)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3506487) (lf 16510287990) (lf 77978150488493595035746308)) (node (lf 16174669993) (lf 139646433083459) (lf 16174669993) (lf 16174669993)) (node (lf 130305886822541) (lf 8264952088618760306734) (lf 130305886822541) (lf 130305886822541)) (node (lf 9150634525732254580904) (lf 738671711876317192) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 110512261111941) (lf 3211625) (lf 110512261111941) (lf 110512261111941)) (node (lf 9076653869361651826838) (lf 900818886352863248) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 186922882973764) (lf 963869282075787316) (lf 186922882973764) (lf 186922882973764)) (node (lf 132507192107241) (lf 738671712144752652) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 12080816260) (lf 136347495456784) (lf 12080816260) (lf 12080816260)) (node (lf 17114325175) (lf 900812289283031080) (lf 17114325175) (lf 17114325175)) (node (lf 680011) (lf 9298122889031309770816) (lf 680011) (lf 680011)) (node (lf 135805189939383) (lf 1071957875914293262) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 127005875364007) (lf 1008906378532118582) (lf 127005875364007) (lf 127005875364007)) (node (lf 57730333745221) (lf 819754091852234796) (lf 57730333745221) (lf 57730333745221)) (node (lf 7047258149) (lf 9372062999808240975958) (lf 7047258149) (lf 7047258149)) (node (lf 9408965512754617893054) (lf 127553416003606) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 1089541) (lf 3162439) (lf 127556503011396) (lf 1089541)) (node (lf 16308953267) (lf 1135030264486920288) (lf 16308953267) (lf 16308953267)) (node (lf 100949364644900102929465414) (lf 9150449847353957941294) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 62129722466349) (lf 90169080578056) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 909820592747806859) (lf 3424633) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 1116998273120764072) (lf 1135007169977434128) (lf 1116998273120764072) (lf 1116998273120764072)) (node (lf 119311441748167) (lf 864791189248278582) (lf 119311441748167) (lf 119311441748167)) (node (lf 9224480056519836713138) (lf 828752500785184780) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 153937533648904) (lf 1080956280485314600) (lf 153937533648904) (lf 153937533648904)) (node (lf 614467) (lf 7379517376979811090472) (lf 614467) (lf 614467)) (node (lf 16980353229) (lf 9150548940839411433544) (lf 16980353229) (lf 16980353229)) (node (lf 136905775554777) (lf 11007066148) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 15637749927) (lf 1008911876090257472) (lf 15637749927) (lf 15637749927)) (node (lf 119310502125705) (lf 1008906378532012076) (lf 119310502125705) (lf 119310502125705)) (node (lf 1892455) (lf 16845438984) (lf 1892455) (lf 1892455)) (node (lf 3326217) (lf 8560262117887677497380) (lf 3326217) (lf 3326217)))) (node (node (node (lf 13221798021) (lf 3211601) (lf 8560262142076933308496) (lf 13221798021)) (node (lf 134702591025317) (lf 1008898681950502928) (lf 134702591025317) (lf 134702591025317)) (node (lf 62127843434513) (lf 9298122879135705120814) (lf 62127843434513) (lf 62127843434513)) (node (lf 1135039063399366860) (lf 7674728314962298044424) (lf 1135039063399366860) (lf 1135039063399366860))) (node (node (lf 1171471) (lf 3473791) (lf 1171471) (lf 1171471)) (node (lf 1466539) (lf 1117002666804314128) (lf 1466539) (lf 1466539)) (node (lf 9076798002144061472918) (lf 1008906378532208694) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 139104664461493) (lf 12349177868) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 319523) (lf 123158389325868) (lf 319523) (lf 319523)) (node (lf 1026932878448541828) (lf 9150485872852442087464) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1585320401457315920) (lf 8265105227498765598796) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 1024123) (lf 936857584076980294) (lf 1024123) (lf 1024123))) (node (node (lf 3154468875) (lf 963880284506996808) (lf 3154468875) (lf 3154468875)) (node (lf 8560262142083443769480) (lf 112155421147180) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16040911047) (lf 138005085356148) (lf 16040911047) (lf 16040911047)) (node (lf 3522841) (lf 118758396592166) (lf 3522841) (lf 3522841)))) (node (node (node (lf 10134610055) (lf 3490139) (lf 130856380121176) (lf 10134610055)) (node (lf 11437512784544503480342) (lf 138546786959376) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 132505178579145) (lf 7896071253637961613364) (lf 132505178579145) (lf 132505178579145)) (node (lf 140203907735727) (lf 8707836055084459556872) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 10035389073414974177288) (lf 109962102112272) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 16980123837) (lf 1080981565829988368) (lf 16980123837) (lf 16980123837)) (node (lf 66526963769417) (lf 9150485886046581620800) (lf 66526963769417) (lf 66526963769417)) (node (lf 113038991888536552793096246) (lf 8707908114877520871436) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 1026919682362613922) (lf 963869287243235380) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 8486466154191170060422) (lf 9298167911833444024360) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1876163) (lf 1117015860944044110) (lf 1876163) (lf 1876163)) (node (lf 1139548161054703804) (lf 90170020102166) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 11142328850567594852390) (lf 1008918479804039244) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 12249124497688531386436) (lf 1135024762163740716) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 136905372803303) (lf 16846274670) (lf 136905372803303) (lf 136905372803303)) (node (lf 3326247) (lf 1107994372333289542) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 1335429) (lf 3350935) (lf 9076689904751377694788) (lf 1335429)) (node (lf 16107552936) (lf 1080981571400237142) (lf 16107552936) (lf 16107552936)) (node (lf 8707800064226900869260) (lf 7084369475098456277038) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16040960235) (lf 891794099207192584) (lf 16040960235) (lf 16040960235))) (node (node (lf 900812293645844612) (lf 3244397) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 136901614297269) (lf 1008905279020367888) (lf 136901614297269) (lf 136901614297269)) (node (lf 1761367) (lf 1135006070466002996) (lf 1761367) (lf 1761367)) (node (lf 16175194321) (lf 891794099475628044) (lf 16175194321) (lf 16175194321))) (node (node (lf 5838921751) (lf 139648916504592) (lf 5838921751) (lf 5838921751)) (node (lf 1581121) (lf 1008898681950535720) (lf 1581121) (lf 1581121)) (node (lf 1810643) (lf 9150666030031676768320) (lf 1810643) (lf 1810643)) (node (lf 9150697582724241866934) (lf 7969930266636251168782) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 8486322021408760414342) (lf 1135014320695902262) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 48933703852041) (lf 98961281417260) (lf 48933703852041) (lf 48933703852041)) (node (lf 6778560549) (lf 9372026976508780085344) (lf 6778560549) (lf 6778560549)) (node (lf 3219847) (lf 135249997512726) (lf 3219847) (lf 3219847)))) (node (node (node (lf 2483134469) (lf 3293511) (lf 7969930297422576746566) (lf 2483134469)) (node (lf 11363716799950764785700) (lf 1144046255204073539) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 100949364644900102929432590) (lf 918829986730311726) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 139104396091627) (lf 8707610875103090622472) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 3020038157) (lf 3219847) (lf 3020038157) (lf 3020038157)) (node (lf 1007677) (lf 105558351282192) (lf 1007677) (lf 1007677)) (node (lf 135804250415303) (lf 9371810780636921724982) (lf 135804250415303) (lf 135804250415303)) (node (lf 8389599349) (lf 828753600296828940) (lf 8389599349) (lf 8389599349))) (node (node (lf 2326588) (lf 105564055535660) (lf 2326588) (lf 2326588)) (node (lf 1663171) (lf 7379562412976084877352) (lf 1663171) (lf 1663171)) (node (lf 8523620447) (lf 9150593976835685220424) (lf 8523620447) (lf 8523620447)) (node (lf 136905775325369) (lf 108864000393286) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 11342749833) (lf 1116998271643877440) (lf 11342749833) (lf 11342749833)) (node (lf 114912455598217) (lf 918839882200645676) (lf 114912455598217) (lf 114912455598217)) (node (lf 7047274535) (lf 1130517865075179532) (lf 7047274535) (lf 7047274535)) (node (lf 3211535) (lf 130852890460196) (lf 3211535) (lf 3211535)))) (node (node (node (lf 2617319431) (lf 3391829) (lf 8707908152260916215888) (lf 2617319431)) (node (lf 134702322458773) (lf 1144006672784883728) (lf 134702322458773) (lf 134702322458773)) (node (lf 53331750395921) (lf 9298167915131978907694) (lf 53331750395921) (lf 53331750395921)) (node (lf 69826572574767) (lf 107761266884616) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 9961448974183116652550) (lf 107213658325008) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 1548349) (lf 1008918473160097808) (lf 1548349) (lf 1548349)) (node (lf 5973401673) (lf 9150548930943806783542) (lf 5973401673) (lf 5973401673)) (node (lf 1117027414004498612) (lf 107761535320076) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 1368227) (lf 139651063988268) (lf 1368227) (lf 1368227)) (node (lf 47834057990151) (lf 9371864816135868874792) (lf 47834057990151) (lf 47834057990151)) (node (lf 193520556769360) (lf 8855446073854818779212) (lf 193520556769360) (lf 193520556769360)) (node (lf 2072827) (lf 972891878654148688) (lf 2072827) (lf 2072827))) (node (node (lf 15771984011) (lf 1080973874818842696) (lf 15771984011) (lf 15771984011)) (node (lf 7181295691) (lf 1117004865827602476) (lf 7181295691) (lf 7181295691)) (node (lf 15503777959) (lf 13154345028) (lf 15503777959) (lf 15503777959)) (node (lf 3473693) (lf 135251071254566) (lf 3473693) (lf 3473693)))) (node (node (node (lf 13355901063) (lf 3408225) (lf 129757942218856) (lf 13355901063)) (node (lf 135802505339063) (lf 864786790262095888) (lf 135802505339063) (lf 135802505339063)) (node (lf 131955422757064) (lf 9298023803242437673012) (lf 131955422757064) (lf 131955422757064)) (node (lf 1080995317913796782) (lf 9003074032256896827400) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 1234031381231878163) (lf 112155286855696) (lf 1234031381231878163) (lf 1234031381231878163)) (node (lf 4362592311) (lf 1080987063388209168) (lf 4362592311) (lf 4362592311)) (node (lf 123709622509769) (lf 7896125303430559924288) (lf 123709622509769) (lf 123709622509769)) (node (lf 140204444672231) (lf 134149814779916) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 1368103) (lf 1080962877555081268) (lf 1368103) (lf 1368103)) (node (lf 48933166964805) (lf 810743593928343596) (lf 48933166964805) (lf 48933166964805)) (node (lf 1892547) (lf 1144046255204073550) (lf 1892547) (lf 1892547)) (node (lf 2089087) (lf 12349259798) (lf 2089087) (lf 2089087))) (node (node (lf 11745452199) (lf 1144026463994478659) (lf 11745452199) (lf 11745452199)) (node (lf 12249124497688531337228) (lf 1135030259721961516) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 136905372803301) (lf 5534653800828964536328) (lf 136905372803301) (lf 136905372803301)) (node (lf 3391789) (lf 1062963873617641552) (lf 3391789) (lf 3391789))))) (node (node (node (node (lf 1335431) (lf 3473729) (lf 8707800059272789360708) (lf 1335431)) (node (lf 1466419) (lf 1135024762163740739) (lf 1466419) (lf 1466419)) (node (lf 44535523139655) (lf 8264961095818015064110) (lf 44535523139655) (lf 44535523139655)) (node (lf 16040943787) (lf 1062930885047582728) (lf 16040943787) (lf 16040943787))) (node (node (lf 5033287691) (lf 3457393) (lf 5033287691) (lf 5033287691)) (node (lf 106115288703145) (lf 1144013269854748688) (lf 106115288703145) (lf 106115288703145)) (node (lf 65426781003847) (lf 9371909858729212428340) (lf 65426781003847) (lf 65426781003847)) (node (lf 1085498367919587536) (lf 1062930885316018188) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 12282159239) (lf 107213658357800) (lf 12282159239) (lf 12282159239)) (node (lf 175926223028284) (lf 7895990182247599030312) (lf 175926223028284) (lf 175926223028284)) (node (lf 1827019) (lf 9372062987713613070400) (lf 1827019) (lf 1827019)) (node (lf 66528440393833) (lf 8707836058382994440206) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 57727112241189) (lf 918839882200670272) (lf 57727112241189) (lf 57727112241189)) (node (lf 114912455614661) (lf 1116991671687872556) (lf 114912455614661) (lf 114912455614661)) (node (lf 15638241445) (lf 9298276037806919712880) (lf 15638241445) (lf 15638241445)) (node (lf 3449251) (lf 91270471270436) (lf 3449251) (lf 3449251)))) (node (node (node (lf 10000343173) (lf 3391821) (lf 114362497499206) (lf 10000343173)) (node (lf 101716973740181) (lf 1144052852273938499) (lf 101716973740181) (lf 101716973740181)) (node (lf 53331750412365) (lf 1008901980485697582) (lf 53331750412365) (lf 53331750412365)) (node (lf 132507057823949) (lf 936849886690279432) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 5167751181) (lf 3441021) (lf 5167751181) (lf 5167751181)) (node (lf 11585104751533025017898) (lf 1116998268757737488) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 118211661586583) (lf 9371846809433940754486) (lf 118211661586583) (lf 118211661586583)) (node (lf 8389566517) (lf 91268860657676) (lf 8389566517) (lf 8389566517))) (node (node (lf 1564823) (lf 109964249595948) (lf 1564823) (lf 1564823)) (node (lf 6778626117) (lf 9150449844055423057960) (lf 6778626117) (lf 6778626117)) (node (lf 15101321431) (lf 9372062992111659581512) (lf 15101321431) (lf 15101321431)) (node (lf 136904835801273) (lf 129754721321068) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 128104447385737) (lf 1135014321366990912) (lf 128104447385737) (lf 128104447385737)) (node (lf 128107668971721) (lf 1080969471201902636) (lf 128107668971721) (lf 128107668971721)) (node (lf 7986798663) (lf 16845488142) (lf 7986798663) (lf 7986798663)) (node (lf 3457297) (lf 1071957877524906022) (lf 3457297) (lf 3457297)))) (node (node (node (lf 4764852231) (lf 3359063) (lf 130855843250256) (lf 4764852231)) (node (lf 9002839869819446395028) (lf 105557411594256) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 62127843385361) (lf 9298276001523035996206) (lf 62127843385361) (lf 62127843385361)) (node (lf 61030076637231) (lf 8707754990291166740488) (lf 61030076637231) (lf 61030076637231))) (node (node (lf 11745222795) (lf 98966985670672) (lf 11745222795) (lf 11745222795)) (node (lf 8389140541) (lf 1144026463994478608) (lf 8389140541) (lf 8389140541)) (node (lf 66526426882121) (lf 9371954895824997842998) (lf 66526426882121) (lf 66526426882121)) (node (lf 66528440377431) (lf 7969930265536739541004) (lf 66528440377431) (lf 66528440377431))) (node (node (lf 29140078370853) (lf 1008901980485607470) (lf 29140078370853) (lf 29140078370853)) (node (lf 98531217821735768159698950) (lf 1116985074618318888) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15101305041) (lf 9372062994310682837068) (lf 15101305041) (lf 15101305041)) (node (lf 2072701) (lf 1044953870738718808) (lf 2072701) (lf 2072701))) (node (node (lf 11068316684945203691532) (lf 1135017070347386952) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 1053954476615417994) (lf 123151745400876) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 66528037642281) (lf 13959651408) (lf 66528037642281) (lf 66528037642281)) (node (lf 3195173) (lf 1044942878038360132) (lf 3195173) (lf 3195173)))) (node (node (node (lf 4899020807) (lf 3514795) (lf 130857722298476) (lf 4899020807)) (node (lf 135801968418983) (lf 963865983540641808) (lf 135801968418983) (lf 135801968418983)) (node (lf 712787) (lf 7896107282434980642868) (lf 712787) (lf 712787)) (node (lf 1974385) (lf 135249057988616) (lf 1974385) (lf 1974385))) (node (node (lf 12013723795) (lf 13086867472) (lf 12013723795) (lf 12013723795)) (node (lf 8523341879) (lf 1117024657037197328) (lf 8523341879) (lf 8523341879)) (node (lf 123159866687688) (lf 9371864829330008408128) (lf 123159866687688) (lf 123159866687688)) (node (lf 136905775440055) (lf 7305649321597894688782) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 88858040197222780681601030) (lf 864791188510081078) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 57729796874311) (lf 918829986595848236) (lf 57729796874311) (lf 57729796874311)) (node (lf 1925283) (lf 8855446079352376918102) (lf 1925283) (lf 1925283)) (node (lf 14093884496544902398014) (lf 8560181045397803286550) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 11745419407) (lf 123151745400899) (lf 11745419407) (lf 11745419407)) (node (lf 130305886871749) (lf 1144046255204073516) (lf 130305886871749) (lf 130305886871749)) (node (lf 128108474212521) (lf 8707493781512778776584) (lf 128108474212521) (lf 128108474212521)) (node (lf 3408175) (lf 1044953873154637912) (lf 3408175) (lf 3408175))))) (node (node (node (node (lf 1597579) (lf 3178821) (lf 8707836088069808390212) (lf 1597579)) (node (lf 12282405043) (lf 1117015860944044099) (lf 12282405043) (lf 12282405043)) (node (lf 52232238784527) (lf 7527136368864564609070) (lf 52232238784527) (lf 52232238784527)) (node (lf 68726792478765) (lf 82472499068936) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 13624254603) (lf 3277175) (lf 13624254603) (lf 13624254603)) (node (lf 864792845495992488) (lf 100060793061392) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 103366625961301253300994070) (lf 9371954894725486215220) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 16443662547) (lf 9933258764) (lf 16443662547) (lf 16443662547))) (node (node (lf 5972877321) (lf 900827139132686376) (lf 5972877321) (lf 5972877321)) (node (lf 1581245) (lf 8264952085320225423400) (lf 1581245) (lf 1581245)) (node (lf 2056395) (lf 963880277192065096) (lf 2056395) (lf 2056395)) (node (lf 1693419988264583256) (lf 1044917586855002134) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 1333122667058085896) (lf 107215269249088) (lf 1333122667058085896) (lf 1333122667058085896)) (node (lf 119311039013063) (lf 900819985864507436) (lf 119311039013063) (lf 119311039013063)) (node (lf 16443547845) (lf 1130494775062216712) (lf 16443547845) (lf 16443547845)) (node (lf 3383707) (lf 12349374500) (lf 3383707) (lf 3383707)))) (node (node (node (lf 11074117765) (lf 3359055) (lf 9076843028238220197958) (lf 11074117765)) (node (lf 103916265447589) (lf 819747494782369808) (lf 103916265447589) (lf 103916265447589)) (node (lf 62127843434569) (lf 1144009971320078382) (lf 62127843434569) (lf 62127843434569)) (node (lf 1135039063399416036) (lf 1098979473275912200) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 112159649513604) (lf 3359103) (lf 112159649513604) (lf 112159649513604)) (node (lf 2056381) (lf 109956397858832) (lf 2056381) (lf 2056381)) (node (lf 9076798002144061571270) (lf 8855355989767643299894) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 139104664576181) (lf 972878683977744396) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 122058542596238) (lf 13086867500) (lf 122058542596238) (lf 122058542596238)) (node (lf 1026932878649893058) (lf 900812289685913640) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 1827031) (lf 1080976068271784012) (lf 1827031) (lf 1827031)) (node (lf 9187586568371679461560) (lf 936856484565352516) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 128105521160329) (lf 109956397858883) (lf 128105521160329) (lf 128105521160329)) (node (lf 8560262142083443769540) (lf 918844280247222316) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16577798375) (lf 16845553686) (lf 16577798375) (lf 16577798375)) (node (lf 3293463) (lf 8781587019075087368230) (lf 3293463) (lf 3293463)))) (node (node (node (lf 9597689991) (lf 3359067) (lf 127557845188696) (lf 9597689991)) (node (lf 65424633159703) (lf 117653515894800) (lf 65424633159703) (lf 65424633159703)) (node (lf 101553901350691461298487312) (lf 8264961099116549947444) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 140203907735787) (lf 8707800026287440527368) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 44531361898509) (lf 107214597963792) (lf 44531361898509) (lf 44531361898509)) (node (lf 499757) (lf 136347495546896) (lf 499757) (lf 499757)) (node (lf 8120967257) (lf 900825483825446976) (lf 8120967257) (lf 8120967257)) (node (lf 66528440148023) (lf 114358605185036) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 88255274414891845003001860) (lf 900818892459933748) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 127008023044231) (lf 9298122875837170237480) (lf 127008023044231) (lf 127008023044231)) (node (lf 106994141370981130044981282) (lf 1117010363385823310) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 14020088513050675347516) (lf 15570468968) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 11068532865973856010252) (lf 112163272900684) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 59928820162629) (lf 139646433083436) (lf 59928820162629) (lf 59928820162629)) (node (lf 108807456308923179341512744) (lf 16846094424) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3211559) (lf 936857586492899398) (lf 3211559) (lf 3211559)))) (node (node (node (lf 4899086345) (lf 3228003) (lf 4899086345) (lf 4899086345)) (node (lf 7010591510958326464662) (lf 1135002771930857488) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1089988771729391762) (lf 918833285265195060) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 62129722695761) (lf 828740406157099020) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 10000416900) (lf 123151745310736) (lf 10000416900) (lf 10000416900)) (node (lf 1581247) (lf 1144050653250650128) (lf 1581247) (lf 1581247)) (node (lf 136354476007624) (lf 1135012667535769664) (lf 136354476007624) (lf 136354476007624)) (node (lf 135805995245751) (lf 8560036925811680657422) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 100617059377319) (lf 900827140072210486) (lf 100617059377319) (lf 100617059377319)) (node (lf 57729259986953) (lf 1080959575597105196) (lf 57729259986953) (lf 57729259986953)) (node (lf 1876069) (lf 9150666042126304673878) (lf 1876069) (lf 1876069)) (node (lf 1148555360443678942) (lf 114359276273686) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 131403384971407) (lf 136352529055822) (lf 131403384971407) (lf 131403384971407)) (node (lf 114912724033677) (lf 7379508373079091216430) (lf 114912724033677) (lf 114912724033677)) (node (lf 136904835670185) (lf 828740405888663560) (lf 136904835670185) (lf 136904835670185)) (node (lf 3522869) (lf 15839199340) (lf 3522869) (lf 3522869)))))) (node (node (node (node (node (lf 1106053) (lf 3359035) (lf 7674737355146901635140) (lf 1106053)) (node (lf 16174817455) (lf 139651063988302) (lf 16174817455) (lf 16174817455)) (node (lf 130306960629901) (lf 8855247898978539700270) (lf 130306960629901) (lf 130306960629901)) (node (lf 9150666052579047833768) (lf 747678911131074568) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 92368171745412) (lf 3228009) (lf 92368171745412) (lf 92368171745412)) (node (lf 9076653868811560468630) (lf 918833285130780688) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 186924762071122) (lf 1008905279020580916) (lf 186924762071122) (lf 186924762071122)) (node (lf 132507192107217) (lf 747678911399510028) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 1237015) (lf 136352529055760) (lf 1237015) (lf 1237015)) (node (lf 1564847) (lf 918826688060948520) (lf 1564847) (lf 1564847)) (node (lf 1007699) (lf 9371909865326282195008) (lf 1007699) (lf 1007699)) (node (lf 9372063017957968363734) (lf 12349194254) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 6715398561535624495238) (lf 1080971125167358006) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 48933166948361) (lf 864790088797028396) (lf 48933166948361) (lf 48933166948361)) (node (lf 7852630117) (lf 9372081014206750490710) (lf 7852630117) (lf 7852630117)) (node (lf 3162371) (lf 129752439291926) (lf 3162371) (lf 3162371)))) (node (node (node (lf 872488965) (lf 3211591) (lf 129755526299716) (lf 872488965)) (node (lf 8929043885775664726162) (lf 1144037459110920259) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 100948774286038799349235726) (lf 9371810776238875213870) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 68726792429613) (lf 828753600028393480) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 1155085) (lf 3449251) (lf 1155085) (lf 1155085)) (node (lf 516157) (lf 1144014369366392848) (lf 516157) (lf 516157)) (node (lf 119311441748119) (lf 7896071254737473241142) (lf 119311441748119) (lf 119311441748119)) (node (lf 2007157) (lf 7305649320498383061004) (lf 2007157) (lf 2007157))) (node (node (lf 18791202824) (lf 1134999476013858856) (lf 18791202824) (lf 18791202824)) (node (lf 680003) (lf 819747496393097256) (lf 680003) (lf 680003)) (node (lf 1826911) (lf 9298122893429356281928) (lf 1826911) (lf 1826911)) (node (lf 136905775554745) (lf 972868788909965350) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 101716168335497) (lf 1008913531800387648) (lf 101716168335497) (lf 101716168335497)) (node (lf 128106595147913) (lf 1116992771199516716) (lf 128106595147913) (lf 128106595147913)) (node (lf 7449944167) (lf 675616918174089228) (lf 7449944167) (lf 7449944167)) (node (lf 3358987) (lf 118758262374436) (lf 3358987) (lf 3358987)))) (node (node (node (lf 7231862348606289805445) (lf 3244369) (lf 8707836094666878156880) (lf 7231862348606289805445)) (node (lf 134702591025301) (lf 1080956277062172688) (lf 134702591025301) (lf 134702591025301)) (node (lf 53331750395977) (lf 9371909855430677545006) (lf 53331750395977) (lf 53331750395977)) (node (lf 1957999) (lf 7969876220142187741192) (lf 1957999) (lf 1957999))) (node (node (lf 25839664226315) (lf 3506559) (lf 25839664226315) (lf 25839664226315)) (node (lf 2056371) (lf 1144024264971190288) (lf 2056371) (lf 2056371)) (node (lf 9076798001593970114710) (lf 1116992771199713334) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1135043461982863588) (lf 7305793435686459179020) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 352291) (lf 131954482479148) (lf 352291) (lf 352291)) (node (lf 1630279) (lf 9298059825442386935848) (lf 1630279) (lf 1630279)) (node (lf 1585320401457315920) (lf 8855401037858544992332) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 1040507) (lf 972886381096009798) (lf 1040507) (lf 1040507))) (node (node (lf 7181033515) (lf 1008916280780783688) (lf 7181033515) (lf 7181033515)) (node (lf 8560262142083443753096) (lf 963882476215304236) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16040911015) (lf 1507451) (lf 16040911015) (lf 16040911015)) (node (lf 3375389) (lf 8707908129171172032550) (lf 3375389) (lf 3375389)))) (node (node (node (lf 11208351879) (lf 3539291) (lf 134154915053656) (lf 11208351879)) (node (lf 101717107957927) (lf 139646432804880) (lf 101717107957927) (lf 101717107957927)) (node (lf 132506252353741) (lf 8265006135112823734324) (lf 132506252353741) (lf 132506252353741)) (node (lf 140203773485231) (lf 118756383326216) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 1225023080250851340) (lf 109955995164688) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 16980091061) (lf 1117010363385823248) (lf 16980091061) (lf 16980091061)) (node (lf 6510288969) (lf 9298059838636526469184) (lf 6510288969) (lf 6510288969)) (node (lf 140204444672243) (lf 127552744914956) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 1026913085091496068) (lf 1008905279020367907) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 1035945575395639430) (lf 9371954888128416448552) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1876131) (lf 1135030259721961550) (lf 1876131) (lf 1876131)) (node (lf 1139548161054572732) (lf 91269531746326) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 11142328842320922066958) (lf 1080976073842098252) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 12248998395249496195084) (lf 1144031961552699436) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 132506789404873) (lf 16846323828) (lf 132506789404873) (lf 132506789404873)) (node (lf 3457321) (lf 13289062470) (lf 3457321) (lf 3457321))))) (node (node (node (node (lf 1597573) (lf 3375425) (lf 108864805060676) (lf 1597573)) (node (lf 16107700398) (lf 1117010363385823299) (lf 16107700398) (lf 16107700398)) (node (lf 8707854109071898132620) (lf 7379517380278345973806) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 15906726091) (lf 936830095480979464) (lf 15906726091) (lf 15906726091))) (node (node (lf 109962438189190) (lf 3285391) (lf 109962438189190) (lf 109962438189190)) (node (lf 106115288719529) (lf 1080962874132037648) (lf 106115288719529) (lf 106115288719529)) (node (lf 65426915254343) (lf 1144013269854961716) (lf 65426915254343) (lf 65426915254343)) (node (lf 16175177961) (lf 936830095749414924) (lf 16175177961) (lf 16175177961))) (node (node (lf 10256777044238822162438) (lf 139646432993296) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 175926223028284) (lf 1116985074618040360) (lf 175926223028284) (lf 175926223028284)) (node (lf 1810635) (lf 9298239982621621616704) (lf 1810635) (lf 1810635)) (node (lf 9372063017957162926262) (lf 8781587005880947834894) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 8486322024707295297670) (lf 900825489529700416) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 57729796874249) (lf 963869282075574316) (lf 57729796874249) (lf 57729796874249)) (node (lf 15906709733) (lf 9298276029010826690656) (lf 15906709733) (lf 15906709733)) (node (lf 3293443) (lf 828753601907441700) (lf 3293443) (lf 3293443)))) (node (node (node (lf 4630618117) (lf 3342663) (lf 8560226107782356140102) (lf 4630618117)) (node (lf 1387172460931489842) (lf 1135043453861691459) (lf 1387172460931489842) (lf 1387172460931489842)) (node (lf 100949364644899552838074382) (lf 8265060175009817395246) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 132507057873101) (lf 91268592222216) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 5167521805) (lf 3375485) (lf 5167521805) (lf 5167521805)) (node (lf 516147) (lf 963875879145439248) (lf 516147) (lf 516147)) (node (lf 119311441649815) (lf 7896107283534492270646) (lf 119311441649815) (lf 119311441649815)) (node (lf 68727597867061) (lf 7305658327697637818380) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 19059408908) (lf 105557613084716) (lf 19059408908) (lf 19059408908)) (node (lf 1728707) (lf 7527136365566029725736) (lf 1728707) (lf 1728707)) (node (lf 6376054863) (lf 9371954905720602493000) (lf 6376054863) (lf 6376054863)) (node (lf 136905641238745) (lf 114361558532176) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 15637749925) (lf 1116998268757762112) (lf 15637749925) (lf 15637749925)) (node (lf 128107668906181) (lf 105558351282220) (lf 128107668906181) (lf 128107668906181)) (node (lf 7986864231) (lf 972854493581082636) (lf 7986864231) (lf 7986864231)) (node (lf 3244303) (lf 135250937036836) (lf 3244303) (lf 3244303)))) (node (node (node (lf 4764803079) (lf 3424597) (lf 9076843033735778336848) (lf 4764803079)) (node (lf 6936804533563976614036) (lf 95660598984720) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 62127843418129) (lf 9371954891426951331886) (lf 62127843418129) (lf 62127843418129)) (node (lf 62129856700463) (lf 7674737322161552801800) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 9961593089371192508422) (lf 13086588944) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 4362575925) (lf 1080976068271767568) (lf 4362575925) (lf 4362575925)) (node (lf 8120901719) (lf 8855446061760190873654) (lf 8120901719) (lf 8120901719)) (node (lf 1135041812513980596) (lf 7969885229540465754124) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 1400995) (lf 864786796906020910) (lf 1400995) (lf 1400995)) (node (lf 98531217821735768226848834) (lf 963862685006020648) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 15101321433) (lf 9150666036628746534988) (lf 15101321433) (lf 15101321433)) (node (lf 2089211) (lf 1044949472692207696) (lf 2089211) (lf 2089211))) (node (node (lf 1053937981793255562) (lf 1117002666804314179) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 15772262603) (lf 1135019264605519916) (lf 15772262603) (lf 15772262603)) (node (lf 9076870068535266164902) (lf 16845930564) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3490077) (lf 891820490707484740) (lf 3490077) (lf 3490077)))) (node (node (node (lf 13356032135) (lf 3440993) (lf 130857453863016) (lf 13356032135)) (node (lf 101717107859607) (lf 900815587817930768) (lf 101717107859607) (lf 101717107859607)) (node (lf 131956429430988) (lf 9371810779537410097204) (lf 131956429430988) (lf 131956429430988)) (node (lf 1144046262788374702) (lf 129751499767816) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 10134659219) (lf 112163272884240) (lf 10134659219) (lf 10134659219)) (node (lf 4362592303) (lf 1117015860944044048) (lf 4362592303) (lf 4362592303)) (node (lf 136904298930391) (lf 8855355995265201438784) (lf 136904298930391) (lf 136904298930391)) (node (lf 140204444672215) (lf 135249326424076) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 30239724216359) (lf 1135006073083625524) (lf 30239724216359) (lf 30239724216359)) (node (lf 57729259987013) (lf 819750793317302316) (lf 57729259987013) (lf 57729259987013)) (node (lf 1892515) (lf 1135043453861691470) (lf 1892515) (lf 1892515)) (node (lf 69826975227999) (lf 7305793441184017317910) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 11745452175) (lf 1144026468625399884) (lf 11745452175) (lf 11745452175)) (node (lf 114912724082885) (lf 1144037459110920236) (lf 114912724082885) (lf 114912724082885)) (node (lf 132506789388489) (lf 6124949611188743929864) (lf 132506789388489) (lf 132506789388489)) (node (lf 3457325) (lf 1071971072872398928) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 1597575) (lf 3506497) (lf 9076734940747651481668) (lf 1597575)) (node (lf 3691421747) (lf 1135024766928781398) (lf 3691421747) (lf 3691421747)) (node (lf 61028331806795) (lf 9297978763947629002798) (lf 61028331806795) (lf 61028331806795)) (node (lf 15772246187) (lf 9933225992) (lf 15772246187) (lf 15772246187))) (node (node (lf 9814001136676590682123) (lf 3482023) (lf 9814001136676590682123) (lf 9814001136676590682123)) (node (lf 136902151184565) (lf 864791188308672528) (lf 136902151184565) (lf 136902151184565)) (node (lf 47834326425623) (lf 8855446060660679245876) (lf 47834326425623) (lf 47834326425623)) (node (lf 7986913395) (lf 1071938084570775564) (lf 7986913395) (lf 7986913395))) (node (node (lf 14429642887) (lf 878297596123529256) (lf 14429642887) (lf 14429642887)) (node (lf 21475369022) (lf 8264925063722461151272) (lf 21475369022) (lf 21475369022)) (node (lf 2056415) (lf 9372081002112122585152) (lf 2056415) (lf 2056415)) (node (lf 66528440393817) (lf 118756785979406) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 57727112241161) (lf 918841539252813888) (lf 57727112241161) (lf 57727112241161)) (node (lf 119310502125765) (lf 1135006070465789996) (lf 119310502125765) (lf 119310502125765)) (node (lf 16443613413) (lf 9372081028500401651824) (lf 16443613413) (lf 16443613413)) (node (lf 3482023) (lf 891813892295540772) (lf 3482023) (lf 3482023)))) (node (node (node (lf 11074084997) (lf 3457357) (lf 8560262136579375169606) (lf 11074084997)) (node (lf 134702591025331) (lf 1144052856904466556) (lf 134702591025331) (lf 134702591025331)) (node (lf 62127843434573) (lf 1080959575597367342) (lf 62127843434573) (lf 62127843434573)) (node (lf 139104396091597) (lf 972878683709308936) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 81000834017446539126980612) (lf 3473789) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1564861) (lf 1135012667535654928) (lf 1564861) (lf 1564861)) (node (lf 135804116164759) (lf 918834384776822838) (lf 135804116164759) (lf 135804116164759)) (node (lf 7852564533) (lf 882806691430170636) (lf 7852564533) (lf 7852564533))) (node (node (lf 1826967) (lf 112155286667299) (lf 1826967) (lf 1826967)) (node (lf 97926681079912863791333380) (lf 9298023796645367906344) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 17114603743) (lf 9372081006510169096264) (lf 17114603743) (lf 17114603743)) (node (lf 1121531563521933528) (lf 134152767832180) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 12416524425) (lf 1144019866924638272) (lf 12416524425) (lf 12416524425)) (node (lf 119311039013001) (lf 1116998268757737516) (lf 119311039013001) (lf 119311039013001)) (node (lf 7986798631) (lf 12349243515) (lf 7986798631) (lf 7986798631)) (node (lf 3490065) (lf 12349390886) (lf 3490065) (lf 3490065)))) (node (node (node (lf 2617434119) (lf 3424599) (lf 134154378182736) (lf 2617434119)) (node (lf 9002857884217955877012) (lf 109955994976272) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 62128917192721) (lf 9372062977818008420398) (lf 62128917192721) (lf 62128917192721)) (node (lf 69826438291535) (lf 108860778528776) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 11745222791) (lf 107214463729680) (lf 11745222791) (lf 11745222791)) (node (lf 4094074925) (lf 117653516173328) (lf 4094074925) (lf 4094074925)) (node (lf 5973401673) (lf 9298276005921082507318) (lf 5973401673) (lf 5973401673)) (node (lf 66528440377399) (lf 8560226075896518934540) (lf 66528440377399) (lf 66528440377399))) (node (node (lf 29140078338053) (lf 1008913530592428078) (lf 29140078338053) (lf 29140078338053)) (node (lf 127008023060679) (lf 1144006672785195048) (lf 127008023060679) (lf 127008023060679)) (node (lf 15101272273) (lf 9372081008709192351820) (lf 15101272273) (lf 15101272273)) (node (lf 1711436586065756268) (lf 1062968269248233560) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 11068532865973856059428) (lf 1144024264971190339) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 1679437) (lf 131948912164908) (lf 1679437) (lf 1679437)) (node (lf 66527500509225) (lf 16846028880) (lf 66527500509225) (lf 66527500509225)) (node (lf 3227941) (lf 1062957276547874884) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1140924421) (lf 3539297) (lf 134156257230956) (lf 1140924421)) (node (lf 135801968418967) (lf 1008901980485435408) (lf 135801968418967) (lf 135801968418967)) (node (lf 679955) (lf 8265042163909842763828) (lf 679955) (lf 679955)) (node (lf 62129856946281) (lf 666610819571761164) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 14161207443) (lf 117653516083216) (lf 14161207443) (lf 14161207443)) (node (lf 8523341871) (lf 1135039055815114768) (lf 8523341871) (lf 8523341871)) (node (lf 136354476007638) (lf 963875879145553984) (lf 136354476007638) (lf 136354476007638)) (node (lf 136905775308983) (lf 8560027918612425900046) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 88859811084653856798556166) (lf 878307492667850806) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 44535120453641) (lf 95662746484780) (lf 44535120453641) (lf 44535120453641)) (node (lf 1990851) (lf 9150593984532266614870) (lf 1990851) (lf 1990851)) (node (lf 14093884496544365527102) (lf 108861718052886) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 16040452263) (lf 123158389325902) (lf 16040452263) (lf 16040452263)) (node (lf 112713566560397) (lf 1135043453861691436) (lf 112713566560397) (lf 112713566560397)) (node (lf 136905372803273) (lf 76974940848136) (lf 136905372803273) (lf 136905372803273)) (node (lf 3457327) (lf 14497022040) (lf 3457327) (lf 3457327))))) (node (node (node (node (lf 1335443) (lf 3195205) (lf 118760409858116) (lf 1335443)) (node (lf 12148170899) (lf 1117015865977405536) (lf 12148170899) (lf 12148170899)) (node (lf 61028331806735) (lf 864786791201767470) (lf 61028331806735) (lf 61028331806735)) (node (lf 62129722662957) (lf 828752500516749320) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 11476787339) (lf 3342711) (lf 11476787339) (lf 11476787339)) (node (lf 1116998273120780468) (lf 1008906378532012048) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 103367511432038939215151126) (lf 9372026952319524274228) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16443662515) (lf 828744804203675660) (lf 16443662515) (lf 16443662515))) (node (node (lf 18790662152) (lf 918841537642201128) (lf 18790662152) (lf 18790662152)) (node (lf 1581241) (lf 9150395800859894513704) (lf 1581241) (lf 1581241)) (node (lf 1126021967398977738) (lf 1008916274136858696) (lf 1126021967398977738) (lf 1126021967398977738)) (node (lf 1693419988264484952) (lf 10067542038) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 101716168335525) (lf 963875884313002048) (lf 101716168335525) (lf 101716168335525)) (node (lf 128107132035271) (lf 918834384642424876) (lf 128107132035271) (lf 128107132035271)) (node (lf 16443547813) (lf 138001058430984) (lf 16443547813) (lf 16443547813)) (node (lf 3178761) (lf 8781541981979301953572) (lf 3178761) (lf 3178761)))) (node (node (node (lf 13221601413) (lf 3408207) (lf 127556637229126) (lf 13221601413)) (node (lf 103916265447573) (lf 864783491727163408) (lf 103916265447573) (lf 103916265447573)) (node (lf 44535523123217) (lf 8265105211006091182126) (lf 44535523123217) (lf 44535523123217)) (node (lf 1080994218402152652) (lf 1107986672530669576) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 13691363466) (lf 3383707) (lf 13691363466) (lf 13691363466)) (node (lf 1564851) (lf 963880277192015888) (lf 1564851) (lf 1564851)) (node (lf 8191327264458147414166) (lf 9150503894947532996662) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 139104933028069) (lf 1044936278015803404) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 1843393) (lf 117653515894819) (lf 1843393) (lf 1843393)) (node (lf 918844288368394372) (lf 7896107275837910876200) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 2089183) (lf 1117004865827618892) (lf 2089183) (lf 2089183)) (node (lf 1121531562716496056) (lf 972885281584382020) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 8560118005452542083208) (lf 109964249645128) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 7969930299079227113608) (lf 963880277192015916) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 15638257863) (lf 16845668388) (lf 15638257863) (lf 15638257863)) (node (lf 3408153) (lf 114360350015526) (lf 3408153) (lf 3408153)))) (node (node (node (lf 10134560903) (lf 3391835) (lf 8781713147352444665944) (lf 10134560903)) (node (lf 11437512784544503578662) (lf 123151745122320) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 101553901350691461298454544) (lf 7379562419573154644020) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 132507192090799) (lf 9076734907762302648328) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 44531361898505) (lf 105564055535632) (lf 44531361898505) (lf 44531361898505)) (node (lf 8389107757) (lf 138546787237904) (lf 8389107757) (lf 8389107757)) (node (lf 794713) (lf 7896107289032050409536) (lf 794713) (lf 794713)) (node (lf 69826975260727) (lf 8560262104693537964044) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 99517145063557) (lf 918833290969448500) (lf 99517145063557) (lf 99517145063557)) (node (lf 1035945575462789314) (lf 9371909852132142661672) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 1892581) (lf 1135024762163740750) (lf 1892581) (lf 1892581)) (node (lf 139104664527069) (lf 16375775348) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 1433647) (lf 963882483530252364) (lf 1433647) (lf 1433647)) (node (lf 44535388872717) (lf 1008923970718318636) (lf 44535388872717) (lf 44535388872717)) (node (lf 108807751456828358694338600) (lf 1130533264412213352) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3227943) (lf 972886383511928902) (lf 3227943) (lf 3227943)))) (node (node (node (lf 4899282953) (lf 3309923) (lf 4899282953) (lf 4899282953)) (node (lf 9076653869361651925158) (lf 1144009971319816208) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 5973368901) (lf 7896125296833490157620) (lf 5973368901) (lf 5973368901)) (node (lf 13577312605488510992464) (lf 7969633027961332547596) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 12080816274) (lf 123158389325840) (lf 12080816274) (lf 12080816274)) (node (lf 17114341567) (lf 1144052852273938448) (lf 17114341567) (lf 17114341567)) (node (lf 778323) (lf 1144019866924728384) (lf 778323) (lf 778323)) (node (lf 140204310323415) (lf 8781397854696597929998) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 127005875314855) (lf 918841538581725238) (lf 127005875314855) (lf 127005875314855)) (node (lf 48933703852101) (lf 1116988373152940076) (lf 48933703852101) (lf 48933703852101)) (node (lf 7315726437) (lf 9298239994716249522262) (lf 7315726437) (lf 7315726437)) (node (lf 1148555360443678910) (lf 8707836062781040951318) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 131403384938639) (lf 138549404860494) (lf 131403384938639) (lf 131403384938639)) (node (lf 130306155323533) (lf 7527082325669036064814) (lf 130306155323533) (lf 130306155323533)) (node (lf 9150666052579048063176) (lf 8559928836122088685576) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3359031) (lf 1108016362565845102) (lf 3359031) (lf 3359031)))))) (node (node (node (node (node (lf 1138821) (lf 3391803) (lf 7969885260326791331908) (lf 1138821)) (node (lf 16174817449) (lf 1008923970718318659) (lf 16174817449) (lf 16174817449)) (node (lf 8707854109071898132676) (lf 9297969756748374245422) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 9150666052578913616040) (lf 101165002981384) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 109960357789828) (lf 3309929) (lf 109960357789828) (lf 109960357789828)) (node (lf 106115288719541) (lf 98961281417232) (lf 106115288719541) (lf 106115288719541)) (node (lf 186924762021956) (lf 1080962874132250676) (lf 186924762021956) (lf 186924762021956)) (node (lf 16175194349) (lf 101165003014156) (lf 16175194349) (lf 16175194349))) (node (node (lf 3691175955) (lf 138549404860432) (lf 3691175955) (lf 3691175955)) (node (lf 17114325167) (lf 92364211585064) (lf 17114325167) (lf 17114325167)) (node (lf 1558312547588390986) (lf 8855446067257749012544) (lf 1558312547588390986) (lf 1558312547588390986)) (node (lf 9372063017957968363702) (lf 107761669537806) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 8486322024707362447522) (lf 1116992771199623222) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 57729259970569) (lf 900818886352863276) (lf 57729259970569) (lf 57729259970569)) (node (lf 7315693637) (lf 9150666047623862812768) (lf 7315693637) (lf 7315693637)) (node (lf 3187075) (lf 130851950936086) (lf 3187075) (lf 3187075)))) (node (node (node (lf 2483101701) (lf 3227975) (lf 130855037943876) (lf 2483101701)) (node (lf 1482805) (lf 1144037463741677664) (lf 1482805) (lf 1482805)) (node (lf 100949364581849158054887438) (lf 7896107279136445759534) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 68726792233005) (lf 7674593206973476683784) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 1140957195) (lf 3539321) (lf 1140957195) (lf 1140957195)) (node (lf 499763) (lf 900825483422728208) (lf 499763) (lf 499763)) (node (lf 122610110881991) (lf 9150449851752004452406) (lf 122610110881991) (lf 122610110881991)) (node (lf 68727597867123) (lf 8781388846397831544844) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 19059408908) (lf 1135014319756378152) (lf 19059408908) (lf 19059408908)) (node (lf 1614019) (lf 7896026211044618059816) (lf 1614019) (lf 1614019)) (node (lf 6510338135) (lf 9371909869724328706120) (lf 6510338135) (lf 6510338135)) (node (lf 136905775456473) (lf 11141283878) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 128105521160359) (lf 1080969474624847936) (lf 128105521160359) (lf 128105521160359)) (node (lf 119311039013061) (lf 1135007169977434156) (lf 119311039013061) (lf 119311039013061)) (node (lf 7986815079) (lf 101164466003980) (lf 7986815079) (lf 7986815079)) (node (lf 3244301) (lf 8707908128071660404772) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1006706695) (lf 3293521) (lf 8781623070961850581072) (lf 1006706695)) (node (lf 134702859460773) (lf 1116985074618007568) (lf 134702859460773) (lf 134702859460773)) (node (lf 44535388905489) (lf 8855446057362144362542) (lf 44535388905489) (lf 44535388905489)) (node (lf 62129856929839) (lf 8560172030501967134728) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 25839664226311) (lf 3539327) (lf 25839664226311) (lf 25839664226311)) (node (lf 2056363) (lf 112155421147152) (lf 2056363) (lf 2056363)) (node (lf 1777753) (lf 1135007169977630774) (lf 1777753) (lf 1777753)) (node (lf 9298276040563618513076) (lf 7969876222341210996748) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 417827) (lf 138549404860460) (lf 417827) (lf 417827)) (node (lf 47834058006599) (lf 9371846801737359360040) (lf 47834058006599) (lf 47834058006599)) (node (lf 193520556818520) (lf 9150548943038434689100) (lf 193520556818520) (lf 193520556818520)) (node (lf 1007731) (lf 1044943975134068806) (lf 1007731) (lf 1007731))) (node (node (lf 11745452171) (lf 1080973872671359048) (lf 11745452171) (lf 11745452171)) (node (lf 1663051) (lf 1008918473160097836) (lf 1663051) (lf 1663051)) (node (lf 16577781959) (lf 2056376) (lf 16577781959) (lf 16577781959)) (node (lf 3391773) (lf 127554489745446) (lf 3391773) (lf 3391773)))) (node (node (node (lf 13355835527) (lf 3318163) (lf 135254426697816) (lf 13355835527)) (node (lf 101717107957911) (lf 810743593928343568) (lf 101717107957911) (lf 101717107957911)) (node (lf 132506252353737) (lf 8855301945472603127860) (lf 132506252353737) (lf 132506252353737)) (node (lf 140203773452463) (lf 8707908112678497615880) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1225023080250851336) (lf 109964249595920) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 138551351550132) (lf 1135024762163740688) (lf 138551351550132) (lf 138551351550132)) (node (lf 8120967257) (lf 9371846814931498893376) (lf 8120967257) (lf 8120967257)) (node (lf 136905775538391) (lf 129751768203276) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 8412526037914533249156) (lf 1008905279020490804) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1646665) (lf 9298275998224501112872) (lf 1646665) (lf 1646665)) (node (lf 1925351) (lf 1117024657037197390) (lf 1925351) (lf 1925351)) (node (lf 1139548160517701820) (lf 882806692101259286) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 11142328850567594852366) (lf 1117004870861127756) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 12249124497688531386380) (lf 1080987063388209196) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 132506789404841) (lf 16846340214) (lf 132506789404841) (lf 132506789404841)) (node (lf 3506473) (lf 972891881070067792) (lf 3506473) (lf 3506473))))) (node (node (node (node (lf 1138823) (lf 3408193) (lf 7969930296323065118788) (lf 1138823)) (node (lf 131954281660584) (lf 1117010368419266646) (lf 131954281660584) (lf 131954281660584)) (node (lf 8707854107422429315212) (lf 819750794927980590) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 15906726059) (lf 972858892500008968) (lf 15906726059) (lf 15906726059))) (node (node (lf 109962438189188) (lf 3375473) (lf 109962438189188) (lf 109962438189188)) (node (lf 136902151184567) (lf 1116991671687872528) (lf 136902151184567) (lf 136902151184567)) (node (lf 48934106488855) (lf 8265105214304626065460) (lf 48934106488855) (lf 48934106488855)) (node (lf 16175177937) (lf 972858892768444428) (lf 16175177937) (lf 16175177937))) (node (node (lf 12282159251) (lf 139651063988240) (lf 12282159251) (lf 12282159251)) (node (lf 175926223028284) (lf 1134999473395957800) (lf 175926223028284) (lf 175926223028284)) (node (lf 2056413) (lf 9372026958916594040896) (lf 2056413) (lf 2056413)) (node (lf 9372058511608756486326) (lf 9076734911060837531662) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 1384489) (lf 900825483422752832) (lf 1384489) (lf 1384489)) (node (lf 57730333745161) (lf 1008905279020367916) (lf 57730333745161) (lf 57730333745161)) (node (lf 16443580645) (lf 9372063005305799114848) (lf 16443580645) (lf 16443580645)) (node (lf 3326211) (lf 7969741127546529169444) (lf 3326211) (lf 3326211)))) (node (node (node (lf 4630814725) (lf 3375433) (lf 8707800060372300988486) (lf 4630814725)) (node (lf 1387172460931489828) (lf 1135043458626453624) (lf 1387172460931489828) (lf 1387172460931489828)) (node (lf 1712209) (lf 9150503890549486485550) (lf 1712209) (lf 1712209)) (node (lf 139104127639757) (lf 882806691161735176) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 42334217707533) (lf 3391869) (lf 42334217707533) (lf 42334217707533)) (node (lf 516139) (lf 1008911876090232848) (lf 516139) (lf 516139)) (node (lf 135804250415255) (lf 8265042165009354391606) (lf 135804250415255) (lf 135804250415255)) (node (lf 66528306044981) (lf 7674593209172499939340) (lf 66528306044981) (lf 66528306044981))) (node (node (lf 19059408908) (lf 107215269134380) (lf 19059408908) (lf 19059408908)) (node (lf 1613893) (lf 7896071247040891846696) (lf 1613893) (lf 1613893)) (node (lf 8523604055) (lf 9150666034429723279432) (lf 8523604055) (lf 8523604055)) (node (lf 136905641238713) (lf 118759605043288) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 101716168319113) (lf 1135012670153392192) (lf 101716168319113) (lf 101716168319113)) (node (lf 119310502109321) (lf 963875879145439276) (lf 119310502109321) (lf 119310502109321)) (node (lf 7449927751) (lf 1130533258238197772) (lf 7449927751) (lf 7449927751)) (node (lf 3326223) (lf 891813892429758502) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1543626759) (lf 3473749) (lf 127557308317776) (lf 1543626759)) (node (lf 9002857885867424759972) (lf 98959536521232) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 62128917192777) (lf 9298239972726016966702) (lf 62128917192777) (lf 62128917192777)) (node (lf 69826438324303) (lf 7969885227341442498568) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 81605370723237347941498886) (lf 107214061027344) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 4362575917) (lf 1117004865827602448) (lf 4362575917) (lf 4362575917)) (node (lf 729175) (lf 9150593966940080570422) (lf 729175) (lf 729175)) (node (lf 1135043461982748852) (lf 8560181039900245147660) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 1466531) (lf 1008901980485435427) (lf 1466531) (lf 1466531)) (node (lf 98531217785703672605851654) (lf 1008898681950814248) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15101321425) (lf 9298239989218691383372) (lf 15101321425) (lf 15101321425)) (node (lf 2056435) (lf 1071971070456479824) (lf 2056435) (lf 2056435))) (node (node (lf 59926403964965) (lf 1117002671837872200) (lf 59926403964965) (lf 59926403964965)) (node (lf 13758980235) (lf 1144026463994478636) (lf 13758980235) (lf 13758980235)) (node (lf 1908841) (lf 13288562758) (lf 1908841) (lf 1908841)) (node (lf 3522845) (lf 936856486981271620) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1122313) (lf 3473761) (lf 134155988795496) (lf 1122313)) (node (lf 135802102669479) (lf 918829986595848208) (lf 135802102669479) (lf 135802102669479)) (node (lf 131956429430984) (lf 7527172400960118521908) (lf 131956429430984) (lf 131956429430984)) (node (lf 1144046262788341934) (lf 130851011411976) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 12013707411) (lf 10939383824) (lf 12013707411) (lf 12013707411)) (node (lf 8523358271) (lf 1135030259721961488) (lf 8523358271) (lf 8523358271)) (node (lf 136903762043081) (lf 9150503900445091135552) (lf 136903762043081) (lf 136903762043081)) (node (lf 140204444672183) (lf 82472901722126) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 30239724199943) (lf 1144013272338382900) (lf 30239724199943) (lf 30239724199943)) (node (lf 40136939708425) (lf 864786790262095916) (lf 40136939708425) (lf 40136939708425)) (node (lf 1990891) (lf 1144050653250650190) (lf 1990891) (lf 1990891)) (node (lf 14093884496544902529118) (lf 8560172038198548529174) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 16040452267) (lf 117653516173379) (lf 16040452267) (lf 16040452267)) (node (lf 130306155323595) (lf 1117024657037197356) (lf 130306155323595) (lf 130306155323595)) (node (lf 132506789388457) (lf 828739306377019400) (lf 132506789388457) (lf 132506789388457)) (node (lf 3506477) (lf 1107999869891428432) (lf 3506477) (lf 3506477))))) (node (node (node (node (lf 1204363) (lf 3522881) (lf 114362363281476) (lf 1204363)) (node (lf 3691405331) (lf 1080987066810892384) (lf 3691405331) (lf 3691405331)) (node (lf 61028331806791) (lf 9371765740242601426990) (lf 61028331806791) (lf 61028331806791)) (node (lf 9224444023324234301610) (lf 828744803935240200) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 9597722763) (lf 3506545) (lf 9597722763) (lf 9597722763)) (node (lf 136901614280873) (lf 900819985864507408) (lf 136901614280873) (lf 136901614280873)) (node (lf 65426780905495) (lf 9150593965840568942644) (lf 65426780905495) (lf 65426780905495)) (node (lf 7986896979) (lf 1098959682335047692) (lf 7986896979) (lf 7986896979))) (node (node (lf 14429905047) (lf 864783498371137576) (lf 14429905047) (lf 14429905047)) (node (lf 21475369020) (lf 7379508369780556333096) (lf 21475369020) (lf 21475369020)) (node (lf 1728715) (lf 918844280381472840) (lf 1728715) (lf 1728715)) (node (lf 66528440295513) (lf 127552879132686) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 57727112224777) (lf 105564055650368) (lf 57727112224777) (lf 57727112224777)) (node (lf 128106595147973) (lf 1144013269854748716) (lf 128106595147973) (lf 128106595147973)) (node (lf 15906676933) (lf 9372081032898448162936) (lf 15906676933) (lf 15906676933)) (node (lf 3514795) (lf 1071957877390688292) (lf 3514795) (lf 3514795)))) (node (node (node (lf 13221568645) (lf 3490125) (lf 118760544075846) (lf 13221568645)) (node (lf 134702322573477) (lf 92361929850896) (lf 134702322573477) (lf 134702322573477)) (node (lf 44535523155985) (lf 1116988373153202222) (lf 44535523155985) (lf 44535523155985)) (node (lf 139104127590605) (lf 1044936277747367944) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 9463480452) (lf 3506557) (lf 9463480452) (lf 9463480452)) (node (lf 1548467) (lf 1144019866924613648) (lf 1548467) (lf 1548467)) (node (lf 135804653068487) (lf 7896125297933001785398) (lf 135804653068487) (lf 135804653068487)) (node (lf 139104933028083) (lf 891813890684928012) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 1564815) (lf 112161125400620) (lf 1564815) (lf 1564815)) (node (lf 125907840344261) (lf 9371810772940340330536) (lf 125907840344261) (lf 125907840344261)) (node (lf 1843423) (lf 963882476215320652) (lf 1843423) (lf 1843423)) (node (lf 1121531563521933496) (lf 1507476) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 15637881001) (lf 918844280247222339) (lf 15637881001) (lf 15637881001)) (node (lf 128107132035209) (lf 1135012667535654956) (lf 128107132035209) (lf 128107132035209)) (node (lf 6912794663) (lf 118757188919384) (lf 6912794663) (lf 6912794663)) (node (lf 3522833) (lf 108862791794726) (lf 3522833) (lf 3522833)))) (node (node (node (lf 4764917767) (lf 3473751) (lf 135253889826896) (lf 4764917767)) (node (lf 9002857885867424645268) (lf 112155286667280) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 101553901350691461298487368) (lf 9372080992216517935150) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 69826438291503) (lf 7969930263337716285448) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 95667109314694) (lf 100066497314832) (lf 95667109314694) (lf 95667109314694)) (node (lf 499765) (lf 123151745400848) (lf 499765) (lf 499765)) (node (lf 8120901719) (lf 9372080996614564446262) (lf 8120901719) (lf 8120901719)) (node (lf 69827109511255) (lf 8707800028486463782924) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 55528894341157) (lf 819754099167117364) (lf 55528894341157) (lf 55528894341157)) (node (lf 118210990497927) (lf 8265105207707556298792) (lf 118210990497927) (lf 118210990497927)) (node (lf 1013431976714764496) (lf 1008923970718318670) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 1711436586065756220) (lf 14496727128) (lf 1711436586065756220) (lf 1711436586065756220))) (node (node (lf 11068532857727317475340) (lf 1144024269602144328) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 44535388921925) (lf 136347495546924) (lf 44535388921925) (lf 44535388921925)) (node (lf 108807751488355205487820872) (lf 1130533263338471512) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3309861) (lf 1107993272821661764) (lf 3309861) (lf 3309861)))) (node (node (node (lf 4899020805) (lf 3162467) (lf 135255768875116) (lf 4899020805)) (node (lf 135802505322663) (lf 1080959575597105168) (lf 135802505322663) (lf 135802505322663)) (node (lf 16309215443) (lf 9150485879449511854132) (lf 16309215443) (lf 16309215443)) (node (lf 62129856946257) (lf 6051171644292049518604) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 945853788350218387) (lf 117660831105040) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 12953575607) (lf 1144046255204073488) (lf 12953575607) (lf 12953575607)) (node (lf 136354006221000) (lf 1080969471202017344) (lf 136354006221000) (lf 136354006221000)) (node (lf 140204310421719) (lf 8781388847497343172622) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 88859811120682653817520134) (lf 900819991971561526) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 57730333745223) (lf 963865983540641836) (lf 57730333745223) (lf 57730333745223)) (node (lf 1990819) (lf 9298167937122211463254) (lf 1990819) (lf 1990819)) (node (lf 115457101795695841518534718) (lf 8560226081394077073430) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 16040452239) (lf 131954482479182) (lf 16040452239) (lf 16040452239)) (node (lf 130305886871693) (lf 1144050653250650156) (lf 130305886871693) (lf 130305886871693)) (node (lf 136905372803241) (lf 6051171642093026263048) (lf 136905372803241) (lf 136905372803241)) (node (lf 3391797) (lf 1071984267011932264) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 1597587) (lf 3227973) (lf 8707908145663846449220) (lf 1597587)) (node (lf 16308936883) (lf 1135030259721961507) (lf 16308936883) (lf 16308936883)) (node (lf 43435743043599) (lf 7896071250339426730030) (lf 43435743043599) (lf 43435743043599)) (node (lf 68727060930637) (lf 7969732104954111623176) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 13624270987) (lf 3375481) (lf 13624270987) (lf 13624270987)) (node (lf 1116994424628740264) (lf 1080963973643681808) (lf 1116994424628740264) (lf 1116994424628740264)) (node (lf 103367511432038939215052822) (lf 7379562420672666271798) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16577880275) (lf 82472767504396) (lf 16577880275) (lf 16577880275))) (node (node (lf 153937533648904) (lf 107213658636328) (lf 153937533648904) (lf 153937533648904)) (node (lf 565315) (lf 9297969753449839362088) (lf 565315) (lf 565315)) (node (lf 15101305037) (lf 1080973869248528456) (lf 15101305037) (lf 15101305037)) (node (lf 1693419988130267224) (lf 882795696850763812) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 12416524455) (lf 963875879145463872) (lf 12416524455) (lf 12416524455)) (node (lf 114912455614601) (lf 100060793061420) (lf 114912455614601) (lf 114912455614601)) (node (lf 15369543845) (lf 1130531058946473992) (lf 15369543845) (lf 15369543845)) (node (lf 3211529) (lf 108862657576996) (lf 3211529) (lf 3211529)))) (node (node (node (lf 11074183301) (lf 3457359) (lf 129755660517446) (lf 11074183301)) (node (lf 134702859493557) (lf 918826688060915728) (lf 134702859493557) (lf 134702859493557)) (node (lf 62128917192783) (lf 8855401021365870575662) (lf 62128917192783) (lf 62128917192783)) (node (lf 1135039063399416012) (lf 12349145096) (lf 1135039063399416012) (lf 1135039063399416012))) (node (node (lf 112159649513604) (lf 3408255) (lf 112159649513604) (lf 112159649513604)) (node (lf 1564843) (lf 1008916274136809488) (lf 1564843) (lf 1564843)) (node (lf 9076798002144061571222) (lf 9371864823832450269238) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 139104933028021) (lf 1062950676525318156) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 1835200) (lf 123156241842220) (lf 1835200) (lf 1835200)) (node (lf 8412634141899923931268) (lf 8265042157312772997160) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1843297) (lf 1135019264605536332) (lf 1843297) (lf 1843297)) (node (lf 1121530463204868280) (lf 1044942875622441028) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 1400875) (lf 963880282359513160) (lf 1400875) (lf 1400875)) (node (lf 8560226109437932765320) (lf 1008916274136809516) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 15638257831) (lf 16845684774) (lf 15638257831) (lf 15638257831)) (node (lf 3424537) (lf 8560262118987189125158) (lf 3424537) (lf 3424537)))) (node (node (node (lf 11208302727) (lf 3440987) (lf 9003074076237361938520) (lf 11208302727)) (node (lf 11437512784544503578646) (lf 131948911886352) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 101553901350691461164236816) (lf 7527136372163099492404) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 140203907735783) (lf 114358336749576) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 44531361882121) (lf 105557613084688) (lf 44531361882121) (lf 44531361882121)) (node (lf 1024061) (lf 139646433083408) (lf 1024061) (lf 1024061)) (node (lf 729161) (lf 8265042170506912530496) (lf 729161) (lf 729161)) (node (lf 69826975162423) (lf 8707836057283482812428) (lf 69826975162423) (lf 69826975162423))) (node (node (lf 125906229469349) (lf 918841538447507508) (lf 125906229469349) (lf 125906229469349)) (node (lf 963880284776317062) (lf 8855446054063609479208) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 1925349) (lf 1144031961552699470) (lf 1925349) (lf 1925349)) (node (lf 139104664527037) (lf 16509993078) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 61026049777679) (lf 1008918477656555596) (lf 61026049777679) (lf 61026049777679)) (node (lf 59928820162573) (lf 1080981565829988396) (lf 59928820162573) (lf 59928820162573)) (node (lf 108807751488355205487591464) (lf 16846225512) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3260711) (lf 1044943977549987910) (lf 3260711) (lf 3260711)))) (node (node (node (lf 79791760605864921497911300) (lf 3342691) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 9076653869361651925142) (lf 819754091852234768) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 7852417093) (lf 8265060178308352278580) (lf 7852417093) (lf 7852417093)) (node (lf 1657386792662171728) (lf 78074720927756) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 98966046916740) (lf 131952334995472) (lf 98966046916740) (lf 98966046916740)) (node (lf 12819292335) (lf 819747494782402600) (lf 12819292335) (lf 12819292335)) (node (lf 778315) (lf 8855401031261475225664) (lf 778315) (lf 778315)) (node (lf 140204310323383) (lf 891813890819145742) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 127004935774343) (lf 100060793167926) (lf 127004935774343) (lf 127004935774343)) (node (lf 57729796874309) (lf 1135002771930857516) (lf 57729796874309) (lf 57729796874309)) (node (lf 7852597349) (lf 9372026971011221946454) (lf 7852597349) (lf 7852597349)) (node (lf 1148555360443547838) (lf 118757322850326) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 8781505959233624260750) (lf 138546787237955) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 130306960629957) (lf 810743595673223214) (lf 130306960629957) (lf 130306960629957)) (node (lf 9150666052579048063144) (lf 9076437670186895654920) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3424567) (lf 15973417070) (lf 3424567) (lf 3424567)))))))
set_option maxRecDepth 524288 in
private def p30906 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xc404351e7876247428f2c271054108ce11e82330591478e3048628a3c3091404751df83e644828cbc32104b6465c8df87e18fc220aa8eec40107ea1472258c4b10a39476e0ee80d6a3b307b404e81cca3af1b942bc427783461a342ff427384e609dc16448ab872e180244ec80b113921e645588790ab547560a5818aa3a716f41cb91d18b22180a04bc09701ad473e01c8099016d4736137818aa397182c33551c98d0616e433551c78916471612c8118a3871a0c88251bb864e46ea8adc1c9059120768ad881ca383050c2da825b02ed46ee02091baa37f050c2db8176a24b16fc89251bd916221ac2a251bb875a0d028dcc82b0fc205d28dbc3210b6612341a851b5836a0232853c005002a429a8d9c143019205d28d8c005235f004407d51ada1ce20923f0c8670fc146ae2898406a35307bc34951a78ade19c2254c4a9094a14728d2c5dd2347452c44044c38ade1b12260c4c10a22130a880c06d2201468634c859b0af1467e2cd9152a33b0c9c853519b807245b28ccc25b2321465e2d9849706a11e8643387a085070174045428185020af414151958b1e1cbc3015191828646428c9c77f0ce11f7606587dd0f5b22643d651918b5601540bb435d86520d728c7c1bb231b0ee4046425780ce0d82129c257056e094a872c06d21c9462e255835c8d9f052401d81608d9303b407c46438d9e1584364463f8c86157c31f518985760ad43c0518788c2147c20851858e8602bc89c862703b2460e45a87ed912a1fb28c0c5a90bb945fe0e081e6a2fb167c0b4517b812e02da8bcc0af1dad45de17f827aa2eb110c22a844d1a71427e0f38745213d222640588888e1b08e407c4159828200ac0e881588e131c242b4870c831b17240c65173864e147c1a151718a7612ea3ffc8a50ffd45be383870504f212f28b6c097017145ae0098578a2d316dc1a7c321069d459e190805906a1459610d82c8a2c7010407d5161829617142bc515f81ea129423d515d8d621aac54847d380fe1f4c8adc8ab0f3d45663378880908f219c4234841a29621028abc43f08aa290268fc4411a3d4556459884d914a213284ec7432139454e19383af006e0d028a8c5b90bfd22be00187d111521e123c8c8af0f2221ac2a348a391661c6c3c9c79311450cd618f8334a29f00ac0178e88a29b1f448a5c8a9104545260a08158a28f017404351438e9e450a8a2c31f0b020dfc19a47a78f4e1f528a1c69b0a3945062c083830bb944fe07680fa818314f41848780817b02f400380c0a27b1d3429c87010efd44ee17e874d0dca1dfa88ec2ed223944e616e86270eb144de438887310291d9e3a682fd0a6a1dfc2e082e30a421d9c30580fca26b14d4898513389b2150a898c74d05fa1e02897c5230ecd040e324905281fb1d2c3b287670d3216542bc408f81fa0024081408d811e0014046478b80820cf23c4c0030f161e221b2c06b06c944b63a686e50efe1444351512b8a921dd4894d09910d11efe45287be86cb0ca425c85c706c9449e2c8833aa24b052c13681a70315448e2c18158a243052c2df81a30311447e10d827ca23b0b4c189511b9152220288cc2cf212d1e0e3a6878286bf0ca41af5117864e05240218020a22b165c1ff8342a227443c44151118b3e010c19f482190ce2082887c8ab0fa50d7e256839b06bd0e761ce910d8b7a441a885c0ef059107c60f881eb05914426194835ea20f0ca41b0510186524402851c5990c791d563a18754907f428c41f51058c1619a2881c74d031a17142e48782a203172c1b050ff8b92062a87ec14b03191b1e2b786c6a1f7171c87cc32906c943de8708548a1eb0ca42e58364a1e7052c2e5818ca1e3147c23084088f4f22643d3483b917a20ea445c899111543be34c86c48ff7147c20447998f321fea876c52121d70b94874c74b0ecd439e455881ca1cb172c0c54853917a214a871c7c710d51e563ca883e8fd722c43f550e1a13621aa42cc87310b1437e3c98854a1bb208443387d6a1b71fe445287c88efb1d343be50d9903a22ac44150d78c1618ea868c6d921a1223e447867ea1ab1fe445288b2a1a716ec2fe46078aba1c1a302c6050aba181a868c5d3218d433e2b4856f0cd143362ae855f0cd1432e84688b6a193170438350c78c92430c45dc681111f22ec45e888ea18b42b431088b50cfe224e3ca8892a15b0b6c85650c38e8a14c4324876ea17b0b5c85e50c1829a053c16450978e8a192484b50bf879e14723abc7430ead1e6e3cd87fd04bd42f63a186ad0ead42a617590a8a177203c3e3c8b10f8d1ed6855830e8f2f1e5c3da50b9901e1fde45887f6a16f0cac196851ca16b13342398484a1670b7484550b188e61272857c62103b142b63108758a157426c4074c0d85da0bac60650a9842a097a853c59b068142963e8866f91521f62336c66d0ace19ba43bc30f102f1e6440b47878f0e21dc2ad509fa13e1dd2851c895118542860f3909f91861fd644a87f48fe322f43f8415d82ba06f284ec67f0eb2224484dc8b1115d426645e88baa12f0bbc2988775212b0c4c849c8bb117a2032848c2d1062602ac40a908f825a42363cb87cca11702ac844c12d210f0394842c7c711621ec2841d083179602b45305083815602cc5675081887e0c5e2948548862b0c5c1528314a0ff0b44095507d879a101a83dc2eb0629) (ReplayFast.packedGroup 6 0x1ccc1d9860483174a3c0c5855d02c94a3e11d8160a43f487c043528d8916155427c5215a42a0d3a945c33521b2176a944c02f06da056c8899180a4ef49dc44152878a1212fa942c55d220d022e01a808aa507164c0b25281876a023293fc6910c0149f62cf816486c301841b0527b806a058293cc061221949de887815aa4eb00d40425273873e021a8edc1f701ad471e0fb8096a38b00bc8e3815a882316ac0ca81748817102c2868410a1fb19bc87e9189002e471287ec5b700b219bc8ed817483fb07f42e290fca2df45bc87f5271860209fa937c5a911062204873914b228a10dc1a7526d844e023a42fc05710bd49ae35b8578a4d31f3c09652678a8e1e944355265877600dc91341c9839215e2931c4910dc549868669150a4bf16e42c686830bfd49762c685fea4b70184042525987b64512923d2471e46495e01991afa35e021292ac58f0b761c842ff52538a6e155a928d0cf0e1d493e2908760a49b170c87c426784ce0462925c033227d492640387c4a45b16049165247836a3e6a8e7d1cf0591491628f8406a1ff00b487f5243827a338a22dc2b50509033e22d80ce909300dc2c8833e8f5f16ec394860288b7116c3d78848a46306e40465211806e018404351fd8b761c848fe5209a35a0d422f0c1a100be43122efc845103d15662f085590bbd175e44085d6a373018488450ad80c242b28d0c70b0e0a0c048cbc53d027546161e780a2a2df436489151398b520d3a89ac847110d448e2c085da88bb210422e51038fc2462287fc3dd22893e7639f86990e793bde87f91689de73bdc779841d1f393bde20c84171ded43fe41687e302e943160fa85c5031142be2e58362a15b16f41b1508ba16e484245ec5c922dd062e0cf818a91631d0c86248a985b6422a452c0392461226e2d791b891330b748c248958296440a446c2dd215d21fe19390fe90fb00c4912487b80b64892439c377241109de2c6827690e30c9c8d0486780b2465a386c0ef0e1921960a0912290c71d0c89c47678ece44d23adc7430eb5056e0a0815a82f3050c0bc4173828605ca1a8c32106a105d60a181748ee31d143b847778e8a1dda3b9c7450ee51dbe3a2876e90331d0c856435386420d4a3acc7430eb11dd63a287748f9f20643e747c390321f0a3dbc8190f6d1ee643987b8906f21cc438480b90e620da3c7c80b0f1d1ebe40587ae8f1b219c3c6482b90ce20aa3ddc8670f7520d644a88349063225441847e5912a1f923d9c8950f651fe645287f88f4b22c43d2478591621e12419c8b11065201e45e880681d722f40754095917a02523fec8bd0ff92186446889a908b226442240039152000a2adc87f0ab5217643e855a90b721ec2ad450790ca141a404c8610a0d201e42d85068f73218c28347a590ba141a159c80905651e1640382b281d71ee407540958f4a0252001c78500051e363c680028f1f1e3c00152418b6e016420c834ea47f170c1ae51f980a647e28dfc05d23d5462602c91be84af0ca412b517d829245f20acc58902b1457e196915ea2d301648b4512f8a6a4622893c74b225d1e2e193878a86bf01ac1af5115864e4452351c327224d07363a786a2829b05340e6477b8e9a1dea3bfc74d0efd1e063a687808313052c0c441878296061a1e9c32b07a505a60a4816882cf05240b341638292058a0b2c14902c906160a58184867b0c9c19e4343864e0d0a30bc7510c2d1d963a587648ec71d2c3b147618e961d821b1c32906c508960a7822488f70cb423d4161829205823b4c74b0ed148f616f8756867f0c9c19f433b864e0cea13cc06904f1481e2e39206a24b01a489251d9829a47628efc06523bd44f6181913c81831d3406050f380da43ca888c327222143fe1fd833ea1cb00842b58188869b16a419091a5069906960d290e482ef16ac0a190ff02ed48ee11c82c8a473017c0a581a103e6062291bc5c7220d48d601b8399011548ce0309106a46303e400b80b6a45f170c883522d8b4e43fc8cc522780be489a88dc085006e0eea3ecc5a90fb2446c8c0522b80ba02123e6c7cd056621cc40451c7844e03fa411c05f034a43d23f1c80b0fc51f660a183210fb2208c0bb91c706a148a61e7840ca44f06840425225836a0212911c05b010d4886042921f800e035a90ed1590bb5486e01b83af0505486608c80090109485e2e0860b0af143fe8ac85dc84f3052c13c90fea42b468c2ed4265813a035a0c5c14b0316062413281f0a1eb052c87a518b8b8e462a425c8b11095484e85d830c90bf0c8442f5211a286147407a847aa41f050c0bb51d98c1e4762906c2e5059146e60a191f903be46e2905c0d900fd0636034814b04f20632904c57f0e324602872c14b21c9217e247835090ab141c42a88a510bd439613690e4a39b019c87c51bda37a212a87ac5c92399222603690f48f471e8c44485da896f22243d144b1896e12c2903c32900d612e41b1512b8a5644aa3d4c8a90f514816019808aa37716448dd5203806e021a402c8bd100a0aca900c31d042147fe0f782c8a3fb1a6438247ad88421eb48fc51fb8b1a182c341863ca3f316bc210834ea3ef00cc0434361865216f41d28360a3eb052c872489d8dc622743f151f38dea13028f8c1bb01190d061938340904f00cc04247ad819e1eb441351ef8abe19aa8f6c5bb0bfd47ae0188084a3d3)) (q (ReplayFast.packedGroup 6 0xc0c3bf543d8a3e11942ab543b859e0c32a1cc52b0a8d50de2938546a86b198c06054338a8e44a43b95431899242c2963c53d258d141e1e48506a85f1afc3b1542d85a64c02a15c0ad0259124e24987a4a3af1bac8eb5429861214f4060877f0cbe475a8cbc309232d509e01a81ab26c105a601d816887ff0fcc1ff851c84c716a42c0826309c24602131c8812296133c9f0426184c60ab4130542581de1a72208c04b0821471688791c4a84701041a15279876249e2a10c4ab0e11507e30585c30cd150762d387130bb9506e277873ca42b016490a5419a1ce5032a0bc005220d50560d493c8a827429c88354118352094290ed21d02e943762c590dc9def016477b50dd805e437244dc0591135503e017858b229145ae00a916aa1bb0cd486e91489def16dc77b540d8b020cd29eec39327b943de87b8758a81700ec9b05409807e4d82a02c6872809501e1fe80bca80b17140fa91caa7cf1a342df93e6a3cf16ec8f351ed8e5247b2a01c68d0b1a18f2a00c68d0b1a4a4a9ffc5c10cd54ff601980faa7f7164c34881ad0c014fe652780b315094fde8529148a7eb0dbc1a7528f8d2206dc94753f3806202e23e9c58b005e1f4c8a453f1832201fa9f7c2df0eb14fb6407830ca7d71f3c45c8758a7d30f6440353e78b1a18029ecc6ed097547262cb803707564f6252ac60b239128fe55c80b314a928de51f80b3146d1e9e35b81cc8d8f1b1c31d40b58f4e02d2125c03f04954f960598a4ca7c715bc32047a3809a1e8a9f0c04d06a14f7e3059160a7bb165c9ec53db8b4e1c5c2ee53d987f20cfa9ebc5670c814f561d687330c054f4e52a80ad17754f4619a881d00fd4f3e2df8188a79b24e49e5c0ad11994f261218162a78f198488353c58c5a18cc2bc53c3865a0ca425e53c18a761bd408b84bea77f0c443ff8810a77b1d44308851ca777044408a8020a77314ac3a287a48497092c9c553b7864e0cac20353b58c6218ac2bc53b38d761b0c2bc53b18a564bcc8948546a75f01e407453a9838203249d453ad8ad2157436553ab878a0ef42de90f890af1e5442b53a985ea196484f53a78c6a103a979c2f325e54e969cd90e30a8d4e8e220852927434e6c9cfd0e30a914e762a580e50f6f1edc43a41db8bca0d541dd41d783b60aa40eb539b85b602ac0965399a02239641b7902ca72f0da41c08e30a72b0e041bf8e68a727405c725838d204545568aa938ea72318341e9538f88e6133c242538d859e4d4a7c8ce211f4e06547c8538b8b3a05a29c4c50307ae120a9c3c307270b1bb49c1c5390efd4c5698a8862a70318d4203537f88e6201a9bec66326f14d1636b9344a6f714d49bcc3070f014dde4608772a6eb19640f3430f861e4dce8498772a6e31484874536f8b92061a9b6c1c111314dae17190e8a6d3142c25f536780ca061299fc0b303b122ce99f88b2a6cb1fe4115536385aa054c11753618b3205929afc0f126bb1a7c23d535b8e364bec3b953598b32058a9abc6ef0efd4d56158822aa69b192c3b8508f8c420b7440c80ab26991fbe84787eea5e714ac9795353838207629a8c6270eb54d3e84c931ea69b460c0ed534b8d6643529a4c2ad04594d1e1e483e6a68b11cc266849ca6871afc3b2488f8a62223a9a0c4fd09094cfe4268484850305ac3688280830306048bb533d8f1a217299dc2ef263b14bc98e533985de1dca98fc531263d4cde45c92fca66b0b643598756a623216424e4891911e19fc27f931111214cce3258774a663144c206532f8f6a1d5a996c22d0f331e6442852e98e364ba43ab532b8c92223a994c51708194c9e2908764a1ab0b6486a8756a64b166c19f5323a1321dd2990c7cf10a1229e40b88a6a63f19243ba531d8dae1dca98dc16d04b94c661e48428a62f192c44748018fea200298ac8b7106e150a989c2450c85223e4478774a62320cc1f352518b824942987c7f503c54c362e08704a617171c1ae5309907e108a982c53107924c12983c6590ee9435686a822ca60b1dd441f8428a60718641f153018d561d5a97fc53125e94bf6355923ca5f71e4c46052f98dc21dca97bc10b04bd4bd617992f38db21dca978c21510094bbe97383e4a5db0b54097c0b3025d4bae86685b90c014ba63c988b2823b4b5c08e52e7906a1f2a42cc85911894b962e39232a5c71b443b9480b901622da970c59d02c54b7e45987930e3d4b761e9851ca5b722d496cc83507cd4b5e3e387bca5ab00fc0b052d38b26058a968c06b22114b3e2c992cd806a0592856c3a5215922ae2c888aaa59716dc0ba520d8d961b1410d920ca5934abc16441fd80ca07f2963c3090efd4af6221844d25794b1629a877ea587221c2ed52c1844e056a95fc03b02c94af619a91ad22d14aa62cf92a8836300fc0d851c58b16471295dc2c90d3b1a7411252b98f42482a95bc03d06794ad61ca8340a567167c02183428f4716a41bd80270b061e8a958c14d05914abe309814ca55b03c423d52ab8ade157c365520b804a011c90552a980860d023d1c7a300fd4a9e00383d2894f129c251851ca54b0fb428e52a3863a04fa90ac5a50cf2105c90a487f8b220ea443f52a18082467243fc03d10fd4a7e41a8808a53b00e405b41b18362164c0b3c24102cd4a6e035910ca533162c19a52978d220ea43005295879a185a949c5bd0c014a4610d827ea51f) (ReplayFast.packedGroup 6 0x196c316558598962de4ac28627185956165bc94f32b0702acac0c7cb0fda075aabfc0df1bf555f63e580ab03821fb40e9557b820a0482abcc53d216d55de27e884b090955d621b80c901c955ce2e487369123113417a864b11214b5e96b8124aae348ac8f5805f050922563a592c7018214f42e08894aadf1b6438d556d9b0e1384ab5c12525ae04a29a6c2f1269955a69c78c3caacf15ac2b88668aacb003400f80faaac716fc2ff5561801e0612aafc0ad0251557616f942aaab711dc37386b929a1556671f8ff11ff20edc0465557999e1b5c664534f85e64d3aaaac36d1c99554e10d827a9c2f38f470b825b1c49525e02e9496a96701e4a599084a9f30b7ca7c475b91721d6a44bd08d112d388e7118e2caaa31ecc3e0554f81f60932aa6d543288d552e2e48065031155262298680a2a317fc8a885bb0ef9551e2dd8706a66f0b7c09587cf266d551623d851ca10b515484280e0aa874c849c7411d85be04740955541aa3e2ca2a9fc45301cd54f60b68fb4a8c30b7ca30953b916e4234a235539a89622fa910c05b244154de02e8118aa6b017402d813aa433017490c549baa0a1e3ea4d8e3e838b0d9c2ee41c3820a041c09d80c3038a079c2ad81c30f1d54ce2708122aa630c2c09f487ba45621ec09d552f80f22d3aa96c52f266542c626790b0aa57041409d55218cb25482a94c0c91ac91e1e37a86df822e09fa36ec3df0eb1175e36e86df0f0e175aa93c005030954960468e3e8e7705b439d5523a60e2d3a711ce23032639a2a90c0c903d1547e03c8e3eaa3b01ec71f41fd8a7a0c240fe5505aa0a3342a8dc2d30ead546636c8c12aa2f484c093534d8db24d32316c62d2529545640295138f8a4e6aa88c5c10e1d543e06c8e3ea937526c7da54758fe203043229474a11335940648443211150a63d887c702594e36060865b28511fae9c682cf0fd64fb2a86c4371ac1350e2268d42aa171f1c9cd4895a16e03f2323d213285507f644a81fd291d07160e2864703cd542631a9126aa0f0b44a15547598962fac6b281c128e954165b1816d18954c1e2989306aa07173c0cd52ffa5fe30caa80d4691b1553fe2fd873ea1672c2c59f90b3169d53f6a1a8b64a9f70f847e754f98eb2432ca2a54f78a124cc2a7ad46916f142ce21e90b2a9e74e6c5bc54f1a7362e8aa69c37b1fd1521e1098804a5d30b7ca77812a8cfb173c33e480b81aa534a329c6ab09c24ba22d8c8631016521a2d0c6330b4110568df813a83c3032417881c105ba1d0c05588a927361f143e587f1100a1ecc3f681e103ce085c10c80e103b2074c2d8816f0ca610543128027012a4cf2a77d0cb247953b63f687caa9d7030c8cb54e980d20622a73c0ad29cb20d4a4254c3866e530aa43c627290d538e30b8578a9c311cc2834895831a22540329196a3df15748f741fd83fa2254034813aa9bf042c09054dd837e0b22a6dc1e70fea204ca1d54d99b0e51a45f454d7866e52720e4c2c305720722a6ac2c30572093aa69c0d30041534610f81cca99f093c12894cd807e0592a65c2eb0625532649f89430af1531ea5f8342a98b087401054c389ea52729f5c2dd27d64e6aa60c7bf0245522e37f948aa97f5274002803721f20f0aa5ec3cd079e0532a5dc4f5078552e601e83c4839343040e482c8a96f00ec9415489978e2f4c5bc8079291152d601d917aa967330c0648c12a9631a1c06054afa2d615e400d80d6a95b0c9c19483baa95715842ae870aa95350ac5a449f593ea03244aa54a780f22d82a52c085077d528e1e183bb006e48aaa50c01702314296852815aa93f1a7c2bc549d878a0eec03090f8a937017c0c25499806248ac042949780b6465aa4ac09d0299524e11882c8a9231914a47c53d0ef552369cd8be68ccf199c2bc548b8df215e2a44c0c9086e039aa43c0af290b10dc9a3545d8c4e5172a41c2d30eb15206221867ea8ff0324642547d8dde4b1aa3dd39b11331f1ca3b487785a6218c44c88b9055e21daa3cc301059151de4078314a8eb03240f35473a8c648f2a38c315101e426c980546f8a2e101aa36c61f0eb151aea3187588e7706640a8824f0426049412e84c70da21cea2d0c3370b4151a640c90cb2735519e2bc945f030609f2a32c6211ff5518e45c8817062951863528756a8bf1ba43798578a8bb02bc0ec5271843649c298bc0af275d197632e86610af14af617a9316a4df114c95e419d86d249ba0c5c19d031544ae3a2912a84c70db4131521586e648523d6c0530f594a262c59288a2df0dfc8b7533385ea4ccaa18c527286150762bf941ca7eb01349fa545b88664d1a9d4c53127514e9e29193a6a7ab16449ea545985ae04aa94bc591252d1e8e0cb87a284cf03cc133545785b604ba97cc2f325f150be172942ea8ab0b7c09654158b3a505294cc02f25314f9e0d193e6a597016496553c98b3a4f22455c5bd11554d4616e9350a56b010495a518b8652462a13bc5bf04ed05a62cc8168a84b08e4a1254238b36508a93ec04324f94dc61719370a59f06cc967484987622122857c06d215d45f6021917ca42f0bf489892170efd514e2248548a6ab4d540e9532b8a5610fc995545185ae139ca27c547289b438c095544b85be51263e3812aa88f0b7c095544582f645da97cc52f25f1510e37486f32789510629782ef0dae4dcc18a543f8a6a))) (q (q (ReplayFast.packedGroup 6 0xb844a8819917d6562416d81c104ba3b5c109821b19a20bc46e288048333254436f819905c2000c90680ab03824bfc10d825ca41b1b7c99b8be882df05c40b7933c83332544170800303322facac482db038209741098ed72a662fac0e082f1100a1d14a3a8d909daf0b6c39dc7c5024d097616d824f02a23b5a0ccc95105c2000c16f8199015607049cd87cb0fda074c0a8824f0436081c12e419985be25445f4819902561f243df873b17da44f410391bf97ba2c2c26b908980f2049239dc2df02561f1484c82f52b3106664a882e10006081c0cc46df92a20b84001873b2112086c12781510dbe2facac482db237d1b7e17b82df02561f143e590990fda51f436f8771815607040e946df97ce2fb417a864b2a5a1dc436f8bdca113254439d82e10006483416d80ab25fe42246c452ff838202ac16d874327361f143e587ed03a622340a88ccd049e0bc4a43520d92a21cec0018beb241a2f9a90bd31f17a5483617d82df17460b840cc920d270a030496381fd17ba1914368810b242e04ac3e487bf25fe047c037807b037a17ec5df52ff898e1354a7f8bbea42f4e145ee81ad0e7e2f4c26380c908861274626520d97460bc416f8bed0c9604ac3e287cb2132224ca96877117ba1b4439c873709de173caa48bbe8fcf512445f473b92a20b8400182070e76086ca3e824f299e05442f587370da21bd43f382db015646fe0e08ed7ab1e049a3f3cbeb17da2f7416f812b05ea14bc3e290990eee19645e9473b85c22544103800304ba2faca828cd116c601e49cd82f10f8a1f2c3e487fd0fca1efca81873a84bb1d0c16f8199015607049cd87c50f961fb40e98151049e084c40282f129662ca20cccb0b174601e4178816d0332084c76b87fd04ba1b4496387e717d93b5e16f8c4d8f8a04aa3f3c2f10fe254845e9419985be093c0a88199025642343f34c4980b602124a8cc4b29e61f143e590990f6625444fa8c4d18911b7e36886de9a7300f48bd4c4d85f62de40558207162a01e49d790851a72313497f8ec31c7e304c01891bf244e554a69cc0c3258e465c619836508323f924a8c9f5189653cc3e487bf16f202ac4aa8951000634e415e82c3043e081c58a8079210a030c092811d098e041439f813b0bd6144ca714d638a7604ea69cc2e10006093c1288151189653cc3e587ed0f662de416e82fb040e56140e98b1524fa50240df93af059210bc287851b080d1276296883b10a610a4281849c93eb312ca7a8c46929f17d439f48af86261fd685d812a8007000c09f409585ea03249ba40038fea025406092c70b82191417082fd0e96430429e86c30d761afc3528227115e253c4fa81c12a261fc469c80c927fe079c0f2861305e2050c9068983199a000c6674d3981561d2c17082fd21821b0c35d8d63242e358489380bd08da45d469c86231dad358e3a5801b001a2864ab290b7016e148c3ae89e30c463a4a4fac74b05c20bf486086c30d76250ca648be7242e184c5e991270592110c05e846d178e08e44a9c0ad1d19253e06092c70b821d2c17082fd21821b0c35d95090cb602f49d994c9295e27d40558e7a915f1b0c35d82e112aa2de490b93b301564e6c61991270cb61f2c6168c47106a188ca4247f5812a1afc17086a5044e253c45787f512a6358c9cd50a18c960bd485093329ac702ac16d81c10f8a1f2c3e487f10f661fb442680e501c207640e9802700f201ec2c4815b0fae20846b1848921670f6c94c4d639b1e361c17a864b03cd254e05582db038254249cd82070f961f243d987ed109a039407081d900f22d245b083db0913138424447f597da2fa417a84e11ac62f9c325895302560aa40f387f30fea212c461848509fa4cca6b1d509178e081c056955f16161f2c03c87b301c122be17082270186031c06480c52b2e070405582db05f64e6c3e587c90fda1efc42681d903a618642c490e90a1204ec0828d630282138408f848500f201d41928475115d254e3e287c9213221349a08774929f025417d86c30d761afc3a586a5044e253c4a98b7918923134055939b09c21f143e587c921321ecc3df884d2ad2121429d84fd2af604ec06190b3188e000c0df82af241a54643b950b3840e038430ec07916290256ac590b327524d446c495291aca110c454400381560b6c9cd84e10f961f243d987ed109a03840ec81d3090a009c03c80710c3a056c28184750fa20254001558788a603a2a99c21b19a1530ea6087c8a6a34d449d4c6a525d22faa859c2e105f64ea43a690c10a7a562c89882070c8a196c345865f0d0e1a2496388712b4202ac859952916c601e40709183aa161ec2859c0ab05b6070496386a52736460c3e287cb0f921fc43f687bf03a654cc84281e703ca0bc40c88b2916922484859913d28fa530ca455533a58e1a6429e80c3019227d409d8b4f2b0e041403c95331ac556865f58bd31616032403c9085014a02b42058bc6a6a31a94ac848af915e056a8c1c2dd26a2460ca2e559d8a76045c09d53a9ab16567435295911b224ea46b2559f8b8e1c1aacecbeb17da0bd4352923d115a566e84c9599a60e2f4aacbc0c917a5565621b88a8ab2742344625591a9de4e6aac7d4ed03a5562e352958a8eb71f3c3ad558d81564212ac5cc4b29de53caac4c0ab17d5538e34686890bc6538aac3c6c10af2475c32f877c8c5b) (ReplayFast.packedGroup 6 0x8ac5d886ad0c3a05b47da878f26de061c2df8737294d187630e8d1d9c7e3cdc4138033002203e25d8c003180605b403c878e845740040c2c6a529661a94001818518b62e8c66894f105b2054c05587cb0f921fb43fc9354830b000c97081850d4a34745d88c9917d6342410a815305aa0bac18690b904552ec6352917505b2085490b9473176145d600191cf286a45d268ec6a5040a45d468e925f17d5347635282051a3a45d292fc1531f35485e0a99217273545d60018c99192a2e3c05586210eb506166c78185027d363e0018b1b16162c545b18b29042a25960e082dd27360bc43a187cc830b0c640018965030a45d416c8d8f1746304ca7881532af945d65f595892a0a054c75586cf1f19363e35280032a7a45d20c2c187030a363c2b3800f0299259600181e1993225944b38c5b03c2300a90bd3650f9107865c781e11909473e64d8c6505de3194169932ea2eb347460150d1a1b608b2785cc5b247a385e45b908d28b1363e9b3818500d204ec0088515257534a600480110109347610a90d48eb70b7c3ad945497cf485c5f34cd39a3a555c6694d1d9a3a363c36d8d789a3b1b643708d7498673ae471980d91e012866177931e8ccf0b3c0ea4665a822095209cc6650ccd03462c1815a800704fc18e800305f2034409c90d105ca1d2c8608895017a521c11cc46d04723ae213bc2a50ee504e609c80d10006434417c82e50e96086c16481c722b6430410081f103da09dcaa9827d2b3a52f409a810f0b3a30cc2b4855d0de616ec2e3847b09ea28641e0927d0082093250cca191a3a148ca43846d04723b4a68ec74b26d6147431e83ef1a3a3c2c76980d91cad167689f859c98670b9400693b30ebb094401f824e84ef4a746194139a1a2034417281390eca148ca4380bd08da3b6c11cd1752a1a352a09cc00301a2080435f90d1027202ac6944139a1a2000c06882010d7e523476180bd280e51d4201813924be507c1df94dc82730344868800305f20b9410091cf043e1afc11c948d0eba0874161874b218202f4a03947523fe100c1fb862f2766537413b81ff027204c428e847b06aa0efc2dd954125ea385ca9784431e5909de8fa8277077d537627d8a191a3a3f9aa6cc7092005473e00182f901a20b94100874b059207b48e794bd29933b0ca878f04a97b495c85d548d81a20b948939465817a521c76152f5aa5655b28ffc01b001a02da8e7d1cf1865434610280029ac352145a74d2997ce2f4c5f68ba316162fa422190d09a3b34a46b084531a3934a62218d28a177167401a824c9a0f341c5d84d8786ce4a6250cc4df09c234aa50bd0bb2875106e2e98d8726010606a348b5e81a304fc068800308360a1c10081992b123b0ca3a8e3e81a304fc001841b05fe086c1708287040a08048ad818125ea47fca808a1729b22864a32800308360bfc10d94bd01561a946e380d09433000c17f821b29ba532250bc003291a51a4001821b05fe456c50c8a172a5653fc055825101a2209c6d1548d84360bfc8ad8943127e4ea4a7f8251104e38fa8ffc74d23fe030297ad51904b9361e27086ab25bd106e09f8003040a0804aa4952d00060804102831d0836361ca3493a89b0f51a45f48b0b17a6174c221955888372f9c6668d872a56523405587c50f96421484c87b3018603a46b0841908364bd46c592c7232e0d9475b94751c6154b60018201040a54b4aa4cbeb2b122d8c6c48d650886460e8c193aeaa5b000c10082052a5a4ea4a34952aaa5b0c74001820504020be4a96946917a651842218e3f1fe202341da83b70e7d54ce3d993aeaa5b2f9c666811d0156041408590851ae6030c6b1552b80f22d7aa80d50117d94dce175907b0db214c49b955298ade159c38554af9b0e52bc9cd94ed1119060608981809a5310f469455198b2a18eaa89c5e32ae5540e84a87748b3b09342ce81649a0f51a468354ff84361b0435c9466a2b71d448ad54f583f245da447c6490886223aa79c5670c75538e089810f00415326a648beaa9bb1b4436b827f022e2f72a64c2df0ca552f6ac88d88a9672c2cac88b62a95f02ac5f4548985ca4d0aa43c0ab015a2f1a957c09d255d51e62ef8456a8eb47ac018800f016d4ea603c8b0a912b148c893862f11294dd604a8b4ea6af030ca955351a92e021a001d2a300054d0636d92f6a67b11e428e53118f7e04826e2c6a5271d1e1e180878693bf277c4f18020988f14bc37092f9099e11cc08593109867167495f824c985b107473d489186064d5a2cec24d0b3a09423d4c13521150fae10d94788667362c04a8d6084bb093c2cc94ce833301e45b14093a97a0b22001c13f1866024c0cc82e500061d8c3b286190a12148c97f8be7178e1134056825d17da44c430591fb041618f4aaf815f0f96093c3d9821b01d201bc0fe81bc84bb02b444840d1a9ba0972049cb791866311c055819905ca000c11387630eca1864291939b185a1f2c22687b30fda20d445483e701d20fac0eb94850126011c01383330416063c0ad87d10f520342619c19905ca000c3b186191866371497fc2db01560704906d39b1daf53b40ec4dc58006066417287630c3254246e287b1040e52245854dc5978e02b4419948517a530ce001819905ca1d8c30c950916f230b4055939b0f9620d4a428c3292a3045caa946df85de0c4a0ccc13f0006)) (q (ReplayFast.packedGroup 6 0xa061408180a8cb0854868543b831e06029dfc315277e203aa0fc4770a39504623988530935501e2b491a6a77f426c99a53a9913251629bac29104f94dbe2cd86caa1a30b5c8689458a6cb027c1e95355802e004406b534d8d624e3a9a5c34700f6393a978c2f125e14cbe26b94dea623041c07550dba1b65162115c2d70456516216cc2df05b14bfe01c80f89b130bbc6c452f7844609f2957c2ef2a0549ae00b80090171484e00b80b8a41b0b5c09351cf842a08a26dac2cd0dbd369e36b871a8c8f0b443234d8fa8b2432c99a4d89a4265162446c2b1042622326b0c215269533361e4843708512c2e3e487f903f506060c0813e83d318d43b04181830207a41008b0a989b110c2114bb18c4653943e54b5f864e0cac8ff93a6969f148c5a74b4988da3b6a0c0c13f030208140f44181830207a45d8820101560b6c5af8b492952188c3e588351ac1304e86d812697630b8c17c874b218222545d880ab05b60b8c8938619055e2fa63f781d897cf1924a404bb1976208045b24bb185c6449c30c800317623254447c88f19092ec605582db024e0b8c29187650d4a449c30c80ab05b61f2c3e487ed0ff20764158822c96c70b8c3b24b4f8c6e1af43b04b318a46449c3b2862f0c6e49aa594c5bd0af1287e239848293eb001406b41e983d204fa4b2c3012b391f3606495948d5f10dc74641e9863a07a2097d35329da04ba0f4c18103d20bec171874b21822254a3241e983d22fb45bc82f52b36000c5c782d718990cce10a81fb8d6208b20f4c31d05b6060417181e92a1202ac0018207162a52a40e081fa83d3060417182db015607a458a8b5f0382049c3e587ed03b218643119127169107a60c083330d5e0c740f4473b8f9a049a357c2e30006325460186a925fd097e05582db241907a605582db0006097c609821505c6049c3e487f903d10cce0c080ab05b60b8c0018333192a300c0e0920d0d531864311912718fd0cce14682e301560b6c00181270f9207ec3fc82b103d307a4352822c83d31d9429181e884bf02ac16d80030382049c0fdc2e30f961fb40ec8619224e07a605e808f1d0d078698887c88303060409f41c385d650ea0c2c1fb255d06060c08185040e07a466881e12b122fac0018c9905ae08546c681270f921fe41148155045a1aa435787c50ffa1fc484c8d8905f6070c10089f48387288450f81c105e24d346c8853d01824b1c32286d103ce078c12f80c702e2070a0f4c28d2b12000c76188a51e6d0786ac481e119a20a640f48201189507a600182f117d6070464c821505ae049c3e288051b4e22946da41e1ab120a645f58201189607841038d8883c30704a3e8d910006326416b82fb0c961cec17a874521321fc440281e3042605ac3c381e904f906160c0818506660784100820727361f3c45c89f5038252bc85e91be866706041008332911b09f40b581e2866706041038181030a07849cd87cb0fda1f143f880ab28fa27d40e0888d06650486263812083c307840018b8f242e2fa20f0c1e104022de20f0d47d040e0782363c6b3271d07865f682f5165106160c0820103c206145d18b7905e20bec1038003171e0854a2c87c521321ff436392c7270a1b4497b8bdc830b06140f0c201000607841008965182653c40e080ab0f961fb444682071999259610a820112ca081c4fa4b2980062e3ca2c87c521322f9a363cbed05e62f9a30ec5950d8d06160018ba3171e2fa416b9459042a1ab4868418196164e6c3e3880f03020c54598418183022d8c585939b0f9e22e43e587ed0f8a1ff4055800316360bec0c28b291b1e0a7c10a8bb10c3a2d949639435270a1b445af8b57111a042c157825e8c3b2c6c594821516161d0c16b82f3100a073c3ac418580062c6c9cd87cf11720a3c8e74181830a2d8c585939b0f8e203c3e487f90f8a1fc40018b1b05ae18740c08205162a07045a7937516c92d3ea3e80c116c219145a786ad019208b43c7c2ad03cd18761048b3104221b7ca7e42818502081430e878ea5eb4d647fd461d8006187468e529da9ce22d20f4c6d11aee14bc3bb411d80f204720f2c1e9055e07928dfc003171e51a464a428180060a0464c8c4b17d6562416b87ef0ee10a060c282df050251f489e929d28b246fc97a428185be061494e94590f8a1f2c84c87f10fda4bd43b88bed27520bd408e810517a61964298952105021dda97ac00316f218760a980ab0c394aee30c840aa37f1f2c3e487ed0f7e1dc48df8be8a53b000c6018b8f00f251fcac6477182a61dc290bce172179473e85e8b60830b061409f50a9a77e42a20c2c31b030945d634480c0a1731f1c40794ca85b35574865946c830b06145b182d9027e08140c08b0a85b306140018b1b16522d8c16c8b1505e242e44578b30a17306145948b1505e22d8c0018b1b042a0b6417d94590f8a1f2484c87fd0ff208b43568b6121722d9496393850da24bdc5ab50b985e2548a0c2c185027d3c2e179931e830b000c0c28c9919a22facac4821505ae054c11581268c3b3b0c3678f9a830b0614102861d0f1e08540018d1d02a62ec268ed3a91a392ec616c822b27351e3e0018b8f192a02ac9cd87cb0f664ebc2218c848c3b000c62d8ccd174653c431081532b0506660cb8ff8830b06140cc949a84571f243fc8228830b000c0c28c5b0d663c2a0c2c1850006) (ReplayFast.packedGroup 6 0x123c6dd55e987620232522cb51088229120b3c1671bbd579e6f184171ba157060fb95c0a4b700d492d55ddabba378aaf2c1dd0821578e2e28670a4b310646d9512380a6106489c50d9a4b243642d4867b224552b62fa94aca5ab4b546e355d78e9e1d342e4826f0e0d482602b9208a5ab36e4aeb824125a9059e0ca8dbe807f00fc0b355e19bbe1c4c6f255df8e6613ea304c6090cea18a2aeec7510e9a170c3458668ab071d443a783292b05576e3a7874d0b921c12aecc74f0e9a1cacaec559f8e9e1d34acf55d98b8e12ac38255d78352371aaeac74f0e9a1c14383848b04b2440aae9c6d71bcd25ee4e786d912f5440e881916696531d443a78329165157462be86750bb1573e3248de2ab9b37341b78da2ab9312b496855c18ea21d342e18670a8f34aa423092b2a16742cc1ed9478a7f700dc19e53f1a7e22bd43138acca7e3188c3108ad0a68716ac2ee52cb835a4d8290ec5ab24394a5e0f0812aa4ff192c895527985ba188487b524185ca14849a1520ba88e45a687195c69ff70bf43bf479d8f3a3fec72a47278e4e40cc806837d206d3fee8068385206d1e763ce8e6506de40723cec36b06f2392a393c727203a0da48244727868a0dc4ae441a3ab861ca42dd87271fea57040d1879d1c7e49e47f2837124fe3fc23cec36706f23f9490395ce83471ca4ae081a31c7e0ea61d8923083471c9c3948ff52b9e570439481a31fca0e5c90341a38e52068c1d48fb48347068c13c43a9ab821ca42dd920b0f3e1e74887866f229645a41d48ec310fe3fc492084171e0a3ffc03191c68753570439485bb0752063c94b95cd1fe10ea696581dd02623c1492091f91fe23ffc1d48a5527f63fec0ac8f9aa41701340988f052ba23fc406e920b1d864fc47cd94b7835a52da9f8c02727e1482e905818f032249f47cd55d190fe4a5c761818f2415573e08d8f6a90ab215425055c18e421ca4ae0527f876e49faae6d24102623c128b3c5b722cd572e0d9940aa4ff06e493f55c9a02e0dac81955c7899250daae0c7272b81571615a82b7240e42bc13d55c38e4e1c8439485912b833fd47ec8481200114462888556ab7f11bc7f855bd83022b2aaddc12921c615128d5c51f2356155aadcc2e30ec546f629391bd271d56de2a190e124794aee43587c7213651549f780a52575546e451951aab6b1afcab955b3887e192484095b18cfe224c43755af89ce152aad6c2e32a114dd60bd9374ab570c2ca6e55a98b7a0d72459d3350d6622caad3c065279d569617a9432ab2f12ecacb555385a2554a983c2f5260d1f6602c87d8a1fb018c87e4c0b85e6302aad1c2d12a2d4c8e29593230a8d56262569588982f0bbc17682eb182d543e194814b2a1d5686722837f1cc1567616e8756ab37005c07d559985b604b2aa9c2db2aa5565e26c84c9138543960a590e4aa5f1644a9755958b360d0aac6d0cb10c5562eaae8bf8ab1301ac1b15585801e001405b55838b9615e2562c38d15893ee60cb81911f7156060e58616aa5b54ac722952d1cc155f616d812aaae70b943b45323a64621a2ab6c54b226e0c52ab4c0f101f555961df8327066e15e2aacd2b3077d555e177912aaaa70b7c5db554980fa048a562cac3158a4ec454b5541870e403aa9ec8ed088a239aa99d44b10d5138e5b484e3168d54be01e8340aa5754ac80c836f206954b61b68e4eaa570dec1c39006aa470b4c36f55218b321902a87c5cb278954369d88a98898716542618640aa0b163c2c9824eaa0716441a055018db21b8468054fda66e354aa7dc2e527661da2a19c52b286553b610e94eca7c715849f154f18c6218d41a154ed858a087caa252cd8b324b329ebc55d27ad539ea7d8feaa9cb33bca2b8bb4a9271f1ca2b52f7a056410c1bd8e569f7f165c19d4fa3857a0ad412a4f8f806609527c6c3030df24bda714c3e11775022e030808a9c4b08eca494e1d9ff238740c981971c49387670e81951f19387e7d18e1f0326065c7144e1f9c3e06547c74fa39f4639840c88fbea9bf166c36254dd8a7e04faa62c06300ca554aa5ed0c1298a0b22a59c5690aba1b12a16c16d1f611ed6a1682d30f6952be84d8862a6370bc498d54a989ce1c72a53c2cf05a6298aa50c00f2941527e2ba856b0e15285e50b9456a9370bbc84a931ca91b15d42b186caa90f0c2444a54738166188cac09456825f02cc311812e847308e409d543b8382078a367d27d26b21b3c20552fb8c4602cc0eb52c98d62434286bc58d21ad46fe35586b1193145b67f88ec301be38fa11cc239059142a600b82212591423e184947d270a046213ad3551a0d08e613a82389b170bac8544d1d806245b24fac00713e9342685b949f0a3906060c0813e912b1d34860889485030bf417191510b1e16343b1423981e6341a0c0c28105c606043a682fd2182225405e9487063a08e2683c6a104490a06a9882811a0e342264dc5950d992fb697d871c96cb54cc3e54181830250ec6c5821116ca2fb40018c9b02a6423ca398d9098cb1f1caaf4281a8760a02447c1931cb11aa635290d083030604a1d830b04210606001818118ca000c8df8c99192a2e3c17186a901560b6c9cd87cb0fda0764157888e830350ec108831d287606040018d1c830306040018153050251ce1719473063a3e6a140c31d050151fe05e808f1d3551ce97093590ec5)))) (q (q (q (ReplayFast.packedGroup 6 0x58844b482d7040e248447e89430ee202ac3f75625840a588e0c088fcac43089cafa561f82ca094ab0bc2e12c2d58762919488ac371afc1728250ac33405c1f08edaac2f086c1438250ac2b0b4ca65561384360a1c17b827aac23515cb07d0e30a95573e4dc80b312654fce22a88eca7b324242208a00a703007c00680fb1b7144a61779432a05312046ed4fbb8d16030273ec901088227da4f8c44b0a91150e894854292bf032473e410392be27c40814efd86560c9c9c0495f8206257c348960e9b130b5c6c449db8a421d2c8144103820658444ed4ef9810a0ef24edc1030a42494a482c9050842105c77c49059f76106477e46398a42150629a85568207040c3ce85411211040e006810300361e744ed86390a6a155c28f80b9003e150450089e9088602b407d8e8c8c731d349ec410393b624143ce86390ae215ac334854113d2280451a84350205276e3ce9614920b1e744ed89cb120a28a24edc79d0c7215c42b586692c1a276c4828a3493b724144848a010886040a31cc5710ad619a42b189db0c7211844e589bd13ae19246f193d893b74f642b8856b0cd2276c23089cb137a573c4eb49dbac26276c4fb93f31401584e2b8856b0cd2584cb0ac5411451584eae78a3513da4fce30f8de092bf0c9c194895f07764fccb08c74b27b14fce193832912be0eec23083c100364fcc26c89e9121202b46d893d892bf1e741948015001a583c21793d912be37446ed8ddf010e239c6d1807904c5583e3ce92530a42583626c89d2ac171b3439f5609ac1227943138944ac13187c3108938ac0f14cc25e4a2389b2288a9dbc5210a66155a3ced3b70f3958061b78f44aa5754ac1bc838f070a4022afdc36b06ee391a3cec32706521e72afcc5230ec957de1c18e50aaab2404484862111994f66195832d27b1277e09582db1291270e5148455121113664e184d90e4f277c194832b065a1c9c951854d0aa20da46e8851c8e4f1c9c4ef83291bb60dac6e8472786520cac193832d0e4e4f662a9854f0a39277e194832712be10bc39383270a9a15446e690b689b3270c194832709b2277c263872693bf270c19493d913be0e041b493b71ca9277e9ec95fb09b2270c1b3801513be47a4aaa958d86de397aaaac4d9065240caa9dc3872aa9277e26c89c3003e0054006832700360cc44ef840b0c3227ea9ecc4d9064e405c1948327201a270c1b3832706ea271472553b786ce2712977d58d28ad271600a800d010d051e435854a828b05140a3878489b310bc4e1960109b257ea4e1c9c32c0215062a089c5254715542a685511baa42da4e2c9c50a824a8cafc855320914a8e4e295f91bb640a629b90b693f754ec9f749f186520054006832708ce0ef41dd85f90109270e2a089c32a66152c2a4852913e2139c4fd49f18a4a27c2507c4ff0a91282605692ee93e30ca419685270a5214ac4f88a0509de4f624e2c3270a82257c9518fd892bf257c2a995f692bf0c9c80b490588c24eda2a0c9c305be1504482895f138a131c27784f1205228224e2c54112be271426382df266e283c814c4730256279e3e4884d09052716275960692bf150426389e707aa1b74435895f09de4cdc4e249e78a82131c814886b12be13bc4f35029885e40a295dca1d11d940a684d93ef064e1f1ca2a80a50c32102c50e842f064e1f1ca2a80a521364fbc30c840b11d9287622089da920b57fc4e18541098e363ca25886b120a279c277895f2be9279e4828541098e4cdc50e85470a5227ea4afd2bb0a8d24162a0842f09e24edc99b89e68a8315042178329064e0eec4af85f50aea1d4c2b186c5085e4edc1939609120a23b435595ff20515826006801b085e4edc05c85750ea6158c36283272c12279c35590292bf24192b04c327015a57fc7654541885e0c9c19483bb12be17d42a09607a66e28724afc541085e0c9c19483bb077a15ac2b196070bfe06ec0d9895f2c03363cafa495f885e1d4c2b1801f001a15d407d86c504a64edcb008d8f12bd581e217832706520eec1de8015001a17ec04253b78a3e4edab00d601120210d4479560185b210dc4fb55f591fa000c4b445418a824f0ea9996028a8314942a092bb2786041416f9296a57714a429389f08dbb0b7c3e3909b0dba51524e2c9e7086627ea4e1d5f5138a4aec194832d2c0254cc2a585490a4a149c29589c313ae12ec37684e7139d5806afa89c52c0221ac4de96058a52580e26e8546ac0310bc16f83270f8e426ca2a93ef014a1b7430c840b137157fe1ee83db29f157d695d95ff1372147c9db95f72bf2376cafa55ff91ce4aec006832700360f5405680b91d9657e477052bb85be003400d84c7257626e4aff88e7017202b4a1587c70f9e21ac45c943727de27141938ecb07b6155476d55ff898e4aec4dc95ff05be270cb0089c50a8e21ac3e3942b11cd57feb0189c32c0257fab01c52d137958062769337139d4aee95d96010aaa57fab00d3b70a3e57fe4e2852913794aee95d8555138a57f6a998546a5770c9c9db851f138a4aec2a355fb85be51342a553b786560c9c9db84090c320294a7c55f989024ba2afbc3271b9a57d62a790b6a97300c4a5c481d8b821a1c8e54047871a16040148335103a011aaf9c3b70d221812af8c55d0ace18f2023c04701ba0e3403f55ef8b06176aaf6c03723392d8e2908b62abd7) (ReplayFast.packedGroup 6 0x2ec7f5432d9cb60dbc19640bb803e15c4a01401f913615c42b1801f002a003400d879d0c7a081c1029361017602248728fa125ae246cae7891c8f3b02fc44d8329064e40bc809904b06da0cb64dc8933001a006c05d917911cd02fe44d84930c3202fc3498a2f119902fe30c889b0ad6158c1968601035a02fc7d0432d8c32226c09e830d0ad6158c194800d065a006c10386030176233cadc936b0e5a1c8428495970f39233e0068563040e05947d08015113602244ca8912919b24cc4dc86231395226e2b18329001a0c9c49c88cd077e226c7d081ab02c9226e2b88563113618f449c80be919b24e444d88cd064e0ca41de92cf1f4215c42b1863d017f0034193801b20a202fcb0c88e11db523362b88563113618f449c813d061a124c2b58015001a006c1dc80bb119e56e49b5872d0a1217fc898820101ae3b6c72f88cd01b23c42467c5710ac618f44a448cd91da243c4668901119e14ac31192bc92932524828489b865200540068327113655e41df489b927200342b185f902ca3e841b384930652005400d82052242035c4cd83b92066414c7de8f11132a226a4cdc015065200341938ef8932b08148908e5f03223ef249cc13d134a0c323c8c7910eb123860e88938912b0dcc1c68e408e4f1c9c186449389260c34470851f112a1194193832b23fe10224c5c31d1c3923864c589271316124c18681030ae2158c006801b0aa2153405c8641216e238405993ca91c30c9c4708daf07b636a2493c4d913d1247675781931da9244e48e89270c4e244a4c5c49313b60c324bac4d913b624224aac4732712201a497c2ef2b4523860818555020636ac2a8854d216d124e497898b0c8a27b44aa88e10a56555c8958549132a25d4434849312ca20ec0618ccd13352386aab88e08f3b1e74ae78ed29317262c102889492ab24bc50a895511d92856497844b14392816a9e844b08a226e24f6c895119624bc4f68a05125e2854006801b1d5a02e476d4ead912a232c487892f015a27b251ad0172b1a40ca517c9c525ad28a67f48fcf06da3f6a502c433140926862948a0492eb0bbc179897489271d14322886910d6426441d87750ede0bbc4ca89a113360f242498422942b1a2c44a4a0b85e644aa4f2d60f28b1270e05689b389ba56ea4c5c895119615c42b58670925f22545af892f112a232c32289c30a5644ac2a482a5289924be44a842f1dfa13649ec48fd898e136ca568a2e912b24bc1869567293e225247bd0011ff21c4c8014895912a559c4c584c7125e0c342a5886b0f8e23f447b852309b241fc4d9492faace28544c548f78a9621ac3e3907f125e515c4ca48db8ae2158c47b863c912b559c4c586450ae2158c505889526e228d431e48959452559c18688db0c8a262c50582e305fa15c42b188950c7a13ecadc948d08da27941498fea9cfb14a42a24a29aace19144c58a0b0c320b8c893830d23fe131c193854b10d61f1c514893908da5862514d39b28ae23b2505c4c70ac615d450a830d11b61b142a58a2f10d61f1c505955509b23ab2505c5710ac618ec83a86ab141628a24a4d6091452252431189e8946b262c2aa897c93cb15ac2b18329002a003419389e4942b154447e4a0bab62152a500d395272527962ff94a493bb4e7ca2b498b82060c3426c898b139f242450093a31291262e4c5852311fa559a097c2db025d262e081846d1315270e26c8a349317040c186856b0ac60ca4193956711b6262c1de83bb0bfe06ec73e8ff09317040c186956711b61e744e589cf137a10fc26d9048930b0a94095497d8ae2158c195832723fe102420588f78a4618ea46dc8cb0a7e007c00a853d061223f4a6e947d1ff64e1484786d11316148c236801b001a02e400f80fb130a4fcc46d88f712a6277246dc52709a2151443488532862042c46d897d015a56ea4c2c985141624044f2810b08963c624c5c8cb06125374a3e853d22624e1400f8015211e3fec368813b09b2262c50a89c30186191429384d10a8a042c434849d14014fce22493f2abeb0b4494b5575a73e5162a4fc8cb1cfb39f421f845511e54b5e194832725ae4e641b6949386f6390a96bc329064e4014a9d902c9d634b5c0954eada7362522753d49310d539e62198548919756ac4654a2f89b228ba511c4dd289a151248fc4d9140124561849384919714f473c88cb1446158c00a800d29ba44c41028165218a1a24042831d1c3a244c48f89151d4b03244544e798a7e081c09f4e77815e55d23bec2fd22621df429c949e9197288c470820709b2242400d800d2b5a02e447682e305fa1d3446548d5a1c65162465c8cb11e615c42b5856306520054006801b040a059446680d7119e06240a680b3059239e40b688db043623540a98fa11d4a39dc34584211d4d39e67568e791d5e10843458eb0aaf3081c04253a7840e47aa511c9a51446266c22088e0a577042c94b4a23801a10bc1958327003602dc204840b0a121a1c89849a5934a4aea4f1c153042a08aa4d2c44b12ab10cc47948fd8e9a55e23f7c69108dd0c3647e95f51446588c19583270fde0b5c4d28955061a203c3e38127285602949d389e292ab2554b1153478b9e1c7a77ec5231df9289ea2c932109090c363f7830d1349255617682ef12aa50d45134969881e1a3c20449438da24a42490c435268d1fbeb11962512aa)) (q (ReplayFast.packedGroup 6 0xd7c12c83352312440c6f087db0fc61b5c369910f0ab634d430d886487af0dec02692d51b7a009c2d48881110e19bc8a587a108224f8489c807f0916032487e8db286bf011c6e8837b25aa36f401385a90b061d341af85950db60f5c9f0914d2291165688186d719650f5e2e795e10e220dec96a8dbd004e16a42c1832102821d2c36d86d527c22094415910f10f2221c0ad861b2bde089c6f086730c390d7e3a5874d1a6a1b6465843358e9e1d2c2ca86c4834b4b546de8583008e37446e3874d04da067c1bd85a9168e2c8c37086d9234a4f82024cdc725aa36f40cb88fc808f236c0d28ddb008e01246ef91bb1b7101266dc92d51b7a160c02381a51bb6146c28792b50b2e1e2c6f083d5009236c420681d102b21f5444586092bb90126023878b00920fec6ea838d1b4601848f44049a5aa36f42c18047034a376c4808de70a36143c02483351b760d7c6dc92b50b2e1e2c20691b123d2368c047802725810d7e3e8910f0cde220c8cc941d1b7e37940a5859b2b050cd60d28ddb008e56242ae92b51b7101264848da31b72011c0d28ddb1202379c95092b51bca15743c5941d04ae0fec4438db3257236c2023c1a51bb624046f38dc71b9a1eb44848da3008e4a3c6ef804906be36ea024c3d70b4e4b546de858b005e01242aa807f1b7213ec38885dd1106439c8878335281e056c0578227114a36c21ebc5a725aa36f42c5802f0e961e7c3d0910f110e056ca0e85dd044e37943888642808f37543d68dcd1202379c3a887410e961d340238b45168e244c59c83db07ae3784320863f1606165434388631bca378c45b876d08fe1ee2489cdd50f5a011c96a8dbd1b9a162c01789011bce1d4428d850f0e960f5420392992802439c6ef88830b4e4a2ca0e86732a323792023c9091b461eb496a8dbd1b9a162c01789011bce371c0cf81b71b7e377c2da891307aa011c9458db30cf257046f149139202379c6e3819f1b7e16d40db8ddf0f5a37340d28ddb0ea21d2c48983db1bc24f5c32095890b2a36ecaf0922c92274b546de858b005e1d2c86e8d19251619cc310863f1bc124268da8dc68f5b37346e387ad1bbe0e1c47ed1b51b451eb66e681a51bb6371c3d68da3070237542aa95de8f5b371c03081bb240a36e20d2c9011bce145416082c50a32131c0d28dcd0f5a36ec25f8491215e36fc142825b195a0e0c1c28ddf215a368a3d6c1a51202379c3d6929b1bbd1eb696a8dbd1b9a371c3a7874b0b4e1c5c1c18481228237946dc8883048a03b48e2803919361eb20d2c901034a172c2de8ddf11fa24241c78da3121f00dc8a34909920206942e585bd121e23f66f38ddf0e2e36fc263851505820b1428c8dbb097e0a14248825b199623f439a41a5898e24046f392d51b7a145428c89091bbe160c0d293db110219bc4898dbb097e46648578dbe9227240448481a5121f243c6d192d51b7a379c6ef858327b6220c887802702b6089c6dc80410d91243e0359202834b24046f389091bbe1c5c2d384c71b8e145428c838f0712368c6ea8061245e472412b83631bc637846d984bf2ba206944408dbf0cde077c028817492131d443a7859122d6441a480c5c7120248cc6d14901a40e36ec6e395d90236376a47ed2a11b7123ce3a7874d2a8d23b6006814b0ea21d3c1bb836b1bbe37342df85910af121fe96a8dbd06e20ddc1b58dd51bbe373443f91c91b6205646f048e78b821d3c3a690c90e1e122c1a883770346377a470c55d0e09236e6e3800d031e4b546de87510e9e02346d181970322377c6df91df029616fc9f38db30af246542c88de51b9a236c947902891b737346f0851b0a1e375420380dd07020f6c55c47ad9b9a378496a8dbd0a36143c6d8840f03a238a218bc441062d1c9e16182b90499136630285bb0657570c300432781221eb2186c15303ad040e7188e3706e638ca00dc4dd099e2d5a00ac6d72671003600a830d02064a8c3938015061a13644ed800d06560c9c00d891f086e249c05b90f08e4f00544ba830c89b3236c39389bd09b210dc4e98b5f13711c9e00a872691b7236c4e5843d13ed236e22184531379233e22a956c919b44dc3ce40158a7e005409f48cba1c650e244dc5350ef51e7616886de8efb0c0c3c045758a7a44c22b8cc6510d50ca617b83288ad70a1c88f456389ce27922a2c2f524fd150e26d93b0865b14ac4f840898a864bca00ac13d061a158c19695ad1196005421784dd0112151443587c72afa4f34add432d8ad621ac3e38869213215c429e832c8ae304f400a8563270211b429190b68ad704f41868015085e13742a54563827a0c3426c89ce89270a9498f432d82560a9416d894512764c7c4a54329850e4a42146ce23017f06440cb8fc68177542c435401f8bea1cf200ac01f002a04f4186832b064e47fc204840b0176148c30c88cb011223f42a3886b0f8e426c9f789de803f005400f897c81770cac193840911b6102a044c52b1341007e00f813d061a232c00a95ad001a0c9c00d80b708161864044890f121223cc29593ef087243848994089827a0c3422889c506520c9c51a401f802a56b4b064015827a0c3444d8a0511360ca400a800d064e02fc05d902f2026007c044832c803f0c9c05f80bb20260ca4817801f1136124c2b585750ac606ec14c828d1cb61df4383836f13ae25ec83b4563817e) (ReplayFast.packedGroup 6 0xc04142827b05221c943b0868f240102e64b185210a6e04f44ac88d30aae15b400580130a5a43e405c895b010e13549a540b985a2234c29b85210e9615cc0058013003a0064233846112d6257405c83d32a0e02b41e4851d212e1f14238896f100e423c6d24927801600740a781492a9d1dbe3b78314923f16dc8b7482b8c5620ac3c085090a2643a415c861690570ad415f90e90a1a185a3c1c6fd1055198e3318782923b16f48e6444f889e2b0421f8aba889f1144227843915b1246e0bd911e922711542208bd492132bb457886d9153924069f88a5714be187c53148fdabf63902479c00f000a02e2476c2ed142d239e3e3907e91b711442a540e3879210dc3d988350f2a038c1f2842500de0cbc1a283c0917b163c87747b78f6e039a457c0fd0efd2296358848490ff11e408884be90f31bf437b834c8edf44dc2a344138e8a104c20b87a5117e1dba433d5370012451a432c4e1252d217e168882d8fea1e72415c5390ef5202e16688ae8fc70b943b247d98a6a14843bf80fd0f011f5616888ae8f73009c0c8804b27ee483a3d7c18111f11eb63b285090efe43042eb47a186e6115c42091388f3f00a41c0804b27a11e462b3828b043615a42ae855a81fb1704874860b01f91bbe377943e8edb2264093476780ce44223a0c4f10bea1cd215dc2c50e960aec96a824d0d99091e01d824727151836306809b07a5003600694fa8dab0034a5e46d3801a538a32ec00d166118ee00694fe8273003409c461d801a202a0e4c00d03911826006938c8bbb0034a4545d7801a475a2cac00d288515e600693de8ab70034a334519801a1972271c00d28bd134e00693ba891b00349da445d801a4f12208c00d27650f5e006916086bf00343b340fd801a03f21a6c00d0af100860068020866b0dcc22e912285830a2c88f419d8b6e0164937819d2bdd0a0e295879084df00e48bd41a78ea21d34af141a5a1324c1a0bbc0412a0505d629494508283077c028921c80c752bc40740498b5257ba023c8db0092377c0238dd11b8e145428c806302821ca439981770976376c160837906d6368c6e681bb006e0a0a0a0c0630092377c0238dd11b8e14543a68519028206940ba8ddb06f20dc46d18dd5037621248f3860516d2138c23284bb09a635e20bac1750092377c6e380471ba2018c0d285910a2a1d3428c87af1bce069c6dd84c5092e2d720d2cdcd06d20dac6ea928f1bb5050603180491bbe011c6e88dc70a2a14640d285bb11e6050413884bd02ea0d320d2c0630092377c0238dd11b8e145428c81a5097613140ba8335034f486c6d18375251e37520d2cde7034e018c0248ddf008e37446e3826f058206921a6d3d506690b066dd8de705820b141bc88ed1b4636fc14281bb04b62c9a137c1a700c601246ef80471ba2371c8928dbf04de2d6436c91890fb6443c27b8ddb06f221fc6d14335a31e5732137c0491bbe011c6e88dc70376368c1bc81a4834f01246ef80471ba2122c0a08de7091a069627b8dda82831d3c3a685bb0e09018e0248ddf008e37446e3874d00c6122c0bb81411b7e069caed8b472ba62d0a0a0cdc70092377c0db814082ef1ca43998de7091a376a0a0c00d0092377c0bb8de30b72018c24580471ba2371c96a8dbd0ea21d3c3a5874d12322d145a391950af237942bd85911b9a05043ed918904b21b843878de682ef01246ef80471ba21d343228175168e0cd477b95e70c9237543488b4082eb01246ef81b71b8d018e0248ddf008e37446e3806302ee378c2d781a5105a1f8c1378dbf00b205d40db83358e9a2d1c32c8b3a84df145428c9125098a12f439595d6834b459c1a88dbf00ae44946dd4177801a018c0248ddf008e37446e392d51b7a1d443a785150e9614642dc81b712322d148ca85791bca15ec2c88dcd028220948b38dbf224a1314ae195d6828300bc88786b302b5018e0248ddf1b8e06dc59e4049808e37441908dc725aa36f40a085150e9a14642c181a51bb60ddc0bb8de300c6379c25d848d0e2e349c6918049167a0d3414886490c9e175c65640639b8e4b546de80630326065c6df88231b45018e0bb8de3008e37440d28ddb06ee371c3a680632bae36fcaea855d04de1c2412c82712bd6440a137c0471ba205dc6f181a51bb60ddc2d4848b066a459a031c3770b524b546de85830e221774440914b10be47e46dc8dbb1b6603b413880630fb204646df848b10464f846d14177808e37440d28ddb06ee16a46e392d51b7a1d3c28a874d0a3205dc6df85c506be22f413788230e4a1c3c6d18de50916065c9f091a310e50d7e006874f0ea2011c6e881a51bb605dc6df916106ee173c6e385150e9614646f384bb091a1c5c6928d230e6a1b043528c7321aa085446d8cad05222cf20bbc37725aa36f42c1819300b205dc6f393db234646da0bbc05925aa36f40c983770b52160c2e095d50e224d0c0bb888104b2452c47341a5834a24246d141a59b8e069439595d71b7e01240238dd10b524b546de858306f657542ae85c11bc648546ea8335251a4f8219ad2d51b7a1d443a5882b110e57bc33986750c7637820d2c049008e37446e385150a32379c4848da306f606946dd84c5092e219c59e819f1b7d06960238dd11212368c1bd92d51b7a009c6f380490b52160c2e7832102821d2c3a681a51b7e0f5c8c087112bc2))) (q (q (ReplayFast.packedGroup 6 0x18222eec00b0bb9175e00585d68b2b002c2ca455b8016156a28cc00b0a31138e00584e289a7002c269448d8016123222ec00b08b9104600584108adb002c438435f80160d7a1a6c00b06990086005802080ab01548e045658a6643e2146c2f5213d052e7c8814b1f8a0644733414b832e064c71541018c4210fc84e40f9a726280482783871cbd02e67da8f9b032238fa00ecff91f6a064c7cd4019851a388c7c981951f51002e4a5800a802714cc276943c801703e400e82051256080c48b88dd0016004c00c80b70156021403c8df4803b007408080b9029626bc4fe85291029052e00e830b11a5007600e80b98f5e040405c894b1256269c46e9469135d02e607c81010ada15940058013063a0c6c1008085017217fc0a588c9124a2444a3489228173249c05c40f98016004c00c894b120e03e446e892b129a02dc05580d7132e032473f40f98016006418c831b027a430405b88f901f224fa483c94b003a234e080800b0032241c4d7894706320c6c86080b701f302ac6d8401d8a7e002c00e813f063a0c6418d8945218203e46dc41018202234c18c88dd05d21f5240ac8150629234e08089b906360b9446e93a911a526e63a590c08cbb0b8c32e47698a461da24d5c6d7263a135c5f642b383820aca4d2c06d245d26862cf803e80930dec024499d8dd2088c13f499b8a6e50f24cac6ad114642f24c8c58f0b1a1d824c6c009000a04624c4c2dd28d525f68b4945892f714a42938b4c8c770a2c31d497788823a9215dc74f05750056295801492db0de4afd496386fe54ea4acc68321ad21fe29d887e8cc70c1c331456b85ee15aa15fc1b92be5072615f81c88c1b0fdc3064937a5aa3662499d2d51b7908f611e808e82df050c0b748af806255c2446c2ad1119156e17f855a8c770bfc31d47eb85da1faa3cfc2cd1b151b2e16e945c83174b540c542c7a5aa38920e4c2c7039118f629c88790efd15de45791308ae70bf49c240b5805602d48a442638b161e7a080c10104c604fa126c2d7285505262908556820304f44a589330202269c12681491db6110c4cb424d815624aa0a4c42f129604f408089a712c614842b9856d0aca05242fe8461132e26441e4824d0c7a43a2126c0ad059650ac49587cb029f188c96c41499296258c09e89ab0202269c4998149125602ac7738623132211844b6898c829315544a58963027a26ac4998101134e15cc2b68565002618f4495846107f202ac4c691070ba23b3c76e836b1d91040609e8933029225dc49b894b12c61594005801d0aee26ac4ac86cb02021ac474b4149929614840a7814905ca43a4a848619126e25ec126831d12562644a2b87cb106a52144cb497b8016007407d497792c614842b285770c6a1b2c3b049758ec20b94365497185ca0faa4b7c47b25b925b62e88ee492d70bfc14248999132541a3b6c2d10ed9258e92080b884c71d2c1314961902e41ea0a5c14b0292262a4a8c30112a12576a25880e92b74da42ab433588320cd24abc473144d252e473831492370a2448d49498ce21a4a4a2c14f02925184127493b8a6a50f2498c53526f924a60c98d9a923301f471f490b8d561334a8d48ff85d61f5240ac81511df20dcb0141e98a4607a226dc4db0a8d23a639592c691cf239c40748e3888239f246bc13122ed229e18888a70e391ad61bf928a86c7385c9f7426385f60b8c86040b9827a02e41b186b5060251f413188d7277e24a246bc14b029e25b44838a1105ae133c94b8eb1020a01e413d829112491f4e26792ba8d6b02e41b186b50fa60b4c3598957217241fa3e9c0b906c625b44c482eb10151ad6974896d28ca26221b1c959135e516435987c9109a4e3c4ce82631ac225c2131c14b029e0c0408b86f5050902e605c855509e2002c00980870ada13b41b185650682007407f86b504c6256a35ac55509e2002c00980870ada13b41b185650682052c0a4826311c61ad47058e091c063814706802f0b1649bc4e3893102a624640ce85f71c211ad627884ed0aca002c1a080130ada0d8c043855504c626fc23988e3098e01e403a87d31266289c35a893111ae02ac74648d78296052406f8e891d063a140ce8e870e663a423e9cf4301be24cc745426384c61f4c7a183811e711f4e1b783751e75098e7058e0906d2383205cc01d001603e405c85210aca0b5c13185370aae24cc217812b0f8a1f2c84c8835127623a41a187d309be238c23388ef11fe0f2446b86a509024c0c3b048d7a1a2519415688d7263e242a3e9c14b02923c8479292971d623a3c79e8055032202cc19887d2927715b42b2800b002611844718341220e137c75896011e79098e00e800b01f202e41318f36927311842ab42639272098c49bc0ab015a24da131c565001624e41a18573002600641e9922512663a3c744893b1d1e37a408d8e810a421d2c00e85770a6e155c28e846708f612cc131493b8016004c0438de900f201ec48c8291090251944bb493992660b5c290856d0aca002c00981c30a6e155c2308087220e0d0449c82639d1e37a47458e89240206dc03c82631d2124e6055893100f6137c75849338016006405b490b8dde242a0e1c521287a119431a9330817304f44ac80b920fe1f1c40781c3258e24a642f896e83871bd44ab81c3125102e629085370aae052c0a7896312c202e4082810b12ae) (ReplayFast.packedGroup 6 0x10e457284dbaa66136a21ccad50bae17aca9985490a8e10bc21c84c729ae2af224ccad505b61264539849b15c60814250c85f1559126e21f927889331f9c98343e98c420b7487b843f15a90c967539452864704f4570432186724eaa189c5c707d103f6418849b01fa25cc25040fd8932126c2928499093603f4189832506420c8c933882f1bb2373c1ca84fb0ae613ca292c0fd0a4a152c435884b11b11496292857701fa14a44ec844b11e1126624d849901fa2364428884b0f9e21ac094854b121a02b422a89b913d51286185849901fa28cc37684e709a21282376c0fd109e03f42a3886b0f8e0c941919267055604aa250c83d1459126e26e80fc893303f419283230e8a14ac26e9266885b18c4adc43e9a1f20d9403391968447088c3d341cd8e965224a1782e50d7e142c28486310c561eb42eb82bd039a1dec32f848c87c71e943e5431f8de21b9c1a640fd862603f418f8a248723071c369431f8e8a0c9419188fb0006259ca2c87c510ae201a07ec31301fa281c267831307c60c4c07e8a0712ce51644f987c50a5a0c9419083231076214c24d8105232e126406186d1292210b207ed2c706261c044c186ed14361bf42508a21063e0c8c3ca839110aa259c172841101fa25043b1852305b618644f080b307d249a441c485585ae0854358932d11e920ae10a92c887230c4c32d83908f2b0c4c29c913113461c0447f89828f03196c41544a1862623ec18984a11346000c4b389f3061214f43bf87810da219143ca89db140e1bb450d480985da191a250c3130942286c2b98a0701824b1c32286d113e61e563a1832506420c8c296880910aa1e5408294eb085921563a1832506420c8c42a48f5863e0c9424344a1862623d435684a091eb53bc1899459094123ae990848891cb14ec269813a91bf18844c448d9863e0c9424148578a6227ca3c1c65f0f05213e29489fe907b284c2b989b090630c4c09f482f863e0c941918dcb24cd204e29e85768f871cc43b244a192ce0c4c1f1c00311f509860b682608723060447d4313827a0e44189899f07c6263c265831f064a120c42887cf2afa24b21c8c13d06260f8c4c7839111be10f44cc43918942131c18983e3131e0c7c1928390894304f4250831307c6263c18f832509be0e46241884f10620e4446f44a1827a0c4c25089b507c6263c3e18993127626a421d89988f8704f418983e31026263a250c31307c604f44c787c313261284409c44711bd128609e831311be04f418987c313260c4c3a284a10a6226623e1c313027a14cc3e1943d13511f0e189813d11be26644de87c3107a0a94a2444a1863e0c9419180ad12c1109618e81bc8627271c1f183130e2227c2211c6b70a310c4e4e783130a6e26bc1f1943d136e137c4d788eb07c626dc03d831f064227da189c82f07c60c4c472890311e210ec4cb890d0dde236429b832506420c8c18489150f024b1447a86450da214b4085842310ae1282189c82f07c6272447f842505de275c4dd897f00f60b4418988130f6620c40738391018613544b289ee884b10944fc8a030dde25fa212c53707c625e44e6898714620c04212913d141925e629b83e313aa0c2448a86ef130210944bc49d587c627a44ea44258a5a10924cbc53106420c8c4cb49c988a6110c4dd482f87c627a44e44425864a0c8419184d5072220bc41d8853084a4d5c24d433f86ba44242ae8005067d27f6035910693db0d7498589ec93ef399480e9211206d27462e38256935f26bc4e349c1867a0cec0029284935f273c1f189f109be23944d79507099e10bc3e389c124a6203c285852127822744b0a897893e3137c27089cc93db197c44d4391863e0c8403d839093d3137c4e349df860e1f624edd4632179275e17787c293a706dc0da83c4939f131c4e349cb8d62289a4e3c31f064a27164f3907e935b186434943e392960f8a41fc21b0f0d1f0e98f883f13790f8e09e83e28f4b20d41f443e391be0f8c3d2813d06121f0c31c89b112e6138426789ad270a267a4b9c31f064a279ca2347c38f4a04f418f8325098e13c427589ad133e120c42887c30f9e4cbca23812b12e626c4165894c937f4c8409549bd8a620c84191864918991e9609e8999027a26d43a28531064a0c8c49692492af90f8e217846707c604f41908323136a26644d487450a62192421187a510790f8e2338461085e04f44de831f064626c44c989a90c3e0f8c41c87cf2ab926f618f832306be264c4d483090fb224b4165862307c620e43e7942a937356b451549af863e0c8c5049506934f56149d54997943219249844961a53e0f9249cc51f1271253618187d8928f0b848b247b984b61ee24a2c965234124fe30e813a9257035409d492780062bba492c079024655440744923a9fa3552463c961118d1e9619183250f49245e166951692230b7c87b48ef8c5e0d32459c4dd266a22cc45b84fd11dd241e8df8c970d66363247cc039242603ea46ec2f50882196489548d3a88e1374b07457785fa0b8c2918576919311549d0459f8d2a1c54931403f8b3e06a401f465d835649d2005c00b0cb915de00585768c7b002c31e4879801621e207ec00b01f91f6600587d88f23002c3c8487180162ca2006c00b0019205600595648f5f002c68446d380161b4a31dc00b0c7504e600581388c3b002c30e46098016)) (q (ReplayFast.packedGroup 6 0x4fc5d780ab2482318c16a8521024e1f2c3d9883919ba13c42309252824333fc33f813f07ca0c8c67a844306122ebc16d80ab0a6a049c3e587c90f661efc07288390186337409d8461020a048431c467f929623c41918cff19d6113409f83e511ea341467a8649175e188ca2b88970cfd23d605689df05962ebc67a8bb1285523c660f8ceb19fe04bc5d748df8156245a46cd36302af080c597415582aa055c3c648c981824b1c5a781388dcb110c6ab41398dca04e2445c0af0c46076243bc69f01ea11ea42ecd052a023292406c5c90e1d16162c2880c90b75574871832c89b31ce426c873e90af0b7c30f929d28d9121e3528486901b216c8f1478d8f1a21723d2c54921c2218a395cd491a8e1b6465b4655815a02ac5e2464f88aa350a1f2c3e50e56252c68146478c463b9a292c5f70e6d0f96073852507ca0c8c323947b07aa24f45f282ef0f3a2034407909921364fbc91e8bd10b0a14c498f87752672193c32a91e30d2a216a323c32328f60b4c32386ef28e22f82323c7a51741149629283e501ce0c8c42b887705de42443238bc490ef352443b8be490af24c4191885728d20b645e2452587ca0c8c292947b16ed18a6314885b9116216a0b7c5dd258d03f607e816e90b703f442d485d81fa21723c6c0fd0f191e2607e87889137548c84993068a83119c2a048579a8a21dc5ef43e58e560f9241ed58523d120c603d953e905f13c44a7472b827a039a1f2c0e707ca20f2365c3050275141e0e086ca87cb20c41f284650e56341429b8323133613c42638cdd288e01ec3e287c921321efc08f810519ea4c1c21e8c1f1ea2397c182892b23ed0f963958d05064633ac67a955d0f9e22e491e80ad0f9620d43a18531086e0f24283847f07c91cae29b832312624b1c60f8cf5105e33ac232943d106221543958cdd087a3fc2417c0c9015a10dc41748558a3e11842a0483d864633fca348bae8a8313c42a0483980f6561a418d3371a0120be84394548ffb0eec2e3949c8fcf155473247ad8aaa40723c7c627015e22d445b8835106e283c1f346ad85da0704a6d40e7827e0c8c0738d770f5a060429e9131286a355c3228c3d01920b7c0018c8f28b21f143e487f10ffa1fe43f38d750d5a08b4158878e8fcf4b1c3689435187a51f41038cc916ae085498d47ad81ce0c8c0c080e71af208140738c3d0646000c64794590f8a1fc45ee81c1012a355a073c7ad01ce1f9ca1a83230ef6234a080c2dd02011f9e3d683230fce20f45ef880388aa234a3f3c20501cf1eb441780e706461f9c99b8d5a8f2f139c4ca40e781ce1e5c191946906462f443f3d533062d1e5e1918c3f1ab225dc5ef40e78a7a3fec37580c122760c8c304865b062617ac073842f0882112c2288d371a36117419b88150816525c9d340e781820c8ca3e81fd0fce039c6008d611821039e191947d03fa03043f3853d1ff60c8c36882070f2e25dc0648b8d17422c2410a80e68f2f320c6608bd113c62d32073c0792636039c3cb88028fcf0a54103868b10622ddc3f38b12906320c44bb8ba1285a2c22418ccc1285a2d32417c7ad064620e4417477b88821dea417c82f266e360a417c831088220ba428c4e7274920be295882f17a1213e22a844b1a8920e6191884f107a20e422a8bde909f0c8c42788550a56215c2178451105e2ddc17a885090af14ac191854910d61f1c9cd9459171921566228be512ee357a427c84f08aa21546bf8bdf0a5620ba42ac84f08a21104217829510aa31145bb8c270a5656442fa93a50d4a131c39f48559abe14ac17a8851273656449d287c50d4a131c84c92e30e71214629582df177a17d4b01886910d6426484d87750eb219144d6484faa660c5c2a4852b1abd20f641794690a5635fa41ccbe516ee15145ef48318a5612823f3d39b01562d923d6c3230fce1eb46be883110720c8c3d68d7d08aa3574294883d0a7a3fec89d80c10272570c14a86c1040207dc39f8b5b17c6465c26380ab020a249241cc4551b0256bc43587c727362f8a3d6c53d26fa1eb23f3c3231072361429587e69073081441c483daaea324241ccd8518860c8c46e8d5c90631eb4191482f89ba4e923f3cd7d11922f8a3d6cc4317c625dc6ae477b88aa3562380c4e10d564b7c97e46ed8cb210cc98243e98dd6226a191c77b155a0c8c18483e90dda296c57383230ef62ab438083e886472ba4191853115a91dee09e83e986462b842948ad486470fa45708323027a2ab43bd8ae906121bb637687d88ef70fa4570813d155a0b443bd8ae3255e192456a47a785de4254999477b86460fa45708a5b027a2ab416882ef0a4214dc3bd8ae50f3a204450b92af0f262b2432284650c6a50f43b08693098e1a949a3477ba482202c544432395ce0c8c556877b14b51e964ae907a8f2b0bb43ea477b87d22b8442f8ae90e031c0446f8ae28e0324c42928a7286470fa419140f381e601a408c452585be1492250c2df1445126621f86492aad0fa652d8499155a128457483e9159223b41928a73286a2b8a1f4c4a115d212645568a5b07d22b9ca4386ed85ca4ea454444a18942126652d83e915ce1264376881315d11bb61f48ae705c6449c30c95ad15c656cc56a449994b62b24a2b84398f8e21acb0143e988720fa4571443989322ba406092c70b82196c21c45258fea447221cd2ef1592) (q (ReplayFast.packedGroup 6 0x1ba622285291cf21ba443589730f8e139c50849f99076114249ecc5710c62e02222c4e715910f862738d6e85fb0f841e9401f89ba007c22282fd003e14fc05e893d0dda11a476d49b5863a02e2222c4450866112c55d493d803e14fc49e80bd0a9621ac3e3886921324c1c2348a33128f02b476d493d803e14fc23480bd128e3b6a25dc9f90975232ea2b8a5e803f0bf4a6e8a0f0866112c46584ef089224f453882f509ba50cc368831d003d232e50782fd089610cc4da893d119628ca507c2fd29ba02f4507852b0a9221ac3e38b13128e04a2589c52b0a9221ac3e3886921324c1c52dd55f1467515c52c4a0f8dda282618e8ec292e7299452d9610928f02b49f246ed815a02cc5324539a7462df2216ca65025e2bda1f0c61505910bf6a6e853905fa1dfc89885c1227a15cc1f08433089611244d88a3287c3537429f84dd05fa27cc05e85390efe1bdc89885c1227a0b8c3a586ed0cb626c431e848d1a0e10b4164856d292a465c2578ee120c20f8480e46ed8a720bf43bf91310b8244f42b982e30e96282423691cb0c2656e416492ab046a509479646e985ea1bb2131c19104c511462198a0e86570cac302444f88a2113a116c2d7045911264b98448893714a424d42f785ee251a024c1970091088e374822296130e649084b0380b647aa45ec7211179246e17f891a8f230bfc3c844138a62104a35ac5810d692ba626891bc95cf0da486c42ed85da0bbc53e49b18f020b9457084110a161d8c318848d10f2534249ec93d13612b96a2b8bac95c7139c9914ae185ca10443b24ad5949a29bc56a8a7c95b31e94431862709fe4b6a4eeccf11a2a2edc29589dc95ab14ac3d24ac997ae4bbc6b64ac185ca1b0c3b1408989ce14ac0444abd95b229c43258ade955b192c67b4a89aab61b041a643d187a25602096d553025929cea868ace94b7139c57d44db95f6136c57e4a358cb22a1a502d535140928ce56d8a9b10562a1a518d0331cbe0dec8274a2fa6ce280a486c90d0e6d28b618e8ff4945700dc1a14a2589de068c39c4a2188da5562501c9652ac2280a3dcc5b50f7118f632d863c943b03ec79b4a1b9ace4cdc6b44a158106284e19c83be9423354caae8d9681c7038c3e54a0194021302507c52926310d4e2db83528c7b0bf431e4a0da19217048d34a098cda4ffc9c14a0786aa16ec2604a05904e49d4129447788ee0ffa04fc09f2721181e2b0860694072594a9388e4940311dc38349ff8dca47da4fcc18d097927de0478f5093e7005c004935511c927c639f89ef877627bc1e1432b8de20caa4f7c0372b2927ae7fc8e3f032a3ed24f4cfa11fd2064c7d8440f8a12144c20749e18ac215a430049dba5261302479c8f323d1276602d921e93af3e74b0549d5863e1cf24e7c82b150108b610a822c939b0e3c1c18e42939355a48ee49bd8d7e26f4b0d49c7877600dc1e149c38a724df24dec75d227d26ee285946e93731b042f5873e936f0bac1768a68936b263c21984e715b526c6569843315bd26be2e385bb078526b62738d5293530bac1768c0e801b148c00649a3887e2a324cfd45918b9266e3668734933302b46774983a2ba260a4cbd04f0cea4142224c449087e10cc566444995b2112456340d99db2397406c8f0e88a311542288d1e932b18449b24993932631a43598d1093271ac43558c6a931f139c567483f851620fa4c4c52915bd261e285928693072be43598a8e9303086c142497f99fa032461249798f6e152a4b9c4550882112c69d496b9cbe46d47f849678e6a091439e4961a732258ca49900492bb13747fa494185de25024a7c4dd2091250617a8c0a927f20dcb02493d8882112c6a0492d860a24fa495cff51ed6046c71f492588ee12fa486c55d0d99240e72f8f1101b23b6a47dc64b1a7523d62208ff082ff0d6c0bf85cc91e3088413d48d9802e11e496e489780c249ca427ccf1266a317a3e6c0791d611dee29589c28dcb004400280fe8c9f01e458440ef802e03bc958462d8c9e213c6b9415789ba13846ba41218ef61b946b9409587ca04fc09081570f9a18b429084650a6e155c31a87612a120b941658323012a13dc9d68897014a2364177951691b323c45f24897881a102c1e6919f075a1a4c338820303ee0a8ca6447cd88ca148429b85570c6a1d84a8482b50e962d3c27886b70e621cb4349851904121f34ac2824723d2025c0de813b07ae0f3484547cd881a102c1e692a9233e0f5c0de462d8a42119429b85570c6a1d84a8482b9056a44bc3bf862d112e197c1898699069a15b427b8991080e102c1df83cf28ea020c05b40958a4218d43b086a52a120b941658baf19ea318c05581270f8a1f243f887f90f9a341411682b1012a236460f47cdaa120b2c5d780ab0a420b9463181270f8a1fc431a87610d4a24c48978c1f0c8a03248bf82ad21a1055e19181210f9a055a478cd830cfe324a3e6c3230caa1db20abcceb175e33d43e69457086e1f2c3d9931702ad225e96386090e4618c492747cd99d62ebc60f87cd19e920e60c1896a833b00bc2c5819c8e3f18bc271467fa7364b243e382ad27d904864a58120851b1ac438f4121827e0c8c090867f19fe33d468285371a020a3460f8305175e02ac221812909c222a43e480c30f7e55ec09d428d8c9214c40649307051a22fc15494488cff33fc33f832307ca) (ReplayFast.packedGroup 6 0x10ca00fc0890ae6007c41b80af01ca2b4c6a88bcf08aa4e6c05587cb0f6608049d78b4a81cb022441b80af01ca1124295842d0a9221ac3e3886921324e842228bc3107e3c2c5ce442d94ae0b6c51140e5906e02bc5e48acd274634ea044c01f015e20dc04480e5085a115422880fd227a14a4840886f10da1f943df879327422f2c5ce86e904022c12374c4e70ba601e4a54819b04b6048a216cacf089256bc43587c70859039669d85290dd1022641b80af01ca1dec07e852b08aa152443587c710d2426486186d1274202240d2844481cb02bc00f8acf131e14ac3b580e528a229cc5688a850e96053a3bdc52b0dd11d66566939b17911ba65668d4d10a22f22234d459150911460578bcf15a626b426d43e7a7421112044cbcb01122e72192c4dd08d102be05783e7064a11221f3c0af003e4e1c29f95310a7e02bc1f3846d017a11440618edb0166420c05684e714b2294c2a589f90ae911461f3853f08da02bc8cb92c7095e253a1f3c0af064b270c00f40afab561d642248325015e14fc09f877b07cd0c960578759003e11443748ab10f1e0c92374c3e70a56152443587c71196188cad98a3288a31d2c52f8a5314ca14ac2a4886910d642643e38833029e29447858a58829f259408b82f703f2584a057c7590f4a11440578ad92742515c27f852b0f96053c6ca44518eb21e94374845113ba216c5dc44518ef611423d2c90110c61e9429586ed15b22bf23d2c7a5064a2bd2431ca6310c62992374c7590a7e02f445b86e9015e2d22374c6e909ce584245bc0bd0a7e22dc47dc46d128d22de480897314c6218e295891086670b5419943e78dda13741f34837840a007a419d459149d1e3e294852b19f91d6600f87558a7e1a9e102813e8b630b3c50b82af0b611a0617f91648c7b209c85d41018c9a0402314c2f102da50ea234c44b015a0f9e4d9812909fe13f43e587c9106a21341f384850c3211a22d8d45701663b5a2b8c08f1ead038e35f955b285e0a54246868d0de21cda00fc01f01c62dcc53793a31855151618e8f0488d31a94adc4445a8b22e22219c3292c050f2e2958547065321ac3e3957c834b045c19440e5931e2b4c29595fc81c7007ca6e853f01c6112423680e5034a15cc6a8866d1a82193482941a5a9ba007c071844901ca03f4294854910d221ac437883b0f8e1ecc449842d12ee0324294853f08922f245e58bcf0c9a20c4340913d09ce25e421581a50b9e174c0fe806f068a2c14510842481fb11245638bc31a7a02ee05d95ae81cb0bd4072912a81c7007ca6e80fd01c615cc5698d4112ee2f3a071d4dd003e03f407183cb088a14a4219898e888b0f2c294854710d61f1c216843392ee2f345e58bcf0aea514432f89b1171110b6abe8a56879702f42168ac681c7007c07184e7131e34f44bb8bca81c7537400f80fd01c614ec17d80bd085a0324220831710d221ac436883b21361e4c4bb85290ce62f2c5e78935226218f4adb93ef0efe19142bd86a70da210ac21494a90b520f2c314442d978602ac50440e38e8614ec52b8ac715a6070416e8529226218f489e85470c8a15ec54c886910d60bc43f888050f8e426c10c80e281fb007c26e80fc834b345c55c93a3177503f617a852b2646196456393a51785039632c88fa81c7085cacc8759015202c430d80fd03c5007e07280e3089610cc00f92ef15b90396071844b08662962071c01f29ba038c0d2842d01ca02bc56c8c4f0c461114629857318ae56cc61c4445ab5e21ac419945b1871039621681a5003e537453d80e50ae611a2216c1a501c6007c5268b7b05b22dfa0d2c0e3003e53740d2842d088a15cc228936d025e3652228c57317e60b645fc4445a9ba007c071842d088a4db426d84e7025e364a222c42d088a2fd42b895ae888b111416c84e717dd1116228854a885b069448084450ae610b2222c44508d204bc57a446990c622dc41b95af0dd111165318a612b5e21ac84d86ab0ea9069629585450a9221ac84d81a52742216c5f841a595ea218c52f40e3803e5374071844508d215cc0d28c57127a1e3c5c04469803e038c222846909b6139c62985b1186d136e05d854a88d32dd45bf85291cf2114626d886a888b29ec52687a50a5229c20d2c01f01c61dac072852b2742216c5bf40e595aa29ea071c0e5003e0694a6e8573088a1144263853f017a1bb476d84690bea038c9b689771ae1038e5ed958b0a52032407140e585ea44ac00f81a529ba15cc228832d11ba0bec05e80e5015a030c0ef89651d66081c517445188a22bf453289890f49114629582f52256196452c87a515b91116a6e81a5003e152c435909b10d242642b984450a7e02f40568ee11db613bc234444588a214ac983844489b71f1caae445195fa218c532444594b24c5456e41a5803e537429d8451034a136c50784450192139c374ca6125de2be226dcfbb2091069622880bd003e136c37484450a5239e40648869034a25ca26dc54b12be030c26d80e492bf152c508854b10d2426498386ed12be25ca508c86b0f8e28cc0568ee088a314eca6e82fb098e152c434883b142244c43bf8645095e465c061845101c92846263854b003e284426dc86b0f8e21a484c8529260e557c26d40e590de1ecc43587c7146602b40724a1190d61f1c52d4a0f888a1ba42948e79226227e6434864513f1)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x29920f3c25f12ee23740f395ad1771079e18b88690fe22374064844112ee14a45f9864d14460aa415281e684bf097c14184e5a60e24fc46242838a524f0c57e425f91ba25dc29493c317f1051600a95ab04be0f8429581452b5a2aac26e93a5175905161f083d509ba0bd42958673264656943288657028a4f0c56e41458a56151c435909b0f8e4e944c482df0eae1a54295854710d6426c991874505be0a0c3ab81450b090f8667e95ad1ae2482cad68d7115be14fc0738bdb273656443e386a510d6139469093371ade0a542fa84ef0e7d097e12f82f507c21374401c52b26464e9455e43e184be137417a93230c962f5212fcadf1ad611544018d710a462f6c0e0939b04be1f1c30c886b2b6a0f842a5480390062b7a4fcc9f92736206457b49f98a4e2bf426893a493bb0f94194c4dd065250da4e6cb9511962e5a4ded0cb10310d2e6a486db197d07360e6834a936714a49e140cd83c6079c0a180cc936311542208c34935b2dfc9d18c3893571104643498f806245ea4c4d39b17b126169cd8bf692f311046634973887e2b724afc4c70e71236e21f8ade89cb139446d4955832a3bc249ec9471279116e15b845a928f251c4e6864e928f0df41c4838b1c8d250e72c92f706ee393249ed5a11cad24d6a5f959492433aac0c88dee8f07241c80040ed81da458a364c5c1069915264c686c88a4b120486840cd80a2152406644398a5e14921a5c34b05ca03043c1865f087123f630883d691f74eb415a94f7081615b43bf48cfabe24972146c4e105192336ac98f0a9187174c4d5479b854e1e6a3ccd30f118507ee9a6879903f5121e291862f20fa1d8419784868bbb18bc31b85dc801b18dc00648b7899e4a5a42dc3c90f191e0e3c189b083f70b5c0fd483385ae2c2c9064801a41a4c849a647a588e613344e5478fa69a4c84976478d8a5a4dfa3b7c2e50fb11d662ee943e8e171aec24643e98cbe0fa237fc0b32b1e515a37cc6230166515c97389208d03133450f464fa022410c1c28e588c5b0a8c34082a08aeb54b4a9588fc89330f142de83bc88d33f6476183dd1fe110e696387a50e15098613088010c5107860f09458843b537407ec015258e1b4407e821d0823149cae3810b106621a210ec01f0ede0f9c29f83230caa1e3c10e84dd025218b4b0740fd8556007c07e8cb71532149c26893a517390f9e155801f011e216c1918655069302f474d432d805e1ad207ec0150556007c3b780fd0692571c43587c720fe21ac3e3832d116d0d2e3c080c1258e197c37c85dd091a2b021a4c095065b1d3417283eb0aea0a1c96386130dfe17742088ac10b32535207ec01528fa007c29f84dd0c9d02be1a4834b0f19005600a82ab003e3524ae3886b0f8e55f45e74015887203f400a82ab003e02542688089197632844678a988113134417986e128650056196801509a203f43b7843905560c0405782e504360a2c04489bd128644a2057c2ab2b8e21a4435887521321f1c40b80af1b6a0bbc640931f18f5005607e843905560f9cae3886910d642643e384690dae00548618ce888d341fc67743e799da51046a6432d81fa10e4155801f1a8a33ac24c8d3681fb007c155843901fa0cb4ae3886910d642643e392f92afa2e72196cd45196e0bcc26e93230c9234da07ec8cd0ede10e4171874b0a560aac3ac80fd2b8e21ac3e383e70d7e0cb4a1743e788d211541f340fd85561d64ae3886910d642643e388fb0dae430c07e48fb959e4e6c5e54759ab8e21ac3e38758919b007c155852b09ba0c8c9d28bc48edf0aac00f88fb07c910e600f82ab08721dbc6a4852b119a580a465c52b2785111641987c48873232c21c82ab003e14fcae3886b0f8e24d4222821d011124d621c82ab11f7571c43587c7288e23ea488ca9901562e7247dcbcd27362b42465c4392b8e21ac3e388692132134429382ab11962b4c9d28bce9197218c268852705562b3c9d28bca916f2eac9cd8aa890c7261498e485bab8e21ac3e3844488730aac00f8d4919d6007c155852b0a7e216c6a3843928b231f410e80e690b714ac273854710d61f1c191865502511116abe8444906f214ca18483390a642c212ec7c504ba1f223d2c0c10cb650d496383090e9a1a84164814d292a1e92292c10b0dc242c212ec84d12a9087617d82e3040e1afc14a942f29120974346868f0a12087410f87370e7e281424684f30b8e0efc959916304a5112e17286bf285e0a2c10d86310c5609742718524864b1b4c49642ab864a0aac41980bd089614fc47d4833889602f40568fbb1db51e96a5091968ad74ffc33585c50ad51e3e00f853f0caa02f426e86e989ea3b82155c6e90a4e13442a3886910d61f1c425847302560aac094477b838e1a023b7c52709a21dba1c8c39107d51ba600f832284530ac411443d9820a42c2196c3eb0516183c85194d4864b5374196801f07b21bb422586e9064a0f92374c52713650f6600f83232b8e21ac3e3945714c90aae24182ab27d10cb6196852b09a2151c435884b0f8e1344239812927720f64241464f89ea15c2196c01f0a7e0c8c22580bd0caa3b6c2368323065a21bc3d9886b0f8e112c10380e928ae193a2a4c7890f551146a8086d7194d10ce39e827f04fa17dc2f194e8885b0bbc1758cbe81cb01e44bc401f803e5372057d45918bd02266798bab0a56) (ReplayFast.packedGroup 6 0x14ac62840bb843a537405480650a7e02bc2b9853d0aee039c29380bb278629ea05dc53f015e15cc29e857701ce13447fd86d11122048443488530a4e482c858810b182902be05d80af03fa03f40d241fd89ce134462041a5815e2934194832281fb02bc090886b0f8e03f49cd8b7c8243152c22a95c7187d03f6434886b21321f1c9cd8b8110c62dda057c0af01fa29f41e58a4c81fb02bc07e852b18a22e0422a939b0f9e315443a95ae81fb4e942a38b8116f607f44348455034a288c84c86d104ed02ee07e853d0aee02ec53b8a7b149a126c53840bb817626c446940af89ce02ba05dcc4f18a602ec5bf40a9815214f403294dd0242299c5ff821d0a5211042bb84a1180d048629f821d0eae07340909337015f29e429c8c3681530194ad580a9015e302400a852b2b5a4f0c60340af815e00520fecb8116fa150c5b640afab5a02bc090c9ad14f503364658a7c815f26cc46583e081530194ad58a6b16de4e8c60e40a7815a02ac5c4406580ca14f405395ab015202bc5408a8f043a15dc99b8a908163126c54340af80ca087429e80a7015253742bb80af17264cdc5ca40afa746322499b8c8a8153019429e80a72b5604845278a8111a20f9c0e082db0ae622447fd8577064629fc06086d11522149c26895c705e2042c322874310d221ac3c287f110a61f1c84d8219042e127cacc93ef015202c430d8625015e0332090c0a72b5601940fe853d0a7e0f9c105848b0a4e134412588911ff6030436886450241092e9d28b848417082c409891518c5082e0738573170a319ca348c6a83fb029c032853d06121d3429f89150c120304a3e855d0abe19148c9813f0da2048629f83e70aee039c29384d12b8e21a49d28b8b1706042c24e40bb88aa02ea032c065014e04845498a8f05ea28d457141218242061e5cb93a31919048629588dd024105869d28b9482432e2c4288c8881f311544d54065ab56029c0fe806501f2023c1718015169e449c00585230c3218bc3b286a5030e17a426e820b05320584125812115262a1c54682f52655048629f88c50a4e0482125c4dd0a9621ac3e3957d15d22e320c3c53f089e11bc7a840f9814e0194ad581fd01f20a6410540f9814e01940c3842901f2092c0d083ab088a25721d5c53f089e11bc2b591011461092e0538065030e10a40c7866d0e2206f412584450e7a1b441d584dd20c6412482d95a50cf232721d5c3ab073e132626e901d20b63e949449036888b14fc222424b8a7e113c2378fbd20a6077c4ec8f1081f314fc8be81ab01f2092c222c4c709de11140738527118a1324549424b8e7e092c79b44458a7e131c277854b01ce21a443590990f8e426c22282f5260e200c4e6444593f22e5a07cc53f08de03e42b5442980ca14fc2fd82a9889e56fa0c3c20b00cb56ac05381fd00ca56b400a416189de2752032d5ab014e07f4032831d000a081c15484290a060622032c065014e56ac0fe82fb063a061c0988207063a31240b082a901724d9cad3899d1b8e184a0c3c0a72b5607f410380a702c20aa40c3808d010a17d402f801c830f029c154816100ca0054ad581fd05f602e42228515026a146c0c3899d0c270c6c44480150f6e118c1df83370d9a1cdc139859509c6184c34947b7923215ae5418c7111ba31e20c3c503030d146e2f193cf030e56144ce845d0d2253da222c13b0a0653a2032d5ab014e07f4032831d13ea56ac05381fd040e1112281c5690aba1b34a894445ab56029c0fe82fb14060aa4214c41124f602342fa801c882302e496989ea80cb56ac05381fd082204c418e95ab014e07f417d82071892058415480b926ce552cad38065031226744864411ab56029c0fe831d2b56029c0fe82fb040e14ec09d811512ca029c5178161010a02e4154ca391632237459041fd9502318446e8c6c83cb11544544145888a04aa080c2db15e626f409540a7828a537410e92c70a7a15dc08081fd0f6e1d34170830901824ffc30982c9042604042b5952909161914105818f103a115420884dd0a9621a443787f110761ecc48985290192146c154883103ca10a4215807100ea029c0a185032206459c41293110f11104626e845509b507f620881fd020214f42bb87b789ba238c16d85010a52513a280cadb266e2b72208c0c10cb60b843a6821b050e081c17b8185082107f617081010a7a15dc18e8fbb22ea081c0fe80c111ea1374489850104261eda489cbd7266e2f62280c1c1274a0b6c9cd80ab0a021f2ca8a87ed05e2074c59281510039238e530933714c515ae2b5861305ed23169d28912903b207446289771ad12316469885d8882286a40ecbef266e2fc23dbc3090e9a0b240c286130823465c0a680070b39040610e853f0ae614f47fd80c1103a50bc36888910eae14fc07387b708222a8c54f8a5102022a6a3dbc53f01ce149c26887b702164e949e18ba68f6f571c41b8868893b1104064849c8eaf0c2406085730a7a3fec18986eb22760a5410386091372196c7dd91750d82281440a84f28caf1964556465188a22172326c3650e79161636d8aa489930bd42c2864b09924c8a2c2c32914bd146e22080c90f6e238a272c64d19f90aa622080c927390a0e36b86e11541024e28d809284bf1b6c66b41e797ae150c5cf4145ab56051400a825f03ce139455b95ad15ee420443587c72afa)) (q (ReplayFast.packedGroup 6 0x15742af800c826b41f433441019caa125c73940fd87e20fdc34940f3aa5a15d4a95896d2bed006e00d821c81cb0dd481a40cd92f22a8a00fc50b2651006e11380150eaa006c00f961d003e24541f28527258e089c00a80c10da213440fb8547232e21a408288368037089c00a853f0202007c29f8227002a0c1400d828b043604fc170915b0c7607c412792d501f90226396825280a741c481e84971f05006e00f801b052a5372016c0351f1d006e113801501ca007cb0e8227002a14fc09f801b005a030c09881f303da053c02981a30e72033426384f307ca0ecc04440cd8a7e085c39c4053803e089c00a83050d821c8439680cd0982014c1f240cd85c221c41b082c9046e26d2016c01b0a7e04fc170801f2c3a089c00a8305005a04ec6b1850907ca03340798135058607fc0f291d5000a46c49418252826b5414a6740f38b72256497592510cd21ce41d983ad20f900b600d853f027e0b8400f8227002a0c1401680f303e20b0c0ff81e500d24752079c01b003e4bac86680f3144a2632079d13f2c3d00b600d801f0e5a257200dc227002a007cb0e801b018603540f9814f003a19740f3401b844e0054182853f027e0b8400f961d01e6358c016873724a20694a67801b043e2032016c01f2c3a00b2066c6a502ad00b6352815707c9006e11380150a7e07fc16180cd005a086400d814681e714fc09f82e1003e089c00a830501e61cfc39b84af04f226342ce82c3043e54440ff40f38a7e04fc170801f026a09e439e8243131a03cc2ce42438a7e085e27782a8826b007c3888227026a0234915805d243249d419c84ef003a1cf425c84c8826b007c36086a5026a14fcb0e8227002a27ac121913f0576086410b801b12f656dc4ee8b0e842f0c144728217049613bc39e84b9096a47741e04243931a090c125c9eb0a7e0864adf4243867213bc1e084b90e79053e0a78219a2ae2912105d3fd04a507c63ae859c83cb17a497585bf03fd055eae3886b10964e3a0a7c14f02ae4e8c4698b0e82af2d440f28b068113149c0448ff08203080409f40fd84360b840f89612811307f4462808904862a6a00fc01f0916137429f84f5145a04fa072c20129b9014e26e8f7f206e125c833402da89629243e3939b28962c3a00fd4dd003e089c1028014803f14fc016801f064602f432a81570dd100b6a6e853f005a055c27a8a2c805b53740168053044e0054061820104160392029c965044e00541828d6329ba0404016820100a64b1c25784dd04164122029c53f09ba014c27d808d0c0a3c548248e6520b60374562405389ba0d9c10580e50a96374c824886b01fa12b425787c70a5240cc82b80530842107c2d9905324ce0d4486790cd24c21a5c41486c5209e218482a87130556282c371420b8416217457a933715e5040601694dd044e0054217810101860804072c4dd0432152c43587c701ca55f4471421989ba152c43587c7029e4e6ca238b0e820300b4a6e8227002a08041828d63020213745164101822a2594217853f098e13ec257928107664b1c18e8327043227ac8ea94b311ee2be40808a608433152c43587c72a3e0a620a7c8d3149100b6a6e82e1044e0054291802d04321d949b582010d861aec317834d0262053c1258a0706aa0ca61e189c71891053ea6e802d0432089c00a874b0a460b843b281310d864dac31786bb069a080429d814f102614fc26384fb06aa0ca41d583ad24aa131428b840904de3d421d5c227002a0864263874b029e0c7411380150402148c170876510261d2c18281f303da0b2411b89e9064f583c14c42198a46204c3a582e10a7e1d949b586c30c5e2b8410c84fb0497113c4a74219844e005410083051ac6045417083550432528c9309563063a07fc161863d0496167210cc367044e005410083051ac604140a781dd098e12a41fb83f3063a0c9c1dc926104320ca60fe852b118a151c43580fd0f8e10fcabe8a5e8433240c10c4327898e0efc0378ff103fa14ac2a394c110d9090e21f8a9e805b089c00a94dd0e96053c291881305c214ec29f842f005a090c237876526d61b0c35d862f07de0d3428e835508e213746ec854b1e2a40dc07e841f0a52499a121c227002a0c140168d6329ba1d2c29182e109520fbc893402d8a7e089c00a846f06ce0354a6e874b029e148c409853b07aa090c26e936b0c5e0fe41fe813115c240747708f7f064e168c1aa802d20b640dc904940c864f281c1ce8a010979090e29f8227002a11bc217874b029e148c40982e10a76131c1d983a7076a152c43587c70eca4dac1f783fd267a1874100829903ce0914121804483cf07cc4f540fd90d61f1c07e957d03cd0aae4c28afa853304ac16d8b0d15fe150c58841798fba05e213bcf15206e1064824424b8672126210cd0331e223b6c1939052842f071c8c2420b887e115428041fd83fa2bdc5f993a31ad507f622a88da834b15842ae870e82430c747b540fdaafa2f6a073d295069903364f5801d299a42ea05dc45d20f902be87984ba815356b410e406585ca542200ac065002a02a41558bfc815302a40328015180a02bc604852b14ce11549d08b6a815f019400a8a6701523014a6e853d0aee301ca348b6a802b537405480650176005405780e72c3a033453d40e7815e587426e80e710d61f1c9cd944b16fd039e2a5854708aa) (ReplayFast.packedGroup 6 0xc3a20fc41f1562239c99b8af3083e2ac429c854315ee1bbcb0a8a9e8a87107ca918ab0897714843f1443f89d2552220fc13d0a71106e903806b245e523a207c2970e790fbe21f841f1a090be667e931d19e90aa6154881885c313c4230814885bb000c27242d585a620b2162c4cf1ead090e355951a846f476416442298ca61e6c44f420186ea0e047f291d31fb1075e42c83f881730a2412140a5845208140b08201045212e405c84f509ca0c74052925e81730814052831d03ae0b8411b80b903d508de162874b0ea23704a8c824e83d70c7479b40b98172124c25c84e5040a14e418e80a503d650bcb0e86bf0a5202f4af894d52362495c059947305ee475449041eb83ae16ca05cc4e50972081429c80b908e20b7420d40b9863a0be417084b9040a14e42e98711014a0b5411b81eb0972495c05c42d589ca1d8cafc8529017a233c0598ebc83af139410285390c32183c310847105c6449a052c31d040a058405292e126b208140eb84e50a72183c310847105c61da20ebd2f5014b0fbc0018471040a14e427282d524fa4b540a8862105ba4fbc45688b521321fb40eb81d525f602940df852905ee102c207854b085e22c432284991e164de41f043ef8006054417082d5040a14e4272912728e614a216ad4091e6d08a62a18547040212ec00183ef05aa054c05581270f961f243f687f90451187660991ce81d350a407442018402081c09e81610a8d186e0fe851c8c2b1574a7946139f6e3d9424b8fca826b441409a460f92024dc429484e50c4614e2304c41908b117a600180ff266e124a2d9c9fb01fd167630f89fa8b0b172c91c45778e960b941f583010a6e25349208521043615bc2b3860f0c2a1c14ab9851d211611ec13f898100220a240c441e585fe1c0c0f244f389e6252c09e8c66802b00544834575802a1e822b9c01512110cd600a83348ad700548594563802a56f2067c015019d152e00a8a9c8a8f005453a4543802a2de229fc0151895116600a84588a730054575452b802a2aba294c0151595117e00a845e8a4f005462d4523802a32e228dc015195d145600a8cce8a0b00546684503802a337a280c015171d13ee00a8c7e89eb005454544f3802a3252277c015192d139e00a8c9889cb005452e44dd802a2e8a26dc01517d5134600a8bd2899700545e344c9802a2c6a25dc015162912e600a8a428943005459f449f802a2d8222bc01508ad127600a8d64893700546614499802a2b5a249c01515d911c600a8aee88ab00546a54449802a32121f8c0151b210f8600a8af0879700546964325802a34aa18bc015157d0c1e00a8c74856700545df4283815a33c213ad49d06ae0eea11cc06b00ba0efa069c0d30da5088625e9237097d087619e92b7006e37c20fec74f0ea20d320d1c1a3258d079e05580ad160904e609c81e3860e4b1209cc13926f5074ea1a89f4830f132c4ab4181927a0fc40c0864f070240620c0c38d2a8105d600a86430f0505ce35586b1163d058600a818081ff00544934003802a000a075c28301d5033600a8cd2818b188430f8baa8153195c07f401b9b4e227c45090990fee4d243b94015803602a446580148153005429594dd019a03140b980a909ba05820b9d4dd019a03140548a90802b031400a81871525033626e80cd0a56151c43587c710d242640628175274a074c0b98b8a82eb55f45274173892604aa066c015018a2a4c64e845509ba136c5cb40c589ba03340b98015018a14a44598d7082e7033410e801528b21f1c435854b29ba56b40fe40f782e61b4c07b892c81ff30843248c1c81f301eca9240cd8a56031646a8546816303c407f4015a9ba05d400d80c5002a02c407c88d3019902c600d80c5002a2a3452780b11521074e00d8c8727462e42066c01b172a4e8c64540c58a7a03142bb821c818b0334062417384420c92062c0c5002a22cc0b983e117e905ce27389e508aa05ca062c53d044e005429f80c50aee112423689f6818b005406680c514c22be4579849b15b5031690b80c515e905d6409821c82e7364c0ba8d68819b15cc4be83e4818b05cc2b1401581520314a1a857307ca25f400a40c5803602a4a1a80150182191496386d105ae25f41f2913d28b21f1c3e7908d10d622e406281e7042a033418b83cb1ad9033653c8af914c20bc43a182b2818b00543cb94510ac614a40668add17b2031461c417188ba118c2064155815a2eaa075c58515f5031e13a8238818b0bc410a82d7273602ac0e087c50f964bc43f887ed0a0a1d1c3a4917f03c6074c06180c5018e050c0b8919702aa0414075446f8c6e18bc43c441f883e344c36d8caa88a3042c0f0444f86264b1a222c65709c911064a08c2505e232aa0a7c027029d10fe3b5865088530b6c37f441f891611421fcc52f26890fc6263894687df005460143e785a219fa1f0caf9274635b2114c22903a50f2e99a8c88876b02cc52843ab8a461c8c5a7871f0ec10c9e5728ce885771bb456942998b8e473207cc0f905310aae059821510650aa69a788ac8533268c54341fb842a07ea14ac1c90c2d092e36c871c8493228cace4243843651120ccce3f03323e6a11bc2492475086634481fe842f4f5c34941f1815a24420f3cba515424e8c66241e5830626020b9c45512e5055e16d8be8829f012c0c890a502e5051e013815a801b))) (q (q (ReplayFast.packedGroup 6 0x18e492086ef03b22fec536813916e1076649888c908d5059635582290e3504e616680ab024e245c3e582af181a05943f681d9027218640e6c6bd249d062628d813d193e2e6ca3d8a9682db0abc0ab416b99c64cdc672406385de018a0b2c2eb05de32ca07dc161062d0216042808d00c20eea05fc003001501a60058069266e0b72034c67302c1002e09f84e5017e002c2498069242e13d2034c31d00d211c4ad6874901df02f476140bf80d202fc1f082050a8e05ac26d40bf80d2002c0e685e880d3002c31e806901de03ec4098529258e05948d880bf093211b421a8ff0817f18f42498293048243d425c8281104e174c7d480bf1cd1059631e84931e6e0a4c25c82810ba63d6a07dc0ef001617a2077c00b092613d4077921708e103be034863d102614a4047849908da10d47a8406982da152c1f083f10c7a01a445f9333014901a600584930f8e212c84d92fd08e201a43a582fb0016124c17b828701de1a9485a832312ca2544a6281f904c903be143821b05c61d2c17d96170eba093c89f80fb2c2649c42e481890ea21c140b2856f02f603ba0c4c96504e627ca0b6c3e107e2002c24986d905e61dcc0b5c8bf0f8e55f4272415385be1f4a034d45909e9002e00580a502a601a431e84e50a5651f40b583e08017054c0b6847128fa0f841f880690c7a139416d800b0f4e14aa005d47d07c2192c17a81c10e8a0c0416d828f025e04ac29487c500161fc440286f3111905b6272806901c618f20a9c06909ca152c0a984f5027e085431e84990df214a40b683e1055211c417186a92bf105b631e84990df214a440984710c420d8a0b5d1190931054e034863d09ca038c238813f2c3a158c09780a481c718844fd4069827e0bec0b586d101c601a410384f5051e139425c815328b208ac3e482130ff209fc9b181050d4a257c0f04069851e0bec102844b107e447c9488471040e0c8ca23806903121f24a89884d1b89038e272826107c219cc071854b093208142a382070cb212e4314944b0fe505ae052820709ca09841f082f503820bec1f8874505b612e40b6854b051e132c3bb849d117e23040b5878521be084c3c3827b07b20c8a265c4e504c2132c1f0416d83820fc40b684d084c350d4060853d0612245409f947d0a8e19143bf8323040e152c368810b04c212e226dd3070931134624e84cb8cb2126224ec2f50f321dda24dc06724990fc6298849885bb038c09f42cf81420b2207fc0ad0e92132a071c63d01c6141407f84e708e20b3ca1a80c1093a191416e40c7818e0b2216ec5050a7e0bc406482d705ba049c3e287f122fe136a16ec0ab09b50b3e07f84e708e202941f882f3059e085416b84db0156070439d40e38c7a126c001854b039a0f8417982dd2afa1f1484c885308720c8c0718573093214c43bb86590149126e31e95ad0d661344291852709ba09343e587b3093639dc05244d18c7a1accad687550a02132c12680ad0f961f2441a87f9045a1a94adc8619290a13423aac63d2b5a1d24a3f46b38a9613d427289e3040e12e232ac6d311e2008231ec161061d18be16194f484e707e413940e58c5e18f407286551c9d097e36b825e82e705cc3598b668c1f183c1bf83731ed91d462b088e08d671d4c0b986b316391d3e26790888e9302ac0598528857702ac15d4747815628fa38fc3dd21fe177c22f471d9d02046c6f4470f8b16056a0aac0ab02a91ba699b8ab48cef19dc79c8f4707063d1233bc6771ea60dac79f467786ee1ba2222c445132e19dc33c906a8e07046c1c78f1a8dff11344a946e986da3cf2371c6e30dd241341b490208dd30dcc1b690148dc740c4805837f20751b06321808f13063cd235fcfcf1fb60dbc71943118bee0232167c7450e860fc2031c2cf00c60c4231bc63711dd1aee29984ed02911a5e27883c28cff19fc6fe8efb03223bd233fc67f1bf2064c6fb467f832e255232bc6110819195631e83731cc1194672f84191c01193e7d08fb9111e389a31ec62f01ca0e241b88e5081cb0e341c580e48c773fc47fc838d1c7d18be4a192f7071e0de4816460986ea1822312cff703263eca16ac3a3237102a616a80a91a1d095612a821b0541188e1ba94d288ab11544b089631129187e4a58b2c8c1f3ddc7b983691edd16ce7048e0d06fe38422a1cfd51fd60f7475f4539a3a601ac9d5445592c211541c083691ca11156723837520111116839906d0cf6414a16ac0a9088a3092121c24319da04f422a424388aa090c16a8d4f0a72353492084f3122a36246a845398a72217c6a8453985aa353c1218455227a32ec415841f09e50b5616a93371a990b5616a8d8f09e50b5683f87c7101e090c41f907b1975090e29c8d5105de090c16a8d4e8487090c6a6830f08aa490427988df179114e61218d4d1a8a0b4422a86ef0fa632ea121cd4508aa510426b8d5106124b1c36882430f4a353c3b784f2883f0c243b741d783ae4c72199d3010d564552187c3330a862bdc2978539027a2ac4168841f15e61b5c187441f8a72107c57a813d1562150c57b82ef2482202c27945438a72107c57a833306121dbc279854315e651f454f84cf08a1150e20f8af50a720c243b784f30f4a0cce29c841f15ea0c8c09e8ab120fe1f243fc854315ee0c243b78915227a297c2798af306662a7a2a1c539027a217c558430f85de) (ReplayFast.packedGroup 6 0x20ac35889cb0f8a1f24758886509fa11d486890990ff221343c9855500e201e408682ad0eea1dcc1178489051a3d443dd85ad0b1619e4961422381f6252c1268503039e073427084bb0d4a093c0c482f30445093e29082e521d21d2c4b291d907d508b64a580fb0a0613847ab808f097609147fa4215a1d6023a0e7c24d01f6252c55387450a0613b4920803d0d7631744cf8ce1085e0b5c3e287cb0f922ea466d88a92132224c3fc80ab0a621924061896503120bcc116861d042a1ddc35295150da2073c33e8734849b03ec4a58ba919ca093499b81cc849b252c07d92ef19b22a9c281801328d2338207dc13d01f5091ea59821281f702fc07d830705ae51643e587ed0566029410383170ee21282120d26b25fd08ae3e9809484530b443e942238db255bc9ad95771141084e111906f042641e2111c2230e261c648334223a0e21c5482d42138e2e41920ffcf5d1ebe1c4c7ad41d989da00f44cd41cd9586076469981cd19c60bbc8488bc083b30c949218ac303b234bc1848325275231dc3b78d3128d22f020ecc325126230a40e6879519c5073609e832482ff336466e94e119b501160229241007a04f4047817f19c2317466c8aa705ae093405687cb0fda02f45d48e890dfe222c2aa82b10a4a3a3a0bfd241011e217c0bf813911d2084c05e8e868393490462e803d248213cc83f87c521322864638417f8796252c09e8ce68283133ca61812a81ff142c28840a78a66256a03ac0a727f1011619d8fbf039900f63a98673008a0b7409e87530ce6011416e9241011e00f4927863103d203fc14d85f700ea13c419d81410aaa06d42d9817f1e760e3479f417f870e0e047a64141817a084c74d40758ea619cc02282dd007a493c315863103d2490407f829b0bee1cd418f8075067653c4515846701cf26bca5f40758ea619cc02282dd007a493c318862b248203fc14d85f70e6a0c7c04785210eca0b2c03a846713a501d604a930b0cee01d445b403d808a1d4c33982dd248203fc14d819f0ea619cc02282dd01fe1cc4920808f0d6e1af414d85f7031e00f40a0848d0d26119423391b50676072409880e682831d4c339804505ba00f407f87250a421cc4920808f0d6e1af414d85f7031e1d2c38885670b9a14dca1e8557017a119c19d814102fe0764043800707a6147425981ff0426137c7ab41ff9d123a3c7408e911d323a141c1922c83b31d4c33982dd0a4214dc2b3874b11b21a742e6808f031e07240988133096614741e980a105921d7c073c0e703fe0762073c0bd04263a2474a8e911d0a39d40738e9283ff07fc1c783851e7d072604781c903b21c0c0ffce11070638220eccf531c1e0e1c79e41c9817a023c10981878e3a3a3a0a0d109001e00444b740ff8ea619cc02282dd248203de0478f3681cf161c0a040d383060822022c0e70c5618d4a0180f7027a03fc148820901fe039c225829126b203dc31a80bd011e0c0429b85210c6218ac271803d0d1e155c27887c3236a3efc02280d304da07cc09d40d385720c0422d80d303fd03fe07b80e70c6a02f4225808f027a18c431584e30ce61cf439b84f109da1adc7df848d0b4603fc0c7868f1e5a3a1c798916f1e51058e4ab8a8081ff025439b86a50e7a131c047808d01fe38540b189571505058e03e818681ff023405e808f1d0e381c03d821281ef039c31a80fe81cf00f407b95ad01ce1a4c232813e81ef03dc0b190e881ef03dc0ec81e10d7a0d34271803d03921a4c05e844b056e0ad415c82e3011e04fc1118291282a08240c181ff08b6119c19d91b5008a034a111c34d09c6156c13e817d041103de07b81638a4208a207bd36b027e00f487482b5056e4dac2af81c90d26112c233833b01ee080c148855508661bd4ae28095011e02f433b8213099e3a3a07bc55f06760ae430b85130a2e0f440b18555041202f4111823d236a011407b422384120ae415a82b70e7a088c0f9813104f5088e0ff82790275061e0c38a388393076401e85eb0d22178c2fb834d0446082409f81c90a42493c30b872d0a26155a111c5eb0bc607641a6803d26d656e41028319051e1434396872108660b0c30b41d98d6e088c285876081cf178c2f5803d03d2542435b82b901cd00f601e81d904531d4c33982dd01ff112c047800b017a03fc74d41d9ab5a04fa093c935293900f6345852124a600f4341872d249d00f601e8687249d01d60c4810b012900f6278868b0d76490429086bd0d6e07643918731247e1a1c047937121d20adc15a8075024e025401e81a122a609f437188671452183c24b8f4706fe3ce201ec45522fa467419d81bd007a23f4206412783b21a1c11440758a421a1c87482b5056e1a94263807522fa467c8ce833b007a103430883d704fa38740de8b2328ca2c5a03ac5210d0e43a41659371247e01d483e840b07ae091c104958523d206f203ad371011e08a40c78095042602f40938e931d1a3a647458e911d121f2424b83db15ce1efc08f8075157108a69b8820884271d1c9e941e1ab72493c09f41d98d7a108a09cc35f0c7204e40ee81d908ca08320ecc1d90dde0624178924110162e1c50b8c6e83b30d7c5d486ef03120d7c9208c5d0a42436c11686a5249e1d9415b82b5225e44b496286850dd6338431b812f19b104e61af8139183224c44648ce11752336c37c8cd88273)) (q (ReplayFast.packedGroup 6 0x12ec05f42618ede02fa127c0cd2ae5093692080be845f00141904225831e10420cec1930339088e0fe87ae843346e4ad480f8840f02541af83e4840b0df40224201885613fc21341cf89be01120e6c97521d1072604a936b07c9071e373892483370bf428e4189a4960624278864c831313c439f83c101ca1184a11407b80f601120c0c0ab015a2dca0bfc5cb00da15920bac2bb179d05ce61981892afe39ea0b0c6251f2d04769d6910682073d2c78c811b1c1903e60c083c5008903ae1ef94e681ab0f8c09440cd8a4202fa052c3470089000622b857510860004a0c40038006140422480cd09ce0584055813f040e132403c908501920292066c1610006112428080ab027e56b427d8207086e460c264407d81d60c8a038d219189204ea034c64302e63cd200ac015019a01a429b853d00f901a6066801500d2100c319863500e2011423180f9060a561406a90f90276263c346813881f30c142b485e52966561406a813b04064afc8f581f303da09bc8bd82a104a6002470e82e7044a05cc6e182c8819b01a41fb840500e2011429d80cd0bca0d54101817e819b18cc07c845c802b01a431a813d002901a6102810300d201c40228463060a033429b80d50276126c48e8692819b040c034819b00fb002c03e80cc80d3040c0388045023a118c2fc8069027e147c27594b902ea2c2420383cf016d05d6038804509d6147c23181c7078a567c1fa84b080d304f4ad680158016000c034851509de0054a32411d80e20114081835708c647ac0ba811d0d4e071e1aa853b0a3e13ac43f94b9078a24b419b83f50966186a08ec17500e20114081853b08c60e841cb89bb097e041433981c7027a002c16e8069023a127a0e3c53b287a04fa0bac103138614eca10943d0ce605d20cdc53d0626198a081c103040601c40228463033624c48ba94992975066e1018205020601c402284630ce61c241508095060a035409f8537027609bc69c94b503ee066c7998f2d1e56125c0e38f610ad63d9a0e3c497082e3da20cdd0771fc63fbc7cc8ffd1fae105c2b54103840605fc03880450206118c33981c7067200e41de84eb00160b740018753053e066a0e3c0450bca19cc18281c90262045426991d5038e08620e4c0450a7624b423c84bd09d605d600582dd00061d4c14f81748337190c00a8f3482ff01c402281030a76118c33980e50272284c27583f50802002c16e875300060a7c32180151b8612a499e892c820714ec182803124562c0c09d40f983fa507a06ad4a1131a02da067c47708b901f6001829c80e30d9c1028203011a0a84067807106ce01f406a910d04060814150808d0c7501c6101820505420d9c0468071019f1194a8e800a80e301c471f82011fe101c6081862300e23f6a03ec20500fa02541b383050406023415080cf06ce135403d8dfb1c6a13e429b8465027638cca50898d016e0622067c07d06ce0c1400589310a6e119438480eb02763fbc71e92d106ea3f8a03ec20504060a8407c800b126201f451d8a41147a291c9b98a4a80fb002c232830506ce080c046853b1ac604540ee807d1bf638cc0678adb0832107471893c71c71033e03e8e33020a0d9c33983d5087e17540bf87c11c6e37bc3f28689253602440cd8e391c62014420b80ce81f3080c10282a101f105fe6ce83670baa13a471b8e35253612948ee817e8313037406d8dee81f30d9c10180f882ff1afc9cb8e2f06ea3f320b5c07d008903961e180e5008901ae035924c819b0334a6c41658a863ad41ed8eb882730efc22a804481e703cc022410d8662011207dc4e102c901c61c683751fbd011607d894b00e2339c0868cdd008a24540b5410d929603ec086804502d504364a580fb19b614b40228ce505be140c0388ce70dde062408592c70da20512022c10d129603ec281817f18ba04e402281cc8273252c07d80710392339a086c94b01f6140c0388ce7021a04e40e6817f18ba072641587a5031244f466e410d81f6252c263850300e2339c2aa817f18ba267c3e4884d039211cc66e84ed227a04340e641c9929603ec0bf8c5d0a0601c46738a2713961a940e69327169e121c15a85d7258905fe4a580fb0a0601c420f8ce68037135c36b852f003501c607d894b0392339416f822300e2337429785030a6e1d1409587cf039e3384a1e817e845b1aacaa641c981f6252c0388cdd039206245d482db0fa5072607d894b175203ec4a5850300e233740e481cd0f4a31743a582e507d6086c26783010a6e2a9c9cd87c50f92214c3df83f921120414595813b0512511404e85770299072607d894b00e2337426785030a42088c29b8aa7248201140a481c9011e255c5d486a501561d841fe8e8e844703ec4a5807119ba2a9c28184c70aa213dc111804503920b5c228895728b22ea40c486a50f961f24055830107561d8499387ed0f7e186415b874f26a62cac9ba8c18844703ec4a5850300e213dc2a88555098e3374239852f0e8a3394a2387c50f92214c403884d08720f1c9c786c7090606243528c5d065e073c1458ce10446336420385950d1a1cda111c0fb129601c466e94471752073c67087cb0fda1ecc263852f154e1d1412e93170a0e2cac1018c18839f03ec4a58aa728d22ea2086c82b031101c64a580fb0a0609342458aa7039e0734270822d044631744cf808f05ae) (ReplayFast.packedGroup 6 0x4fa272d0f1027d138e299813e89bf13b409f44dd89d604fa26dc4f1027d135629a813e89a714dc09f446588ca04fa230c461027d13462ab813e899b154c09f44cb8aa204fa264c54f027d12f6290813e8977147c09f44b9840a3f3222bc457027d12a609f877d0c161d62252c54d027d128609f85c50a3e15e432b834c893f105c2d78368893b04fc28f85b914aa41f43354135827e147c2dc81348933365c3708cd4816302c428e44939eae3854246c11b1e391226030924c827b04f409f43c18aaa04fa079c3c101e5121e8ac81c488ef24dc4948d9e88eb04fc072842f02f511c67b5848f1fc911be30282bf0bf911b637a941a87570a3415782ad1fb238fc7fc919f23760eaa1b4c369063d119e02891b288c704a4990868088bf11cc26789c488b311e4b03445786f211543d6830720b51156143831720450de61bc8e6488a70b3415482051c81114630282bf21a50e361ec838c827b155409c400b801604f44a58aa8889719e42d28325226a0d1a224d1b123ed110682d95a9206d0ba6530835f14a6110453194a7260222e440b86530da20ba436f8a6485d3002c96282e90f6911061af8a5306660c8c530907f0f8e203c3ce8a65227a29444158447149d0cce199835f14a50cce530844114c6529c19944418882293c530800b05ca1124528894d28822992224ca610882293c2238a65118e4cea223c30904c111063d28a60887f02b40558bc2887b00f4841443b95a202cc53144399ff23f641498fe4883f40747fa9037052606ec82d437b86f6407420f8e648867019c09c42cf827206f440a92b283370b3c0cd44319432192445d442b84120c1488581ed0275109e3a6853d0a39108e54a8aa514d2226c54d44018b021f5c8878821110645142268346853f147c91441b99f9e3f6c0dc829e871b0e3480b42bf857e06dc2008ff0853f0a7c71942bf857e06dc2f9859108463f6418b8e3e884706dc2f987ef0aaa3fd21bdc37b05660c5c806441f853e40da15fc5f1057d0dae2da836a86a701641a94415882a403c72182b32009105620a8317053e40aa20ace4d051e395a208c4b1261510062f784010b2217cc2ae830f08221054919807b1c9510562c885f303720f62208c5f3051a0b8c2f8858d0bde100418782f71ace163c2ae841105c60bdc91981b7082a13cc3588e3a882b093c6b486ab1c7510460db81b91c61101e1718e6c880b252c5d5434b8dae0d2a200c5f305d617c417a8adb266e17cc175800b0be60bd4175858d0b1e493c56e425584aa0a8a1fec3eb1c7e3fc415782831fca474c7fc43f99f4626021fad0171cbe0c1c82743f187ea0fc417182dd1c6d0fd67e78e33060e3fa21f8ce2f05063f4a1f5ce3f1fb20b8c7f840898e6602221f1c6a5017d0f86032950903d218d43c088fa87b30f6414682af1c950f6672a82e320190f5e1eb901b050e407a1ebc307062e4162167c2cf0a39059604789931e6903ae2a180eb02c90f46144864287972ebc1998bb4878b0e5419e43c3a0b60a0c82443bf877e407482482e31cc90efe1df9017059a392a1dfc205062e397a1d5c1b304a5091e8868247220d0e4603d8122871f3fa47e782931fb505ee1bb817b05660aec82d438d9cbe0a7c819438b8d324dba0bdce55206640f42aa8287206d031e17380c682bb086c48d817b07221d7404191fd02b90e26278943c870f0e8c1d08e1c870b105c20c8f028707119c09fc003027d0e0632d816e80d3023c03441a383461a5a1bfcb330d562cd21bec3050a6e10521bdce4b051e39521bcce6905fa392a1bbce651cd20ac472a437586ea3b74767828f1d910dd61ba8ec705263b321bac2b105fa3b121b9c70b017d0dc603091ea86df22041a3436d81fe581a1b5c05504b622721b4c84106610d9e0028340869f119c1a74085810a03e21b1cf37284603e2001c00306bf04f40054003827a000a0f5d27d248a502c3fd40038006089c04781ea84a30944ab494d086af073c0b58eb086a313c449c434f89d64eda155c2db267d07ee34c86c8825f07ec5549487001604bc10384cd069e0b940b141fb801604bc10381fb05ca2a043c78a5283f7002c18487d8825f002c89e8a9503f61484388812f258e1a6423781cd0d86273a097caa9258e002c89e8a9503f614843888699025e07343618a810556294a097c6990dfa002c3af848d13be294c187812f14d507ee00585210a6a1d8405f876515020ad43bf8a5303f6025489e846f152a0aac55441fb801614843b28a530a6a0ad43bf80bf15021d8440081fb01662a542ee8aa8869f1a9435886ab150202fc55a407f86ce01fa1a3c3670bb50cc61b38458864b0d9c22f432186ce0d4218fc367069d01de1b38558808b01dc0224317870a0112183c38700890bf61c1804485f7111c02242f7887a011217ac43b00890bc6218804485df13a402242eb88a60112171c38100890b761bf804480e701cc02242cd87160112161c4d500890aee1bd804485670de402242b186ee0112157c37500890ab61b9804485530dc4022429f86de0112149c36d00890a3e1b58044851b0da40224287871e0112141c38d00890a061c4804484ff174402241758dda05d2000c373000109f6180865484f70a0c55a419d86e6067213cc37f0e3d09ce06e860883af0bbc0eb426f982e1102066c0cd15c1099625a8876817f)))) (q (q (q (ReplayFast.packedGroup 6 0xbec67c933704ba33ea21ac00310be0b64674803d19f64bbc5d6432786be2aaa12ec74505b210bc01e834f02920254263852f086a33a412e8326886b14bc3a294411a7a0974a83437386e6149a185c4bd06cd0b66001894b0a690b4e044814884570b4c18780030a6a226411542d3800614d41158435089a2b7436e9476845708ac00185348457090c00584431a7e0b4c185857905b251f448a822b19690b66121800b088634fc99b82d88af3090c29a800b088634fc1698d410fea548a21ac435086e0c3a2b3c5a70bb2456402a44df8782413a26dc4d302750a4e23989e7025102261e080890e66136c26f82930af2159c8278e5f060e0d7480b456788220d7416a441185c60b7473442d59c960a0c81142938782022439984db236a0f5a0d9c3d722a60a4a044c3c109be136c16a95a90822161c04489ff0acd022616a858709b602340d984490111161e26f84db05aa56a4208838c85ab104426d83f109be0b5426d8411052515e626f82d48aef3dec16e8f828ae70f0481945679e5a3ca41468f2a8aa30bc46a082fb15bd10462a884db078210442abcff11ff20ab47f24551a3763cda258c5b92385126623d91dc8823137c26d835c880f155c7ba42518eba09421adc3cd079e0d341ad802086cf138c26e84d083af291c51e81d714950a4e1498367051a0b7481e4293a02e0a4c82743fd85420ff21ebc4070ace0f5c1578e68880f413c81982bb1cbd0f5e1568566871f02341fe433f867e0e3a1b3d017201a0ab48114293852640ca19fc33f051a0b747ef433f9fa60ab47e6433d897a264212fc25f0931052e3a6877d0a3a4ef44ca816f066e139a015c1430056052c7298e5b055a399a0a5c14b05060abc81c414ba0960aec8174143878200ac736903f05664182015c02b1cda052c18b81428297101c828414387824182065c3dd0aa100ae19e802b0286032c8809025067e0d9c954814a86cf44047e283672b92462c7c0907700aa1f6c887835d09c6128c8ee92a91eb23b8c7d392b5004a15ec2ae815b220e089c3724367a2023f1425d9059059a412c1f6811d20ee0d9c96881c909223e021b3c5b509c614742598f8104b601543ef88610b3e3d649509068867f0114812433d938240920a1cddd1b92164443840cb8056392473380458b220d9c886402b808a39240158e6b2542384a015c02b1cc60a0472d8da1019641dc08e85c7220e001419e411d89760fb420840cb8056398c1408e5b1b42173c4e084bb07da440471580cb0916138c954851d029612cc0398e188197072496884911c3100ae4e0835d255238842c184ad1c3212ac83b84a309be138c2458da10b9e47746f99101005638ac0a580550fb6443c0ad822700e639ac853811c80e71c4c0a14045808a0a0c1e09050808b0f5c143807b00e601141419045019644047e0833f0f163d5219fc4e309160a1c14190451bae05ac03d84bb07da119428e84b1061e12cc83b827f1efa0dac34a8f552542417a065d0af1f8216ac968833f0ece48fc7be83fb1e26417476f81df0122032a1aed10906ba15741b343d78506173c1eb83c120250f1601b83c48ad7000c04a4567a07a0a0c72a45658546260415043f985460fe415042a98552412473282af206d0aa615482cd056640ca154ce550552397a0bcc40d079a19a20a1c69506d5041e79d82fd1e99032e065810702f1032e0a187890f56032a2b1d1b10205156682d901d05ba412222ac5b908dd0de61bc845520b60c1c80e45579ee20a347bd45539ea20a0c7ad4215897a08522a5cfa3053914ce2a585328a7f105429484b9811a06ec25c42f78d460cec9fd833d0aba505c07242f185ee0bc400545298a7e14a2229c4d309a1102625d84090a26134220ac41508a610542a98e45051a393a2aacb550dc22c922a9c415055e0b8c803454b8a963fcc1478fd28a970d14149854a8a6714cc7ef4295869a146414a45339f9a0bf47ee432b8c0a0cac29989da8aa3036c0054541816e02f404d851e8a7f1504140853e8a8315041548205201115062a090108a9f0bf481e454d81562eca2a5cfd105623f322a3c293051e416a2a1c2b120451506147902c8a7f14a415882fd200914f60af82bf037914ee19285df1b0d12d627184b5117a094c9598537222d0b6669e8d6d05b2359a17ac2f505ee0c3a29bc4bb217d14d629a800b0486110c67445358a6a0c3c21a8aaa8a6b113421b8cf68a5706f410190f2897314ac29a82a9097114d67e7828f1fb514ce2c795c30e7114ae7ee8fe7051a3f42294c459201e401c156901888b3116481582932085116614682dd206904fe22c813e853f0a7c09f4527a1da04fa1a8c351027d0df61be813e86db0db409f41eb83d604fa1c4c389027d0d3e1a7813e8347068c09f4525ac0e04fa0bdc17b027d148e3f3813e82ff05fc09f41d983b204fa009c013027d06260c4813e8a431fec09f451fa48a04fa28dd327027d145e49c813e840f081c09f40ff81fe04fa28ad3b7027d029e053813e85c30b8409f4149829204fa0f1c1e3027d0fa61f4813e8a231eb409f450b905e04fa283c541027d141642a813e8a0727b409f4501927604fa27fc741027d070e0e1813e89fb1f6409f44fb8c7204fa27cd1ab027d13d65b1813e89e351e409f44efa87a04fa276d43f027d13ae9b8813e89d345cc09f44e7a30e) (ReplayFast.packedGroup 6 0x3c02038d4b100e102be082929680eb13744444071a2ea01d426a9435061201c409d935513ea2872038c131000650d4104807109ba031c03a820701b2020408980af01a10366963826500e2132c2138383000650d4104818d0d26137422780c700ea197c32d80d907a6001ca50913f1f1a0b3c1d7865d248e03ac2028f3303a23a1a06cd2c700e20e0c00194350412063426e844f018e01d41038043053e0f842738a1504fa0ebc06840d59206036c06e8df481a350d41c1817301b226dc3ea40c780e213741c180030d261354a1a874d0412561405e92c7089e471c50a9197016e099429b407580e213741c180030d26197c32d943509aa1d3403a92c7089e082405e81b5102a04e434f91dc80eb01c40019435008601d415084ed04e20c0c26e84d50276132c9aa935d029501d61c181b500e2137410384c700061a4c32f865b286a010c057807509761034273832f072a0cdc9638309102a05bc36886a101260b2c06380d10fa62e9c4858b9881a3117c06c80ab08c5031e14987d3174a02ac55040af80e213741c186930cbe196c0f092c7089e15b409c4075870601c426e80030d26197c32d84d5286a1d3403a830309da0a2413482e721524d74265819a80eb06d426e84d500860e0c26592c7089e52ac09c8223254e0d0a038c383000650d402192c7061201c489e89f300ea0a844e981b522c603941b2849280eb000ca1a82090706000c26a83090d2650d403889f3227a03fc05792c70dee196c43c850109f6191402180bd00ea537c4f783650276030c76180bd01d6002c20281550d5a060203ac4d50da20c2427d874d01a2031c0b29495232e041405e80d50f3e01d476140d58d82023c05e81f11d0d03460af820b0a7901c61c186930cbe081ca5f844f01ca525c91284cf1fe9010e1c180890bea010c26a8501122a0fa4283947d297e049c06884ff0d261de418981a300e206d428540d1a97e4454a4e404380860e0c04480ff06024f04068850b09fe0a4413880d481a302241c1804309a613bc07f93c10bea0344145857881a303842fa8089008600f44eb829101a103862fa80890706010c26984ef01fe4f042ae812681ab17d4044838309a604ec14c832881a30e0c04480ff0bea00f426983012782134406894bf138e15a4379888909fe0b0436640d189d20212021c04301a203841af80d5025a2a544978aa4825b00f409688ff156904b6009800b05be515431387c7101e532c52940d58086034401e80d529f22a8a06ac38301c2034401e80430026002c09487c90f7e1f142fa8089025a2bf456e87450a620f2440380d508fa0cbc092806f01f104b607080d10086004c005835f02521f1c40787c50e861d6cb0a8ab7155614c41e4880708fe0352070c0d1008600f400183e501b224bc1148aa481b32a540a98ab481a3010c0c3800b000605d41da80b305e61f52021c5f501120e0c06880d9008603e4249838306ce143c271808f22c614d411e8003052e10aa021c03d0086034406c801301c1040e119808e81c301bc00183051ac6030c08180e10f621f1c096410382aa02b421687d481b3061c2fa80890706010c06c87fd034a00f4a638661042d03662fa8089070613fc39e80d90b36077ca5f84e909a2144caca81df09fe166c04485f50e7a08d435c8003020508d622e829483bf17d401e83830cc21a4c9eb818789a60e2206cc5f5007a02241c180f90776527403084890d2621f49eb83890a261392068c0430bea02241c180d1131a134c27780d909fe5654101808481b3069406c87fc81a317d4044838301a20d944e380e5040648aa081c20305350346044838301fe45c41aa84ff0bea506c001830504060a6c544823f013b08d48ad40438bea00f4044838301a213fc04e859b0006010c06c801302061b34a0393e30d25040e044840f0411010e1c18089013a034427f859b01ce029c02140e793ea039a06cc98d01cd010e01e83e5011217d41c180d1013a061c072800304de43cc27f859b03be0ce4a5c94bf0082010c06c856902061244366840f0aaa10dc3ea8b2c83bf02241c180d109fe02742cd80e6830f13fc2cd8383011200dc073c4e908a502761c18089013a000c07340d1813a02241c1800301a2039e4e9820881a3034437885f50706039c2af85971291039e0688013070617d4001808914560d0c07294b900820d94196818681a317d40448383034a1ff426984ef1456039c1a1409d81120e0c22984bb017a000c10480890bea0e0c25d89f10006142c284850f013a0d8c030865d073243cc0c7832d1d72000c196867301a21a1c73d8ec11d5610740ef825d18750cb6137832c81a309bc07580d1065b1f540aa40d19d7a3aac7518eb50b560cb204ec00301120e0c2fa89f10a161cf41b180610cba0e6401e87110ce648849aa809701ae04dc0c793fd013a031c113858d1e6201dc44190e7221e034474190ff1e3d03468a780d08b1b3fa47d08077229e160c93b44918cfe387c327849101ba036c6f54587817a3b6a2bcc73d0de6049a2a1c543206d153e01b93248a8f150c81b854f2019150e2a385428aa3055400580b38166294a110c4e30441150e2a1901c8a6b004ca11850a83cf079c51b443582b6444c1a340d99d32036406d80df1bfd0bc62a882f104b90c9e8209057055e39ca12ec85f086a0c9c00184d319d2)) (q (ReplayFast.packedGroup 6 0x171c18086d30ac903c604580430006063c0b3821901c2050419b8151072a070c362833908ba171c1ac80f1002e11ec07a40f1831e38740a0802101e203d626983fe81e30a8407a80f108b609520b3c08b02a20384273950f0032139428983a30a2d05460c78371011607940b3815108c2063c104820f01f20cdc20185190d25083e0c781670412022c0f28071008605440708461072a13744448e1d02820a8415182ff0436019410785a10a321a4c10d84bb07ee11742e3883922be03aa107c8890d8a52cc3a890f904720a12103cab715662ad435586d7049107960b381d5831e08420b3c18f06e2022c0a880e102ce1374444898a82cf0384045851702fe26d20a8c08b08c212ec1b083970742054205dc4bb069a02ec2ff415186ce269a0a0c16708ed03860c7927d01c103ae269851c81c3063c04581e501c211840758359028249d407c4141831e15741aa82070b8e118496a8151068a4f2436782310476000c04484c70c32063c150820f025a019410483e50c5a20e429681bf020a0754aa980790281075617481d528221fa20eac66703aa0b7c55a420f817e1852103d2bf09cd03ae045818f08c20794075834d0b32139c10384dd2b0a43e2103c275042d03ae25d80ea83cb118425d85bd072e164c1a680eb879a41f4a05852081c3022c07083a309ba22244f5403b88c200ec27340e1831e496c230818f01f20cdc19c92bf26c253dc28b408b81c208cc0759101031e022c4f5403b80761502075c31d04660384114818f011603ac10783c107e103ae0c782330116038411480eb01120de2075c18f0466022c070822901d613dc1bc40eb831e0a8408b8233031e0a8c150808b01c208a4880823501d6081c0f289d1128908d60c782a12202462c180856484670384880818f011a0062107c18f011a08a40708378840f0bfc2b240eb81f2054c0c7820e81c308a40c795a90b7a138c103859301c2054c237815301d5081e30182070c010386114910d000a0044ad4929b220212ec0c794010a3e03841ad858f000608cc8d883f9071d08a60c782352b52138c1144235a552063c10c9101003108ce985918b09c61342114d1d3040e22aa10cc0612469085e8f580f884170bbc1c84207811213ba0fdc1cf1e9507c61de8414828f13741b6407f8b06051a025c5ab0096071425b807e83bf12ec0fe90f9069a00441e6954483b30784293838a83a70fb49af851c838f114422a948e834b16f423741a3869632f43708d52825b000c09681a319fa071c03881d9155601ec2638eb105960b7ca848cfa825b07640ef8071038e04b4388815301824b1c2e0865b231606940f483e103f615b42c7883d027106960e381df00e24b1c8c586d1025a50d4263871102a613dc89e84af1352465c0d282d103a6488c03d896b114e0ab472a41df83b2068c0968adf03be4cdc6b841df834604b40328bdb07ce32320ecc1d90346077c5ed947b15bd077ea1a81d9025a1c440f881df05d220245ba41f1958e10fc3b641df91da51ec53841d98346054c67e8ce900e22eb455580bd01560bec76d41a382a607640d1825d087e161a0d1c1a303b3000c42f8aaa8347068ca8482cb038e076426e84c700f63ac20d1c003025a217c0d141d9800604b404a81d91556068c3d28c61175a02fc9cd86a52a850766a20812c838f071c270812c838f04b40a981c700e2077c19781d9040e14540f88d710d5623aca23420783b204b40a98207041609741f284d72091082e0a984d30291081e0e380711abe04b40ec84d7038e01c46a081df065e2b7c056829283e3054c12e904883bf071c0388153025a134c277814909c2412480e825d1ae257fc6a041c782a6071c27184ef05ee14fc0a981c709c613bc17b8515025a0efc388806125ca091a0e3c153038e56a40ef84b90829077e0e384d309de1a8a0e3c4d302a613bc0a582f7237214a2096c1c70027004c09680430112054c17b81d989a613ba096c0430112054c0f84013808602240a984e3122a004c17b82f103be04b4103814b011a48cc972855d081e0762103c153221a0d8494d856283bf010c044815303bd07c610c81df8a520c4420a41c7838e000c67c41c782a60b4442f8d6f018201c40e7835716a6071c89e83810a06356c27b82bf08b2117a0e3d07f0f8e203c16894cb198906963da8adc83474cdc67d419b81ce157c8f780710ce106362698516830f24ac0c38037031a0d045849223233a13041d4919712ca1cfc303418d858615aa0c3c187051e0bf47f2806123ee0d8479841879e5247dc03092310a6505be0a9846a82bf02942204153870611940a9807b02be073c351800b021a14420afc3c10706054c0378457070611940a983c100de10bc4e0817a82a711941c186910d1e054c47991b5078206349fd816f03c2149c0c3815f06e9061e9d6923282df06341c1846511e605bc9728061048e073c8418eba82df05bc0c3418d8706119439e873f25ca05bc2a781878706150a0a9c3c107061a44232815306f1060621d80ab087602b45e6416f8706073a0afc383011a11940af41658aa251040ba415f887a0bbc20f415393820dda0a5c2f701f104b62b489fd038d049ead4837a81d702240c7808d01d6480426c40eb8112063c22b80890e5e0cac94d837a81c3022427c40d9a7ae4f8c38240d1883a3bfa063c4170842) (ReplayFast.packedGroup 6 0x10bc0008f71009a075402280251eea0394028812d082e10647c38eef145615740fb819a804b3e0c028804d00023dc41cc8e1b03aa3dfc022842f0ce6124c0209423031601b47c48e9f0afe1c6406f802500ee012c4428f65108a05fc19284d107be44547c24051808a0b62026c04500023dc40268f8305060ab41408e1b1eea0f147bf404d808a00047b888491382386c1578f74808b00047b8804d00a201147ba82af1c3657a40cac1bb1ed50116028804d000201147b84051809a00047b88f8305060ab470d92111ee901360008f7103aa0632000c04d00020cbc21782e3080e0d8470d404d832a386c000819d07423dd40ef8f8701120144197842f009a106477781358d1207dc24e404d83be3e1c026805107aa0004197842f025a04d424e81e3035a3d8c6c3881b103e452c422831f04e616dc77781f31ec906b60ef8f870ef200042c981ad22a1077e026805107aa000420b85af093e4fd406f88251d3e439ca5b8d871ec506760ca8e1b00a2034c1ea8001065e10bc28b81f109f208bc0bf891d1eca3bbc06e826325963d8a0cac05100020ee40c640cb9b0e46b418f405185b2079400080cb00a2016c2fc88271e39032e0f2820503be3dfa028ceef074a3dd420c812d05b1000602880011dde032c10440019f0601440f280010b0a3d942d5806105b234743398e9f0cba45bc0c98f62800301440f28f831eea16a416c8673025a000420b84191d3e3e1c777916f031e07dc9104051885e15dc7c1832f00a2065474f840b0a42037c06d8513079e386c7778517284e0e8c02d80d71ec63dd40f9819d1ec9065678e80398072566c05b4051832a01440004195885e15dc06983d51f060cbc74f852121fe09e41e7881f0cf221147c38331032a46c478e420f80b610ca0cad24d1eea10648ed8eee80a33e0c33c8f870cf63e142178577017a0f540699585280a49348e38f651eea3bbc2db805108320da2000c001032a083c005830f07b63e140968d1d1dde10743438f86841f00040ca8f830b0210bc2bb83d50a763d8c06983d51f06083c77783351eea018424491eb1f0e063c225420f83562c0a0cac42f0aee3e0c70d81e500520f548a285df0649000621785771f060cbc10783d501a6000470d813900520374777849b1f0e169435a8889032900062178577041e063410783d51f0610bc2bb83a31eea000420b84191f0e3bbc02d91c6841f10bc2bb81e5042e0e8c16c812d1eea1064107421783ca00c42178577065e0eec03092251ed5083e68e8eee83cb386c0f28209817a3a7a0f2c0df07ba002a0efc42f03be0f147b88577231e3daa0efc42f1eea101c15688491f0506560ca8f6483ab0ebc70d8f1d074e3dec1ca8f75075a3e0c02081df03aa037c06e8e9f23363bba0efc041094a0e9c7bd8dbb03be037c4e48e9e83bf0f541ca8f75075a3e0c2d483a71ef6077c7c2857d0cf61e8c1928f63108e221c1a3818f13423daa0efc041094a36ecab483fe83ab4acc1a18f630b2e1e8c33d8f84834f386c1e08f7f034e0a1a0c5c18b03aa173c07c8f7f1c363dec141803900da077c7b281e501a6100c8d8808f21f63e1492689671f1619ec3498717099e35ea0f2cf7f1c360a0c8cd942312563bbc7c480dd0e3215fc0258027007e3d8a0efc17f0a2e23e20eace1b1ef60a0c26e81d511123d920eacf7b05060e547b8802909ba00e403685cf1b7616ac26584a5236223e4ab483d50a3a1ad4926860d0889062e70d818b050e070e1e08f7e831711841cd83931efe3dc42408f8912560914120406d832e06547b18f6b1eca01b40c541a78736069c1c98f71073e386c4958f7f091a12048f08f88834f3dfc0d38b091ee20bf41b08f82834f3dfc70d8317050e3dc47c1817782ee124a0c1c03726a1059e4df938e8283025427a83e4827b46243f0835281773fc41d58fe4805b00b40b3408b85860252016c0bb005a022c09e8140803f45c4a97801e8283054c154413d81760632069c461028102ee016808b017604f41e08003031e49f40b884d3066e13740c7818301a607d486284a1034e004424c40d383aa060c05d8089005a063c34980d3054206620c1c0bb005a00620b8c0bb005a022c1eb40d38006034c22e40bb8006063c0b380bb01c2138c0a98089011605c48e8952f0b761a3400f838f098a045c150417182ce063c05d808b005a054c1c641678006075205dc153075a02ea016c18f005a0546001820881c3022427b40bb808617942f680ba805b063c07a84bb011a0d9c016818f011a03d4269830501c2000c1be813b00ba486491592750672102c0a881d508ba060c00e415187721022070c4d3031e0234070818f00b649d40f9801d005b063c016818d011900b618e818f005a022415182a104360bfc04684dd075e03d4108943508ba1c14457840a805b063c0a88089031e0a842ae82a3043601bc10880650d8a00b416584c71d61054604482a1094a0bfc43d414189760d9a07ac461011903861dc85168117022c0708395031903c618a90ab29050386045815101e2038407a8141070e0c740ea414189ca144c28b40f588c212ec1b3888881e30544045846101e20e5c1d0840881e305440458167066e03d41aa85cb01e103d625d834d079a05c2078c08b0086000c0c781670432038470e82a1066e054419c8461097603c4a7b922903be))) (q (q (ReplayFast.packedGroup 6 0x29e0428089014e0244023c4e309761344023802508ae12cc952409188d6052a042c0850e5e02440a081b723e20b0c2e780891cca05ac0af8a4081230d7c04840a78112054c0254091a3e20224025816f011247c40258153061e06dc4f0842f122a173c0168a4b148210c451e4085a3e2022403d81cf1cc902060418081004101de126857080e711cc267848280db55a4292406187962eda015d14b0cde16dc015405787ea104416a4051825a01447ed80c71fd901461c280d11fc1013e2c18434807f04b467b402b8056483a019c6511ca900a6000802f206e015c0128029076240740198277025a0b641ea851709f2144c26a84b109ca418cae585af0196491a019c02f206e009401483b1203a0db4000856b092e1254269851709a20b6468e84bd00e2010c0968ee108260f74491402b82160c82014c029005e016c01289c7244a00ac1b68dc708e202541f281411e6e0c6c18c84eb0e1a08da015c025005e271c014805b244a3fd2014c02f004a0eec1b6800100a200ac027802904ee40dc09685a905b20f541b4857501b619ec770840320c100a6000802f06da00941dd80510066018418e8095091e3edc2d5810b09ae3d2401f92470b06064c014406186da11c42b5402b8056151404a4051805e000482d8f17207a123c20c812d064602541f282d901b613ac2018ee4806700bc9328024805f01447fa8025073201447ec839f1fe20e947fc80611e6e209c0c78033004619749138f9b1f6a16ac0178581099e023c19182270802056a028c02300a20c74267809480a300941cc839f13a601844138f56804700941cf806107320e9406980a700a2209c042927523d63d6c0118f3710463d447a08f231d363c9c16c83dd0b56064c33986b480a3009404180511fea0184912405189c200940418061074a01449128ff880a3063c012839f06ce12f405380d300c20e640289049203a0b6433980771106439c87f8055817a3b82028c025010601449128f3680a3020c0c788f900a248947ec40518b0201440e280770b5619cc1158ff110463ef2028c88321ce120402890551fe21c94989405185b243fc0218ec326263baa014c4872321009601291b500a2013401480251e6e00cc44b843880a301341e08025011a06ec0c38ff4809b0094046804d037600a47f883611fca0a347ec404d804a023402681b51fe101360148025011a013416e81b51fb10136012808d036a3fe2022cf4105ba3d6a014c025011a06d40128b0900520ea42ab4029804a4fec0128037010e017c046818f24462c241e091c907aa0fec0148045091613c41a0857b039e418481b8f151f86416c7708fa50b5202440ac81d1016a1f44337914b08ce0d4a022c4cd0992009458483c1239200040e48047058640dc24b906703a63d5a015cf15091e3c22014c3a9004b00941e08025000200a42e783d70056011472f82dd1c96173c1eb808909ee4aa424584ab1ce6440488380191c5a429c0398e70808b00041838283202e462c82b804528264152022c283060e405c9548fa1032e022427b848b220201cc7de402b8052173c1eb80250002157401583070506405c95a85528057173c1eb85c70b96170c2b480471cbe39bc7168e7305ba19e4725802b1ce215fc389856702e2444400c402b8aba15a404493ad0d8a13dc19d84bd0a4e0fcc2534029800200a472f8e69008a16f401586a307b101160148e69004a022472f804507b246ec8e881b71e6d01160128089005239a42378e5f025a095c700841d0d1239ba015ce5f0ad216fc2dc85bd0b7600b47168e6f1caa0c9c12d8417092e04f2014c0250056413c01491bb1ea100a6012838d2316415c8808fbd221a405c014800102d63d4402a83eb0dca1f6c0d88227221e1c3c7d0402b804a00ac0228089071a06942de82e3009a095c783841d0d12409a026c38d011204b40d24045855e00948dd80891e6e3d240db91d280570b8c16a802b0f16154a015c2e305aa0094044800109ee0f5c02384e30956128c8ee92a920e20ffc7728fa9220201140154025804a012e15483bf00960134028904f059a39a2028c2870502397a026c2a9077e012c1e18e64809756a427184d109761a8a022cfc70b1207443dc4025804a0de40008493254201040e7837902a6011c732906520b60aec0b5807b206e0c3c9ee81430cea418c4d2846b247e3f0c08e848b00e6419a012c025068a05dc1bd40258002012c0128045000a0e72025d0372b52122c0a981a50e223994000892b02d61ca4397906720ca1a54880836b1f8501160a9950306f6069409384e3092624ac3949569097d009608d8e54800300047bd8153004a11840228f8300963dd41ce81a506c200140448e1b1efe0c5ca818f70809700047bd802508c2012c70d82b30385012e0228f8300023dec012819501e901160008f7b038600047bd802508c20bf415882871ee23dd45848e1a804b3c740128e1b006646bc0128e1b036a3daa012c04500de124c0128f8300023dec03781a71eea01140798f7f02a6508c7c4804b1ec6065c439892b110219bc0908211033e0834af28f64809701140128f8300023dec03781a709e203ca012c0011ef6054c01283b708d5011600083c11ef500960008f7b02a611ac1d9892b036e04841084001808a0b640008f71009a00941cb8f75025a105c3448f86804b) (ReplayFast.packedGroup 6 0x6f41ae800f0aba0404025400fa552004c8838257001e00148d88965233a152c472405782a6015a08ec15307ad04060708025095a0402089c28902b904061e081b281f706e419f40f7897605e202cc21f04a100ae02c802a81eb14ac00a40f3897a0732028c15300a103c62308a1481cb12ec4b440dd89ba076a045c003011501fe0cb807e81b700548f640c78d364ab2059c5ef0029029e2f3801480eb0054108406b81121cf2034d5c90049018e07d82a50ca5017e1018014809b145c0124043888619247a7403d8bf2005200dc2d7044e51643e788b9109e00f404a81670d4a006c0f0403da8b21f243fc803d19de12f400d81e121d21a9415b8bab28ca4d8c6508b2d05221e1a01ec2d7044e1e94026401b8c32010c01d875f00360c2427e401b99e61864021803b0d4a00f467782d7044e006c026c095011e13844328f57020a1374012403d89a60b5c044803d05a6090c217945902ce51943e28095194220ec48a8965022e33cc06191f319d20d143248200808727ec678403b8c32002c05f8c5f1756055401d939b0f961fb41868b2d0406002c5d5939b0f96224c0218cf30016090c30c8be719d1010e00581e1018218643228bab00764e6ca1a87cb19d2090c44994808077186401acc1b1756002c0e0815502ad00ce67981750fd630c2016c8a5090a0f8c2794029836a084200ec10103a900660d1872a802b000c019804d01a60254021801d002a554c4a5837f02cd0056019804d01a6010c00e80152aa6252c0304015809a00740218151286a017c00a8d13266e345200ac745002a00cc02680d3012a054c01d802d0ad20544014804305460a8417f812d273602ac3e280350f1a5614a3a83c721f204e40f58d39003209b426d405f89a600cc01d82d109de131c3e6403b89a600cc02680d3012a13bc263815100860074a1a82e91296081a01ac02d0ad20bfc09681531db600d477481ef03ee1a1c0fa82c7230a136c2058019006e1b4a01ac41d082e39fc8e68ed08067054402680290086005415182a105fe007410d812d286a054c05e805f006600ec174803500c63ba47728edb1d5210740c98e7f03e63aca031c00b030205d403180b2807700a40a980330d26186400e803b030203c40aa403b82a600a40198151002a013402182a305420bfc10d801d00be02f40968ee91dca3b6c754841d086e39fc30f81f303263aca019c15100520054026804305460a8417f821b003a017c05e812d02a607bc0fb81f512ca136c04a91e5020a01ac0898033098e01a4081862d047e00ec091806f0032047201dc1ff007501a66e892591ba9017e0a9823b058e456ca9091a8803b05440268043002a0a8417f82a30e96149c03280bf05ca18ac3bd83d30c5a07b4269834f097a1d2c84584da802b005400e806f009a00a40a9819913d649f407c8075027100560a89435002a28f442f8a4a802b00740378151009a03dc02181531fe245b406e80bd002a3c1410d81f311ad007600e8e3f09a600d40a89475025a054c7f88ec301b6079c78284ef03ee029c06a4035929628f200ece3f02a200a4182815300be1a4c0fb85e109b648ac01a801c80bf01342698d2927fa00a407b8043025a054c966868704a6017c4f48161082e01a4053818d0292130a034cf951fbe064c7d7405f82a20c140a9805f03e6136c0288889009a137408b91f5006500ee3de87bf0f8e204418a94e4806700a4026815322360392014c02900762474271804d074217b42f2804302a2054c26881310a1a261c01982a10df61a3414a4033809a00a41d080330077013401483a1031a02f402680290742054402183a502a60c1426d853912ca063415083970196031a014c689005100ce0988068805300cc01d8131005201a679b9257125500a60198153007604c40268147012a054418285ed0bca07f40a981ed0206124c2678028807701340198151060a010c09681dd02a646341d681ed03e61a3401d8069044e035415082c704b203d409084171f3e3edc0798e548243397c7de90511f4216240a740f59cde3f247d580f38286053a06acfe51fe2105c7ff4069809a010c151822500d100ee02685e500860dcc10a82a31e6d00ce3448033009a1794021815306e60a8c028403382a204840a9812d231a00cc02680430d1203d412c868d075a0c1426d81dd0076032ca5b80d5027a05041138143029e03ca0a1c58b0b1240920a0c04d00860a8c034403b82a604b4090918d02a200cc344868d009a137404a83ad060a136c08285ed008650d40eb813d01aa00ec969413d82a60644079c0f3224a014201dc151009a010c1748305025a054c06a92bf0076031c00582c7037e10a2093c0ed1e6d04863448153009a010c09680f512ca02542678276823b01340218151286a054c06581d680cf4a6c886806709b5046e968876709b503d60a982a100a103ce4828fb681ab3bcc7d040cb8196035448180df1c0103460a986928197035473f40c782a611a400540a787460232042cab305da1f52026c08d02a6012c012808901c2045c1fe402980524122023c089010a011c05380e50a5200dc043805d0099022e48a808a814f02240428047014e02d62a3890f0049029e2178047010a02240bd4047808e4b440124047810a011c0538b090112073c2ac4047816a06d4042808902a6011c23540b5811a)) (q (ReplayFast.packedGroup 6 0x2aac0528fdc80032a543888009156e0c2400883230216004c55a826100020a742a48f36802700441918a950db6042c031401180122adc48a8ab30022118426e84fb0dd100460048ab7000a2454559830f04fe04bc3808ab4801300140048089061e000c55586490a622a540098047002a09340084015839e023c7974011800a2aac29882f3061e1924008401389a60bcc1708011956a54e43ba4009800a0c3c0018aab0c9214c454a82f30eea23043c9800901a6311c191400995660bbc004400f81a60092004c005152a0c3c559827f0495001602f8005000600241f28019020a554c45b4009803204c4002800f00e2004c00a815301a60d9c4b281110a1a04b401b80bd00121c1c00881b527fa02040d580a303961c9c3388643004e3b046168eb88023054c00784dd00260064001813106ce034c002803712ca01c40048707017a00f407c94df0426032c0424009801e137401e81530aba0d5406e89c709d10016001800f003e0d3c04a8009000a03ba004c00f00e200d2003c74b12e10016269800f069e025400f81530292131c00c8131017a0054002852703c206d435280cb00320414afa8162800b0064099800f069e025400f80bd0e9618643158009000e00144c6814d04ce09c408182c90ebe009c007807102a6011401986af0259002630c8009003204cc007834f012a007c05e874b007a01c40a9913f29e208e408c8267004209c400882c9025a1d7c01380450d5e00ca013c00f007a004c0ff908280231d2c25e82b901421ea428d4009803204cc3a58013002e0024008810f053a149c172862b029a1b52011c4d30d95007e007803d00e2004c0f480652556007a00ec30109b5006602b800f00320ebc1ca80230006025402f807100260004084801d0ea2009c015834300823852015c00f007a39a40a98e5f1caa004c038867307aa15d420b802b1cdd009e0098023001e01c400e875100060254000810900ae00641ca805f007a054c339804f004e3cdc7f88ff900820d0c1ea857501aa00aea03930c804f134c02780010026008c0078071003a1d4401380570032017c265803d002a067c0d4828904d609a4028802b1eb6377c024405189a6132c79189330093010411e80b101260d0a015c00f002a063c3398049110200ac0478f26803b000402b800f00320ebc1ca80230006025401e8015031e19cc029801d009e125c801819f0352184c7d6802b11020122027c02700ae003c00c8395002a3d247f28289011d009e02b800f00320ebc1ca80230006025402f803d00e2004c0a9870904de0004029801d004e01f41f784972066037cad140278006003c00a818f002619cc82090030b5206a414e8fad044e009c027401989a6017c02b800f002a006402d84e701ca1a1c1e78069027601740da83a300a101a6007803d02a6083c06b405d80060064007805b09ce18d4011809500be01c40a98301026e0004065810b08462a8a02dc01900be003c01e8071002a016c1e6809b01fa19c42e180f1016d016e269801900ae132c0a9851f00ba450c02f805a80bb00640a9851f0c6a18cc02f805700261b1402dd5850072025c26986870006003c01e8013002a04ec15e82b50602199414e816900a20e8c07a4019817a006201bc05f001e00f403893e300b9006600080190046000c04a8057001e00f400a818f02a619cc01b81a1036a0e8c02d8fb51ff23fc47ec891f1fc900de007803d02a604e40858071002a063c33980371d963b9403f8581068e017c00a85a30b560dcc034808f033e3a1203fc05f002a063c4418881221e19bc8c88069033e06a46f68ea100fe49b47424069802a3aac879817d1d0e0dcc047405b801e00f400a818f0ce606840da83a31d563af475a8e9d1d6e16dc2c0802b06dd0066011805f001e00f403880130032036402d805da80e034202dc00f007a01c400980d9261a034200cc00f00e2008c0018095006e00f400a818f0ce6006402d80011dda3b2c77285810ace3acc0cf8ec280b7003c0388003012a00dc007803d002600547768ee50e263b0c1e88eea8033003c03880230006025401b800f00e2004c0a98eed1d963b6c12f95ff0031015e2698153004605241f2800f0a2e01c401b80bd099e3b82011c4d3001e00f4038801302a61374069834f01fe12fc02b80230ac21bec02f8641141a0342011c4d30026003c0a9814706aa137407f84bf00e21c1c02b8367007a017c338894501a227d488a802280af134c0a9800f028e0d5426e80ff097e00f403880130ade157c383805f128a039c011c02301f1012e02d805d09b5011602f800300260ccc00594570f961fb415585b1038229aa01bc003006b004c0b290828067017c0018013080a00d401982d12936420c3f58c2e803f004c31a81e900ca03449d68670801f054c007801f006e48c41c64037801e029c91981530095007e0079503000a4434269800f0d46007c07084ee803f003c00a81b709a6003c3519503004a045c01b8065014e02cc0fe80cf008200140048153096a007c00a8153017500de0018013053a003ca8180410752054c7958e07055e3cb2007c4d30026003c2248045255257b45848037228e0d0404392230aba157c0018011030624b426d867106023e8c14e8050808b003c224804502a63d42025c0690095003e02b92a9023a00540a99101084a) (q (ReplayFast.packedGroup 6 0x4c04a800f0f4a059c62f86a505ca00ec3b140099296002c00680090026025400787a50256059c3e286a5213202fc0f08c6d170a186498e805102d90036005801105b60b4416b82cb054e0a940048013012a003c3a58005170a2ee498e88c311822c043ff9341173200a40154009801e004c008800d0012111c012947e8013002425e846101824b1c2e0844f027207641f983370c16018a006c00b00120044009809509ae003c25e800d067a005427d83ad088e030496385c10032026c30591fb053a018c1fb813500f9006600481e10d3203ca00ac46107660052006c00d001600441d984610026025426b8015817a0094770400d80160054009809512961e940068c6d0016002400782e5000a33f401380110026025426b874b003600dc59b8019004200a438483ef20ad0086010808100f23c340988f788053044c05c4019806e2cdc0858cab05123fc2006c00b002602543d285cf001e00142978c4700323184651800d0602001c0df8023020a007406190a1183a07e405c862f01b62602011c00b0dae14bc858814521be0a949bb401980161b5c01390c6802b005405e80b4802b004c051800f1ea21d2c25e8215011e027c00c80be8027002c002801505de00b4009800b000a005403d82ef0126006a009c009002600549fd808d000a024c05691f102de03ea00ac023002a1374007802906160e7c09f93fd1e6d008e011801309ba00540078493026e1d2c8cd802b004a07b40818ec280470054011802a802b0054017802b0012004c012800f006601a47618133022e0a7417280cd013a02fa019c0330262017a019c009001e045c293829c805f005400980291d86009602280510809005605e801381a60046005800505de01ec049802d2462006a007c94b000a0054007803d017a014407180110025003e00a8051001d0056005894b266e2eda007c0091296554c002800f0126009c069806101c633ea007d553010e01ec2308f5100723b6a002c94b0016001499b8014800b252c00584e1015204a43e487bf109a00142398095004a003c26e8054804b002c1778024805b002c049827f09be416a00dc5231cbd003e00580d30036003a012c07b0249007e77083c11db5006e08280b28033031c0754013803e33c45d580c500b500465db86470029002e4a580030012002c04a84cf19f200d40138bb505b6015c0618049184602bc011400b8006252c0048cf9006a002c67786f91769002e069800b0012252c001807f02de33bc03d8cf9006a009c0e7821d0031002e4a58003001201ec67c8035004e002c0078e5f1ea204548fb400b8006252c0048cf9006a002c0078d13020a045c6538f0b11821efc03d81cf023d00264a5800301120024009807b0022006c0e78f570892148a00dc03f0126022401281fa8023004c0018095058600fc008801a8027000c01f8013010a006e67d80e31759004e0018013012a00fc674859d005a33ea009c03f01a633a4022859d19f60934a3f40099296002400d80d30036022400781330026019c017923106f500be0238126804b11248d8802501da458c23c8220804b07c488680f880370224051801b008e05bc17b853f004a11248d8910d0121009603d8e331e960d84083401b8036000c03a401b8112000c2fd803300360a5c79b8189125600bc041806c80372454047801b004900ce2fd829108d9009662f803318b231b4466805c8037006c02283488013010c00180951296002401280e300e22eaa012c089099e0044678827b00ba1f1442d8dad11f236da008c08900ed00260218003129600940138095011200440048461010a34543248c47099e32a47a59047011e013c010804d0516086c2ad87910c1600e40584025a88e1f3c45c93ef0c321f2442687c50006025400884610e8600943c640438006025404480110086025c00f4025878e00940394043899e01743e28dd910b500460538010805b0934044808f05890026a3e891501121414004807b10ce022c732400b878211840054025865e147a008c025012a4b4405285730021002e050800a8027011c0448013240e01aa000c04300010016002802c8053001401440b581960002048c005012102ce10580008163001407b40ad800a0692055c4d30a6d02a6002854d0001029e00282f48147001416c40a1800a071a04dc4d30951025e269835081270bac000407b80f60002043c0e90001021626982e081030014054407f9332000203ec173000101e64bf800080e3215c0004069800a57c2032c4d329d9018e269822280bf5324000405daabe000202dd3eb0001015e454800080a7134c8a1405181560002027c005219d013600290cc809303240004045815a0002020c44d000100f6002863e806f01e40004035800a342a019c00509e500ae002820c804f110c0004021800a19b200fc005048500560028d0c8017005400940018006252c529800512960004005830f0df22aaa00cc10d0a22405a00ac41b0011004e05a84748023029416190368013134c02640019296000c55580050006002455b80010646004455986d7061e430c45f87c72afa294a008c4d300020d44044832300062aac05282c3004a4b4481b400181a6000408b80248013000489e83230002000ca3e8ab3025e08b455a4001800600441918009156e0c240008ab301121414023808b0236) (ReplayFast.packedGroup 3 0x1894b0016004c04a80010f4a0052000c00b001a0024009809509ae003c3a584bd000a0b942238001000e00441278619003e009c09487c521322eb40b682f88023004c04a80010d4a550c0944007806251d401c80b7002e0f3c055809900ca4d7423d82c900a601640d78fa28003003c2238051001e0b94008800d08c2002400980950e9600145dc852f0046311c0828b9906020074003804b018606fc0c290a116de00a441380011759005600a805117090056005800900de004c04a84d72ad500360058013012a135c00280bd004a0034020801e801b002c20282db1296)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30906 : (runProg 6 (evenMask 217) (s30906,get4 s30906 0) p30906).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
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
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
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
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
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
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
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
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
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
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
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
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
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
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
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
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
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
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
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
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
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
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3997 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6039 := (m.poolC false [5, 10] [60] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 27] [60] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6075 := (m.poolC false [5, 43] [60] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6191 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6207 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6531 := (m.poolC false [27, 63] [60] 0 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 63] [60] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6627 := (m.poolC false [39, 63] [60] 0 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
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
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 63] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 63] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h12 h14 h24 h28 h42 h64 h72 h76 h78 h79 h80 h86 h88 h103 h106 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u42 (R u14 (R u12 Z472 12) 14) 42)
  have u15 := (R u79 Z724 79)
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u46 := (R u45 (R u42 (R u14 Z2336 14) 42) 45)
  have u49 := Z2488
  have u113 := Z2489
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have u77 := (R u109 (R u93 (R u79 Z660 79) 93) 109)
  have good : Claims4 f s30906 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3577,(R (R (R Z7731 u28 28) u64 64) u128 128),(R u1 Z3 1)⟩,⟨(R u88 Z1232 88),(R Z4644 u103 103),(R u88 Z1232 88),(R u88 Z1232 88)⟩,⟨Z1968,Z5515,Z1968,Z1968⟩,⟨Z2677,(R (R Z6747 u64 64) u128 128),Z2677,Z2677⟩⟩,⟨⟨Z177,Z3793,Z177,Z177⟩,⟨Z1410,(R Z4827 u72 72),Z1410,Z1410⟩,⟨(R u42 Z2150 42),Z5621,(R u42 Z2150 42),(R u42 Z2150 42)⟩,⟨(R (R Z2865 u24 24) u64 64),(R Z6901 u10 10),(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩⟩,⟨⟨(R (R Z510 u78 78) u106 106),(R Z4036 u72 72),(R (R Z510 u78 78) u106 106),(R (R Z510 u78 78) u106 106)⟩,⟨(R u93 (R u79 Z1591 79) 93),(R Z5316 u86 86),(R u93 (R u79 Z1591 79) 93),(R u93 (R u79 Z1591 79) 93)⟩,⟨(R u45 Z2304 45),Z5740,(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨Z3044,(R Z7120 u28 28),Z3044,Z3044⟩⟩,⟨⟨Z979,Z4491,Z979,Z979⟩,⟨Z1831,(R Z5430 u86 86),Z1831,Z1831⟩,⟨(R u49 Z2525 49),Z5860,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨(R Z3261 u128 128),Z7383,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3639,Z7757,(R u65 Z34 65)⟩,⟨(R u93 Z1292 93),Z4703,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z1996,Z5538,Z1996,Z1996⟩,⟨Z2749,Z6801,Z2749,Z2749⟩⟩,⟨⟨(R u65 Z239 65),Z3859,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1464 u76 76),(R Z4846 u72 72),(R Z1464 u76 76),(R Z1464 u76 76)⟩,⟨Z2215,Z5654,Z2215,Z2215⟩,⟨(R u113 Z2934 113),Z6946,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R (R (R u12 (R Z588 u10 10) 12) u16 16) u28 28),Z4296,(R (R (R u12 (R Z588 u10 10) 12) u16 16) u28 28),(R (R (R u12 (R Z588 u10 10) 12) u16 16) u28 28)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5351,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u109 Z2358 109),(R Z5767 u103 103),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3080,(R Z7208 u10 10),Z3080,Z3080⟩⟩,⟨⟨(R u88 Z1021 88),Z4532,(R u88 Z1021 88),(R u88 Z1021 88)⟩,⟨Z1852,(R Z5448 u86 86),Z1852,Z1852⟩,⟨Z2574,Z6012,Z2574,Z2574⟩,⟨Z3357,(R (R Z7545 u64 64) u128 128),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3689,(R (R Z7796 u64 64) u128 128),(R u65 Z70 65)⟩,⟨Z1347,(R (R Z4791 u72 72) u103 103),Z1347,Z1347⟩,⟨Z2039,Z5574,Z2039,Z2039⟩,⟨(R Z2785 u86 86),Z6839,(R Z2785 u86 86),(R Z2785 u86 86)⟩⟩,⟨⟨(R (R (R Z299 u72 72) u78 78) u86 86),Z3883,(R (R (R Z299 u72 72) u78 78) u86 86),(R (R (R Z299 u72 72) u78 78) u86 86)⟩,⟨(R u93 Z1492 93),(R Z4864 u72 72),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨Z2239,(R Z5681 u103 103),Z2239,Z2239⟩,⟨Z2987,(R Z6988 u28 28),Z2987,Z2987⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4351 u86 86),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1762 u106 106),Z5378,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2440,(R Z5795 u103 103),Z2440,Z2440⟩,⟨Z3105,(R (R (R Z7256 u10 10) u64 64) u128 128),Z3105,Z3105⟩⟩,⟨⟨(R u29 Z1044 29),Z4567,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1868,(R Z5470 u86 86),Z1868,Z1868⟩,⟨(R u113 Z2612 113),(R Z6516 u28 28),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3436,Z7613,Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3738,(R (R Z7826 u64 64) u128 128),(R u65 Z118 65)⟩,⟨(R Z1384 u28 28),(R (R Z4810 u72 72) u86 86),(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨Z2067,(R Z5600 u103 103),Z2067,Z2067⟩,⟨Z2820,Z6863,Z2820,Z2820⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),(R Z4008 u72 72),(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨(R u93 Z1527 93),(R Z4889 u72 72),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u42 (R u12 Z2258 12) 42),Z5713,(R u42 (R u12 Z2258 12) 42),(R u42 (R u12 Z2258 12) 42)⟩,⟨Z3018,(R (R Z7021 u64 64) u128 128),Z3018,Z3018⟩⟩,⟨⟨(R Z930 u86 86),(R Z4438 u103 103),(R Z930 u86 86),(R Z930 u86 86)⟩,⟨(R Z1814 u103 103),Z5409,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2508 113),(R Z5828 u103 103),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨(R Z3205 u128 128),(R Z7309 u28 28),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨(R Z1169 u24 24),Z4603,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z1943,(R Z5496 u86 86),Z1943,Z1943⟩,⟨Z2654,(R (R Z6688 u64 64) u128 128),Z2654,Z2654⟩,⟨Z3505,(R Z7701 u28 28),Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3595,Z7735,(R u65 Z21 65)⟩,⟨(R u88 (R (R Z1248 u72 72) u86 86) 88),Z4676,(R u88 (R (R Z1248 u72 72) u86 86) 88),(R u88 (R (R Z1248 u72 72) u86 86) 88)⟩,⟨Z1972,Z5520,Z1972,Z1972⟩,⟨(R u49 Z2682 49),(R Z6754 u10 10),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R Z190 u72 72),Z3800,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1441,(R Z4832 u72 72),Z1441,Z1441⟩,⟨(R (R u42 (R Z2162 u10 10) 42) u46 46),(R Z5629 u103 103),(R (R u42 (R Z2162 u10 10) 42) u46 46),(R (R u42 (R Z2162 u10 10) 42) u46 46)⟩,⟨(R u88 Z2873 88),(R Z6907 u10 10),(R u88 Z2873 88),(R u88 Z2873 88)⟩⟩,⟨⟨(R u12 Z521 12),(R Z4044 u72 72),(R u12 Z521 12),(R u12 Z521 12)⟩,⟨(R u93 (R u79 Z1595 79) 93),(R Z5321 u86 86),(R u93 (R u79 Z1595 79) 93),(R u93 (R u79 Z1595 79) 93)⟩,⟨(R u109 Z2313 109),Z5745,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3048,(R (R Z7144 u64 64) u128 128),Z3048,Z3048⟩⟩,⟨⟨Z985,Z4506,Z985,Z985⟩,⟨Z1835,(R Z5434 u86 86),Z1835,Z1835⟩,⟨(R u49 Z2529 49),Z5864,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3319,(R (R Z7396 u64 64) u128 128),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3647,(R (R Z7767 u64 64) u128 128),(R u1 Z39 1)⟩,⟨(R (R Z1328 u10 10) u28 28),Z4716,(R (R Z1328 u10 10) u28 28),(R (R Z1328 u10 10) u28 28)⟩,⟨Z2001,Z5548,Z2001,Z2001⟩,⟨Z2757,Z6811,Z2757,Z2757⟩⟩,⟨⟨(R u14 Z255 14),Z3866,(R u14 Z255 14),(R u14 Z255 14)⟩,⟨(R u29 Z1470 29),(R Z4850 u72 72),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2222,Z5661,Z2222,Z2222⟩,⟨Z2950,(R (R Z6958 u64 64) u128 128),Z2950,Z2950⟩⟩,⟨⟨(R (R (R u14 (R (R Z693 u10 10) u13 13) 14) u16 16) u46 46),(R Z4318 u86 86),(R (R (R u14 (R (R Z693 u10 10) u13 13) 14) u16 16) u46 46),(R (R (R u14 (R (R Z693 u10 10) u13 13) 14) u16 16) u46 46)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5358,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u45 Z2384 45),Z5779,(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3087,(R (R Z7238 u10 10) u28 28),Z3087,Z3087⟩⟩,⟨⟨(R u88 Z1026 88),Z4539,(R u88 Z1026 88),(R u88 Z1026 88)⟩,⟨Z1856,(R Z5454 u86 86),Z1856,Z1856⟩,⟨(R u49 Z2578 49),Z6064,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3382,(R (R Z7556 u64 64) u128 128),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3696,(R (R Z7802 u64 64) u128 128),(R u1 Z90 1)⟩,⟨Z1352,(R Z4797 u72 72),Z1352,Z1352⟩,⟨Z2044,Z5578,Z2044,Z2044⟩,⟨Z2795,Z6843,Z2795,Z2795⟩⟩,⟨⟨Z310,(R Z3986 u72 72),Z310,Z310⟩,⟨(R u93 (R Z1499 u77 77) 93),(R Z4870 u72 72),(R u93 (R Z1499 u77 77) 93),(R u93 (R Z1499 u77 77) 93)⟩,⟨(R u42 Z2243 42),Z5693,(R u42 Z2243 42),(R u42 Z2243 42)⟩,⟨(R Z2995 u106 106),Z6995,(R Z2995 u106 106),(R Z2995 u106 106)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4364 u86 86),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1782,Z5385,Z1782,Z1782⟩,⟨(R (R (R Z2459 u16 16) u46 46) u64 64),Z5806,(R (R (R Z2459 u16 16) u46 46) u64 64),(R (R (R Z2459 u16 16) u46 46) u64 64)⟩,⟨(R u45 (R u29 Z3125 29) 45),(R (R (R Z7264 u10 10) u64 64) u128 128),(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨(R u93 Z1083 93),Z4575,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u45 Z1873 45),(R Z5477 u86 86),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u113 Z2616 113),Z6552,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3454,(R (R Z7629 u64 64) u128 128),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3758,Z7834,(R u65 Z128 65)⟩,⟨Z1390,(R Z4814 u72 72),Z1390,Z1390⟩,⟨(R (R Z2078 u72 72) u103 103),Z5605,(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨(R Z2834 u103 103),(R (R Z6873 u64 64) u128 128),(R Z2834 u103 103),(R Z2834 u103 103)⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),(R Z4014 u72 72),(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨Z1553,(R Z4893 u72 72),Z1553,Z1553⟩,⟨(R u12 Z2262 12),(R Z5717 u103 103),(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨Z3029,(R (R Z7033 u64 64) u128 128),Z3029,Z3029⟩⟩,⟨⟨(R Z934 u86 86),Z4452,(R Z934 u86 86),(R Z934 u86 86)⟩,⟨Z1819,Z5416,Z1819,Z1819⟩,⟨(R u113 Z2512 113),(R Z5833 u103 103),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3209,(R Z7349 u28 28),Z3209,Z3209⟩⟩,⟨⟨(R Z1173 u24 24),Z4616,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨(R Z1949 u46 46),(R Z5500 u86 86),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨Z2662,(R Z6714 u10 10),Z2662,Z2662⟩,⟨Z3527,(R Z7706 u28 28),Z3527,Z3527⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3616,Z7742,(R u65 Z25 65)⟩,⟨(R u88 (R (R Z1253 u72 72) u86 86) 88),Z4686,(R u88 (R (R Z1253 u72 72) u86 86) 88),(R u88 (R (R Z1253 u72 72) u86 86) 88)⟩,⟨Z1976,Z5526,Z1976,Z1976⟩,⟨(R u113 Z2719 113),(R Z6758 u10 10),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3827,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1448,(R Z4836 u72 72),Z1448,Z1448⟩,⟨Z2199,Z5641,Z2199,Z2199⟩,⟨(R u88 Z2885 88),(R Z6911 u10 10),(R u88 Z2885 88),(R u88 Z2885 88)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4254 u86 86),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R (R (R Z1629 u16 16) u28 28) u64 64),(R Z5326 u86 86),(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R (R Z1629 u16 16) u28 28) u64 64)⟩,⟨(R u109 Z2318 109),Z5750,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3052,(R (R Z7151 u64 64) u128 128),Z3052,Z3052⟩⟩,⟨⟨Z992,Z4518,Z992,Z992⟩,⟨Z1840,(R Z5439 u86 86),Z1840,Z1840⟩,⟨(R u113 Z2551 113),Z5868,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3331,Z7496,Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3656,Z7774,(R u65 Z62 65)⟩,⟨Z1335,Z4727,Z1335,Z1335⟩,⟨Z2031,Z5558,Z2031,Z2031⟩,⟨Z2771,(R Z6830 u28 28),Z2771,Z2771⟩⟩,⟨⟨(R u14 Z264 14),Z3875,(R u14 Z264 14),(R u14 Z264 14)⟩,⟨(R u29 Z1477 29),(R Z4855 u72 72),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2229,Z5670,Z2229,Z2229⟩,⟨(R u42 Z2962 42),Z6967,(R u42 Z2962 42),(R u42 Z2962 42)⟩⟩,⟨⟨(R u80 (R u79 Z755 79) 80),(R Z4330 u86 86),(R u80 (R u79 Z755 79) 80),(R u80 (R u79 Z755 79) 80)⟩,⟨(R u42 Z1723 42),Z5368,(R u42 Z1723 42),(R u42 Z1723 42)⟩,⟨(R u45 Z2396 45),Z5786,(R u45 Z2396 45),(R u45 Z2396 45)⟩,⟨Z3094,(R (R Z7242 u10 10) u28 28),Z3094,Z3094⟩⟩,⟨⟨Z1030,Z4547,Z1030,Z1030⟩,⟨Z1860,(R Z5459 u86 86),Z1860,Z1860⟩,⟨(R u49 Z2588 49),(R (R Z6100 u64 64) u128 128),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3393,(R Z7580 u28 28),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3715,(R (R Z7811 u64 64) u128 128),(R u1 Z100 1)⟩,⟨Z1356,(R (R Z4801 u72 72) u86 86),Z1356,Z1356⟩,⟨Z2048,Z5583,Z2048,Z2048⟩,⟨Z2802,Z6850,Z2802,Z2802⟩⟩,⟨⟨(R Z326 u15 15),(R Z3997 u72 72),(R Z326 u15 15),(R Z326 u15 15)⟩,⟨(R u29 (R u14 Z1503 14) 29),(R Z4874 u72 72),(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨(R u12 Z2249 12),Z5700,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z2999,(R (R Z7008 u64 64) u128 128),Z2999,Z2999⟩⟩,⟨⟨Z883,Z4402,Z883,Z883⟩,⟨Z1789,(R Z5393 u103 103),Z1789,Z1789⟩,⟨(R u80 Z2474 80),Z5813,(R u80 Z2474 80),(R u80 Z2474 80)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R (R Z7271 u10 10) u64 64) u128 128),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z1114,Z4583,Z1114,Z1114⟩,⟨(R u109 Z1917 109),(R (R Z5482 u86 86) u103 103),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2645,(R (R Z6600 u64 64) u128 128),Z2645,Z2645⟩,⟨Z3488,(R Z7690 u28 28),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u12 Z146 12),Z3762,(R (R Z7842 u64 64) u128 128),(R u12 Z146 12)⟩,⟨Z1396,(R (R Z4818 u72 72) u103 103),Z1396,Z1396⟩,⟨Z2083,(R Z5609 u103 103),Z2083,Z2083⟩,⟨(R Z2839 u103 103),(R (R Z6882 u64 64) u128 128),(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4019 u72 72) u103 103),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u29 Z1564 29),(R Z4897 u72 72),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨Z2285,Z5723,Z2285,Z2285⟩,⟨Z3033,Z7082,Z3033,Z3033⟩⟩,⟨⟨Z954,Z4470,Z954,Z954⟩,⟨Z1823,(R Z5421 u86 86),Z1823,Z1823⟩,⟨(R u113 Z2516 113),(R Z5837 u103 103),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨(R Z3233 u64 64),(R (R Z7361 u64 64) u128 128),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u88 Z1179 88),(R Z4628 u103 103),(R u88 Z1179 88),(R u88 Z1179 88)⟩,⟨Z1954,(R Z5504 u86 86),Z1954,Z1954⟩,⟨Z2669,Z6723,Z2669,Z2669⟩,⟨Z3536,(R (R (R Z7711 u28 28) u64 64) u128 128),Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3620,Z7748,(R u65 Z29 65)⟩,⟨(R u29 Z1267 29),Z4696,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z1984,Z5532,Z1984,Z1984⟩,⟨Z2734,Z6774,Z2734,Z2734⟩⟩,⟨⟨(R u65 Z226 65),Z3854,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1457,(R Z4840 u72 72),Z1457,Z1457⟩,⟨Z2210,Z5645,Z2210,Z2210⟩,⟨(R u113 Z2921 113),(R Z6915 u10 10),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z562 u76 76),Z4274,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u88 (R u80 Z1640 80) 88),(R Z5344 u103 103),(R u88 (R u80 Z1640 80) 88),(R u88 (R u80 Z1640 80) 88)⟩,⟨(R u109 Z2323 109),Z5759,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3066,(R Z7180 u10 10),Z3066,Z3066⟩⟩,⟨⟨(R (R Z1010 u24 24) u28 28),(R Z4523 u103 103),(R (R Z1010 u24 24) u28 28),(R (R Z1010 u24 24) u28 28)⟩,⟨Z1848,(R Z5443 u86 86),Z1848,Z1848⟩,⟨(R u113 Z2555 113),Z5976,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3339,(R Z7520 u28 28),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3679,Z7782,(R u65 Z66 65)⟩,⟨Z1343,(R Z4786 u72 72),Z1343,Z1343⟩,⟨Z2035,(R Z5564 u103 103),Z2035,Z2035⟩,⟨Z2781,(R Z6835 u28 28),Z2781,Z2781⟩⟩,⟨⟨(R (R Z295 u72 72) u78 78),Z3879,(R (R Z295 u72 72) u78 78),(R (R Z295 u72 72) u78 78)⟩,⟨(R u93 Z1486 93),(R Z4859 u72 72),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2235,Z5675,Z2235,Z2235⟩,⟨Z2976,(R Z6984 u28 28),Z2976,Z2976⟩⟩,⟨⟨(R u80 (R u79 Z759 79) 80),(R Z4336 u86 86),(R u80 (R u79 Z759 79) 80),(R u80 (R u79 Z759 79) 80)⟩,⟨Z1751,Z5373,Z1751,Z1751⟩,⟨(R u109 Z2420 109),(R Z5791 u103 103),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨(R Z3101 u128 128),(R Z7248 u10 10),(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨(R u88 Z1034 88),Z4556,(R u88 Z1034 88),(R u88 Z1034 88)⟩,⟨Z1864,(R Z5463 u86 86),Z1864,Z1864⟩,⟨(R u113 Z2602 113),(R (R (R Z6232 u10 10) u64 64) u128 128),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3401,Z7606,Z3401,Z3401⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3722,Z7818,(R u1 Z104 1)⟩,⟨Z1360,(R (R (R Z4805 u72 72) u86 86) u103 103),Z1360,Z1360⟩,⟨Z2052,Z5587,Z2052,Z2052⟩,⟨Z2807,Z6857,Z2807,Z2807⟩⟩,⟨⟨Z354,(R Z4003 u72 72),Z354,Z354⟩,⟨(R u29 Z1507 29),(R (R Z4879 u72 72) u103 103),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u42 Z2253 42),Z5708,(R u42 Z2253 42),(R u42 Z2253 42)⟩,⟨Z3006,Z7014,Z3006,Z3006⟩⟩,⟨⟨Z906,Z4426,Z906,Z906⟩,⟨Z1801,Z5405,Z1801,Z1801⟩,⟨(R u49 Z2490 49),(R Z5824 u103 103),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨(R (R Z3182 u46 46) u64 64),(R Z7278 u10 10),(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩,⟨⟨(R Z1119 u24 24),(R Z4591 u103 103),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1931,(R (R Z5486 u86 86) u103 103),Z1931,Z1931⟩,⟨Z2650,(R (R Z6651 u64 64) u128 128),Z2650,Z2650⟩,⟨Z3498,(R (R (R Z7696 u28 28) u64 64) u128 128),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u12 Z158 12),Z3767,(R (R Z7852 u64 64) u128 128),(R u12 Z158 12)⟩,⟨Z1406,(R Z4823 u72 72),Z1406,Z1406⟩,⟨(R u109 Z2122 109),Z5616,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2846,Z6888,Z2846,Z2846⟩⟩,⟨⟨(R (R Z506 u76 76) u78 78),(R Z4030 u72 72),(R (R Z506 u76 76) u78 78),(R (R Z506 u76 76) u78 78)⟩,⟨(R u93 Z1581 93),(R Z4901 u72 72),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R Z2293 u76 76),(R Z5729 u103 103),(R Z2293 u76 76),(R Z2293 u76 76)⟩,⟨Z3038,Z7099,Z3038,Z3038⟩⟩,⟨⟨Z962,Z4475,Z962,Z962⟩,⟨Z1827,(R Z5426 u86 86),Z1827,Z1827⟩,⟨(R u113 Z2521 113),Z5856,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3255,Z7373,Z3255,Z3255⟩⟩,⟨⟨Z1186,(R Z4639 u103 103),Z1186,Z1186⟩,⟨Z1962,(R Z5508 u86 86),Z1962,Z1962⟩,⟨Z2673,Z6735,Z2673,Z2673⟩,⟨Z3566,(R (R (R Z7722 u28 28) u64 64) u128 128),Z3566,Z3566⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3578,(R (R (R Z7732 u28 28) u64 64) u128 128),(R u1 Z18 1)⟩,⟨(R u88 Z1234 88),(R Z4647 u103 103),(R u88 Z1234 88),(R u88 Z1234 88)⟩,⟨Z1969,Z5516,Z1969,Z1969⟩,⟨Z2678,(R Z6750 u10 10),Z2678,Z2678⟩⟩,⟨⟨Z183,Z3794,Z183,Z183⟩,⟨Z1411,(R Z4828 u72 72),Z1411,Z1411⟩,⟨(R (R u42 (R Z2158 u10 10) 42) u46 46),(R Z5626 u103 103),(R (R u42 (R Z2158 u10 10) 42) u46 46),(R (R u42 (R Z2158 u10 10) 42) u46 46)⟩,⟨Z2867,(R Z6903 u10 10),Z2867,Z2867⟩⟩,⟨⟨(R (R (R Z511 u76 76) u78 78) u106 106),(R Z4039 u72 72),(R (R (R Z511 u76 76) u78 78) u106 106),(R (R (R Z511 u76 76) u78 78) u106 106)⟩,⟨(R u93 Z1592 93),(R Z5317 u86 86),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u45 Z2306 45),Z5741,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3045,(R Z7124 u28 28),Z3045,Z3045⟩⟩,⟨⟨Z980,Z4495,Z980,Z980⟩,⟨Z1832,(R Z5431 u86 86),Z1832,Z1832⟩,⟨(R u49 Z2526 49),Z5861,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3263,(R (R Z7387 u64 64) u128 128),Z3263,Z3263⟩⟩⟩,⟨⟨⟨Z35,Z3642,(R (R Z7758 u64 64) u128 128),Z35⟩,⟨(R u93 Z1293 93),Z4704,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z1998,Z5539,Z1998,Z1998⟩,⟨Z2750,(R (R Z6805 u64 64) u128 128),Z2750,Z2750⟩⟩,⟨⟨(R Z244 u77 77),Z3860,(R Z244 u77 77),(R Z244 u77 77)⟩,⟨(R Z1465 u76 76),(R Z4847 u72 72),(R Z1465 u76 76),(R Z1465 u76 76)⟩,⟨Z2217,(R Z5655 u103 103),Z2217,Z2217⟩,⟨Z2942,(R Z6948 u28 28),Z2942,Z2942⟩⟩,⟨⟨(R (R (R u12 Z590 12) u16 16) u28 28),Z4298,(R (R (R u12 Z590 12) u16 16) u28 28),(R (R (R u12 Z590 12) u16 16) u28 28)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5353,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u109 Z2363 109),Z5776,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3081,(R (R (R Z7214 u10 10) u64 64) u128 128),Z3081,Z3081⟩⟩,⟨⟨(R u88 Z1022 88),Z4535,(R u88 Z1022 88),(R u88 Z1022 88)⟩,⟨Z1853,(R Z5449 u86 86),Z1853,Z1853⟩,⟨Z2575,(R (R Z6028 u64 64) u128 128),Z2575,Z2575⟩,⟨Z3359,Z7546,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3690,Z7797,(R u65 Z71 65)⟩,⟨Z1348,(R Z4794 u72 72),Z1348,Z1348⟩,⟨Z2040,Z5575,Z2040,Z2040⟩,⟨(R Z2786 u86 86),Z6840,(R Z2786 u86 86),(R Z2786 u86 86)⟩⟩,⟨⟨Z300,Z3884,Z300,Z300⟩,⟨(R u93 Z1493 93),(R Z4865 u72 72),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨Z2240,(R Z5682 u103 103),Z2240,Z2240⟩,⟨Z2990,(R (R (R Z6991 u28 28) u64 64) u128 128),Z2990,Z2990⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4352 u86 86),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1763 u106 106),Z5379,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R (R Z2456 u46 46) u64 64),Z5802,(R (R Z2456 u46 46) u64 64),(R (R Z2456 u46 46) u64 64)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z7257 u10 10),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u29 Z1056 29),Z4568,(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z1869,(R (R Z5473 u86 86) u103 103),Z1869,Z1869⟩,⟨(R u113 Z2613 113),(R Z6524 u28 28),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3439,(R (R Z7617 u64 64) u128 128),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3739,(R (R Z7829 u64 64) u128 128),(R u65 Z125 65)⟩,⟨(R Z1385 u28 28),(R (R Z4811 u72 72) u86 86),(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨Z2068,Z5602,Z2068,Z2068⟩,⟨Z2822,Z6864,Z2822,Z2822⟩⟩,⟨⟨(R Z375 u16 16),(R Z4010 u72 72),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨(R u93 Z1530 93),(R Z4890 u72 72),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨Z2259,Z5714,Z2259,Z2259⟩,⟨Z3023,Z7022,Z3023,Z3023⟩⟩,⟨⟨(R Z931 u86 86),Z4446,(R Z931 u86 86),(R Z931 u86 86)⟩,⟨Z1815,Z5410,Z1815,Z1815⟩,⟨(R u113 Z2509 113),(R Z5829 u103 103),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨(R Z3206 u128 128),(R (R Z7319 u64 64) u128 128),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨(R Z1170 u24 24),Z4604,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨(R Z1945 u46 46),(R Z5497 u86 86),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨Z2659,(R (R Z6700 u64 64) u128 128),Z2659,Z2659⟩,⟨Z3506,(R Z7703 u28 28),Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3613,Z7739,(R u65 Z22 65)⟩,⟨(R u88 (R (R Z1250 u72 72) u86 86) 88),Z4680,(R u88 (R (R Z1250 u72 72) u86 86) 88),(R u88 (R (R Z1250 u72 72) u86 86) 88)⟩,⟨Z1973,Z5521,Z1973,Z1973⟩,⟨(R u113 Z2708 113),(R Z6755 u10 10),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R Z191 u76 76),Z3813,(R Z191 u76 76),(R Z191 u76 76)⟩,⟨Z1443,(R Z4833 u72 72),Z1443,Z1443⟩,⟨Z2189,(R Z5630 u103 103),Z2189,Z2189⟩,⟨(R u88 Z2876 88),(R Z6908 u10 10),(R u88 Z2876 88),(R u88 Z2876 88)⟩⟩,⟨⟨(R u12 Z522 12),(R Z4046 u72 72),(R u12 Z522 12),(R u12 Z522 12)⟩,⟨Z1606,(R Z5322 u86 86),Z1606,Z1606⟩,⟨(R u109 Z2314 109),Z5747,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3049,Z7145,Z3049,Z3049⟩⟩,⟨⟨Z986,Z4508,Z986,Z986⟩,⟨Z1836,(R (R Z5435 u86 86) u103 103),Z1836,Z1836⟩,⟨(R u49 Z2532 49),Z5865,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3320,(R (R Z7397 u64 64) u128 128),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3649,Z7769,(R u1 Z41 1)⟩,⟨(R Z1329 u28 28),Z4719,(R Z1329 u28 28),(R Z1329 u28 28)⟩,⟨Z2002,(R Z5551 u103 103),Z2002,Z2002⟩,⟨Z2762,Z6813,Z2762,Z2762⟩⟩,⟨⟨(R u14 Z261 14),Z3868,(R u14 Z261 14),(R u14 Z261 14)⟩,⟨(R u29 Z1472 29),(R (R Z4851 u72 72) u103 103),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨Z2223,Z5662,Z2223,Z2223⟩,⟨(R u42 Z2958 42),(R Z6960 u28 28),(R u42 Z2958 42),(R u42 Z2958 42)⟩⟩,⟨⟨(R (R (R u14 (R (R Z694 u10 10) u13 13) 14) u16 16) u46 46),(R Z4326 u86 86),(R (R (R u14 (R (R Z694 u10 10) u13 13) 14) u16 16) u46 46),(R (R (R u14 (R (R Z694 u10 10) u13 13) 14) u16 16) u46 46)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5363,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u45 Z2385 45),Z5780,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3088,(R (R Z7239 u10 10) u28 28),Z3088,Z3088⟩⟩,⟨⟨(R u88 Z1027 88),Z4542,(R u88 Z1027 88),(R u88 Z1027 88)⟩,⟨Z1857,(R Z5455 u86 86),Z1857,Z1857⟩,⟨(R u49 Z2579 49),Z6072,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3384,(R (R Z7563 u64 64) u128 128),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3708,Z7803,(R u1 Z91 1)⟩,⟨Z1353,(R Z4798 u72 72),Z1353,Z1353⟩,⟨Z2045,Z5579,Z2045,Z2045⟩,⟨Z2796,(R (R Z6847 u64 64) u128 128),Z2796,Z2796⟩⟩,⟨⟨(R Z321 u15 15),(R Z3988 u72 72),(R Z321 u15 15),(R Z321 u15 15)⟩,⟨Z1500,(R Z4871 u72 72),Z1500,Z1500⟩,⟨(R u42 Z2244 42),Z5695,(R u42 Z2244 42),(R u42 Z2244 42)⟩,⟨(R Z2996 u106 106),(R (R Z7000 u64 64) u128 128),(R Z2996 u106 106),(R Z2996 u106 106)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4368 u86 86),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1783,Z5389,Z1783,Z1783⟩,⟨(R (R (R Z2461 u16 16) u46 46) u64 64),Z5807,(R (R (R Z2461 u16 16) u46 46) u64 64),(R (R (R Z2461 u16 16) u46 46) u64 64)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z7265 u10 10),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u93 Z1088 93),Z4576,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R u45 Z1885 45),(R Z5478 u86 86),(R u45 Z1885 45),(R u45 Z1885 45)⟩,⟨(R u113 Z2617 113),(R (R Z6567 u64 64) u128 128),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3455,(R (R Z7632 u64 64) u128 128),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3759,(R (R Z7836 u64 64) u128 128),(R u65 Z129 65)⟩,⟨Z1393,(R Z4815 u72 72),Z1393,Z1393⟩,⟨(R (R Z2079 u72 72) u103 103),Z5606,(R (R Z2079 u72 72) u103 103),(R (R Z2079 u72 72) u103 103)⟩,⟨(R Z2836 u103 103),Z6875,(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨(R (R Z429 u10 10) u13 13),(R Z4015 u72 72),(R (R Z429 u10 10) u13 13),(R (R Z429 u10 10) u13 13)⟩,⟨(R u29 Z1554 29),(R Z4894 u72 72),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨Z2273,Z5719,Z2273,Z2273⟩,⟨Z3030,(R (R Z7035 u64 64) u128 128),Z3030,Z3030⟩⟩,⟨⟨Z936,Z4454,Z936,Z936⟩,⟨Z1820,(R Z5418 u86 86),Z1820,Z1820⟩,⟨(R u113 Z2513 113),(R Z5834 u103 103),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3211,(R (R (R Z7352 u28 28) u64 64) u128 128),Z3211,Z3211⟩⟩,⟨⟨(R u88 Z1175 88),Z4619,(R u88 Z1175 88),(R u88 Z1175 88)⟩,⟨(R Z1950 u46 46),(R Z5501 u86 86),(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨Z2665,Z6715,Z2665,Z2665⟩,⟨Z3528,(R Z7707 u28 28),Z3528,Z3528⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3617,Z7743,(R u65 Z26 65)⟩,⟨Z1254,Z4687,Z1254,Z1254⟩,⟨Z1978,Z5527,Z1978,Z1978⟩,⟨(R u113 Z2720 113),(R Z6759 u10 10),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u1 Z207 1),Z3829,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1450,(R Z4837 u72 72),Z1450,Z1450⟩,⟨Z2203,Z5642,Z2203,Z2203⟩,⟨(R Z2887 u128 128),(R Z6912 u10 10),(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4256 u86 86),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),Z5334,(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u109 Z2319 109),Z5751,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3054,Z7153,Z3054,Z3054⟩⟩,⟨⟨Z993,Z4519,Z993,Z993⟩,⟨Z1845,(R Z5440 u86 86),Z1845,Z1845⟩,⟨(R u113 Z2552 113),Z5869,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3333,(R (R Z7500 u64 64) u128 128),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3672,(R (R Z7775 u64 64) u128 128),(R u65 Z63 65)⟩,⟨Z1336,Z4731,Z1336,Z1336⟩,⟨Z2032,(R Z5561 u103 103),Z2032,Z2032⟩,⟨Z2772,(R Z6831 u28 28),Z2772,Z2772⟩⟩,⟨⟨(R u14 Z267 14),Z3876,(R u14 Z267 14),(R u14 Z267 14)⟩,⟨(R u29 (R Z1483 u13 13) 29),(R Z4856 u72 72),(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨Z2230,Z5671,Z2230,Z2230⟩,⟨(R u42 Z2965 42),(R (R Z6970 u64 64) u128 128),(R u42 Z2965 42),(R u42 Z2965 42)⟩⟩,⟨⟨(R u80 (R u79 Z756 79) 80),(R Z4332 u86 86),(R u80 (R u79 Z756 79) 80),(R u80 (R u79 Z756 79) 80)⟩,⟨(R u42 Z1729 42),Z5370,(R u42 Z1729 42),(R u42 Z1729 42)⟩,⟨(R u109 Z2409 109),Z5787,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3098,(R (R Z7243 u10 10) u28 28),Z3098,Z3098⟩⟩,⟨⟨Z1031,Z4548,Z1031,Z1031⟩,⟨Z1861,(R Z5460 u86 86),Z1861,Z1861⟩,⟨(R u49 Z2589 49),(R (R Z6168 u64 64) u128 128),(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3395,(R Z7584 u28 28),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3716,(R (R Z7814 u64 64) u128 128),(R u1 Z101 1)⟩,⟨Z1357,(R (R Z4802 u72 72) u86 86),Z1357,Z1357⟩,⟨Z2049,Z5584,Z2049,Z2049⟩,⟨Z2803,Z6851,Z2803,Z2803⟩⟩,⟨⟨(R u79 Z340 79),(R Z3998 u72 72),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u29 Z1504 29),(R Z4875 u72 72),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨Z2250,Z5701,Z2250,Z2250⟩,⟨Z3002,Z7009,Z3002,Z3002⟩⟩,⟨⟨Z894,Z4403,Z894,Z894⟩,⟨Z1791,(R Z5394 u103 103),Z1791,Z1791⟩,⟨(R u80 Z2476 80),Z5815,(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨Z3158,(R Z7272 u10 10),Z3158,Z3158⟩⟩,⟨⟨(R Z1116 u24 24),Z4584,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨(R Z1920 u103 103),(R (R Z5483 u86 86) u103 103),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2646,(R (R Z6627 u64 64) u128 128),Z2646,Z2646⟩,⟨Z3489,(R Z7691 u28 28),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u12 Z150 12),Z3763,(R (R Z7845 u64 64) u128 128),(R u12 Z150 12)⟩,⟨Z1401,(R Z4820 u72 72),Z1401,Z1401⟩,⟨(R u45 (R u42 Z2084 42) 45),Z5611,(R u45 (R u42 Z2084 42) 45),(R u45 (R u42 Z2084 42) 45)⟩,⟨Z2840,(R (R Z6883 u64 64) u128 128),Z2840,Z2840⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4020 u72 72) u103 103),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u29 Z1566 29),(R Z4898 u72 72),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R (R Z2290 u76 76) u106 106),Z5724,(R (R Z2290 u76 76) u106 106),(R (R Z2290 u76 76) u106 106)⟩,⟨Z3034,Z7086,Z3034,Z3034⟩⟩,⟨⟨Z957,Z4471,Z957,Z957⟩,⟨Z1824,(R Z5422 u86 86),Z1824,Z1824⟩,⟨(R u113 Z2517 113),Z5853,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨(R Z3234 u64 64),Z7364,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u88 Z1180 88),(R Z4631 u103 103),(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨Z1956,(R Z5505 u86 86),Z1956,Z1956⟩,⟨Z2670,Z6726,Z2670,Z2670⟩,⟨Z3538,(R Z7712 u28 28),Z3538,Z3538⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3632,Z7749,(R u65 Z30 65)⟩,⟨(R u93 Z1281 93),Z4699,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1986,Z5533,Z1986,Z1986⟩,⟨Z2743,(R (R Z6778 u64 64) u128 128),Z2743,Z2743⟩⟩,⟨⟨(R u65 Z227 65),Z3855,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1460 u76 76),(R (R Z4841 u72 72) u103 103),(R Z1460 u76 76),(R Z1460 u76 76)⟩,⟨Z2211,Z5646,Z2211,Z2211⟩,⟨(R u113 Z2927 113),(R (R (R Z6916 u10 10) u64 64) u128 128),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u12 Z574 12),Z4276,(R u12 Z574 12),(R u12 Z574 12)⟩,⟨(R u88 (R u80 Z1646 80) 88),Z5347,(R u88 (R u80 Z1646 80) 88),(R u88 (R u80 Z1646 80) 88)⟩,⟨(R u109 Z2325 109),(R Z5762 u103 103),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R (R Z3075 u28 28) u64 64),(R Z7182 u10 10),(R (R Z3075 u28 28) u64 64),(R (R Z3075 u28 28) u64 64)⟩⟩,⟨⟨(R (R Z1014 u24 24) u28 28),(R Z4524 u103 103),(R (R Z1014 u24 24) u28 28),(R (R Z1014 u24 24) u28 28)⟩,⟨Z1849,(R Z5444 u86 86),Z1849,Z1849⟩,⟨(R u113 Z2556 113),Z5980,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3341,(R (R (R Z7521 u28 28) u64 64) u128 128),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3680,Z7785,(R u65 Z67 65)⟩,⟨Z1344,(R Z4787 u72 72),Z1344,Z1344⟩,⟨Z2036,(R Z5565 u103 103),Z2036,Z2036⟩,⟨(R Z2782 u86 86),(R Z6836 u28 28),(R Z2782 u86 86),(R Z2782 u86 86)⟩⟩,⟨⟨(R (R Z296 u72 72) u86 86),Z3880,(R (R Z296 u72 72) u86 86),(R (R Z296 u72 72) u86 86)⟩,⟨(R u93 Z1488 93),(R (R Z4860 u72 72) u103 103),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨Z2236,Z5676,Z2236,Z2236⟩,⟨Z2979,(R Z6985 u28 28),Z2979,Z2979⟩⟩,⟨⟨(R u79 (R Z776 u77 77) 79),(R (R Z4340 u86 86) u103 103),(R u79 (R Z776 u77 77) 79),(R u79 (R Z776 u77 77) 79)⟩,⟨(R Z1759 u106 106),(R Z5374 u103 103),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u109 (R u79 Z2421 79) 109),(R Z5792 u103 103),(R u109 (R u79 Z2421 79) 109),(R u109 (R u79 Z2421 79) 109)⟩,⟨Z3102,(R Z7249 u10 10),Z3102,Z3102⟩⟩,⟨⟨Z1035,(R Z4559 u103 103),Z1035,Z1035⟩,⟨Z1865,(R Z5464 u86 86),Z1865,Z1865⟩,⟨(R u113 Z2603 113),(R (R Z6292 u64 64) u128 128),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3428,Z7608,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3733,(R (R Z7822 u64 64) u128 128),(R u65 Z115 65)⟩,⟨Z1380,(R (R Z4807 u72 72) u86 86),Z1380,Z1380⟩,⟨Z2054,Z5593,Z2054,Z2054⟩,⟨Z2815,Z6858,Z2815,Z2815⟩⟩,⟨⟨Z357,(R Z4004 u72 72),Z357,Z357⟩,⟨(R u29 (R u14 Z1508 14) 29),(R (R Z4880 u72 72) u103 103),(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨(R u42 Z2254 42),(R Z5709 u103 103),(R u42 Z2254 42),(R u42 Z2254 42)⟩,⟨Z3009,(R (R Z7015 u64 64) u128 128),Z3009,Z3009⟩⟩,⟨⟨Z907,Z4430,Z907,Z907⟩,⟨Z1811,Z5406,Z1811,Z1811⟩,⟨(R u49 Z2505 49),(R Z5825 u103 103),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨(R Z3183 u46 46),(R (R (R Z7282 u10 10) u64 64) u128 128),(R Z3183 u46 46),(R Z3183 u46 46)⟩⟩,⟨⟨(R Z1121 u24 24),(R Z4592 u103 103),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1936,(R (R Z5487 u86 86) u103 103),Z1936,Z1936⟩,⟨Z2651,(R (R Z6652 u64 64) u128 128),Z2651,Z2651⟩,⟨Z3500,(R Z7697 u28 28),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u12 Z159 12),Z3769,(R u12 Z159 12),(R u12 Z159 12)⟩,⟨Z1407,(R Z4824 u72 72),Z1407,Z1407⟩,⟨(R Z2133 u106 106),(R Z5617 u103 103),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z2852,(R Z6890 u28 28),Z2852,Z2852⟩⟩,⟨⟨(R (R (R Z507 u76 76) u78 78) u106 106),(R Z4031 u72 72),(R (R (R Z507 u76 76) u78 78) u106 106),(R (R (R Z507 u76 76) u78 78) u106 106)⟩,⟨(R u93 (R u79 Z1582 79) 93),(R Z4902 u72 72),(R u93 (R u79 Z1582 79) 93),(R u93 (R u79 Z1582 79) 93)⟩,⟨(R (R Z2294 u76 76) u106 106),(R Z5730 u103 103),(R (R Z2294 u76 76) u106 106),(R (R Z2294 u76 76) u106 106)⟩,⟨Z3041,Z7101,Z3041,Z3041⟩⟩,⟨⟨Z967,Z4476,Z967,Z967⟩,⟨Z1828,(R Z5427 u86 86),Z1828,Z1828⟩,⟨Z2522,Z5857,Z2522,Z2522⟩,⟨(R Z3258 u128 128),(R (R Z7376 u64 64) u128 128),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨Z1190,(R Z4640 u103 103),Z1190,Z1190⟩,⟨Z1963,Z5511,Z1963,Z1963⟩,⟨Z2674,(R Z6737 u28 28),Z2674,Z2674⟩,⟨Z3570,(R (R (R Z7726 u28 28) u64 64) u128 128),Z3570,Z3570⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3589,Z7733,(R u65 Z19 65)⟩,⟨(R u88 Z1236 88),(R Z4648 u103 103),(R u88 Z1236 88),(R u88 Z1236 88)⟩,⟨Z1970,Z5517,Z1970,Z1970⟩,⟨Z2679,(R Z6751 u10 10),Z2679,Z2679⟩⟩,⟨⟨(R (R Z188 u72 72) u76 76),Z3795,(R (R Z188 u72 72) u76 76),(R (R Z188 u72 72) u76 76)⟩,⟨Z1412,(R Z4829 u72 72),Z1412,Z1412⟩,⟨(R (R u42 (R Z2159 u10 10) 42) u46 46),(R Z5627 u103 103),(R (R u42 (R Z2159 u10 10) 42) u46 46),(R (R u42 (R Z2159 u10 10) 42) u46 46)⟩,⟨Z2869,(R Z6904 u10 10),Z2869,Z2869⟩⟩,⟨⟨Z512,(R Z4040 u72 72),Z512,Z512⟩,⟨(R u93 (R u79 Z1593 79) 93),(R Z5318 u86 86),(R u93 (R u79 Z1593 79) 93),(R u93 (R u79 Z1593 79) 93)⟩,⟨(R u45 Z2307 45),Z5742,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨Z3046,(R (R (R Z7127 u28 28) u64 64) u128 128),Z3046,Z3046⟩⟩,⟨⟨Z983,Z4500,Z983,Z983⟩,⟨Z1833,(R Z5432 u86 86),Z1833,Z1833⟩,⟨(R u49 Z2527 49),Z5862,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3317,(R (R Z7391 u64 64) u128 128),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3644,(R (R Z7762 u64 64) u128 128),(R u1 Z36 1)⟩,⟨Z1304,Z4707,Z1304,Z1304⟩,⟨Z1999,Z5541,Z1999,Z1999⟩,⟨Z2752,(R Z6807 u28 28),Z2752,Z2752⟩⟩,⟨⟨Z247,Z3861,Z247,Z247⟩,⟨(R u29 Z1468 29),(R Z4848 u72 72),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2219,Z5657,Z2219,Z2219⟩,⟨Z2946,Z6950,Z2946,Z2946⟩⟩,⟨⟨(R (R (R u12 (R Z591 u10 10) 12) u16 16) u28 28),Z4306,(R (R (R u12 (R Z591 u10 10) 12) u16 16) u28 28),(R (R (R u12 (R Z591 u10 10) 12) u16 16) u28 28)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5355 u103 103),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2382,Z5777,Z2382,Z2382⟩,⟨Z3082,(R Z7220 u10 10),Z3082,Z3082⟩⟩,⟨⟨Z1023,Z4536,Z1023,Z1023⟩,⟨Z1854,(R Z5451 u86 86),Z1854,Z1854⟩,⟨(R u49 Z2576 49),Z6039,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3361,(R (R Z7551 u64 64) u128 128),Z3361,Z3361⟩⟩⟩,⟨⟨⟨Z87,Z3691,Z7798,Z87⟩,⟨Z1349,(R Z4795 u72 72),Z1349,Z1349⟩,⟨Z2041,Z5576,Z2041,Z2041⟩,⟨Z2787,Z6841,Z2787,Z2787⟩⟩,⟨⟨Z303,Z3885,Z303,Z303⟩,⟨(R u93 Z1495 93),(R Z4867 u72 72),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨Z2241,(R Z5684 u103 103),Z2241,Z2241⟩,⟨(R Z2993 u106 106),Z6992,(R Z2993 u106 106),(R Z2993 u106 106)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4356 u86 86),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1765,Z5380,Z1765,Z1765⟩,⟨(R (R Z2457 u16 16) u46 46),Z5803,(R (R Z2457 u16 16) u46 46),(R (R Z2457 u16 16) u46 46)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z7258 u10 10),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R u29 Z1057 29),Z4572,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1870,(R Z5475 u86 86),Z1870,Z1870⟩,⟨(R u113 Z2614 113),(R (R (R Z6531 u28 28) u64 64) u128 128),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3451,Z7618,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3741,(R (R Z7831 u64 64) u128 128),(R u65 Z126 65)⟩,⟨Z1388,(R (R Z4812 u72 72) u86 86),Z1388,Z1388⟩,⟨Z2070,Z5603,Z2070,Z2070⟩,⟨Z2828,(R (R Z6868 u64 64) u128 128),Z2828,Z2828⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),(R Z4011 u72 72),(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨(R u93 Z1533 93),(R Z4891 u72 72),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u12 Z2260 12),Z5715,(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨Z3026,(R (R Z7026 u64 64) u128 128),Z3026,Z3026⟩⟩,⟨⟨(R Z932 u86 86),Z4449,(R Z932 u86 86),(R Z932 u86 86)⟩,⟨(R Z1817 u103 103),Z5411,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2510 113),(R Z5830 u103 103),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨(R Z3207 u128 128),(R (R Z7331 u64 64) u128 128),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨(R Z1171 u24 24),Z4608,(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨(R Z1946 u46 46),(R Z5498 u86 86),(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨Z2660,(R (R Z6708 u64 64) u128 128),Z2660,Z2660⟩,⟨Z3512,(R (R (R Z7704 u28 28) u64 64) u128 128),Z3512,Z3512⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3614,(R (R Z7740 u64 64) u128 128),(R u65 Z23 65)⟩,⟨(R u88 (R (R Z1251 u72 72) u86 86) 88),Z4683,(R u88 (R (R Z1251 u72 72) u86 86) 88),(R u88 (R (R Z1251 u72 72) u86 86) 88)⟩,⟨Z1974,Z5522,Z1974,Z1974⟩,⟨(R u113 Z2713 113),(R Z6756 u10 10),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R (R Z192 u72 72) u76 76),Z3823,(R (R Z192 u72 72) u76 76),(R (R Z192 u72 72) u76 76)⟩,⟨Z1444,(R Z4834 u72 72),Z1444,Z1444⟩,⟨Z2197,(R Z5631 u103 103),Z2197,Z2197⟩,⟨(R u88 Z2879 88),(R Z6909 u10 10),(R u88 Z2879 88),(R u88 Z2879 88)⟩⟩,⟨⟨(R Z538 u15 15),(R Z4047 u72 72),(R Z538 u15 15),(R Z538 u15 15)⟩,⟨(R (R (R Z1627 u16 16) u24 24) u28 28),(R Z5324 u86 86),(R (R (R Z1627 u16 16) u24 24) u28 28),(R (R (R Z1627 u16 16) u24 24) u28 28)⟩,⟨(R u109 Z2315 109),Z5748,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3050,Z7148,Z3050,Z3050⟩⟩,⟨⟨Z988,Z4514,Z988,Z988⟩,⟨Z1837,(R Z5437 u86 86),Z1837,Z1837⟩,⟨(R u113 Z2549 113),Z5866,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3325,(R Z7490 u28 28),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3651,Z7770,(R u1 Z42 1)⟩,⟨(R (R Z1330 u10 10) u28 28),Z4723,(R (R Z1330 u10 10) u28 28),(R (R Z1330 u10 10) u28 28)⟩,⟨Z2003,Z5554,Z2003,Z2003⟩,⟨Z2763,(R (R Z6817 u64 64) u128 128),Z2763,Z2763⟩⟩,⟨⟨(R u14 Z262 14),Z3873,(R u14 Z262 14),(R u14 Z262 14)⟩,⟨(R u29 Z1473 29),(R Z4853 u72 72),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2224,Z5666,Z2224,Z2224⟩,⟨Z2959,Z6962,Z2959,Z2959⟩⟩,⟨⟨(R (R (R u14 (R Z695 u13 13) 14) u16 16) u46 46),(R Z4327 u86 86),(R (R (R u14 (R Z695 u13 13) 14) u16 16) u46 46),(R (R (R u14 (R Z695 u13 13) 14) u16 16) u46 46)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5364,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u45 Z2393 45),Z5782,(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3092,(R (R Z7240 u10 10) u28 28),Z3092,Z3092⟩⟩,⟨⟨(R u88 Z1028 88),Z4543,(R u88 Z1028 88),(R u88 Z1028 88)⟩,⟨Z1858,(R (R Z5456 u86 86) u103 103),Z1858,Z1858⟩,⟨(R u49 Z2586 49),Z6075,(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3385,(R (R Z7566 u64 64) u128 128),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3710,Z7806,(R u1 Z92 1)⟩,⟨Z1354,(R (R Z4799 u72 72) u86 86),Z1354,Z1354⟩,⟨Z2046,Z5580,Z2046,Z2046⟩,⟨Z2797,Z6848,Z2797,Z2797⟩⟩,⟨⟨(R Z322 u15 15),(R (R Z3992 u72 72) u86 86),(R Z322 u15 15),(R Z322 u15 15)⟩,⟨(R u29 Z1501 29),(R Z4872 u72 72),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u42 Z2245 42),Z5698,(R u42 Z2245 42),(R u42 Z2245 42)⟩,⟨(R Z2997 u106 106),Z7002,(R Z2997 u106 106),(R Z2997 u106 106)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4378,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1786,(R Z5391 u103 103),Z1786,Z1786⟩,⟨(R u80 Z2468 80),Z5811,(R u80 Z2468 80),(R u80 Z2468 80)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z7266 u10 10),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R Z1091 u86 86),Z4579,(R Z1091 u86 86),(R Z1091 u86 86)⟩,⟨(R u109 Z1905 109),(R Z5479 u86 86),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2626,(R (R Z6568 u64 64) u128 128),Z2626,Z2626⟩,⟨Z3456,(R Z7688 u28 28),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3760,(R (R Z7839 u64 64) u128 128),(R u65 Z130 65)⟩,⟨Z1394,(R Z4816 u72 72),Z1394,Z1394⟩,⟨(R (R Z2080 u72 72) u103 103),Z5607,(R (R Z2080 u72 72) u103 103),(R (R Z2080 u72 72) u103 103)⟩,⟨(R Z2837 u103 103),(R (R Z6877 u64 64) u128 128),(R Z2837 u103 103),(R Z2837 u103 103)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4016 u72 72),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u29 Z1555 29),(R Z4895 u72 72),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨Z2274,Z5721,Z2274,Z2274⟩,⟨Z3031,(R (R Z7036 u64 64) u128 128),Z3031,Z3031⟩⟩,⟨⟨Z941,Z4462,Z941,Z941⟩,⟨Z1821,(R Z5419 u86 86),Z1821,Z1821⟩,⟨(R u113 Z2514 113),(R Z5835 u103 103),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3228,Z7353,Z3228,Z3228⟩⟩,⟨⟨(R u88 Z1177 88),Z4620,(R u88 Z1177 88),(R u88 Z1177 88)⟩,⟨Z1951,(R Z5502 u86 86),Z1951,Z1951⟩,⟨Z2666,Z6718,Z2666,Z2666⟩,⟨Z3531,(R Z7708 u28 28),Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3618,Z7746,(R u65 Z27 65)⟩,⟨(R u29 Z1255 29),Z4688,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1980,Z5530,Z1980,Z1980⟩,⟨(R u113 Z2726 113),(R (R (R Z6763 u10 10) u64 64) u128 128),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R Z218 u13 13),Z3830,(R Z218 u13 13),(R Z218 u13 13)⟩,⟨Z1452,(R Z4838 u72 72),Z1452,Z1452⟩,⟨Z2204,Z5643,Z2204,Z2204⟩,⟨(R u49 Z2895 49),(R Z6913 u10 10),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u79 Z556 79),Z4260,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R (R (R (R Z1631 u16 16) u24 24) u28 28) u64 64),Z5335,(R (R (R (R Z1631 u16 16) u24 24) u28 28) u64 64),(R (R (R (R Z1631 u16 16) u24 24) u28 28) u64 64)⟩,⟨(R u109 Z2320 109),Z5752,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3055,(R (R Z7157 u64 64) u128 128),Z3055,Z3055⟩⟩,⟨⟨Z999,Z4520,Z999,Z999⟩,⟨Z1846,(R Z5441 u86 86),Z1846,Z1846⟩,⟨(R u113 Z2553 113),Z5871,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3335,(R Z7513 u28 28),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3675,Z7776,(R u65 Z64 65)⟩,⟨Z1337,Z4732,Z1337,Z1337⟩,⟨Z2033,(R Z5562 u103 103),Z2033,Z2033⟩,⟨Z2774,(R Z6832 u28 28),Z2774,Z2774⟩⟩,⟨⟨Z270,Z3877,Z270,Z270⟩,⟨(R u93 Z1484 93),(R Z4857 u72 72),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2231,(R Z5672 u103 103),Z2231,Z2231⟩,⟨(R u42 Z2966 42),(R Z6982 u28 28),(R u42 Z2966 42),(R u42 Z2966 42)⟩⟩,⟨⟨(R u80 (R u79 Z757 79) 80),(R Z4333 u86 86),(R u80 (R u79 Z757 79) 80),(R u80 (R u79 Z757 79) 80)⟩,⟨Z1735,Z5371,Z1735,Z1735⟩,⟨(R u109 Z2411 109),Z5788,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨(R Z3099 u128 128),(R (R Z7245 u10 10) u28 28),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨(R u88 Z1032 88),Z4551,(R u88 Z1032 88),(R u88 Z1032 88)⟩,⟨Z1862,(R Z5461 u86 86),Z1862,Z1862⟩,⟨(R u49 Z2590 49),(R (R Z6191 u10 10) u28 28),(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3397,(R (R (R Z7587 u28 28) u64 64) u128 128),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3719,(R (R Z7816 u64 64) u128 128),(R u1 Z102 1)⟩,⟨Z1358,(R (R Z4803 u72 72) u86 86),Z1358,Z1358⟩,⟨Z2050,Z5585,Z2050,Z2050⟩,⟨Z2804,(R (R Z6855 u64 64) u128 128),Z2804,Z2804⟩⟩,⟨⟨(R u79 Z343 79),(R Z4000 u72 72),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u29 Z1505 29),(R (R Z4877 u72 72) u103 103),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u12 Z2251 12),Z5705,(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨Z3003,Z7010,Z3003,Z3003⟩⟩,⟨⟨Z900,Z4404,Z900,Z900⟩,⟨Z1799,(R Z5396 u103 103),Z1799,Z1799⟩,⟨(R u80 Z2479 80),Z5816,(R u80 Z2479 80),(R u80 Z2479 80)⟩,⟨(R (R Z3179 u46 46) u64 64),(R Z7273 u10 10),(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨(R Z1117 u24 24),Z4587,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1924,(R (R Z5484 u86 86) u103 103),Z1924,Z1924⟩,⟨Z2648,(R (R Z6628 u64 64) u128 128),Z2648,Z2648⟩,⟨Z3491,(R Z7692 u28 28),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u12 Z152 12),Z3764,(R (R Z7847 u64 64) u128 128),(R u12 Z152 12)⟩,⟨Z1402,(R Z4821 u72 72),Z1402,Z1402⟩,⟨(R u45 (R u42 Z2090 42) 45),Z5612,(R u45 (R u42 Z2090 42) 45),(R u45 (R u42 Z2090 42) 45)⟩,⟨Z2841,(R Z6884 u10 10),Z2841,Z2841⟩⟩,⟨⟨(R u65 Z447 65),(R Z4027 u72 72),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u29 Z1568 29),(R Z4899 u72 72),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R (R Z2291 u76 76) u106 106),(R Z5726 u103 103),(R (R Z2291 u76 76) u106 106),(R (R Z2291 u76 76) u106 106)⟩,⟨Z3035,Z7089,Z3035,Z3035⟩⟩,⟨⟨Z959,Z4472,Z959,Z959⟩,⟨Z1825,(R (R Z5423 u86 86) u103 103),Z1825,Z1825⟩,⟨(R u113 Z2518 113),Z5854,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨(R Z3235 u64 64),(R (R Z7369 u64 64) u128 128),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u88 Z1181 88),(R Z4632 u103 103),(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨Z1957,(R Z5506 u86 86),Z1957,Z1957⟩,⟨Z2671,(R (R Z6730 u64 64) u128 128),Z2671,Z2671⟩,⟨Z3540,(R (R (R Z7717 u28 28) u64 64) u128 128),Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3633,(R (R Z7753 u64 64) u128 128),(R u65 Z31 65)⟩,⟨(R u93 Z1286 93),Z4700,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1987,(R Z5534 u103 103),Z1987,Z1987⟩,⟨Z2747,(R Z6795 u28 28),Z2747,Z2747⟩⟩,⟨⟨(R u65 Z232 65),Z3857,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1462 u76 76),(R Z4844 u72 72),(R Z1462 u76 76),(R Z1462 u76 76)⟩,⟨Z2212,Z5649,Z2212,Z2212⟩,⟨(R u113 Z2928 113),(R Z6921 u28 28),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R (R (R u12 (R Z586 u10 10) 12) u16 16) u28 28),Z4280,(R (R (R u12 (R Z586 u10 10) 12) u16 16) u28 28),(R (R (R u12 (R Z586 u10 10) 12) u16 16) u28 28)⟩,⟨(R u88 (R u80 Z1649 80) 88),Z5349,(R u88 (R u80 Z1649 80) 88),(R u88 (R u80 Z1649 80) 88)⟩,⟨(R u109 (R Z2328 u77 77) 109),(R Z5763 u103 103),(R u109 (R Z2328 u77 77) 109),(R u109 (R Z2328 u77 77) 109)⟩,⟨(R (R Z3077 u28 28) u64 64),(R (R (R Z7187 u10 10) u64 64) u128 128),(R (R Z3077 u28 28) u64 64),(R (R Z3077 u28 28) u64 64)⟩⟩,⟨⟨Z1017,Z4530,Z1017,Z1017⟩,⟨Z1850,(R Z5445 u86 86),Z1850,Z1850⟩,⟨(R u113 Z2557 113),(R Z5988 u28 28),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3351,Z7535,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3682,(R (R Z7786 u64 64) u128 128),(R u65 Z68 65)⟩,⟨Z1345,(R Z4788 u72 72),Z1345,Z1345⟩,⟨Z2037,Z5572,Z2037,Z2037⟩,⟨(R Z2783 u86 86),(R Z6837 u28 28),(R Z2783 u86 86),(R Z2783 u86 86)⟩⟩,⟨⟨(R (R (R Z297 u72 72) u78 78) u86 86),Z3881,(R (R (R Z297 u72 72) u78 78) u86 86),(R (R (R Z297 u72 72) u78 78) u86 86)⟩,⟨(R u93 Z1489 93),(R Z4862 u72 72),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2237,Z5677,Z2237,Z2237⟩,⟨Z2983,(R Z6986 u28 28),Z2983,Z2983⟩⟩,⟨⟨(R u80 (R u79 Z813 79) 80),(R Z4345 u86 86),(R u80 (R u79 Z813 79) 80),(R u80 (R u79 Z813 79) 80)⟩,⟨(R Z1760 u106 106),Z5376,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u109 (R u79 Z2424 79) 109),(R Z5793 u103 103),(R u109 (R u79 Z2424 79) 109),(R u109 (R u79 Z2424 79) 109)⟩,⟨(R Z3103 u128 128),(R Z7250 u10 10),(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨Z1039,(R Z4560 u103 103),Z1039,Z1039⟩,⟨Z1866,(R Z5467 u86 86),Z1866,Z1866⟩,⟨(R u113 Z2604 113),(R (R Z6400 u64 64) u128 128),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3433,(R (R Z7611 u64 64) u128 128),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3735,Z7823,(R u65 Z116 65)⟩,⟨(R Z1382 u28 28),(R (R Z4808 u72 72) u86 86),(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨Z2055,Z5598,Z2055,Z2055⟩,⟨Z2817,Z6861,Z2817,Z2817⟩⟩,⟨⟨Z360,(R Z4006 u72 72),Z360,Z360⟩,⟨(R u29 Z1509 29),(R (R Z4881 u72 72) u103 103),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u42 (R u12 Z2255 12) 42),Z5711,(R u42 (R u12 Z2255 12) 42),(R u42 (R u12 Z2255 12) 42)⟩,⟨Z3012,Z7016,Z3012,Z3012⟩⟩,⟨⟨Z923,Z4434,Z923,Z923⟩,⟨(R Z1812 u103 103),Z5407,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2506 113),(R Z5826 u103 103),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3201,(R (R (R Z7291 u10 10) u64 64) u128 128),Z3201,Z3201⟩⟩,⟨⟨Z1148,Z4600,Z1148,Z1148⟩,⟨Z1937,(R Z5494 u86 86),Z1937,Z1937⟩,⟨Z2652,Z6656,Z2652,Z2652⟩,⟨Z3501,(R Z7698 u28 28),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u12 Z161 12),Z3773,(R u12 Z161 12),(R u12 Z161 12)⟩,⟨Z1408,(R Z4825 u72 72),Z1408,Z1408⟩,⟨(R u42 Z2138 42),Z5619,(R u42 Z2138 42),(R u42 Z2138 42)⟩,⟨(R Z2863 u24 24),Z6894,(R Z2863 u24 24),(R Z2863 u24 24)⟩⟩,⟨⟨(R (R (R Z508 u76 76) u78 78) u106 106),(R Z4032 u72 72),(R (R (R Z508 u76 76) u78 78) u106 106),(R (R (R Z508 u76 76) u78 78) u106 106)⟩,⟨(R u93 Z1583 93),(R Z4903 u72 72),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u45 Z2302 45),(R Z5731 u103 103),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3042,Z7103,Z3042,Z3042⟩⟩,⟨⟨Z971,Z4480,Z971,Z971⟩,⟨Z1829,(R Z5428 u86 86),Z1829,Z1829⟩,⟨(R u49 Z2523 49),Z5858,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨(R Z3259 u128 128),Z7378,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨Z1193,(R Z4642 u103 103),Z1193,Z1193⟩,⟨Z1966,Z5512,Z1966,Z1966⟩,⟨Z2675,Z6742,Z2675,Z2675⟩,⟨Z3572,(R Z7728 u28 28),Z3572,Z3572⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3591,Z7734,(R u65 Z20 65)⟩,⟨(R u88 Z1245 88),Z4675,(R u88 Z1245 88),(R u88 Z1245 88)⟩,⟨Z1971,Z5519,Z1971,Z1971⟩,⟨Z2680,(R (R Z6753 u10 10) u28 28),Z2680,Z2680⟩⟩,⟨⟨(R (R Z189 u72 72) u76 76),Z3799,(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨Z1440,(R (R Z4830 u72 72) u103 103),Z1440,Z1440⟩,⟨(R (R u42 (R Z2161 u10 10) 42) u46 46),(R Z5628 u103 103),(R (R u42 (R Z2161 u10 10) 42) u46 46),(R (R u42 (R Z2161 u10 10) 42) u46 46)⟩,⟨(R u88 Z2870 88),(R (R Z6906 u10 10) u28 28),(R u88 Z2870 88),(R u88 Z2870 88)⟩⟩,⟨⟨(R u12 Z515 12),(R Z4042 u72 72),(R u12 Z515 12),(R u12 Z515 12)⟩,⟨(R u93 Z1594 93),(R (R Z5319 u86 86) u103 103),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R (R u45 (R Z2312 u13 13) 45) u46 46),Z5743,(R (R u45 (R Z2312 u13 13) 45) u46 46),(R (R u45 (R Z2312 u13 13) 45) u46 46)⟩,⟨Z3047,(R (R Z7136 u64 64) u128 128),Z3047,Z3047⟩⟩,⟨⟨Z984,Z4503,Z984,Z984⟩,⟨Z1834,(R Z5433 u86 86),Z1834,Z1834⟩,⟨(R u49 Z2528 49),Z5863,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3318,(R (R Z7394 u64 64) u128 128),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3645,(R (R Z7765 u64 64) u128 128),(R u1 Z38 1)⟩,⟨Z1307,Z4708,Z1307,Z1307⟩,⟨Z2000,Z5545,Z2000,Z2000⟩,⟨Z2754,Z6810,Z2754,Z2754⟩⟩,⟨⟨(R u14 Z249 14),Z3864,(R u14 Z249 14),(R u14 Z249 14)⟩,⟨(R u29 Z1469 29),(R Z4849 u72 72),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨Z2220,Z5660,Z2220,Z2220⟩,⟨Z2947,Z6955,Z2947,Z2947⟩⟩,⟨⟨(R (R u14 (R (R Z692 u10 10) u13 13) 14) u16 16),Z4308,(R (R u14 (R (R Z692 u10 10) u13 13) 14) u16 16),(R (R u14 (R (R Z692 u10 10) u13 13) 14) u16 16)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5357,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u45 Z2383 45),Z5778,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3086,(R (R (R Z7226 u10 10) u64 64) u128 128),Z3086,Z3086⟩⟩,⟨⟨Z1024,Z4538,Z1024,Z1024⟩,⟨Z1855,(R Z5452 u86 86),Z1855,Z1855⟩,⟨(R u49 Z2577 49),(R Z6059 u28 28),(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3375,Z7552,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3694,Z7799,(R u1 Z89 1)⟩,⟨Z1351,(R Z4796 u72 72),Z1351,Z1351⟩,⟨Z2043,Z5577,Z2043,Z2043⟩,⟨Z2791,Z6842,Z2791,Z2791⟩⟩,⟨⟨Z306,Z3886,Z306,Z306⟩,⟨(R u93 Z1497 93),(R (R Z4868 u72 72) u103 103),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨Z2242,(R Z5685 u103 103),Z2242,Z2242⟩,⟨Z2994,Z6994,Z2994,Z2994⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4362 u86 86),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1770,Z5381,Z1770,Z1770⟩,⟨(R (R (R Z2458 u16 16) u46 46) u64 64),Z5804,(R (R (R Z2458 u16 16) u46 46) u64 64),(R (R (R Z2458 u16 16) u46 46) u64 64)⟩,⟨(R u45 (R u29 Z3124 29) 45),(R Z7259 u10 10),(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩,⟨⟨(R u93 Z1082 93),Z4574,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1871,(R Z5476 u86 86),Z1871,Z1871⟩,⟨(R u113 Z2615 113),(R (R (R Z6532 u28 28) u64 64) u128 128),(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3452,(R (R Z7622 u64 64) u128 128),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3756,(R (R Z7832 u64 64) u128 128),(R u65 Z127 65)⟩,⟨Z1389,(R Z4813 u72 72),Z1389,Z1389⟩,⟨Z2073,Z5604,Z2073,Z2073⟩,⟨Z2831,Z6869,Z2831,Z2831⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),(R Z4012 u72 72),(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨(R (R Z1552 u78 78) u86 86),(R Z4892 u72 72),(R (R Z1552 u78 78) u86 86),(R (R Z1552 u78 78) u86 86)⟩,⟨(R u12 Z2261 12),Z5716,(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨Z3028,(R (R Z7030 u64 64) u128 128),Z3028,Z3028⟩⟩,⟨⟨Z933,Z4451,Z933,Z933⟩,⟨Z1818,Z5415,Z1818,Z1818⟩,⟨(R u113 Z2511 113),(R Z5832 u103 103),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨(R Z3208 u128 128),(R Z7343 u28 28),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨(R Z1172 u24 24),Z4612,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R Z1948 u46 46),(R Z5499 u86 86),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨Z2661,(R (R Z6712 u64 64) u128 128),Z2661,Z2661⟩,⟨Z3514,(R Z7705 u28 28),Z3514,Z3514⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3615,Z7741,(R u65 Z24 65)⟩,⟨(R u88 (R Z1252 u72 72) 88),Z4684,(R u88 (R Z1252 u72 72) 88),(R u88 (R Z1252 u72 72) 88)⟩,⟨Z1975,(R Z5524 u103 103),Z1975,Z1975⟩,⟨(R u113 Z2714 113),(R Z6757 u10 10),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R (R Z193 u72 72) u76 76),Z3826,(R (R Z193 u72 72) u76 76),(R (R Z193 u72 72) u76 76)⟩,⟨Z1446,(R Z4835 u72 72),Z1446,Z1446⟩,⟨Z2198,Z5638,Z2198,Z2198⟩,⟨(R u88 Z2882 88),(R Z6910 u10 10),(R u88 Z2882 88),(R u88 Z2882 88)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4048 u72 72),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R (R (R Z1628 u24 24) u28 28) u64 64),(R Z5325 u86 86),(R (R (R Z1628 u24 24) u28 28) u64 64),(R (R (R Z1628 u24 24) u28 28) u64 64)⟩,⟨(R u109 Z2316 109),Z5749,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3051,Z7150,Z3051,Z3051⟩⟩,⟨⟨Z989,Z4515,Z989,Z989⟩,⟨Z1838,(R Z5438 u86 86),Z1838,Z1838⟩,⟨(R u113 Z2550 113),Z5867,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3327,Z7494,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3652,Z7771,(R u1 Z45 1)⟩,⟨(R (R Z1333 u10 10) u28 28),Z4724,(R (R Z1333 u10 10) u28 28),(R (R Z1333 u10 10) u28 28)⟩,⟨Z2030,Z5556,Z2030,Z2030⟩,⟨Z2768,(R Z6829 u28 28),Z2768,Z2768⟩⟩,⟨⟨Z263,Z3874,Z263,Z263⟩,⟨(R u29 Z1474 29),(R Z4854 u72 72),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2225,Z5667,Z2225,Z2225⟩,⟨Z2961,Z6963,Z2961,Z2961⟩⟩,⟨⟨(R (R u14 (R (R Z696 u10 10) u13 13) 14) u46 46),(R Z4328 u86 86),(R (R u14 (R (R Z696 u10 10) u13 13) 14) u46 46),(R (R u14 (R (R Z696 u10 10) u13 13) 14) u46 46)⟩,⟨Z1712,Z5367,Z1712,Z1712⟩,⟨(R u45 Z2394 45),Z5783,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3093,(R (R Z7241 u10 10) u28 28),Z3093,Z3093⟩⟩,⟨⟨Z1029,Z4546,Z1029,Z1029⟩,⟨Z1859,(R Z5458 u86 86),Z1859,Z1859⟩,⟨(R u49 Z2587 49),Z6084,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3390,(R Z7579 u28 28),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3712,(R (R Z7807 u64 64) u128 128),(R u1 Z99 1)⟩,⟨Z1355,(R (R Z4800 u72 72) u86 86),Z1355,Z1355⟩,⟨Z2047,Z5582,Z2047,Z2047⟩,⟨Z2801,Z6849,Z2801,Z2801⟩⟩,⟨⟨Z323,(R Z3996 u72 72),Z323,Z323⟩,⟨(R u29 Z1502 29),(R Z4873 u72 72),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u42 (R u12 Z2246 12) 42),Z5699,(R u42 (R u12 Z2246 12) 42),(R u42 (R u12 Z2246 12) 42)⟩,⟨(R Z2998 u106 106),Z7003,(R Z2998 u106 106),(R Z2998 u106 106)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4401,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1788,(R Z5392 u103 103),Z1788,Z1788⟩,⟨(R u80 Z2470 80),Z5812,(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z7268 u10 10),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z1102,Z4580,Z1102,Z1102⟩,⟨(R u109 Z1906 109),(R Z5480 u86 86),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2628,(R (R Z6599 u64 64) u128 128),Z2628,Z2628⟩,⟨Z3458,(R Z7689 u28 28),Z3458,Z3458⟩⟩⟩,⟨⟨⟨Z141,Z3761,(R (R Z7841 u64 64) u128 128),Z141⟩,⟨Z1395,(R Z4817 u72 72),Z1395,Z1395⟩,⟨(R (R Z2081 u72 72) u103 103),Z5608,(R (R Z2081 u72 72) u103 103),(R (R Z2081 u72 72) u103 103)⟩,⟨(R Z2838 u103 103),(R (R Z6880 u64 64) u128 128),(R Z2838 u103 103),(R Z2838 u103 103)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4018 u72 72) u103 103),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u29 Z1557 29),(R Z4896 u72 72),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨Z2276,Z5722,Z2276,Z2276⟩,⟨Z3032,(R (R Z7067 u64 64) u128 128),Z3032,Z3032⟩⟩,⟨⟨Z953,Z4466,Z953,Z953⟩,⟨Z1822,(R Z5420 u86 86),Z1822,Z1822⟩,⟨(R u113 Z2515 113),(R Z5836 u103 103),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨(R Z3232 u64 64),Z7356,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u88 Z1178 88),(R Z4627 u103 103),(R u88 Z1178 88),(R u88 Z1178 88)⟩,⟨Z1953,(R Z5503 u86 86),Z1953,Z1953⟩,⟨Z2667,(R Z6720 u28 28),Z2667,Z2667⟩,⟨Z3533,(R Z7710 u28 28),Z3533,Z3533⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3619,(R (R Z7747 u64 64) u128 128),(R u65 Z28 65)⟩,⟨(R u29 Z1266 29),Z4694,(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨Z1983,Z5531,Z1983,Z1983⟩,⟨Z2731,(R Z6768 u28 28),Z2731,Z2731⟩⟩,⟨⟨(R u65 Z221 65),Z3831,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1454,(R Z4839 u72 72),Z1454,Z1454⟩,⟨Z2209,Z5644,Z2209,Z2209⟩,⟨(R u49 Z2907 49),(R Z6914 u10 10),(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨(R u79 Z557 79),Z4270,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R (R (R (R Z1632 u16 16) u24 24) u28 28) u64 64),Z5342,(R (R (R (R Z1632 u16 16) u24 24) u28 28) u64 64),(R (R (R (R Z1632 u16 16) u24 24) u28 28) u64 64)⟩,⟨(R u109 Z2322 109),(R Z5753 u103 103),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3060,(R (R Z7162 u64 64) u128 128),Z3060,Z3060⟩⟩,⟨⟨Z1005,(R Z4522 u103 103),Z1005,Z1005⟩,⟨Z1847,(R Z5442 u86 86),Z1847,Z1847⟩,⟨(R u113 Z2554 113),Z5872,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3337,(R Z7518 u28 28),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3677,(R (R Z7781 u64 64) u128 128),(R u65 Z65 65)⟩,⟨Z1342,(R (R Z4784 u72 72) u86 86),Z1342,Z1342⟩,⟨Z2034,(R Z5563 u103 103),Z2034,Z2034⟩,⟨Z2777,(R Z6833 u28 28),Z2777,Z2777⟩⟩,⟨⟨(R (R (R Z294 u72 72) u78 78) u86 86),Z3878,(R (R (R Z294 u72 72) u78 78) u86 86),(R (R (R Z294 u72 72) u78 78) u86 86)⟩,⟨(R u93 Z1485 93),(R Z4858 u72 72),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2232,Z5674,Z2232,Z2232⟩,⟨Z2973,(R Z6983 u28 28),Z2973,Z2973⟩⟩,⟨⟨(R u80 (R u79 Z758 79) 80),(R Z4334 u86 86),(R u80 (R u79 Z758 79) 80),(R u80 (R u79 Z758 79) 80)⟩,⟨Z1750,Z5372,Z1750,Z1750⟩,⟨(R u109 (R u79 Z2412 79) 109),(R Z5790 u103 103),(R u109 (R u79 Z2412 79) 109),(R u109 (R u79 Z2412 79) 109)⟩,⟨(R Z3100 u128 128),(R (R (R (R Z7247 u10 10) u28 28) u64 64) u128 128),(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨(R u88 Z1033 88),Z4555,(R u88 Z1033 88),(R u88 Z1033 88)⟩,⟨Z1863,(R Z5462 u86 86),Z1863,Z1863⟩,⟨(R u49 Z2591 49),(R Z6207 u10 10),(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3399,(R (R Z7604 u64 64) u128 128),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3721,(R (R Z7817 u64 64) u128 128),(R u1 Z103 1)⟩,⟨Z1359,(R (R Z4804 u72 72) u86 86),Z1359,Z1359⟩,⟨Z2051,Z5586,Z2051,Z2051⟩,⟨Z2805,Z6856,Z2805,Z2805⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R Z4002 u72 72),(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨(R u29 (R u14 Z1506 14) 29),(R (R Z4878 u72 72) u103 103),(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨(R u12 Z2252 12),Z5707,(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨Z3005,Z7011,Z3005,Z3005⟩⟩,⟨⟨Z901,Z4422,Z901,Z901⟩,⟨Z1800,Z5403,Z1800,Z1800⟩,⟨(R Z2482 u128 128),(R Z5823 u103 103),(R Z2482 u128 128),(R Z2482 u128 128)⟩,⟨(R (R Z3181 u46 46) u64 64),(R (R (R Z7277 u10 10) u64 64) u128 128),(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩,⟨⟨(R Z1118 u24 24),Z4588,(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z1925,(R (R Z5485 u86 86) u103 103),Z1925,Z1925⟩,⟨Z2649,Z6636,Z2649,Z2649⟩,⟨Z3495,(R Z7695 u28 28),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u12 Z156 12),Z3765,(R (R Z7848 u64 64) u128 128),(R u12 Z156 12)⟩,⟨Z1404,(R Z4822 u72 72),Z1404,Z1404⟩,⟨(R u109 Z2121 109),Z5614,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2843,Z6887,Z2843,Z2843⟩⟩,⟨⟨(R Z455 u77 77),(R Z4028 u72 72),(R Z455 u77 77),(R Z455 u77 77)⟩,⟨(R u93 Z1580 93),(R Z4900 u72 72),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R (R Z2292 u76 76) u106 106),(R Z5728 u103 103),(R (R Z2292 u76 76) u106 106),(R (R Z2292 u76 76) u106 106)⟩,⟨Z3037,Z7091,Z3037,Z3037⟩⟩,⟨⟨Z960,Z4474,Z960,Z960⟩,⟨Z1826,(R Z5425 u86 86),Z1826,Z1826⟩,⟨(R u113 Z2519 113),Z5855,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3237,Z7371,Z3237,Z3237⟩⟩,⟨⟨(R u88 Z1184 88),(R Z4636 u103 103),(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨Z1960,(R Z5507 u86 86),Z1960,Z1960⟩,⟨Z2672,Z6734,Z2672,Z2672⟩,⟨Z3564,(R Z7719 u28 28),Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3635,Z7754,(R u65 Z32 65)⟩,⟨(R u93 Z1287 93),Z4701,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z1990,Z5536,Z1990,Z1990⟩,⟨Z2748,Z6799,Z2748,Z2748⟩⟩,⟨⟨(R u65 Z233 65),Z3858,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1463 u76 76),(R Z4845 u72 72),(R Z1463 u76 76),(R Z1463 u76 76)⟩,⟨Z2214,Z5653,Z2214,Z2214⟩,⟨(R u113 Z2933 113),(R (R Z6931 u64 64) u128 128),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R (R u12 (R Z587 u10 10) 12) u16 16),(R Z4284 u103 103),(R (R u12 (R Z587 u10 10) 12) u16 16),(R (R u12 (R Z587 u10 10) 12) u16 16)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5350,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u109 Z2357 109),(R Z5764 u103 103),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R (R Z3078 u28 28) u64 64),(R Z7205 u10 10),(R (R Z3078 u28 28) u64 64),(R (R Z3078 u28 28) u64 64)⟩⟩,⟨⟨(R u88 Z1020 88),Z4531,(R u88 Z1020 88),(R u88 Z1020 88)⟩,⟨Z1851,(R (R Z5446 u86 86) u103 103),Z1851,Z1851⟩,⟨(R u113 Z2558 113),Z6008,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3352,(R (R Z7538 u64 64) u128 128),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3684,(R (R Z7790 u64 64) u128 128),(R u65 Z69 65)⟩,⟨Z1346,(R Z4790 u72 72),Z1346,Z1346⟩,⟨Z2038,Z5573,Z2038,Z2038⟩,⟨(R Z2784 u86 86),(R (R (R Z6838 u28 28) u64 64) u128 128),(R Z2784 u86 86),(R Z2784 u86 86)⟩⟩,⟨⟨(R (R Z298 u78 78) u86 86),Z3882,(R (R Z298 u78 78) u86 86),(R (R Z298 u78 78) u86 86)⟩,⟨(R u93 Z1490 93),(R Z4863 u72 72),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2238,Z5679,Z2238,Z2238⟩,⟨Z2985,(R Z6987 u28 28),Z2985,Z2985⟩⟩,⟨⟨(R u80 (R (R (R Z829 u72 72) u76 76) u78 78) 80),(R Z4350 u86 86),(R u80 (R (R (R Z829 u72 72) u76 76) u78 78) 80),(R u80 (R (R (R Z829 u72 72) u76 76) u78 78) 80)⟩,⟨Z1761,Z5377,Z1761,Z1761⟩,⟨Z2435,(R Z5794 u103 103),Z2435,Z2435⟩,⟨(R Z3104 u128 128),(R Z7251 u10 10),(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨Z1042,Z4566,Z1042,Z1042⟩,⟨Z1867,(R Z5468 u86 86),Z1867,Z1867⟩,⟨(R u113 Z2605 113),(R (R Z6448 u64 64) u128 128),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3434,Z7612,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3737,Z7824,(R u65 Z117 65)⟩,⟨(R Z1383 u28 28),(R (R Z4809 u72 72) u86 86),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨Z2056,Z5599,Z2056,Z2056⟩,⟨Z2818,(R (R Z6862 u64 64) u128 128),Z2818,Z2818⟩⟩,⟨⟨Z366,(R Z4007 u72 72),Z366,Z366⟩,⟨(R u29 (R u14 Z1510 14) 29),(R (R Z4882 u72 72) u103 103),(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,⟨(R u42 (R u12 Z2257 12) 42),Z5712,(R u42 (R u12 Z2257 12) 42),(R u42 (R u12 Z2257 12) 42)⟩,⟨Z3017,Z7017,Z3017,Z3017⟩⟩,⟨⟨Z924,Z4436,Z924,Z924⟩,⟨(R Z1813 u103 103),Z5408,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2507 113),(R Z5827 u103 103),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3202,(R (R (R Z7292 u10 10) u64 64) u128 128),Z3202,Z3202⟩⟩,⟨⟨Z1167,Z4602,Z1167,Z1167⟩,⟨Z1940,(R Z5495 u86 86),Z1940,Z1940⟩,⟨Z2653,(R (R Z6672 u64 64) u128 128),Z2653,Z2653⟩,⟨Z3503,(R Z7699 u28 28),Z3503,Z3503⟩⟩⟩,⟨⟨⟨Z164,Z3774,Z164,Z164⟩,⟨Z1409,(R Z4826 u72 72),Z1409,Z1409⟩,⟨(R u42 Z2144 42),Z5620,(R u42 Z2144 42),(R u42 Z2144 42)⟩,⟨(R (R Z2864 u24 24) u64 64),(R (R Z6900 u64 64) u128 128),(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),(R Z4034 u72 72),(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨(R u93 Z1590 93),(R Z5315 u86 86),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u45 Z2303 45),Z5739,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3043,(R Z7119 u28 28),Z3043,Z3043⟩⟩,⟨⟨Z972,(R Z4483 u103 103),Z972,Z972⟩,⟨Z1830,(R Z5429 u86 86),Z1830,Z1830⟩,⟨(R u49 Z2524 49),Z5859,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R Z3260 u128 128),(R (R Z7382 u64 64) u128 128),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨Z1200,(R Z4643 u103 103),Z1200,Z1200⟩,⟨Z1967,(R Z5513 u103 103),Z1967,Z1967⟩,⟨Z2676,Z6746,Z2676,Z2676⟩,⟨Z3575,(R (R (R Z7729 u28 28) u64 64) u128 128),Z3575,Z3575⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30906 ok30906)
