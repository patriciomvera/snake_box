import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1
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
private def s29327 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3178861) (lf 1108004263508508752) (lf 57349)) (node (lf 10847144904496058220550) (lf 98966247473176) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 44535120453641) (lf 8265105211006091182126) (lf 44535120453641) (lf 44535120453641)) (node (lf 9076870068535266164902) (lf 1130537662458789992) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 4899282953) (lf 810737553593761820) (lf 4899282953) (lf 4899282953)) (node (lf 1062952877763674276) (lf 7896017197248293535772) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 62128917192777) (lf 1135039055815114828) (lf 62128917192777) (lf 62128917192777)) (node (lf 7584211053) (lf 90169349013516) (lf 7584211053) (lf 7584211053))) (node (node (lf 10134659219) (lf 1008900885470511148) (lf 10134659219) (lf 10134659219)) (node (lf 9002839869819446395028) (lf 131951999451166) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 123709622509769) (lf 1130494775867523092) (lf 123709622509769) (lf 123709622509769)) (node (lf 1711436585663037532) (lf 107763145932836) (lf 1711436585663037532) (lf 1711436585663037532))) (node (node (lf 119307280507017) (lf 1135012670153392192) (lf 119307280507017) (lf 119307280507017)) (node (lf 12684992669) (lf 8855446054063609479208) (lf 12684992669) (lf 12684992669)) (node (lf 123709958095064) (lf 1130504672680280102) (lf 123709958095064) (lf 123709958095064)) (node (lf 3309861) (lf 17181884534) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1597587) (lf 3219847) (lf 1597587) (lf 1597587)) (node (lf 2751782921) (lf 1080947480969445400) (lf 2751782921) (lf 2751782921)) (node (lf 119310502125765) (lf 1008905279020564532) (lf 119310502125765) (lf 119310502125765)) (node (lf 1049465172316979368) (lf 666607517010395144) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 1006739467) (lf 1134992876326379548) (lf 1006739467) (lf 1006739467)) (node (lf 1071961176664260774) (lf 9298023790048298139676) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 16443482329) (lf 1130512367248523272) (lf 16443482329) (lf 16443482329)) (node (lf 140753663541480) (lf 1153029266142167052) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 99516339626131) (lf 1080959579020197934) (lf 99516339626131) (lf 99516339626131)) (node (lf 106115288604825) (lf 8855401012569777553438) (lf 106115288604825) (lf 106115288604825)) (node (lf 2056413) (lf 137998776270870) (lf 2056413) (lf 2056413)) (node (lf 141304224686273) (lf 17181229094) (lf 141304224686273) (lf 141304224686273))) (node (node (lf 1269907) (lf 123151745384515) (lf 1269907) (lf 1269907)) (node (lf 141300197744825) (lf 105564659515436) (lf 141300197744825) (lf 141300197744825)) (node (lf 1925315) (lf 138001057972280) (lf 1925315) (lf 1925315)) (node (lf 3440961) (lf 8560172046994641551398) (lf 3440961) (lf 3440961)))) (node (node (node (lf 10000375941) (lf 734173610880778264) (lf 10000375941) (lf 10000375941)) (node (lf 92919941079177) (lf 8855148809891132719132) (lf 92919941079177) (lf 92919941079177)) (node (lf 1663051) (lf 117661166649416) (lf 1663051) (lf 1663051)) (node (lf 110016824881924623630630988) (lf 7231871349203642138632) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 95118293049477) (lf 963877533244899358) (lf 95118293049477) (lf 95118293049477)) (node (lf 532525) (lf 92369580261406) (lf 532525) (lf 532525)) (node (lf 65426780905495) (lf 1130504670935449612) (lf 65426780905495) (lf 65426780905495)) (node (lf 16980549861) (lf 828740402130911246) (lf 16980549861) (lf 16980549861))) (node (node (lf 47830433718279) (lf 1080962877555081268) (lf 47830433718279) (lf 47830433718279)) (node (lf 1548459) (lf 783718699239850024) (lf 1548459) (lf 1548459)) (node (lf 8389369933) (lf 16845946950) (lf 8389369933) (lf 8389369933)) (node (lf 3514795) (lf 130855037943876) (lf 3514795) (lf 3514795))) (node (node (lf 999903581552459926) (lf 1135039060579942512) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1728707) (lf 963864884029259820) (lf 1728707) (lf 1728707)) (node (lf 15906709733) (lf 1130533261996294212) (lf 15906709733) (lf 15906709733)) (node (lf 3391821) (lf 1107986671322398776) (lf 3391821) (lf 3391821)))) (node (node (node (lf 4765048839) (lf 1008889885857701912) (lf 4765048839) (lf 4765048839)) (node (lf 11611234443) (lf 774704902915325980) (lf 11611234443) (lf 11611234443)) (node (lf 13624729743) (lf 1135012667535753280) (lf 13624729743) (lf 13624729743)) (node (lf 1957999) (lf 8560181037701221892104) (lf 1957999) (lf 1957999))) (node (node (lf 11745353871) (lf 963877533915988008) (lf 11745353871) (lf 11745353871)) (node (lf 64324987297813) (lf 95668115193886) (lf 64324987297813) (lf 64324987297813)) (node (lf 9076770979996205891734) (lf 1130504671069667342) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 7986913337) (lf 882786896194338836) (lf 7986913337) (lf 7986913337))) (node (node (lf 1253401) (lf 15033983072) (lf 1253401) (lf 1253401)) (node (lf 4362575917) (lf 864783492532666408) (lf 4362575917) (lf 4362575917)) (node (lf 15101321431) (lf 2097307) (lf 15101321431) (lf 15101321431)) (node (lf 3375389) (lf 16509747280) (lf 3375389) (lf 3375389))) (node (node (lf 95119098552453) (lf 92369177608216) (lf 95119098552453) (lf 95119098552453)) (node (lf 98531217821732469624815622) (lf 11677564974) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7986864231) (lf 138003205521488) (lf 7986864231) (lf 7986864231)) (node (lf 3539291) (lf 8560262135479863541828) (lf 3539291) (lf 3539291))))) (node (node (node (node (lf 1138821) (lf 3211631) (lf 140753058463824) (lf 1138821)) (node (lf 127005338427527) (lf 109961363914776) (lf 127005338427527) (lf 127005338427527)) (node (lf 48933703852101) (lf 9298167915131978907694) (lf 48933703852101) (lf 48933703852101)) (node (lf 7047028777) (lf 1130537662727225452) (lf 7047028777) (lf 7047028777))) (node (node (lf 110512261111943) (lf 864780749122306076) (lf 110512261111943) (lf 110512261111943)) (node (lf 1062952877763625100) (lf 105563585773596) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 12396716473473078755400) (lf 9298240000213807661152) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 62129722695761) (lf 9395896332) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 7748434236364146507923) (lf 1135001675037114412) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 35737953542169) (lf 7896071241543333707806) (lf 35737953542169) (lf 35737953542169)) (node (lf 15101272217) (lf 85222083919892) (lf 15101272217) (lf 15101272217)) (node (lf 141304224719085) (lf 127554355527716) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 119309428007061) (lf 109956263641155) (lf 119309428007061) (lf 119309428007061)) (node (lf 4362592303) (lf 783720898263105580) (lf 4362592303) (lf 4362592303)) (node (lf 140752589652184) (lf 91269867634726) (lf 140752589652184) (lf 140752589652184)) (node (lf 3260711) (lf 9002758795676143108132) (lf 3260711) (lf 3260711)))) (node (node (node (lf 2483101701) (lf 3473789) (lf 2483101701) (lf 2483101701)) (node (lf 57727112241161) (lf 9298122867041077215256) (lf 57727112241161) (lf 57727112241161)) (node (lf 119310502125705) (lf 8855401024664405458996) (lf 119310502125705) (lf 119310502125705)) (node (lf 16040960235) (lf 90169080578056) (lf 16040960235) (lf 16040960235))) (node (node (lf 11476787339) (lf 878297595452440606) (lf 11476787339) (lf 11476787339)) (node (lf 8781505959233624260750) (lf 963856087936237596) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 16443449493) (lf 1130531058946473992) (lf 16443449493) (lf 16443449493)) (node (lf 16577896691) (lf 1062926485121794060) (lf 16577896691) (lf 16577896691))) (node (node (lf 99516339658901) (lf 12080930868) (lf 99516339658901) (lf 99516339658901)) (node (lf 101716906541208) (lf 6641602578033813061672) (lf 101716906541208) (lf 101716906541208)) (node (lf 2056415) (lf 11006148635) (lf 2056415) (lf 2056415)) (node (lf 141304157569216) (lf 118759604551736) (lf 141304157569216) (lf 141304157569216))) (node (node (lf 10478164998020038606860) (lf 138549404860492) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 1153027620231151800) (lf 123156845821996) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 8929278100447367282850) (lf 1130534360702631992) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3178821) (lf 1062940778772955174) (lf 3178821) (lf 3178821)))) (node (node (node (lf 13221666949) (lf 878296495538143256) (lf 13221666949) (lf 13221666949)) (node (lf 128104447402121) (lf 6641584557038233780252) (lf 128104447402121) (lf 128104447402121)) (node (lf 59928551710733) (lf 15033172044) (lf 59928551710733) (lf 59928551710733)) (node (lf 132507057873069) (lf 7231952413996934955016) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 94568470126730) (lf 1080971123556745246) (lf 94568470126730) (lf 94568470126730)) (node (lf 925761) (lf 9297915704756752678942) (lf 925761) (lf 925761)) (node (lf 103367511432038389123694614) (lf 137998105182220) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 2023543) (lf 8560181040999756775438) (lf 2023543) (lf 2023543))) (node (node (lf 118207768879251) (lf 12886237248) (lf 118207768879251) (lf 118207768879251)) (node (lf 1564843) (lf 9297942731852075089960) (lf 1564843) (lf 1564843)) (node (lf 16980386013) (lf 14496235547) (lf 16980386013) (lf 16980386013)) (node (lf 3293449) (lf 13288210502) (lf 3293449) (lf 3293449))) (node (node (lf 319523) (lf 7895909108658213191704) (lf 319523) (lf 319523)) (node (lf 11953832472922519257092) (lf 8265105209906579554348) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 16443613413) (lf 140754334285892) (lf 16443613413) (lf 16443613413)) (node (lf 3277139) (lf 891820483728162884) (lf 3277139) (lf 3277139)))) (node (node (node (lf 13355786375) (lf 1134996726496591896) (lf 13355786375) (lf 13355786375)) (node (lf 8633859947400709554314) (lf 9297933718055750565916) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 16040845455) (lf 8855446067257749012544) (lf 16040845455) (lf 16040845455)) (node (lf 13503521126143666995246) (lf 1062924286098538504) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 5435940877) (lf 783720904101576748) (lf 5435940877) (lf 5435940877)) (node (lf 101716973740181) (lf 8264925058224903012382) (lf 101716973740181) (lf 101716973740181)) (node (lf 6510288983) (lf 85221681266702) (lf 6510288983) (lf 6510288983)) (node (lf 7852597337) (lf 108861718052886) (lf 7852597337) (lf 7852597337))) (node (node (lf 31337759301641) (lf 16913031292) (lf 31337759301641) (lf 31337759301641)) (node (lf 4094074909) (lf 900812289551695912) (lf 4094074909) (lf 4094074909)) (node (lf 14967038111) (lf 1130504672546062372) (lf 14967038111) (lf 14967038111)) (node (lf 3490077) (lf 135254426697816) (lf 3490077) (lf 3490077))) (node (node (lf 99517413499013) (lf 6420241640352802766872) (lf 99517413499013) (lf 99517413499013)) (node (lf 127008023060679) (lf 138550143057966) (lf 127008023060679) (lf 127008023060679)) (node (lf 7986798631) (lf 138004682096720) (lf 7986798631) (lf 7986798631)) (node (lf 3440993) (lf 9076843027138708570180) (lf 3440993) (lf 3440993))))) (node (node (node (node (lf 1138823) (lf 3482023) (lf 1099009158747635792) (lf 1138823)) (node (lf 1035920284480454790) (lf 131951596797976) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 48933166948361) (lf 123157382692916) (lf 48933166948361) (lf 48933166948361)) (node (lf 128108608430249) (lf 1130538762775740532) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 110512261243017) (lf 900827138327379996) (lf 110512261243017) (lf 110512261243017)) (node (lf 7449468943) (lf 123155772080156) (lf 7449468943) (lf 7449468943)) (node (lf 1728659) (lf 16845438984) (lf 1728659) (lf 1728659)) (node (lf 132507192107241) (lf 134149814779916) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 29139004465157) (lf 11678277678) (lf 29139004465157) (lf 29139004465157)) (node (lf 3825639449) (lf 900806791993557022) (lf 3825639449) (lf 3825639449)) (node (lf 778333) (lf 1130533258775068692) (lf 778333) (lf 778333)) (node (lf 9445872513900345131196) (lf 17181212708) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 972878684850667668) (lf 1080973872671359048) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 516143) (lf 9297942734051098345516) (lf 516143) (lf 516143)) (node (lf 1990885) (lf 1130533259983028262) (lf 1990885) (lf 1990885)) (node (lf 3178801) (lf 7969876235535350530084) (lf 3178801) (lf 3178801)))) (node (node (node (lf 4630618117) (lf 3383707) (lf 4630618117) (lf 4630618117)) (node (lf 31338833158153) (lf 6420178592157042720796) (lf 31338833158153) (lf 31338833158153)) (node (lf 128106595131529) (lf 9298239976024551850036) (lf 128106595131529) (lf 128106595131529)) (node (lf 68727060930667) (lf 108860778528776) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 1946263563) (lf 10603749406) (lf 1946263563) (lf 1946263563)) (node (lf 7583686701) (lf 8265105201110486532124) (lf 7583686701) (lf 7583686701)) (node (lf 1098999269854691476) (lf 1130538755527983112) (lf 1098999269854691476) (lf 1098999269854691476)) (node (lf 16577880243) (lf 91268994875406) (lf 16577880243) (lf 16577880243))) (node (node (lf 12147957909) (lf 900818892459933748) (lf 12147957909) (lf 12147957909)) (node (lf 499739) (lf 774711499985092648) (lf 499739) (lf 499739)) (node (lf 1728667) (lf 16845684774) (lf 1728667) (lf 1728667)) (node (lf 1157563658807279808) (lf 134152767569976) (lf 1157563658807279808) (lf 1157563658807279808))) (node (node (lf 990895282651873420) (lf 1135024762163740739) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 1597507) (lf 864785691555921964) (lf 1597507) (lf 1597507)) (node (lf 7047258181) (lf 891820488761327684) (lf 7047258181) (lf 7047258181)) (node (lf 3342661) (lf 1153029269094957112) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1543577607) (lf 864774695835664408) (lf 1543577607) (lf 1543577607)) (node (lf 128105521160329) (lf 756690504405811228) (lf 128105521160329) (lf 128105521160329)) (node (lf 59928551661581) (lf 131955757547606) (lf 59928551661581) (lf 59928551661581)) (node (lf 139104396091565) (lf 7305793433487435923464) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 3154370575) (lf 878296496611885096) (lf 3154370575) (lf 3154370575)) (node (lf 16308936883) (lf 7084324430306089467934) (lf 16308936883) (lf 16308936883)) (node (lf 119311441649815) (lf 1130534357749841932) (lf 119311441649815) (lf 119311441649815)) (node (lf 135805928259798) (lf 90169885884436) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 118208171532435) (lf 622627) (lf 118208171532435) (lf 118208171532435)) (node (lf 1466523) (lf 105564391079976) (lf 1466523) (lf 1466523)) (node (lf 16980353181) (lf 16846225512) (lf 16980353181) (lf 16980353181)) (node (lf 3178773) (lf 130855172161606) (lf 3178773) (lf 3178773))) (node (node (lf 1466531) (lf 6641539518842936737816) (lf 1466531) (lf 1466531)) (node (lf 15369576645) (lf 9298167914032467279916) (lf 15369576645) (lf 15369576645)) (node (lf 16443547813) (lf 1130531063107223622) (lf 16443547813) (lf 16443547813)) (node (lf 3490135) (lf 1153030369411907652) (lf 3490135) (lf 3490135)))) (node (node (node (lf 11208417415) (lf 878288799225069596) (lf 11208417415) (lf 11208417415)) (node (lf 7315234829) (lf 783712102170083356) (lf 7315234829) (lf 7315234829)) (node (lf 130856783528078) (lf 1135017065582264392) (lf 130856783528078) (lf 130856783528078)) (node (lf 132507192058031) (lf 8560262102494514708488) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 106505) (lf 864785697394393132) (lf 106505) (lf 106505)) (node (lf 103916265447573) (lf 7379508364282998194206) (lf 103916265447573) (lf 103916265447573)) (node (lf 6510288969) (lf 1130533258372415502) (lf 6510288969) (lf 6510288969)) (node (lf 1693418338862825560) (lf 7305658333195195957270) (lf 1693418338862825560) (lf 1693418338862825560))) (node (node (lf 48932092846089) (lf 105558217089088) (lf 48932092846089) (lf 48932092846089)) (node (lf 8389107741) (lf 9298059825442386935848) (lf 8389107741) (lf 8389107741)) (node (lf 12986944728738600517712) (lf 1130512369127571492) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3440927) (lf 17181769832) (lf 3440927) (lf 3440927))) (node (node (lf 8412490009117514285188) (lf 8855211858086892765208) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 8486466154191170060422) (lf 8265006131814288850990) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15638257863) (lf 17181925456) (lf 15638257863) (lf 15638257863)) (node (lf 3539297) (lf 1071965570347958342) (lf 3539297) (lf 3539297))))) (node (node (node (node (lf 1204363) (lf 3424633) (lf 1204363) (lf 1204363)) (node (lf 31338833174565) (lf 900803493458673688) (lf 31338833174565) (lf 31338833174565)) (node (lf 57729796874249) (lf 7896071253637961613364) (lf 57729796874249) (lf 57729796874249)) (node (lf 132506789159081) (lf 630578719991365640) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 7379454317793297612932) (lf 963856087936163868) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 131404458746023) (lf 864776895462899740) (lf 131404458746023) (lf 131404458746023)) (node (lf 14564352197) (lf 1130494775062216712) (lf 14564352197) (lf 14564352197)) (node (lf 1153054011731837160) (lf 747674509326467084) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 10182836931263069331460) (lf 878307492130979886) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 3825541145) (lf 1008893184392658974) (lf 3825541145) (lf 3825541145)) (node (lf 12765570287955020955674) (lf 1130493676490096662) (lf 12765570287955020955674) (lf 12765570287955020955674)) (node (lf 210014640652382) (lf 118758396592166) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 237595) (lf 1135017070347386952) (lf 237595) (lf 237595)) (node (lf 12819226783) (lf 7896017206044386557996) (lf 12819226783) (lf 12819226783)) (node (lf 1990887) (lf 140754334040102) (lf 1990887) (lf 1990887)) (node (lf 3391803) (lf 1153055656032239652) (lf 3391803) (lf 3391803)))) (node (node (node (lf 9463472261) (lf 3539327) (lf 9463472261) (lf 9463472261)) (node (lf 7046897705) (lf 7379409283991684235292) (lf 7046897705) (lf 7046897705)) (node (lf 1044945627757707400) (lf 123158187999296) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 68727060930605) (lf 135249057988616) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 5167751181) (lf 900827138461597726) (lf 5167751181) (lf 5167751181)) (node (lf 7583834159) (lf 9298167905236374257692) (lf 7583834159) (lf 7583834159)) (node (lf 1761367) (lf 10403020812) (lf 1761367) (lf 1761367)) (node (lf 8389566517) (lf 134149948997646) (lf 8389566517) (lf 8389566517))) (node (node (lf 12147925125) (lf 107214463926324) (lf 12147925125) (lf 12147925125)) (node (lf 417819) (lf 6641611585233067819048) (lf 417819) (lf 417819)) (node (lf 1810525) (lf 13154607172) (lf 1810525) (lf 1810525)) (node (lf 3219847) (lf 13153992772) (lf 3219847) (lf 3219847))) (node (node (lf 10551960982613777399830) (lf 1135030259721961539) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 680003) (lf 9298023798844391161900) (lf 680003) (lf 680003)) (node (lf 7315693605) (lf 972885277557686299) (lf 7315693605) (lf 7315693605)) (node (lf 3293511) (lf 972878680488017976) (lf 3293511) (lf 3293511)))) (node (node (node (lf 2617368583) (lf 83567984533528) (lf 2617368583) (lf 2617368583)) (node (lf 1044936279962468488) (lf 6420241642551826022428) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 100344827939109294114947084) (lf 900825483691229248) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1080994218402152620) (lf 9002893888271801679880) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 11745222795) (lf 900827139132686376) (lf 11745222795) (lf 11745222795)) (node (lf 29140480991253) (lf 8264916051025648255006) (lf 29140480991253) (lf 29140480991253)) (node (lf 135804116066455) (lf 1130485979371716622) (lf 135804116066455) (lf 135804116066455)) (node (lf 16577773782) (lf 129752305074196) (lf 16577773782) (lf 16577773782))) (node (node (lf 963857191877664914) (lf 14362001475) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 2056347) (lf 123156577386536) (lf 2056347) (lf 2056347)) (node (lf 6510338079) (lf 16846274670) (lf 6510338079) (lf 6510338079)) (node (lf 3211543) (lf 15570108496) (lf 3211543) (lf 3211543))) (node (node (lf 88255274378863047984037892) (lf 8264852997332330070040) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1630279) (lf 7896017207143898185774) (lf 1630279) (lf 1630279)) (node (lf 7449944167) (lf 1130537660177088582) (lf 7449944167) (lf 7449944167)) (node (lf 3359067) (lf 1071964470836330564) (lf 3359067) (lf 3359067)))) (node (node (node (lf 4899020807) (lf 783715955829489692) (lf 4899020807) (lf 4899020807)) (node (lf 130303739125925) (lf 9297942725255005323292) (lf 130303739125925) (lf 130303739125925)) (node (lf 5436448841) (lf 1080981565829988428) (lf 5436448841) (lf 5436448841)) (node (lf 1080995317913796782) (lf 7969633027961332547596) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 1225023080049508360) (lf 900827139401121836) (lf 1225023080049508360) (lf 1225023080049508360)) (node (lf 134702322458773) (lf 105563719991326) (lf 134702322458773) (lf 134702322458773)) (node (lf 12691792317210438467608) (lf 1130485979774369812) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 2072827) (lf 882787995705966614) (lf 2072827) (lf 2072827))) (node (node (lf 10330573028832560971784) (lf 963877535526600768) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 16980123837) (lf 1134999473396219944) (lf 16980123837) (lf 16980123837)) (node (lf 1585320401323098192) (lf 1130534359360454692) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3178789) (lf 135255903092846) (lf 3178789) (lf 3178789))) (node (node (lf 56627600613383) (lf 783709903146827800) (lf 56627600613383) (lf 56627600613383)) (node (lf 57729259987013) (lf 963865983540887598) (lf 57729259987013) (lf 57729259987013)) (node (lf 16040911015) (lf 1130537661385048152) (lf 16040911015) (lf 16040911015)) (node (lf 3342691) (lf 1153040265150922822) (lf 3342691) (lf 3342691)))))) (node (node (node (node (node (lf 155653) (lf 3244397) (lf 140751984590928) (lf 155653)) (node (lf 10847144907794593103878) (lf 7084360455804573614104) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 57730333745223) (lf 8855401021365870575662) (lf 57730333745223) (lf 57730333745223)) (node (lf 1908841) (lf 1130538761970434152) (lf 1908841) (lf 1908841))) (node (node (lf 79791760605869319544422404) (lf 10940022812) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 1062944631225090188) (lf 8264952078723155656732) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 6510223433) (lf 8855446079352376918102) (lf 6510223433) (lf 6510223433)) (node (lf 62129856913489) (lf 91268860657676) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 12013707411) (lf 1008900880973979692) (lf 12013707411) (lf 12013707411)) (node (lf 9002857884217955877012) (lf 138549069316126) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 123709622509721) (lf 1130504671472320532) (lf 123709622509721) (lf 123709622509721)) (node (lf 1711436585663037500) (lf 108862657576996) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 119309428007063) (lf 1135012667535679552) (lf 119309428007063) (lf 119309428007063)) (node (lf 16980091053) (lf 6641611587432091074604) (lf 16980091053) (lf 16980091053)) (node (lf 1153045214564942040) (lf 1130511269750145062) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3326245) (lf 6789149506826970382372) (lf 3326245) (lf 3326245)))) (node (node (node (lf 7158066364012550996100) (lf 3375485) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 7046766631) (lf 1134990677303197720) (lf 7046766631) (lf 7046766631)) (node (lf 128106595147973) (lf 1080962874132234292) (lf 128106595147973) (lf 128106595147973)) (node (lf 1080992019110232232) (lf 6124994647185017716744) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 9597722763) (lf 1135014318951071772) (lf 9597722763) (lf 9597722763)) (node (lf 1071952929991475342) (lf 900805692481929244) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 14832836757) (lf 85221278613512) (lf 14832836757) (lf 14832836757)) (node (lf 140753663525096) (lf 891789697402585100) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 10537312403) (lf 1080971124630487086) (lf 10537312403) (lf 10537312403)) (node (lf 864792845361676440) (lf 9298122870339612098590) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 1810587) (lf 1130531059885998102) (lf 1810587) (lf 1810587)) (node (lf 141304224555201) (lf 107764488110136) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 1269899) (lf 123158389325900) (lf 1269899) (lf 1269899)) (node (lf 141300197728441) (lf 109962706092076) (lf 141300197728441) (lf 141300197728441)) (node (lf 1925283) (lf 1130522266074546232) (lf 1925283) (lf 1925283)) (node (lf 3506497) (lf 891803991053746214) (lf 3506497) (lf 3506497)))) (node (node (node (lf 11074117765) (lf 711652308504789016) (lf 11074117765) (lf 11074117765)) (node (lf 128104447402149) (lf 9297870667660967264284) (lf 128104447402149) (lf 128104447402149)) (node (lf 12175328511995280900106) (lf 123158724870216) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 110016824881924623630630956) (lf 7305658325498614562824) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 774704907278172292) (lf 1008895937332641822) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 925741) (lf 7084306415907579953182) (lf 925741) (lf 925741)) (node (lf 103367511432038939215151174) (lf 882790748511567884) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16980549813) (lf 882783597659455502) (lf 16980549813) (lf 16980549813))) (node (node (lf 84023517438318590189256710) (lf 1135006073083625524) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1548443) (lf 7895990182247599030312) (lf 1548443) (lf 1548443)) (node (lf 6241755165) (lf 655387) (lf 6241755165) (lf 6241755165)) (node (lf 3547567) (lf 134153572876356) (lf 3547567) (lf 3547567))) (node (node (lf 999903581552459918) (lf 5829873772398985314328) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 1613893) (lf 1008900880974053420) (lf 1613893) (lf 1613893)) (node (lf 16443580645) (lf 1130534361507938372) (lf 16443580645) (lf 16443580645)) (node (lf 3457357) (lf 9076770962947600744504) (lf 3457357) (lf 3457357)))) (node (node (node (lf 9597689991) (lf 1008913529116033048) (lf 9597689991) (lf 9597689991)) (node (lf 15772000427) (lf 7895981168451274506268) (lf 15772000427) (lf 15772000427)) (node (lf 16040681615) (lf 8265105220901695832128) (lf 16040681615) (lf 16040681615)) (node (lf 7584211051) (lf 9002902895471056437256) (lf 7584211051) (lf 7584211051))) (node (node (lf 783713206178758790) (lf 1080971124227833896) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 93089501971846011145191444) (lf 7084333437505344225310) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 9076798002144061472918) (lf 882790748645785614) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 7986815065) (lf 140747421122580) (lf 7986815065) (lf 7986815065))) (node (node (lf 13745439023113) (lf 16107462768) (lf 13745439023113) (lf 13745439023113)) (node (lf 4362575901) (lf 7896071247040891846696) (lf 4362575901) (lf 4362575901)) (node (lf 1843423) (lf 2097403) (lf 1843423) (lf 1843423)) (node (lf 3391773) (lf 2097232) (lf 3391773) (lf 3391773))) (node (node (lf 125905692598437) (lf 7084306412609045069848) (lf 125905692598437) (lf 125905692598437)) (node (lf 12027736550504384708614) (lf 117659421818926) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7449927751) (lf 138004279394384) (lf 7449927751) (lf 7449927751)) (node (lf 3318163) (lf 8707836088069808390212) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1204357) (lf 3244399) (lf 1071986461069115472) (lf 1204357)) (node (lf 783718705347707014) (lf 10201169944) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 57729796874309) (lf 9298239972726016966702) (lf 57729796874309) (lf 57729796874309)) (node (lf 108807456308923179341512744) (lf 140754334613612) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 92919001325701) (lf 864776894858919964) (lf 92919001325701) (lf 92919001325701)) (node (lf 1433647) (lf 109961632350236) (lf 1433647) (lf 1433647)) (node (lf 12470512451469747699730) (lf 1130480481410842632) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 7584194665) (lf 118756651761676) (lf 7584194665) (lf 7584194665))) (node (node (lf 1220629) (lf 1135001672419401772) (lf 1220629) (lf 1220629)) (node (lf 4362543157) (lf 8265006123018195828766) (lf 4362543157) (lf 4362543157)) (node (lf 14564270233) (lf 137998642053140) (lf 14564270233) (lf 14564270233)) (node (lf 141304224719069) (lf 129753378816036) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 119309428007049) (lf 109964249628744) (lf 119309428007049) (lf 119309428007049)) (node (lf 4362592287) (lf 7895990184446622285868) (lf 4362592287) (lf 4362592287)) (node (lf 106994141370981130044981282) (lf 137999850012710) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3309863) (lf 1153012775078117412) (lf 3309863) (lf 3309863)))) (node (node (node (lf 4630585349) (lf 3506557) (lf 4630585349) (lf 4630585349)) (node (lf 3825541157) (lf 8855446045267516456984) (lf 3825541157) (lf 3825541157)) (node (lf 128106595147913) (lf 9298122882434240004148) (lf 128106595147913) (lf 128106595147913)) (node (lf 15906726091) (lf 91268592222216) (lf 15906726091) (lf 15906726091))) (node (node (lf 13624270987) (lf 810734798842003486) (lf 13624270987) (lf 13624270987)) (node (lf 3154485289) (lf 1008892084881031196) (lf 3154485289) (lf 3154485289)) (node (lf 16443285653) (lf 1130533257969762312) (lf 16443285653) (lf 16443285653)) (node (lf 16443662547) (lf 1071933684510752780) (lf 16443662547) (lf 16443662547))) (node (node (lf 10537345173) (lf 13087703092) (lf 10537345173) (lf 10537345173)) (node (lf 105565532782744) (lf 94569274638376) (lf 105565532782744) (lf 105565532782744)) (node (lf 1826971) (lf 11007123492) (lf 1826971) (lf 1826971)) (node (lf 141304157438144) (lf 127555697705016) (lf 141304157438144) (lf 141304157438144))) (node (node (lf 846763051944411276) (lf 138546787221571) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 140750441922748) (lf 131952938975276) (lf 140750441922748) (lf 140750441922748)) (node (lf 1876069) (lf 1130537659237564472) (lf 1876069) (lf 1876069)) (node (lf 3195205) (lf 8560262118987189125158) (lf 3195205) (lf 3195205)))) (node (node (node (lf 13221798021) (lf 810737553325326360) (lf 13221798021) (lf 13221798021)) (node (lf 101716168319113) (lf 92369446043676) (lf 101716168319113) (lf 101716168319113)) (node (lf 59928820162629) (lf 16107044940) (lf 59928820162629) (lf 59928820162629)) (node (lf 139104127639725) (lf 828737103596027912) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 774704907278172292) (lf 1134993975838007326) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 11216124835161132335144) (lf 6420241643651337650206) (lf 11216124835161132335144) (lf 11216124835161132335144)) (node (lf 119311441748167) (lf 1130522263121756172) (lf 119311441748167) (lf 119311441748167)) (node (lf 974963) (lf 972855590743834638) (lf 974963) (lf 974963))) (node (node (lf 87421443301511) (lf 12885450816) (lf 87421443301511) (lf 87421443301511)) (node (lf 1564827) (lf 98967321215016) (lf 1564827) (lf 1564827)) (node (lf 15101304989) (lf 14496784472) (lf 15101304989) (lf 15101304989)) (node (lf 3326217) (lf 118760544075846) (lf 3326217) (lf 3326217))) (node (node (lf 1351843) (lf 8855139800492854706200) (lf 1351843) (lf 1351843)) (node (lf 97926681079912863791333380) (lf 8855401020266358947884) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15906676933) (lf 108862053679174) (lf 15906676933) (lf 15906676933)) (node (lf 3359063) (lf 7969885260326791331908) (lf 3359063) (lf 3359063)))) (node (node (node (lf 10134610055) (lf 1134990677303123992) (lf 10134610055) (lf 10134610055)) (node (lf 1417261) (lf 95667980976156) (lf 1417261) (lf 1417261)) (node (lf 130856783528134) (lf 9298167925027583557696) (lf 130856783528134) (lf 130856783528134)) (node (lf 16175194347) (lf 1071931485487497224) (lf 16175194347) (lf 16175194347))) (node (node (lf 122889) (lf 810742501865848876) (lf 122889) (lf 122889)) (node (lf 134702591025331) (lf 8855220868584682405918) (lf 134702591025331) (lf 134702591025331)) (node (lf 5973401673) (lf 137998239399950) (lf 5973401673) (lf 5973401673)) (node (lf 7852597305) (lf 10066984982) (lf 7852597305) (lf 7852597305))) (node (node (lf 48929945346057) (lf 900825483422752832) (lf 48929945346057) (lf 48929945346057)) (node (lf 8389107765) (lf 7896107275837910876200) (lf 8389107765) (lf 8389107765)) (node (lf 1826975) (lf 882795697320525860) (lf 1826975) (lf 1826975)) (node (lf 3522845) (lf 17181638744) (lf 3522845) (lf 3522845))) (node (node (lf 125906229502117) (lf 94568200896536) (lf 125906229502117) (lf 125906229502117)) (node (lf 118210990497927) (lf 7379562416274619760686) (lf 118210990497927) (lf 118210990497927)) (node (lf 6912794663) (lf 138005084799056) (lf 6912794663) (lf 6912794663)) (node (lf 3473761) (lf 972886377069412422) (lf 3473761) (lf 3473761))))) (node (node (node (node (lf 1204359) (lf 3252619) (lf 1204359) (lf 1204359)) (node (lf 1035923583015338118) (lf 138548666662936) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 57729259970569) (lf 131953475846196) (lf 57729259970569) (lf 57729259970569)) (node (lf 132506789388489) (lf 140754334679156) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 756688309476966532) (lf 89620667269148) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 61026049777679) (lf 131951865233436) (lf 61026049777679) (lf 61026049777679)) (node (lf 16309215443) (lf 738675560167014408) (lf 16309215443) (lf 16309215443)) (node (lf 141303419363565) (lf 135249326424076) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 10182836931263069331474) (lf 11677491246) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 35737953443865) (lf 8855337962174994251806) (lf 35737953443865) (lf 35737953443865)) (node (lf 761939) (lf 1130537656821645332) (lf 761939) (lf 761939)) (node (lf 9445872513900345000124) (lf 101166210285606) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 7969822186296669536392) (lf 1080973874818842696) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 516127) (lf 98967589650476) (lf 516127) (lf 516127)) (node (lf 1876163) (lf 1130534359494672422) (lf 1876163) (lf 1876163)) (node (lf 3211569) (lf 8560172045895129923620) (lf 3211569) (lf 3211569)))) (node (node (node (lf 2483200005) (lf 3408255) (lf 2483200005) (lf 2483200005)) (node (lf 57728185999397) (lf 6641539521041959993372) (lf 57728185999397) (lf 57728185999397)) (node (lf 128107668906121) (lf 109964048269376) (lf 128107668906121) (lf 128107668906121)) (node (lf 68726792478797) (lf 9127460872) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 42333143932939) (lf 13087522846) (lf 42333143932939) (lf 42333143932939)) (node (lf 4362461225) (lf 8855401011470265925660) (lf 4362461225) (lf 4362461225)) (node (lf 1098997070428668052) (lf 140747891343368) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 16309182643) (lf 101164599672846) (lf 16309182643) (lf 16309182643))) (node (node (lf 99516339626117) (lf 900827139937992756) (lf 99516339626117) (lf 99516339626117)) (node (lf 516147) (lf 7895981175048344272936) (lf 516147) (lf 516147)) (node (lf 2056395) (lf 12349300792) (lf 2056395) (lf 2056395)) (node (lf 3162371) (lf 135252279214136) (lf 3162371) (lf 3162371))) (node (node (lf 8117414155484147122316) (lf 1135024766928781398) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 565315) (lf 7896071249239915102252) (lf 565315) (lf 565315)) (node (lf 7047258149) (lf 1130512371275055172) (lf 7047258149) (lf 7047258149)) (node (lf 3162439) (lf 7969885253729721565240) (lf 3162439) (lf 3162439)))) (node (node (node (lf 2617319431) (lf 878307490654584856) (lf 2617319431) (lf 2617319431)) (node (lf 828755251310133384) (lf 8264898035527627112476) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 100344827939109294114947140) (lf 138552827412566) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 139104127590573) (lf 882780299124572168) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 25840603750411) (lf 783718705078321192) (lf 25840603750411) (lf 25840603750411)) (node (lf 16308920467) (lf 7379472335485979164702) (lf 16308920467) (lf 16308920467)) (node (lf 135804250415255) (lf 1130537656284774412) (lf 135804250415255) (lf 135804250415255)) (node (lf 16577872102) (lf 9932767252) (lf 16577872102) (lf 16577872102))) (node (node (lf 118208171532423) (lf 622659) (lf 118208171532423) (lf 118208171532423)) (node (lf 2056371) (lf 109962437656616) (lf 2056371) (lf 2056371)) (node (lf 1826911) (lf 15838961772) (lf 1826911) (lf 1826911)) (node (lf 3195157) (lf 135253218738246) (lf 3195157) (lf 3195157))) (node (node (lf 1351717) (lf 86871619387416) (lf 1351717) (lf 1351717)) (node (lf 13490495621) (lf 98967723868206) (lf 13490495621) (lf 13490495621)) (node (lf 15369543845) (lf 1130533262130511942) (lf 15369543845) (lf 15369543845)) (node (lf 3539287) (lf 972885277557784644) (lf 3539287) (lf 3539287)))) (node (node (node (lf 13355901063) (lf 756694358065217564) (lf 13355901063) (lf 13355901063)) (node (lf 59926403915789) (lf 7895990175650529263644) (lf 59926403915789) (lf 59926403915789)) (node (lf 130856783495310) (lf 8855401035659521736776) (lf 130856783495310) (lf 130856783495310)) (node (lf 16175194287) (lf 9076842994153359736840) (lf 16175194287) (lf 16175194287))) (node (node (lf 5435924489) (lf 864785690951942188) (lf 5435924489) (lf 5435924489)) (node (lf 101716973625493) (lf 810734799445983262) (lf 101716973625493) (lf 101716973625493)) (node (lf 53332287234073) (lf 1130537656418992142) (lf 53332287234073) (lf 53332287234073)) (node (lf 1693418338862694456) (lf 7305739397988488773654) (lf 1693418338862694456) (lf 1693418338862694456))) (node (node (lf 10330428896601853558792) (lf 107215269232704) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 12953559221) (lf 963862685006004264) (lf 12953559221) (lf 12953559221)) (node (lf 1585320401457348696) (lf 1130531060825522212) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3473695) (lf 134156257230956) (lf 3473695) (lf 3473695))) (node (node (lf 8412526037914533249156) (lf 9297933715856727310360) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1646665) (lf 8855301942174068244526) (lf 1646665) (lf 1646665)) (node (lf 15638257831) (lf 1130531064315183192) (lf 15638257831) (lf 15638257831)) (node (lf 3162467) (lf 1098987168514834502) (lf 3162467) (lf 3162467))))) (node (node (node (node (lf 1335435) (lf 3449251) (lf 1335435) (lf 1335435)) (node (lf 22542605918217) (lf 7896107267041817853976) (lf 22542605918217) (lf 22542605918217)) (node (lf 57730333745161) (lf 8265006135112823734324) (lf 57730333745161) (lf 57730333745161)) (node (lf 1080992019110461640) (lf 78074452492296) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 900812294652502150) (lf 1080953531236483100) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 131403384938639) (lf 7896071240443822080028) (lf 131403384938639) (lf 131403384938639)) (node (lf 16443449555) (lf 1130504670667014152) (lf 16443449555) (lf 16443449555)) (node (lf 1153054011731837160) (lf 828739302619283468) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 86321931657363) (lf 95668450983982) (lf 86321931657363) (lf 86321931657363)) (node (lf 106115288703145) (lf 1080950779504328734) (lf 106115288703145) (lf 106115288703145)) (node (lf 1827037) (lf 1130511268676403222) (lf 1827037) (lf 1827037)) (node (lf 210014640521278) (lf 127554489745446) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 253979) (lf 117653516156995) (lf 253979) (lf 253979)) (node (lf 1581121) (lf 8264952087519248678956) (lf 1581121) (lf 1581121)) (node (lf 1892547) (lf 1130511270958104632) (lf 1892547) (lf 1892547)) (node (lf 3350935) (lf 8560118003799113007142) (lf 3350935) (lf 3350935)))) (node (node (node (lf 10000343173) (lf 109964249595939) (lf 10000343173) (lf 10000343173)) (node (lf 7046766601) (lf 711654508132024348) (lf 7046766601) (lf 7046766601)) (node (lf 8560262138234951729288) (lf 131954281152576) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 62129722466349) (lf 17180983304) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 24740957888517) (lf 86866519416862) (lf 24740957888517) (lf 24740957888517)) (node (lf 925743) (lf 9298239962830412316700) (lf 925743) (lf 925743)) (node (lf 65426915254343) (lf 16845471756) (lf 65426915254343) (lf 65426915254343)) (node (lf 16980549875) (lf 135249460641806) (lf 16980549875) (lf 16980549875))) (node (node (lf 6641530511650192507012) (lf 963869282075697204) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 11584834534455200006170) (lf 95668786282536) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 6510321741) (lf 16845930564) (lf 6510321741) (lf 6510321741)) (node (lf 3260675) (lf 118760409858116) (lf 3260675) (lf 3260675))) (node (node (lf 10551960982613777399822) (lf 1135030264486920288) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1614019) (lf 900814488574951468) (lf 1614019) (lf 1614019)) (node (lf 7852564549) (lf 972885282054144068) (lf 7852564549) (lf 7852564549)) (node (lf 3342663) (lf 1044936275599687736) (lf 3342663) (lf 3342663)))) (node (node (node (lf 4764852231) (lf 107212584878104) (lf 4764852231) (lf 4764852231)) (node (lf 1044936279962452104) (lf 6641602571436743295004) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 100344827939107644646129676) (lf 7896107289032050409536) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1135039063399415980) (lf 9076680864566774104072) (lf 1135039063399415980) (lf 1135039063399415980))) (node (node (lf 96217938911367) (lf 92364077334563) (lf 96217938911367) (lf 96217938911367)) (node (lf 31339638464533) (lf 8855211861385427648542) (lf 31339638464533) (lf 31339638464533)) (node (lf 9076798002144061571270) (lf 1130493675953225742) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 135805928259798) (lf 134150351650836) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 963853893275631750) (lf 14362894422) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 9224227824150015983770) (lf 131952670539816) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 778327) (lf 16846323828) (lf 778327) (lf 778327)) (node (lf 3277079) (lf 15838576720) (lf 3277079) (lf 3277079))) (node (node (lf 88255274414891845003001860) (lf 8855148807692109463576) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 12027736550504451858498) (lf 8264952088618760306734) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 7986815079) (lf 1130538759688732742) (lf 7986815079) (lf 7986815079)) (node (lf 3391835) (lf 1098986069003206724) (lf 3391835) (lf 3391835)))) (node (node (node (lf 22541666164743) (lf 783712101566103580) (lf 22541666164743) (lf 22541666164743)) (node (lf 130303739125901) (lf 98966515908636) (lf 130303739125901) (lf 130303739125901)) (node (lf 62128917192781) (lf 1135024762163740748) (lf 62128917192781) (lf 62128917192781)) (node (lf 1974385) (lf 8559928838321111941132) (lf 1974385) (lf 1974385))) (node (node (lf 1204243) (lf 94568939356204) (lf 1204243) (lf 1204243)) (node (lf 6936804533563976614036) (lf 10603823134) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 15101272279) (lf 9932333076) (lf 15101272279) (lf 15101272279)) (node (lf 2056435) (lf 1107967979624726550) (lf 2056435) (lf 2056435))) (node (node (lf 84122774184073) (lf 1008911880586788928) (lf 84122774184073) (lf 84122774184073)) (node (lf 12685058221) (lf 8265105207707556298792) (lf 12685058221) (lf 12685058221)) (node (lf 141302345490649) (lf 1130537657895387172) (lf 141302345490649) (lf 141302345490649)) (node (lf 3195173) (lf 17181818990) (lf 3195173) (lf 3195173))) (node (node (lf 10846892702916925472774) (lf 7895990173451506008088) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 40136939708425) (lf 1008901980485681198) (lf 40136939708425) (lf 40136939708425)) (node (lf 16577781959) (lf 1130538760896692312) (lf 16577781959) (lf 16577781959)) (node (lf 3178857) (lf 1044953867785797712) (lf 3178857) (lf 3178857)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3309933) (lf 1062977062656868432) (lf 77978150488493595035746308)) (node (lf 96218610196615) (lf 7896017195049270280216) (lf 96218610196615) (lf 96218610196615)) (node (lf 48933166964745) (lf 9298122879135705120814) (lf 48933166964745) (lf 48933166964745)) (node (lf 7584161865) (lf 140754334580840) (lf 7584161865) (lf 7584161865))) (node (node (lf 92919001325703) (lf 10469531676) (lf 92919001325703) (lf 92919001325703)) (node (lf 1062952877763674252) (lf 8855247889082935050268) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 7583965257) (lf 9298167937122211463254) (lf 7583965257) (lf 7583965257)) (node (lf 7584211049) (lf 101164465455116) (lf 7584211049) (lf 7584211049))) (node (node (lf 12013723795) (lf 1080958479508570156) (lf 12013723795) (lf 12013723795)) (node (lf 9002857885867424645268) (lf 7379562407478526738462) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 119311441666201) (lf 1130511268542185492) (lf 119311441666201) (lf 119311441666201)) (node (lf 1711436585662906428) (lf 11006509092) (lf 1711436585662906428) (lf 1711436585662906428))) (node (node (lf 101715094446217) (lf 1135014321366990912) (lf 101715094446217) (lf 101715094446217)) (node (lf 16980091037) (lf 95669054717996) (lf 16980091037) (lf 16980091037)) (node (lf 140752589668572) (lf 891803996086911014) (lf 140752589668572) (lf 140752589668572)) (node (lf 3162407) (lf 7969741127546529169444) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1089541) (lf 3391869) (lf 1089541) (lf 1089541)) (node (lf 31338833174537) (lf 8265105198911463276568) (lf 31338833174537) (lf 31338833174537)) (node (lf 110514274869385) (lf 1135006070465986612) (lf 110514274869385) (lf 110514274869385)) (node (lf 1080992018976014504) (lf 7305586267904576503816) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 11476770955) (lf 774706001822973982) (lf 11476770955) (lf 11476770955)) (node (lf 1071961176664260750) (lf 8855337961075482624028) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 16443449541) (lf 137997836746760) (lf 16443449541) (lf 16443449541)) (node (lf 7986913395) (lf 972854491232206860) (lf 7986913395) (lf 7986913395))) (node (node (lf 12147925139) (lf 1135002774548742190) (lf 12147925139) (lf 12147925139)) (node (lf 105565532881064) (lf 9298167906335885885470) (lf 105565532881064) (lf 105565532881064)) (node (lf 1827027) (lf 1130534358420930582) (lf 1827027) (lf 1827027)) (node (lf 141303419248833) (lf 108863999754296) (lf 141303419248833) (lf 141303419248833))) (node (node (lf 1286173) (lf 131952334995532) (lf 1286173) (lf 1286173)) (node (lf 106115624304824) (lf 11543347244) (lf 106115624304824) (lf 106115624304824)) (node (lf 1990851) (lf 1130531062167699512) (lf 1990851) (lf 1990851)) (node (lf 3522881) (lf 972868784883367974) (lf 3522881) (lf 3522881)))) (node (node (node (lf 13221601413) (lf 878288798956634136) (lf 13221601413) (lf 13221601413)) (node (lf 101716168335497) (lf 6346436651858344083484) (lf 101716168335497) (lf 101716168335497)) (node (lf 1925323) (lf 138551887888456) (lf 1925323) (lf 1925323)) (node (lf 110016382146554406048989228) (lf 747672310303211528) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 85771370446980) (lf 1008913529518686238) (lf 85771370446980) (lf 85771370446980)) (node (lf 532521) (lf 7379454321087469649950) (lf 532521) (lf 532521)) (node (lf 103366625961301253300994070) (lf 1130511268005314572) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 16443547829) (lf 891790796914212878) (lf 16443547829) (lf 16443547829))) (node (node (lf 10256777027746147745798) (lf 1135006070465912884) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 2056381) (lf 8264925063722461151272) (lf 2056381) (lf 2056381)) (node (lf 8389369885) (lf 1269840) (lf 8389369885) (lf 8389369885)) (node (lf 3178761) (lf 135253084520516) (lf 3178761) (lf 3178761))) (node (node (lf 8191210140077751713934) (lf 85772107743256) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 42336097181701) (lf 1080958476085723180) (lf 42336097181701) (lf 42336097181701)) (node (lf 15638241477) (lf 1130537660042870852) (lf 15638241477) (lf 15638241477)) (node (lf 3244369) (lf 1153049060304551992) (lf 3244369) (lf 3244369)))) (node (node (node (lf 10134560903) (lf 1080953530968047640) (lf 10134560903) (lf 10134560903)) (node (lf 11745452171) (lf 8264916049926136627228) (lf 11745452171) (lf 11745452171)) (node (lf 14966907023) (lf 8855401031261475225664) (lf 14966907023) (lf 14966907023)) (node (lf 7584210991) (lf 972852292208951304) (lf 7584210991) (lf 7584210991))) (node (node (lf 1006739465) (lf 1134999476013858856) (lf 1006739465) (lf 1006739465)) (node (lf 93091568025198314593337364) (lf 783713201681711134) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 9076798001593970114710) (lf 1130511268139532302) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 7986815033) (lf 1153055654958497812) (lf 7986815033) (lf 7986815033))) (node (node (lf 31337759301653) (lf 16107724912) (lf 31337759301653) (lf 31337759301653)) (node (lf 8389140541) (lf 8265006128515753967656) (lf 8389140541) (lf 8389140541)) (node (lf 15101321375) (lf 747687708499165220) (lf 15101321375) (lf 15101321375)) (node (lf 3440925) (lf 127557845188696) (lf 3440925) (lf 3440925))) (node (node (lf 99517145063557) (lf 7379454317788934766616) (lf 99517145063557) (lf 99517145063557)) (node (lf 14430052551) (lf 123156980039726) (lf 14430052551) (lf 14430052551)) (node (lf 7449927719) (lf 138004547862608) (lf 7449927719) (lf 7449927719)) (node (lf 3375457) (lf 8781623064364780814404) (lf 3375457) (lf 3375457))))) (node (node (node (node (lf 1335429) (lf 3285391) (lf 1099008059235991632) (lf 1335429)) (node (lf 1035923583082487970) (lf 117657945423896) (lf 1035923583082487970) (lf 1035923583082487970)) (node (lf 44535120437257) (lf 105565196386356) (lf 44535120437257) (lf 44535120437257)) (node (lf 132506789404873) (lf 1130537662861443182) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 110511187370117) (lf 878307490923020316) (lf 110511187370117) (lf 110511187370117)) (node (lf 3154436111) (lf 10469605404) (lf 3154436111) (lf 3154436111)) (node (lf 1761491) (lf 1130484879457419272) (lf 1761491) (lf 1761491)) (node (lf 7584194641) (lf 127552744914956) (lf 7584194641) (lf 7584194641))) (node (node (lf 15944596496403) (lf 1135014320024813612) (lf 15944596496403) (lf 15944596496403)) (node (lf 31339638497305) (lf 8855301933377975222302) (lf 31339638497305) (lf 31339638497305)) (node (lf 123709622395033) (lf 1130522263658627092) (lf 123709622395033) (lf 123709622395033)) (node (lf 141304224653533) (lf 134151425392676) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 828746454143238280) (lf 963880284506996808) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 532543) (lf 8264925065921484406828) (lf 532543) (lf 532543)) (node (lf 1892581) (lf 1130522264866586662) (lf 1892581) (lf 1892581)) (node (lf 3326247) (lf 8560118002699601379364) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1409392645) (lf 3539325) (lf 1409392645) (lf 1409392645)) (node (lf 2751766537) (lf 9298239960631389061144) (lf 2751766537) (lf 2751766537)) (node (lf 128107668906181) (lf 8855446060660679245876) (lf 128107668906181) (lf 128107668906181)) (node (lf 9224444023324234301610) (lf 101164197019656) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 7453250302387237781643) (lf 878300893987373086) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 4362461229) (lf 1080949679992700956) (lf 4362461229) (lf 4362461229)) (node (lf 1098999269854691524) (lf 1130534357481406472) (lf 1098999269854691524) (lf 1098999269854691524)) (node (lf 16443662515) (lf 1098955282677628940) (lf 16443662515) (lf 16443662515))) (node (node (lf 99516071190661) (lf 864790088998453300) (lf 99516071190661) (lf 99516071190661)) (node (lf 864792845361676440) (lf 7084324435803647606824) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 1728715) (lf 16845668388) (lf 1728715) (lf 1728715)) (node (lf 1157563658807279808) (lf 129754720993336) (lf 1157563658807279808) (lf 1157563658807279808))) (node (node (lf 990878240020267148) (lf 138551552344140) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 140750441922744) (lf 138550008840236) (lf 140750441922744) (lf 140750441922744)) (node (lf 7315726437) (lf 1130538758749208632) (lf 7315726437) (lf 7315726437)) (node (lf 3227973) (lf 882806687403638840) (lf 3227973) (lf 3227973)))) (node (node (node (lf 7231862348606289805445) (lf 878300893584719896) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 128105521160357) (lf 7084306414808068325404) (lf 128105521160357) (lf 128105521160357)) (node (lf 44535388872717) (lf 16912449612) (lf 44535388872717) (lf 44535388872717)) (node (lf 139104396091621) (lf 8560117987306438590472) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 94568470126724) (lf 1135014319085289502) (lf 94568470126724) (lf 94568470126724)) (node (lf 1466419) (lf 6641602572536254922782) (lf 1466419) (lf 1466419)) (node (lf 122610110881991) (lf 1130531059214909452) (lf 122610110881991) (lf 122610110881991)) (node (lf 974951) (lf 1044913185855504398) (lf 974951) (lf 974951))) (node (node (lf 118208171548823) (lf 13087801408) (lf 118208171548823) (lf 118208171548823)) (node (lf 2056383) (lf 7084360464600666636328) (lf 2056383) (lf 2056383)) (node (lf 2072797) (lf 16846094424) (lf 2072797) (lf 2072797)) (node (lf 3457297) (lf 127556637229126) (lf 3457297) (lf 3457297))) (node (node (lf 1368227) (lf 6346391613663047041048) (lf 1368227) (lf 1368227)) (node (lf 11953940559313576148996) (lf 9298122878036193493036) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 15906676901) (lf 138001997496390) (lf 15906676901) (lf 15906676901)) (node (lf 3424599) (lf 8560181070686570725444) (lf 3424599) (lf 3424599)))) (node (node (node (lf 11208351879) (lf 1135014318682636312) (lf 11208351879) (lf 11208351879)) (node (lf 3020201997) (lf 7084333436405832597532) (lf 3020201997) (lf 3020201997)) (node (lf 122059348295822) (lf 963880277192048712) (lf 122059348295822) (lf 122059348295822)) (node (lf 132507192090799) (lf 1098953083654373384) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 5435940873) (lf 11544059948) (lf 5435940873) (lf 5435940873)) (node (lf 134702322573461) (lf 98966650126366) (lf 134702322573461) (lf 134702322573461)) (node (lf 48934106505241) (lf 1130522263255973902) (lf 48934106505241) (lf 48934106505241)) (node (lf 7852466233) (lf 135249997512726) (lf 7852466233) (lf 7852466233))) (node (node (lf 31337759285257) (lf 900827140743299136) (lf 31337759285257) (lf 31337759285257)) (node (lf 4094009373) (lf 8265042157312772997160) (lf 4094009373) (lf 4094009373)) (node (lf 1843297) (lf 1130511269615927332) (lf 1843297) (lf 1843297)) (node (lf 3359007) (lf 134155988795496) (lf 3359007) (lf 3359007))) (node (node (lf 6641602578041397330052) (lf 774702703892070424) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 15503909063) (lf 864786791067549742) (lf 15503909063) (lf 15503909063)) (node (lf 16040927463) (lf 138005219033168) (lf 16040927463) (lf 16040927463)) (node (lf 3490145) (lf 1044943972181082182) (lf 3490145) (lf 3490145))))) (node (node (node (node (lf 1335431) (lf 3375481) (lf 1335431) (lf 1335431)) (node (lf 1384489) (lf 7896071238244798824472) (lf 1384489) (lf 1384489)) (node (lf 57730333810761) (lf 138550545711156) (lf 57730333810761) (lf 57730333810761)) (node (lf 132506789388457) (lf 140754334695542) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 900803497552822404) (lf 85767007789084) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 96218744414351) (lf 138548935098396) (lf 96218744414351) (lf 96218744414351)) (node (lf 14430134419) (lf 1130493675550572552) (lf 14430134419) (lf 14430134419)) (node (lf 141303419363561) (lf 17181016076) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 10182836929063844724740) (lf 13087653934) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 4362543145) (lf 9298059819944828796958) (lf 4362543145) (lf 4362543145)) (node (lf 761931) (lf 1130538756333289492) (lf 761931) (lf 761931)) (node (lf 9445872513899808129212) (lf 107763280150566) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 972878684850667656) (lf 1135017068199903304) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 12953575599) (lf 7084360466799689891884) (lf 12953575599) (lf 12953575599)) (node (lf 1876131) (lf 1130537658029604902) (lf 1876131) (lf 1876131)) (node (lf 3391797) (lf 7969885242734605287460) (lf 3391797) (lf 3391797)))) (node (node (node (lf 4630683653) (lf 3441023) (lf 4630683653) (lf 4630683653)) (node (lf 57727112224777) (lf 86871887822876) (lf 57727112224777) (lf 57727112224777)) (node (lf 1044953874296258756) (lf 12885524544) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 68726792478765) (lf 118756383326216) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 3020136461) (lf 878307491057238046) (lf 3020136461) (lf 3020136461)) (node (lf 385065) (lf 9298122869240100470812) (lf 385065) (lf 385065)) (node (lf 1098999269451923604) (lf 140754333794312) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 9224480056519836713138) (lf 9530114062) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10537312389) (lf 98966985867316) (lf 10537312389) (lf 10537312389)) (node (lf 516123) (lf 8264916056523206393896) (lf 516123) (lf 516123)) (node (lf 1663131) (lf 16845832248) (lf 1663131) (lf 1663131)) (node (lf 3187075) (lf 17181376568) (lf 3187075) (lf 3187075))) (node (node (lf 1302559) (lf 1080987066810892384) (lf 1302559) (lf 1302559)) (node (lf 581699) (lf 8265006130714777223212) (lf 581699) (lf 581699)) (node (lf 7852630117) (lf 107762542051396) (lf 7852630117) (lf 7852630117)) (node (lf 3211591) (lf 9076689898154307928120) (lf 3211591) (lf 3211591)))) (node (node (node (lf 4764803079) (lf 900803493190197272) (lf 4764803079) (lf 4764803079)) (node (lf 1044936279962468516) (lf 8855193845887406506012) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 100344237589254090412032012) (lf 131956428636256) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1135039063399416036) (lf 7969876220142187741192) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 96217938911371) (lf 878297596123529256) (lf 96217938911371) (lf 96217938911371)) (node (lf 1089970077883973778) (lf 774706002426953758) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 135804116164807) (lf 1130538755796418572) (lf 135804116164807) (lf 135804116164807)) (node (lf 16577872086) (lf 118757188632596) (lf 16577872086) (lf 16577872086))) (node (node (lf 711652314142883974) (lf 1597516) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 1400987) (lf 11274911784) (lf 1400987) (lf 1400987)) (node (lf 6510338135) (lf 16846258284) (lf 6510338135) (lf 6510338135)) (node (lf 3277077) (lf 17181491270) (lf 3277077) (lf 3277077))) (node (node (lf 29140078370853) (lf 711652309108768792) (lf 29140078370853) (lf 29140078370853)) (node (lf 125907571875973) (lf 7084360467899201519662) (lf 125907571875973) (lf 125907571875973)) (node (lf 9003074085041038983332) (lf 1071965573368102982) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3178841) (lf 1044942872669454404) (lf 3178841) (lf 3178841)))) (node (node (node (lf 13356032135) (lf 774708756574732316) (lf 13356032135) (lf 13356032135)) (node (lf 90673421238057828838834188) (lf 8264925057125391384604) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 1071978770662473870) (lf 9298122893429356281928) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 16040943791) (lf 78074720927756) (lf 16040943791) (lf 16040943791))) (node (node (lf 663565) (lf 878307491996762156) (lf 663565) (lf 663565)) (node (lf 134702591025317) (lf 8264952079822667284510) (lf 134702591025317) (lf 134702591025317)) (node (lf 6510288921) (lf 1130538755930636302) (lf 6510288921) (lf 6510288921)) (node (lf 1693418338057388088) (lf 7969822184643240591382) (lf 1693418338057388088) (lf 1693418338057388088))) (node (node (lf 10330573028832560988180) (lf 963875879145439267) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 12953559213) (lf 1008898681950797864) (lf 12953559213) (lf 12953559213)) (node (lf 1585320401457348688) (lf 1130533259848810532) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3490079) (lf 135255768875116) (lf 3490079) (lf 3490079))) (node (node (lf 8412526040113556504708) (lf 95667712540696) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 44535120453701) (lf 900815588086579246) (lf 44535120453701) (lf 44535120453701)) (node (lf 16577847527) (lf 1130533263338471512) (lf 16577847527) (lf 16577847527)) (node (lf 3195235) (lf 140750776565830) (lf 3195235) (lf 3195235))))) (node (node (node (node (lf 1597579) (lf 3539321) (lf 1597579) (lf 1597579)) (node (lf 57727112241189) (lf 8855337958876459368472) (lf 57727112241189) (lf 57727112241189)) (node (lf 99135164195684672269221896) (lf 900818886621462580) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 1080992019110461608) (lf 6789041405042750504968) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 900812294652502148) (lf 1080971123422527516) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 131404458745999) (lf 8265006121918684200988) (lf 131404458745999) (lf 131404458745999)) (node (lf 14564352149) (lf 882790748243132424) (lf 14564352149) (lf 14564352149)) (node (lf 132507124990184) (lf 882782498147827724) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 99516071190675) (lf 107214061273134) (lf 99516071190675) (lf 99516071190675)) (node (lf 106115288703129) (lf 1134993975838081054) (lf 106115288703129) (lf 106115288703129)) (node (lf 1810643) (lf 1130512368188047382) (lf 1810643) (lf 1810643)) (node (lf 210014103650366) (lf 130853024677926) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 1286299) (lf 117660831105100) (lf 1286299) (lf 1286299)) (node (lf 4362575929) (lf 8855247897879028072492) (lf 4362575929) (lf 4362575929)) (node (lf 1892515) (lf 1130512370469748792) (lf 1892515) (lf 1892515)) (node (lf 3375425) (lf 882796791798988838) (lf 3375425) (lf 3375425)))) (node (node (node (lf 11074084997) (lf 13086851107) (lf 11074084997) (lf 11074084997)) (node (lf 57728185999369) (lf 7895918118056491204636) (lf 57728185999369) (lf 57728185999369)) (node (lf 1044953874296258696) (lf 138551351017536) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 68726792429645) (lf 9002749773083725561864) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 42334217805837) (lf 107212987531294) (lf 42334217805837) (lf 42334217805837)) (node (lf 368681) (lf 6346436652957855711262) (lf 368681) (lf 368681)) (node (lf 48934106488855) (lf 1130493675819008012) (lf 48934106488855) (lf 48934106488855)) (node (lf 139104664576181) (lf 17181032462) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 1237015) (lf 1008905283517022260) (lf 1237015) (lf 1237015)) (node (lf 1564861) (lf 7084333443002902364200) (lf 1564861) (lf 1564861)) (node (lf 8389402717) (lf 13288128539) (lf 8389402717) (lf 8389402717)) (node (lf 3350935) (lf 127556503011396) (lf 3350935) (lf 3350935))) (node (node (lf 855771350710796430) (lf 1135039058432458864) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 1630403) (lf 8855337969871575646252) (lf 1630403) (lf 1630403)) (node (lf 7852564517) (lf 1130522266879852612) (lf 7852564517) (lf 7852564517)) (node (lf 3457353) (lf 1062950674377605176) (lf 3457353) (lf 3457353)))) (node (node (node (lf 2617434119) (lf 963853888912908312) (lf 2617434119) (lf 2617434119)) (node (lf 1400875) (lf 94568469331996) (lf 1400875) (lf 1400875)) (node (lf 100344827939109294114897932) (lf 963875879145537600) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1135037413930598572) (lf 891787498379329544) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 10671480967) (lf 92369916100648) (lf 10671480967) (lf 10671480967)) (node (lf 64325255864357) (lf 9297933719155262193694) (lf 64325255864357) (lf 64325255864357)) (node (lf 8191327264458147414166) (lf 747682759824424974) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 7986913385) (lf 135249863294996) (lf 7986913385) (lf 7986913385))) (node (node (lf 963857191877664902) (lf 15033172003) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 1548349) (lf 138549740404776) (lf 1548349) (lf 1548349)) (node (lf 6376054815) (lf 16510050422) (lf 6376054815) (lf 6376054815)) (node (lf 3424537) (lf 15972810832) (lf 3424537) (lf 3424537))) (node (node (lf 88255274414894044026257412) (lf 9297870665461944008728) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 12027664485213765386246) (lf 105564793733166) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 7047274567) (lf 140754334302278) (lf 7047274567) (lf 7047274567)) (node (lf 3440987) (lf 1107993268392165444) (lf 3440987) (lf 3440987)))) (node (node (node (lf 2751668233) (lf 878297595318222876) (lf 2751668233) (lf 2751668233)) (node (lf 130303739076749) (lf 7379508363183486566428) (lf 130303739076749) (lf 130303739076749)) (node (lf 6510223437) (lf 1080987063388209228) (lf 6510223437) (lf 6510223437)) (node (lf 62129856946281) (lf 81373255860236) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1543675923) (lf 107213927055404) (lf 1543675923) (lf 1543675923)) (node (lf 9002857885867424759972) (lf 117658348077086) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14564384969) (lf 738675560972320788) (lf 14564384969) (lf 14564384969)) (node (lf 2056427) (lf 91270471270436) (lf 2056427) (lf 2056427))) (node (node (lf 101715094462613) (lf 1008911876090257472) (lf 101715094462613) (lf 101715094462613)) (node (lf 12685058205) (lf 8855401018067335692328) (lf 12685058205) (lf 12685058205)) (node (lf 141302345474265) (lf 1130538757407031332) (lf 141302345474265) (lf 141302345474265)) (node (lf 3227941) (lf 135256305746036) (lf 3227941) (lf 3227941))) (node (node (lf 10847144907794660253730) (lf 8264925054926368129048) (lf 10847144907794660253730) (lf 10847144907794660253730)) (node (lf 48933703852103) (lf 1080959575597350958) (lf 48933703852103) (lf 48933703852103)) (node (lf 16577781927) (lf 1130533264412213352) (lf 16577781927) (lf 16577781927)) (node (lf 3211625) (lf 1062968266563715152) (lf 3211625) (lf 3211625)))))) (node (node (node (node (node (lf 1106053) (lf 3162479) (lf 1108013059601662032) (lf 1106053)) (node (lf 127005338443943) (lf 105563317338136) (lf 127005338443943) (lf 127005338443943)) (node (lf 57729259986953) (lf 8855446057362144362542) (lf 57729259986953) (lf 57729259986953)) (node (lf 62129453998121) (lf 1130534364192292972) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 110511187370119) (lf 13087506460) (lf 110511187370119) (lf 110511187370119)) (node (lf 8707709974640019669132) (lf 9297969746852769595420) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 7584096337) (lf 9298239994716249522262) (lf 7584096337) (lf 7584096337)) (node (lf 7584211025) (lf 107761535320076) (lf 7584211025) (lf 7584211025))) (node (node (lf 14161207443) (lf 1080971124496269356) (lf 14161207443) (lf 14161207443)) (node (lf 1515577) (lf 864777994974527518) (lf 1515577) (lf 1515577)) (node (lf 15101272265) (lf 1130512368053829652) (lf 15101272265) (lf 15101272265)) (node (lf 1711436585126035516) (lf 118758262374436) (lf 1711436585126035516) (lf 1711436585126035516))) (node (node (lf 119307280490633) (lf 109962102145096) (lf 119307280490633) (lf 119307280490633)) (node (lf 1564735) (lf 7084333445201925619756) (lf 1564735) (lf 1564735)) (node (lf 140752589668568) (lf 1130512369261789222) (lf 140752589668568) (lf 140752589668568)) (node (lf 3211559) (lf 8560036937906308562980) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1409359877) (lf 3416479) (lf 1409359877) (lf 1409359877)) (node (lf 57728185999399) (lf 8855401009271242670104) (lf 57728185999399) (lf 57728185999399)) (node (lf 128107668906183) (lf 8265105214304626065460) (lf 128107668906183) (lf 128107668906183)) (node (lf 7449976939) (lf 675614716265152520) (lf 7449976939) (lf 7449976939))) (node (node (lf 13624254603) (lf 783715955963707422) (lf 13624254603) (lf 13624254603)) (node (lf 1071961176664227982) (lf 9298059818845317169180) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 14564237461) (lf 1130522262853320712) (lf 14564237461) (lf 14564237461)) (node (lf 7852679251) (lf 1044912086343876620) (lf 7852679251) (lf 7852679251))) (node (node (lf 86321931657349) (lf 1135014320159031342) (lf 86321931657349) (lf 86321931657349)) (node (lf 105565532881048) (lf 6420241649148895789096) (lf 105565532881048) (lf 105565532881048)) (node (lf 1827019) (lf 1130537656955863062) (lf 1827019) (lf 1827019)) (node (lf 141304157569248) (lf 12348686392) (lf 141304157569248) (lf 141304157569248))) (node (node (lf 10478164998020038606868) (lf 131954482479180) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 1153027620231151800) (lf 117659287601196) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1990819) (lf 1130533261190987832) (lf 1990819) (lf 1990819)) (node (lf 3547567) (lf 1044926379995037734) (lf 3547567) (lf 3547567)))) (node (node (node (lf 11074183301) (lf 774708756306296856) (lf 11074183301) (lf 11074183301)) (node (lf 128105521160359) (lf 6420223628153316507676) (lf 128105521160359) (lf 128105521160359)) (node (lf 1663115) (lf 14362001484) (lf 1663115) (lf 1663115)) (node (lf 139104396091627) (lf 9002758780282980319240) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 94567463469188) (lf 1080953531370700830) (lf 94567463469188) (lf 94567463469188)) (node (lf 925737) (lf 756691603917439006) (lf 925737) (lf 925737)) (node (lf 103367511432038939215151126) (lf 85221547048972) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1135041812513980596) (lf 7969885230639977381902) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 87421443301523) (lf 12885426211) (lf 87421443301523) (lf 87421443301523)) (node (lf 1564851) (lf 8855220874082240544808) (lf 1564851) (lf 1564851)) (node (lf 1843421) (lf 2056272) (lf 1843421) (lf 1843421)) (node (lf 3211529) (lf 17181474884) (lf 3211529) (lf 3211529))) (node (node (lf 303139) (lf 702645109854011416) (lf 303139) (lf 303139)) (node (lf 11953940561512800755778) (lf 1135001672419475500) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 15638241445) (lf 1130538759554515012) (lf 15638241445) (lf 15638241445)) (node (lf 3162451) (lf 1153056756886061112) (lf 3162451) (lf 3162451)))) (node (node (node (lf 11208302727) (lf 1080971123154092056) (lf 11208302727) (lf 11208302727)) (node (lf 15772016811) (lf 8855211860285916020764) (lf 15772016811) (lf 15772016811)) (node (lf 16040648847) (lf 9298122889031309770816) (lf 16040648847) (lf 16040648847)) (node (lf 7449960495) (lf 1044909887320621064) (lf 7449960495) (lf 7449960495))) (node (node (lf 122893) (lf 1135014319756378152) (lf 122893) (lf 122893)) (node (lf 101716973740197) (lf 7895990176750040891422) (lf 101716973740197) (lf 101716973740197)) (node (lf 1777753) (lf 891797947900542990) (lf 1777753) (lf 1777753)) (node (lf 7986683961) (lf 101165136543766) (lf 7986683961) (lf 7986683961))) (node (node (lf 48929945346069) (lf 16912769148) (lf 48929945346069) (lf 48929945346069)) (node (lf 4094074925) (lf 8855301938875533361192) (lf 4094074925) (lf 4094074925)) (node (lf 1827031) (lf 1130494776941264932) (lf 1827031) (lf 1827031)) (node (lf 3473693) (lf 134154915053656) (lf 3473693) (lf 3473693))) (node (node (lf 125906229469349) (lf 7895963151853741735960) (lf 125906229469349) (lf 125906229469349)) (node (lf 15503794375) (lf 131953073193006) (lf 15503794375) (lf 15503794375)) (node (lf 7986798663) (lf 130852286480464) (lf 7986798663) (lf 7986798663)) (node (lf 3408225) (lf 1153040265016705092) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 1597573) (lf 3342703) (lf 140753326932048) (lf 1597573)) (node (lf 8486285992611741450374) (lf 123155503644696) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 57730333745221) (lf 109963242962996) (lf 57730333745221) (lf 57730333745221)) (node (lf 132506789404841) (lf 1130538762373087342) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 110512261111941) (lf 900805692213452828) (lf 110512261111941) (lf 110512261111941)) (node (lf 7449468967) (lf 117658213859356) (lf 7449468967) (lf 7449468967)) (node (lf 1990867) (lf 10402988040) (lf 1990867) (lf 1990867)) (node (lf 7584161873) (lf 129751768203276) (lf 7584161873) (lf 7584161873))) (node (node (lf 29139004497941) (lf 810743601377476654) (lf 29139004497941) (lf 29139004497941)) (node (lf 3825639465) (lf 9298023791147809767454) (lf 3825639465) (lf 3825639465)) (node (lf 1008925627905540248) (lf 1130531059751780372) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 141304224653501) (lf 135250937036836) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 972861642219094152) (lf 1008916280780783688) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 4228243487) (lf 8855220876281263800364) (lf 4228243487) (lf 4228243487)) (node (lf 1925349) (lf 1130531060959739942) (lf 1925349) (lf 1925349)) (node (lf 3391789) (lf 7305793448880598712356) (lf 3391789) (lf 3391789)))) (node (node (node (lf 2483134469) (lf 3359103) (lf 2483134469) (lf 2483134469)) (node (lf 7046766629) (lf 6346391615862070296604) (lf 7046766629) (lf 7046766629)) (node (lf 119310502109321) (lf 9298167918430513791028) (lf 119310502109321) (lf 119310502109321)) (node (lf 1941613) (lf 107761266884616) (lf 1941613) (lf 1941613))) (node (node (lf 1155085) (lf 10940039198) (lf 1155085) (lf 1155085)) (node (lf 385069) (lf 1134992876326453276) (lf 385069) (lf 385069)) (node (lf 990910679371776148) (lf 1130537656016338952) (lf 990910679371776148) (lf 990910679371776148)) (node (lf 16577880275) (lf 140746884251660) (lf 16577880275) (lf 16577880275))) (node (node (lf 10268876933) (lf 878307492533633076) (lf 10268876933) (lf 10268876933)) (node (lf 516157) (lf 7379472340983537303592) (lf 516157) (lf 516157)) (node (lf 2056403) (lf 11141341222) (lf 2056403) (lf 2056403)) (node (lf 141303352131776) (lf 130854232637496) (lf 141303352131776) (lf 141303352131776))) (node (node (lf 990895282651873428) (lf 1080981571400237142) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 140750441906360) (lf 7379562415175108132908) (lf 140750441906360) (lf 140750441906360)) (node (lf 7852597349) (lf 140754334187576) (lf 7852597349) (lf 7852597349)) (node (lf 3293509) (lf 8560172056890246201400) (lf 3293509) (lf 3293509)))) (node (node (node (lf 1006706695) (lf 10201096216) (lf 1006706695) (lf 1006706695)) (node (lf 128104447385737) (lf 7379454319987958022172) (lf 128104447385737) (lf 128104447385737)) (node (lf 59928820162573) (lf 123159664394326) (lf 59928820162573) (lf 59928820162573)) (node (lf 132507057823917) (lf 1153022668803866632) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 1171471) (lf 774711505823563816) (lf 1171471) (lf 1171471)) (node (lf 12148170899) (lf 94568603549726) (lf 12148170899) (lf 12148170899)) (node (lf 135804250415303) (lf 1130533258238197772) (lf 135804250415303) (lf 135804250415303)) (node (lf 974935) (lf 8560262105793049591822) (lf 974935) (lf 974935))) (node (node (lf 118207768879239) (lf 13423370312) (lf 118207768879239) (lf 118207768879239)) (node (lf 1466539) (lf 7379508369780556333096) (lf 1466539) (lf 1466539)) (node (lf 1810589) (lf 15570526312) (lf 1810589) (lf 1810589)) (node (lf 3522833) (lf 129755660517446) (lf 3522833) (lf 3522833))) (node (node (lf 1400995) (lf 6420178589958019465240) (lf 1400995) (lf 1400995)) (node (lf 11953940561512599404548) (lf 8855446056262632734764) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 16443547845) (lf 1130522267014070342) (lf 16443547845) (lf 16443547845)) (node (lf 3473751) (lf 9002902928456405270596) (lf 3473751) (lf 3473751)))) (node (node (node (lf 13355835527) (lf 711654507528044572) (lf 13355835527) (lf 13355835527)) (node (lf 7315234853) (lf 7379481341585722294300) (lf 7315234853) (lf 7315234853)) (node (lf 130855441318030) (lf 1080973869248512072) (lf 130855441318030) (lf 130855441318030)) (node (lf 16175194343) (lf 1107960283043332104) (lf 16175194343) (lf 16175194343))) (node (node (lf 663567) (lf 13087637548) (lf 663567) (lf 663567)) (node (lf 103916265447589) (lf 7084360459103108497438) (lf 103916265447589) (lf 103916265447589)) (node (lf 5973401625) (lf 1130531059349127182) (lf 5973401625) (lf 5973401625)) (node (lf 7047159865) (lf 17181098006) (lf 7047159865) (lf 7047159865))) (node (node (lf 48929945329673) (lf 105564055633984) (lf 48929945329673) (lf 48929945329673)) (node (lf 8389107757) (lf 8855337967672552390696) (lf 8389107757) (lf 8389107757)) (node (lf 12986944728738600517712) (lf 891802896575283236) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3408159) (lf 135255500439656) (lf 3408159) (lf 3408159))) (node (node (lf 8412526040113757855906) (lf 7895981166252251250712) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 14430036103) (lf 7896071250339426730030) (lf 14430036103) (lf 14430036103)) (node (lf 16577798375) (lf 17181139024) (lf 16577798375) (lf 16577798375)) (node (lf 3514795) (lf 1062958370958999622) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1597575) (lf 3408249) (lf 1597575) (lf 1597575)) (node (lf 2751782949) (lf 9298023787849274884120) (lf 2751782949) (lf 2751782949)) (node (lf 48933703852041) (lf 864790089602433076) (lf 48933703852041) (lf 48933703852041)) (node (lf 128108474212521) (lf 76974940848136) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 900812293645844612) (lf 107212853313564) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 105015105872015) (lf 7379562406379015110684) (lf 105015105872015) (lf 105015105872015)) (node (lf 16309182611) (lf 747682759421771784) (lf 16309182611) (lf 16309182611)) (node (lf 141303419347177) (lf 9002749775282748817420) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 10182836931262867980292) (lf 864786796906020910) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 4362543129) (lf 963857187447865374) (lf 4362543129) (lf 4362543129)) (node (lf 778315) (lf 16845553686) (lf 778315) (lf 778315)) (node (lf 9335178535360133824700) (lf 11140726822) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 972878684850651272) (lf 1135017065582231619) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 12953575583) (lf 810742496027377708) (lf 12953575583) (lf 12953575583)) (node (lf 1925351) (lf 1130538757541249062) (lf 1925351) (lf 1925351)) (node (lf 3424565) (lf 8560262117887677497380) (lf 3424565) (lf 3424565)))) (node (node (node (lf 4630814725) (lf 3506559) (lf 4630814725) (lf 4630814725)) (node (lf 3825541129) (lf 7084261378811794538524) (lf 3825541129) (lf 3825541129)) (node (lf 972888033719779464) (lf 117660629778496) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 68727060930637) (lf 127552476479496) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 5167620109) (lf 900806791725080606) (lf 5167620109) (lf 5167620109)) (node (lf 532527) (lf 8855446047466539712540) (lf 532527) (lf 532527)) (node (lf 1098999269854576788) (lf 1130484879725854732) (lf 1098999269854576788) (lf 1098999269854576788)) (node (lf 2007157) (lf 130851414065166) (lf 2007157) (lf 2007157))) (node (node (lf 12147990677) (lf 98961147322420) (lf 12147990677) (lf 12147990677)) (node (lf 417835) (lf 8855211866882985787432) (lf 417835) (lf 417835)) (node (lf 9224371956932425629850) (lf 13153894427) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3195139) (lf 108864805060676) (lf 3195139) (lf 3195139))) (node (node (lf 10551960965571011592206) (lf 1135030262339436640) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 614467) (lf 8855301941074556616748) (lf 614467) (lf 614467)) (node (lf 7315693637) (lf 138001863278660) (lf 7315693637) (lf 7315693637)) (node (lf 3227975) (lf 1153030368606601272) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1543626759) (lf 900827138058944536) (lf 1543626759) (lf 1543626759)) (node (lf 1044928033423917192) (lf 9297915703657241051164) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 100344827885064449117683724) (lf 138553498501216) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 9298240007368016167084) (lf 8560172030501967134728) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 10671480971) (lf 810740302842593320) (lf 10671480971) (lf 10671480971)) (node (lf 1482805) (lf 7895981169550786134046) (lf 1482805) (lf 1482805)) (node (lf 118211661586583) (lf 140747891376140) (lf 118211661586583) (lf 118211661586583)) (node (lf 135805928259798) (lf 127553281785876) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 7895918115861830975622) (lf 14362632278) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 2056363) (lf 117659019165736) (lf 2056363) (lf 2056363)) (node (lf 794719) (lf 15973179502) (lf 794719) (lf 794719)) (node (lf 3162391) (lf 14496235600) (lf 3162391) (lf 3162391))) (node (node (lf 88255274414894044227608610) (lf 7895918115857467949080) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 1026930679425286276) (lf 810743595539005486) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1892455) (lf 1130534361642156102) (lf 1892455) (lf 1892455)) (node (lf 3211609) (lf 1062957271447371844) (lf 3211609) (lf 3211609)))) (node (node (node (lf 1122313) (lf 878296495806578716) (lf 1122313) (lf 1122313)) (node (lf 95119232770189) (lf 8855220867485170778140) (lf 95119232770189) (lf 95119232770189)) (node (lf 53331750395977) (lf 1008923970718318668) (lf 53331750395977) (lf 53331750395977)) (node (lf 16040911023) (lf 7231763265011608305676) (lf 16040911023) (lf 16040911023))) (node (node (lf 663561) (lf 900814494413422636) (lf 663561) (lf 663561)) (node (lf 134702859460757) (lf 9297969747952281223198) (lf 134702859460757) (lf 134702859460757)) (node (lf 5973286937) (lf 140754333843470) (lf 5973286937) (lf 5973286937)) (node (lf 1693417238545760312) (lf 9076626829067826954262) (lf 1693417238545760312) (lf 1693417238545760312))) (node (node (lf 10330573028832560988168) (lf 963875879145463872) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 12953559197) (lf 1080956277062467624) (lf 12953559197) (lf 12953559197)) (node (lf 1585320401457315920) (lf 1071946881670430756) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3522847) (lf 17181802604) (lf 3522847) (lf 3522847))) (node (node (lf 1368103) (lf 7379481339386699038744) (lf 1368103) (lf 1368103)) (node (lf 48933166964805) (lf 7896107279136445759534) (lf 48933166964805) (lf 48933166964805)) (node (lf 16040911047) (lf 1130534362850115672) (lf 16040911047) (lf 16040911047)) (node (lf 3260771) (lf 8560262136579375169606) (lf 3260771) (lf 3260771))))) (node (node (node (node (lf 1335443) (lf 3187075) (lf 1335443) (lf 1335443)) (node (lf 3825541159) (lf 963853888912982040) (lf 3825541159) (lf 3825541159)) (node (lf 99135754527527676485877768) (lf 963869282075770932) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 8855486620552901755048) (lf 639585919246123016) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 1138699) (lf 1134996726765027356) (lf 1138699) (lf 1138699)) (node (lf 855780147877691534) (lf 8855301932278463594524) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 14832836805) (lf 1130511267736879112) (lf 14832836805) (lf 14832836805)) (node (lf 140753663541484) (lf 9002893890470824935436) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 10268876947) (lf 963877534318641198) (lf 10268876947) (lf 10268876947)) (node (lf 101716973658265) (lf 8265105202209998159902) (lf 101716973658265) (lf 101716973658265)) (node (lf 1810635) (lf 85222218137622) (lf 1810635) (lf 1810635)) (node (lf 141304224686305) (lf 135251071254566) (lf 141304224686305) (lf 141304224686305))) (node (node (lf 1302683) (lf 123156241842252) (lf 1302683) (lf 1302683)) (node (lf 1441187619047702584) (lf 9297969755648862617644) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1990891) (lf 101165472284728) (lf 1990891) (lf 1990891)) (node (lf 3408193) (lf 7969876236634862157862) (lf 3408193) (lf 3408193)))) (node (node (node (lf 13221568645) (lf 878287699444989976) (lf 13221568645) (lf 13221568645)) (node (lf 101716168335525) (lf 8264852999531353325596) (lf 101716168335525) (lf 101716168335525)) (node (lf 1044953874296242312) (lf 13422395464) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 68726792233005) (lf 1153011673687425032) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 95118293049483) (lf 963857187447791646) (lf 95118293049483) (lf 95118293049483)) (node (lf 7583670313) (lf 6641584558137745408030) (lf 7583670313) (lf 7583670313)) (node (lf 65426915254295) (lf 1130494775330652172) (lf 65426915254295) (lf 65426915254295)) (node (lf 16443662517) (lf 1153012773601722382) (lf 16443662517) (lf 16443662517))) (node (node (lf 47830836387863) (lf 1008913530995081268) (lf 47830836387863) (lf 47830836387863)) (node (lf 1548467) (lf 7379481348182792060968) (lf 1548467) (lf 1548467)) (node (lf 6510321693) (lf 13288824902) (lf 6510321693) (lf 6510321693)) (node (lf 3449251) (lf 129755526299716) (lf 3449251) (lf 3449251))) (node (node (lf 999886538786652302) (lf 1135039055815114819) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 1663171) (lf 9298059827641410191404) (lf 1663171) (lf 1663171)) (node (lf 6778560549) (lf 1130531062973005892) (lf 6778560549) (lf 6778560549)) (node (lf 3162443) (lf 1071957873766563896) (lf 3162443) (lf 3162443)))) (node (node (node (lf 4764917767) (lf 963877532842246168) (lf 4764917767) (lf 4764917767)) (node (lf 11745468587) (lf 7084324429206577840156) (lf 11745468587) (lf 11745468587)) (node (lf 16040681671) (lf 1008911876090331200) (lf 16040681671) (lf 16040681671)) (node (lf 1135039063399366828) (lf 7969885227341442498568) (lf 1135039063399366828) (lf 1135039063399366828))) (node (node (lf 11745222791) (lf 107213658619944) (lf 11745222791) (lf 11745222791)) (node (lf 64325255864341) (lf 6641611579735509680158) (lf 64325255864341) (lf 64325255864341)) (node (lf 9076798002144061571222) (lf 1130494775464869902) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 7986913369) (lf 17181081620) (lf 7986913369) (lf 7986913369))) (node (node (lf 963857191810515078) (lf 15033172035) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 4362575925) (lf 7379562412976084877352) (lf 4362575925) (lf 4362575925)) (node (lf 778271) (lf 16846340214) (lf 778271) (lf 778271)) (node (lf 3522841) (lf 16375513168) (lf 3522841) (lf 3522841))) (node (node (lf 99517413531813) (lf 6641584554839210524696) (lf 99517413531813) (lf 99517413531813)) (node (lf 12027736542807803314182) (lf 109962840309806) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 7047274535) (lf 118757658394704) (lf 7047274535) (lf 7047274535)) (node (lf 3490139) (lf 140750642348100) (lf 3490139) (lf 3490139)))) (node (node (node (lf 4899151881) (lf 810733698323603484) (lf 4899151881) (lf 4899151881)) (node (lf 846771849111306380) (lf 810733699934355484) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 7583965261) (lf 1135030259721961548) (lf 7583965261) (lf 7583965261)) (node (lf 62129856946257) (lf 82472767504396) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 5570207763) (lf 963864884029186092) (lf 5570207763) (lf 5570207763)) (node (lf 9002857885867424759956) (lf 123155906297886) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14564384921) (lf 1130493676355878932) (lf 14564384921) (lf 14564384921)) (node (lf 2072701) (lf 101166076067876) (lf 2072701) (lf 2072701))) (node (node (lf 101715094462601) (lf 1080969474624847936) (lf 101715094462601) (lf 101715094462601)) (node (lf 16980091061) (lf 9298122875837170237480) (lf 16980091061) (lf 16980091061)) (node (lf 1153045214564942040) (lf 140748495478820) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3260709) (lf 17181868148) (lf 3260709) (lf 3260709))) (node (node (lf 88859811084653856798556166) (lf 9297942723055982067736) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 57729796874311) (lf 1135002771931103278) (lf 57729796874311) (lf 57729796874311)) (node (lf 15503777959) (lf 1130534363923857512) (lf 15503777959) (lf 15503777959)) (node (lf 3309929) (lf 1071975465952673872) (lf 3309929) (lf 3309929)))))))
set_option maxRecDepth 524288 in
private def p29327 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xf7a8c1c1cd042146062f8842322ff171431051778392014c8bb50af82fa42ba8bdc3b322f545f63b1876ea1eb099c1ad47aba1ea1eaa8bdc02b079945e60e491778bd208028bac1c90bd6080285ac5f3216945ce14681fea2e31d2c8b7c79b0f7643f28b6c3b50bce12ec1f0516b891a13928b4d0830f69138e271878ca2cf1f8c3c551658bea41842cf8678a2c7434c3fd5161851e07fa8afc3b30b760f32271c79b0f760f7a270c4e10a4a138a8aec4ff2161456e2f384c107c145663ff80830e931f8c3a451578302019404c51558bf601a41f85153807244728a8c5c30c4143060e390c0a29307248a4514f82b6002c04a514d89a20fc28a5c00b000e05528a4c5df00ba08020b2c1c901fa05941009147828a1e243adc80d0eb50c160f2813906030c1419f8300a28b066c2ab83930e3640940dc51438ace0f9426d51418a8e15842c0508180ea420289fc14d0ad2137a89ec12b0a9e12c289dc5630b0905761b2835f06c22e7a0acc15d0026056289cd13922763c241188f2aa27708d411e8efea27338dc71682331c5144de7bf8f1105c23b7a89ac1cb008607b2501c319062a280a32fc5470a0e160232dc65f0b1e196a899c47308d602ac07151318ba607d2897c54f035944b635486c6a2571aa42e786c683870d0c19e8565038544a606b8022a24f151c2c041578202055a892c52908d906c60ce81b08e6b1cd43fd41b18a9e06c2891c6a920c1448605180e2a23f159c29b511d8146031a36cc6f90e551b5636a85990db1041e0cf81070a6d446e0919112842707342fe8212a11b0e5484651178a36445a88cc5630b02445e28f846a8b13151c86145878b12146c2c35115892e153c09184b0a227153c80c511185020a2413080c4a1130e64844510f833a06c2886c3950cf1442e2b28580a213028c0625107834606740625105839e09840115103a0460c8409d47b3872a0e9239ac7350f660f7a880c48f0d6943fe00a85a8a1fb17ac1efc3b507bd43ee1da806107c143e60e685f90b511d168198744a1ef018c054477b8ef643d64108746a1e7182c0ff90f1a0661fea3c8c81f0f2143be07a8e90a1db1ecc40f8744a1d737ac874c6dd1bd9439e20c83ff1941439612f829ea1c736ac16d8d12a1c3018c23650df8b521bec3578536a1bb172434990db8e12195286cc5ed0c39206618b8c3283bb071c83b81dc8e7f1cfc40c50d78a7a1c021e5c3b307950f6e1da83daa1ab1de4869c81f0f6543468688f1b042e3c22868c22f04463bf20ecc1c703b1433e03280948937126c29b50cd80c601a423650cb839a17e42d4801704214326175835aa18f35746a586e31a9d43161d985b108160f2a861c5630b01430616d85b30066076a054c25f0152038a85fd0bf01ea039c75a50bf9cea03bc74440cd8d861c4a064c0c90012033239cc6c10d7616a228ac6cf0e3111761b7863f0e0d115e3f687ef0f4507060cf81c0875f115c28a845c875b072c01e85d105ea092c0f9409d875e0cf41d6409b813a001c04d4737800a1ce439b50bd814e031a85dc57521731c7485bc82f0fc91d7640d875ca16b07341238210a16716cc0ec50b1891a137a7e0c5f304213ee68588fb91f761b8c7e050b1a1623fec3739006a1631bbc3729000a15f04040ad50ad8776072c0258022a157097c13f475390421d4a403c81f100d42a685287fca14f174c02583d68f5f1f8c3d750a590421dea851c6a90dad4286081835a8f07133c36b473d8e7a1e0a056c1a30159299e05b80b914cd42460f080228e871ddc2ba87430fe11db6848876ca13f1984152509d8bfa084284dc1cd042542660828154a12f04040aa47698a961da284ac0e10549424e1c081aea12320c43f2508f826a048c011412f823e04bc011508d84be0a920d7c54f035d422e83e8574a11315ac0cf80e10385421e0e685ff042542161bc83aaa0f3067483c4755901a1d52401c81310051c5637c8714a10720843d550818bfe08423e5c8310f9541fe3b187e68f1f209c3c7507d904a1f9a3e8c7ef0fa141ee39f87cca0df0674837507986ee06c283bc7af0fc61e0283ac37520a141ce3d588210fad41be2a8906ea0e31eac41087fca0df0e140d84beb871a0e445f5506d8d720dac382506b84be0a82834c5ef0c35419e2c686d28c4b189437486eb1e51189679586ed1ec9188e311858d0c493db67988f670dde3db2832c7411055418e057862f20a141862fa86d2a0870db4821505f905e208a82ec83320b72094826505986ea0e92826c3692099415e19083a4a0ab0c748105053839e07441ad505184be0a12827c6e10dbe3ca2826c5450d721c12825c79f0ec7209c3b1504983be0dec13f4107820e07023cac8270f29411e1df83c10a6d41161739040a087151431c8706a083097c1bd835aa07f06642a281a6a07b20943cf503b86fa04a480c50398a8a1c1281bc131032d40d63bc9033903e1e123d2c7430f491fce39a87f30b1540c61ca8728a05f0404011502d833e070a815c48d096120964138824a0531e74813c8310ed9409641b87758fde1dd2417c831105d408e18d902186e60e9280fc37b05011da61c081b08e831d043b4501d9d521a04755501b870a15440d7c19d025606ba80cc19d035d405e0cc853f06c6069a80ac19b0ab20e2c0dc45798122065a2bbc5790a2215da809c44508d5) (ReplayFast.packedGroup 6 0x76292dc03505b6076a92cc4b907c5495e02e8200a4ab17440f952538b1a07c2928c37b20a1493e2e3842b249b17c4310524b826240aa924c1490211491e032817f013149162e381f0a48742943fe860aa23f123488f473d806e16fc1e682db0f621cf40ed524184da48ca91fc0610bd6458291ed1fd0ef148ee8ff860a856300dc2d99239079a1ea484190330ffa07fc158860aa47308bc2079232a46f12440844f838bda3e0a91ac77f0eaa0452919c5bf03b241dc1e652318ba607ca917c375074a0d24142522d8ba607c2915c06502fe024a914c03d03d9489e2b384daa44b01a42158096a44715ac0e05221807e10c404b51d7a3ae45ca90fc0370b66182c3fe90a503b248761359152a43700dc1e652018bbe480290cc5df045207fa90bc56d0e5d48562f58061051e3e3a909c0350791484614d85f9213520c614d8830a3b7476c8a7480989462022907c5730f321f9a906c2670b511496292852d08e146160848022a2d345a48c2520b8b2e1952904c3970755204e1cb8812a40f17b42e086910c39431622590c4a36701748d95205872a0ea2901c5630cbd48062d8868f0c161fec819919ea3ff1fec8fed0d321f9453e018914ea3f71aa48dd51f9a0e20f1a8fbc28d03fd47d62f78620a3e70ddc80c51f1872e06f28afc03522bd3e3605380c49f071a5430d4f6d9eda3e341118f82a3df3c0c1fa8f00a3db45a41f051eb87ae173c25840a181421cda8f4c0691019479e01f91c8a3cb15ac0df51e3a1060f228f0c5c10d22187a8efc06502b54776005815aa3b741c48b951d9a2e616c401a91d78ffa475684183cca39317141eb4a1b89d213d450d51a3888e11c28cfc059051a177c0ff51738b62182a8b3c5f707e1456e8b39174a29f113486250b380b642ca7c7cf8f21f943ce2e583d6a1bb1494296846ca16743f42f5828d1f1d3e56392809c9f23159481641ad8a9606b27c7c7bb0f1a07fa7c3c6950c453db611c821f1f0d20c62fc820e904f209c7ca83f51f21209e20483fd1f1d207e01a83cc9037151c89d48138ad640b2408c5ff07e120362f883f08ff317f436947f780d6453a3f7c5df21e51fb62d6919e8fc718a486e46258c4a3db23f0c68123451f7e02991728fb70ed48ad47d9838e42ca066c6f9019914562ad8514834f06640d341bb833606ea0ebc1c703ad076e0e381da835306640d443c787660f1a1e4c3b307910f3e1d983ce8373066c0dc41b7833606da101c1c9040507ee0e481fa87c30ed41f041ff839207fa0fec1c903f90f8e1da83e28f4f103c8e447778f4e1dda3b5c7a70ed51d7e3d3875e8e9f1e9c3a747bf8fde1efa3cdc7ef0fd91d2e3cd874a8f731f8c3dc47c390221f0a3dec8110f791d36408874c8f2f206c3cb4799904e1e6219dc82706751f0641387c08f8f20c43e3473b901a1cea3e2c8130f89122e40f848a8887207c2214733903e1cca2c5c7f90b151f263fb858a8a331f8428c47c78fb214623dfc7df0a311e663ed851889171f1c245473b8f92122a221c7bf08850cee3cc833a800b1cec00247338e660012897c19d225d461602d9184a3a7152c885514189f645028bac06122e944c60e59130a2031bec88050fd80c243f2860c233218141661ca90588ed306743b441098342042235ac6fb0d6909a60e78268841f0734107420d839a08320d5c19d035506b60ce81ac836706740d941f5839607d20f9c1cb03e507be0e581ee83e3072c0f8420b839a082a316c6fd0c591c4e37c87128e231be438843f1877a0fc216ac1d105a907b60e581ec837f067c0df41c5833e07120dec19f03791c5e37c8716a0730dc481c43d787760f5a8e8c07121391fd62fd87f4a16b01c485a508780ea421a853c3bb214d473e011859b041d473624684daa1b7051c01142898b92436a141c28306820a228e5c6730d39472601a91a8a1e7088c879515588520ef42679154a38f00fc21a51c58a36147c23651c38b96462a8e0c245237f019c108c1cd0bf208428dec067048a42723c6c79b0f19467e11c919ea367089c8d951bb8bea1b42879c1c9051e1a1487950f1a1e2182a8dcc6292025138e2ee84e2a177155c85d51b78a5a13928dac1cd0bfa083284ec1cd2139428e2fe90a2879b0ecc1e64201839208028d9c1c90bbe08028d8c071042546be2ee83dea35b009c0b78082a35703640115161839245828d4c3b30b620f323eec4c30f9b14643e6881b0fb9469e0538536a34b16c42ec86850c1518ae3158536a33f1a2c305416781fa059c0a2514d830a467a410c0732299202624e853688cb119429b47f5877a01cc26c83f088e719a42c5880910421fd20b2c05d02c911be237852708e5202e409880aa34709c42db8451231146762f5806103920a3c8ce51a1830e467e01d8098a33b189c0ff880f8cd21e343cd880ea2e707241109172a337158c2bf51998e961e6c3dd83dd876a0f728cbc187007602528b7c06122de45d2840c1cd21013f060bd8098896f07347e044b38966147425b516d80c245b28cac06122f245be8b7878ca32717bc85151918bde18723c8c52d0a4e136a3c2c7910f09463e2f5806109c546362f9824922ff10c48bf4757903e1d5a8c5c3bb008a0f5a178c2f105d20d6a8b6d16d22ce45e28b8d171010546263138644a30f1ac4369514d8be20ef4213914ca2cf459c3dc51858bc6)) (q (ReplayFast.packedGroup 6 0x17cc6bf93a78b824ea29cfc04709654e766638c8ea73334ac11a8d4ea18f05ec0494d2f8b9a09f40f84cc7a73234bc03390c7042a32e466393a6a733431c10f8d32a18f08549e0818b278a4e6484e90c7031614ac0bf8531213a137c29a91e927394e669e0817f031608542958531273e4ec42e0842b273247a29cfd39f27614f1610a806300ce01a49d8852b0a6a4f12663c27d198d4f169038474a7834f049e1c03919714f069e0821501254f0629a852b21991eae3d591aca46b16f41709234a77f093493353bda06a07629ddc045220d4ee61aa8343033a068c06280c900860a029dbc1a10346073403a8022a76b157c0dd53b38a8a0dc43835029a0520e7a107c075041d4ec66a782231a5d49060189240a75f1a144c9525d806e16fc92e907707954eb605b8b30a7570ef42354cc7807a331a9d4c6970c394e9e695822b1a654e96697828f1aad4a3e8ff928e9973351407a8cb8a7470d541a581a3033e038c23382a0a7430b74594539f842a14d4295939da40e11aa6ddd39d1b7610346ef539d8822105c6da539b84fe196a95cc55f25714e668fa84dea72f1d5c0a2539586860d2c1d253938b8219642cb861aa72340d48b04ca3853e19e264ecc9d082610646da4c9d9946102c64e538f89fe0fc28ebc5b123ad4e3629a852b08d54e2e03087eea4ff08bc93f53898c5243e29c3c3bb077a10ea9c2c1e904fd4e0602a823127014e0e112938182e2020a9bfc5970cb94df62e086910c354dee2e884b4a6f300fc01d84aea6ef20143d783ca8f2742943c94d658ab24d3a407c80f03fd331e0d081a303e2072c2c9802299870e2c1cf4c97992e113c2258cc2992f331c2288db49927324c10b822d192d324e6b2822119254dd605b88faa6e708bc921d2430fb103362a6837f01994dc605e81a8a6df172c2e484aca6db153c05580a30a6e0d14887536b8a7e4ad29b4d06f00824cca9b3c15102a6008a9b2c557033214fc3cc5363891a13f4257536184ca0a929afc64d0c8e16a29aec569029a06fa9adc569029a07029acc53f268d4d5e29f934720fe15ca9aac53f268e4d4e83f85748e9f1d3c3f843e98c1a0fa421a53518a5a149c26f534f83761db63b68572a69b13fc99d534b905e409c1c9931b037619840678474a36f159c8db8474a69312342b383e509fa450c26e91458d9204f48a2534786da02d40d45345872e1cba9a1cfd51cce0fec7f65341870a1c4a97fc55125fd4cce2a89332a67f04a4180533580de1392153c55126690a8e153834905454c5e095912ea5870df498b445d8a764b0c22e533d8616303a99dc12b095d4ce63d28518a66f152c81d533582524cce1c29018a5f7152497d52c98a964b22998c7250b0d4c462a49310a65f02bc0d5532d8a7a41b2995c49502114ca61ca9056a64f0de438a53258a3a137a991c377035d0ea61b9831d07514c86036820aa63f1ae4379531da10211ba98dc3930abe1c7298cc44701594c5e09481aaa62b17340f852cd82164b32989c39520a94c463918714a61f1504383530d8a96430a985c2050651466e254919aa5231ac494853098a921c8c89d530786e64a9a982c0cf213d4a862a392a0a60717d433c53018e42027297fc3850e294bf62a0845c86670ccc17252fb8e3e44ea97cc64f0c9216a2970c55b25c14bde36792f5871a1c6a263c7d1098d4bce0ef82cf05f54b161c192c4a5e3077c17d52ef8cca1c72976c7290b0d4bae2a587692032010405f811b00454b162a492c4a5d3173c1eb420d8bf20832973c54b20314b9633982a0a58b1c7c96252e38e3e161a970c6cf0e354b7e142827f25bb17340f952db864202140ca52d986e2151496bc62f0e0d4b560ef92d50e120a0296ac1df05f94b4e1ba92a6a5a3123426e52cf87da16a2966c6b705fd4b2e28e90c2a593142486152c780da008a2cfc5910b3d4afe2a592bea58b194438a52c390561e6c2b752c180e6425a95fc72522754af61bc92a6a57713a42bb52b987261c6c95bd02503754ad608781a6a567209483652b186060d3c14052af874a0d2414052ad826e4062955d05f0e094aa639f88348f7f1efc41b52a7872a0eaa952c54b23e54a862b092a0a5470c8404e52a189f6160a30fc5ed0c3d1f463e88836a53f17440f7529d90521f0c22c529b84fe098c32a459f8b3e195294cc04703d93bc62e381ee9c87152c83c4e258a96443a3b9c74d0ee5388e7788e2500c2017c7114e259de2390c02e8e249de3014402980551de143b602984050bd6020c87683e0a4bb16fc92e52978b8e4a5601e81f0a3d310ac8f4502f80d640ba949c5eb03fd4a4608182d4a42301b4908528f8bbe16cc946c68f0c1520c60368830a50b009c942528b87e60f323bdc77b03b549c60239270a43716fc90d52898ad240b2943c24303e54a1620883cca5071ab416a5281808e174417c81f2a4ff16cc92e527d8f3e0e7a93dc26906b549e60158082899b16cc2ec868524864972265c4cd099614da91ad23503b549de2df81d904d6447293ac5bf079949ce2de925c896f090c25b44238b8a108a232c46108c945862f29160a4e309342e3926f85e607ca936c5c30c3549ae08081c0a4d304543aa8788a4cb499404152678be2109c3105265a3aa1d1a931c071096d108e21183d6841f17fc10752618d1e0ffc305525f8302433a92ec02f04da) (ReplayFast.packedGroup 6 0x4c417d5429862a2d62a13ca911b3e3122a12c1e92211508e090813300454f1630c93c4a8430c5c507541f860248b4259541d82620c02a0dd3670381506615b82c9180d505e1a7834106aa483206ac0d50045041e0e0810702b550565078c4f027e2bfaa09c2d10d69504631c8bc2a81f15042a28aaa8c5b1114316540d859e008aa05c36f0a8a4f448328706a8130b141608b34a80f14b4235540585424fec15253f9a0324fe4887520da0a648341ad540387162bfaa00c2b705822e329ffc38917c94ff6036909ca7f701b48c153f98082031a9fbd10f2032010488e53f597e20ad45b253f38656077c12b53f18152448482453ef85a20d6a9f6c0d103754f2e9e58302a7d7200c3be53e986b6414c13185a8a7570efc9d553df86f64f7a9f3cb751b3e294a9f2c2c5056e2d12357c6af0b514f8e033820aa08b097c1bd804f208a09fa9f0c48f09694f7e14093dd85ce0d6a9edc13703654f6616282c91701499e2a79266a7af1e941cf53d582161adc259533b8a164cea9e9c7631b3d4a1e1be9286a61f18dc98753d18a8a4d1a9e7d22d03e200f421f53cda08615148329346a7970d3c14353c98cd619bc2d453c786fa40629e2c09103be096a9e1c56708e14f061bd81eb2777097c140466d8cda19c42d44d6b87f235aa9b6c19d26d94e0e0299382a70310149c05239806e48e2930c5dd24c1476e20591daa403102c90052ef87224bba0edc5bd03b54d36246934ca56b0da495a44cd845e1332919c03724654e66082815a943713c450d51f780b247da245c3b909151cee1dc873a88870edc22152eb86da4baa92dc55f24b5372e1b88dcaa55b17d49cc529380c24a4a943c54f2559428e26990a2a33f171c94347db8446467a02fc05f0fb54ede1cb8f90a7471a042f182910c4e19a28f6c56b23d936162e68d849aa70bb46a9522d809648b2988c37926214d062a89340a52f093c94b51e78862479a408c075102144c60259130a71b0e4c813882f27194e5e1cb935aa71b157c92d81b90d9204f426f537d840e41aa9b8c53b08f615d2975c54326e14b3629f836909ea15cc83f936aa58f429c8e1827ea4eb443c9b480c6a4cf406488780a3211d499609a81b2a4b70e4c38d524386e215143b18825034e4b3481c521986fe04c436182fe9b3f150c6cf51ed873203840e251d58bf613541f851a98aae15ca87fc38125d543c61678dd4a1ab04a418f830105f61ab416785a90ce23752856c5550a7e15ca854c33d050142161be81ae8abb157409f81b8a0ef1c848424f8f8aca1c942c24de78ae6377e85b871a898f144c288838d0d9e131c38d433f869e0cfc0ef82809bab0a8415280a3258d372e2a281a89b7701b41094d899b1211c26d8c7430375367e05b81a89b134484037846a9b0b010c13e81f49adf17249c44d6b805616c493285dd005616c427791ed0799354e08192829a97014c90c4d1f8856479a684c065020205ec0ad4cfd899e1b520edc2e103b533a601b91d499c743c40ff4cdd8642094a64ecd391a960fdc69f40798b7e01e2607c095012e062c12a404f809e323c9e18ce6884f01842134079806e01e229ac0370b7e07621a8c06f2745013e0278ce685b7005c87f4079879641dc0ec404f80f24e3402783510be601e46a985350a560b6c14d846c86a3337402980791aa6013c6598351271a17b416d828b084e03dc6e544278bd63e3a1a8ccb9008a0d441fd840d1b950d466d884011b6901e665c8045009e354c1aa834b0be201e40fb8351084e4df41508c0f1a8a103469c4c0f83ee4e945ef43518082011464e835101ee34221a8c0451b76014c021802519660d443a3908301ee49d47824351a35a03dc6ef42db8c521a4433c40799aa6013c65c8041008601e466e82db0a62148c65c8045008212ba16dc5c106860d442138ce305f603dc6848f051b3e0b6c6074cdd81ee362203cc04f000e32e40218041008a33742068d530b8232cc6c48d0900f201fc20683f3101a12e46dd8f05104216fc68f80fd19c6367c92d93970ef1338e123926699bb32e40228c9d81ee36d2027c0771aa632e402783f3238632746a7404f9a9e03dc0278cfd1972013c07b8cdd077a338c9db80451b69338e02780f719ba33a40d081a319c642b47828de71b1216cc6b74ce3a74603ac6714cdd81ee013c66e8ce980de33a266ec0f7009e33f46b585b101ee013c9d180eb19ba379c6b7c0530fdd35ae07b804f077a32e49db80411a1233f46598de70bb21a148ec4cfd88ce33a60758ce899cf441c65c404f997201dc6a98d6f009e00940158029004e06740d180cb04fa35ac67e91c3094e10f2027c19d034603146ea8043000e32cc135804f214a1f64695404f809e1ed48d78d3e809f068c0cf805500a6013c6c28ce70536038a6eac19d019135de84191a89adf32e4659819d1ade01542ee8dd5220e0324012804304d635dc3ec90d507bd37562ee8cb3033a1a146ea910701920094022804304d635ac2d992429bab177402a8cb30e6a46926b7ccb3033a375488393bb019200940218db104d635bc8d290a90fb14e762d883ca8fbf17ac3ef53998c521a4c33c4d7fa1161c1a659cd53042a32cc9ce8d7f27314ea61f990a6996732cc10a8d7f998e32e2697c6bf0d69331e0218d2e9967331c10a8c930be635fc9d38cb29aff331c6498215045a))) (q (q (ReplayFast.packedGroup 6 0x12540aa54a1888a447a95bd31b0726157c95b545f85f6517c0f8549b840e0a8a87ac6fd21e9525e33a86770b514fbe37d93ee970301040218300966b525c59a82c31701525e15e82c7179d4f6e1be93daa8c31864350545d891a12d425884fd23851f463e884c2a59f15ac823945c934711c42378445259d267e4cf89a30045517e17d85d105fd500636484e4a7b315aca2f504ba80251825dad28720964f6409082b717694f66825812128022fc2825c12120964f64090904b180e0b0c5c65487906e1dd42ae504ba8ce412aa1ac06b02a9412e8259434a8d7049417f5435824230245c694350ed620b497e8bfaa8c32fc45dac2af176950b61cb902c82ef0c640bb53f58d8a1afc9e45021872e40829f2c5fb0da54f6615d82af179d432ea1693d0a09704841578ba8a08b0e5c82a50418a5e14842574b758ec20c4e1c8902727d908a6a358e2d1e2608a47954121862604845ba8651289938a6825839e99674484003910896cb4f64a438b6496eb04841bd86c328b5052e0a591e4968b42245854a2b80c6019c14f4523a7ca4fd2189c37b02420c4c18d83a506360dec1a3834925aa0272189cb5902425184189839504be148c32586530c5e4b4c39086f91966410413c82d11456436486590d094570484a308313072a097c291862f19661be482292d30e420c74150908d292e01b4a458e2900fa0b1c51545238df20dec9ef82810a460bd438b431382420c4c5a28b750e4252125bac0cd02410c4e5ba831284f30dec173827896eb2dd483b812096eb5184090834907422dd4328831296eb0dec5ba8710a8c34164a30549986f607a49f3549784be17cca02837b21b2481c0f58280a92317e433c546186f6518477e812128cf1c8406653858bde519c3694313856a5242090c31302424e141ca8c388a4f149ca4ac0bf0159523e1b88d9ea90f0b1c6345473a2524792a1bc6cf25714fc61b8903ea70b5254a4789d902424fc4843839706920deca4381df0502027434b869304b64e1423753f182420d241bd89d9290e077c14082550d2e02729e3ca9106e2509a316d2f90c5a16a29c2c06327e12766393809c82430484a4a42098a82317a090c37b07560824a4b949b039a51cc12f837b026627642cd85f90242375413f82f303552766a4b93c728e50826a50949706360c74a4d947304be315ca4c85f9041217cc8469385019e2d644ec807d191e38a24ecd43713b152661bd9473292e0eac9e3c31b04be5264a024121824250bc29093c6a9434224a394e29992238dc820822f05ce38a29c2c37b29164e12a4fc6cf189d50de1c993b50ede50dc548549b86f6526c1d5549d87f23972a4dd47320d652663398726a04b0e4c812543786e250da9c2d3850125525e82c9473a8e652561898c3884f309e41ad5493968a52461638c06a91f0c6ca43548d818a09faa3ec1c100d640b2099c37b026603040d5547397ca51cc18d947ca91700e40495489993608e46545487a8fa2f92a42c2bb056a2e02a41c06502a9520630785a8a8ff02a48908284a8fb0ad45ac547b87ca51e62b3846aa8e70c4ca3954778e563daaa3ace1b01ee3ad2a39c37b074a30e2a38c0390129501e2b39406a8df018c04b946d8012038a77ecbe518aa50a457f4219843208c41128efc843338ac10c8e28a8d751ac11382251c6d51ae78d823d1c5551a61c892e0a8cf164430e5429871e50a2921c3712485519601c827ea8c7013c65c862f2771409612f829f20d6033c3309025276951861cb83a4a37f0a948df829ea893019c8c1544384b609540338212a85319949f69025a04a4c6aa04c25f14a54f0632793c094a70e6452953e7818209fa9edc0af236d49f627b8178a36f153c9ed420d8a82113c383420ba36a0834843820b264201c48db433fa1ba1372189d28718ae50ec12f837b067e0d941c693e70502077ca04831324f94f9e1b294428627283c1898b58a1ab0d3c181509586ca1c1219fc33f02524ccc86a4b7585ea0a0219fc33f2891294e3399094867f0e34162833f060e0c7c5298363073e1e7c3b193e6867f0b2462a90d5058a0e3419f8a5316ea0d8c6cf87630f3e50a41cf545f868e0b3ca2ed1292059516e2a68716a8b31cbc79a5457868e486286ad0d518ad51563b18d9f18fd514e23f8c76a8a3099c3165407a80e1372a27c3e5086d513639780cca1e315341bf90f0867f0dfc0ef865122220cfc09682faa8970d8c6cf50f18d861c5a86ad08521aa0c1c1b2838d073e1e7c18f90f128130d941629409286e294a878c31f27c904661f2846e82270d1c1a790f0800704640018112a1ab4354a24c2c11751511e6cf8bc2a88b0744a0650d5a1aa4cfe1648c54a1ab50ec16294450252097c1bd8b5903be412499f828105f603042e4864903a20d1c4b090d4a60b4c6c98293b4a88b097c1bd836516b2077c14094438c5e503c383882b0e82509aa20c14d23d94b5e41292d6a87f41946e55437904a1d8c2a28dcb0e0e02bc3179250a48720943b1837b0a8a490c6e58707069e50daa1ec6fd04c60d6a9f6c55f27d9436e0a590daa8770adc5f2543980c6025aa1bc0af0c5e0a12a1acb8d27a229d291bc147246d44a606e9128a27b13fc246913ca86715143835431871e06ea8d5c0df235550be0d082cf2081036e2a28371285a069a06ac0db01a950b68329038a857) (ReplayFast.packedGroup 6 0xb14593541189e601fc241841ca7db155426146d78b4a166c36b53e78a9a1ce43894c2d86e21d8c4128dcb286602bc61653618ba21b1a9a6c54f26994d4618d82d4a1bf30bc86f85a8a67f018ca368094a553004ca1a5283a0a644a293ec1e127cd49962a784ae824f030409381aaa4470c9c79a520982fe070287ac03d0125004e00c801301c51abe82386af0a6d437e16d801d01c53dde2338434820b041477ec6b105a931a606f82a296cb153425646f5a5521bd259ac569283526ee9a893c2891f153c1c080c124c905ce247817316c9123e247817325a65212462c07121311e3e1cb92228ee30e449f6448f966a05ce10a933f02e50d9e2b3938c86770d9438342678b7a07620b9c26702e630e219bd06f26d249d488e936085b3153c88f4275a96251c20a5d1290296008a12ec5fb21bd05ce0908c1102e60ddc63e89bb26824bfc3288d5318d248140ce8395118a0e4c0cd83070df2414c317865118d2191c5d4896118920d9c77e876f0ee21e3c3ae867304ea0cec12e82a1040e1ce213ac0b906ce0cdc13a82d928c2283c621848f24f93bf69da80cf0ce60a8c12386a0918b4bfc46286f9033a414c32393410e7219cc30786a09aa70c849804c69a9e22ea24ddc17306ee4a9c0b9812118fa2f9460894e515fe4fb43b7882518ae31242a0906c891f283c03f8c4284cf26ec6348c3902e64bfc9a083850df21bfc09082670c963bf42e4819d072a097c829848f06b61ab42d48207292e41aa133d34125fe0e142a88efd072a04842e4819d0cb218a413390f5054a354c94181b300164472644c393290e4b82634c173137630e41c29208937705cc6348c3913764b4c77e4c6998fa42246348bf098fb0ddc90449bb8cb63ddc4dd8c7f17a218ec64449bb937618dca0849bb98fa2f3a2bcc50b0af1123e4dd848f284f0e0c1ad540f83c60952987c61529014c162e68654a07f18147ac4c2f803600540714c2d8c5e0a0a592c371298d1ace359849505a905ce0b98b5895731944a5e8710956f0e541ba94d282e704840b98a9d187230441c6835f073e1e7c3b19426953b30441858c3894cb125c35a4a3f9d0a03d479349fda07e1c723cbc54529ed1d9e75e80ef1ec51d9637d82d306b5123e2d2802105a90ebe00c800b018905ce4fe8a6502e62a441ca81211822097c1b48aff05c61d84a1342e3a04e20bc98242cd891e12c20b9ca91024230441b4942714ca27f451f8375033e0e5412f86f906b63024166837526521d943cb875d0ece1f0ca6f836904d631245078c55016e043c23f82e303a64eec31783af23da48cc09e8172947f097c0908a3f185e30841b8948f0ed620b49878a53185928fe1ba932929e527f653289fd2876048455c8a8314ea28fc1c8942927da2adc81386510f3a2c9454e8af586be4f1a55ccbe513fa50ec532812107222ae457a940f18370adc60d540fa7da409c3ce876f0ec60da46cf93c718bd2bd66048efc957350ec0908af506d22ae458593c70f3e1d8ca574ab994ca27f455c8c098ca22c9639094e6957350ec77e49fda876048455c8a7517b63024574904d13fa0e4c2af8823204e20bca654ab9957204845418c2f15ea0dc406894d729d52ae61c88b25157228fc9f6876f104a503c8364b2587220da4a6a8b2527da51543b754d5872253549f6905b0edd53561b4812129aa20ac3a094af9b3e2c62a1dd4af287630e2a7fc3e5087953f637c854d091a13fc23284dca07f0dc481f54f7861238a495a53d783c2022c12d503f906620e481f93d6a833072c0e6825498d3506415d8c68a95f2d6453294af17ca53dc39082bb18a952be0908c11295e2a42a7dc039018953e62c68678a95f315c5328375295e415e1cb9056a9ef0e5ca7ac375075527f64fe8c08a9e7315ca57ca0f288f1514a5f53c7871a538a95ec79d105e4b82532cba9295e4f1c532872105863152603c6a90da5299653292bd278d05ce03f817294cb301ca788a6515b22e341c7812117360da49f694470edd53c61578be4a9df12f40dc54cb837204f492d86c90d9e532c60054ed8be216a2603cc072095511e3b19446a9d7367c6104c0797524f1c60394e9872e41daa73c54d264d301e15782c3180d53961c88be4a78f4f1c62b54c38d62530aa71c30b073d40fe1b8903ea9c319843648718a9bf0c4450754dd8cc21452a6dc5c703e5536681393b4a9af1d843b59027105a4ed4a6ad04d15e9534e12f906310661dbc98254d18ed620b483654cfa09a417c97054cd8b8e0a0aa65c56722b927f62a289fd297f52fc826503f8ec6209481f82df207153262f993faa0c70dc42a28763104a418a982c39326094f1e5488121182241344158741278d531ea479065261d531635c90caa0c7372c8318706a463012c91854c380160b52a60c5c30d8d52fe4158741256952f614282812927010c92a5485a90a524aa5dc01b001a0312a5cc3c1077612b2a5bc39520ed52d617f804705f952c60088007018d3f1e36a8fc6a953157c1c981b8a76b0e4c9da4bb58c1a0f9c21c4121a9622ed418d81212951433e8a590cea843508461c4bb5976a52c609094b0a967425c80c54b1975252be1608c38a95b1cac79a4bb5976a1ece1b987b298fb18fc63e433f8ace0cfaa55c661019e0a8a98ed31d054552a65ac82bd1751529e1329318a94b073c0e682a0a947)) (q (ReplayFast.packedGroup 6 0x159c23a539981a250c29c3d5190c4146de294853308e1440634a846ea1ab159c26e50af80e60fc2810c5ff0b51377e2ac87610ec6409c3f381bb01de15d25dac4b1095e1b148c54b818aa24ccc17c8648815302a4316d52128e9098e2d482630c5929965618e552a9e39c2526d533096919261bf87168c27377c2ba44a18aae4bd224fc44708d911a61a3833d05f90df65969357149907ae00c800b018d02a6054867303d60df213bc4511d1107aeaaf837b03d60e5c1d280a908d207ac1cb81c1063a557c349837b250e03740cf846708c61a543248357093e184c25082772a05184e1bd8a1b0c2629949fa449f887a10e427e849f020d184ea6b861294cb0084aac815a9437072caa8464986f60a04a1282848c270dec86a46018aa21c5a1f3c50b087907ae05486930ada07aa11ac38d217502a6054856d2abe556c3959059046a0df694382f79966540a179c5290a6611aa173c53d0a762de2166c37b059a0bf418081d102724f62166c37b01ba035c0e581e922525114a3542358152408411a427b88fa120c551412580160b3c092945e846b02a42b6872b0d86556c5c0950284170df48db41eba1e21caa054c2f70ada4a1c300831d06360e841b981eb0d3a02a4aaf820b0a1e159ca8180a319660314835914b27fa42048b5420baa06028c65980c504f60f4c5da940481531a74317804f2abe192432780a929ae08d450d950721a2420410540a9887a4e1c03783e701524fbca7941eb8c020e8418e83730ada0bdc94386972a5e0b34aaa8009196651fc888828500de07ac17a82f304c6445c173850f091a548a173c60d085a4f8416d42cda50e55540048cb328fe4444142801700de535c0f582e705ea0bcc1aa8357222e183416693e88c0315b4943872b2ab654ba17bc56d01c20bdc18e831f0e56556ca0d44a185064444140804106ae126c95842f781c215ac0cf856d2756557c1bd955b0e560e8418d81c126420bdc25086970c26143c26884d308d61804299905325f20b4488046138c9e0dec06e84fd0daa056c8579399003e184c532943c8c270f9c30044a185ee15b4aaf955b0e56038418d856b0742070413593ab250e035c0cf869d1042184c88b846b0a1e14b429981512a4650341418045094251547198f491e0a432679c83fb2465128615a8bdf28da020471942f78ad615b4aaf955b0e560e840e0831b06f64eac94380d7033e0bdc34b94eb0942031402091c304f6410486484b28943535c070932121a21282a92c4131fa553ae327837b01ba10f41f383e514ca056c8579399003e50f6a92830285ef0dec2b593ab01ba035c34e861329d6535c2358283222214cc02282f68c270dec0cf860d0c2629941419111050201041a7835725621afc9f44a6586f6035c0cf81cb03d20b9c17a9367225250f436a8a64aabf4a1ca97555d8e56556e32890f0a913522411b823b1b4955661e085a50b361b4c26d55578e864ed2783c5570ae908d671a8f651eae3c1c11a9454aaab0dec06c825f24a20a0402180c4aaa70d8c0d44ac395863f841fd8ff6aaa3073c140554f87f2397a561c40708263f2a55ecac3058a2af2aa6c5cd0cb92e065c0911caa9718bc0275549aa92297c15b8a58aa930b041578a6c98e311dc638554789e22a8aaa2c26f04da3aa2a2ac48328a9550e2a8906f014649d2aa0c47d090613d450c54a38b86171c17e420b8ace01b49fe820b09b6138407094a2aa7f16c49c5553d872a421aa06c37b01ba0e5c882940caa770e4457055399c3239a42288e52aa6f0d240e04de78aae379a532ca650b5154d61c98d64aa470bcca914579863e04c42bc524989224922a8cc1cb2a3154ce8538300aa6302dc51741b78ab21d0c0db552f8192540aa96c2c1056e23a263ac4f118e954ae56892eb146d54a656b8b230c7e2c5aa91d0a72a45549e2ca85a30cb94a562e69294a4930b3c924537f8b1a4dfaa75c5f1230218842ca86c5096604e4a7555258d7e4be2a91c2f50969535e17994d6aa4303ac0778e32aa3f1b1417e551d8a7a14fc29d8aaea2031afc88054eb824a008a941c5c509591286a8394ea8013002400380e28937128424d42f78a3e14b40cf84af095a04e409282f72505546e23e8c5898e311f463853e986f64fa2a8cc1cd04a5545e3b192eaaa2b3fac7fd84071cc94ac61bd92b0aa270c1c1cf551195f20c54560508b8ab2422a70dc36306c20d945344e179c3603a470b8e88a30b06140bf91849c2f039471940e981d203b470b550f80d2543601e80969c373ad473a80f31c351db62ac876d0371542e05c80b514754f7601e943885df0bbc9ee550997424d5c544412d825a0474894550789ea13c44f255059eb23c9c3758f5eaa07540c74480f11c65540e07a80f71c2d54061a78341060553ce2d494a521bd435688882830502010486a44d589aa1192a78c14d0a0a137255ec2c1157953ae74580f51ead539629e853b1639537e29e9094a9970abc5f7541ba836532aa6bd0a705ea12caa6ac53d0a763182a69c48318e15036829940d06b53c76148828d1e39532ea6582b5055e2cb2a65cb87057a2cf2a63c6090ded52be2ac838b1b612b0e56182bd15a1521e2788b04958f11f45635485871e3592a40c2af15a151b6241847d17e9515623e8b68a87711f462e534f8ab20e2c9a754338f3615daa0dc2c1056e) (ReplayFast.packedGroup 6 0x45e4147878b12b61ee492c516fa4f245ba9f2c6fb0da545be6508c99042a45bc65083f5194949e637e86fb077a53b26ebc1650c0609626e7c6fd0a660d6429485211b8e36cc1de825c9b9312943708dd89b871b74aba84a51b5536760fd8dae9b0f1bf433c828b084d346e22883ca9a27104c93c4d0986ae0d341508d871bae0a3c4adc6cf17c51b6e6e483fb196907f6367895a83f70d141a686f9074a1ca20b2c2150df6090412581fb03fa1b6c68493e502c9341e6e18dbd081637820b2c1650a5214bc26e86d482cb455468384a502ca373c6ce4165a2aa341c25384a52ade0ffc36a84b91b421bac6ca8d1302ca349a683d56f1a0e0fe468d8d831b361bac36a8dc50972059468ec4a91a09341eab78d9d1b0e347436a84b902ca341c37584a91bb145268a48dad0dd638428a4c6e52ac5373e3758dd89b87103c20a8db69b5337b46d1c6e51b4134966e38d238dca366a684c1fd049634d43728d5e8db707ec1f980650db6342426887f722ce46da684c24b03f60fcc36d87f503fa336436d81fb07e6092c3fa956503f91b6e0fd86db03f9340668083ff081636ca680cdcd07f236da66cd55f1b451b6e6a083f307f2429c69d41fd849e35420fdc24f0db607f40fd8dd083fb1b6c1279573048247f46c741fb8db6093c10a9573206609046c781fb1a461bec0fe8cef00b247dc8bc85d72af2380a0fec24f04821b6c10a95732066363c2338dff0bca0a3c0fe41fb80ba45d48b08dd103f655846ff46dbaae640cc10a86db1a021f6c2ef914919b245d40fe8d1d051e119c6924d01848234c236dc2150482092c6e187fd21061b6c2eb85df1a0255ba36dc24b2ae640cc37d95691a121f6cab3957b21a6085481991611b521bec6e786db0bea43f46eb4dcf8972134c1f086ef1b9d36a637d8da90bea1b6c25c84d907c23672ab3c2152ae640cc8b090d322f233d4707846721fa376a684d569048255cc8698d0907be361a684c2410496360410a8dc30ffa420cab695669a0309041de86fd0df6148429781cb2ae216a46c185d11b2a457c6808d0909a212b2ab6c3bd0dfa14cc1ac85290a42072c2fd825d2ae217342e88d831b163644ab68d94aad31becab495772af717ecabcc4d90db555de1209578aad3090412595692aee559c03086e51bb555e66a080611a6155de6ce80611b0155a6120824b2ae640ccabb95690fb633d43728ce0aaef090410a9573206655dc0fe8d30aaef0904abb8d97051e119c707557784961fdcabac6e50dc6368a3fbc42909a206043fb55738ff6092c120824f042a370c6a855718dfa1bec0e583bb0ba616a2ab6c5b508960f1aab5c5d109595586146846719dd370e37e853306b214a429081cb1b860ef4ab585d304ba5582ab5d56b1b02366c2ef91730d1e3682ab5c3bd0dfa14cc37d83590a5214840e5956b04ba16a42fb956d0dca371aab6d1a50dca383aab5c5cd0ba255ac2ef86eb1b2955ae3f686eb1c11370e6e1956b2ade55b414595711b0e360c2d892611b1555c62138db322e61a3c6e6556daade55b46ce8d9b0b6249846d0556f8bba177c6c3556d8dfa1fb4ab685f50cf219ec8b98dc1255a3722ab6c6e51b8e376c2d892611bd955ae37e86fb03960eec2e985a90bea5582ab4cd812acf1b946cb5561aac2559637786e31b595586ab08da31b5a1294ab1c6dd1b5555863758e0d9c1a557e3728dfa9c1b12943728e109b87370c6ce8dd7234a1bac3778db31bb212946e74dc3aabe36a43758e0d2ac2370c25286ef1bed55862d892611bd1557e2ee8685234a182c2d7955f242a360aaafd2151b02365437784a51b1955662d885af1b8940d62f5821723ee40d429a53cb86f24f2a671c067048a025a3c9c22300c2338a165c5350f260b2aaaac26f03b1554602c8223051a338aaa7c067007a090404b4d7f88f618dc6bf553386ee06aa671c5df19c550ce1c6853d286554be33290baa9e70dbc31c8d7ea92715646bf51598aca0e5c0e041dd8b7e07727fcc2f529253f9e015823d0bba45648b94fc180ca00ec7e04fd19fce3fd47e884091ff11e16030828f22c21e141654fe7a9e63f9c1fa9002a9e70f641fe94f2aa47018c04a50fb8bd643eaa90c24f198d4dde228803126ee1f82a79cfdf07ee3fd21f1d0d307c53bfe77f8f13043638b2a75c5470959538e2ac8575216e496aa6bc3770361529e241847d18dd52962ab861283bb07741e7548589ea15da59ac39716694f2e3918712a057151c27d902aa6df0dec0ef93ca8c574dbc32a86fd0c5551d61bc87230755276618e89d8a8670d948d48de70fce1fc441287a5212a1b841cf411385a2525c08947a3873e50cc3d1546b8aee115c9e3545f87264b82a28c35f29c551162aa84e90ae550f61c88de6a677153c99d4d6b80aa35aa9c0c029270148061119200a46f047c91b41db8066076a9b5c36926d519d606c94a686ab19d4a28434386aa013c3178343050950c60148f048563177c1585277806e49da6ead4a51ba94d2e2af934aa5ab0dec96a4d7f8a7a35faa12c5930c4138a61b18e289f4f08bc10b8fa68ecb06843b250b98aae42e42b950af89a242baa0dce55081639c2a06c36f0e09228e29e853f11454fd61b681a8a39f07348e75249a5d62e82714ce290351047608e9248a7d3129417f53e181a25212832d06525f934be1688d2ea7b3)))) (q (q (q (ReplayFast.packedGroup 6 0x18440b287ed198e1b6c07a8cd48db71bec8c98c330da2363c2fa86da8fdb37f48c98f748b771bf437c85dd23b219ec34186551c16369c70387270dca45048fd8f74879318440b285210a5e1fb494084ad1a8e342c018844d16d2237c1e484fd21062dcc3fe86cf1b2a36742dd92611a35367637e86fb0df2072c2e385a90bde183432a8f749b2b18443448d951a371b547014d0b9a8e05943f692810a5e148425686110df61be46ce85bb1a1618bc2258b69078e13f4283908316e61ff436786891c0a380c39391bb0d391a262ee868922e5342e0b292811b3a16ec3088d0b008e17346fe8d1b24c1342e0b292811b5636746d68cc71a1633026d6cda70dd637f26d5c1651c12331c66945bb8b6216ec7004d9d9b2a3674308816508662d4a6cec1651a1e331c07b8caa9b2b171c30881650dfa1bec37c81cb08962da446f84fd0a0e16a45b985ef0c1a1b3c3938e149a371ff43fd908321a6365268ac0311a35344634b8df09a1f03dc6454d0b8dd633323f6cd0b1a2218440b285210a5e12d482085d11a2a372468787ed1a0534460b2844b089a34446638cb69a2b2da427e8b7323261b3c68a47ed8dfa1be42ee87ed196e476c33d86890caa34423f6c5b10c2205946638d11089647e43f64d998a4214bc256416d82da020a6cac3cd000246ba6b5c6fb0ff1356e290852f0969011e023926e9a4f1b746fc8d2582ca4a04820478384423662308c3f30f06429c3088d1d9a3a10041fd8db69a3b32941fa8c9e8c231e0c1f990a70c22328487d8db29a13439c65284071b991e0e3c180630a521844299846c99c337446df83f51bc51e0e0b283f32a1918461f98ce10c2234243dd8165007a01a404c93a91a0e062c8aa8d248c231e0c1f086108f07338420c841b0f06347437286dd1b8637246f54d1d8a520ef40e585210dfa14cc1ac85d304ba37b23c1c6fb1b7a344c3c18dc69a271b9436e8d9b1b923712686c6270cfa1912684c1cb19c2327c2e98529077a148437e853306b2097465883e11952329420a8ca7094a33e636e8cae99c31eec205841307e6338465242f9995a32641ab834d0542088c17c4ce182ca543a646c1c90d4a162c3c682028f7735441f0c1cb0b8e49e217cc28f167505960b283e1047e090c0e581710ba235446ad86eb1a6905960b28d4082e31bf437d83bd204105960b8816519c2327c3dd83e1048632a42ee823f1936085437d86f90dd632bc65a936105f207ec646867b23b133861f083d90dfa14cc37d85290776174c87c846a8f770f84121816502e232a41ec8dd68e6b129c9f4417182e20f841218d5083cb4664041417187c205c4ab885fd03ca1bac3778e0c83cb0f840b895710bfa08fc6e18dac82e30f8411f873502e236ac3dd81e503be03c40758cc1223a33820b8c73507c208fc10a81711ad633e46fc8d0902d2349c3728e1109a630ca684c40700aa3f9c33d81fb1c2533e602a83e1042a1eec17c8cf91a261d1c682d083232933e66b5816d02d2343467c90a30dca34523ddc6fb0df24d820b8c7351b8a1eec0b8816d1a3a36f23ddc7351b8a101c2ee8055042a0f7c3dd87b90e961ffc04180f10fda009c6628dc11a0a0be46c2473587c208fc39a86eb1b351cd610a83e1047e101c2ee80550e6a3422619c6fb186534262ee91730dd619ec6ce4c338bfa1b4240cc6fb0f05138e36e8d9487c334c461987fb206605941f084e3103208546e48caf0dba1ba46588ca70df633f48308ca1247e32b2619c16507c2138c40c85df042a1bf429983590a5214840e58c33193e0eec2e98d091b9232bc2d786dd0c1632c412e8dd7a1ce3292684c6fd0df219ec3458655195530ce0b284e3103230cc65786e9194e1bec36e8cb11a120fe465087838bf61e0a684c2150df646948308cac986737241f044e390323424619840700a6138a619cd0920661fec3c390831032177c1f082150df61be48bb8dd71866174c1dd86fd0a660d642948521039643a42d78dd91bf209743718e109baf3724aac8dd6a32b16c48ca51779a1240cc3fd88190bbe0f8410a81cb1b9245dc1dd85d321d216b42d78dd91c1203c421091c319a543a68748419251943a637e853306b214a42908dcd1bd609748744dd79bae10642098db69baf177c3058dd70d1e36da6ebc5df0c16014c015939d08fe37343f780eb1bae37a28bbc3e11b9234243c39083103255648bb9195882645ea8bbcdb31b8a1b7467e8dc6a2df1f6c8b0915b9bd237346ebc46719d5372637d86f91865342640c82150bbe014c1004c3385ea4d82504c5f71ba120661f0824d1aa11b6e90a8dfe8c2303dc6f143e19bae35448b78d3502ca0d14294834d0a5e072c2e3927907c2183c2f786110bda1b6c50484db03f60e9c27f8818941307ec62086cf1c29206640c8a08929f4cf461946db8396171c93c85290a5e1b6c4a78ddb1a12372426d494f880207ec6f846db83f61b6c6ee43e18396171c93c916f0dfa1becab885a907c2253a87dc40d1b99253e07b8dcc87c30f841fd93e521f608548ca915b0c32253a8adc1fb1b3143ee10a8d97129e18646c392151c1d17ae8ad90fa87c31bec1f086d31b8d0f866c185eb042a45dc3c587b900aa1b3c1f084011b6d45be6eb8165039632a42e3927919424964ab8916f193d496664c85eb00c208541ab834d0bde17b465882a1195a) (ReplayFast.packedGroup 6 0x1eee1bb92a68f630dbc31c853d0e0d1d2e1bb92668e6b1724384912c8cff113492e46118b6e34522ddc5bb1eca3d5c1ff8f4a8bfb17f477484bf1ea517f625e84bb1dd916ee2dd8f5908063d222ddc41507fa3d321f0c09d074a0de439343c9845e354217cc5b3045e498217ac62929f2195212ec54927950596137822b03b1011e12e80471bc2017cab8816524620f246d082f51bd61ba436f82f887931b9c37782f99bda17bc6f1425d84ba059402f9231068a0d4c39a425d808e017cab8816524620bd412e85fd21d6017cab8825d0be6354212ec04700be55c412e867f1bc5097612e804702ca017c6f6923105ea1b746f5425d82ca017c91882f500be55c42fa85ef0bf6011c3088dcd1bd6362c6f18de90b5e4e2a023c05f05f2011c21790a6808f017cab880470bf616ea023c25d008e559412e8cd9008f0be402f85d302ca1484297804684bb0be402f81650ba61484297825d085e0f24023c3ad008d0f2617c805f04ba10c42178df30f763744ab885d30776184437e86fb1b4a0f243f68d8e8793087c8b692151c0617d46ff42f98792017cab885d302ca072c07b8ca107c205c42fb82f919510f261ec86fd00be0eec37d85d30fda017cab8874b01ee0f22216c42d214d0f261ec83c919511d2e308874b01ee3264656822324291d2e07b805f2ae217d40b2923119621b9464d82f519f11b6e21290a68cff0f841e445bb8bea0bca023c04709610976853805f80be03dc36d405f8db6017c0e5825d0b8e0f846d985bb0cfe374c22582f30dfa1bec2f685a9134e1a546ee467f80be0f843a586971bb916ee02f825d07c21b6c33d868d0e96374a12ec05f04ba35021acc5330a52438212ec6db02ca072c33f87b104ba32ac64f8cc70b9a1d2c2dd8c8b02e219ec2ec8359193116ee1de86db02ca1bf437d81cb198e17343a581710b5219ec2eb85f719a2364c1acc22323b5097602f81cb11b620141de86fb0396349412e86e90dc63824708874b0b7617ec97c425d877a1bf429983590a5214840e58df51bf2173436e825d1bf5201636d8611085220142268c3e900b05946aa8cc719751ec633f83bd0db618440b286fd06ae1bec1a685210a5e072c6fe8dbf1952331c2e68ccd02e216a42268d8f0bee37fc150828f17ea2d04214821f1b4a3724256467f8cfe1ec46a88d3b02ca42044024b6d83160262402cd590db6112c69881cb0df61bf41de85f70b52174430881650a4214bc5b68227100a2da25b6c1cb0df61bf41de85f70b521744034803d02ca36642148099031634d23d8c67f077a1bf437d81cb195232b42fb85a90ba232bc3c1c6dd0dd232c440c8ca68cff1b6c3c18c9f089632a433f86610c5e05941ab834d16da1a745fe8b770f620a84a44806f213a372467c8cb08f071b6c33f86610c5e0ef43088165068a14840e5803d00d232d42d6869d196e112c9bb8c6f08521ec465f8783199617443748cd28f632ddc3308357069a0a941078bfd05221ec265bc5ad00d219fc33083bd06ae0d141a68521196e32fc1528ce5041e55446c14cbf8146442404980230236406265bc62f06ae0d141428cc5089e09c45e24805885212b23c1c05f03961e0c01e816503e209ac29483bd0396148437e853306b209742d680690db6112c68688050f5e453c8628cd5006a1b8c6938cb70852468265ac6db0cfe18bc6df844b0cc21844290852f0d3a31bc214956b0c2231bc3308165069a072c0b893cf1b1e41ac1478bfc96f301948634b6d85160a3c1078c9891b737042e687839a26373a36dc05f1b9a0f846f183cd00be37341f08de3077a1bf429983590a5214840e585d104ba37246d445bb8dfa1be4aa643cd9bd60b6e36e86e91bda20646f0405f9a8e017c0b286fd0df6072c36d83cd0b8e17b416d85a9001e49140f985bb21b2003c1ab83450a421a5414280ef19ee20c43c18cb5291640ec88445bb8dfa1be43488654879b1b6c02f83d902ca16ec0778cef1062363c110821f1952369403190f5079a4f722ddc6db01ea0f64299852908da017c1ec81651062236c0218b6d047608e464c85bb1b012db6111805e8b77018c2dd90f491b7088c65f47b199de088c66f474b8dfa1be498246db87b20bca318c533224916ee04b83cd831610d202fc05f1a750f2e02d91ae879317b4179416d8d2a0bca02fc3b50c22059437e86fb0df2072c1e480350b7616dc36d85c700be112c5b48b7911be236c1e585a90f52175c2f685ef0c1a2ddc33f86311c1e1b2c3f9405f8db6171c2dd85b7079200d4085861102ca2db482083cd1b921ea43d88da121a61d2c0b68ca5007a10cc8ab91f51a42017c6f6416d80aa05b25b6c10b1ab51b6e1e4810b0a4214bc9bd86da8d13431483886888db716ec2db83c9006a18440b286fd0df61b6c5b68de30896237c1e58b770f5219fc8198dff21f245d46c74b6d8bba16ec1e486110d16476236dc3c90c2219ec36d867b0b7616dc1e4803507b218440b286fb0396378c2258b6911be0f2c21c87ad007a200c0f8826b23124f246ff45bb8792184437e86f90b7637942e686550cf634446f186db8bba47622ddc3c9021641041e4810b0c22148429784b50ba237242dd81cb0a521bec29986fd02ca18441ec85d10db613f427d88d916d22db42d4847b16de19bc23546db82ca1b6c619c6cf16ad1fb687c82f28db7)) (q (ReplayFast.packedGroup 6 0x101c7954d0d87f638da685ce2d1e460fec7924cf986be4af49e34cf78e5e05ca673c6cf20ba496a672cf89044238f266fc31d0139336636384b299ab15a4a784cd387760f042a684ae999b1be40ce8551208d332e7ef84511d5d33160ef8300912341fc2bb40bd9122262c05e88f8997f358c6b09046997704f436484e08433086477f4cb788fa15d265ad0b70add32c612781f2994f003c6734b41808e35d46fe8e07099a333a561c5490a9626640028890933f267c4d3863f120d267e31b863911f9263611782171f55218e27884f710c5209e1cb9288901f0dd49574165872a43920a0c141131a0ff44078165104d26361dd880f077a3cda433c5b92aa9209e1de83bb104e3f3420a8fc8904f100c1fe8fd4828305041de83bb158608545a0899f0492209c7cf88671fa219ec4cf86950d2e26348ce8fe2904f0eec5a0899f07e6166c2c9861b16820fd44138ffd0776267c1de86971fa1209e5a0814115860eec4cf824907ea3e94030824f104e08542cd85a5193a1de481991790da6400264ec26f0a69325e137903496cb146c80c486796ca219c7b24b6596820fe41dd8f3a96830ef47a54ac3877a3d2c1f9859b0b2618845614827877a0eec4138f0495870eec4cfc99f1fa60fe47fd499f87fe0fd47f0498f8b3650924c6cfff07ea3f924b6cac3080a106c2088fcc87930fdc2018e56828305041e441dd806e077246cc3bb07822d9243bc3bd0782489a41ec877016e23f241dc40f1cc10f261de83bb0792395472f83f51cc90f261de83bb079210042068fca87930ef41dd8fd307f63faa02fc0050dfe16842c983c900be152c32a8897113a1b5e31b847f1eb5017e00281f910760f2436b805f0a0e430a02fc1f91122152c02f83bd1a8203fc861405f83f216842cd83bd077e0eec1e085630a6e017c69682f308da19e414d8d31042e361a36bc1f910760efc1e08d630b0e141c448854b10790f262a3913b079200140fc883b0e4a25b446c86d692db00140fc883b079203fc1de83bb086a1a5434446d781fe07e41de83bf078222444b6854b23a60e3429b88b90aa6158498d898d0dae20dc36787751ed253bc7a948d98cc21a262b193aa879307e41de83bf077614a402f8d3b1ac635046968d4708d600dc34a86931aa20f243448d54907b158c29b483b833a2244295865e83f30ef41dd81f9107a20ec64e8d3f07ea01ea41ec3bd1a820fe41fa81651aa120ee41d81f9077e0f04407857b0afa14da407c3bd101e05942dd483b83f20ef47aa88d907ee01ec7b541f990760ef41dd8d3b1e8e3cdc69c83fd01fe3cea002c3bb03f23ce400281f902ca20f446dc3f91eb120f60fc83bd1e9105961de8f491ec620ec1fd83f30b36164c310861b1f06085434b8f5d1c663d6c128824f049216dc7938f051e2e00dc030939102c907e600283f30b36164c49981f90c41203e20483f51e9507e6002893311b20ef41dd88db0cf61a5434b880f081a07e41fa8f4f1c623d442db8251049e3c948f7803704de20f40b2480f842a24cc1de83bb1e6e3d0479f84010bc6189c71782491e2a0184147880e92670ef41dd89331e6e0ffc79e493387ea102c7a648db90ce001246cc3bd07763d1c1fa8f5490cf0fcc1d8c59b0b26186a0a0c141077a0eec1d8483da7d64622224c41329390ec61d88e5107fa394a1d8c40907ee39720a0c41111b502ce83292ea80f735146a380ff1ec50016002807b0a0e02ca03dc961028224cc03d87e70ec620946e58451276501ee03d85451e0d05de27a8866828301ec002854511b224cc002854507761f9c3f48763104a1d749f88dcb20724ecc01a86110d6e18bc22487a909ce142c27e906d10b6267449c93f1021a372c057810b107a0ec49e880b111fa1ccc9b780f1028205dc46f493f8a2e15d2499c07b107523662ba8553077a0f042bb8575257613d42ac899d10b653c445e483b87763ce203dc07b000903fe2be857b208d01ee07f807b0a0e258203dc0ff09ce151403d86a70fce46a203dc0ff0a8a01ec3f3883a80f703fc2a283bd10761f9427e807b105e2674a6e91169077139c8d440ff816603fa3e4c38d073d03fe1dd80ff034a1bfc2c98021002e003c2d2801d133e07e43e480c5016e048435c86c71d3d1f26090893e8c67113c79f40ff8776155c31980ff0a8a15cc39dc4e908fa2672353c3710ec620941068dca81ff0eec224883301fd18f623e88bc81ff0efc1e0914329c251ea002c0ff131e001423e898a800b03fc4c780050a8a0ef431e85770aea154c2ac855511722634968814d09ea215a31ec005077618ce3f384498ec620945a041f9889a112c64540ff800a02ce1dd83c10a8e02cc25786b70216036a059c3bb078253aa002c371034a003c1dd801d09ce262c00280c5016e367c3b1876b0fce20b485693b3131e02cc2be857b192e32ec82340b387763a842258eae80f70eec1e08763104a4fc481c810b0d6e12d2002c4e71316329c41d854503320ec40108017001e0eec00e898d09f6263c2b987e70ec620949f88dcb25d640e49d9810b005a02bc22480b311f21adc31784510c7a18cc3cc86a701fe1cec3e4800509fe215c95a893326de494446c91cf013201ec0fc8e40994f156c4c684fb0aae263a645d43f27652d0681c93d527e1236e1de83bb082e10147e4480580ce45323f6c5b30c15) (ReplayFast.packedGroup 6 0x23e44c5863b132505de2d08593077a003c1dd801d07e618f4388865902ee10e42668f0503e20904063870b0e3219f47ea89151d4d1c6602f8eab04e220f233ec5ad001e007406383bd0cfa269c48380b91d464e2c74c470b80be0ef41dd8fef20163f5c802953f1f5113362d085930e22196431e871911a20eec0bb863d001e0074266870b1faa09bc47e8451018e3a9a385c4cd0e221c2a41ec05f07763f64007801d11fa11440638eaa8e1709bc3458906899b0eec2d085930e22196431e8fd70b7e05dc802805f20160ef47f7843907e620f480687190e1605dc2d085930e22196431e900500be402c1bc83bb077a10d41f9800f003a12a480c80cb099a3aa241ec6eb0dba3ef47ba91bd27163ea20bbc7110c7a0e9c4b088e707760ef421b92971e0a16842c9865907e6017c007801d1266031c4248177107a4072468c00f0776007497f900f0196332c4688eae91cf10cc47349198aae4d5a473c00f003a031ca8147198e221c641d387268e3316842c987110cb218f438c85a10b261964a73484980be0eec7e98ffd1ffe2454752483d84da13d442447118e761c4439088e7001e18f42c9861903e23c14007801d01963abc136883c8e23003c00e88e7019618f41f989190e76186421992971e0a25cc2d085930cba1c4449c4973802e003c04985930b4a0eec18e818519b124e602f83bb1f7a3a6c7df8fad0b724dda388c5a10b2619741dd893904561c4249ccfd71d5208ac920491991ce003c00e80cb2a0524562db937691cf00741bb805f077a445c9fc473b80be16842c986a10d3a1c8432e463d8c7a0ef41d3896100be16842cd8593077e1694235846f0ad637cca5b90de8c7b0ef41d3896100be0efc6d4846b28f611bc2b580cf0c7a1ceca9a48df80be0ef417948d184e623f244bc04704de3c12344c3571c190e9e02f868883f3417c97e4187830e406203dc7251035017e1d3896100be01ec0fc8ac3227501ee1d3920312c1017e1d389610b1201ec38f81f900be141c4cc471191be239c31f88d0874f19841d387111b4e08d433083a7122a1c446d38973111a155c85d8575065e380a388c9151232225c29d871112e5225e48a88969233329c0958d26922b01ec33983a70cc224646d389152175246699183a70aae19842cd8021002e169449c8397123215ac6eb81c10da6056c43b84e70ade1f94417871d122b0e4448a4939874e01ec3308df51b4a36a485d891d872622ca48cc67300f5225e1d38557123215d2388c3a70cc2155c1c6871d106e1e6ca42899e874f01ec23e8673123a0e9c15b8972874f11f403d8673123a19842ab83910e3a20dc3ba87710c7a15ac41988251a9e0ef400783bb074e36941bb8da9135a0e5c0e08de107561a5421c922b20da0c6c49c43a78cc2155c23e807b0ce624741c8871d106e1dd441987631a9e0ef400783bb003a369c0628897000a4d6468d90b90ee223f41bc872109ce18f432882830e2210dc1cb83ad074d353e23e84831315346e23e89ac923301ec33087e5105e2462653c3bb078204ac68d49c189ce37c24cfc85b0a7608d2448c89126d501e6137807892331c741c683910ce62462486c44d08963a3a38cd00f0a2b267c4e0890d0c7626b2286d34109524cca224c04f0d16353a13bcf3904ee3d6a07fc0cf276901ee2cd85a10cf21c6428a83bd077e37e4705856308da0a6c707807b0a1a140402f88cd13663224436407b994e005c007807b1c22269c23c84491c0a025407f818b03f538466538017001e11242428c0f008e03fc702407b9326262c23f807a8893112423c8485134d383e2c9859b0a0e186a706c0470501382e6fc872712c237cc7b14e05877a0eec7ef8ff507f240226fdc165238241626fcc59b0b4219e46fd851b0ac6258429586f90042169400e8df31bf20e1499993f904be3d8c397839520b20d6c17882d49bf71be46668ca7208e15246fd4d13877e0eec1e088090936344a6ebcdd70df236a2701d3d30fcd38060238357068a0a026eec3bd0776377238cc3bd077e15ac070846c8a2b19842d0859b0cf2380470190890b1225842ab8515106e1dd43cd87190a7637cc2ba47198b1225842ab83bd07760f0445e8393037204f486a899d0aba4cec42d45158b1225841e085570e324c6c36491430a2a2302701d0890b1225840a089931172155c98d88370f364dc44c54e018b1237ee4b08df99be616842cd8679211219846facda70aae42ec2ba832f07261f9c43893d3117937ce243847d134d37c62a794b89bc30ddc1d24ddd886e24ce2cd8593077a0eec21a80910c39236e49983bd07763ce446d8f489bb321b4002883e9baf14e46d3819d208d249e43e8005124d373e24394a688930ef41dd844926860fe42038e5288930ef41dd8fc908923fb26e4c7c30fd5370e2548f6a9b7f04dc25a4dbd88ae0e7a6d9d5170fcd36b629d89729b574acc3f34da98a7a14ec4d64da78a7e14ec44b485f89ea13a442f4da58e424bfc3288551070a007493a4d9d8b26169494386c69b331be42a690469b2715441c28d9325fd1c461c186510e2136560988d149b27194493a4d878e42356e32893269a7f19449dd4d39a07a330a693c5930b4a4a1c6934cf9871a33e2693d3330d8d34961dd83c124c934861c281b29a37153c25a4d1587760f043618d138a9a12d2688cf251c5a))) (q (q (ReplayFast.packedGroup 6 0x1a1c07b8c99192a32ac147826f0b372e3c47485a48b170d5c1a688190b360a8433e8d310cc6162c6af46639042345a2c5c1c71ab217a402e821504021e341478913122249e436585ab0c2a162c3318be68cfb011c6bc8f051ace0a3c343891117ce169630a92788b3720641a688210be2011c1ab834523024e9c8a88621280a0a042d5859b1af2359c6ba8d7d1a3235b46bd828f0bca189c02e83b31919166e2cd8d8b1b22360c137844b1749166e10b8b3b16560a3c2a945939ac615740b68251042a350437e85330a5211ac7c185ed0b8a19e468e828b084e34c22aec16d0c45154e0238d7904de381a28ac5c10d2e19521f1c3e30ef10f061478b8e877f46048a884ac877b00ec032817b01290eee1c583630a7e377c0d443a7891a13ec25641fd808a4ba20bbc005050a0a04051909082831be4394405f80be278c18589de80bf0c4418b8b4c8043317c6108cf918ed005e00b8e3704423c6a00bc23b044638aa002c5150009003e1af946a800b005c1d389610e22003c0028021117223042788cf9286622b46ca88cc804307f441e92b8802f017c1de846f019e0084a1b802100be0efca3d800f071a0e9c4b08017028203fe2748de68043017c01083bf28f600140bb800f058a2382010c0ff004105061d389610a7e1c4400283bb07824cec43840ff874e258400283bb07824cec6d340178e22005a010c00f071a0e9c4b08711000a377427385051bce20f49a780178d9e2302007c017129900162cd8005001e008427a883e8043003c2738df1001e139c01081371a490086007856d0b26169442f86c701fe33342a985690282008400784e7077a2134422835f19861c2c3ce40219166003e00b8021000a22340078d9d002e0084002888d001e261429e88570fce2094836892f07760f042a78dbe801f005c0108557001e36b42b9400f800a005c010888d001e3332010c005110e50cc010886d00be0ef41df846b0e22159c4668c8913650086666873b0ad6005c07f8ccd0ace008423ac3271e4d008623e8474801f1f9481385670ad61572002c53f002e069400788a30fce1d8c9a380050042214c42d90170cfa03fa010c56d002e4dac43188f5125e0334aad872e800b069400b800f000a37644318984801f139c00784f51bb1003e010800f19a62364361813a9167005c27a8852914714fc42bc05f077a0efc42b489d89ea218e18b885b8a7e46a422b81f090af15cc2a9846a8e7704dc68a469986be1a62385d027105e405465d92f48abb005c42988b50aba25e234cc309073d16869a782912171166e1d389608a2b017c1de83bf28f107c61b187c881ff03fc00b8317062224ba07fc01710a60c2c426401d8fca15da00bc01726460e9c4b0801d0a7603fc0f8856708eb22f442d8c89133907c61d38dd712c103fe1d389610ad6375a00ec017003a1a641d3856b199a1c9c2a78cbe803b0e9c4b081f10aae03fc3f29027003a22ca07fc3a70e76258200ec05f003a03fc84641f180be16842cd8593077a169486f846e802f145423a83a712c207c400b886310be13d442b93491089005e1d3896108ea005c48e8de688eb0e9c4b0801703e2017c1de83bf033e15ac23a80e11b323764451892709ea50f200bc59b0b42005c2d285930e16437c02f83bd077e11d42b381fc8e171b240cf83bd078207f4385856909b61be4689487d8aae4bba43bc4f5112121262ab92cc802f007402f859b002e22a4424819f2306007412f805f211a0e541ba870b11aa1be41ad484980be007484680cf11520e541d3869906ea166c00b83ab0e4e21dc37c9183072a00741ba83a500be22a412f80210b4a4d44123844906b507c600e805f03e221244544877874e258434c86c9113a232429f83930d9e35944d784e710ed07c60f8869910fa1a6446841f183e200741ba805f0b42166c2c983bd077e169482b90df11b61b3c9ec891e91c7121c46fc3912a5d236e34c82bb12c907c642481f091ab008400785a505aa44248244849803a0dd402f859b1092166c00b909a83e307c446a859b0b4a4e5c36848d580be007445481f10b3616842d2859321be017c1de83bf27b21b42454c39520d507c634c83a712c2017c2d0859b0b26169446a8395072e437c0f88f1f1ef23aec14980ef29c622a246ac699003a0dd402f83a520d60c8443e88d192460b1c46a487d85760ad44714849872a097c9949404907b033c02f83bd08dd1cee02f83bf0ae615d442f947b1a9d1c662ab8cb68e23017c1de83bf0ad611aa34cc6990e161c446ce89c08e230e9c4b086990e1636a44b489550aae11f42b787e7104a41b4943892a8e17221c00289688d33302400e467d821634522aec3930ab918f636794e28a2b0e9c6d38960899b3db4115822f042e3e6a1d8c0b51d2907c629f887d113a50a44384177877a0eec30c80910871050627a8960817b13d42b9401d874e25840bb8d4f03e23d6c2d085930cba196498083a70b42164c32c865d07621a5c05e81771b4a00740a081f1009e237c190850f0ace344a05ec177131e0ec200ec00f003a032c05e8eae876316842c983b10e7619621d8c1f102ee017c1de83bb1fde402c7eb900507f21cec9d741f1876205dc02f862f099a145446d81f08a2b1c8434c44cd87621cec28a43b191de25541d8862f00be1a7c31f872112d10ec60bb83b083e3) (ReplayFast.packedGroup 6 0xb6c129862285b7183c2ae416d8b3a4e1a0a0cd511ac6071c1a68345074a050437c872b02da45048f4429b808e0a6c6b48d7b05be33fa14dd0e305ba0b8468141db87c6076a12bcd0119c1071e14d8257007e43cc14d8257007e0d6416d81c7048a201404c818b077d0b6e01f8529069a482404a41c785e6071c14d85d505b60d5c1a682f505160a8414f8661019e119c1e0858b04de37f46e98d910b661a3c3c942f5838e0a6c12b85d506b20bcc01f82db0dfa113c17a91b7079a19842fb85b30cf219ec235826f19e255446c8446b8b662b4c98d88370eea4ed4aa88d3085eb1be423382f50d3a14545a08bbd177618dc5df444f85e60d6414d8257007e0b6c299852908d611b433080cf05ea14541e0d2b715a50d661ac825685e7095c2998529219a071c14d8257007e011c17983c1048a303c17985ba878300fc04c818b0b750efe290852f23d50bce01f82db0df614a429783bf248e02640c58d510782113c17991b722ce418426f444f9b1610546c643c18a5214bc8de84df10210efe2ea82db06ae0d3412283bf1bc637f46c7826f0d1a0f34233869d1bfe0a841e043cd9bc603bc67743bf848a0efc6c584151b1a206425284e31b2d0efe2ea8245007e0b6c1ab834d05e60a7c8db85f7077e0f341468ceb082a33b440c84a519ea1b7467943cd800a1bf437d88e90b52173c1e68ceb19e6105467688190dba33d21e6c0ef07990efe1378d5485e70d5c1a684670d3a0a8417a82f30d1e1a2c6f242f58a520d342c942f38a2a2f145c7828f1c0e37a42278cd084af0a6c16d81c71ac6011c17a83bf05e6095c78280f71929095e02385531a1208bc59782570b361ff43fd90a521a61f640008029235e32822cdc22f0b3637946e6868b0bba1fb22cdc22f0d1e0be43f686cd1ad6376a179c2db0dfa1be42e586570d260bca1dfc047077e470c2cd8f05192a03cc65e459b84da343c66443bf8b1603dc2d242f58536071c02382f5077e16942cd8d7304de37f22d2c047192a09bc655459b838e0a6c17a83bf1aaa162c20c823b0d1e011c2d6826f0b36095c6b38b6f2aa21a742338cda8b37011c0e681710b9e35ec36e8d6b1af9162e44b8de4877f0f6402385530b163c14652822f00520efc3ec458b81ee32422a9cde301ee32a228ac0470a2a154c6ba451584de09b466743bf8ef240cc1df8d8b039a05c42e7859a877f014c8b742f585b61bf437c85cb0cb90b6e0238357068a09fc8e186888537071c6a885151ac6011c14d8f051b6e16fc11782f51bd20efc0238f05045e0bd46f4858b1a021bf437c82db1bd6172432e458b808e3c141178db7006e0d5c1a2826b04fe1f6485287fd234a34046838413194a00e4034818b01290bd66db86f90d26162c65282f504d6196a17ac693008e3c1401b86fd0df21f643bc82f50caa40cc14585c91a96166e6f586dd0cf9162e2c586fd0df2166c2ca86548b17011c1ab83450df24e6a14dc5151ac6011c1ab83450df21a3c69d840b0536162c34989912736166e1ac8357069a166c2d28631053e17fc12291828b4b001401c83530a5e028c8c2809486b301a41ac458b9ab217542ec840b0d1e08bc2c5429b800a358c0e385151a76102c37e85330df614a42d280f70bb632b43498d6f292232bc14d878308d9176e0238c95045e16c41df45d5808e34b21dfc3bf2349169602382571a62102c3478357069a088c5b7869305422cfc14780f71959166e37c82f48b27025490491208a2b34ec0e380470a2a166c2ea85a50bb6198c7828deb0b260b6c6804663800a176c34580470dfa1bec225840b18de164c4c3869d1af616a42fa86dd1af9176e002804706ae0d1414086fd0df635cc6f1826f08961a345dd8bc511f60fd434e8a090b511696002804706ae0d1414086fd0df6175c2d485a51ae6378c137844b11f516960e685db0bbe198c6c5844b130d166e0e38515008e0d5c1a282810b4a166c2ed85df0cc619f42258bbb04de35f46b58d668cfb37b46b58d8a8cc7102c6808d07103237b22d2c6b7008e0d5c1a28281038e0c1c294834d1ae6378c137844b0d1a2eec5e283f508121a7437b8dd10cc2119c40a902d105e4c6c56a459b8b6e011c1ab834505021a2c2cd83f90816340468384131e0a225c6528037045e1f64034818b0ef21df481988030b4a11446649153007233ac04c91f7048a362a2d2c89716624624122915b23ee362a2cdc68b0b6e011c2c98f0508962eec15e91f90c15164e34585b7006e09bc9b94515808e37946ba8dfd0d1e16fc117840b0a2a176c2ef8f751ad636422c5c5bf0a2b45cc1dfcce90ff9071e0028d63008e1bf41ab86fb068a0efc0e685f3048e16a431193a722a2171434a82810a2a071c69d8d55008e34b41378b2f177608b42258451194a454c66441c780da071c2c58db701ee327a0e3c0050df61bf40e685a90b5635ac2c98de51bd637b43528de9008e3c140e383b30c4e17843f988010ef21f8464e8cc9045a454c6524593881a01b4648858b8a4214bc8a684b48aa709c465e45159ac60efc12386230d2a46da1dfcd630dfa0d5c1a68593077e17c4233869519450efe2f885210a5e162c1df858b008e1bf41ab8345069a1be4128851505420a042cd8cad1bee37a47038553082e1a3447b85a51779166e33180471e0a362c6f2826f051e1a042cd4663808e)) (q (ReplayFast.packedGroup 6 0x3400d80c30d72214a443c1cb039a133410a859d0b2a1872440c1cb1286233c44f4873909a16542d381cb06ba0dcc1bb8887110221cc46b85450d8e218c82688d910a5220631c85a728325304440800d0396006c46688da9103169ca0c94c1001a072c00d86191f2a225c44088d511b7030c42948978a8a225c49e893109e2155c138857320fe372a44bc00d0396006c0618853016a225a443c89f11ca506444386191f2a26544db84f11231221e4de863b1351214e138826f1d2d211e42688db11ba02741bb8373108e214c44348cf821e2382443c595039a169c0e586c71182233c1378f9890a707340e5888710c609bc71f82211f15211e2ca800d003e169c0e5885322061b1c423888704de3c42423c1cb1f32211c77248e184de3b4246ec8db0755211e137884691b721340e781d111b60d6c46d83a503960734649819d0b2a003400f85a71a5609bc467902310a6440c44386c7108e3b6a46dc3a311b6072c0e6821891b70e8ca8c88e5119e18fc46e48d9815e20ac3a081a891832304672486d9f0a088c7cb484d809e21348294853839a072c66e484d91b20ddc1b98853001a006c061884d10d923661bb800d0036030c1b9952711b250642d381cb1d1e3cb47858857298223ac16e8f7291b30ddc1b9800d003e072c19091031d1e3b6442b884691ab1ae444f48d1839e07441ba8a1b2a960d6a466c9410d7226f2464c39706f2414a460c22d042e391a45ec375001a073c0e5801b291922e616082c9120922d644f863910e922ce2ad92f5185a20ca449c8750172224a456c36929ed228e0ce86f9070a414a44bce8105ba3a12446c9430c722502443c8eb0d722422438c84b0d7221a2423c8eb108e043c43a486d91ae23942ca85a70d8e1ae4748486391ae1ae447240e581ca38ea42fc8650c7221a242bc27104da3c2a429c2bd039a073c16282b5058e23c44748905072a4b92426c8cf016a21ca422c08b03c2094a41fc6c3249520f61e48e509033004400380c48fe70e5ca3a47eda05206e23f0c13120551eae2a180b71c511e5e7998f290dc63caa3c9c363106620dc3b187750352039c9da473b86424812336c661217519763368b010cba1cec15b8c3a8cdb1cec61d82b70cda1cec61d82c1175519b63c68c55189614ec23e85590e7630ec1c58575295e1f94067882f0e3a19843364005873200123c6d30d0e7630ec27d8c51250e33e4609473ba646153c39d478387261db239dc78d18aa1e0c508878d18aa0ddc80c810b290a4a1c60987e90eba1f94813873b160213d4188817901d64ed23c6ca110e762c04644914118a11e0e23e8c4a8e971f9405e46cd86ee152c71286cd20311cee1cb837712c61ce62b58711a05a51f41df470b8a7e46a237bd1df0016497a366d1590bb64eda365c55927311a361f290d48d13097c05f80d9263119f6151807508dd19b65f3908d187603bc7b1839b242d198e1c6835f0f2d00162b28f91000a070232ed08917cd195e1c68de68c6300a410d8053277a0802043c08d010e008a2fbc22122c1176e051804100091756816833d221d16ee361945d21e116a612f90a920d516962f691e080b301648b0459b8ac24732002c005205d044e00281128b27001459a4263800a098a166c005059904b6002812c8b1700149f3455d800a508a0a5c0050295154e00290da8a530014a394521800a525a271c005134511ae00293c8889f00148d543e3800a44a206ac00501a90f36002920c87830014a0b43bf800a499a1acc0051ba90d16002938885eb001487f42f3800a4be216fc0050cd90b6e0029366825f0014097429b800a4d7a12bc005211d08ce00291048457001439c4227800a16a2011c0050045087601f842507ad071e01e8cb082e31eac94241419ac6071c0a0822b02e2087440c8227094a08cc6f6840b1b8d08ce119840b1b4508ce2528d22844f087440c9148843b0d143018257094a0d341d286d92292450436a417182e2050430181c7008e09540e3814102e208745a941fb800a1d2a0b8cd63038e0504115817103f634240fd81410c06071c023825b2912358c1158345069a0e9436c8b5f0a12279418b8d3483f7358c0e3822b0282011c1a2834d06a6019c0fd83a50db2465c17d850900ce011c1ab8345012a00e44a7827f1ad233041368ba283f705c46a083ff1a8d05c611380752102180c11981cd02e207ec2e580470a4214bc12d9197096908ce0e681710b92089c0fdc69d03f5089e843867303f508760238227043a35a2113c0470466089c6b3422b8282071c11542378df6148437c852f0d8e173c257422b9a9a1bbc69a421d846608746c0416d82da08ac5cb8637173908ae31f8639184505b66128b9f0c7630c20a0cd51038e358c02386fd06ae1bec1a286f902820b6ca60816d03f61a5c14082df045608dc179829b094e0bd47828da105ba37aa17ac2f506b210346cd82dd1b890d6637c8b71165e1ae41378e0885eb011c6b68d75081a112c5b442f3808e0d5c1a28281169e2ca42c5840d08020bcc1378d6d230235c2179cdc12302374a16fc0052a324c3a11bc22b008e326c64a85a5274232ba115c047046e326c1158c94846f011c11682371ad105b66b181c70a5e1be437d82db298214849418005008e1bf437d816c85b7001402386fd0df60d141a994a302db05b493c85a90be6) (ReplayFast.packedGroup 6 0x479c2dc402f8e0600bc71c45b98b721cf671c870381ee3d822dcc5b9005f00bc7b045b99ede0ffc7b0402f842e00bc9478f6e83af47fc930402f842e42cc75d8063005e3a4c01c91fd0ef249dc7a28431238648847ba82510b72219c1378f330066075c76e82dd0d2312ac7be402f842e48547bc867f1e8a10c491e802f0bda219c9398f751efa1a4493646c78f021ebc90d468789c217f45b545e581de3aea215c217242a3d4c07b8e3900d21a1c2f280ef01ea3aec74980390d063d1490f8f6f0856489404a82511e661b1c77692570f0e429493b46c782f61cf476e468380d2074c0fb8d1f084a3dbc04b80950b661fbc12a817f00ba3bb2334c7450799016610a824104fa3c7c8a980591d7519063758f328913112c34185d9081616c41e386270f521eb4869880710061f141ed86690c8212241c8853d01fd18063778f328bef10cc2ddc0f71c71169e1c286008b47002c003815a8b3b0e342ab89fc8b3713fc41f45958a9a16ea271c55725ed0f2620283c8879b014c2fb43cb80762de21e0c4fb0b350e9e2a383a687470914402439d87fe0f2a1abc5c3225907461a481d085df197454941c78b8e071a083d47d020d0ae60cf92ce8563088c158428f8ace53f2143c56709c5098e235826284f3011c13c426d808e0bba0e8c3570781073e24684fd0d19073629d8b54803f4aec00dc7e5105e517a00acdbd0ae50036476801b001a0a1c1ba8a1b0b46165432a8911039a007c1cb8c2f002a1a4c3c640159e420a3475e400d803623b40e781cb001a286c141901f07060e04057892903a2260400a888883a324a405782b71106249400ac54529a2372a006c01b11da25240e8833d070e0ae40e5862f039a003400a8651056e249448d83650a821c1c162882d11a61e941cf830704a6506430c830b012a223448741d18c5e0ae415b81d1039e013c17e891b04da0a3c1ad838110f10bf637c94268573244415c8962851f249405b8c8a84db05041c682b7124a0d942a082c50e0e234c41686190f4a544ca0c401f8c5e013c82981cd1a62358c14786931135006e14388ed039a006c45488b51c02168c2ca86730ca9006e4a488ed0b4616540e6884d003e0c1c1ce801b050e220c1c08a1b0c5e195413682fd1046409c417831710c60e8c420426d862e21a200dc01f001a073c0e5801b034a212c1bd948c803f072c1e681a5003e0e0c69f86c6803f0f340d2800d039e072c00d801f067a523200fc3cd039a073c0e582a10ce621d42a2801f0c5e4ecc41587411b9602bc13f837b12524ad41648864803f073c0d2839b04da003400f81cb0506407c057813b1252372c3b5882d20721adc3969136879b168c2ce8595039a073c2d381d1050e220c0ce83811436195438182a1079a1a4c6b14703850e0e64457870306ca259a426c8ed21262134164896290eb0b244de484d8396073ca5d827f067a2132381c1cd10e50e8e0e78a5285fb07440e5870306761adc2a082fd074521ce4398cc28f1b3c7446442938e5e4bfa143c29312920a1c3c682c910ea26d2143c28711460e1c0e682b7059221d44908399114e2694463853b295e52ac85d487585820a1c1c288ed0ca2286a143c6c705261e340e58287117a2334006801b0186224c43a82c112de11f4744487590ea23ec47888cf8a8611f4a25855726a523364bd82c1120122f61c18d3e850f52ec1438293117a0abca968916917b23a415b88f0850f073c0e583830ca20a1a149c01b0526233445e80ca919b1c841bc85511ab64fe2149c2930df2032c45ac39511a10a4e45a878d0b46167433c8293116a24442d1859d0cf230bc0e680d111933ac41478eb6917302a4090489f86d2367a3c6c01b0a9222e41c2878d258a49d23c6c89f11720b243c648c38a02430a44fc89f0e46252244fc8b9268215244a4919b2549224e44f889290970c5c185884a8d8f003400d80c50d8d22e6a5d92fb0d8f073c0e588b90d8e0e0c13f48b9839e072c1bc827f019522d60cf86f91191229e23e848713490a4e00a801b01c6073445388c71186121c75a8f1705263d72459c183065515fe992857e84db4504136489f816a4dd244dc1cf03a2355c6ac835a912f1424893488d83a2072ca15426d8b4e16743688883071a072c4b389570d9e4b84459883311da1d8c787826d1b95221e284910a91031b248a148738f3a409c417886290af14f41b2830b1a7241b2138c8571d1e09c41378e8090e309b491c4863a76a52ac98d485f8ab213d4429c53d0ae521360e681cf25c9211e2a88d208d8f22e44bf82c311e1032e06582af11d9032e065839512211456148828f1d7d0e8e35c89348197003400d80cb11da0e8c06385148747032c37c952681970e8c451800d0036073c0e8837906b6032c65c43a38b2a169c426884710a623b4443837306ee0e8c43186c710e621c444b862f0d46217c772888d021e22d444d487190e618bc43888810c72233435188978b3a1654128862122fe10cc2594863908e214c443837706e621cc476884d0b3a16540e685a70396062c19086c7112e218c259917f21a1225e2ca85a70d8e00340e5801b11b5221e476884d039e07441ad81cb04de34aa439c00d003e061409d485391da0e941bb8373109a07340e785a7039621cc266809d2982221c34a82a110a60aac492485390a60aac48748538396))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3d840158f6f005212247a2405580aa38e40148f4500563dbc68287fd00523d1402a8e3900563dbc2d8823b234a03ac7bc8ebb08ce3d4c9308f6080ab00a47a2802b1ede016478f806701da015404187fd234a08447bc408380523d1404180591e3e019c02a91a11dba00d40158d771edd015604180591e3e00ac7b782411e1e091479986eb1efa01542548edc810700ac7b780591e3e3da404182450c01020e7b4808301da00ac7b780990d0e491c30040ed80563dbc0768169845e3c3a076c0591e3e019c0158f6f005200f411c84b71e660eb41d184b28133016478f806700563dbc04c80ed045e12dc01e8f0e81db016478f908100b23c7c1208f0f01da3a4c7b081691ef2119c2f2416980563dbc34780291e8a176490f85e481db00a47a2867f1ec102667b4809900b23c7c1228f3300561bbc7b7409980b2420478f408380563dbc0148f45007200f474988711e1d01660158f6f044601647a98f6100563dbc0148f450b62075a02cc02f1e1e020c75d80592a1d020e0148f4500563dbc9008f6080b300bc78780831eea00ac7b785df00523d142338f790d0a46943fd903300b23a4c8ed8f60810700bc787803d039600ac7b785df00523d142d880830c161ff43fd90832066184474980991ea6543c1258f330fb646cc75d8eed0bb6497c76e87a71ed102660148f4500563dbc2ef85b12476020e015868b1edd01560158f6f00523d1436390c080a7060437b402b81da3c7c1168053010600ac71c80291e8a171c01e924f1ea601547b4843302de3b740b4818b075a02643108f7d00c617b48af8ebb22d23de20b4c02b1c7201547b4843300a6020c07681691e3d05be0158e3900aa3da42198053010603b478f927102d33ccc10f8b5280ab05a476e927100a905a67b0802b1c72020c9278f5300a603b478f80291e8a43f43da90832426112c2268f752a423a4a02acf3301064a0402a405380a6020e0158e3901da08c478f405387e605bc78785c700a649347a9405380521d12015c0ed1e3e00a47a281691e6600ac1fd84111ea63da40178f0f0b8e4efa015c0ed1e3e08840b48f3300523d140768f1f0056079476e821b1e1e0934041805302e216dc0e9421b80a616fc10d817083cb05a479980ed1e3e49c411641d3a40e3dd2041c0ed1e3e08847bc802b02d23ccc0768f1f00a605bc78792711dba19a48d6402b81da3c7c11681d31dda05a479980ed1e3e014c0148f45005649c41268edd02c6088404187472106457c7be8ff901e23a4a0e9c1691e663da40768f1f03a605bc78785c7049a0f347bc85ed0c4217dc7b041d39ed220847a980ed231e3c7a0b4c0ed1e3e014c0148f450056089412481e50f161d243dc938301063da40b48eed1042074a124c0290b723d120f2c7a903ca3d4c0768f1f08ce0f347bc41e581da3c7c112917483a743f47a9416f884a03b607682490e7903b62f980ed289238e2076cf610be603b49fd8eba805300a471c81d31ede05bc8c68f1e82df07940b781d31ede129c7b480291c7210c42118fc10bfa13840178f0f24e23ccc10f8b568847074c7b780291c7208c6127822d805e3c3a0f2c0291c72347c0e98f6e805305bc0e98f6f094e00a478792711ed23ccc25580558dda3df2014c16f0092074c7b7802908463d4a014c22d02de129c7b4840500aa0f6401482311dda17f40b581e4846300bc78f816f03a63dbc2538f69216a3ccc1188690884b00bc78f42318b7a00a49c082dd04621dea0e9c16f09563df40e982f98dd23da20e9c4a702df10ac7a9816f1ede3d8434783ff02de3dbc17c8f0f00961cf40e98ebb00c6109421784b7094a3df42d7842b1ea61774216860a896f085411c84b6885b0be4787873d084a10bc0e98ebb00c6012c3fd80970e7a0be4787842b0b763d4a212c16f1ede1cf47b482f91e1e10b41d68424885b10b47b745bb848247f478f442b8e7a0be436d8f0e884b1ba47be439d9f021f8c7be42f983a63aec0b78edd00661cf40178f1f1ede16cc1ce877d214a200c3fe842b1eea1a2c13784251ea60be47b044259eea01b42ff8467084a0fc47bc86270d3a190c37f8f8122821c9a215c22f0b66172c7b09261043a3d4a1cec22f24fe1f6490e8e9283a705bc7b785bb1e1e16cc11781d301d638e42128f531ec20e748b1926083a716ec787816f1ede074c21546838d1e3d820e9c0e71d2600fc0178f1f2316338c2e781d28b7705bc7b780eb1c7216ec12080672102460c7a985f900b63de485383f3235e039c3db8e931016331c9d18f748b7703ac71c816f1ede3c7c3ed878b0f721b6c7a9839d1ec110b63008f68885703ac71c416f9ec217940b780630e7905be2158f0f02de10b47b444b796da3cca0b7c42b1e1e12dc0b78f52896f012c211416f88563c3c8f38e39096e3c7c1108edd02de009c029840522e110ae7b0802f1e3e46342dd41f781fa48d20e9cf330dd63df2017c42b1e8a1c0c71c802f1ea61eb475d84671ef23d8468f8f6f007e109403481d303ee303c34184151ed110ae3d68ebb0e0638e410b8f6101ea3a4c01c92770f5a3aec0178f530ef240cc21587c588ce3de2215cf610f5a3aec3818e39005e3d4c10b842b22c2102402e8f690fee3bb23d6c0ef1ec11ea60758eba8b7310347b0402f805e16e471c84011ec116e601785b90e8b3d141fa8f608b73) (ReplayFast.packedGroup 6 0xee41da8853098a1f943f387cb104a4fb437094de83674c8c09584c70b6e10744d0841d12fa153c0d9845b0c7e424c481445b87660edc22d833a8367107405780b903660e0448144c7935604ac20e89b90a76155423e83b3076e131c2b887e70f82115405c890b070206aa263c41d137214ec2aa847d07660edc05784c68b6f107429e85411341150e1d983b70b6d130e1d983b7114a16dc45d41bd873203540de400d801a107443084c30a762162006c00d110913161dc83b70ae6150c3f283310f8d003600684eb098a16ec4a5454387720edc00a8335241d13161bb9113027e131445d853b0985131609e84c523e1131e2b98dc908a913160fd806f07660ed479b84a71e95003627585b90a860ed41dc8555098a41ec3f485730a7a131c00688cb0992260a006c3b507721554262907b0fd215cc29d88bb0aaa0ed41dc84c520f61fa42b9853b001a25c228dc6cf0a3500361c2800c898f13ac2aa83b50772131483d87e9098e15ca2dcc3b507721554262907b0fd215cc29d88948a870ed41dc8555098a1f4c3bb94a88a331cb40b944eb883a257a264c377001b0e5c00642f586ee0e5c17a44c38c220cd42dc441da28225642a186270992107428c920326464a1c2f2863109d60ee41da86cf0bee130c1c987cb108622ac40a8311263d18c645b8c8910a91796721920307661794391931123863d1a2f2c9970bca232a218c50d0861189e264841d2282480c447889910de17961c985f6899310742a1851922824564179813d1132132483d8835211251a443d45438bca252a28dc3110de514668a0855b0abe226417988be8863158c2c1441d8bca150c4b8841d0a32150c0cc83b50a3613ac30884311175146e90185431311107628c855b034a06649019159027a189c26485390a8a1f3c3de851b09ce14243f9899710d610742428f8f137d146e2b2851a8a3314642a1c1992282150c4ac863124060ee41db855b0c22189c3cc84eb027a20cc8ac945f116d18c68a085e5240625ac4bb84eb0c21189e1dc83b70ab61f34264461187720ed41db855b0d9e1f72300c6c90131160e2a487230b05146e29c85830bca146c391888b0a8625c228dc51b1142150c4d54519a282266a0fed13d269a07f498b40998ac2026225fc519097e496a2fec3d7074d17962f285888bef13ac2dc400587021da405f90190182001220ec3b3076a01fc20e45e589ce13ec2f245ed8daa00a22f2c5bb12b1176e03480948bb318bc35b85a68b97053414745bf8a921ca22dec3d326c516ee1c685b987720ed436792e10ab61f421eac3e521aa501c19f8493092a1a547bb824907aa08c22dbd2fd0c7e116e41487c308b5164e39294f489930ee41da86cf0991162e18b81f08a33066c1dc83b70a321ddc0dc455d87ca1e44a3d455386ca330a294d0270eea1e7441b8cc30dce4bd2290c4470045146e2a285411129144e1b290950dc2330a218c43120f620d4a2f45118ad24b4225dc98d10d912de0218022894b153c10f84b48913534c63f446b87c6113e83f889e889b077ca21444b8a821c62219c3b707721e62218c5130a221b3c2614337870a154419b442d8d76087c12b805488573c8c79583f91e491096037880c83c7152438b41d783ae078a211c38d06ca50cc29e839f0dce1bb495584a087c714ec38c43bf870a550a0d8c4bf09763bca09dc023027602fc0d843ad8702443a1d1c48726a90e767798ef709763bd2006c00d0e710be600685da810f00340434005801a001217ac00d0e210bce00686cc82ef00340bb41fb801a07ea089c00d02250b7e006859284c7003413142db801a1aba096c00d02590ae6006858a853700342ae414b801a052a143c00d0aa509e6006852884af0034290424d801a0a1a124c00d08d508ee00682b8847300342274231801a0f8a06ac00d01a908be00683be845b0034179422b801a0b7a113c00d05b504be006812e8447003414d421f801a095a10dc00d05e90846006822a83ef00341134023801a008a0f9c05d22f1079628d81c0819700cc0fb400d83ca003406541e583ca2522006c26b00190796160800c83c7243474341d784ee243431941d3861e280a0e5c55702dd05c62ef863082df121ca7941698d9e00a2076d2ab28bd039609e94008133123427d84de8107078c9dd40799d7a039474a4059a45a4e7a02ac20518d100d651c90cb162900be36792e109de1bd2015c259007a0952014c02b1ede00a47a2802f08163d82018cb65038100be39e8f61006a3dd40188f1f005e3c3c0158f6f0bbe020c0148f450d1e476c9008e931d7609f48a9403580563dbc0188f1f0bbe020c0148f450b621a2c30595510ffa1fec75d908323fa3d4c7b090c500021fbc3e24031810600a47a280670062175c7b080351eea112c03c8f0f0482460a01ac02b1ede015401885dd1ea610a47b485d91ef200ac7b786e9073900c60158f6f0d0600a47a2808300563dbc8eb802b1ede00a47a28031006a00dc7498edd1e1e09049408cc71efa3dd402c8640810702640418e38813300ac11d8f6e810700ac7b7816901063dd404c8f1f042a00ac7b78d5d198e173401e92951d2607cc11c8f3304f2039c9f182971d75026601582231edd020e0158f6f0476088c11782391c723c7c7878f3300b30eb47be805500563dbc8e08f7900b23d4c21482f880b3)) (q (ReplayFast.packedGroup 6 0xdec15b8c050732097c9e093ef04560b148358b7f040e077c11693ba8163115c0588c85099228945588545024252fc61340b18162422422b41998aae147a058cc5308ae283405885e50a7a314446f8be281631324058810d88fa311a058c5f717c609ac29e85570aea1f9c41287630fca20bc33d839121761c6c3338a8f0332523c6e593f120724ecc058810d0b6a1a9432288010886122c3e345f78aae17dc5399355171517de29e85570aea1f9c3b185f726aa523c5e045f7855e298a2f2c48708fa31e22f0c5570aea1f9c3b185e511be17822f2cc2926d62aca2f0ca7326d62f6222bc457189d176612f82e288af28346298afd08ae155c2f085d910bd178629e83b70ae917663f2902701de4ed222bc457186d17562258c5c88e700341b783930a7a15d485d87e50fce20bc412925b281a1c1c35285e10b6a18d423945c98592321a2dcc3bb0ae3039c07a94ae8a870dc46cf8c5c89870b04a65445788ae313a258c121298a309a22bc4c315fa0e5422b8a290a8627241bb8de10962409c41782e310c60994943854f2616157610f90188a872adc4f780b3143d115e2a183951bc20ddc62992872236153c83c90190082115c813882f05c6218c132930b0045150e1ca854304be157455b8a8e8abb156455a853f05c61d2a2a1c559151e2e9c28fc4f526ad14768368a8089d7418c3f344c395fa130c51489fb0ee2409c3f2844b143d130e57e84c315fa30143b890270fca0f8c63d44c795ce238c59044c3897e409c22b44bf8ee22f8a258c7e507c6287a22dd06d17b1115e3f2885e88a7114c5c582bd1685114e15782b5166507965d382af17c5052e99982f920dd04ce099903b258604a428e80bf050e07941a38109029510ce1cb856b077e40b21dcc79f08450ede22b842287671fc43d28af486bb1e743f28823073e214c37694de868b0c2c439405983da4a7c02c40a1a95202849da41458e4a1eea088cdb326e1036e1c081df2776097ca4c904902520c7c18082fb068e0b3c16885c9204a0d141ac40a1801a1ae402b9447209a036c41580fd02221d040a28dcb01421d62106c7610fca208c6e5820d0ae9003600684eb0a7e06641dc83b70aae483c1d9835d12b20ee41db84eb001a4d9441983b324b61b243b794a9027a4c6c2ab853f276a033c3308199241e0ed627389ba87670ed41d98433272e22c2219c4eb0aae003429f83b9076e4d943f38575288a11f44cd44218dbe40e21dac84f09d6155c006853f07720edc0cc84f5241d0ece2758557001a14fc1dc83b726ca0664907879f1066252c1b1838d09421b9c1cf42b986f20ae21b3c48d06cd0cc6249941285cb1b7c382400d801a13aa0e2c3970ad215c441341b38ad2089c0e2400d801a22120cdcdcf0ae905d62e185c10b4d05761f790d4801b05d400684e70aae0b940d984f510d626ac29d9323130644f49a6848d07720edc9439093128a44ac0ae830b227e232c0cd9339198506ce80d800d09ea13c40ba82e509ce21540d9884306624cca0d9c00d09e213d442a848d0aae139c0cd839310b214ec219883303650b9617284f509d2406c42e42e589d226c20bac00d02ea13a4172435d87720edc0cd87bf06b90b9627a885d05ca266a1aec393097d05d60ba85570a7a0ee41db81af21264c5c89e833d06ba02bc35b935b0e0a208c3e3819b098505d600684f502e90cd638d871d0d9219842ae43318ad212340918135037e4db4113802307d614420dfc569091a153c0ce81bf205a1754113834d234d06ce440871a82eb155c29e83b9076e216423e844b0fca350c3e3400d801a2214275817503660cc442785570a7a0ee41db920f09fe3522198c1b30a7a155c1d983b9076a0edc22d8335241e15cc19887e7104a1c1469b8d491a7a108494390a71a52129c2fb8cfb05c222aa20ec54f091a12c219ac53d0366155c1dc83b7241e0cd46f386c9286614f42b987eb0f7a12341d983b5282217944b541b38a7a155c0d943399b5615ca172c53d21264c5c057854311fd06ce2b987e7104a41b42634175801a2564275888502ea06cc2db88b105ca254a0d9c88502ea06cc46589ab09d60b9629d845a82eb1074275855702ea260c43589ab0a760ce20bac41d09d6221428f82e5071a155c1d983b9076e05d42dc853b0ade1f943f387c70f82114c31785a7095612a46dc45b990b215dc3f885b90f4a1a6449b4175871a042c2a886f9033a11f442c848d0b7224dc18486990f3a1e84417875d094205d4364813d0ace447c272844707de087a262c447043d0ce618b84c485cb107428f810b09d6155c442885112e211f42dc892d062214ec1d983b9076e15bc3f287e70f8e1e543e083310672114c2ec82e48a3f4ccc442441d883a13ac442800d0c2204ac2ab83b9076e4ccc4c1939723e6232c28f853903360e4c4d5879910661f9c38e856f0cc211dca3d8996883b0e6c442800d0c2204ac999841d0c4f13fca3b4611a03626c22fbc56907660ed441383972a66028c0e082df008a3cec2688f368bcb13f48a145bb908e1544a2e85a68b7304dc2ca88468b6f15a4413839720de4ccc2b8c2f9038112c627e84b0898f4a1c49d445b87720edc0cd8559241d06ce2b482f4801b2214006901b098e04ac99181b30aaa16dc1d983b708b625c423e856f08ba1f9c47987c107024cbc22a445b8aaa) (ReplayFast.packedGroup 6 0x110c61b44c38a8a512c3d5876b0dc220b484a44b18daa30dc01482b712b5122e2458b63056e2d0a245c2c5056a2fba086ca9b056e29ca06dc04101b604340f2839509162f2415e8b7b064237842588ab08917010406d810d03ca4c8c844848b151e502c17d95288917298c17d8ad688b7116c59982c316f9116e16382bd17950ee61dc8c0305862e2a1dcc2bb055e2f2a0e5c1cb1565043606d8041021a0ee4558845b18024224308445b86ea0ad45bd9057163e1dc4090876f20b6309a1dcc10d01b60dd402083b9262642242ab84eb08fa14721dcc10d01b60ee402041df83be2f621dcc28707720bec54743b9947a112c58b42fb8ab214f41c98ddf1b9603d40739556850f18cc36a81bd8052051e4ad82b516ad0436020932301b7051c06d810d189e14f41c68afd1bbe15c46e58a8e821b06f406dc14701b60a1c08683b9051619ec631897517662c242ab853d06de0af4239839316c6120c0778c5b037618643b792d7239504366278c37050e036c0a38041058a2d5c2ab838d0a7a19cc3958afd02260bec086857485f714f41c087e50fce409c41281bb0676033c31782a3091e4eec8cf869a82270e0412f812927820c7c0ef94992092044c17d4287898616d40a3804109160adc1628c0115ce2d0c29e855917f211f42ba87e70fe220943d294df0aa61adc183828708b5122e0a38c6317de2c2436590270fca318c58485590a7a50ec2ba40db834a036c16482ee81b7036c3184287825233120a3c645028e0a1ca04848b0582298c5e4844b1781122e5d98a9b01663172143c1bd056e29cc600844b17f106f663185431535051e844848a80630e6412f8381024e00c40de80d5050e149c8164031828e046c018448b8082130c24582b721262e2a245c4c309160102322d0890c6318c45f782c9180518c615b82bb18c9086e10d867301be18c498e41a986d206a2321c03f032d19060648635893a3a52319c37520ad18c602a821a8acb159444b41278702049a308cab1156e2c7a28ecaa9156e2c5a275c53d0a3a13ac2ba45d5a6aa2e9a28ec53d147a422c28e40db98c63194243804118ba4224592863716122a6c2ac949302de0dac5d98c19058e036c5b145c98a7a15d483e92fc88430e4429e80d108421b2a28cc48326a912fe9cc917d26b1108695c876f1aca2094210449d893a02e405b8a62893b2f0405a8aa88917424c5d944598ab21d0c365444ba91e1d8c3f3844a808f121ca29404198a62834023804107730b045d3415b83be407a023c0410772011c1c6844302b6311c18b87ab151d056e162867315fa0d94344825f02b20c5c5ab8cc300aa1e7410f82e3091e056c1a381090045110e1648c508773422402340058a9600120a2c7292275003600687328163003439b404780820adc5f14041877202c450a8047143e01040a289c92112275c55b80b313dd01060588a1f144e010459289c8808302c45138047142a0ee41798e43254a275c0208443058627ba221c55f07260ddc5138a1f0a820e5412f9059088620bc38e866122360d62221c823058e41b44f3831b14090ee60588a15008e110c4fd83b91392287c22c89d7072e164c15789ee88b32dd4a4744438162289c15d89fa87730aec95f8a26816302c461b8a8f008e0ee4392844308b2511c9838c1e88b30ee40238a8f0886523c3b5882d0e4a19cc96c869e8887311ca478761204e110c25f8afc888702dc392839729ea03243928e9484ef4e645f141d783ae09da1dcca8f088642241dc8ab708af2e9c9e68c5088872a3c2218457057631e222bcb2518a1110e6018b2517f10ee65908b25162d072e1618a628163011c0588c37257e011c0e59203008e05042b18395254a390c02083770a9606748618809093a12a4253911b088e129411c93f904be28ac31641cb8ac6197c72180af03960ee403f8443090a11e463c4443888603445f14443a76a1dcc07c43b998e650a45fb41cb96420aec573415b8a4a124411c40b1808e0bcc61b404788ae02c4023815b18c6072c28c43b78c321a720e5d4090395056e02380b102b630020e5c2c11791056e15b8c62808f02c422b84430b92115c02381cb02b50aa61608bc0852311f415b8bf883970b040e59409174d072e15b8bf9076e112a0adc5e5008e0b0402385c908ae056c1cc80e103960b245e541cb8a7a097c84f823482b70b2415b8c02808f172429e83b90162115c1488047281231745d9847d25fa18fc05c882910561f0c3cd893f08b1011e632804703962eca023cc650aae011c60c836b1afe3172023c5570d12121c8f680e10732317429e85750fce209412f83810c6e35fc380832f0d6e42ec33082a900e2056c14d8353008e0c0a148c0b10b9214f424580b117de17241dc853d18ba112c3f38825052241b460c429187223174225853d08fa42ec3f5874d0cc20ad41488b630baa4f6c07c45d580ee01fc45c946118b5172622b80b118ce17542e445f7888e52522eacc67056e3014a0482c11799056ea17815a89172fbc4718c64877302c422b83b90887285415b908913f50ee622180b108ae122c2fb90890a860adc1628b430cc62f640ef8c2d0771150e2a187630fce17522fbca9b056e4224539448b891642240cc85b597660adc5c5448b95360b0453144438162115c6338ab50b9214fc514819f071a0b044568bcd1856))) (q (q (ReplayFast.packedGroup 6 0x136c28891b10bde089c0a6832709d63cac2158f251e5a3cbc78985ad2715172e23785cb08e91666273856d0e56166432286108b33547424585988c8b1b2489f449f8c8a0f44007849f0ca215341c187170d821aec131824907da11bc2e585e308e9172e0cf85ca893f15b4395861109fe127a2ccc4f10b31191627383d1093e19442a683830e2e1b0435d826307da14440a683270c89127e1e8800f0ada1cac308848d227e1b24a04849e8c9711f42444645aa8213ac79346338c2a1a72318c3830ca219cc45e905108de184e02191088c230c9c2758f348bc711f42418aa3183a0c2c42d422f8a0a08ba2b8d349160d127ea8e855725ea20dc3cd857508770adca3643db9e923d641fc84071e7200fc71943d587ca159c1ea822701ae127a1e8c5670972123490b83db09fe17841f983e522861a340a48d631ac23dac7aa805b0f6a420c1e885711efe301c89685ef0a9a14dc2238087050e0f4c21d457182c21bb43748f351ee205fc0be8325048e38ec76f82151e42009c87643d187e616ac1e88f4722f6207c71d817b1dbd0f7601f90f287b715b42b8405b87ba43f41ed805b1e42178c75e92111ef5179622f84ca8bc3373c7b1401d890600722eac5d50bc20fe468645e19e9a104c71845d59e6e3cf42038e2e8ba30cf413f45b58aae15d43f2938d14722bc42358b108b33155c5f586128b272064035806500f115c619384eb28b110ae688803f0855151618f93c48a8701ac84b45399b9e3d5a293c381203114362ac8db08357072c0d5447588ea13ae28684ea845f0f94117451d81d638b2286c31706162802275ca0706223032263c2d50b32460a258d36322561072255c48d21a9127660383028917120ca8d444384be110a22dc03b108d115e23284e488a703040f0828288870e0493e43b388fa52ba1d6c7f10f4a5142143c14f050d072e05f81ca87331944828400f8766424c2299287070215b422185390a7a14ec1d69019017e12349a4821f07de10c427384a9073212240078c2487330e642864453a1260ecc94384430a7630d2221c393070212342a7911b091e406409d856707de10c42738de70eda1b2409e916a8863159c86a914509b510b62ba83670fc90ece0df9093250e0eca1dcc07701510ece57c856d07660c5c27a832707710eee27e833487730e042a790191e6a3ca4397872b095219442d343b393aa274429d83b30e310e662d386510e5d0d161a4947d046503562b48399205a07040a880d48553053c96d4127a61608e40b2411ba62641641ca812704be0674999906f05fa046c0be8189252202fc011829187de1382143c149004508ee119835a845f44cc0a79406837f06fc1c081e581ba08ba0dfc48f037d044e9ad8347029a48dc13c4047808200c460480a5043600c408992d3037a15b402385570aea1f940f284c68227086c01892d300620a1c052821b00820334089421b806201043918c4f0436010401880a50e4208ec547427788d62f0211dcc510aae121c2ea421b806201043918c4f0062086c02083950e420294844823a843700c40208723014a313c39082768227086c0898487144e2124614421b956629cc4e4887d090e086a13bc6d5151e14fc0148c5111c6256a11dc55704be2a3c29f823b0bca15d210dd0b72909079681386cb17c5044e29f85e1144e237c4fd40a580624c8c0208551006202946c394b703c902960208031014a0de495384b0814b044c01880410e46086c6278c51090e0e5413b855120f20de49fc80a50521086e089803100821c8c10d8c4e84ef0104018811304ee4b4c218821b02e509de3918047189e086c1ca825f04ed0a466278277877208ee3f282e315f9086e2ab8047043609dc81387e50771086e58b853b098d077e75280e71d95011e02385e51905044e020855100621be41cb91f326d215ac935823a8063010401892fb088500c60188c4e821b12ac9994031986e077c018821b037a127415483e30fce0b043b1955314c500c62218c3703be00c4020865107060eec15b810d119e2fe2018c2910062010432885a70ce60d541a282c5022611f4241869d16e6186463641138ce601041c1865120a202fc2d388bd0ba2010c12f80310aae15d43f29027105e2bf4a5782e3202a218c0678347027a044c92a8055040e008c131811b0d560422089c67302264c721a2c3830ca2414445e80430a762c5caad821124aa307c103835f06890a4615b8bf907c61f94417895b0941086e80d804083bf086c61b844305220104328838303be0eeea049051015e2a3c1dd8afc83bf077c23e8a1f113a2aa20efc1bd07721f9c3f887630f4a077c057955302190a4602084430ca2169c61b933320de4da425480bf052222f45c092550ba210b2148c29108a613d47ab4453856e27ea1dcc3e30aee13d450f41df95ea0adc24581df0505072e0608022837b14fc29d8aa881b7194c32581f68083314c02080db037a086c0e58f9506422e9c15e8b568397010406d81bd04360ee41ca845b0642378422b81ca8773114c1dc84c386423e5210dcba7058230da0dec0db0082086c1ba81bd072a4ca42c98c51058e2d5a0dec0db0082086c36a84b10e4a4a8c0de44b18daa00a44ad82bb18a1086e10d8c3709622a3c57e838d09d6130c62344b1a11212c210dc4b101b6110c10d804089d715143c9925a8887) (ReplayFast.packedGroup 6 0x76ca36857687b7301c896860f08990f46032806925a1076e36594e5287901862bb87e50fce409c3b180608353421c0ed406180c206a42e543458ace11bc86e916509c90bde9eb8845210e4402144c3e52389076e04785f104b107062b3846f08da1e442229302811f09641e8825280c329ec6e58c14801f000c0ed800f0742000c33d84fd02821234190826b0ace0184047800925524cfca81912107de01b427280c58d92028c0678141000608541cd826b220e03142a7911f08c6070423e848325722c420e0cf491e2e1e147ae408f864242fc3168245049600e404a8069238a12748f984a70cd2023a030c5670cf613f410a839b04d612e40cf882703820d1426884d303c200a43348f491e0a179c0308f5d0f0a3c5c123824507b61a74a81923323863ce20edc1db001e13f42468003064208542b3828925524cfca81912100da01bc2729165222e0bdc6e791f31e923c5c7198f5d094e48541fd8f388513159c85f862d0072497c04a80690d0e13920edc00f00060e842b481c109a600a42688003104e033ca3e819f09fa050424684e7042a09ac25c83451b9e07842bb8f491e0a1fac2f3874d00c2404c88b81db015e011486480f883b7540c1419197007e0a2425a406188c6484424d88091e2e3d7c769806103b514461198176837f159c236844729f5023e75a8f171e0a3d2481a8f38801f123400181bf07420c84288808f0cce18b4044800f0d19144600181bf07421a0c00183210cd23d5c342834522121442342c21504d607843424687a2ca11ba342cf050d0a094401f8f5924723ce2342d5031c66011479c841124651a0e190849c868b159c0e081510461023e1ba8569104e07040a8808f05bf209ca8180a305be0114a27408f811e092c1a28227014609fa33fc6e31e3506fe001837506360c842a7848f223606fc80c813b091a000c190815d00d6520c316466988fa120c61f4667a5521a32309d0750c260a02331ccb300124b7a17bc49d267e0bda318c06d00c609622f1c1e104a916e62c6920a8b37097c5158097007a5192286c3930a19164e0d090a08a674a6c1414521a10e084c2704511a67e540a24ec62d217e10ee40c947087d314f429d8a2285234484035829087ab0a142e6827e849b0b342b39143049a05041ad42cd8a5e1acc1ad42798a6651ec0a040ad8046072c05641ab8a7a14ec5ff414f829e05ec0d5424d8d66136c26f83ef213108d6243847d16ed07a630a940e82a7141434640258836103c72940038006009423e8c34804b00947b140fb8a9a166a012c0250ada557490b405b87ca02a48e383d4805b17ec2f7843c801f452c0aa8019018a42fa001c56d001e00b401280032ab61cac02d815309ce03ea0a9c2c50ce64f04aad951d02a61b240f48f630d4203bc30c92b9158d07a67b1847d090609ec2dc8b1082a7159c24684db07da34bc131405b804a000c016805a81f713f407d8f6280b7556c2b6872b00b64d247b1847d056e2b9202dc56d0e5610ec7b1402d804a000caad800f211200b427384fd00b603ee2b6847d2866122202dc5770fce1d8c02d944b056e2f8202dc2b714d500b62b6955b0e5615a42468f6b00b600b41f2868d228605440a980fb0d8a1afc6038249049a0fa41e9823081f70dec7bf86e91ee2183430c86d306560b4416694b50a4211b202dc48d06f604c408e814d26b644fc13c8511068e07a42fd849c805b15b43958f6b2a823d8a001c0250ada51340078235211200942b687310bc213f41f9951d091a0b5c25c83e50d1a3d5402d87b50ea600b40b081311dbe000c2dc8630805b164c8a58155212e006407d8edf018a3a5401681170b7202dc2f1464585920adc1628b46846b003c012856d0e5e0334a8e848d0bc20fcc27e83e50d1a450c7aa86c923623c8425082c9046a20e423e87a50846320211ac235058a4852318c2c91601178e1648b1a8b9728d43658a6a8b5b0adc53b459d890e11f4556457189e22a9a215c53f0b71109e29e853f1541043e56f810f139d0f462e3861a804b0f4421584fd091a1a34007856d004a167439584271ec611f42b8459d8ca215341c187170d821aec2d6442787a210ac27e80250ada003c246868d0ace0f9426d83f30e563d8c7aa859308fa167414586730d42186416291d1084e3c822cec567226610c43308a3b15e6167458e4025885613f4246856707ca136c34683d107e6502466a91b10c2211d419384eb1e260f5423e8f2521fa00941e987b523c63c8a24fc7e5085b13fc1b3442b801e0f44216849f091610ac322442d8b96127c215848d07a2139ca43842d0ca215341c187170d821aec13183ed086110b624f800f0856521c2ac84e72a3a122c216449f87a218c4007842b093e178c322c6510706153438b86c10d76092412685ad1a8a0a3c23a4631893e172e2b6872b1ed613fc308449f893e0f4432883830a9a1c5c36086bb04c60fb4273856725a210ac00785ac8b6b14fc29d95468b5b098c1f682490ace0934318806b2265127e007842b091a159c24f951d09ce166627885b4893f15b423e84830912307442b8b1088570f4424f842b0b3219442a683830e2e1b0435d826304920fb424585ca8b3315b4395861109fe122c801442b893e05040cf83d1281212342b3800f09ce1664328854d07061c5c29b86c10d76111c131824907da)) (q (ReplayFast.packedGroup 6 0xc5c3d141e98006083c00181e8844308645f982c3170d086615d82af176d083e5d082af17b907a616082b71709076e16482b705822e3a0e0c1c10bb503c671680f11d09071e1c281c58aa24da488790bd002d070601c845a807b095412c803d012906fe0ce82d8811f023c0488619210e0f9a047c0910c32023a0d7c5f109b5061e7d38f0483033bf411d41558dfa52820a9d08708dd016e85392c70501003e0ba861a8007000c00792d30006003c04e805b063a4a8c1ba83ab072e0d243b381af0cc5046e24984e0820b0a1c0a9405b8006003c082811b06ea0eac1cb805a8237003c3348f62820b003c3b3408f86420962007c003001e518c047856d02aa0dd499490592626097c1ca82cd0ace041433988a921024ff4272818309b5041606f83752652159c989825f072a0b3439386f905fa046c082870d0a6e118c45493fd098e052422b415586ea4ca484681650bf25124316410584be0dd430940aba11a37ec316408f801e42240019463011e06042b68003001e518c04783e521120e5412f872705fa12342b3815501be426427286b120c202ac454408f801e000c82c839506ea0e6c2b6808f0ce622a433481050b3622e419441058cf6097c145826b042a08fc9dd92c71e0a0b2c79c408f8006003c0478141211241641ca825f06ea15b43938dcf1a8a12741ad810527be09b417882eb0e1a517413f410586ea05041ca825f06b6037c84c8567059a1534232845729860412047c1410ada023c3938673211a037c0fd408f86ea0e5412f819d06b6422482c93690aa241bc99982e90b26023c08285e506b106061f28567072a097c1ba8673222e51ec84688a904f214b406f835b213202ac3588456820b159c1ca825f06ea0b3429b815501be118c11c8105115105562b3908d02ca19dc462918709c904163b280aba1321fe4272408f8ace093416686b1020a1b4c1f684dc80db09b413f40178df2005a02dd2a9039d005e2a6911e80231704a66400f8022003c0018375011e005c055806300da522c04990f500120a0c0c3869709fa016a055c003002e003c047801106ea15b445c9503030e02aa00bc00f011e0044001856d002e05540c041a98bde1e420aac06307ca159c1ba9397011a141487b912128fe44cc13f92dd255a0c7482a84e1068e0f2c0aa82fe8303023c00b8063001e000c1ba856d2916024c87a800900760a0c13f8187069e0c0c0aac7090e4d005e007808f2642000c00883f307ca055400b84fd2a06513c16f82910b8a46420aac4b9046a3d242f58f16818b13f47ab408f80220f940078003051242fc31681bf23e60f2c0e7406d8ace0dd49cb822f0d2651fa008c00300da1c846e7800f000601b439086230ace004406281550302005ca818e331eb2023c890840700de3d220aac00300da003c00880c506ea540c0c381c50b2901b6001800f002203141ba856d0e4e22e40aa9503030e4484004806d00de01ac0e09455002e1a54a6d81a9280e445c10c818923e50706008800306ea003c2b680c50e4e22e40c39503224201ac037806d00120554241847d0ace45ac36481c1002e536c1ab88c109121ae460e41c185ce541ca1e8b3e83531a5ca6d911082ab15b4001800f0022031439388b906ea540c719818702aa4484110806d1e2d061e1cb939706520e920c0c20f106201b4899417b8b22419a008c00f00060dd4316809b217e00e404b801100ca01a48e2833f030e53ea0aac55705ce15d43f3882502aa4cb45a484591591055659c8459157d053e76080eb1c950316a3793970135023e59f8b6f28522b12030d11b0395003e030800306ea003c1d283970692159c1f2808f0c320314009863102ee1a4c89940c580060f942b38375217e18b4144846d037e0224223855c811f01840018375001e0e941cb808f0156004ca818063012205540e740aba24201ac0e7408f80c20f9427e81c080c3000c1ba800f074a0e5c2b380610156023c98080c500c64cfca3f864f0d2e457427f83db0c49031600780610156023c33d800306ea0e941cb80090ace540c890806d00de03148b5408f80060dd41d2839706920d1c2b6872725aa023c031947f22421c2413f8dcf038e5412047c567011d02ae0a784ff0c5a053c0428003001e02ac98080610ace14840c881e9216204bc1ed844708e21a54312414f80060dd400783a50c5a02ac98080610ace0e5c0d4806922d61b240a7856707a1053e27381da8157000c1ba800f074a18b403b80611b9e3ad41a283d92a7a3c5c1468be117ce2f7c1f1860509e21fac3de841e80c3159c0018375001e0e941cb834901564c040bd8009002601ac954851122421a4c34b90492266540c26884d709b2053c03080f51f7105ee0018375001e0e941a381810c5a05ec9788003001e02ac1ba83a503020bdc2b382870c5a497c1a49319015e17dc9808397091a0186334951d0b3201820c0c3a5072e433c31640ab80060dd400783a5072e0d341a5856d0e4e0604004801300d61444011870d0156447a0c0c003001e0dd41d2856d0e4e0e5c1c3862d077a433c999808b050e060422385392786373c2da866c81f315dc3a780f8835302540f0803905061a5c2f19443210e45aa047c1a9011e45aa249c4930da5023e6dd82590bde023a226c48d26f20f4404a41db8aae076c92d953b0e35076e41b87750f36) (ReplayFast.packedGroup 6 0x547400180c91d2a03140d480e70a190926124856905ea155c18dc003018a2e949aa8a8c8493031439085570006007433d828b15f631344a88473174906a651d887715e5031600e9089018a06a44e9406da0b20dd412f806d07aa41d429983290caa08fc31488a8835311f40628249000614ec2ac85750fca1f9c41281a9051a14ec2ac85750fce1d8c00180c5063506a632d826903523d6a18dc9eb25d62712124c0c50492000c15cc9eb0582281a124c0c5003a52dc124426588fa1722124c0030ab227ac23e85c9142508d6338949a83e31c247af40c5818a07c4124823483e30994161800303e22b3a132c0c5160207c606282650fca0a342b6872703e21f92132c7e5204e4ed406780e5049b0f9424e41f186961782062c3e3000603140f88af9041b0b0456741f188fa007406294b70006155c15c40c5818a067400181c70ada07c4395824d018907c60628377003a0e543f282e304ca000c2a793f8818b0f8c001801d0fce1d8c062820d0aae11f4a5b82b8818b000c0f8847d01890c361a082e2818b1f9400180c9003a0e541718341074a409c4178863052a0d340628e17048a026a15ccacf0b922c0a136c593027509369438610841b54ac18b820c846b155c29d82348493156429d80bc846b4dc41ac857283e31f9c3b184f5046a0c5c2ac853b0ae61f9c3f887630f4a08d40f887c906c22972106c4f50aae14ec2b987e70fe21d8c3d2952b071a0e7c42d8361145d07a602f830d140507161b8853b0419066622081be81f309240e2401d81f22f8407c81e9033214fc12683e9138e16dc24689d502aa00742738430849b13d400ec1e901f2000c0cc824d055e14f45e381550b6e2b549a480e5003a2eea126c53f00060abc530419981f2000c0cc81e9072227b42b3826d138e09342788a1926920bd44ea424d93da0e44136824d138d09b62ab934726ae4d541368760833307a407c819909ea09362ab85670ae61f94813939905ea2bea0ccc0f900062e940cc8a8c82a712049a48c3e826f14fc546410f89e2286207cc47d021e03e40a981370172089c1618c0a844f14ec126413782a603e4001810f03d227a45c78b91164a18dc52c94850fce209499690d7058e2e0c35b8b27063612342a78137083a29320a9c0f9000614ec2ab88df0aea1f9c3b1822681f303e4001810f0aae2e140a985c909ea27fa0a9c10f000603e42ab8b8508ba2fa207cc00301f20abc27a89ea81f33d5c0f48567021e03e417a8003055e29742258bac81f303e40f48377000606742b3854f09fa40649fc8141088e202207cc4e70aee1f9c4128003021e14ec064845905720e4485d815306c63a541dc80f886c702e4a9841538cc2033c0a98f1c86b313d44ed43578e4e3d8a1a5c3e501c90ae615c92fd06950d362738366869728bc566887713990b5679386e51eb10ae64ee8af71122290a134c9f125fa28b20d4c6370c7627ca0a8c6370c762eb2087c1e904d21c841bc86f9021e139c2a687150e2618bc323864d0d760ae40278111a23e09241f681a90d41043e0f482690222043c23b815117bd0a360aa80e482a31c8414694e90e4214ec2ab83910ae642e43f386610ec61a7c35086510c8e0ae42f98515019e359456992eb1471043e13481e90e420a340f482690e420de42a687130d761c54326864703ee519c08780030aee1f9437c853b287a1b242b383ed01ca45ac1a5819f072e054488f82d5088e49ea1a5c0c91d2a02dc176c2af145d043e0f482690e42043c146c5512682370c8f9410f83d209a42bb87e529d21c841bc90031bde005c2a69467088a1c4c15c84a907da3b8c072810f146109a608886f90a7607a413484e70a9a1234176834b072252942b3828d0d92136c0cf846528590d2e27a84f113ed0bb623b847b09ea2872146c4e70aae15d43f28367069a237c58984f313b509a60888dcf0aee1f940f4828d04d2000c2db815501ca2bac1578ada84d3000c0648268851b04446e780030a7607a446f82ed0a76237c00185b706ae055637c81bf088e15340ce815507da0fbc108828c85db03241a58e88844f0bbc9758baa838b1834350411188fa04440f487211ec5044623e83e50a76155c2ba87e501ca000c0f48379044e04440ce81c4844f000c0f482ed09ce089a072c82f204e159c9a594a901ca496a1abc53b06ae0b0c56543578aae15d43f290270ace4d2ca7194a901cb14b407242ed800607a42db80c906ae0d2c1764357800607a42db80c90a76237c53382ed89fa3a2a134ca671d11089e2469143039e15341bc86f9033e0e5c0a8801702aa111c134822706b60f4c1a28efd05da12b21a6c4f5139d044629d85570aea1f9c3b1834d11be2b2c0888a30869b2b6c9758a40869702dc05c8a58868b15342de42df86c20d945e3426d89ce0b7caa042218cd609b2056c2330159076e0ed822084330adc10c4061870201821a1c64f0c650cfe1bd92f2866b0e0c1cc40478006011a17bc063291501b682c825f072a0d0c1ba806c85e30e2c3f642b1881e0ac2175c03324690b7e417833485b30d941b18aae859b1564419876f0fce496c98d94a9276a15cc3648661027a033c1da426d8cde09b2165d34918b10a4629f853b14e10a3610f85ba84f3029c00b426d84221a4c2d3424d8b924bf431f8517253908ee1568a5c846b4924544420f89ea)))) (q (q (q (ReplayFast.packedGroup 6 0x4d2413d41ab818e06ac00e41bd821e2bea0d5c56d01f627620cac2f90329031e0d580c70096043c0de8249038e0a542ac853b05be42141ae836505660c4c0e242b3871214ec15985a116fe151463a4365817a2ad21aec2df0a760ab405e8bcc85bf556c1568ba6852b14ec14a80bd16450a56156955b15ad09260d58c36837b06ac063804b18ba09240de8295055a0b7a124d085038d06ae124804b03560b6629d8370835709241c383650356011c00e84ff05b2012c1c7855906ce0ab41ae8bc6870f007407d94d50492012c1b28371070d0ee62788a96870f2a642ac8003097e2ec21b8c47d08b10926087824906e206aca7280bc86e306ac5814365a10a0072124c10f0096000ca4041db8a7a14fc52141ab81f60072063c0310006076a047c0c7014e06fa025cbd30037043c0d58ae10a7a012c023801b2889012e08781c70356092457085590a7a0d94991804b14b20dc45c4847d26a6367a025cae1070e0ee42738131063a432c35b941d0966174c025922d011e0f5a1dcc55926ad0e1e9918ae10ab209945384365821e071c0d5824915c215649918b8506ca02cc1c343b589d201021c3c16f17f90d960b78a76849306ac29e80bd17b906ae0e38be901f60d7a09bc7e5105e04da099c4c10051043e08781ab038e04cc1248bd4826704cc124d39706bd04ce2ab8bed08fa14ec1b28003006213a42b787e50fce20bc3b1813325c2092453643658aae2fb423e8b8726aa4214536410f821e011c00181a8821f071c1c383b5272e0d941e983cb021e0eae1bc9056821f0ed41c381c7272e0d941e983cb06f20e5c1d5821b021e0ee21e5c041021e0f2a1e9c56d18fa10cc3934365876a0e5c83b83d3038e0ed49cb80412a3a0d921e9c3b52646071a1e5c2bb15090ee615a8a48876b0e1c0d582af17290ea65438a5b02de2a121ccc1e72a3d0e1e0e381ab070e0e641cb83a9272e043c10d4399870e0e441cc839f008d0e661c88387073200c41cfc53f01ff1b3c07f4399870e05341cc81cf09150e662ab935517410e1e82290850aae2a6429d847d0732000c1c38a9a87330abc52f438789d232d4a34437b88fa4d52087c4e90a7e043a1b2c4e9021d0d7e36a895b00510a463678c5083570adc0d582c11706011c27486cf0cae14ec5eb41ab856e06ac1b28047038e0a9c148835e86cb0d9415381c686cb0e6caa482c1119e2e220d5c2b706ca011c274838d0d9e06ac6f3436585822e4429e80bd17210d7ea2287e5105e138a1acc72b1f8d0d5ea228040867f009419f43438016001c0af40258686009413443438812105420b8e568683399ca8a84031cb90cfea0d8e6486771b74014433180523b543718ed685d30c7417442f38a9a0bca17ec72119bd0ba61bc945707490ae635e83308537131440442638daa527c01441f9825e063a0adc6b906d603b2093c3e5222e230a081c1f925c102be25485a680f7416412f839505fa41bc9b4933302060ba409381ca80db01b4507807b141e01b415c8359140e282ca0489d30ce6097c9628a130a8202bc1b2815b06824c7414b887282b70b8c152879d1046033c28992b8815f157c1b2867304be0d0c05784eb0aa621cc3ce879f040e20bc171882504c64bd41a38297212a1b242928356815f19cc02a825f02b6412431780af0676322c41689c50f4a1a240e5855305360c1c19f4359940e0adc4fa43578d6e1ad218dc6a70edd01b6507806d26120c6a1a6c501289d0d0618a89e0863728441648a0685e70e0c38b90f129790b961c186530b861c5a134cfd51ff6104473341d394ca25b441e40ab887e17c421b405f83a6017a036c0ab00da1c9a055c17300db282c172806d142602ac4f882690166208c4e59027105e0bcc4ed94a928be496c09e8601144d02ae509806d0cb61b5a036ca1300da288405582bb13f102ae055908913a902ae510942913f22adc4e392a50d1202ac06f821e80db284403682bb13e901b618d806d068200144e94341a112270a036ca130c6e322c057806c86370e5450990250636390c95280bf072a3784943832fa616087a18dcab713890bee183855285cb0b9450342f583961da2172c2c90cba282c1728a2d0592285a172ca11164a271216fd55b17810a5605e8c7a851b4d1c5e3424d827e2be207cc37901f108460ea8e8081f3153499387130c9a191c35d80f9042109261978d9e841f0d3c1a082fe838f071c00e81a90149071e0e3801d0351071e00e821b008e19020d4c6d502d104dea348ae0821f1b3ca1e401d803a031450540bd86ca0e342ab943308460d743cf882f104a0b94250401d803a043c00180bd033a03140e3813682a70d841af8b96826f000c2b682df0e560e3427a9433041e3dac27e8488821f00740628c34817b031400e81370aae02f43f887a5186a162c546401d803a03140d48a210aae000c4f6848702de4d5451189c70b6e275414687e52692043c2bb401d803a42240628afb0352054c27a8249035215b42bb87e5051a0d5a0a9c557000603140a98a3b0a3e2b52124d3491b9d054e27a801d072a054c2bb87e5204e20bc17180e510c60a541264153835203140a98c4a814341344119027014106a600e90890352031457d93490cd106a62ab8249035231f418d41a9849200743dd801d018a52dc0d489d5138e0bec51141a9803a09249538373296e) (ReplayFast.packedGroup 6 0x2d49aa8e75091611f40748c17012202345b081ed042103360058aef08d62c1a063c0bd14be032454c847d01723a2205ec035001602f421582c115aa11ac56640bd8582297205dc2c1145d02ce2788c1c815328cc5668af301662bda042c36714e501e61c583ac809b013477885d480a315b43254035834e00d499193970192086c31a4035834e00c427f848d029a0574005935d01ae04bc0c781910226022c192401d889e15d200dc00b176211ac5ca4015890e2aea005c1c7210a006c29d853f002a0b5c005810f1475006e16b800b003a13a416b800b021e005400e8555026e15ca00ac2d70016007427481c7210a0054a8e82d700164f8400d401585ae002c00e803509d2005201ac2d7038e421401a800b003614fc11d8a88802b0b5c0e39085006a002c00d838f003a15540b08d650ae6034c3f287e7204e1d8c00a82ad1512031c9fa80bb00a100560e39085002a297201ac1c70ada519c18e9219068e0f82013c0d1286d005616b800b003a006c1c7839e8017002c8448015038e421451a4015804e005400590890a7e02f45814027a112002c0e380fb159e009c2748afc802b002c0e39089262642145688a37019a071c9899085146e14fc2b680fb161213a400a803480af14fc52e4051837606e402b80fd022a1d444a3800c806b4c4ca26400b80f2021400580a500a2511429e853b1899002e042820b038e04c4005854f006a13fc246934d227a011488e8bb5046a301c8a1408580f254740058079006a02a404290270fca15642b98e1b0a5102160e3857907160e6c18f8559026215b480a81bb027a033c0c8818d046a13fc04283f100821cac36a81331ea902a603c951d00f203cc02080a9288903ce05480f3038e002c18f80790ab213fc08d8427206e057c2b9411b80f254741b981c709fe02a4079800b006a0c7c2ac81310aea15cc092836f0236208ca0687070d6e18bca0e82ff0966079c16890a704560eda092c1c7001613fc18f80790ab204c408d8761072604943ba883709e20eec6224125a95204f40c980910ae231c4146411b885a071a054c0790ab21f9408d8041015213a4a8440a98016071c18f81310151046e3f290270016071c27f831f0262064409e94a881530e541b9882f204e0b8c4318207015103ce03c812900a20d5c03c81290ab201442b984f126922e8a028c0790fca20bc028945f0081014624f81c6806b01441608051038e03cc99181a500f200d2028c0f300a20b2432e40f3838e002c03c855901e615e4a8e819a81e7071c005831f00f204c43f2902701e60e6c1c59015027a064427f8041049203fa079c0510fce01e4412876326b22a543d882ee8153046c35f820e80a301445d040798d86071c098800b063e0c1490c941d041e0d1c16882cf03ce095c11c82a4806b156461e816f05dd009e844870b0fce1d8c9758afa802b071c00a85570ae61f9c3b192eb160d00561bf831d0151002e0e3800b002a0dfc09890f10d864a5418095010606062c1a382cf096646fc01f8238802b4a1c0e38131004e139c00a800b0ada03cc01a855902be0dcc18e8125283e1adc0db80790ae2192c9aa41b7838e14f4132940d219620ac3cd8575090601e4551415f838e15b41da811d00f21cac06483b1077100d607981c70262009c2738015001642240af8373063a0494a0f86b709e201e401a415f946e03360668b0e81e7009c00a800b00a203ca094c53d0a7e29a2079c1c709d213c40208baf023a01e604380c90ce9009e94380152112009c028d313038d009e21380510ab2009c03c826526ae2a6203cc5590ae61f9c3b18a5f291e2ec2028cad1123228da013caa126ae2ee200ad287002a10ac0134015873642242b680c9002a1cac74a4027858a0b04522401586c6542c56a400b838e005407d9287004e139c0e3800b063a0c1c02885590262063c09e8129084e071c098818f027a15b439580c91c7601e474a80cf01e606da094ce1b05e103360598b0680a3071c84480510015009e00a81c700160c742b68626802b071c005831d211200c401384e9038e0a9c18e80310aaa0c1c0288015058a542200ac555002a0df2028c31d1579009e16b81c700160c74018828b0ada1cac36a8e3b005213a40b08f6b116606247778edf01fa014426080271eaa420479085e924d2080a00ac555039a0e2c00a8361165502a639092048017071c81b9089038e002c07d813121e21b0c0c6830106864c52005c0a92112071c0058129258652c40f5818d02be134c28280290c4606f2005c0a909ce42240e3813109fe142c0c680410c46002c2aa82e70ae61f9c4128b5d16b62cac8218a4a8153139c84487b3044a02a40664225838e15b43958e3b1e6a544414a818d027a0acc112823d1e42498c7b842b385ce1e0a14ac131038d002e89c822900e2057c8c1800b24a509263f2882f09c6109a063ca89018e2e820e9c1a70081074653281d312da0f2441d41c588023fda0d5c2c1166d069e25c81a88127019c049411b869e0e640e840c786da14fc0d340c58236137200ec0c5003a031c0e382fd00810316063856d038e0c7404e82e90e4d0076063801d0356043c02582d928ce000c06282ed0aae0dec2258adc818b4c8c06241bd9b9e0b5200ec1ab003a012c0de80c70006519c991951d038a15649cc876f0ec6108414641c588b2)) (q (ReplayFast.packedGroup 6 0x49fc7b991c31d21059e2ef805d039240cc3ab800d03fe1f6c0a1809f05163ae40da80e280db00a4036867f005201740f987890eb6059c198406d9daa3c6407e805d228e07ca001c00300d9008600180208373000ca0a41b780062a720d3c0032841066e00185228333000ca01419780064ffa0cac00312b9064e0018b8c831b000c5744173800613e20b7c00317c9057e0018c4882bb000c62b415b80062f220a9c0031631053e0018afe827b000c62f413780062e6a099c003175104ae0018bd08253000c56c412580062f0a090c003179d046e0018b58822b000c555411380062a0a088c00317f5043e0018a74820b000c600410380062fc207fc00318a903ee0bd906881f3031433794068147028ca7d40f38df61bf40fb40ed81da291405c8a5081db02d49d640e980d20fc206fc00304c5034e0018a9081a3118426540cf84a20c9200ec01d003e07f4052401da036007c05285050256123400e9142819b000c6214025867e00940668269081a3f82066c4192a4902f6001904a8167053c07780f71c3900d61c08233039609fa00cc019006902a60018c38803f4a1c00f40598ce6037c33e401fa592007c013c0031821007e9918cf90006009c00f8c5f000615040ad8b44804f406c0018cf918d5007e9918059003e009c99b8bd521260b045c14027a646007c059801f00b2009c15b933715de0e3c8498b950206305a013c01f266e0164013901b15ed007e02c80a9250e007a054d32300b202a205dc003024102a694380031835016602c80a90167152c44340a9800612e41314085800633da02cccf925924c8c02c40798006527a02cc003161601641b586b9041203b202cccf92646000c80d92c918d5011e0018172802b1c8417e80148017146c40a8817105e1e54199871a8007071c00580030daa05a4023800a80af06fc0524015a9ea4a8c1a4801480a30aec16182c7164d012e1c894ce806b1254082402589ce009200fc04b17b500762a784b08037159c117401587062ae2005c01500364c8c02b8035001600741c9801f00a211f42418bba80a34d2407f8050803f005400d9323006a00742ac8057001615d43f2842d003e01460678b98803b002c5668a2f08d62b5200ac01d0ab20054028807926ae13a402c407980360074028801500f215641d1935526ae11f4274934918f1014600e801b00160144991853d0dfe15641328a7f02b602f48364051802a142c00e801b26460144a8e8aaf08fa15642ba87e506ce18f40204051802a014400d80798e4203e202cd3490081014600a801d00364c8c161859d2692007c5594015803a1564005801526b24d549ab876b08fa20b402c8051209a02ca02cc14100b2005400e855900364d549ab8dcf26b21d8481386cb09ce11f405a932306f21c842a68713264e03245fa86bb0d82088c66b84e90e760af40888b7280a31564028935480b300742ac8519002b00742ac801b2646005402c82651545016600a853d0dfe00742ac801b264600d400580590fce2094836807880b3120c2ba4015802a006c991803500b22a9c551853b0175016600a801b2646016454a8d530035016600d932300b20af452b4059802a006c991800b00b20af452440598906153400d83790e421c4c35b9323003a13c42bb94b70fca1fa4813873f0d9603345234015803a156400d9323002a02a400a853d0dfe006c00e85592646002c02c83a8809b5514782401580364c8c545801b009a007499184f1010a00542bb87e5204e1b2c53c801b072a15b4393830d0e75021617784f1090215dc3f2882f06f21564991801f25de021439d842d0435021653984ff010902a60b78aa480b3120c068404d80364c8c0268a4f057e2a92026c01b2646002c02680a90c46016452a8487207d02a600d932300162a1452484810c0e188c7ac405983aa1824784404da26a4a6489881ed03de48a402c804d000e16349c7401d803a02a400d9323006a076c06980e920da20ac3a0935881d3034c00e80a9006a11ac58e40d380364c8c01a8a348153006c9918035001602a200ec01b01a600d439094b725460072069c03505862c02068cdab0ae9033e13b8a62819b0c3ca6340bd904a0b3402040bb947252dc537827b08b101e65438a7d10fe28cc2418078811f06540cb401d95c20aac560401b803600745d0401b8036002c09580bb09ce023c2ac80bd0a7602e423e85750fce1f0427480cd006102f604780bb003a13a427882cb0061023e05d801b0256007401a8b07017211f427484f1044e00c45828b0f068a1be404788468177006c095800b017a14ec05c847d0aee1f9c3e080bb09fe033689e934d046e0f0c0cc8454817b006c0058035003a406c05e40bb801600d400e801b203602f4a6a80bb0ae61f9c41292fd187902f6a6a8b07182e31842ac8338817715542ac8b0880f315640b7845908e5007600582c1017a01e4066801c80f302f42ac853b017601e465b40bb858202ea066c0bd0ab20b0400d800b02a62e5c18582f1027a33e401884ff018f12340aa90d48177002c5c9401d972e215c5e3401b803a033c05d80c7006a033429f80d1268e006a068d4d90ec102ee05d842b017b00d410640bb803a033c01a80bb0582298429d83b2803b00d400580bd018e14fc0688ad117622e542ac847d0039034601a80bd018e032400580cd0ab2) (ReplayFast.packedGroup 6 0x796731818d1cd9064e1c18709297904de27f850901bd04ae8778f5e809715940254129953e0aec53641058c8a04a2028c051020a2e3c15e8b46820b0abc15a8b368097012c84980548097422405e8397024241dc02582af02dd012e84480bd272e041482284c90326297409b804b025506ae0d582c5058e0af45db41ab83560b0c1648b2c835706ac5b341c9a0d61694141404983aa012432141a9835200c2000d28b000207220e6c5dd0b621ed43dc90830ffe074423f81cc83630e740d88fb309823f0a0d8c4bd0361076e3b7902724861e7417d416b9c5a3ca40b58ee683b34c8c00141d583aa3d347b2818f1e7907560ea81a1038a3cda0eacf4b03223cea0c5c289218504a60c5812905762cf20c5c12916cd061e0c5858903a905de25d818702fe05dc7d082171f2507560ea932300a9075605d832483a30fcc30541cd87e60f1a0e4c3f307bd02162088084838f104c04241c5881e0212040c0810109070e23c8084838313dc04241bf890a02120dec40d010906ee2058084836b0f1404241b389da02120d6c4070109069e20280848343100c042419b880202120ccc3ff0109065e1fe8084832b0fec042419187f202120c7c3f7010906361fa8084830b1064042417f882a0212087c6050109035e087864880f7067403d401b81ae006a079c0f305b505de204808482e7086c018932700810576035933482b7097c1ba839506b505562d68a9e80ff01fc042414fa7e60c9a0a6c27d0cb104f62f880d107e104a61628128825f02140f4832d0136342a094c2c7056a2fca092c08509b641a40e840ab81560096012843f0109044e0d08084822343cc0b983d6821f152405d40e5834a015206ec4910949035603c835881a7034c18c8315140d034e0dd89e0819f10f40978084819b10e42ea808480170c4427786cf0ab6002a05cc67b001902a637f800c814307c47ad40918a12000a045c5610afd021606691410daa00a43678c4080db1b646d74055827a034c0a780bb032a009c050800d0cf650a4042816f072a057c05d802706d2367c16187610bb204ca010c54b035a4064a388063038500564618140801b0354001815d01fe0034010801501fe057400680210ca2066c12f82f2804304cc15e811a801b057406a80ff0042406c06f800d00aa20641d7806d0ca20e0c33988bd04be08fc0bb82a280db0c8480d83070222037405482b70f56043a02ac6510706518c142828304c207841258287051e385a006c0df09720c8418f901b042a032405e80b90ce60154a81818b02fe06140458091019e092c1228e8b1cfe39f47468e83001a01b2010c02102ba03fc98080e4820b0414157815a81cb024c80d80e5070619440898e8501e20a1407390f71d65044e06f8093203603940898d331032448475980eb1c5a09e4a7d41138ce622f419a81e122120a8c75982410a39039606480b91d0900860ae83ab01ae00c400f80bb01ca008467c811280430eac06b838d0176024c3d5802081cb05741d580a881ab057409480e501fe049405482c5056e053c0b7811b117a078406a80de827b005c06f412581520b0409940b981c202e4092412982ba03fc60480ff01ca53a407f94b702520abc0c640e581fe03940ae94b7181205bc157813281cb039405481610176009c184922281cb06d40b0813d015205740cc80bb09d60c9c01380df0d321e743cf876301ca0d2c06681c900fe0704716413d81fe1c840ae413586f2516a097c1bd038a06fc0e38e5e822b1a5439340b9817202d408a412d820617f208ec4fb21a9040e1d38049205503761c683910205005e06e819f023a005c0aa8447025a04bc09e813503664d14110846e827b0374999811c825f037408e838503c904b60cf811d002e111c06e8d93008d047606e84c90176035c19381a72959037606b800301ba0474a2380d2822304f415b811081bb03740af4121825a048415d8192825b0b0c07f40e1816e02e452e40dd81ba04b407080ff057605ba096c0dd0ad250b404240dd81ba047605d802681bb03740ae94e90151037606b80032112065c06e82b7021d037618487aa81af13fc06b8569112d035e9ae80d701ba04bc9ad834726ba04b408e814d272e06449958325011608c2096c0dd01ae05340fc411d823a05349ae812d031d04769ae811d288208c4045939703350726069944b02bd02ae30e80ab0c45071e0e283ff1ce107160de81bf082a0ff473041bf8832105c0e241bd8682545420d84051fd906ee18b8b50836306c47da41b78a920b92017c02f1611068e28390a68343188c01241738b9e078a050cce70141059e2b085030b05052602291c88287161c2df858081c7052408f932a8187030c5c7863f17f9030e31c8637171102c609f8b00813f068429585310346008c143806f09b9024e05d81b680bb1cac3514033848a024a006c031001a00cc780805d0dd23c3202ec5cf043a4b44781856108060332019c40f00b9003607e803305d6003202ec7a720e605ca006c05d056200340b38f42801b177c02e81c901621de48198757001a07fc0a1809f051606d407191230f1902c602e82b10b66177c0e481d910ce49fc13581bb0fae1f5405890330eae027c0ff87db0286008c061828b1cea06d400941bb82e6100c0dd8f3f0e6a3d1a0ddd12b0b9e08747a787091ea9059e0b3877910ce))) (q (q (ReplayFast.packedGroup 6 0x63c732401b8b8e025c12885c5006e3c1412385c10c2a185c10a81890036000c06288670ef240cc06580ff00fe0aec04c40cb8036171c04b8f05042a09442e280370c2e170406288670ef240cc0a08247006a36d47298f9d1f920f343ef80511d86158c2318808806b171c04b8f05042a09442e280370c2e170406288670f021ebc2d58035079d03160628fd6817b3e740ca8fa280a301447ec40999cba4a4c722401b8946185c0a0801b012e351200dc2510c2e006c316408f88be2022045c1630195004600885c50b8205d40db80c903ad00462a38617006a00441238615011e0d44045408f8c2a00d4008808f04a217142e186170132385a045c141084a119426a801b09ae1ca4045408f8a960512008c56304a2025c2e285c10b86185430b858f0b1a0c84047801106ea020c04c84c90cf23624230862c813320641d3880c811f000c2e285c1011e032403f9538811f390c95284c9296205ec84b8099101900d62e380971e0a158c30b81b5048e09442e285c10b86185410a80c508a202f401a8867296203243bc854b20660e9c0b9801f000601fc0d98e5d194a39147329293011e4a9410c4035842a185c04b8251048e171c782826b0a6a1de481980d30b82031422880bd0c2a163c2c6803510320e040418678806b185c04b82510b8e17040628451017a170c2e280e308a600d405f80dc81c7085430b809704a2091c2e38f0504d614d43bc903301a6170470080c508a202f49dc85c30c2a163c2c68591075e039c071935102b619e2073c3af2562407c09c823281c7038c72e818f1cca142419340e3810a06547f5850901b301fc00140d381a63974722923f1cd5034e0ca8051079a3e8a062cfef032a39a205ece19032a3a8a055ce33032a3d2204bc6150c2e025c053c1c31895027e717819b1e6d02762349022812f185c0df408f833a0a6a046c1bb1c6d021e0468087037a06ec726408d9f5a392c0e38fba80cf38b40338f26810f39240c28fae80cf06f47914051832a06f47f8404980923fcc73681951fb5012e32e8151189a18e45d240379e0a50c401b8e52809301247e7819b1cb101260de81e4808706b4719403f83ce38ca012c025007e3cf40c68f4c807f06ec0cc8f3680730654727402d8ad6041a015c02d0056169c1ca86c10d76095c19b402d80564bfc0908721017900ae37f80b9052605bc97f85a7070a06741aa825f01761be41ca815b03261ab4041825726fa07da012cf491e7206447ac401b80de04f200cc01901a60cac0158f26803300940258137003a00e401f8019020a00242b186d502f6027c00d84630bea19ac2a380f2803300fc01c801d026e009436a80d9003200b4a814019811a0064043402d8daa0f942b0802d069a03140228286807f00740128039026e062c36a4039803a04dc01292cb228606a2015c02b000600e401f801d259203bc75980a3147d00fe09b862d011e03c201cc02b000600749648137009603bca888039007e0b149718a89186a30f418d93b4807f012c00e92c90072544409b8a4b25c62d4407782c106162d2c5958b5d03b64ed201cc043058a0b1c61d402b82c2034c01f8161147e03bc17b8eb2804b00941958025000601fc01c802b1c590106793803f81ee38b201cc02501a500ae04d8025807e00ac00e8025230202748f44025807e009401c801d026e012c85f946f0ce6446201fc0392a0500ae01c9503005600e400e92c9026e012c0c3806700d2543c04b84cd007e0124020805101ea3b0c0ef81c51d9901060348097007e51bc23380ab01da01040e18b5480cf00e409b80e3014e50e401f806681c703bc0738ea51d4606847534067826e0752024c0ef01ce0102015c1372102033c0c380670092025a012c039026e038c70b8025210253240674025826e00e401581ab01c6385c081810504be0a8419e862300b60092081c467019e004430f40e3805604140d58039026e038c0558103053a42fa081c1ab020a038c12f91bf28724f7401f81c902ee010a071c25f2a9e5124141827f070616e2055c25f05460a849ee85d080872d441648b5a8073038c00e92c9009632cc0649109008a010c01c8137004a53242c38137004a040c2e086970155040e09b85a90ce6044a01cc0392871038e00e92c90c5a00e440c8096814f029c0718ecd032e3b22071c17f03423b12053cecb1d8e0664767409d8be245441d340519cee39e40e28e7a80833a7475381c51d4900ae00e813700a207ac1908041005607b4014402b8986459436a802b024e03ea015c3210daa0aa4109817b272a130ca21802b014e1f840fa4041803a0144190809d0e4604dc02080290daa05ec3548c07225a151c24687f90bde04c42bc84af214e0952020c01d00a20c8404e872322821b3c0204051803a01440b380e280a300740288169028d038e0f4801c80a3007409b933103d646d400e813700a245949c280e3014f1b540b385610a8e1234053862b1c01038e9d293b108922d1a053c6d5091a4a84849854702ce158429b8103068e0d241d080e306ea18ac9178281014e206425b41038daa15840b3817b06ea41541d2912d2056040c0be811f25a206041f5812c83db413c79886e71ecd07ae00e839528ea07a68a081d2803b02ec00e8054828f086c020809d0daa51d41908029072a051a00fc01f0149079e7ac81c71e71) (ReplayFast.packedGroup 6 0x1254007401f800200140058019001a081c1028443003e1b5427d8001001a00140058443040a081c00c801f00021b542b0800b0285007e0009093064e13ac1c0854b29660004007856109be140404a800904b6068c0434019a126000a008d093001a0814221838104be0d1c1a9826d002900368498003001a002c00c400d8002424c0058327003e096400886190046003497640118002002c00f8023212613ac193801504b20044129800502d605642a192c10ac2429c246812505461a5401c40238002141c849800b064e13ac00f838104be016c033401f8002424c00b801f0a0e026a00fc001002e141c0008443002e424c1c0825f0a96548c04a82a3053e01a480c800d0016424c25384eb064e016433b90310012026200bd30d00010056000838125cd00360009093000a003400a801d002e520c0809332803b13ec0004017818e0056000909300160c9c2758003258a0014007c0310daa05643678ef7049a0b24058400d8002424c00583270702152c0078015001a094c887901904fa02ba006c0010a0e424c001800d025d0056000800f2126002c19384eb000a004c06784ab078217bc3698c07222a50d405940138062056436a81b0801f00042a590c30002141c000909300160c9c27592c5001a004c007808680270034849832709d617c4043400d80020e0424781108017000472180bf20b24a94849832f00020014952810b072a51d4006909300060594454846300260294581800b15d9004e000854b033a158424680150a6d0036000802b20b2424c1948395204a000472180c1017e41641ca92a521260e0412f8033004632442c940098c46004430d400180aa000499180090002037ca6b94b10a9e47cca6b84c903f6425c31681cf04e90026001928700ca037c013848d0012000406f856729ae123c03083ef001a03e41e8806b0c590036000854f23e6042c00480df07de159c33d800d0026139c25384fd02f200943af8603103a005c36486b90de1005e0ae84e524be18b2000c001003a02ec19340018032007c02a809300da010404480010972015c22394ad043e4cca000c019003e0104044800100aa007400b8003012600c409f8ee702ae4ccca56404181263c9c0e1815e8003024c0008f27002e070c0a940018032085400f801d0006024c004867b0c323c9c7958041006213bc7948429085e3c9479185dd039a16c40e890710001010600480190c32015405d809309fa18943cb81cf09b210d4086912a803f007405d8093003e0cb4020401f803a02ec0018093008e01fc00f4047803a02ec004867b0c32540c0238d85015201740044047864e096a00fc3271c59005e00e80bb0126002433d800d064e1bfc00b80d48013011c397872700120152009c02b0992004c00f80f702b206e436a80791df5004e009932309fa0362009d323005601ec02380770026000c03f94ff07ca159c1bb84c922364b44a1a8115023101ee01580772646000c03e807f29fe186408d402b83b201fc283930c80170dac35c800a80274ccc2a8837700121c4c37f919b0172011a004c009012e424c03d40098e461c84264802b06ee025c05d80132666424c004813b01be018c037814b2666159c24681cf02ba03ec04240978056154404b402b8e461c8407f809d057600aa04ec09d0ca61c8c39080ff058e0aec391837702de0e54344908d02ca097c12b87650236008e221820500450276391872101fe0b0c09940658622009a026c065009902667e28fb103223eda01ccfb700723ec204bc37727ed022e7c380111f05021606684a7019d01462e6814c809b151c04a85a309f61132025c1bf014d004602580111035012e0088615008d00462e080971eb6025c2e385c50b82185404c80110e5205d40db80c9009a075c5d240118096170430a85c3012e02642e3801104ba0ddc1ba83730116014404e804d01c22f1c35c812a80a3012c1ba83770191012e2e085c70022185404c85c303c61ca4957804b0c2a17042e180970132078c00885c700a2032404e40518b82170c30a80970132078c39485c71e0a0214008858f0b1a09cc02883a501160e5488680bd0cca030c5c840bda0220b747df409d8e523c147568e9b05ba027404540998b86170439381350e5d022e394880f02d902160428011012e3c9a042c6150b8617042e3809700223c140288c1305ba3d7a028c0d708d2408c394403580a239aa00dc0bd1c8900461238251012e171c2e285c10c2e08547828037010a006c06288670ef240cc04580991cba39140089293192e060c1458e1f006a143c00b92a88133085430b85c5012e094412385c71e0a006c01b85c1018a219c3bc9033011600d400e80d881173e748ba8fc88037021400d85c7012e3c1412885c50b86085441080991ca63f6c770808b1df1026604288210022185c09b80d88023021400d85c7012e09442e280371e0a17042e182151cd239b47108e2710ce09bc17080fd0efe07743aa801101ca045a042c5c7012e09442e280371e0a091c2e086150c2e16442d582150132032c0428e6910ce1e043d783cf002203fc3408e6b08ce18b2042c0cb013202147d28ffd10ce1de481983cd1ffe119c76591f70bd2418480040cb81323f5c7298f9d10ce1de481983cd1fb2119c0758ec2813302647e98e53034e3f2204cc099010a06547f540999cba)) (q (ReplayFast.packedGroup 5 0x33404593930012188c2f9826b0b2e16e410a87090092005c3c390a5006e0144a814017803600d406983cd1ca5004e02e8007026e00742d1400d80ba007434b800d004a003c00385a321e50036007800700ba1344039800d23ba43ca006c05d000e01cc01190af26fe003c26885ff0fea1a5c00f8053029e003401e82291865001e00b80070d261a5c02e802500260074408878d05460d7a009c14100ba004c00386970c5e013c00b802501a2001c34b801700ba00940378141002618bc027821b08ca47540b44017a3860f74a81400780ba001c02b83dd0096005c7754057800e015c9c9802480af001c02b846f0116009202bc00700ba015c31180cd026e026a02bc05d00ae09f40f09503026e548a02bc00700ae1c3c2dc80090049015e135821500ae01740098063232e149c051800700620094855808b226654dc13f405780ba012c0038031237203342e080090be619542eb8e2300361c2402480370ef240cc1004037806e099c7824017815638cc79c84a71da6058c02c4007800e012c2dc85f10bf618bc02b400780ba00c40098141000e196c387801680af028419d8f58802f196c00b819d20320efc9fc808f2345005e025800901923d64744810f01c2312a003c05d026e012c003826b00120174317872901b6005c03080e91e0a015c01f406181423d642d78017102203a478b81711c65005e26782b908e9001e030805d003a005c2cf800904360fc4368800721e61b3c006406180ba007407440338066009c226405d804e006202dc28303ae09c45d2404d8066002407d81ae801f00ac0074001809a000202cc09100010086010800080af068c000405590360002023d2fb000101068a080008073197c00040338ac20002018c57b000100ae2b18000804f151c00040238e3e000200fc7250001005e3918000802b161400040138afa0002008c5490001003e44b8000801b00340078e6f037639ca007c1c7037a401a006cfe91cb606147ee400b8a0e0002002c00500020e042a58061221d00160009093002a002c007800d00be0c8c03a8011000a000c00984a70a0e04ba008c0010702152c80c8001001a004403a8071091a0472008c00102460bd2007c00d0702097c0ce800f0ff21bec358835b05320a5c00b8cfd08dd003e000800f001a08148498381000a152c00890190002158484b90b08023000427d800f80021da4000800d001e1b54002909302b208141c0854b0396004400cd0c3000100460088207045a4eec121808304561a72008c49705a61ad42548108801f000400682050886002c849838104be00140ce84eb064e004400c801f0a5a14bc1ad8297015a) (q (ReplayFast.packedGroup 4 0x4c015807f034a0584719843b006900ee00180411912086c02a4037821e06fc7ac403580563a22008c0110029007e01b82c90069006e00f801a8057007c02540018056000201cc01f052100de00f8128806b007c0aa4033803e03ea018c01f05dd009600f8b0c8047007c62540218e52007e023804103a5006e246801d02c201fc0e0810f001e013473840098012017200cc6cf15f9005e010803b077a548c8f2400f803a00ca001c00f000500560058018802700ac01c400d802600340cd81851e99004e7a480431eb1002609b801d00160024009802900fe020436789e68027007436a4009826e002c04d80131c5e002402a801f1c66188c0464009801604dc04d8013005638bc00b92870012188c00a4017865a017c7164009826e002c04d80131c5e002400ace37037600fa004c1370016026c7198013026e002c04d801d004e002400a880d0be21a5c40c86210b8e016a009c00b026e000c03f8499094e0154018800b0282006c09b809b002e004c0cc8e370292540a00dc027033a44bc2938537008a42f2009c499004e323c71884651c2e01140094017826e002c04d8e32802712640138f8d0a6d003671b81991c61002604f818d037a38c2003c01321e60034003805d0096497c0048821007d0026009800700ba497c006804b21e6) (ReplayFast.packedGroup 3 0x300ba002c00280071026067c0008141004e0024232800d001e01fc0008011007206fc7194011806600a2004c027000a0e5c0b0852d091a00b2003c0130012001a007c027002a002600e81c100fe38d4000c01302c2000400780078bda00ec00c400182c2004c00280010f1d00160048005000e422400f4009802600ac03f800502c2005c7194005802600ec0048025000e28dc00d810f250e2bbc188802f07222b8c00282c315a100261648031000f001c0088020800f008c0df807f1c6605840118009034a10ec01b824f00aa001c01a8283016e02d45d2402180420152011c023016e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29327 : (runProg 6 (evenMask 217) (s29327,get4 s29327 0) p29327).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1.H2 := by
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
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
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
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
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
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
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z936 := (m.sepC 18 (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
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
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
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
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1478 := (m.upC 28 0 [24, 12] (by decide))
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
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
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
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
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
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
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
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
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
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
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
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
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
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3934 := (m.poolC true [35] [16, 32] 0 1 (by decide))
  have Z3938 := (m.poolC true [37] [16, 32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4137 := (m.poolC true [13, 25] [16] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4469 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4477 := (m.poolC true [26, 37] [16] 0 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4480 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6173 := (m.poolC false [9, 15] [12] 0 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6293 := (m.poolC false [15, 17] [12] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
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
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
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
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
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
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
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
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 54, 57] [] 0 0 (by decide))
  intro h8 h16 h24 h27 h60 h63 h64 h80 h88 h91 h102 h103 h104 h106 h124 h127
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u42 := (R u106 Z2136 106)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have good : Claims4 f s29327 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3810,(R Z7801 u104 104),(R u1 Z3 1)⟩,⟨(R Z960 u27 27),(R (R Z4979 u27 27) u91 91),(R Z960 u27 27),(R Z960 u27 27)⟩,⟨Z1825,Z5572,Z1825,Z1825⟩,⟨Z2626,Z6664,Z2626,Z2626⟩⟩,⟨⟨(R u8 Z160 8),Z4138,(R u8 Z160 8),(R u8 Z160 8)⟩,⟨(R Z1143 u88 88),Z5121,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z2047,(R Z5812 u102 102),Z2047,Z2047⟩,⟨(R u24 Z2844 24),(R (R Z6932 u16 16) u80 80),(R u24 Z2844 24),(R u24 Z2844 24)⟩⟩,⟨⟨(R u65 Z434 65),Z4350,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1357,(R (R Z5254 u27 27) u91 91),Z1357,Z1357⟩,⟨Z2273,Z6184,Z2273,Z2273⟩,⟨(R (R Z3179 u61 61) u64 64),(R (R Z7401 u16 16) u80 80),(R (R Z3179 u61 61) u64 64),(R (R Z3179 u61 61) u64 64)⟩⟩,⟨⟨Z600,Z4546,Z600,Z600⟩,⟨(R u93 Z1534 93),Z5408,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R (R Z2483 u80 80) u104 104),Z6408,(R (R Z2483 u80 80) u104 104),(R (R Z2483 u80 80) u104 104)⟩,⟨Z3495,(R (R (R Z7488 u16 16) u64 64) u80 80),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3868,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u24 Z995 24),(R Z5025 u102 102),(R u24 Z995 24),(R u24 Z995 24)⟩,⟨Z1846,(R Z5620 u102 102),Z1846,Z1846⟩,⟨(R Z2678 u124 124),(R Z6756 u104 104),(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨(R u1 Z195 1),Z4183,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1196 u88 88),Z5146,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u106 Z2174 106),Z5996,(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨(R (R Z2891 u88 88) u104 104),(R Z7000 u64 64),(R (R Z2891 u88 88) u104 104),(R (R Z2891 u88 88) u104 104)⟩⟩,⟨⟨Z491,Z4406,Z491,Z491⟩,⟨Z1456,Z5299,Z1456,Z1456⟩,⟨(R u109 Z2316 109),(R Z6264 u104 104),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3305,(R (R (R Z7422 u16 16) u64 64) u80 80),Z3305,Z3305⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4603 u102 102),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1639,(R (R Z5443 u27 27) u91 91),Z1639,Z1639⟩,⟨(R u113 Z2516 113),(R Z6504 u104 104),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3616,Z7591,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4054,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1018,Z5069,Z1018,Z1018⟩,⟨Z1871,(R (R Z5666 u27 27) u91 91),Z1871,Z1871⟩,⟨Z2755,Z6808,Z2755,Z2755⟩⟩,⟨⟨Z290,Z4232,Z290,Z290⟩,⟨(R u24 (R u8 Z1215 8) 24),(R (R Z5196 u27 27) u91 91),(R u24 (R u8 Z1215 8) 24),(R u24 (R u8 Z1215 8) 24)⟩,⟨Z2209,Z6060,Z2209,Z2209⟩,⟨(R u106 Z2989 106),(R Z7120 u104 104),(R u106 Z2989 106),(R u106 Z2989 106)⟩⟩,⟨⟨Z521,Z4454,Z521,Z521⟩,⟨(R u93 Z1486 93),(R Z5331 u102 102),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2337 45),(R (R Z6316 u16 16) u80 80),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3337,(R (R Z7449 u16 16) u80 80),Z3337,Z3337⟩⟩,⟨⟨(R Z773 u80 80),Z4716,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5475 u102 102),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2549 113),Z6552,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3672,(R Z7710 u104 104),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4103,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u93 Z1076 93),(R Z5093 u102 102),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u103 Z2016 103),(R Z5723 u102 102),(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨Z2787,Z6850,Z2787,Z2787⟩⟩,⟨⟨(R u103 Z346 103),Z4292,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1327,(R (R Z5223 u27 27) u91 91),Z1327,Z1327⟩,⟨Z2239,Z6128,Z2239,Z2239⟩,⟨(R u60 Z3056 60),(R Z7249 u104 104),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨Z565,(R (R Z4496 u27 27) u91 91),Z565,Z565⟩,⟨(R u29 Z1502 29),(R Z5364 u102 102),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2409 109),(R (R (R Z6346 u16 16) u64 64) u80 80),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3451,(R (R (R Z7466 u16 16) u80 80) u104 104),Z3451,Z3451⟩⟩,⟨⟨Z921,(R (R Z4940 u27 27) u91 91),Z921,Z921⟩,⟨Z1789,(R (R (R Z5523 u27 27) u91 91) u102 102),Z1789,Z1789⟩,⟨(R u49 Z2586 49),(R Z6604 u104 104),(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3741,Z7748,Z3741,Z3741⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3820,(R (R Z7807 u64 64) u104 104),(R u65 Z20 65)⟩,⟨Z981,(R (R Z4992 u27 27) u91 91),Z981,Z981⟩,⟨Z1829,Z5579,Z1829,Z1829⟩,⟨(R u60 Z2648 60),Z6680,(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨Z177,Z4146,Z177,Z177⟩,⟨(R Z1147 u88 88),(R (R Z5127 u27 27) u91 91),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R Z2051 u39 39),Z5864,(R Z2051 u39 39),(R Z2051 u39 39)⟩,⟨Z2852,(R (R (R Z6938 u16 16) u80 80) u104 104),Z2852,Z2852⟩⟩,⟨⟨Z455,Z4362,Z455,Z455⟩,⟨Z1425,Z5262,Z1425,Z1425⟩,⟨(R u106 Z2281 106),(R Z6202 u104 104),(R u106 Z2281 106),(R u106 Z2281 106)⟩,⟨Z3195,(R (R Z7405 u16 16) u80 80),Z3195,Z3195⟩⟩,⟨⟨Z607,(R Z4555 u102 102),Z607,Z607⟩,⟨(R u29 Z1555 29),(R Z5422 u102 102),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R (R Z2487 u80 80) u104 104),(R Z6418 u104 104),(R (R Z2487 u80 80) u104 104),(R (R Z2487 u80 80) u104 104)⟩,⟨Z3503,Z7498,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3877,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z999,Z5045,Z999,Z999⟩,⟨Z1853,Z5639,Z1853,Z1853⟩,⟨(R u113 Z2708 113),(R (R Z6779 u16 16) u80 80),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u65 Z232 65),Z4200,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1200,(R Z5159 u102 102),Z1200,Z1200⟩,⟨(R u106 Z2178 106),Z6008,(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R u113 Z2921 113),(R Z7011 u104 104),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z497,(R (R Z4422 u27 27) u91 91),Z497,Z497⟩,⟨(R (R Z1463 u91 91) u124 124),Z5314,(R (R Z1463 u91 91) u124 124),(R (R Z1463 u91 91) u124 124)⟩,⟨(R u109 Z2320 109),(R (R Z6293 u16 16) u80 80),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R (R Z3312 u124 124) u127 127),(R (R Z7437 u16 16) u80 80),(R (R Z3312 u124 124) u127 127),(R (R Z3312 u124 124) u127 127)⟩⟩,⟨⟨(R Z695 u16 16),(R Z4614 u102 102),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R Z1655 u80 80),(R (R Z5449 u27 27) u91 91),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2521 113),Z6520,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3632,(R Z7607 u104 104),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4064,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1025,Z5075,Z1025,Z1025⟩,⟨Z1934,(R (R (R Z5675 u27 27) u91 91) u102 102),Z1934,Z1934⟩,⟨Z2764,Z6829,Z2764,Z2764⟩⟩,⟨⟨(R (R Z297 u72 72) u102 102),Z4240,(R (R Z297 u72 72) u102 102),(R (R Z297 u72 72) u102 102)⟩,⟨(R u24 (R u8 Z1221 8) 24),Z5206,(R u24 (R u8 Z1221 8) 24),(R u24 (R u8 Z1221 8) 24)⟩,⟨Z2215,(R Z6072 u104 104),Z2215,Z2215⟩,⟨Z2999,Z7139,Z2999,Z2999⟩⟩,⟨⟨Z542,(R (R Z4470 u27 27) u91 91),Z542,Z542⟩,⟨(R u93 Z1490 93),Z5338,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2358 109),(R (R Z6321 u16 16) u80 80),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3357,(R (R (R Z7453 u16 16) u80 80) u104 104),Z3357,Z3357⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4915,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1734 u42 42),Z5494,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u113 Z2553 113),(R Z6568 u64 64),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3703,(R Z7733 u104 104),Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4114,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1091,Z5100,Z1091,Z1091⟩,⟨(R u103 Z2023 103),Z5743,(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨(R Z2810 u39 39),(R Z6858 u104 104),(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨(R u8 Z357 8),Z4314,(R u8 Z357 8),(R u8 Z357 8)⟩,⟨Z1336,Z5230,Z1336,Z1336⟩,⟨(R u60 Z2248 60),(R Z6138 u104 104),(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨(R u60 Z3066 60),(R (R Z7298 u16 16) u80 80),(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨Z573,(R (R Z4508 u27 27) u91 91),Z573,Z573⟩,⟨(R u29 Z1506 29),(R Z5373 u102 102),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2421 109),Z6360,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3456,(R (R Z7472 u16 16) u80 80),Z3456,Z3456⟩⟩,⟨⟨Z926,Z4952,Z926,Z926⟩,⟨Z1799,(R (R Z5530 u27 27) u91 91),Z1799,Z1799⟩,⟨(R u49 Z2590 49),(R Z6616 u104 104),(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3760,Z7757,Z3760,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3830,(R Z7812 u104 104),(R u65 Z24 65)⟩,⟨(R Z986 u91 91),(R (R Z4998 u27 27) u91 91),(R Z986 u91 91),(R Z986 u91 91)⟩,⟨Z1833,(R (R Z5593 u27 27) u91 91),Z1833,Z1833⟩,⟨Z2664,Z6704,Z2664,Z2664⟩⟩,⟨⟨Z187,Z4152,Z187,Z187⟩,⟨(R u24 Z1158 24),(R (R Z5133 u27 27) u91 91),(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R u109 (R u106 Z2116 106) 109),(R (R Z5972 u16 16) u80 80),(R u109 (R u106 Z2116 106) 109),(R u109 (R u106 Z2116 106) 109)⟩,⟨Z2867,(R (R Z6943 u16 16) u80 80),Z2867,Z2867⟩⟩,⟨⟨Z476,(R (R Z4374 u27 27) u91 91),Z476,Z476⟩,⟨(R u60 Z1429 60),(R Z5268 u102 102),(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u45 Z2297 45),Z6216,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3206,(R (R (R Z7410 u16 16) u64 64) u80 80),Z3206,Z3206⟩⟩,⟨⟨(R Z614 u80 80),Z4574,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u63 (R u29 Z1568 29) 63),Z5429,(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u113 Z2508 113),Z6432,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3545,Z7524,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3881,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1003,Z5059,Z1003,Z1003⟩,⟨Z1860,Z5648,Z1860,Z1860⟩,⟨Z2736,(R (R Z6784 u16 16) u80 80),Z2736,Z2736⟩⟩,⟨⟨(R u8 Z249 8),(R (R Z4207 u27 27) u91 91),(R u8 Z249 8),(R u8 Z249 8)⟩,⟨(R u24 Z1205 24),Z5178,(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨(R u106 Z2185 106),Z6024,(R u106 Z2185 106),(R u106 Z2185 106)⟩,⟨(R u113 Z2934 113),(R (R Z7069 u16 16) u80 80),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u106 Z501 106),Z4430,(R u106 Z501 106),(R u106 Z501 106)⟩,⟨(R u29 Z1471 29),(R Z5318 u102 102),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u109 Z2324 109),(R (R Z6300 u16 16) u80 80),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R Z3316 u124 124),(R (R Z7441 u16 16) u80 80),(R Z3316 u124 124),(R Z3316 u124 124)⟩⟩,⟨⟨(R Z721 u80 80),Z4687,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨Z1659,(R Z5455 u102 102),Z1659,Z1659⟩,⟨(R u49 Z2525 49),Z6534,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3641,(R Z7696 u64 64),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4079,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1035,(R Z5079 u102 102),Z1035,Z1035⟩,⟨Z1943,(R (R Z5694 u27 27) u91 91),Z1943,Z1943⟩,⟨Z2775,Z6839,Z2775,Z2775⟩⟩,⟨⟨(R u8 Z308 8),Z4256,(R u8 Z308 8),(R u8 Z308 8)⟩,⟨(R u93 Z1287 93),Z5211,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2224,Z6088,Z2224,Z2224⟩,⟨(R (R Z3046 u124 124) u127 127),(R (R Z7188 u16 16) u80 80),(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨Z551,(R (R (R Z4477 u27 27) u91 91) u102 102),Z551,Z551⟩,⟨(R u93 Z1494 93),(R (R Z5352 u27 27) u91 91),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2365 109),(R (R Z6328 u16 16) u80 80),(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3412,(R (R Z7457 u16 16) u80 80),Z3412,Z3412⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4924,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u106 Z1752 106),Z5501,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u113 Z2557 113),Z6580,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3722,(R Z7740 u64 64),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4124,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u24 Z1111 24),(R Z5106 u102 102),(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨(R (R u103 Z2027 103) u104 104),(R Z5759 u102 102),(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,⟨Z2820,Z6863,Z2820,Z2820⟩⟩,⟨⟨(R u24 (R u8 Z365 8) 24),Z4326,(R u24 (R u8 Z365 8) 24),(R u24 (R u8 Z365 8) 24)⟩,⟨Z1345,Z5237,Z1345,Z1345⟩,⟨(R u60 Z2259 60),Z6152,(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨(R (R u60 Z3073 60) u64 64),Z7323,(R (R u60 Z3073 60) u64 64),(R (R u60 Z3073 60) u64 64)⟩⟩,⟨⟨Z585,(R Z4519 u102 102),Z585,Z585⟩,⟨(R u29 Z1510 29),Z5380,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R Z2457 u16 16),Z6368,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3463,(R (R (R Z7478 u16 16) u64 64) u80 80),Z3463,Z3463⟩⟩,⟨⟨Z932,Z4962,Z932,Z932⟩,⟨Z1815,Z5537,Z1815,Z1815⟩,⟨(R u113 Z2604 113),(R (R Z6628 u64 64) u104 104),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3764,(R Z7772 u104 104),Z3764,Z3764⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3860,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z991,(R Z5012 u102 102),Z991,Z991⟩,⟨Z1837,Z5602,Z1837,Z1837⟩,⟨Z2673,(R Z6723 u104 104),Z2673,Z2673⟩⟩,⟨⟨Z191,Z4167,Z191,Z191⟩,⟨Z1192,(R Z5139 u102 102),Z1192,Z1192⟩,⟨(R u106 Z2164 106),Z5980,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R Z2887 u104 104),(R Z6963 u104 104),(R Z2887 u104 104),(R Z2887 u104 104)⟩⟩,⟨⟨(R Z485 u42 42),Z4380,(R Z485 u42 42),(R Z485 u42 42)⟩,⟨(R u60 Z1433 60),(R Z5280 u102 102),(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨(R (R u45 Z2312 45) u61 61),Z6240,(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R Z7416 u16 16) u80 80),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4584,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1593 93),Z5437,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2512 113),(R Z6448 u64 64),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3591,(R Z7565 u64 64),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3886,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u24 Z1007 24),Z5063,(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨(R Z1867 u104 104),(R (R Z5658 u27 27) u91 91),(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨Z2749,(R (R Z6791 u16 16) u80 80),Z2749,Z2749⟩⟩,⟨⟨(R u8 Z263 8),Z4216,(R u8 Z263 8),(R u8 Z263 8)⟩,⟨(R u24 Z1210 24),Z5185,(R u24 Z1210 24),(R u24 Z1210 24)⟩,⟨Z2189,(R (R Z6042 u16 16) u80 80),Z2189,Z2189⟩,⟨(R u60 Z2959 60),(R (R Z7079 u16 16) u80 80),(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨(R u106 Z505 106),(R Z4436 u102 102),(R u106 Z505 106),(R u106 Z505 106)⟩,⟨(R u29 Z1478 29),Z5327,(R u29 Z1478 29),(R u29 Z1478 29)⟩,⟨Z2329,(R (R Z6310 u16 16) u80 80),Z2329,Z2329⟩,⟨Z3320,(R (R (R Z7445 u16 16) u80 80) u104 104),Z3320,Z3320⟩⟩,⟨⟨(R Z747 u16 16),Z4703,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5462,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2529 49),Z6541,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3649,(R Z7705 u104 104),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4087 u102 102),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z1040 u88 88),Z5088,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1948,(R Z5708 u102 102),Z1948,Z1948⟩,⟨(R Z2783 u102 102),Z6845,(R Z2783 u102 102),(R Z2783 u102 102)⟩⟩,⟨⟨(R u103 Z342 103),Z4276,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1315,Z5217,Z1315,Z1315⟩,⟨Z2235,Z6108,Z2235,Z2235⟩,⟨(R (R (R Z3050 u91 91) u124 124) u127 127),(R (R Z7197 u16 16) u80 80),(R (R (R Z3050 u91 91) u124 124) u127 127),(R (R (R Z3050 u91 91) u124 124) u127 127)⟩⟩,⟨⟨(R Z561 u91 91),(R (R Z4491 u27 27) u91 91),(R Z561 u91 91),(R Z561 u91 91)⟩,⟨(R u93 Z1498 93),(R (R Z5358 u27 27) u91 91),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 Z2386 45),(R (R Z6336 u16 16) u80 80),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3424,(R (R (R Z7462 u16 16) u80 80) u104 104),Z3424,Z3424⟩⟩,⟨⟨Z906,Z4932,Z906,Z906⟩,⟨Z1765,Z5515,Z1765,Z1765⟩,⟨(R u49 Z2576 49),Z6592,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3733,(R Z7744 u104 104),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u8 Z148 8),Z4134,(R u8 Z148 8),(R u8 Z148 8)⟩,⟨Z1128,Z5113,Z1128,Z1128⟩,⟨(R u8 Z2043 8),(R Z5803 u102 102),(R u8 Z2043 8),(R u8 Z2043 8)⟩,⟨(R Z2835 u127 127),Z6894,(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩,⟨⟨(R (R u8 Z375 8) u16 16),Z4332,(R (R u8 Z375 8) u16 16),(R (R u8 Z375 8) u16 16)⟩,⟨Z1353,(R (R Z5247 u27 27) u91 91),Z1353,Z1353⟩,⟨(R Z2264 u42 42),Z6172,(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z7354 u104 104),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R Z591 u16 16),Z4532,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u93 Z1530 93),(R Z5388 u102 102),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R (R Z2461 u16 16) u64 64),Z6388,(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,⟨Z3488,(R (R Z7484 u16 16) u80 80),Z3488,Z3488⟩⟩,⟨⟨Z946,(R Z4970 u102 102),Z946,Z946⟩,⟨Z1821,(R Z5553 u102 102),Z1821,Z1821⟩,⟨(R u113 Z2614 113),Z6644,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3774,(R Z7781 u64 64),Z3774,Z3774⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3813,(R (R Z7802 u64 64) u104 104),(R u1 Z5 1)⟩,⟨(R Z962 u27 27),Z4980,(R Z962 u27 27),(R Z962 u27 27)⟩,⟨Z1826,Z5573,Z1826,Z1826⟩,⟨Z2628,Z6668,Z2628,Z2628⟩⟩,⟨⟨Z165,(R (R Z4142 u27 27) u91 91),Z165,Z165⟩,⟨(R Z1144 u88 88),Z5122,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u8 Z2048 8),Z5853,(R u8 Z2048 8),(R u8 Z2048 8)⟩,⟨Z2846,(R (R Z6933 u16 16) u80 80),Z2846,Z2846⟩⟩,⟨⟨(R u65 Z440 65),Z4351,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1358,(R (R Z5256 u27 27) u91 91),Z1358,Z1358⟩,⟨Z2275,Z6192,Z2275,Z2275⟩,⟨(R (R Z3180 u61 61) u64 64),(R (R Z7402 u16 16) u80 80),(R (R Z3180 u61 61) u64 64),(R (R Z3180 u61 61) u64 64)⟩⟩,⟨⟨Z601,Z4547,Z601,Z601⟩,⟨(R u93 Z1535 93),Z5418,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R Z2484 u80 80),Z6412,(R Z2484 u80 80),(R Z2484 u80 80)⟩,⟨Z3496,Z7490,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3873,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u24 Z996 24),(R Z5027 u102 102),(R u24 Z996 24),(R u24 Z996 24)⟩,⟨Z1847,(R Z5621 u102 102),Z1847,Z1847⟩,⟨(R Z2679 u124 124),Z6766,(R Z2679 u124 124),(R Z2679 u124 124)⟩⟩,⟨⟨(R u65 Z221 65),Z4184,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1197 u88 88),(R Z5148 u102 102),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u106 Z2175 106),(R Z5998 u104 104),(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨(R (R Z2892 u88 88) u104 104),(R Z7001 u104 104),(R (R Z2892 u88 88) u104 104),(R (R Z2892 u88 88) u104 104)⟩⟩,⟨⟨(R u106 Z492 106),Z4408,(R u106 Z492 106),(R u106 Z492 106)⟩,⟨(R Z1460 u91 91),Z5301,(R Z1460 u91 91),(R Z1460 u91 91)⟩,⟨(R u109 Z2317 109),Z6272,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3306,(R (R Z7434 u16 16) u80 80),Z3306,Z3306⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4604 u102 102),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1645,(R (R Z5444 u27 27) u91 91),Z1645,Z1645⟩,⟨(R u113 Z2517 113),Z6508,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3618,(R Z7597 u104 104),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4055,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1019,Z5071,Z1019,Z1019⟩,⟨(R Z1894 u39 39),(R (R Z5667 u27 27) u91 91),(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨Z2756,Z6809,Z2756,Z2756⟩⟩,⟨⟨(R Z294 u72 72),Z4234,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R u24 (R u8 Z1217 8) 24),Z5197,(R u24 (R u8 Z1217 8) 24),(R u24 (R u8 Z1217 8) 24)⟩,⟨Z2210,Z6062,Z2210,Z2210⟩,⟨(R u106 Z2991 106),(R Z7129 u104 104),(R u106 Z2991 106),(R u106 Z2991 106)⟩⟩,⟨⟨Z534,Z4462,Z534,Z534⟩,⟨(R u93 Z1487 93),Z5334,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2338 45),(R (R (R Z6317 u16 16) u80 80) u104 104),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3339,(R (R Z7450 u16 16) u80 80),Z3339,Z3339⟩⟩,⟨⟨(R Z774 u80 80),Z4904,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1712,(R Z5476 u102 102),Z1712,Z1712⟩,⟨(R u113 Z2550 113),Z6556,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3675,Z7716,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4104,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u93 Z1077 93),Z5096,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u103 Z2019 103),Z5738,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨(R u63 Z2789 63),Z6853,(R u63 Z2789 63),(R u63 Z2789 63)⟩⟩,⟨⟨(R Z347 u72 72),Z4300,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1328,Z5224,Z1328,Z1328⟩,⟨Z2240,Z6130,Z2240,Z2240⟩,⟨(R u60 Z3060 60),(R (R Z7271 u64 64) u104 104),(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨Z567,(R (R Z4498 u27 27) u91 91),Z567,Z567⟩,⟨(R u29 Z1503 29),Z5367,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 (R u103 Z2410 103) 109),(R (R (R Z6348 u16 16) u64 64) u80 80),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨Z3452,(R (R (R (R Z7467 u16 16) u64 64) u80 80) u104 104),Z3452,Z3452⟩⟩,⟨⟨Z922,Z4941,Z922,Z922⟩,⟨(R Z1791 u39 39),(R (R Z5526 u27 27) u91 91),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u49 Z2587 49),(R Z6608 u104 104),(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3756,Z7749,Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3821,(R Z7808 u104 104),(R u65 Z21 65)⟩,⟨(R Z983 u91 91),(R (R (R Z4993 u27 27) u91 91) u102 102),(R Z983 u91 91),(R Z983 u91 91)⟩,⟨Z1830,Z5582,Z1830,Z1830⟩,⟨Z2651,(R Z6688 u64 64),Z2651,Z2651⟩⟩,⟨⟨Z181,Z4147,Z181,Z181⟩,⟨Z1148,(R (R Z5128 u27 27) u91 91),Z1148,Z1148⟩,⟨(R Z2107 u42 42),Z5956,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u24 Z2853 24),(R (R Z6939 u16 16) u80 80),(R u24 Z2853 24),(R u24 Z2853 24)⟩⟩,⟨⟨Z459,Z4363,Z459,Z459⟩,⟨(R u60 Z1426 60),Z5263,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u106 Z2283 106),(R Z6204 u104 104),(R u106 Z2283 106),(R u106 Z2283 106)⟩,⟨Z3196,(R (R Z7406 u16 16) u80 80),Z3196,Z3196⟩⟩,⟨⟨Z611,(R Z4556 u102 102),Z611,Z611⟩,⟨(R u29 Z1556 29),Z5425,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 Z2505 49),(R Z6420 u104 104),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3505,(R Z7500 u64 64),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3878,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u24 Z1000 24),Z5047,(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨Z1854,Z5641,Z1854,Z1854⟩,⟨(R u113 Z2713 113),(R (R Z6780 u16 16) u80 80),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u65 Z233 65),Z4203,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u24 Z1202 24),(R Z5160 u102 102),(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨(R u106 Z2182 106),Z6012,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u113 Z2927 113),(R Z7012 u104 104),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u106 Z498 106),(R (R Z4424 u27 27) u91 91),(R u106 Z498 106),(R u106 Z498 106)⟩,⟨(R (R Z1464 u91 91) u124 124),(R (R Z5315 u27 27) u91 91),(R (R Z1464 u91 91) u124 124),(R (R Z1464 u91 91) u124 124)⟩,⟨(R u109 Z2321 109),(R (R Z6294 u16 16) u80 80),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R (R Z3313 u124 124) u127 127),(R (R Z7438 u16 16) u80 80),(R (R Z3313 u124 124) u127 127),(R (R Z3313 u124 124) u127 127)⟩⟩,⟨⟨(R Z718 u80 80),(R Z4615 u102 102),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R (R Z1656 u80 80) u88 88),(R (R Z5450 u27 27) u91 91),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨Z2522,Z6524,Z2522,Z2522⟩,⟨Z3633,Z7612,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4070,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1029,(R (R Z5076 u27 27) u91 91),Z1029,Z1029⟩,⟨Z1936,(R (R (R Z5676 u27 27) u91 91) u102 102),Z1936,Z1936⟩,⟨Z2769,(R Z6831 u104 104),Z2769,Z2769⟩⟩,⟨⟨(R Z298 u102 102),Z4247,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R u24 Z1223 24),Z5208,(R u24 Z1223 24),(R u24 Z1223 24)⟩,⟨Z2217,Z6076,Z2217,Z2217⟩,⟨(R u63 (R u60 Z3000 60) 63),(R Z7145 u104 104),(R u63 (R u60 Z3000 60) 63),(R u63 (R u60 Z3000 60) 63)⟩⟩,⟨⟨Z543,(R (R Z4471 u27 27) u91 91),Z543,Z543⟩,⟨(R u93 Z1491 93),(R (R Z5340 u27 27) u91 91),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2359 109),(R (R Z6322 u16 16) u80 80),(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3359,(R (R Z7454 u16 16) u80 80),Z3359,Z3359⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4917,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1735,Z5495,Z1735,Z1735⟩,⟨(R u113 Z2554 113),(R Z6570 u104 104),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3716,Z7734,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4115,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1095,(R (R Z5103 u27 27) u91 91),Z1095,Z1095⟩,⟨(R (R u103 Z2024 103) u104 104),Z5745,(R (R u103 Z2024 103) u104 104),(R (R u103 Z2024 103) u104 104)⟩,⟨(R u103 Z2816 103),(R Z6859 u104 104),(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨(R u24 (R u8 Z359 8) 24),Z4318,(R u24 (R u8 Z359 8) 24),(R u24 (R u8 Z359 8) 24)⟩,⟨Z1337,Z5231,Z1337,Z1337⟩,⟨(R u60 Z2250 60),(R Z6140 u104 104),(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨(R u60 Z3067 60),(R (R (R Z7299 u16 16) u80 80) u104 104),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨Z574,Z4515,Z574,Z574⟩,⟨(R u29 Z1507 29),Z5376,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 (R u103 Z2423 103) 109),Z6362,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨Z3458,(R (R (R Z7473 u16 16) u64 64) u80 80),Z3458,Z3458⟩⟩,⟨⟨Z927,(R (R Z4954 u27 27) u91 91),Z927,Z927⟩,⟨Z1800,Z5532,Z1800,Z1800⟩,⟨(R u49 Z2591 49),(R Z6620 u104 104),(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3761,(R Z7769 u104 104),Z3761,Z3761⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3854,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z988 u91 91),(R (R Z5000 u27 27) u91 91),(R Z988 u91 91),(R Z988 u91 91)⟩,⟨Z1834,(R (R Z5594 u27 27) u91 91),Z1834,Z1834⟩,⟨Z2666,(R Z6708 u64 64),Z2666,Z2666⟩⟩,⟨⟨(R Z188 u72 72),(R Z4154 u102 102),(R Z188 u72 72),(R Z188 u72 72)⟩,⟨Z1167,(R (R Z5134 u27 27) u91 91),Z1167,Z1167⟩,⟨(R u109 Z2121 109),Z5974,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2868,(R (R Z6944 u16 16) u80 80),Z2868,Z2868⟩⟩,⟨⟨(R Z482 u42 42),(R (R Z4375 u27 27) u91 91),(R Z482 u42 42),(R Z482 u42 42)⟩,⟨Z1430,Z5273,Z1430,Z1430⟩,⟨(R u45 Z2298 45),Z6224,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3207,(R (R Z7412 u16 16) u80 80),Z3207,Z3207⟩⟩,⟨⟨Z615,Z4576,Z615,Z615⟩,⟨(R u63 (R u29 Z1569 29) 63),(R (R Z5431 u27 27) u91 91),(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R u113 Z2509 113),Z6436,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3546,Z7525,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3882,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1004,Z5060,Z1004,Z1004⟩,⟨Z1864,(R (R Z5653 u27 27) u91 91),Z1864,Z1864⟩,⟨Z2742,(R (R (R Z6785 u16 16) u80 80) u104 104),Z2742,Z2742⟩⟩,⟨⟨Z256,(R (R Z4208 u27 27) u91 91),Z256,Z256⟩,⟨(R u24 Z1206 24),Z5179,(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨(R u106 Z2186 106),(R Z6026 u64 64),(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨(R u113 Z2939 113),(R (R Z7071 u16 16) u80 80),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z502,Z4432,Z502,Z502⟩,⟨(R u29 Z1473 29),Z5321,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2325 109),(R (R Z6306 u16 16) u80 80),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3317,(R (R Z7442 u16 16) u80 80),Z3317,Z3317⟩⟩,⟨⟨Z722,Z4688,Z722,Z722⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5458,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2526 49),Z6536,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3642,Z7698,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4080,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1036 u88 88),Z5083,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1945,(R (R Z5696 u27 27) u91 91),Z1945,Z1945⟩,⟨Z2778,(R Z6840 u104 104),Z2778,Z2778⟩⟩,⟨⟨Z314,Z4258,Z314,Z314⟩,⟨(R u93 Z1299 93),Z5212,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2225,Z6092,Z2225,Z2225⟩,⟨(R (R (R Z3047 u91 91) u124 124) u127 127),(R (R (R Z7194 u16 16) u80 80) u104 104),(R (R (R Z3047 u91 91) u124 124) u127 127),(R (R (R Z3047 u91 91) u124 124) u127 127)⟩⟩,⟨⟨Z556,(R (R (R Z4479 u27 27) u91 91) u102 102),Z556,Z556⟩,⟨(R u93 Z1495 93),(R (R Z5353 u27 27) u91 91),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨Z2382,(R (R Z6330 u16 16) u80 80),Z2382,Z2382⟩,⟨Z3413,(R (R Z7459 u16 16) u80 80),Z3413,Z3413⟩⟩,⟨⟨Z883,(R (R Z4925 u27 27) u91 91),Z883,Z883⟩,⟨(R u106 Z1753 106),(R (R Z5509 u27 27) u91 91),(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u113 Z2558 113),Z6584,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3724,(R Z7741 u104 104),Z3724,Z3724⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4126,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1114,Z5109,Z1114,Z1114⟩,⟨(R (R u103 Z2028 103) u104 104),Z5775,(R (R u103 Z2028 103) u104 104),(R (R u103 Z2028 103) u104 104)⟩,⟨(R u103 Z2823 103),Z6872,(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨(R u8 Z366 8),Z4327,(R u8 Z366 8),(R u8 Z366 8)⟩,⟨Z1347,(R Z5238 u102 102),Z1347,Z1347⟩,⟨Z2260,Z6160,Z2260,Z2260⟩,⟨(R (R u60 Z3075 60) u64 64),Z7344,(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨(R Z586 u16 16),(R Z4520 u102 102),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u93 Z1527 93),(R Z5384 u102 102),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R (R Z2458 u16 16) u64 64),Z6380,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3464,(R (R Z7480 u16 16) u80 80),Z3464,Z3464⟩⟩,⟨⟨Z933,Z4964,Z933,Z933⟩,⟨Z1818,Z5538,Z1818,Z1818⟩,⟨(R u113 Z2605 113),Z6632,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3765,(R Z7773 u104 104),Z3765,Z3765⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3861,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z992,Z5015,Z992,Z992⟩,⟨Z1838,Z5603,Z1838,Z1838⟩,⟨(R Z2675 u124 124),(R (R Z6733 u16 16) u80 80),(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨(R Z192 u72 72),Z4174,(R Z192 u72 72),(R Z192 u72 72)⟩,⟨Z1193,Z5142,Z1193,Z1193⟩,⟨(R u106 Z2165 106),Z5988,(R u106 Z2165 106),(R u106 Z2165 106)⟩,⟨(R Z2888 u88 88),(R Z6984 u104 104),(R Z2888 u88 88),(R Z2888 u88 88)⟩⟩,⟨⟨Z486,(R Z4386 u102 102),Z486,Z486⟩,⟨Z1450,(R Z5281 u102 102),Z1450,Z1450⟩,⟨(R u109 Z2313 109),Z6256,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R Z7417 u16 16) u80 80),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z4599 u102 102),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1606,Z5438,Z1606,Z1606⟩,⟨(R u113 Z2513 113),Z6496,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3613,Z7582,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3934,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u24 Z1008 24),(R Z5064 u102 102),(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨Z1868,(R (R Z5659 u27 27) u91 91),Z1868,Z1868⟩,⟨Z2750,(R (R (R Z6792 u16 16) u64 64) u80 80),Z2750,Z2750⟩⟩,⟨⟨Z264,(R Z4219 u102 102),Z264,Z264⟩,⟨(R u24 (R u8 Z1211 8) 24),Z5188,(R u24 (R u8 Z1211 8) 24),(R u24 (R u8 Z1211 8) 24)⟩,⟨Z2197,(R (R Z6044 u16 16) u80 80),Z2197,Z2197⟩,⟨(R u106 Z2978 106),(R (R Z7080 u16 16) u80 80),(R u106 Z2978 106),(R u106 Z2978 106)⟩⟩,⟨⟨Z506,Z4447,Z506,Z506⟩,⟨(R (R u29 Z1483 29) u61 61),(R (R Z5328 u27 27) u91 91),(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u45 Z2331 45),(R (R Z6312 u16 16) u80 80),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3323,(R (R Z7446 u16 16) u80 80),Z3323,Z3323⟩⟩,⟨⟨(R Z748 u16 16),Z4704,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5464 u102 102),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2530 49),Z6542,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3651,(R Z7706 u104 104),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4088 u102 102),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z1041 u88 88),Z5089,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1949,Z5711,Z1949,Z1949⟩,⟨(R Z2784 u102 102),Z6846,(R Z2784 u102 102),(R Z2784 u102 102)⟩⟩,⟨⟨Z343,(R Z4277 u102 102),Z343,Z343⟩,⟨Z1321,Z5218,Z1321,Z1321⟩,⟨Z2236,Z6116,Z2236,Z2236⟩,⟨(R (R Z3051 u91 91) u127 127),(R (R Z7199 u16 16) u80 80),(R (R Z3051 u91 91) u127 127),(R (R Z3051 u91 91) u127 127)⟩⟩,⟨⟨(R Z562 u91 91),(R (R Z4492 u27 27) u91 91),(R Z562 u91 91),(R Z562 u91 91)⟩,⟨(R u93 Z1499 93),(R (R Z5359 u27 27) u91 91),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u63 (R u45 Z2394 45) 63),(R (R Z6340 u16 16) u80 80),(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩,⟨Z3427,(R (R (R Z7463 u16 16) u80 80) u104 104),Z3427,Z3427⟩⟩,⟨⟨Z907,Z4933,Z907,Z907⟩,⟨(R Z1786 u39 39),Z5516,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u49 Z2577 49),Z6596,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3735,(R Z7745 u104 104),Z3735,Z3735⟩⟩⟩,⟨⟨⟨Z149,Z4135,Z149,Z149⟩,⟨Z1131,(R (R Z5115 u27 27) u91 91),Z1131,Z1131⟩,⟨Z2044,(R Z5805 u102 102),Z2044,Z2044⟩,⟨Z2840,Z6895,Z2840,Z2840⟩⟩,⟨⟨Z406,(R Z4334 u102 102),Z406,Z406⟩,⟨Z1354,(R (R (R Z5249 u27 27) u91 91) u102 102),Z1354,Z1354⟩,⟨(R u106 Z2269 106),(R (R Z6173 u16 16) u80 80),(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z7375 u104 104),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z593,Z4534,Z593,Z593⟩,⟨(R u93 Z1531 93),Z5403,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨Z2467,Z6392,Z2467,Z2467⟩,⟨Z3489,(R (R (R Z7485 u16 16) u64 64) u80 80),Z3489,Z3489⟩⟩,⟨⟨(R Z957 u27 27),Z4973,(R Z957 u27 27),(R Z957 u27 27)⟩,⟨Z1822,(R Z5554 u102 102),Z1822,Z1822⟩,⟨(R u113 Z2615 113),Z6648,(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3793,(R Z7797 u104 104),Z3793,Z3793⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3816,(R Z7803 u104 104),(R u1 Z18 1)⟩,⟨Z968,Z4985,Z968,Z968⟩,⟨Z1827,Z5575,Z1827,Z1827⟩,⟨(R u60 Z2645 60),(R Z6672 u64 64),(R u60 Z2645 60),(R u60 Z2645 60)⟩⟩,⟨⟨Z175,(R (R Z4143 u27 27) u91 91),Z175,Z175⟩,⟨(R Z1145 u88 88),Z5123,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u8 Z2049 8),Z5855,(R u8 Z2049 8),(R u8 Z2049 8)⟩,⟨(R u24 Z2847 24),(R (R Z6935 u16 16) u80 80),(R u24 Z2847 24),(R u24 Z2847 24)⟩⟩,⟨⟨(R u65 Z446 65),Z4354,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1359,Z5258,Z1359,Z1359⟩,⟨Z2277,Z6196,Z2277,Z2277⟩,⟨(R (R Z3181 u61 61) u64 64),(R (R (R Z7403 u16 16) u80 80) u104 104),(R (R Z3181 u61 61) u64 64),(R (R Z3181 u61 61) u64 64)⟩⟩,⟨⟨Z605,Z4548,Z605,Z605⟩,⟨(R u93 Z1536 93),(R (R Z5419 u27 27) u91 91),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R (R Z2485 u80 80) u104 104),Z6414,(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩,⟨Z3498,Z7494,Z3498,Z3498⟩⟩⟩,⟨⟨⟨Z35,Z3874,Z35,Z35⟩,⟨Z997,Z5042,Z997,Z997⟩,⟨Z1848,(R Z5623 u102 102),Z1848,Z1848⟩,⟨(R Z2680 u124 124),Z6770,(R Z2680 u124 124),(R Z2680 u124 124)⟩⟩,⟨⟨(R u65 Z226 65),Z4195,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1198 u88 88),Z5153,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u106 Z2176 106),(R Z6000 u104 104),(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R u49 Z2895 49),(R Z7009 u104 104),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u106 Z495 106),Z4414,(R u106 Z495 106),(R u106 Z495 106)⟩,⟨(R (R Z1461 u91 91) u124 124),Z5305,(R (R Z1461 u91 91) u124 124),(R (R Z1461 u91 91) u124 124)⟩,⟨(R u109 Z2318 109),Z6280,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3310,(R (R Z7435 u16 16) u80 80),Z3310,Z3310⟩⟩,⟨⟨Z671,(R Z4606 u102 102),Z671,Z671⟩,⟨(R (R Z1653 u80 80) u88 88),(R (R (R Z5445 u27 27) u91 91) u102 102),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u113 Z2518 113),Z6512,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3619,(R Z7605 u104 104),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4056,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1023,Z5073,Z1023,Z1023⟩,⟨(R u109 (R u103 Z1911 103) 109),(R (R Z5670 u27 27) u91 91),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2757,(R Z6810 u104 104),Z2757,Z2757⟩⟩,⟨⟨(R (R Z295 u72 72) u102 102),Z4236,(R (R Z295 u72 72) u102 102),(R (R Z295 u72 72) u102 102)⟩,⟨(R u24 (R u8 Z1218 8) 24),Z5198,(R u24 (R u8 Z1218 8) 24),(R u24 (R u8 Z1218 8) 24)⟩,⟨Z2211,Z6064,Z2211,Z2211⟩,⟨(R u106 Z2992 106),(R Z7137 u104 104),(R u106 Z2992 106),(R u106 Z2992 106)⟩⟩,⟨⟨(R Z536 u27 27),Z4463,(R Z536 u27 27),(R Z536 u27 27)⟩,⟨(R u93 Z1488 93),Z5335,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2339 45),(R (R (R Z6318 u16 16) u80 80) u104 104),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3351,(R (R Z7451 u16 16) u80 80),Z3351,Z3351⟩⟩,⟨⟨Z776,(R (R Z4909 u27 27) u91 91),Z776,Z776⟩,⟨Z1725,(R Z5477 u102 102),Z1725,Z1725⟩,⟨(R u113 Z2551 113),Z6560,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3691,(R Z7722 u64 64),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4106,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u93 Z1082 93),Z5097,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u103 Z2021 103),Z5739,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u63 Z2796 63),(R Z6856 u104 104),(R u63 Z2796 63),(R u63 Z2796 63)⟩⟩,⟨⟨(R u8 Z354 8),Z4306,(R u8 Z354 8),(R u8 Z354 8)⟩,⟨Z1330,(R Z5226 u102 102),Z1330,Z1330⟩,⟨Z2241,Z6132,Z2241,Z2241⟩,⟨(R u60 Z3061 60),(R Z7291 u64 64),(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨Z568,(R (R Z4500 u27 27) u91 91),Z568,Z568⟩,⟨(R u29 Z1504 29),Z5368,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2412 109),Z6350,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3454,(R (R Z7468 u16 16) u80 80),Z3454,Z3454⟩⟩,⟨⟨Z923,Z4942,Z923,Z923⟩,⟨(R u103 Z1796 103),(R (R Z5527 u27 27) u91 91),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u49 Z2588 49),(R Z6612 u104 104),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3758,Z7750,Z3758,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3823,(R Z7809 u104 104),(R u65 Z22 65)⟩,⟨(R Z984 u91 91),(R (R Z4996 u27 27) u91 91),(R Z984 u91 91),(R Z984 u91 91)⟩,⟨Z1831,(R (R Z5587 u27 27) u91 91),Z1831,Z1831⟩,⟨Z2660,Z6692,Z2660,Z2660⟩⟩,⟨⟨Z182,Z4148,Z182,Z182⟩,⟨(R u24 Z1154 24),(R (R (R Z5129 u27 27) u91 91) u102 102),(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨(R u109 (R u106 Z2110 106) 109),Z5964,(R u109 (R u106 Z2110 106) 109),(R u109 (R u106 Z2110 106) 109)⟩,⟨(R u24 Z2856 24),(R (R Z6940 u16 16) u80 80),(R u24 Z2856 24),(R u24 Z2856 24)⟩⟩,⟨⟨Z460,Z4364,Z460,Z460⟩,⟨Z1427,Z5264,Z1427,Z1427⟩,⟨Z2286,Z6208,Z2286,Z2286⟩,⟨Z3198,(R (R Z7408 u16 16) u80 80),Z3198,Z3198⟩⟩,⟨⟨(R Z612 u80 80),Z4568,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u63 (R u29 Z1557 29) 63),Z5426,(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R u113 Z2506 113),Z6424,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3506,Z7516,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3879,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u24 Z1001 24),Z5052,(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨Z1858,Z5643,Z1858,Z1858⟩,⟨Z2731,(R (R Z6782 u16 16) u80 80),Z2731,Z2731⟩⟩,⟨⟨Z244,Z4204,Z244,Z244⟩,⟨(R u24 Z1203 24),(R Z5161 u102 102),(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨(R u106 Z2183 106),Z6016,(R u106 Z2183 106),(R u106 Z2183 106)⟩,⟨(R u113 Z2928 113),(R Z7013 u104 104),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z499,Z4427,Z499,Z499⟩,⟨(R Z1465 u124 124),Z5316,(R Z1465 u124 124),(R Z1465 u124 124)⟩,⟨(R u109 Z2322 109),(R (R Z6296 u16 16) u80 80),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R Z3314 u127 127),(R (R Z7439 u16 16) u80 80),(R Z3314 u127 127),(R Z3314 u127 127)⟩⟩,⟨⟨(R Z719 u80 80),(R Z4616 u102 102),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R (R Z1657 u80 80) u88 88),(R (R Z5452 u27 27) u91 91),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u49 Z2523 49),Z6528,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3635,(R Z7689 u104 104),Z3635,Z3635⟩⟩⟩,⟨⟨⟨Z87,Z4072,Z87,Z87⟩,⟨Z1030,Z5077,Z1030,Z1030⟩,⟨Z1937,(R (R (R Z5678 u27 27) u91 91) u102 102),Z1937,Z1937⟩,⟨Z2771,Z6833,Z2771,Z2771⟩⟩,⟨⟨(R (R Z299 u72 72) u102 102),Z4248,(R (R Z299 u72 72) u102 102),(R (R Z299 u72 72) u102 102)⟩,⟨Z1254,Z5209,Z1254,Z1254⟩,⟨Z2220,Z6080,Z2220,Z2220⟩,⟨(R u63 (R u60 Z3004 60) 63),(R Z7146 u104 104),(R u63 (R u60 Z3004 60) 63),(R u63 (R u60 Z3004 60) 63)⟩⟩,⟨⟨Z545,(R (R Z4472 u27 27) u91 91),Z545,Z545⟩,⟨(R u93 Z1492 93),Z5341,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 (R u106 Z2361 106) 109),(R (R Z6324 u16 16) u80 80),(R u109 (R u106 Z2361 106) 109),(R u109 (R u106 Z2361 106) 109)⟩,⟨Z3395,(R (R Z7455 u16 16) u80 80),Z3395,Z3395⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4922,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1736 u42 42),Z5497,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u113 Z2555 113),(R Z6572 u104 104),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3719,Z7735,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4116,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u24 Z1107 24),Z5104,(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨(R (R u103 Z2025 103) u104 104),(R Z5755 u102 102),(R (R u103 Z2025 103) u104 104),(R (R u103 Z2025 103) u104 104)⟩,⟨Z2817,(R Z6860 u104 104),Z2817,Z2817⟩⟩,⟨⟨(R u8 Z360 8),(R (R Z4322 u27 27) u91 91),(R u8 Z360 8),(R u8 Z360 8)⟩,⟨Z1343,(R (R Z5235 u27 27) u91 91),Z1343,Z1343⟩,⟨Z2251,Z6144,Z2251,Z2251⟩,⟨(R u60 Z3068 60),(R (R Z7305 u16 16) u80 80),(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩,⟨⟨Z579,Z4516,Z579,Z579⟩,⟨(R u29 Z1508 29),Z5377,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨Z2435,Z6364,Z2435,Z2435⟩,⟨Z3460,(R (R Z7476 u16 16) u80 80),Z3460,Z3460⟩⟩,⟨⟨Z930,(R Z4957 u102 102),Z930,Z930⟩,⟨(R u103 Z1808 103),(R Z5533 u102 102),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u113 Z2602 113),(R Z6624 u104 104),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3762,(R Z7770 u104 104),Z3762,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3858,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z989,Z5006,Z989,Z989⟩,⟨Z1835,(R (R Z5596 u27 27) u91 91),Z1835,Z1835⟩,⟨Z2667,(R Z6712 u64 64),Z2667,Z2667⟩⟩,⟨⟨(R Z189 u72 72),(R Z4155 u102 102),(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1186,(R (R Z5136 u27 27) u91 91),Z1186,Z1186⟩,⟨(R u109 Z2122 109),Z5976,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2871,(R (R (R Z6945 u16 16) u64 64) u80 80),Z2871,Z2871⟩⟩,⟨⟨(R Z483 u42 42),(R (R Z4376 u27 27) u91 91),(R Z483 u42 42),(R Z483 u42 42)⟩,⟨(R u60 Z1431 60),Z5275,(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨(R u45 Z2299 45),Z6228,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3208,(R (R Z7413 u16 16) u80 80),Z3208,Z3208⟩⟩,⟨⟨(R Z616 u80 80),Z4582,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u93 Z1581 93),Z5432,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2510 113),Z6440,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3564,Z7532,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3883,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1005,(R (R Z5061 u27 27) u91 91),Z1005,Z1005⟩,⟨(R Z1865 u104 104),(R (R (R Z5654 u27 27) u91 91) u102 102),(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨Z2743,(R (R Z6786 u16 16) u80 80),Z2743,Z2743⟩⟩,⟨⟨(R u8 Z261 8),Z4212,(R u8 Z261 8),(R u8 Z261 8)⟩,⟨(R u24 (R u8 Z1207 8) 24),Z5181,(R u24 (R u8 Z1207 8) 24),(R u24 (R u8 Z1207 8) 24)⟩,⟨(R u106 Z2187 106),(R Z6028 u64 64),(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨Z2942,(R (R (R Z7074 u16 16) u80 80) u104 104),Z2942,Z2942⟩⟩,⟨⟨(R u106 Z503 106),(R Z4434 u102 102),(R u106 Z503 106),(R u106 Z503 106)⟩,⟨(R u29 Z1475 29),Z5322,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u109 Z2326 109),(R (R Z6308 u16 16) u80 80),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3318,(R (R (R Z7443 u16 16) u64 64) u80 80),Z3318,Z3318⟩⟩,⟨⟨Z724,Z4694,Z724,Z724⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5459,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2527 49),(R Z6538 u104 104),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3644,Z7703,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4083,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1037 u88 88),Z5084,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1946,(R (R Z5698 u27 27) u91 91),Z1946,Z1946⟩,⟨(R Z2781 u102 102),Z6841,(R Z2781 u102 102),(R Z2781 u102 102)⟩⟩,⟨⟨Z340,Z4260,Z340,Z340⟩,⟨(R Z1304 u91 91),(R Z5213 u102 102),(R Z1304 u91 91),(R Z1304 u91 91)⟩,⟨Z2229,Z6096,Z2229,Z2229⟩,⟨(R (R (R Z3048 u91 91) u124 124) u127 127),(R (R Z7195 u16 16) u80 80),(R (R (R Z3048 u91 91) u124 124) u127 127),(R (R (R Z3048 u91 91) u124 124) u127 127)⟩⟩,⟨⟨(R Z559 u91 91),(R (R (R Z4480 u27 27) u91 91) u102 102),(R Z559 u91 91),(R Z559 u91 91)⟩,⟨(R u93 Z1496 93),(R (R (R Z5354 u27 27) u91 91) u102 102),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2383 45),(R (R Z6332 u16 16) u80 80),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3417,(R (R (R Z7460 u16 16) u64 64) u80 80),Z3417,Z3417⟩⟩,⟨⟨Z894,(R Z4928 u102 102),Z894,Z894⟩,⟨Z1754,Z5510,Z1754,Z1754⟩,⟨Z2574,Z6586,Z2574,Z2574⟩,⟨Z3725,(R Z7742 u104 104),Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4130,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1120,Z5110,Z1120,Z1120⟩,⟨(R u103 Z2029 103),Z5777,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R u103 Z2829 103),(R (R Z6886 u16 16) u80 80),(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R u24 (R u8 Z369 8) 24),Z4328,(R u24 (R u8 Z369 8) 24),(R u24 (R u8 Z369 8) 24)⟩,⟨Z1348,Z5242,Z1348,Z1348⟩,⟨(R u60 Z2261 60),Z6164,(R u60 Z2261 60),(R u60 Z2261 60)⟩,⟨(R (R u60 Z3077 60) u64 64),Z7346,(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩,⟨⟨(R Z588 u16 16),Z4529,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u93 Z1528 93),(R Z5385 u102 102),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R (R Z2459 u16 16) u64 64),Z6384,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3465,(R (R Z7481 u16 16) u80 80),Z3465,Z3465⟩⟩,⟨⟨Z934,(R (R Z4967 u27 27) u91 91),Z934,Z934⟩,⟨Z1819,(R Z5542 u102 102),Z1819,Z1819⟩,⟨(R u113 Z2612 113),Z6636,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3767,(R (R Z7775 u64 64) u104 104),Z3767,Z3767⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3864,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z993,Z5017,Z993,Z993⟩,⟨Z1840,(R Z5608 u102 102),Z1840,Z1840⟩,⟨(R Z2676 u124 124),Z6737,(R Z2676 u124 124),(R Z2676 u124 124)⟩⟩,⟨⟨(R Z193 u72 72),Z4176,(R Z193 u72 72),(R Z193 u72 72)⟩,⟨Z1194,Z5143,Z1194,Z1194⟩,⟨(R u106 Z2166 106),Z5990,(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R (R Z2889 u88 88) u104 104),(R Z6993 u104 104),(R (R Z2889 u88 88) u104 104),(R (R Z2889 u88 88) u104 104)⟩⟩,⟨⟨Z488,(R Z4388 u102 102),Z488,Z488⟩,⟨Z1451,(R Z5283 u102 102),Z1451,Z1451⟩,⟨(R u109 Z2314 109),Z6260,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R Z7419 u16 16) u80 80),(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z4600 u102 102),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u24 Z1617 24),Z5439,(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨(R u113 Z2514 113),Z6500,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3614,(R Z7589 u104 104),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z3938 u102 102),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1009,Z5067,Z1009,Z1009⟩,⟨(R Z1869 u104 104),(R (R Z5661 u27 27) u91 91),(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨Z2751,Z6803,Z2751,Z2751⟩⟩,⟨⟨Z267,(R Z4220 u102 102),Z267,Z267⟩,⟨(R u24 (R u8 Z1213 8) 24),Z5193,(R u24 (R u8 Z1213 8) 24),(R u24 (R u8 Z1213 8) 24)⟩,⟨Z2198,Z6048,Z2198,Z2198⟩,⟨Z2979,(R (R (R Z7081 u16 16) u64 64) u80 80),Z2979,Z2979⟩⟩,⟨⟨Z512,Z4450,Z512,Z512⟩,⟨(R u93 Z1484 93),Z5329,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2332 45),(R (R Z6313 u16 16) u80 80),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3328,(R (R Z7447 u16 16) u80 80),Z3328,Z3328⟩⟩,⟨⟨(R Z771 u80 80),Z4714,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5469,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2531 49),Z6544,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3656,(R Z7707 u104 104),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4099,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1042,(R (R Z5090 u27 27) u91 91),Z1042,Z1042⟩,⟨Z1950,(R Z5719 u102 102),Z1950,Z1950⟩,⟨(R Z2785 u102 102),(R Z6848 u104 104),(R Z2785 u102 102),(R Z2785 u102 102)⟩⟩,⟨⟨(R u103 Z344 103),(R Z4278 u102 102),(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1322,Z5220,Z1322,Z1322⟩,⟨Z2237,Z6118,Z2237,Z2237⟩,⟨(R u60 Z3054 60),(R (R Z7200 u16 16) u80 80),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨(R Z563 u91 91),(R (R Z4493 u27 27) u91 91),(R Z563 u91 91),(R Z563 u91 91)⟩,⟨Z1500,(R (R Z5361 u27 27) u91 91),Z1500,Z1500⟩,⟨(R u45 Z2395 45),(R (R Z6342 u16 16) u80 80),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3434,(R (R (R Z7464 u16 16) u80 80) u104 104),Z3434,Z3434⟩⟩,⟨⟨Z908,Z4935,Z908,Z908⟩,⟨(R Z1787 u39 39),(R (R Z5521 u27 27) u91 91),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u49 Z2578 49),(R Z6600 u64 64),(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3737,(R Z7746 u104 104),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u8 Z158 8),Z4136,(R u8 Z158 8),(R u8 Z158 8)⟩,⟨Z1140,Z5117,Z1140,Z1140⟩,⟨(R u8 Z2045 8),(R Z5807 u102 102),(R u8 Z2045 8),(R u8 Z2045 8)⟩,⟨Z2841,(R (R Z6902 u16 16) u80 80),Z2841,Z2841⟩⟩,⟨⟨(R u1 Z408 1),(R Z4336 u102 102),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1355,(R (R Z5252 u27 27) u91 91),Z1355,Z1355⟩,⟨(R u106 Z2270 106),Z6178,(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R Z7398 u16 16) u80 80),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z594,Z4535,Z594,Z594⟩,⟨(R u93 Z1532 93),Z5404,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨Z2473,Z6396,Z2473,Z2473⟩,⟨Z3491,(R (R Z7486 u16 16) u80 80),Z3491,Z3491⟩⟩,⟨⟨(R Z958 u27 27),Z4974,(R Z958 u27 27),(R Z958 u27 27)⟩,⟨Z1823,(R Z5555 u102 102),Z1823,Z1823⟩,⟨(R u113 Z2616 113),Z6656,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3794,(R Z7798 u104 104),Z3794,Z3794⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3818,(R Z7806 u104 104),(R u65 Z19 65)⟩,⟨Z969,(R (R Z4991 u27 27) u91 91),Z969,Z969⟩,⟨Z1828,Z5577,Z1828,Z1828⟩,⟨Z2647,Z6676,Z2647,Z2647⟩⟩,⟨⟨Z176,(R (R Z4144 u27 27) u91 91),Z176,Z176⟩,⟨Z1146,Z5125,Z1146,Z1146⟩,⟨(R u8 Z2050 8),Z5858,(R u8 Z2050 8),(R u8 Z2050 8)⟩,⟨(R u24 Z2850 24),(R (R Z6936 u16 16) u80 80),(R u24 Z2850 24),(R u24 Z2850 24)⟩⟩,⟨⟨(R u65 Z447 65),Z4356,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1413,(R Z5259 u102 102),Z1413,Z1413⟩,⟨(R u106 Z2279 106),Z6200,(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨(R (R Z3182 u61 61) u64 64),(R (R Z7404 u16 16) u80 80),(R (R Z3182 u61 61) u64 64),(R (R Z3182 u61 61) u64 64)⟩⟩,⟨⟨Z606,(R Z4554 u102 102),Z606,Z606⟩,⟨Z1553,Z5420,Z1553,Z1553⟩,⟨(R (R Z2486 u80 80) u104 104),Z6416,(R (R Z2486 u80 80) u104 104),(R (R Z2486 u80 80) u104 104)⟩,⟨Z3500,Z7495,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3875,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z998,Z5043,Z998,Z998⟩,⟨Z1852,Z5638,Z1852,Z1852⟩,⟨(R u49 Z2682 49),(R Z6771 u104 104),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u65 Z227 65),Z4198,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1199 u88 88),Z5155,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u106 Z2177 106),Z6004,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R u49 Z2901 49),(R Z7010 u104 104),(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩,⟨⟨Z496,Z4416,Z496,Z496⟩,⟨(R (R Z1462 u91 91) u124 124),Z5313,(R (R Z1462 u91 91) u124 124),(R (R Z1462 u91 91) u124 124)⟩,⟨(R u109 Z2319 109),Z6284,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R (R Z3311 u124 124) u127 127),(R (R (R Z7436 u16 16) u80 80) u104 104),(R (R Z3311 u124 124) u127 127),(R (R Z3311 u124 124) u127 127)⟩⟩,⟨⟨(R Z694 u16 16),(R Z4608 u102 102),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R Z1654 u88 88),(R (R Z5448 u27 27) u91 91),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2519 113),Z6516,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3620,(R Z7606 u104 104),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4062,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1024,Z5074,Z1024,Z1024⟩,⟨(R u109 (R u103 Z1912 103) 109),(R (R (R Z5674 u27 27) u91 91) u102 102),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2762,Z6815,Z2762,Z2762⟩⟩,⟨⟨(R (R Z296 u72 72) u102 102),Z4238,(R (R Z296 u72 72) u102 102),(R (R Z296 u72 72) u102 102)⟩,⟨(R u24 (R u8 Z1220 8) 24),(R Z5199 u102 102),(R u24 (R u8 Z1220 8) 24),(R u24 (R u8 Z1220 8) 24)⟩,⟨Z2212,(R Z6070 u104 104),Z2212,Z2212⟩,⟨(R Z2994 u124 124),Z7138,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨Z539,(R (R Z4469 u27 27) u91 91),Z539,Z539⟩,⟨(R u93 Z1489 93),Z5336,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 (R u106 Z2356 106) 109),(R (R (R Z6320 u16 16) u80 80) u104 104),(R u109 (R u106 Z2356 106) 109),(R u109 (R u106 Z2356 106) 109)⟩,⟨Z3352,(R (R (R Z7452 u16 16) u64 64) u80 80),Z3352,Z3352⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4912 u102 102),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1733 u42 42),(R Z5479 u102 102),(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨(R u113 Z2552 113),Z6564,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3697,(R Z7732 u64 64),Z3697,Z3697⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4108,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u93 Z1083 93),Z5098,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u103 Z2022 103),Z5741,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u63 Z2802 63),(R Z6857 u104 104),(R u63 Z2802 63),(R u63 Z2802 63)⟩⟩,⟨⟨(R u24 (R u8 Z356 8) 24),Z4308,(R u24 (R u8 Z356 8) 24),(R u24 (R u8 Z356 8) 24)⟩,⟨Z1335,Z5229,Z1335,Z1335⟩,⟨Z2242,Z6134,Z2242,Z2242⟩,⟨(R u60 Z3062 60),(R (R Z7296 u16 16) u80 80),(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨Z569,(R (R Z4506 u27 27) u91 91),Z569,Z569⟩,⟨(R u29 Z1505 29),Z5369,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z6352,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3455,(R (R Z7471 u16 16) u80 80),Z3455,Z3455⟩⟩,⟨⟨Z924,Z4946,Z924,Z924⟩,⟨(R u103 Z1797 103),(R (R Z5528 u27 27) u91 91),(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u49 Z2589 49),(R Z6614 u104 104),(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3759,(R Z7753 u64 64),Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3825,(R (R Z7811 u64 64) u104 104),(R u65 Z23 65)⟩,⟨Z985,(R (R Z4997 u27 27) u91 91),Z985,Z985⟩,⟨Z1832,(R (R Z5588 u27 27) u91 91),Z1832,Z1832⟩,⟨Z2661,Z6696,Z2661,Z2661⟩⟩,⟨⟨Z183,Z4151,Z183,Z183⟩,⟨(R u24 Z1155 24),(R (R Z5132 u27 27) u91 91),(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨(R u109 (R u106 Z2115 106) 109),(R (R Z5970 u16 16) u80 80),(R u109 (R u106 Z2115 106) 109),(R u109 (R u106 Z2115 106) 109)⟩,⟨(R u24 Z2859 24),(R (R Z6941 u16 16) u80 80),(R u24 Z2859 24),(R u24 Z2859 24)⟩⟩,⟨⟨Z471,Z4370,Z471,Z471⟩,⟨(R u60 Z1428 60),Z5266,(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R Z2293 u124 124),Z6212,(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨Z3199,(R (R Z7409 u16 16) u80 80),Z3199,Z3199⟩⟩,⟨⟨(R Z613 u80 80),Z4572,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u29 Z1567 29),Z5427,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2507 113),Z6428,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3528,Z7522,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3880,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u24 Z1002 24),Z5058,(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨Z1859,Z5645,Z1859,Z1859⟩,⟨Z2734,(R (R Z6783 u16 16) u80 80),Z2734,Z2734⟩⟩,⟨⟨Z247,(R (R Z4206 u27 27) u91 91),Z247,Z247⟩,⟨(R u24 (R u8 Z1204 8) 24),(R Z5163 u102 102),(R u24 (R u8 Z1204 8) 24),(R u24 (R u8 Z1204 8) 24)⟩,⟨(R u106 Z2184 106),Z6020,(R u106 Z2184 106),(R u106 Z2184 106)⟩,⟨(R u113 Z2933 113),(R (R Z7015 u64 64) u104 104),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u106 Z500 106),Z4428,(R u106 Z500 106),(R u106 Z500 106)⟩,⟨(R u29 Z1468 29),Z5317,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2323 109),(R (R Z6298 u16 16) u80 80),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R (R Z3315 u124 124) u127 127),(R (R Z7440 u16 16) u80 80),(R (R Z3315 u124 124) u127 127),(R (R Z3315 u124 124) u127 127)⟩⟩,⟨⟨(R Z720 u80 80),Z4680,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R (R Z1658 u80 80) u88 88),Z5454,(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u49 Z2524 49),(R Z6532 u64 64),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3639,Z7691,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4075 u27 27) u91 91),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1031,Z5078,Z1031,Z1031⟩,⟨Z1940,(R (R Z5693 u27 27) u91 91),Z1940,Z1940⟩,⟨Z2773,(R Z6838 u64 64),Z2773,Z2773⟩⟩,⟨⟨Z300,Z4254,Z300,Z300⟩,⟨(R u93 Z1286 93),(R (R Z5210 u27 27) u91 91),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2223,Z6084,Z2223,Z2223⟩,⟨(R u63 (R u60 Z3005 60) 63),Z7152,(R u63 (R u60 Z3005 60) 63),(R u63 (R u60 Z3005 60) 63)⟩⟩,⟨⟨Z547,(R (R Z4476 u27 27) u91 91),Z547,Z547⟩,⟨(R u93 Z1493 93),Z5342,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 (R u106 Z2362 106) 109),(R (R Z6326 u16 16) u80 80),(R u109 (R u106 Z2362 106) 109),(R u109 (R u106 Z2362 106) 109)⟩,⟨Z3399,(R (R Z7456 u16 16) u80 80),Z3399,Z3399⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4923,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1737 u42 42),Z5499,(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u113 Z2556 113),Z6576,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3721,Z7738,Z3721,Z3721⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4123,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u24 Z1108 24),Z5105,(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨(R (R u103 Z2026 103) u104 104),(R Z5757 u102 102),(R (R u103 Z2026 103) u104 104),(R (R u103 Z2026 103) u104 104)⟩,⟨(R u103 Z2819 103),(R Z6861 u104 104),(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨(R u24 (R u8 Z363 8) 24),(R (R Z4324 u27 27) u91 91),(R u24 (R u8 Z363 8) 24),(R u24 (R u8 Z363 8) 24)⟩,⟨Z1344,Z5236,Z1344,Z1344⟩,⟨(R u60 Z2252 60),Z6148,(R u60 Z2252 60),(R u60 Z2252 60)⟩,⟨(R u60 Z3072 60),(R (R (R Z7306 u16 16) u64 64) u80 80),(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩,⟨⟨Z580,(R Z4518 u102 102),Z580,Z580⟩,⟨(R u29 Z1509 29),Z5378,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R Z2456 u64 64),Z6366,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3462,(R (R Z7477 u16 16) u80 80),Z3462,Z3462⟩⟩,⟨⟨Z931,Z4960,Z931,Z931⟩,⟨(R u103 Z1809 103),Z5536,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u113 Z2603 113),(R (R Z6626 u64 64) u104 104),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3763,(R Z7771 u104 104),Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3859,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u24 Z990 24),Z5010,(R u24 Z990 24),(R u24 Z990 24)⟩,⟨Z1836,(R Z5599 u102 102),Z1836,Z1836⟩,⟨Z2670,(R (R Z6716 u16 16) u80 80),Z2670,Z2670⟩⟩,⟨⟨(R Z190 u72 72),(R Z4156 u102 102),(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1191,Z5138,Z1191,Z1191⟩,⟨(R u109 Z2128 109),Z5978,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2877,Z6956,Z2877,Z2877⟩⟩,⟨⟨(R Z484 u42 42),Z4378,(R Z484 u42 42),(R Z484 u42 42)⟩,⟨(R u60 Z1432 60),(R Z5279 u102 102),(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u45 Z2303 45),(R (R Z6236 u16 16) u80 80),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3209,(R (R (R Z7415 u16 16) u80 80) u104 104),Z3209,Z3209⟩⟩,⟨⟨(R Z617 u80 80),Z4583,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u93 Z1582 93),(R Z5434 u102 102),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2511 113),Z6444,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3566,Z7546,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3885,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u24 Z1006 24),Z5062,(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨(R Z1866 u104 104),(R (R Z5657 u27 27) u91 91),(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨Z2748,(R (R Z6787 u16 16) u80 80),Z2748,Z2748⟩⟩,⟨⟨(R u8 Z262 8),Z4215,(R u8 Z262 8),(R u8 Z262 8)⟩,⟨(R u24 (R u8 Z1209 8) 24),Z5183,(R u24 (R u8 Z1209 8) 24),(R u24 (R u8 Z1209 8) 24)⟩,⟨(R u106 Z2188 106),Z6036,(R u106 Z2188 106),(R u106 Z2188 106)⟩,⟨Z2946,(R (R Z7078 u16 16) u80 80),Z2946,Z2946⟩⟩,⟨⟨(R u106 Z504 106),(R Z4435 u102 102),(R u106 Z504 106),(R u106 Z504 106)⟩,⟨(R u29 Z1477 29),Z5323,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2328 109),(R (R Z6309 u16 16) u80 80),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3319,(R (R Z7444 u16 16) u80 80),Z3319,Z3319⟩⟩,⟨⟨(R Z746 u16 16),Z4702,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5460,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2528 49),(R Z6540 u104 104),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3645,(R Z7704 u64 64),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4084,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R Z1038 u88 88),Z5086,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1947,(R (R Z5700 u27 27) u91 91),Z1947,Z1947⟩,⟨Z2782,Z6842,Z2782,Z2782⟩⟩,⟨⟨(R u103 Z341 103),Z4262,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1307,Z5216,Z1307,Z1307⟩,⟨Z2230,(R Z6098 u64 64),Z2230,Z2230⟩,⟨(R (R Z3049 u91 91) u124 124),(R (R Z7196 u16 16) u80 80),(R (R Z3049 u91 91) u124 124),(R (R Z3049 u91 91) u124 124)⟩⟩,⟨⟨Z560,(R (R Z4490 u27 27) u91 91),Z560,Z560⟩,⟨(R u93 Z1497 93),(R (R Z5357 u27 27) u91 91),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u63 (R u45 Z2385 45) 63),(R (R Z6334 u16 16) u80 80),(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩,⟨Z3422,(R (R (R Z7461 u16 16) u80 80) u104 104),Z3422,Z3422⟩⟩,⟨⟨Z905,Z4931,Z905,Z905⟩,⟨(R Z1761 u102 102),(R Z5512 u102 102),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2575,Z6588,Z2575,Z2575⟩,⟨Z3726,(R Z7743 u104 104),Z3726,Z3726⟩⟩⟩,⟨⟨⟨Z141,Z4132,Z141,Z141⟩,⟨Z1127,Z5111,Z1127,Z1127⟩,⟨Z2041,(R Z5802 u102 102),Z2041,Z2041⟩,⟨(R u103 Z2832 103),Z6891,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨(R u24 (R u8 Z372 8) 24),Z4330,(R u24 (R u8 Z372 8) 24),(R u24 (R u8 Z372 8) 24)⟩,⟨Z1352,Z5245,Z1352,Z1352⟩,⟨(R u60 Z2262 60),(R Z6168 u64 64),(R u60 Z2262 60),(R u60 Z2262 60)⟩,⟨(R (R u60 Z3078 60) u64 64),Z7351,(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩,⟨⟨(R Z590 u16 16),Z4531,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u93 Z1529 93),(R Z5386 u102 102),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R (R Z2460 u16 16) u64 64),Z6386,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3467,(R (R (R Z7482 u16 16) u64 64) u80 80),Z3467,Z3467⟩⟩,⟨⟨Z936,Z4969,Z936,Z936⟩,⟨Z1820,Z5545,Z1820,Z1820⟩,⟨(R u113 Z2613 113),Z6640,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3771,Z7776,Z3771,Z3771⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3866,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u24 Z994 24),(R Z5023 u102 102),(R u24 Z994 24),(R u24 Z994 24)⟩,⟨Z1843,(R Z5619 u102 102),Z1843,Z1843⟩,⟨Z2677,(R Z6740 u104 104),Z2677,Z2677⟩⟩,⟨⟨Z194,Z4182,Z194,Z194⟩,⟨(R Z1195 u88 88),Z5144,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u106 Z2173 106),Z5992,(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨(R (R Z2890 u88 88) u104 104),Z6998,(R (R Z2890 u88 88) u104 104),(R (R Z2890 u88 88) u104 104)⟩⟩,⟨⟨(R u106 Z489 106),Z4400,(R u106 Z489 106),(R u106 Z489 106)⟩,⟨Z1453,Z5298,Z1453,Z1453⟩,⟨(R u109 Z2315 109),(R Z6262 u104 104),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3304,(R (R Z7421 u16 16) u80 80),Z3304,Z3304⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z4602 u102 102),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R (R Z1629 u16 16) u64 64),Z5441,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u113 Z2515 113),(R Z6502 u104 104),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3615,Z7590,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4052,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1017,Z5068,Z1017,Z1017⟩,⟨(R Z1870 u104 104),(R (R (R Z5663 u27 27) u91 91) u102 102),(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨Z2754,(R Z6805 u64 64),Z2754,Z2754⟩⟩,⟨⟨Z281,Z4231,Z281,Z281⟩,⟨(R u24 Z1214 24),Z5195,(R u24 Z1214 24),(R u24 Z1214 24)⟩,⟨Z2199,Z6052,Z2199,Z2199⟩,⟨(R u106 Z2982 106),(R Z7106 u64 64),(R u106 Z2982 106),(R u106 Z2982 106)⟩⟩,⟨⟨Z519,Z4452,Z519,Z519⟩,⟨(R u93 Z1485 93),Z5330,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2333 45),(R (R Z6314 u16 16) u80 80),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3333,(R (R Z7448 u16 16) u80 80),Z3333,Z3333⟩⟩,⟨⟨(R Z772 u80 80),Z4715,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5471,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2532 49),Z6548,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3661,(R Z7708 u104 104),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4100,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u93 Z1070 93),Z5091,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u103 Z2015 103),(R Z5720 u102 102),(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨(R Z2786 u102 102),Z6849,(R Z2786 u102 102),(R Z2786 u102 102)⟩⟩,⟨⟨(R u103 Z345 103),(R Z4280 u102 102),(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1323,Z5222,Z1323,Z1323⟩,⟨Z2238,Z6120,Z2238,Z2238⟩,⟨(R u60 Z3055 60),(R (R (R Z7201 u16 16) u64 64) u80 80),(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨(R Z564 u91 91),(R (R Z4495 u27 27) u91 91),(R Z564 u91 91),(R Z564 u91 91)⟩,⟨(R u29 Z1501 29),Z5363,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u63 (R u45 Z2398 45) 63),(R (R Z6344 u16 16) u80 80),(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩,⟨Z3439,(R (R (R Z7465 u16 16) u80 80) u104 104),Z3439,Z3439⟩⟩,⟨⟨Z920,Z4939,Z920,Z920⟩,⟨(R Z1788 u39 39),(R (R Z5522 u27 27) u91 91),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u49 Z2579 49),(R Z6602 u104 104),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3739,(R (R Z7747 u64 64) u104 104),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u8 Z159 8),Z4137,(R u8 Z159 8),(R u8 Z159 8)⟩,⟨(R Z1142 u88 88),(R Z5118 u102 102),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u8 Z2046 8),(R Z5809 u102 102),(R u8 Z2046 8),(R u8 Z2046 8)⟩,⟨Z2843,(R (R Z6917 u16 16) u80 80),Z2843,Z2843⟩⟩,⟨⟨(R u1 Z415 1),Z4347,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1356,(R (R Z5253 u27 27) u91 91),Z1356,Z1356⟩,⟨(R u106 Z2272 106),Z6180,(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨Z3158,(R (R Z7400 u16 16) u80 80),Z3158,Z3158⟩⟩,⟨⟨Z599,Z4538,Z599,Z599⟩,⟨(R u93 Z1533 93),Z5406,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R Z2482 u104 104),(R Z6398 u64 64),(R Z2482 u104 104),(R Z2482 u104 104)⟩,⟨Z3493,(R (R (R Z7487 u16 16) u64 64) u80 80),Z3493,Z3493⟩⟩,⟨⟨Z959,Z4977,Z959,Z959⟩,⟨Z1824,(R Z5557 u102 102),Z1824,Z1824⟩,⟨(R u113 Z2617 113),Z6660,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3799,(R Z7799 u104 104),Z3799,Z3799⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29327 ok29327)
