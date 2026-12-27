import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1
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
private def s24081 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 107214464090164) (lf 57349) (lf 57349)) (node (lf 15369281669) (lf 963875879145504832) (lf 15369281669) (lf 15369281669)) (node (lf 1663119) (lf 81373255860236) (lf 1663119) (lf 1663119)) (lf 3326231)) (node (node (lf 1122313) (lf 819754091852234768) (lf 1122313) (lf 1122313)) (node (lf 97318524477583) (lf 10403037198) (lf 97318524477583) (lf 97318524477583)) (node (lf 1827027) (lf 12348883000) (lf 1827027) (lf 1827027)) (lf 3260743)) (node (node (lf 7748434236364146507923) (lf 774706007795548188) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 101717107859607) (lf 13153894427) (lf 101717107859607) (lf 101717107859607)) (lf 7986864231) (lf 3506557)) (node (node (lf 48932092846101) (lf 810743601981456430) (lf 48932092846101) (lf 48932092846101)) (node (lf 12953559197) (lf 1130511270958104632) (lf 12953559197) (lf 12953559197)) (lf 2007221) (lf 85766739353628))) (node (node (node (lf 1204363) (lf 117653516124227) (lf 1204363) (lf 1204363)) (node (lf 15503515783) (lf 738675560167014408) (lf 15503515783) (lf 15503515783)) (node (lf 16443449541) (lf 96766553096206) (lf 16443449541) (lf 16443449541)) (lf 3195173)) (node (node (lf 9597722763) (lf 6443073552) (lf 9597722763) (lf 9597722763)) (node (lf 11879702701) (lf 85221681463310) (lf 11879702701) (lf 11879702701)) (node (lf 6376054815) (lf 134154915053656) (lf 6376054815) (lf 6376054815)) (lf 3318163)) (node (node (lf 99516071190661) (lf 6715398554930970476572) (lf 99516071190661) (lf 99516071190661)) (node (lf 12416639157) (lf 16846340214) (lf 12416639157) (lf 12416639157)) (lf 197919140266056) (lf 98966985670672)) (node (node (lf 7969822186296669536392) (lf 105564659580992) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 175926223011888) (lf 1130533261996294212) (lf 175926223011888) (lf 175926223011888)) (lf 16577896633) (lf 963859941058854942))) (node (node (node (lf 4630814725) (lf 963853888912556048) (lf 4630814725) (lf 4630814725)) (node (lf 101166211170440) (lf 698136016963354636) (lf 101166211170440) (lf 101166211170440)) (node (lf 65426915254295) (lf 7969732111551181389844) (lf 65426915254295) (lf 65426915254295)) (lf 3211569)) (node (node (lf 94567463469188) (lf 7895918115857467949080) (lf 94567463469188) (lf 94567463469188)) (node (lf 8929043885775664726162) (lf 85222084116500) (lf 8929043885775664726162) (lf 8929043885775664726162)) (lf 106994141370981130044981282) (lf 3228009)) (node (node (lf 47830836371463) (lf 85768350007324) (lf 47830836371463) (lf 47830836371463)) (node (lf 1581241) (lf 1130537657895387172) (lf 1581241) (lf 1581241)) (lf 1957999) (lf 878297595049787416)) (node (node (lf 846763051944411276) (lf 7896026214343152943150) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 97926681079912863791333380) (lf 140754334302278) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 25502318652) (lf 13087637576))) (node (node (node (lf 1543626759) (lf 864777994168942608) (lf 1543626759) (lf 1543626759)) (node (lf 8707655931444491223180) (lf 972862741059141644) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 53332287348761) (lf 108862791794726) (lf 53332287348761) (lf 53332287348761)) (lf 3522875)) (node (node (lf 10671480967) (lf 7084360455804573614104) (lf 10671480967) (lf 10671480967)) (node (lf 134702322458773) (lf 1130512368188047382) (lf 134702322458773) (lf 134702322458773)) (lf 7315693605) (lf 3342703)) (node (node (lf 118209782210711) (lf 6715425577628246376478) (lf 118209782210711) (lf 118209782210711)) (node (lf 1466539) (lf 1130537658029604902) (lf 1466539) (lf 1466539)) (lf 140753462198448) (lf 83569326710808)) (node (node (lf 319523) (lf 7896071253637961613364) (lf 319523) (lf 319523)) (node (lf 48933166964745) (lf 1130537662861443182) (lf 48933166964745) (lf 48933166964745)) (lf 3514795) (lf 95663954444323)))) (node (node (node (node (lf 286739) (lf 100062001020963) (lf 286739) (lf 286739)) (node (lf 1368103) (lf 963875879816708160) (lf 1368103) (lf 1368103)) (node (lf 1826959) (lf 96766418878476) (lf 1826959) (lf 1826959)) (lf 3391773)) (node (node (lf 9739988966106397196292) (lf 963869282075574288) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 7010555477762724118670) (lf 747682759824424974) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1728715) (lf 108864805060676) (lf 1728715) (lf 1728715)) (lf 3244363)) (node (node (lf 29139004497941) (lf 711654508132024348) (lf 29139004497941) (lf 29139004497941)) (node (lf 9076653869361651925158) (lf 13288824902) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 7986798631) (lf 3408255)) (node (node (lf 10330573028832560988180) (lf 963865989312331822) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 864795044384964764) (lf 138001058168888) (lf 864795044384964764) (lf 864795044384964764)) (lf 7986798679) (lf 85768349704220))) (node (node (node (lf 1597587) (lf 13087014988) (lf 1597587) (lf 1597587)) (node (lf 11879637157) (lf 1130504670667014152) (lf 11879637157) (lf 11879637157)) (node (lf 14832672917) (lf 9530310670) (lf 14832672917) (lf 14832672917)) (lf 3326245)) (node (node (lf 1155085) (lf 6641530511643681980440) (lf 1155085) (lf 1155085)) (node (lf 12953460909) (lf 1130534357884059662) (lf 12953460909) (lf 12953460909)) (node (lf 1826975) (lf 2097256) (lf 1826975) (lf 1826975)) (lf 3473761)) (node (node (lf 10537312389) (lf 6715425576528734748700) (lf 10537312389) (lf 10537312389)) (node (lf 106115288719513) (lf 1130494776941264932) (lf 106115288719513) (lf 106115288719513)) (lf 7315742763) (lf 117653515821072)) (node (node (lf 253979) (lf 11543347272) (lf 253979) (lf 253979)) (node (lf 1153027620231151792) (lf 1130538759554515012) (lf 1153027620231151792) (lf 1153027620231151792)) (lf 17248985273) (lf 107212987695134))) (node (node (node (lf 13221568645) (lf 783712100156669968) (lf 13221568645) (lf 13221568645)) (node (lf 7181033515) (lf 10403020812) (lf 7181033515) (lf 7181033515)) (node (lf 103366625961301253300994070) (lf 108861718052886) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (lf 3195187)) (node (node (lf 1171471) (lf 819749700382408728) (lf 1171471) (lf 1171471)) (node (lf 31339638464533) (lf 1130537656821645332) (lf 31339638464533) (lf 31339638464533)) (lf 1876131) (lf 3178861)) (node (node (lf 87421443301523) (lf 810742501530304542) (lf 87421443301523) (lf 87421443301523)) (node (lf 499739) (lf 1130504672680280102) (lf 499739) (lf 499739)) (lf 1958123) (lf 819738698689306648)) (node (node (lf 8117414155484147122316) (lf 864786792409727022) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 125357547602052) (lf 1130534362850115672) (lf 125357547602052) (lf 125357547602052)) (lf 25636552798) (lf 117659288232022))) (node (node (node (lf 4764917767) (lf 98967589650448) (lf 4764917767) (lf 4764917767)) (node (lf 1433647) (lf 1062934733606715404) (lf 1433647) (lf 1433647)) (node (lf 1549287205854838808) (lf 101166881374256) (lf 1549287205854838808) (lf 1549287205854838808)) (lf 3440961)) (node (node (lf 9346855575561) (lf 7084369463003828371480) (lf 9346855575561) (lf 9346855575561)) (node (lf 9002839869819446395028) (lf 1130533258909286422) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 16443613413) (lf 3162487)) (node (node (lf 7896026202252887867526) (lf 7084369466302363254814) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 2056363) (lf 882802294390292528) (lf 2056363) (lf 2056363)) (lf 16443662515) (lf 94568940011548)) (node (node (lf 1368227) (lf 963869282075770932) (lf 1368227) (lf 1368227)) (node (lf 57729259970569) (lf 78074452492296) (lf 57729259970569) (lf 57729259970569)) (lf 3227913) (lf 819754099167117364)))) (node (node (node (node (lf 1138821) (lf 105558217064483) (lf 1138821) (lf 1138821)) (node (lf 10847144912193109418018) (lf 117654187327564) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 12470512451469747699730) (lf 118756651761676) (lf 12470512451469747699730) (lf 12470512451469747699730)) (lf 3522845)) (node (node (lf 9740205143287027277828) (lf 963870381587218448) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 8781505959783715618958) (lf 882790748645785614) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1663131) (lf 118760544075846) (lf 1663131) (lf 1663131)) (lf 3408215)) (node (node (lf 99516071190675) (lf 810742501396086812) (lf 99516071190675) (lf 99516071190675)) (node (lf 9076653868811560468630) (lf 16846094424) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 16040911015) (lf 98966985793588)) (node (node (lf 101715094462601) (lf 98967589814324) (lf 101715094462601) (lf 101715094462601)) (node (lf 12819292335) (lf 1130538758749208632) (lf 12819292335) (lf 12819292335)) (lf 16577880279) (lf 94568940027934))) (node (node (node (lf 1409359877) (lf 711652306021711888) (lf 1409359877) (lf 1409359877)) (node (lf 12416508041) (lf 1130512367248523272) (lf 12416508041) (lf 12416508041)) (node (lf 990910679371776148) (lf 91269397528596) (lf 990910679371776148) (lf 990910679371776148)) (lf 3309863)) (node (node (lf 42333143965709) (lf 702645111196188696) (lf 42333143965709) (lf 42333143965709)) (node (lf 1466419) (lf 738675560972320788) (lf 1466419) (lf 1466419)) (node (lf 23623114846) (lf 7305739412282139934768) (lf 23623114846) (lf 23623114846)) (lf 3162467)) (node (node (lf 1237015) (lf 7084369465202851627036) (lf 1237015) (lf 1237015)) (node (lf 12416639129) (lf 891802896575283236) (lf 12416639129) (lf 12416639129)) (lf 9224444023324234301610) (lf 734172511369134104)) (node (node (lf 1269907) (lf 117659287683158) (lf 1269907) (lf 1269907)) (node (lf 581699) (lf 108862053875782) (lf 581699) (lf 581699)) (lf 1153056760913395896) (lf 98967590559796))) (node (node (node (lf 11074183301) (lf 85766739034128) (lf 11074183301) (lf 11074183301)) (node (lf 15772000427) (lf 1130494775330652172) (lf 15772000427) (lf 15772000427)) (node (lf 135804116066455) (lf 91270471270436) (lf 135804116066455) (lf 135804116066455)) (lf 3424567)) (node (node (lf 25840603766799) (lf 94568201322520) (lf 25840603766799) (lf 25840603766799)) (node (lf 93089501971846011145191444) (lf 738675561106538518) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (lf 8929278100447367282850) (lf 3309933)) (node (node (lf 100615985504407) (lf 94568603811870) (lf 100615985504407) (lf 100615985504407)) (node (lf 1548467) (lf 1130512369261789222) (lf 1548467) (lf 1548467)) (lf 1958063) (lf 864774695634100248)) (node (node (lf 1288081172555055118) (lf 95663954690094) (lf 1288081172555055118) (lf 1288081172555055118)) (node (lf 12027736550504384708614) (lf 138004547862632) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 3162371) (lf 13087637600))) (node (node (node (lf 11208302727) (lf 11543347216) (lf 11208302727) (lf 11208302727)) (node (lf 26941189316623) (lf 1098963530625744908) (lf 26941189316623) (lf 26941189316623)) (node (lf 1777817) (lf 11812012080) (lf 1777817) (lf 1777817)) (lf 3547567)) (node (node (lf 10035244958226898321416) (lf 819738701508034584) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 31339772698647) (lf 11007123492) (lf 31339772698647) (lf 31339772698647)) (lf 16443547813) (lf 3342711)) (node (node (lf 13745439023113) (lf 864777994974527518) (lf 13745439023113) (lf 13745439023113)) (node (lf 4362575925) (lf 1130522265537675312) (lf 4362575925) (lf 4362575925)) (lf 2007157) (lf 810737553593761820)) (node (node (lf 1315106070263537698) (lf 864791189114060854) (lf 1315106070263537698) (lf 1315106070263537698)) (node (lf 12101532535098123517960) (lf 96766150443016) (lf 12101532535098123517960) (lf 12101532535098123517960)) (lf 3162383) (lf 98960878886964)))) (node (node (node (node (lf 1138823) (lf 963877535526600768) (lf 1138823) (lf 1138823)) (node (lf 11745419399) (lf 1130484879457419272) (lf 11745419399) (lf 11745419399)) (node (lf 16309215443) (lf 1153018271025725452) (lf 16309215443) (lf 16309215443)) (lf 3473695)) (node (node (lf 1006739467) (lf 963875879145439248) (lf 1006739467) (lf 1006739467)) (node (lf 167130062790702) (lf 1130512367651176462) (lf 167130062790702) (lf 167130062790702)) (node (lf 6510338135) (lf 17181491270) (lf 6510338135) (lf 6510338135)) (lf 3359067)) (node (node (lf 12147925139) (lf 94568469594140) (lf 12147925139) (lf 12147925139)) (node (lf 35737953558553) (lf 15973179502) (lf 35737953558553) (lf 35737953558553)) (lf 1108016365720617126) (lf 86865915133968)) (node (node (lf 119309428007049) (lf 864791195556511798) (lf 119309428007049) (lf 119309428007049)) (node (lf 1581121) (lf 1130522266879852612) (lf 1581121) (lf 1581121)) (lf 16577650871) (lf 864777994370547742))) (node (node (node (lf 2483134469) (lf 819738698689216528) (lf 2483134469) (lf 2483134469)) (node (lf 12416589961) (lf 1071941932593037320) (lf 12416589961) (lf 12416589961)) (node (lf 1098999269854576788) (lf 108861583835156) (lf 1098999269854576788) (lf 1098999269854576788)) (lf 3326251)) (node (node (lf 95118293049483) (lf 6715326495137909162008) (lf 95118293049483) (lf 95118293049483)) (node (lf 12148170899) (lf 882790749048438804) (lf 12148170899) (lf 12148170899)) (node (lf 827459) (lf 1153030368606601272) (lf 827459) (lf 827459)) (lf 3309923)) (node (node (lf 47830836387863) (lf 864776895194464284) (lf 47830836387863) (lf 47830836387863)) (node (lf 12416622745) (lf 1062939682415673380) (lf 12416622745) (lf 12416622745)) (lf 1639370194860933196) (lf 94568201084952)) (node (node (lf 1279038238836817932) (lf 7896017207143898185774) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 1630403) (lf 1071965573368102982) (lf 1630403) (lf 1630403)) (lf 2056435) (lf 105564659515427))) (node (node (node (lf 1006706695) (lf 94568603435024) (lf 1006706695) (lf 1006706695)) (node (lf 130304007577765) (lf 882790748511567884) (lf 130304007577765) (lf 130304007577765)) (node (lf 9076770979996205891734) (lf 134151425392676) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3277113)) (node (node (lf 96217938911371) (lf 783709903146827800) (lf 96217938911371) (lf 96217938911371)) (node (lf 101716973625493) (lf 1130504671606538262) (lf 101716973625493) (lf 101716973625493)) (lf 7047258181) (lf 3244399)) (node (node (lf 100615985488019) (lf 7084333437505344225310) (lf 100615985488019) (lf 100615985488019)) (node (lf 1564851) (lf 1062940781927301158) (lf 1564851) (lf 1564851)) (lf 2105581) (lf 107212584845336)) (node (node (lf 999903581552459918) (lf 819754093328646196) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 48933166964805) (lf 138005084799080) (lf 48933166964805) (lf 48933166964805)) (lf 3293443) (lf 864786790262095907))) (node (node (node (lf 13355835527) (lf 864786790262095888) (lf 13355835527) (lf 13355835527)) (node (lf 61026049810447) (lf 698139315632504846) (lf 61026049810447) (lf 61026049810447)) (node (lf 1810643) (lf 17181311024) (lf 1810643) (lf 1810643)) (lf 3293509)) (node (node (lf 1225005488064790536) (lf 83569326751768) (lf 1225005488064790536) (lf 1225005488064790536)) (node (lf 65424633159703) (lf 11811553307) (lf 65424633159703) (lf 65424633159703)) (lf 7449944167) (lf 3375485)) (node (node (lf 48929945346057) (lf 86867861635102) (lf 48929945346057) (lf 48929945346057)) (node (lf 499765) (lf 1071953478740197424) (lf 499765) (lf 499765)) (lf 2007283) (lf 864776894657355804)) (node (node (lf 11611185285) (lf 963870381587398710) (lf 11611185285) (lf 11611185285)) (node (lf 1663115) (lf 9127657480) (lf 1663115) (lf 1663115)) (lf 3277077) (lf 963869287243235380))))) (node (node (node (node (node (lf 155653) (lf 864791188308672547) (lf 155653) (lf 155653)) (node (lf 99517413499013) (lf 105559559307328) (lf 99517413499013) (lf 99517413499013)) (node (lf 1827015) (lf 82472767504396) (lf 1827015) (lf 1827015)) (lf 3408153)) (node (node (lf 40133315338247) (lf 864790088797028368) (lf 40133315338247) (lf 40133315338247)) (node (lf 96218744414351) (lf 16845488142) (lf 96218744414351) (lf 96218744414351)) (node (lf 1827019) (lf 129754720993336) (lf 1827019) (lf 1827019)) (lf 3293511)) (node (node (lf 1220629) (lf 6420178592157042720796) (lf 1220629) (lf 1220629)) (node (lf 135801968418967) (lf 13154607172) (lf 135801968418967) (lf 135801968418967)) (lf 7449927751) (lf 3539325)) (node (node (lf 48932092846089) (lf 819750801236213806) (lf 48932092846089) (lf 48932092846089)) (node (lf 12685058221) (lf 891813891691561016) (lf 12685058221) (lf 12685058221)) (lf 2023543) (lf 107212853280796))) (node (node (node (lf 1335435) (lf 13087014984) (lf 1335435) (lf 1335435)) (node (lf 100617059360903) (lf 1130493675550572552) (lf 100617059360903) (lf 100617059360903)) (node (lf 14564237461) (lf 101164599672846) (lf 14564237461) (lf 14564237461)) (lf 3227941)) (node (node (lf 13624254603) (lf 117654187327504) (lf 13624254603) (lf 13624254603)) (node (lf 12953460911) (lf 137998239596558) (lf 12953460911) (lf 12953460911)) (node (lf 778271) (lf 17181638744) (lf 778271) (lf 778271)) (lf 3375457)) (node (node (lf 10268876933) (lf 7084333436405832597532) (lf 10268876933) (lf 10268876933)) (node (lf 101717107974297) (lf 2097179) (lf 101717107974297) (lf 101717107974297)) (lf 197919140249672) (lf 107214463729680)) (node (node (lf 972878684850667656) (lf 105564659613760) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 175926222979120) (lf 1071964473856475204) (lf 175926222979120) (lf 175926222979120)) (lf 17249001689) (lf 963857187447791646))) (node (node (node (lf 9463472261) (lf 83569326358544) (lf 9463472261) (lf 9463472261)) (node (lf 101166882275464) (lf 698139315498287116) (lf 101166882275464) (lf 101166882275464)) (node (lf 65426781003799) (lf 738671709728833556) (lf 65426781003799) (lf 65426781003799)) (lf 3244337)) (node (node (lf 94568470126730) (lf 711652310450946072) (lf 94568470126730) (lf 94568470126730)) (node (lf 1482805) (lf 1130533258775068692) (lf 1482805) (lf 1482805)) (lf 1892581) (lf 3260777)) (node (node (lf 47832447049751) (lf 963856087936237596) (lf 47832447049751) (lf 47832447049751)) (node (lf 12953526425) (lf 1130538757407031332) (lf 12953526425) (lf 12953526425)) (lf 7449960495) (lf 810737553325326360)) (node (node (lf 990878240020267148) (lf 819750796135940142) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 11953940559313576148996) (lf 118757658525784) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 25502253116) (lf 11543347235))) (node (node (node (lf 2617368583) (lf 963857187447488528) (lf 2617368583) (lf 2617368583)) (node (lf 8707709976289488486540) (lf 1130522263121756172) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 48934106505241) (lf 130853024677926) (lf 48934106505241) (lf 48934106505241)) (lf 3350935)) (node (node (lf 11745222791) (lf 810731500642664472) (lf 11745222791) (lf 11745222791)) (node (lf 6936804533563976614036) (lf 1130522263792844822) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 7852564549) (lf 3482023)) (node (node (lf 6715326495144419672198) (lf 7084360459103108497438) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1466523) (lf 1130538757541249062) (lf 1466523) (lf 1466523)) (lf 7986913395) (lf 107212585041944)) (node (node (lf 352291) (lf 864790090944610356) (lf 352291) (lf 352291)) (node (lf 57729259986953) (lf 1130538762373087342) (lf 57729259986953) (lf 57729259986953)) (lf 3547567) (lf 95668451147822)))) (node (node (node (node (lf 548883) (lf 100062001127478) (lf 548883) (lf 548883)) (node (lf 30239724199943) (lf 117653516157000) (lf 30239724199943) (lf 30239724199943)) (node (lf 1958031) (lf 101164465455116) (lf 1958031) (lf 1958031)) (lf 3440925)) (node (node (lf 9740205138888510980100) (lf 98962489376784) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 8781505959783715651750) (lf 1130494775464869902) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 2056403) (lf 118760409858116) (lf 2056403) (lf 2056403)) (lf 3391821)) (node (node (lf 29139004465157) (lf 7895918118056491204636) (lf 29139004465157) (lf 29139004465157)) (node (lf 9076653869361651925142) (lf 16845946950) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 6912794663) (lf 3441023)) (node (node (lf 10330573028832560988168) (lf 95669055127598) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 12953575607) (lf 1130533261190987832) (lf 12953575607) (lf 12953575607)) (lf 7986798647) (lf 89620667432988))) (node (node (node (lf 7158066364012550996100) (lf 117654187327555) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12416508069) (lf 882790748243132424) (lf 12416508069) (lf 12416508069)) (node (lf 16443482261) (lf 129751902421006) (lf 16443482261) (lf 16443482261)) (lf 3162407)) (node (node (lf 15944059559947) (lf 6715317487938654404632) (lf 15944059559947) (lf 15944059559947)) (node (lf 1450157) (lf 1130538755930636302) (lf 1450157) (lf 1450157)) (node (lf 193520556818520) (lf 135255768875116) (lf 193520556818520) (lf 193520556818520)) (lf 3490145)) (node (node (lf 12147990677) (lf 7084360458003596869660) (lf 12147990677) (lf 12147990677)) (node (lf 12953526455) (lf 828752501791981604) (lf 12953526455) (lf 12953526455)) (lf 7449960523) (lf 6442737680)) (node (node (lf 221203) (lf 11543511112) (lf 221203) (lf 221203)) (node (lf 1153027620231119024) (lf 140754334285892) (lf 1153027620231119024) (lf 1153027620231119024)) (lf 16443449529) (lf 95669055676462))) (node (node (node (lf 10000375941) (lf 810733698323546128) (lf 10000375941) (lf 10000375941)) (node (lf 10994736874783047434250) (lf 16845471756) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 103367511432038389123694614) (lf 10067181590) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 3391797)) (node (node (lf 17043571204107) (lf 864785696656195608) (lf 17043571204107) (lf 17043571204107)) (node (lf 64325255864357) (lf 1130538756333289492) (lf 64325255864357) (lf 64325255864357)) (lf 1925351) (lf 3195245)) (node (node (lf 100615582834835) (lf 819749700785061918) (lf 100615582834835) (lf 100615582834835)) (node (lf 417835) (lf 882796796832153638) (lf 417835) (lf 417835)) (lf 16040943791) (lf 819744752580083736)) (node (node (lf 1302559) (lf 95662612480046) (lf 1302559) (lf 1302559)) (node (lf 12027736550504451858498) (lf 1130537661385048152) (lf 12027736550504451858498) (lf 12027736550504451858498)) (lf 25636487262) (lf 117659287601219))) (node (node (node (lf 4765048839) (lf 100067101294608) (lf 4765048839) (lf 4765048839)) (node (lf 26941189349415) (lf 1130533258238197772) (lf 26941189349415) (lf 26941189349415)) (node (lf 1777879) (lf 107763951239216) (lf 1777879) (lf 1777879)) (lf 3473729)) (node (node (lf 26939175854093) (lf 819738699897421848) (lf 26939175854093) (lf 26939175854093)) (node (lf 9002857884217955877012) (lf 1130534358420930582) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 15906676933) (lf 3211639)) (node (node (lf 7896026205551489900678) (lf 819741998700740638) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 2056347) (lf 1130511270421233712) (lf 2056347) (lf 2056347)) (lf 16577880275) (lf 107213927710748)) (node (node (lf 1400995) (lf 98962489573428) (lf 1400995) (lf 1400995)) (node (lf 57730333745161) (lf 81372987424776) (lf 57730333745161) (lf 57730333745161)) (lf 3293449) (lf 878301994975412276)))) (node (node (node (node (lf 1204357) (lf 105558217089088) (lf 1204357) (lf 1204357)) (node (lf 10847144907794593103878) (lf 137999715434523) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1761491) (lf 9396092940) (lf 1761491) (lf 1761491)) (lf 3359007)) (node (node (lf 10268778631) (lf 100062001020944) (lf 10268778631) (lf 10268778631)) (node (lf 8781505959233624260750) (lf 1130511268139532302) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 9224371956932425629850) (lf 13288407110) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3424599)) (node (node (lf 10268876947) (lf 819749700650844188) (lf 10268876947) (lf 10268876947)) (node (lf 1515577) (lf 1269864) (lf 1515577) (lf 1515577)) (lf 16577781959) (lf 107212584452112)) (node (node (lf 119307280507017) (lf 98967589847092) (lf 119307280507017) (lf 119307280507017)) (node (lf 12819292319) (lf 891820488761327684) (lf 12819292319) (lf 12819292319)) (lf 16577880247) (lf 94568603738142))) (node (node (node (lf 2483101701) (lf 94568200732688) (lf 2483101701) (lf 2483101701)) (node (lf 12416589989) (lf 1130522262853320712) (lf 12416589989) (lf 12416589989)) (node (lf 1098999269854691476) (lf 96766955749396) (lf 1098999269854691476) (lf 1098999269854691476)) (lf 3326247)) (node (node (lf 42333143932933) (lf 774706007527112728) (lf 42333143932933) (lf 42333143932933)) (node (lf 3691421747) (lf 1130493676355878932) (lf 3691421747) (lf 3691421747)) (node (lf 23623114840) (lf 828759095439196208) (lf 23623114840) (lf 23623114840)) (lf 3195235)) (node (node (lf 17044108140563) (lf 819740899189112860) (lf 17044108140563) (lf 17044108140563)) (node (lf 12953526453) (lf 1130512369127571492) (lf 12953526453) (lf 12953526453)) (lf 1941613) (lf 702645109250031640)) (node (node (lf 1269899) (lf 6715425586424339398702) (lf 1269899) (lf 1269899)) (node (lf 614467) (lf 138001997692998) (lf 614467) (lf 614467)) (lf 135256306548920) (lf 107214464712756))) (node (node (node (lf 13221666949) (lf 85767007469584) (lf 13221666949) (lf 13221666949)) (node (lf 11745452171) (lf 792718755963994124) (lf 11745452171) (lf 11745452171)) (node (lf 9076798002144061571270) (lf 101166076067876) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3506487)) (node (node (lf 25840603750411) (lf 6641611576436974796824) (lf 25840603750411) (lf 25840603750411)) (node (lf 93091568025198314593337364) (lf 1130493676490096662) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 1876069) (lf 3342701)) (node (node (lf 118208171548823) (lf 963864888861179934) (lf 118208171548823) (lf 118208171548823)) (node (lf 1548459) (lf 1130522264866586662) (lf 1548459) (lf 1548459)) (lf 16040943791) (lf 864780748853870616)) (node (node (lf 855771350710796430) (lf 963865984212058158) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 15503909063) (lf 130852286480488) (lf 15503909063) (lf 15503909063)) (lf 3187075) (lf 810743593928343587))) (node (node (node (lf 13355786375) (lf 117659287601168) (lf 13355786375) (lf 13355786375)) (node (lf 61026184060967) (lf 1130537656284774412) (lf 61026184060967) (lf 61026184060967)) (node (lf 778267) (lf 129754184122416) (lf 778267) (lf 778267)) (lf 3195205)) (node (node (lf 1224988445433233416) (lf 864774696439644184) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 65424767508519) (lf 16845668388) (lf 65424767508519) (lf 65424767508519)) (lf 15369543845) (lf 3449251)) (node (node (lf 31337759301653) (lf 7896071241543333707806) (lf 31337759301653) (lf 31337759301653)) (node (lf 4362575901) (lf 96767425970224) (lf 4362575901) (lf 4362575901)) (lf 7852679221) (lf 810733699330375708)) (node (node (lf 1315106069256880132) (lf 7896071254737473241142) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 1663051) (lf 107761266884616) (lf 1663051) (lf 1663051)) (lf 3244303) (lf 107214463893556)))) (node (node (node (node (lf 1204359) (lf 105564055797824) (lf 1204359) (lf 1204359)) (node (lf 15503581351) (lf 1130485978969063432) (lf 15503581351) (lf 15503581351)) (node (lf 14430134419) (lf 82472901722126) (lf 14430134419) (lf 14430134419)) (lf 3490079)) (node (node (lf 2885787659) (lf 105559559241744) (lf 2885787659) (lf 2885787659)) (node (lf 167129056133136) (lf 972862741193359374) (lf 167129056133136) (lf 167129056133136)) (node (lf 794719) (lf 14496366680) (lf 794719) (lf 794719)) (lf 3391835)) (node (node (lf 86321931657349) (lf 963864888726962204) (lf 86321931657349) (lf 86321931657349)) (node (lf 35737953542169) (lf 16846274670) (lf 35737953542169) (lf 35737953542169)) (lf 197919140266084) (lf 11544059920)) (node (node (lf 828746454143238280) (lf 100067101474870) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1441187618913452080) (lf 107762542248004) (lf 1441187618913452080) (lf 1441187618913452080)) (lf 1112522164304265398) (lf 878307491057238046))) (node (node (node (lf 4630618117) (lf 864774695634010128) (lf 4630618117) (lf 4630618117)) (node (lf 828759099600830600) (lf 1130534357481406472) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 1761367) (lf 9932963860) (lf 1761367) (lf 1761367)) (lf 3359023)) (node (node (lf 95118293049477) (lf 7084261376612771282968) (lf 95118293049477) (lf 95118293049477)) (node (lf 16308936883) (lf 891797948303196180) (lf 16308936883) (lf 16308936883)) (node (lf 843843) (lf 140749837238328) (lf 843843) (lf 843843)) (lf 3342691)) (node (node (lf 47832447000599) (lf 864776895462899740) (lf 47832447000599) (lf 47832447000599)) (node (lf 1515701) (lf 1130533259848810532) (lf 1515701) (lf 1515701)) (lf 15906726061) (lf 107213927677976)) (node (node (lf 1279055281468424212) (lf 810743596881182766) (lf 1279055281468424212) (lf 1279055281468424212)) (node (lf 1663171) (lf 1130534361642156102) (lf 1663171) (lf 1663171)) (lf 2056427) (lf 105564660326464))) (node (node (node (lf 1543577607) (lf 783713199668314128) (lf 1543577607) (lf 1543577607)) (node (lf 130303739076749) (lf 1130511268005314572) (lf 130303739076749) (lf 130303739076749)) (node (lf 9076798002144061472918) (lf 17181212708) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3359035)) (node (node (lf 10671480971) (lf 7895990173451506008088) (lf 10671480971) (lf 10671480971)) (node (lf 134702591025317) (lf 882790749182656534) (lf 134702591025317) (lf 134702591025317)) (lf 7047258149) (lf 3260783)) (node (node (lf 118208171532435) (lf 783713201681711134) (lf 118208171532435) (lf 118208171532435)) (node (lf 1564843) (lf 1130533259983028262) (lf 1564843) (lf 1564843)) (lf 17248919729) (lf 83567984533528)) (node (node (lf 8191210140077751713934) (lf 7896026217641687826484) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 57729259987013) (lf 135250333057128) (lf 57729259987013) (lf 57729259987013)) (lf 3326211) (lf 864786796906020910))) (node (node (node (lf 11208417415) (lf 95662343831568) (lf 11208417415) (lf 11208417415)) (node (lf 61026049777679) (lf 1130484879860072462) (lf 61026049777679) (lf 61026049777679)) (node (lf 1810635) (lf 107764488110136) (lf 1810635) (lf 1810635)) (lf 3162439)) (node (node (lf 1543675923) (lf 963853888912982040) (lf 1543675923) (lf 1543675923)) (node (lf 11437233557518980268054) (lf 11812429872) (lf 11437233557518980268054) (lf 11437233557518980268054)) (lf 7986815079) (lf 3391869)) (node (node (lf 48932092846103) (lf 963857187447865374) (lf 48932092846103) (lf 48932092846103)) (node (lf 499741) (lf 1130537658700693552) (lf 499741) (lf 499741)) (lf 16443662517) (lf 864776894858919964)) (node (node (lf 15369347237) (lf 100062001201206) (lf 15369347237) (lf 15369347237)) (node (lf 59928551661581) (lf 17180983304) (lf 59928551661581) (lf 59928551661581)) (lf 3162391) (lf 963869282075697204))))) (node (node (node (node (node (lf 286727) (lf 864791194952532022) (lf 286727) (lf 286727)) (node (lf 125906229502117) (lf 963875879145537600) (lf 125906229502117) (lf 125906229502117)) (node (lf 1958087) (lf 90169349013516) (lf 1958087) (lf 1958087)) (lf 3424537)) (node (node (lf 13745036271621) (lf 98960878764048) (lf 13745036271621) (lf 13745036271621)) (node (lf 105015105872015) (lf 738675560569667598) (lf 105015105872015) (lf 105015105872015)) (node (lf 2056415) (lf 134152767569976) (lf 2056415) (lf 2056415)) (lf 3342663)) (node (node (lf 15944596496403) (lf 6715326497336932417564) (lf 15944596496403) (lf 15944596496403)) (node (lf 135801968320663) (lf 16845930564) (lf 135801968320663) (lf 135801968320663)) (lf 7449927719) (lf 3359103)) (node (node (lf 10330428896601853558792) (lf 864786797510000686) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 12685058205) (lf 1130512370469748792) (lf 12685058205) (lf 12685058205)) (lf 7986896983) (lf 963859940924637212))) (node (node (node (lf 1597579) (lf 117653516156963) (lf 1597579) (lf 1597579)) (node (lf 127005875364007) (lf 1130494775062216712) (lf 127005875364007) (lf 127005875364007)) (node (lf 16443449493) (lf 108861181181966) (lf 16443449493) (lf 16443449493)) (lf 3260709)) (node (node (lf 11476787339) (lf 774704908015468568) (lf 11476787339) (lf 11476787339)) (node (lf 1450159) (lf 1062934733740933134) (lf 1450159) (lf 1450159)) (node (lf 1827031) (lf 15838576744) (lf 1827031) (lf 1827031)) (lf 3408225)) (node (node (lf 12147957909) (lf 7895990175650529263644) (lf 12147957909) (lf 12147957909)) (node (lf 12416639157) (lf 2097307) (lf 12416639157) (lf 12416639157)) (lf 1925227) (lf 100060054863888)) (node (node (lf 972878684850651272) (lf 963875884916981824) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 869299194305118384) (lf 1130534361507938372) (lf 869299194305118384) (lf 869299194305118384)) (lf 17249001657) (lf 89620801650718))) (node (node (node (lf 10000343173) (lf 711654505045000208) (lf 10000343173) (lf 10000343173)) (node (lf 101166882259080) (lf 1130484879725854732) (lf 101166882259080) (lf 101166882259080)) (node (lf 65426780905495) (lf 96767089967126) (lf 65426780905495) (lf 65426780905495)) (lf 3260721)) (node (node (lf 774704907278172292) (lf 783720903363379224) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 64325255864371) (lf 1071941933398343700) (lf 64325255864371) (lf 64325255864371)) (lf 1925349) (lf 3309929)) (node (node (lf 84022336846697872777953286) (lf 963856088607408156) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1515673) (lf 792724804284579878) (lf 1515673) (lf 1515673)) (lf 7449927727) (lf 810731500307120152)) (node (node (lf 990895282651873428) (lf 864786791067549742) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 11953940561512599404548) (lf 138003205652568) (lf 11953940561512599404548) (lf 11953940561512599404548)) (lf 208914994790460) (lf 11544059980))) (node (node (node (lf 4764852231) (lf 86867861291024) (lf 4764852231) (lf 4764852231)) (node (lf 8707709974640019669132) (lf 85221547245580) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 53332287234073) (lf 134151559610406) (lf 53332287234073) (lf 53332287234073)) (lf 3375425)) (node (node (lf 11745353871) (lf 7896017195049270280216) (lf 11745353871) (lf 11745353871)) (node (lf 9002857885867424759972) (lf 85222218334230) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 7852564517) (lf 3178869)) (node (node (lf 7895918115861830975622) (lf 810734799445983262) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 2056371) (lf 140754334040102) (lf 2056371) (lf 2056371)) (lf 7986896947) (lf 734173611149213724)) (node (node (lf 417827) (lf 963869282075738164) (lf 417827) (lf 417827)) (node (lf 57730333745221) (lf 1130538762775740532) (lf 57730333745221) (lf 57730333745221)) (lf 3178761) (lf 95663954616366)))) (node (node (node (node (lf 77978150488493595035746308) (lf 107214598307894) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 56628540203047) (lf 6443073608) (lf 56628540203047) (lf 56628540203047)) (node (lf 16040648847) (lf 107761535320076) (lf 16040648847) (lf 16040648847)) (lf 3473693)) (node (node (lf 9740205143286557491204) (lf 864791188308672528) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 8781442908838841073806) (lf 792718756098211854) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1728667) (lf 13154189380) (lf 1728667) (lf 1728667)) (lf 3277139)) (node (node (lf 10182836929063844724740) (lf 711654509474201628) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 9076626847213796245654) (lf 14496235547) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 16577847527) (lf 3506559)) (node (node (lf 10330573028832560971784) (lf 819754099771097140) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 12953575599) (lf 1130534360702631992) (lf 12953575599) (lf 12953575599)) (lf 7986667575) (lf 85768349966364))) (node (node (node (lf 1089541) (lf 117660831187030) (lf 1089541) (lf 1089541)) (node (lf 11208532105) (lf 1130511267736879112) (lf 11208532105) (lf 11208532105)) (node (lf 16443285653) (lf 134149948997646) (lf 16443285653) (lf 16443285653)) (lf 3211559)) (node (node (lf 42333143932939) (lf 7084252369413516525592) (lf 42333143932939) (lf 42333143932939)) (node (lf 12953460909) (lf 1130485979774369812) (lf 12953460909) (lf 12953460909)) (node (lf 193520556818520) (lf 17181818990) (lf 193520556818520) (lf 193520556818520)) (lf 3514795)) (node (node (lf 12147925125) (lf 810733699934355484) (lf 12147925125) (lf 12147925125)) (node (lf 12416639129) (lf 1130504672546062372) (lf 12416639129) (lf 12416639129)) (lf 7449960491) (lf 6442999824)) (node (node (lf 1286299) (lf 117659287601228) (lf 1286299) (lf 1286299)) (node (lf 1153027620096901296) (lf 1130522267014070342) (lf 1153027620096901296) (lf 1153027620096901296)) (lf 17248755897) (lf 95669054890030))) (node (node (node (lf 11074117765) (lf 819740897712504848) (lf 11074117765) (lf 11074117765)) (node (lf 11745468587) (lf 738675560435449868) (lf 11745468587) (lf 11745468587)) (node (lf 135804250415303) (lf 7305658333195195957270) (lf 135804250415303) (lf 135804250415303)) (lf 3424565)) (node (node (lf 25839664226315) (lf 94568201158680) (lf 25839664226315) (lf 25839664226315)) (node (lf 64325255864341) (lf 10066550806) (lf 64325255864341) (lf 64325255864341)) (lf 1892547) (lf 3244397)) (node (node (lf 118207768879251) (lf 864785697058848798) (lf 118207768879251) (lf 118207768879251)) (node (lf 1414163271698956314) (lf 1130511269750145062) (lf 1414163271698956314) (lf 1414163271698956314)) (lf 1958119) (lf 819738699561877528)) (node (node (lf 1288046537603203086) (lf 95663954657326) (lf 1288046537603203086) (lf 1288046537603203086)) (node (lf 12027736542807803314182) (lf 1130538760896692312) (lf 12027736542807803314182) (lf 12027736542807803314182)) (lf 210014640652382) (lf 11544060000))) (node (node (node (lf 9597689991) (lf 105564659515408) (lf 9597689991) (lf 9597689991)) (node (lf 26941189349391) (lf 1071941932861472780) (lf 26941189349391) (lf 26941189349391)) (node (lf 14564384921) (lf 108863462883376) (lf 14564384921) (lf 14564384921)) (lf 3506497)) (node (node (lf 26939175854089) (lf 819738700165857304) (lf 26939175854089) (lf 26939175854089)) (node (lf 9002857885867424645268) (lf 1130537656955863062) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 15906676901) (lf 3252619)) (node (node (lf 7896026205551422750854) (lf 7896026205547059920926) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 9224227824150015983770) (lf 891809493645049904) (lf 9224227824150015983770) (lf 9224227824150015983770)) (lf 16577880243) (lf 783715955829489692)) (node (node (lf 1466531) (lf 963869282746941492) (lf 1466531) (lf 1466531)) (node (lf 12101460469257547055112) (lf 6124994647185017716744) (lf 12101460469257547055112) (lf 12101460469257547055112)) (lf 3326217) (lf 864790095440904244)))) (node (node (node (node (lf 1335429) (lf 963875879145439267) (lf 1335429) (lf 1335429)) (node (lf 10847144912192639614982) (lf 698134917183275016) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1990867) (lf 134149814779916) (lf 1990867) (lf 1990867)) (lf 3408159)) (node (node (lf 10268778629) (lf 105557948629008) (lf 10268778629) (lf 10268778629)) (node (lf 1450033) (lf 891790796242771982) (lf 1450033) (lf 1450033)) (node (lf 1810589) (lf 134153707094086) (lf 1810589) (lf 1810589)) (lf 3490135)) (node (node (lf 99516339626131) (lf 864785696924631068) (lf 99516339626131) (lf 99516339626131)) (node (lf 35737953558581) (lf 2056296) (lf 35737953558581) (lf 35737953558581)) (lf 16577781927) (lf 85766403489808)) (node (node (lf 119307280490633) (lf 963869287847215156) (lf 119307280490633) (lf 119307280490633)) (node (lf 12819226783) (lf 1130512371275055172) (lf 12819226783) (lf 12819226783)) (lf 16577781975) (lf 810737553727979550))) (node (node (node (lf 4630585349) (lf 783709901133381648) (lf 4630585349) (lf 4630585349)) (node (lf 11879620745) (lf 137997836943368) (lf 11879620745) (lf 11879620745)) (node (lf 1098997070428668052) (lf 101165002326036) (lf 1098997070428668052) (lf 1098997070428668052)) (lf 3162411)) (node (node (lf 9887580933094851559428) (lf 6420178589958019465240) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 92487031301390908245950482) (lf 1130494775867523092) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 843877) (lf 8781478938181588418608) (lf 843877) (lf 843877)) (lf 3228003)) (node (node (lf 17044108140551) (lf 7896026204447548293148) (lf 17044108140551) (lf 17044108140551)) (node (lf 106115288703129) (lf 1130522264732368932) (lf 106115288703129) (lf 106115288703129)) (lf 7315742797) (lf 711652308504789016)) (node (node (lf 1286173) (lf 7084360467899201519662) (lf 1286173) (lf 1286173)) (node (lf 680003) (lf 1062958374113345606) (lf 680003) (lf 680003)) (lf 140753998905528) (lf 100067102187574))) (node (node (node (lf 13221798021) (lf 963856087935844368) (lf 13221798021) (lf 13221798021)) (node (lf 15772016811) (lf 828747552983023628) (lf 15772016811) (lf 15772016811)) (node (lf 8191327264458147414166) (lf 108862657576996) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3178809)) (node (node (lf 81604190059559036492267526) (lf 6715398552731947221016) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 93091568025198314593222676) (lf 1130494776001740822) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (lf 7315726437) (lf 3162479)) (node (node (lf 100615582834823) (lf 94568603975710) (lf 100615582834823) (lf 100615582834823)) (node (lf 1548443) (lf 91269867831334) (lf 1548443) (lf 1548443)) (lf 1958125) (lf 864774695835664408)) (node (node (lf 999886538786652302) (lf 7084369478396991160372) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 14430036103) (lf 138004682096744) (lf 14430036103) (lf 14430036103)) (lf 3227907) (lf 810743601377476654))) (node (node (node (lf 10134610055) (lf 11543511056) (lf 10134610055) (lf 10134610055)) (node (lf 61026184060943) (lf 1107970729880502284) (lf 61026184060943) (lf 61026184060943)) (node (lf 1558297153620230170) (lf 134152230699056) (lf 1558297153620230170) (lf 1558297153620230170)) (lf 3227973)) (node (node (lf 1225005488064806924) (lf 7896071238244798824472) (lf 1225005488064806924) (lf 1225005488064806924)) (node (lf 65424767508503) (lf 11141341222) (lf 65424767508503) (lf 65424767508503)) (lf 1099008066820014244) (lf 3187075)) (node (node (lf 48929945346069) (lf 864777996316704798) (lf 48929945346069) (lf 48929945346069)) (node (lf 532541) (lf 138000521297968) (lf 532541) (lf 532541)) (lf 7852564533) (lf 819744752848519196)) (node (node (lf 10773348927598900822020) (lf 864791190456238134) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 12175328511995280900106) (lf 108860778528776) (lf 12175328511995280900106) (lf 12175328511995280900106)) (lf 3408145) (lf 98961147199523)))) (node (node (node (node (lf 1335431) (lf 105559559266368) (lf 1335431) (lf 1335431)) (node (lf 12282290311) (lf 10402988040) (lf 12282290311) (lf 12282290311)) (node (lf 16443400389) (lf 90169483231246) (lf 16443400389) (lf 16443400389)) (lf 3522847)) (node (node (lf 2885804043) (lf 117653516124176) (lf 2885804043) (lf 2885804043)) (node (lf 11879702701) (lf 1130522263255973902) (lf 11879702701) (lf 11879702701)) (node (lf 6510338079) (lf 129756868477016) (lf 6510338079) (lf 6510338079)) (lf 3490139)) (node (node (lf 99516339658901) (lf 94568469757980) (lf 99516339658901) (lf 99516339658901)) (node (lf 1405154423445291032) (lf 16375832692) (lf 1405154423445291032) (lf 1405154423445291032)) (lf 1621353597059760200) (lf 13087637520)) (node (node (lf 972861642219094152) (lf 963870387358842934) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 1441187618913452080) (lf 138001863475268) (lf 1441187618913452080) (lf 1441187618913452080)) (lf 17249001717) (lf 89620801454110))) (node (node (node (lf 2483200005) (lf 83567715745808) (lf 2483200005) (lf 2483200005)) (node (lf 101166882275492) (lf 1130537656016338952) (lf 101166882275492) (lf 101166882275492)) (node (lf 65426915254343) (lf 134150351650836) (lf 65426915254343) (lf 65426915254343)) (lf 3408175)) (node (node (lf 774704907278172292) (lf 711652308840333336) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 12282388627) (lf 1130512368053829652) (lf 12282388627) (lf 12282388627)) (lf 876611) (lf 3178857)) (node (node (lf 30238650327059) (lf 7896071240443822080028) (lf 30238650327059) (lf 30238650327059)) (node (lf 12416622745) (lf 1071946881670430756) (lf 12416622745) (lf 12416622745)) (lf 15906676909) (lf 783709901133471768)) (node (node (lf 1279055281468424204) (lf 7084369475098456277038) (lf 1279055281468424204) (lf 1279055281468424204)) (node (lf 1728707) (lf 1130537660177088582) (lf 1728707) (lf 1728707)) (lf 25502318700) (lf 105564659540032))) (node (node (node (lf 2617319431) (lf 810734797835190288) (lf 2617319431) (lf 2617319431)) (node (lf 6936768500368374268044) (lf 891797947766325260) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1777753) (lf 101166210285606) (lf 1777753) (lf 1777753)) (lf 3391803)) (node (node (lf 11745222795) (lf 783709904489005080) (lf 11745222795) (lf 11745222795)) (node (lf 103915996881045) (lf 1130511268676403222) (lf 103915996881045) (lf 103915996881045)) (lf 7852630117) (lf 3285391)) (node (node (lf 100615985488007) (lf 7895990176750040891422) (lf 100615985488007) (lf 100615985488007)) (node (lf 1564827) (lf 1071947981182058534) (lf 1564827) (lf 1564827)) (lf 1941681) (lf 963853888912908312)) (node (node (lf 1335331) (lf 819754094670823476) (lf 1335331) (lf 1335331)) (node (lf 40136939708425) (lf 138005219033192) (lf 40136939708425) (lf 40136939708425)) (lf 3350935) (lf 95668450951214))) (node (node (node (lf 13355901063) (lf 963865983540641808) (lf 13355901063) (lf 13355901063)) (node (lf 11142049619144025096206) (lf 698140415144149006) (lf 11142049619144025096206) (lf 11142049619144025096206)) (node (lf 2056413) (lf 108863999754296) (lf 2056413) (lf 2056413)) (lf 3211591)) (node (node (lf 10134659219) (lf 83569326784536) (lf 10134659219) (lf 10134659219)) (node (lf 11437512781245968695334) (lf 16845766704) (lf 11437512781245968695334) (lf 11437512781245968695334)) (lf 7047274567) (lf 3416479)) (node (node (lf 31337759285257) (lf 86867861667870) (lf 31337759285257) (lf 31337759285257)) (node (lf 12953559221) (lf 1130538758212337712) (lf 12953559221) (lf 12953559221)) (lf 2007269) (lf 878307490923020316)) (node (node (lf 12148056197) (lf 963870382258569270) (lf 12148056197) (lf 12148056197)) (node (lf 1495237412451287052) (lf 7305658325498614562824) (lf 1495237412451287052) (lf 1495237412451287052)) (lf 3227927) (lf 98966986031156))))) (node (node (node (node (node (lf 548871) (lf 864791188510081078) (lf 548871) (lf 548871)) (node (lf 8412526040113556504708) (lf 105559559340096) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1630351) (lf 91268860657676) (lf 1630351) (lf 1630351)) (lf 3375389)) (node (node (lf 40133852274697) (lf 98961147199504) (lf 40133852274697) (lf 40133852274697)) (node (lf 131403384938639) (lf 1130493675953225742) (lf 131403384938639) (lf 131403384938639)) (node (lf 1826971) (lf 17181376568) (lf 1826971) (lf 1826971)) (lf 3457353)) (node (node (lf 29139004465171) (lf 7084261378811794538524) (lf 29139004465171) (lf 29139004465171)) (node (lf 7010591510958326464662) (lf 13288128539) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 7986798663) (lf 3383707)) (node (node (lf 10330573011789929414664) (lf 95669054963758) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 12684992669) (lf 1130522266074546232) (lf 12684992669) (lf 12684992669)) (lf 7986896951) (lf 963856087936163868))) (node (node (node (lf 1335443) (lf 6443073603) (lf 1335443) (lf 1335443)) (node (lf 8486322024707295297670) (lf 1130500272620437512) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 16443482309) (lf 118756785979406) (lf 16443482309) (lf 16443482309)) (lf 3309861)) (node (node (lf 7453250302387237781643) (lf 6420169582758764707864) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 12953460911) (lf 1071941932995690510) (lf 12953460911) (lf 12953460911)) (node (lf 14967038111) (lf 16375513192) (lf 14967038111) (lf 14967038111)) (lf 3440993)) (node (node (lf 99516339626117) (lf 783712103512260636) (lf 99516339626117) (lf 99516339626117)) (node (lf 12953526455) (lf 2097403) (lf 12953526455) (lf 12953526455)) (lf 7449976939) (lf 105557613084688)) (node (node (lf 237595) (lf 105564659777600) (lf 237595) (lf 237595)) (node (lf 1153027620231151800) (lf 1130537660042870852) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 17248985305) (lf 86867861594142))) (node (node (node (lf 11074084997) (lf 94568469200912) (lf 11074084997) (lf 11074084997)) (node (lf 1400875) (lf 698140415009931276) (lf 1400875) (lf 1400875)) (node (lf 103367511432038939215151174) (lf 107762206408726) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3309873)) (node (node (lf 94568470126724) (lf 810742501127651352) (lf 94568470126724) (lf 94568470126724)) (node (lf 64324987412501) (lf 1130534358286712852) (lf 64324987412501) (lf 64324987412501)) (lf 1876163) (lf 3342697)) (node (node (lf 84023517546404981246148614) (lf 783720903766032414) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 499755) (lf 1130500274633703462) (lf 499755) (lf 499755)) (lf 1648378493627318318) (lf 878300893584719896)) (node (node (lf 990895282651873420) (lf 7896071250339426730030) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 15369543813) (lf 1130533263338471512) (lf 15369543813) (lf 15369543813)) (lf 25636552814) (lf 13087637580))) (node (node (node (lf 2617434119) (lf 95669054717968) (lf 2617434119) (lf 2617434119)) (node (lf 8707709976289488437388) (lf 137998105378828) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1549291054346977304) (lf 17181229094) (lf 1549291054346977304) (lf 1549291054346977304)) (lf 3408193)) (node (node (lf 783713206178758790) (lf 810731502253277208) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 9002857885867424759956) (lf 137998776467478) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 6778560549) (lf 3277173)) (node (node (lf 7896026205551489900690) (lf 810734800788160542) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 1400987) (lf 1130504673351368752) (lf 1400987) (lf 1400987)) (lf 16577896691) (lf 711654507528044572)) (node (node (lf 1351843) (lf 98962489540660) (lf 1351843) (lf 1351843)) (node (lf 48933166948361) (lf 76974940848136) (lf 48933166948361) (lf 48933166948361)) (lf 3211529) (lf 107214061436974)))) (node (node (node (node (lf 1106053) (lf 105557948653632) (lf 1106053) (lf 1106053)) (node (lf 10846928735012479320070) (lf 117654187327560) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1071978770662473870) (lf 108861046964236) (lf 1071978770662473870) (lf 1071978770662473870)) (lf 3490077)) (node (node (lf 9740205143287027277830) (lf 100060658843664) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 8781505959783715651726) (lf 1130504671069667342) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 2056395) (lf 17181474884) (lf 2056395) (lf 2056395)) (lf 3359063)) (node (node (lf 86321931657363) (lf 783720903631814684) (lf 86321931657363) (lf 86321931657363)) (node (lf 9076653869361651826838) (lf 14496784472) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 16040911047) (lf 3539327)) (node (node (lf 84122774184073) (lf 864790096044884020) (lf 84122774184073) (lf 84122774184073)) (node (lf 12953575583) (lf 1130537659237564472) (lf 12953575583) (lf 12953575583)) (lf 13798700558169410289718) (lf 107212853477404))) (node (node (node (lf 872488965) (lf 702645106632753168) (lf 872488965) (lf 872488965)) (node (lf 11879637129) (lf 891797947497889800) (lf 11879637129) (lf 11879637129)) (node (lf 1098999269854691524) (lf 135249460641806) (lf 1098999269854691524) (lf 1098999269854691524)) (lf 3260711)) (node (node (lf 42332338626565) (lf 7895909108658213191704) (lf 42332338626565) (lf 42332338626565)) (node (lf 1581233) (lf 9932333076) (lf 1581233) (lf 1581233)) (node (lf 193520556818520) (lf 17181868148) (lf 193520556818520) (lf 193520556818520)) (lf 3539297)) (node (node (lf 6641530511650192507012) (lf 810733701276532764) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1515703) (lf 882795697320525860) (lf 1515703) (lf 1515703)) (lf 16040960235) (lf 13087014928)) (node (node (lf 1302683) (lf 11543511116) (lf 1302683) (lf 1302683)) (node (lf 565315) (lf 108858631045147) (lf 565315) (lf 565315)) (lf 140753999134904) (lf 107214062059566))) (node (node (node (lf 13221601413) (lf 864776894657298448) (lf 13221601413) (lf 13221601413)) (node (lf 11611234443) (lf 747682759690207244) (lf 11611234443) (lf 11611234443)) (node (lf 119311441649815) (lf 1153018271696814102) (lf 119311441649815) (lf 119311441649815)) (lf 3359031)) (node (node (lf 25839664226311) (lf 963864888458526744) (lf 25839664226311) (lf 25839664226311)) (node (lf 64324987297813) (lf 16845553686) (lf 64324987297813) (lf 64324987297813)) (lf 1892515) (lf 3260781)) (node (node (lf 87421443301511) (lf 94568603779102) (lf 87421443301511) (lf 87421443301511)) (node (lf 1564861) (lf 891803996086911014) (lf 1564861) (lf 1564861)) (lf 16040911023) (lf 878301993096364056)) (node (node (lf 1288081172555055126) (lf 963865983540887598) (lf 1288081172555055126) (lf 1288081172555055126)) (node (lf 98531217821732469624815622) (lf 129752774836328) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 2105537) (lf 11543511107))) (node (node (node (lf 10134560903) (lf 11543314448) (lf 10134560903) (lf 10134560903)) (node (lf 61026184060971) (lf 1130534357749841932) (lf 61026184060971) (lf 61026184060971)) (node (lf 14564384921) (lf 118759067680816) (lf 14564384921) (lf 14564384921)) (lf 3522881)) (node (node (lf 26939175837705) (lf 7896026202248525037592) (lf 26939175837705) (lf 26939175837705)) (node (lf 1499191) (lf 1130538756467507222) (lf 1499191) (lf 1499191)) (lf 16443547845) (lf 3277175)) (node (node (lf 1253401) (lf 819742000042917918) (lf 1253401) (lf 1253401)) (node (lf 1548349) (lf 1130512369932877872) (lf 1548349) (lf 1548349)) (lf 9224480056519836713138) (lf 783712101566103580)) (node (node (lf 1351717) (lf 864791188845625398) (lf 1351717) (lf 1351717)) (node (lf 12101532535098123534344) (lf 7305586267904576503816) (lf 12101532535098123534344) (lf 12101532535098123534344)) (lf 3244301) (lf 878307492533633076)))) (node (node (node (node (lf 1597573) (lf 963875879145463872) (lf 1597573) (lf 1597573)) (node (lf 12282355879) (lf 1130481580922486792) (lf 12282355879) (lf 12282355879)) (node (lf 1728659) (lf 17181016076) (lf 1728659) (lf 1728659)) (lf 3440927)) (node (node (lf 83572078723204) (lf 105558217064464) (lf 83572078723204) (lf 83572078723204)) (node (lf 35737416622097) (lf 891797947900542990) (lf 35737416622097) (lf 35737416622097)) (node (lf 1826911) (lf 135253218738246) (lf 1826911) (lf 1826911)) (lf 3277145)) (node (node (lf 10537312403) (lf 94568469561372) (lf 10537312403) (lf 10537312403)) (node (lf 31339772813337) (lf 15838961772) (lf 31339772813337) (lf 31339772813337)) (lf 15503777959) (lf 107212852920336)) (node (node (lf 119309428007061) (lf 98967590010932) (lf 119309428007061) (lf 119309428007061)) (node (lf 864796144030826654) (lf 972885282054144068) (lf 864796144030826654) (lf 864796144030826654)) (lf 16577781943) (lf 819741998096760862))) (node (node (node (lf 1409392645) (lf 810731499300257808) (lf 1409392645) (lf 1409392645)) (node (lf 12416491657) (lf 1130533257969762312) (lf 12416491657) (lf 12416491657)) (node (lf 1098999269451923604) (lf 107762072190996) (lf 1098999269451923604) (lf 1098999269451923604)) (lf 3195179)) (node (node (lf 9887797105876965343236) (lf 6641539518842936737816) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 12282405043) (lf 1130504671472320532) (lf 12282405043) (lf 12282405043)) (node (lf 942181) (lf 1153029269094957112) (lf 942181) (lf 942181)) (lf 3260771)) (node (node (lf 30238650343447) (lf 819740900531290140) (lf 30238650343447) (lf 30238650343447)) (node (lf 12953526453) (lf 90170356203556) (lf 12953526453) (lf 12953526453)) (lf 7315693645) (lf 94568939978776)) (node (node (lf 10478020865789331144716) (lf 810743595539005486) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 1614019) (lf 1130533262130511942) (lf 1614019) (lf 1614019)) (lf 140753864687800) (lf 107214598930486))) (node (node (node (lf 1105927) (lf 85768349646864) (lf 1105927) (lf 1105927)) (node (lf 97318390243469) (lf 1130504670935449612) (lf 97318390243469) (lf 97318390243469)) (node (lf 9076798002144061571222) (lf 118758262374436) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3211577)) (node (node (lf 9961448974183116652550) (lf 7084333434206809341976) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 99517816152213) (lf 1130500273559961622) (lf 99517816152213) (lf 99517816152213)) (lf 7852597349) (lf 3211631)) (node (node (lf 118209782161559) (lf 6641611579735509680158) (lf 118209782161559) (lf 118209782161559)) (node (lf 2056381) (lf 137999850209318) (lf 2056381) (lf 2056381)) (lf 2105583) (lf 878307490654584856)) (node (node (lf 999903581552459926) (lf 819754093060210740) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1035945575395639430) (lf 134150821412968) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 3260675) (lf 878300895061114926))) (node (node (node (lf 11208351879) (lf 819750793317302288) (lf 11208351879) (lf 11208351879)) (node (lf 61026049810471) (lf 1130538755796418572) (lf 61026049810471) (lf 61026049810471)) (node (lf 1827037) (lf 135251742343216) (lf 1827037) (lf 1827037)) (lf 3260741)) (node (node (lf 1225005488064806920) (lf 864774697781821464) (lf 1225005488064806920) (lf 1225005488064806920)) (node (lf 65424633258007) (lf 16845684774) (lf 65424633258007) (lf 65424633258007)) (lf 1892455) (lf 3219847)) (node (node (lf 31337759301641) (lf 86866519457822) (lf 31337759301641) (lf 31337759301641)) (node (lf 4094074909) (lf 1062946279485440048) (lf 4094074909) (lf 4094074909)) (lf 1675403390463279156) (lf 819740898585133084)) (node (node (lf 12148121765) (lf 100062001168438) (lf 12148121765) (lf 12148121765)) (node (lf 1925323) (lf 118756383326216) (lf 1925323) (lf 1925323)) (lf 3457297) (lf 98966985867316)))) (node (node (node (node (lf 1597575) (lf 107215269396544) (lf 1597575) (lf 1597575)) (node (lf 15503646887) (lf 16845438984) (lf 15503646887) (lf 15503646887)) (node (lf 14161584277) (lf 91268994875406) (lf 14161584277) (lf 14161584277)) (lf 3178789)) (node (node (lf 5033287691) (lf 6443040784) (lf 5033287691) (lf 5033287691)) (node (lf 106114751783085) (lf 78072305115150) (lf 106114751783085) (lf 106114751783085)) (node (lf 778327) (lf 130856380121176) (lf 778327) (lf 778327)) (lf 3539291)) (node (node (lf 10537345173) (lf 6641611578635998052380) (lf 10537345173) (lf 10537345173)) (node (lf 106115288719541) (lf 16846323828) (lf 106115288719541) (lf 106115288719541)) (lf 1621353597059760200) (lf 98959536447504)) (node (node (lf 972878684850667668) (lf 100067101638710) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 175926223011896) (lf 1062957274601717828) (lf 175926223011896) (lf 175926223011896)) (lf 16577896665) (lf 86866250981406))) (node (node (node (lf 4630683653) (lf 83567984181264) (lf 4630683653) (lf 4630683653)) (node (lf 96768164659336) (lf 1130538755527983112) (lf 96768164659336) (lf 96768164659336)) (node (lf 48934106488855) (lf 17181081620) (lf 48934106488855) (lf 48934106488855)) (lf 3178801)) (node (node (lf 85771370446980) (lf 711652309108768792) (lf 85771370446980) (lf 85771370446980)) (node (lf 16308953267) (lf 1130522263658627092) (lf 16308953267) (lf 16308953267)) (lf 942147) (lf 3211625)) (node (node (lf 47830836371475) (lf 864776896805077020) (lf 47830836371475) (lf 47830836371475)) (node (lf 12953526425) (lf 1130534359360454692) (lf 12953526425) (lf 12953526425)) (lf 130307833233580) (lf 783709902542848024)) (node (node (lf 103914386137229) (lf 819750794525327406) (lf 103914386137229) (lf 103914386137229)) (node (lf 1613893) (lf 1130538759688732742) (lf 1613893) (lf 1613893)) (lf 208914994790460) (lf 107215270019136))) (node (node (node (lf 4764803079) (lf 819741997224149008) (lf 4764803079) (lf 4764803079)) (node (lf 8707709976289488486564) (lf 1130512367516958732) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 53332287348809) (lf 107763280150566) (lf 53332287348809) (lf 53332287348809)) (lf 3506491)) (node (node (lf 96217938911367) (lf 6715425574329711493144) (lf 96217938911367) (lf 96217938911367)) (node (lf 134702859460757) (lf 891797948437413910) (lf 134702859460757) (lf 134702859460757)) (lf 7315693637) (lf 3309935)) (node (node (lf 118208171532423) (lf 783713203023888414) (lf 118208171532423) (lf 118208171532423)) (node (lf 2056383) (lf 1130534359494672422) (lf 2056383) (lf 2056383)) (lf 2105521) (lf 83569326448664)) (node (node (lf 303139) (lf 864790089602433076) (lf 303139) (lf 303139)) (node (lf 57730333745223) (lf 1130537662727225452) (lf 57730333745223) (lf 57730333745223)) (lf 3449251) (lf 963865988708352046))) (node (node (node (lf 13356032135) (lf 95663954444304) (lf 13356032135) (lf 13356032135)) (node (lf 11142328842871013425166) (lf 1130485979371716622) (lf 11142328842871013425166) (lf 11142328842871013425166)) (node (lf 1810587) (lf 118759604551736) (lf 1810587) (lf 1810587)) (lf 3227975)) (node (node (lf 12013723795) (lf 963853889584152600) (lf 12013723795) (lf 12013723795)) (node (lf 11437512781245968695318) (lf 16845832248) (lf 11437512781245968695318) (lf 11437512781245968695318)) (lf 7047274535) (lf 3441021)) (node (node (lf 48929945329673) (lf 963857188119035934) (lf 48929945329673) (lf 48929945329673)) (node (lf 12953559213) (lf 882806692436803640) (lf 12953559213) (lf 12953559213)) (lf 16443547829) (lf 89620667236380)) (node (node (lf 15369412773) (lf 105558217130048) (lf 15369412773) (lf 15369412773)) (node (lf 1663175) (lf 78074720927756) (lf 1663175) (lf 1663175)) (lf 3277079) (lf 98962489499700))))))
set_option maxRecDepth 524288 in
private def p24081 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x37e626f83fb1bd11b862a386338c66198c370465b8e0e196c1a64dd983c237626fbc2f11bb537d60ca8df3808a025a21cc599061910d621a8479087137460358dd08d0b01ac04886850c6537c62cc84588cff035c2f9867e9bdf12540e14d639ac618aa2fdc6f50bf537b617882149bd70edc02783c89ba3374c6e880909bab017c6ea808c812307840484de98a4e14e26f3c0fb028d0be61d882f91b82376c6e8cdd10d05379628185469bc7140c1e646738dee19cc22d4de180be374a374c6f70d661302372c58f0dca1bd43744d7783c20174048c5091aed023e04780010121377e12a836c9bbb00d422d4ddb83c2142c10a4d6d83c205dc1788d6d011d376613882129baf1a0c6e882129bab17b4342c6630d0a35ca6e9c3b10a0e10f41e746c78d8e18ca6dac2f1059a19546da4dd18d4218c26e7c4d50a3d373628f8dcb9aae1af26e4c2730425116e1d784e30785116622c848108b5371e2368dc58826115a2b3c56709de1342001c05b028e000c0464dc385f236d2363c6630d8e146a6e0c507088a0f3a6dfcdab00be1b1404685eb8d4217aa187c51300e60f5a186c30d06b20c3a6dec0431b1d35460ef8d509b6b07846da4dbb82d2004c04b4db983c20bcc10a8d650a4117ce37685f29b6f004c00781629b6b13fc03382148bff078407d817305e208540a3862f05db1b742ff412d83fa04b4174c2ed06a20ba26d9c1a90936172466781ce9b63054c253845682d7047c24a843282cf05ac00d81669b5f127469c4dad81fa04ba6d5c4fd0a3d36a62798206883f107c2494da781b600aa113c393072a089a6d2c4f30256081a6d1c391060d368607e81649b3f0c5447b4d9d8cc61b1a6cdc4ff1b3301ac6cbc51f0ba7174c35e41f383be00e40f946298a3e077c01c86289b2b04ac1734d938142039a6c8c4a50925363e05080c09b1b045c6c04d8b83d2362628a822699f30e3467c4d8786820eaa6c2c2a9075119861a686710cc1360e17f870b0ca31bcc3284d81892a33026bfc25f04ce093c05f4d0f872a343a0e3c1ad038d35f61a083a49af706cc0d680be882b10542b74d7983d6093c0154d6180be35826bbc2f3042935d62f285d38ba619ec1e64d738a160f361d883cc9ae30ec403583ce8c4b1894373c6dd0dcd35be0f4851109a135b610a8d6b99b61792310c08b0c421bdc2f34d698d82190e37686429acf14741098d6599b61af26b1c6f50c7d35861d883cd0116357e33d86f50bc92b265c782c9159115ae26885b90ad6124a6aec373073d0f061d783c09ab70ec41e54d598c3e355e37a867a9aab077c0f94d5380de025a6a8c2c909b600f40fa4d4f89b20f9428f4655863a18ac37a8654814b093405280e6818f054c25381da8187030c00880c699bf0e4c66f4d399a7212ba6a6c1a9026e073a69ec375093234ee2588d39874234a635586ad0cd9075e0d781d699f3093414f828e875b177c30b41d988fe11dc0ec43ab875a0d3c1d54c6d896218162e584278e0a1a8a140c29f19f1020e3798604800b016c02e805f00b2020c0778427184a31246368c61050234a427b80049a6f136c0f940059926001400082291a7934a602b8c9303d20014000822704520c1462a8c9709b613ec694442780b601642138407183534ae1dc8d2a884f34dc02e80591a7234ec1dc80570a2e3434180830507ae113c2af85b4883b107421384929a9713e42904283814a0a0c0734d27800e00046934d49857e0db26a3c5810b65351615b83089a870dd41d04d419a5a195a69fc6f50d79196636e86589a7b315426d8d289a77101c60f4d3981de017c02c82a51a2134de077805f00b2344269ac3b703ce015401546d58dea1b52699caa9154e124a698cd2d0d7d34be2798055079119e635086789a5b1bdc3104d2b889e0f5a694c51f0c531b1c0f985dd8bba18a2053c1b3014d349e26c851f1a060f0a34bc6dd0d2d34960fc802a9a2b101c202828e8c2734543094d238a820a3a690c1e9044d347e07f81629a3b03f40b14d1b849a0a741474d1981ca0a3a68bc3870389345638386a29a2704a408b802a8247044c091802a838b12540e24d119842101c6364d0f895206bc07281d89a1b07a428b82268ceb19d42f7c6ed0bdd19de08686770bf31b742fc46cd8dda1b32685c6f70ce51a3e383868e8d2b182435246938df61a922efc5df0d25194e34a86ad0ca5342633c86a10c4d341e32686f30c15341628f8d038ce61bdc35f4d018546332a67fc24d051533f62f0870099f702a42998cf499f30dfc1d24ccb867e0e9219ac33519950a4e1888361052533de0f581ed06d933d6126826299e733a41cf4cf18cce182637e86088c6b174c31a824a99df07dc1c1825c8c971bf432543bb87760ef42494ced856e33ae126838306d906ee0d381ba99d31bec3334ce7870a339608e8cc099c70acc17f4ce1824a069266fc1af02a2075a66ec61f19b71bd4315466f852e0e822f1c5e30cdd1ac62e986b1098118ee383863a99b303f40154cd7835e076266ac41308651bee37e86fa99a71994668c7070c25333e386861b8d5a186a382c7070e093336054826286670ccc665c37d074933261c1825e998f130435e86f50d61183e38287070cc917862f0860e998b03d4661c6090dfa17d20e2c1ad023e0712660c1ad038932fe0d38373037532f60d4849d039d) (q (ReplayFast.packedGroup 6 0xe34768c337074d3b3e2e78e969d9b0e046c04ecb842e0a2a764c2af07553b1e1c682a707513b162ec868c9d8714f429d84d09d830c9c1d24ebf83ee0ae41714ebd83ee0b8a75dc2b705cd3ae667485c09d6f160c098830c9d6b08741834eb399d2170a329c65305fd3ac620b81009d5f0dec756c5330b853aae08e82e69d5307dc1724ea788261152752c57105cd3a8e1568ea18b9e3a7e1a183aa9d3b04941734e9b80ee00aa74cc09304893a5e1c5832b074d3a562e48ccf03a13a4e08481ba9d230d8412f4e8f82563302746c6490e193a2e2c685c89d130acc1684c4d8566196a301c1850c12180a5fec1310b060c2a5f7c217051118662fb861897db31345f7806b00d22fb25f7cc4d17fa019c5f74c4d80b6017402f8c4c9abf01741f0850b011a357c1e744e789ce07ca743c18f1b413a1602c80ed011134260208e651a12116a66cc07519b13a0e28582128c4307cc0778620800b0234002808e9d0300d43764e7f89e637aa73ec4ff0a3d391e2738e469cf7129c66b4e798cb20c7273bc691088d39d626d81f29ce7199c1cf4e71805e3582737c035011938be2f58e2e8c53136c27c86288bdb17b4707c02f00b2383a736c44f0de939ae2f6808a9cd309ec6dd46e38dc602f2733c171011937262828dc88d4314143504e6585963992730c505005e03a47304e6589ca07d2731c2b7061535066a0831c9cc309ec0458d6b0425354e0c98d529cbf019c1788e109b2f01ac27f84d907b6365a72ec2b707220c2a6b4c29b1ad212d2199c38d066535966ec8d651a9d36462098d908a430f7c2904e5b87ca39662738d551a12384a72bcd511cab34b435f851a9ca712a40eb4e5185e238b2727c0411c9b136c725c51d0d7e39266968d549c8f01047094e4580ba382a721c39306151a063408d5a885301a42144e41895e18e4352467f80ca378c13a867e9c7f1c242e54e3d84aa1342133c4f904cd38ee13a85468ceb0e3c1d440b789be026401d80b70cea0f02340c6970d0138e63048cbe9bdb019c6f64e379aae35ca71acdcb1b9d14866b98d570a4138ce68586bf096938c629785669c5f1b1425a4e2d89b20852715c119020138a626b851e9c4f1af466d8e109c4b136436e45f38be6035a711c381198138861c781d29c3f0af408045f38be61752702c61d08e9148e198830c8a431af425ac523096a14826fecb311666124a149c391052537ee25481d49bef36e426c803f1baf1afc6e0cd0b1c2536fe0318e049b7713fc1094db989b214726d2c50f07ad367635e851a9acf13ac1e44d378b9e0eaa671c4d50a3517e62fc800c8e0f05940b486fd872612a466b46f78a4e1b8237ac51707ad1bce03a8dba8ddf13fc6dc46ed87c636fa371c1e71b491b7627f8d668d7713fc29046b98a06375a35bc05d1bf51ad61ef8d9c8d5b016470246ab80ba37f2350c05d1bb1159e1db856685f301ac17c469f8762370234ec06b1bed1a6e0ef8d36839b06a40e641d1835207420f8c1df03e107d60ef81f4837b069c0de41b7834e06da0dcc1a703710f161d783c48ce30c5467141cf8352073a107c1e1041d0f3e1d883ce84270784109421183c208421e8c3b107a11876338861c8c2319c430846498d5a1922331c6ad0d55175e33185d68bb7198c2ed45d98d421762341c6a10d051a1e37186868bef1b8c2fb464d8de6193231cc6fd0c7118de37e86368d171bf4345465d8e0e1972327c7070c9d104636e84108d331b7437743f58dda0fd215ac6f70569092e37b824a8ba31bd42e844c18d761302346c6b909811a2635b84c08cbf1ad426044758d3e11d232ec69908e9192634e84748c731a6c23a44118d1a10421fac68907e90d3632f834c8c6f19741a642b58c920ad2125c6370495175e31c824a801b175c00645d58baa00322e8c5d1001917662ec800c8bb7176c0064def835a37ba6f1c0651bc5376e0358dda9bc30f846f0422783d2089a6d4c1e71b5110562dc84149c3b13840f94d7380d635ca063c1af018d0a061c682809a5701f4695428380ee0a0a080c1b1020115be2dc856e838306b40e041c3835a070a0e4c1ad0391081e0f382068a6316ec29843d787720f5a160c1ed058107560d781d483b706bc0ed41d3835e074a70cc37b0b810f261db83c898db144c6364d0d80fe3432697c3b71a5d37361b0835b06110f2e27e83b11b9a0f2a69fc1490055099e1f28e18842b13fc0f08e1704290986130835304cd0c3e1dc844d061d18ae27e862b1a7e36aa676c4eb1bd519ee1c88cec8c5707841d8862b0cf608541e782ef087605a26b3c1e104e6359a70dc4fd0ba5386601f8d4f1a060f0a70bcd650a3d385626b851a87870ebc26c83c29c0f07a412044298762381a20fc429083d384e1d783c29c23078410a4ded83c213fc6f64dd783c2378c13d8dd69c1f03a40454d8980f607a41828d889c1b13f41e64e0b806205fc0464e0981ba00aa703c43f079d37260f08dc89c0b13fc6ec40a38146124a701c4d909f214726cec4d71b5517b62f68d9d0a3938066ce85ec9bff35ac0444c6d877201f422883d68de31404359c5270a8e130436b86f70d6517fe03385fe8db71bbc36e86da8c03126c63640098a02149c2c786eb0de21bdc33186b30c02130400481469bfb05f41668dfa8d971bdc3654dfb85e6195404845f18dea17c236cc6ed0db1) (ReplayFast.packedGroup 6 0x5960d881af089e0592270c4fb0a3d137e02f84cb830602321e0c4cb0a7d02d657d80b5162d0d8e02d8171011104160248045086102d61aa836704c61f141b180b5020a287214dccdd1c390416082804916060fec20289a903bf2c241ed8b12820b00b450a8049008e29645268a6509be1a6c69686bf080a29741ed8daa816b29241b187c5005a0d541b3826301de0a6c05a80b708162a8205bc05f09aa0f8c27e8e6a816b017c1d880ef005a02641e080b7173601540298b371582077c70e861f0c46189c2e885ef0bd602d40828088816f03bc1ee80b6878313541f184fd0bd90a6e016840501de2ec41e085e70c5a190414d826909c2014c55d840b152e36fc7428b4f02e205f42888d2115be0c045c144e18c862e4a1e0c4d5092206c4243847f091a06cc6858d2d1c3a37f469a8b9307f60fa41e040b787f602da1b1c3630f8a00b42f486790c8e13846aa861f0daa1b2451c804917451b26134836706ba149c2a385030d92012468a8b928d930d9c1ae8d15145d19e61b3826906ba0a3c33c86d10a4e1b7c50a8df90d92345436a8de5145d1b7e0238af08da328e40238b3c8cf3137c0168d550c3e188c31386d50d9a19e43688a6d07f60f12368c5270a8e37e42818f148c8f191c02a80491441191e5158047165d190e1fd88708bd30d9c1ae836305160a3c13487c5005a17a436884e11aaa187c31186d50c860a6c1b3835d04d203bc5368d150a4e151c2818a5c8bd30d9c1ae836305160a3c13487c5036206cc69a85e901de29b45348d150a4e2974281805f0a8e0f3434186de8bd301440d981b11a6a09a401681af0f8e290c2f48a690536190432386cb0bd637e40448ab902de05c40be8adb16fe2a161808db694d329641ee8f148bd317a40454a4384d22e8c5e983e91ad11f1e0d981b11a6a1f1a2f4c5e90c860a6a3e3c05f1e2a1f1c2038bb88f8f0a6c32086cb1bf2101c5c946d1805a1244243847f091a293459e80ef0536190432386cb0bd637e4597805315621b44044805f080e37f2368c1b1035e05bc0be817116562b44180816286c70d8c3688af08dc3127477d46d18da22c6470e86230c861b840d981af01ce2a02368c6d10f8a0d8c58c802d149a28542708d550c3e336c3e38a4f00ba37223e3ca4d09c200b46aa8d2d0d7e187c2fd8a6509f214741f483e307d6296452e8a6100a639b437a8d0d1486291c21d82ef00b605c46f346d194921f14024835506ce098c1b18b19036606bc3688e1d0c461b343218df90dc2039c54846e184ea03ac14d46d1809206cc0d78b2f07f6261c13a80e715090d8e58c87c500a2011c0d981b11a6a00b437086d114562ae40778363169609cc282805d0536358c1094363836606c469a822b16fe2e6c0be84f906c6373c700800486c70d741b183e307d62e4c5cb8d0d0dea145c695844d06151b461fd84df1bf21b4433c83c48dc3149c02381b3036234d452c8a1509be1b845278a6509f23c5a370c2730a0a017437082128f8b1f1c1aa836704c606c41ae81b3154a1f145ac828b03d200ac5348b771e2629925bbc3b707f62c0a534c1ad0ed63c745344b599e322d6424881b1090e06cc59c81e900560ee42074b59836606bc0734b39967209d41388b5c96731244243847f091a2a241398d32954b0d541b3826315491f1e1aa836704c61f1c552cb7714a606c40d987c507f62da41db8b3900551f1e1ae835506ce098c725840b05122a940d881b316b21f1c78c802b076e1f141fd8b4b04e22a425acca4f148209c478c47c786aa0d9c13181ad0ed21f14058871a8f8b06c40d987c50f8e00aa552c35506ce098c72581b103662f3c0158aa5173e2ce626483c8954b2d640f38b3914d2139c30f8cdb154a10145da4aa58a1601ac5524bcf86aa0d9c1318e4b179d2a966ec840b15492f3e5e78b5907722ed4035850b076e2e7c1ed8f1b0d060f3278dc06b0a1606cc0d786311b7e084c552826901cd392e0d881b303d200ac7258f1b14d13c7e27e8d609e3706b478f4e4b876e0ee478d84e10f8e3c8c52c8a5d0082299427e83db1c953c8e1db803907f62e6c1dc83b71726138427e8f219caa1a6a78dc3b9076e06b478d8f1f8f8e1dac78ec0b10e393c6e52c8a5d149a137c1168a1514ca00d41f484fd1bae1472789c35506ce098c7898a6d06aa0d9c1318a5306ba293c14582731e3306c40d987af0f5600aa789c1b1036607a401583b71e26296278bc1b3036234d452c802d008e014450a8a4307d2147436285eb1e2e05f41158a549e2f0234742805f14823c562038a5c9e270ee452e83db0f813c4610b832d04853c3e253859902c2115a786c2fb073e3c2e328866882b7056c0af802a9e13126c0d386389e0f0b847774f0584a60a3a781c393094e05840eb4f01872605440e94eff894e054c0ea4efd894e054c0eb4efb83a23be630984ae9de70a947794ef78e0a334476d81d10a8203242074ef58b0604c46d94ef3842e0a32778c11d05d13bbe2788206852312941ea840e851b0a441ad828c9bdf047c6f74ed7870a3b5a776c21706193bae10b8ee99b9a0a2a773c5e308e93b9638585c89dc7183c2e44ee18152070219fc33f1dbd106e20d81009dbf0abc69b4d01871a340276ec38d05460e9276dc4a30b953b661fc80a69daf04740e04ea582063a9276ac38b0749348e0648d229da7))) (q (ReplayFast.packedGroup 6 0x17ee1ca80e503b517c624d84ae8bdf09341c3825d017602e40158219047917b62e884d10b720aec67545d18436153c67f4569823a0ce417482e30ad20ae4268854f06c5155609b8cbc8a3b126425744e794c6298424944e583a2186407b410d813200dc0864491894204e40e74427895e109c2e4448d87222fba243cd29096111fe0a88393060d0f361b0835103ee097a1b1c28b051e028474d42f987060be21aec383067607dc17cce911d510a1e1bd81bc84b70dec113c0b10379088626c8dab006a375a10ac22703ad077e26c8d051bb906ce6858e46836301bc07e818f02d105fe0d881b302fd065e72a81f482e308cc17341659c2e084a06bc2f10429031603a816c80b3031402c807301ae35ec05a408f8616343202cc059143a035c58b836706ba28e46bd808f016a01c4036828902e2059457d417180da2a020b2c07103be2bd4138887a81af003c02180b481ab01ac35c40c580b22872047cd7b148501660408b1706ce06b41ae80d5011e33b435080c507c60fa452c8b931af6003c016804b009a17b455c8b2f1746101c14784db1522016407682751092035c04486df0bce17945a58d2d0bf6145c37a8d0d03ea34ac21d82ef020e051c56d40d782de05c431340c5811e035458b8ced0d4202040d681b317360f745d883b901ae174406240d787ce2f0c1ee8bb1006a0d9c1ae800f0096035c3238ac117a6101c550828f00b2059404486df0bca2d542fd85170dea3434695843b05de379c572416582de05c40b28ae482ff079c026802a81af03b436e408f962603540408b1701ae0ee4047802d006a00cc01885d119da0882047c0d7080a035406b808f077205fc2e8804f009601345b4825b01da101c548417f81aa035c0478197162e33b45a58a1500ba2da454880ed01162da459c817e832f003c6bd408f811e03540408d7b009a08fa0bfc5e50bd6336c3628dbb032d023e06b83b901aa1744025808f15f603b40bf840714f105fe20280ed050e13e46fb408f81aa035c1dc85d1009613646eb808f1c061014562408f81ae13640478dc10bcd023e26c8dd70a2e022c047805902fe19042068e03050f1244243847f091a101c699425b835e2cbc55c84db174613e428e86bf0d8a34b42f58d51011e0d8c5bf816f150a2b6a062c0c504b608fa110cb2f157213b412d820705b2090a06bc0d501ae08840168d7a844335ec026800f044234b434d8af08443088433e8e0d161108860d981af00be017402c8b4f152e0a1c07340d781aa035c02f84fd044235ec016804d167a1a6c6ac83cc844313f41108d7b005a013c0268e4d165d088627e805f0ba6380a06bcbb91af62aec016804d17262cc47018d310d35035658b80b51486003c02b80d501ae01dc11084e505f2293c017808b0bd61b146b3819685f302d406b807704422c5c06a84e509ce01d402b8a4309fe15540178a5314ba291c17c8a6d0c4635b426b8a550b4229c22aac4ff016a015c521808b0bca336c6dd855504e635845b6455589fe290c6b08bb889cf02d402b8a4316e629945aa8bd3005e1f12272c0b5001e190c27286ad176113961f184e685f329945238a4f14ea0f8c17c42218aaa2c5a06bc0d5016a015c5218b17044213945d88b6d152e297404c84e71c1e17942f880d704ea15545dc44e787d234bc5c944e5816a015c52184e507c613f473884fd07c629046ba8b1889cb2c5c5b98aa114ca02d400786ad0bde15545e9422181aa02d402b8a43162e19fc321808b0bce34b41108bb10d362cc2110ca430cfe2c5c06a86431e3e02d4040823f044201ec52180570cfe2c5c06a8643011617946ab85e71a5a00745b98b3714ca2a8457284e70c4217bc34f8b9b09ca2f4c5ed8e3117ad190e05a800f0d5a2ec452e85550c851ab61f183dd1ace2e6a06ac0b5010201fc06a823e8d432dcc1f48b6881ab02d403c807f00fa015c52180810486101469780d516f22da45a28a8d16e6294c1f48e6081ab03543508aa715422a247128a908d432c642f285eb19b61b140cb86ad0d422f4a0cbcb5516ba380c5a540d59a5e1b4459580d507d229645a58adb032e1ab455c86310bd60d8a06acb2b0da229945728b5514422e6c04c83e701a92cae55083e91521035606a8bc30bca065c1b18ac09633383c5244b038d26170a56fc6e70aed2b460ab819e9577013c6bd4ab186ce0d540d681b3017e030c026825e954b0f741e645d1836206cc0f4807f005504f60bb808e81ab07842f88cdb0426083c06a84bb027a174254dc4a303a129f61bd85c294d3334c1cf4a5987d20fac5cb45f989ae3662086c5f9021929360bc843f1abd290e05a8afb149203ac0778a8100da287205ac0b50ab22c9251cc4eb145f01241e441df83be2c0a515c3db09fa36e23e3c1570f8d2886550827116a928561b3835d036606bc073840d05151f1e2cc830a8f8b022c6b58dc88dbf01746ff8dc88dbb101c5504197836206b402882d9032e04ba368c02f006a2962364c32505cd19fe019802f1499191e1ee86468cf301447834647880a2ec22f6c4050c8e0fa41f185ec8c8f28bc1ed8a2a8c871244243847f091a37f45dc84f909b6395473a464180b2016c54d8d2b14f9189e0b28ada8c4701ac36e45ef813203ac33f45ed880a2e4a2f4c05f079d14fe71983c3806a0f0a297c52f1add14460f381e90479) (q (ReplayFast.packedGroup 6 0x49c08a84cd005635e46b24d3399de0d841714b9f86422e7a584c49516112f6e2518d4c97272f6c14a8d331b322e4a33dc2b7040a19ec2dc8d689b3307dc190821704792e4e15b82970706249c0fb832106ea0b945c982e29a6734cc6cc4da986320e7a6cccbdb052e026c46e89c306320dd45bfc39f0cce18245bf4d958676321a5edc33b17b6026c6cc86670df618241ba82ab079a31a408181bb1b29189631285769b4f0ae407e82e29b330e8c1d083731b2b22c418c89369af70aac63c4d7586ea1702239c4730b9135b64aa8bef131534662a88d189ad716fc66b4b83926e0dcc5c1427784ee171a6b4c2b70cf60e442dd8aa49acb02e46774d638b020494174454d9d8615ec2a64d618b0633962a085cc96ef07dc15582608f9b05242df45698afe07fc174425584aa14c20fecb77044d07662c182fc818f0dcc113409b867a15a404d80c7035a0e1408e81d9056e0e4417181fd1dae3394060847d04a60db20ecc0c70ad2026c15281d9054a15441ba87d10f9a267c4aa8bd70b8215c452c8ef106b20d8415c81fd17360a3a6afcaf50e1d07660ec809503fa09126acc57b14b107661c283951dae33946c781d8818f15a404d80c7056e0e4410b8641061211fc098858312aa128c69aca1d17fb333c0e74a97943a2ff40e740c78ad2026c1ba8a97133e031c4aa8d350c0e18243118e729a6b24741ba899f12aa2f5c70c857109460a1c0758a9b0c361c3469a40c78ad2026c4cf83951ab2181c3828627018e26c26acc569123a0dd469fc227135d2a5e1ba83a10cca199c38286fb133e2a5c31389b11a7e128c67e89549a7f0dd41d086650e0a267c69ac627136217242c1846f0b652d3e33383a0905b07b45a740c781ca031a2b4c383013634d408e8569056e3af22b4c11d054209341c1837503ee33bc1e68ef104be0b8c05d86f90e0613a429d81ed06b21c142f18569073e203431186270f523bf44164d3585420e0c69982b703ee085c32082e3031e08ea691cedb1a462a6a699c2a1049a0e0c1ba81f719de097c05485330a7614f402c85c30df21c0438185e10bc60a1c5c1839f0f1e1e2c31185ed072a243267ec1530bf52cbe67e828686971c042f082268137026c1a58b3906ea0e8433386fb056e2cbc54b8a588697026c15b83830696337608e8ebc8697026c15b837519ba249c1a58a531727040c2b88b9299bb337404d4d058b3211bc2da4ceb8b7609441b64205870608142bf82e499bb0a5c5edc3750742199c37d8b9f856e2f0c2e0409b8136262c04d8b3906ea0e8433386fb17b62e7c66e80d112a9337659c8375074219946688a9b12a92e7e1c28ed719ca11dc2e0857114b23bc41ac8b9e97df128c58c4bdb81362cba5ebc6f90e062ed63118af4832b053c69f409b9a2e0dd45eb892701360e8414a81f7176a09141a58103032a06ec2d986110e062a5a1a5c3cd05631c042f08b7e81370e0c33382b10c121bec14382271c32170c04d84dd06952f5e1ba82971a86199c37d8a970b862f4e2998aba879b0e0c15581f707992f3e5bb81ba965f2ce41ba8d430cce2cbc4d74bc38ae2294a5dcc1491d6116fe0708da685f307dc299857105f10f3617182e9079a15c429985be976b0aac0fb8bb11d32362a5d8c2ab174707dc11e46d388da104c0b5434b8a52175c36985388563199c33281a70c8e0ac432d4277869609dc17e4b9f99ae01346c74b9b81c638225cbc37b17272e4c0dd4b5981be2d62572c0d115c92e4e67e8e18970724dc11389fa96ff249c11389d096f30454093802a96ef33c41d04b7399a60e825b6c3851b292da60ad81d6967b0d841a9836716792d761b0835305c92d6606c802a8adf0aec2b74b55933e0c64468453187ee14c25a7c2b900552d2e05481c8968b086406f828c966f330459b81c6967b33dc71e836c96730a5c4c54b3780960302598ccf107452cbe3048227123902960528d9319dd2cae0508cee963303440e84aa195420baa58bca691a992c4e064813103a52c2609581c895f70a5c6a1469f892a1a7a57ac5e3073d2bc6081857108692b9625081d08deb0e1437a4adb82862b1625081ce9583049421a4abb85560d7255cc5830b652a9e15b821706112a962688a91044a0c22550c36104c92a5e2b885c09523164c2cb84d08a9b0a8452983590bd915262a4854d09a12a3615b8e42951307dc1224a8587060a84102824d04bd29e62a5854f09a129d627f8d648dc70154371422187b608820efc3eb03bd132e02e84ca89bf0f8426f4a718082396a536c3e51c5919fe2c0867e8ba30a842e84a6589ae1382530c05f154929762518e9494b30e147554a5586ee3a4a002c02f0009294e1c18ea8949f0fac7224a4780ba39a2521c0411cb129060318dd888230ed420842b583ca0ad22ebc1e30bad18d60f186348497078c12543f587660fd2510c1731b69287625185c8942b01ac741445b87ce377201fc03f08b51f160378e868deb125474746df870207122fdc4a90bf51b7603f86f48da301546d446c999a21c1435646b9871e3bf2356c4a30b92073c2c1813108ad1a866978ced04b91a7e66081c70142344a33fc2b702561b2233ec4a30df21c0c66887050bc6074476d82751a85191e1bd86090df606ec7528e188c870dec0dd4641842e368a313c49f1d15188e2518cd10e0a18860e782f50b91) (ReplayFast.packedGroup 6 0xc544b74d878b9e361a755c5410a661582736c3610c8134de1578187864e34da028ce95123a01dc4cb8051030e34fe4cf8315134d131e18b831b13e9061e1bd8c350cce0e7c4d3405180ee0cbc028818702a2131c40dc37b1cd9061e1c980771cc2182c30880830e0638642b882cd1a7e0a5459c88d1042e0c6c11e8243103e206c3688081008e061c0e98641057a2d620c3c1311b5a061c22e84349a7f398430486671d550146197807700a205442638c3586f634fa028c0771cc218243338ead052a2ce44688217021208f461a8051025e36b475ac2bd0c813ab61d189a6898f199c75582951672085c7888641047a02540f68361057a081c24684c716b13aae1bd83a1134d3aa62b884710b6d3a9618d8c869d37011c7774e958b9e0d047644d838b1a360c3134e91820e042c2ed4e8f8ae216ba745ccd115353a1e6688705152e0d846914e8586f601dc30386f90376386416689969d07093467d87090c2a348a739c1090c0539c60ab84a51b8d39b630486fb03760b3470c4e6b8afa16da734c4a702a6104c7344cfb86f6182437d8cfa9cd3160c22b4e6194aa234272dc37b0c0e1be467dc28719f6170a72cc5830b91341e305864d05a10b4e68382d29c9b15f42684e4b877a0edc2174e47809a012c1714de792ea23dc09b89f49b77379c332417182e20baa627c4a907752d5609b8c4e866b0b9c02882e4822b006400780c08137128c0e740779b76343c04d8325013601dc4aa8dbb0722085c08a409b867601dc4aa8077133e026c19a8077134e2d54468837519a70e7c6698bda866b36ec1be8edc813701dc04d8e471b760a8c19a4e479b7601dc1c6809b8136269a1cbc0e5072d39162a080c90519390e6af85ca9c7b094c76c4e3383d607a41454e2597363892718c3f71b2138b610d828c954b16342e6457f856e15fc2bd8aa49bbf16ec6ef415d82ba05640154e25851a3c14111802a85ef128c50e82f7039d3876025804d05d106ce0d986be9b770cec6dd4b5596aa269a6b5c4a9077635aa70bc617010606225cfc393173d382604b824096db16045b64dff8b0212546ff4a97894633443828a969bef0dd47044dbb8dea36ea5c9c39317252ce659c8df7139135b64d383750742334c6b64e0d8ade0e82704ceb9074137fe0958cd49bf308f412280711a4137de14b89a69bcf1c1450e4dbb9b7601dc48e4cc7998e146a6eec583093e17226ddcdbb00ee2ce41b983a10cce34fe3048d3e9b7701dc76f89a6841708341058ec484ef1c1432782770cb533562358cd49b6b36ec47b4da799d238620edc4a702c2076a6b2c4a919bd34d62f0870c9a33181c6688bee985f06940cd846f02d92ec60988188974733c41cf46c1849a0a7412f414f829e37ea2f7c6cd0d8115be6698bee879b01b4038828884070e0c1018d64874f0e3c1d3411589460adc1848c2f014b160c0988d3480ef0cec0528077071a0f341c889f5072a25d440d881f06b60d641c181f7053a294c171825d0ae202a468c88f717b618543048287127e04542f74483890602e405343978aa20a3203bc33b05560e5c1c180a506b207dc171835b19de012c12f8a530ae22e8c1e6856f1036207c1a5893f022a02e401580771b690e5e1c180a506b207dc171835b19de012c12f8a530ae22e8c1e6856f1036207c1cb821d069624fc08a8bb09a3307dc1c1811d1a3224fc308837b0e0617142998da69b6b01ec6fd4da78556097a699c5bf1bf52e8e1558ba29a33040c08e8643127d2e8e19d8ba28adf0cdc2a6c2a91a6d14c620c85910af615ba140cec30a621342052c0a51a320f34140881b103e153268cc29d01491536126838303ee097c29980590a990a0619b8281014930be15b8306814b0cec0524c2983ae01d466b41278706049c05d81c098371be43828626965716fc0e945ed88ee11ec20740a5879a0aac1c18b2b174608741d289c91036207c60d8975014a034454085ec98370e0c1e683a51036207c0d785ec965707dc1228383074a27d40fb8ba31392206c40f8071185223dc5958975014a034409b8c1b1b4e058a595ce53185e07dc1c18da71b6a129c5958cd6985f07dc022c383008a010c6994b2b82b635e45954c29974601c468c8d0d07060e944fa89c9012a280c6ee8975014a03446128c2f1852308c17a83df1836064c6134de58086025a6eec81b103e1f326ecc0d1183d375e38486269987004407340f1850e330c0784bfd8942189c0a18bfc8c070dec30181ba9b830b5c1b6434b86f614cc2e2834b140d1f3625481d70f9a335a6ddc087140536d60378168999f09341448cff019215046678a9a976302e401545ed856e294c1c182050af62ec22a6c54d0a7617b26b4c245047a34660388d8a999f333c76d4bb199d61344548821f06112e4e0ae8eb4950b0a841268d188a9b14f454243cd879a0a841268b93035a0e0c04d837503ee366412f853d0a760cec5d881e9043635a437c87030bc60e7c6da880d0a9936d612682a1070607dc12f853b0a7a0c64311876311860e542f64d6983ee0e0c756825e9a330e5468c4d65817609725cfc59902c20c2a17fc13705fd133609881d6879b2e4c1c1809b06ea07dc155833b176209140f48071079a1c0c2f18afb073e23743f3831913860adc10f8a5305c615ec09381151d8635e412f43cd83d20aac5cf83cd1a42)))) (q (q (ReplayFast.packedGroup 6 0x24dc5fe8371062a25141cf846f0cca1a5e66887050826129435641b780a2093403b8467036e0c54756880d094614f42e485cb0b06150423885b30af215f414041b786ee31a46408c53073e136c332866719a2193c304864505660bf42c5851b0d7e34b434d81f3021606da322c96f0f1203ac54d446782de0934134897513ea2ff423884671036188c38486151cb60d3c691446798d231fc14c84670d2e1912365c077098e1b2c552c92f0f53259c4f188e713ba0dec66946cb8d96243449f893711620dc409b863c8d9701dc26383770ba2171e1cf86670c12171a2e8c8f71bce39ca263c6cb06f62a942638af913c5131e2638d9e8a970a74288821707222dfc5c1823d0ba2152c3d481fb09a22a445d8c2bf06112e0e14e82170722333a5bfc29d042e0e4467f4af98632239a31ec2b30c792a964ee893713ea076c4784829850e24ba3f3c9dd126e27d429e85ca8f130a1c49b41df89f2077a31ec3151e19180e68780f08beb008400980be8bdf33443828d228a9b03c42a680508b8f0ddc1138e9311f915361c6837f053a35f21a5c38b1d810ac624f8aa481e303c41a580770a9a249c4dd895f06e614f450e81db0b0623741a284710b6615c41588e188a9b03c41a58077052e1534497896706e638322a6c34b052e03c402883710a9a3834486454d85560dc414b83a103b619943338cd110362fbc634834511850d2e0788077069624bc4b389bb06f62fbc30a8609044e27aa1a5c0f100a20d2c24b89c886970d2c24bc3410a990d2e49f897506ee2fbc30a8609044e281a13fc32f06fe0aa476a41fd86e607f2124c40b0ac103c6755807701e2092449389bb138627241b9831516fd0926078827f06960a5c02880770556125c3c4878d125e24dc1bc8afb05660c5433286670df631c457c8c6904ee196c2d484fb0b0e092463a85c309ba331a24bc05105560a5c03b8373074219943338609044e125c1a289eb06e6182437d81a71706206c70c82b308e215c455c8276892f31c44f583730742199c3328705103631a42d685a90b4a31bc63a8c7709ae13ec28d86c30d2e076c478862708cd0d2e13f82971af6014213fc0f11d5624fc03b89e313ea0acc1bb81a7069611c4503825b0c0e1834382865b0bee09fc13782790bdd07660ec85b2869701dc4f189f505660ddc0d388f70212131c52a8e8b0c0e282413b84a708d6104c2c18457026236d4301427f8c4e171c7348a0881e33ae419783931d56014403b834b0a2203c449389bb0fce27241bd81db11ba05441a6853d04fe125c185453d86f63a9213fc5830b32172424f89d283b70c6c5d18a5481e30cbc288805100ee03c414b893f13c6069c1bd81db02a20d3413f87090e0a182437d8e6d050e06ec2e186370152040c299824704c211c413181a106a208b423f427f903e0e4c13f8497857a2caa1a6c1f9012a091213fc393173e0c2c6ee8a0883b724fc1bd81a7072623dc781810914aa2824303860b0c22178424f870501061c0c2e485cb1c32160c137857109520d342d981d7058a2ec2078c32f0a7a03c40a881db127e2bec33287050b96171c24b849f1b8d076e0a880770bea31cc1c989e31052206c0ed84390c7a032413f45f58aae32d2078c32f0a7a15142a18151065e14441c980f10bea1e3c0e980db01c211c409181a1012a2cac15e8bb88beb01dc2fa8c7395f6199c304881b04b627aa2fac39300ee278c40d81d30bea03242f7c0f50162281a078c151065e14441c980f10f1e24fc57d81d301b6038433580c90bee11c409181a1010203da078ccb306f603c457d86670c121bec12d8e190b86137428d85ef0a7103c665981d30192101c5018a07196202c41f180f08a7b01dc7818c690d9614f44148afb0cca199c382881b0b96127c4f6482993c6282440d849f1c7d14f62a285430a791b2e497893f063622c229ec37b0a7a14cc2e187010e0617842f1825b15f6281a29ec37b15f231c403b8c7309aa146c35f86cb0a72096c058860d0c1218442f085f70cce1c0c07a8afb1c3209e44f182c506990d2e75c832f1d56014403b85110696249c4dd87e713920ddc4148d050a7a274c2b0849f0a82172c752c7090e1e306640d8af49053272475288dc86970cbc288834b1a0a20a414b893f103e282429e849f0ac215042e587090df63aa470c4829865e0d2c0a8851107263b1429e8025002e1e3c41480bf01623062762cec50ac114f629d853d152211c42da4ec58816074a1a5c0771e06321c63c8297127e278c47b8a091036127c3848a550b9617841bb81a70a8209bc2b0834d058a0d2a75cc2ab00a1371e4a285831b8d3aae74d805099970e3c6654e9b85520e3c1bf8d7c9d1704ec6c14e85857a0c2a736c6f90c0e0ddc0dd82c71c3109fe104827e9cc33a2c3324bb188ba2ec26c3c1cf026230d26b6c97513c627d447b8bdb0212185430481b69a7f08f474d8242852704c42c18541052530d6238819e8b9b085c149405180a224722e2ce6d09190146742805100ee265c1bd85c5134e34fc1cf8c350ccd17161528d8680a301444aa898b00ee265c1bd84a317de185430d86090df61c34730834508e235b415785cf0b6a16dc2c185710b9a3aac2e24e8580a2255475c8ec5054a0e441bd832f1d0e1994742839e9d8b0e646b6cb391ad93af640d8c689d7334dc4d34ead92ce) (q (ReplayFast.packedGroup 6 0x32fa0b6c0b70b5a077c0b6419b816e117408c807d09661a8c66886a50ab216b40ef846b02da107c0cd883310b2155424888908337182414380a90706098c1b0864680fb02dc23785ad0b4e173c22e811903be01f415b8a5909661a8c3528cd10c12066c544856c83370adc52c816d882e2a24061407d913a339c08e8a590bda066c15c807d02d9227625986a50c121a8c6688a890186105c2b6c859108e21b465e8cbf0262040c0cd44898c8e0a1c1b08ccc883f21544268bfd1089100e13a8a9a816f02dc155833b151202da16dc4a508a902de05b833b19c10b6628b84d085231274140c609025b1a9425840b78aae0cec0ef85810dea351c2af8559018602dc20b82150826166409685ed05b60912096c417042a104c1dc83ff18da0a4464f8e0705b2362c71e812d005502de37a80c316222c3c14080b71a5e100c1ff841f05d1105e2b68a6117d203bc5ff440f9cb216ca140cbf7184e326c6378c8b01da0fa44374215842a20f4230889c84a3134412882808233155c20b84a903be160423585ad1c8e103c244855f023237ec03d82429c8f105c2d6846b0dba157c1214489891211ec7238436882f155c2c084a903be0cec6a38ead081e122423d82db082d0496244847b0865046609281190e0e37ea756cc6d03a93aa62818e4d893637743864e0d86ea1c7624d8d3a8c0b126c30285f08a07126c2e4441799ae10261ac834f05c90b5e010801301810a0e2c084368477079c75441df8aae077a110c43d0795077e0ef833b0442156c54442218b022aec0ef421588ca3ad20efc215067603242af84090ab2101c20085cf0b0238745848ec10442038c06e80b50486091414182851a5e3934281843503be0b5c16e836c8443032470682451a5e088210ac581042a157c2ac835c842b16042e786f501c2036c07284a9067603242af823b048609140968d2f042a351c22e846b044212cc35186a50e0a1824756849b0e3a21cc2df85c90b1a105c64f815d10d53ab6755837b1d592c261c28b089d93021c0c54ec586e606f2754c1eb04bd140e05b8503009e02fa726c45d1d5212cc35286091c993ab675582271d593b0624e84b11dee1a8a75cc83308ca21ba688c5710b7908865f88c6b18e208846884e1d9c3a363a22cc13108b13ad622f884083bf2c6c58a8a1f160a077c58f4ea9893612bc3518cd11d513ab64d18297130d3aae48a8297121d3aa654d88589d4b126c2434e9386ea126c77183a09d0f1a4c2e04e8389360dd469c44278936109a736c385105a0b9c17281e716f139a66c484529c0f079c7034e5b92e2096c4834e4d92a2096c48042158a2a362410a47af852e1eba11dc1e70475391e69782e89c6b02c44804e2b916611944a742d9847e0b641214d7f8e360a5c3d54c9f857238aa1e0c4c307810b86130825f1afe0d8472342db9a5e0b8216cc2d905b50b8621882e1085d32760a6819e847707a411d4a6181da03ac5f3450399222fdc64e8c9f1936322c28183e31c6a298271fc49d1df2073a706cd9f1299379e2098d9107fe115216dcd2f05b610d26eec6630961371e24e84b09b6b0dd41cf4d9f928e0a5c42c4d87893a184e258861303a102de6488bf718de304464e8c9b005e03bc05b43ed88ca021c1f64d7b852e23126b6c499088d15e62bc8e4c834b11c409181a48a970dec30486fb050e170c054854a9a470554111830c9987047c0e44a4387b6290a073c06d1986025a062c0e70189341626d8f208ad30cec2b44cc7892a10c2181c0bb0236070207fc30301fd15b66048bf101d23082160c19103ad039e010801b01cd03fe07f856d058132d6071828c9967069c0d4890c9963052c75a44cd8952133263bc5811d3931ce0a18d8296d3129c5b44c458086066a619c37f071a0a7c74144e581a21392598c4a71b892be61c88e868f130af43c4447393760c544e142778e0a11cc13b4aa586ea170a414c5910b2a3b0a406c4951b211f9e13582fa829f16fc0a7802a8ad7144c2b54675870219d23d4c08701e50bfe159831705fd1e2619786408527032414940a58722085c2518641014a0c22365c31b1662295217ec2b3073e3c2c17e46ad8a822dfa322c32d08fd180e19783088ba3206c30a45c783f608f22a6c023003a039a2a5c53304c1131e1bb81091a0e2952233c04b025d06de2a88b7e81e333ec333405180a203c42a6860300ee06dc189832f068a119c365892e88cf01dc3d4829d06ee171c03b88f71bce17440848c45186636dc6d641b780a203c42a68603053a093403b85110a9606dc0fd84c708ce24bc400896713c627741bd8bfd17ae17044f6857108de16cc2ca859114f20a02233c051053a152c0db81ef098e119c486893f126e128c1b8831505660e7c332866719a2192c6c3810305a1119e028829d0a9606dc0f784c703f61444126807708ce191418a8ead101a128c29e881b0fce172430a85410b0611c454d85b3019215e4146821b050119161bb8c69073e19943338cd10c12192c113864505660b44081897d0946361a263c077098e31a45528077098e1ab4365c90d127e24dc458837119a51ab603b84c706ee171c2e8c37700ee35b407785d0836f01442a5829d0a22093403b8245047a0204104821b0d9606dc497896713c627741bd8bd70b8614cc3608261069e02a42f78607105106de0db890d127e) (ReplayFast.packedGroup 6 0x8d2187c18302fa2b8c2118aac846f00fc51a8a1b07b617fc5168423143100b627b8e1119b61af4016803f17662eec6a58a3107d626fc5d6402d89ee384466d86bd0c6217ac3178659098600fc11a82ab005a08dc51a8a2b0a3628b426a80551ace28da11bc03f02ee0f8c18e8d7105861b42016c03f096a28d40bb831d011a0b0c0168206846b286c5738aeb07c6352a109c03f0485084651f8bbf07ba2ea20d8ca2516a20f745a6406b80d628cc5d683dd173101ae0358a2d07c22e52035c3d907ce28c201fc5bb091e0dac242847d03ce08b411a8237007e2c540d8845500d608441dc85130ad6385c2768405080e084c5478b6716922e1c5c0806314e9084e1098b5316e22b8c5e48bc709fe37b413986f684270f9456e8b4d16d62e845d280670a4e101c1098a92842301ac0238e470b2d083e5c383df170901ae18782111c2e1084211806b170a2d445208ae080d70c3c1088421041e14346e685a30a361af466d806b16ce2d245c686f31b9101ae5b2806b0d3a2b5c6e48aea8423373410883db15ba2d345c08ded19b61af42cf89c19ac6146a108cdcd042111560d88b15007e08dc11689c11b9a11545b78211970a2d445708b95042237b25b7c3db16092d1e5658a2117c929065de8a21157927061168237036208d4242848b00e6290422b8da506d20d7c14584850916115c1b2830716222bf457f8b21159e2bdc58d82f3088209cc4e04a4180e60ee40d88b15046a08b40238369091e0d9424581e71bea04040158407014e39fc5908d8b160a13ec108ccdb09b236720d8c0471aa6115401f81b118da0ee458a8237046a08b42dd85b903ce16cc27884d109ee143c10883e5160908465a98b71170e2f345e48b9905e609cc26c86c7042111560238e46836308d41168237007e2c540d884551c2e12142458a4114ff16542294a41808e354a22acb0507b62c2a0d8c0470362354c6e6859716160f7c5a98b87179a3664035809109aa1b1a0d8c4550b2e06c470b45978b2e0f6c1ef8b988b2f2eb41f28b948363011c1b4835708fa122c2618a41175a0f942cb8b95036228e46f5843304c616041034a4187be2c424dfc5a3178111562d18b26841f135426b8d63018b28e45ef403f807e083c0628bb2841f00fc71e822d1c6e2d5a062c03f1c7a336c11b8b89045a2d5c11a8b75018a2b9c2dc8407154609c40318a41041e024427b82ef1a4e2f72062c0670d3a0bc46e48bb3041e37ec5ea403f9c7a355c66d8237046a08b41af8365168e00fc18389bf09fe36fc062845500ce397c6e48a8f171a2e1c214840d170911562dc848509162b6453f8b6f15de101c570845500d6166c6e4850d15d52dbe57182f31ba22df2062cdbf09fe031456c8a7f16de2bbc1798ddb16fb08445708273081a2baa5b7c30f1ae62b82062c4ff1cbe370c5c8830f1ae62e1201fc22d096a1afc68580c509ee13fc01f8dcc818b08b411a82371c7a2d1c66d85b9018a26fc6df8e1105de2dbc5be8e598a26349e228859a96fb355c66d8dc91c220bbc2dc8b7d0b3614346b98bba96fb10ec1e78b0a96df38f466d8dc9046e2dbc5478b8d081a38dc5c24b6f9c7a336c6e48d5701222aac5f1840d155335cc5df49bf845a2bda01fc36506be08b411b8c6d06120ee42dd85b908fa122c0f38e1709a22d342788b61007e2ad40d8844f085d03160628c6d045a26fa062c22d018a26fe585806b15ed1bce5c2806b169103161168237018a2bdc57f82f3164103161b2835f045a08dc18482351c7a2d1c66d8369018a0a244df86f31b7e09cc2028aa88de72a2c13a840516bd03161168e3d19b603141088af6818b08b411b826906ca0d7c1848e590772011c2dd85b903ce16cc27884d107720f4c37987cd01892d1e66d8b4716ce13fc5b78b7d1a4e024272cc44f03261bca693c0471a4e2dac723c4f307912dbe66d8b671bda2b5c6ab8d7318da2dba71ec6bd096a2c5270bc5bb0b72079c1db84f309a137ee138840d1545373627e84ff16a1368651c8bb69b3328e45e34d8b95ee2bf46df8a829b0b2d4c5b88dbf153935c65d98b9d07ba28d26b1c4d909ae2e9a222c5cf1da50f461c081c080d301a422283d082cb13fc0b243ff8dba0ffc6c84ce78be23386694839e999b0dfc6c24655893a34ea319c1371a9a0c5c70b45058caa376a109c2750a0a084c3198e3a8a17142c6b84cb1893e3b8c6a14b69871e2da2550c38303ee2a82349c4ab0d26386264fc2b31d150e8e73083a29773126c1ba84b10d461a9435787050df6178c2e485c1073e160c2b883130b652e8e15b83231d390e7618a839c96f30ddc0dd4b0f8dd6163a581c2a11b31137e01984de94b30cb465843a787020e9a2a9c11317710d9e06e8e3c84ab154c12a435586ce0164299835504c518ae035862a86c738cc1b1489d89463bda175c38516f220b417540b786e602da33fc3850cfd15b621682e28aab34d465f441f869e0c2a0efc62712d106e658184ae83370cf46b140b7974606f203ec55f00fa150405b845d0c0905b621082e682330344370407d8dea04642e7807d016e168c2d685a708ba156425986a30d4a3344304819b056e05b40ef838305ce11ac0818383083e098c05481b9105e21542488844883f0d6c6e68e6300f636820efc4b30d5e178c35286090d463344419884710b221b46da8cbd02e6))) (q (ReplayFast.packedGroup 6 0x2a4c2068e37172900be26c8e131a0639f2002ce7f1ace098a001cb1515fe000c01f8005005e28945168d971462017c0318407142d017e01f8d97146213fc2dc805f0d7a336c0488e11147e0bbc72c405f89b213fc28d402f805e00c61f184b507c6017c70d402f800a00fc1218aff000600bc5a684ff006235dc66d86bd19c615745d04031972a31b45d4402f87d214fa016c3e90785001657f803f04860014016806b01aa000c01880fd07c60224046802f00ea135c5e58e2f099501d601783e31cfa1bb4362816f030617ac3158e0f00ea2a7206ac42d0061023601f8243011a385c26a84d714e62f7c12b83c0811b2bfc01f8243000a00b4035803101120f8c6cd408987c6385c5a98089005e294412b86d10cf22d8435a86bd1aae37845b1850d16be378c70e8a8a81132d4c0c180890dda096426b867916c100c61f1805f00622d4c55a8e2f1c1500c60b283e31c2e01540748031011a2afc12b8dd11b1e2b2c53d850d01aa2b1a0b2c18302fa2afa044cb5316b6060c26a86ec80d7001401683e300be01ac044842116c1022670b84f70ba638a2035c03f048602242cf806a81d30f8c6ea408d805e00c45224089800a00b41f18e1709ee2bfc04484210bf22f92044c3e30d0900b6002803f04862894044802c80d70d5c1b2842300d500b601f85211465001627983b7007e090c57f85bb091e0dac242847d03ce00145128a310ad628fc179802d011228cc2d98e1709ee00fc155855b0da219e451b82c31432338c0c08e790d8502261ab8365011900b624284f303ce0edc23e85bb091e0dac2b585af084216d2002ce17007e090c002802d176e09641e0402d800a2bfc01f824309e60edc2dd848f06d6121423e81e70ad600b4044855b0b6902265ad8cab178e01741f586ee805b121427981e7076e11f42dd848f06d615ac1ab8365084610840b886d104b22d6c0168caa800b2bfc01f824306ae0d940448005011b108c210806b82e20aac36840059c2e143c24284f303ce0edc23e85bb091e0dac2b584d509ee00140358af6800b135470b84f716c62f8c5e6805d07d6060c6e781650d8a09ec2f58aab149e0014565808d14ed022626a8aff007e090c70b84f716a201ac5df850d1776022435e86c519b617ac5238a99137e2eb41f58183149e001455e8a5f011b095c05086e28113385c27b8ce280d71b1c6bb402d95861aac5ef4003807e16e41af8365060e084c0018a2916922e2456c805d09fe00b45c8806b01122e046dc86c5011a17ac5c280d70a2605e42cd844d170d023627f805d0d7a1b1466d8d570bd6376c1e7813b01ad022601f8a29171201ac02e85bb091e0dac242847d03ce0edc279856b170a386c01f8a29171201ac27f808d171e022412c8dcf1715023627f8e28811312140f383b708fa16ec247836b09e615ac5c28679156e00c4526859f170d01ae1f483e317022e142898e16805b00fc0018a291692017456c8b8906ae0d946e1863119b617ac35e802d00d60fac1f48b871702108c0b686d080d729945c78679156e00c4733402d8426000c5c48b4915b2370c66d86bd09fe09646718b8a8007084c01f85bb0b72079c0018583005a01ac5ab8ae700ba35dc0bb862d0c6217ac1088b9d075e00d404680891ae20ee435b82c301d208d40fd81b109a108d628481e11dde081c5ec84d309da158c5e886e90a4e10145ea40e9809a299c0748407154508465ab8d770c6217ac0bb85831c2e06c436882c30d6d06c65ab805d04ae299c017808901d22a8c203840b0a3101ae1098003005a0aac03584b507d206c4108855f1755084636882c30d6e05dc18741b19a5e2d32035c6bd0d861b1466d86590bd635dc56a805b05ea05dc18e80d705861b445a6402d807e28d45128a1b1b86336c35e862f0d320bcc27f803f0a3612dc26c84d70b1e28b451e8441084228ca001c21306ca0d7c183803f0b72000c0168a35144a286c51f84ff1bda144c66d8e170b361af4516844d1a9e28ca016c3b90b76123c2dc836b090a11f40f3802d16ae2b545b1805b02ee144c2b58e170b3613c45a6844d16c2035c5a9806b0bcd00b602e802d09ee144c5ee8aef1bda05dc3188cdb0bd61af406b8ba9046a0fac5e6842308422d1a06bc3e91cdd00b602e83b90b7616e40f38e1709a2134c278802d0362035c2cd844d0421035e06b8aee842313fc02e80d70a3e2b745768ae300d61afa0d8c02d0b722b9c5ee8b9d17b205dc2cd8035011a11342f38bc500d7342c22d402d8b7200b45ee8b9d0b360f9c2268bc4805b16e41f583e917522e64226859a80070d941af8307007e16e40168e17000608440d88d7100d6166c6e6843b046e0f8c1f48b94846f00fc11b8a3080072fb41788003146a28947288a2c80070bc4001845485e316e45738aef15c22b746e6859b08760f3c6e58a2a80070bc40bb80030d3a37b45d940038b7218bc31882ed0bd6000c046843b006a166c5d4445596ae2b545a88b4d02ee1364740402d807e2fb427b802d16ae289456a8b5116c60f8c22a85e50bd6355c36284291c522d4c2cf8b6088ab05dc1f18005011a294401a8e7f169900b627b803f17da084c016850d17ba28fc5778bbf07c637b40bb863119b617ac35e8235800a02347148a7700622f9412b8679159500b601f8bed0426146401682f114362b9c57083e31c36) (q (ReplayFast.packedGroup 6 0x364a0d8c4ef00bd065e26d819682ff000c11e416d831e025a0b2c373052206f205ac31b046501ae2b78afa80a3005c131825f0142349201dc01709da14ba012c01702fe02d200bc16d002e00ec028845d02ca1e0c028845d046e15c40128d750e02198c044402580a2117401d80250eae1df423088191bfe08dc24d87ef0ae20de42e08ddd0e01014601d802500d61df424a802500d612cc3518cd100761df40d6827b0752313c012806b00761df424283bb00a206c21ddc0250f7d09ee012803b0efa06b425283bb164e1efc028c1ad07760da4001838700a101ae01d827b0e261c5c1ba85f10d5e178c1cf831b00d61c8a13dc27b0e763a0c3d783750be2109c35785830bc6084c1cf87b706260c6c10b83911a8a1eca13dce83052e17c435286af0df6178c13d874106ea35d42e1839f0ae214cc18d8abb0fad09ee13d8b7f0d4a1abc37d85e307821d3c1ba8d750b860e7c2b88533062a2aec3a343c18d5e178c35286fb04260dd46ba85c3073e15c4299831b15761faa1dec5f11a5235721dcce390d490e961b883a4876f121c1cf43a9804a1d5c3cd849110310e9618d839e86d71b846d782750c090aa61bf82a919950c7e1bf8d00861f0e3c6664025892e009401d876a804b12541c08025166d0bce1578341048909661b4825884f709ec00b405d8b9e0172178c5cf19990b661c082d5871e0a0e1578d7c8403080452a427b8a82180212cc00304bd095e1c08d00846f1254725423587020e92119ca690921064e1978eec81df0dcc32a408f86ea1952035c12b046d00a6256869514a9007e2c084711581005e04787d1058601ac0148017046603bc11a812f0326007a11ac3b9076e30e461b8a431875064e1c38495198210940c940ef84663a5440f876306360b0c1ba806b003e15c416a864d0dfe35d200fc06b07720edc00f8c39186e08d461d401f8e5e1d8c1dc801f076e03bc6fa8823010e2fd45f983db17f106ce0d98daa82db11c40b6406b80d600ec3c7423587b6208a035c4950206388c40f82330ec60edc1de8235086e08dc2d585a71046200418d806a846f0edc1de8495050508d61db83bd198d08ce2388192845333c40dd421386ea36a2108c38f1da1080634a84b283632c9c59283ba8333328463f82cb18ad05b60b283b7077a00ec0b687828327059441141838e0a103a0bec131197905e61c78e7a82db047c663416582da05e41dc816507ca324a0bcc3b707b20f7c646417788ee33020b6cc9b076e05b41ed8c8a82e313e4671416d87723242077c029002e0edc1de80ee80d3141c034416587720edc64440ef885e1254097406b87720edc07740518ab2157c12f403b876e00ec1dc8c8900d632341ef805109661a94304864307c62fcc64586fb1c3215c40b2819918f6064c6238a2118be0b34081822f045a152c17487b282cb007c00b8096807701ac00f816507ba0f641ed8c9b17f205b4640803b01520a1c6fa86090c2230ec352870309663864166808e807701ac0b283db07b2326c1ee8bf902da3204654801f002e304c01d81711bea354c04b8c3b189605bc07d81770d4a12cc028c0510e5d05de40d86770df6386427183c482e30fec2ac8ca482db007c00b8199012d059603583b9192632641f48bf507ca32441dc85a30b5a169c64b8c7d192a158c26c83b902ca31541168c610772007c00b8df51aa630e45108c4882cb010416586251cc901460da8050827b0e0c5d140ef997232dc1ed8cba81db078c0f2863681d30df422240d786fa0adc18f864681ab0df41d4408f8e5e01dc400408d8936172a035c82300d6022624d84b080d702241db86a50c121bec035408b8ae2040c5cb408988ba022441184af0d4a182437d8643050e386453e810301521f0429984710ae21d6452a8aa10fe5022624d882280eb14cc0548b2f14f901ae70c8af10c8501761c08ec680b731bc5fb80ed184d00fe1c0869e806b0dec6798a7c805f0c946a340058d9e158c56f400386d20d7c1b2803f000608a4115800500ea145c36e8e17006a016c51a83e7005e2f1202dc6dd0a2e0da41af836507d20f940178a32806b1b7428b836906be0d945168b9d07d62e64017cd151a561134047400580ea01ac0028003045608a40f3851700be13c40fd820100ba00d458a8089005e12d436285eb159e016c0bb80d681132d9c56b805b02ee12d470080d6806b2c5401a808901de03b46958b1f096a1afc685845b14c6363c54e408996f612d433986be80bb079c001805f09e2145c02e8005045608a423e848b01162dd45b380890119022e0f3800300be08040fd84f10a2e01ac02e80050456022c58a808d005f2b6402d802f1c0610145c64091880a2f82046c4b50d8a17ac09e8ace811711f424580899a5610ba035cb0500bb017400181e700d501d602e8b0a80d713cc585805f8b7616e41dc82d880bb00fc50f8031162900be01a86c50bd6022c07780ed14ae363c547402d8b721454182859a80072bdc0018005807e287a001c00519b61af43168d0b162a000c697802d17320fac35d40039a5e000c2d5800519b61af458a84ff1381001602e8b15000608cc01783e907c60cec02f800516d5017e6e48005172a01562028ba4800b1b4402a836906ae0012017cb15005e017c35d402f806a00ba02fc05d000608cc58a8d2f15fa1af46e48dbf174a) (ReplayFast.packedGroup 6 0x126c0dc4001800600040168b270b4e01045938b15005a169c1ec85a30aae00f428d86bf1a5a000c0f88af2807b13ec27c8be2805b01540bf81e9000200b402f84ef007a16ca020c1f315e500f6000805502fe07a4016805f09de000c1b2835705ca13ac36e804100fe07a402f84ef03e60b02016c01701220154020817f03d22c5400080030b76123c2dc848508fa122c01e8dfd09fa00b4036807b0a2a13442b384d3032236ac02986bd1aae10a42f483cf15a6288c02b80651b120c1407e818f150e2d6468e407b8916123c001848508fa37f40168b2d0b6610b455981810d0211a2036c17f012200f4245848f0006121423e8dfd005a000402a804106ae0d94036858308a627942b685b280db005c0bf8091007a122c2478003090a11f46fe802d162a01040f485bb0b722d0c28a84d109a60f2a016c003087610f421f8b43005a2b4a01ec01700022c540bf8055008207a400185bb0b720d5c24283650916136c03d84ef085a134417184f70a2a147c22986bf1a5a01b44f281f5043e00f44eb858d159501b600b8b1509b600040bf80410b7216ec0f4805500f613bc268842d0a2a02440368221170a0b2455e406d80da2e4203dc017000205fc02a81e90b7616e403d84eb09a214542d9407b80022c5426d817f0122015402080c5046e064427e8dab00a61af43628d570bd610a457f82cb09be2bb451e807b02d90316001836506ae0004172804113220aac12c409180aa010458a800100062cd45c384db01222eb46d586bf1a5a354455f842d04f607c2048c003166a000402a804102fe07a41ab836500be1b7427584ef05ca09ec2d9807f8b323434360899080ab010458a805505822c1458584db036501561608041162a000459380551702155c5c684f91c9d0156020817f03d2015428b8b1f002e16ec2bc40559a122c12020c17f03d22c540008b27000601042b880550b2e017c2ac84f480ab2c9c0008b1502fe0244020857100060d941ab82e509ae07a402a8b3504f601fc02f84eb178e031411783bb0b66160c2138996818b000c59a8a33080a00cc5e48e6509f234c4671407f975a13f472a800303e22cd202ac0410ae2000c26b83eb07be015459983a9146228e45db8557177613e467186bf1a5a07c202ac3eb018a01fc36e851700060d941b4835f080a015451d40c583d2017c275807f0dba145c1f5800306ca0da41af80c5146e0156024822f1a2a0152062c4f907d6149c1ee8407142e338c35e86d51c76157c513409180060da41af8365170e083c1e183e500e6145c36e822f17023454024805587b637e2020c1e900822e1c1078b8f07ca017c2778b80808306c41e281e900820f7c1f2805507c60244062805f1b42165a062c4ef09d22e82048c0c5174d01561f283df03d20fa402f805509de02421f4c0170b7616e42cb8bbd177613bc6b743e380820f7c00184f907c6165c5de8b33085a2af46718d311aa10f8e0d883c507bb08bc29384f9080e338c35e86d515fa38ec54143db8f8e025a020c1b1078a07a40018b351796136c1ed85971732017c2028041080e13a45e48a9d178e13e429383dd1c921b5a1eece3b045e2dc21edc01700062cd426d81e90b7616e4277842d09a22afc27b8e56836307a41f583e307d22f2c5d681b117310f160f48a33147a0f7c1f28a31036228b21e1cb8707d628a20bfcb270abe00040bf43c1862a0e7a1d4c27b07be08da13dcb8705962f2a0f9c1f315fd08de5de82cb170908ce18c8cd283e70b2c58f4191800606445968b41059a2aca0c8cac905960b3c55b406d80062d0c1648aca80032c5413d83db052a000c0008081047d000613d83db164e01b411b8001075210141e04001800616a42d285ad07b208dc1d4800114ee2d8c1e18b42800310141ec829506d20d7c145800309f6146c35f80011a5a102c594400189f60da414a83570006097403983d9080a1afc35e8d2d19b636fc6e181f3032208cc73a8d5514de00046e4423383c2000c59f8b4104e6149c2b187ad0dd107ce0018a39046607cc2038a86875301cc1a28de48467123c242847d0916139c1f28a5a8323000c5748b3b032239d46f28a6a80db0f6c13d8295164e0f141ee85a90b5a0f641d485971b9a000c024806d16662d4428d86bf0d7a34b466d8e751b7e297c6c78a9880db165c0248dcd052a000c247848508fa122c1ef8b3516a6146c35f86bd1a5a336c73a8a151b0a139c134806d04650f761dd83dc878b0f6c13d8b270b5216942d683d9078a1af46ab840f15522d8a207c23700060f1435f86bd1a5a336c2078b3316a239d46df8dc314be2a64570804300da064404b440f9aae103c71b8b52881f000c21e8dd30a16015c1a28b291bca102e73a8a5084f70f6c14a8b2700061694118827b0816288c51f8a3109b613ec1d485ad1b5628cc35e843d1aae356a205cb2707b60a5413d840b081d09ee1b4835f1a2a09ea207cb270b4a16b40018af316422c2c58884db1bc2372c27043a9875228c2205c3eb07c616b45d643a987be0ea21eec5ad0b2d0f6e57e855f164d0f6600184db09ae2d021e2ce7d0a3e13ec5b143c39cea13fc72a43c180062bcc58d8b150c52292a119c48506be08ca13dc07f0a2e09ea1ddc00306d20d5c12e8ced04b10ea62d68a328583000c579427b865e348211bc295000608fa119c0970582))))) (q (q (q (ReplayFast.packedGroup 6 0x35d4081857102c21fe424c812f0e8612443ca839303d207b42e48d5d0b060c4c184412f89321c440ee816f07c61e540e88cbd00c204fc08640bd80c604bc05e8571172e0b046ba412f83d200540138103025e32fc19883e30c0e055c3ca8cd10e0a1fe465e851d02fb110450e416182c2104c2358cd50b321e5423b817d08ad02f605e806285831c440f481dd0df233441f4816f06620f8c0ab87950ff212740e88cbd00c204fc16043e98df23344381874305121fe40b0879506c605cc65e40bd817a1d0c14487f902c20faa05ec33107d1018e1b9839908160c4c03180bd1bee0e845e785710cda040c33183e987d210243fc440b8fee0f6c3904409893212c21f4c3e907d7371c3ca43e98992054c23681a1145e10d21f1c1e903da19121b1c37315e90c461908aa685e737dc6a185710cce0d8c174408b85ca022c171423b84761cc43c582f306223a0a179c4650efd0a6e3328cd10e0a0a6a11dc2f30f1608ec2c18e92847708ec3ba81e7033611c41f18571068a16ca179c29505e50f8e3b883d7862a0c1e1ba8cf30b8108ee0f4833102ae1e140f6847f0eca12841ba823b02620f5a11dc1e903da0c1c6d1834f0eda08ec33e853315490f5e0e78cd10cca02f41d0423b83d20c342c18cb1052a08ec3b44311852a0072179c3450a210bbe2328ce6803b007428842df98b632a46518a71191d0b4e6d3839e85372a6c7228eda80c7018c14d42c98f761cdc18c87b485371fa4402831b0e9509c624e8b18803b07a400a801d03ce0d140c742418262360a0f5c2d30c85063e04b823e82c307a40f6839302c21664188416d99d20e920abc157087102f614a851080c7018c18b83150ea5018e3a183190fd900e60f48015003a07b40f3832f007215c4031818f060e02f40b682e8817b02f43d8419981921c1a0c7c0bd007215c419781e708121ec205ec01d065e07a40f68063002a025c23f8039031e354c0ab82f303ce15c40cc854d017a07ac068879d0f42117c3d241eb8fba1f7c22f87e2831f0cbc0f481ed00c6005400e809708fe00e40f38da30a9a02f43c880d10f5502f661182cb1839018e1978e0680730cbc0f481e704820bbc01c832f00c607ac1a78015003a025c14d818f033e10b405e418f802a007404b816f05de00e419781eb07260e441a784cf03da079c0c7815705c60f5c1388023181630046078c0505921412011c01500460302138c54d03d2079c62e8c51183e09c4618429b83d200542cf8d53061902f60f48015003a008c04b81c5031e02f46018c07182230340338a6d182509c616483e283d7018c197803903d200540f581ed00460bbc184830704e202f45258a4906da302c0f38c05002a167c6088e0718260a6c60082df031e36b214dc2c91aa206046a0427183d20cbc0f68307002a008c703849504e203040e14271802a00740b64063865e00e400a81eb003a07b40f38023182a2c746428b1f18b202f414d825900c631d4138836d037e30f416487b084e307a46328393072215341388c2c80c70054197801d03d207b417782a500c611fc04b8e0680c707a463281e718b215346168063194e136c27f8e270a350f8e3ca80d10fa909c66bf82710fb50a6e0d683e280730cbc14d82f30f5600e41c987910a9a0344611403983d20a6c62e81e718a607b41778309060e00e430f8cdb1bb631b463e403980721a6c640429b86260a6c179c2a50a210a6e18981e9002a00740f681e705361e44781839308fe1f2418483e90f76025c17943e98b0635fc658429b83ce1eac06881cb0a9a30745408a8305360c4c1f485990f922b9430a860907d61eec1c58cf707020df43b487b10592190a1f5cd7f0aba30821f4c7ab03d207b4184838b00d61eea14dc31303d207b41f4847f0f220a6c184838b07221eec03587aa85370c4c0f481ed07d211fc3c885990f9212842c1829b07d61eac2a68dd887d707a418981ed08fe1e440f583910c8204c40e7861b0e1a3394152828a85370c4c0f682ef03d20fa423f801d099e16641eb829b0f220c4c0f680a485371e440f387ab0a9a03446158c25183a0a6c6ed43e9862607a400a801d03ce38221f1c38b070233da1eec077113d086e00185bb0b7208f4288821b00810c8e53481ce803f007c697819a85cf0adc19182e687b702c405b43d9852e2dcc58c43cf86e61c24386870f0c12186c2f181bd153603ac1d043cb88be12ca1e2c13908c238fa1e1c4a90777335c61480c48037008400d82588513118428e425d86ea3acc1d0403b849a0a2467a803b04b90ea612680b901ba3b621b2c33d033d08a61b982291ab90d8e08186090c850c166688cbc83b70dc40ed404b8142012c00b42eb99ae0d3c0e342c18df21c0466885e103a20436321810d050d005e00b8cd8807f005c01f427b802e2da212cc0171cd9094600b82ea846f005c128422f802e20b20d2c0170349088600b857882bb005c0ae414f802e053a0cac0170329083e00b882883eb005c69941f3802e38920f8c0170afd06e600b85488367005c59541b1802e1f320c8c017173505fe00b85be82b7005c5ac4123802e2cf207ec0170cf5031600b869e8123005c1b1407f802e14ba03dc0171d8501b600b8a7880cb005c548405f802e056a02bc0170245015600b8d1280a7005c6bc4041802e1342015c017005500f627d8e14805b) (q (ReplayFast.packedGroup 6 0xde409d8755095e34e40d2802d0c0a1a8c35285330d1e1bec22485c102620b2c1898541052a1d8424c823b0e6a0e4c24a81ad07620bf4775873f06160c34105827507fe0d441b082bd043a1ce40288a9485fb0bf43b0423b876a0ecc0d48e4082770e04767413989320ed41d883671ad900fe11d8139007e1d9c09d8777072613320d2c375061100fe0d28499047604e409d803f07ba0ebc1da83b306ea39041848b01161a05cc2118aae87bb04c43cc880707a70e4c72943c786e20c6c18443c386160c3415e821d005500fe1c08d8102720e0409d803f1d9e1e5a01fc1311c4200fc03c83af076232242118c9085070e04141423b834a0ec41da84990892177c35384ae834b1e3424f81a504761e9a1ddc49f0b1a04ec12883170566194a0d2c4a90dea1ffc1f487cf10160e1c1c981a4875b0e041c781a485fb0bf4351851c8423173c10843898b1a111c1b3c5df1dc90bf61da83b3093e1972164c3b507620b22133c49f076a0ec413342f382fa092216fc599040d0b260fa8e7685833b9c6da4049809201cc04b423b84760eb4248428b821e053a142c3b50766127c746862684f70adc5cf426783ea1a4422442558c12096a128c3b507621634225424983520ed41d984750c3a073a122c29703f908ee1da83b102721122026c4a71d4d004e1268351057a097c009804d005508e61c8821705160a6c1b08313014908866688705059d086e044820f8d2a0582106c5310b0201ec55d41ff802e12540d681fe840f005c2528495035a11ac209845303ff0f540008d9107ee0fe400e41f587660ed431c41f187223baa0f4c29d0919079e14b8d3a838f0f744f341b9870e071a013c58d084d007600e80268367007420541b1803a0f0a025c01d0095069600e83ba80a30074028403f803a00fa0d1c01d04f5065e00e8250832b00740dc4191803a06920aec01d02b9053e00e814e831f00740ca417f803a083a0b1c01d03e9056e00e81f082af00740d9414d803a06c207fc01d05f903f600e817e81c700740ad40dd803a03f2062c01d018901ee00e807a80db00740364065803a019202fc01d00bd015e00e805680ab007402a402b803a00aa011c3710e390076011801c80c703ec01b8098807312741ec4023855e008a019c2b30c6d008e01182ab0f75008e155855f03ce316c0f48c67052a008c11d815700c600cc18982f28047037401c855f01c6008a019cc8704722fec654803309fe065a011c7b100460b246ca40e3854a037401c855f03ce316c0f48c67052a038c64382390f561ed45fd8ca9041a00cc68240e3859637da011c0231dad0376155871a817f3344382809b1d6e2872013c221017d005e209846b094a0f4c53f40158aa20a9400b83450082009c0f3801503d2063a020c2191969009e1528551004e005c2d085991a1e010405f814d01ba0d7c7824041854a154401380170b4a15842c8859500f6168413480c3182e32bc6568ca909ae13e428d86bf0d7a34b436a8e750a8e316c29284ed0081005e2a882a5002e0a3410c8511004e16642ca8d0f01c60954110800101fe0536209846b094a06b424a816b19aa34746f340ff854a154407185610b9e1444013859504aa08842c88041002e0a3410c846b01fe13cc1e38245012e05341b38f0501860d3c360414d80ae327401540ff841216642c1841308d610bc27a85ed03de08b40ff81fb08a2068c061841701fe0534441884f111a0acc18b84c6829b05345dc8892829b0c6411b8c7b1816320c1fd888681ff20ec41c8237106d038e2a882a5094a14440138595082611ac29980590ab216dc735822104360fdc249841d085632b46518ca9187e099c6474017854a144401385950b22104c23584a5002e09242db8e6b0a6601ec11085810436101c20080591a7e124c7538285092a03fc6ef83ab071102fe24a805519a9005e013859d01c6037415285110b3216542c88d0f08d612942ac8255080e010475380171b6e02540d2401781c603742888191002e053421a809709e60912013cd0f082611ac2528dc508a60f5401384c504aa14ec05f85590b6902fe19d8345065e36dc68e8d67040e10d42d482de804f343c252846b1b8a104c22983d5004e0f4c11080bf0b6610541a2832f1a3d009e1528551004e005428881f3058102fe20984a508d6114c1e983d51b8a04c41528d0f044201042d9833b068a0d041978db71a3a058c66a84350042125427584f3017e098404b8407047e105c104840f093612c435186c910b1103e44d889307c6222a205c0df01b200ac0ae8788808f0a9412180470479026603080990be505de0bb81d68813164c15f830a80270a8467a400f8026003c0b4414781f60bd40b98146817b02f452a43eb8b3239c20bac3730cca199c6688609197a05d40dd423786e208da0f9c39103e507c619281f0816b0dc405a421186fa08421f4c317193d006e009801a82470d6c091420b8006284a0f0c1e104150bf60d78d6a846f0c5417e41f39c6607ca0f8c39103e106e60dc823687c70dc431e40fd864a03f21b4c33d18ed048e1b4812286133384257429b85360e7a167ca9b04ea3b6a160c34502c507b61598c7283bb0dcc5e7416186ee089a0abc37b179e0b3c6fb412f8aea15cc26040bd8c121a94144406384761ff403180bd0d461a943578cd10e0a182437d85e3197e) (ReplayFast.packedGroup 6 0x34bc21a40c5818a228a048c07f11320dd414a8075035a0374448823300f2210203ac855012222641b98295094621cc1268075111214f42e58541028a33ec40d834f1aba17bc33241458c2a199c54d839f01920c5414783911121024642a8c3310e5018e04880630e5209a44448899025b001c25183710742199438285cb0b9214046fb825d0ae615d4359406380ba018a095c841039622440b38b54818b0a9c1c684a3049a17bc09c40638122222442a837704d2128c39480c5113207746a18df70cce0b3430483a3016e018c19140c5854e173c63c4091800e09a4251872901d2226412e8df71a86137433287050b92172c2b186f080c7001c0318cbe80ff0a7c19940758706093414e81f719de01d43604079870e07dc360824d040633bc08e833905d20b8c1ac82b9057613a4667807f012100ee1a78a96800f00ec24d8007076a0ecc784812c8097094c0ae403b800e00ec40e804b0ec2076c3ff80770e59012e413803b103a001c02583b3076a069c32e8607018e1cb2025c4a3093e1e9c4158cfd0e5a1f9401d881d000e0914413403b8e5a031441583b3076a001c0d380790cba181c025876103ea1a4401d87a7071e12a40eb8cdf02620944405403b87660ed400381a700f2197430380770ffe0ddc0de80a90f9e0dfc062882b00961d8423a861d17de092454d8adb0fca04c4064880b071a0a7c67c803b06521022062c3b3076a001c0d380790cba181c025876108ea1874324870d08261ae423687a717de092454d87e5026203243e78cf9094a358422b404b800e01dc025407989461e9c1c782f10f9d012e52a87fe8017127c72140078016001c3c6849519820e1c3e7403f837e04a401f804b018a01e4026400780161e340d181bf02561ffc08f87610252045c00387a701fa06c401f839303aa20aa003c00b0f1a047c3b08145000e202a0a2c13709460922003c00b09460924098878d000e11740a2882b03fe37c20f9c55103e507561dd880a8347002c3c6849503721f3a0b6c16d1549002e00587150016001c3c0845f0f0e00543b7849b0826068c0ea81f5069206a43b386b903ce1dea0eac49b0346002c003845d0e1218542e482710b0636c43b341a380161ccc00384650f0106261ea82da82f3081c0ff8ef505b5028e69482128017001c00580a302f2117468b86df17721ef20bcc46108ba05e45dc875482f30e042e78e9716460a143a64145876a0ecc0d48e8d05e504e635184b08147028c0bc875c8147119441040a18d460222005c00b09360ed41d981c51a2e1b4c1a7836f0ae23bf42e086f90cba06a43c9400b800e002c232849b076a0ecc05081a90c721c2405140a1814204e43cf40a18936028433287050147082c2e440a18dea1fc41d2880e807f129c2098495035a075466b82eb00be0d7c051400b89360ebc1da83b30eb6022435186a50cba1a2c5808b2307fa156405487391a5e157c1304007800e00fc0a281890142068c11d800b0e6908ee0d184a71e061d3411d83ad0ea908ee24d83b507620ecc7208427034a2c3458382f5089e2b320d1c49b076a0ecc720846f161902860c4849b076a0ecc00581a31c8212bc3548687075e0ec411d80a10e320fb43cf423b875e2c042118b0c8347126c0d18727095e1aa434383af07620fb440741a3876a0ecc24d8e41069212bc35286fb0b821abc2f18427097e12ec25c83c704261b942bb418989361bd43fd800b0f461f2c1c381c503261d741e3881682f3345c3e54145807e001c4158179028a06243d384a30dbe1d840d1813b1015068e0d483b5076638146a641898626173c1d34145905605e440e81890f4e129c0d187ff1e06202c18c81450ec1068e18d83150ec2337c405418986ea20ac0bc81890cca0e8425181a9097e12ec25e81f504921c2430a85c90b962a6c17a8e3b0db6163a0c4c4a303520ed41d9865c82f305e43d384a30312068c40e420b8b06081a0d1c1a9076a0ecc160418983121b7c3b041899d9a05e43d384a3020604ac3ff863310160624211832718fd06261d7832718f505e6253823b0416040c2538375073e19a4041811f0ec20624098846b03fe3a9a050c4a7075e0ec40bc838f07a202840eb81a3009e322c2278c888417129c105823b875a2072105c49519aa15c418341938b9e0ab433a414582a611bc08e83648273129c1d6403f8e2a00fc3bd878d0936001c3c383af076a0ec41d98e41095e06a435487670d0e1ae439983ed0f0100fe3c6849b04761d9c0038787076a0ecc2138e41034a0c4c01f8733078e0c643b9827b0eed00fe253815319be2b3417a87768017127411d4007800e002c3b3803f041635943bb400b800e002c3bd878d093200fc0d4826705920d0c09881430b061ddc1c5830b06a23b3a005c0070f1a126411d80070f1a002c33686630be1002e00387670f1a00fc09c820b0b061ddc0a883310726398c3b983710e2a0e8414b81930edd001e01f811f0dbe0bf424c800704761c646b2820b0e49001e24c816f075e0ecc003881309561a943de868b070e3b841fe40078932002c00383b5097612f41d8823b095e069435186af0d1e178c6b6844915f60bd40a285fd0db2151c30042fd9a2e1f3a105c49f076a0ec41c44051872a038c0e9403f807e1ccc3b080510b0604e2028c761027216343a6876109320ed41d8867f0e8a))) (q (ReplayFast.packedGroup 6 0xde471d852d02cd063e17b800500c6063c14b89d304e311c45dc418f81c6018c0a4ca09138e25cc1388cd10d4628246e3897281c70bdc03180e302922a1448d89b105e626b20bbc6a50d5e206c1b1414982920a5c49289d305e6273a0a4ca09050224f2071cd0f064d01461ca824d070e053c0a4805101c6063c2418cd6829305240878176864f001417b8063064e0a5c68b8988864f0c9c0024329868a31fa181c0510902043c70f42f786060bdc0028063065225140fe8a108653345c4d843039c1a0bda0a7c3870605026604c8de8820302e423c814f031e0402072c0e503610bd617a8004864f345c4d2430f8c12122217ec2ab0b8d0be66f4852701310bde002833f05eb28145048063134a0bcc68b893c85e7096c30486a501110b46251837504ba37dc1d085370a6a199438285c91db614042b182c6859302c404242c78a8e1b6410c42c189ba0ae62bb86e703090a0e2dc8d4884f3158c139c58f0d32061204cc6cd0431001e0038098825f001c097410d800e0432132c0071d21078600381e08457001c2ea400d800e0032004c00700110866003865e8363001c34641ab800e1ba20cbc00709810616003868881eb001c35840e5800e1762067c24f02b903362b88bd2815f346412d408f810e03e2042ccc5050d003e54d861901e500160478005001e2a144d8400f800a23fc1418a0900c601dc4f6831b06ea274c14b839b0cce18240078a551289003e002828300c6274c04789b111fe282403b89ed06360dd414b839b0cd2020c33585f70cce1bec32585c30a66003a02ac3870361003e1c3849500aa003c0438a0e801f0e1c03b89ed01f202a40e48103030a04c40e9835b072609944fe81ef1d110016141808f00c60b04002808f010a02bc1ca837501ca17ec542855102621c7414a83971e0a082410c8217133a003c18c830707c615c44ca819704560962057c37500c60ae40318e0d052e022435286af0df6178c6ba8aa5074a15c42998abb13710216141808f010a2a144d240858506271c0028063000e126c40a89a5070e281404486a30d4a1aa430087050c961bec2fb85430a8a172416389e106f2170c2e085370ae604bc24a86890d1a1ba42ee86990d061afc2c78317056609cc04280a9015e07240818d5505a1021600380f501f203340678279010a196c0d585da84e7193c13a827304de00f417d865b00d22ebc2038a9e858f269404486010d5217dc35286fb05e60b2416342f3852a09d40fb82c901e602a45bb8cef0a6616f42b8833b16b90b260438a00858f03e40548b0881c311947644055892a032407080db01ea01545a540058506018c0478005058323d41248d0f11b500161418063011e0b041638d0f05020b24365837b093637dc7418d43179e09740fe8665030213743828e431bd2001428142c9852a0a5c0ed89b903ee152c38486670d4a140c6ae85f10b060c4c22e8d468503126c140825b14090b1e49e82491a1e2492160c91b1a1e0dec4d282b984762622141c08f05060e3c17889b08507023c03182b9071e0b0414188ae85830b04472821b11f50b0606a88ce85733a6c1c782830422126c25886a50c12246c52a899481ab173c06a429d8b9e19d2142c0f904ea03ca06ac2ad01a9023e0318e95011e23fc4bf8a0900ee27b418d8375094608cc0358e43074a27f44e985410cca334454d80c91de508d618c8b16811f0a7474a849b046a0a1404788cf09621a8c35785e3170636d431188ee811f3a5411a8285053a126c04782a106ea08cc12684b10d461a9435785ef0df6178c1c88d75154a0e942b8853306ba276a047c3750466023c6c38601052a03242a0828d042e267214ece95046a0a1424d88f5134a0934150813919a217bc5ed839113e50a164b988c112a6022435786010bc615041098b7f12d9094624a81b8846b018c128829d050a08d214ec8f511b600e61ba8038850b02844e383750112195435286af052a1bec2f18d750b860e942b8853306ba26e2050c27119a20282077c16501de099e0758d8684a325cc4ae824986ea08ee14b871c846b018c4a9898900d62692101ccfb0d4907d615b864683ab173c1a085610b5e14cc68841bf8dae38ea0dec39502a20cc420482250616004e03d8012832735a42d9412b87160c9c11a40a58c2a185c31b86510fcd018e031849b1145022e1c181f7056e022a031c8a310e6029444c806310c62a1443e800706ea1ca425886010d461a9435785450a861c1437d85e30b9235d4552839f0ac615c426e85330dd22aec3758889062a163a052c06310c6064c439806310c62a1443e80a502562262052c5cf0149068e036828e814b21541bd8873014a226438e84b102560a5435286af10fa182437d85e319f6190c70c8d5d07060b34444412b90aa0dec0d3871d0c0212c414a826f0d461a9432d86090df6152c0fb86431c320b1c44440a590e6018c187886280c7001c052806310fa128c0d48729025622646a1867d06ea19943338cd10e0a2a6c2e485cb0a0209e42a181670c6e15945528d7509ba1ba4587412b90e602941bf82ad069604aa0b3c1a919a21c1417b865a8257173c74f812a818b0c4c17c40a580c621f411086a3094612c4451406380c621ca048c5830ae216ca03ac2b706420292031c063012222241bc8075018a22645c188910466345c420414588e2) (q (ReplayFast.packedGroup 6 0xf14156834b04f20bcc42f4279878a189c4824173927a0f14483402986e6127401484af061205cc71f420b94aa277a0ffc6af0bc6357418c899a82f7242452a8964820b041448c4179854e0a720bac84714aa21a20afc2a50a9e38b2095c2a30255004e13c88588007000c009402986e600a40ba839f0c0e05ec1824009802a0022014ccbf06e605d40c0839e8013057c17e88cd005212940af800903fe11940bc83ad12ed07fe1058426820b29544c940298012057c24d85cf05fa246423589a908ca1a4c75480290ae2160c082899282bf002417e815f10ce129404486a3093623140ff838105160eb44a3428b99a23534767898283ff0bcc487415f8012057c0ff80a105fa0224352860905160e0416a8e2a8517096c48b8465114909e671a8c1683ff0bf475c415f8012173c2358ca2820b0cdc2d8401d835a12540ff823d020a057c1fc801c82e705cc1dc41ff88d607fa139c11b051501ce1c38072847b06b440641e985ba0dba0a4c39105d9051e1c18ebe826b0ce417b40e585560522070c2fd00f1028e12681e8806f0e44188400d86e60b4a004c0a308760c3c072800d001200dc24e84b10d461a943578cd10df6178c6a683a50c023aa42808dff0fa626dc5528d750a6a14dc13c403781c2251a004c8b5093618046c384b10d461a943578cd10df6178c0e78061001100360068037093a12c435186a50d5e334430486fb0bc6073c1d28333123e0afc6ba8325056e2f0c48740379206126c70681db0962251c14a89570d4a1abc2f1823c801b22d424e88d90e7a229c75484b11b0e1a8c35286af19a218242f181cf197e3b146ae80fb00c2051c01b80ad0019039618780a30876126c4e287d911ae25643008ea90962140435186a519a2182437d8d4d039e04d409980e5124637fc4da83790b86170429a827281cb38642b1828714fa02cc05685350a6e0392187c30f0146126c25886a3069a0884706434d81c20dd46cf871c847b0e0c6ae831304790cce1b98cbf02e60e7a139c5370ae609ca187c33301420c3a199c0a301c22532187c2fd10d9029e1ba86a50d5e1bec2f18aa50b820e9410985330ae22aec4b040a39e060bf418780a31d4a029a187c2fd1e06028c43642db870608f215fc2131241028e05182fd057e232c4d1898501123aa430086a90b0609d42fb89a1010e03cc05882071d550afe05182fd1196268c0448ea90d52160c2fb89a1011e02c4103891481470bf47068d7b052e260c0518088814f20cc109886a812f335c1ad80a705d5007600b801c80270934009405980b2025c1aa4259894a088e686822305b508f637d82be808b07dc5448045047a01c412c80b906650afe757830e8447343473441058b7638c2012cd2f0d42097a009c223002600941b640978a662ac2009c2bf044a004a039cd8d052101be2098105012e01bc0398ea6847f287445a41fb83f608fa199c1f716ba33ba17ec0e10b9e0ab41d5834101c10bbe1a282fc85c311ac34b420d86ea0e2a100c38303ee0aac19082e081c3038400b820c81c3005c235841304020ccc17780e11b6216440ca83451cd50d262b88d7484030ccc10082ef88d60d2424d82ef069a2182177c49b0826129425886a30d4a1b243048e5a8403104c2358f0f002e0054252833301c2054c6d88ea70b4a164468683b481c3104c2358f0f01c20bbc44188951076213c232820085df126c1dd82ef06e60efc0ed8839062a0eda1dfc8371102119418c8ce685df212c417831b06e20bba1ddc83d10a2076c44240e1882611ac7878bb909360ecc25886a30d4a1a9c3828609010617242c18b310262038412d864311e604244ef40e1925624c4456831701c10ed617e8194876727fc17989388763015c21943af870e00ac148811b03910e9e1c38cc087470cec2d9439783ee0aac664438b8d462ed4357438984260c5441b427b864a09ea026c46b00990dbe0018dc086cf106422b40a788f6029a1b2c583084d02ee05d81f904c10d8e38086631b8d079e1b881e686bf0dc41e041ff882607fc16d429181720a42199c33302f311ac2098178869b12c434b86a280131c1450e8cd1197a35d45528db50ac61374311800886670ccc1a4c46b17710cce193897101121a9437d868b035a104c24a86f508d606e44b180a906f217042b8842f077e0ff41f980011b210c9e1c3849508d606e401f8cc085ef0e1c66e41639dfa0d640a9855302c50bb610b832d17610a661fd83f0852302ec015400d85da0032140c3251cb9099e1c88eca82cb0f3c50e4149868a0d3203cc00505ee01e4075c2951d41038e24e8291050e03ac309407985ee018c07180790292269448d895302ca26c20c7c37510360e7a0a4c2f701c601e40a4806305ea063c4a280770aa22dfc4f689fd062a0f6c508418f8aa2126c0c78b7f05220dd46c384b101d61a8c35782870bc624d4311839e831f242c179897a8293018c0a48297124a274c4ae816584ce059203cc0e305ee063c03c82950aa226941ba89531362127411c899d09622ee4351845d0c460c2203cc18f01c600140318079050225fc03b89ed06ea0e1c2a88b7f13fa0c545eb8307154a15c429986c1023e0512140c07904e2001203cc18f01c60bdc0028a0912e6127425886a3049a0a542f7839113e61c1476d8a1d0a02334454d8269053201e431f89e10daa) (ReplayFast.packedGroup 6 0x2d3a07ac35304a62cda056c0ad092e2342056c8fd11ee02b407a88f111a20a840828a85118504161ba875f17ae2a946ba8535020a0dd4134831506be0a6c332820919a2059c11b8a9b013a162c2eb812e81eb02b402580ad11862e0c46840ad91ee23f446e80f5021a2374478810506ea0c54159835f07ae199433385750ae61c1432782770df6189c2c18aa511fe14d4103846b11622cc411480b70262042c08380ad03c20bea086c8f711a2210c1228055116104164738077108503d646e88f7118601ac42140c59abe172205dc3151155029e6378c7107ca31aa019c379006501f607d810c80cb14f476d8375031e0e8430a8402804f1184013402980ca00a437a80130516118414484270c0a1a9435785850b121bec2f183a50fea35d455284dd05f101960148013001201e414486a30e0a189c1e2806513e20b644b54065878a019409d89a280cb09fc02a897080530194009800906ea00a44a1849908c20a240168e830d4a0c2429982950df60c6c2e0892d0ae20d7448c402986ea00a41ba82890d4a182452a86fb08c212642138d390c0a16142c4829500fa02ec05381fe81771bec302807d03ea181401685c10a4e1f0c160407d8fea00b42e08527058100a6412849b03b600a44fc831904260c1c72180350cca137429387050a06161c2c582b88053076c4f48581005225ec01e89ac80cb01f414486a50df61a8c3828065002602ec108893b0c4e38644f88571007a268a05dc07d05121a9437d86090d461c1423080130176173c062892d0c4e0de449985c1065615c41b285ae818b295431389d904fe041205dc20b127501f603280130012281400480131286126c03e8a55042227a203ec6090d4a12bc2328a0a80cb0a2c009828900ca1a8c3528cd10e0a182403e83c512e20df40ea862712d501f6248817a80cb0f14484404586360dc41cd403d870606bc1c98325056e3aec19a82e519d608140f48065018900de2a081f080372b6c4cc40138026002401e807d011201e41e28ea90d5e16342f18037008a02ec4a58afb13060cec04486a50df618042a0800900f234f46ba82950ae22d1400d81690bf502ee01e867f006d011604486a50df60cec1558d750ae2011201bc01300fa02243528609018e002403c8ea90b1a160c1e2803d0176244c48082b707260c9401b8b930c062a34487820902b2022435785e30d4618ec3378297068e066413e40bb802601f404486a50c12031c35785e30d461c1400480791d52163405d827915f6343c49040bb8026022435286fb007a0dd42e18533040101f601e80130176033c23085f100fa19fc0ba407d88c2109c2c683c510b221ac1c984610be21a9430484270b06211c1928cbf1a8a040c2c082e9045a01f42d740cf8012018a062c0cf151902ee01e80130936002403184610be21a9435786fb0bc60dd46a18d750b860c2414a80c4814f1bec1ba8d750b860314184403d802600f404486af0bc60e943008541001201e4754858d0b06118424d80a706ea06944c68e0d0cde0c4c14a81f11301029e0098375002600f404486af0bc60e943528609018e18042a0800900f23aa42c6858308c20f1424d83091a7219bc189829500e602ec0538a85136502ee1c38b7f12ae00b41c9853303f202ec05c815d078501ce4948b7f123d00f6009800900c611842f886af0bc60e9435286fb084e16242c2871f06ea00b42e085350a6e0ae2009c1710dea0024009807902e601cc4c7803d078a253404486a30e0a189c4cc804b865e0a9410b80470366123402585c4807b261423086050a86109c2c4858501121a9437d86a90d0e17dc3dc8379005a170429b80f513421af4043803d048505ce039801310d905c6039801310da0bcc48a4073802605cc039858106760aac0224073801201e410f80890d461c14313846100e608744ea8a8501121a9437d83790b8215cc01685370a6a200c35486870bee1a8c38289bd011a151407a86bd02e227bc043824387e20fec142421d801201e404486a30e0a189c02a8073870e01e41e2846112d212540dc8cc100e60cbc155821d04861f141b2830c843f087c37a8882843f0f1443083e9111a01561c9805482e700240098079093605cc23084af0d4a1a8c3828627049e095410f82f31261087e1c181af07260c9415b820519d601946a2820114a6087c2bd807a84ab118425786a30e0a189c12a821b126209541c9821b08c20de40168535095e1a9437d85c10ae614dc3bc86a90d0e17dc2138589095203d466b83b30d7a0324043851b053203ca12ac2f31255093e304884f111a295444181f58706075619281f482e701e41e2817305e6218206bc38f01a9004e06b801282eb1a8c382862710d5035e16c800900f20f1424d8461095e1a8c382862701ae04ec4a540d7801201e423082ad093612bc35286fb0d461c1421385cb0b0615040ea40138516126c23084af0d461c14313829d01ae05d4009828b053a093a0c3c2a7030d093e24d8461095e1a8c38286271226173c195824f04222442127c49b084e160c25786a50df60de474785c082eb126c23084af04aa1a9206bc4af0d4a1824435817501ae211a0fcc26304c20d8412781f902ba0c2a14ec2ad06fe004c1c78d7c8517002403c4013801201e41e2828b0186173c009428b801201e41bf849b08c212bc35187050c4e)))) (q (q (ReplayFast.packedGroup 6 0x127443889930f8600e44c38551002a01e409680db052a08e44cd40378936010c42c812312920dc425886af0bc60d7c337894b128e0cc40118ea90c020a5401b4181823219920bec5830a820c4c14a81f082a70cc42d9414b830203246c3817d02a6062424e81810192074466886651aba0c4c30a8609197e040c35180ef024621a41af886b02e2052c43741898086054c0c080c90246030c4a8894910b202c40b0860d0c12101c2fb86a5181e03cc25983e1129d052e1e580788227052c08940378b0600da0a9c1810192048c0a9849d03a2334430d86650e1a211c488837106be0e8448982951d56061676d8541047106060218123030206144a6886d1346263c24e81e4830b24540c0c043024606140c080ef12a2086c4a44181830a062424e8181096106260218858830b010c42380c31202048c48883710142195404486011b0e243c14a8a610a820a34118818483031a8c35286af19a218242f18cbd197e35740988103062630d20bec0431299058e38486150d4a28740cc81ce82ab361c32a82750c01054e0218900800f05740034143866205540d0412186e60c8c220812082333344382817d0135036e18a81428087010c04ac07900af11b4209815303123bfc06d8057033a02540b140ff85660c54120404b88e2047c24a816b086215f46f54043809600466f78115038a0d442a98357069e125407f801100860642025c33f0232126409181e906ee07840c0821b02be1c744cd82970096261a0f0c37703c221b20f4c99305e621a20f2c20f0961046642381e50246244423883430b9e0de408c41e58246244448a837102be1c74489804b1d55046648b849908be16dc08c84aa83c312c43528c190d5d07561e5887a834b0f2c44a4191868a06420d1ccdf02a20cc40d18477023631140e141a399be0544181418f8c4e24c20afc6270c1e0d7a01dc03b03a9018637c870119a217840e78cd1035207440ae80608247007c03f40e9854a15a40af812300da03a41468359045a0b8a0adc11d070a06b415b839102b60b9a0c2c6a307162be4489401b80362692003c09b000e2a6a0a1c143064504662b88e8681d30a940d1407f81d20b0c0178b030dea03a4161802f00fe0bf40708029034a06140c788ab023220e20c7c02901d206940708bfd030b05cc45c411981de063a074c0e9034a00a44598325056e0b0c01783910936046425840e98052069407481e108be061445940e9858600bc0748009034a126c01484af0d461c144598e3f143a04c42c18281031e083446441e38c0a109c37082931c7d027e0d484af0d4633443528605084e2a6c04d80ed0a4e14042c284430432390404f83f4831f063c47a41e18012233a0adcddf02b506fe31388c88367189c41c41a58586343c017ce95005d06165fe88ea82332a5c351402f805e00a403e81190b02061415b832514a600e44194185830a01f4014802f023200e40cdcbfd107104660178029030a00142c0811908be22f208cc375005a14cc55d88b2805f01f4014800511761d440c28499023211745fe88e9005e19fc2c188ad0b9236cc52e837b1a6a018208cc1191075063e5fe88e8830b01e400f800881ab0dec24e86e11c7e12bc34a806080fb001403e8957030a03544da818f04fe2ff44d94199888212ba06ac18f000a01f44ab849d0fa603540b783631aea2a9426e89b70a6a12c435186af19a2178c56d8db5063a3aa432b85890b0a06aa0c7c0e1030b260403ec0d5067e01f2086c2b706d101f606a810d01aa11c45dc898480c3018403e81ba81ab03540c28005005222d42e7837d0012236c5fe8e9711a90616002802911ae22d424e81850012236c09c8cd10e0a32f4220823e830b0dd445a849d0e7a12bc3708daf0d461a9438286fb154a35d426e823f0c0a158c2808527035606fa06ac02911a5001606a8199030a063c00282a9110506660c7818501aa00147518d1712560bcc4ef418f830a0cfc06a8005131d061600280d5030a0d0400280d51dbe061601488e081ab007c06a418185e6268a06ac00501aa084401486f51159035e31388e881ab001401480d710760e3c06a883281af0bcc46680d711e505ee0c2821908220fd4720403d8b0200f20bac49b0c0a390c04681810aa905ce2c68ea8800b09c4002410d83ee066a002c10d00520014469883501121a9435786fb0bc635d46a18571007a35ea002c249106e001435286af0df6178c6ba8d430ae200f40cc400584f6001419285f108ba16042d9803d0b060664658410d821a0dd401488d5047620e2086c173021a05d441a808906ea1a8c35787050bc6189c1d080e11af505d61ba831904260c1c33285710e0a339c0ba8502821b05cc014817b062604340cc8df71d0615c422e818e83330a5c419410d81c2189c2c687090e1e32c437d85e3052a0a5c086418f90662bec33287051572140a0bdc375073e0c1c332866d0ae21c1433185030be205d62c1845d074505ce0b9802911bd05ce0b9831911a620dc57d86650e0a189c46382fd000905ce1ba839f0cca1c14313828a82e311b4568416982963a120b3c7090c2a0b3a089c2bd02263ac2090cdbb1ab9044650e870b0ca20bfa015c111024200aa0aec1e303ca196a0acc32f03e104be455858d115d03c60788db4821b0dd42e185c1073e14cc2b8835d0711041630386090442) (q (ReplayFast.packedGroup 6 0x1c4280858501961a8c668809b027e110c32e852b0a8e1b5c15a824b06ea196a038c10109320014134819a8057010c00d8005054204045fe824d04d20c7c04486a302aa17bc4ea8359067a2db2001c005070e06b41d48551054209341c88283033a0894001807b04bd007e00f80cf003e0014038801f00560e040028bfd10720a9c1a540719a1e20c2015c02b003e20cc00f883b012e057c41c807100aa20c2038c09702be20e45c18004805f339c2138d3902fa181200fc1ad000a006c0808051063e00bc00f885d01ba05cc42f401f800a006c080831f005e2ff4021801f110100be002801b00a20404017815f0086217c002801b020200bc1b88387023e093413481a900c203b437d812d0b86170414a85330ae2051412f404380360e1c0d080b908e2047c24a8005049a0e4408983af02860a841e6402f800a006c028810100e22182015c101019d0016014804301420264002802b00fa078a015c02f000b034c04c802b000a048410d89c502ee0f2c4e54121814202640f182711245034e01580a10132001443c884902ee0752021c0990056038402140a1805200ac0a784a9013200141d68009028e0154462402f8056026401788348087010c46240998052034c090802b01320e3c00280a104360bc446640a181a6028404c80091d52229413f812e82430264069849b0012018c09c88330e0a09fc0d940d3803600ac154809981a6092405080d3013200ac00288ad043623ca04cc0d3093600ac00281e70142034c01580050036038424d81210436204404c83cb13fd02661bc86a30d4a1c1437d85cb01321722090c02b00360384754858d017e24c208dc1510a45034e050802b000a034c24d882f02d620ea069c01b01c2126c015800501a6057c2588177017e2132069c01b01c2126c01581390e0a189c44680bf9e02044c07280fc814300ac16c802b029e028424d8005017e01540f388ca817f126c0f3800900f205cc47440a181420b6401540a18056053c41d81e50056053c002815f10720154419407d805600be154801a805700bc015807d005222d203ec02f0056216c03e80a11206086c4ad40a1805600bc23886df17722562017ce95017e00bc01580a1021a20c442e81db10c10286050802b01a6211205ec8bb017a258a086c029117e086c45b40bf814200ac05f801b01c2043413f811b05e605cc4b5411b82e62412086c0d305e609244b840d38492073a05fc02b0036038424c81390e0a189c42f827f04e22182050c02b014202fc06980290235034e070802901123aa4357858d0bc622e457d827f117502fe050802b00360384124847100360e1c0d080a9023e1b7c04486011d521aa42c685f712d20a140898081017d028601581c1005220c2015c14b0056034c0f180a101a700ac0a580d300fa212441a81e914aa01e4170860681a7052c01581e5078a20bc069883e8057127400d80e10056066c03e402b8142006c070814b093a00ac03e884917fa018443b881b08e20cc413f887901ab048463f4061893a058a015c14b003603845fe816f00c20de401580d310a2213422f827f06d6073a030c01b01c22ff40b7849d01aa0dec0308e190ae2034c443813d111d034e1bd849d035204e40ae80d281ab212c1c1810c805703845fe8853111e00ac13f889681a70dec24e81a902723344382811901362a6c2e585c90a3a00b406a814101a615142a185850d4a14dc0f081968297052c0d281f503ca0f1446241f58296038403e8155011107a61e28834834b01f424e801b01c2066e258815586f212740d486a30d4a1c1408c815d0df6172c2e4802d0b8216242c2814d8a4e15d4163414b83ca02840a583c5003620ca0a5c0a1029609fc36f80290335052e0148155005e0534035814b106d0556050807106ea0552049c093028502fe0a1829080e32ff41c381a108e2047c446833102260a440a18071034a02fc35141e5801201e20f1c02900fa236410d88a6821b043442641e18c120ddc5bc80ed04c9074611e8078813316142c485430b82170c2ba8098839f241c050884e8383345c00d414f8032006a0a6c029117620ec05088d68237006c459400980120bf400d410f8036232a080c0e10035025e03f8836803304040878273012e00641484101829e05341ac83870382040466040978952046c087827301fa025a0dec01500f1068624a8cc2833b0a8467f41999a0e2de20c8c351083d012e0258dee8313118424c84af0d5e178c05e83c5074a241a0c0c11915f20c4c673402b86ea00aa0b5c1770961051e46d88d702be2352032cbfd13e100ae1b5818100c9008601083390056051a0a5c49d03520dc46c38655096209b435286af0c6e1bec2f18d75058a0e7a092c3911dd102761b8839c807301f44dd402f858600ba014c16f005100de15081bc80370cfc01b814b0086048c4a6898f093a21b405084b1130a1a8c3528cd10df60de42e08571023e11c40b581250da612044d2801b113a046436e81e2806f00dc24e84b1007201e40a586a50df60d243694039806e1274258812306ea00dc24e8039031206a40a586a30d4a1abc66886fb0bc607441cf83a1023e11c46ba8aa50ae20b1416682cb0a6a10d433086d1013a09b431a8c4118861af422f84b48313048c1ba849d10d202842588d8700fa03242a88ef30716263201cc12306ea) (ReplayFast.packedGroup 6 0x23c06b4023803a015c7818d0f094e025c03b8023052e104c04c82ab18d211ac2d2809308a6021c053804917e1056601c82970179055606c829700f905460588098803b0544092805700fe053c067800103b6007404441519d3600620a7c211005204941ba805700fe09ec09a82130cce1bec2e1853306320c1c2b88abb003105360ca82ab03f5052e08f80c70231013608980db029602f418b812501ae021c00f804d026239cc1938096809b11ac00b84a700f601342028560829700a4092414984b6036201dc325056e199401d866682230e0408881c500fd04460b780cf026a0b6406f81470222160c1038078828f01fc09a83e9019d028e13f812507d60bd400480a31aca025c1bd80e115361854304822701b1028e0648f0101c203440518070805b00b42c98148815b046410980d880f705fc1b3807a8007000c05641438006071a0a0c003196504fe0018472827b000c404413980061caa09ac003112504ce001887e825f000c4c5412d8006257a095c00311b9049e00187e0824b000c44d412380062282090c0031385047e0018936823b000c4ee4119800627ea08ac00313ed044e00189f4821f000c507410d80062512080c00312f103be001890c81db000c4be40e9800625ba071c00312cd0386001897481bf000c43240db800623da06cc003140d035e0018a0281ab000c4cb40d3800627aa067c0031115032e00188e6817b000c4f140bb800623c205cc0031161028600188f8813f000c4d740998006247204bc003127d024e0018940811b000c49740898006215a03fc003108501f600189d080ef000c49340738006274a038c003139101b60018a0c80cb000c44f406180062732028c0031355012e001889b11260c544454047893e0352021c00900f2104c025402f803200ae0018b388037000c501889f052e2732008c00301a21f8416889d080130044687800900363b5c16b811500560cf4008815b023a0e146178dbd01d100ae19e82bb1ab1002600d8ed7024e02e4004401b8006006c0088d0f12ce00ac5fe89dc8057000c0d189671706265a00dc01104ae004400d802b1a2e00bc687803780062552017c00306f2128406d899e805700ac008402d96fe085c177806c80570cc41528a59042e011c0f94029800601da013cc1b0b81007e00189a68033000c43a40138006267a008c01300320042009c0030026345c4aa40138006007c5fe89c30026262a00fc01f00d6000c68b8874803f3a5400dc0031a2e269a009c387034211c408f811301260a42004c33d03ee04d41558e99045d00161ca81d303ae036406f848108ee0ec2001c1230052000c00d8009118d000e001801b00120384015801f0026117c4714003803600240018029118d000e001802f01c2000c1bd801b0012001404b8883004e05d435688808007002400189110057000c004801b1152001413480e108c2009c302854100e5006e002801b063e00ac00d802d005f0bcc004800513be03bc5428964805b040424c8139001200ac441837b02021264002801b0542093438286270b92023444085830a820e441988181024a0a3c691803710b900ae00180090202006c00282690c023aa42a0858d00e5004e0708461003d0026015801308ba00a40048079005a00bc10d88cd00520014150804311e60dfc13f8cfb1bae23b2021c00501de2a14086402f8056004c0048214805b002403c80290006022445286a30e0a189c5dc88ab04fe22b2015c01b000a0c7c016802f0436004c080845f000a006c01580ef150a25da015c01b000a00b401782a1150a086c080802b12e20cc403080e31d7900be00d8005063e004c22e8bb90026040400d8005093204e408c8a8510c100b6009801b000a0c7c22e810108be000c5dc8938805700b410d8065005500b64468bfd10c1001e66880068027004c016849b005e12bc35186a50e0a182452a8043003e06fc0f24043893612bc352860914aa1a8c382881b077a043c06b80e0805f0794009849b095e1a8c382802d0006189c45583c500862412016c02d02021474352881b08e20ca2016c1010932001400d824d000600b41c6829f06fe12bc35187050bde189c6658904805b040424c800306f212bc35186a50e0a1bec0c785c119ce109c2b8847106262ae200fc005005e0382009c013030e0012009c49b00a2004c2578177093612bc352860914aa1bec1bc80051076043c01682f31c3203842ba809f1a1e02f2009c01f00a201c4001849b06f222b401684af0d4a1bec2e085750ae601f403c80131e06241a028c051003500de06c803680a30144002407d80060014687818880e3000c00f884e80a31ab4302402f853e0dfc101851c80470c6c05d401f86e2126c0178004800700a40014013893612bc351870519a205bc00981a91536026c76d8a1d02ba032c09985010a4e05ea001c01f00fe000c002800900f2180475488c70a8216345bf88de8007008c1b88003003e0014134800900f2057c3a480890c023aa435285890b0a1bec2e0814d0b85008e24d801f09620a2c35187050006007c00282690c4e035c0bc81551171000e001800500463aa430082950b0615040ac4003800a04ac001801f1195010e6878004803f007c1388005003601440808043063e00ae72681de803f007c0d48101093200141348bfd005618047548d870962))) (q (q (ReplayFast.packedGroup 6 0x26404b83d9170601da01dc06300a2062a009c0130076036a02fc00d0119013602680048077004c0898317017900b60758007868a014c0168159007601ec23880070206010c04b805f02260acc03880e101a2050402b819f026207342e880a480bf01c4021809701c20cb40b8807915ca1854023c609029100ee003810300f6010c016802f08e20a5c03b812d00760cb40b8819f00f204c456286150c12031c0aa403b80a604fc1a280e5190231fc032806118f631f468682ef0791001e016805302b2010c238807b052a00ec14b8077008e048409f82b3000e017c2b881ef068a064a023c07b005a014c01d8297006900ee02180e1012e01c468c8642805b00ec023807b00a6010c02b8295005a035404c80370a7a0612023c03b005a007a01dc01500f200ec03d811317fa038201dc01500f201ec029804300ae11c401d815f00ea127c074834500e6011c081881b033e18540988ac48077014c071808d023a05941a28bd70075002600480788063030c024841717ce101c018407b852a3a8403d8d0f005e345c14b8097034e00a40ac805702aa00743038705000201e40518113189a09bc158407b9a1e00bc01481591a2e015c1a2807100ee11c40aa801d07b6184409f87031e06386403c82cd093e01ca03ac08d02be047a039c1bb172e181c2b881828063303c0188c1280370fbc00d406d87ce006a032c3e50035018e231801a80c30f7c00d405f86ee066200ec0c70039016612680f4807301ac168402381d2004405d40138026008a01ac0350071014e014800480a3021c00d40218f52006a006c051005203540068e9b01c500360288029036a003401c802101a900360e5802900190146014805101c600a400880bc80a300a406a8051150a0562028c029017a009e0fe80d2804702ec18a80ca803302f401182f4800b001437a8027024a033c002804300fe0c6c1b8801901be02d41cf807905c2199200cc019000a010c0288147064e01e2028c01900aa0012013c0050276009a00dc01b1d2a035a025c5f508cd00fe190808a8037012c0a1801b022a057c01f401b8096006c02a80508097050c032801b008602841d286650e0a33440808bef01362a6c76d8a1d17b6018409880c90a82160c2e681148037024c0a1801b03b6028200dc0930096045400d83eb021d006e0a18093009604541988399093e14f42e485cb0b06150402985711bee0a540f8801a80a7050c29e85c90b0611c402581530229012e0a1831500ca0f6c036403f8002043a008c011005200fc2a88375046604741528238807f004405a81bc8023072c01f837100220a5c2518235006a0482008c03f008a19946688011153500fe014806b007100d601a812b066204b403e84710266010c03b80c70a7a18443818a1d0077024470c4035825a076c05a807705be01ca013c11100090086619808c801b038c05780d2800f0ddc0f54005800e006400682a90112001c00c8063001a04941b98135000a0c4c02580e5055607dc74c802100a60e5c29985c3006a1be2002c089000e018c0068125026a0dcc0d3803f019e0acc2388005026600ec384870b0e1e1bec31b86510bc635d404e857104d60d140ec400586e60e540028571004e0162002c47119fa017c002403f8112001c00c8063001a04d4092803b0e121bec6ba80cd14f900d6382803a801b00640038e9b011201fc031837b026a001c09c8125063200fc0ed800d1c86031401a85630a4e162c1604063800e359403181250032001c044807f03b600f4067406384fe006202fc0ff00c5016677e80788077189c04a4007800e00ec15680188077001c750803a800f049406f84a3024600ec044807b026600641508059000e0cf406e838305b604d403a87090c2a1882003c125003204cc1b984a3034e017c05b8d5d064608a4059866501f6001a03dc03b0112037c00c812506e619f40828a7d1c323b1465f85330ae20aac0548103028a098203ac2a101e1017e5c1804a8077037c044807f06f63a5409281db0466033c09a83250076350c14a8075026600bc16d816680af015c05e83730119015e1b88377012d00fe24f803e809f000403c404d81863024024c151013d00fe000806280470fa4089401d8052058405e401386320c6c08e40018026000400e4013892a004a00ec01d0026104c01181c3035e129c24983f9007e013c00e846b086100fe00e80130182017c0e48351069e106c0ab4023803a0e9c009401d802611ac2538129022e03f424a803f05d5004e7818023071e004c1788098802701241bc81a700260acc02b8003003a2954303804d0046196c123846b002e0c5c084819903de129c03680871ce6027c098837f055a01ec12f404d8092015c0018013003a0c5c011838f009a0bc4028404d8162295430685f7010e03cc5898e728027008c1c782f1002501260a78023071e0bc406a4023803a053c02b8d0f1e06008c04680cb023a02f40ac837b06320e6c3338609018e034a011c0570006007468780230092025c03b829718f20aac04c404980ae295430486670c1a17dc0118f0303b6013405682950091008e781802314aa183430485f70cce076c04780490159023e0118a550c0e193c0d383791e06343c2538071022631341598317082611ac137826b04da09dc1118c1f18c60bec2c1840d08b1012600e80b10d96) (ReplayFast.packedGroup 5 0x1e40af804300060e9433480830cd61a1c33386fb063604f4005849f018a16242c2816d0a4e0144031803b001a13742e0400d836206ac34186bf00d2146c00d4009801e00a400680570086000c00880e300120072006c00d0006001c01340198c12190c0d38107006608dc338852900ce14e4366822a801f00a400c800f01c1006600c804300ae0024089800100f2189c02387088033002400180010031007608e80bd06ea000c0278da880270144031818c801f003c00e80131d4100760098005001e00b4021804d00ae0084164801d0162007c064860d0aa2093468d85f7069e03e4012808118d601b4238805a804300b406c8df71a8615c4333854b03ba040c0a2401380260a8400282af001e00b40218057003e01f403580d8803f001416480d1024e00e40384013855e003c02182a5003d003e74a8013000a000c0e5802b01ce003c01880d100422ffc01781550162094402b4021800a128c010400f802600140018051001d00c601e80048057004c002800300a200c4015800f815200f4068800e80571254002800300a2287c00981b9007a00ac068802117d2128420081d08063014c001800500ae00fc5f5804b17ce012405882ab02aa2fc2009c0050006014c0288551008a015c02f803f054a010474a805517d600c40258b7f17ce004c0588e73026e046202ac005000600fc029805f00ae37cc6f28c010162076c06c404580ba00140018053008a004c00a801100f2044c0f680bc808b125402c8551054a099a01ec12b002201c2010c05109c9007e017800500ae012404280d1025d002669b80211a1e00bc00280210052035400f800900063c0c03c83930636011433586690bee020c028803b162603da00fc01f004300140108f0300f200f40048003072612a402a8057007e017c0eb8643063604c430580830075008601e800901b602f406c80550dfa015c0648a55016218342fb8020801302fc781800900ae0014024802d050e18243338d43003d013e33287050c4e013a01fc06100ad00d601a8057000a359400181db001900d6032803f036e00d201fc03f00ad019602b806501da0914002406580d60012030c1090019015e04c8e95012e0014014808d00ca01840778001150a0e4c0868077052e32c42c1805706260c6c05c80e51e0205a407e40579d2a0014014806500c203bc000810d00ae025c04c8a8500ee19bc3348083052e32c42c18393095201cc08d80b903ae04c401d4073800a3a5404b809900ca01840778a8500ee0a5c1e98301055631a2032ce95000a00a40468097023e01d41af810d0cca000466880ef17de005403b406189463a54002802900ae)) (q (ReplayFast.packedGroup 2 0x16cc3218287013e160c08580ab006a00640a5400180120de40078043092a000c18d83a50cd2020c000832f05be01e424f80c50b06004c01d8103026206446604001801e00240218003074a19943828011092a0004011862700f20054252846b0826005c103859104b201bc0a680368003003c00483790002) (ReplayFast.packedGroup 1 0x1474a800906f2003c0008057034e076c001800708e20d141d081fd1bee097433286670ae215d4327815d0c12))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24081 : (runProg 6 (evenMask 217) (s24081,get4 s24081 0) p24081).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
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
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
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
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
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
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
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
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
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
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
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
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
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
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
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
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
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
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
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
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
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
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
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
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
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
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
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
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3923 := (m.poolC true [25] [16, 32] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3997 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4073 := (m.poolC true [11, 26] [16] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4145 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4325 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4369 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4377 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4433 := (m.poolC true [25, 37] [16] 0 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4469 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4597 := (m.poolC true [37, 42] [16] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5898 := (m.poolC false [17] [12, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6133 := (m.poolC false [6, 34] [12] 0 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6145 := (m.poolC false [6, 51] [12] 0 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6173 := (m.poolC false [9, 15] [12] 0 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6233 := (m.poolC false [10, 15] [12] 0 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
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
  have Z6301 := (m.poolC false [15, 23] [12] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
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
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6345 := (m.poolC false [15, 63] [12] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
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
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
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
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6577 := (m.poolC false [34, 51] [12] 0 0 (by decide))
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
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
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
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  intro h16 h22 h31 h46 h56 h62 h63 h64 h80 h84 h103 h104 h106 h120 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u40 := (R u104 Z2030 104)
  have u102 := (R u120 (R u104 (R u103 Z2059 103) 104) 120)
  have u100 := (R u120 (R u104 (R u103 Z2062 103) 104) 120)
  have u112 := (R u120 (R u104 (R u103 Z2064 103) 104) 120)
  have u72 := (R u120 (R u104 (R u103 Z2066 103) 104) 120)
  have u42 := (R u106 Z2136 106)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u116 := (R u124 (R u120 (R u84 Z2672 84) 120) 124)
  have u60 := (R u124 Z3052 124)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u127 := (R u63 Z3211 63)
  have good : Claims4 f s24081 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4452 u112 112),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u84 Z925 84),(R Z5711 u100 100),(R u84 Z925 84),(R u84 Z925 84)⟩,⟨(R u104 (R u103 Z2007 103) 104),(R (R Z6902 u16 16) u80 80),(R u104 (R u103 Z2007 103) 104),(R u104 (R u103 Z2007 103) 104)⟩,Z3430⟩,⟨⟨Z141,(R Z4826 u72 72),Z141,Z141⟩,⟨Z1180,(R (R Z6110 u16 16) u80 80),Z1180,Z1180⟩,⟨(R u109 Z2318 109),(R (R (R Z7438 u16 16) u80 80) u116 116),(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3647⟩,⟨⟨Z455,(R Z5058 u22 22),Z455,Z455⟩,⟨Z1394,(R (R Z6309 u16 16) u80 80),Z1394,Z1394⟩,(R u49 Z2586 49),Z3878⟩,⟨⟨Z581,(R Z5418 u22 22),Z581,Z581⟩,⟨(R u93 Z1529 93),Z6496,(R u93 Z1529 93),(R u93 Z1529 93)⟩,(R u124 (R u106 Z2988 106) 124),(R Z4151 u100 100)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4567 u100 100),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u84 Z972 84),Z5974,(R u84 Z972 84),(R u84 Z972 84)⟩,⟨(R u106 Z2176 106),(R (R Z7070 u16 16) u80 80),(R u106 Z2176 106),(R u106 Z2176 106)⟩,Z3489⟩,⟨⟨(R u65 Z221 65),(R (R (R Z4871 u72 72) u102 102) u112 112),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u120 Z1231 120),(R Z6146 u116 116),(R u120 Z1231 120),(R u120 Z1231 120)⟩,⟨(R u45 Z2395 45),(R (R Z7471 u16 16) u80 80),(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3756⟩,⟨⟨Z499,Z5103,Z499,Z499⟩,⟨(R u84 Z1441 84),(R (R Z6344 u16 16) u80 80),(R u84 Z1441 84),(R u84 Z1441 84)⟩,(R (R (R Z2653 u20 20) u56 56) u60 60),(R Z3998 u72 72)⟩,⟨⟨Z615,(R (R Z5454 u22 22) u100 100),Z615,Z615⟩,⟨(R (R (R Z1630 u16 16) u31 31) u64 64),Z6552,(R (R (R Z1630 u16 16) u31 31) u64 64),(R (R (R Z1630 u16 16) u31 31) u64 64)⟩,(R u124 Z3082 124),Z4230⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4745 u72 72),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R u84 Z1039 84) u116 116),Z6030,(R (R u84 Z1039 84) u116 116),(R (R u84 Z1039 84) u116 116)⟩,⟨Z2199,Z7208,Z2199,Z2199⟩,Z3546⟩,⟨⟨(R (R Z296 u72 72) u102 102),Z4931,(R (R Z296 u72 72) u102 102),(R (R Z296 u72 72) u102 102)⟩,⟨Z1304,(R Z6210 u116 116),Z1304,Z1304⟩,(R u49 Z2505 49),Z3795⟩,⟨⟨Z530,(R (R Z5152 u100 100) u112 112),Z530,Z530⟩,⟨(R u124 (R u84 Z1457 84) 124),Z6392,(R u124 (R u84 Z1457 84) 124),(R u124 (R u84 Z1457 84) 124)⟩,Z2787,Z4068⟩,⟨⟨(R Z718 u80 80),Z5526,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨Z1735,(R Z6600 u64 64),Z1735,Z1735⟩,(R (R u62 (R (R Z3181 u46 46) u61 61) 62) u64 64),(R (R Z4332 u22 22) u100 100)⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z4773 u72 72),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1144,Z6074,Z1144,Z1144⟩,⟨Z2249,(R (R Z7414 u16 16) u80 80),Z2249,Z2249⟩,Z3596⟩,⟨⟨(R u103 Z344 103),Z4980,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1353,Z6260,Z1353,Z1353⟩,(R u49 Z2529 49),Z3825⟩,⟨⟨Z557,Z5235,Z557,Z557⟩,⟨(R u93 Z1493 93),Z6440,(R u93 Z1493 93),(R u93 Z1493 93)⟩,(R u120 (R Z2888 u116 116) 120),(R Z4103 u112 112)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5602,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1827,Z6692,Z1827,Z1827⟩,Z3337,(R Z4401 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4493 u112 112),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z936,(R Z5738 u112 112),Z936,Z936⟩,⟨(R u104 (R u103 Z2012 103) 104),(R (R Z6934 u16 16) u80 80),(R u104 (R u103 Z2012 103) 104),(R u104 (R u103 Z2012 103) 104)⟩,Z3452⟩,⟨⟨(R Z162 u20 20),(R Z4832 u72 72),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1195,Z6118,Z1195,Z1195⟩,⟨(R u109 Z2322 109),(R (R Z7444 u16 16) u80 80),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3665⟩,⟨⟨Z471,(R Z5064 u102 102),Z471,Z471⟩,⟨Z1408,(R (R Z6314 u16 16) u80 80),Z1408,Z1408⟩,(R u49 Z2590 49),Z3882⟩,⟨⟨(R Z588 u16 16),(R Z5425 u22 22),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R Z1552 u126 126),(R Z6512 u116 116),(R Z1552 u126 126),(R Z1552 u126 126)⟩,(R u63 Z3016 63),(R Z4169 u112 112)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4604 u102 102) u112 112),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 Z1016 84),Z5988,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R u106 Z2180 106),(R (R (R Z7076 u16 16) u80 80) u116 116),(R u106 Z2180 106),(R u106 Z2180 106)⟩,Z3496⟩,⟨⟨Z247,Z4908,Z247,Z247⟩,⟨(R u84 Z1238 84),Z6156,(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨(R u109 (R u103 Z2423 103) 109),(R (R (R (R Z7478 u16 16) u64 64) u80 80) u116 116),(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,Z3761⟩,⟨⟨(R u106 Z503 106),Z5115,(R u106 Z503 106),(R u106 Z503 106)⟩,⟨Z1445,Z6352,Z1445,Z1445⟩,(R u49 Z2688 49),(R Z4025 u72 72)⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R (R Z5464 u22 22) u100 100) u102 102),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R Z1656 u80 80),Z6564,(R Z1656 u80 80),(R Z1656 u80 80)⟩,(R u124 Z3091 124),(R Z4236 u112 112)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4754 u72 72),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u29 Z1057 29),(R (R Z6042 u16 16) u80 80),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z2211,(R (R Z7298 u16 16) u80 80),Z2211,Z2211⟩,Z3555⟩,⟨⟨Z300,(R Z4954 u22 22),Z300,Z300⟩,⟨Z1321,Z6224,Z1321,Z1321⟩,(R u113 Z2510 113),Z3810⟩,⟨⟨Z539,(R Z5209 u22 22),Z539,Z539⟩,⟨(R u29 Z1471 29),Z6408,(R u29 Z1471 29),(R u29 Z1471 29)⟩,(R u120 (R u103 Z2816 103) 120),Z4073⟩,⟨⟨Z722,(R Z5537 u112 112),Z722,Z722⟩,⟨(R (R Z1761 u100 100) u102 102),Z6640,(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64),(R Z4346 u22 22)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z4800 u22 22) u72 72),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1148,Z6082,Z1148,Z1148⟩,⟨(R (R Z2266 u42 42) u60 60),(R (R Z7423 u16 16) u80 80),(R (R Z2266 u42 42) u60 60),(R (R Z2266 u42 42) u60 60)⟩,Z3616⟩,⟨⟨Z354,Z4991,Z354,Z354⟩,⟨Z1357,Z6276,Z1357,Z1357⟩,(R u113 Z2553 113),Z3850⟩,⟨⟨Z562,Z5247,Z562,Z562⟩,⟨(R u93 Z1497 93),Z6454,(R u93 Z1497 93),(R u93 Z1497 93)⟩,(R u113 Z2928 113),(R Z4130 u22 22)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z5619 u102 102),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1834,(R (R Z6733 u16 16) u80 80),Z1834,Z1834⟩,Z3353,Z4422⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4517 u102 102),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z958 u20 20),(R (R Z5802 u102 102) u112 112),(R Z958 u20 20),(R Z958 u20 20)⟩,⟨(R Z2107 u42 42),(R (R Z6939 u16 16) u80 80),(R Z2107 u42 42),(R Z2107 u42 42)⟩,Z3458⟩,⟨⟨(R Z167 u20 20),(R Z4843 u72 72),(R Z167 u20 20),(R Z167 u20 20)⟩,⟨Z1199,Z6130,Z1199,Z1199⟩,⟨(R u109 Z2326 109),(R (R Z7454 u16 16) u80 80),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3718⟩,⟨⟨Z488,(R Z5089 u22 22),Z488,Z488⟩,⟨Z1412,(R (R Z6324 u16 16) u80 80),Z1412,Z1412⟩,(R u113 Z2614 113),Z3923⟩,⟨⟨Z599,(R (R Z5433 u22 22) u100 100),Z599,Z599⟩,⟨(R u93 Z1590 93),Z6528,(R u93 Z1590 93),(R u93 Z1590 93)⟩,(R u124 Z3028 124),(R Z4194 u22 22)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4734 u72 72),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u84 Z1023 84),Z5996,(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨(R u106 Z2184 106),(R (R Z7189 u16 16) u80 80),(R u106 Z2184 106),(R u106 Z2184 106)⟩,Z3505⟩,⟨⟨Z262,(R Z4916 u112 112),Z262,Z262⟩,⟨Z1254,Z6178,Z1254,Z1254⟩,⟨(R (R (R (R Z2459 u16 16) u40 40) u46 46) u64 64),Z7634,(R (R (R (R Z2459 u16 16) u40 40) u46 46) u64 64),(R (R (R (R Z2459 u16 16) u40 40) u46 46) u64 64)⟩,Z3765⟩,⟨⟨Z512,Z5127,Z512,Z512⟩,⟨(R u124 Z1449 124),Z6366,(R u124 Z1449 124),(R u124 Z1449 124)⟩,Z2731,Z4050⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z5494 u22 22) u112 112),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z6578 u116 116),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u124 Z3101 124),(R Z4318 u22 22)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4758 u72 72) u100 100),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u93 Z1077 93),Z6052,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z2235,(R (R Z7398 u16 16) u80 80),Z2235,Z2235⟩,Z3575⟩,⟨⟨Z308,(R (R Z4961 u22 22) u112 112),Z308,Z308⟩,⟨Z1328,Z6238,Z1328,Z1328⟩,(R u113 Z2521 113),Z3816⟩,⟨⟨Z544,(R (R Z5213 u22 22) u102 102),Z544,Z544⟩,⟨(R u93 Z1485 93),Z6416,(R u93 Z1485 93),(R u93 Z1485 93)⟩,(R u120 (R u103 Z2823 103) 120),Z4077⟩,⟨⟨(R (R Z748 u16 16) u31 31),(R (R Z5554 u102 102) u112 112),(R (R Z748 u16 16) u31 31),(R (R Z748 u16 16) u31 31)⟩,⟨(R Z1791 u39 39),(R Z6656 u116 116),(R Z1791 u39 39),(R Z1791 u39 39)⟩,Z3317,(R (R Z4352 u22 22) u112 112)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R (R Z4804 u22 22) u72 72) u102 102),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1154,Z6090,Z1154,Z1154⟩,⟨(R u124 (R u106 Z2284 106) 124),(R (R (R Z7428 u16 16) u80 80) u116 116),(R u124 (R u106 Z2284 106) 124),(R u124 (R u106 Z2284 106) 124)⟩,Z3620⟩,⟨⟨(R Z374 u16 16),(R Z4997 u112 112),(R Z374 u16 16),(R Z374 u16 16)⟩,⟨Z1368,(R (R Z6294 u16 16) u80 80),Z1368,Z1368⟩,(R u113 Z2557 113),Z3857⟩,⟨⟨Z567,(R Z5259 u102 102),Z567,Z567⟩,⟨(R u29 Z1501 29),Z6468,(R u29 Z1501 29),(R u29 Z1501 29)⟩,Z2946,Z4138⟩,⟨⟨(R (R Z905 u20 20) u22 22),(R Z5654 u102 102),(R (R Z905 u20 20) u22 22),(R (R Z905 u20 20) u22 22)⟩,⟨(R Z1844 u40 40),(R (R Z6781 u16 16) u80 80),(R Z1844 u40 40),(R Z1844 u40 40)⟩,Z3382,(R Z4431 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4532,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u84 Z968 84),Z5964,(R u84 Z968 84),(R u84 Z968 84)⟩,⟨(R u109 Z2121 109),(R Z6981 u64 64),(R u109 Z2121 109),(R u109 Z2121 109)⟩,Z3464⟩,⟨⟨(R u1 Z195 1),(R Z4853 u72 72),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R (R (R Z1223 u20 20) u22 22) u56 56),Z6136,(R (R (R Z1223 u20 20) u22 22) u56 56),(R (R (R Z1223 u20 20) u22 22) u56 56)⟩,⟨(R u45 Z2383 45),(R (R (R Z7460 u16 16) u64 64) u80 80),(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3733⟩,⟨⟨(R u106 Z495 106),(R (R Z5093 u22 22) u102 102),(R u106 Z495 106),(R u106 Z495 106)⟩,⟨Z1419,(R (R Z6334 u16 16) u80 80),Z1419,Z1419⟩,(R Z2626 u116 116),(R Z3983 u72 72)⟩,⟨⟨Z611,(R Z5443 u22 22),Z611,Z611⟩,⟨Z1606,Z6544,Z1606,Z1606⟩,(R u124 Z3035 124),Z4211⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4739 u72 72),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u84 Z1032 84),Z6014,(R u84 Z1032 84),(R u84 Z1032 84)⟩,⟨(R u106 Z2188 106),(R (R Z7193 u16 16) u80 80),(R u106 Z2188 106),(R u106 Z2188 106)⟩,Z3525⟩,⟨⟨Z281,Z4925,Z281,Z281⟩,⟨(R u93 Z1286 93),Z6194,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u49 Z2493 49),(R Z7704 u64 64),(R u49 Z2493 49),(R u49 Z2493 49)⟩,Z3773⟩,⟨⟨Z519,(R Z5138 u100 100),Z519,Z519⟩,⟨(R u84 Z1453 84),Z6382,(R u84 Z1453 84),(R u84 Z1453 84)⟩,(R (R Z2757 u22 22) u56 56),(R Z4063 u22 22)⟩,⟨⟨(R (R Z693 u16 16) u46 46),Z5515,(R (R Z693 u16 16) u46 46),(R (R Z693 u16 16) u46 46)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6586,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u109 (R u93 Z3150 93) 109),(R Z4325 u22 22)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4769 u22 22) u72 72),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1134,Z6062,Z1134,Z1134⟩,⟨Z2239,(R (R Z7408 u16 16) u80 80),Z2239,Z2239⟩,Z3585⟩,⟨⟨Z340,(R Z4970 u102 102),Z340,Z340⟩,⟨Z1347,Z6252,Z1347,Z1347⟩,(R u49 Z2525 49),Z3821⟩,⟨⟨Z550,Z5224,Z550,Z550⟩,⟨(R u93 Z1489 93),Z6430,(R u93 Z1489 93),(R u93 Z1489 93)⟩,(R u120 (R u104 Z2880 104) 120),(R Z4084 u100 100)⟩,⟨⟨(R Z774 u80 80),(R Z5589 u102 102),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1820,(R Z6664 u116 116),Z1820,Z1820⟩,Z3325,Z4377⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4815 u72 72),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1164,Z6102,Z1164,Z1164⟩,⟨(R u109 Z2314 109),(R (R (R Z7433 u16 16) u64 64) u80 80),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3639⟩,⟨⟨(R (R Z379 u16 16) u40 40),(R (R Z5016 u100 100) u112 112),(R (R Z379 u16 16) u40 40),(R (R Z379 u16 16) u40 40)⟩,⟨Z1380,(R (R Z6301 u16 16) u80 80),Z1380,Z1380⟩,(R u49 Z2576 49),Z3873⟩,⟨⟨Z574,(R (R Z5272 u100 100) u112 112),Z574,Z574⟩,⟨(R u62 (R u29 Z1507 29) 62),Z6478,(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,(R u124 (R u106 Z2975 106) 124),Z4145⟩,⟨⟨(R u84 Z921 84),(R Z5674 u102 102),(R u84 Z921 84),(R u84 Z921 84)⟩,⟨(R u109 (R u103 Z1912 103) 109),(R (R (R Z6787 u16 16) u80 80) u116 116),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,Z3417,Z4446⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4469,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z926,(R (R Z5712 u100 100) u112 112),Z926,Z926⟩,⟨(R u104 (R u103 Z2008 103) 104),(R (R Z6917 u16 16) u80 80),(R u104 (R u103 Z2008 103) 104),(R u104 (R u103 Z2008 103) 104)⟩,Z3433⟩,⟨⟨Z148,(R Z4827 u72 72),Z148,Z148⟩,⟨Z1186,(R (R Z6112 u16 16) u80 80),Z1186,Z1186⟩,⟨(R u109 Z2319 109),(R (R Z7439 u16 16) u80 80),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3649⟩,⟨⟨Z459,Z5059,Z459,Z459⟩,⟨Z1402,(R (R Z6310 u16 16) u80 80),Z1402,Z1402⟩,(R u49 Z2587 49),Z3879⟩,⟨⟨Z585,(R Z5419 u22 22),Z585,Z585⟩,⟨(R u93 Z1531 93),Z6498,(R u93 Z1531 93),(R u93 Z1531 93)⟩,Z2999,(R Z4152 u100 100)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4572 u100 100) u112 112),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z979,Z5976,Z979,Z979⟩,⟨(R u106 Z2177 106),(R (R Z7071 u16 16) u80 80),(R u106 Z2177 106),(R u106 Z2177 106)⟩,Z3491⟩,⟨⟨(R u65 Z227 65),(R (R Z4889 u72 72) u112 112),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u84 Z1232 84),(R Z6148 u116 116),(R u84 Z1232 84),(R u84 Z1232 84)⟩,⟨(R u63 (R u45 Z2398 45) 63),(R (R (R Z7473 u16 16) u64 64) u80 80),(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩,Z3758⟩,⟨⟨(R u106 Z500 106),Z5104,(R u106 Z500 106),(R u106 Z500 106)⟩,⟨Z1442,(R (R (R Z6345 u16 16) u64 64) u80 80),Z1442,Z1442⟩,(R (R (R Z2654 u20 20) u56 56) u60 60),(R Z4000 u72 72)⟩,⟨⟨(R Z616 u80 80),(R (R Z5455 u22 22) u102 102),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R (R (R Z1631 u16 16) u31 31) u64 64),Z6554,(R (R (R Z1631 u16 16) u31 31) u64 64),(R (R (R Z1631 u16 16) u31 31) u64 64)⟩,(R u124 Z3084 124),Z4231⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4746 u72 72) u112 112),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R u84 Z1040 84) u116 116),Z6034,(R (R u84 Z1040 84) u116 116),(R (R u84 Z1040 84) u116 116)⟩,⟨Z2205,(R Z7209 u116 116),Z2205,Z2205⟩,Z3547⟩,⟨⟨(R (R Z297 u72 72) u102 102),(R Z4932 u112 112),(R (R Z297 u72 72) u102 102),(R (R Z297 u72 72) u102 102)⟩,⟨Z1307,Z6216,Z1307,Z1307⟩,(R u113 Z2506 113),Z3797⟩,⟨⟨Z531,(R Z5159 u102 102),Z531,Z531⟩,⟨(R u124 Z1458 124),Z6396,(R u124 Z1458 124),(R u124 Z1458 124)⟩,(R u63 Z2802 63),Z4070⟩,⟨⟨(R Z719 u80 80),(R Z5527 u112 112),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R Z1736 u42 42),(R Z6630 u116 116),(R Z1736 u42 42),(R Z1736 u42 42)⟩,(R (R u62 (R (R Z3182 u46 46) u61 61) 62) u64 64),(R (R Z4333 u22 22) u102 102)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4778 u72 72),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1145,Z6076,Z1145,Z1145⟩,⟨Z2251,(R (R Z7419 u16 16) u80 80),Z2251,Z2251⟩,Z3613⟩,⟨⟨(R u103 Z345 103),(R Z4981 u100 100),(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1354,Z6268,Z1354,Z1354⟩,(R u49 Z2530 49),Z3830⟩,⟨⟨Z559,Z5236,Z559,Z559⟩,⟨(R u93 Z1494 93),Z6444,(R u93 Z1494 93),(R u93 Z1494 93)⟩,(R u49 Z2895 49),(R Z4104 u112 112)⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z5603 u112 112),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1828,Z6696,Z1828,Z1828⟩,Z3339,(R Z4402 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4495 u112 112),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z953,(R (R Z5755 u100 100) u102 102),Z953,Z953⟩,⟨(R u104 (R u103 Z2013 103) 104),(R (R Z6935 u16 16) u80 80),(R u104 (R u103 Z2013 103) 104),(R u104 (R u103 Z2013 103) 104)⟩,Z3454⟩,⟨⟨(R Z164 u20 20),(R (R Z4833 u72 72) u112 112),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1196,Z6120,Z1196,Z1196⟩,⟨(R u109 Z2323 109),(R (R Z7446 u16 16) u80 80),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3672⟩,⟨⟨Z476,Z5067,Z476,Z476⟩,⟨Z1409,(R (R Z6316 u16 16) u80 80),Z1409,Z1409⟩,(R u49 Z2591 49),Z3883⟩,⟨⟨(R Z590 u16 16),(R (R Z5426 u22 22) u112 112),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u93 Z1580 93),Z6516,(R u93 Z1580 93),(R u93 Z1580 93)⟩,(R u63 Z3017 63),(R Z4170 u112 112)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4675 u112 112),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u84 Z1017 84),Z5990,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u106 Z2181 106),(R (R Z7077 u16 16) u80 80),(R u106 Z2181 106),(R u106 Z2181 106)⟩,Z3498⟩,⟨⟨Z249,Z4909,Z249,Z249⟩,⟨(R u120 (R u84 Z1240 84) 120),Z6164,(R u120 (R u84 Z1240 84) 120),(R u120 (R u84 Z1240 84) 120)⟩,⟨(R (R (R Z2456 u40 40) u46 46) u64 64),(R (R Z7481 u16 16) u80 80),(R (R (R Z2456 u40 40) u46 46) u64 64),(R (R (R Z2456 u40 40) u46 46) u64 64)⟩,Z3762⟩,⟨⟨(R u106 Z504 106),Z5116,(R u106 Z504 106),(R u106 Z504 106)⟩,⟨(R u124 Z1446 124),Z6358,(R u124 Z1446 124),(R u124 Z1446 124)⟩,(R u49 Z2693 49),(R (R Z4029 u72 72) u112 112)⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R (R (R Z5468 u22 22) u100 100) u112 112),(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R Z1657 u80 80),(R Z6568 u64 64),(R Z1657 u80 80),(R Z1657 u80 80)⟩,(R u124 Z3094 124),(R Z4314 u22 22)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4755 u72 72),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1065 u22 22),(R (R Z6044 u16 16) u80 80),(R Z1065 u22 22),(R Z1065 u22 22)⟩,⟨Z2215,(R (R (R Z7301 u16 16) u80 80) u116 116),Z2215,Z2215⟩,Z3564⟩,⟨⟨Z302,(R Z4955 u22 22),Z302,Z302⟩,⟨Z1322,Z6228,Z1322,Z1322⟩,(R u113 Z2511 113),Z3811⟩,⟨⟨Z541,(R Z5210 u22 22),Z541,Z541⟩,⟨(R u29 Z1477 29),Z6410,(R u29 Z1477 29),(R u29 Z1477 29)⟩,(R u120 Z2817 120),Z4074⟩,⟨⟨Z724,(R (R Z5542 u100 100) u102 102),Z724,Z724⟩,⟨(R Z1786 u39 39),Z6644,(R Z1786 u39 39),(R Z1786 u39 39)⟩,(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64),(R Z4347 u22 22)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4801 u22 22) u72 72),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1149,Z6084,Z1149,Z1149⟩,⟨(R u124 (R u106 Z2271 106) 124),(R (R Z7424 u16 16) u80 80),(R u124 (R u106 Z2271 106) 124),(R u124 (R u106 Z2271 106) 124)⟩,Z3617⟩,⟨⟨Z356,(R Z4992 u100 100),Z356,Z356⟩,⟨Z1358,Z6280,Z1358,Z1358⟩,(R u113 Z2554 113),Z3852⟩,⟨⟨Z563,(R Z5249 u102 102),Z563,Z563⟩,⟨(R u93 Z1498 93),Z6456,(R u93 Z1498 93),(R u93 Z1498 93)⟩,(R u113 Z2933 113),(R Z4132 u22 22)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z5620 u102 102) u112 112),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1838,(R (R Z6749 u16 16) u80 80),Z1838,Z1838⟩,Z3357,Z4424⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4519 u102 102),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z959 u20 20),Z5898,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R u109 (R u106 Z2110 106) 109),(R (R (R Z6940 u16 16) u80 80) u116 116),(R u109 (R u106 Z2110 106) 109),(R u109 (R u106 Z2110 106) 109)⟩,Z3460⟩,⟨⟨(R u84 Z175 84),(R (R Z4844 u72 72) u112 112),(R u84 Z175 84),(R u84 Z175 84)⟩,⟨Z1200,Z6132,Z1200,Z1200⟩,⟨(R u109 Z2328 109),(R (R (R Z7455 u16 16) u80 80) u116 116),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3719⟩,⟨⟨(R u106 Z489 106),(R Z5090 u22 22),(R u106 Z489 106),(R u106 Z489 106)⟩,⟨Z1413,(R (R (R Z6326 u16 16) u80 80) u116 116),Z1413,Z1413⟩,(R u113 Z2615 113),(R Z3976 u72 72)⟩,⟨⟨Z600,(R (R Z5434 u22 22) u102 102),Z600,Z600⟩,⟨(R u93 Z1591 93),Z6534,(R u93 Z1591 93),(R u93 Z1591 93)⟩,(R u124 Z3029 124),(R Z4195 u22 22)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4736 u22 22) u72 72),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u84 Z1026 84),Z6004,(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨(R u106 Z2185 106),(R (R Z7190 u16 16) u80 80),(R u106 Z2185 106),(R u106 Z2185 106)⟩,Z3506⟩,⟨⟨Z265,(R Z4922 u22 22),Z265,Z265⟩,⟨(R u29 Z1255 29),Z6180,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R (R (R (R Z2461 u16 16) u40 40) u46 46) u64 64),(R Z7637 u116 116),(R (R (R (R Z2461 u16 16) u40 40) u46 46) u64 64),(R (R (R (R Z2461 u16 16) u40 40) u46 46) u64 64)⟩,Z3767⟩,⟨⟨Z513,(R Z5129 u102 102),Z513,Z513⟩,⟨(R u84 Z1450 84),Z6368,(R u84 Z1450 84),(R u84 Z1450 84)⟩,Z2734,Z4051⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z5509,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6580 u116 116),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u124 (R Z3102 u116 116) 124),(R Z4320 u22 22)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4759 u72 72) u102 102),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u93 Z1082 93),Z6054,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z2236,(R (R Z7400 u16 16) u80 80),Z2236,Z2236⟩,Z3578⟩,⟨⟨Z314,Z4966,Z314,Z314⟩,⟨Z1330,Z6240,Z1330,Z1330⟩,Z2522,Z3817⟩,⟨⟨Z545,(R Z5216 u22 22),Z545,Z545⟩,⟨(R u93 Z1486 93),Z6424,(R u93 Z1486 93),(R u93 Z1486 93)⟩,(R u103 Z2829 103),Z4078⟩,⟨⟨(R Z771 u80 80),(R Z5572 u112 112),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u103 Z1808 103),(R Z6658 u116 116),(R u103 Z1808 103),(R u103 Z1808 103)⟩,Z3318,Z4369⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4807 u22 22) u72 72),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1155,Z6092,Z1155,Z1155⟩,⟨(R u45 Z2305 45),(R (R Z7429 u16 16) u80 80),(R u45 Z2305 45),(R u45 Z2305 45)⟩,Z3633⟩,⟨⟨(R (R Z375 u16 16) u40 40),(R Z5003 u102 102),(R (R Z375 u16 16) u40 40),(R (R Z375 u16 16) u40 40)⟩,⟨Z1369,(R (R Z6296 u16 16) u80 80),Z1369,Z1369⟩,(R u113 Z2558 113),Z3861⟩,⟨⟨Z568,Z5262,Z568,Z568⟩,⟨(R u29 Z1503 29),(R Z6470 u116 116),(R u29 Z1503 29),(R u29 Z1503 29)⟩,(R u62 Z2953 62),Z4139⟩,⟨⟨(R (R Z906 u20 20) u22 22),Z5657,(R (R Z906 u20 20) u22 22),(R (R Z906 u20 20) u22 22)⟩,⟨Z1871,(R (R Z6783 u16 16) u80 80),Z1871,Z1871⟩,Z3385,(R Z4432 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4534 u112 112),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u84 Z969 84),Z5968,(R u84 Z969 84),(R u84 Z969 84)⟩,⟨(R u109 Z2122 109),(R (R Z7053 u16 16) u80 80),(R u109 Z2122 109),(R u109 Z2122 109)⟩,Z3465⟩,⟨⟨(R u1 Z200 1),(R (R Z4854 u72 72) u112 112),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R (R (R Z1224 u20 20) u22 22) u56 56),Z6142,(R (R (R Z1224 u20 20) u22 22) u56 56),(R (R (R Z1224 u20 20) u22 22) u56 56)⟩,⟨(R u63 (R u45 Z2385 45) 63),(R (R (R Z7468 u16 16) u80 80) u116 116),(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩,Z3735⟩,⟨⟨Z496,(R Z5096 u22 22),Z496,Z496⟩,⟨Z1425,(R (R Z6336 u16 16) u80 80),Z1425,Z1425⟩,(R (R (R Z2650 u20 20) u56 56) u60 60),(R (R Z3990 u22 22) u72 72)⟩,⟨⟨(R Z612 u80 80),(R (R Z5445 u22 22) u102 102),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R (R Z1627 u16 16) u31 31),(R Z6546 u116 116),(R (R Z1627 u16 16) u31 31),(R (R Z1627 u16 16) u31 31)⟩,(R Z3051 u127 127),Z4212⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4740 u72 72),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u84 Z1036 84),Z6016,(R u84 Z1036 84),(R u84 Z1036 84)⟩,⟨Z2189,(R (R (R Z7196 u16 16) u80 80) u116 116),Z2189,Z2189⟩,Z3536⟩,⟨⟨Z290,Z4926,Z290,Z290⟩,⟨(R u93 Z1287 93),Z6198,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u49 Z2497 49),(R (R Z7722 u64 64) u116 116),(R u49 Z2497 49),(R u49 Z2497 49)⟩,Z3774⟩,⟨⟨Z522,(R Z5139 u102 102),Z522,Z522⟩,⟨(R u124 (R u84 Z1454 84) 124),Z6384,(R u124 (R u84 Z1454 84) 124),(R u124 (R u84 Z1454 84) 124)⟩,(R u120 Z2764 120),(R Z4064 u22 22)⟩,⟨⟨(R (R Z694 u16 16) u46 46),(R Z5516 u112 112),(R (R Z694 u16 16) u46 46),(R (R Z694 u16 16) u46 46)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6588,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u109 (R u93 Z3151 93) 109),(R Z4326 u22 22)⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4770 u72 72),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1140,Z6064,Z1140,Z1140⟩,⟨Z2240,(R (R (R Z7410 u16 16) u64 64) u80 80),Z2240,Z2240⟩,Z3589⟩,⟨⟨(R u103 Z341 103),Z4973,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1348,Z6254,Z1348,Z1348⟩,(R u49 Z2526 49),Z3822⟩,⟨⟨Z551,(R Z5226 u102 102),Z551,Z551⟩,⟨(R u93 Z1490 93),Z6432,(R u93 Z1490 93),(R u93 Z1490 93)⟩,(R u120 Z2881 120),(R Z4087 u102 102)⟩,⟨⟨Z776,Z5592,Z776,Z776⟩,⟨Z1821,(R Z6666 u116 116),Z1821,Z1821⟩,Z3327,Z4378⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4816 u72 72) u100 100),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1167,Z6104,Z1167,Z1167⟩,⟨(R u109 Z2315 109),(R (R Z7434 u16 16) u80 80),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3642⟩,⟨⟨(R u1 Z408 1),(R Z5023 u102 102),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R Z1381 u31 31),(R (R Z6302 u16 16) u80 80),(R Z1381 u31 31),(R Z1381 u31 31)⟩,(R u49 Z2577 49),Z3874⟩,⟨⟨Z575,(R Z5279 u102 102),Z575,Z575⟩,⟨(R u62 (R u29 Z1510 29) 62),Z6484,(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,(R u124 Z2976 124),Z4147⟩,⟨⟨(R u84 Z922 84),(R (R Z5675 u102 102) u112 112),(R u84 Z922 84),(R u84 Z922 84)⟩,⟨Z1943,(R (R (R Z6792 u16 16) u64 64) u80 80),Z1943,Z1943⟩,Z3422,Z4447⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z4470,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z927,(R Z5719 u102 102),Z927,Z927⟩,⟨(R u104 (R u103 Z2009 103) 104),(R (R Z6932 u16 16) u80 80),(R u104 (R u103 Z2009 103) 104),(R u104 (R u103 Z2009 103) 104)⟩,Z3434⟩,⟨⟨Z152,(R (R Z4828 u72 72) u100 100),Z152,Z152⟩,⟨Z1191,Z6114,Z1191,Z1191⟩,⟨(R u109 Z2320 109),(R (R Z7441 u16 16) u80 80),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3651⟩,⟨⟨Z460,Z5061,Z460,Z460⟩,⟨Z1406,(R (R Z6312 u16 16) u80 80),Z1406,Z1406⟩,(R u49 Z2588 49),Z3880⟩,⟨⟨(R Z586 u16 16),(R Z5420 u22 22),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u93 Z1532 93),Z6500,(R u93 Z1532 93),(R u93 Z1532 93)⟩,(R u63 Z3011 63),Z4166⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4597 u102 102),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z980,Z5980,Z980,Z980⟩,⟨(R u106 Z2178 106),(R (R Z7073 u16 16) u80 80),(R u106 Z2178 106),(R u106 Z2178 106)⟩,Z3493⟩,⟨⟨(R u65 Z232 65),(R Z4906 u22 22),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u120 (R u84 Z1234 84) 120),Z6150,(R u120 (R u84 Z1234 84) 120),(R u120 (R u84 Z1234 84) 120)⟩,⟨(R u109 (R u103 Z2419 103) 109),(R (R (R Z7474 u16 16) u80 80) u116 116),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,Z3759⟩,⟨⟨(R u106 Z501 106),Z5109,(R u106 Z501 106),(R u106 Z501 106)⟩,⟨(R u124 Z1443 124),(R (R (R Z6346 u16 16) u64 64) u80 80),(R u124 Z1443 124),(R u124 Z1443 124)⟩,Z2681,(R Z4003 u72 72)⟩,⟨⟨(R Z617 u80 80),(R Z5458 u22 22),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R Z1653 u80 80),Z6556,(R Z1653 u80 80),(R Z1653 u80 80)⟩,(R u124 Z3085 124),(R Z4234 u112 112)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4751 u72 72),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R u84 Z1041 84) u116 116),Z6036,(R (R u84 Z1041 84) u116 116),(R (R u84 Z1041 84) u116 116)⟩,⟨Z2209,(R (R Z7295 u16 16) u80 80),Z2209,Z2209⟩,Z3548⟩,⟨⟨(R Z298 u102 102),(R Z4952 u22 22),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1311,Z6218,Z1311,Z1311⟩,(R u113 Z2507 113),Z3799⟩,⟨⟨Z533,(R Z5178 u112 112),Z533,Z533⟩,⟨(R u124 (R u84 Z1459 84) 124),Z6402,(R u124 (R u84 Z1459 84) 124),(R u124 (R u84 Z1459 84) 124)⟩,(R u63 Z2805 63),Z4071⟩,⟨⟨(R Z720 u80 80),(R Z5533 u102 102),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R Z1737 u42 42),(R Z6632 u116 116),(R Z1737 u42 42),(R Z1737 u42 42)⟩,(R u62 (R (R Z3183 u46 46) u61 61) 62),(R (R Z4334 u22 22) u102 102)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z4779 u72 72) u112 112),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1146,(R Z6078 u116 116),Z1146,Z1146⟩,⟨Z2260,(R (R Z7420 u16 16) u80 80),Z2260,Z2260⟩,Z3614⟩,⟨⟨(R u103 Z346 103),Z4985,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1355,(R Z6270 u116 116),Z1355,Z1355⟩,(R u49 Z2531 49),Z3842⟩,⟨⟨Z560,(R Z5238 u102 102),Z560,Z560⟩,⟨(R u93 Z1495 93),(R Z6448 u64 64),(R u93 Z1495 93),(R u93 Z1495 93)⟩,(R u49 Z2908 49),Z4122⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z5611 u100 100),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1832,Z6704,Z1832,Z1832⟩,Z3351,(R Z4403 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4496 u112 112),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z954,(R (R (R Z5756 u100 100) u102 102) u112 112),Z954,Z954⟩,⟨(R u103 Z2022 103),(R (R Z6936 u16 16) u80 80),(R u103 Z2022 103),(R u103 Z2022 103)⟩,Z3455⟩,⟨⟨(R Z165 u20 20),(R Z4838 u72 72),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1197,Z6122,Z1197,Z1197⟩,⟨(R u109 Z2324 109),(R (R (R Z7447 u16 16) u80 80) u116 116),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3703⟩,⟨⟨(R Z483 u42 42),(R Z5068 u112 112),(R Z483 u42 42),(R Z483 u42 42)⟩,⟨Z1410,(R (R Z6321 u16 16) u80 80),Z1410,Z1410⟩,(R u113 Z2612 113),Z3885⟩,⟨⟨(R Z591 u16 16),(R Z5431 u22 22),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u93 Z1581 93),Z6520,(R u93 Z1581 93),(R u93 Z1581 93)⟩,(R u63 Z3018 63),(R Z4171 u112 112)⟩⟩,⟨⟨⟨Z35,(R Z4676 u112 112),Z35,Z35⟩,⟨(R u84 Z1018 84),Z5992,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R u106 Z2182 106),(R (R Z7079 u16 16) u80 80),(R u106 Z2182 106),(R u106 Z2182 106)⟩,Z3500⟩,⟨⟨Z256,Z4910,Z256,Z256⟩,⟨(R u120 Z1242 120),Z6172,(R u120 Z1242 120),(R u120 Z1242 120)⟩,⟨(R (R (R Z2457 u16 16) u40 40) u46 46),(R (R (R Z7485 u16 16) u64 64) u80 80),(R (R (R Z2457 u16 16) u40 40) u46 46),(R (R (R Z2457 u16 16) u40 40) u46 46)⟩,Z3763⟩,⟨⟨(R u106 Z505 106),(R Z5118 u102 102),(R u106 Z505 106),(R u106 Z505 106)⟩,⟨(R u84 Z1447 84),Z6360,(R u84 Z1447 84),(R u84 Z1447 84)⟩,(R u49 Z2694 49),(R (R Z4031 u72 72) u112 112)⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z5475 u22 22) u102 102),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R Z1658 u80 80),Z6576,(R Z1658 u80 80),(R Z1658 u80 80)⟩,(R u124 Z3097 124),(R Z4315 u22 22)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4756 u72 72),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u93 Z1070 93),Z6046,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z2223,Z7323,Z2223,Z2223⟩,Z3566⟩,⟨⟨Z303,(R (R Z4957 u22 22) u102 102),Z303,Z303⟩,⟨Z1323,(R (R Z6233 u16 16) u80 80),Z1323,Z1323⟩,(R u113 Z2513 113),Z3813⟩,⟨⟨Z542,(R Z5211 u22 22),Z542,Z542⟩,⟨(R (R (R u29 Z1483 29) u31 31) u61 61),Z6412,(R (R (R u29 Z1483 29) u31 31) u61 61),(R (R (R u29 Z1483 29) u31 31) u61 61)⟩,(R u120 (R u103 Z2819 103) 120),Z4075⟩,⟨⟨(R (R Z745 u16 16) u31 31),(R (R Z5546 u100 100) u112 112),(R (R Z745 u16 16) u31 31),(R (R Z745 u16 16) u31 31)⟩,⟨(R Z1788 u39 39),Z6648,(R Z1788 u39 39),(R Z1788 u39 39)⟩,(R u63 (R (R Z3237 u31 31) u61 61) 63),(R (R Z4350 u22 22) u112 112)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4802 u22 22) u72 72),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1151,Z6086,Z1151,Z1151⟩,⟨(R u106 Z2272 106),(R (R Z7425 u16 16) u80 80),(R u106 Z2272 106),(R u106 Z2272 106)⟩,Z3618⟩,⟨⟨Z359,(R Z4993 u102 102),Z359,Z359⟩,⟨Z1359,Z6284,Z1359,Z1359⟩,(R u113 Z2555 113),Z3854⟩,⟨⟨Z564,Z5252,Z564,Z564⟩,⟨(R u93 Z1499 93),Z6458,(R u93 Z1499 93),(R u93 Z1499 93)⟩,(R u113 Z2934 113),Z4134⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z5638 u112 112),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1840 u40 40),Z6766,(R Z1840 u40 40),(R Z1840 u40 40)⟩,Z3359,Z4426⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4529,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z960 u20 20),Z5954,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R u109 (R u106 Z2115 106) 109),(R (R Z6943 u16 16) u80 80),(R u109 (R u106 Z2115 106) 109),(R u109 (R u106 Z2115 106) 109)⟩,Z3462⟩,⟨⟨(R u84 Z181 84),(R (R Z4849 u72 72) u100 100),(R u84 Z181 84),(R u84 Z181 84)⟩,⟨Z1201,Z6133,Z1201,Z1201⟩,⟨(R u109 (R u106 Z2362 106) 109),(R (R Z7458 u16 16) u80 80),(R u109 (R u106 Z2362 106) 109),(R u109 (R u106 Z2362 106) 109)⟩,Z3722⟩,⟨⟨Z491,(R Z5091 u22 22),Z491,Z491⟩,⟨Z1414,(R (R (R Z6328 u16 16) u80 80) u116 116),Z1414,Z1414⟩,(R u113 Z2616 113),(R Z3979 u72 72)⟩,⟨⟨Z606,(R Z5437 u22 22),Z606,Z606⟩,⟨(R u93 Z1593 93),Z6536,(R u93 Z1593 93),(R u93 Z1593 93)⟩,(R u124 Z3033 124),Z4202⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4737 u72 72),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 Z1027 84),(R Z6008 u116 116),(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨(R u106 Z2186 106),(R (R Z7191 u16 16) u80 80),(R u106 Z2186 106),(R u106 Z2186 106)⟩,Z3517⟩,⟨⟨(R Z268 u22 22),Z4923,(R Z268 u22 22),(R Z268 u22 22)⟩,⟨Z1278,Z6184,Z1278,Z1278⟩,⟨(R u49 Z2490 49),Z7639,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3769⟩,⟨⟨Z517,Z5132,Z517,Z517⟩,⟨Z1451,Z6376,Z1451,Z1451⟩,(R u62 Z2742 62),Z4055⟩,⟨⟨Z671,Z5510,Z671,Z671⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6582,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u124 (R Z3103 u116 116) 124),(R Z4322 u22 22)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4762 u72 72),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u93 Z1083 93),Z6058,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z2237,(R (R Z7402 u16 16) u80 80),Z2237,Z2237⟩,Z3581⟩,⟨⟨Z321,Z4967,Z321,Z321⟩,⟨Z1333,Z6244,Z1333,Z1333⟩,(R u49 Z2523 49),Z3818⟩,⟨⟨Z546,(R (R Z5217 u22 22) u112 112),Z546,Z546⟩,⟨(R u93 Z1487 93),(R Z6426 u116 116),(R u93 Z1487 93),(R u93 Z1487 93)⟩,(R u120 (R u104 Z2869 104) 120),Z4079⟩,⟨⟨(R Z772 u80 80),Z5587,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u103 Z1809 103),(R Z6660 u116 116),(R u103 Z1809 103),(R u103 Z1809 103)⟩,Z3321,Z4370⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R (R Z4808 u22 22) u72 72) u112 112),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1158,Z6094,Z1158,Z1158⟩,⟨(R (R (R u45 Z2312 45) u46 46) u61 61),(R (R Z7431 u16 16) u80 80),(R (R (R u45 Z2312 45) u46 46) u61 61),(R (R (R u45 Z2312 45) u46 46) u61 61)⟩,Z3635⟩,⟨⟨(R (R Z377 u16 16) u40 40),Z5006,(R (R Z377 u16 16) u40 40),(R (R Z377 u16 16) u40 40)⟩,⟨Z1370,(R (R Z6298 u16 16) u80 80),Z1370,Z1370⟩,(R Z2574 u116 116),Z3866⟩,⟨⟨Z569,(R Z5263 u112 112),Z569,Z569⟩,⟨(R u62 (R u29 Z1504 29) 62),(R Z6472 u116 116),(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,(R u62 Z2964 62),Z4142⟩,⟨⟨(R Z907 u20 20),(R Z5658 u112 112),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R Z1894 u39 39),(R (R Z6784 u16 16) u80 80),(R Z1894 u39 39),(R Z1894 u39 39)⟩,Z3393,(R Z4433 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4535 u112 112),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u84 Z970 84),(R (R Z5970 u16 16) u80 80),(R u84 Z970 84),(R u84 Z970 84)⟩,⟨(R u106 Z2170 106),(R (R Z7068 u16 16) u80 80),(R u106 Z2170 106),(R u106 Z2170 106)⟩,Z3467⟩,⟨⟨(R u1 Z206 1),(R (R Z4862 u72 72) u100 100),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u84 Z1228 84),Z6144,(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨(R u45 Z2386 45),(R (R Z7469 u16 16) u80 80),(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3739⟩,⟨⟨Z497,(R (R Z5097 u22 22) u112 112),Z497,Z497⟩,⟨(R (R Z1437 u20 20) u60 60),(R (R Z6338 u16 16) u80 80),(R (R Z1437 u20 20) u60 60),(R (R Z1437 u20 20) u60 60)⟩,(R (R Z2651 u20 20) u56 56),(R (R Z3992 u22 22) u72 72)⟩,⟨⟨(R Z613 u80 80),(R Z5448 u22 22),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R (R Z1628 u31 31) u64 64),(R Z6548 u116 116),(R (R Z1628 u31 31) u64 64),(R (R Z1628 u31 31) u64 64)⟩,(R u124 Z3079 124),(R Z4214 u100 100)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4741 u72 72) u100 100),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R u84 Z1037 84) u116 116),Z6020,(R (R u84 Z1037 84) u116 116),(R (R u84 Z1037 84) u116 116)⟩,⟨Z2197,(R (R Z7199 u16 16) u80 80),Z2197,Z2197⟩,Z3538⟩,⟨⟨(R Z294 u72 72),(R Z4927 u100 100),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R u93 Z1292 93),Z6200,(R u93 Z1292 93),(R u93 Z1292 93)⟩,(R u49 Z2500 49),Z3793⟩,⟨⟨Z524,Z5142,Z524,Z524⟩,⟨(R u124 Z1455 124),Z6386,(R u124 Z1455 124),(R u124 Z1455 124)⟩,(R u120 Z2773 120),Z4065⟩,⟨⟨(R (R Z695 u16 16) u46 46),Z5521,(R (R Z695 u16 16) u46 46),(R (R Z695 u16 16) u46 46)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6592,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R (R u62 (R (R Z3179 u46 46) u61 61) 62) u64 64),(R Z4327 u22 22)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4771 u72 72),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1142,Z6066,Z1142,Z1142⟩,⟨Z2242,(R (R Z7412 u16 16) u80 80),Z2242,Z2242⟩,Z3591⟩,⟨⟨(R u103 Z342 103),(R Z4974 u112 112),(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1350,Z6256,Z1350,Z1350⟩,(R u49 Z2527 49),Z3823⟩,⟨⟨Z555,Z5229,Z555,Z555⟩,⟨(R u93 Z1491 93),Z6434,(R u93 Z1491 93),(R u93 Z1491 93)⟩,(R u120 (R u104 Z2882 104) 120),Z4099⟩,⟨⟨Z830,(R Z5593 u112 112),Z830,Z830⟩,⟨Z1822,(R Z6668 u116 116),Z1822,Z1822⟩,Z3328,(R Z4382 u100 100)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4820 u72 72),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1169 u31 31),Z6106,(R Z1169 u31 31),(R Z1169 u31 31)⟩,⟨(R u109 Z2316 109),(R (R Z7435 u16 16) u80 80),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3644⟩,⟨⟨(R u65 Z434 65),(R (R Z5024 u102 102) u112 112),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1382 u31 31),(R (R Z6304 u16 16) u80 80),(R Z1382 u31 31),(R Z1382 u31 31)⟩,(R u49 Z2578 49),Z3875⟩,⟨⟨Z579,(R (R Z5280 u102 102) u112 112),Z579,Z579⟩,⟨(R u93 Z1527 93),Z6488,(R u93 Z1527 93),(R u93 Z1527 93)⟩,(R u124 (R u106 Z2986 106) 124),Z4148⟩,⟨⟨(R u84 Z923 84),(R Z5693 u112 112),(R u84 Z923 84),(R u84 Z923 84)⟩,⟨(R (R Z1946 u40 40) u46 46),Z6809,(R (R Z1946 u40 40) u46 46),(R (R Z1946 u40 40) u46 46)⟩,Z3425,(R Z4450 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z4471,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z934,(R (R Z5720 u102 102) u112 112),Z934,Z934⟩,⟨(R u104 (R u103 Z2010 103) 104),(R (R Z6933 u16 16) u80 80),(R u104 (R u103 Z2010 103) 104),(R u104 (R u103 Z2010 103) 104)⟩,Z3451⟩,⟨⟨Z159,(R (R Z4829 u72 72) u102 102),Z159,Z159⟩,⟨Z1193,Z6116,Z1193,Z1193⟩,⟨(R u109 Z2321 109),(R (R (R Z7443 u16 16) u64 64) u80 80),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3656⟩,⟨⟨Z465,Z5062,Z465,Z465⟩,⟨Z1407,(R (R Z6313 u16 16) u80 80),Z1407,Z1407⟩,(R u49 Z2589 49),Z3881⟩,⟨⟨(R Z587 u16 16),(R (R Z5422 u22 22) u102 102),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u93 Z1534 93),Z6508,(R u93 Z1534 93),(R u93 Z1534 93)⟩,(R u63 Z3012 63),Z4167⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4603 u102 102) u112 112),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z988,Z5984,Z988,Z988⟩,⟨(R u106 Z2179 106),(R (R Z7075 u16 16) u80 80),(R u106 Z2179 106),(R u106 Z2179 106)⟩,Z3495⟩,⟨⟨Z244,Z4907,Z244,Z244⟩,⟨(R u120 Z1236 120),Z6154,(R u120 Z1236 120),(R u120 Z1236 120)⟩,⟨(R u109 Z2421 109),(R (R (R Z7476 u16 16) u80 80) u116 116),(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3760⟩,⟨⟨Z502,(R Z5110 u112 112),Z502,Z502⟩,⟨(R u84 Z1444 84),(R (R (R Z6348 u16 16) u64 64) u80 80),(R u84 Z1444 84),(R u84 Z1444 84)⟩,(R u49 Z2682 49),(R Z4007 u72 72)⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z5459 u22 22) u112 112),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R Z1655 u80 80),Z6560,(R Z1655 u80 80),(R Z1655 u80 80)⟩,(R u124 Z3090 124),(R Z4235 u112 112)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4753 u22 22) u72 72),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1042,Z6038,Z1042,Z1042⟩,⟨Z2210,(R (R Z7297 u16 16) u80 80),Z2210,Z2210⟩,Z3550⟩,⟨⟨(R (R Z299 u72 72) u102 102),(R Z4953 u22 22),(R (R Z299 u72 72) u102 102),(R (R Z299 u72 72) u102 102)⟩,⟨Z1317,Z6220,Z1317,Z1317⟩,(R u113 Z2509 113),Z3800⟩,⟨⟨Z536,(R Z5208 u22 22),Z536,Z536⟩,⟨(R u29 Z1470 29),Z6404,(R u29 Z1470 29),(R u29 Z1470 29)⟩,(R (R Z2810 u39 39) u56 56),Z4072⟩,⟨⟨(R Z721 u80 80),Z5536,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u106 Z1758 106),Z6636,(R u106 Z1758 106),(R u106 Z1758 106)⟩,(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64),(R (R Z4336 u22 22) u102 102)⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z4799 u22 22) u72 72),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1147,(R Z6080 u116 116),Z1147,Z1147⟩,⟨(R (R Z2265 u42 42) u60 60),(R (R (R Z7422 u16 16) u64 64) u80 80),(R (R Z2265 u42 42) u60 60),(R (R Z2265 u42 42) u60 60)⟩,Z3615⟩,⟨⟨(R Z347 u72 72),(R Z4986 u112 112),(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1356,(R Z6272 u116 116),Z1356,Z1356⟩,(R u49 Z2532 49),Z3847⟩,⟨⟨Z561,(R Z5242 u112 112),Z561,Z561⟩,⟨(R u93 Z1496 93),Z6452,(R u93 Z1496 93),(R u93 Z1496 93)⟩,(R u113 Z2921 113),Z4123⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z5612 u100 100) u112 112),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1833,(R (R Z6716 u16 16) u80 80),Z1833,Z1833⟩,Z3352,(R Z4404 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4515 u100 100),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z957 u20 20),(R (R Z5774 u100 100) u112 112),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R u103 Z2029 103),(R (R Z6937 u16 16) u80 80),(R u103 Z2029 103),(R u103 Z2029 103)⟩,Z3456⟩,⟨⟨(R Z166 u20 20),(R (R Z4840 u72 72) u102 102),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z1198,Z6128,Z1198,Z1198⟩,⟨(R u109 Z2325 109),(R (R (R Z7452 u16 16) u64 64) u80 80),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3716⟩,⟨⟨Z486,(R Z5088 u22 22),Z486,Z486⟩,⟨Z1411,(R (R Z6322 u16 16) u80 80),Z1411,Z1411⟩,(R u113 Z2613 113),Z3886⟩,⟨⟨Z593,(R Z5432 u22 22),Z593,Z593⟩,⟨(R u93 Z1582 93),Z6524,(R u93 Z1582 93),(R u93 Z1582 93)⟩,(R Z3023 u60 60),(R Z4172 u112 112)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4733 u72 72),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z1021 84),Z5994,(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨(R u106 Z2183 106),(R (R Z7080 u16 16) u80 80),(R u106 Z2183 106),(R u106 Z2183 106)⟩,Z3503⟩,⟨⟨Z260,Z4915,Z260,Z260⟩,⟨(R u120 (R u84 Z1245 84) 120),(R (R Z6173 u16 16) u80 80),(R u120 (R u84 Z1245 84) 120),(R u120 (R u84 Z1245 84) 120)⟩,⟨(R (R (R Z2458 u16 16) u46 46) u64 64),(R (R (R Z7487 u16 16) u64 64) u80 80),(R (R (R Z2458 u16 16) u46 46) u64 64),(R (R (R Z2458 u16 16) u46 46) u64 64)⟩,Z3764⟩,⟨⟨Z506,(R Z5122 u112 112),Z506,Z506⟩,⟨(R u124 (R u84 Z1448 84) 124),Z6362,(R u124 (R u84 Z1448 84) 124),(R u124 (R u84 Z1448 84) 124)⟩,(R u113 Z2708 113),(R (R Z4032 u72 72) u112 112)⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R (R Z5476 u22 22) u102 102) u112 112),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z6577 u116 116),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u124 (R Z3100 u116 116) 124),(R Z4316 u22 22)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4757 u72 72),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u93 Z1076 93),Z6050,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z2224,(R Z7342 u64 64),Z2224,Z2224⟩,Z3572⟩,⟨⟨Z306,(R Z4960 u22 22),Z306,Z306⟩,⟨Z1327,(R (R Z6236 u16 16) u80 80),Z1327,Z1327⟩,(R u113 Z2514 113),Z3814⟩,⟨⟨Z543,(R (R Z5212 u22 22) u100 100),Z543,Z543⟩,⟨(R u93 Z1484 93),Z6414,(R u93 Z1484 93),(R u93 Z1484 93)⟩,(R u120 Z2820 120),Z4076⟩,⟨⟨(R (R Z747 u16 16) u31 31),(R Z5553 u102 102),(R (R Z747 u16 16) u31 31),(R (R Z747 u16 16) u31 31)⟩,⟨Z1789,(R Z6654 u116 116),Z1789,Z1789⟩,(R u124 (R u120 Z3308 120) 124),(R (R Z4351 u22 22) u112 112)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R (R Z4803 u22 22) u72 72) u100 100),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1152,Z6088,Z1152,Z1152⟩,⟨(R u124 Z2278 124),(R (R Z7427 u16 16) u80 80),(R u124 Z2278 124),(R u124 Z2278 124)⟩,Z3619⟩,⟨⟨Z365,Z4996,Z365,Z365⟩,⟨Z1360,Z6288,Z1360,Z1360⟩,(R u113 Z2556 113),Z3855⟩,⟨⟨Z565,(R Z5253 u112 112),Z565,Z565⟩,⟨Z1500,Z6460,Z1500,Z1500⟩,Z2942,Z4135⟩,⟨⟨Z883,(R Z5653 u100 100),Z883,Z883⟩,⟨(R Z1843 u40 40),Z6770,(R Z1843 u40 40),(R Z1843 u40 40)⟩,Z3375,Z4428⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4531,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u84 Z967 84),Z5960,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨(R u109 (R u106 Z2116 106) 109),(R (R (R Z6945 u16 16) u64 64) u80 80),(R u109 (R u106 Z2116 106) 109),(R u109 (R u106 Z2116 106) 109)⟩,Z3463⟩,⟨⟨(R (R Z189 u72 72) u100 100),(R (R Z4850 u72 72) u102 102),(R (R Z189 u72 72) u100 100),(R (R Z189 u72 72) u100 100)⟩,⟨Z1209,Z6134,Z1209,Z1209⟩,⟨Z2382,(R (R Z7459 u16 16) u80 80),Z2382,Z2382⟩,Z3729⟩,⟨⟨(R u106 Z492 106),(R (R Z5092 u22 22) u100 100),(R u106 Z492 106),(R u106 Z492 106)⟩,⟨Z1416,(R (R Z6330 u16 16) u80 80),Z1416,Z1416⟩,(R u113 Z2617 113),(R Z3980 u72 72)⟩,⟨⟨Z607,(R (R Z5438 u22 22) u112 112),Z607,Z607⟩,⟨(R Z1604 u127 127),Z6542,(R Z1604 u127 127),(R Z1604 u127 127)⟩,(R u124 Z3034 124),Z4207⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4738 u72 72),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u84 Z1029 84),Z6012,(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨(R u106 Z2187 106),(R (R Z7192 u16 16) u80 80),(R u106 Z2187 106),(R u106 Z2187 106)⟩,Z3519⟩,⟨⟨(R Z270 u22 22),Z4924,(R Z270 u22 22),(R Z270 u22 22)⟩,⟨(R u93 Z1281 93),Z6192,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u49 Z2492 49),(R Z7696 u64 64),(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3771⟩,⟨⟨Z518,(R Z5133 u112 112),Z518,Z518⟩,⟨(R u124 Z1452 124),(R Z6378 u116 116),(R u124 Z1452 124),(R u124 Z1452 124)⟩,(R u62 Z2751 62),(R Z4062 u22 22)⟩,⟨⟨(R Z692 u16 16),(R Z5512 u102 102),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6584,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u124 (R Z3104 u116 116) 124),(R Z4324 u22 22)⟩⟩,⟨⟨⟨Z88,(R (R Z4763 u72 72) u112 112),Z88,Z88⟩,⟨Z1133,Z6060,Z1133,Z1133⟩,⟨Z2238,(R (R Z7404 u16 16) u80 80),Z2238,Z2238⟩,Z3582⟩,⟨⟨(R Z323 u39 39),Z4968,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1341,Z6248,Z1341,Z1341⟩,(R u49 Z2524 49),Z3820⟩,⟨⟨Z548,Z5222,Z548,Z548⟩,⟨(R u93 Z1488 93),(R Z6428 u116 116),(R u93 Z1488 93),(R u93 Z1488 93)⟩,(R u120 (R u104 Z2874 104) 120),Z4080⟩,⟨⟨(R Z773 u80 80),(R Z5588 u100 100),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R Z1815 u100 100),(R Z6662 u116 116),(R Z1815 u100 100),(R Z1815 u100 100)⟩,Z3323,Z4372⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4814 u72 72),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1161,Z6096,Z1161,Z1161⟩,⟨(R u109 Z2313 109),(R (R Z7432 u16 16) u80 80),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3637⟩,⟨⟨(R (R Z378 u16 16) u40 40),(R Z5007 u112 112),(R (R Z378 u16 16) u40 40),(R (R Z378 u16 16) u40 40)⟩,⟨Z1376,(R (R Z6300 u16 16) u80 80),Z1376,Z1376⟩,Z2575,Z3868⟩,⟨⟨Z573,(R (R Z5268 u100 100) u102 102),Z573,Z573⟩,⟨(R u29 Z1506 29),Z6474,(R u29 Z1506 29),(R u29 Z1506 29)⟩,(R (R Z2970 u42 42) u60 60),Z4143⟩,⟨⟨(R u84 Z920 84),(R (R Z5667 u100 100) u112 112),(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R u109 (R u103 Z1911 103) 109),(R (R Z6786 u16 16) u80 80),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,Z3395,(R Z4434 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4536 u112 112),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u84 Z971 84),(R (R Z5972 u16 16) u80 80),(R u84 Z971 84),(R u84 Z971 84)⟩,⟨(R u106 Z2171 106),(R (R Z7069 u16 16) u80 80),(R u106 Z2171 106),(R u106 Z2171 106)⟩,Z3488⟩,⟨⟨(R u1 Z207 1),(R (R (R Z4863 u72 72) u100 100) u112 112),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1229,(R Z6145 u116 116),Z1229,Z1229⟩,⟨(R u63 (R u45 Z2394 45) 63),(R (R Z7470 u16 16) u80 80),(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩,Z3741⟩,⟨⟨(R u106 Z498 106),Z5102,(R u106 Z498 106),(R u106 Z498 106)⟩,⟨Z1440,(R (R Z6340 u16 16) u80 80),Z1440,Z1440⟩,(R (R Z2652 u20 20) u60 60),(R Z3997 u72 72)⟩,⟨⟨(R Z614 u80 80),(R (R Z5449 u22 22) u112 112),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R (R (R Z1629 u16 16) u31 31) u64 64),Z6550,(R (R (R Z1629 u16 16) u31 31) u64 64),(R (R (R Z1629 u16 16) u31 31) u64 64)⟩,(R u124 Z3081 124),(R Z4215 u100 100)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4742 u72 72) u102 102),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R u84 Z1038 84) u116 116),Z6024,(R (R u84 Z1038 84) u116 116),(R (R u84 Z1038 84) u116 116)⟩,⟨Z2198,(R (R (R Z7201 u16 16) u64 64) u80 80),Z2198,Z2198⟩,Z3545⟩,⟨⟨(R (R Z295 u72 72) u102 102),(R Z4928 u102 102),(R (R Z295 u72 72) u102 102),(R (R Z295 u72 72) u102 102)⟩,⟨(R u93 Z1293 93),Z6208,(R u93 Z1293 93),(R u93 Z1293 93)⟩,(R u49 Z2502 49),Z3794⟩,⟨⟨Z525,(R Z5143 u112 112),Z525,Z525⟩,⟨(R u84 Z1456 84),Z6388,(R u84 Z1456 84),(R u84 Z1456 84)⟩,(R (R Z2785 u102 102) u126 126),Z4067⟩,⟨⟨Z714,(R Z5522 u100 100),Z714,Z714⟩,⟨Z1712,Z6596,Z1712,Z1712⟩,(R (R u62 (R Z3180 u61 61) 62) u64 64),(R Z4328 u22 22)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4772 u72 72),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1143,Z6068,Z1143,Z1143⟩,⟨Z2247,(R (R Z7413 u16 16) u80 80),Z2247,Z2247⟩,Z3595⟩,⟨⟨Z343,Z4979,Z343,Z343⟩,⟨Z1352,Z6258,Z1352,Z1352⟩,(R u49 Z2528 49),Z3824⟩,⟨⟨Z556,(R Z5230 u112 112),Z556,Z556⟩,⟨(R u93 Z1492 93),Z6436,(R u93 Z1492 93),(R u93 Z1492 93)⟩,(R u120 (R u104 Z2886 104) 120),(R Z4101 u112 112)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5599 u102 102),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1826,Z6680,Z1826,Z1826⟩,Z3333,Z4398⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4821 u72 72) u112 112),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1173 u31 31),Z6108,(R Z1173 u31 31),(R Z1173 u31 31)⟩,⟨(R u109 Z2317 109),(R (R Z7437 u16 16) u80 80),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3645⟩,⟨⟨(R u65 Z446 65),(R Z5042 u112 112),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1383 u31 31),(R (R Z6308 u16 16) u80 80),(R Z1383 u31 31),(R Z1383 u31 31)⟩,(R u49 Z2579 49),Z3876⟩,⟨⟨Z580,(R Z5298 u112 112),Z580,Z580⟩,⟨(R u93 Z1528 93),Z6494,(R u93 Z1528 93),(R u93 Z1528 93)⟩,(R u124 Z2987 124),(R Z4150 u100 100)⟩,⟨⟨(R u84 Z924 84),(R (R Z5708 u100 100) u102 102),(R u84 Z924 84),(R u84 Z924 84)⟩,⟨(R u104 (R u103 Z2004 103) 104),(R (R Z6886 u16 16) u80 80),(R u104 (R u103 Z2004 103) 104),(R u104 (R u103 Z2004 103) 104)⟩,Z3427,(R Z4451 u112 112)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24081 ok24081)
