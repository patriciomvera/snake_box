import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1_H3_R1_H2_R1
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
private def s32216 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3359063) (lf 57349) (lf 57349)) (node (lf 1400995) (lf 7084324422609508073488) (lf 1400995) (lf 1400995)) (node (lf 17114341567) (lf 698136016963354636) (lf 17114341567) (lf 17114341567)) (node (lf 7047258149) (lf 127552879132686) (lf 7047258149) (lf 7047258149))) (node (node (lf 9740205138888510980100) (lf 878296495001272336) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 15772016811) (lf 9371729699350954491928) (lf 15772016811) (lf 15772016811)) (node (lf 13490512069) (lf 16845930564) (lf 13490512069) (lf 13490512069)) (node (lf 16040911023) (lf 8560172038198548529174) (lf 16040911023) (lf 16040911023))) (node (node (lf 9346855575561) (lf 1144000075715338268) (lf 9346855575561) (lf 9346855575561)) (node (lf 3288702993) (lf 9371954881531346681884) (lf 3288702993) (lf 3288702993)) (node (lf 14295916691) (lf 138004682096696) (lf 14295916691) (lf 14295916691)) (node (lf 2056427) (lf 130855843250256) (lf 2056427) (lf 2056427))) (node (node (lf 7822230220957683957892) (lf 1008906378532012067) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1107986125593821334) (lf 8265006135112823734324) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 190221820510282) (lf 1153003977105915912) (lf 190221820510282) (lf 190221820510282)) (node (lf 3391773) (lf 7674737355146901635140) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1597587) (lf 3539297) (lf 1597587) (lf 1597587)) (node (lf 99517413499013) (lf 7896017190651223769104) (lf 99517413499013) (lf 99517413499013)) (node (lf 1153027620231151792) (lf 747682759824424974) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 7449944167) (lf 107762072190996) (lf 7449944167) (lf 7449944167))) (node (node (lf 9597722763) (lf 1008913528579162128) (lf 9597722763) (lf 9597722763)) (node (lf 130304007577765) (lf 8265006119719660945432) (lf 130304007577765) (lf 130304007577765)) (node (lf 876619) (lf 747687708499165220) (lf 876619) (lf 876619)) (node (lf 16577880243) (lf 127554355527716) (lf 16577880243) (lf 16577880243))) (node (node (lf 114908697059465) (lf 1008913530458210348) (lf 114908697059465) (lf 114908697059465)) (node (lf 7717953587) (lf 7896026213243641315372) (lf 7717953587) (lf 7717953587)) (node (lf 14832804037) (lf 936857584546742342) (lf 14832804037) (lf 14832804037)) (node (lf 9445881521099734106302) (lf 17181868148) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 118209782161559) (lf 1008913531800387648) (lf 118209782161559) (lf 118209782161559)) (node (lf 417835) (lf 7896107283534492270646) (lf 417835) (lf 417835)) (node (lf 15101305045) (lf 1153018270757289992) (lf 15101305045) (lf 15101305045)) (node (lf 3162407) (lf 1062977069367754832) (lf 3162407) (lf 3162407)))) (node (node (node (lf 10000375941) (lf 3162487) (lf 10000375941) (lf 10000375941)) (node (lf 15503646887) (lf 9371846788543219826704) (lf 15503646887) (lf 15503646887)) (node (lf 5704818693) (lf 137998641856532) (lf 5704818693) (lf 5704818693)) (node (lf 16577781927) (lf 8560181044298291658772) (lf 16577781927) (lf 16577781927))) (node (node (lf 3020005381) (lf 864774695634100248) (lf 3020005381) (lf 3020005381)) (node (lf 61026184060943) (lf 8264916049926136627228) (lf 61026184060943) (lf 61026184060943)) (node (lf 14027382927) (lf 1130512369261789222) (lf 14027382927) (lf 14027382927)) (node (lf 69826975260727) (lf 108863462883376) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 14161191059) (lf 963877534318641198) (lf 14161191059) (lf 14161191059)) (node (lf 64324987297813) (lf 9371954890327439704108) (lf 64324987297813) (lf 64324987297813)) (node (lf 16577650899) (lf 138004548878440) (lf 16577650899) (lf 16577650899)) (node (lf 3293443) (lf 1062977066549182502) (lf 3293443) (lf 3293443))) (node (node (lf 1261038683667202056) (lf 1144030864524427348) (lf 1261038683667202056) (lf 1261038683667202056)) (node (lf 2056347) (lf 9371909865326282195008) (lf 2056347) (lf 2056347)) (node (lf 1843297) (lf 1153030365385375752) (lf 1843297) (lf 1843297)) (lf 3359031))) (node (node (node (lf 4765048839) (lf 3359103) (lf 4765048839) (lf 4765048839)) (node (lf 127555161342116) (lf 6420241640352802766872) (lf 127555161342116) (lf 127555161342116)) (node (lf 14430036103) (lf 1130512368188047382) (lf 14430036103) (lf 14430036103)) (node (lf 130307833233580) (lf 130851950936086) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 1171471) (lf 878297595318222876) (lf 1171471) (lf 1171471)) (node (lf 131403384938639) (lf 7379517370382741323804) (lf 131403384938639) (lf 131403384938639)) (node (lf 663625) (lf 936845489918836784) (lf 663625) (lf 663625)) (node (lf 140204310323383) (lf 2097208) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 86321931657363) (lf 954862087988478004) (lf 86321931657363) (lf 86321931657363)) (node (lf 31339772698647) (lf 9371810776238875213870) (lf 31339772698647) (lf 31339772698647)) (node (lf 1761481) (lf 81372987424776) (lf 1761481) (lf 1761481)) (node (lf 3211535) (lf 936856480001851448) (lf 3211535) (lf 3211535))) (node (node (lf 990878240020267148) (lf 7379382255796850196496) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 12685058221) (lf 16845438984) (lf 12685058221) (lf 12685058221)) (node (lf 1990885) (lf 108861046964236) (lf 1990885) (lf 1990885)) (lf 3195205)))) (node (node (node (node (lf 1138821) (lf 3391835) (lf 1138821) (lf 1138821)) (node (lf 55528894341157) (lf 8264916043329066860560) (lf 55528894341157) (lf 55528894341157)) (node (lf 1581121) (lf 137998104985612) (lf 1581121) (lf 1581121)) (node (lf 15906709733) (lf 17181032462) (lf 15906709733) (lf 15906709733))) (node (node (lf 9731907719) (lf 819744752043212816) (lf 9731907719) (lf 9731907719)) (node (lf 24741897609229) (lf 7896017195049270280216) (lf 24741897609229) (lf 24741897609229)) (node (lf 15638012103) (lf 16846028880) (lf 15638012103) (lf 15638012103)) (node (lf 7449944113) (lf 8560226081394077073430) (lf 7449944113) (lf 7449944113))) (node (node (lf 44531361898505) (lf 878297596391964716) (lf 44531361898505) (lf 44531361898505)) (node (lf 97318524526737) (lf 7379481350381815316524) (lf 97318524526737) (lf 97318524526737)) (node (lf 8929188018558074372242) (lf 1130512371275055172) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 3113020) (lf 15839592552) (lf 3113020) (lf 3113020))) (node (node (lf 3691192343) (lf 1144014371850010678) (lf 3691192343) (lf 3691192343)) (node (lf 31339772813337) (lf 8265042163909842763828) (lf 31339772813337) (lf 31339772813337)) (node (lf 2056413) (lf 107761266884616) (lf 2056413) (lf 2056413)) (node (lf 3522845) (lf 1062963874422718532) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1409359877) (lf 3178857) (lf 1409359877) (lf 1409359877)) (node (lf 1368103) (lf 7379517363785671557136) (lf 1368103) (lf 1368103)) (node (lf 565315) (lf 936833944174329870) (lf 565315) (lf 565315)) (node (lf 7449927751) (lf 15838904340) (lf 7449927751) (lf 7449927751))) (node (node (lf 13624270987) (lf 702645109250031640) (lf 13624270987) (lf 13624270987)) (node (lf 130303739076749) (lf 9371846792941266337816) (lf 130303739076749) (lf 130303739076749)) (node (lf 5436432453) (lf 891802896575283236) (lf 5436432453) (lf 5436432453)) (node (lf 7852679253) (lf 96768163708966) (lf 7852679253) (lf 7852679253))) (node (node (lf 114910844559497) (lf 878300895061114926) (lf 114910844559497) (lf 114910844559497)) (node (lf 16308936883) (lf 7896071249239915102252) (lf 16308936883) (lf 16308936883)) (node (lf 16443416725) (lf 138004548599878) (lf 16443416725) (lf 16443416725)) (node (lf 17249067233) (lf 140753327390756) (lf 17249067233) (lf 17249067233))) (node (node (lf 963853893275631750) (lf 954873083104755784) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 1548459) (lf 8265096208204882935862) (lf 1548459) (lf 1548459)) (node (lf 1826911) (lf 1044909887320424456) (lf 1826911) (lf 1826911)) (node (lf 3309863) (lf 140753327751248) (lf 3309863) (lf 3309863)))) (node (node (node (lf 13221666949) (lf 3309943) (lf 13221666949) (lf 13221666949)) (node (lf 8486322024707295297670) (lf 8265105194513416765456) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 954873085387358340) (lf 1130512368053829652) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 1621353597059760200) (lf 1062977065341222932) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 95117487743115) (lf 900827138058944536) (lf 95117487743115) (lf 95117487743115)) (node (lf 91276186993368266130636814) (lf 7084333436405832597532) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 16040681671) (lf 1130531060959739942) (lf 16040681671) (lf 16040681671)) (node (lf 13798732086116386390102) (lf 130853695766576) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 15944596496403) (lf 1008913530592428078) (lf 15944596496403) (lf 15944596496403)) (node (lf 99517816152213) (lf 8264952088618760306734) (lf 99517816152213) (lf 99517816152213)) (node (lf 16577650887) (lf 1108013062084804712) (lf 16577650887) (lf 16577650887)) (node (lf 3416479) (lf 1107982273275691056) (lf 3416479) (lf 3416479))) (node (node (lf 10268876937) (lf 1008923977362178134) (lf 10268876937) (lf 10268876937)) (node (lf 4362575917) (lf 8265105225299742343240) (lf 4362575917) (lf 4362575917)) (node (lf 193520556818512) (lf 1062977064535916552) (lf 193520556818512) (lf 193520556818512)) (lf 3211577))) (node (node (node (lf 13355786375) (lf 3473791) (lf 13355786375) (lf 13355786375)) (node (lf 127555161325704) (lf 7379472332187444281368) (lf 127555161325704) (lf 127555161325704)) (node (lf 57729259987013) (lf 1071941933532561430) (lf 57729259987013) (lf 57729259987013)) (node (lf 15906668716) (lf 6494001593950499291158) (lf 15906668716) (lf 15906668716))) (node (node (lf 3154239499) (lf 864780749122306076) (lf 3154239499) (lf 3154239499)) (node (lf 8781505959783715651726) (lf 7379562406379015110684) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 6510223433) (lf 138004548419632) (lf 6510223433) (lf 6510223433)) (node (lf 16577896681) (lf 15839297604) (lf 16577896681) (lf 16577896681))) (node (node (lf 86321931657349) (lf 1008905279020490804) (lf 86321931657349) (lf 86321931657349)) (node (lf 65424633258007) (lf 7896161322331974303790) (lf 65424633258007) (lf 65424633258007)) (node (lf 1843413) (lf 7305577260705321746440) (lf 1843413) (lf 1843413)) (node (lf 3375377) (lf 140750642249784) (lf 3375377) (lf 3375377))) (node (node (lf 157234323701774) (lf 9371630615761105649680) (lf 157234323701774) (lf 157234323701774)) (node (lf 4362592311) (lf 137997836550152) (lf 4362592311) (lf 4362592311)) (node (lf 1990887) (lf 17181016076) (lf 1990887) (lf 1990887)) (lf 3227975)))) (node (node (node (node (lf 1138823) (lf 3539291) (lf 1138823) (lf 1138823)) (node (lf 10773348927598900822020) (lf 7084333429808762830864) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1441187619047702576) (lf 936833944040112140) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 16443613413) (lf 1153052356020912142) (lf 16443613413) (lf 16443613413))) (node (node (lf 13490004101) (lf 878307490117713936) (lf 13490004101) (lf 13490004101)) (node (lf 11068316686594672508940) (lf 7379517368183718068248) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 128107132035269) (lf 2056428) (lf 128107132035269) (lf 128107132035269)) (node (lf 202317522337840) (lf 1153049058022850582) (lf 202317522337840) (lf 202317522337840))) (node (node (lf 44533509398541) (lf 900814494413422636) (lf 44533509398541) (lf 44533509398541)) (node (lf 12953460909) (lf 9371729710346070769708) (lf 12953460909) (lf 12953460909)) (node (lf 1531287650685304900) (lf 1130531062973005892) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 1720444884563509310) (lf 17181769832) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 5838659603) (lf 954868685058244672) (lf 5838659603) (lf 5838659603)) (node (lf 1405154423445291032) (lf 9371909858729212428340) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 2056415) (lf 15838806024) (lf 2056415) (lf 2056415)) (node (lf 3473695) (lf 140753327652932) (lf 3473695) (lf 3473695)))) (node (node (node (lf 2483134469) (lf 3342697) (lf 2483134469) (lf 2483134469)) (node (lf 10847144912193109418018) (lf 9371765723749927010320) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 1614019) (lf 1071941932995690510) (lf 1614019) (lf 1614019)) (node (lf 6912794663) (lf 7674593213570546450452) (lf 6912794663) (lf 6912794663))) (node (node (lf 1140957195) (lf 783709901133471768) (lf 1140957195) (lf 1140957195)) (node (lf 8707709976289488486540) (lf 9371954879332323426328) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1495239061718728716) (lf 1071946881670430756) (lf 1495239061718728716) (lf 1495239061718728716)) (node (lf 7852433461) (lf 114360350015526) (lf 7852433461) (lf 7852433461))) (node (node (lf 936845489248256140) (lf 864786796906020910) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 8929043885775664726162) (lf 7896107278036934131756) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 9003002017000365523092) (lf 1130538759688732742) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 141304291655872) (lf 882796790993584166) (lf 141304291655872) (lf 141304291655872))) (node (node (lf 963870385950048390) (lf 1008916280780783688) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1564843) (lf 7822320312737077985344) (lf 1564843) (lf 1564843)) (node (lf 8523604055) (lf 7674728314962298044424) (lf 8523604055) (lf 8523604055)) (lf 3375405))) (node (node (node (lf 1543577607) (lf 3219847) (lf 1543577607) (lf 1543577607)) (node (lf 11879637129) (lf 6420169582758764707864) (lf 11879637129) (lf 11879637129)) (node (lf 1630279) (lf 1071941933398343700) (lf 1630279) (lf 1630279)) (node (lf 7449960523) (lf 91269531746326) (lf 7449960523) (lf 7449960523))) (node (node (lf 95118293082253) (lf 1008889885857701912) (lf 95118293082253) (lf 95118293082253)) (node (lf 91277957943850287122137102) (lf 9371729701549977747484) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1071978771065159878) (lf 1130537658029604902) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 16577880279) (lf 13153894456) (lf 16577880279) (lf 16577880279))) (node (node (lf 29139004497941) (lf 819754092724666420) (lf 29139004497941) (lf 29139004497941)) (node (lf 1098981675319574692) (lf 7822239238048180518958) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 135804116066455) (lf 17181925612) (lf 135804116066455) (lf 135804116066455)) (node (lf 3547567) (lf 1062963873080541232) (lf 3547567) (lf 3547567))) (node (node (lf 1269899) (lf 1144037459110920259) (lf 1269899) (lf 1269899)) (node (lf 4094074909) (lf 9371909876321398472788) (lf 4094074909) (lf 4094074909)) (node (lf 15101305041) (lf 140753327161352) (lf 15101305041) (lf 15101305041)) (lf 3391803))) (node (node (node (lf 11208417415) (lf 98966985793588) (lf 11208417415) (lf 11208417415)) (node (lf 7181017131) (lf 9371720692151699734552) (lf 7181017131) (lf 7181017131)) (node (lf 57729259986953) (lf 16845668388) (lf 57729259986953) (lf 57729259986953)) (node (lf 8523735143) (lf 1062946279149404182) (lf 8523735143) (lf 8523735143))) (node (node (lf 9731956875) (lf 954852741669879836) (lf 9731956875) (lf 9731956875)) (node (lf 35737416622125) (lf 9371810766343270563868) (lf 35737416622125) (lf 35737416622125)) (node (lf 15101206729) (lf 1130538758212337712) (lf 15101206729) (lf 15101206729)) (node (lf 2023657) (lf 114362497499206) (lf 2023657) (lf 2023657))) (node (node (lf 117110136316053) (lf 864791188308672547) (lf 117110136316053) (lf 117110136316053)) (node (lf 93696104730988573316399126) (lf 9371954891426951331886) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1843401) (lf 9002677715489687502856) (lf 1843401) (lf 1843401)) (node (lf 3424531) (lf 140750776483896) (lf 3424531) (lf 3424531))) (node (node (lf 1288081174635397134) (lf 7379400270195359711248) (lf 1288081174635397134) (lf 1288081174635397134)) (node (lf 4228309039) (lf 1130512367248523272) (lf 4228309039) (lf 4228309039)) (node (lf 1925315) (lf 8781325797102559870990) (lf 1925315) (lf 1925315)) (lf 3375437)))) (node (node (node (node (lf 1204363) (lf 3440993) (lf 1204363) (lf 1204363)) (node (lf 15369347237) (lf 9371729694952907980816) (lf 15369347237) (lf 15369347237)) (node (lf 141300197728433) (lf 1130485979371716622) (lf 141300197728433) (lf 141300197728433)) (node (lf 16443547813) (lf 1153003977911222292) (lf 16443547813) (lf 16443547813))) (node (node (lf 13490135177) (lf 963849490866135056) (lf 13490135177) (lf 13490135177)) (node (lf 95119232770189) (lf 9371765728147973521432) (lf 95119232770189) (lf 95119232770189)) (node (lf 14027399305) (lf 16510050422) (lf 14027399305) (lf 14027399305)) (node (lf 7852679219) (lf 11006312484) (lf 7852679219) (lf 7852679219))) (node (node (lf 10035389090457605750792) (lf 963864884029186092) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 864788446912544912) (lf 8264952087519248678956) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 14295916741) (lf 1098986071620747332) (lf 14295916741) (lf 14295916741)) (node (lf 141304358953151) (lf 2097388) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 84023517546404981246148614) (lf 963877535526600768) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 499763) (lf 7896071254737473241142) (lf 499763) (lf 499763)) (node (lf 1728667) (lf 1062939681140015112) (lf 1728667) (lf 1728667)) (node (lf 3195173) (lf 1153035867104346182) (lf 3195173) (lf 3195173)))) (node (node (node (lf 9463472261) (lf 3457393) (lf 9463472261) (lf 9463472261)) (node (lf 12282355879) (lf 8265006115321614434320) (lf 12282355879) (lf 12282355879)) (node (lf 1613893) (lf 16845537300) (lf 1613893) (lf 1613893)) (node (lf 16577847527) (lf 140747420925972) (lf 16577847527) (lf 16577847527))) (node (node (lf 1946296333) (lf 819738698689306648) (lf 1946296333) (lf 1946296333)) (node (lf 26941189349415) (lf 7084324429206577840156) (lf 26941189349415) (lf 26941189349415)) (node (lf 14027415751) (lf 137999849816102) (lf 14027415751) (lf 14027415751)) (node (lf 16443416757) (lf 135251071254566) (lf 16443416757) (lf 16443416757))) (node (node (lf 3422740499) (lf 900815587818102830) (lf 3422740499) (lf 3422740499)) (node (lf 64324987412517) (lf 8265096202707324796972) (lf 64324987412517) (lf 64324987412517)) (node (lf 12618104422856248672326) (lf 138004548681808) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 3219847) (lf 8560226090190170095654) (lf 3219847) (lf 3219847))) (node (node (lf 31337759301641) (lf 963886874261880899) (lf 31337759301641) (lf 31337759301641)) (node (lf 1466523) (lf 7896161332227578953792) (lf 1466523) (lf 1466523)) (node (lf 17114603743) (lf 1153029265873731592) (lf 17114603743) (lf 17114603743)) (lf 3408175))) (node (node (node (lf 2617368583) (lf 3441021) (lf 2617368583) (lf 2617368583)) (node (lf 15637815461) (lf 7379400274593406222360) (lf 15637815461) (lf 15637815461)) (node (lf 12027736550504384708614) (lf 16845553686) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16040943819) (lf 108861718052886) (lf 16040943819) (lf 16040943819))) (node (node (lf 774698310208405636) (lf 774704902311346204) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 131404458762415) (lf 7896017197248293535772) (lf 131404458762415) (lf 131404458762415)) (node (lf 1071978771065127054) (lf 882802294390292528) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 17114783927) (lf 1933368) (lf 17114783927) (lf 17114783927))) (node (node (lf 29139004465157) (lf 864790088998453300) (lf 29139004465157) (lf 29139004465157)) (node (lf 1098981675319459988) (lf 7379562416274619760686) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 14430150809) (lf 140754334695542) (lf 14430150809) (lf 14430150809)) (node (lf 3326217) (lf 9003083061446384140336) (lf 3326217) (lf 3326217))) (node (node (lf 156134677913620) (lf 6420151563962208682000) (lf 156134677913620) (lf 156134677913620)) (node (lf 499741) (lf 698136016694919176) (lf 499741) (lf 499741)) (node (lf 942183) (lf 90169349013516) (lf 942183) (lf 942183)) (lf 3408193))) (node (node (node (lf 13745036271623) (lf 734172510832263184) (lf 13745036271623) (lf 13745036271623)) (node (lf 11745468587) (lf 7379481339386699038744) (lf 11745468587) (lf 11745468587)) (node (lf 57729796874249) (lf 16845766704) (lf 57729796874249) (lf 57729796874249)) (node (lf 140203773485231) (lf 891795194289520662) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 11745222795) (lf 1008895937198424092) (lf 11745222795) (lf 11745222795)) (node (lf 4362477615) (lf 9371846795140289593372) (lf 4362477615) (lf 4362477615)) (node (lf 1728595) (lf 114359611818040) (lf 1728595) (lf 1728595)) (node (lf 2105577) (lf 135253218738246) (lf 2105577) (lf 2105577))) (node (node (lf 6641530511650192507012) (lf 900827140072210486) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 135801968320663) (lf 9371765743541136310324) (lf 135801968320663) (lf 135801968320663)) (node (lf 1008923978503880856) (lf 7305586267904576503816) (lf 1008923978503880856) (lf 1008923978503880856)) (node (lf 3211543) (lf 129757942186040) (lf 3211543) (lf 3211543))) (node (node (lf 352291) (lf 9371648630159615164432) (lf 352291) (lf 352291)) (node (lf 8523341871) (lf 138004548091912) (lf 8523341871) (lf 8523341871)) (node (lf 8929278100447367282850) (lf 9529917454) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3490125))))) (node (node (node (node (node (lf 286727) (lf 3408215) (lf 286727) (lf 286727)) (node (lf 1466531) (lf 7379472327789397770256) (lf 1466531) (lf 1466531)) (node (lf 12819292335) (lf 10403020812) (lf 12819292335) (lf 12819292335)) (node (lf 7852564549) (lf 15838855182) (lf 7852564549) (lf 7852564549))) (node (node (lf 9740205143286557491204) (lf 783715955024183312) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 8633859947400709554314) (lf 6715425574329711493144) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 110514274869385) (lf 13288824902) (lf 110514274869385) (lf 110514274869385)) (node (lf 17114718383) (lf 1062957274265845782) (lf 17114718383) (lf 17114718383))) (node (node (lf 26939175854093) (lf 1144021518205829148) (lf 26939175854093) (lf 26939175854093)) (node (lf 4362477585) (lf 6641611587432091074604) (lf 4362477585) (lf 4362477585)) (node (lf 16309215443) (lf 138005084799032) (lf 16309215443) (lf 16309215443)) (node (lf 3113076) (lf 134154378182736) (lf 3113076) (lf 3113076))) (node (node (lf 7822230220957885309060) (lf 1008906383028650038) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 1107989974220062870) (lf 9371810779537410097204) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1827037) (lf 90169080578056) (lf 1827037) (lf 1827037)) (node (lf 3440925) (lf 8560181070686570725444) (lf 3440925) (lf 3440925)))) (node (node (node (lf 7158066364012550996100) (lf 3195235) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 125906229502117) (lf 8264952072126085890064) (lf 125906229502117) (lf 125906229502117)) (node (lf 140750441922736) (lf 137998239203342) (lf 140750441922736) (lf 140750441922736)) (node (lf 7986815079) (lf 108861583835156) (lf 7986815079) (lf 7986815079))) (node (node (lf 11476770955) (lf 1144003925214478352) (lf 11476770955) (lf 11476770955)) (node (lf 130304007577741) (lf 9371810764144247308312) (lf 130304007577741) (lf 130304007577741)) (node (lf 614411) (lf 792723704772952100) (lf 614411) (lf 614411)) (node (lf 16309182643) (lf 15839035428) (lf 16309182643) (lf 16309182643))) (node (node (lf 97316510998665) (lf 1144008874291871788) (lf 97316510998665) (lf 97316510998665)) (node (lf 92487031301390908245950482) (lf 8264961094718503436332) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 14832803989) (lf 1130517868967493702) (lf 14832803989) (lf 14832803989)) (node (lf 9445881521099733975230) (lf 17181884534) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 118209782145171) (lf 1144019869408149568) (lf 118209782145171) (lf 118209782145171)) (node (lf 1414164371881738282) (lf 8265042165009354391606) (lf 1414164371881738282) (lf 1414164371881738282)) (node (lf 15101304989) (lf 882780298319167496) (lf 15101304989) (lf 15101304989)) (node (lf 3211559) (lf 9076843033735778336848) (lf 3211559) (lf 3211559)))) (node (node (node (lf 11074117765) (lf 3211639) (lf 11074117765) (lf 11074117765)) (node (lf 15503515783) (lf 7896161305839299887120) (lf 15503515783) (lf 15503515783)) (node (lf 6778560517) (lf 882790749048438804) (lf 6778560517) (lf 6778560517)) (node (lf 15503777959) (lf 8560226080294565445652) (lf 15503777959) (lf 15503777959))) (node (node (lf 3020136461) (lf 864780748853870616) (lf 3020136461) (lf 3020136461)) (node (lf 25841409253391) (lf 9371720694350722990108) (lf 25841409253391) (lf 25841409253391)) (node (lf 16040845521) (lf 936839992360697894) (lf 16040845521) (lf 16040845521)) (node (lf 69826975162455) (lf 114361021104176) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 14161207443) (lf 1008901980485435427) (lf 14161207443) (lf 14161207443)) (node (lf 93091568025198314593337380) (lf 6715425586424339398702) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14430134423) (lf 1071984265065775208) (lf 14430134423) (lf 14430134423)) (node (lf 3318163) (lf 1099008062591500326) (lf 3318163) (lf 3318163))) (node (node (lf 84122774184073) (lf 1144030862041055299) (lf 84122774184073) (lf 84122774184073)) (node (lf 9224227824150015983770) (lf 9371954901322555981888) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 193520556818512) (lf 8560226073697495678984) (lf 193520556818512) (lf 193520556818512)) (lf 3408183))) (node (node (node (lf 9597689991) (lf 3383707) (lf 9597689991) (lf 9597689991)) (node (lf 1044931881714614408) (lf 6641602569237720039448) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 8486466154191170060422) (lf 1044920335768289302) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 130307833233580) (lf 134150485868566) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 1140973579) (lf 810737553593761820) (lf 1140973579) (lf 1140973579)) (node (lf 7010555477762724118670) (lf 7896026204447548293148) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 794705) (lf 1130517867491098672) (lf 794705) (lf 794705)) (node (lf 140204310192311) (lf 108864805060676) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 99516071190675) (lf 963869287243235380) (lf 99516071190675) (lf 99516071190675)) (node (lf 65424767508519) (lf 7822320302841473335342) (lf 65424767508519) (lf 65424767508519)) (node (lf 14430052505) (lf 6051198663690790535176) (lf 14430052505) (lf 14430052505)) (node (lf 3244303) (lf 1044942872669356088) (lf 3244303) (lf 3244303))) (node (node (lf 990895282651873428) (lf 7822104113566684741648) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 12685058205) (lf 738675560167014408) (lf 12685058205) (lf 12685058205)) (node (lf 1876163) (lf 114358605185036) (lf 1876163) (lf 1876163)) (lf 3293509)))) (node (node (node (node (lf 1204357) (lf 3440987) (lf 1204357) (lf 1204357)) (node (lf 10773132750418740527108) (lf 9371720687753653223440) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 11806208975238779568176) (lf 882790748511567884) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 16443580645) (lf 1062963870798839822) (lf 16443580645) (lf 16443580645))) (node (node (lf 10268778631) (lf 878301992559493136) (lf 10268778631) (lf 10268778631)) (node (lf 26941055082509) (lf 8264952076524132401176) (lf 26941055082509) (lf 26941055082509)) (node (lf 13490512009) (lf 15570526312) (lf 13490512009) (lf 13490512009)) (node (lf 7449747505) (lf 1062963871335710742) (lf 7449747505) (lf 7449747505))) (node (node (lf 44533509398543) (lf 810742501865848876) (lf 44533509398543) (lf 44533509398543)) (node (lf 12953460911) (lf 7822203208151649861676) (lf 12953460911) (lf 12953460911)) (node (lf 1744981) (lf 936856485035114564) (lf 1744981) (lf 1744981)) (node (lf 25502318652) (lf 130857453863016) (lf 25502318652) (lf 25502318652))) (node (node (lf 5838675991) (lf 1144014369366499382) (lf 5838675991) (lf 5838675991)) (node (lf 35737953558553) (lf 9371846808334429126708) (lf 35737953558553) (lf 35737953558553)) (node (lf 1810587) (lf 108860778528776) (lf 1810587) (lf 1810587)) (node (lf 3359007) (lf 1153035866970128452) (lf 3359007) (lf 3359007)))) (node (node (node (lf 2483101701) (lf 3211625) (lf 2483101701) (lf 2483101701)) (node (lf 30239724199943) (lf 7822239221555506102288) (lf 30239724199943) (lf 30239724199943)) (node (lf 581699) (lf 1130517865209397262) (lf 581699) (lf 581699)) (node (lf 7449927719) (lf 134150351650836) (lf 7449927719) (lf 7449927719))) (node (node (lf 7453250302387237781643) (lf 878287699444989976) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 6936768500368374268044) (lf 8265096191712208519192) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 5033730061) (lf 1130512369127571492) (lf 5033730061) (lf 5033730061)) (node (lf 7852679221) (lf 11140530214) (lf 7852679221) (lf 7852679221))) (node (node (lf 792713258540826760) (lf 819750800632234030) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 12282388627) (lf 8265006130714777223212) (lf 12282388627) (lf 12282388627)) (node (lf 134705007206597) (lf 1071965573368102982) (lf 134705007206597) (lf 134705007206597)) (node (lf 17249067201) (lf 792724797640802342) (lf 17249067201) (lf 17249067201))) (node (node (lf 963870386017198226) (lf 963880277192015939) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 1548443) (lf 8265105215404137693238) (lf 1548443) (lf 1548443)) (node (lf 6510338135) (lf 129751499341832) (lf 6510338135) (lf 6510338135)) (node (lf 3326247) (lf 1071986469256413288) (lf 3326247) (lf 3326247)))) (node (node (node (lf 13221798021) (lf 3342711) (lf 13221798021) (lf 13221798021)) (node (lf 11879637157) (lf 9371909838938003128336) (lf 11879637157) (lf 11879637157)) (node (lf 1026930679425286276) (lf 936833944576983060) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1908967) (lf 140753327259668) (lf 1908967) (lf 1908967))) (node (node (lf 95118293049483) (lf 954852741401444376) (lf 95118293049483) (lf 95118293049483)) (node (lf 91277957943850287122169894) (lf 7379481341585722294300) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 13624729743) (lf 138004548337702) (lf 13624729743) (lf 13624729743)) (node (lf 13798732086116386390070) (lf 134152230699056) (lf 13798732086116386390070) (lf 13798732086116386390070))) (node (node (lf 29139004465171) (lf 1144009973803499566) (lf 29139004465171) (lf 29139004465171)) (node (lf 103915996881045) (lf 9371756733043346669614) (lf 103915996881045) (lf 103915996881045)) (node (lf 14430036119) (lf 1130538761970434152) (lf 14430036119) (lf 14430036119)) (node (lf 3449251) (lf 140749299974192) (lf 3449251) (lf 3449251))) (node (node (lf 84122707067016) (lf 1144031961552699459) (lf 84122707067016) (lf 84122707067016)) (node (lf 4362575901) (lf 9371909869724328706120) (lf 4362575901) (lf 4362575901)) (node (lf 23623114832) (lf 1153049057083326472) (lf 23623114832) (lf 23623114832)) (lf 3277113))) (node (node (node (lf 10134610055) (lf 3506559) (lf 10134610055) (lf 10134610055)) (node (lf 1400875) (lf 7822194189957278826520) (lf 1400875) (lf 1400875)) (node (lf 40136939708425) (lf 1130534358420930582) (lf 40136939708425) (lf 40136939708425)) (node (lf 1957999) (lf 7674593214670058078230) (lf 1957999) (lf 1957999))) (node (node (lf 3154239495) (lf 878307490923020316) (lf 3154239495) (lf 3154239495)) (node (lf 8781505959783715618958) (lf 7822284264148849655836) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 53331750363153) (lf 1071953478740197424) (lf 53331750363153) (lf 53331750363153)) (node (lf 2023669) (lf 134153572876356) (lf 2023669) (lf 2023669))) (node (node (lf 99516339658901) (lf 1008913530995081268) (lf 99516339658901) (lf 99516339658901)) (node (lf 65424633159703) (lf 8265096203806836424750) (lf 65424633159703) (lf 65424633159703)) (node (lf 15101239449) (lf 7674512142180183867400) (lf 15101239449) (lf 15101239449)) (node (lf 3408145) (lf 936857579513495608) (lf 3408145) (lf 3408145))) (node (node (lf 157236471185422) (lf 6346382602065745772560) (lf 157236471185422) (lf 157236471185422)) (node (lf 4362592303) (lf 882790748243132424) (lf 4362592303) (lf 4362592303)) (node (lf 1892547) (lf 82472901722126) (lf 1892547) (lf 1892547)) (lf 3293511)))) (node (node (node (node (lf 1204359) (lf 3318163) (lf 1204359) (lf 1204359)) (node (lf 88255274414894044026257412) (lf 7379481334988652527632) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1441187619047669808) (lf 1044920335097200652) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 15906676933) (lf 82473304375316) (lf 15906676933) (lf 15906676933))) (node (node (lf 10268844169) (lf 900799095143686160) (lf 10268844169) (lf 10268844169)) (node (lf 11068316684945203691532) (lf 7822239225953552613400) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 114912455598217) (lf 15973179502) (lf 114912455598217) (lf 114912455598217)) (node (lf 202317522141232) (lf 140753327276054) (lf 202317522141232) (lf 202317522141232))) (node (node (lf 44533509398537) (lf 900814488306475052) (lf 44533509398537) (lf 44533509398537)) (node (lf 11879686289) (lf 7084360466799689891884) (lf 11879686289) (lf 11879686289)) (node (lf 1531270608053633044) (lf 138004548583492) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 1720444884026638398) (lf 15973843054) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 3691175943) (lf 954870336271843392) (lf 3691175943) (lf 3691175943)) (node (lf 1405158271937331224) (lf 9371954894725486215220) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 1826971) (lf 134149546344456) (lf 1826971) (lf 1826971)) (node (lf 3490079) (lf 8560226107782356140102) (lf 3490079) (lf 3490079)))) (node (node (node (lf 2483200005) (lf 3285391) (lf 2483200005) (lf 2483200005)) (node (lf 10847144907794593103878) (lf 7379562399781945344016) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1630403) (lf 1130534357884059662) (lf 1630403) (lf 1630403)) (node (lf 16040927463) (lf 1153018271562596372) (lf 16040927463) (lf 16040927463))) (node (node (lf 15944059559941) (lf 878297595049787416) (lf 15944059559941) (lf 15944059559941)) (node (lf 8707709974640019669132) (lf 6420241642551826022428) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 182524299526156) (lf 1130537657895387172) (lf 182524299526156) (lf 182524299526156)) (node (lf 13724904574675183108148) (lf 127554489745446) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 936845489248256136) (lf 864786790463569966) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 1482805) (lf 8265042159511796252716) (lf 1482805) (lf 1482805)) (node (lf 1761367) (lf 140754334302278) (lf 1761367) (lf 1761367)) (node (lf 3162371) (lf 936839987327336486) (lf 3162371) (lf 3162371))) (node (node (lf 1253401) (lf 1144024264971190339) (lf 1253401) (lf 1253401)) (node (lf 1564827) (lf 7896107289032050409536) (lf 1564827) (lf 1564827)) (node (lf 778327) (lf 8560172030501967134728) (lf 778327) (lf 778327)) (lf 3391789))) (node (node (node (lf 2617319431) (lf 3375485) (lf 2617319431) (lf 2617319431)) (node (lf 15637815463) (lf 6641530511643681980440) (lf 15637815463) (lf 15637815463)) (node (lf 12027736550504451858498) (lf 1130537656821645332) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 16040960235) (lf 96767089967126) (lf 16040960235) (lf 16040960235))) (node (node (lf 95118293049477) (lf 1008913529116033048) (lf 95118293049477) (lf 95118293049477)) (node (lf 97318524510375) (lf 6715425576528734748700) (lf 97318524510375) (lf 97318524510375)) (node (lf 999913480043151502) (lf 1130538757541249062) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 16577880247) (lf 13288128568) (lf 16577880247) (lf 16577880247))) (node (node (lf 46731190542357) (lf 878301994975412276) (lf 46731190542357) (lf 46731190542357)) (node (lf 1098981675319574676) (lf 7896026214343152943150) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 9076798001593970114710) (lf 1130537662861443182) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3178761) (lf 1062977067220271152) (lf 3178761) (lf 3178761))) (node (node (lf 1286173) (lf 1144037463741677664) (lf 1286173) (lf 1286173)) (node (lf 499765) (lf 9371954912317672259668) (lf 499765) (lf 499765)) (node (lf 17248821469) (lf 78074720927756) (lf 17248821469) (lf 17248821469)) (lf 3522875))) (node (node (node (lf 13355901063) (lf 123158389325859) (lf 13355901063) (lf 13355901063)) (node (lf 3154468875) (lf 6641611576436974796824) (lf 3154468875) (lf 3154468875)) (node (lf 57729796874309) (lf 11141341222) (lf 57729796874309) (lf 57729796874309)) (node (lf 7449927727) (lf 8781442895090918227990) (lf 7449927727) (lf 7449927727))) (node (node (lf 96216999387271) (lf 954870333855924252) (lf 96216999387271) (lf 96216999387271)) (node (lf 26941189365777) (lf 7822320292945868685340) (lf 26941189365777) (lf 26941189365777)) (node (lf 14027399313) (lf 138001863180344) (lf 14027399313) (lf 14027399313)) (node (lf 17248985321) (lf 127556637229126) (lf 17248985321) (lf 17248985321))) (node (node (lf 99516339626117) (lf 864791194952532022) (lf 99516339626117) (lf 99516339626117)) (node (lf 100617327796375) (lf 7084369478396991160372) (lf 100617327796375) (lf 100617327796375)) (node (lf 15101141145) (lf 1153002877594271752) (lf 15101141145) (lf 15101141145)) (node (lf 3522835) (lf 1044949469739221048) (lf 3522835) (lf 3522835))) (node (node (lf 1335331) (lf 7822122127965194256400) (lf 1335331) (lf 1335331)) (node (lf 516151) (lf 936833943771676680) (lf 516151) (lf 516151)) (node (lf 1925283) (lf 90169483231246) (lf 1925283) (lf 1925283)) (lf 3391821)))) (node (node (node (node (lf 1335435) (lf 3473761) (lf 1335435) (lf 1335435)) (node (lf 12148056197) (lf 7084360451406527102992) (lf 12148056197) (lf 12148056197)) (node (lf 106115624304816) (lf 10403037198) (lf 106115624304816) (lf 106115624304816)) (node (lf 15369543845) (lf 90169885884436) (lf 15369543845) (lf 15369543845))) (node (node (lf 7379382255801213173892) (lf 963859940119330832) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 130303739125925) (lf 7379562404179991855128) (lf 130303739125925) (lf 130303739125925)) (node (lf 128107132035209) (lf 16846340214) (lf 128107132035209) (lf 128107132035209)) (node (lf 16577896691) (lf 107763145932836) (lf 16577896691) (lf 16577896691))) (node (node (lf 79724190736521) (lf 1008900880973791267) (lf 79724190736521) (lf 79724190736521)) (node (lf 1466419) (lf 9371756731943835041836) (lf 1466419) (lf 1466419)) (node (lf 14295916693) (lf 1130537660042870852) (lf 14295916693) (lf 14295916693)) (node (lf 141304358887615) (lf 135255903092846) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 100615582834835) (lf 1008911876090232867) (lf 100615582834835) (lf 100615582834835)) (node (lf 499755) (lf 8265006136212335362102) (lf 499755) (lf 499755)) (node (lf 2056395) (lf 7674593206973476683784) (lf 2056395) (lf 2056395)) (node (lf 3260709) (lf 1062977068696666182) (lf 3260709) (lf 3260709)))) (node (node (node (lf 10000343173) (lf 3482023) (lf 10000343173) (lf 10000343173)) (node (lf 11745419399) (lf 9371810759746200797200) (lf 11745419399) (lf 11745419399)) (node (lf 5704851525) (lf 738675560972320788) (lf 5704851525) (lf 5704851525)) (node (lf 16040911047) (lf 9076680871163843870740) (lf 16040911047) (lf 16040911047))) (node (node (lf 3020038157) (lf 819744752580083736) (lf 3020038157) (lf 3020038157)) (node (lf 26941189349391) (lf 7379472334386467536924) (lf 26941189349391) (lf 26941189349391)) (node (lf 16040730827) (lf 882796796832153638) (lf 16040730827) (lf 16040730827)) (node (lf 1103514964915290292) (lf 17181229094) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 10109185075051545919507) (lf 900827139535339566) (lf 10109185075051545919507) (lf 10109185075051545919507)) (node (lf 31339638464533) (lf 9371900847131911159852) (lf 31339638464533) (lf 31339638464533)) (node (lf 12617996332616565440534) (lf 1071971070926241872) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 3227907) (lf 1062963872409452582) (lf 3227907) (lf 3227907))) (node (node (lf 31337759285257) (lf 1008922875703066708) (lf 31337759285257) (lf 31337759285257)) (node (lf 2056371) (lf 8265096213702441074752) (lf 2056371) (lf 2056371)) (node (lf 1827031) (lf 7674737322161552801800) (lf 1827031) (lf 1827031)) (lf 3457327))) (node (node (node (lf 4764852231) (lf 3473789) (lf 4764852231) (lf 4764852231)) (node (lf 15637717129) (lf 7895909108658213191704) (lf 15637717129) (lf 15637717129)) (node (lf 14430052551) (lf 1130500273559961622) (lf 14430052551) (lf 14430052551)) (node (lf 16040943787) (lf 114359276273686) (lf 16040943787) (lf 16040943787))) (node (node (lf 774704907479523466) (lf 878296495806578716) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 131403519221903) (lf 8264952078723155656732) (lf 131403519221903) (lf 131403519221903)) (node (lf 1071978770662473870) (lf 1130511270421233712) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 16577781943) (lf 15972810808) (lf 16577781943) (lf 16577781943))) (node (node (lf 46732801187861) (lf 878307492533633076) (lf 46732801187861) (lf 46732801187861)) (node (lf 1499191) (lf 7822284274044454305838) (lf 1499191) (lf 1499191)) (node (lf 15101255881) (lf 76974940848136) (lf 15101255881) (lf 15101255881)) (node (lf 3178765) (lf 1153052358302613552) (lf 3178765) (lf 3178765))) (node (node (lf 156134677913612) (lf 6641512492847125954576) (lf 156134677913612) (lf 156134677913612)) (node (lf 12953559221) (lf 1130484879457419272) (lf 12953559221) (lf 12953559221)) (node (lf 106994141370981130044981282) (lf 96766418878476) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3506497))) (node (node (node (lf 40133315338247) (lf 702640711203520528) (lf 40133315338247) (lf 40133315338247)) (node (lf 11611234443) (lf 7822203197156533583896) (lf 11611234443) (lf 11611234443)) (node (lf 12101532530700077023300) (lf 1269816) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 16040943791) (lf 936831191234314262) (lf 16040943791) (lf 16040943791))) (node (node (lf 11745222791) (lf 1008892084880957468) (lf 11745222791) (lf 11745222791)) (node (lf 3288719377) (lf 8265096193911231774748) (lf 3288719377) (lf 3288719377)) (node (lf 5839167571) (lf 138002668585016) (lf 5839167571) (lf 5839167571)) (node (lf 140753999134952) (lf 17181491270) (lf 140753999134952) (lf 140753999134952))) (node (node (lf 7822122132367603810436) (lf 954863187500105782) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 855784546461073558) (lf 7379562419573154644020) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 778323) (lf 7674521149379438624776) (lf 778323) (lf 778323)) (node (lf 3408153) (lf 140753058463800) (lf 3408153) (lf 3408153))) (node (node (lf 417827) (lf 6420241635954756255760) (lf 417827) (lf 417827)) (node (lf 1040447) (lf 1071941932593037320) (lf 1040447) (lf 1040447)) (node (lf 1876069) (lf 107761669537806) (lf 1876069) (lf 1876069)) (lf 3375445))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3424599) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1351717) (lf 7822194185559232315408) (lf 1351717) (lf 1351717)) (node (lf 17114325175) (lf 738675560435449868) (lf 17114325175) (lf 17114325175)) (node (lf 7852564517) (lf 130851414065166) (lf 7852564517) (lf 7852564517))) (node (node (lf 9740205143287027277830) (lf 878297594512916496) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 1417261) (lf 7084360455804573614104) (lf 1417261) (lf 1417261)) (node (lf 14027399367) (lf 16845946950) (lf 14027399367) (lf 14027399367)) (node (lf 1144045712696983726) (lf 1153029266813255702) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 44531361898509) (lf 783720896249823267) (lf 44531361898509) (lf 44531361898509)) (node (lf 11879702701) (lf 6715398563727063498796) (lf 11879702701) (lf 11879702701)) (node (lf 14430134419) (lf 138005219033144) (lf 14430134419) (lf 14430134419)) (node (lf 25502318652) (lf 135253889826896) (lf 25502318652) (lf 25502318652))) (node (node (lf 1237015) (lf 1008906378532118582) (lf 1237015) (lf 1237015)) (node (lf 9076653868811560468630) (lf 7822320306140008218676) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1810643) (lf 96766150443016) (lf 1810643) (lf 1810643)) (node (lf 3473693) (lf 1153030369411907652) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1089541) (lf 3309923) (lf 1089541) (lf 1089541)) (node (lf 125906229436549) (lf 9371756716550672252944) (lf 125906229436549) (lf 125906229436549)) (node (lf 140750441906352) (lf 882790748645785614) (lf 140750441906352) (lf 140750441906352)) (node (lf 7047274567) (lf 114359142055956) (lf 7047274567) (lf 7047274567))) (node (node (lf 13624254603) (lf 1144021517400522768) (lf 13624254603) (lf 13624254603)) (node (lf 103915460010125) (lf 7822320290746845429784) (lf 103915460010125) (lf 103915460010125)) (node (lf 1925323) (lf 137999715598372) (lf 1925323) (lf 1925323)) (node (lf 9224480056519836713138) (lf 135250937036836) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 114908697043081) (lf 1144021519279570988) (lf 114908697043081) (lf 114908697043081)) (node (lf 12282405043) (lf 9371765739143089799212) (lf 12282405043) (lf 12282405043)) (node (lf 16443416773) (lf 1044943975603830854) (lf 16443416773) (lf 16443416773)) (node (lf 9445881521099197104318) (lf 1153018272636338212) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 118209782145159) (lf 1144019866924638272) (lf 118209782145159) (lf 118209782145159)) (node (lf 1564861) (lf 9371846809433940754486) (lf 1564861) (lf 1564861)) (node (lf 14832803997) (lf 891787497708126216) (lf 14832803997) (lf 14832803997)) (node (lf 3227943) (lf 1071986467645800528) (lf 3227943) (lf 3227943)))) (node (node (node (lf 13221601413) (lf 3252619) (lf 13221601413) (lf 13221601413)) (node (lf 100617059360903) (lf 8265096187314162008080) (lf 100617059360903) (lf 100617059360903)) (node (lf 97926681115941660810297348) (lf 1130511268542185492) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1908841) (lf 1062963871201493012) (lf 1908841) (lf 1908841))) (node (node (lf 80999653353768227677749252) (lf 878307490654584856) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 61026049810447) (lf 6641611578635998052380) (lf 61026049810447) (lf 61026049810447)) (node (lf 14966988943) (lf 1130517866820010022) (lf 14966988943) (lf 14966988943)) (node (lf 69826975031351) (lf 127555160834096) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 7748434236364146507923) (lf 1008901984982138926) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 93091568025198314593337364) (lf 7084360467899201519662) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14967038151) (lf 1130534363923857512) (lf 14967038151) (lf 14967038151)) (node (lf 3326211) (lf 140753327407142) (lf 3326211) (lf 3326211))) (node (node (lf 10268893333) (lf 1144030866671910996) (lf 10268893333) (lf 10268893333)) (node (lf 1548349) (lf 8265096218100487585864) (lf 1548349) (lf 1548349)) (node (lf 193520556818512) (lf 1062963870396186632) (lf 193520556818512) (lf 193520556818512)) (lf 3424567))) (node (node (node (lf 10134560903) (lf 3408255) (lf 10134560903) (lf 10134560903)) (node (lf 127554490237064) (lf 6715389545532692463640) (lf 127554490237064) (lf 127554490237064)) (node (lf 1646665) (lf 1130531059885998102) (lf 1646665) (lf 1646665)) (node (lf 15906717868) (lf 135249997512726) (lf 15906717868) (lf 15906717868))) (node (node (lf 1140973575) (lf 810733699330375708) (lf 1140973575) (lf 1140973575)) (node (lf 8781505959783715651750) (lf 8264961085922410414108) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 6510223377) (lf 1044931880975925296) (lf 6510223377) (lf 6510223377)) (node (lf 9372058511608756486326) (lf 114362363281476) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 99516339626131) (lf 963869282075697204) (lf 99516339626131) (lf 99516339626131)) (node (lf 65424767508503) (lf 8265042160611307880494) (lf 65424767508503) (lf 65424767508503)) (node (lf 1761433) (lf 666607515399782408) (lf 1761433) (lf 1761433)) (node (lf 3293455) (lf 129755525972024) (lf 3293455) (lf 3293455))) (node (node (lf 990895282651873420) (lf 7895891089861657165840) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 12684992669) (lf 1130493675550572552) (lf 12684992669) (lf 12684992669)) (node (lf 1876131) (lf 15838838796) (lf 1876131) (lf 1876131)) (lf 3162439)))) (node (node (node (node (lf 1335429) (lf 3473755) (lf 1335429) (lf 1335429)) (node (lf 10773348927599370608674) (lf 6641611572038928285712) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 11806208975238779568176) (lf 1130511268005314572) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 15638241477) (lf 1062977064938569742) (lf 15638241477) (lf 15638241477))) (node (node (lf 9731907717) (lf 864770297587589136) (lf 9731907717) (lf 9731907717)) (node (lf 11068316686594672508964) (lf 9371756720948718764056) (lf 11068316686594672508964) (lf 11068316686594672508964)) (node (lf 128106595147913) (lf 16846225512) (lf 128106595147913) (lf 128106595147913)) (node (lf 7047094321) (lf 1153035863883120662) (lf 7047094321) (lf 7047094321))) (node (node (lf 26939175837705) (lf 864785697394393132) (lf 26939175837705) (lf 26939175837705)) (node (lf 11879702673) (lf 7895990184446622285868) (lf 11879702673) (lf 11879702673)) (node (lf 64327135158341) (lf 1130517868833275972) (lf 64327135158341) (lf 64327135158341)) (node (lf 2089087) (lf 134155988795496) (lf 2089087) (lf 2089087))) (node (node (lf 47832447000599) (lf 1144021519950659638) (lf 47832447000599) (lf 47832447000599)) (node (lf 35737953542169) (lf 8265096207105371308084) (lf 35737953542169) (lf 35737953542169)) (node (lf 1827027) (lf 114358336749576) (lf 1827027) (lf 1827027)) (node (lf 3408159) (lf 1062977068562448452) (lf 3408159) (lf 3408159)))) (node (node (node (lf 4630585349) (lf 3260777) (lf 4630585349) (lf 4630585349)) (node (lf 56628540203047) (lf 7896026197850478526480) (lf 56628540203047) (lf 56628540203047)) (node (lf 614467) (lf 1044920335231418382) (lf 614467) (lf 614467)) (node (lf 7986798663) (lf 135249863294996) (lf 7986798663) (lf 7986798663))) (node (node (lf 1155085) (lf 774708756306296856) (lf 1155085) (lf 1155085)) (node (lf 8707709976289488486564) (lf 8265105198911463276568) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 5436383245) (lf 1044925283906158628) (lf 5436383245) (lf 5436383245)) (node (lf 7852564565) (lf 107763280150566) (lf 7852564565) (lf 7852564565))) (node (node (lf 936828446616682632) (lf 878301994572759086) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 16308953267) (lf 9371810775139363586092) (lf 16308953267) (lf 16308953267)) (node (lf 121510330671253) (lf 1130534361642156102) (lf 121510330671253) (lf 121510330671253)) (node (lf 141304358772929) (lf 9076590809066900946982) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 7896026202252887867526) (lf 963880284506996808) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 2056381) (lf 9371909859828724056118) (lf 2056381) (lf 2056381)) (node (lf 8523620447) (lf 140746615619592) (lf 8523620447) (lf 8523620447)) (node (lf 3195179) (lf 1099008067020685416) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1105927) (lf 3449251) (lf 1105927) (lf 1105927)) (node (lf 11208532105) (lf 9371954874934276915216) (lf 11208532105) (lf 11208532105)) (node (lf 8412670170696942895236) (lf 1044920335634071572) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1908965) (lf 1153055654958497812) (lf 1908965) (lf 1908965))) (node (node (lf 86321394720901) (lf 954846689523949592) (lf 86321394720901) (lf 86321394720901)) (node (lf 91277957880799342247591950) (lf 7895990175650529263644) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 14966907023) (lf 1071947981182058534) (lf 14966907023) (lf 14966907023)) (node (lf 13798700558169410289718) (lf 135251742343216) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 46731190509587) (lf 1144021519413788718) (lf 46731190509587) (lf 46731190509587)) (node (lf 134702322458773) (lf 7084369475098456277038) (lf 134702322458773) (lf 134702322458773)) (node (lf 16577650839) (lf 138004683128942) (lf 16577650839) (lf 16577650839)) (node (lf 3482023) (lf 1062957276010676272) (lf 3482023) (lf 3482023))) (node (node (lf 1286299) (lf 1144031966183538774) (lf 1286299) (lf 1286299)) (node (lf 532541) (lf 9371954905720602493000) (lf 532541) (lf 532541)) (node (lf 15101321425) (lf 1071986462813962248) (lf 15101321425) (lf 15101321425)) (lf 3309881))) (node (node (node (lf 11208351879) (lf 3539327) (lf 11208351879) (lf 11208351879)) (node (lf 3154485291) (lf 7895981166252251250712) (lf 3154485291) (lf 3154485291)) (node (lf 57729796874311) (lf 1130538756467507222) (lf 57729796874311) (lf 57729796874311)) (node (lf 8523735147) (lf 8781397859094644441110) (lf 8523735147) (lf 8523735147))) (node (node (lf 9961448974183116652550) (lf 900805692213452828) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 8781505959233624260750) (lf 7896071240443822080028) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 5436416017) (lf 1130534360165761072) (lf 5436416017) (lf 5436416017)) (node (lf 17249001705) (lf 135253084520516) (lf 17249001705) (lf 17249001705))) (node (node (lf 117108525703317) (lf 1144013272338382900) (lf 117108525703317) (lf 117108525703317)) (node (lf 93694038668630720082395158) (lf 8265105211006091182126) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1745097) (lf 8559955857719852957704) (lf 1745097) (lf 1745097)) (node (lf 3457297) (lf 1044943972181000248) (lf 3457297) (lf 3457297))) (node (node (lf 157236471513110) (lf 6641530507245635469328) (lf 157236471513110) (lf 157236471513110)) (node (lf 532543) (lf 1130511267736879112) (lf 532543) (lf 532543)) (node (lf 1892515) (lf 6124994650483552600078) (lf 1892515) (lf 1892515)) (lf 3342663)))) (node (node (node (node (lf 1335431) (lf 3375457) (lf 1335431) (lf 1335431)) (node (lf 12148121765) (lf 7895990169053459496976) (lf 12148121765) (lf 12148121765)) (node (lf 1441187618913452080) (lf 1071941932861472780) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 15906676901) (lf 6124994653782087483412) (lf 15906676901) (lf 15906676901))) (node (node (lf 110511187435657) (lf 900827137522073616) (lf 110511187435657) (lf 110511187435657)) (node (lf 11068316686594672459788) (lf 7896026202248525037592) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 15638012101) (lf 16846274670) (lf 15638012101) (lf 15638012101)) (node (lf 202317119488048) (lf 91270471270436) (lf 202317119488048) (lf 202317119488048))) (node (node (lf 10035244958226898321416) (lf 900827139401121836) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 106114751766673) (lf 7379508371979579588652) (lf 106114751766673) (lf 106114751766673)) (node (lf 1531287650685304852) (lf 1071964473856475204) (lf 1531287650685304852) (lf 1531287650685304852)) (node (lf 14093884494345342271550) (lf 16376496244) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 5838659591) (lf 963875884313002048) (lf 5838659591) (lf 5838659591)) (node (lf 1405158271937314840) (lf 7379562420672666271798) (lf 1405158271937314840) (lf 1405158271937314840)) (node (lf 1728715) (lf 135249057988616) (lf 1728715) (lf 1728715)) (node (lf 3522847) (lf 1062963874556936262) (lf 3522847) (lf 3522847)))) (node (node (node (lf 4630683653) (lf 3375473) (lf 4630683653) (lf 4630683653)) (node (lf 10847144912192639614982) (lf 7822284257551779889168) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1663171) (lf 1130538755930636302) (lf 1663171) (lf 1663171)) (node (lf 15638257863) (lf 936830091722686484) (lf 15638257863) (lf 15638257863))) (node (node (lf 1140957189) (lf 810737553325326360) (lf 1140957189) (lf 1140957189)) (node (lf 8707709976289488437388) (lf 6641602571436743295004) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 182523896823820) (lf 792724804284579878) (lf 182523896823820) (lf 182523896823820)) (node (lf 16443662517) (lf 15839051814) (lf 16443662517) (lf 16443662517))) (node (node (lf 936845489248239752) (lf 878307492130979886) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 31339638579237) (lf 9371846803936382615596) (lf 31339638579237) (lf 31339638579237)) (node (lf 65427317907527) (lf 1044949473161969744) (lf 65427317907527) (lf 65427317907527)) (node (lf 3187075) (lf 7674728331454972461094) (lf 3187075) (lf 3187075))) (node (node (lf 13745439023113) (lf 1144024269602144328) (lf 13745439023113) (lf 13745439023113)) (node (lf 2056383) (lf 8265042170506912530496) (lf 2056383) (lf 2056383)) (node (lf 1040479) (lf 1062957273326321672) (lf 1040479) (lf 1040479)) (lf 3457325))) (node (node (node (lf 4764803079) (lf 3391869) (lf 4764803079) (lf 4764803079)) (node (lf 15637733513) (lf 6715317487938654404632) (lf 15637733513) (lf 15637733513)) (node (lf 12027736542807803314182) (lf 1130538756333289492) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 15906726091) (lf 10066788374) (lf 15906726091) (lf 15906726091))) (node (node (lf 6346382602072256233604) (lf 1144003925751349272) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 97318524477583) (lf 7084360458003596869660) (lf 97318524477583) (lf 97318524477583)) (node (lf 1071971074081079438) (lf 140754334040102) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 17114783975) (lf 13959299128) (lf 17114783975) (lf 17114783975))) (node (node (lf 29138736029701) (lf 864790088797028387) (lf 29138736029701) (lf 29138736029701)) (node (lf 1098977826827436180) (lf 8264961095818015064110) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 15101255893) (lf 1130538762373087342) (lf 15101255893) (lf 15101255893)) (node (lf 3211529) (lf 1071986465498316848) (lf 3211529) (lf 3211529))) (node (node (lf 1279055281468375052) (lf 5756068777307456864272) (lf 1279055281468375052) (lf 1279055281468375052)) (node (lf 4094009373) (lf 9371954913417183887446) (lf 4094009373) (lf 4094009373)) (node (lf 17248821457) (lf 81373255860236) (lf 17248821457) (lf 17248821457)) (lf 3350935))) (node (node (node (lf 13356032135) (lf 734170311808974864) (lf 13356032135) (lf 13356032135)) (node (lf 7181033515) (lf 6715398552731947221016) (lf 7181033515) (lf 7181033515)) (node (lf 44535120437257) (lf 16845684774) (lf 44535120437257) (lf 44535120437257)) (node (lf 8523735087) (lf 9076590800270807924758) (lf 8523735087) (lf 8523735087))) (node (node (lf 9731956871) (lf 963859940924637212) (lf 9731956871) (lf 9731956871)) (node (lf 3288719405) (lf 7896107269240841109532) (lf 3288719405) (lf 3288719405)) (node (lf 15101206673) (lf 108862053597240) (lf 15101206673) (lf 15101206673)) (node (lf 2105589) (lf 15839313990) (lf 2105589) (lf 2105589))) (node (node (lf 117108525670533) (lf 864791188510081078) (lf 117108525670533) (lf 117108525670533)) (node (lf 135801968418983) (lf 7379517383576880857140) (lf 135801968418983) (lf 135801968418983)) (node (lf 1843353) (lf 82472499068936) (lf 1843353) (lf 1843353)) (node (lf 3277077) (lf 129756331376696) (lf 3277077) (lf 3277077))) (node (node (lf 303139) (lf 7895909104260166680592) (lf 303139) (lf 303139)) (node (lf 8523341879) (lf 1130517864806744072) (lf 8523341879) (lf 8523341879)) (node (lf 1990851) (lf 91268994875406) (lf 1990851) (lf 1990851)) (lf 3440973)))) (node (node (node (node (lf 1597579) (lf 3490145) (lf 1597579) (lf 1597579)) (node (lf 15369412773) (lf 7379508356586416799760) (lf 15369412773) (lf 15369412773)) (node (lf 1153027620231151792) (lf 16845488142) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 9003074085041038983332) (lf 96766955749396) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 1006739467) (lf 1008895936393117712) (lf 1006739467) (lf 1006739467)) (node (lf 103915728511141) (lf 7822284261949826400280) (lf 103915728511141) (lf 103915728511141)) (node (lf 8560226109437932765320) (lf 2097307) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16443662547) (lf 108862657576996) (lf 16443662547) (lf 16443662547))) (node (node (lf 114908697059469) (lf 1008900885470511148) (lf 114908697059469) (lf 114908697059469)) (node (lf 3691421747) (lf 7084369473998944649260) (lf 3691421747) (lf 3691421747)) (node (lf 134704470319301) (lf 1130538759554515012) (lf 134704470319301) (lf 134704470319301)) (node (lf 140204310388927) (lf 17181818990) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 118207768879251) (lf 1008911880586788928) (lf 118207768879251) (lf 118207768879251)) (node (lf 516147) (lf 9371810780636921724982) (lf 516147) (lf 516147)) (node (lf 1663131) (lf 1062940780651659272) (lf 1663131) (lf 1663131)) (node (lf 3309861) (lf 1153049061244076102) (lf 3309861) (lf 3309861)))) (node (node (node (lf 11074084997) (lf 3277173) (lf 11074084997) (lf 11074084997)) (node (lf 15503581351) (lf 7822320286348798918672) (lf 15503581351) (lf 15503581351)) (node (lf 6778593349) (lf 1130493676355878932) (lf 6778593349) (lf 6778593349)) (node (lf 16040911015) (lf 1153029266679037972) (lf 16040911015) (lf 16040911015))) (node (node (lf 24740957888517) (lf 819738699561877528) (lf 24740957888517) (lf 24740957888517)) (node (lf 26941189316623) (lf 7822194192156302082076) (lf 26941189316623) (lf 26941189316623)) (node (lf 14966988999) (lf 1130511269750145062) (lf 14966988999) (lf 14966988999)) (node (lf 2023543) (lf 11811618864) (lf 2023543) (lf 2023543))) (node (node (lf 10134659219) (lf 954858789453594670) (lf 10134659219) (lf 10134659219)) (node (lf 64325255864357) (lf 8265105209906579554348) (lf 64325255864357) (lf 64325255864357)) (node (lf 12618104422856248672278) (lf 1130534362313244752) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3260675) (lf 9002947947960004640806) (lf 3260675) (lf 3260675))) (node (node (lf 1261021641035644936) (lf 1008922871206674499) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 1400987) (lf 9371900858127027437632) (lf 1400987) (lf 1400987)) (node (lf 17114587351) (lf 8560181037701221892104) (lf 17114587351) (lf 17114587351)) (lf 3195187))) (node (node (node (lf 2617434119) (lf 3506557) (lf 2617434119) (lf 2617434119)) (node (lf 15637815433) (lf 8264843990133075312664) (lf 15637815433) (lf 15637815433)) (node (lf 118210990497927) (lf 137998776074262) (lf 118210990497927) (lf 118210990497927)) (node (lf 9224444023324234301610) (lf 127553416003606) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 774704907278172292) (lf 783715955829489692) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 96218744414351) (lf 9371756723147742019612) (lf 96218744414351) (lf 96218744414351)) (node (lf 1712209) (lf 891809493645049904) (lf 1712209) (lf 1712209)) (node (lf 16577650871) (lf 16375513144) (lf 16577650871) (lf 16577650871))) (node (node (lf 83417800140907063963435012) (lf 900818892459933748) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 31339772796967) (lf 7896071250339426730030) (lf 31339772796967) (lf 31339772796967)) (node (lf 1843415) (lf 78074452492296) (lf 1843415) (lf 1843415)) (node (lf 3195149) (lf 1153055656837546032) (lf 3195149) (lf 3195149))) (node (node (lf 121506572181645) (lf 6715299469142098378768) (lf 121506572181645) (lf 121506572181645)) (node (lf 12953559213) (lf 1130485978969063432) (lf 12953559213) (lf 12953559213)) (node (lf 1892581) (lf 9395699724) (lf 1892581) (lf 1892581)) (lf 3522881))) (node (node (node (lf 40133852274697) (lf 878287698908119056) (lf 40133852274697) (lf 40133852274697)) (node (lf 15772000427) (lf 7895990173451506008088) (lf 15772000427) (lf 15772000427)) (node (lf 12101424440460528091144) (lf 2056248) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 17114718439) (lf 140747555143702) (lf 17114718439) (lf 17114718439))) (node (node (lf 783705509597364358) (lf 1008913529384468508) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 35737416605713) (lf 8265105201110486532124) (lf 35737416605713) (lf 35737416605713)) (node (lf 5704933395) (lf 138004279394360) (lf 5704933395) (lf 5704933395)) (node (lf 2089211) (lf 127557308317776) (lf 2089211) (lf 2089211))) (node (node (lf 7822230220957885309074) (lf 954863182198366262) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 1107989974220161190) (lf 7822284277342989189172) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 778315) (lf 8559964864919107715080) (lf 778315) (lf 778315)) (node (lf 3424537) (lf 17181802552) (lf 3424537) (lf 3424537))) (node (node (lf 1351843) (lf 6641602564839673528336) (lf 1351843) (lf 1351843)) (node (lf 12953575607) (lf 1130538755527983112) (lf 12953575607) (lf 12953575607)) (node (lf 7852597349) (lf 108861181181966) (lf 7852597349) (lf 7852597349)) (lf 3391829))))) (node (node (node (node (node (lf 1106053) (lf 3359067) (lf 1106053) (lf 1106053)) (node (lf 29140078338053) (lf 7895981161854204739600) (lf 29140078338053) (lf 29140078338053)) (node (lf 17114325167) (lf 792718755963994124) (lf 17114325167) (lf 17114325167)) (node (lf 6778560549) (lf 135249460641806) (lf 6778560549) (lf 6778560549))) (node (node (lf 9740205143287027277828) (lf 810737552788455440) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 26941055131661) (lf 7379508360984463310872) (lf 26941055131661) (lf 26941055131661)) (node (lf 114912455614601) (lf 13959913552) (lf 114912455614601) (lf 114912455614601)) (node (lf 7449944145) (lf 1153030366324899862) (lf 7449944145) (lf 7449944145))) (node (node (lf 26939175854089) (lf 783720904101576748) (lf 26939175854089) (lf 26939175854089)) (node (lf 106114751783085) (lf 7084333445201925619756) (lf 106114751783085) (lf 106114751783085)) (node (lf 16309182611) (lf 891820488761327684) (lf 16309182611) (lf 16309182611)) (node (lf 25502318652) (lf 17181573200) (lf 25502318652) (lf 25502318652))) (node (node (lf 1677910035) (lf 1008913531129298998) (lf 1677910035) (lf 1677910035)) (node (lf 35737953558581) (lf 7896107282434980642868) (lf 35737953558581) (lf 35737953558581)) (node (lf 1810635) (lf 9127264264) (lf 1810635) (lf 1810635)) (node (lf 3490077) (lf 8560226106682844512324) (lf 3490077) (lf 3490077)))) (node (node (node (lf 872488965) (lf 3342691) (lf 872488965) (lf 872488965)) (node (lf 8412526040113556504708) (lf 7084369458605781860368) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1597507) (lf 891797947900542990) (lf 1597507) (lf 1597507)) (node (lf 7047274535) (lf 127553281785876) (lf 7047274535) (lf 7047274535))) (node (node (lf 11476787339) (lf 734172511369134104) (lf 11476787339) (lf 11476787339)) (node (lf 130304812884133) (lf 8265042148516679974936) (lf 130304812884133) (lf 130304812884133)) (node (lf 1663115) (lf 882795697320525860) (lf 1663115) (lf 1663115)) (node (lf 2007157) (lf 17181212708) (lf 2007157) (lf 2007157))) (node (node (lf 114910844559501) (lf 810743601377476654) (lf 114910844559501) (lf 114910844559501)) (node (lf 12148170899) (lf 7379562415175108132908) (lf 12148170899) (lf 12148170899)) (node (lf 14295802005) (lf 1130531063107223622) (lf 14295802005) (lf 14295802005)) (node (lf 9408965512754617893054) (lf 1062977066414964772) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 819738705199775878) (lf 1144021520621748288) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 1548467) (lf 7896161326730020814902) (lf 1548467) (lf 1548467)) (node (lf 123160135106716) (lf 936823494652919816) (lf 123160135106716) (lf 123160135106716)) (node (lf 3260711) (lf 1099008065410072656) (lf 3260711) (lf 3260711)))) (node (node (node (lf 11074183301) (lf 3277175) (lf 11074183301) (lf 11074183301)) (node (lf 127005875364007) (lf 9371900831738748370960) (lf 127005875364007) (lf 127005875364007)) (node (lf 1026937276696404162) (lf 891797948303196180) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 7047274569) (lf 1153035863748902932) (lf 7047274569) (lf 7047274569))) (node (node (lf 86321394720907) (lf 900809545872900120) (lf 86321394720907) (lf 86321394720907)) (node (lf 61026049777679) (lf 6715398554930970476572) (lf 61026049777679) (lf 61026049777679)) (node (lf 16040730767) (lf 1044926383417786406) (lf 16040730767) (lf 16040730767)) (node (lf 65427854778423) (lf 15839133744) (lf 65427854778423) (lf 65427854778423))) (node (node (lf 1220629) (lf 1008901980485607470) (lf 1220629) (lf 1220629)) (node (lf 93091568025196665124454420) (lf 7896017207143898185774) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 14967038103) (lf 1099005862830047336) (lf 14967038103) (lf 14967038103)) (node (lf 3350935) (lf 1153052357631524902) (lf 3350935) (lf 3350935))) (node (node (lf 10268893321) (lf 1008923970718318659) (lf 10268893321) (lf 10268893321)) (node (lf 4362575925) (lf 9371900862525073948744) (lf 4362575925) (lf 4362575925)) (node (lf 23623114846) (lf 1153035862943596552) (lf 23623114846) (lf 23623114846)) (lf 3178809))) (node (node (node (lf 11208302727) (lf 3441023) (lf 11208302727) (lf 11208302727)) (node (lf 127555161342088) (lf 7084324427007554584600) (lf 127555161342088) (lf 127555161342088)) (node (lf 44535120453701) (lf 138004548206614) (lf 44535120453701) (lf 44535120453701)) (node (lf 130307833233580) (lf 17181098006) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 3154255887) (lf 819744752848519196) (lf 3154255887) (lf 3154255887)) (node (lf 8781442908838841073806) (lf 9371765730346996776988) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 663569) (lf 1130531061630828592) (lf 663569) (lf 663569)) (node (lf 17249001717) (lf 127556503011396) (lf 17249001717) (lf 17249001717))) (node (node (lf 117108525670547) (lf 1008905283517022260) (lf 117108525670547) (lf 117108525670547)) (node (lf 30239992635415) (lf 9371846805035894243374) (lf 30239992635415) (lf 30239992635415)) (node (lf 15101239497) (lf 7231790284410349322248) (lf 15101239497) (lf 15101239497)) (node (lf 3326223) (lf 1107993268392067128) (lf 3326223) (lf 3326223))) (node (node (lf 8117414155484147122316) (lf 8264825971336519286800) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1564735) (lf 1130494775062216712) (lf 1564735) (lf 1564735)) (node (lf 1925351) (lf 135249326424076) (lf 1925351) (lf 1925351)) (lf 3211591)))) (node (node (node (node (lf 1597573) (lf 3490139) (lf 1597573) (lf 1597573)) (node (lf 10773348923200854310916) (lf 6715398548333900709904) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1441187619047702584) (lf 891797947766325260) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 15638241445) (lf 140753327210510) (lf 15638241445) (lf 15638241445))) (node (node (lf 10268778629) (lf 864780748316999696) (lf 10268778629) (lf 10268778629)) (node (lf 11068262641749675245580) (lf 7084369463003828371480) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 14027399365) (lf 1933467) (lf 14027399365) (lf 14027399365)) (node (lf 202317522337872) (lf 1062977065475440662) (lf 202317522337872) (lf 202317522337872))) (node (node (lf 44531361882121) (lf 878307491996762156) (lf 44531361882121) (lf 44531361882121)) (node (lf 106114751783057) (lf 8264925065921484406828) (lf 106114751783057) (lf 106114751783057)) (node (lf 64327135043605) (lf 1044942876092203076) (lf 64327135043605) (lf 64327135043605)) (node (lf 1720444884563640382) (lf 135255500439656) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 3691175955) (lf 900827140743299136) (lf 3691175955) (lf 3691175955)) (node (lf 1405158271937331252) (lf 8265105214304626065460) (lf 1405158271937331252) (lf 1405158271937331252)) (node (lf 1827019) (lf 127552476479496) (lf 1827019) (lf 1827019)) (node (lf 3440927) (lf 1153049061109858372) (lf 3440927) (lf 3440927)))) (node (node (node (lf 1409392645) (lf 3309929) (lf 1409392645) (lf 1409392645)) (node (lf 10846928735012479320070) (lf 8264961079325340647440) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 680003) (lf 1130531059349127182) (lf 680003) (lf 680003)) (node (lf 7986798631) (lf 17181081620) (lf 7986798631) (lf 7986798631))) (node (node (lf 24740152582155) (lf 878296495538143256) (lf 24740152582155) (lf 24740152582155)) (node (lf 8707655931444491223180) (lf 9371909843336049639448) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 182524299526212) (lf 138004548321316) (lf 182524299526212) (lf 182524299526212)) (node (lf 7852564533) (lf 108862791794726) (lf 7852564533) (lf 7852564533))) (node (node (lf 7674638247921714299016) (lf 864786790262095907) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 16308920467) (lf 7822320301741961707564) (lf 16308920467) (lf 16308920467)) (node (lf 134704470204565) (lf 1130537660177088582) (lf 134704470204565) (lf 134704470204565)) (node (lf 17248821441) (lf 1153018272770555942) (lf 17248821441) (lf 17248821441))) (node (node (lf 963870386017198214) (lf 1008916274136809539) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 1564851) (lf 9371954895824997842998) (lf 1564851) (lf 1564851)) (node (lf 794719) (lf 7305793433487435923464) (lf 794719) (lf 794719)) (lf 3309867))) (node (node (node (lf 1006706695) (lf 3187075) (lf 1006706695) (lf 1006706695)) (node (lf 15637733541) (lf 6346382606463792283672) (lf 15637733541) (lf 15637733541)) (node (lf 1026937276495052932) (lf 138004548190228) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1908937) (lf 90170020102166) (lf 1908937) (lf 1908937))) (node (node (lf 95117487743109) (lf 963877532842246168) (lf 95117487743109) (lf 95117487743109)) (node (lf 91277957943850287122169870) (lf 8264925057125391384604) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 16040648847) (lf 1130534359494672422) (lf 16040648847) (lf 16040648847)) (node (lf 17114783987) (lf 17181311024) (lf 17114783987) (lf 17114783987))) (node (node (lf 46732801122323) (lf 819754099167117364) (lf 46732801122323) (lf 46732801122323)) (node (lf 846776247694688404) (lf 7379517380278345973806) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 118211661586583) (lf 138005085782132) (lf 118211661586583) (lf 118211661586583)) (node (lf 3514795) (lf 1153029268558086192) (lf 3514795) (lf 3514795))) (node (node (lf 1269907) (lf 1144037461594194016) (lf 1269907) (lf 1269907)) (node (lf 4094074925) (lf 8265105231896812109908) (lf 4094074925) (lf 4094074925)) (node (lf 17248821471) (lf 1099008060578234376) (lf 17248821471) (lf 17248821471)) (lf 3359035))) (node (node (node (lf 13355835527) (lf 107214463729699) (lf 13355835527) (lf 13355835527)) (node (lf 3020251147) (lf 8264916047727113371672) (lf 3020251147) (lf 3020251147)) (node (lf 44535120453641) (lf 11007123492) (lf 44535120453641) (lf 44535120453641)) (node (lf 7449960495) (lf 792716001547780118) (lf 7449960495) (lf 7449960495))) (node (node (lf 96216999387275) (lf 900827138327379996) (lf 96216999387275) (lf 96216999387275)) (node (lf 1450033) (lf 8265006121918684200988) (lf 1450033) (lf 1450033)) (node (lf 6510223377) (lf 1130537658700693552) (lf 6510223377) (lf 6510223377)) (node (lf 2105591) (lf 17181474884) (lf 2105591) (lf 2105591))) (node (node (lf 99516071190661) (lf 1144021519816441908) (lf 99516071190661) (lf 99516071190661)) (node (lf 93696104730989123407855638) (lf 9371909855430677545006) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1745049) (lf 1062930885046861832) (lf 1745049) (lf 1745049)) (node (lf 3358995) (lf 129755660206136) (lf 3358995) (lf 3358995))) (node (node (lf 157236471513102) (lf 7084252365015470014480) (lf 157236471513102) (lf 157236471513102)) (node (lf 8523358271) (lf 891797947497889800) (lf 8523358271) (lf 8523358271)) (node (lf 1990891) (lf 6493929531958414721038) (lf 1990891) (lf 1990891)) (lf 3457353)))) (node (node (node (node (lf 1597575) (lf 3408225) (lf 1597575) (lf 1597575)) (node (lf 11611185285) (lf 8264925050528321617936) (lf 11611185285) (lf 11611185285)) (node (lf 141300197744817) (lf 698140415144149006) (lf 141300197744817) (lf 141300197744817)) (node (lf 16443547845) (lf 7674521155976508391444) (lf 16443547845) (lf 16443547845))) (node (node (lf 13490069641) (lf 954852740864573456) (lf 13490069641) (lf 13490069641)) (node (lf 97318390292645) (lf 8264961083723387158552) (lf 97318390292645) (lf 97318390292645)) (node (lf 13490495625) (lf 16846323828) (lf 13490495625) (lf 13490495625)) (node (lf 7986913395) (lf 96768029491236) (lf 7986913395) (lf 7986913395))) (node (node (lf 10035389090457605750796) (lf 963864889196724268) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 12953460881) (lf 7822230229749414133804) (lf 12953460881) (lf 12953460881)) (node (lf 12544308434414017740820) (lf 1130534361507938372) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 141304358953199) (lf 16510713974) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 5838921751) (lf 963875879145463872) (lf 5838921751) (lf 5838921751)) (node (lf 516157) (lf 7822284278442500816950) (lf 516157) (lf 516157)) (node (lf 2056403) (lf 17180983304) (lf 2056403) (lf 2056403)) (node (lf 3178789) (lf 9076734941847163109446) (lf 3178789) (lf 3178789)))) (node (node (node (lf 4630814725) (lf 3408241) (lf 4630814725) (lf 4630814725)) (node (lf 88859811120685952352403462) (lf 7896071233846752313360) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1728707) (lf 10403086356) (lf 1728707) (lf 1728707)) (node (lf 15638257831) (lf 129752304648212) (lf 15638257831) (lf 15638257831))) (node (node (lf 24740957921293) (lf 878300893584719896) (lf 24740957921293) (lf 24740957921293)) (node (lf 1433647) (lf 6715389547731715719196) (lf 1433647) (lf 1433647)) (node (lf 182524299477004) (lf 1130500274633703462) (lf 182524299477004) (lf 182524299477004)) (node (lf 16443547829) (lf 130853024677926) (lf 16443547829) (lf 16443547829))) (node (node (lf 1543675923) (lf 900815593925050414) (lf 1543675923) (lf 1543675923)) (node (lf 64325255864371) (lf 7896161321232462676012) (lf 64325255864371) (lf 64325255864371)) (node (lf 65426780905495) (lf 1130531063778312272) (lf 65426780905495) (lf 65426780905495)) (node (lf 3195139) (lf 7674737338654227218470) (lf 3195139) (lf 3195139))) (node (node (lf 31337759301653) (lf 963886879429279828) (lf 31337759301653) (lf 31337759301653)) (node (lf 1466539) (lf 9371846814931498893376) (lf 1466539) (lf 1466539)) (node (lf 1843423) (lf 8781532959386884407304) (lf 1843423) (lf 1843423)) (lf 3359023))) (node (node (node (lf 1543626759) (lf 3416479) (lf 1543626759) (lf 1543626759)) (node (lf 11879620745) (lf 7084252369413516525592) (lf 11879620745) (lf 11879620745)) (node (lf 98531217821732469624815622) (lf 10403102742) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15906726059) (lf 107762206408726) (lf 15906726059) (lf 15906726059))) (node (node (lf 702640716170477700) (lf 774708756574732316) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 131403519221927) (lf 7379508363183486566428) (lf 131403519221927) (lf 131403519221927)) (node (lf 1071978771065159822) (lf 138000520904752) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 17114783959) (lf 15570108472) (lf 17114783959) (lf 17114783959))) (node (node (lf 46732801155093) (lf 864790095440904244) (lf 46732801155093) (lf 46732801155093)) (node (lf 9002857884217955877012) (lf 9371765740242601426990) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1761493) (lf 1130538762775740532) (lf 1761493) (lf 1761493)) (node (lf 3293449) (lf 140753327489072) (lf 3293449) (lf 3293449))) (node (node (lf 156132597465100) (lf 6346364587667236257808) (lf 156132597465100) (lf 156132597465100)) (node (lf 499757) (lf 698134917183275016) (lf 499757) (lf 499757)) (node (lf 1153045214564942032) (lf 82472767504396) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3375425))) (node (node (node (lf 1122313) (lf 878285499884830736) (lf 1122313) (lf 1122313)) (node (lf 90068884478223274941366282) (lf 7084333434206809341976) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 57729259970569) (lf 11812429872) (lf 57729259970569) (lf 57729259970569)) (node (lf 17114718443) (lf 1153018271696814102) (lf 17114718443) (lf 17114718443))) (node (node (lf 11745239183) (lf 963877533110681628) (lf 11745239183) (lf 11745239183)) (node (lf 35737416622097) (lf 8265042150715703230492) (lf 35737416622097) (lf 35737416622097)) (node (lf 123159329702032) (lf 138001997414456) (lf 123159329702032) (lf 123159329702032)) (node (lf 2007273) (lf 134153707094086) (lf 2007273) (lf 2007273))) (node (node (lf 117110136348821) (lf 878307492667850806) (lf 117110136348821) (lf 117110136348821)) (node (lf 135802505322663) (lf 8264961099116549947444) (lf 135802505322663) (lf 135802505322663)) (node (lf 1646745) (lf 7231799291609604079624) (lf 1646745) (lf 1646745)) (node (lf 3162391) (lf 140751447654456) (lf 3162391) (lf 3162391))) (node (node (lf 319523) (lf 8264843985735028801552) (lf 319523) (lf 319523)) (node (lf 516143) (lf 1130531058946473992) (lf 516143) (lf 516143)) (node (lf 1990819) (lf 96766553096206) (lf 1990819) (lf 1990819)) (lf 3457357)))) (node (node (node (node (lf 1335443) (lf 3514795) (lf 1335443) (lf 1335443)) (node (lf 15369281669) (lf 7822230214356251344912) (lf 15369281669) (lf 15369281669)) (node (lf 140750441922748) (lf 738675560569667598) (lf 140750441922748) (lf 140750441922748)) (node (lf 1892455) (lf 9932570644) (lf 1892455) (lf 1892455))) (node (node (lf 2885804043) (lf 1008885487811190800) (lf 2885804043) (lf 2885804043)) (node (lf 97318390243469) (lf 7896071238244798824472) (lf 97318390243469) (lf 97318390243469)) (node (lf 1663051) (lf 2097403) (lf 1663051) (lf 1663051)) (node (lf 16577880275) (lf 114360215797796) (lf 16577880275) (lf 16577880275))) (node (node (lf 97316511015049) (lf 1008900880973979692) (lf 97316511015049) (lf 97316511015049)) (node (lf 3557187603) (lf 7379517379178834346028) (lf 3557187603) (lf 3557187603)) (node (lf 117112149942421) (lf 140754334285892) (lf 117112149942421) (lf 117112149942421)) (node (lf 9445881521099734106334) (lf 135256305746036) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 100615582834823) (lf 1008911876090257472) (lf 100615582834823) (lf 100615582834823)) (node (lf 516139) (lf 7822320307239519846454) (lf 516139) (lf 516139)) (node (lf 9224371956932425629850) (lf 1062946278209880072) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3326245) (lf 140753327669318) (lf 3326245) (lf 3326245)))) (node (node (node (lf 13221568645) (lf 3309941) (lf 13221568645) (lf 13221568645)) (node (lf 12282290311) (lf 8265042144118633463824) (lf 12282290311) (lf 12282290311)) (node (lf 6778691653) (lf 1130494775867523092) (lf 6778691653) (lf 6778691653)) (node (lf 16577781959) (lf 7674737328758622568468) (lf 16577781959) (lf 16577781959))) (node (node (lf 1946263557) (lf 878301993096364056) (lf 1946263557) (lf 1946263557)) (node (lf 61026184060967) (lf 7895981168451274506268) (lf 61026184060967) (lf 61026184060967)) (node (lf 16040730823) (lf 891803996086911014) (lf 16040730823) (lf 16040730823)) (node (lf 69826975260759) (lf 107763951239216) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 12013707411) (lf 963865988708352046) (lf 12013707411) (lf 12013707411)) (node (lf 64325255864341) (lf 9371909854331165917228) (lf 64325255864341) (lf 64325255864341)) (node (lf 14430134471) (lf 1130537660848177232) (lf 14430134471) (lf 14430134471)) (node (lf 3285391) (lf 9076734924254977064998) (lf 3285391) (lf 3285391))) (node (node (lf 1261038683667218452) (lf 1008922877850550356) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 2056363) (lf 8265105220901695832128) (lf 2056363) (lf 2056363)) (node (lf 2089183) (lf 1062958372837965832) (lf 2089183) (lf 2089183)) (lf 3424565))) (node (node (node (lf 4764917767) (lf 3539325) (lf 4764917767) (lf 4764917767)) (node (lf 96768164659336) (lf 9371648634557661675544) (lf 96768164659336) (lf 96768164659336)) (node (lf 15503909063) (lf 1130511268676403222) (lf 15503909063) (lf 15503909063)) (node (lf 15906717924) (lf 15838920726) (lf 15906717924) (lf 15906717924))) (node (node (lf 774704907479523460) (lf 783712101566103580) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 131403384971431) (lf 7084369465202851627036) (lf 131403384971431) (lf 131403384971431)) (node (lf 6510223433) (lf 1130512369932877872) (lf 6510223433) (lf 6510223433)) (node (lf 140204310421687) (lf 16509747256) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 83418980840614172431630340) (lf 900827139937992756) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 31339772796951) (lf 8265006131814288850990) (lf 31339772796951) (lf 31339772796951)) (node (lf 15101255833) (lf 1062927586511929352) (lf 15101255833) (lf 15101255833)) (node (lf 3162383) (lf 1153056756349190192) (lf 3162383) (lf 3162383))) (node (node (lf 846763051944411276) (lf 7084234350616960499728) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 12953559197) (lf 10402988040) (lf 12953559197) (lf 12953559197)) (node (lf 1925349) (lf 107761535320076) (lf 1925349) (lf 1925349)) (lf 3547567))) (node (node (node (lf 9739988966106397196292) (lf 774708755769425936) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 11745452171) (lf 8264925054926368129048) (lf 11745452171) (lf 11745452171)) (node (lf 114912455614661) (lf 13154607172) (lf 114912455614661) (lf 114912455614661)) (node (lf 140203773452463) (lf 7674728322658879438870) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1187857) (lf 1144003926019784732) (lf 1187857) (lf 1187857)) (node (lf 4362477613) (lf 9371909845535072895004) (lf 4362477613) (lf 4362477613)) (node (lf 14430150867) (lf 16846258232) (lf 14430150867) (lf 14430150867)) (node (lf 2056435) (lf 15839395920) (lf 2056435) (lf 2056435))) (node (node (lf 7822230218758660702340) (lf 963877534855512118) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1107989974220161174) (lf 7896071253637961613364) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 680011) (lf 1062931984558505992) (lf 680011) (lf 680011)) (node (lf 3375389) (lf 140753461166136) (lf 3375389) (lf 3375389))) (node (node (lf 1368227) (lf 6715389541134645952528) (lf 1368227) (lf 1368227)) (node (lf 12953575599) (lf 140754333794312) (lf 12953575599) (lf 12953575599)) (node (lf 7047258181) (lf 114358739402766) (lf 7047258181) (lf 7047258181)) (lf 3424597))))))
set_option maxRecDepth 524288 in
private def p32216 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1ed641d87b48153136426880a901f943563128648a1a709b416750d18c36089a28fc51f0b3d433e201837aa19b04f40d450cb8bba177c34250c98b22134a7ebcfd7059d20c63ea8830a18f184c80550c58c921cd639a8828a18718943138f36a18304f40bf50bf82ee0d4a85ec0a101f942ee2dd859ea173028406c507b874641ec42950ad82ce42b285bc1ff04931904124505987fe416285ac5830b0e1342859c311084542c643687d387461f7c3e950af86de219e43387c5909a1f12856c5a5082907960e681e4a1571c6c854c3ff0d09429e05080d6a14b07440e680d6a147080413d8022a113015484450a186c608d284fc7530e6b1cd43f28454a13b00542fc509b8c6211562158454907b20cc41e5099864a0f0a84bc3ab077a0aaa84ac04902f5424e0ff863d0bf142467ec8752a11f050c2a18508a11b02043ccc79910a21d52845cfd910514226215845501021f94427875298a7340c19d8c52a10f1444842c8590fff21343ff50838d0603f426950818862125c01f844ca0ff17e437f869f0b3d084e0fa80310c02084a83ec0050f2e213c399507b90c61f3a42ac3eb08191d2642a8749102e171a83cc3cd0e0941de3cb9075909e1f92107c1f5041d41ce032809aa0e3018c03484d2a0df0f4c382469d8dfe1a742cf506d867618040198210a0d70e443e3c7a1109e1f1a053c279014e03f2834d0690222040c6ff50699ba6042c6f140df827a05ea06dc0db0012037a82ed05d0b8d419e37e85bd0dc61c8a832c3f3031207b2831c3eb209d41861eb8708a0bf172482ec41120b7207440f87daa0af16e482b505984f20c1c17450578dfa1cb4823c4010e4910962d9818b03d6060e29e874b0f1d05f60be800b0305108e21283a508451ce602484488e6f001439c8736814b029406c50378dfa1b3c391858d0d49409e2e490218e2620b67e088148efb0c1c7ff473f909a1df2295c4070e4d01ee3068446800701440298055009e03fc03d8079021a40842958dfd1cb23b0475782d50e7e187c00147cb8c02083a001c2531de6000c000824b1d3a1f2c769473f809a094c77981ff000600041248ed304960de474e8ef90c02188c39f452b821e0144027852b1cb613046f5480588662012295c10f00aa013c295882d1bfe409c780482d8a56013c26084bf1c0914ae810810d021e01e403d80ff00a6013c00180010a563b0c6ff8eb105aa094c77e824b0c423b5474f87cb8c021cfe324882b105a1ce439f87990f96083c1c9828508120c62295c053009e411c295903704a61304700452ba08e01ec029804f206e10cc0268643098214ac3a3c54b08c514ae23f8dfb0e8e092c6f9451d8a3a14ac2cf42dd814e0b7407e5055865a0f0a829c32506f94146024817ea09f0f34208504da07e1f22825c84f10511c9e37e8726a09320cc3e55021a0420d6c086807b00a60154027804d000600046fe8ec11d5e0b540ff82490bba179c30f863704963bcc74e86010c9220ac39c8799041e0a143318ef4a043043c029804f20423ac481bc4c11be940861ad810d021e013c026901d20423b0c16a8dfea04301341ad901d021a043c0298055009e412481b902109820c1470186130cd141261ad804d203a01ec027904705ae0b54129824b1c0a38043a38df2a08f04340878055009e4082227c431089d411621881fd0096008a41fc613088d1d0e82186488a9f1d0c41f44bd897212f42a7859e986730cc618859ea08740fc41550418c36012c225503f90a21e62402c54b090a118a3cfc13d008e0d340bf47478c4217fc00180010c9202ec418820f0e8e1e7a055c1d101551e2e402878aa07b085c011503b898212fc17447518f2a17243a88820a05740ac3c550398cd60ba281bcdfb1d7e0b5475650358dfa092431e86410e4d40ce0ff8248a06304f40d347878b461e1a817c279060a0ba2816c3e503c540ae4318814a05309e417441e38b4a078a813c4c7099e3bc2812d0150b91408e1ee8311083540867618df709823b0280fc6fd0b7e1a0c392501d83fe190c124501b87be108280cc3dd083d404e0e690128eeb20cc3ba47e190a21f82400c8631001405e3c088168f67215c3d950159f9a205a402c86310a51d2e3a58804a0270f7c0f2501184f23fc2390c6fd0e41403e3f088511055403618182f91425402e3298660a0130c2c20d483990721a4a803c7bf109a2162802c27905c921863a7885c9073218443188348e9b1d3441c500387aa1c22800cfc110a53ffe1ee841a870b0e147fec3b705d93fee100820307853fe613c82b09fef3f8c2074ff58fb21e0642b87809fe73f8c2064ff1842a0f841554fef886a10dc2cf4fed89f614f27e7cfcf0d293fae18184109fd30c947f3c27907c20f0a7f2c2ff0606280a7f1cfcd0fb13f861f1816b08293f7e0f281e107c605fa7eec61708993f6e3cb8fd9909e1e823eec7510fb93f5e38988690f7720ec3dd4fd5859e20d43dbc8630f6d3f4e09e80229fa31a4c3848fcf906e3f3642b88549f970c0c1f684111f9307bc7e3c7d71f8b218c3c54fc390d61e4e40f87929f83218c4304fbf874e0df27dec3db08353eee1f183509f730f841564fb788223ed643088630fad1e1e1f281e48e9f1d3c3c34fb38f02215c3b541e3839a05b40f14415839a078a209c415072e104a7d8c3cb03b13ebe2d783ed03d9) (ReplayFast.packedGroup 6 0xf7420d918187620ac2387d0b10e1d1d0e83686010e8545fe81f8210a2fb189c8ac47e5806e1114108850b0fc945ee3188061057e213a8bcc2e10a4718f4819451b8a46146a8bbc3fd0839441e2e38773102d1fa602d910705821fa28bac325069d45ce14085f8a2cf07248b351718c12449a8b7c52f089d45b62f3865ea2d712a43b95169880210828b3c50b02f5459620283c2a2c71e047d8510b80ba442a8b0c2a30bbd457e2e08730a2bb20a48add075213545662ff86488d37194c34d51578bfa1922301c603088945560c581891741454e293844ca29b453407647a5857a1e928a8c3df0829453e306844aa29b1d8c39d4fdd8a5e3f728a5c069104944fe6548cab0b3d0e162018384a2530164894511b8c4e08ca879c63b08c543a67df841c90a3016c428484f909e426a870c613089516362c6859509a5436e201837ca06b031c0114fdf8e5e108a431cfcd2005215e2d183e303c907862d181e08f4b03b43d2823290a3426c31882bd109f1fb43d58232909b1dd4002483b8de6108a413c64308c5209631a8462904711c4870481f839a3f7a40ec627227d18a631490f29027014c835481187ae436a407c1ff206920361eb82909017013c894480986c6208a26cc05309b11a6e218869a8fbf10ac87447cb80c2446a0fac1f50f9508360fa820c841707d4105421183ea084211bc1f7046d08be0fb822e88af10ac22b423383ee08ca118c1f70461116621584588ee31f7c3b847958fbe1e523c4c7df0f111eb640f87ac8ff3207c40e47d5903e1fe23a2c7d50e891d9e3ea87668eb31f543ac474190261d023f5c8130fd51d9640987648fef20ec3fb47ef90761fba3b6c83b0ed91cf6426873c8f7f21343df477390ae1dca1d1c85707451fce42b87f28f5f218c3d7413b90c604ea3e0c8630f810c8e42883228edf21443b7475d90a21d72399c84f0e65176e41385da900f20942ed4581902216023e8c80b0b011ef640685808f5f201c2c047ad901e16023b9c8090b010e8e3e883a286471ef419142778f5e09da3b7c7ad04ed04ee3b7813a8ee31dcc09d473d8ee204ea002c73d00091cee39d80048e671ccc00247418e8200123a2c745000945262f78660a21f0734887510780b6441a873c07321cd43ee03090faa1a307f4868508f886e423a84dc06121351ce621887388efb0ffc3be50478dfa411a41fc431107d01ee218807a900b01cc40242dd80da0b723c3c1cd0f0d05160e781448d4b1bfc352428384020a0a38fc6fd0e3d1c8e37e87228e4b1bf439241df839a077a0f0c1cd03c1079e0e681e6844f07f411344498862112232ec7010cb9118e21984628663080c1984509886e14228a3c3d90e0d112e218844a888f10c422351258b7e4492423c63f108d419e2029066a03b01d480e504188624102878c3b707620df2229c625085643c422942b58b4a05fa11ac62703ee44f411a42af855e0ea415a51458b0e135a1c1c48b086615241c1504b8b06161c26947a18c4a1e8482590d4a287184c8844fe988063fa23f2c33302fd1eae3ea87aa8f4307dc21587a10fca08d422b835b0a6606b28a0c5bd0a5544fe043913da1161922862c5ff0c4a431289dc6ef084544e62ca85528ffb215c3fe452d83fe099228fc52d0a3d44de0fb82c7046511162148444a26b07dc11a510b83ee189c88550f383ee441c16390f2a267189484f513182020202124c07103fe0de4124512f8c4a1152896c64504d144ae07c8022a1df07dc87751298c4e43e2893c6530cbd20c64188758a24b1a0c2955123a12201fa244c0730911146e28d859e899b13342cf4847886601cc2a884629067211c41987a7010d208e0298822a04f16b4813458f87fa0dfa26cc1bb067e41aa26ac4d50b1e1362890c6030a1e1aca835c36320d6021a3afc84f0ebd12563068494a23f16e42eb44958a4e12523e7c8630f9e0e8a87cc1f721f14476304900aa2370d8487d5119839200ec04d51178c9e026a87bc06121ee43ea411c62f010e1a5c36688230f55445636e8380a227018404390f7a1ee1eaa888c3dd05551136218844c8fd303b43b187e8a21f16940f0510d87520b8a3bbc84f0eed442e1b08234a21310c4022844a810f07dc0434747826e0662244c635086612243a351078c521152882c6cf0bf10dde2df872686eb0dd41bb83c290471f5442547e390a2208c2ed454f8a9e1f8a420c84f108142860fb8053010f18bc8504085810a00040435103885200b4222449588621252880c631211143fe3c0878ca1fb0a041e144958092125287dc1f70c6208d224ac495089943e615e8232a1e71fac8798232a1ef1f543f6909aa1eb20bc324484586c20cfc8358844a1e7204c3d44547854603622a1c5470a86167a878c64920ea20a2877c2bf04651a6e34d86170bf143b630b852521013f762188fdca1d70dac42250e98c5a14dc22b50e1a1aa015441780830eaf204c3ab43838c7e01a4231438187020ebc1c1506d83ea41b2422c1f721c11e963d28763908a1d8a873c5f50bd21d1a872c00b000e069a871c00703514386313805d04690d6636b86d903550d561ac83a706a9437e38890dd9f8607b280fc5b70bad06be203901e835706bc00981aa9b073c8475383411c5d19a66b08d930682360a332c3ed0b5e41722efc6690bbe199286dc0bb21b3418414890d790b6)) (q (ReplayFast.packedGroup 6 0x4c425f1c1d1039e411463b8c0b17c6305401684bf181e4b749788bfaa637123c2928446a6331a346085317a25a323c30a912718ee1a343448d3aa623009c96e4bfb820e04346004be38d1231da5ecc59d0b2613425ebcc7717ae1a245fd47e9813a040c3f44bd797ae2fac63b8bd90d1a2fca5ecc4bf17de131c862805b17b12f5e5eb8c77039e07448228be3236a1a2481f8bfb105607440e7904517c6180486a9310a62b12fc6835313839e0734023817aa6232fbc34684bf17e54c3e3299092a61b07f40ff8260a617073c984c54b03514c1e2ff860119b2012c65153058c461922981c6132603123c22552ff991e4bf62f192fb8be2197a97cc6090cc14bde19e8363129d4bd602881b500fd4bce641846919154bc608984c718214bbe23c84cf1a494bb62608d3aa5d716bc96652df83a24b7a974c1490e81308661082c1057a3332610c59d0b26162c2cc8c21057e30ca973ccbb057a3092972c09709394b8e8488080a5c30fb420752df824203f296ec62521114b6e60a8689180d24260e781d11212241c01152d9831607aa96bc0c303b54b5611c8266a5a73fdc38446598e0219642cf52d1869a4ada967c5ab0b5a2f02966c1ef052b40ac2e3428f852a0e6c14752cb9f823f141fd928703de19ac07084daa27316ec89c84da9f0f0f5405b81da9b873e1c6e1846b1f254b2611f8380a58f1ac4962c70b210a1452961c30d0265145627d8514a5830bd433a8f54a57f1b6420292bd8b7e1c8a95dc6ef07014ae60b58354a56f186411352b58476097a959c23f04bd4ac62dd846109b54abe34182e6a21f101c175c6d70b7a1c8a173c2eb07620b9a0b6c16d221d49f61f1927ca55b1b5c89252ab812609a2954d02520c149861779260a54f08e41c052a5a45a1c22944c6e325114a8e11c8403070243c4176818501c207c2950d0f105c94a7e3ee8580a53b101c392529b8b463f827dacfb50e214a66200872d24f14a5e3db82c8a52b09b41798810a52714140a2500987fe4022948c3ff07be4a3e397841ea4ef16d41fd86c524ed4a3617a826d01860a4292ad25510b14a2e33a9286a51306841bf528787f616d43895285866a1f3a941c66b1fa14a0625380aaa4ff0ffc187841aa4fb05ac0ef525b89c620e2909c147242547961ff925aa33b0f548f286b10f1246728dfc26d237d49ee0a0869f8d3e142293cc3db083d219e4338714a4ef065c38a8fc303e1447e396911ea073038481c52758f9e1ec414652738b464842823c5bf208d49c636c87228f870e8c3e1836ca4df0f6c8e6526d817612ca935c72b035d49a60a381dea4cf08e4172526581ee0ba2931c72b084549861d483a5074e08e4172871706f9497e1ef841ea4bb051c28a525b861e3ef292cc26d05ea0a4292bc6b1068949062d187290b72490292ac7ff0a2903c625380f0a4a708a435e8380a4a30914867524f87de1c42926c3fd0835492e07b82e2a4930f4c923c6b10e0d481641c86930afa481441b52458cea3f42921c215064e0d3a920c4f50bad48e60679238a47f09e418480f70d06101c174523d842a0d3a91dc6750e2548e6064802281e303c40555237862648d610a825ea4670c941a952319fc61c1a917c613089948b63d6885ca4571af40c28380a4531034913cfe30e1148963ea84aea447219c388434587a60d12910c5a30829487e1f2921e8a0314040a2521f8b46477290ecfcf0e05486e1ec8708a43305ac1a95217842a0d428f7c3dd060e47ba90ac45f0bf1484e3538352a42313d480f520f80da008a8ebc5e123ad48362738fd0a41703dc82c4345868a1c22904c401240f1cac210483990721c4a902c7f30965480e8019201a1ae0a328ffc7bb0595401e0a881d8868b401c1a251fd876e0ab28fdc57d096547e60bb8414a3ef400438351f58f5a21aa8f9c7ff0a2147c618791ef87fe10828f6c3ff05d147ae2d19150a3d31b1438851e7863a1f3a3dec7bd095d47961e780c323c7056c0ea51e1862e108a3eac7d510b9477e42d87f70965477606881e48ef71e043bd51db8556476613e865ea3af17bc32f51d5830a1af41bf51d384720b8a8e8c5a32025473e2d181e4a39b0ff420f51cb8eda1e428c8c6072321452e0e190cc891b12348a5504da3360cf482651c9809e041c03f518f8376463c3cc80849fa701ac7e951c7a3220434846517980da45e28e2c02b021a42348da51c38106000c04246038a1e180a8e0c6270c9146fe3e787b1052146f63e788530e09082e19d820aa34f186c8d347e58c0e1f92097c043025d14e64018538a377011422451538902454a8dcc107211146de01481bb104546d63009190a367186c025844ea3630ff47de51af804e42228d6c02d010546ae2cf81410a1144c6013804f226146a62a58481104d469e025844c8a8b12e429fc5450a7e167a87ac75721e94696163911aa34711fc88451a18a4e1ce28cfc60d092244227eec0491fb91ef63fb87bc899b132c26650ef8c5643ba8cdc33d2335467642f870aa33718141085199864a0dfa8cbc211209b41341c851958c5608ca839c1c720e5464e02c87a4a32300c4145820ea31f00d419d8210a31b01741b091348f4b027408187a4a3171ffc3e85185806e11a48c28210a2ff45fc4155189864a100c1bf419d833a05128c3c3ff1f79461681f882b21a942ee27f90baa307) (ReplayFast.packedGroup 6 0x3b416091271a551fa623284772082341a3efc091009a05343ef84710c4a46bc31284711802427c60147df991e33946168c130122001c97887e91a86090c34dc615224d090e96f8091009a05346478c050f4a02043aa903f0486349466e913f03ea32a2121c14d180a323c96f87a525ba024403b8263048601c40a6804d180a323c96f87a501021d4c83a8755207e00546728cad182630b46319191238e1fa43ef8d0f0c0a350c6a4869b1a8d1e9684b8091000e1e94863847125e34bc42378d34a18f349423b8d07218e1112978c47108d64c0c6874ceb8f4a33746728ceb0c424222977c47f21c14b9e672847719b14b7e048807500ee099a968c47f2081300e8988c02a58f40943845015a02a1c2216ac06d05a9153e2a7912085ab074416a80fca45f0b5426d4bfb839e07445fd508d839e07442f885f3004541c62ce859320e2024267cc79920d9328630b931a98d311ac22a4c11839e07440ff807500452f5e3038037211a083a484c1b9010922062da81ee90fb11bc977484d9f8e103a3d2cce508e233720afc84d02bd126e25587ae829b024463b8c030206043460d806317bd0246048814d12121e9424d8c7718062f5c08184c7183502460a687a5012e024463b83bd039e0eac0e8887d004607f415592d110fd21f6484814d0f4a121c6478c4b0132025c24d8465077a0eac0e6887710fa300c63f8c8b190617fc60882ab01862202608c3ab07660934639841b18f60184448838b04692f5e5eb8c8a8f4b323c1d583bd029a1e9401e91228f4b073c0e887a517f7178c2f280228f4b323c0a683bd039e0eac0e88c69004617c43d2825b17f51e960e881cf18d2008c2f88c8f0cc6300c0e881cf18d2008c2198c8f029a24246258c770b3a0ef41d5859307660aac1268cf91942341c65d862500c230446258cbb098e1e946124cf98866331c692863100c233e426387a5185933e6219859d077a164c1d98c10994310cc1de83b319420b9496f8c21127611a42224ca188660ef41d984c705c632842348cbf184e189c8c94ca187560ecc49d82f90836263a634cc8f077a0eac0fe85f317f5312e309803f0926112a60ad2f318fd304617292df09b524260a6890903fe31a46088c8f182a194c63b83bd039e0eac0e8824d0556328462580230bc6198a625ce9f19f20eac0e683b900760234625834f06762ad405c89fc98d3053448481ff264a31dc63482550d1a12b46874c69829a242463b8255245d305663b92c718d2304c3448c1498d331dc0a68909258e4b9c0ff9325095a31a2973cd3b0d1234d2634cc691a294b1e0a6825512113286608828b1d3d324e0d0909097b3055c9634909829a31dc1de83ab0766074498882ab1942324c5ec82e501fa03fc48492d1a63e300a484d32712112f666508c77190e2f6498e92d0a27f16742c9858b0b32303c145913e992732845ec8c8718ee4b9c98e8c9318ed4b9e96892e7199b331c3448ccca5cf0afc3468d42992731cc15f8c92a5a3133c3468d2499430eac1de93110556321c63b8c8f25a24bc461090c7095a4b9a60fcca1057a307a978c3bd07564c441558c8f25e24c5e2f29316a5e3321c63b92d102220ecc1de82e317b20eac98882ab029a323c0e781d1264a4c8c978802326424c9c1458ca708e632b2993c08d13f54c862ce859326414c960e781d1086200fc0115323990e31dc9688111077a2f641d59311055605340e781cd03a24bc49918022a643447426b52d1877a0eac98882ab190e31dc647859d0b26135c88e922f8d1a304a5ecd2ff08a20eac1de93110556321c0a68c77191e4b445ec931d245e4c8423684671a1d4c8608881cd26424c8e048808d140727c40618a02a64304440e781d12642008a917c111039e074401f8023245e4c8699093230516025c43f53238d1a32b2990c911263f0a2c637522f87560ee4232846d245e32b429285270516351c62683570682242a98ecc8f0ca60eac1de931105564be2968c4510b3a164c34692d118254c5e2f98666a623053464781d1039e07f401e80230be24bee30a865ea5e310cc64152d1a23a1342891c2ab0bbd424636e837ea08b020484890ee98d31a2c6854c5180a6448c8774c0b898230b20a6c14d191607440e783ab077a302c15581fd191e182410b92fb004530c661882f905ea2802618c9fb05fe284260bc4f301f9302e2ef8c8e980b00ac0138c0497c711ac5f14bef808e4b425f1c4bf1a49053664783bd039e0eac0e8814d17c6302c5f590450556431a5f5c4bf17d611dc238931497d72fbc2348bea9817323c5f18653029a0ef40e783ab03a22fcc309904517f70aac3334bf397e611dc23c8d0a97e72fcc2398bea97c731dc5ebc68919251d763aa807e829b31dc5eb9317225a2f8c013810d029a1d74437d2dd08891d760a68bd718ee4c5c8968be303a2073c0fe84330046011c08683bd0766130481d875d0ea63f643bb84850d1230c4027880b199a190c41388050a6630c46288c69101604dc0da8ccd03320d6c819475d804e470c8988081036601449858c16888b1a24695414d97ae31dc98b912d17c6043401381d1039e4114647861503fa07343298bfb262a10a42ff84c7097e309c04e804f22621d543f0875d088a142c3318285042e085406280230302311c0a6815b10de1cda5fdcbd718ee4c5c8968be3021a))) (q (q (ReplayFast.packedGroup 6 0x485a105c0330415331e02991a49987016487c432383f60c8a13bc1f904ed1dbe0fc876e908b06dc4224cbf87aa4b5a388c5b50e2130b61fa8c2c8dab16fc36a460380e64c2a01ac0350c0532ee032914a996b0f5c3854cb187ca4772656c5a523f132a60249152994f01cc8d44ca39fe641ba645c3df03c51f7e30a87de8e8f185c3a3482780ea209a639c04b21a1318e27185c898a30c9485f4c4d8b6a214c42f8fc51f821f740f792870582418a388c3fb0e21311e1ec87811f9a076490991469887054c61dc3d903b130ce11c90ce985b16c48f44c298b7210143914c278b6a3f147e081ed06ca1c42612c5ad0b8d3086068927c983f1b641bf4c158b56171a609c32507c248f20c1c18303d9057e04e802f02bd30462d9818b03d9303e2d785c9204e20543358fc520b203840f74c0b8b8e301e4168710980b100c8e94c03876e0e9c10a82ac97f70b9417480a1241d284e1f08a1297af0f8410a8a13a3fa485a36ac67d0daa1c7a3f3cbd708020f9c2038b591466039c5098bb30b6607bc3c8876d0fcd2f5e2008a3317f60e940568bd68fcf2d6451980e70fcd284e2008a130aba2ed23f3ca330fce3006273811697f710045098bb5080e2d6451980e7080a2e541f385a315d202e41ec81db0efe3f140f781e90b6606245d9855f15352fce3c4885f0e112fae39485b917c71b5c38f4bdf80da42da5ebc0b903ca2ba2509c401146613bc20083e7080e2d6451980e710fb16bc427c75103dd208e33b85f890170f640ed48058172076a3f4c6d522091f9e3f382f905f628ca3f3d00d16b11f961ae82c88fbf010c15482268f4b1844987477780561804411475f8fc240fc3f24747809245ba2cec065027a070c0d64211868208422ccc6132635111603581b08123429404840258b320094034875f191e42345fd865e829b0dfc80e4025804a2f7c3af859d0ebe1ddc2228c8f077a0ecc6258747029a0244033806305c61f7c3d28c768fbf018c60d47a580ce305463982bd0112284a3bbc599093216743afc007007202422ced0710b3a4292121c061048518a603086288b3b16742c9811b09a51d1e09290a48b3300945ef420f806e181c107414d81fe42940a6458b802e4272248c49121c1009601284458df23272121c631109d01fe03f89db02a627b203fc15b02ae2752026c7970eee0662012c077191e090c012846522864b9c026847717e62fac2cc404d804a090c647846522864b9c03b81cd03a2343c2358d2508660134608875e809b11d469a846b1a4a00b423283bd0766001c020804d17c631346a184c1185a0ba4027844500fe31443a98cc70eee190c413901d100a14cc1ad874718c511160d981b52616318a026c113020e302c69a4025991601dc2228433009a00946088266809b1e942228243009a162c3ef843308a2304402293151a15162e1218445009a10cc2c58c11008a33642ccc6891a29162e12184450f4a0134647858b0b3234ec3448ce08b17336465d87e700a6336461281070b1602022ccc6132345162e66c8c210fd101363d284450486323c0e681d10b32162c003804d00de202c25f90a501ba03fc14282a901022f5c6518c1f0fd1202e670880b1985162e2cc87a5088a162c3efc4bf1986014c3ef84bf099e202e614810725c6202a2c5c5990f4a1114219824300ee162c65a805310fa010c131487d839e07340e890a50046037407f81fd050a2f5c651458b8fce30842c5804f0fd221be08380808fd31d4c7ec911b19991f9e070858b8d12162a2ccc4450b32090a3efc4bf19c116662198c11008601dc134458b8b3a164c2c5859925da30ca3d2c68d18ed1d7e06e82a904c511161218c8f088a1d7c3d28025005a00ac01481cd03a203741548ca71876184c293844e8f4b07340e887a50fbe03fc06b47df8d1a1e9496e8c8f039a074469090a5023a037461382850552013c65480810f3207d23d2cc8f0ca61e940218007050a033c3ef903f03ea31ba3efc7df0fce44bc64147df83a20154029804f197e309c17080fc8f4b010c0208045039a036c07f87df0eaa020402a8d07188e32a42ff87a48fbf323c81f87df1886329c30082110cc60d043088d188fbf17fc96e8c4719521e968c78cf48ebf323c0e681d119ba01543af87a501021d543ab903f105e1f7c06e930721a91f7e6478285055207d465147a5839a07443d2475f80aa07340e880ff0ebe009406b475f81fe07340e880d701fe1f7a222c2430ebe03fc2228cdd00aa429401287df8c4a07340218ca301b60a143ef444581fe073422280550c4a1a2485280db004a010c1428cb10fbf07d483b84548ebf090c3ef886f191e00940158689039a07443af8cb08fbf090c64781cd03a233ac3d2c0250056328c3afc2a901b9090e048824300da1d7c3d28ccd19691e96048824300da1d7c64792df0f4a1f7c3f4802725b51fa63138091009a053404087531fb2446c3f482bf211233723f4c627029a422469547df812201340a68ce51826331c6a1802720891e9604880070f4a1f7c9788d248fbf11c43f4475f8486131c048824300da4b7c0a6875f0fbe34946098cc7004e44023efd2df04861d7c0a687df0c4a42240139319180d1f7e96f8cdd0d1a34823afc87d1a6a11c46904243a5be0244026814d191e090c30a87df1a4a33746138c0f013a1fa489887530ebe) (ReplayFast.packedGroup 6 0x4eb4802868327514eb61828212a7571a0c17653a9a6f22f0a9d3cbc321bb0fec2da90dd250d4e9675d83631dc11b8637090929b7711a46dd537987f64de29d1c3d920ed4e863be8212a73f0c941bd539d89ce12ca9cdc3e102e6034c0ef539990a63f0461653979d5237dc1638ec8a727160c2c384daa6d34da403281a6a673184415750b7814e42f4158470f86ba1c3a60dc3e106aa0d4c11091f884274b6c10983e1216e4e4c11f841b16be26744d080ff235e039c60d9338a16f08549c983e108362d7c85b82690c6e40cc03680e705f637da85bc3e108362e6c10a939316be03fc03390b7154246bc07381891bd64da40d3536f87c200ec01c936ea16f4e4c03390b707c2106c5cd8b5f01fe46bc0738e071bf20d940e38deaa7270f8420d939316bd4e5601c809aa727085413080ff0c9e2ed417d84ed09ee3b0a996c00901f9341e6838b54a08f4dec5584fb38cd6411a411c80b1f66045236ac5bf0daa208c3924e0196aa2db45b88df38b660fec616819721b9341e5d7880f87ee4dea1a4c34907851c3e1f8836305861c3a16ac3e1044205cc1a7421385de4b6c188821516be084c114825304a20fdc073932d17860b540d98d07203a16fc407806d1c0237f46f987771ab90b5618892db16be0fdc177821304524cb45e180e7133a268407f8aa127264ce416a8c1aa7272d7c0738b9b031216fc407939180da01c46f54213a5b60c445af82ef07ee4dec5e1821317364e3e19286d906f9084e96d8b5f07ee039c10a938b0aee084c57793450f1a44049c6c565177d084e96d8bb509da267c4cd8285066603fc95c86a709ee3a7c381885310b63f143b6874d03d2045c34a818f032602c4109538ba5b62d7c07383f7042a2a8486887910eda1d34273811900ee09943228694a713193c132534587b24d129c3c4ed0ed604629c2c401083d4cb607391a30cea4cb43c85383804a3fa29bcc27905c64014070866b26f222029c0c22314254dfe1888fbc8dc31bfc3704fc39f86343a99cc325199a0f8499b86b5267142de03390b68a47019c291537d80760d529bdc67523464de67e19286a6734ce42fc86db04820df233fc4070cfd4dde3988ee0a6eb16c46875373879a0c0c9a35371879a48a283ec0d30555084e109803120f90dbe0c4836ea6df3fc41db834ea2a716948a9536d8b6a41929b0c325266e3fa437f9360a6d70fa41c5840ea6d30c9c09e834ea6cf0c9c1a85365876e0d5a9b1c6e30e4d4d861928fe908061c0482241718d7205c41aa467f8cfe19e437051fd8d6e08741aa51dd967a16cc8ee4281850247f27e5c5b31f954d7e1028350a6bb1af4892436781ce0d9a9adc3cb10094d660738b64a46348c420850c5a18a2d029abd10510d94d5622d84d4a6a710ec25b51d58e2247540f653518f1a07a29a7c7d908214d3610191f8a47b0c9491e533587de4cd281cd287207222029a5c86110154d261d7834ea68f0fbc85253459f9a1e040ec9147028e1a9c96f5343a0c64d063ec933f9f9a4cf61e68708a67705ac91e53398e0209f41e1533787c2088c35b8350a64b4c9438343679f8a1edc1b387cea34716d48d1533590a6217c999cc2722094cc65879071159d4cbe136828ca65b1eec168532b8d4e085495c5329879a4292993c2230d6e0d52992c6a719994c8e1fb81eea64341dc3c6531f84da2042683c3251a0e2efc2d9840516be0bec07383f703de1e443dd86d906fa08a4168931d8cd60dda895c0fb22553f9e0e783271fcd4c6e1ec930b03b14c66110816f06a94c5618d9311840a0d3a880c0e707ee4402985c861228d4c1e3da8784a6070a5c1a852f5a17a001c85c52f382ca05cc01152f19fea1042976c3e1076e0d2415552e7879a1c2442f87dd20c6431458752e3879a0c0c85252df842a0d528eecb2323ba2cf296dc30325b30f34959c3ed21494a2625285df0cb90ef61db83a9077a45ca91dc197155948661db83a906a1484e54b818b1755483e19486a48a9f153c01a5203923a24842fc503786521ad481b51418dae45028fec4a50cb947e61938022a3d31adc37d46e187c23f9c7fd83290bf10d9e164836703d11b7e37086dea3bb065c0f651c7882a471c0f251739ff645cc1e151d385ee0bf458751a987d646a28e3c04101b1470e17e90c4a0d341a46ed8ec3020a37da8d7c0a7217a3fc28d4c3e916a940a62039028a34b0ca41e151a381ce07ba803d00706ad46461e18ffb04fa17e28c7c84d20c94616022844ea2df16fc38f515382ee079a8a5c67f0bf144fe17b90628dbf1b7c2fc5131a44e418a88dc6d9224944163ee840ea20316cc0f750f98f022012868c0e7031207a2863d071160143161e690611022217c1cf87dd082142fe3988f18a14b489c2084cad87c632b284fc197213b16cc0f64fcf89ce3f3c3845097843a09a2846d11517a941de7e68708a0e3400c4308f86a0df0fb420850458bf21b6c123837ca00f0edc1594d49864a333236dc6d30db617e26a3c0bb0521350e1f184149a7708541344d358b76135a695c3d9240534961e692d29a43181c8c24d1988d24312628c6b918a1345630b84469a1f0fe491d4d0b8b563fb2302c5fd26090846302821098d301546344d07880a4a225ecc3d317b133d604592b299d716cc96c4ce580524bd2670c3e3243133761e8900699b3009c8e14ccd87c2)) (q (ReplayFast.packedGroup 6 0x1f62a1ec37d287708a416550af87ea1b148578c2ca8730dcc17154378efe50d61e9880485a70b4c87854339f8a3f048ea83b720710b4613c93a310ca1e3481c42cd85a20e7c16654318c1e0abaa17c7811f9a076419f9146a85b0d048a3542b87a2056c0ec525782b6495aa14c7d9284f0fa4207503987f640e2a12c03b02f1508e1e993d71a0d427e1f9909ea843084ca0fc80f172550762da81eca837006c00680d68087010c020834ea83304246c25417954206245cd541582a63582a09c3c90519452e33c914aa823136c22d84f6a81f195426d540d800e05eaa05c353008e0d42a04c011000e03629fcc5b507f607b2440c3fb184d0d9e1fd888084270d9c109911b27f1501e8388b2aa1bf100c11c90dea80b0f5c3bf87d71f0e4efc57753f38fae4ab47e291dc8427084c9f993ed280a2c8c5cd83d725655016a0383d704264fcc9f6940506ce4fe41f990a507e60f5c550870910a63f1460892ad177d501e9f9821325b62caaa02d3f3042603fc96d8577176a13b42ef84f71dfd500e25b87d520c150060d58e54a7ff103c7e3936ca7fb0f6c80453fb8b763fba9fcc21327e64fde39893f58bbe3c629f9d3f307c640241b353f384264fcc9fa836706163ef29fac36704260ffc9f9d2db16564fc68388aeea7df29bc8388a5ca18f431c5a053ed86060c0459553eb8cd6038417353e9a7ae214a112c173044a0d529eec07105cd4d5e9ab87128e2f1c5c9ee53e784fe4a029f2c20103fe0b92252c4a521754f8e30a8660a7c31b1438a53df864a1adc35a9044a1fb1c0487e53dd85be0df2340c67b0d0217e29ebcfc127ae4f6e3359286a7af0fcc7e28fc111020da407087cf04d60ba29e1d32111010da61fa85b50e220da40f651a58dfe469298fc3c908214b9e7e287b703d20b240c2841d84520dea1b3c367083a0bec98f821305f64d0c595441d84262c3c180836725ce2d7a1b3c3670e56107290ac6751a99434626b84d5094a48521b3c41d27860f8c1098731275e4f5c17983f707ae0d9c19283fd0e12214c42d8fc50f6a4344997935f8d4e4d7a1b3c26d07ee0bcc1eb83671a0d4f5e10993af083a1cc45b883d727ae0c941fe91d51a0d4f5e10993af07ae38042b2932116e229fc9b68b54a3ab16d41fd8fc51f824752938c40524e14f4e1a7861906a54f262ef8ec6883b107410980ff0632474c767539f8d7a154a9c5c3e302e60d5402181dea52f01cc0d650d7a1ae1c2a8e9d1d327922d7a823d38b277d10769e183e3270a1072370c5b30dc1341e4298708883b4f0c1f1929727a610741fb90470426341c9d7441d84264f0c1f193af07ae4a5c9e98a7f16e216d49eb841d273e0c9486f824b06a14f5e1fe939f96aa4c848325297a7860f8c9c293d704264f0c1f193af0d4e4f6c683cd07083d43461eb80e704da0bcc0f48185273e1c2c114929710a5341e1fb83fd21a2039c13682f3036603fc1eb8d0703121f946fc8e5500d642f481881dea7b72dc41eb85b507f61c144298fc51f824db40f6871116aa4f660c286bd0b1d4f5e21193d714fe0fdc82353d781fe084c9e183e302d6473493e9279075e0d3c10d825701b2004400c81b0a75f4ebc58753d581760a3a848c32521214f4e67093d1875e49e29e7c43b0a2215fc25753cd84c209a40339032a1a3468c8688baea397472c08a53cb807605ea9e4c2f705e62caa9e3d30705214f1630a900aa7874ef410993c1959e4a5456053bf87de10429dec3d9277720149dcc3d917e54ede200872b24f14ed63988ecea76302dc13682fb27610d761ae87ce86cf3f141b391a3175d163e192858ea7674ebc17d93b3101e2c029d9c26d016e4ec67c387850f6a20329d7c80f16811f963c6879107461eec3f24823816e208a0d8c1cb0aca06c29d6cff5081d4ea627b8f06830716cc0c1520584f20c14156477b89ce0bec1fc8675240907063bd81c0a74f42f400390a6a7430f2c9c8c15303b14e2e7e391a2a6d3018c03382e2a08f411c53f422187c2088483e530b801e00840bd51af8c7a1a1286fc5b507f60c941be939f04471af40c290de8427084c11183ff25b6100c5cd840717860ebc1f08215199a0d3c35391af15424db43c687a59f9a1c0a055c0cb015518de1ec880484474b6c10987a508022d7c073840517360ebc1f0833301fe088c80e8215199a0d3c353930b154206249c890332062177431b8deb1cb2397472780fd1a42002472b86b9089d088e96d82130f4a10045af80e7080a2e6c1d783e101fe0854666834f0d4e4c2c550818904460bbc9c54223842a0f8412f822326d237aa985d2db04261e9420091af82d646bc9858aeea35f051c0b58c3b15dd1e9696d87a51786203c5af47a584260ff41d883af07c20c443d28215199a0ab430884230de609a4033916d20651b4628186d118371ad490747a58622084c1d78215199a20ec130422380c646ba109d3ad0426088c37e93830426088c34192db04264e849d493ad044609e41748b9b07e645045df85b31835088e9d4821304724b6c9d0822317351b8627d818284474e8496d8bc30b6a0fec9d693a91342084c13c83e10e62327460d82e90cd618f433d93a7250e1b840c488650bc2088c55093a3055a2bbc3d292b8983726744d080e100da03e40f7878d1f9a4e8c57787030d4e306c0b9816522554ea696d93a10426) (ReplayFast.packedGroup 6 0x484e11c924aa2d340043845077862e0c4418580b3149a285c33a8a0904eb20144329286816709d417780b320ee06bc98383df22d10dd691d921285bb0b741ba532d8b4a07922c5c6df0b1617e28b7c063265a026a5efc23921e23012222c3df241109d683b81af04ea2f7c83b94690b7e111438f866b280e38247919179274a5162222c275088a2f7e2bb80ff282e4d62222d0770dae51a407f94071dc238248b78bdf088a3aec1b08e66a89713dc26a4445a87e11128b7cb9b079a512a13ad469280e45bc13a541789da4ea28b7c66b0426517a13ad07722de084c83b83591cce3b84a0b945b079a09d2a34c0b320ee519e1ef9384a477062491d507d842e41f2a32c0d328c705a40ef546188ca43daa2cd4591735517e90683d3079a2e026edcddb1b0a04046fb543f8032004c07e458b8b16007407e5407a57e41da350c6a106614fc607d82e6a3c70f448f1434583be1ac40a38344a76b066ca1f5373879a0e1c9248fe39fc621528dec197215d468e0c4940685a30ffc18382d098030fd460050c587f2468a148c15127e10a26201943284df0f3c144833d066a46f2057c26f015e0a4283bd07726e6102418193b504262e4c1e390c5060a09d45b850c586064312a2ec0e11a69516e5a4838716a951661e6920ca8af489c2095373a6e641daa2ac3ef078e42929a3c3cd268d514ea049394a8a30ae41b6507f8c7e41faa27c1570a2951361f983fb175d512613683cf07450dbe18e838906dd511e24c9118a823177430a93cc9a6b16eca088d34a883002400c817ea11b158427b5077842641dc5e18b8107a6203c2da83fb16be4fd4a108b9b1be62efc2b29417264207b2111c40304720fec2da8c3304460df283bd0b327e93f2e7e6870506731ecc1d18339051920161eb9076816702cc402908d28821a0ca2383cd22360c14109902922820384a24944b070e3f2c5c7544b9f962eaaa24c3ed1a49511e88d830504262e045778b9b0d060fcc18e8407228240145df8229213e065c3c6878f285e1f141b654459f8e509aa21ce99285b50b40ec5405a80a3372a20d08d277a2bbc56782f704262b6c1e39130a87b0864130543787d60f2c852469b8d360aaaa15c15102f2387236fc01b002a03f220ec4050b7e1b7c33b872685930e8418d841d0591508e36c8726a80b0f445f9537787ba4822846c805016638061ee83112411309e1f891e68dbf16fc2fc86df0cfa1c9a402c0b3100a309c7008b011786084c5c9908d175e0e1c9bb508d97860fb41828213172609e411c8c0501c24ddca17878d03de07a42d9818521194ffe9d187d8984f02cc4028e01184d4f0e1fd93fea6c70cb41be4c27860a084c39893b51dc250141fd942126c60e1c6138aef0efe0f649e15421860a08e42019378a80b0c0c5c04343863a0d0a8a2c58322894d5e182823908064012352c3ef26ad121e243809a8a0f141c352486787ea219c1b8536384262ddc5728b9b06064d8a88bd11704bd4f8635d86faa783006400580d6a6633f147e09038a08f1ac40ab83449c0320143be80b2980316c49f04805900a30045808b71079609d2600c80518022b3c1e5840904262d2439893c126623b82600c80507da084c17b8c0115b60f2c8234c01900a0bdc1f683c7208d20167008b0116e2084c5c983d1100a0bec07387850eda02e46004e0184263804a108b489c03203c5af9405159e3804430855716d5501605993f387ba0c4492653f182ae2bea9f7c1571c5d4fb61e9870890c350ac4309248a7830fbc7f5510587b244129d7c38d275a3372882c86510da50bc882536387a23d2c9df9331a85e1f62983c30305f62d7a96bc3a1063650f2950c03901ad495e2ee8684a3bb0634857513f86560dfa874cfc51f820d9c94380e121d137560ad8dd4a1f316cc5ea50e98cd60bb2863c40526c518d631a85f89f670e9c1bf4717a4b24c1c96b470b84720e12357c3b70e2d02ce10980b315b60f4c560830127821abc57283f30e163ecc9f884110fae4ab47e2909f15f93ece05993c124d61c2a48dc64f04cd1c2e9fb8b0127821abc572821315b60c2c1ff94228d5f2b04357911b16011abe18085b507f61aaca028fc51f8207b438881850d7a4a9a355c40304720c2c355879310d61c4494386bd0cd64a82355c30b07f616d41b381ed01c20614166d331180909d6913913e845b101436c822b8e561c8a059c0b320e2431c59183f307b208ac1168b2b27da4fcc208422d81660c2c83890c71646498c115c21316320c741f98b411be62cf41158fc5184e4db492b93ef0ab22ce2115c3d90efe2012059d071218e2c3c1098b1907b24ebc059944121f102ce17d840101ce084c58c8b23063a0fcc48f891b07b21cac7d982eb23ba1e343c887811f9a0e8c3dd880b03b209cc13a82cd0166052c116822b0e821c2c35786ab100d431e83890c721d20fb4204821316320f64181841122361f64398942f1dc143a61f6840904262c6407f91d308120f6418c84110fb250bc75e50c7a0e22caca218b2b061608e486383fd0e561b6487450c784262c648639436a787202c08193c2a88741c495e93aea80f0fcc3e08fc506da07a49d9c22901c20b8a998c3b718654af620286d90e564af2863d3b32662501c18584032866431aa20cb23070e2caaa17c3d9285d50fe1958c32a1f34fb4a03841321f2)))) (q (q (q (ReplayFast.packedGroup 6 0x934664825719ce167463286ff0dfa1f2c61782bd00b2330c11780870c3e0d6c2a88d4a8f97096c126825708ae339c2198cdb1fb233f466487010b360f042c8858903fa133c6a2862b057e08c43e5836320fe352a3e5c6151a81167602e87cb06c243bc693822f1a2e351222bccdb20ea3f6412b824d18b6115c2ce91290c4e30d462e8c19189631b41b190fb0462318415f84cf18d5312e1c1909b18c130d6313918d21d634141c1909b19ed16761268c7488af093412b8cdb18b6312c41587e108ae187c313859d2999115e126825719b6316c7ec86ff0dfa32dc6679129226a0d6c61a84570c7f18fc2a8c5510dc9115e83a8fd921de44d41ad86ff0dfa115c3728639213634b222bc53308ae321261accdb1fb243bc61a8c231a02133c8ad8cf6986b336c7ec90ef20ea021c61a8d55099e426c6984ccf996e093466d9075199e11546604ccf849a095c66d8c5b189620ac3f0859d0c76333a2cec3bb076a09348ac837d08661c0437f81fd21ee17e465e861919a200d461f854b0b39456621987010b360f042c8858903fa456483f4cb7996e0e0c12694ca996f093465b94cb990a018463a4ccf8d12333a8acc615199532de12683bb076a0df49774c5b9fb20ed41dd8cb719ae442c62d915906fa33c41b190fb19be4bbe2a581c70355456683a87010b360f042c8858903fa426c66f8cef886641fc30a8ce899b7095c126825b105245646738cb70c4e455c67786490bfe43b466d51599052095c126825b1896323287bc7010dfe07f4218861b0bf1345e15e84cf185d312e01e87010dfe07f462584331a2e186c2fc863b0d121a346a692ef1a79345e21987010dfe07f487b85f90c3e18ec8ac86891a2d43de30a861919f6189c6654cfba2ae353a625c3bf076a312ca6594cd19f60adc17190f70d1a131c66250f7a2ae090c69786f51a6533eea6690f719ee32e43468cfb098e214461154cd8c4a189c66050f78e021bf487b86390d0943de8ab94cd21ee355c6acc6f51ab143de1b191c10bfe43dc68454cd9982531c65e54cb807a186c24b844a9897312c3448d2c98971a246a694c71a2e312c3468d3c8a7f174429f54c989c64b1aa63c5ff08d24352a62c3df03bd116602f853708b1153e19f854ea8730edca1c42cf87d60be4208839b059d530e33a9026a9830fb42d7905e8cff1bf433f54bf8b5e4b1a3edc7db297b1fe42e3422b880208aa3ccc79923351c3e33a870e9f6b0fbc2d88fb5277d20b62d785c9105a1c42996c3df2659301e2d68c06a81b004ca0654bb87b6528420f4ca3878e0bfc65154b983120fcca3954b78b46079aa5acc3b21fe07b2a59ccdd21fe30428eec31d23b94c7e17f931ea80f0f3417f9227263d4f9e17f840c8e43101c39050b184da42c46875255a4921ac492a53e587f607c29d6c3f3280d31461f18c50842300cc108467b81f24f9a283c32f0a0d0a0633d82808f4301843d04c0f87f6303a5fdd3e517f54a961e692a4a59716d4965538187964eb2305c60b270131361f58c4ca04316b481085c6a963152c6ed54af935a25e46f989b4a95b15dc2b28462a75b4eb40ed419d82c60672a55d1451fc1519e0739466a9530fb460854a780e24332a52c2c106cd4c8e5a68b611be62d72815c0e72645376e03984629ba740ac2e44d5d8c8617e2085c5af0efe1e047e2881703de042c2e44d5b9bb6356c6ae810d1ba551de8d382649bef37dca3b8d5d022637fa7b6cf6308d63db2803d0070891528e2ee8462980f301c2e454a1875e0e941a8549f8032002c06c549d8d7214c2a4dc14102f5523e0fe948ea93316442cd84d0a2a70f8c8a954979b1a20247585495a5e61052a49c75106cd52461e581daa91f080415653bf879a4efa9a6c0551a3105161f192f3269a05120cec5050339523665f878910be418230bd041088e1ce430b8354a917182c3078350808b0114224522387ea488c1b8548995e202e451d523187de48c2a43d01d04c952161fe83ff2039401e0259006981716b460554838dea0d52022c3e302e601140ef548187c64d341a9835103fa4bcaa3fc3cd25c151f60c29472a8f70fdca39452d83fa14b2a3ac1fd28e90676193819ca8f316bc14a81eaa8ef37dc083810b1b190026004800701f946461f09190a8eb07fc12f51858c2646126adc1070206356aa0cd41928ea378c0808d8ca8eb04140848d5aa05740ac0f654199bfe374c0878d5c9bef37dca0c8ec2a8e716bc14a81eca2cb1bf41929164a00f0f840228049200d51c6a388de3021a3632a38c1110226356aa37c4630bd214228fccffb23f20f0aa36c2c1057a3ada918c3cd246151ae1fb83f3169951a62d783ed109d519e1fb92ea828b079c011858502894b362d783ed2599517e03e84eb08f940e67e08fc504f20c242019038a8b31694658542d8626024c09584c70269505e87f909e8303004c003818085870fdc16154078b66065c0f852c3997e3fd498f525381264b0a38ac5b51f8a3f043db81ed0e2a0b2c0c29252a6b30e94391471781861c5a83bc3f7182140668f090770b7e06bc0598a1724e228bc511840128ce27dc80c8a0905ea09b41e883f1063a1f3c93a877f10a650b2983d1691a1d398633a8e60a0ef41dc21142c39f8a1f043e781e905860db291dc6750b6a0c741fa82f5289209b4432878d0f721c540f6836b0595) (ReplayFast.packedGroup 6 0xf643d0c5af29911e7e256859c8e6b1a9c0a3931a8c6b0f6431a93bb112918d639a863507b217c42f1865f29921c2464789b110a621743a78cbf122a1e7c4da87590ba63c623cfcfc126ea30b449d903912f11d6637e85b91fdd1cd631a89ad0aba26c4320c5c70c7f4e8c40b46358b6626b42ae85af1361187e2ea8c9d0c3d18a61ec94be8c3f17542e685d1193e3fba30cc0ad0b3b4d2c90d459780a200ac0dc80828aa3194c92b865e89b30f647fb921a88af166c864445580b644ba150c055225d08de41490750c4a31a210fc055005206ec04141c580c220720a6cc8508e22f82089cd271a22119c69b40858f5608da01ac3bf076a0eec22b81c5049e092c01a8465010a190c41390f7029a087c5fb8475022634da10fc465104e190c1df83b5077611dc239811317e9053623288270c860efc1da83bb17da344423c8d0d022740eca588549029900d601a8084810301440dc8596806b07f40e285d90c2a092c67481fd038a176430a80351a72115434484bf1a9900d604081c50496093c0fe80350c32176430f8d26810b02046424035810207140fe80350c361764642403588aa16742a881c5049618a430a821f043a33fc6898ce91a9e33ec089882b105e1f843ab82a1006a2424042850b189e1364633462988aa02040e2824b03fa176430fc68d19bd176638086ff086635722cec081038a092c380859b078216442c481fd0b3a1a343118cdf19de33c22cec081038a092c12786ff19ce349c6a0868b086618549878d448aa302040e284570e021bfc0fe8bf10866190c2ce408188ae020438092fb17f10de62a683788103020422ac1c5049e3232040c1c504961c0437f80810862186c849870108aa1a2432f8d4c88ab1c0432f8ce8820f1a343438cec810311c402a81c50496154422a8cd719e6340c2ec821b042a531c016882f0eae020407f810d020e302485c8c2288ab015468c84548bb3186437f86bb0a16531c80782a088ab154468d8455036606ec0dc8c4518be14a43cf44558aa2346c238862500aa11543f68759010633640148c0d1a2631141a687de86f31bfc37e864106f21b922a8c4710c4a015431442a18bfe11dc88141c58542071464644d983664302150c64b03fa183c11a82590542306438086ff21ee17e426c86f91a6513661da83bb09b211ac378837d0aa2193c4bc83630df233522a8ccd319e20efc1da864f18ba0b946aa82bf1275136637c8d1e8543071422b8bf70df22ffa11ac7010dfe10cc31a41c588ae19141338be70542115c3228267038a015468c8234838b0a8422b864504ce071411ac8091a25071622b864504ce17fc23b81c50fc220ac8e084d8838b154460c861f038a11dc2ff91030a1608d43ab882f0c9247042ec8cd10f42153c61f42358aa2306430f81c508ee2f7439a823519a200d461f423588ee17fc37f86fd00a608d42cb835b037618fc6244bdd8bfe11dc881850b0aa2306430f81c5027a1e8402982350b2e0d6c0d98c850a964a5a3d0c13d008e1c042cd83c10b2216240fe8cc119a610cc423907f0aee08740bf41c588ee17fc1da83bb0d7a188c1be8649105620a43f08fd9214233046688073006a30fc2a5813d038a06b230fc4770bfe1c0437f86190c3e188c324882b10521f847ec91032142142c35d82150cce332a30fc61908ee17fc380859b0dfe0f042c8858903fa1e8421985f920fe187c324882b105e1f843ab91030e6a142c1a686ba8f431bac698473599a6315402981bb0b2d13664048cca854313645ee847100aa0a8439a8cd10dea335239ad0f70c3e18a639a915685432f7426c90f708ae1914133855117fa18e437590f70c3e0eb41dd862906a631cc1508471185e353a314c47121ee187c09e81c50a4e469c2478c351a7a34fc31485fd185601ac3d04c3588e2456c41491570d0e354a5fec4d917ba11c487b861f18322ff46ac8d57185f45748ab4bfd88e2444a5eec4570c8a2f9c13344d988ae19141338bdd08ae19141338c19101234a430d84310e02166c1e085910b1207f483f8f1721ee18ec6a684390d0e2ff469c847f234e30d42928c4f09b2353a60ccc2f19e643dc60c864b19f93186013810f010130be65c8c2f19ee318467e845717d2014c68c4c6188ae2fa46178cf708d632e412c8cd718ca18cc6304c6599ae32e462e8c61a2f6340262ec7010dfa1a14121c2b7048530be38086ff03fa10cc60c8cfd0c1e18d260cc4570c8a099c4048cfe8aa315444048c9097fb331465e92d119812026380880897cf115c5eec70117f2202615093e28b3b17e430a8bf88b2f11dc8d6455188ae099c32581fd07760ed41bd845704ce183c37887010dfe16442cb90f70bf210cc2a986f70df2193c2a8859d17ce34cc5ee846b18be33cc68d853710112f765f48bdd06c614dc4bf4be797fa34c42358d1c8b3b2f9c660846b197915462c885970866154c1dd83b506f61bf44bc89ad136a1b146828cd306c231b222bc55108ae119412b83ad076a1bf460c859d0f9630bc6998c5b8baa312e20d8730985f11a46404c198aa2095c60c8c2e986b186c6544c2f99121a3463c4c198aa2095c25f8c790d1232523e5c7cb08da11cc68447cb9a4611a4686459d807a186c225455184b6323222bc25b08ae16742a88d268b3b115c12d8cdb049a456c664455188ae096c66d8fd919fa)) (q (ReplayFast.packedGroup 6 0x32a43f04c6d9952003c2e7801718da15b404d4ca98b9e234c0a38ca912d605440ab88fd137e16948a889a1071a10dc21885a50a6217c42f194590cce1bdc7bc4ca998da025c4d8814700b623f41f18cad137e10ec0ef85f10bc610c406886671dd131fe21884370b4a5272636cc5f028e31fc45085cf11a632a44df815712d60f8c63681df0be2178c06886671b2131ae4df815718d532a60a38437086216942988ca918db173c4698147086210dc0dd8c6d137e1694298856d13621bdc21984311ed931b62e788d3037632dc65c85cf11a6142c0dd8433086226c47b686f918da3da265cc5cf11a606ec2198431196e26c437b8f6c996f193c76b4c7f81fe173c4698c7f0b9e234c0a38021002e10c421b85a50ada155c29889b10dee01f46d481b7035235f2654c6f71b1d31fe4df81570fc131b64df850f1db931ae6a1896a98cb0f6c9194c1f8126072a490c325080a307a2e7c921012615dc4d88433086231947718d8908e2173a632c577136215bc4df850f18ca1bd46174c699da6361c2388ed698cf11ac6c74c65886610c46c98c651ded248649081c70fc215bc4df8577136215944e485e30bea0ccc35d86b1086610c47318eeb1dee11a429b8f0d0de23c7a490c565139215bc4df84fb0aee26c445089211342051c2f185f50862072c0c283ed0b661f8410981ed0f1e1d2c29d86bb0d62364c632c46b1dd524864908c5f80b623f2490c1470be2178c32f94c5015a322c4df84310aee26c421d84e11f1212dc27b87f701a2216c830892098bb0f4c7f9924898ab3fd40ec4c4f879a4daa622c32507fa0dea617c4331df630bc2348f10987f405c2e54c3581c207aa615c8ab031623da611c8171f9a4922141c21504720a0a606c405271d2fd627285c8929b16b492749258d0a485248acfc11f9a4a1c3e348738be2178c21a84370cbe323c6a8859e8123005c00780908eb307342d18758907b02ec6f247c7a0c224923cdc5a300b623ba359c0e7129918d602d88ea8c5b0ec4155461fa7e640ca2e7cc2f1dcd14d604383630f8e0e3a286c43b132511663168458845716fc115449b886610c45fa41dd8b5e0fcc6e941ad8dea17c42f181dd035a0dce32f8f1483bb1be4213850d13622f7440b8fcd24921c0c3849061072e0f344c7837303ba126a286c5f10bc610c40e2c43b0389126e2f885e308621cac32f8ee91bca10ec2568915136a1df4a61893a835b1be435881ad06e717c42f1843306e6143c7118e271c52199c1f281df0552348470d43738be2178c21881c4835b17c42f18431035a071632f8ee8835b142c010800f0aee05fc0ee856108ca1ab437a86f90dde109c2f885eb0bc617d428681c513920dcc42990612406197c0d64373884e15844e486ef0be2178c219865f1dea3c5c6f285350935071637c85af0a1a171c40a87af0952173a0d6c4330042005c77a8f171e123b640e285371d6a397c0d683731999173e2f885e30cbe10cc2188ee91dea3bfc7848499269a3642213c05b25fe187c31a8571084e23bc2d186b3086632142e746b3884e1d642f885eb086610d421b85b70b3e5264269868505c2317463a4635884e4bfc21a8437193e15c447785a30b6e167a213c433084d016e219863500b6109e21386b30c52320c2338bfe8d6710cc6428469185e3232314c5cf18462ffa213c43119023bbc63f85ce80b730ac314879b0d6610c42198ee30c6a30ac6178ee708e23624772842710e620f43f0812902423afc6fd805b013a024c4698c35181a388401792e8981b18d421886b308663b8c6158c2f1dce11c46c4883d0fc23b94094809312d61e6c05681d3261614a46064c358f521e7489491b51d5a093474d483d8d6610c42198ee30c6a30bc77384711b12074c1998861137e30d441e8e20986b008400781c902f120f60a8856f11a51e6e359843108663b8c31a8c2b185e3b9c2388d891dca119400b880b1bbe1e043c48125102e217c88c85cb228e38843f0833f1da11ace31a86b308d230bc2f885e30cbe3c22359c63508ca10cc6158ef1185e3bcc77d84771b1610cc37786f51df23b4c77b86970c4617fc0e984330d663a7412b824d1d823abc3cd8433002e003c88c90731c46211472c479b886604940908de1232637f2359c4330042003c01b833d23361e6c41e91210d66459c7114c2f886630bc37c8efa985f30bc23586f91b2e1bc437b8f231e423b8412d82551d4e3aec9d2803721f63f6c8cd4c2f88621be47774c2b8c6a308c37c8433086230ac771846d1dcd30ae23384731de5308e21984311dde119c77d4c1988ee36ea606c5f10bd6178c2fa921b10ba1d3c61d8cbf028e480c1f0821526ca3fc2604d3b918752fd67b88f6908d23dea4a0c92d0e56427c175894090130be4831479fa44a486a31ac80917ea30243cf863503a6303460c8e250aee4c2a60cc9bf02a615dc4694c0d97ea302440489bf10c21f84279863498131e7c5ffc61f190e32242e78f06901318d42b3880897fb0c946234bf786260854157480997ea20243cf86350be2178c279865f1dfd2fd631f879f0b5e17225f8c4311dc91e7e31a83d90f3e1f7c2b085710aee15b44e488d3137e13ec5f845cf8ba6173c7f74bf1a722054c3c187ff0a252fb640b8bdc97cf0f6c2104bdd8b5e171a484c3ef081d20269de88a08fc32284109896a8fbf) (ReplayFast.packedGroup 6 0x16c27088ef09a615cc2b3855b01c222ac4798c2b035223dc6758e570b6613ec8b5878c85c31ca42eb42df87da4c7a0dfc941037d02565ff809485b70c4469d424384f217c42f183dd060e197c1584095835a08b4030c5eb0be21a1445b8433086a01842db84d305c20b6c07b8095002e003c2ba85710136090c2738bfe8487225427089be812b024400b800f012a11942ba809b04be00d431440958df215c43cd887280c322dc03086f9035a138c7834061835a138c0304085812a04ca030c8bf0be2178c32f85eb0d0a22dc15b84331f521cc437786f505be090c79c8fa31f263dcc318806121360d8c04287ec84870adc21984312186090c7c08f971ed63cdc2ff83632382422c11842df8bd617c434283ff035a178c32f88b70cd610cc01084350bea0b8416b82df09a6115c2c985a90b8621dc1ee82ad078608545ef83308487090c2188f3f1e663cd479e85ff0d2e153c7188d1908a6015402f85331b3632ec73548bf835a17c42f1865f09d222fc45b8bf1116e17c42f1865f08663e5423485f10bc6197c45b8fa0917f22dc37c8fa8916f130c45b85d10baa21ca45bc8b70bd617c434281ad09ba19ac2e5877d10ed22de0d684dd0b96205c7e68815098622dc99e89a6916f10cc21a92ca8e2f0f5438b48b380b6240a43bc815122a205a3a8c035077e0eb418382ac8c6b0f7c80445a787be106a298c427059f08b40d64283a67e205a116cc6b0042005c11688fd050614c40d38cd7059e169c46242cf8b7e16bc21984350ea21e447e287bb0fae205443b84d309a2038407b866b116618d44bb82cf125922ce4ad82cf125118d61c48ccb078e509a2d3c8bf116e233c1c383c7288a427a298c531257d150ea548fc725c114c647e85c118d6008400b854303521b64202822d086610c437c837f0772169c29885788b4f1bf42df8fef0b4a18d22a1c6d90aae158447e8437086616f42a981850be2178c32f854309ba172c40a8fc51f5e31fa2a1c433086a134c0709478850731ac37e85c10042005c21a828307560f8c45989210352155c2d38542916731ac14183e31166008400b81a719ae25e466848b380b622aa141cc6b11fa22cc141897919a50a0e2f88021002e007420286d91242414c19281a90aae1bd41a9835126260a0c8b2497998d608b42198021002e10c40d38cd7128216fc37c897f12f2396472b84691cb925fe2198435086213cc24e84d30236375c72b84ad1cb525e6a5c8978916723f46358021002e22cc62f8405080e069c4bf8cd7886610dc66b48b398d623f4459840519a632dc6654cd78b7a1b5c2a94cd3996e2312459cc6b05de008400b82eb0352248447e81af19a6231446788bf1166427c66acfc720c5334e1758c6b0042005c0d4892119a325047334ccba97225da62fc2eb035e005c63580210352248447e897f92fe250401080170352399a4bfc021002e06a446288cf117e22cc0cb82f91ced25060c4818b12fd1d46832875107da25da47ec01718d60084395840105d606a439581af257a10041758c6b18be25041f988fc98bf233c45f81971ccd25062d7872b08020bac14a8750911720542e3487789ba17123a8d065182225fa116cc6b0b5e317c2df8ccb045a2504668887711161d44832494199961cac62f85af0ea22502668cc5f109f16bc07383f7109d332e62f8cc518d6008400b801d1122231466592bf035e069c4bb80fd126a0624667c0e71bd5332e62f8cc51122519c49a8cc98dde449262fc4dd18bd33161e694be99870f2ca604cbd879a53024a0c401257e06bc4a04c2f886230bc7774c6b98d6159465e8c6d0c6b016c31a88f719830f3465c4cbd8be2178c32f85770ade272465b8c7e997316aca644cb78b5e32a63a4933c98ff10c44c7899308763ba24e4c401139131b639591e091c3016c4704c6b8aee170427b8c5f8b7e10cc00b8435003a420c26849bf886610c44df8dc308d2274e2388db093931cac92f49bf886610c47c08c191f2526c61c58e5483834e440a981c093431fdc40d49878ea252a24b5d05b081d2526431881691fb0fdc49648a187ee52ca3f0c23904c10dce3588e2a835b17c42f585e30bea016c47e81ad079a0f4c1eb89a10fc2480c06883150cbe460a0d6c5f10bd6178c45081ad0cbe1c2478c88530e56274c1b9830f1292234e34286751e250dce7e0805b11fa0f7c219843513a649344c38c2d139207162dd92ca835b26840d681c50ade234c1c692271142016c47e85f10bd6178c2fa841305fe516490141c5866617c42f185f5137e1aec3588372835b2284384896b1362234c4d0805b11fa217c3ee8c4f130e06b462889be835b25ac42f87dd134226c44698c4f130e0c9402d88fd038a25ac4d089b111a6313c4c3805b11fa17c42f1865f217e005c49090cd0dfa07342de9067035a3fba0e2c3e3038a17c42f183530cbe1bd472549b180b623f40e285f10bc605ac61086611c51228645087e1066607142f885e30042003c32f84e71c523bfc27b85770ada05fa2e7c1891c25126e13682f51a55071662f81c50b9e234c24d85a5137e055c3f08c6d0c8a10cc218853189e64b920e2c49b0b4a26fc2f885e3086207144d8449b8b9e234c0a38c6b028e45444d08c6d0c8a173c4698431086e14c42b68c7f0dea26c44b5838d093531b62e788d31952055c63689be9953))) (q (q (ReplayFast.packedGroup 6 0x1d6403a86450e021bf42c885d50ad211ec08991af2102184c0834591875a0ed420d8c9f0dfa1cc2298c5310eb11526642846d1911134e64f875900ea166c2c884d305ae48ba269cc9f09a6152464f875900ea52622a4c3ad076a1bf462d44d38eb208e464f807522f2327c2cd83ad0b220ed437e8c5b09a501d61d683b50dfa0eec3218827296215241bf901d00ea0b5c2ae8c4a886300fc22440758c8a1bd41dd88270a920ed432194b106fe407403a81ff0bb222443228035077e0ed437e94ad0aba221413482e901ee026c01c8430912300d41df83b50dfa1874a56855d110a09a4174803f01ee026a442c30b0e611d7e4299060807704f40e1803b0ebd14c632285308feb410c83647cba0021c423e3c387284d17c62f88c7c8eb3327c37c8c8c8d670e2c9e145f1867a325a19fc0350be23294659833f187917c6629833d068231022b3c1b71506065c5444531806a09a2286d4490fb113ae01a86010bfa32ca268c8050fb1044e3e5811288f7339c671846d19bd115e64a86891919041e17781071a7110d614285de8867179432f4431806a0efc1d6912280cb00ec03281c30135109e1f683cb03b61e04085934e86630e342a142cd860613bc82f42ad801e0ac415680a1207908b61db83a9069d06b600780cd2069024672a8d87036a387a02dc00f0c2a4c3a010c00b21c50076774850f1e29003e21381ad001e31ac00e8815084e2f740d6401d801e007421381ad00423f044a686bd1f8a3ebc0c2856507de16bc389805b012252bc33a893b23120a244af82ef078e4172048c577001d0186344847a80b7109c0484021801e15dc0108427035a003c2b785f1102e3f34459845718421f1a010c00f136a15944e68427035a00741f69473032e263496680e1030a229427586b3197a0bbc166401d801e15dc00e8531134e003c1fd8575035a15bc2b28999086610c460594730a6e143477140178ffe1fd2007c56700b61704010801d002e003c2188759118a23ac44881cd045a269c2d685f1102a205c7e28fc11f9a018444285890b4a264c92492a912b6243c19885610136263c286807d09ee36c2198c01d134e266461689771fd2343c49a406180c210cc21a84dd06621342442c759045a00742f888151f82269c2d6805b11d607342e092a91a1e1cc44878935110a327c9fd4885803a269c0308999185a4d5c4bb43318b760cc23acc663004208b445283cd06061992331c3cd0beb405461245f180c210cc21a85c70b9616a426e84d08bd7458c40b45e384f20c241744243878e090a198c01d118a269c2ad899884870e3420741c58dba4a9a010c427035a08b40108091803a1cc461740218ace0074010898f003a08b44d383fb00c210cc27984d501c24baa010c22d086610d42d78091119226d401084dd18c6261c40a81c51359008646480610866008400b843509a213542dd80f7035226b449d818b1cc102460308433012213cc85a4091845a17040488cb104850246219806109e6135407b80e10b5e0242121c5f10bc6199c00e90be837f0f2c484401d837e007418a8427035a018429885af0bd622ac2fa824285bb038433142438eb2024645988e11f860d9a00ec243084e06b404884e3037e005c00e833101fa0b744424243837e005c007801d01ae0cc412180fc910b303c4524331884e06b404884e3037e0184219843520b2136c44285bf07ee530c4524091916e06fc1838091066122de29888bf0beb109c0d684e30a6216bc0e683310b92205440b8fc11f9a4fb42fa87030d4e17c42f1865f037e233c5eb45f5884e22dc0d64331837e0f7403085f10bc600842fa83ff060e09e432f875107864d5c601833091b7197c78c48cf862206fa45fc427035a13bc459861f11c10b7603081bf115609e482c830707fe07341ee80210bea1bf489283c305ba0cc497e8c02916f24a44b788af8b5a343a30fc3f9298517ae0df83dd201206fc2f580170c3d22ae1ff8307200921ce75c8f1b058e381a3acc0e100c22384331d46d272d18c606882aa8af306240ee45298b5a2fd20dfc05b037e109c0d68529045a240a294c427035a06fc46d866309ba1e6a21bc3d5272106fe0df831706160f7c45585f10bd6178c2fa858a837f109c0df83df10e610cc0108017086e493429481a70c6215e489d85528c6316ec2bc452987be198c29484f3115514a60df88730cc6008400b800f003a1d64a62817f230e305a0dfc3df039a18c42d28fef116e454465686632026049c00785e3044e051c21381ad0b5221cc33184dd0042005c2dd81a90b92205440c8fc50e7e14a4457924d037d22be95488ae916f16941ef801d238d156e1fd8c10837f156c4a081bf1cc60cf472748ab80c210cc00e9393238d21ce4398663084e22562bb84f690ef0fe48584873862e018443983ff20120ea49324873a3c21be404983170bd6178c00b800f04d2099c11391b120651fb61ef924c8cc717c42f186631dfe109c27181ac8f3716b49544759801e007408e80d88c6317c42f18667006a10cc2188d29195e344c6a886f90dea350467f8d4f067a3482314c46d08f236ba2b9d00120c1159e21381ac8ab741944a9450d8a1a263a2a7c3db22ed115e4b7924913890b3e3588e4c812b45a4943406180c202541674453895a379204ac09509ba01842198021002e10d421887590b72) (ReplayFast.packedGroup 6 0x1e8c4a781a7031208c49b68e1503d2102c4b682bd035e249a3d1c3ed0f45243e35885e50bee142c35d8e4c921322d443088a691fb054c0ab88e291a707f4469815711fa388c2358e2091fb35a46b38d6308d235b437b8d65067a35c2469c88711c601f4a0a47a7834244523d1c1ff064644544b68185283914be1f484d88727217c3ee824285fb1bcc177930c846308c41c48387118508c645a838b12ad082e006801f040607f41a8834f0d7205ea08ac0ff0be6179400680150036082c1c986a7022a17c406a86611bc9045617e87a30a5e01dc105890b03fe080c1bd818506fa080408a8301046203841768683044625b2118d1cb06ce07ac4b685b30dc6258a08ac203124e08c413683f705e60454973876885fb1e8c297807707261a9c10581fd07fa101420194a112ae25b4118892712160bf48e590c48f470e4c10580ff001a07f400d80d91bb20cf46ee452f81fe07f40ff825f04ca080c3d18319080614ba3d1c1ff04060ff4297c6f106f90e4e07f81ff03fa14bc1fe84030f461e9c1c980ff11a523ce006801b01b1234e0ff800d0dd641cc1c047a781fe14bc1fe84030c9e0c6498647a38632097a297c39303fe080c375837c872717cc2f288f28463039c493422f921622b40a888d68417082c107c5f30bca198476c420ba62e02ec0ff820311fa07fc46981fd041602649c4420b83fe3ad405d81ff0406080448484030416038417686830446248a105c20301760d6c46980150bda1b7423189091866061415b89170b6606cc0fe81eb1f8a1f5c10590fb046208bc74e862700023bcc82686e91ded082e2f2800d06b61e8c3d3903f20920e4c4878031041e082c8cd8ee91c523c54297844c921f07f4637840318e23fec1e2820307da088c2088ea724c2248a484c0ff120e1b7c481c0e71c05234e05d80ff001a005445688d30136244403e8d9091a702ec0ff820311a623f61be83e7080a100c491937b120d234e05d88fd1206241c2f985ed0db2234c49149038616193c98648fd8d7a22b40ff890d071a0c0c4858c0d0dba248c7da891691ef3a8c1458ec691e7198478a40b7914e02dc456408f811e085c12f48ef817602e456148eb80d601cc82548e191c235ec73d81bb1c2d23864708d6b037238d2470c1b7036a369a467c2e9071e0b8a464c213147d2316008800701ad213642681ec917f0c9492848b78afe144a459c3eb05e24b0a455c18b28e50b862dc82e0914b0bc442a4891900a205a0c1c6bd030521be00c80130be120c62d687492491016e13c82e31ff2016c15540f984f2032c07c9280904716e439684010e45203634190288feb0f2c62a81be8fd303dc92947c99f8a3eba3bcc0ad0f0d1c7e2de871e8eef0fbc3acc3c7275d1b860c586e08db719f433b820c85370a6c15383c28dab466c34b879710821b32340c36506c23cb22b3ce7506c639a21bcc33b0acd003e0508041001d0d7e2f383250bd217741bc43238db230a20ccc04f10dd04267828e070212365209cc13906be0c8c3bc819882bf214c42e8fc50e9e07bc61d815f101519fe27d85ab0a7518162d78dd28107020c41886048c87047485c400f801e3f4a2fcc00f292917c600794808bb3003c8c84145801e05122cdc00f23f1164600792f2883b003c20e4549801e4f7a29ac00f0d0114c6007914a89d7003c86844d3801e1b52241c00f225511ee007867e88af003c8b943bd801e0ef2225c00f26c10eee0078bfa876b003c3f4438f801e4c3a1bcc00f20890cfe00786da8543003c91c4271801e428a106c00f0bf1008e007802283ef189c0298601005607dc89a820d01060e248bf91c0841b180487a41f78c4e180489e41138b7a2f8a083c03f0906112a043c109211101d664f86ef010e041c3ac80750c8a327c01a826107760ed41be8035075a1bf437a835109d6044c2ea873118ea31c463e8c9b192e131c20481f70c4e17c41b18697192a0e3c4a88b790cda1f8c3e4411398ea1bd41dd83b506fa31f464b8549191201bc23c8be1023e4bbc88c8c59108a30e2043c75900ea191464f803504c21bd43778035010e102463a8c7118fa307464d85f100b214d2043c2ef0dea13ac01a83bb075a0d441da86ef06fa1bf463a8c7118fa307464d8c9703ee189c2f8805906c61a5c0438b7312a22de43d193bf207e1f8c3ec919b041a09c43d980311019041e03a8759193e041c01a8c7518e231f460e860100b2207408941078eb201d43228035020e0992089c6ef1935041e3ac80750c8a00d4130806300ee03843ac8075006a0eb437e83bb05de047c88c834f020e31d46388c7d1872189c836833b207e2e2c5bd882b22ae48c2083c03507760eb41a782ef0b1231c463e841518720cec56b8a1d0622208c58a407580ea1d64322810708ae31e2083c4d30e021bf48d7407584a2044c0838c9f0eb201d437a833f08f60de4150447b806a0eec1d6834f039631645438be1036a30e2150c035054233dc6558d2f1a6231243fa8604854313ac01a90d5105620a481f907505422f945f4906d17b5044e64f8035075a0eec1288113029b1bd41a84113993e1d6426981130dea01d401a8c8518e232042f88d20822701d41da83bb0092149c22685dd02264144009813d20661bbc1bf4113806a06cc6428c710eee2f82083cc9f0eb201d408382510299041e29884d3193e)) (q (ReplayFast.packedGroup 6 0xbf4208428b8386239c1f485f30bca07fc101828b070e238c666837b0cc23d0a1bdc5f30bca0d8c3308f1685170f347fb870683870f3420481ff0f4e23d41bd88f90516070a1bdc3ed28fa07fc101837b219e101446e88ff189a4cf2145c1ff0f4e23d410181fd003a0f840b8834f06a223c40a386a72589070e2d983ed079a070c47c905d041f0bbc02e41c383fe102400e8c0d11fe4cf44298fc10e221af44948d0f11b9017606a85e5001a00540fe820f0366245498694750c9e1a0402e833302e211340e1911906a9070e0ff81fd0de61ba47978f251e963d7c7a783630c0e00dc8cb405d81aa083c48a930d0d0201743768ece80bb03541078915261a1a04a3a81ff00ba070c1c083ad022a222202ec20f122a4c34a3a88fd01aa1a040d981c700b908be3798ece841f226c107800d003e07f400d88c702f223f47538ecf1c5e08bc14580dd1bd123f637c930c91a71bcc98648c7841e17cc2f286611d8e082c1d280d503fe080492582ce917723dc6f2420f801a005400d820f261a17c437988ada62e3c6243bc5f3261a4be476c420f90ee083c4568897a67a217c3ee82de841f0e34107487792164c5c17f8ec687270e4c1ce904690770c7482347f583fe080c3bbc40506f919a67888ecf0d1a3c1a19dc36727d64a1a05bc33b016e232a19dc8fd0cd2258202ecf4b03fe07f473b8f2f1e4a38cc02e8361067600cc835904d1ebe1ba47ae46818d020c0c17f887e8d03223c180890c846308c44a78973071a22ea2e7c7a11339159e2d7850987ae5322167c2cf120e0bfc49842cf85ea0be448640d5840607f406a83a5059e0d4441d930c875b0eb428485671cdd14261b586811e550eb67a486811ce90b3e28482cf01aa0ffc1fe840107ce02941d6930d0b6a193c2e782f512160f4c333d1f71a1d173e06a83ff120e251449b850f87ae13a49634509859e03541ff83fd08020f9c2f985ed014a1a1498686450c9e0eb428789450a1224da1d6c96d075a248a287d30d0cea3d6c3798f588a1313a490e43738b5e40aa167c42301aa0dcc1ff84010b5e0b3c491890b120e0f4c98342cf8be6179433085ed01aa42ac1b983ff08020b3c4b692c1124d0b3e1eb85af01aa0ffc1fe840107ce1ac41d682cf127a25ec18e8876875b0f5c4c4894b063a4184136907a859f17cc2f286610bda035485583ff07fa0b3c960892a859f16bc06a83ff059e41844298fc1185a155c49f4373814a03541ff83fd080224744e78983128a48ec4b342cf863a0f4c43b40d581aa0eb420d42b3a02e202a06ac0251ff651d41ef83db0be607fc006820103fa006c986842305661bcc97c80d502363b1c76c8ea31d6a3c541718e03067a0af449342b38be64be40fe8de51db2108c75188f70de6242c19e8f1481fb080410183dd004a0f0a05bc8b502b6229a052c01d01ae029400e85750bca003400a801f0bee03f41ef81790ad215c435d809b0a12113428780b700fa0dca05bc00d0036035400f8179116a21d445380b71baa232a07ec575001a007c2b482cf02fe4882052c0fd243e029207ec01d07ba03f42f985e5040207f4a0d865f05650b3e00f8575001a05e400e872f0bca00542fb81fd0ad215742b886bb0a12113404d850f059e01f46c188b4859f00743978575110e1fd443a40fd803a035e39791e0803b15d400e85691186255c2f2800d003e17dc35d817f01fa264200ec5750be61794006801f0bee07f416785a3003a15a435d817f082a0f943338e291d460d0478a401d859e035c2ba8887243e15a42f985e5001a007c2fb86bb02fe25842278667003a38a2167c0d70aea1794006801f0bee05e42b486bb12120dcc2e788e312c2054c16745cf8b9e055c334c15111e1173e00a801f1c561ac43bb87290646069c2e7897a86e7221c43c889702a20dca287c1fd1b1235843348d930a1e2582284c00d003e05fc2f285f70d76231c4ae89a901fb055c1b940d781ae03fc2ba800d002a15c437c809b0a59035e07f80d7014b16dc2d1855d039a15d4006801f0bee15a40bf881f0a1210541d683e5014a167a06bc0ff01ae007c2ba800d02f217b42f280150bee15a42ae85710d762424231809b089a03f447e88d31c561ac44ae40fd93221ddc4b040d78aea03fc0068015003625bc2b8809b01ae50640d780fc92df15d42dc85690bca17dc37e801f001a03fc2f98201002a07f400d84f1035e197c06b809b0dbe356c18c82b3074a0eac17587250a1212ec2e8859e921315d448488ca92bf4fb44ab495b9d4e3b84205c33b0815254e3c08fcd285e510a487c3cd0606243c9ad495187da3faa488c387122125362f985e512830f9449dc65f291d04560ff81fd022a3b3c75e8ea91d2e1bcc3768ecb25ee3b3249ac3ed125b0bbc994492983fe080c86d491785de2456049947492234e8ca14490f87da4bc244dc1ff001a00540fe911726191fd644d887929660fec1f988a3064622223bbc8f10eee2702198c3c706611e8e1f7839387264922205c33d26350b3e0ff8909059e1ca4205886112ae25b41f685b50fea52d411881850316253c88a89628817238c47488ff24920f1c1c683ed0d6248c49e1940705f2214c47388d720722372167c9090bca17dc28586bb003e00340bc840b059e238a205c1ff002a007c487895707964e841f6877f0f023f143ec94a912c6) (q (ReplayFast.packedGroup 6 0x329c4138e650b2e339401980ff021212e429f84f6809b3b7c0148ecd12163c3c71686250c4e188477c8eb91e3612041258ca7104e094416b8ea51cca14cc6ca901d20da01440da813706b60132119c90b1e1e08a4029847108f23be478284bf09261e5c7ec847f0465124e71682111e3e166478b447f898221ca22ad133043d066629291a6805300a4703890b1e1e041e3468f050d122372019c47909823c12014c90b1e1e041c0148d95092623fa014c10708ca00a4752890b1e1e38b401981990eaa3c5c81f861303ea0a1480588f0820f00a4752890b1e1e041c6ca804f1e2e450c6f391c50d1a1a242388f051e3612fc77c4107807e241a014c90b1e1e38b430d847f005e00a46f38d95049a3ae489487a90fd6041c77c84551e0a124c884447f88fe3654126847f1b2a242c7878eb922521ea43f581071df2115478284932081041e30d810688ff242c7878e2d121241043a98ef908fe23fa3a9d04108ca47243a99075009e44ba488d0411d49021e237808692171be4791490983763b7a483d0e11e2d23fe3468f0491fb3c3c47ac4bf11e31a2478d48e78d121a3478d84bf1e09238e25f8f1a91bb131c78d4435886a3c5a01dce2d007620aa46dc6d3065a0dfa46bc5272309235618482791809232e99f878c8d5f1014357429b806a0a6a438c473183121be1d794388fcb0e248ee4433880610ca1dec2f507791e26005886e8ea30ff4829445588da115238ac5b527c90d761d8835c86471ca4191468587f21c5219cc3cf06710e761f887e485930e74164460b873a4b5a2a4c4030a9113ae2dd84ea8bf320fc803454d87c617e2219c30d24250efe3049410877b0f5c9974045995a01121bdc6090c150dbe1f9836e86bb0efc1de42b988021cac17540b792d6171a00fc685016e007a107c4e503b905c610082030dfa10041e140b785de083a00fc01f0d0a08040fe82ef0866523c1578fb9078a0f9405b817110e2223a0b8c2ef06f502de0bc80ad038602dc1f59381015a07fc0fe880b0efe1e2442f9147066e0cf43e782b91d2902de00e81c3128a235c05b892a803f1a14177801f02e20d74219837b83fa080431888e9055e3ee4056880b0f12217c4af435d83fe003410081fd05de10cca4782af074a0f9485382e282e305c4342420f87ba0d720b8c87508661d4200fc68502e20dec0e9801f081208040fe82ef243621743a7880b015a0aac1f0817919ba083a1bdc5f30bca0bbc4a081c2803f08040fe82ef0c62070c1e588cb05de07f41008631081207fc00a801f04060dec1188929219e15340d4417182e21a1244ec407078505c648b88d502bf00740b883ad02be235c181889d016e222246bc3cb12212356177894c886717cc21948cba7fe4b82318c3e50c610a2e14592e08d0b0bbc06a8684918f0d9c16092868e3b0f3417c91308e3317cc2f288da85b30b6478e83a50e32105c1ae80d48e330b640ff8eb7074a1c7420384050e323c6c46383631db5231e1f389731256230e17c93288e3b1cc405281fd0406053216cc3a5040607f436f82d90e361cc40a680a48dbf17cc2f6840121511a1602e890c85b30e942f985e505b222d41aec5f30bca24ea16cc5f30bda0b6434284050e3a07fc46186df1c120d7444480e71255230e2f985e5062622d63308f18914f0f241e588d69137118c26a42dd85ba4e5c70282bf1be921e64748957001a007ca1588c281fb03f406a410587960fb42d78cc3082204147e4487587fe0c1c07e487186060bec49847f587de0fac4a547a78b721c923bbc9310cea268a376c8dd0cea23fa374c67521b9082e0e188e882f3057c4ab40b78386057c006801f016e06cc1c6815102f2387a05bc1ff040602dc36c8776816f02dc105856f11a9082e0af81c307da16bc1e59227220a1c4c1e5840f082250bc40b868b0b9107ce36c87f482bf02dc00e81c312ce0f2c5f986e90a163ec490d887103fe07cc4298fc5041606cc3d3896307da16bc0f78faf00ae06440af420b90a63f1442f88b5041606dc7d746e98812253c1f4852f046221d499440b783861ba43768879016e3ec43c08bec90f30f2c1f685af0fb6104443ac2ef0606245444346ed90c21bb446583ed0eb11bb643081ff0dda50bc1c3881712f61e9c60a89b68ddb0f2c97083cb03fa254c3ec46e9803a070c4b388611375181e1f59406875b0f84303420f860621d2105c3cb02f71f74970401d841e102400e87290b7215d40bd9359041505ee006801f03fa15d42b4817b0dd60d52107c409003a070c10783ed280e0eb4303420f8386102400e81fd0c0e0f8437486a706aa051c61d87810fb2083c9df46e98812007430383e1041e48c2303c20303fa14b61a88735069d0eb61f0892285171f5c7e28fc10675070e0b88409051600740e1820f06f70f84105428b879a1e8447c41c3879a515c45381ff04060e2c10588e7074a0df460686bd0dba23fc7da88f482e305c40e188790de2024c29641c38606070c47383e9265105c60e188e707d20f340fe828b02e2238c1c3922905de2454181887886bb4e9479142fd803a1cc2145c8f10386239c1f4820303fa0a2c35386b111c60d441f0940711ad0a2e14581c311ce0fa41e6870710a6217c3ee82fd081e070c47383e9079a17cc2f281ff12a221e448a830d0626237446b866104da0d747a242fd87d2) (ReplayFast.packedGroup 6 0x23a40848285003e0eb443c40a5921a198447b859c803b057c00e88e902be042448a80a5075a07da0afc109122a082c0af899d111e16bc117c4ef02f318fc2e4415f821207fc0fe8261122a080c02e815f1d2e3af41178ecb199a0cf40bc42b58b4248420e1c1c3056a0fb408480d507e625ca15ac10901aa07cc1f684188387070c15a840b08330fec4d1440b856a070c1f981f312e50ad608483e71ffd070e1f38109050a007c63c81090386102414285ed0bca17dc10181fd003e4e8c74b8c770fb21764209840b02f1087e27194c2829b042410081fd2222035200ec0a525360072084c71902120c5c0848313043e053449a890d07ae1ca42e7414d840607f417e83e3029908de15a81de843f0424189810908aa106400e8731043e08da20cc10905de10d4186841888ab042417785c10e62087c22a88a70cc9115622a88e8843f03dc10f4455921a1c5c49844539dfe114c7744435921a030c474441992622434136841787ae436211bc5f30bda17942fb899d2406251445988f884670f5c9009060843f07fc1008407275507de00e88e9121a41c444740819f823f142da808103d907d627792a8821f4094924410d830a4e7a084c10f021204349de81c2821b043c08681f50211043e087810d021217cc2f685e50bee07341f2865f03ee32447fd82d9043e101c2c589031261087e182877683ef043c1f281cd05de0f340fb821f0fea429210fc3cd0dfa3fec1f390a483ef0c1408741f5a77a23a20ccc4070f4d043e456810f039a043418c810905de066444286fd080e3fec1e28935121a26742778fd10cd645044ca81c78b564aa20ccc10f001a005400d80a50dea17c2087c10d0212043c00e8198821f043c0ccc90d20e223a2087c2ef038641c448e84ef1985043608683dd083222b2086c10d0be6179432f8c91191e3fea086c5e50be6105c18888b482130bbc08492d9111d04260848419082e17cc2f685e506160c444418661191e05c47fd8925114504262f985ed0bca07fc2fb810907b6107c36f83fd08020ffc44488a30b16220c33a8f471c223dfc38783d7062221fa084c5f30bca07f444383d306160c44441866110fe09b48308f7d1e52214c19a83f70f9d041e479927c810f3f147e093f9010348ac388405f879a1aca029c23b27e101368ab9043233500ee09b80570e6500de02b809d2299009e4858f0f004e3bb401b84771b2a11cc78284691df212fc78d803b1d4a095c026403b9dbe00dc0138eed12163c3c2398f0508d23be401d84771b2a017c0e381c91cca38b483687971fb2463475c825100a63b3202fcedf006e11940138eed12163c3c2398f0508d23be401d84771b2a01a40298ecd04a204a475c9119013638b4005906d0f2e3f648c693091cc9014e4858f0f004e3bb401b84731e0a11a447a8ef8809b1a247664037804e3bb402f8ecd006e3c142568f1722c2379a01bc04d090a009c77680371b2a242c0298f0e80bf242c78786891e361a3478284c712163c3c026868d1e0a121477c8625004e3bb401b8d95005a46e47034053a69a3be2026c04d1e0a009c776890b1e1e12b46f38f170d1a4584766404d9dbe009c77680371b2a242c7878053105220bc11b8fd91df21d5c0408e65097e1304703804f009a152c4134053804e3bb44858f0f0bfe43543248ef90077242c787862111c500de4858f0f00a63be431280371d72009c776824d1d4a3b7c02f94c70e8600ea02fce6500be242c78780271a323bb2029c0531d9a242c78788ff00a63b3448588fc80a708cc01bc0371d4a095c76680531df2021c4288e06810f242c78780371d4a095c0838ecc80a700dc75282571d9a242c4738f0e806f242c78780371056014a01bc0271dda00dc4858f0f207e10d40fa4053804e45f4776404d9d723c6c4399194806711ac10f40298f32165a013c033004e125c6ca40278052009c24a8f0e804f00cc24780291e0a009c29391b31d49009e0138eb9009a3be4312802b010e381c03681090331009e313803308ca00a476f802703ee3b34752810d00a6379c14f8bef1e3e455c414907508ca426c2408ef8821b189c0198465021e00a2029c05308ca31842478f04804f013477c86250066119422a8de7004e043484444558052235c78b410f8eae1d1c41791571e3d04260268ef90c4a00cc23281091e360b5c1258ea50056123c78280871c0e115407f810f217a379a22ac02b25b90426019848f021106663468ecc809b1204019d1a1005300cc77c8455009a39940cc8edf00523b344858f0f1c5a11fc78f91b7108a08cc6ca447f88aa00cc77c8edf12163c3c71690ed0a4a36548d38471043e33e4752445580663be476f890b1e1e38b423284971b2a015422a404d809a06664858f0f0c0217f475281991e3d01360198ef91dbe242c7878e2d08fe3a94836879d0eae013478f90ed1b2a11c410f404d9dbe242c7878e2d08fe3a94836903f105600cc77c804d00523b348db91571b2a11b401f907302523c1223fc0331df23b7c0148ecd12163c3c71691b704ae3652019c48100662442084c6871e0900ce2408edf00523b344858f0f1c5a00cc6ca803f21da3c7c0848e65108a08ce1288eb8821341cca5881290c763c143438f1a8067013476f890b1e1e00cc75c823303ed00ce76f8e2d00ee242c787906d0f3a1d5c2408c991936)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x16043ca87af0fae0f2c1f781bf0902102c1b38411128e0d9407082ef17be2612281c017086a16d44e8448182da005c225899f079610d44e883ef085e10b43d787ad0b021f5c435879508225294389444b802e10d44e885b502da10bc216844b0f5a214c4358d0f20061202225c017086a112c4e844eb861a4b5222ec503241d10d600b8435133e0fb427585b308ba271a275c16d085a10bc3d7848390a6486a21ac0170e56100493c84348903247c3be894688bb005c4cf932905f24ab44a3444b885e10b424041e787ca03440f344358e564062040c0810fad10ae1e987a0885349248428516883b0f4c2fa4419879a0fbc2d682cc876b48b4924435f84da00520b6c3b506be05b21d6c3d329910d7e2d683ac84831a9c632416d876a0d7c0b68017138e10a4215824111a215644de848312d2084c0ce889f184249f42ef81ad1dd23bd422e86168483005c12089690906155c4de4241883a005c1f182130aae1b4444f89bd0832267c1f7838b280e261448f86dd064a0c4c0688ff117ee4cdc32b90f10482007220cc01724fe251c1fc85b5083206dc21a441d802e16d420e844b133d10762da8429085e10b4275841d298913ae00b814709d626f429384291da113ae2da8435885e10b48c58429085e144a1dac16d002e0ed421a82ed138e0ae44cf4435802e13ac4e3843509c215844d744eb89c610d2256c38b1a49124e83082f11fc50ed600b82ed13a10d7e00b88fb05db16bc1d6416d82da005c24988fa82db0bb41af816d015a10a4217842d0b660ed2249c5ab075911fe0cd819f03590d7e17685b3085210bc216835f24fa107605683b486bf16cc1d68017137a25a4214842f085a1ac41af408184720202176c2ed002e23442d5841c88ab1a9c919441d802e23441d6c42f085a441a176c5b309d50b6639880b2802f0b6424984ad075a0bb420e89010b4647448a880ad028e10a4217842d002d107629883ad0802497c1d684ad05b20bb422a86b12532239216cc493075a0bb42ae82d91396100494c928f12ca0f748ce891885b30eb424982d90b6610740cb898b07fa061429891cd074e11fc1bf44938b6a12b424945318e5e0eb2256c3ad0e5e13742ae857109c226ac29a89b30a6215742b889ab0b62168c4768575095914d62ae857109c226ac16cc3ad10461af42d982d88a63175c2d483ad05da10a42178575095a14d48a881470a2614c43fd453589d622a2256c3ad05da12b416c841d07fa473435e81851f6512b6214842f085a1f4416c87ff0d8a144c0a988bc88ff1af416c43ad875a14d44d2855d132e16c4176842f085a1dcc24184ad05b211fc4328959030a1af44ba8d0f231224ca29ac55d075a265c2d9841d032e0c8c4ba4531885e10b42d887ae85db15a417644eb8316107216cc42f08560b62176c575119a157417689c313720c8c4be818d0b661072269c72d270912d62e685a322a2073437e90570976146a176c57505d912c62d1901e85db15742b489b9119a16c41fd82ed182112b62d8841c892f0c548d840178962005c2894493885210bc21687bc883b10bc215841c890710a421792490d62421a16cc2d90a7112062da87ae888f112422380072945112e217842d253e51fa1d6c3ad089610d222ac429085e10b425780170a2110d6214842d0869112e22583ed0ae21384240921f280e244a225c57108aa2404225887b25b20be417f88df247e2362240c4e109ce224a23fc42f085a16c48fa8c2c88ab0fb4a03842f085a4a9499485b506060be423f8429085a115223fc939112626cc91f891288ab13843cf4435879a10d2225c3cd085210b42738435a44a1c2220ec2d9100614ea20cc42f085a16043ca81ec85db1e3c3a582ec88174fe40f683ed13490ed63d787f109690eb62da842f085a4a921afd1f30fa10bb6217842b031614ea169c23908062f7c16982ec85330a6406c433f880608e417283b704450cf65e98b0110c22e4a17ecfc51f82231a16cc42d085e1dca167d24924aa21742bd94bc855b01bc41242a1860a301211ac64b042a3ee41bd8a1304fa1ad400e423187924f9a106cc3f1885082e4648b8883cb0f940f24203875e3ff2100c201040629640ad8aa4840705440ab8af284032b5c54381531709003e329940e801b003400741ff801a1b6a0fec00d06bd07de00682ac835b00340d641f3801a08d20e1c00d0a990516006814482e300342c8415f801a10720a6c00d0a9104560068534821300342984107801a13aa07ec00d09a503560068482814b0034225405d801a0ed2011c00d067d007e00682a0803b0034106401b801a008a00ac3f91fad00360848201003a07f407e86310be6179433081091d8e007405280d5021208040fe80fd0c6217cc2f281ff001a098c33082cf080e007c17188f702363792006c05d003a035407e8107021208040fe8631014a003400a801b0de621dc0f985f10461041e084820103fa03f431888ac81fb04244a680a5021217cc2f286610d023b1a02ec01d014a04240ff81fd122a09844a68681020e017408a888e81ab00740528109040607f438c82fd07c6234c1a840a58212253406a401d8212007406a814d07ba0a14056802502e2007c63c80fd10ea0b642ce86ec803b082c00e81c3079602949ff8410814b042400f828500b90076474801d021217cc2f281fd014a) (ReplayFast.packedGroup 6 0xc9e02f832700be139c12086250a7215bc2bb83fb101e2da427b8b6d277a20c443e852d159a2d1c070866b295514e629c8bd48c4b272439580b3277a1886a338acc82d305a406994c4864f0c9c5df46138e5e47ba2ffc6ff20a90906120803ba5b6017a00bc017007500de00b80368bef005c39d4005802e00122f9c0170e89179600b88068bb7005c3f14597802e176a2c5c0170e8115ce00b87368a9b4834994866b07ce1c9225ac82705cd09062a68241153e017c31a8572848315341208a9f14fa017c25a8a5b05f6139c05c8580896b12d407385cf155d15362c585970a9a17922f6c301157d1796120805f0be617b42f28afe8be7017c55f85df01b620f22f6c80f159a0ffc18382792662214c38483d3013e2b622f2d0570e5a06bc3358acd01ce16a22e7c6750b53139c17d8fd10d260e6c1cb8fd48b2f162c02f93bd15d9162e2c582412522165c02f459986221fb22cbc4b507be1cbc8e681ab1cce06245a9880f1759162e120805f0b1615c42738bb300fa15a45d98bb908763b9441f8449007e37122c5c4f10ad22ecc5dc843b0b1616468dd873903c1162e2ea8eee8b03039c08b87690ed63f143f991fb205515ee0fa90610afa216c3fb926c8157129c0554573a77a296a2a6d3bd00bd15262d6822e8a63081430e436f8b92205c3c0861f159a33745a3424180be09042988aad177e084c1f68b8f05b215245b682430fae1f04892911b0d7a0dbc5d54549955a084c5c7838d079a0fb417b92288a63017c2d784270a6114d61c5918e8a63017c12085310a6a16bc54f84ef0b9220547e2906522362e6229dc5af03e914d602f85af084e017c12085310b5e2f0454f84ef03ea1724594881504f20c147e2933126da100c5cc453180be16bc193842787da0f341664327a8ce2d72082c427020a040c08894688483017c120853105370a6c1ff8213171e0f4c5ea853504f20c1c1934535967a41c431a8afc8a63017c5b6880f17aa017c14dc72b01650906120926b0b5e017c120829b155e13bc0fa8c0f14d90a6e120877d05350cb62778c0e853716bc02f829b03ea2cfa14dc5af00be07d418585308483017c14d85af0a7609040e683df065a13bc2a485c9102a205c7e28fcd2992419438183d316a61a9c5a391b1064a4c0c8b2432da8ce017a120c53b0b5e519c56684ef07b2172440a88171f8a1e047e6906503b233748a38b53028e09045a3429b8b5e14e429d8529102a3f147e090c527f214d438881850d7a53242c783d3168d016e7fc82ab00b60cb414d45498b5e519c0fa8b0c8a77519c53e4539a8ce2dba1cec3d7073914d6862936d16a514c62d684ef0b9220547e2936d05122c821cec26d073914b62d6925a896b47ac2d181cd0dfa16e482b8823223e12ec25a927b0b3d145e2c794a70ea1140e17c8fe30e1112061ef920688bb1e343c783a30f8a514207ec5bf0e461b3c07e444b87c20854192852c886b0fbc17c8fb71a1d0e3e3ec8808843f0fe410f405f886a16bc524805f071e28dc38e844a871f0e3c700805e886b017c22e8a49090210d451b84d388021cb492f4481871e017c4fa8481146e0fb438e8a15090607bc070892d1019120e9d1878c8903017c1c783dd09a5117622e8ca9146d117602f89c90c8227d2225ca15085f1ca40d7438f940e0e3c44b8a36871f281c02f838f0ace29221c7c72d27e90886178906280bf017c50a8a4b251621947e6822127da2882110ca4b00be285433a90dd251621947e6886b243627d443687dd101228dc0c287f910d21eec11085b507f61c24631839b14920b2c94d822913ca31140c48a2c86d315cc945433b87f63f147e083690f9d0bf61928c47085d08861108a2100be285452582fd0653214c9f6422180be285411082f5140d08861f082ef00be2854525928b05f219d44328a3721ba08549d189f5236228b40c489e502d64d247de405f94960884177805f140e0f5c17f8a3707fe1aac5168193a7ae1d7a02fca4b04420bbc0c98a2107a60ca451b942100be0e1c516432984f20ffc193d3311a0d064e04f8a37079a0bbc19381cd014a28b4359819313c90c9e4fa8327146e0f2c17784831f8a3f0419d8239145a4cd490d432793ea0ffc17783d909064f5c1448a2c8443292c11083271442515451b4327864e2924397830b1d9d0c9e1108a2107a617d45254221949608841938a49253627941948a37277e0f3435987d7145a100c19291d486534a6c4f285b5013e281c1eb870910a63f347e2842f20ca28b2193ca4b064e4d1c51b43278b6a027c2848a068443292c4fa8221291a281a13bc94918c5088600b82b707f6226404f8a37079610443eb87d91f8a1e049fc836710163ec405f8137006d027e183918680bf0fb402f84d913e9017e17f8a0705de0adca108a2d013e28840c9805f13c9064e1f28215240a09e41108ff102d60d541a783af064e0ca43089379071e0eea04fc5b507da0f1c18e86a525c2213433687d703263f143e78367013e03b43b28276886b10d4510929b13ca0c8c3948a2d035606241c58e7c886b0f341918a2d070e4b843ec8fcd249215a4521442f8f1a219438893d927f110b639791cc88170f3417c8fd0835b06b4a3142ed87964daa0dfc45d0039005e176801682db1ae46664017802e112c4cf8503086a27440b6842d085e1eb4435924f0d7a)) (q (ReplayFast.packedGroup 6 0x2a427185c109ee133c3d0458d801a0c443d540a986220f7485b8745015114162c68505203a148c308849909a91846291901d0b82512a282c58d0cb2003418884990a0a184232cc00d062214142e084f70c23138c6ff8ec31daa3ac415e8a0f06c218422c6c5610b76003418883dd0b8213dc271841b190e10043d594852096163432c84d48f571be4133461183ba283a296c52d1cf90d5e3088356814f029c85e82aa8f531824a1847a78b7a431a3d0cec31dfa1e7e3448f008f3b08b47f847539016294232cc659235d1d161df91268e871d143a146c9a1964e4a282c00d0efa1b242b285610a0a1d4a3ccc1b91ac11d4e2e084f709c61d4c761916f274e51c23cac06d00c6099a3c4c6a70e051dde2ee916c8ee73d447d086891f491d968ed82ae8eab085490c8ff08ea737dc83488c527291d469e68747877e45b23a2c5cb102a3f142d7906516860b3c5a8474394f629cc4188a808d73185435c82b08d9314140068423001a1b2428283dd08360ebc37a8ccc8c2b0ac430a82aa8d931b2439dc50508460032282c311001913fe27f85048e6f09140d291148dbf0eb454646c98aae1b22055c27b01551b262b284ef0a0a16bc2e488151f8a16ec00683dd0b820c4420d83b107ce1b7c43e81ed01c206142a9846108b613dc04d8df68aa71bbc2a946b9801e197a352caf12912202a0bdc17b1e2101fe508821f14750036006856100fd00368af92ad001911665cb843b1729003665b800d08b21f7c4f745858cd6517222cccb709de00342d785c9102a3f141b993bd1591068619286dd080606848cc83532816037a14fc6d123fa07fa138c37315a105ee2348efa81071934a1e403f807e438203fc5c109c64ea2032c06500fe11a4633407f9de611dc6c540659dc63b9c2388d8880a301fc4f989e302a2287a018c6fd04f22272006c557001900b63c4939b04e217c2006c00d02f61c342e085330dae4ab4013856109ee138c72d8f070dea1be47818efd1daa1a5c31183650d92212c42487ab0fd6442c22c8eb11de2118480e840511b60dfc0af832b0432081c74f8de300621b52006c56102f60034956802d030a1704032854b09ee138c39c8ef11b1a3b942e5846b102a1f24519402d8ac2170401683e509ee23ac2a5805103bd00362ab800c805b0f9420a400d8aca05ec0168561255a0f942e0854b001a13dc0ef841511d6014685e904a801b00b40bd85610b8204f40328051001a081c27b84e300e237dc783829f0df20992028c13d0a96158495685c103ca13dc475904b206200242c2817e805b05ec95686d70b7a0f942e0856109ee00b427181df01a601442308207217a026c35c92931bee1be4195829f290d01463528552805b05ec36b85610b7a170427b84e30e721cdc0138e5b0d72363477286f50df200b40288f031dfa3b5423b80828e6f446423080630b1a154a2c2c4050dc60f940e6939b22ca466413d81a50346006a0bdc5850ac21cec39b8a3b148228941e684df0e8615644f4838d0b9605ec4104743944a291c2d7810e8e6f198c39b474187de205499988208e6f16b439d85610b0a28cc26f85c9102e3f342ab87368e7715842c2873b147629041e684df297d1cee33185610aae17e42c28a35146610ec2e087311ddd1cde51a9249143517e668a85f88e671bd41a9472d8dce0d4a1a4c03506911c666e1887113a63e02389c71315320e1c546471387160e345bc42cf82ae0b3a376c279060a1b7a041c1b901051b7e1f2907c834306848c4408b860a085404592b48db70f1c3e342078196081a2c2c5650b0a4b6c2d781cd154613942e48815102e3f147e6837320ca2d845ce80a50aae2e0c9248bbc8b0b106436d450587ca161428281e5082a034c0bf46db8aae159429488151f8a3f041b9836727f21c4494380e10d7a19ac36d84e50dbd1b6e29488151f824a1c33587110d7a3f149fc818506ce038440d87ef102e3f349f686da8dbf06142b281cd0b824e6c2b086df031244e4230809b0dda01f427b8d8c8ddb2d640528b948dbf29dc69a913901f211842c381c2890f01a424346db96fa2a1489c845b08a22dec21d945e8d73423478346a58b0a1052340c4df0b85198615582af0c124762310c389107509c613880aa8bdb19ac2d445cf87ca4cea29cc013000e05fa296c1b51c710a760238226848337a41518ece841310ec2e289a1096d081e069801a8223081c1048626821708e487441038806499a01dc661020600ec02f810b06022cf2081c29d00be00ec085811105de0ffc2d385ed24d6040c1808b3e82230bec1808b0c82170a7401d805f02160bec3be8b6c82170a7402f852d04820a7401d805f07ba0bbc3108103241214e2081c5af07f6042c40581110206524a120c29d00be09043be8b6d01ce173a120c29d0efa090402f8c8b09de16bc2e48815102e3f147e6902b16d24924381932b168d0a7601d805f06060a72332c5e1229100ee01d86618aea090214dc4e70b0100ee01d829a8c930f94a3240158cea00522e7c9c90b9e2f52312c3110b4d0c9e800924885370c9c14e805f0536017c296863509de16bc2e488171f9a486c31246278b161792312c1f5157d14b61ff830723de169c39585af045e0cb457f429d80be2efc2728241277a2bb42d794bf18c607d41e9881716522dfc7e6932b0e050a5e14b829d0785) (ReplayFast.packedGroup 6 0x3441848ff90cbe05d61f2827901a218520b3c2790c6105760ba8167026303bc079801a815316bc63188171f9a4cf405484e305e6057409880a905e600341f2827901a20c247fc86150b5e20547e2906509c6197c32991410aae2e745cb88151f8a04349fc845108b611045ca40a98b5e318c054800d102a3f140e2cfaf030a071202dc403039a0f9413c80d10612016c2f1444190361fbc40b87fd0fe6110223ec30d0472025c48d40c1818200da054c5af02620bcc00680a918c6205c7e684e30b5e0734954860508fa2cb41f19165221e1abc8a04605880607341f2827901a20c242ff8ff90c2a233c38480e1072e21f226fc3e504f203441848ff90c2a197c3299356815316bc179800d18c61b742d788151f8a40e49fc81850aae15848c480a909be11f695483ad162504c6179800d026216bc3238c630b5e205440b88211f8a1e043ee90651f5e061423e86050d320b7c55b46998dba4622323c5af18c616bc31f8509157104c6179800d255a16bc631830902621b7432341318b5e09e440a881710423f143c08fcd0fba419434c83ed1f5e090c23e8ad302620ebc1e693248d334e8c56f46478806205440b88211f8a40e43c087dd0c8e0fb47d78243030a11f48cc8adc8c8f4e8c578460587da090c16f8ab48b9709e421942f3801a18d417945bb81ee1faa179c00d061e1f7c15c85af05e6222c7e290650b760a242848ac28b77142455b42f38b5e0ae41ff8279013e0bcc2bfc3ad15b90bce2d79331111504c67e2933120ca2b9a06ec131026600e406e401584da0bcc00a457b997e030c9e3452989be1812230c3dd005b0c54926400d89c614a42bd8461005a018c00682b90f3514a6230802d00c6003429989fb14c2241415c8b110b5a14a4a648815102e0e5c7e28fcd180e409c2ab87030d2e19b43388b0b0d5a176c421936d0d991186016800d109e187c03182b9141616bc954437fa0c22c42055c45b021900b62b085af0b92205c7e6800d01560ae40168a8120c20eb43088b11092e2d2a016c5af0b92205400680ab057215fc1bf85570e8601140868461005a29e453d8a7508762204768402d8b5e4aa42e488151f8a0d9c07088170ffa1fcc8328647169e2c149e786a700590dfe2d785c9102e3f3440a8fc524360dfa2bfc5af0b92205400683fd23aa0e9c18b924c86ff2b1c9b68a5081570dfc2e588171f9a003415c83f710fa03843e386990c3e41840558315164a52e42bf40ab87b651ec0c285a7076202aca5c8a71028b03447f840ab964a16ec068939b015604ac35c806902891a662e588171f9a187c90d86988f8f187c3bac5af0dbe52e41d68b788eb70c5c8d8437f801a0c5c00683fd0dba51ec0c2837f074e493234ccae72972297a347c0890265165690d8a4e821b3f047e285bb25964fe438885950219191e9b68b508c4f23bc4fc80c314151846a5c8b568bd706dc2f545f38602351a0d6c00b03590e4e1c6839286970c0c308434986960d22282c3e1248500a60158028895f018c01d42a184f20a820fec40303f90b561f6884c801b138c006413982a252d2006ccc50019005e0788170801b04e400b8b610b5e29dc2e48815102e3f147e69065169a486c564800d27da2d12006d2a9160e003406883fb0b9220547e281ed030a205c7e68c070d7a409c335887d01c20c948cc82d507621c0c89c80f10d4e11842f841398e3a04e223ec3cb1f6206dc97041398c3e005c2d785c9102a3f1409c83f720ca07b45ce81850dba172440b8fcd0b821cc4a6483ad0e060f143e886a7064a1bec88a824f06a1110621d847d095e06d445b443f888210fc31341398a0a14cc09c457f8c3e29c2282c0170c3e2a8a00bccc5002d061e3ee880882730fb42d785c9102a3f140f688210fba205c7e6946901d632f41e6870728fe0aec3e98699066e04e209bc137006d005e00b8a770b5e172440a8fc520ca2d342d794c9075a0e5c5a281ed01d306144904017802e018c2d7884f0f8d005e00b83f70b5e21f42e480eb01d220547e281ed030a155c2b089210b5e16f4863866b08b2061c05485c910361d3440b8fcd0ffa1fcc1d687030d1e25545be86a90d5a191c21d8209095e15fc25085130b2e00bc2f94459875a2a1200bc3f70b5e14142e480eb01d220547e281ed002e05762d785c9102a3f1440b8fcd0fc64194062d0611639005e14285af0b92205c3fe87f3102a3f1407f815d20ca25c49d183ad15be2dcc0689153172e15845ca8459041212bc2bf8513005e005c3ad80c482bb16bc2e488170ffa1fcc4608a8f2746063c1d68a57150a03448a98a9d0ac22a6c21d8209095e15fc289802f02ba1dd400247eb89e64d523cdc9fb0f3628622bed2a920c215f48ef47e3a552299a3e8c61f17051f2618987548f8f4aa450047bd82a62df21a2c31d06891eb61e693068f430f244524493879a124a3a3c76526721d5239dc01f1fe11ade1ec93068cb34a5453b461185f60c04583458d8da21adc00e450590fa51a4a3544a580c60b3e2ef8efe81532ec41678b7a81370984133803d0135018e006877d00c5019e10a8d3b26de098403385f101961d52053c7010949018e39d800d06220f74926800d06220f74282806300da42dc3a3903280c71414006858d00c6029c24c845b0b7602a2053c00d0622141403183dd014e096c2dd85c109ee))) (q (q (ReplayFast.packedGroup 6 0x2bb202ac00d015203a41bf8225056600ec51385ab0b8e205440b881910421ff47e6873f0e121c0c1cc86a725be20040c685ab111a051c0bb81bd146a13ec33f8d0b0d52144c3d7877100aa1b1c25084a3087d0ace00680d106aa16ac2e388171f9a1c0c35387c8844b02a4074837f001a0894033800d247e0d542d585c7102e3f34159437fa76e019a074c0a900ce0034074835506fe52e4513437fa47e09c21aac4e30b0905b618a848081d3380403340a980ce1bf400680a901d2027c7f481cd02da089601d82f313dd05b637e8309270503a60548067001a05b41aa80e9041a089450840e996ba03a4a3d435582da02a400682830b56171c40b8fcd0af10ace90d822515910a0e3ef8aec838f171c3d2881682db104c054800d092e017a054c06702da02a40e382b30b56137c14142b3801a137c02f41c787ca0c1c0e3416d80ce0034159816c85070eb450d416d82da09c6138835482db0a0c16740a982da16ac2e388171f9a0acc054416d80ce00340b64355844a2d12169cfcd27d90b3e2158b7e85674af4033428384ee017a054d3ed015105b602f8bdd102e1e040b6827787ba0c540e3c72b22ed05b65768cdd16fd01e613f844080cf019c03c800d01fe09dc01d407980f2019c006816d07da22ac167416d82da01e4033800d0566071c13b832500be0fb4619847d030a14a45e541c7838e09dc1418b3e85670034033807902da09dc0e38b3f17220fb426882428507181c5b741c784ee017c2d783ed038e2e44106c0d1062608547f8822d04f605c4044823f246d071e3ed824282db01e4033800d02da071c13b8066838f0a0c57f416d82da09dc57f8bad071614ba0b6c1c704ee2bfc2718325041a05b45e841c7838e09de2d585c7102a3f14a5441c79722501457f40798b5a32a4033c00d04ee019c01d92cf05a628ec27285c510321cfc40b8fcd0f02205440085c10e621a9495493ed165a2e0c38186a71a922e740c6821506aa051c0bb81bd177a3fb403e86bd176e193c37d406784ee17041698067038e13942ef8eff1e3213dc37c8485091e12647848ef51dd201e46c841c780ce003401d85ab0a12282a033c00d038e00ec2d585c7102e206c7e6874d05660dfc04f859909ca184418882fb0e061a54353864500cd0dfe2cc87748567003401d827106fe2892138c5ab0759071e00683c909ca09c431382b315fe071c56142b380760acc60a42718792139425785ab0b8a205440b8fc50f02129404f863704e1129640b8781094915e619287891999129631b857e879300344fc82f300bd0dfe112809f14310b4e13b82d286df003401d42d3801a0b4c01d407980f2346213bc00d04ee12941b792cf07922f021b7c00d0c6a0dbc271837f044a18421bfc57917590dbe1ef845b06de16bc271857b0b86205c7e6837e8af7138c2d792a9167d129600684a50af6138c16985858af22e622bdc4a5001a0b4c27185ad07f620b4631861f10fa409c35e881516ba03843358fc527f2061438544a584ee16b42528c63102a3f1416984e30c3e16b4006863520ca2d4a252c3df001a0dbc22d82d3094914d618b87ec894b16b4271861f25522c3222dc3df00590bce31f8c1484ef00341798277082716bc1e4c5c7102e3f3445583970e1109de2d78bc115fe318c13b8815102e2cfc7e28781062a419466e8bad23622e42179c00d05a60bca1b7c30f24990bce2d7836f05e609dc2718c630c3e2ca440a8b5d1f8a40e48328b9886df16bc1b794b90c822b8a1b7c5af06de0c3c631828910290dbe1b7831509c6318c30f8817159a218c586436fa362138c1b743c18cd645121bfc22506fd0d26a468b2885e72bc457682d387f622aa167d4b917590a0ea468b3e844b0fdc4554209814a0f049c141758dba100c0e683e303fa0c9436891890e6e43f400e81a3029a4f4c112801b06a209fc1a440c187da14d205bc3cb0b5e0fb42e380b70bd651ca030c2ff00c102a690d8ad480c30f24961839f0af50036054800d09c6018c14182b900c1003605480610572138c00682828157293c16f8a56801b018491f800c80c302a4055806109c6018c1414061815616bc054806119522a8a030c4e301522f7440a8fc10e221af4943866b1f8a0d9c07093f910421f7440d87ef07f603fc05585af001a0adc0ba82d300c24c7c4608a8f031e155c2dd8a9d1536030410440619f824a1c3358a6714ca04342ab85bb110211445358a69082610ec0304175815202ac5ee88151f8a0d9c070800d1f824a1c335830905ce09e438886bd0b821cc422d80d102ce05d417985ef0aae093c7f893e0815716bc05485c1094a018c27185c90156205c40d89e914e21fcc3b6874d0b0902ae05484a500c616bc2e085c9102a02ac16744a58b5e12942718595255229c22cac5af094a003404f86de894b138c5ee8815001a205c7e683ff061e4cc413c85af0b4e4aa42ca42838b5e172414187e288b7205c7e682832436295a0e2c3cb0e8102a605492ad001902a627185af0152018c00685c9102a205c7e28fcd094a116c83085af20ca2c940e28b2c88b700342d785c9102e3f3483080630b5e17241ff88151f8a419459286dd0616116a252c5af0b9220542e080a9015612922c2c0bb060212cc08b8693093e1612055c0ab09ed116e11c92a706fa061461a886e8883100c84c42f387ca) (ReplayFast.packedGroup 6 0x18417f85df061a3b1a077d11b00c301848d480ef280e2c3a077c0612352230a030d2bf00c2177c00180ef0596181c56780f316910b2e5608b1901e705ac1f183250e6503be1e380030db2101407780f3161e0bfc98e8fd109c215dc5b240f380061b6478b8405263a0be41e380f31fa213842bb8b3281e70be41f683c704da03cc3dc883721a60b2c30586930d2203ac93a84e10c022072079c3c70f660e8c19a941281df0fb40778b0f268208c2077c3c70a05023e07980ef011e006a045c30904f2022a240c093061a04aa23ec4e126a510be2b9875c82df058c0b7801a8117022c39d43c9967a0e6699e83858f16427a030c0610e3a2c3a1bfc27b01e107ee59580c315dd07e60fc81fb0f9d018638b806116bd0dbe1ec809486b34e648304357a50a214a19cc3390fb10d2e0d58e76869303d43474347a55a44941ac86d90bbe0dd41868e7085a31b640af42ab8b6a4c1a14dc4030472008c9b14241a7fe51fa116c2151fe21d5439a822c83b31ac41a1419987d60e1c18e850d0f41042e3458f0a814f295c54e815b1509000e00180a70216177c537948d14ba0764763831713ce4a540cc41d985ea18d453f4199861629fa085c0a70006042c0ec89e70426139c54583d303322ac412082ef060e491453f424184262a2c9f688590f7e214c1ee924d152e0a6c056877b14fe0ffc120429b863a0f4c1ee81df265a051c55586b1068e081431685a6848309e499841d98216000c053831501a218d453f81991562169c2da83b1260e3fc41e98a8a8217000c0538a5d03322ac49de810a8333000c39580a7000602cc8f089e682170b4408540a78006029c0c7c5df0e5e3c6206bc30f0845029e39780d70c26063c26991d1015a06642d181cd07ba3c642a882a304823c74210868b0d1219d41fe8f071e2229d42788609233e37cc53c865f1dde00ec21d80a714f5066654089e905f60a6a0c7c18f0332294440789d483334ef4085418f831e297c52889d520ae039c2f6418fa77a486c4f488531f8a0c8c15c89dd213e017a085c5b507b2486c2ce930710a6217405f88b11f8a1d3c9fc8367016b04dc61d40ab87c20c4c10a8ff117ee1d941db8356800702ac00180b50696217c3ee880914fe446c4048a7f152e0fa436d92e3280e4ca454589e714de0bbc10a83e104f2059c155861914b902d605583230156000c05a83cd0e12217c3ee880910ba1d3c1e683ed05be1044177810b14ea29841a486db14a21d4c53981d9015a08540a3879c8217214c7e2810b14ca427c394910f14d9042e90f83cd10be1f74a3f885d0e9e214c7e2810b03b2051c20385b90e52443c0cc87230cf20174993818f10c20e1c2b48a92831f2a0c84f8a888217295484f8729221e296a018c1cd07ca00c205ac3cd0e12217c3ee880907da4b8c4ec80b50646277205ac8531f8a427c02f80b18e52443a001c0ab1542000c52b83232436214c7e28a8f213e11f2001d2410162299c19180028163277c217865880070f9454789df09ce10bc53b82fb01ce16042d480ad0cd619bc33994b7028e000c7e2909f17d62a7a001c0b1016a02b41f984e711821da441a885302321a5438493ed0e06000c2fe8399150a454c54e86a90bca162c27e818f03d21cf43c740ab8156042c5588aa307da4b8ca0389e9243e29c2085c36f070a2a840858a8f0aba0dfa085c9df101e29dc20183c914ce0c04830881110a609ac08543c993be203ca108a76870b0dbc1f783c925c60d544ee436f81560dbc550921f14ce41844298fc51f820e145478c2d08fb157454f4385a5164fe41b38711250e29dc0c280e10d7a19ac27a8571070a13542ae882686df02ac1f79407079a1c24429932905de0be41b7847d243e0d54532447d86aa2a5a1b7c289069329fc90f8a6081570d240558aa314be486ca4693bd10be29c44f487dd1012172c54040ab869202ac1b783c987de4b8ca03932913ae0be4a1089d8815702ac52b921b291a214c5338fc120724a2c53b40ab879a0fbc384932910a6217442f82ef05f21d3c3ee83c90156508452843c98b3a076405f8fc501fe0a2445893f9026e0d9a1a4c34907922a8c52f890f13d10f261e489dd277a29521e4c35506df277c9de8a56869303fc1b7834907920dfc5578a5f0827120c84f434986920dfc54a88b914aa2a3c99e859d10a6313405f8fc527f20d9c0c8803686ff37cc1aa8a9e86df0dbc1bf83c99532295454783fb24365234994859d189a299417780ad202229d21bfc3f306fe2a8c52f948d14e24ca42ce82ef05f202b48088a8086ff03fc2da83551182295c90d83d90b3a214c98380bf1f8a4fe41b3818f006d0dbe1a4836f14aa2a5c54188610aaa2a4a1b7c36f0aaa0d5454e8a8510c2295a1b7caa106ab0f341a9d33526790d2e99e8aa086932a8c52f83ed0e261362167c31717cd0ace1ef91f084e30e041be832b035106f6358944e80ab32dc02a40a9869630c2033c2f920b9015602a80ff08260dba02ac271037a0154033800d01520f8c16785ab0b8e205c7e682b3064a24846068071219a1e241a942cf8ace2ca2054c413015109c61bf81bc844b1af429e41bd844a16ac2e388171f9a01540de806704e2446c159d4b9018908960de800d059d03a607b80e8837b00340de841300bd06f6636806682ab055484440e9861a08e495740a98692)) (q (ReplayFast.packedGroup 6 0xa6027829b00521934129815f01e100a6189829b061a013c0d980290246049c177802b049603c420286d902aa04b42b0840c80570c4c14d830d009e00a4091812705de03c436c8f171db204c40aa86f51b223a8c7848f150056188c0264131a57e03c2014c02905361934129813102bf101436c936302bd04c602780f182623b62014c313009e00a40d982ef068d00a6027829b005204a407885bf1db204c421e80aa81e313cc0964029809e0a6c177802902aa0224128808d1db204c420286d921e20df419580f1003504c613d813117010556232804f0332055413885bf16562e0418f80ab079e4a0a138c38d1632181c5a441558332013c0d983a304f6155c0aa41999ef23dd423c8daa82ab2e045cd8621177500a60968097005104b65998b650c0e2ed2014c5610536013c13881990db23c5c202835b03661c3437a856d081a092c11f812d0052008486081a90a0e16fc16880ab0bf6133c0aa83210c464c1441488410d961a5c78a40299db2364472f8f1500523a8a190cdc9037639220aac0ff1ef238dc6d58f6f0642188c0aa440d84ca0e041be8c73065612741cdc073035106660cc8561085d09c602781b30536110c206808904a20e6c20286d920ce09c21cdc1b307361b5c37d90ed1dfe3c242398ee8881b110c14d92bf08ca013c0d983a302261b5c37d848504ca4adc5f790e5081a2382242d1790259110e02781b305364afc0cc8561073510f625f8f091b2211c477a442f83660dd40d58e5e881b13840cc43a386ea06ac7458e8f08f235fa1cdc37503563a4a1aacb5f068b09b4119432196322d242498b80863f13845da419996662e245d18b6503322ed214dc3130bbd0a1609e909484f70e2c1c68b7684e7067c0cd801e833b0f54946416385ea46fa0a5c29b003904c61c48b9a81db103442a83ef16e1030e2da90f880cb13849e7406199ea09ec0b7404f80c2019400180c30e12214c7e085b5012a4c1c3358b5f01ee013c2f18403173630b49c6404f80ca01842da800301864c1c38680950e12214c7e087110cda19c4335885b0fee1cc42ef8b5f01ee383c4cd80ff01260c340ce848124a637441738bb5015a13740278239096612dc5cd84a3087a1b0407687670b2d030e1e983d907ae2e045778c2116550196030800300ca09cc04580b5011e0a141aa814b02c502d61f2864901a2077c24081610261019603080030b6a09cc06180b501260192165c31302560dfc147c0f5003509ce38693f682c70d54572408b8116058c28240b58f5a2b3a032c5b507de03fc0328943267a1674429885d017e3f143a793f9016a07ba0edc5b507f2065c3628c0110ce21a41d091fe810b137427080e1010a2ed2002d0490009075618e83872379067607b84f324a505661478695040a44b20a5c2b701fe26045bb80f7029602b4240414b8b6a0f2c1f781db0efe1e143c08fc51f821fdc3ec93f903de4a1c20880570ce219b434584b70966128c07687610ec61dbc3e78321063e176c22185f681df067404540eb8cea0be47ad40658b6a0fbc33a82f9086a4a2c1cd83cb078e21a456d87bb287648da030c00300c22f0c1658065247e16fc1898093079203ac07992371a76197c80e864b068903ae001806105960c4c0498bc3247e01945cd8b5f17020e8c9f6938d07a6266c07f80ef015a0344577831d07ee214c42e8fc50f9e1d3c9d6827303aa03ac15d814b02b210bc6cf43c98c9a086413443a38b7e48fc032809306262e6c1df865f0bce15945df80ef0552097c80e8345a06603d400740ef87a604ac07093ad0ade1e345dd8fcd248d019620285bf0db202aca1680ef015a2bbc90d885b0fee15dc5da856f00c90b2e5e182cb068733240d742cb96be0b2c5cd83f1165609b41eb870910a6216c3da9259015a07ec93e91e717010b2e5958b5f04da0bd41eb840507ee16fc36c80ab0cd61c2442982af8f6e076630587ce80cb11f45dd40618006019403040f38626024c079406580ca076418483cd0e12217c3ee885d0e9e21643df808f175e0abc58094910db602b41168b92855f0c241e694591842059c5e98b93040a1ac41c38342811f0c2411c93b5011e0a820ecc3cd0e12217c3ee880916e1030e1f280930c9203440ef837f02c2006c07a83130255019691f806481571014a1140658186076417c83cd0e1221743a78065055e2b3c61d880b01563b62157cb5528b20f9461080d116d6516c1a28b4880cb024c18984050db203bc567880b1e3202b42bb82af025604d45b284c10ade1be48d9806483b30c4c76340f3846a34ea077ccb101a2160ca16872681870fb418983cd0e12216442e87bf0e9e03bc17c80c3077e197c13e80f3159e30ec40584d90157051c05680ab28b503ce5aa83cd28b230843188b6b28b62d2410281d88187024c18984050db2030c567880b015a04ac09a84c7098a1c9a077c3cd0e12216c3a68093062603bc1df865f0bce194c32a80f30552097c819901d0b7e03d426d40f3825604d426e86950c8a099c3ca903281df0f34384885b0e9a024c18984050db216fc393866b285a1a44154912c818732c40688583025604d4263872680c3000c2ef80610e622d0417f8f5701860c345b840c3879a1c2442d87b510a60fac136849324b20ef43e780ad01860cd4580927d1725018607980ef1646018495683c881e7) (q (ReplayFast.packedGroup 6 0xce00281d102d60f8c0e680c524fa3f842b280c7019a162411e840701260c3401986f900ae099c11d859a847b03140e8800524fa03342b2816b23ca170439880339dc238bc0d9833301260c348fe8577072a072c6cb823d089e376c3e68eef1df61d5c01940c5800a074413789c90aca00ec13d85af0b8e205440b8fc51f9a427c062427b880e1bf40b583e3039a0c940fe923327a609ea137c26f00760a544488c14852b00ec9fe8b2d1be6437c58e426f8aca00120e8c5af0ace07443ef89eb23ca32a455c42098c9a425a0e8c53b0b5e171c40a8fc5000a03fc3ef81d115860fec60593f90d7a06148c48ab7032e07762b2803a83a316bc2e388151f8a03fc956803b213e446c13741638b5a0fbc0b141c5a55a00ea01bd3f9006e0d9a0a2c19705a901ae03593dc80f3074403c4057876e0ea4399400583ba0ccc14a820f061208240ee8333052a083c91f82d703ba0ccc14a820f0612015413c8145001a015c19580a30009015e00685af00ae2a545578a5b038a318a16bc1dd0666027c14a420f83ba0ccc14a85c1013e083c05282090b2632743988c0d05ae02aa107c333052a077404f84af0b56015427185c9102a205c7e28fcd267a083a002c8b9000a29520eec33500aa0d7c2d58ca903b90cd69db835f0b560ccc14a83ff00aa0cd46f98373064a475444543738b5614245324365a1be2ada195c32b153d0d7e02a800d0ace29b211ec23d0c96099a13dc6b508ad053687e814c84e309ec1384357836e1e6210dca65185a29c2097c21b26f900f601e812e86ab3a347bb81b71c8d05c60b881de85fb17842ee86e4852b00b408682fd00aa4edc14a8355043e1f7c52f435586aa116c10f83358b5614245384295a76e0a541fe832506ae205460a42958b560a5419a43579f8a475488089e886ab0fdc2d585c728e620540cb8fc126ea2a6219ad09f06e62772195ca8f1be62a8a17ec10d005a015417e43218c9e09a217ec71d07ee51cc10f8185032e2a8c4908a8e841f427c54741dd8a12299a0bcd337042a1d920b6c6f519c1043601681dd021a0bf40b684af062a3ef4200820f0b5e318c10f881727462bfa0b6c4af0b5e0154271821f155e05e4200816d14b50bf601681dd021a16bc17e85df0076138c10f8c63102e3f342848b3f2436100477f8abf1f7a049c93e42fd8b5e01542848a6c845b41841eb822c853319d41b7428384da0bd420b422d90a6216c3e787b506364c44149420f984212ba0eec10d005a0fdc0ee88c3050507761fb85af118600ec02b84e318424aa4594410d8aca003205fc92115bd027633a835e80af015454f402d81c6077465b8b4507ba015c04e802d062a2d0c2118df30e562d2a04ec0e3141a015c65b8b4503ba16bc63188151f8a427c5a183fd277a1894562405781c632dc5a281dd07ba2d1c25782b9005a2d2c0868b42800b0f2c1f685af18c6138c40a8817104251a47e287810fba3ebc84f9491081e015c0c88391013a02fc00241dd81c616bc2848b0281c708b407183210532083c2d682fd184211843208335158e2b34086c4e30b5a172441681dd102a0d941b5810d203a3aaa17ec20f05320f6c257832b05fa37cc9de8a0e865712bc6f983fb0b8251cc975902118160614070866b0d7a163c563832b1fc1083e14c85af041e1904568420f98420a5c257820f16ad0cae44a9144853316bc195835506ae0fec1ec83a317e630ec0a382990aee3f1458488150d010e8e2d7832b06aa0d5c1fd83d90b5e400c5f9885318763f140a3829886af2c44287857716cd0d56a4683d913f613bca5f432b8b5e0d547f0816b298a02b41ab83fb06561374975902101c20f021abc50916210d565598ad107ae17d2195c3fb0b5e172460388150d7a3f149fc81850afa15942c7832a86434edc071431f89de0c7a071c22d06420d5465b80e2841f37cc0cb820f1431038e2d780e30ade2d6a071c0e31842190456440e396c20fec49783e1142212bc0318c1509f64c8c605902128e64bac40b9107064a1afc3618651032a064407187fd17fa2b2467086a7087e14421aac22d064232dc1aa8c210fbe2b221aac4af06aa28442d784ef0b92077440b8b4d268a0c942e78ac88337007c0cd4355830a065c4908b4c86430c84116433782d649f423f8c1e86430c841f6856519820cda1a3d47d12410cdea038b0c864316bc190433595a237cc56342979fc216240b581cd07b60ff419287ed052e45d2195cb0d213e2c1214cc1ed030a307a051c4e3063d010e02180a3053108b6116832b00aa003453e85af18c620547e2909f14ea0ff419291d5276e2a02195c0550b5e32a453b43218e924184583431f832e0772166c2ff15650a3629b802684f714b40dd81b91c3109c66c08dad036e35ca137c53b156d08b602a8a7283370c4c11641998d8a301a0b1c3cb0599057e055866b21a505560c4845d03d20af415d87c280570f3c1fb802a826316d40cb86c5244504b61ae82e481e30f4c7e540ed90a61ee43e785bf21a60c7433580ab1735013e20286d9009b066c89f402b84da00ac19a826f02c500ae93a833721ae0a32014c31700520bbc0158b81268e2e4a015c30d0052013c1778313009a0e345958b5f178600ac1e7906104da0fe41ab404d87a61c24429885f1f821f740768b5f25162f0a015c355165500a6014872b2032) (ReplayFast.packedGroup 6 0xb4019809f001a031c4fc842715e101560518063016e1524043842b00aa083a05bc087085600340664063885600340638a2515ba41c40318b1a810f01fc2d586410856021c087802d016e003419689ec816f01fc2d5842b001a031c512822f15b9021e2158163010e043407180b682c7021c08683d9197201fa086c42b001a27b420c8ad4810f10ac00680c7144a021c56e40e380aa058c54240b78856083c05b8a1a819b01545294087820a2e0a031c2f3095d003602a800d01fe018c07182cc80c7021c0868063000a003407f84af09de038c54183f50331021e0668063021a00342d680ff047a172440a8fc105aa00b42e083fb10fa4a1c04380e10cd60914123856d04dd038e20e810c819b018c08685ad001a03fc11e85c9102e3f3416a803b019a4cf407140cd80c604342d6800d01fe08f42e4881505aa00ec0168403038e033416641c7821a00b413c8307266104362d780c700c6001436f4063801a0434331807f021a37cc1fd85ab021e00b406385c100c613bc4168c0f10fa409c35e80e10cd61cc41d68b73038e1a9c67086fb2572093c1014063821a01fc1fd85ab005a043c13c80ff00c6170420184ef0b9221f4813881501c219ac8748245048e15dc137410da5b601fc2d5810f07ca00b4063810d09de17241d68815102e2e0c7e28fcd02d6427c3818455173904363be810e81c700141658a84801b028c071810d001a017a086c0e3021a159c4eb410d81c60434016830707fe031c4f48df326f208e44ee410d818e038c4f489df07de043425781f4821b038c06389e913be0fbc08681f5a80e275a086c0e313be031c4f4820f03aa2774a10802c81c70734016810f00fe16ac3be80e3021a32a450d80a5035f37cc513410d805a043c3be807f0b56031c6548a3a81c732dc03f856f040d01fe08780bf095d00b6051802d01c6519c071821f018e043407183f728e6065c5188005006616bc65487df00fe0a5c4fc402d8b5e06bca33802c835f16bc0d7802d875a00b20d7c5af043e031c1d68a2480ff01fc063c2c5000a031c37e8033080e3f9c0d791250d061b9c98c81f4858b028c162842b05ae12bc66082c485af01540878a632386276a162c0a308560b142d780c7143613bc29d85c9162620542578fc5213e446c5b940c785ae10ac06342d78146015421582cd065616ac01682c505ae519ca648c6307b220544f78fc506110cae21582c5021a12bc0878a8486130f94257842b005a0b14a33909f1436289c0b5923c83eb035481740cd8b5603340fa8a6a85af01544ef946714ed081e0668a34809b0134103819f25910b560068063021d016e0f3815d00b50b36087803314c614ec4ed42c580aa380439592bf0572043c019842b14c62a24541838520c1083e10789da814f029c3de815782a2055c57540a3859a31b405f85af0146003402a8005075a2a22051c0bf000a015416685af058a0c3c1ff842b151a028c6318a8328662052162c0bf000a015421582c515190b3602a80bf196e16bc00284588597033454e416f8cba017205fc7df017d05a600c816f0a0903be2b785f8817f02fc08783dd062a03bc04980d103be05a40b0c12b02c20a3e064828e81df10ac27180ef005a043c05f831524c60b2c30f8adc8597043c05f831507ba106c1d7842301260a5666686f31a7503be08780bf07ba49fa05fc10f052a02fa063c71d005902fe2158cb70b5e043c56a80c718c620547e294c9072e07b40c2923f021a427c05f40c7821e32dc56a85af15e20b2c63188151f8240e406380ef15d90b2e57882c5843e00b215dc3130c610a5632480d107ca077c0b080930596043a141cfc507ee0c749d687cf05760b14349423d89c6000a061c5af0185059e1848166834300b45a4410d86660432071c33301c50326064837e80ab06cc02a417582ea0682087c56f0ace043c11e8a0500662c5c27783d3297d08f62b3810f0b5e00cc58b823d07a60a0c1ef89c924fe2cec9838b0a8507159c08787df1579043e2b385af021e0eb411e8033052a27f4a338282852b00cc11e89c916360f7c2d7927f005a22bc43587f90d0215dc58a410f8ace0a544308567052a16bc08784e90aee2aea14ac5af0066190455a42838c6a00b213fc66b01ee47b213dc3df24fd09be27b889a847b32dc019856708562c4a116d2870cd60cfa0e8c09309d500de7e283fb03f200da0c3c4050db20dda0a2c3870289036617c9436819b308c60a40c795e230b456f40c585f20b32033c0f7025500e693e9409293e3f842c1816b07c6101c02b81b10072036413f91fd234a042494e86ef0e4d00ce1998005030e05ac1f1803301c60fdc033826d24fa02b4116406780ce0314199803301c60fdc0869473030a2484066406780ce03161998005030e05ac01980e307ee2724a6280ad018e074414180c483a305ac1f187ed04ae45d20c3c333006604342d585c7102e2014199803301c60fdc0c38347030e0744033c3330066038c08685ab0b8e20547e083f7047a0f34033423d9a1e2cb20e8c3330066043460a83fd07b60c9440a881723aa2ff45614187818a0ccc01980e3021a4edc066c3f70b5651cc2e381971042061c58e40c5866600cc08680e307ee031410f8b24806700142b78032818f51f40e540c5832e51ca019ccb70065015e0b583e3039a0c94201814d2465))))) (q (q (q (ReplayFast.packedGroup 6 0x2ce0028523016e001417d8ebd1d52203c5808baf1726039ca17836126a1023e04293f32166408c200877d062202cc04787aa8167001405980b7a77a2b3a059c00505f63b2433a856f0679023e31e903300e2072c2b78180810b03fc00a404b800a361c76b8c7b18fa11e463484771daa3b440258085104e329c6fc84b90a8a14fc2909041194246ec30b87391d323b746ee80291c3e02440e583410202276a025cd871dae11dc76884791daa099430d804b260102166c38ed708f231a42608ed4809f168c6a14033800a007c5c08aef07a22d7c0278033165609b40428b9b184e1ec40ce4085800a2cac13683f707a21b6420285bf015619ac17a900301e2214c3dc81d8806700145af8bbf00522e040198b9b000a0f4490d885310b63f143a693ad010a0a0a027c005003e2d7c5df85b315de2e041e893071785007e0028575003e013c56d8b8f08262dda027c01f0aea023c02780b7247e02ca05bc005079a2bf457285b3028902ce00283ed09b20e1c44b8b22809f00142ba801f07da013c5728acf070e02be17c9370809f00141f684d928b650bc1c7401f800a023c2ba801f15b6225c06c8b19247e068200fc08f009e15d42df92bf223602ac00f80ae806716fc05592bf009e007ea168033003d02be00283ed015e2b3c56080c5005609b41188339194502be00283ed280e0364587408f800a15d41e680af17262e3c2d88897010e10d458c808f034102be0028575005202cc057886104820e1c2b78ba8816700141f683cd01662bf458085b1086a2b3c07b82890fae235498f8ac0816700141f6910510c2501c059822d011e2d02059c005018602cc06c8b70816700141e684350ade2daa057c00515fa2c040ea8ae48147001457b88611789021e0028b8f1be62dda03fc15b09f64924429885d0f5e1d3c03f91e280c7001416c4057800a2e4c9248bd280ab015400291d280ab001451c8a0905e2285a01cc3d3055500560ee800d802a003401c83e3201100e60028055001a4a6c02b8015039a00e416c4057800a0154006801500ae4a6c5048a2f00c60d645264063801a005402a81cd00710156002800d002a4a6c0b581cd264e015493e8fe12736160c2c3858905b209e4203847b1fce0eec29582a302dd0156002800d002a015c94d8a39145e0f340318a4d26560152031c005001a4a6c00a8a3907da015c51781970b6605ac46581f101c24c9c0e6840708f640ba006c575000a003400a806316ee021c5c0877d13922c641ac8b92810f00145118303010d018e00a863500c5021e1f4909f1f8a1f5c8274063800a00340438a22801b005431a800c80870014059400d801a4b6c021800d000a28bc1c3831d07a600141f48015267a48a442982ef05fe3f147e087c1141230b413c8a4d080e065c9d693b306d9010e0028015001a010c88d82d88087001400a933d0b660fb44298fc51f82018c5269287249e19ac35e92a2801b00140218a3907a60054006800516560c0416c85df01761c242738fcf2806216c32284390f6a449414093d50dce14c402e408785b2018e88d80148087001400a8a3907a60b6488d80051736101c38488531f8a4eb40708683205d00562ba8005002a010c0d08a17009b00141094043802a010c02680051392018c1098005145e37cc5264063800a288c5bb8b9301ce19d493b4055a7321c1a026c005002a01341098015009a001451c83e303c649f452280ad000a4cf442d87f708fa15dc51f4043802a010c1ef89c9239a0ff43f6805502d60c948ba872d04960df202ac005283e288a021c005002a01341f1816b24661a9c02182d9000a28e452685b3079a199a021c3e302d60c948ba81cd22ca010c93e404d800a288c5c082f719aa440200ac04d002a10241e9902d01524aca026c01525b615d4002804d0b66291450b80551499013600280150aea291450b84fb0b660be400285750b7e0fb49b98c5d145e101436c80ab0cd600ac2058a0900c60f94026926880ff1ac4255842880c70ed435884a9085101561938d0e802b15d400280550b6600545af8943191627245b58b7124920fec429885b1f8a3f043da8c2d0e224a1c5aa86c30d7e19b43f682ef0b322c3c031819501ca07c2031c3d3015e13ec2f993d5074204440c8814f02750056002805501ce0fdc00a8c8b05b20bec8168b2b04da03c43c687b90b7e4eb403f4015800a0fdc02a80e70b660f4c03180871392005492488531f8a3f049d680a31a1e2eba051c3fd0fda0bbc0514015800a00545e940a3800a0fdc429885f1f8a3f043db81f1030a0b243e9826d1a1e2d02043c00507a60b645dd80a91656492413680f101d901fe0af8b9a80c7001402a80e70b660f4c03189c900fe49244298fc5275a16649838bae80ff00149838bd280c7001407383d305b22eec17d924910a63f149d68b9b09ce3f44335818680ab00141e98a39142e322c2d989c9148a293435886668067067c11f92ba802b001400a8b38805b001480c400d800a02cc51c400580aa00cc002802d013e003405f808700c601fc6f98663035e152456f4087805a01540198279013e0f8406385c10e62327464f844080c701540198005005a027c2e080bf018e1cc464e8c9f1fd2018c03f8087020a0e64518408780aa001403f80bf006600b404f80c714760c7c5ce406380aa001403f85ab017e) (ReplayFast.packedGroup 6 0x49ac0e2911b05b10716165933f0f1a427c0e2439985ae09cc8c34397879a0f5c0ca439580b23f640ab412d880e0424096439187fa09cc20d438f87c6073419291650dc61e9c878863d0cb616340778350870b1f94144437f809a50d40f1411d893e04721bed3bd03010c3e1ff830f08360ea4219437ba1ba04120abc62b226d029e053815715a90dde05c8a0286eb168485d40018c5e00021b9c38b071a0a921b7c1e3047a18841444367835e03941c6820686cb21840e38621054d05861668161046d0bce179875883e3054c0f840b9817202ec0584363a682313a1b0c21b26510d7e17c814505db0f343848c0906be217c0a387dd10120bb460982c486bf0f343848c0910be05443ee880903410d261ec82ab005f16d401740c597622d64574815307ee2ecc57485b301890d1e0c0823d02a630221a0cc0d0e610cfe76a8ed708e63b42142c52705090cd619a871910e218a219ece5f1b2206d471443399cba06d471343379b1e3bf423a8ee6866b1c6419a847508ce36f219acdb308de3e0a195c3ed07ee046a18ac3df08590bc617c82f3028a1d640d04295841e0be4166421b8436065417c82d4851f0e240ee428384060414178822f0fca066210dc2f505fe046a0c7d407014102a6565921f161102060c780b1079a16d421a8081268251fc05483370006437c58688cb0ab502a6054822f1be60662054d29b0356177c001838b1642062c72f4081879a16d421a818f01621c3401d8df3001a02a49df87d71f8a3f042ad821b01022982054c409060602a486f89fe831f0a0c14783cd0b6210d486f82d50aea063c530428f81b2437c5864283879a0a0c1a98b20850737cc0cc857514ca063e24194a881030fb404093be830f1cbc93940c5831652d2058c187016215d452740b1830e02c40c78ab88163061c1418abf018a2b0c39480b1052a2af2062c0c5051e2ad2141c28306622b0c0628ab4852b15540c3428f830e0cc455f85550f462af2058c1b30a1602c4561828f018b16d41e6843501820d9455940b187da061c1418abf01620314994428f956a05f49f74283830e16e43949271156e52a41c58fc50fae51fa139c2ef06160c4418b81f905aa0b5c13982d700861cac08682d501760b541eb82d70bbe139c830920d10a6216c3358fc50fee12cc24f8de525ea34d401d800d0ab60b32139d071028907e6188818e83df392474781b71ef1077e0488d750376384a0dfc1bf002a052a0dfc2d903ee18841238169021e1f942ab803a82d31cac0164161858a18840d041379db236440dd8e28823b4e743ea93ec80c309cc03040f38bbe3d42077c21d037d033e4618144805f0f6490d8c090b3a214c0178fc503f207b409b81ee801f077c2b2831302c2003c00f8033030208640f1923f018601fc18f400f86260584049856503be0f842bb808b042a34ec91a837b104e0a0c33080ef01e6033c32f8169023a003c2df87311df6365c2358eee82d304cc1a48169051d0a0e0b5820701b2038a0efc565062a0f7420d840102c249fc23080c303be09bc15386b70589077e18a83dd083610040618577075e108c0b0927f03be0a0c19a871110ca3f346f9832a850705bc109810124360f6404984e110a6216c3a68283052a077219ac6c50d6e087a0efc10d02761b140a2810d0f96486a0b0c649012603441f2816103bd0cb63b9868b0d1a3eaa195d21b043d028e05180e4864f05ac1b78100863f15bc11e42918432427c144400186c61a5c36a86cd000220ca002c005052100a600280288007001400141fb800a07ea184c0050679082e002820a860f00141ba42f7800a5132179c00523510bc60028a6e85b3001451742d7800a285a16ac005161d0b360028a7e8597001451c42c9800a2f3a162c00516a90a9e0028ae4854b00145bb4297800a2e8a144c005173509be0028bae84c700145e24247800a2912120c005155508fe0028ba8847b00145dd4237800a2daa118c00517a508be0028b3c845b00145e4421f800a2bf210cc005177d084e0028bd4841f00145504207800a2ed2101c005163107de0028a2283eb001454541f1800a2e320f2c005171d078e0028b8083bb00145c941d9800a2a5a0eac0051561071e0028a5c835f0014553419f800a28220ccc005164506560028b2a8323001459c4187800a2b020c0c00515dd05be0028b0082d7001457b4163800a2b6a0afc00515f5053e00289f6829700144f34145800a2b3a09dc00516d9046e0028b5e822300145e1410f800a2932086c00516e104160028b40820300145e640ed800a28fa072c0051711038e0028b64814300145994013800e004c11b81e48107020c9ab8305014218cc3d4917101c502860419357060a033405082a704320e9c11c840306fa18e4071c2810295028618287e08107028420183e504f207342ff830526ae08e40418114814308e407182a5060a0a8412f80a102364a82071c30526ae0a8411c827901ee028446293c1214e4a840fb8217224e182413140cd84f21a6c7fc40c78bbe3e2205fc6ff0e02007205bd4170c6d018610a83e11fe201848ba40b3874a460204cc06908c5023e188902327e642cc3be83b1011e0854a508fb90de61d42047c00520460f9c3be840127e60c44042808f00ee026405980b705f63af4764867516022e4c5e680e7285e4e1a05bc005016d)) (q (ReplayFast.packedGroup 6 0x17a029c06b0102014c5d9855d040d014e040806b01462edc10383230a6601ac040820701462edc02980a901ae02dc84f8a330f1a1e0465f8b27247e15a406285751535032676186871d91028e040805300d6028c51993bd0151028e07f8053015202861fd834880d7032405180a100d6014c054856904010326050872f23c2032405180530152032c0698c43147a3e1c597809f101e2d8a069c0530152028c03589e11f0e29a404f880f14f1032e03580030192028439780530152028c6218bc7147a10047c38be706222cba064c5690141028e02993b90151028606480a10146035c1f9805301521cac1a481008193028c06b83f300d606bc0c480530152032408082990b6a038c139813907fe2f9c07240c9814203b405180d707e601ac0d7805301521004175822d29660b3c07240a380a602a405080ed00d606bc18780e307ee0a6408080a320ce08b4a59926f01c9028e0508053015203b418780e30532028a050c06b035e014c05480ff0086082c0a88c3b20e21dfc050872b1f8a0f7408080c926da035a064c80f072101ae0358423062e0c4402980d881471cac080406b8e561cbc02980a90146400c429859d07b201ac06b8327020219d419d888104e60a1c75e40a3811e0282035c72f00d60ff40298c930ab20c94051406b8e5e023c0508053015208b439581012006214c7e0937501c60c3c838814e80a70204029820700d60ccc10580cb01c6032418980a106d24edc08040c980a6020410380cb01c601ac199820b07be034c06880c902e203d4044812a81a702842ef82f51d8d032e0298081040e4ff4035c0530102081c072806b01da010c395810107a64fb4407885310b6038c13987b507fe4cc413582790be60282035c0e50102081c01483d300d6038c1558169020101ae040820707be493406b83d305660ffc39593ed27d20402029c0cb0e5e02040298b5900d64a5459382fb09ce1de42c0406b8102014c5ac8a33243e2c9c2ef83d720c2216c27a87b5031e4962029c0cb0102014c519921f164e177c1eb84f500d63bfc78986870df23c22035c0810cd61a0c04a8bb680a7073404080ff002a000c0b580f90b6e0f9403a85a30f0e105405680d300a603ec06a81c302822dec08e859e80a7168c0e680ff002a000c0b583e5082a139c029830504f202044068bb707f616d441c866b05d2100c06b81891ca601ac8184053839a020407f8015000605ac07c85a305de20345db808301ae4db40c4878d21ba3f3433593ed00a6070c5bd416b8102139c07f8075164e02ec1eb906106023f44429885b102219ac7e2876d0fee0e7c2db8c11022e4e7401d80e1093e136c29f84d6819749cc040819b01960e948e780ad034a2edc519877b16b2100c06b8df302d506960fc84228197032c1ef81f90841032e040927303362edc03a8a330b4607344078f1916b2177c13c83e50f0e032c15183c3082a034c9bc813f034708ec00d419b8b46073404086fd09a616e43f38a330bae1c9439180150d0612ec35e800316b2167c27c854101ce109401d418f815a07848d084528103063c2ba80030366063c2ae80810366035c0d591551361063e1f6818f25c603b20c7c3ed0336003c0c7419b83e204040d7824307da066c1168c111f8a1f5c07482228337066c2ab82628337090c0f8810107da06bc1c980e512420e3c0d181a5280e02a40cd80a0848706bc1b180d68447202407141f187de0f3496983cd035e1acc06b85b508120d9c1928223086a038a0adc6fb04b252ea048c09106ae077a002c005038e07d40ad8240800b00140f8816282d7157401d40a9852e2bd40548ae902d6090c06b8df3213e2be43c68fcd25324fb456b424382d60c8c57c80a915d20ff494783a707ba47543af80b081b3036c2ef83771bc902a60548297048603640b542978aba05aa121c3cd04860d4c57c424387d24ca4a0382f9157648fc56540d981ae15d404040a987da4b8c4f8408180ea0f341f680d9052e0eb49a0880905be104412180a905de0edc58a832301022cd21dbd21f27062b5a1d6c3ed14b2487ca038a68852f00ec00183ed00ea0f34a5483311f8a1f5c20882ef06063f948069383143903661f69407052e29a406c8a7906465084554429787da501c3ac933f0f1a52a4598844b170d035e14b83ad01ae2e541dd8a91076e2e84a5488970f1a2c7c90f93a315c1035e1d682970e5e035c5d284d3276e0ad41fa8ae081af0a5c1d680d7169e49cc14c8ae0875b0f9c1d68b95052e0f0457084d3174a28a44078613169d0f9e1d68b95052e0f0457084d3174a28a458f880f06022d3c2ef830b1d8d0f0651483c1169e0f9c9d88b1e87cf0f045a78a29101e0f9a1facb7510c22e7a1f3c3ad172a38045d243c1852e0eb45ca872f078247bc58f43c1a0e228a21d6c3cd14520a5c1d685b90e520c0c2a643ad875a4b8a1ddc575052d0ede2ae82968403074c1008c3a875b0fa41f78ba4874709cc189811b112e0b52166c3a3059a0eb41dac56f046d0eb61d182cd07da218492486b1028a214c42c80151f8a1ffc0498565027613ec84e818524ba072a1d1c33102760e4c2ab8236837f06fc0a7408f801e0e8c047814e8747003c00a41c587ce0fa41f883f5059609cc087872b17cd053e0e2810f07f60d240a741c5838a0e8c38e82ca87474edc0b441c585ae) (ReplayFast.packedGroup 6 0x83a0eac19f01fe06240ea82f7069209ba0eac1b300020c1a0e2c0d10cc1067e0c482a682bf1df41624005800a071c120886103e90016002815f038a0a940b18c430efe3f140cf936d03ca000418441c5800a0d940afcc0902bd070e7788ee5020e3bf20dfcdc702163e620d7c3a5221905fea62932d02fd06b603582890712078a0bdc4bf05cd03d607a808f05de05ec18083ff011e169c9de80b081eb060c07a8083031903d607f813900760c0c04282890302427c3c6878101e90696355816e833f427c152400d801a00ea0c8c19104cd066e77e80531dc9063e1338269104e469c0bcc179031d06461348017904e005a0c7cd891b1e041c6c5418d86020c0c0ca4175870605d20c1c30305f6046a0bdc2fb06020b520bcc1791dce042c7794179823a014c7714175904e0e020b8c565088d05ae33a81da82af055c0b582c1057a39b20b5cded057e37c20abce691ce60b1c6f7404b801a157c01d402985de0c4c0148157062e05ac0b88607009505ce31d8dda809709b41fb836907ae1c24119811110a6216442d82050f9e1ffc3da831b033a06041f1804b06a200040a386a70a2a08620b8c16b062e0c3444b811a82d70c5c18989350329055e18b830d00520c4c1778157195a0e8c0b592d9032905ae1eb870910b61ed492c889703f5055e11b9343047905566cb8eef02423c1a0a9c3d907ae02c20a8c8970321053e109810d20ee07520a6c7770119052e000822e82730004031405388ee014a097c4ed00a5048623a8052823f11cc029411d88e2014a089c46f00a5043e2368052821711ac029410788d2014a080c46700a503ee23c805281eb4d6c1bf401387ca004a077c1270a8d016e2d2805a80b301640ab40ed800e06b2072c3f102a902fe05f85d881c70bd417f8b5c80031574000406b86e601aa032c36f041d00069568065000202dc38e806580020ae40f18557047a1ac4924885910b61ffc3fb80650ac2014a05bc2cd0341000636b80b70e3e16f439383a500020ebc39940b780020a7a025c195072e4184136885304664c543e740018ac24ab40004017a34e0152000c0e30df2012c2ab80010aba15940718053028e0ae427b8739016e039410d85df1e9a3d4c23b8d9f024a048400b40e5857215740a385650aae02dc1f1800109ee012c06892ed02f102de001834707da033c61d83cb0f021f64208835f0435012e2ab80010aba014c39c84f7053604a402540178dae155c368816502e6207c2c386f5002e19f433b81ff01de187200bc5bd0e4e4ac41d8801680973ba46c884771e1100062b280e30da21b5c072855700961c6c33e867703fe163405b80ed0e720874029853301ea009c19f80fb020211cc7598ea100023c32080ce9f1e06000475840fb9d363ab40008eea81eb094480e805481db1b5c6069199071e09442a5828500a902de36b80e5009619f433b858d0da207fc07185570aca03bc05b87390c3902de38d83bf212e46641c7812f01bd012e36b80e50aae038c36885bd05721c9c1d786f52942469c0298533043a333408380b70632047c1258337004e012c07694971e0503b623c84730d0e36da072c0e30b7a1b5c37980e50e4e0ebc1d894a1199a192c94480ee81cb1b4432681fe81c71b4436b811305d60ebc1d281ff291647a206cc0430029035e026801481ab15a42e885cd2355034e13c83dd07fe0f0a064c55d062a06aa062cdf3007501f603e8052811b0cb47a987730d0e3d52044c08d0112006a05bc0b7018a0322065c4e100a50316346879e816f3b140858efc80bb102439880b701260c3410491250bbe0a0402e40b787da10241b040718e622484299834100e2433405b8e1d1d7a06ec6c2824d290502de12594828153014c0bd8eee814f06ac1838e70814b065c10c40a3801e0052040c1b3014d01e60a88153162d01ae0ec838703e9017e0f18219070a044202ac49d066a014a01cc43b00a50056035814f002a00e402a8921181a0e3c03890cd002a053c0358c51048e00e40a5808100aa0e3c02f83e3059648cc35390790152214a02ac10f002a053c035808105960c941f181cd0146067c02a86a720f2217c3ee807905ae100c0a64079810208841654055821e020416580a3033e0fbc00a806b064a053c1f1938b06a2081403c82d700aa0d1203cc01500d6053c1f1832506a200d4628824700f205d420185f100be22fc12284fb030a060c82940a3802a053c03581cd014a0b5c2da80810f5a0b2a040c01501024edc087408180d60ff400a8081016e023c051803b0cea43740c29090816f02041b4819e8153062c2d98fc5100241dc7f6935d05ad028e0a5814f031616cc299801500d60f8c6288247257a043c1fd93f90dc21e343c986bd1f9a21ac28b92330d4e00546878cb505ae027c0cf406b802a01ac05193b70595028e054805f01464cfc40140a9815215940a540a985b201ac15c83630595028e16c8015038a053c006814b01461af405484ad059502a6115806a81470b640a7800d0296063405182470b663fb2051c14f195a0052035c10f002a01ac04083692516067c4328fcd0e061a9c10a94a126fd02061cc801480d7043c16583cd0b6a0b6401c80c1029500e62b2806a802b00e416581f7029e00540a5838d078e4d049704039829e06fc1ef81f7249a4734139872b0072043a035c14f001a))) (q (q (ReplayFast.packedGroup 6 0x1f602580ff022a003401a8307035600ec1ef807d04e601bc06c880f1caa16cc0f5872b020a0e74137407d809a000c03e80ff0076020c043920903b9020e0d58307000639541c4856d2412020c1374035809603fc03b8115001a000c03e83110c9e0b6c1ef92090ada00ec2d9818b006a03840f5878d0f263f344358057185a343c943866b01064d5c9f681a08107021c5ec823e806b03fc08a800d000601f403b8311064200d448d83c9039a045c1ff902f01f2020c0694117809603fc08a800d000600ec0c5807700fa193c16d856d0c4a0ff40d58ccf02c104562b2856100fa000a004c009287e4bd40bf40858bbe01bc701404b810a000c07f804a810b15c403e408381060cbc08a40838dda068a037c0e704e500c600a8145000200ec00a804d010a000c03783030306063407183e50062020c85686a1224901be00a80850006000401d81fb002a0134000803b03c6045c88d811b00de440208bc1e30512427c037c2d30f1901b60148015009a09cc07383f7056e0bbc6f581e9287e00243c8817f0eda02b485e811700da01bc0978e5128c23962058c1f7016105dea06911882d3217c3ee88531f8a4dac9b68110804709f401190f082cb3dc40b48f68824700e411b402f87f600ba079c38d0405038e11e8bd903c502fe99b80be818b038c00a91eb02ee0f6c079855d0e5e47340628a2a81e703cc2b8801481e7005402280390e5e3bba071c0152536000c8f5817723a2134c523855d1fbe03242b8803b008a00e40c591611d05031e12e825505c9025e25f80971dd23c240838ef4816306fc7c5409d8baa0602040c187016203849208081178216d42d18cb1165203dc071809d16b902c60409241178200a427a8133016219ac33a84d516ba122c25a40b1a48202042d18cb1165209d45e0408189ea15a42b885a3196200a42c88081019600e40634081966e0bfc06580f2809f06245cc4029805215a40278123062e24d45dc80b1038e00a40b28bc101020c8c5bf8621173105960278123062e24d41898b2906d20c345ae40b1926a013c091831715da013c1898123062e2ca45dc81c7086e1dfc7e280b117824db45cc830d05de2d7413686750d0902c6014804f02460c5c0e381b306462e640d58189016104a66b6810f1ad1049e09481270242047c6d441299ec2369c0298f72824f368c07d8f628247157401440df9dfa0ce4089854b1de5015674481211d01013e09180290ae215a418980550bbe071c0c58533009e06cc72f802101be04da027c1c7036600a4027804502ca397c1cd81f4824700a42b885690626177c09484311dfe3ba408f825d1e1102c618985df1cbd020601485a310ae049c170405580aa0c5c18682ef038e00a418981fb031614cc0408569037a02c4564836915e102060e381b3062e00a419181f9035605f40408e1280ab0a6c0fc8029038e0c4c0c58533036615c409184f524e61be42c8813700aa14e4413846304ca177414e41238052048c094825d03c232ec7458e8f023e1ce474141fba9520f347e287d720dd06f618b81c70102062c2d98029296a30ec1fd83f30f0607ec3ff81bd177a0c8c5cb41fb838e0c5c189802915aa2c4c5c183d5064607e45b98b7d20ca43fc9c841f98ad200a20fbc1f70202044c6dc41f79b8204847c241c383863dd20facd911dd2042c77a41f19b2e3bbc0858efa83b737447cf810b1f21071e01485750005070e6d581211ec9066e0cd8d8c80f301e405841a59f2a52c4745419f9dde3c1c0808efa833b3c4408f8f06832746ec21881348303070c0c08ee702023bca0c0c11f021e3b8a0b7c54f00863b3c225821a82d3042c6d6416382c6020c05b41638896010a0acc44b03b901c62ef821b1ead0186038804300c2056488d811b2436216c3da800f033a06520acc06106fa0052030c061002a05169de804280c3446c0388001005200cc490814500c2086a0a2c04301cb0f2c9ff906e80e3446c03840d799ba0792038c0030086000407280d7005203c41f694070896086c11780711d9d03c608d821907ee120c60840e580860004067871d016d033e107811b03c6228410c404381ca02c4078800f038e033c0218181054e0e2c1e686b30a8605640b740f181e20a9c067c0e50162010c0c08083028a0fac06741598002087a078c0430302005402681630db61f647e68043267a0602072c043112e060204fc09324a604ac26e80ad02b1010e021801501ca05141ff809f02a602c401480f1054e49ac0c940e5808600548f080e502c6027c05880f1054e1cac91d816e81cb010c00a802907b6106c200816f075e0f6c04f80b104da054c07882a70676076a04fc08f038e0f740218015005203c40cf80e5013e0514374920902dd0396078808f038e010c00a8029054e058c18e83d3071205a40a280e51d7905a60b480f1054e010c00a83f3011e071c0cf83ff02c60e2418e802926da1e3c3e2836d04524de2021c1a5056e0ffc1398fff016201340b183cf034a0adc13983ff01e20a9c021872b0327064c0b741d98d3a1bea0d2c1d9028903c60788145061e0054021872b034903c607881d98086203c395816e81e3005401481d903e203c405841f187ba0054014924c81e309b417a83f701e1076e3d88853077a4d7c38240f1866603c4432928b02d305a40b741d9a362058a035c06b035a) (ReplayFast.packedGroup 6 0xc4203800d002a024c00e80291a760824032805701060bfc02e822f213e40dc2b785b30f1e04240a8874b0e4213ec11240838056003400a80290126007469d806500ae08241f983d90062101c133823b04d208141148219032a400c429885b10ba3f143e087b50e9e4eb40708481015a0a4c0eb826b0742051c1748371039606c408486bd0286306a032c00d002a00a4049801d1a7600ac018840700ca08640ca900310a6216c7e287b50e9a4eb4070809e80cb003400a80290126082400e8d3b00ba03f201ec04305120194072402b801a0054014926324fe0f141d4802b007a09ba015c00d002a00a4931927f07520f140158213007b09fc04a402b801a0054014926323ca49fc1d483ff011e00ac08281dd2006214c42e8fc50e9e4eb40708481015a478c2b782308057003400a8029185a16c4432886b1f9a1e4c801803d040600ac9d640638aca000a011c01d001a0054014809304cd0076051801d0062018c000830703561be4733401d801a005401480232362008c00e8239001a0054014808302de01b4106821a8107008c192801d049e1bcc7dd80b88047007411c80a30046007412780830146007411c824f04aa018c02180b900c201b47708d97052a06e44ad806680c7159400e800d002a024c3278827001e1be40314057807a0bfc0528288807b06640cb822e80471be402b401d807a007400680150126096c0118001000638040418043247e0bb40784083801a005401483e50389008e0068015003a096c01e864d0046021c0184023801a005401182bb00864fcc39893a312b621940ac93db001a1cc400a802926ae05bc05a81e2807b003400a86f923c200f437c80830806015a041c01d007a1be4325864d0106015c1ae80c7223a3c6201ec6f9003a003400a80930c96193401480a300620004001803d060e06ac10d8e7d080e04b481b81ac8173018439840b5801a1cc400a8029016e03ac03740b3872e003400a8029020a0a2c0ca406b80620004021806b006a0b54a1b819480d7400c4298fc5112e0a42033c1dd0dd2068200ec06b0146003400a802904be0074304864b01660aa403340b3801a005401493c527c6199432b812d020600c2035c0a3001a0054014825f003a01ac398864f01660aa402b40b3801a1cc400a8029026a04ac260904103e101ae051800d002a00a412f801d01660aa491b8217026a04ac24884c10c12003400a864f0cbe17bc00782d100d61be40b240b38bbe0072051c00d002a021e0148086803b003400a8029003a097a045c19905ea0b1200ec6f927ea183c00680150052193c820801d010f1be4211401d801a005401482350c9e192c00e8087001a00540078003014601843988154810f192c327801d001a00540148235001e000c043808b097e028c030873103e1028e0068015006201ac0ea80012801022e0068015001e000c021802905ba0b9c08d81a102c60bca043c64f098207d200ec00d002a00a41f280d1196204d409580b30562160c263827d0046007401886cf0e4d0216a2c807c81071b4c9b1407d841e038c10c40718b4a178c0ae81e680df00c4037810d0e620be4036406f87da003400a80f70542501c0824065801a005417f8199016a022c00f405f81820662018c7310061015e10d806c807b003400a8029060e0d2a018c2f70062017c01e9407033100f602f8031007a000c1cb86b302d2015a02fc031072e00f40018065051100c60188289007a000c00680150052017c10a83e100ca0f6402180d102ce2fdc1df876480cb05a4384405f807a01942ab805e80630bdc692806d007a000c006801500620e2c035821505f202841628167008501b6006801500523b3a02bd0610209001e4128007229d00f600680150126015c01e800d0e62159400a800f00520c84134882700c7177c0ed856f00f5015e01e800d002a00a412f403d801a1cc42b280150052015c133800d0e62005400780290c9e00f42ef80712082076c07b817a807b193c307800d002a003c014806318e6089c05882ad0079018e0068015001e06cc01483330fd2086c6d08f2f1e96204c3788f5e80af003400a800f009a093c00b404d801a005427988270bbe41040ed40178ade15dc00b4035801a028a018c11104de0e2c001402b81c20f4418e90af0d8a30b4911886504521c3c7e682e320060b52006c031000600d4006808f01ea010c01593c8806b003404785df01fe074c05c80db1bc9003609c80ff0062000c0068144806300d407f803100c600d60a2804d01fe036402b803b0366002403683070356394c18082fb0e560a0c72a803502bd015e02b8145027201b600487ec80af04e4026805700020774137831d0712062417b83d306520b0c3e7810d04e609ac1ff91a280af04e40a2880f009a06cc2ab863502c100d66f9828e80130bbc01a80ff0012474405680570076012c13940578aba0022025c0e723964402015c5750013002402680ff001a322c139806f05de00d44078563025e04643b58fcd1392015a004c273101e0134188806f056e03fc06c82ef00121cac6fc81050056077201ac0ff022a0034001803b0316020c08a80ff001a01b4010803500960c2c026807d25ea021203ed4c5265a4302036c07d06b6012c07f8115001a01b4041c7ed00fb012c07f8115001a00d402683df00fa0bbc90483010505)) (q (ReplayFast.packedGroup 6 0x1368e88000808b173400040438aaa000201ec56b000100de2b48000806b16dc00040338b420002018c72f000100be2eb8000805b1754000402b8ba60002012c5d10001008e2d18000803f15d4000401d800215c403a401989ea000200bc55d000100560018013831600ea007d01f000100362588000800b15c4000c001003a1df4002400180020034009810d001e00bc021400f8026007400c8005001e06cc006801508b651640b04013803a0004002800f001a005400f804308b6516400983d3055609bc31082308027003400a801d000a007c02180d1298a000422d800f0366006400990311962160c00b84ff00520a940ee8189251621ac01687930aa61c5480e918301c21d140ab401f8002006400f829903b9007ea02800e803b00040188019000a003400a801d0222078c00f90390651007e000801d022200640f183d30b6a4c1c08d401d80320fb400e88c3016d0076000806f00625084002401780020064002800d002a030c00b8409006201bc1e68435016e40e4683401780020064002800f0366003400a801d002e0864088807d031600ac374805b0235005e00e8001001e06cc0068015061e005c00f877f1f8a3f040a78c11251604ea00fc005003a003400a845b00860c3c00c800f003e062c06b401f800200640078cdd00cd007600080c3000a003c0d9800d002a00c418382f703da1e343c98fcd10d6007400f928b21ba37cc335920b0275007e000801927da077200ec01927da0a92000c00d002a001400e82770002003c00f83d30046009410c932120ed00961fb801f001e0e340574023803e003400a8005003a09dc03080d107ca00042028019001e00a40128331072602dc01182c8804b003400a8005003a09dc03080d107ca00042028019001e06cc014811b00fa008e0668070803f0004002801d001a005413b8019001e078c0f281fb05f203a405b401d800a003400a802926ee00140068015247e003c0d98019035a0004195801d1a4a007c0068019000a003c0d980850029007e00c800f0366010c17880ce803b003c0d981ab060e003400a80291ca50066002800d002a085400c80ad01a216740214019800a0f84006801500521d1a00bc3f707f60432002c01f002e003400a802927ee0ffc7de8017001a0054011801f27ee03dc0028017001a005493f93f6800b005c1ff800d002a0c3c2ef800f0366007401483a907be04cc06e800526d20064a1281a703de155c00781b3001a005401480a7060e1a347454023803e4fdc00b800d002a0c3c2ef8029004a03dc00781b309e601d4011827b006600141d383a9035e47b425d84c3006a049428d8136806b130c25d866b001a00542798075003e00a4012801701ee007433d812b0112093404b851f0a02061445d837a8067005c006927f0029008e0068015003e4fdc8f28016803f0d0c00bc023003e00cc10d811b002e003c00085bf04da0fdc00683970366005401485df014e1c2420286d90156214c33582ae802f086c00b4033804600cc01e810d006e00d4021403787ae003c00690030b3a302442980bd029200da01ec00d001e005401484010e56406c5f38043280a068201ac023001a005401483df0bbe49340198035088a043201ac00d20c2214c7e2800f058a06241eb81b3003a0054014809506b21c54335813b01c21fac2ab812302c201147a686891f1900ce01182f5001a005401493c88047007c0ca800f003a003400a80290046177c7638f090d1214d40cc8189088a0dea011c2d507ee003c02181530532041438488531f8a30440a5401f803e000444b803307da008c00782d5045e33546084033803e446c00680150046003c0d980330052177c0534033a55a007a011c01f0812003c10d82ff072e008c02f85b3255a08ba011c4090436007c00680e90029007e204800f006201bc00f821b05fe08e486f80f30165007e20480178e6201b2007c003003e007400680150052024c1348017195a46cc0074017801a00540148093003a09a401a8c73001f003400a8029003a024c00780350bbe0234011801703a20d0c0184017801a0054011821b09e600ca007c00d002a003c00685df0cd6008c00e8015005200f47ab87310002024c1348267002e13741cb8fd0807b0034011801d002a086c0e88683006100ce00e800d002a00a47a98d9f00a63d32011c01f001a005400180291916008c01981c90aca00740c740338aee000a011c00d002a0f7c01484230b4e0ebc0b69263298a15dc20a856507be003400a927f191600a492680ed011e007400680150052024c011819104d2407432186c9044d007e00e800d002a00a400f8003006602e42b280350126099c134804d002d00ce021801d001a0054014830f0aca498c0478033021a041424d8205255500ce0068015005249341e2875b061e16d4155813b034201fc1da402b80860f6400e80b91e2201b43448094803f018c0018043003a003400a80290126099c1348229040a007c0159263011e0f64019808b007a0bd41558104807b04ec16a8359021900ce019813b05aa0b140868131074234aa019c49b033204140b5822e8057007c00680150052007404980331a76086c035401f808600ac01e800d002a015c00f800f005608640f1800d002a0654801885310ba3f143a793ad01c2120405691e3063d015e021802b007a) (q (ReplayFast.packedGroup 6 0x167c2538009000a007c00080330912005c0b994b100aa00a40a64009800a007c00080330912005c03988270006099401e813d008e006a003c001003e000c0028017006e001c24688250016007400481cd281a077a005c005002e0004412848d003e00dc0118025281a015a004c0070df200d40178001000a005c4128011091a1bdc00f8003006e006404884b900fe503429c80630d460f8c90b91c6800f000400f80030042001400380530122315c00e8025008a00b400b8037097201fc03181410d3e0762003c001000a005c00f803700d205d40038019004a511c243804b04ae002c006946f00fd001e003800500123a3408f8e908013001401f8e8b023e3972003c0211cad000601080050062002401386f9009a009c37c86f10dee0024018801f000600840028017006e001c0008039031602c403b80410702020401d817d2796096c32581cf027e141ca5080bf0bbe3e4201dc3cb0076010c0db8e3c80873cc40e0836b174d010600280210df2010201cc0170092009c37880090062007c0018021000a00dc021803903122e9a024c01f0316000a021c3810df200140204001803e000c00b800080830954058403b9ece06dc71d4007803e000c00b80070003062c000803a800f007c001818b003e000c00380170076013c57680ff00b602845e04027801200840028180801300b401080050152005c00c803b003e000c02080310de2002401385371da606dc71180431de901060168e67006300840028031008200b40f84043803a005c30491d70cbe195403140418032001400b801f00a900c6010800503021be40cf4021800a005c00f8037234200840018431012100860108448802b00a4130400d83560eac1dc834f18ae30dc637837918f5002600c803b18ae0a346414007800a005c01b803123c201040218827001a51dc006803123c201040048007000a0054029400d808600c48f080410012001c00f80170006001401b882500920034a0640158062478400f80170029012606588e0808700c48f08041000e0014058803123c20104004801f0006010c24a82708087001401b91a7006247840208009000e007c00b8003008601247ee844d0df6014402f89c905f901460be909507b64d9a026c06d1d0d012e034848d104e026a020c007006200340048005003e001c0188003006e05dc0658354801300c400f8017000a002401091e120e5002600f8065000e001401b804102fa015a003c03108460c2c00f8007002e001401880090066108c025824904a61bec650800502f1012e01b801f002e00140188007001200cc01081ab089201ac3788178808300c400b801f24de06aa004c01900a9001e01884230032007c002800704ae0c44a29804d00b200240a383db27a20d3a004c019006200dc00f8005002e000c00384230622514c026827300ee0bbc01d805900a201e405d804a800f00c401b801f000a000c211801901220184026800900820314a2080ef000d01860028031006e007c00b800301221ce400e817d07b6107c1d980610dee1ad403184b900f901860308031003e000c048803702fa056c21140618062007c0018091006e05f41ed841f07660ebc0028739004a1bc4375940b293601fc03e40598032001400f803702ee005c01d801f0006062c7094055804241ca019c01d0c0600ca021c055008623840da81bb022639e2021c055008623840db8d7d021e35e202ac08500aa39040898e4280af000c01ec0cb007a363202ac085010603ec71f405380de015402980fb1cfd010e6d38da5021e36a201ece2503763b52003c007007a010c0898efe800f001c77a404380861be46e84043807a001c0218dbf1b8a043c6e44043808603ec0898f9a80873e8408e8f94807b00b478c4033804a01cc043807f0366019a003cf19005a364400381211dfd003e37c800e800f022c0038d411a2618340f940078116323c01984b91dd2015c647808f2082130425f8827088e001c0468058806700cc044808b1f1a1224741801f000606e40e14033806a02240458c8f008600cc030873900f6037c01e4033991e111c01985190b3d010e820808b099613240218827088e001c29291a100b33c9c7068fab1e823eb472480591fb60842021c0890116117ca588043234200f403d8e49036a3a3a045c08b011302246da408f9a2a00d425c851c811b00d425c851e811302244138d9d17f2323c82091a1088e36646b780330a4a146401a84cd1b9e167c6af821109921e5c1ca8dcc8117323c07d8ee9007a022441390412342111c01985250a3201fc72281b5011501fe01a84b900fd022e07d8451191e34e479d8e9f1f4e069426682110c76382c3cb8fa51fb2331a044c03d0a96468419e403d800600f40b84087804a011487384b900fe000c01e908e810b04a46b54083823a043c6b5408194b60624571407d80fa3e747c280531b8101f603e8107023a36e203fc01d0b3d01f66e5810b1f1d01b674281011d19017602e80290326067c036866880e33b5476b811f1da101be6bd8d77023e35f2033c143097a06a201fc06f0eee00fc00b86f90132019a037c0cb005a00dc37c883f033501b6014848d055a04ca035d1cd07fa3efa000c0810001019e04e800080cb0324000406381aa0002030c3750001017e18a800080bb0ad4000405b8646000202bc53f0001) (ReplayFast.packedGroup 3 0x108005002e007c01b80030002209c0048007001a0094015800b00220e0c03480990df617a42ee86bb001e01c40db819d1c41003e88c834d002900360048007003e005c00680030032004a006c00f001a00140048021003e000c0038011824e06e40658d8c801b001400b80010012003c003801f000600340148012801b01a4879814d01310026002800d00ea0022006c0050196001400f800100661224010819b000a005c0008173003e00cc244802b296217748738037108e1bec35d914525de07f402e916e801300140008035006e439c847801f0c06)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32216 : (runProg 6 (evenMask 217) (s32216,get4 s32216 0) p32216).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1_H3_R1_H2_R1.H3 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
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
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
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
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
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
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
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
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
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
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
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
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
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
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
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
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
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
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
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
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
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
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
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
  have Z3922 := (m.poolC true [25] [16, 32] 0 1 (by decide))
  have Z3923 := (m.poolC true [25] [16, 32] 1 0 (by decide))
  have Z3954 := (m.poolC true [47] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4073 := (m.poolC true [11, 26] [16] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4377 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4425 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4469 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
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
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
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
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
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
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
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
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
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
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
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
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h15 h16 h38 h56 h62 h64 h79 h80 h84 h92 h102 h103 h108 h124 h126
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u44 := (R u108 Z2242 108)
  have u45 := Z2295
  have u109 := Z2296
  have u46 := (R u62 (R u45 (R u38 Z2337 38) 45) 62)
  have u49 := Z2488
  have u113 := Z2489
  have u54 := (R u62 (R u56 (R u38 Z2748 38) 56) 62)
  have u120 := (R u56 Z2840 56)
  have u60 := (R u124 Z3052 124)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u13 := (R u45 (R u29 (R u15 Z634 15) 29) 45)
  have good : Claims4 f s32216 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3716,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4802,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1583 93),Z6030,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u49 Z2526 49),(R (R Z7076 u16 16) u80 80),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R Z164 u20 20),Z3992,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u93 Z1083 93),Z4978,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u108 Z1846 108),(R (R Z6312 u16 16) u80 80),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u103 Z2832 103),Z7356,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨Z354,Z4187,Z354,Z354⟩,⟨(R u56 Z1217 56),Z5186,(R u56 Z1217 56),(R u56 Z1217 56)⟩,⟨(R u109 Z2116 109),(R Z6520 u92 92),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R Z7464 u16 16) u80 80),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z510,Z4493,Z510,Z510⟩,⟨(R Z1410 u92 92),Z5603,(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R (R (R u45 (R Z2312 u13 13) 45) u46 46) u61 61),(R Z6778 u64 64),(R (R (R u45 (R Z2312 u13 13) 45) u46 46) u61 61),(R (R (R u45 (R Z2312 u13 13) 45) u46 46) u61 61)⟩,⟨Z3452,Z7733,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3764,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z926,Z4832,Z926,Z926⟩,⟨(R Z1656 u80 80),Z6118,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u49 Z2576 49),(R (R Z7192 u16 16) u80 80),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u65 Z221 65),Z4032,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1134,Z5007,Z1134,Z1134⟩,⟨(R u45 (R u38 Z1879 38) 45),Z6350,(R u45 (R u38 Z1879 38) 45),(R u45 (R u38 Z1879 38) 45)⟩,⟨(R u113 Z2934 113),(R (R Z7405 u16 16) u80 80),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z386,Z4352,Z386,Z386⟩,⟨(R u29 Z1261 29),Z5448,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R u108 Z2173 108),Z6570,(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨Z3259,(R (R (R Z7487 u16 16) u64 64) u80 80),Z3259,Z3259⟩⟩,⟨⟨Z548,Z4536,Z548,Z548⟩,⟨(R u29 Z1477 29),Z5666,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2356 109),(R Z6828 u64 64),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3498,(R Z7803 u54 54),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3850,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u84 Z971 84),Z4867,(R u84 Z971 84),(R u84 Z971 84)⟩,⟨(R u38 Z1730 38),(R Z6192 u92 92),(R u38 Z1730 38),(R u38 Z1730 38)⟩,⟨(R u113 Z2616 113),Z7259,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u38 Z266 38),Z4077,(R u38 Z266 38),(R u38 Z266 38)⟩,⟨Z1158,Z5097,Z1158,Z1158⟩,⟨(R u103 Z2010 103),Z6416,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨Z3012,(R (R Z7425 u16 16) u80 80),Z3012,Z3012⟩⟩,⟨⟨(R u65 Z441 65),Z4400,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1327,Z5502,Z1327,Z1327⟩,⟨(R u108 Z2218 108),(R Z6656 u54 54),(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨Z3325,(R Z7618 u54 54),Z3325,Z3325⟩⟩,⟨⟨(R (R Z591 u16 16) u44 44),Z4670,(R (R Z591 u16 16) u44 44),(R (R Z591 u16 16) u44 44)⟩,⟨(R u93 Z1498 93),Z5742,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨Z2435,(R Z6855 u64 64),Z2435,Z2435⟩,Z3572⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3880,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R (R u84 Z1037 84) u92 92),Z4952,(R (R u84 Z1037 84) u92 92),(R (R u84 Z1037 84) u92 92)⟩,⟨(R u103 Z1809 103),Z6260,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R (R Z2782 u120 120) u126 126),(R (R Z7303 u16 16) u80 80),(R (R Z2782 u120 120) u126 126),(R (R Z2782 u120 120) u126 126)⟩⟩,⟨⟨Z300,Z4136,Z300,Z300⟩,⟨Z1193,Z5128,Z1193,Z1193⟩,⟨(R u56 (R u38 Z2042 38) 56),Z6462,(R u56 (R u38 Z2042 38) 56),(R u56 (R u38 Z2042 38) 56)⟩,⟨Z3043,(R (R (R (R Z7443 u16 16) u64 64) u80 80) u92 92),Z3043,Z3043⟩⟩,⟨⟨Z486,Z4442,Z486,Z486⟩,⟨Z1368,Z5541,Z1368,Z1368⟩,⟨(R u124 (R u108 Z2276 108) 124),(R (R Z6749 u16 16) u80 80),(R u124 (R u108 Z2276 108) 124),(R u124 (R u108 Z2276 108) 124)⟩,⟨Z3384,(R Z7689 u92 92),Z3384,Z3384⟩⟩,⟨⟨(R Z719 u80 80),Z4741,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u93 Z1531 93),(R (R Z5972 u16 16) u80 80),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2508 113),(R (R Z6937 u16 16) u80 80),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3633⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3735,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z901,Z4808,Z901,Z901⟩,⟨Z1606,(R Z6060 u92 92),Z1606,Z1606⟩,⟨(R u113 Z2549 113),(R (R (R Z7081 u16 16) u64 64) u80 80),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u84 Z173 84),Z4002,(R u84 Z173 84),(R u84 Z173 84)⟩,⟨Z1101,Z4985,Z1101,Z1101⟩,⟨(R u108 Z1852 108),(R (R Z6320 u16 16) u80 80),(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨(R u56 Z2847 56),Z7371,(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩,⟨⟨Z360,Z4316,Z360,Z360⟩,⟨Z1230,Z5421,Z1230,Z1230⟩,⟨Z2133,Z6536,Z2133,Z2133⟩,⟨(R (R u62 (R (R (R Z3182 u46 46) u54 54) u61 61) 62) u64 64),(R (R (R Z7474 u16 16) u54 54) u80 80),(R (R u62 (R (R (R Z3182 u46 46) u54 54) u61 61) 62) u64 64),(R (R u62 (R (R (R Z3182 u46 46) u54 54) u61 61) 62) u64 64)⟩⟩,⟨⟨(R u15 Z518 15),Z4510,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1416,Z5612,Z1416,Z1416⟩,⟨(R u109 Z2316 109),(R (R Z6783 u16 16) u80 80),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3458,(R Z7743 u54 54),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3793,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z936,Z4839,Z936,Z936⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6138,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2587 49),(R (R (R Z7197 u16 16) u54 54) u80 80),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u65 Z233 65),Z4051,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1140,Z5020,Z1140,Z1140⟩,⟨(R u38 Z1925 38),Z6366,(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨(R u62 Z2952 62),(R (R Z7411 u16 16) u80 80),(R u62 Z2952 62),(R u62 Z2952 62)⟩⟩,⟨⟨Z398,Z4372,Z398,Z398⟩,⟨(R u93 Z1287 93),Z5458,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u108 Z2178 108),(R Z6584 u54 54),(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨(R u124 Z3296 124),(R (R Z7560 u54 54) u64 64),(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩,⟨⟨(R Z560 u79 79),Z4562,(R Z560 u79 79),(R Z560 u79 79)⟩,⟨(R u93 Z1486 93),Z5688,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2382,(R Z6833 u92 92),Z2382,Z2382⟩,⟨Z3505,(R (R Z7811 u54 54) u64 64),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3856,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z988,Z4889,Z988,Z988⟩,⟨(R Z1760 u102 102),Z6200,(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R (R Z2652 u20 20) u60 60),(R Z7278 u54 54),(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩⟩,⟨⟨Z276,Z4084,Z276,Z276⟩,⟨Z1169,Z5104,Z1169,Z1169⟩,⟨(R u103 Z2015 103),Z6428,(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨(R Z3020 u60 60),(R (R Z7430 u16 16) u80 80),(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨Z460,Z4404,Z460,Z460⟩,⟨Z1341,Z5516,Z1341,Z1341⟩,⟨(R u108 Z2223 108),Z6666,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z3331,(R Z7641 u92 92),Z3331,Z3331⟩⟩,⟨⟨(R u108 Z606 108),Z4676,(R u108 Z606 108),(R u108 Z606 108)⟩,⟨(R u29 Z1502 29),Z5774,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R (R (R Z2459 u16 16) u46 46) u64 64),(R Z6869 u54 54),(R (R (R Z2459 u16 16) u46 46) u64 64),(R (R (R Z2459 u16 16) u46 46) u64 64)⟩,Z3582⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3884,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R (R u84 Z1041 84) u92 92),Z4956,(R (R u84 Z1041 84) u92 92),(R (R u84 Z1041 84) u92 92)⟩,⟨Z1821,Z6278,Z1821,Z1821⟩,⟨(R (R (R Z2786 u102 102) u120 120) u126 126),Z7320,(R (R (R Z2786 u102 102) u120 120) u126 126),(R (R (R Z2786 u102 102) u120 120) u126 126)⟩⟩,⟨⟨(R u15 Z314 15),Z4146,(R u15 Z314 15),(R u15 Z314 15)⟩,⟨Z1198,Z5138,Z1198,Z1198⟩,⟨(R u56 Z2047 56),(R Z6476 u54 54),(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u124 Z3080 124),(R (R (R Z7448 u16 16) u54 54) u80 80),(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨Z496,Z4451,Z496,Z496⟩,⟨Z1376,Z5566,Z1376,Z1376⟩,⟨(R u124 (R u108 Z2280 108) 124),Z6755,(R u124 (R u108 Z2280 108) 124),(R u124 (R u108 Z2280 108) 124)⟩,⟨Z3392,(R (R Z7696 u64 64) u92 92),Z3392,Z3392⟩⟩,⟨⟨(R (R u15 (R Z745 u13 13) 15) u16 16),Z4750,(R (R u15 (R Z745 u13 13) 15) u16 16),(R (R u15 (R Z745 u13 13) 15) u16 16)⟩,⟨(R u29 Z1554 29),(R Z5988 u92 92),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2512 113),(R (R (R Z6945 u16 16) u64 64) u80 80),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3645⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3741,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z907 u20 20),Z4815,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R (R Z1630 u16 16) u64 64),Z6070,(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R u113 Z2553 113),(R Z7169 u64 64),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u84 Z183 84),Z4008,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R Z1119 u54 54),Z4992,(R Z1119 u54 54),(R Z1119 u54 54)⟩,⟨Z1856,(R (R (R Z6332 u16 16) u54 54) u80 80),Z1856,Z1856⟩,⟨(R (R u56 (R Z2862 u54 54) 56) u64 64),(R Z7387 u64 64),(R (R u56 (R Z2862 u54 54) 56) u64 64),(R (R u56 (R Z2862 u54 54) 56) u64 64)⟩⟩,⟨⟨Z369,Z4330,Z369,Z369⟩,⟨(R u84 Z1238 84),Z5430,(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨(R (R Z2157 u44 44) u46 46),Z6548,(R (R Z2157 u44 44) u46 46),(R (R Z2157 u44 44) u46 46)⟩,⟨(R (R Z3234 u61 61) u64 64),(R (R (R Z7478 u16 16) u64 64) u80 80),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u15 Z525 15),Z4526,(R u15 Z525 15),(R u15 Z525 15)⟩,⟨(R (R Z1437 u20 20) u60 60),Z5642,(R (R Z1437 u20 20) u60 60),(R (R Z1437 u20 20) u60 60)⟩,⟨(R u109 Z2320 109),(R (R (R Z6788 u16 16) u54 54) u80 80),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3464,(R (R Z7762 u54 54) u64 64),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3800,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z958 u20 20),Z4848,(R Z958 u20 20),(R Z958 u20 20)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6154,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2591 49),Z7219,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u38 Z251 38),Z4065,(R u38 Z251 38),(R u38 Z251 38)⟩,⟨Z1145,Z5050,Z1145,Z1145⟩,⟨(R (R u38 Z1946 38) u46 46),Z6386,(R (R u38 Z1946 38) u46 46),(R (R u38 Z1946 38) u46 46)⟩,⟨(R u62 Z2965 62),(R (R Z7415 u16 16) u80 80),(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩,⟨⟨(R Z403 u80 80),Z4378,(R Z403 u80 80),(R Z403 u80 80)⟩,⟨Z1304,Z5467,Z1304,Z1304⟩,⟨Z2187,Z6596,Z2187,Z2187⟩,⟨(R (R Z3314 u120 120) u126 126),(R Z7578 u92 92),(R (R Z3314 u120 120) u126 126),(R (R Z3314 u120 120) u126 126)⟩⟩,⟨⟨(R Z564 u79 79),Z4572,(R Z564 u79 79),(R Z564 u79 79)⟩,⟨(R u93 Z1490 93),Z5710,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2394 45),Z6840,(R u45 Z2394 45),(R u45 Z2394 45)⟩,Z3527⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3868,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u84 Z1021 84),Z4907,(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨Z1765,Z6218,Z1765,Z1765⟩,⟨(R u49 Z2693 49),(R (R Z7294 u16 16) u80 80),(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨Z287,Z4103,Z287,Z287⟩,⟨Z1173,Z5114,Z1173,Z1173⟩,⟨(R u103 Z2024 103),Z6440,(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨(R u124 Z3028 124),(R (R (R Z7434 u16 16) u80 80) u92 92),(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨Z471,Z4423,Z471,Z471⟩,⟨(R Z1355 u92 92),Z5525,(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨Z2235,(R (R Z6688 u54 54) u64 64),Z2235,Z2235⟩,⟨Z3339,(R Z7662 u54 54),Z3339,Z3339⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4707,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1506 29),Z5842,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u108 Z2472 108),(R (R Z6877 u54 54) u64 64),(R u108 Z2472 108),(R u108 Z2472 108)⟩,Z3591⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3923,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u29 Z1051 29),Z4965,(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z1828,(R (R Z6296 u16 16) u80 80),Z1828,Z1828⟩,⟨(R u56 Z2792 56),(R Z7338 u54 54),(R u56 Z2792 56),(R u56 Z2792 56)⟩⟩,⟨⟨(R u103 Z330 103),Z4162,(R u103 Z330 103),(R u103 Z330 103)⟩,⟨Z1203,Z5147,Z1203,Z1203⟩,⟨(R u103 Z2061 103),Z6488,(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨(R u124 (R u108 Z3086 108) 124),(R (R Z7453 u16 16) u80 80),(R u124 (R u108 Z3086 108) 124),(R u124 (R u108 Z3086 108) 124)⟩⟩,⟨⟨Z501,Z4469,Z501,Z501⟩,⟨Z1386,Z5580,Z1386,Z1386⟩,⟨(R u124 (R u108 Z2285 108) 124),Z6761,(R u124 (R u108 Z2285 108) 124),(R u124 (R u108 Z2285 108) 124)⟩,⟨Z3405,(R (R Z7704 u64 64) u92 92),Z3405,Z3405⟩⟩,⟨⟨(R u15 (R Z750 u13 13) 15),Z4758,(R u15 (R Z750 u13 13) 15),(R u15 (R Z750 u13 13) 15)⟩,⟨(R u29 Z1564 29),Z5996,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2516 113),Z7064,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3671⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3760,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u84 Z922 84),Z4825,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨Z1647,Z6108,Z1647,Z1647⟩,⟨(R u113 Z2557 113),(R Z7187 u64 64),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u84 Z187 84),Z4025,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z1127,Z5001,Z1127,Z1127⟩,⟨(R u108 Z1862 108),(R (R Z6342 u16 16) u80 80),(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨(R u49 Z2902 49),(R (R (R Z7400 u16 16) u80 80) u92 92),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R Z378 u16 16),Z4347,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R Z1251 u120 120),Z5438,(R Z1251 u120 120),(R Z1251 u120 120)⟩,⟨(R u108 Z2164 108),Z6558,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨Z3244,(R (R (R (R Z7482 u16 16) u54 54) u64 64) u80 80),Z3244,Z3244⟩⟩,⟨⟨Z536,Z4532,Z536,Z536⟩,⟨(R u29 Z1469 29),Z5657,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2324 109),(R Z6801 u54 54),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3489,(R Z7775 u64 64),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3829,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z967 84),Z4854,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨Z1712,(R (R Z6176 u16 16) u80 80),Z1712,Z1712⟩,⟨(R u113 Z2612 113),(R (R Z7247 u64 64) u92 92),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u38 Z262 38),Z4073,(R u38 Z262 38),(R u38 Z262 38)⟩,⟨Z1149,Z5091,Z1149,Z1149⟩,⟨(R u103 Z2004 103),(R Z6408 u92 92),(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨(R u124 Z2988 124),(R (R Z7421 u16 16) u80 80),(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨(R u1 Z420 1),Z4383,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1316,Z5489,Z1316,Z1316⟩,⟨(R Z2210 u44 44),(R Z6612 u54 54),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3320,Z7606,Z3320,Z3320⟩⟩,⟨⟨Z573,Z4651,Z573,Z573⟩,⟨(R u93 Z1494 93),Z5732,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2411 109),(R Z6847 u64 64),(R u109 Z2411 109),(R u109 Z2411 109)⟩,Z3538⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3876,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u84 Z1028 84),Z4911,(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨(R Z1791 u39 39),(R (R Z6236 u16 16) u80 80),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u113 Z2719 113),(R (R Z7298 u16 16) u80 80),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R Z296 u102 102),Z4131,(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1183,Z5121,Z1183,Z1183⟩,⟨(R u103 Z2028 103),Z6454,(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨(R u124 Z3032 124),(R (R (R (R Z7439 u16 16) u54 54) u80 80) u92 92),(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨Z476,Z4427,Z476,Z476⟩,⟨(R Z1359 u92 92),Z5532,(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R u108 Z2272 108),(R Z6712 u64 64),(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨Z3359,Z7682,Z3359,Z3359⟩⟩,⟨⟨(R (R (R Z694 u13 13) u16 16) u46 46),Z4737,(R (R (R Z694 u13 13) u16 16) u46 46),(R (R (R Z694 u13 13) u16 16) u46 46)⟩,⟨(R u62 (R u29 Z1510 29) 62),Z5958,(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨(R u49 Z2496 49),(R (R Z6932 u16 16) u80 80),(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3615⟩⟩,⟨⟨⟨Z146,Z3978,Z146,Z146⟩,⟨(R u93 Z1070 93),Z4969,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1837,(R (R Z6304 u16 16) u80 80),Z1837,Z1837⟩,⟨Z2828,(R Z7344 u92 92),Z2828,Z2828⟩⟩,⟨⟨(R u103 Z342 103),Z4170,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨(R u56 Z1210 56),Z5156,(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨Z2083,(R Z6502 u92 92),Z2083,Z2083⟩,⟨(R u124 (R u108 Z3095 108) 124),(R (R Z7459 u16 16) u80 80),(R u124 (R u108 Z3095 108) 124),(R u124 (R u108 Z3095 108) 124)⟩⟩,⟨⟨Z506,Z4476,Z506,Z506⟩,⟨Z1406,Z5597,Z1406,Z1406⟩,⟨(R u108 Z2290 108),Z6770,(R u108 Z2290 108),(R u108 Z2290 108)⟩,⟨Z3424,(R (R Z7718 u54 54) u92 92),Z3424,Z3424⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4767,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u29 Z1568 29),(R Z6012 u54 54),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2521 113),(R (R (R Z7071 u16 16) u80 80) u92 92),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3677⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3718,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4803,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1590 93),(R (R Z6042 u16 16) u80 80),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2530 49),(R (R (R Z7077 u16 16) u54 54) u80 80),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R Z165 u20 20),Z3994,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1091,Z4979,Z1091,Z1091⟩,⟨Z1848,(R (R Z6314 u16 16) u80 80),Z1848,Z1848⟩,⟨(R u103 Z2833 103),(R Z7357 u54 54),(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨Z356,Z4188,Z356,Z356⟩,⟨(R u56 Z1221 56),Z5418,(R u56 Z1221 56),(R u56 Z1221 56)⟩,⟨(R u109 Z2121 109),(R Z6524 u92 92),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R (R u62 (R (R (R Z3179 u46 46) u54 54) u61 61) 62) u64 64),(R (R Z7465 u16 16) u80 80),(R (R u62 (R (R (R Z3179 u46 46) u54 54) u61 61) 62) u64 64),(R (R u62 (R (R (R Z3179 u46 46) u54 54) u61 61) 62) u64 64)⟩⟩,⟨⟨Z511,Z4494,Z511,Z511⟩,⟨(R Z1411 u92 92),Z5607,(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u109 Z2313 109),(R (R Z6779 u16 16) u80 80),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3454,Z7735,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3767,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z927,Z4833,Z927,Z927⟩,⟨(R (R Z1657 u80 80) u92 92),(R Z6128 u92 92),(R (R Z1657 u80 80) u92 92),(R (R Z1657 u80 80) u92 92)⟩,⟨(R u49 Z2577 49),(R (R Z7193 u16 16) u80 80),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R u65 Z226 65),Z4046,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1137,Z5011,Z1137,Z1137⟩,⟨(R u45 (R u38 Z1880 38) 45),Z6354,(R u45 (R u38 Z1880 38) 45),(R u45 (R u38 Z1880 38) 45)⟩,⟨(R u113 Z2939 113),(R (R (R Z7406 u16 16) u54 54) u80 80),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z391,Z4366,Z391,Z391⟩,⟨Z1278,Z5449,Z1278,Z1278⟩,⟨(R u108 Z2175 108),Z6572,(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨Z3260,(R (R (R Z7488 u16 16) u64 64) u80 80),Z3260,Z3260⟩⟩,⟨⟨Z554,Z4550,Z554,Z554⟩,⟨(R (R u29 (R Z1483 u13 13) 29) u61 61),Z5667,(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R u29 (R Z1483 u13 13) 29) u61 61)⟩,⟨(R u109 Z2359 109),(R Z6829 u92 92),(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3500,Z7806,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3852,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z972 84),Z4883,(R u84 Z972 84),(R u84 Z972 84)⟩,⟨(R u38 Z1731 38),Z6194,(R u38 Z1731 38),(R u38 Z1731 38)⟩,⟨(R u113 Z2617 113),Z7266,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u38 Z267 38),Z4078,(R u38 Z267 38),(R u38 Z267 38)⟩,⟨Z1160,Z5101,Z1160,Z1160⟩,⟨(R u103 Z2011 103),Z6418,(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨Z3016,(R (R Z7426 u16 16) u80 80),Z3016,Z3016⟩⟩,⟨⟨(R u65 Z447 65),Z4401,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1329,Z5509,Z1329,Z1329⟩,⟨(R u108 Z2219 108),Z6658,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z3326,(R Z7624 u54 54),Z3326,Z3326⟩⟩,⟨⟨Z593,Z4671,Z593,Z593⟩,⟨(R u93 Z1499 93),Z5746,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R (R (R Z2456 u44 44) u46 46) u64 64),Z6857,(R (R (R Z2456 u44 44) u46 46) u64 64),(R (R (R Z2456 u44 44) u46 46) u64 64)⟩,Z3574⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3881,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u84 Z1038 84),Z4953,(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨Z1815,Z6270,Z1815,Z1815⟩,⟨(R (R Z2783 u102 102) u120 120),(R (R Z7304 u16 16) u80 80),(R (R Z2783 u102 102) u120 120),(R (R Z2783 u102 102) u120 120)⟩⟩,⟨⟨(R u15 Z302 15),Z4138,(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z1195,Z5132,Z1195,Z1195⟩,⟨(R u56 (R u38 Z2044 38) 56),Z6464,(R u56 (R u38 Z2044 38) 56),(R u56 (R u38 Z2044 38) 56)⟩,⟨Z3044,(R (R Z7444 u16 16) u80 80),Z3044,Z3044⟩⟩,⟨⟨Z488,Z4446,Z488,Z488⟩,⟨Z1369,Z5544,Z1369,Z1369⟩,⟨(R u108 Z2277 108),Z6750,(R u108 Z2277 108),(R u108 Z2277 108)⟩,⟨Z3385,(R Z7691 u92 92),Z3385,Z3385⟩⟩,⟨⟨(R Z720 u80 80),Z4744,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u93 Z1532 93),Z5974,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u113 Z2509 113),(R (R Z6938 u16 16) u80 80),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3639⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3737,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z904 u20 20),Z4812,(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R Z1627 u16 16),Z6062,(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u113 Z2550 113),(R Z7147 u54 54),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u84 Z175 84),Z4004,(R u84 Z175 84),(R u84 Z175 84)⟩,⟨Z1107,Z4986,Z1107,Z1107⟩,⟨(R u108 Z1853 108),(R (R Z6326 u16 16) u80 80),(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R u56 Z2850 56),(R Z7372 u54 54),(R u56 Z2850 56),(R u56 Z2850 56)⟩⟩,⟨⟨Z363,Z4318,Z363,Z363⟩,⟨(R u84 Z1232 84),Z5424,(R u84 Z1232 84),(R u84 Z1232 84)⟩,⟨Z2136,Z6538,Z2136,Z2136⟩,⟨(R u62 (R (R (R Z3183 u46 46) u54 54) u61 61) 62),(R (R Z7475 u16 16) u80 80),(R u62 (R (R (R Z3183 u46 46) u54 54) u61 61) 62),(R u62 (R (R (R Z3183 u46 46) u54 54) u61 61) 62)⟩⟩,⟨⟨(R u15 Z519 15),Z4511,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1419,Z5616,Z1419,Z1419⟩,⟨(R u109 Z2317 109),(R (R Z6784 u16 16) u80 80),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3460,(R Z7747 u64 64),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3794,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z953,Z4842,Z953,Z953⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6140,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2588 49),(R (R Z7199 u16 16) u80 80),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z244,Z4052,Z244,Z244⟩,⟨Z1142,Z5037,Z1142,Z1142⟩,⟨(R u38 Z1931 38),Z6368,(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u62 Z2953 62),(R (R (R Z7412 u16 16) u80 80) u92 92),(R u62 Z2953 62),(R u62 Z2953 62)⟩⟩,⟨⟨(R Z400 u80 80),Z4374,(R Z400 u80 80),(R Z400 u80 80)⟩,⟨(R u93 Z1292 93),Z5459,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2179,Z6586,Z2179,Z2179⟩,⟨(R u124 Z3297 124),(R Z7567 u92 92),(R u124 Z3297 124),(R u124 Z3297 124)⟩⟩,⟨⟨(R Z561 u79 79),Z4567,(R Z561 u79 79),(R Z561 u79 79)⟩,⟨(R u93 Z1487 93),Z5693,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2383 45),(R (R Z6834 u54 54) u92 92),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3506,(R Z7833 u54 54),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3857,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z1016 84),Z4893,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R Z1761 u102 102),Z6202,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u124 (R u84 Z2663 84) 124),(R (R Z7286 u54 54) u64 64),(R u124 (R u84 Z2663 84) 124),(R u124 (R u84 Z2663 84) 124)⟩⟩,⟨⟨Z281,Z4094,Z281,Z281⟩,⟨Z1170,Z5105,Z1170,Z1170⟩,⟨(R u103 Z2016 103),(R Z6432 u54 54),(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R Z3021 u60 60),(R (R Z7431 u16 16) u80 80),(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩,⟨⟨Z465,Z4418,Z465,Z465⟩,⟨Z1350,Z5520,Z1350,Z1350⟩,⟨(R u108 Z2224 108),Z6668,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨Z3333,(R (R Z7642 u64 64) u92 92),Z3333,Z3333⟩⟩,⟨⟨(R (R Z612 u80 80) u92 92),Z4691,(R (R Z612 u80 80) u92 92),(R (R Z612 u80 80) u92 92)⟩,⟨(R u29 Z1503 29),Z5778,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R (R (R (R Z2461 u16 16) u44 44) u46 46) u64 64),(R Z6873 u64 64),(R (R (R (R Z2461 u16 16) u44 44) u46 46) u64 64),(R (R (R (R Z2461 u16 16) u44 44) u46 46) u64 64)⟩,Z3585⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3885,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1042,Z4959,Z1042,Z1042⟩,⟨Z1822,Z6280,Z1822,Z1822⟩,⟨Z2787,Z7324,Z2787,Z2787⟩⟩,⟨⟨(R u15 Z317 15),Z4148,(R u15 Z317 15),(R u15 Z317 15)⟩,⟨Z1199,Z5141,Z1199,Z1199⟩,⟨Z2048,Z6478,Z2048,Z2048⟩,⟨(R u124 (R u108 Z3081 108) 124),(R (R Z7450 u16 16) u80 80),(R u124 (R u108 Z3081 108) 124),(R u124 (R u108 Z3081 108) 124)⟩⟩,⟨⟨Z497,Z4452,Z497,Z497⟩,⟨Z1380,Z5567,Z1380,Z1380⟩,⟨(R u108 Z2281 108),Z6756,(R u108 Z2281 108),(R u108 Z2281 108)⟩,⟨Z3393,(R Z7697 u92 92),Z3393,Z3393⟩⟩,⟨⟨(R (R u15 (R Z746 u13 13) 15) u16 16),Z4753,(R (R u15 (R Z746 u13 13) 15) u16 16),(R (R u15 (R Z746 u13 13) 15) u16 16)⟩,⟨(R u29 Z1555 29),Z5990,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2513 113),(R (R Z7053 u16 16) u80 80),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3649⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3756,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z908,Z4816,Z908,Z908⟩,⟨(R (R Z1631 u16 16) u64 64),Z6078,(R (R Z1631 u16 16) u64 64),(R (R Z1631 u16 16) u64 64)⟩,⟨(R u113 Z2554 113),(R (R Z7173 u16 16) u80 80),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u84 Z184 84),Z4011,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R Z1120 u54 54),Z4995,(R Z1120 u54 54),(R Z1120 u54 54)⟩,⟨Z1857,(R (R Z6334 u16 16) u80 80),Z1857,Z1857⟩,⟨(R (R u56 (R Z2864 u54 54) 56) u64 64),(R (R Z7391 u54 54) u64 64),(R (R u56 (R Z2864 u54 54) 56) u64 64),(R (R u56 (R Z2864 u54 54) 56) u64 64)⟩⟩,⟨⟨Z372,Z4331,Z372,Z372⟩,⟨(R u84 Z1239 84),Z5432,(R u84 Z1239 84),(R u84 Z1239 84)⟩,⟨(R (R Z2158 u44 44) u46 46),(R Z6552 u54 54),(R (R Z2158 u44 44) u46 46),(R (R Z2158 u44 44) u46 46)⟩,⟨(R (R Z3235 u61 61) u64 64),(R (R (R Z7479 u16 16) u54 54) u80 80),(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨(R u15 Z529 15),Z4528,(R u15 Z529 15),(R u15 Z529 15)⟩,⟨(R (R Z1438 u20 20) u60 60),Z5646,(R (R Z1438 u20 20) u60 60),(R (R Z1438 u20 20) u60 60)⟩,⟨(R u109 Z2321 109),(R (R Z6790 u16 16) u80 80),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3465,Z7770,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3823,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z959 u20 20),Z4849,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6156,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2602 113),(R Z7237 u64 64),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z258,Z4068,Z258,Z258⟩,⟨Z1146,Z5088,Z1146,Z1146⟩,⟨(R (R (R u38 Z1948 38) u46 46) u54 54),Z6392,(R (R (R u38 Z1948 38) u46 46) u54 54),(R (R (R u38 Z1948 38) u46 46) u54 54)⟩,⟨(R Z2970 u60 60),(R (R Z7417 u16 16) u80 80),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R Z404 u80 80),Z4379,(R Z404 u80 80),(R Z404 u80 80)⟩,⟨Z1307,Z5468,Z1307,Z1307⟩,⟨Z2189,(R Z6600 u64 64),Z2189,Z2189⟩,⟨Z3317,(R Z7580 u92 92),Z3317,Z3317⟩⟩,⟨⟨Z565,Z4587,Z565,Z565⟩,⟨(R u93 Z1491 93),Z5711,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 (R u15 Z2395 15) 45),Z6842,(R u45 (R u15 Z2395 15) 45),(R u45 (R u15 Z2395 15) 45)⟩,Z3528⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3873,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u84 Z1022 84),Z4908,(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨(R Z1786 u39 39),Z6224,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u113 Z2708 113),(R (R Z7295 u16 16) u80 80),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z290,Z4104,Z290,Z290⟩,⟨Z1175,Z5115,Z1175,Z1175⟩,⟨(R u103 Z2025 103),Z6444,(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨(R u124 Z3029 124),(R (R (R Z7435 u16 16) u80 80) u92 92),(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨Z472,Z4424,Z472,Z472⟩,⟨(R Z1356 u92 92),Z5526,(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨Z2241,Z6692,Z2241,Z2241⟩,⟨Z3351,(R Z7673 u54 54),Z3351,Z3351⟩⟩,⟨⟨Z671,Z4708,Z671,Z671⟩,⟨(R u62 (R u29 Z1507 29) 62),Z5846,(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R u108 Z2473 108),(R (R Z6886 u16 16) u80 80),(R u108 Z2473 108),(R u108 Z2473 108)⟩,Z3596⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3954,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u29 Z1056 29),Z4966,(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z1830,(R (R Z6298 u16 16) u80 80),Z1830,Z1830⟩,⟨(R u56 Z2794 56),Z7339,(R u56 Z2794 56),(R u56 Z2794 56)⟩⟩,⟨⟨Z332,Z4164,Z332,Z332⟩,⟨Z1204,Z5150,Z1204,Z1204⟩,⟨(R u103 Z2063 103),(R Z6496 u92 92),(R u103 Z2063 103),(R u103 Z2063 103)⟩,⟨(R u124 Z3089 124),(R (R Z7455 u16 16) u80 80),(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨Z502,Z4470,Z502,Z502⟩,⟨Z1400,Z5587,Z1400,Z1400⟩,⟨(R u108 Z2286 108),(R Z6763 u64 64),(R u108 Z2286 108),(R u108 Z2286 108)⟩,⟨Z3410,(R Z7706 u92 92),Z3410,Z3410⟩⟩,⟨⟨Z830,Z4761,Z830,Z830⟩,⟨(R u29 (R u15 Z1565 15) 29),Z5998,(R u29 (R u15 Z1565 15) 29),(R u29 (R u15 Z1565 15) 29)⟩,⟨(R u113 Z2517 113),(R (R Z7068 u16 16) u80 80),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3672⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3761,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u84 Z923 84),Z4827,(R u84 Z923 84),(R u84 Z923 84)⟩,⟨(R (R Z1653 u80 80) u92 92),(R (R Z6110 u16 16) u80 80),(R (R Z1653 u80 80) u92 92),(R (R Z1653 u80 80) u92 92)⟩,⟨(R u113 Z2558 113),(R (R Z7188 u16 16) u80 80),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z189,Z4026,Z189,Z189⟩,⟨Z1128,Z5002,Z1128,Z1128⟩,⟨Z1863,(R (R Z6344 u16 16) u80 80),Z1863,Z1863⟩,⟨(R u113 Z2921 113),(R (R Z7401 u16 16) u80 80),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z380,Z4349,Z380,Z380⟩,⟨Z1254,Z5442,Z1254,Z1254⟩,⟨(R u108 Z2166 108),Z6560,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨Z3246,(R (R Z7484 u16 16) u80 80),Z3246,Z3246⟩⟩,⟨⟨Z541,Z4533,Z541,Z541⟩,⟨(R u29 Z1470 29),Z5658,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2325 109),Z6810,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3493,(R Z7782 u54 54),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3830,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u84 Z968 84),Z4858,(R u84 Z968 84),(R u84 Z968 84)⟩,⟨(R u38 Z1723 38),Z6178,(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨(R u113 Z2613 113),Z7255,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u38 Z263 38),Z4074,(R u38 Z263 38),(R u38 Z263 38)⟩,⟨Z1151,Z5092,Z1151,Z1151⟩,⟨(R u103 Z2006 103),Z6410,(R u103 Z2006 103),(R u103 Z2006 103)⟩,⟨(R Z2997 u126 126),(R (R (R Z7422 u16 16) u64 64) u80 80),(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨(R Z429 u13 13),Z4384,(R Z429 u13 13),(R Z429 u13 13)⟩,⟨Z1321,Z5493,Z1321,Z1321⟩,⟨(R Z2211 u44 44),Z6614,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨Z3321,(R Z7607 u54 54),Z3321,Z3321⟩⟩,⟨⟨Z579,Z4654,Z579,Z579⟩,⟨(R u93 Z1495 93),Z5733,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z6848,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,Z3540⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3877,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u84 Z1031 84),Z4915,(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨(R u103 Z1796 103),Z6248,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u113 Z2720 113),(R (R Z7299 u16 16) u80 80),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R Z297 u102 102),Z4132,(R Z297 u102 102),(R Z297 u102 102)⟩,⟨Z1184,Z5122,Z1184,Z1184⟩,⟨(R u103 Z2029 103),Z6456,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R u124 Z3034 124),(R (R (R Z7440 u16 16) u80 80) u92 92),(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨Z478,Z4428,Z478,Z478⟩,⟨Z1360,Z5535,Z1360,Z1360⟩,⟨(R u108 Z2273 108),(R (R Z6716 u16 16) u80 80),(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨Z3372,(R Z7684 u64 64),Z3372,Z3372⟩⟩,⟨⟨(R (R (R Z695 u13 13) u16 16) u46 46),Z4738,(R (R (R Z695 u13 13) u16 16) u46 46),(R (R (R Z695 u13 13) u16 16) u46 46)⟩,⟨(R u93 Z1527 93),Z5964,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u49 Z2505 49),(R (R Z6934 u16 16) u80 80),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3618⟩⟩,⟨⟨⟨Z148,Z3979,Z148,Z148⟩,⟨(R u93 Z1076 93),Z4972,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R Z1839 u44 44),(R (R (R Z6306 u16 16) u80 80) u92 92),(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨(R u103 Z2829 103),(R Z7345 u92 92),(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R u103 Z345 103),Z4171,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨(R u56 Z1211 56),Z5173,(R u56 Z1211 56),(R u56 Z1211 56)⟩,⟨(R u45 Z2084 45),(R Z6504 u92 92),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u124 (R Z3100 u92 92) 124),(R (R (R Z7460 u16 16) u64 64) u80 80),(R u124 (R Z3100 u92 92) 124),(R u124 (R Z3100 u92 92) 124)⟩⟩,⟨⟨Z507,Z4486,Z507,Z507⟩,⟨(R Z1407 u92 92),Z5598,(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u45 Z2302 45),Z6771,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3433,(R (R Z7722 u64 64) u92 92),Z3433,Z3433⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4799,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u29 (R u15 Z1569 15) 29),Z6014,(R u29 (R u15 Z1569 15) 29),(R u29 (R u15 Z1569 15) 29)⟩,⟨Z2522,(R (R Z7072 u16 16) u80 80),Z2522,Z2522⟩,Z3707⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3719,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z883,Z4806,Z883,Z883⟩,⟨(R u93 Z1592 93),Z6046,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2531 49),(R (R Z7078 u16 16) u80 80),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R Z166 u20 20),Z3996,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z1095,Z4980,Z1095,Z1095⟩,⟨(R u108 Z1849 108),(R (R Z6316 u16 16) u80 80),(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R Z2835 u120 120),(R Z7361 u64 64),(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨Z357,Z4313,Z357,Z357⟩,⟨(R u84 Z1228 84),Z5419,(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨(R u109 Z2122 109),(R Z6528 u92 92),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R (R u62 (R (R Z3180 u54 54) u61 61) 62) u64 64),(R (R Z7466 u16 16) u80 80),(R (R u62 (R (R Z3180 u54 54) u61 61) 62) u64 64),(R (R u62 (R (R Z3180 u54 54) u61 61) 62) u64 64)⟩⟩,⟨⟨Z512,Z4495,Z512,Z512⟩,⟨Z1412,Z5610,Z1412,Z1412⟩,⟨(R u109 Z2314 109),(R (R Z6781 u16 16) u80 80),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3455,(R Z7740 u64 64),Z3455,Z3455⟩⟩⟩,⟨⟨⟨Z35,Z3773,Z35,Z35⟩,⟨Z929,Z4837,Z929,Z929⟩,⟨(R (R Z1658 u80 80) u92 92),Z6130,(R (R Z1658 u80 80) u92 92),(R (R Z1658 u80 80) u92 92)⟩,⟨(R u49 Z2578 49),(R (R Z7194 u16 16) u80 80),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u65 Z227 65),Z4048,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1138,Z5014,Z1138,Z1138⟩,⟨(R u109 (R u103 Z1911 103) 109),(R Z6360 u92 92),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2942,(R (R Z7409 u16 16) u80 80),Z2942,Z2942⟩⟩,⟨⟨Z392,Z4368,Z392,Z392⟩,⟨(R u93 Z1281 93),Z5453,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u108 Z2176 108),Z6578,(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨Z3261,(R Z7511 u64 64),Z3261,Z3261⟩⟩,⟨⟨Z558,Z4551,Z558,Z558⟩,⟨(R u93 Z1484 93),Z5671,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2362 109),(R Z6830 u92 92),(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3501,(R Z7808 u54 54),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3854,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z979,Z4884,Z979,Z979⟩,⟨Z1736,Z6196,Z1736,Z1736⟩,⟨Z2628,(R Z7267 u54 54),Z2628,Z2628⟩⟩,⟨⟨Z268,Z4080,Z268,Z268⟩,⟨Z1164,Z5102,Z1164,Z1164⟩,⟨(R u103 Z2012 103),Z6420,(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨Z3018,(R (R Z7428 u16 16) u80 80),Z3018,Z3018⟩⟩,⟨⟨Z455,Z4402,Z455,Z455⟩,⟨Z1330,Z5510,Z1330,Z1330⟩,⟨(R u108 Z2220 108),Z6660,(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨Z3327,(R (R Z7626 u54 54) u64 64),Z3327,Z3327⟩⟩,⟨⟨(R u108 Z595 108),Z4672,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨Z1500,Z5769,Z1500,Z1500⟩,⟨(R (R (R Z2457 u16 16) u44 44) u46 46),(R Z6858 u54 54),(R (R (R Z2457 u16 16) u44 44) u46 46),(R (R (R Z2457 u16 16) u44 44) u46 46)⟩,Z3575⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3882,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R (R u84 Z1039 84) u92 92),Z4954,(R (R u84 Z1039 84) u92 92),(R (R u84 Z1039 84) u92 92)⟩,⟨Z1818,Z6272,Z1818,Z1818⟩,⟨(R (R (R Z2784 u102 102) u120 120) u126 126),(R (R Z7305 u16 16) u80 80),(R (R (R Z2784 u102 102) u120 120) u126 126),(R (R (R Z2784 u102 102) u120 120) u126 126)⟩⟩,⟨⟨(R u15 Z305 15),Z4139,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1196,Z5133,Z1196,Z1196⟩,⟨(R u38 Z2045 38),Z6470,(R u38 Z2045 38),(R u38 Z2045 38)⟩,⟨Z3051,(R (R Z7445 u16 16) u80 80),Z3051,Z3051⟩⟩,⟨⟨Z491,Z4447,Z491,Z491⟩,⟨Z1370,Z5546,Z1370,Z1370⟩,⟨(R u124 (R u108 Z2278 108) 124),(R Z6753 u92 92),(R u124 (R u108 Z2278 108) 124),(R u124 (R u108 Z2278 108) 124)⟩,⟨Z3388,(R (R Z7692 u54 54) u92 92),Z3388,Z3388⟩⟩,⟨⟨(R Z721 u80 80),Z4745,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u93 Z1534 93),Z5976,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u113 Z2510 113),(R (R (R Z6941 u16 16) u54 54) u80 80),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3642⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3738,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z905 u20 20),Z4813,(R Z905 u20 20),(R Z905 u20 20)⟩,⟨(R Z1628 u64 64),Z6064,(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u113 Z2551 113),(R Z7158 u54 54),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u84 Z179 84),Z4005,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R Z1117 u54 54),Z4990,(R Z1117 u54 54),(R Z1117 u54 54)⟩,⟨Z1854,(R (R Z6328 u16 16) u80 80),Z1854,Z1854⟩,⟨(R u56 Z2859 56),(R Z7376 u64 64),(R u56 Z2859 56),(R u56 Z2859 56)⟩⟩,⟨⟨Z365,Z4326,Z365,Z365⟩,⟨(R u84 Z1233 84),Z5425,(R u84 Z1233 84),(R u84 Z1233 84)⟩,⟨Z2144,Z6540,Z2144,Z2144⟩,⟨Z3211,(R (R Z7476 u16 16) u80 80),Z3211,Z3211⟩⟩,⟨⟨Z522,Z4512,Z522,Z522⟩,⟨Z1425,Z5633,Z1425,Z1425⟩,⟨(R u109 Z2318 109),(R (R Z6785 u16 16) u80 80),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3462,(R Z7754 u54 54),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3797,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z954,Z4843,Z954,Z954⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6146,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2589 49),(R (R Z7200 u16 16) u80 80),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z247,Z4062,Z247,Z247⟩,⟨Z1143,Z5042,Z1143,Z1143⟩,⟨(R u38 Z1937 38),Z6378,(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨(R u62 Z2963 62),(R (R Z7413 u16 16) u80 80),(R u62 Z2963 62),(R u62 Z2963 62)⟩⟩,⟨⟨(R Z401 u80 80),Z4376,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨(R u93 Z1293 93),Z5463,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2180,Z6588,Z2180,Z2180⟩,⟨Z3300,Z7576,Z3300,Z3300⟩⟩,⟨⟨Z562,Z4568,Z562,Z562⟩,⟨(R u93 Z1488 93),Z5697,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2385 45),(R (R Z6838 u64 64) u92 92),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3519,(R Z7834 u54 54),Z3519,Z3519⟩⟩⟩,⟨⟨⟨Z88,Z3861,Z88,Z88⟩,⟨(R u84 Z1018 84),Z4897,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1762,Z6210,Z1762,Z1762⟩,⟨(R u124 (R u84 Z2669 84) 124),(R Z7291 u64 64),(R u124 (R u84 Z2669 84) 124),(R u124 (R u84 Z2669 84) 124)⟩⟩,⟨⟨Z284,Z4095,Z284,Z284⟩,⟨Z1171,Z5109,Z1171,Z1171⟩,⟨(R u103 Z2021 103),Z6434,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R Z3023 u60 60),(R (R Z7432 u16 16) u80 80),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨Z466,Z4420,Z466,Z466⟩,⟨Z1353,Z5521,Z1353,Z1353⟩,⟨(R u108 Z2225 108),(R Z6676 u54 54),(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨Z3335,(R Z7647 u54 54),Z3335,Z3335⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4692,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u62 (R u29 Z1504 29) 62),Z5782,(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨(R u108 Z2466 108),(R Z6874 u54 54),(R u108 Z2466 108),(R u108 Z2466 108)⟩,Z3586⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3886,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u29 Z1044 29),Z4960,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1824,Z6288,Z1824,Z1824⟩,⟨(R u56 Z2789 56),Z7328,(R u56 Z2789 56),(R u56 Z2789 56)⟩⟩,⟨⟨(R Z323 u39 39),Z4151,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1200,Z5142,Z1200,Z1200⟩,⟨(R u56 Z2049 56),Z6480,(R u56 Z2049 56),(R u56 Z2049 56)⟩,⟨(R u124 Z3083 124),(R (R Z7451 u16 16) u80 80),(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨Z498,Z4466,Z498,Z498⟩,⟨Z1381,Z5572,Z1381,Z1381⟩,⟨(R u124 (R u108 Z2282 108) 124),Z6758,(R u124 (R u108 Z2282 108) 124),(R u124 (R u108 Z2282 108) 124)⟩,⟨Z3395,(R Z7699 u92 92),Z3395,Z3395⟩⟩,⟨⟨(R (R u15 (R Z747 u13 13) 15) u16 16),Z4755,(R (R u15 (R Z747 u13 13) 15) u16 16),(R (R u15 (R Z747 u13 13) 15) u16 16)⟩,⟨(R u29 (R u15 Z1556 15) 29),Z5992,(R u29 (R u15 Z1556 15) 29),(R u29 (R u15 Z1556 15) 29)⟩,⟨(R u113 Z2514 113),Z7055,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3651⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3758,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u84 Z920 84),Z4820,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R (R Z1632 u16 16) u64 64),Z6086,(R (R Z1632 u16 16) u64 64),(R (R Z1632 u16 16) u64 64)⟩,⟨(R u113 Z2555 113),Z7175,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z185,Z4012,Z185,Z185⟩,⟨(R Z1121 u54 54),Z4996,(R Z1121 u54 54),(R Z1121 u54 54)⟩,⟨(R u108 Z1858 108),(R (R Z6336 u16 16) u80 80),(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨(R (R u56 (R Z2866 u54 54) 56) u64 64),(R (R Z7398 u16 16) u80 80),(R (R u56 (R Z2866 u54 54) 56) u64 64),(R (R u56 (R Z2866 u54 54) 56) u64 64)⟩⟩,⟨⟨(R Z374 u16 16),Z4332,(R Z374 u16 16),(R Z374 u16 16)⟩,⟨Z1241,Z5433,Z1241,Z1241⟩,⟨(R (R Z2159 u44 44) u46 46),Z6554,(R (R Z2159 u44 44) u46 46),(R (R Z2159 u44 44) u46 46)⟩,⟨(R Z3237 u61 61),(R (R (R Z7480 u16 16) u54 54) u80 80),(R Z3237 u61 61),(R Z3237 u61 61)⟩⟩,⟨⟨(R u15 Z530 15),Z4530,(R u15 Z530 15),(R u15 Z530 15)⟩,⟨(R (R Z1439 u20 20) u60 60),Z5653,(R (R Z1439 u20 20) u60 60),(R (R Z1439 u20 20) u60 60)⟩,⟨(R u109 Z2322 109),(R (R Z6791 u16 16) u80 80),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3467,(R Z7771 u54 54),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3826,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z960 u20 20),Z4852,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6164,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2604 113),(R Z7240 u92 92),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u38 Z260 38),Z4070,(R u38 Z260 38),(R u38 Z260 38)⟩,⟨Z1147,Z5089,Z1147,Z1147⟩,⟨(R (R (R u38 Z1949 38) u46 46) u54 54),Z6402,(R (R (R u38 Z1949 38) u46 46) u54 54),(R (R (R u38 Z1949 38) u46 46) u54 54)⟩,⟨(R u124 Z2976 124),(R (R (R Z7418 u16 16) u54 54) u80 80),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨(R Z405 u80 80),Z4380,(R Z405 u80 80),(R Z405 u80 80)⟩,⟨Z1309,Z5472,Z1309,Z1309⟩,⟨Z2206,Z6606,Z2206,Z2206⟩,⟨Z3318,Z7589,Z3318,Z3318⟩⟩,⟨⟨Z567,Z4588,Z567,Z567⟩,⟨(R u93 Z1492 93),Z5712,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 (R u15 Z2398 15) 45),(R Z6843 u54 54),(R u45 (R u15 Z2398 15) 45),(R u45 (R u15 Z2398 15) 45)⟩,Z3531⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3874,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u84 Z1025 84),Z4909,(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨(R Z1788 u39 39),Z6228,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2713 113),(R (R (R Z7296 u16 16) u80 80) u92 92),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z294,Z4118,Z294,Z294⟩,⟨Z1180,Z5116,Z1180,Z1180⟩,⟨(R u103 Z2026 103),(R Z6448 u64 64),(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨(R u124 Z3030 124),(R (R (R Z7436 u16 16) u80 80) u92 92),(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨Z473,Z4425,Z473,Z473⟩,⟨(R Z1357 u92 92),Z5527,(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R u108 Z2269 108),Z6696,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨Z3352,(R Z7678 u54 54),Z3352,Z3352⟩⟩,⟨⟨(R (R Z692 u13 13) u16 16),Z4733,(R (R Z692 u13 13) u16 16),(R (R Z692 u13 13) u16 16)⟩,⟨(R u29 Z1508 29),Z5856,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u108 Z2478 108),(R (R Z6902 u16 16) u80 80),(R u108 Z2478 108),(R u108 Z2478 108)⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3974,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u29 Z1057 29),Z4967,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1831,(R (R Z6300 u16 16) u80 80),Z1831,Z1831⟩,⟨(R u56 Z2796 56),Z7341,(R u56 Z2796 56),(R u56 Z2796 56)⟩⟩,⟨⟨(R u103 Z333 103),Z4166,(R u103 Z333 103),(R u103 Z333 103)⟩,⟨(R u56 Z1205 56),Z5151,(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨(R u103 Z2065 103),(R Z6498 u92 92),(R u103 Z2065 103),(R u103 Z2065 103)⟩,⟨(R u124 (R u108 Z3090 108) 124),(R (R (R Z7456 u16 16) u54 54) u80 80),(R u124 (R u108 Z3090 108) 124),(R u124 (R u108 Z3090 108) 124)⟩⟩,⟨⟨Z503,Z4471,Z503,Z503⟩,⟨Z1401,Z5588,Z1401,Z1401⟩,⟨(R u124 (R u108 Z2287 108) 124),(R (R Z6764 u16 16) u80 80),(R u124 (R u108 Z2287 108) 124),(R u124 (R u108 Z2287 108) 124)⟩,⟨Z3417,(R (R Z7707 u54 54) u92 92),Z3417,Z3417⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4762,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1566 29),Z6000,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2518 113),(R (R Z7069 u16 16) u80 80),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3674⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3762,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u84 Z924 84),Z4828,(R u84 Z924 84),(R u84 Z924 84)⟩,⟨(R Z1654 u92 92),(R (R Z6112 u16 16) u80 80),(R Z1654 u92 92),(R Z1654 u92 92)⟩,⟨Z2574,(R (R Z7190 u16 16) u80 80),Z2574,Z2574⟩⟩,⟨⟨(R u1 Z195 1),Z4030,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1132,Z5005,Z1132,Z1132⟩,⟨Z1867,(R (R (R Z6346 u16 16) u64 64) u80 80),Z1867,Z1867⟩,⟨(R u113 Z2927 113),(R (R Z7402 u16 16) u80 80),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z383,Z4350,Z383,Z383⟩,⟨(R u29 Z1255 29),Z5443,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2170,Z6564,Z2170,Z2170⟩,⟨Z3255,(R (R (R Z7485 u16 16) u64 64) u80 80),Z3255,Z3255⟩⟩,⟨⟨Z542,Z4534,Z542,Z542⟩,⟨(R u29 Z1473 29),Z5662,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2326 109),(R Z6813 u54 54),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3495,(R Z7786 u64 64),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3847,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u84 Z969 84),Z4861,(R u84 Z969 84),(R u84 Z969 84)⟩,⟨(R u38 Z1724 38),Z6180,(R u38 Z1724 38),(R u38 Z1724 38)⟩,⟨(R u113 Z2614 113),(R Z7256 u64 64),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z264,Z4075,Z264,Z264⟩,⟨Z1154,Z5095,Z1154,Z1154⟩,⟨(R u103 Z2008 103),Z6412,(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨Z2999,(R (R (R Z7423 u16 16) u80 80) u92 92),Z2999,Z2999⟩⟩,⟨⟨(R u65 Z434 65),Z4394,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1322,Z5494,Z1322,Z1322⟩,⟨(R Z2212 u44 44),Z6616,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3323,Z7609,Z3323,Z3323⟩⟩,⟨⟨(R (R Z587 u16 16) u44 44),Z4655,(R (R Z587 u16 16) u44 44),(R (R Z587 u16 16) u44 44)⟩,⟨(R u93 Z1496 93),Z5737,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2420 109),Z6850,(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3555⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3878,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u84 Z1034 84),Z4916,(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨Z1800,(R Z6252 u92 92),Z1800,Z1800⟩,⟨Z2731,(R (R Z7301 u16 16) u80 80),Z2731,Z2731⟩⟩,⟨⟨(R Z298 u102 102),Z4134,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1186,Z5126,Z1186,Z1186⟩,⟨Z2030,Z6458,Z2030,Z2030⟩,⟨(R u124 Z3035 124),(R (R (R Z7441 u16 16) u80 80) u92 92),(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨Z480,Z4430,Z480,Z480⟩,⟨Z1362,Z5536,Z1362,Z1362⟩,⟨(R u124 (R u108 Z2274 108) 124),(R (R Z6733 u16 16) u80 80),(R u124 (R u108 Z2274 108) 124),(R u124 (R u108 Z2274 108) 124)⟩,⟨Z3373,(R Z7686 u64 64),Z3373,Z3373⟩⟩,⟨⟨Z715,Z4739,Z715,Z715⟩,⟨(R u93 Z1528 93),Z5968,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2506 113),(R (R (R Z6935 u16 16) u80 80) u92 92),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3619⟩⟩,⟨⟨⟨Z159,Z3980,Z159,Z159⟩,⟨(R u93 Z1077 93),Z4973,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R Z1840 u44 44),(R (R (R Z6308 u16 16) u80 80) u92 92),(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨(R u103 Z2830 103),(R (R Z7352 u64 64) u92 92),(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨(R Z347 u79 79),Z4172,(R Z347 u79 79),(R Z347 u79 79)⟩,⟨Z1215,Z5178,Z1215,Z1215⟩,⟨(R u45 Z2090 45),(R Z6512 u92 92),(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R (R Z7462 u16 16) u80 80),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z508,Z4487,Z508,Z508⟩,⟨(R Z1408 u92 92),Z5601,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u45 Z2303 45),Z6773,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3434,(R (R (R Z7726 u54 54) u64 64) u92 92),Z3434,Z3434⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4800,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1580 93),Z6024,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2524 49),(R (R Z7073 u16 16) u80 80),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3733,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z900,Z4807,Z900,Z900⟩,⟨(R u93 Z1594 93),Z6054,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2532 49),(R (R Z7080 u16 16) u80 80),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R Z167 u20 20),Z3998,(R Z167 u20 20),(R Z167 u20 20)⟩,⟨Z1098,Z4981,Z1098,Z1098⟩,⟨Z1851,(R (R Z6318 u16 16) u80 80),Z1851,Z1851⟩,⟨(R u56 Z2846 56),(R Z7369 u64 64),(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨Z359,Z4314,Z359,Z359⟩,⟨Z1229,Z5420,Z1229,Z1229⟩,⟨(R u109 Z2128 109),Z6534,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R (R u62 (R (R Z3181 u46 46) u61 61) 62) u64 64),(R (R (R Z7467 u16 16) u64 64) u80 80),(R (R u62 (R (R Z3181 u46 46) u61 61) 62) u64 64),(R (R u62 (R (R Z3181 u46 46) u61 61) 62) u64 64)⟩⟩,⟨⟨(R u15 Z513 15),Z4496,(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1414,Z5611,Z1414,Z1414⟩,⟨(R u109 Z2315 109),(R (R (R Z6782 u16 16) u80 80) u92 92),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3456,Z7742,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3774,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z934,Z4838,Z934,Z934⟩,⟨Z1659,Z6134,Z1659,Z1659⟩,⟨(R u49 Z2579 49),(R (R Z7196 u16 16) u80 80),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u65 Z232 65),Z4050,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1139,Z5016,Z1139,Z1139⟩,⟨(R u109 (R u103 Z1912 103) 109),Z6362,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2946,(R (R (R Z7410 u16 16) u64 64) u80 80),Z2946,Z2946⟩⟩,⟨⟨Z395,Z4370,Z395,Z395⟩,⟨(R u93 Z1286 93),Z5454,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u108 Z2177 108),Z6580,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨Z3263,(R Z7552 u54 54),Z3263,Z3263⟩⟩,⟨⟨(R Z559 u79 79),Z4552,(R Z559 u79 79),(R Z559 u79 79)⟩,⟨(R u93 Z1485 93),Z5687,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R (R Z2381 u102 102) u126 126),(R Z6831 u92 92),(R (R Z2381 u102 102) u126 126),(R (R Z2381 u102 102) u126 126)⟩,⟨Z3503,(R Z7809 u54 54),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3855,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z980,Z4888,Z980,Z980⟩,⟨(R Z1759 u102 102),Z6198,(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R u56 Z2634 56),(R Z7271 u64 64),(R u56 Z2634 56),(R u56 Z2634 56)⟩⟩,⟨⟨Z275,Z4082,Z275,Z275⟩,⟨Z1167,Z5103,Z1167,Z1167⟩,⟨(R u103 Z2013 103),Z6426,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨Z3019,(R (R (R Z7429 u16 16) u54 54) u80 80),Z3019,Z3019⟩⟩,⟨⟨Z459,Z4403,Z459,Z459⟩,⟨Z1332,Z5515,Z1332,Z1332⟩,⟨(R u108 Z2222 108),Z6662,(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨Z3328,(R Z7629 u64 64),Z3328,Z3328⟩⟩,⟨⟨(R u108 Z600 108),Z4675,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R u29 Z1501 29),Z5773,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R (R (R (R Z2458 u16 16) u44 44) u46 46) u64 64),(R Z6862 u64 64),(R (R (R (R Z2458 u16 16) u44 44) u46 46) u64 64),(R (R (R (R Z2458 u16 16) u44 44) u46 46) u64 64)⟩,Z3581⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3883,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R (R u84 Z1040 84) u92 92),Z4955,(R (R u84 Z1040 84) u92 92),(R (R u84 Z1040 84) u92 92)⟩,⟨Z1819,(R Z6276 u54 54),Z1819,Z1819⟩,⟨(R (R Z2785 u102 102) u126 126),(R (R (R Z7306 u16 16) u64 64) u80 80),(R (R Z2785 u102 102) u126 126),(R (R Z2785 u102 102) u126 126)⟩⟩,⟨⟨(R u15 Z308 15),Z4142,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1197,Z5137,Z1197,Z1197⟩,⟨(R u56 (R u38 Z2046 38) 56),Z6472,(R u56 (R u38 Z2046 38) 56),(R u56 (R u38 Z2046 38) 56)⟩,⟨(R u124 Z3079 124),(R (R Z7447 u16 16) u80 80),(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨Z492,Z4450,Z492,Z492⟩,⟨Z1374,Z5550,Z1374,Z1374⟩,⟨(R u108 Z2279 108),Z6754,(R u108 Z2279 108),(R u108 Z2279 108)⟩,⟨Z3390,(R Z7695 u92 92),Z3390,Z3390⟩⟩,⟨⟨Z722,Z4746,Z722,Z722⟩,⟨Z1553,Z5980,Z1553,Z1553⟩,⟨(R u113 Z2511 113),(R (R Z6944 u16 16) u80 80),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3644⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3739,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z906 u20 20),Z4814,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R (R Z1629 u16 16) u64 64),Z6066,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u113 Z2552 113),(R (R Z7166 u54 54) u64 64),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u84 Z181 84),Z4006,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R Z1118 u54 54),Z4991,(R Z1118 u54 54),(R Z1118 u54 54)⟩,⟨(R u108 Z1855 108),(R (R (R Z6330 u16 16) u54 54) u80 80),(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R (R u56 (R Z2861 u54 54) 56) u64 64),(R Z7383 u54 54),(R (R u56 (R Z2861 u54 54) 56) u64 64),(R (R u56 (R Z2861 u54 54) 56) u64 64)⟩⟩,⟨⟨Z366,Z4328,Z366,Z366⟩,⟨Z1235,Z5426,Z1235,Z1235⟩,⟨Z2156,Z6546,Z2156,Z2156⟩,⟨(R (R Z3233 u61 61) u64 64),(R (R Z7477 u16 16) u80 80),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u15 Z524 15),Z4516,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R (R Z1435 u20 20) u60 60),Z5638,(R (R Z1435 u20 20) u60 60),(R (R Z1435 u20 20) u60 60)⟩,⟨(R u109 Z2319 109),(R (R Z6787 u16 16) u80 80),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3463,(R Z7758 u64 64),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3799,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z957 u20 20),Z4844,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6148,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2590 49),(R (R (R Z7201 u16 16) u64 64) u80 80),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z250,Z4064,Z250,Z250⟩,⟨Z1144,Z5046,Z1144,Z1144⟩,⟨(R (R (R u38 Z1945 38) u46 46) u54 54),(R Z6384 u54 54),(R (R (R u38 Z1945 38) u46 46) u54 54),(R (R (R u38 Z1945 38) u46 46) u54 54)⟩,⟨(R u62 Z2964 62),(R (R Z7414 u16 16) u80 80),(R u62 Z2964 62),(R u62 Z2964 62)⟩⟩,⟨⟨Z402,Z4377,Z402,Z402⟩,⟨(R u93 Z1299 93),Z5466,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2182,Z6592,Z2182,Z2182⟩,⟨(R u124 Z3309 124),(R Z7577 u64 64),(R u124 Z3309 124),(R u124 Z3309 124)⟩⟩,⟨⟨(R Z563 u79 79),Z4571,(R Z563 u79 79),(R Z563 u79 79)⟩,⟨(R u93 Z1489 93),Z5701,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 (R u15 Z2386 15) 45),Z6839,(R u45 (R u15 Z2386 15) 45),(R u45 (R u15 Z2386 15) 45)⟩,Z3524⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3866,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u84 Z1019 84),Z4906,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R Z1763 u102 102),(R Z6216 u54 54),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u124 (R u84 Z2674 84) 124),(R (R Z7293 u16 16) u80 80),(R u124 (R u84 Z2674 84) 124),(R u124 (R u84 Z2674 84) 124)⟩⟩,⟨⟨Z285,Z4100,Z285,Z285⟩,⟨Z1172,Z5110,Z1172,Z1172⟩,⟨(R u103 Z2022 103),Z6436,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u124 Z3026 124),(R (R (R Z7433 u16 16) u64 64) u80 80),(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨Z469,Z4422,Z469,Z469⟩,⟨(R Z1354 u92 92),Z5522,(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨Z2230,(R Z6680 u54 54),Z2230,Z2230⟩,⟨Z3337,(R Z7651 u64 64),Z3337,Z3337⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4706,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1505 29),Z5838,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u108 Z2467 108),(R Z6875 u54 54),(R u108 Z2467 108),(R u108 Z2467 108)⟩,Z3589⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3922,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u29 Z1050 29),Z4961,(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z1825,(R (R Z6294 u16 16) u80 80),Z1825,Z1825⟩,⟨(R u56 Z2791 56),(R Z7332 u92 92),(R u56 Z2791 56),(R u56 Z2791 56)⟩⟩,⟨⟨Z329,Z4152,Z329,Z329⟩,⟨Z1201,Z5143,Z1201,Z1201⟩,⟨(R u56 Z2050 56),Z6484,(R u56 Z2050 56),(R u56 Z2050 56)⟩,⟨(R u124 (R u108 Z3084 108) 124),(R (R (R Z7452 u16 16) u64 64) u80 80),(R u124 (R u108 Z3084 108) 124),(R u124 (R u108 Z3084 108) 124)⟩⟩,⟨⟨Z499,Z4468,Z499,Z499⟩,⟨Z1383,Z5576,Z1383,Z1383⟩,⟨(R u124 (R u108 Z2284 108) 124),(R Z6759 u54 54),(R u124 (R u108 Z2284 108) 124),(R u124 (R u108 Z2284 108) 124)⟩,⟨Z3401,(R (R Z7700 u54 54) u92 92),Z3401,Z3401⟩⟩,⟨⟨(R (R u15 (R Z748 u13 13) 15) u16 16),Z4757,(R (R u15 (R Z748 u13 13) 15) u16 16),(R (R u15 (R Z748 u13 13) 15) u16 16)⟩,⟨(R u29 Z1557 29),Z5994,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2515 113),Z7056,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3656⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3759,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u84 Z921 84),Z4821,(R u84 Z921 84),(R u84 Z921 84)⟩,⟨Z1641,Z6106,Z1641,Z1641⟩,⟨(R u113 Z2556 113),Z7180,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u84 Z186 84),Z4022,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨Z1122,Z4997,Z1122,Z1122⟩,⟨(R u108 Z1859 108),(R (R Z6340 u16 16) u80 80),(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u49 Z2895 49),(R (R Z7399 u16 16) u80 80),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R Z377 u16 16),Z4346,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R u84 Z1244 84),Z5436,(R u84 Z1244 84),(R u84 Z1244 84)⟩,⟨(R Z2161 u46 46),Z6556,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨Z3242,(R (R (R Z7481 u16 16) u54 54) u80 80),Z3242,Z3242⟩⟩,⟨⟨(R u15 Z531 15),Z4531,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u29 Z1468 29),Z5656,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2323 109),(R (R (R Z6792 u16 16) u64 64) u80 80),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3488,Z7774,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3827,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z962,Z4853,Z962,Z962⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z6174 u16 16) u80 80),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2605 113),(R (R Z7243 u54 54) u92 92),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z261,Z4072,Z261,Z261⟩,⟨Z1148,Z5090,Z1148,Z1148⟩,⟨(R (R (R u38 Z1950 38) u46 46) u54 54),Z6404,(R (R (R u38 Z1950 38) u46 46) u54 54),(R (R (R u38 Z1950 38) u46 46) u54 54)⟩,⟨(R u124 Z2987 124),(R (R Z7419 u16 16) u80 80),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨(R u1 Z408 1),Z4382,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1311,Z5488,Z1311,Z1311⟩,⟨Z2209,Z6608,Z2209,Z2209⟩,⟨Z3319,Z7597,Z3319,Z3319⟩⟩,⟨⟨Z568,Z4650,Z568,Z568⟩,⟨(R u93 Z1493 93),Z5716,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z6844,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,Z3536⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3875,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u84 Z1027 84),Z4910,(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨Z1789,(R (R Z6234 u16 16) u80 80),Z1789,Z1789⟩,⟨(R u113 Z2714 113),(R (R Z7297 u16 16) u80 80),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R Z295 u102 102),Z4130,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1181,Z5117,Z1181,Z1181⟩,⟨(R u103 Z2027 103),(R Z6452 u92 92),(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨(R u124 Z3031 124),(R (R (R Z7438 u16 16) u80 80) u92 92),(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨Z475,Z4426,Z475,Z475⟩,⟨Z1358,Z5531,Z1358,Z1358⟩,⟨(R u124 (R u108 Z2271 108) 124),Z6704,(R u124 (R u108 Z2271 108) 124),(R u124 (R u108 Z2271 108) 124)⟩,⟨Z3357,(R (R Z7681 u54 54) u64 64),Z3357,Z3357⟩⟩,⟨⟨(R (R (R Z693 u13 13) u16 16) u46 46),Z4736,(R (R (R Z693 u13 13) u16 16) u46 46),(R (R (R Z693 u13 13) u16 16) u46 46)⟩,⟨(R u62 (R u29 Z1509 29) 62),Z5954,(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨(R Z2485 u80 80),(R (R Z6917 u16 16) u80 80),(R Z2485 u80 80),(R Z2485 u80 80)⟩,Z3614⟩⟩,⟨⟨⟨Z141,Z3976,Z141,Z141⟩,⟨Z1065,Z4968,Z1065,Z1065⟩,⟨Z1834,(R (R Z6302 u16 16) u80 80),Z1834,Z1834⟩,⟨(R u103 Z2827 103),(R Z7342 u64 64),(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨(R u103 Z336 103),Z4168,(R u103 Z336 103),(R u103 Z336 103)⟩,⟨Z1209,Z5152,Z1209,Z1209⟩,⟨(R (R Z2082 u102 102) u120 120),(R Z6500 u92 92),(R (R Z2082 u102 102) u120 120),(R (R Z2082 u102 102) u120 120)⟩,⟨(R u124 (R u108 Z3092 108) 124),(R (R Z7458 u16 16) u80 80),(R u124 (R u108 Z3092 108) 124),(R u124 (R u108 Z3092 108) 124)⟩⟩,⟨⟨Z504,Z4472,Z504,Z504⟩,⟨Z1404,Z5593,Z1404,Z1404⟩,⟨(R u124 (R u108 Z2288 108) 124),Z6769,(R u124 (R u108 Z2288 108) 124),(R u124 (R u108 Z2288 108) 124)⟩,⟨Z3422,(R (R Z7711 u64 64) u92 92),Z3422,Z3422⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4763,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 (R u15 Z1567 15) 29),Z6008,(R u29 (R u15 Z1567 15) 29),(R u29 (R u15 Z1567 15) 29)⟩,⟨(R u113 Z2519 113),(R (R Z7070 u16 16) u80 80),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3675⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3763,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u84 Z925 84),Z4831,(R u84 Z925 84),(R u84 Z925 84)⟩,⟨(R (R Z1655 u80 80) u92 92),Z6114,(R (R Z1655 u80 80) u92 92),(R (R Z1655 u80 80) u92 92)⟩,⟨Z2575,(R (R (R Z7191 u16 16) u80 80) u92 92),Z2575,Z2575⟩⟩,⟨⟨(R u1 Z206 1),Z4031,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1133,Z5006,Z1133,Z1133⟩,⟨Z1871,(R (R (R Z6348 u16 16) u64 64) u80 80),Z1871,Z1871⟩,⟨(R u113 Z2933 113),(R (R Z7403 u16 16) u80 80),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z385,Z4351,Z385,Z385⟩,⟨(R u29 Z1260 29),Z5444,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z2171,(R Z6568 u64 64),Z2171,Z2171⟩,⟨Z3258,(R (R Z7486 u16 16) u80 80),Z3258,Z3258⟩⟩,⟨⟨Z546,Z4535,Z546,Z546⟩,⟨(R u29 Z1474 29),Z5665,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2328 109),(R Z6824 u54 54),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3496,(R (R Z7790 u54 54) u64 64),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3848,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u84 Z970 84),Z4863,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨(R u38 Z1729 38),Z6184,(R u38 Z1729 38),(R u38 Z1729 38)⟩,⟨(R u113 Z2615 113),Z7257,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u38 Z265 38),Z4076,(R u38 Z265 38),(R u38 Z265 38)⟩,⟨Z1155,Z5096,Z1155,Z1155⟩,⟨(R u103 Z2009 103),Z6414,(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨Z3011,(R (R Z7424 u16 16) u80 80),Z3011,Z3011⟩⟩,⟨⟨(R u65 Z440 65),Z4398,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1323,Z5498,Z1323,Z1323⟩,⟨(R u108 Z2217 108),Z6620,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z3324,Z7610,Z3324,Z3324⟩⟩,⟨⟨(R (R Z588 u16 16) u44 44),Z4656,(R (R Z588 u16 16) u44 44),(R (R Z588 u16 16) u44 44)⟩,⟨(R u93 Z1497 93),Z5738,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 (R u103 Z2422 103) 109),(R Z6851 u54 54),(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,Z3566⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3879,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R (R u84 Z1036 84) u92 92),Z4920,(R (R u84 Z1036 84) u92 92),(R (R u84 Z1036 84) u92 92)⟩,⟨(R u103 Z1808 103),Z6256,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R (R (R Z2781 u102 102) u120 120) u126 126),(R (R (R Z7302 u16 16) u54 54) u80 80),(R (R (R Z2781 u102 102) u120 120) u126 126),(R (R (R Z2781 u102 102) u120 120) u126 126)⟩⟩,⟨⟨(R Z299 u102 102),Z4135,(R Z299 u102 102),(R Z299 u102 102)⟩,⟨Z1187,Z5127,Z1187,Z1187⟩,⟨(R u38 Z2041 38),Z6460,(R u38 Z2041 38),(R u38 Z2041 38)⟩,⟨Z3038,(R (R (R Z7442 u16 16) u80 80) u92 92),Z3038,Z3038⟩⟩,⟨⟨Z483,Z4432,Z483,Z483⟩,⟨Z1363,Z5537,Z1363,Z1363⟩,⟨(R u108 Z2275 108),(R Z6743 u54 54),(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨Z3382,(R Z7687 u64 64),Z3382,Z3382⟩⟩,⟨⟨(R Z718 u80 80),Z4740,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u93 Z1529 93),(R (R Z5970 u16 16) u80 80),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u113 Z2507 113),(R (R Z6936 u16 16) u80 80),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3620⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3990,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u93 Z1082 93),Z4974,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1845,(R (R Z6310 u16 16) u80 80),Z1845,Z1845⟩,⟨Z2831,Z7354,Z2831,Z2831⟩⟩,⟨⟨Z353,Z4186,Z353,Z353⟩,⟨(R u56 Z1216 56),Z5182,(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨(R u109 Z2110 109),(R (R Z6516 u54 54) u92 92),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R (R Z7463 u16 16) u54 54) u80 80),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z509,Z4492,Z509,Z509⟩,⟨(R Z1409 u92 92),Z5602,(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u45 Z2306 45),(R Z6774 u54 54),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3451,(R (R Z7729 u64 64) u92 92),Z3451,Z3451⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4801,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1581 93),(R Z6028 u64 64),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2525 49),(R (R Z7074 u16 16) u80 80),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3710⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32216 ok32216)
