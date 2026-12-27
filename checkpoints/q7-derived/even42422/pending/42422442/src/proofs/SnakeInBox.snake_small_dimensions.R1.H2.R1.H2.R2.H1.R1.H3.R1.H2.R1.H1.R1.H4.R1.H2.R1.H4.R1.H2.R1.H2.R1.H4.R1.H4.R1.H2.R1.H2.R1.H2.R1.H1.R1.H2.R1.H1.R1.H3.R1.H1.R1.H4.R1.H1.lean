import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H4_R1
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
private def s24872 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 139648580960286) (lf 57349) (lf 57349)) (node (lf 15637717129) (lf 972886381565771846) (lf 15637717129) (lf 15637717129)) (node (lf 119310502125705) (lf 7305739397988488773654) (lf 119310502125705) (lf 119310502125705)) (lf 16040911023)) (node (node (lf 11476770955) (lf 109964048269376) (lf 11476770955) (lf 11476770955)) (node (lf 401455) (lf 101164197019656) (lf 401455) (lf 401455)) (node (lf 9003002018649834291348) (lf 134154915053656) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 17248813248)) (node (node (lf 117110136348821) (lf 10403037198) (lf 117110136348821) (lf 117110136348821)) (node (lf 1405154423445291032) (lf 78074720927756) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 1827027) (lf 8707908134668730171440) (lf 1827027) (lf 1827027)) (lf 3162439)) (node (node (lf 1269907) (lf 16510050422) (lf 1269907) (lf 1269907)) (node (lf 17114325167) (lf 7231862345302922264590) (lf 17114325167) (lf 17114325167)) (node (lf 7315693605) (lf 1153056760509939822) (lf 7315693605) (lf 7315693605)) (lf 95667712540696))) (node (node (node (lf 2483200005) (lf 7896161321232462676012) (lf 2483200005) (lf 2483200005)) (node (lf 15772016811) (lf 1130533264412213352) (lf 15772016811) (lf 15772016811)) (node (lf 15772246155) (lf 134151425392676) (lf 15772246155) (lf 15772246155)) (lf 9224480056519836713138)) (node (node (lf 2080497675) (lf 1753174) (lf 2080497675) (lf 2080497675)) (node (lf 1089971177462849682) (lf 6494001586253917896712) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 135804116164807) (lf 8781532974780047196196) (lf 135804116164807) (lf 135804116164807)) (lf 3408145)) (node (node (lf 118207768879251) (lf 10403086356) (lf 118207768879251) (lf 118207768879251)) (node (lf 94905178124558540946620442) (lf 108861046964236) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 15101305045) (lf 8707755023276515573828) (lf 15101305045) (lf 15101305045)) (lf 3473761)) (node (node (lf 10551960982613777399822) (lf 1130537657895387172) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1153027620231151792) (lf 82473304375316) (lf 1153027620231151792) (lf 1153027620231151792)) (lf 7449944167) (lf 139648178307096))) (node (node (node (lf 1543577607) (lf 105564793733166) (lf 1543577607) (lf 1543577607)) (node (lf 130304812884133) (lf 8707493781512778776584) (lf 130304812884133) (lf 130304812884133)) (node (lf 1843401) (lf 127555160834096) (lf 1843401) (lf 1843401)) (lf 13798700558169410289718)) (node (node (lf 1225005487863463944) (lf 882790748243132424) (lf 1225005487863463944) (lf 1225005487863463944)) (node (lf 9002857885867424759972) (lf 1153022668803866632) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 48934106505241) (lf 9076590809066900946982) (lf 48934106505241) (lf 48934106505241)) (lf 3178789)) (node (node (lf 7896026205551422750854) (lf 1130493676490096662) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 9224227824150015983770) (lf 8781532961585907662860) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 14967038111) (lf 8560262136579375169606) (lf 14967038111) (lf 14967038111)) (lf 3457393)) (node (node (lf 15369412773) (lf 882802294390292528) (lf 15369412773) (lf 15369412773)) (node (lf 47833655336967) (lf 7969786154746709934100) (lf 47833655336967) (lf 47833655336967)) (lf 16040911015) (lf 98966515908636))) (node (node (node (lf 13356032135) (lf 116560312827956) (lf 13356032135) (lf 13356032135)) (node (lf 131403384971431) (lf 6493920521460625080328) (lf 131403384971431) (lf 131403384971431)) (node (lf 119311307530389) (lf 127556503011396) (lf 119311307530389) (lf 119311307530389)) (lf 2056427)) (node (node (lf 83417800140907063963435012) (lf 10403020812) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 135802102669463) (lf 8707836055084459556872) (lf 135802102669463) (lf 135802102669463)) (node (lf 123709622395033) (lf 9076626843361478115376) (lf 123709622395033) (lf 123709622395033)) (lf 3408183)) (node (node (lf 119307280507017) (lf 16845766704) (lf 119307280507017) (lf 119307280507017)) (node (lf 4362592287) (lf 7231799294908138962958) (lf 4362592287) (lf 4362592287)) (node (lf 1153045214564942040) (lf 8781713147352444665944) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3473791)) (node (node (lf 1035927981531652230) (lf 1130533261190987832) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 40136939708425) (lf 130851950936086) (lf 40136939708425) (lf 40136939708425)) (lf 7315742765) (lf 94568603549726)))) (node (node (node (node (lf 1138821) (lf 95669054717996) (lf 1138821) (lf 1138821)) (node (lf 15637880969) (lf 1071965573368102982) (lf 15637880969) (lf 15637880969)) (node (lf 13490495625) (lf 1153030366324899862) (lf 13490495625) (lf 13490495625)) (lf 7449976881)) (node (node (lf 1155085) (lf 117660629778496) (lf 1155085) (lf 1155085)) (node (lf 532529) (lf 127552476479496) (lf 532529) (lf 532529)) (node (lf 65426915254295) (lf 130857453863016) (lf 65426915254295) (lf 65426915254295)) (lf 3285391)) (node (node (lf 7822230218758660702340) (lf 1130504671069667342) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 12416639157) (lf 81373255860236) (lf 12416639157) (lf 12416639157)) (node (lf 1728715) (lf 1153055656837546032) (lf 1728715) (lf 1728715)) (lf 3342663)) (node (node (lf 10478164998020038606868) (lf 2097403) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 11806208975238779568176) (lf 1153018271159943182) (lf 11806208975238779568176) (lf 11806208975238779568176)) (lf 15906709733) (lf 100065759117336))) (node (node (node (lf 10000343173) (lf 117659287601196) (lf 10000343173) (lf 10000343173)) (node (lf 59926403964965) (lf 140753058881640) (lf 59926403964965) (lf 59926403964965)) (node (lf 1958091) (lf 101166210285606) (lf 1958091) (lf 1958091)) (lf 13724904574675183108148)) (node (node (lf 10671480971) (lf 698134917183275016) (lf 10671480971) (lf 10671480971)) (node (lf 33538930286629) (lf 9002758780282980319240) (lf 33538930286629) (lf 33538930286629)) (node (lf 135804116066455) (lf 9076689887159191650340) (lf 135804116066455) (lf 135804116066455)) (lf 3277077)) (node (node (lf 100615582834823) (lf 792718756500865044) (lf 100615582834823) (lf 100615582834823)) (node (lf 1548443) (lf 135249326424076) (lf 1548443) (lf 1548443)) (node (lf 6510338135) (lf 8560262135479863541828) (lf 6510338135) (lf 6510338135)) (lf 3162467)) (node (node (lf 999903581552459926) (lf 1130504672680280102) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 5704851525) (lf 101165002326036) (lf 5704851525) (lf 5704851525)) (lf 7986864231) (lf 6420241642551826022428))) (node (node (node (lf 4764852231) (lf 9371900848231422787630) (lf 4764852231) (lf 4764852231)) (node (lf 8707655931444491223180) (lf 78074452492296) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 14430150867) (lf 135251742343216) (lf 14430150867) (lf 14430150867)) (lf 140204310323383)) (node (node (lf 1543675923) (lf 1130522262853320712) (lf 1543675923) (lf 1543675923)) (node (lf 9002857885867424645268) (lf 8707745983091911983112) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 53332287234073) (lf 7969885243834116915238) (lf 53332287234073) (lf 53332287234073)) (lf 3326245)) (node (node (lf 48929945346069) (lf 1130511268676403222) (lf 48929945346069) (lf 48929945346069)) (node (lf 4094074925) (lf 8560262104693537964044) (lf 4094074925) (lf 4094074925)) (node (lf 1843297) (lf 9076770970644182138950) (lf 1843297) (lf 1843297)) (lf 3277173)) (node (node (lf 1026919682631049348) (lf 1130522265537675312) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 12027736550504451858438) (lf 1153040261795479572) (lf 12027736550504451858438) (lf 12027736550504451858438)) (lf 9076870068535266164902) (lf 100066027552796))) (node (node (node (lf 4899151881) (lf 105565330604086) (lf 4899151881) (lf 4899151881)) (node (lf 7010555477762724118670) (lf 1153002877594271752) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 121510599237781) (lf 135253084520516) (lf 121510599237781) (lf 121510599237781)) (lf 141304358953199)) (node (node (lf 117108257235091) (lf 1130511268005314572) (lf 117108257235091) (lf 117108257235091)) (node (lf 135801968320663) (lf 1153040260990173192) (lf 135801968320663) (lf 135801968320663)) (node (lf 1008925627771322520) (lf 8707746005082144538672) (lf 1008925627771322520) (lf 1008925627771322520)) (lf 3391803)) (node (node (lf 119309428007061) (lf 13288824902) (lf 119309428007061) (lf 119309428007061)) (node (lf 8523341879) (lf 91268994875406) (lf 8523341879) (lf 8523341879)) (node (lf 1892581) (lf 1153052360986968152) (lf 1892581) (lf 1892581)) (lf 7895909108658213191704)) (node (node (lf 15637733541) (lf 140754334187576) (lf 15637733541) (lf 15637733541)) (node (lf 57730333745221) (lf 6789140491931134230550) (lf 57730333745221) (lf 57730333745221)) (lf 130307833233580) (lf 98966650126366)))) (node (node (node (node (lf 1204363) (lf 9371756731943835041836) (lf 1204363) (lf 1204363)) (node (lf 1044936279761125512) (lf 140754334302278) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 15638143177) (lf 9076897045045469675542) (lf 15638143177) (lf 15638143177)) (lf 202317522337840)) (node (node (lf 3020136461) (lf 139650862661696) (lf 3020136461) (lf 3020136461)) (node (lf 12953460909) (lf 135249057988616) (lf 12953460909) (lf 12953460909)) (node (lf 103367511432038939215052822) (lf 134156257230956) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 3514795)) (node (node (lf 30238650343447) (lf 1130522263255973902) (lf 30238650343447) (lf 30238650343447)) (node (lf 12416639129) (lf 7305586270103599759372) (lf 12416639129) (lf 12416639129)) (node (lf 1663131) (lf 7969885253729721565240) (lf 1663131) (lf 1663131)) (lf 3490135)) (node (node (lf 990878240020267148) (lf 1130511269615927332) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1441187618913452080) (lf 8707836058382994440206) (lf 1441187618913452080) (lf 1441187618913452080)) (lf 16443613413) (lf 7822320290746845429784))) (node (node (node (lf 11074117765) (lf 98967723868206) (lf 11074117765) (lf 11074117765)) (node (lf 59926403915789) (lf 1130537662861443182) (lf 59926403915789) (lf 59926403915789)) (node (lf 1630351) (lf 127554489745446) (lf 1630351) (lf 1630351)) (lf 134706416615604)) (node (node (lf 11745222791) (lf 1130485978969063432) (lf 11745222791) (lf 11745222791)) (node (lf 64325524299813) (lf 7969786148149640167432) (lf 64325524299813) (lf 64325524299813)) (node (lf 9076770979996205891734) (lf 9076770951952484466724) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3375389)) (node (node (lf 100615985488007) (lf 1130512368053829652) (lf 100615985488007) (lf 100615985488007)) (node (lf 1564827) (lf 7969741114352389636108) (lf 1564827) (lf 1564827)) (node (lf 6376054815) (lf 1153040265016705092) (lf 6376054815) (lf 6376054815)) (lf 3211625)) (node (node (lf 1315106070263595045) (lf 1130522264866586662) (lf 1315106070263595045) (lf 1315106070263595045)) (node (lf 125907571875973) (lf 127553281785876) (lf 125907571875973) (lf 125907571875973)) (lf 7986798631) (lf 94568469331996))) (node (node (node (lf 9597689991) (lf 139649654702126) (lf 9597689991) (lf 9597689991)) (node (lf 26941189316623) (lf 8707502788712033533960) (lf 26941189316623) (lf 26941189316623)) (node (lf 14430134419) (lf 118759604551736) (lf 14430134419) (lf 14430134419)) (lf 1144050111280234678)) (node (node (lf 12013723795) (lf 1130534357481406472) (lf 12013723795) (lf 12013723795)) (node (lf 65424767508503) (lf 7969885227341442498568) (lf 65424767508503) (lf 65424767508503)) (node (lf 119311441764553) (lf 8707908129171172032550) (lf 119311441764553) (lf 119311441764553)) (lf 3260711)) (node (node (lf 31337759285257) (lf 1130533258909286422) (lf 31337759285257) (lf 31337759285257)) (node (lf 12953559213) (lf 1153040261258608652) (lf 12953559213) (lf 12953559213)) (node (lf 193520556818524) (lf 9003074066341757288518) (lf 193520556818524) (lf 193520556818524)) (lf 3277175)) (node (node (lf 1324114368627269638) (lf 1130534360165761072) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 118210990497927) (lf 91269531746326) (lf 118210990497927) (lf 118210990497927)) (lf 15638241481) (lf 7822320292945868685340))) (node (node (node (lf 13490004103) (lf 109963377180726) (lf 13490004103) (lf 13490004103)) (node (lf 8781505959783715618958) (lf 6493929528659879837704) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 134705007206597) (lf 129755660517446) (lf 134705007206597) (lf 134705007206597)) (lf 9445881521099197104318)) (node (node (lf 86321931657349) (lf 1130533258238197772) (lf 86321931657349) (lf 86321931657349)) (node (lf 9076626847213796245654) (lf 8781713103371979554824) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1007711) (lf 1153029268558086192) (lf 1007711) (lf 1007711)) (lf 3408193)) (node (node (lf 972878684850667668) (lf 15570526312) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 12953575607) (lf 108861181181966) (lf 12953575607) (lf 12953575607)) (node (lf 1990887) (lf 8781713156148537688168) (lf 1990887) (lf 1990887)) (lf 86871619387416)) (node (node (lf 12416508041) (lf 1130522266879852612) (lf 12416508041) (lf 12416508041)) (node (lf 13490512069) (lf 6494001593950499291158) (lf 13490512069) (lf 13490512069)) (lf 15906668716) (lf 100066161770526)))) (node (node (node (node (lf 1409359877) (lf 7822284272944942678060) (lf 1409359877) (lf 1409359877)) (node (lf 11745468587) (lf 1130537661385048152) (lf 11745468587) (lf 11745468587)) (node (lf 8560262138234951729288) (lf 108862657576996) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 16443662547)) (node (node (lf 94567463469188) (lf 117661971955796) (lf 94567463469188) (lf 94567463469188)) (node (lf 12148170899) (lf 7969732104954111623176) (lf 12148170899) (lf 12148170899)) (node (lf 122610110881991) (lf 17181818990) (lf 122610110881991) (lf 122610110881991)) (lf 3260681)) (node (node (lf 84023517438318590189256710) (lf 1130534357884059662) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12953526425) (lf 91268860657676) (lf 12953526425) (lf 12953526425)) (node (lf 794717) (lf 9076770962947600744504) (lf 794717) (lf 794717)) (lf 3318163)) (node (node (lf 1302559) (lf 1062939682415673380) (lf 1302559) (lf 1302559)) (node (lf 141300197695665) (lf 1153051256509267982) (lf 141300197695665) (lf 141300197695665)) (lf 16443547813) (lf 9371900836136794882072))) (node (node (node (lf 13221798021) (lf 7896026214343152943150) (lf 13221798021) (lf 13221798021)) (node (lf 130303739125901) (lf 140754334695542) (lf 130303739125901) (lf 130303739125901)) (node (lf 13624729743) (lf 101166881374256) (lf 13624729743) (lf 13624729743)) (lf 134705476960436)) (node (node (lf 3288457229) (lf 1130494775062216712) (lf 3288457229) (lf 3288457229)) (node (lf 134702591025301) (lf 9002803816279254106120) (lf 134702591025301) (lf 134702591025301)) (node (lf 53332287348821) (lf 1153052357497307172) (lf 53332287348821) (lf 53332287348821)) (lf 3359007)) (node (node (lf 7895918115861830975622) (lf 1130534358286712852) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 2056371) (lf 1153018271025725452) (lf 2056371) (lf 2056371)) (node (lf 17114603743) (lf 1153051260133146692) (lf 17114603743) (lf 17114603743)) (lf 3244399)) (node (node (lf 12148121765) (lf 1130534359494672422) (lf 12148121765) (lf 12148121765)) (node (lf 125357748953220) (lf 17181081620) (lf 125357748953220) (lf 125357748953220)) (lf 15638257863) (lf 95667980976156))) (node (node (node (lf 10134610055) (lf 105565196386356) (lf 10134610055) (lf 10134610055)) (node (lf 61026049777679) (lf 1152999579059339272) (lf 61026049777679) (lf 61026049777679)) (node (lf 48933972254741) (lf 135252279214136) (lf 48933972254741) (lf 48933972254741)) (lf 1040507)) (node (node (lf 29139004497941) (lf 140754333794312) (lf 29139004497941) (lf 29139004497941)) (node (lf 101717107957911) (lf 9002902895471056437256) (lf 101717107957911) (lf 101717107957911)) (node (lf 119311441666201) (lf 7231952435987167510576) (lf 119311441666201) (lf 119311441666201)) (lf 3457325)) (node (node (lf 10330428896601853558792) (lf 11007123492) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 12684992669) (lf 8781713105571002810380) (lf 12684992669) (lf 12684992669)) (node (lf 17248821471) (lf 1153055658313941062) (lf 17248821471) (lf 17248821471)) (lf 3416479)) (node (node (lf 11745419399) (lf 1130511270958104632) (lf 11745419399) (lf 11745419399)) (node (lf 1035945575462789254) (lf 108861718052886) (lf 1035945575462789254) (lf 1035945575462789254)) (lf 15906726091) (lf 117658213859356))) (node (node (node (lf 13490135177) (lf 9371909859828724056118) (lf 13490135177) (lf 13490135177)) (node (lf 3288719405) (lf 1153003977105915912) (lf 3288719405) (lf 3288719405)) (node (lf 8117540287063797563540) (lf 17181491270) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 17249059008)) (node (node (lf 117108257235077) (lf 1130538755796418572) (lf 117108257235077) (lf 117108257235077)) (node (lf 35737953558581) (lf 9076870015751124008968) (lf 35737953558581) (lf 35737953558581)) (node (lf 1810643) (lf 8560262124484747264048) (lf 1810643) (lf 1810643)) (lf 3547567)) (node (node (lf 237595) (lf 15973179502) (lf 237595) (lf 237595)) (node (lf 12819292335) (lf 130851414065166) (lf 12819292335) (lf 12819292335)) (node (lf 7315726437) (lf 9003083094431732973676) (lf 7315726437) (lf 7315726437)) (lf 94568200896536)) (node (node (lf 11879620745) (lf 1130534361507938372) (lf 11879620745) (lf 11879620745)) (node (lf 14564270279) (lf 7231916392896497319958) (lf 14564270279) (lf 14564270279)) (lf 13503584176538450182190) (lf 116558836432926))))) (node (node (node (node (node (lf 155653) (lf 139648580960286) (lf 155653) (lf 155653)) (node (lf 12416589961) (lf 1130522267014070342) (lf 12416589961) (lf 12416589961)) (node (lf 128106595147913) (lf 7969822184643240591382) (lf 128106595147913) (lf 128106595147913)) (lf 17114718383)) (node (node (lf 13624254603) (lf 116561118134336) (lf 13624254603) (lf 13624254603)) (node (lf 4362477613) (lf 107761266884616) (lf 4362477613) (lf 4362477613)) (node (lf 1761367) (lf 135254426697816) (lf 1761367) (lf 1761367)) (lf 3162371)) (node (node (lf 117110136283269) (lf 747682759824424974) (lf 117110136283269) (lf 117110136283269)) (node (lf 1405158271937331224) (lf 7231763265011608305676) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 1827019) (lf 9003074054247129382960) (lf 1827019) (lf 1827019)) (lf 3211591)) (node (node (lf 1269899) (lf 16509788278) (lf 1269899) (lf 1269899)) (node (lf 17114325151) (lf 1153011674090078222) (lf 17114325151) (lf 17114325151)) (lf 7852564549) (lf 7379508360984463310872))) (node (node (node (lf 4630683653) (lf 116559775957036) (lf 4630683653) (lf 4630683653)) (node (lf 15771984011) (lf 1130534363923857512) (lf 15771984011) (lf 15771984011)) (node (lf 7315431437) (lf 135250937036836) (lf 7315431437) (lf 7315431437)) (lf 2007157)) (node (node (lf 3154239499) (lf 139652339056726) (lf 3154239499) (lf 3154239499)) (node (lf 1482805) (lf 7305658325498614562824) (lf 1482805) (lf 1482805)) (node (lf 118211661586583) (lf 1153029267752779812) (lf 118211661586583) (lf 118211661586583)) (lf 3457297)) (node (node (lf 87421443301511) (lf 16845537300) (lf 87421443301511) (lf 87421443301511)) (node (lf 1564861) (lf 118756651761676) (lf 1564861) (lf 1564861)) (node (lf 15101304989) (lf 8781541999571487998020) (lf 15101304989) (lf 15101304989)) (lf 3490145)) (node (node (lf 86441664369572064459407374) (lf 1130538757407031332) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1153027620231119024) (lf 6493929535256949604372) (lf 1153027620231119024) (lf 1153027620231119024)) (lf 7986815079) (lf 139648178307096))) (node (node (node (lf 2617319431) (lf 109962840309806) (lf 2617319431) (lf 2617319431)) (node (lf 130303739076749) (lf 1152998479547695112) (lf 130303739076749) (lf 130303739076749)) (node (lf 1835208) (lf 129754184122416) (lf 1835208) (lf 1835208)) (lf 140204310421719)) (node (node (lf 149536802717708) (lf 1130511267736879112) (lf 149536802717708) (lf 149536802717708)) (node (lf 9002857885867424759956) (lf 7305793433487435923464) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 53332287332425) (lf 1153018272770555942) (lf 53332287332425) (lf 53332287332425)) (lf 3195173)) (node (node (lf 1253401) (lf 1130494776001740822) (lf 1253401) (lf 1253401)) (node (lf 4362575925) (lf 7969885229540465754124) (lf 4362575925) (lf 4362575925)) (node (lf 2089183) (lf 8707836089169320017990) (lf 2089183) (lf 2089183)) (lf 3482023)) (node (node (lf 99517413499013) (lf 1130511270421233712) (lf 99517413499013) (lf 99517413499013)) (node (lf 1468229559387750471) (lf 8707655917696434176020) (lf 1468229559387750471) (lf 1468229559387750471)) (lf 16577781959) (lf 98966515908636))) (node (node (node (lf 1122313) (lf 1474612) (lf 1122313) (lf 1122313)) (node (lf 131403384971407) (lf 7305577260705321746440) (lf 131403384971407) (lf 131403384971407)) (node (lf 134704470319301) (lf 129755526299716) (lf 134704470319301) (lf 134704470319301)) (lf 2089087)) (node (node (lf 83418980840614172431630340) (lf 738675560435449868) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 135801968418983) (lf 8781623031379431981064) (lf 135801968418983) (lf 135801968418983)) (node (lf 1008925627905638552) (lf 7305793455477668479024) (lf 1008925627905638552) (lf 1008925627905638552)) (lf 3178809)) (node (node (lf 119309428007063) (lf 16845832248) (lf 119309428007063) (lf 119309428007063)) (node (lf 8523358271) (lf 7305586271203111387150) (lf 8523358271) (lf 8523358271)) (node (lf 942181) (lf 9003074076237361938520) (lf 942181) (lf 942181)) (lf 3506559)) (node (node (lf 11879637157) (lf 1130534360702631992) (lf 11879637157) (lf 11879637157)) (node (lf 57730333745223) (lf 134150485868566) (lf 57730333745223) (lf 57730333745223)) (lf 893029) (lf 94568603549726)))) (node (node (node (node (lf 1204357) (lf 7822230229749414133804) (lf 1204357) (lf 1204357)) (node (lf 828759099600830600) (lf 1130534361642156102) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 128107668906181) (lf 9002983967960930648086) (lf 128107668906181) (lf 128107668906181)) (lf 7449944113)) (node (node (lf 3020136461) (lf 9371909865326282195008) (lf 3020136461) (lf 3020136461)) (node (lf 11879702701) (lf 129751499767816) (lf 11879702701) (lf 11879702701)) (node (lf 65426780905495) (lf 135255500439656) (lf 65426780905495) (lf 65426780905495)) (lf 3350935)) (node (node (lf 7822230220957683957892) (lf 1130511268139532302) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 101717107974297) (lf 6493920523659648335884) (lf 101717107974297) (lf 101717107974297)) (node (lf 2056403) (lf 1153056756349190192) (lf 2056403) (lf 2056403)) (lf 3391821)) (node (node (lf 10478164998020038606860) (lf 1130494776941264932) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 1441187619047702584) (lf 8707745986390446866446) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 16443580645) (lf 100065759117336))) (node (node (node (lf 11074084997) (lf 1409068) (lf 11074084997) (lf 11074084997)) (node (lf 26941055082509) (lf 140754334580840) (lf 26941055082509) (lf 26941055082509)) (node (lf 1663119) (lf 107763280150566) (lf 1663119) (lf 1663119)) (lf 1675403389523623988)) (node (node (lf 11745222795) (lf 698136016694919176) (lf 11745222795) (lf 11745222795)) (node (lf 31339638464533) (lf 1153012773199069192) (lf 31339638464533) (lf 31339638464533)) (node (lf 9076798002144061571270) (lf 1153030367264423972) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3162391)) (node (node (lf 118207768879239) (lf 1130500273425743892) (lf 118207768879239) (lf 118207768879239)) (node (lf 2056381) (lf 17181016076) (lf 2056381) (lf 2056381)) (node (lf 8523620447) (lf 8707836088069808390212) (lf 8523620447) (lf 8523620447)) (lf 3195235)) (node (node (lf 999903581552459918) (lf 1130511269750145062) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 11953940565910847266820) (lf 107762072190996) (lf 11953940565910847266820) (lf 11953940565910847266820)) (lf 7449927751) (lf 6715389547731715719196))) (node (node (node (lf 2617434119) (lf 117659421818926) (lf 2617434119) (lf 2617434119)) (node (lf 8707709976289488486540) (lf 6493893499862860808200) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 16309199059) (lf 17181311024) (lf 16309199059) (lf 16309199059)) (lf 140204310192311)) (node (node (lf 10134659219) (lf 1130531058946473992) (lf 10134659219) (lf 10134659219)) (node (lf 1499191) (lf 8781532959386884407304) (lf 1499191) (lf 1499191)) (node (lf 12691792317210438565912) (lf 1153030367398641702) (lf 12691792317210438565912) (lf 12691792317210438565912)) (lf 3162407)) (node (node (lf 31337759301641) (lf 1130512368188047382) (lf 31337759301641) (lf 31337759301641)) (node (lf 4094074909) (lf 8707836057283482812428) (lf 4094074909) (lf 4094074909)) (node (lf 1585320401457348696) (lf 1153040265150922822) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3342709)) (node (node (lf 1368103) (lf 1044931880975925296) (lf 1368103) (lf 1368103)) (node (lf 1468229559387742214) (lf 8707908119275567382548) (lf 1468229559387742214) (lf 1468229559387742214)) (lf 1908841) (lf 9371765730346996776988))) (node (node (node (lf 9740205143286557491204) (lf 105565330604086) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 8781505959783715651750) (lf 82472499068936) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 134704738771141) (lf 17181474884) (lf 134704738771141) (lf 134704738771141)) (lf 141304358887615)) (node (node (lf 99516339626131) (lf 1044920335097200652) (lf 99516339626131) (lf 99516339626131)) (node (lf 7010591510958326464662) (lf 8707908112678497615880) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 778333) (lf 8781532981377116962864) (lf 778333) (lf 778333)) (lf 3522875)) (node (node (lf 119309428007049) (lf 16845946950) (lf 119309428007049) (lf 119309428007049)) (node (lf 4228243487) (lf 96766553096206) (lf 4228243487) (lf 4228243487)) (node (lf 1925349) (lf 9076897081329353392216) (lf 1925349) (lf 1925349)) (lf 85772107743256)) (node (node (lf 12416589991) (lf 891820488761327684) (lf 12416589991) (lf 12416589991)) (node (lf 48933166948361) (lf 7305649325995941199894) (lf 48933166948361) (lf 48933166948361)) (lf 130307833233580) (lf 98966650126366)))) (node (node (node (node (lf 80273610948740) (lf 7822239236948668891180) (lf 80273610948740) (lf 80273610948740)) (node (lf 1044936280432230536) (lf 1130531064315183192) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 14564270217) (lf 96768029491236) (lf 14564270217) (lf 14564270217)) (lf 7986913395)) (node (node (lf 95118293049483) (lf 117661166649416) (lf 95118293049483) (lf 95118293049483)) (node (lf 105564995961004) (lf 17180983304) (lf 105564995961004) (lf 105564995961004)) (node (lf 119311441748167) (lf 135255768875116) (lf 119311441748167) (lf 119311441748167)) (lf 3547567)) (node (node (lf 47830836387863) (lf 1130531059349127182) (lf 47830836387863) (lf 47830836387863)) (node (lf 12953526453) (lf 7969669056758351577100) (lf 12953526453) (lf 12953526453)) (node (lf 9224371956932425629850) (lf 8707755016679445807160) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3178841)) (node (node (lf 990895282651873428) (lf 891802896575283236) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 141300197744825) (lf 1153040261392826382) (lf 141300197744825) (lf 141300197744825)) (lf 15906676933) (lf 109961363914776))) (node (node (node (lf 13221601413) (lf 98967723868206) (lf 13221601413) (lf 13221601413)) (node (lf 90673421238059478307651596) (lf 1130538762373087342) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1826959) (lf 130853024677926) (lf 1826959) (lf 1826959)) (lf 134706416484532)) (node (node (lf 11745353871) (lf 10402988040) (lf 11745353871) (lf 11745353871)) (node (lf 64324987297813) (lf 8560081958509419560968) (lf 64324987297813) (lf 64324987297813)) (node (lf 9076798002144061472918) (lf 8707908128071660404772) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3391773)) (node (node (lf 118208171532423) (lf 1130522263658627092) (lf 118208171532423) (lf 118208171532423)) (node (lf 2056383) (lf 8560036924712169029644) (lf 2056383) (lf 2056383)) (node (lf 8523603999) (lf 8707908145663846449220) (lf 8523603999) (lf 8523603999)) (lf 3260777)) (node (node (lf 1315106069726666756) (lf 1130531060959739942) (lf 1315106069726666756) (lf 1315106069726666756)) (node (lf 125908377182341) (lf 129752305074196) (lf 125908377182341) (lf 125908377182341)) (lf 6912794663) (lf 9371720694350722990108))) (node (node (node (lf 10134560903) (lf 7379517383576880857140) (lf 10134560903) (lf 10134560903)) (node (lf 61026184060967) (lf 8781289765007005958152) (lf 61026184060967) (lf 61026184060967)) (node (lf 1089988771796639890) (lf 127555697705016) (lf 1089988771796639890) (lf 1089988771796639890)) (lf 1112522164304265398)) (node (node (lf 14161207443) (lf 1130537656016338952) (lf 14161207443) (lf 14161207443)) (node (lf 65424633159703) (lf 8560181037701221892104) (lf 65424633159703) (lf 65424633159703)) (node (lf 119311441764505) (lf 9003074048749571244070) (lf 119311441764505) (lf 119311441764505)) (lf 3309863)) (node (node (lf 48929945329673) (lf 1130534358420930582) (lf 48929945329673) (lf 48929945329673)) (node (lf 12953559197) (lf 8707908114877520871436) (lf 12953559197) (lf 12953559197)) (node (lf 193520556818520) (lf 1153051260267364422) (lf 193520556818520) (lf 193520556818520)) (lf 3342711)) (node (node (lf 1324114369164140550) (lf 1130537658700693552) (lf 1324114369164140550) (lf 1324114369164140550)) (node (lf 15503909063) (lf 96767089967126) (lf 15503909063) (lf 15503909063)) (lf 128108541542600) (lf 109961632350236))) (node (node (node (lf 10268778629) (lf 116560447045686) (lf 10268778629) (lf 10268778629)) (node (lf 8781505959233624260750) (lf 7305586267904576503816) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 121510330671253) (lf 130855172161606) (lf 121510330671253) (lf 121510330671253)) (lf 9408965512754617893054)) (node (node (lf 99516339658901) (lf 1071941932861472780) (lf 99516339658901) (lf 99516339658901)) (node (lf 9076653869361651826838) (lf 9003074032256896827400) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 778267) (lf 7969885249331675054128) (lf 778267) (lf 778267)) (lf 3473729)) (node (node (lf 7969822186296669536392) (lf 16846225512) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 12953575599) (lf 118756785979406) (lf 12953575599) (lf 12953575599)) (node (lf 1990891) (lf 9003074085033454960744) (lf 1990891) (lf 1990891)) (lf 86871619387416)) (node (node (lf 15637880999) (lf 1130531062973005892) (lf 15637880999) (lf 15637880999)) (node (lf 119310502125765) (lf 7305658333195195957270) (lf 119310502125765) (lf 119310502125765)) (lf 1957999) (lf 105563719991326)))) (node (node (node (node (lf 2483101701) (lf 105564659515436) (lf 2483101701) (lf 2483101701)) (node (lf 11611234443) (lf 1130538760896692312) (lf 11611234443) (lf 11611234443)) (node (lf 1663051) (lf 118758262374436) (lf 1663051) (lf 1663051)) (lf 16577880275)) (node (node (lf 94568470126730) (lf 9371909876321398472788) (lf 94568470126730) (lf 94568470126730)) (node (lf 16308936883) (lf 8707601867903835865096) (lf 16308936883) (lf 16308936883)) (node (lf 135804250415303) (lf 135256305746036) (lf 135804250415303) (lf 135804250415303)) (lf 3293449)) (node (node (lf 84023517546404981246148614) (lf 1130537656418992142) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 864792845495992472) (lf 96766418878476) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 6510321693) (lf 1153049060304551992) (lf 6510321693) (lf 6510321693)) (lf 3375457)) (node (node (lf 10551816850382935736334) (lf 1130533259848810532) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 869299194305118384) (lf 1153052356020912142) (lf 869299194305118384) (lf 869299194305118384)) (lf 15369543845) (lf 117657945423896))) (node (node (node (lf 7231862348606289805445) (lf 100067235512366) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 97318390243469) (lf 76974940848136) (lf 97318390243469) (lf 97318390243469)) (node (lf 14966907023) (lf 107763951239216) (lf 14966907023) (lf 14966907023)) (lf 2023543)) (node (node (lf 3288457225) (lf 792718755695558664) (lf 3288457225) (lf 3288457225)) (node (lf 134702859460757) (lf 9076590792574226530312) (lf 134702859460757) (lf 134702859460757)) (node (lf 48934106603593) (lf 6789194543922755797030) (lf 48934106603593) (lf 48934106603593)) (lf 3473695)) (node (node (lf 7896026205551489900690) (lf 1130537656821645332) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 1400987) (lf 7305793435686459179020) (lf 1400987) (lf 1400987)) (node (lf 15101321375) (lf 1153052359644790852) (lf 15101321375) (lf 15101321375)) (lf 3285391)) (node (node (lf 11611185285) (lf 1130537658029604902) (lf 11611185285) (lf 11611185285)) (node (lf 1026937276696404100) (lf 6789194534027151147028) (lf 1026937276696404100) (lf 1026937276696404100)) (lf 15638257831) (lf 95667980976156))) (node (node (node (lf 11208351879) (lf 105565196386356) (lf 11208351879) (lf 11208351879)) (node (lf 91277957943850287122169870) (lf 81372987424776) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 64327403610133) (lf 17181376568) (lf 64327403610133) (lf 64327403610133)) (lf 1007731)) (node (node (lf 46731190542357) (lf 698136016963354636) (lf 46731190542357) (lf 46731190542357)) (node (lf 105015777091735) (lf 9076689871766028861448) (lf 105015777091735) (lf 105015777091735)) (node (lf 123709622493385) (lf 7305739412282139934768) (lf 123709622493385) (lf 123709622493385)) (lf 3359023)) (node (node (lf 84122774184073) (lf 16845668388) (lf 84122774184073) (lf 84122774184073)) (node (lf 1564735) (lf 1153052355886694412) (lf 1564735) (lf 1564735)) (node (lf 15101305049) (lf 1153056757825585222) (lf 15101305049) (lf 15101305049)) (lf 3359103)) (node (node (lf 15503581351) (lf 1130512370469748792) (lf 15503581351) (lf 15503581351)) (node (lf 1646665) (lf 118757322850326) (lf 1646665) (lf 1646665)) (lf 16040943787) (lf 1277980))) (node (node (node (lf 900803497552822404) (lf 1490998) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 3288719405) (lf 90169080578056) (lf 3288719405) (lf 3288719405)) (node (lf 9003002018649834406036) (lf 127557845188696) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 141304291655872)) (node (node (lf 117110136316053) (lf 698139315632504846) (lf 117110136316053) (lf 117110136316053)) (node (lf 31339772813337) (lf 1153052355618258952) (lf 31339772813337) (lf 31339772813337)) (node (lf 1810635) (lf 8707836077074692112432) (lf 1810635) (lf 1810635)) (lf 3195205)) (node (node (lf 253979) (lf 16846274670) (lf 253979) (lf 253979)) (node (lf 12819292319) (lf 134149948997646) (lf 12819292319) (lf 12819292319)) (node (lf 7852597349) (lf 1153052362329145452) (lf 7852597349) (lf 7852597349)) (lf 94568200896536)) (node (node (lf 15637815461) (lf 1130537660042870852) (lf 15637815461) (lf 15637815461)) (node (lf 15638012103) (lf 7305703369191469744150) (lf 15638012103) (lf 15638012103)) (lf 17114718443) (lf 117658348077086))))) (node (node (node (node (node (lf 1161938600137375748) (lf 7084333445201925619756) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 15637881009) (lf 1130531063107223622) (lf 15637881009) (lf 15637881009)) (node (lf 14564270277) (lf 9076626829067826954262) (lf 14564270277) (lf 14564270277)) (lf 1144045712696983726)) (node (node (lf 11476787339) (lf 116561118134336) (lf 11476787339) (lf 11476787339)) (node (lf 4362477613) (lf 108860778528776) (lf 4362477613) (lf 4362477613)) (node (lf 65426915254343) (lf 17181638744) (lf 65426915254343) (lf 65426915254343)) (lf 3187075)) (node (node (lf 6641530511650192507012) (lf 1130494775464869902) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1405158271937314840) (lf 7969633027961332547596) (lf 1405158271937314840) (lf 1405158271937314840)) (node (lf 2056415) (lf 1153051258790969392) (lf 2056415) (lf 2056415)) (lf 3260743)) (node (node (lf 1286173) (lf 16846340214) (lf 1286173) (lf 1286173)) (node (lf 1581121) (lf 1153012773601722382) (lf 1581121) (lf 1581121)) (lf 7852564517) (lf 98966247473176))) (node (node (node (lf 4630814725) (lf 116559775957036) (lf 4630814725) (lf 4630814725)) (node (lf 1053937981860438154) (lf 1130537662458789992) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 1495254456089526284) (lf 17181212708) (lf 1495254456089526284) (lf 1495254456089526284)) (lf 64329148440629)) (node (node (lf 3154370575) (lf 1835104) (lf 3154370575) (lf 3154370575)) (node (lf 31339638579237) (lf 7969741112153366380552) (lf 31339638579237) (lf 31339638579237)) (node (lf 135804116164759) (lf 7969885242734605287460) (lf 135804116164759) (lf 135804116164759)) (lf 3490065)) (node (node (lf 100615985504407) (lf 1130493676355878932) (lf 100615985504407) (lf 100615985504407)) (node (lf 1548467) (lf 127552744914956) (lf 1548467) (lf 1548467)) (node (lf 14832803997) (lf 9002902928456405270596) (lf 14832803997) (lf 14832803997)) (lf 3514795)) (node (node (lf 855771350710796430) (lf 140754334023716) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 1153027620096901296) (lf 1153003977911222292) (lf 1153027620096901296) (lf 1153027620096901296)) (lf 7047274567) (lf 86871887822876))) (node (node (node (lf 4764803079) (lf 116559910174766) (lf 4764803079) (lf 4764803079)) (node (lf 6936768500368374268044) (lf 5460875831733246869512) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 5839167571) (lf 130853695766576) (lf 5839167571) (lf 5839167571)) (lf 140204310421687)) (node (node (lf 149536802717704) (lf 891797947497889800) (lf 149536802717704) (lf 149536802717704)) (node (lf 9002839869819446395028) (lf 7969876220142187741192) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 53332287332377) (lf 8707745999584586399782) (lf 53332287332377) (lf 53332287332377)) (lf 3260709)) (node (node (lf 13745439023113) (lf 1130500273559961622) (lf 13745439023113) (lf 13745439023113)) (node (lf 4362575917) (lf 8560181039900245147660) (lf 4362575917) (lf 4362575917)) (node (lf 1826975) (lf 8781623065464292442182) (lf 1826975) (lf 1826975)) (lf 3539315)) (node (node (lf 125906229502117) (lf 891809493645049904) (lf 125906229502117) (lf 125906229502117)) (node (lf 1468220762355195910) (lf 7969885233938512265236) (lf 1468220762355195910) (lf 1468220762355195910)) (lf 16577781927) (lf 7084369465202851627036))) (node (node (node (lf 1677795335) (lf 139650057355316) (lf 1677795335) (lf 1677795335)) (node (lf 105015105872015) (lf 8707529810309797806088) (lf 105015105872015) (lf 105015105872015)) (node (lf 117112149942421) (lf 130855037943876) (lf 117112149942421) (lf 117112149942421)) (lf 14093884496544902398014)) (node (node (lf 86321931657363) (lf 1130494775330652172) (lf 86321931657363) (lf 86321931657363)) (node (lf 135801968418967) (lf 9002983960264349253640) (lf 135801968418967) (lf 135801968418967)) (node (lf 977398781112287384) (lf 7969876242132420296752) (lf 977398781112287384) (lf 977398781112287384)) (lf 3211577)) (node (node (lf 101715094446217) (lf 13154607172) (lf 101715094446217) (lf 101715094446217)) (node (lf 4228309039) (lf 1153003977508569102) (lf 4228309039) (lf 4228309039)) (node (lf 942183) (lf 1153051261475323992) (lf 942183) (lf 942183)) (lf 6420169582758764707864)) (node (node (lf 12416508069) (lf 1130537659237564472) (lf 12416508069) (lf 12416508069)) (node (lf 48933166964745) (lf 135249997512726) (lf 48933166964745) (lf 48933166964745)) (lf 892973) (lf 95668115193886)))) (node (node (node (node (lf 1138823) (lf 98967589650476) (lf 1138823) (lf 1138823)) (node (lf 1044936280432230564) (lf 1130537660177088582) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 119310502109321) (lf 1153040261929697302) (lf 119310502109321) (lf 119310502109321)) (lf 7315726385)) (node (node (lf 237581) (lf 1572928) (lf 237581) (lf 237581)) (node (lf 106114751783085) (lf 130851011411976) (lf 106114751783085) (lf 106114751783085)) (node (lf 103367511432038939215151174) (lf 17181769832) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3449251)) (node (node (lf 7822230220957885309060) (lf 891797947900542990) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 12953526455) (lf 82472767504396) (lf 12953526455) (lf 12953526455)) (node (lf 1728667) (lf 8707746009480191049784) (lf 1728667) (lf 1728667)) (lf 3359063)) (node (node (lf 103914386137229) (lf 792723704772952100) (lf 103914386137229) (lf 103914386137229)) (node (lf 1441187619047702576) (lf 1153029266276384782) (lf 1441187619047702576) (lf 1441187619047702576)) (lf 15638241477) (lf 105563317338136))) (node (node (node (lf 13221568645) (lf 139649520484396) (lf 13221568645) (lf 13221568645)) (node (lf 59926672416805) (lf 1130534364192292972) (lf 59926672416805) (lf 59926672416805)) (node (lf 1827015) (lf 108862791794726) (lf 1827015) (lf 1827015)) (lf 134705544077493)) (node (node (lf 96217938911367) (lf 1130481580922486792) (lf 96217938911367) (lf 96217938911367)) (node (lf 64325255864357) (lf 7231916385199915925512) (lf 64325255864357) (lf 64325255864357)) (node (lf 8191327264458147414166) (lf 8707836070477622345764) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3277079)) (node (node (lf 118209782161559) (lf 1130504671472320532) (lf 118209782161559) (lf 118209782161559)) (node (lf 1564851) (lf 8707601870102859120652) (lf 1564851) (lf 1564851)) (node (lf 6510338079) (lf 8781623064364780814404) (lf 6510338079) (lf 6510338079)) (lf 3342691)) (node (node (lf 8191210140077751713934) (lf 891803996086911014) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 125908377215173) (lf 108861583835156) (lf 125908377215173) (lf 125908377215173)) (lf 7449927719) (lf 7084324429206577840156))) (node (node (node (lf 4764917767) (lf 123156980039726) (lf 4764917767) (lf 4764917767)) (node (lf 8707709976289488437388) (lf 7305550239107557474312) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14295916691) (lf 107764488110136) (lf 14295916691) (lf 14295916691)) (lf 1144050111280365782)) (node (node (lf 12013707411) (lf 1130533257969762312) (lf 12013707411) (lf 12013707411)) (node (lf 31339772698647) (lf 9002893888271801679880) (lf 31339772698647) (lf 31339772698647)) (node (lf 12691760790363645214744) (lf 8707836071577133973542) (lf 12691760790363645214744) (lf 12691760790363645214744)) (lf 3211559)) (node (node (lf 48929945346057) (lf 1130522263792844822) (lf 48929945346057) (lf 48929945346057)) (node (lf 4094009373) (lf 8781623033578455236620) (lf 4094009373) (lf 4094009373)) (node (lf 1585320401457348696) (lf 9076843028238220197958) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3162487)) (node (node (lf 1324087980348203014) (lf 1130531061630828592) (lf 1324087980348203014) (lf 1324087980348203014)) (node (lf 14430052551) (lf 1153049057888632852) (lf 14430052551) (lf 14430052551)) (lf 1621353597059760200) (lf 105563585773596))) (node (node (node (lf 10268778631) (lf 9371810780636921724982) (lf 10268778631) (lf 10268778631)) (node (lf 8781442908838841073806) (lf 6051207670890045292552) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 119311307415701) (lf 118760544075846) (lf 119311307415701) (lf 119311307415701)) (lf 9445881521099734106334)) (node (node (lf 117108525670547) (lf 1130531059214909452) (lf 117108525670547) (lf 117108525670547)) (node (lf 9076653869361651925158) (lf 9076842994153359736840) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 761939) (lf 9002893910262034235440) (lf 761939) (lf 761939)) (lf 3350935)) (node (node (lf 828746454143238280) (lf 14496784472) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 8523341871) (lf 101164599672846) (lf 8523341871) (lf 8523341871)) (node (lf 1990885) (lf 1153055659521900632) (lf 1990885) (lf 1990885)) (lf 85772107743256)) (node (node (lf 11879637129) (lf 1130512371275055172) (lf 11879637129) (lf 11879637129)) (node (lf 57729259970569) (lf 7969732112650693017622) (lf 57729259970569) (lf 57729259970569)) (lf 15906717868) (lf 7084369466302363254814)))) (node (node (node (node (lf 1089541) (lf 100067101294636) (lf 1089541) (lf 1089541)) (node (lf 1044936280432214152) (lf 1130533263338471512) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 15638012041) (lf 101166076067876) (lf 15638012041) (lf 15638012041)) (lf 111830139851395719213236274)) (node (node (lf 95118293049477) (lf 1638472) (lf 95118293049477) (lf 95118293049477)) (node (lf 3691421747) (lf 6789140484234552836104) (lf 3691421747) (lf 3691421747)) (node (lf 135804250415315) (lf 134156391448686) (lf 135804250415315) (lf 135804250415315)) (lf 3178761)) (node (node (lf 47832447000599) (lf 1130533258372415502) (lf 47832447000599) (lf 47832447000599)) (node (lf 106115288703129) (lf 9076473701182937939980) (lf 106115288703129) (lf 106115288703129)) (node (lf 1810525) (lf 9076689898154307928120) (lf 1810525) (lf 1810525)) (lf 3211609)) (node (node (lf 990895282651873420) (lf 1130512369127571492) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 141300197744817) (lf 8707908115977032499214) (lf 141300197744817) (lf 141300197744817)) (lf 15906676901) (lf 116558433779736))) (node (node (node (lf 11074183301) (lf 7084369475098456277038) (lf 11074183301) (lf 11074183301)) (node (lf 95119232770189) (lf 140754334629998) (lf 95119232770189) (lf 95119232770189)) (node (lf 1958031) (lf 135251071254566) (lf 1958031) (lf 1958031)) (lf 1103514964915290292)) (node (node (lf 783713206178758790) (lf 16845438984) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 99517816152213) (lf 8707655911099364409352) (lf 99517816152213) (lf 99517816152213)) (node (lf 9076798001593970114710) (lf 1153049058962374692) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3473693)) (node (node (lf 118209782210711) (lf 1130531059751780372) (lf 118209782210711) (lf 118209782210711)) (node (lf 1466539) (lf 7969786150348663422988) (lf 1466539) (lf 1466539)) (node (lf 15101321431) (lf 1153049061109858372) (lf 15101321431) (lf 15101321431)) (lf 3309929)) (node (node (lf 1315106070263537668) (lf 1130533259983028262) (lf 1315106070263537668) (lf 1315106070263537668)) (node (lf 125358554284229) (lf 134150351650836) (lf 125358554284229) (lf 125358554284229)) (lf 16040927463) (lf 6715398554930970476572))) (node (node (node (lf 11208302727) (lf 7896026217641687826484) (lf 11208302727) (lf 11208302727)) (node (lf 61026184060943) (lf 9002650693891923230728) (lf 61026184060943) (lf 61026184060943)) (node (lf 1744981) (lf 129754720993336) (lf 1744981) (lf 1744981)) (lf 1144050110474928310)) (node (node (lf 7748434236364146507923) (lf 1130538755527983112) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 93694038668630720082395158) (lf 8707754990291166740488) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 123709622509769) (lf 1153051258119880742) (lf 123709622509769) (lf 123709622509769)) (lf 3326247)) (node (node (lf 48932092846101) (lf 1130537656955863062) (lf 48932092846101) (lf 48932092846101)) (node (lf 12685058221) (lf 8781695091172493295628) (lf 12685058221) (lf 12685058221)) (node (lf 193520556802136) (lf 1153052359779008582) (lf 193520556802136) (lf 193520556802136)) (lf 3187075)) (node (node (lf 10847144912193109417990) (lf 1130538758212337712) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 14430036103) (lf 101165136543766) (lf 14430036103) (lf 14430036103)) (lf 7449976939) (lf 116558702215196))) (node (node (node (lf 110511187370117) (lf 117659958689846) (lf 110511187370117) (lf 110511187370117)) (node (lf 1450033) (lf 8707538817509052563464) (lf 1450033) (lf 1450033)) (node (lf 134704470204565) (lf 134153707094086) (lf 134704470204565) (lf 134704470204565)) (lf 141304358772929)) (node (node (lf 117108525703317) (lf 1098963530625744908) (lf 117108525703317) (lf 117108525703317)) (node (lf 9076653868811560468630) (lf 1153051256106614792) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 680011) (lf 8560181059691454447664) (lf 680011) (lf 680011)) (lf 3506497)) (node (node (lf 972878684850667656) (lf 15838961772) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 12953575583) (lf 127552879132686) (lf 12953575583) (lf 12953575583)) (node (lf 133056612319460) (lf 1153055660595642472) (lf 133056612319460) (lf 133056612319460)) (lf 6420241640352802766872)) (node (node (lf 15637733513) (lf 1130533261996294212) (lf 15637733513) (lf 15637733513)) (node (lf 128106595147973) (lf 1153012774138593302) (lf 128106595147973) (lf 128106595147973)) (lf 8523735147) (lf 105563719991326)))) (node (node (node (node (lf 4630585349) (lf 7896107278036934131756) (lf 4630585349) (lf 4630585349)) (node (lf 15772000427) (lf 140751985139800) (lf 15772000427) (lf 15772000427)) (node (lf 1925323) (lf 129753378816036) (lf 1925323) (lf 1925323)) (lf 16577880243)) (node (node (lf 94568470126724) (lf 1736788) (lf 94568470126724) (lf 94568470126724)) (node (lf 12282388627) (lf 9002749773083725561864) (lf 12282388627) (lf 12282388627)) (node (lf 119311441649815) (lf 17181868148) (lf 119311441649815) (lf 119311441649815)) (lf 3326217)) (node (node (lf 87421443301523) (lf 1130538755930636302) (lf 87421443301523) (lf 87421443301523)) (node (lf 516157) (lf 101164465455116) (lf 516157) (lf 516157)) (node (lf 6241820701) (lf 7969885260326791331908) (lf 6241820701) (lf 6241820701)) (lf 3408225)) (node (node (lf 10551960965571011592206) (lf 1071946881670430756) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 9445602264933595545776) (lf 1153055654555844622) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 9003074085041038983332) (lf 9371909843336049639448))) (node (node (node (lf 1105927) (lf 100067235512366) (lf 1105927) (lf 1105927)) (node (lf 130304007577765) (lf 6493884492663606050824) (lf 130304007577765) (lf 130304007577765)) (node (lf 16040648847) (lf 108863462883376) (lf 16040648847) (lf 16040648847)) (lf 69826975031351)) (node (node (lf 3288440841) (lf 1130500272620437512) (lf 3288440841) (lf 3288440841)) (node (lf 134702322458773) (lf 1153018270757289992) (lf 134702322458773) (lf 134702322458773)) (node (lf 48934106603545) (lf 7231916401692590342182) (lf 48934106603545) (lf 48934106603545)) (lf 3490079)) (node (node (lf 7896026202252887867526) (lf 1130538756333289492) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 2056363) (lf 7969876222341210996748) (lf 2056363) (lf 2056363)) (node (lf 1827031) (lf 1153055658179723332) (lf 1827031) (lf 1827031)) (lf 3375473)) (node (node (lf 15369347237) (lf 1130538757541249062) (lf 15369347237) (lf 15369347237)) (node (lf 125358554259588) (lf 7231916391796985692180) (lf 125358554259588) (lf 125358554259588)) (lf 16577847527) (lf 9371729701549977747484))) (node (node (node (lf 11208417415) (lf 7822320306140008218676) (lf 11208417415) (lf 11208417415)) (node (lf 97318524477583) (lf 6051198663690790535176) (lf 97318524477583) (lf 97318524477583)) (node (lf 64327135043605) (lf 108864805060676) (lf 64327135043605) (lf 64327135043605)) (lf 2089211)) (node (node (lf 46732801155093) (lf 698139315498287116) (lf 46732801155093) (lf 46732801155093)) (node (lf 101717107859607) (lf 1153030365385375752) (lf 101717107859607) (lf 101717107859607)) (node (lf 123709622493337) (lf 7969822198936891752496) (lf 123709622493337) (lf 123709622493337)) (lf 3457327)) (node (node (lf 101715094462613) (lf 16845684774) (lf 101715094462613) (lf 101715094462613)) (node (lf 4362592311) (lf 81373390077966) (lf 4362592311) (lf 4362592311)) (node (lf 17248821469) (lf 9076843038133824847960) (lf 17248821469) (lf 17248821469)) (lf 3383707)) (node (node (lf 12282290311) (lf 1130522266074546232) (lf 12282290311) (lf 12282290311)) (node (lf 48933166964805) (lf 127553416003606) (lf 48933166964805) (lf 48933166964805)) (lf 9224444023324234301610) (lf 139648446742556))) (node (node (node (lf 1138699) (lf 139650191573046) (lf 1138699) (lf 1138699)) (node (lf 4362477615) (lf 91268592222216) (lf 4362477615) (lf 4362477615)) (node (lf 9002984002601856041108) (lf 129756868477016) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 141304291655872)) (node (node (lf 99516339626117) (lf 1130484879860072462) (lf 99516339626117) (lf 99516339626117)) (node (lf 35737953558553) (lf 1153055654153191432) (lf 35737953558553) (lf 35737953558553)) (node (lf 2056413) (lf 9076770958549554233392) (lf 2056413) (lf 2056413)) (lf 3293509)) (node (node (lf 1286299) (lf 16846323828) (lf 1286299) (lf 1286299)) (node (lf 17114325175) (lf 135249460641806) (lf 17114325175) (lf 17114325175)) (node (lf 7047258181) (lf 1153055660864077932) (lf 7047258181) (lf 7047258181)) (lf 6641611576436974796824)) (node (node (lf 12416491657) (lf 1130538759554515012) (lf 12416491657) (lf 12416491657)) (node (lf 13490512009) (lf 7969786155846221561878) (lf 13490512009) (lf 13490512009)) (lf 16040943791) (lf 9371909846634584522782))))) (node (node (node (node (node (lf 1106053) (lf 95669054717996) (lf 1106053) (lf 1106053)) (node (lf 15637815433) (lf 1130533262130511942) (lf 15637815433) (lf 15637815433)) (node (lf 15638012101) (lf 9002902903167637831702) (lf 15638012101) (lf 15638012101)) (lf 7449976937)) (node (node (lf 7453250302387237781643) (lf 9371900858127027437632) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 401453) (lf 118756383326216) (lf 401453) (lf 401453)) (node (lf 48934106488855) (lf 129757942218856) (lf 48934106488855) (lf 48934106488855)) (lf 3219847)) (node (node (lf 7822230220957885309074) (lf 1130500273023090702) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 106115288719541) (lf 8559928838321111941132) (lf 106115288719541) (lf 106115288719541)) (node (lf 1826971) (lf 1153052358302613552) (lf 1826971) (lf 1826971)) (lf 3293511)) (node (node (lf 10478164980977407000588) (lf 2097307) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 11806208975238779568176) (lf 7231916388498450808846) (lf 11806208975238779568176) (lf 11806208975238779568176)) (lf 6778560549) (lf 98966247473176))) (node (node (node (lf 9463472261) (lf 9371900847131911159852) (lf 9463472261) (lf 9463472261)) (node (lf 1417261) (lf 1130538761970434152) (lf 1417261) (lf 1417261)) (node (lf 1663175) (lf 96768163708966) (lf 1663175) (lf 1663175)) (lf 1675403390463148084)) (node (node (lf 96217938911371) (lf 2080894) (lf 96217938911371) (lf 96217938911371)) (node (lf 64324987412517) (lf 8707610875103090622472) (lf 64324987412517) (lf 64324987412517)) (node (lf 135804653068487) (lf 9002902910864219226148) (lf 135804653068487) (lf 135804653068487)) (lf 3178773)) (node (node (lf 118208171548823) (lf 1130494775867523092) (lf 118208171548823) (lf 118208171548823)) (node (lf 1548459) (lf 129751768203276) (lf 1548459) (lf 1548459)) (node (lf 123160135106716) (lf 1153030369411907652) (lf 123160135106716) (lf 123160135106716)) (lf 3539297)) (node (node (lf 999886538786652302) (lf 1130500274633703462) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 1613893) (lf 91269397528596) (lf 1613893) (lf 1613893)) (lf 7047274535) (lf 86871887822876))) (node (node (node (lf 2617368583) (lf 116559910174766) (lf 2617368583) (lf 2617368583)) (node (lf 8707709976289488486564) (lf 5534662808028219293704) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 7718232147) (lf 134152230699056) (lf 7718232147) (lf 7718232147)) (lf 140204310323415)) (node (node (lf 149536802701320) (lf 1130512367248523272) (lf 149536802701320) (lf 149536802701320)) (node (lf 9002857884217955877012) (lf 8560172030501967134728) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 48933972287513) (lf 1153029267886997542) (lf 48933972287513) (lf 48933972287513)) (lf 3309861)) (node (node (lf 31337759301653) (lf 1130504671606538262) (lf 31337759301653) (lf 31337759301653)) (node (lf 4362575901) (lf 9076689873965052117004) (lf 4362575901) (lf 4362575901)) (node (lf 17114587295) (lf 9002983994349209714758) (lf 17114587295) (lf 17114587295)) (lf 3195253)) (node (node (lf 125906229436549) (lf 1130512369932877872) (lf 125906229436549) (lf 125906229436549)) (node (lf 1468229558448218118) (lf 1153030366190682132) (lf 1468229558448218118) (lf 1468229558448218118)) (lf 15503777959) (lf 100066027552796))) (node (node (node (lf 4899020807) (lf 139650057355316) (lf 4899020807) (lf 4899020807)) (node (lf 131403384938639) (lf 8781316786604770230280) (lf 131403384938639) (lf 131403384938639)) (node (lf 121510599237829) (lf 134153572876356) (lf 121510599237829) (lf 121510599237829)) (lf 14093884496544365527102)) (node (node (lf 99516071190675) (lf 882790748511567884) (lf 99516071190675) (lf 99516071190675)) (node (lf 135802505322663) (lf 9076770936559321677832) (lf 135802505322663) (lf 135802505322663)) (node (lf 1008925627905540248) (lf 8560172052492199690288) (lf 1008925627905540248) (lf 1008925627905540248)) (lf 3277113)) (node (node (lf 119307280490633) (lf 16845930564) (lf 119307280490633) (lf 119307280490633)) (node (lf 4228309023) (lf 90169483231246) (lf 4228309023) (lf 4228309023)) (node (lf 1594336947366314084) (lf 9076870059731589120088) (lf 1594336947366314084) (lf 1594336947366314084)) (lf 7379400274593406222360)) (node (node (lf 11208532105) (lf 1130538758749208632) (lf 11208532105) (lf 11208532105)) (node (lf 57729259986953) (lf 17181098006) (lf 57729259986953) (lf 57729259986953)) (lf 15906717924) (lf 95668115193886)))) (node (node (node (node (lf 1204359) (lf 98967589650476) (lf 1204359) (lf 1204359)) (node (lf 1044931881714614408) (lf 1130538759688732742) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 128106595131529) (lf 1153052356557783062) (lf 128106595131529) (lf 128106595131529)) (lf 202317522370608)) (node (node (lf 368653) (lf 139650862661696) (lf 368653) (lf 368653)) (node (lf 12953460911) (lf 134149546344456) (lf 12953460911) (lf 12953460911)) (node (lf 103367511432038939215151126) (lf 130857722298476) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3482023)) (node (node (lf 1237015) (lf 972862741193359374) (lf 1237015) (lf 1237015)) (node (lf 106115288719513) (lf 6493929530858903093260) (lf 106115288719513) (lf 106115288719513)) (node (lf 2056395) (lf 1153029269094957112) (lf 2056395) (lf 2056395)) (lf 3424599)) (node (node (lf 846763051944411276) (lf 1130504672546062372) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1441187619047669808) (lf 1153030365788028942) (lf 1441187619047669808) (lf 1441187619047669808)) (lf 15638241445) (lf 105563317338136))) (node (node (node (lf 10000375941) (lf 139649520484396) (lf 10000375941) (lf 10000375941)) (node (lf 59926672416781) (lf 1130537662727225452) (lf 59926672416781) (lf 59926672416781)) (node (lf 1958087) (lf 118758396592166) (lf 1958087) (lf 1958087)) (lf 134706416615636)) (node (node (lf 10671480967) (lf 1130484879457419272) (lf 10671480967) (lf 10671480967)) (node (lf 64325255864341) (lf 7305703361494888349704) (lf 64325255864341) (lf 64325255864341)) (node (lf 9076798002144061571222) (lf 8781623046772594769956) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3375385)) (node (node (lf 118208171532435) (lf 1130511268542185492) (lf 118208171532435) (lf 118208171532435)) (node (lf 1564843) (lf 7231871351402665394188) (lf 1564843) (lf 1564843)) (node (lf 8523604055) (lf 9002983993249698086980) (lf 8523604055) (lf 8523604055)) (lf 3178857)) (node (node (lf 1351717) (lf 1130512369261789222) (lf 1351717) (lf 1351717)) (node (lf 117111478853765) (lf 118757188632596) (lf 117111478853765) (lf 117111478853765)) (lf 7986798663) (lf 94568469331996))) (node (node (node (lf 4765048839) (lf 1425454) (lf 4765048839) (lf 4765048839)) (node (lf 1433647) (lf 7969633025762309292040) (lf 1433647) (lf 1433647)) (node (lf 16309215443) (lf 108863999754296) (lf 16309215443) (lf 16309215443)) (lf 1144050111280365750)) (node (node (lf 14161191059) (lf 1071941932593037320) (lf 14161191059) (lf 14161191059)) (node (lf 65424767508519) (lf 1153029265873731592) (lf 65424767508519) (lf 65424767508519)) (node (lf 123709622509781) (lf 1153040263003439142) (lf 123709622509781) (lf 123709622509781)) (lf 3227943)) (node (node (lf 48932092846103) (lf 1130531059885998102) (lf 48932092846103) (lf 48932092846103)) (node (lf 12953559221) (lf 9076770938758344933388) (lf 12953559221) (lf 12953559221)) (node (lf 1585320401457348696) (lf 1153049061244076102) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3252619)) (node (node (lf 1324114369164197927) (lf 1130533260654116912) (lf 1324114369164197927) (lf 1324114369164197927)) (node (lf 127008023060679) (lf 90170020102166) (lf 127008023060679) (lf 127008023060679)) (lf 15638257865) (lf 105563585773596))) (node (node (node (lf 110511187370119) (lf 7896107283534492270646) (lf 110511187370119) (lf 110511187370119)) (node (lf 8781505959783715651726) (lf 6124994647185017716744) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 134704738771093) (lf 127556637229126) (lf 134704738771093) (lf 134704738771093)) (lf 9445881521099733975230)) (node (node (lf 117110136283283) (lf 1062934733606715404) (lf 117110136283283) (lf 117110136283283)) (node (lf 9076653869361651925142) (lf 1153049057083326472) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 778315) (lf 9076680886557006659632) (lf 778315) (lf 778315)) (lf 3375425)) (node (node (lf 972861642219094152) (lf 16846094424) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 8523341855) (lf 107761669537806) (lf 8523341855) (lf 8523341855)) (node (lf 1925351) (lf 1153056759033544792) (lf 1925351) (lf 1925351)) (lf 9371648634557661675544)) (node (node (lf 15637815463) (lf 972885282054144068) (lf 15637815463) (lf 15637815463)) (node (lf 57730333745161) (lf 9076536757075279380502) (lf 57730333745161) (lf 57730333745161)) (lf 130307833233580) (lf 100066161770526)))) (node (node (node (node (lf 872488965) (lf 100067101294636) (lf 872488965) (lf 872488965)) (node (lf 3154485291) (lf 1130534362850115672) (lf 3154485291) (lf 3154485291)) (node (lf 128107668906121) (lf 107763145932836) (lf 128107668906121) (lf 128107668906121)) (lf 16577896691)) (node (node (lf 85771370446980) (lf 139651399532616) (lf 85771370446980) (lf 85771370446980)) (node (lf 12282405043) (lf 7305649318299359805448) (lf 12282405043) (lf 12282405043)) (node (lf 119311441748119) (lf 135255903092846) (lf 119311441748119) (lf 119311441748119)) (lf 3211529)) (node (node (lf 47832447049751) (lf 1071941932995690510) (lf 47832447049751) (lf 47832447049751)) (node (lf 12416622745) (lf 90169349013516) (lf 12416622745) (lf 12416622745)) (node (lf 6510321749) (lf 1153030368606601272) (lf 6510321749) (lf 6510321749)) (lf 3277145)) (node (node (lf 8117414155484147122316) (lf 1130522264732368932) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 141300197728441) (lf 9003074035555431710734) (lf 141300197728441) (lf 141300197728441)) (lf 16443547845) (lf 116558433779736))) (node (node (node (lf 13221666949) (lf 7379517380278345973806) (lf 13221666949) (lf 13221666949)) (node (lf 130303739125925) (lf 1130538762775740532) (lf 130303739125925) (lf 130303739125925)) (node (lf 16040681671) (lf 17181229094) (lf 16040681671) (lf 16040681671)) (lf 1103514964915290292)) (node (node (lf 1006739465) (lf 1130493675550572552) (lf 1006739465) (lf 1006739465)) (node (lf 134702591025317) (lf 8781442887394336833544) (lf 134702591025317) (lf 134702591025317)) (node (lf 1777753) (lf 1153051257985663012) (lf 1777753) (lf 1777753)) (lf 3490077)) (node (node (lf 6715326495144419672198) (lf 1130533258775068692) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1466523) (lf 9076590794773249785868) (lf 1466523) (lf 1466523)) (node (lf 1843423) (lf 9003074065242245660740) (lf 1843423) (lf 1843423)) (lf 3342697)) (node (node (lf 10773348927599370608644) (lf 1071947981182058534) (lf 10773348927599370608644) (lf 10773348927599370608644)) (node (lf 116561655931012) (lf 135249863294996) (lf 116561655931012) (lf 116561655931012)) (lf 16577798375) (lf 7084333436405832597532))) (node (node (node (lf 13355786375) (lf 100067638165556) (lf 13355786375) (lf 13355786375)) (node (lf 34637770711055) (lf 9076437670186895654920) (lf 34637770711055) (lf 34637770711055)) (node (lf 64327403610181) (lf 130854232637496) (lf 64327403610181) (lf 64327403610181)) (lf 9372058511608756486326)) (node (node (lf 1220629) (lf 140747891343368) (lf 1220629) (lf 1220629)) (node (lf 93696104730989123407855638) (lf 8781541966586139164680) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 123709622509721) (lf 1153052357631524902) (lf 123709622509721) (lf 123709622509721)) (lf 3391789)) (node (node (lf 48932092846089) (lf 1130538756467507222) (lf 48932092846089) (lf 48932092846089)) (node (lf 12685058205) (lf 1153049057351761932) (lf 12685058205) (lf 12685058205)) (node (lf 15101321433) (lf 9076897071433748742214) (lf 15101321433) (lf 15101321433)) (lf 3219847)) (node (node (lf 12282355879) (lf 140749300785200) (lf 12282355879) (lf 12282355879)) (node (lf 15503777927) (lf 107762206408726) (lf 15503777927) (lf 15503777927)) (lf 16040960235) (lf 116558702215196))) (node (node (node (lf 13490004101) (lf 117659958689846) (lf 13490004101) (lf 13490004101)) (node (lf 35737416622125) (lf 8781325793804024987656) (lf 35737416622125) (lf 35737416622125)) (node (lf 9003002018649834406084) (lf 135253218738246) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 17249059040)) (node (node (lf 99516071190661) (lf 1130537656284774412) (lf 99516071190661) (lf 99516071190661)) (node (lf 1515577) (lf 9003083039456151584776) (lf 1515577) (lf 1515577)) (node (lf 1827037) (lf 1153030368069730352) (lf 1827037) (lf 1827037)) (lf 3522881)) (node (node (lf 972878684850651272) (lf 16846258284) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 17114341567) (lf 129751902421006) (lf 17114341567) (lf 17114341567)) (node (lf 1876069) (lf 1153056760107286632) (lf 1876069) (lf 1876069)) (lf 6641602569237720039448)) (node (node (lf 12416589989) (lf 1071964473856475204) (lf 12416589989) (lf 12416589989)) (node (lf 110514274869385) (lf 6789194535126662774806) (lf 110514274869385) (lf 110514274869385)) (lf 8523735087) (lf 109961766567966)))) (node (node (node (node (lf 2483134469) (lf 109962706092076) (lf 2483134469) (lf 2483134469)) (node (lf 11745452171) (lf 140754334449752) (lf 11745452171) (lf 11745452171)) (node (lf 1663115) (lf 130852890460196) (lf 1663115) (lf 1663115)) (lf 16309182643)) (node (node (lf 1171471) (lf 139652204838996) (lf 1171471) (lf 1171471)) (node (lf 16308953267) (lf 1153011673687425032) (lf 16308953267) (lf 16308953267)) (node (lf 135804250415255) (lf 7969822192339821985828) (lf 135804250415255) (lf 135804250415255)) (lf 3375377)) (node (node (lf 100615582834835) (lf 1130485979774369812) (lf 100615582834835) (lf 100615582834835)) (node (lf 516139) (lf 107761535320076) (lf 516139) (lf 516139)) (node (lf 761885) (lf 8560181070686570725444) (lf 761885) (lf 761885)) (lf 3440993)) (node (node (lf 10551960982613777399830) (lf 1130534359360454692) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1153027620231151800) (lf 1153056754067488782) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 1892455) (lf 1245208))) (node (node (node (lf 1006706695) (lf 105564793733166) (lf 1006706695) (lf 1006706695)) (node (lf 130304007577741) (lf 7231754255613330292744) (lf 130304007577741) (lf 130304007577741)) (node (lf 1071978770662473870) (lf 118759067680816) (lf 1071978770662473870) (lf 1071978770662473870)) (lf 13798732086116386390070)) (node (node (lf 149534520999944) (lf 1130504670667014152) (lf 149534520999944) (lf 149534520999944)) (node (lf 6936804533563976614036) (lf 8707691939896383438856) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 53332287348761) (lf 8707655927592038826022) (lf 53332287348761) (lf 53332287348761)) (lf 3522847)) (node (node (lf 7896026205551489900678) (lf 16845553686) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 2056347) (lf 8560172032700990390284) (lf 2056347) (lf 2056347)) (node (lf 17114587351) (lf 1153056757691367492) (lf 17114587351) (lf 17114587351)) (lf 3408241)) (node (node (lf 12148056197) (lf 1130504673351368752) (lf 12148056197) (lf 12148056197)) (node (lf 1630279) (lf 7305703368091958116372) (lf 1630279) (lf 1630279)) (lf 16040911047) (lf 7379508363183486566428))) (node (node (node (lf 13355901063) (lf 109963242962996) (lf 13355901063) (lf 13355901063)) (node (lf 131403519221927) (lf 6124985639985762959368) (lf 131403519221927) (lf 131403519221927)) (node (lf 119311307530437) (lf 118760409858116) (lf 119311307530437) (lf 119311307530437)) (lf 2056435)) (node (node (lf 46732801187861) (lf 1130484879725854732) (lf 46732801187861) (lf 46732801187861)) (node (lf 135802102669479) (lf 8560262102494514708488) (lf 135802102669479) (lf 135802102669479)) (node (lf 119311307448473) (lf 8707691961886615994416) (lf 119311307448473) (lf 119311307448473)) (lf 3359031)) (node (node (lf 119307280507029) (lf 11812429872) (lf 119307280507029) (lf 119307280507029)) (node (lf 4362592303) (lf 82472901722126) (lf 4362592303) (lf 4362592303)) (node (lf 17248821465) (lf 1153049062452035672) (lf 17248821465) (lf 17248821465)) (lf 3408255)) (node (node (lf 100617059360903) (lf 1130531062167699512) (lf 100617059360903) (lf 100617059360903)) (node (lf 57729259987013) (lf 129752439291926) (lf 57729259987013) (lf 57729259987013)) (lf 1941613) (lf 139648446742556))) (node (node (node (lf 9597722763) (lf 139650191573046) (lf 9597722763) (lf 9597722763)) (node (lf 4362477615) (lf 96766150443016) (lf 4362477615) (lf 4362477615)) (node (lf 9003002017000365523092) (lf 130856380121176) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 141304291655872)) (node (node (lf 117108525670533) (lf 1130485979371716622) (lf 117108525670533) (lf 117108525670533)) (node (lf 35737953542169) (lf 1153056753664835592) (lf 35737953542169) (lf 35737953542169)) (node (lf 1810587) (lf 1153040263674527792) (lf 1810587) (lf 1810587)) (lf 3342661)) (node (node (lf 1302683) (lf 16509747227) (lf 1302683) (lf 1302683)) (node (lf 12819226783) (lf 17181032462) (lf 12819226783) (lf 12819226783)) (node (lf 7047258149) (lf 1153055660998295662) (lf 7047258149) (lf 7047258149)) (lf 95667712540696)) (node (node (lf 15637880997) (lf 140754334285892) (lf 15637880997) (lf 15637880997)) (node (lf 128107668906183) (lf 9076590800270807924758) (lf 128107668906183) (lf 128107668906183)) (lf 17114718439) (lf 1294366))))))
set_option maxRecDepth 524288 in
private def p24872 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x12aa74bc0f50a4a11ea6f2c3811bc93a562038e938b1a174a5d4c343068a203a09fc13f1752054c628413f82a2055c5d7413b827e003c09d4e91993a30941598bb88c7318e45d78c51028e2f6a31cc6391752053c5d0463982aa05245ea4633819604122f8c6390ada18ca2f6c5f10ad617b236cc7430db13a3e2d285cc84b7085c12d4e8d8b360722232c4650a253a2e30b86309d13185c743c5970c6106ae19483230a7606aa742c0a900253a0e1bd837f03c13a061bc82ea8ebf15a42b586048dbb096c32c86dc8e6f1bb439b46d78ebe1b5a73fc5a7009e1734342c6850e5d39f600f8231036539ee06581089cf301fc05a4e778a7a144a737c07f0131195632e867a8ca319442b886548ebf1d643af40ed81da39ba73ac5c503c138961b98e24835315140d44e73864e0cbc37cc29107411bae19086f90dd539c62de86690c9d39be29283909cdb091c126821b012d379e1bf8de69cd7193c32682e9095906560be81949cd30dcc3024e6780fe025a732c18302fa025a3a3c7570e8d398e10d80129cc30b3c0e94e5f86e60e6a72ec6950d0b1a1438083c69cb716cc1e34e59809e0f2272bc043009e2b6272ac6c50e931cec3a44e53852e0d02728c5c10ae9393e3b08694892f034c24b84529c67014471946c38d8639363ab86969c971d843974e498e021d5434a4e4793ca0aac49d4e45881a00b41dd4e438aea197c30d85129c831b0471fc7550e0138f6029807a9c7716d42e94e39855615fc01081b49c6f15f41f485cc9c6b0c0436587550dc538ce10c8085016902762a383830ce1026e04d8009013936b61bd8dac9c5738ac2a74e318cba14fc325866e9c5f05ec1b38111033d38b62a88e2b871a38a639187250de9389e0bf81a8874b14e41d24e2584320a3413743a58cba19d4086c3770ce1041e083800b02190e8e1d283230745385601b83b69c27114421884ac9bff020c04c44a5894a144a6e4c5510cce1a266cc871a8d0f0a346e44471870219ca12ec58d0769019e0208043008a00fc0338065017a37fc2388b7117b230f4616825d0d12167c34346e78afe06ca343c1ef18de00040f181eb1832313c2bf86868d1300f40f78c6f000207ac0f08c4f03c60ba460c8c770afe168c343c5cd0e621ccc34386890d861b9c0d98303044e0e141494471808200fc238843116bd11c6238803f08621b262178b7888e3010c01f8e1308e238540f7843116e911c6709806500ce010c01f86c91c2a00f42e38de3086211c41ec812d0f251b267098dff00ce010c01f8e1504ba11c40eb887088e30fc45b786c903c62d9a231c46308e2144a711c2e10ca537c60008df09c430a5c1764e1f806e0422372ce090dc938763aa872e9c37023404787ae9c33032c09e46738cba19ca70bc73b0dcd37fe6ff82cb017a019c0218045007e00f40008b71187a30b412e81e10ad215bc2cf85bb03c631bc60c857f0b9a1cc434386c30366089c11885eb18e137fe021803f1bfe38562188b689bff00f41658de3017a010c022803f1c2a37fc6f48431085e07bc1458b7916ea181c5bb85930be13856165803d1bc6019c01f8e1304be09740f781e316f22dd43648b669c2702f4022803f1bd138462c983b49c1b38342e64e0f884e10b42518512922f246448b85129c1b38243984e0b8b3600e41dc46fd8e321bf2704c7570d85381e24e83f907b1381606683409c07032c01a82bd0211380624d86528d9316842be80010b9a023c39b81b30d171a2c36440878306021a6f8c57d0b9a37541d547178e761c5a35fc431085e09ba349c6bf0aa21a4c39346b99be21ae26ffcb6f187609746154dfd8cba07842e085c50ce537ee06881369bf3032c09b4d8f8a46363a6fbc219051609ba6fac603016609ba6f9c359032537c63ae871a9bdf03fc07680129bdb03a407c80129bd7086413741938a4a064a6f4cb6b086230f26f3c54502fe02cc0d54de58cba150c30186709bc7171c0f04ddb82fa376a354c73b0d51378630b862e9bbf1d5c37d470d8eba1c326eec6a50e391c463ac86d68e1f1c94388468d8d1a1c3a6edc35303293766147839c9baf1bf438c86c68e2b133437d87570e29375637d87570e61374e2eb85e89ba30a3c6e34dcf8e7a183a6e6c21904d5372e2db85d28eb715a432747418b7a193a39ec75b0eba1cf2347c68f0e8137261a8839a9b8f0c641cd4dc5862a364a17ac2f51b870cd41394dc18432092a6dfc12d02dd36ce1ae8db28d671bc4352c7590d651a4637a80c30d221a926dec445091d36ee144838c9b730a5c10c8355068136de1ab80f3072136d60ca819106ae04226d9c29505ad36c618881749b5f03ec0bb4dad82fe04940d44dab8b2e0eea6d4c6c10ec31d5436546f78d261bda394c6850e52159a36ec6670ec21d0c36e4da787020dcc33c46db8eba1b6a6d2c0cb0025368e0bf81aa9b43112423d4d9f82f60a241b0838d034236763778d9b8eba1ae235ec7630e4a1af26ccc75d0eb5365e19282ec9b2b0c4c6c9c34f073536461c6875b0eba1bba6c7c35903291ade1af834702f209dc1c6808b0dea062c34886b69b1b05e4045818b1b17030c6c4c6b30eb21a820c9c17d01ea064a6c3c5730ade05fc0d48127024a194a1c8c17d03250e3e1c8831d071d36160bd852d06c2067a2aac07902ed154e2aa84eb0aa5360e17e835d071d) (q (ReplayFast.packedGroup 6 0x8ac0d94f9580460aac0da4f9389060f2a782c04b1e0939de01283df1cee06d27c0cf810e613e4614b837905dd3e3e27b84ae9d7b048406a4e779c121cc474746ff889239da345c0250b0e3af415586ff0d1606d27c6c04f0b663b1a7c5cf690d813e261558e390dca0c127c3c5870366375c1d54f8586a20e6c197824a9f073c8424387129c1b38e42bf8e0c9f0338240da4f7f8a8a389a354c6a90d891c062d38f648dc300941d581b508aa1c0216bc3210dc20b5a772c6810cee0e4c3394cb18b66013c1298ee497df099c2e081e088d32fbc2438cb088c311a42304f21809a3c827bec30f07353dee14b82be9ef311d41de4f778ade179a654c5db010208925f5cca917d53dd61ba83a09ee711dc0844f7186ea38d27b7c37d06810b6616c813c9e5b012c7964f6d8a4211e27b5c72f1ed338fc72d4ecb8b4a0f1c2be8eca9ecf151c6d14f658afa17327b1c57d1e813d862c183aa9ebf074c76983c89ebb11b41dd4f5b805a3d662c683b89eaf0d4c1c84cb1891632c25f7cbed090a2fba7aac37b03493d4e16684809ea30a6406a4ca9890e12246544f4f9832306c2438bce9b5711d46d54f4d80ae36ca79cc5470359264e4c989950a250bd61bc82f49e6b15140d34f1f808e3c7a795c5a703a13c762df83d89df7012477d4ee59dca396a788c59307713bee72d85b304a23b92775c53b1b453ace29181909d5315141c18da29cd704e409e837b1c6b15146d14db58b8e0f626d9c5b907b136360278eea8ebb1714735475980b23aa23aac3e71d651d460be8db48e9f0d346c647458b4e3ce23a1c5ab1e551cee021874e8e5b0f8c78e4725808638d2391c0431dd9066e0278efa8313013c788417982f206220bdc17b033506860bd81a0831705e40c5418782f2061a38cc2f91b65068e0bd81a2833f05ec0cf419d82f60672332c6590cc9199e32c86668e170fa479a46ed8e4a1c8a34ec6ed0d391c1e38c87068d471d0c35143218eb20c82374c7590e151b7e3ae86de8d071cec3a840058eaa001230ac7450c29159e396856686431ba419040058d060012785c17d1e153bde0248ef69d4f017c7534ef1809e3bc2173c3e505cd39f62c08e7c9cb7013c72d468786e61a1a086c65d0219381e02f8e069b1f05f46c740d583020352310c65f0c4119b632e866c8cdf197433746718cba19c20c7c17d031d06460be8190832f05f40cb45dd8cc217720d3c17f034d06b60bf81ac834b05fc0d24ef98a863be278ac5c31e2938c61be8e30813b197404e4de380c2378a7a5c335065e0bb27a4c5a51d960f0a7a3c44909553d1608e80129e770fa479d4f438a4a04227a0c5a71c96074a126c41f0a250926124832704993cd60118f349c3b100424d8eae8d9716943658e1d1d1d3cfe2c98f009b730de46dc47018546042236ac6ed0da91b2e365870103a60f24165848302793ca62de8f28896716942594f3d8b4a1a1279dc0231c6e375479a4f399cc2392e72585cc9e6f142425a4f358afa3af239bc0430b9a1cdc7914f33819e144a232c47308c93cc612c81d09e5f15ec2e64f2d8b4e3c12795cef704b23b9272ec5a51cb93ca6334864c9e4f01741748e749e4b16941e34f238032054c03540ab8156004a790c48707913c7e2d38eec9e3b15ec7474f1b8bb2144a78cc5d70bcd1cde39b869c9df3180c23846fb8df601aa253c4a71df13c5e36a85670dda1cb21ffc05f07fd11862308512887710ec2894f1580be12a41ec4e9d80963a726e4c52b1b9138d60a882af0e9f0b3c71a8e608e731d3c39c4f1384b220ea356c58d0d593bbe73086130e971b5431486ed0e951ab62368eee8d331ab439d869887eb16e41fa4f11859a3bc2787c1671dc300a403d47138e021d5438984cc8903013c7708ef088fb11f427c84809dff013c77f4f0d809e3984770cee10da93c2e29281909e13142428184aa9e0f14f406784ac8d571d543554f05859a074a781c50909553c0601983b89dff3b7c7698e609dc70114771806a9dfb18743274ea5890619420d4c1a91cf10ffe2dc83ff1d493bee1698eb51de23b4e769870687eb16341fa4ef98942144a77bc5ab078d1d5e096817485cf011476f42e385c60b9c1a0472b8eae1cac2b3474d8eaa1d3277ac0431cc316c473043f587ea174a762c01d075538660ae8e189c9b3b142f346fb9c9a1bea779c01d1d853bbe01b8eee9de316cc0e94eef88160eea776c25103a13bae2d981d307923ba61658ee78906194a772c7071da60742771c69d1dc31bb43848e5a9dbf16bc24283c89dbb0e0c2a38e269db71cd42e64ed9859a0abc76bce351d3d3b566ef8702896712cc36a4ed38e321b4a768c5bd0cd239c4767c5730c093b362bc85cc9d971734764ce3f0e5d3b1e12981d09d8b15cc3174ec38b06115c1d544b38dda1c241e344b1896214042594ec189a63afe22484ae9d7b11641d54ebb89d20f342714eb98b2e11ac72240038082046c001806a9d6f0b4c74f4eb58b5e122c1e44eb39d1e011439a8eb180d61a6e38c869a9d5f170c179c05707b10bc6178832d05e53ab60138e6e9d5718bc14d85f09d5304f4005807a9d4f15c4752c49d07b13a8e0058007026d3a8600381389d3f169c02581d29d3b03240a382cd03a6046c36882c98e761ab2162c2c9064a0b1274dc17b0cb214ac1b786650d7a067a74cc53d079a) (ReplayFast.packedGroup 6 0x25d2486c5871f2923ce2dc88c18b120fec2e946ab8b7216242e9411b8d821aac08d426780c625d4454826707b63cfc4e0897107da23044fb426792e2099c4af842f017623ca47dc929017623ea479c8f30a22141c27f850d0862245a133c8a9131a099c00a8e6484cf39944ce8031000e089c1338e090dce2562133c2670e063c944b44267830605fc0228043007e26b44868267016926760be809a931b22a44ce89c5008a399400a85a502fa00c44c6809b044e39024cec17d211201142d2860b1cca026c00a8031044e2674720c6e71c820f1a391c5b30e45272e1f88f109383272c1f689c0a13f0fc4705509d87b6382a84dc3990cf121d62448874a13304b40b840e38b0a0acc07150978b2e421a84ac33b065205f40c18097013600c4123509187c20f1a840c1810306018400949018a660682470cd9d071522a6405895f11c202e405e890100a222ca405c80b06520cec4549079005609142f649ef8b2600b420483b891b706040c1802d002522a646d897113de257c19d8329066242441229081115207a413580b920fa22aa840d08112bd424e1948331073542462f6880aa11b15bc2e94a019b5207424f7c80b211a424c84849eb93d60f941f089ee93d727ac1f58a00a12716246e9509191b625c2834c03520d1423e2419082a11b202c194833b211709142ca8f18a10b1814462c43504d1230621788c107da0f9c84248c1918a0f7c46049f78c1627da844c60b141123ce305895e91b7257c459860b211223cc21a88daa113257c05e88b2a10f101423583b491b702ec05e88daa10b10bc4f55083808a0f224bcc5a30b9923d62c988ef880a0ee2475c04511cf055c03548e38ade17ba46ec5890822174a09cc18106620cdc0bf81390282058c176480b92be25d4194833b049641e44bc90811166202c016842312c9202e454802d005600a4477860d11d6202c2da84151f41202e46e88e311ce0ca427f83370a1a23d4163847f1015420605e88e0a0ff16d474a5077806e11ec12e480b88ba0acc40549998a5a41524bcc60912f123be4cc907711dd2666115822f133126de83f825504a226da83fc5110a0e13fc286890304a6245a83ec18302fe02d283dc361071541e60c08183002541de11688e2a0eb044c0ce5073890a1c4c76f507183ae0c44109506f8b26164423b4fef8a363fba836c12f0266004a835c4b1096a11242745069857a411a137c21f04dd419e1bd8541026a389a832c5710ad218d2831c51b209141862a08127034d417e2a081271c4d417628d904920b737742a750598a36412482bcddd0aa141560d090538d72153a828c4d32079413e6cc8d9b06de40bc0d085f3209b027c21f4f378a7a3cdc21f504b889214f41e684d11d3212b474dc63b021e3a6a824c34d0117022c0c54495892a144a823c5990391077618881dd0415411629e83d5087d09c6301826d84e20cbc136504381ea3c2a7e0c3571f8141060eb82f0a063192c818503f90be0be4438503d81ea11e27a5c1d71e9609aa81dc5231b6d40e62f2881ca06f114406a4dd186e6374281ac34f062a0e7a819cf151b6a0bb2818c12d05dd40be1b785330ccd40b629c8560821b14fc086502b883e021a7e0c0f3031d17ae2c88fc10bd5033606681089d9f15c47675029819e409e30d8452a04b0b7402e8df8a04718747e650218a8604327efc5211fbd407e0eb826aa03b0d4c1cf501b842e09ec1194ff583be3a027bec3630cc9373e1b88f7c8e1f1c3c247473f9b9e183c2778ff50e7d4066186839aa02f06e415f50158bee199a809c5930775404631d810f05e1403e0ee82eaa01b148c6c78391005e024c0728012a017165c1dc50098a460e42803cd990ccd401622680d4a0070c640368174a00306e41604fe586a20a347f24fff889212b27fec53509ae15827fdc5f71b9d3fe626b83d5025612c27ebc56d1fad3fde29b85609b9f373c3334ff58dd210927f9c53b1b593fc61b786650d7a06827f7c0d902f13fb61cd8feb865e091a7f4c3770cea0e827f3c10107213f961b983a09fc7148c7ab4fe18c7a19927efc535099e1582387c70f0ec53f76122821d0bcd3f6e01b8f109fb316443188fd78ae6179a6c9c371060e364a7eac10f0c760bba7e9c1d704d13f462918dda97e7148c0ca4a7386e20c3c1cf46bb8d461aea537cbf314e6013c0268a6e94e72fcc551804b14e52fce0208043008a2fca724c04307ca16cc0358e4907913d362018f4c9a6f162c2c68d369baf00947cf8dd71d85369602c8da49f9f16cc0e84fcd819a0a825f7c05b17dd019e033806a9f9700740ab8fc98df63b0a7b0c45d1ec13d7e24182cb1ebd3f1e2cd84051e013f162d385cc9f87169c71b4fc18ae618d27d7c59b1f5d1b862c386e09f7f15046d14fbd80660eda7aec3f31eb93eee2bd8fb9803205443aa4fb78afe3e5a7dac59b00720ef22edc5db04493ece00e806a9f6312741f98db49f5f00e41dd4fad884e126624c84930a25038e07181b49db71a6c76d4fab84b23caa7d4c3f11e013e9e0a2806a9f4b11b470a443388ce117c21584330a253e8e2c684071e0136ae01b8daa887716147cb4439887210ea763c5ad1d8d3e7e1568f9e9f43162c2e94f9f8b0a06d2372c29705dd1aa6372830081c71aa40714f8788b23e1a7cec0cb1c4d3e6e2d681d09f33058471e4f97803e))) (q (ReplayFast.packedGroup 6 0x14fc33945e98b2a17a2130c26105d9459e04d902aa18b197c86250f3805e00c416245db852643ca042c0850bb5459630b875b0c5d43f61ab80fd21f944262a29108a2c70d141c64fd58a660dbc6cd8d991fa9458615f85990585457e31d84b4a2bb017c09e413186f604c28adc4d908850156106821500aa078287dc0f721f5456602c8136a2af16ec0f05115852644528aac3751b45454e2e1864ea2a315146d6514f8b8a193a897c5b5225d413637486a3084a030c20d904c8d671acc1c5514d84320a2c123473f85020db42fb873e9b133624063514b9cf2001c733412382463cd27fac1291fe945267f5839ca28f0dd41cf51458b821812878c63b021e43c28a1c08d030d140e28191418126021a89fce851e691af61b786bca27b0a5c175513b829229a289cce2700b2368a89bc35501fa02540c75135984e2dac12c8c44a267197433b513189ee13ec21f512f8b6e19ca896c02700f544ae2db864ea253134c0b850ef8a620dbc297811721dd403e1b5900ea24f31f463f860718f5440e2a28e272206368a0e1c355038603f415f510fa21e014c09e5125804e0912891c377073d1af610c82691b9a027c2f986bd120144861488d94a23f0a441d1511d87b61732861c215041a015473a500f8bee430c35ec6bd205d04c6098900e9b771bdc6dd511b8b12423684685e6a233025412241018a4a040288bc5331c5d445633d8c4aa227443c09e51119caa18a27b3c54707063d9a887c29901960afa886c64b0ce5442e32a8988a2133a146d151078cfe316a882c0fb0589440e08e8e848443088420e5101813a151c1c184351b45435686a8e4ca1ff14c46cf50fd837e0afa87dc1bf0589362e0468d8aa1f303dc15f50f7868e3932500c04b140143d6028805902dd43ce3408c4aa1e31994877c6bd033d3f563328fd5033d43b60938f5aa1d7261c4c48db88167180c05950e98a2a36da873c661043a0d02861c53321853d160918f44a1cb04748024e85815e3a12871c1b904193a5e26984491d2d02b61b581a0815702c405540a7815a029a859c0a506d642ca870c6d90d69437e73c80071cdd43762a38daca1b718bc16150d981d603f400950d7866a09aa86ac6b3071936766ce838ca1a7175c1234f679bfa016c7b350d183720b12867c335064e0b02053c0a7002543360e080790429188614d862081670e040598df6883b10742ee50b58532004a324c6492169186e32e84710a26170c30d84a10ca5432e1c88195005e0262864c195072200bc73750c78372083a6f5c3811bd5431614d8340a18702940d050c18ada15a432950bf9b3a0e1a85ec61b0ae942ee2a1866ca173021411250b78a8e0e0c33941018202065a85ac6450ae9428629290a0a07b137c81e50b38a6206827f3c3571fcd42c608b8531033d42be0798357032d37261ab83908cb319646e444bd87be12f24c6c5b31319239e02188e691d70f944754e778b0e39da7b1c3e91ec53b2e1ef8ecaa15b165c1da501586da40526dec5291b7942462bd8978924316144905075808a4242818c37d2061077603681dca0a3112482850018a6241d27f8c5331fe1019e00b80669f570d548004eed80863eaa16cc0d105b1196e0238eec8c2b196c30a4ed9828e3b62855c34d0115199629986648a5f0da42974fcf809e3f3a69bc5891a6d3bce1f58ef29ec3008c7b0502582ba40927f3c5251fcd3d7601b8f5c9f63017c7d84eb5809a3ad2854c3751dd5421e1a981929eb715148434a098b2a28224e0c5971381103e2078f5a9b6b01846da4e8d80723a32852c36f1b36366485250a786ea417a852c5330cca067c31d810f095d428e28c85508117147c04550a18722065403f8dee81ff03fc0cb466586de19927f0c1d71d0114be2978fe0a11314748244e4d8a3e3932843c37f016606b2841c5c309420f62806c359201941f63408de4a0e71a0404e4fd38a52146c2a74f55826a3d52062c1a10d7603127cac5310226067a7c3c2870e9d3de629686590aa2372438d85f31b36389404f81a09e73153c795c6890cc936f625c8dbc9da70de47e94eb18a8e0e0c3374e839c521542732c05b1ce93936046818a9c830e0c79c4a098062090c0e444bd803a15f43aa85a50afa3a3c00e87310e5e377c71f83ab097a420a4fbce831c4d27ae00d857f0ea927160218f2a8dc3377c70486e0938300dc7bc49b7809a053c839440388063d6a4d6c0250b0e0eaa4cec0530196056c09e498d9e423b4c7824969822604543f7495f893619424acc5911c9924a62af86768273017c78a813892430acc0da49178b26421a487c1f7058504e624e813892070b347a048fb80b20502460c07b02d60832133c26711662304003802710151d0e027874291bb00942c381b284cf099c460ce65115114462038f1084cf099c4af4507921a054475886c684cf05f4003880b006600bc460897504ce141c28888dd0136089c018801512da24844ac8f8712c923764ba82670a0e16ec46e45118b76001c405803311ba27aa283c50712ea099c48b8007125202ec48145079182001c405803304ce25d40e580430a0e27ac48b8929136e144434a87611d8e07442d98a088a23001c405802f002a01ac05d88fb02a6243a283c1cb118225d413380070a22141c46e85b5087e24a619d833104d641f248bc5891e31230613385b91182) (q (ReplayFast.packedGroup 6 0x16f430252418cba490492189fd1f86286c4948a38a4870b3c7e2857d090227b2920c9af245226aa91fc02b0cc2197c2cd85750b7a48fc30689ef136948fe91f92410c1a490c77f924593de281a921c9ef192549064f389790af248e291fc60d246e10341dc523da47a182c505523d8c1618345169229247727bc4fc523993de278291bc9ef142948d650289f307c2232a919c57d0af627ea918c5b30cb636a446e522f845a06ca916c55b093148ae2cb8da0a45315f41ef8e8ea44f0d4c0c745c18b6a1704107522588ae160c31442b5856a3f32911c04d09160f2a910cdb5243f109c37f521d8bee196290dc3610a5a38b290cc53b06ea389a0dbc0210b0a06da8dec22d2379485e19b833105d515962b28628a42b014403d4e598b663962909c0251f3d158e0128457055a158c7cf4e559caa06d2908ce3f0795483e01281b68ec71d8c7be520d955a0f7455746898a5a15443448664a41714d47ff51f58a5647d28a4c351229148261a791f3073d158e72a8562a40f04441b39052a0df148c0cb4da18a42133c6d04f1ba0de179c3308f1a850b0a148b14e299c52154a1c4c2f90711068e1b781a2a287147c8a1503d8a4a40f2475c01b11d5098e1888262a1f70c5c87d514786a6451a872c0e921c9248601089209fdf0d2c7f742218bfa088219dc33b04ce177c194824a8d97013c3654f7986de3de2827c533209d40ce02f9032a40b0da441a46b3868e1aca901c52b1001401e29590070a9d20a63bc84bf105148061608dab057d0bbe19182eea3ff170c32b46b38d66062a14cc0e705311ff6295852d0a521ff28fec46b0585471e05291c69f2b0d847ca40ad814a02b28fdc53d0959470e28091c2a3f3017c1ec46b98d7215428efc5c70ae92dae296905696032dac8ef8a49017a2c022eec47b08f218b478042238446177256fcd1d15bd47de2958e2ca1e70d1c7164adf958a43cc56f51d38ad20f623b1d1d30ec547d67958550a00f401c38d51f3865a0c8c1604f039e0610fa8f8c5531c520e3a8f7c3630cb1397e1a78e5e82030d5c0804d41889a0502694c52b0aa1347668e8d2907c23502879c3df15a134761f383ed1a391ede8798e6e8f5b0114765429988a20a6234cc69902311ea63db87ad04fa1ea23dbc28304f21eda8f6c6a50e3a154a8cbd197076d47ae2c683baa3d3145c44248898c7a22228f3c08d0fb9479645184b9113d3ce62958f38a32f0d5c07e8033031d3af618b80fb232d27de2e28f2713ed0a6614c8ebc91c715a447151e386c20e328f0c009000e02d23ebc51b0a2e1f5a14fc37d0c8a0a7a8efc0bb017228ea405d095101547761a383450f611ae635c819ea0a714b4829819e9edf197414b8f6ea037012c481479b81ee039c7424795a0361e6c25c8794a3b70f642b88452a3b3049c26c84aca3af112437f84270959438e18b90e2a3ab09541288c32a3a71bb42a851d18ae215a431751cf8ee213143fc51c58a5a0d848e251cd86ae05f42b990b92189472e44184c3110147263c684c51105471e1b58998a38b1a4c0d050558a5a0d8482a51c38a1210fa8b0c2c30c2e436e8b090daa03712fc26288988daf09f414188068123406c36b9014811702442f2808aa383017425651bf8b3218c2828c52520a1141e00e8506a37b01ac36181b2a37714940ca51b980ba078247dc01111f545660089158a23306ec88c51b7812a03c40c742e58636316a068c2e501a12dae58d8a7f016e2daa8bfc37722fd0046008800f016942f685e8512a36b083410580790ba5034606891b38c3a0a8288fc319223d098e08f8262819b03341c851b1825601440ba417b822205ea07fc52506b2025407f4d89811a36247264f7f86ea3dfa062c0a5018946be12c8cc29eb7027c8b84135826a3d6a78bcf17039d46b611f8292a3572ac455983e3155d46a629286fea34f45bc89641239d0a048c00951a58b86390a190c21706920c827bac3531ee9468e2098f0ea34315a42ca8054a33f166402a51718a7a45c28cec00900220422878c095032d3f861bc81d706de14cc7f090f105d9466e1b8830d073d42fe17c90bea33317cc8c9519789be155287fc0a521fd46560278eca8df30ddc1a886f88c93150c2ba86490bfe19ca30fc61f08a20a8214fc29f05d9464e14581d706f237328c8c3fd00f5463e008800b012d46360088096a30b020c8c2518b8cee3f928c4c281018540661b89018a1ab0d1c86a5187886a06928c2c1bb012d460e0138096a30315a43024dc786ea371a8bfc351074145f636087611f9d45ee3258ef8a2f3366c6cc8901205e027c8bc46918d220e3a8bcc5f304e53fc604f8ff0a2ef185c327510d86fa44328b9c371061a0e72870c3ed0b99435e2dc85748117406c870808a84c3075c769826d066a098216ad1731da506760ce810f20823f8433490d682f70d9c36f8d9b05aa05ec0e5809f04d145d6135831122e70cd47f04263853a3f82042c26301093b062c782488a3b04b429e8ec082f30d2c28e80df02f142c61ae838a921f0d9c858462b8d4a05e2313c58b0c61158e31585630c4d0b1e48782c69beb0dfc6fa5171887e0f3422145d98bb210fa8b7c00d000e026287cc1bf21f145b6299836f033d24061b789009bf337e41c842c58b1e162c162456f8ae615bc32941c7838e0b128b5c5c50ca509863348260a2d3) (ReplayFast.packedGroup 6 0x3f1c79089b0920f167c1fe8a6f107207ec48385bd144e23544ab8a0f07ce3cb40a586d30ec21a6c39788f980ce01ac79788f9003228dc11d90691279241e1fe8a6f107207ec19c833305d619742e48907059a22c44a7865112960f9c2b4859f0cbe14142858483095a0f2438187071bbe1cd479789550c5e11ac22a89490afa3b12483c59f03f60ff4282850b03a61b4436982c90d361c1c4838483095a24d4502894b118e3a740a5893100060f6c1f68df113d924d61fe83c907b6488c1f3894f246a3a747d7846d1269488e1ed83fd119622c41ef8e9d118622bc6f8c46d1f5d21e650983e7119120e619c833305d60ff419e85050a16084c3ac924d0b3e16d42dc826b096a20e44f389bd13aa255c51982cd1be120e6537833306720bac41c8879128b0cf4199826b138e26bc7b28a0a90f30cf4199826b0cba25144a189b905a2122c41d85f710f1251673082cf0da61c1c91189531076094c4a24839867a0ccc135833905d626fc4d4894713b6278c169848b107123664ff83e111b149361fe82132493163c895c6610cbe15d27b9c8d5141e0f844fe4a35917226bc1f089aa934f0cac199865d073619e248fc9a9128e276c0cd89e690ef21d44648a0307c227c243ac87511860f944f6487587ba0fac46347598cbe197489543fd8cbe0ccc32e833903ce07e40fe83fd0eb228d4175887522a621dc19c833305d6141432e850b095a1942462c9dd07c6276a43bc3db1c3a21dc91e8faf1c3a21dc2368eb90b7a490c19c833305d6197432884831b4223144d389bf12563a744a248c58cba19dc462487786720ccc175887707be25244d589d9059a270c4d5833d0cbe0ccc32e874104d637c44fc487786720ccc1758877138d246e237862e90ef197c3058a111ce2282a43aca350eb20ff41ed81fd03f2079c19583330cba3dcc43a8877123628442af839b0cf9246e1ef896690ef00ac2cd83b890ab24f476c8a368e971d2c4a189af124e26ec168848b055e21523a5c2cf10ee255448f894b0af60abc309874b1de121de43b848b141a3b644984877859e21da43ac5050a1612d419c833305d6246448d8a0313b626bc4a58a0f059a21d241cc25310713d762cd8f5ca48f182c4bd4f73885e07e40fe875906560ccc7b94a3587fa0f6c0158f9907fa28d43ac81f9248e492c1f4842f2491492e4e4860b085e285a924d2411385491e0fc8333146a48f42df81fd0eb20cac7b9c39b12c2197433c88c49ecb0b3c6f8c253107528d61fe8759146a242e485896a946b0f6c0158f9892370f8c4e4860d246d246648c83df07c627c248cca0307d227b2485c3e312dd241e32e865091ff27bc51748c58c1628d23acc20112e50ff610083fd118a1d6450248c587fa080492381e71ed226ca3acc3fd0402491c3b081fd13be079c4d981f9139a1d644a7865f0cba10c44898251008e196c0e68e610b3e0b2c48d8a268eb3012c0c482cd1d8e28140e68f6514450ff69238e3f0ec207f40fc81e706660ce43ac83fd05d6241c2d38f1f118a23fc0258f051d8e24244f189dd1e4210f44ed48ff8cbe141432e850b128e23fc48589570862252c256804f0cae3b1c2de8952921725341678eff1231231678f85a7118a251c47f890b12ae0b3c7788919839e252c129843d12a5242e70e8e5b129523162d38f051d6e279c70e8e5b13b5100632789bc87fb079c0fc81fd248e1d6446287311bbe0ff42cf85a70802490a1fec1e703f207f492387590ec2197c32e83fd120e3c7c0e982cb1216246448ec5c3123712a432b49199c7e1d8476381d30596197c32e89190cae16f472d8a0a9233120c1e4896a9217491c3b08ec703fa242c48489e3087a3da44ed490ba48e1d847638e3f1cc22474519843d1cb6283a483c1e712b9100619c833303ce07f492582ed0056198432f84fd0a1648f42ba89ab0b3207044dd8f61124e26740ad80cb093a3dca1fec1e703f207f49238759118a1cc46ef87610cc2143c32f833f0a0a13f432e800107fa10042e18e1d0952469491e86570b320b2c48389b113563b0c4dd49079e3e073c12989071222242c761891a920f10d44bd440183ce10021fec1e707fa10064b5804f12b90ff60f381fd07fa25744b182cf13090ff619c833303ce07f417681f9248e1d643b0833d080209a41fe89071e3e094c2178918920f241412a8837885e26e21fec3fd106d10060f392470ec210040e7895c8803079c4ae81e703f207f4923875904a60ce419982ed0802142c48383f71d3210f44ce8a1713f23cec49c490783ce07f419c833305da21c23acc76106660ce44d389bf0b4e3cb44a292490e62377c92682ed13aa0b3c7308ef1008e271c4838df10803100424e81610eb137c64e48df113860fdc4384df1800200ac79d8df11d8624ac22a89d3057a056c73d524d8ec226fc79689451c7e396c4e3924b87fa3c52923c1f903ce08043979247139a269c924c5a70b9a3b342be89cf13de270a923c72f03fa07e40f38201118a25ca91ec6610cbe166c2ba4f6584a210f448948c58056198432f88c51eca166c2ba85bf0c1a182c4e58a2c9ecb198432f923d0aea167c2df8f652483182c4fc523f8c1628b291ec5950b3248f42d3860d136948f63068f2f145d231619e8333247a48fc462924113b626a421a8efb1211490e2d285a7135d4906330865d2482)))) (q (q (ReplayFast.packedGroup 6 0x249a2cfc3ed0afa197c32e80431e82241c165815111e224c424f91fe8b3315f400e83ed1d8a11540018963007e11d401a80cb0af2010c3a58f41120e0b2c0a18109038225ac330850f067e141427e915d234a127450d45798cbe19744d785c9137911d61f6857d06660ce431d85a305da1734398872f1bbe1d8477a89af1376017c7798f611362249c24e80cb02be04f201fc3ed0afa0074330865f0b3211d42d185cd0e621cbc39a8ddf0ec21a6c7628ef508aa18dc0df81b9057a17bc49389b502a2108c03588e5007e39bc48244758b320fb42be86610a1e197c19f850509fa11d42ba91a50b3e173439887351bbe1a6c76282c708aa0af431b447587da15f432f89af1f8a1cc46ef8ec508aa18ba163c9bd127a010c0a88906847b1bec762401792c60ff42e582130e4a20e4163847500061d0c065823d11be005c2bc857b0bd228ba00bc01707ce1d540a181570d9602dc02c891088eb1d0c23a88f891bf0ff42e5821311be48f42bc857b11ee28bc11d88e291bf258c1fe85cb04261c9441c82c70e8608f41f38e7e847b0f9c91e89b1047a005c472823b1d1a41a44dd872d0e5e38fc17389bd0b7a26e477b87b7120908f64d8815711da1d5411e857b20d226ea3a1c743124e00642f488ec8e8723c41f3923d0072247c00c88df126608ec77f8e6f127a23f42de8743127123e62cd865f0c5d23c60ab8151126523b64d889b502ae15e43aa42c78e4a20e41f380450b36197c16388ed126a26ea476d23d0b3e1a163428f2e858f20e4392923d0b360ff42e5821312c6197c47685bd126a48f42cf832b067223c41638e8d047a23e4489491f87ce3b8a46fc0170032237a489ca311f7624e247cc3e711f2181c51748f188da10147d748ed8e4a20e41f3923d0b3e258c47688f1146e23e67b58f2e91e3166c32f893491db0f9c78648398e4a166c1fe85cb0426258c32f88b911da24d4027923d07fa234c2bd84051f5e115423688af055e20e477788d491db0ff491e88c907c63bfc46a88398b7a20e2392d23d07fa172c1098725118e16fc41cc85511a11c964b183fd0b96084c91e83a70bd220e44d78a07008615e43038a0b0b7a283c3a283db07de3ebc200846d08d624c43928a0c907348f42cd86610a1e0cfc28284fd234a16fc41c8a330c0e324a41cd23d0b7e0e9c41c8a2d137215e4021874507b60fbc7d784011eba11ac49c8725146120e62cd83a70c0e23e477a8fa907e21b4c4788faf0d36005c3a58a151eba11ac49b8725145d1d2e1f788e68b9312a40cdc5c30c99000e199833905d620e40fd800313be17244f3865f0cba17a43a0819b13c117261fe8003117e26a40218947107207ec4ef832b06723adc36987610d361cbc2e4874b07b60fbc1f683e713ba27644ed8f5d1d1a47f47d7474ba1222794834892d00323e9a2e4c83903f6000c4ef83fd117e08f44f0874b07ce17244ed474b8c76247c2e4c42f0337181c4f14003907207ec1fe86610cbe000c31d819b0e9626cc4a780431dea052c36686d30d36250c4f9801d00d648d439d82a311da244c0de85c90ae9244e2d89047039228942bb85950c26288439585d5085e288a476c03111da02dc2188912928707ec4d9814b0c7648f42e48e8d05461cea49ac46b0c5d17260fd823b11da02dc4898431086a17223a5c8390e96181c2f4897691f326ac84f89ae8e97000c41c819b06720ccc17585a30bd21d2c4da8943137215e449a85cd0e5e38fc75a88f8926b0f9c47cc42f135d1d2e2f485a3008639843b0872f0e96254c4a88ecd07ce10bc4a545e98cc217a23a5c0431cc21d8439786d30d36168c0a5873b05461d2c3a2806b00ce3b342bb8015039208f411d88f08e97052c39d82a300863984369869b120e0f6c1f783e708021d2c21789f91f5e3d7423589391db228c23a5c63b0a0a142c25a89ed1f5e1154236846b0e95100650189f1142e16fc91e419b83f60ff446588b91162169c200885511a216fc463819b0916488c1f188c890ab198430388cd0bd308f42f444019d6e1d8439783fd0cc2197c91e88c32452231c2ba8595119a181c1e4c42f11a1000e41c81fb06720ccc17583fd0cbe197400183c922a623521e4c6610a1e197c19f850509fa19741e489b3128626f4020814b0b86469491e86570b3226ac24d89bb120e26c420086968793010c1e4859f0b86289c4ab8f2d02961b4c3b0869b0e5e241c4fe88f907b60fbc7d78a1b08da11ac42a490787da3eca1e4c0430cc2197c32e923d0aea15dc2cc83c9120e255432b849b126925564818956926b197c282865d0a16193c25749078792197c32e894f144e27cc512814b0cae0074035849b0d2e284c200cddf1de50f2632f865d0792289c4f9865707d6126c50943c98cbe19741f783ed13fa27c424d8656800720e40fd833906660bac1fe865f0cba0f2491e80031ee628d491a88770cae490c241840107ce0fb44f6440187fa488c463400394de197c32e80030c9e2352001c90700061002483c65f0cba193c4ab4003859a052c00181891e5a2812001c65f0cba1b4436982c90d36000c0358483003a195c4fe44018cbe197420043c987fa29bc41c81fb06720ccc175865d0b3e241c4d988b9128626bc4de83e7126a1a5471f8ea5079124d60a583e700ce01ac472801d003208ec4d5892720d226ec797872f1c7e) (q (ReplayFast.packedGroup 6 0x27b607990168dcb0c2c7c8437b891631b2092c37b024a0c2c37249e9851247c21c5c343071524466cd8d991b0a24447be438b85fe0e2a4efc37d0ce126a604f89a893b7122c61e49d585020db47fd49d3860e38824e6c36d243926e65c491af1a0d26d61b9828d1b9926ce61a8c9704b22df24d4d1d5226926761a98dce92af0dcc6ec49558c0e282a1a6c33d0699254618786869237246c15f494f86d219624a5d1ed1fdd25261b08284928f0d7c1c6494586a23fa21a6c003048d022e1a6808a92870d4c1cd493d82262f9a49cc51b068e486a49ad05b02f11d3e28d874e818b0dac06249338c522eba498c313074524be1c1905e924f31742458c68923f122c605491d8a824762489cc8118a20ab460d4911821e18ec25849078bca2c9a482c68517b51d1e3a38cf291fb14d425648f986ea3efa47bc3511fd923d618a8e5e91e3148c2b048ed845a2372474c22d2461239627b839091bf093c8be48d989162c4a130c37d04c1232e0348304916333941f08cf2913334741f283ef07d6347a437c3dd07c62b1a42ac3e915a520e662f8c6d07c22a1a41bc43515c51ae629683670d711d567a98c588e9736a47cf45818b0246f23a3ccfd09162ff23a2c2cf04a6073a3a1c585004a395491247258082006c0a5806a8df730fc54380bb16e51b2e2c88e8a8d0b1a145ec848918ed1a16243848517c918a63148bab08ae2ed2314c45b08b2319a2f7c479201611ea2f4c581245d17362eb91810bcd172601283aa8b8b11547da45bf8a0a142c25588b911aa231c46482cf090a21ba2cfca0b1466121450b459b938e275424289c88b2b197484d45799d86375471b45678b6e066a288ca2f0c0e28c2259c14f1f05100650a83fd8c0e285a1e7c2cb090626721e4c5a520e90066022801902a201aa16fc65f0cba171416f864e878f198432e825f22890b0e28584fd08ee14141df84ab145e27d450a8c9308ae121444c41d58abe44ca0afc61305a6159c36a81d48007000c0af424b8082052c4834003800609ac2ca81e303d2092c28889cc8497000c13585950586092a163c42f14610b0e30685cc856f10bc516415f82be25aa135c6610cbe477a0afc3fd116a057c125c00303d225ca0afc00303c6198432f85a507ce057c2cd8e51058e1984766824b0c16179c516424b8cc2179c4e7415f800607940f1815f008a3b2c12589fb04d6050c0ab8151029627c4497894908de380a135c24b13f6000c0f189c307ce169402283c70e121a7403580670c1a006447489f5125e0af4504424b87ce169402286848073197c32e803882bf269c4f440398b8a193200bcf3d0e59000e4ae83fd002e169c01c800303ee22f40af872f0ec23c7c45682c3059638fc12582b711921004463826b07b60fa470588c284d7234c46484fd0a1609ac91e88c308ee115c44e426b859612cc46a88bd067a0ccc2df826b11a20f2412983cf108512ce32f865d22a5100632e804f07c63b7c72c8ea511a90ade00b83fd0072000c2d381f7117a057c39787611e3e22b41618e3f0e621d1c6ef82b711aa3adc4588401118e013c7c988c700b2058c12588d30c2615ec165832b09fa197470c88af072212cc461909d1cb218f43d087dd01b2036c31444b387be3d82200c49d087a0f2645e833d0666197413588d104a6214431e884a8587073c77882530af2231a15bc2b705960b8474f88b0856f197c32e895f0e82231c7c688d082bf00e41fe815f1186166c00b85a70cc20adc76685e711990ade01c83fd02be4274461415f87fa000c0fb8039117a005c91488c70c160f2201cc017056e00e41f38043096500e615b87610e5e1b346ef8017000607dc01c815f04960b0c4e189c91de6274a161d2331f8a0fbc1f6860b0801057e32f859f02be0b0a2cfc5a7223a382a01cc017000607dc2e4803911ea167c3068a070b9b10bc91f45c98006092c15b87610e5e005c2d381f7246643844e189ed085e49022cfc9c70a23273c217860713a10e7621789f8858715ec84f8a0c856f000c0fb801712c20a044e2424b8cbe057e15b91be802f000c0ff89728007005c4b9859f12c6000c1fe832b0a0a0ccc19c850b03f6163c01f92490b6e173c2da82ed0496144425589a7073a0b0c0af879310e20bf4440415f8cbe0cac19c84d302be436a288c9a70cba21c444b88930c7a28e2161d03f1101092e19c833305da163c01f85c91f5e092c4a28a0e84970f944d38039067a0cac19c8a1f0d5a11ac2888fa30586092c74645c9934e2364508459f802e258c1fe88cb03f6163c89588b9117a0cf419983390b6e16d417688d504d63d944684599893e19320cdc5b3009e197c32e864d1ebe193a01fc6610cbe435a00bc96300060ff42e58213002e00fc45c88c3232a231c0cd8047086222b22bcc43d11a111d6018823b1cdd066e1fe9195118e169c32f865d03361cbc3b08e6103a62354165891c83370ff48ca88c700be15f47e188c9093a066c46a874507b6215478e88d08337197c32e819a807f005c1fe85cb042600fc0228ecb07ce169423a82c787ce011479e403f802e0ff42e58213007e27b421789f90c0e0b1a23acecd058f17a44fa403f8afa0fb401f8ddf0e6217347e285a1106e490a01fc00312c600fc23a83ed0afa0b1c34d87351f8a15e2163c00312c600fc23a83ed0b320b1c2cf89bb1ec2) (ReplayFast.packedGroup 6 0x276401283c713c61684303857913c216444f242e78a9219da163c9370c1a24aa15bc2af01de0adc48c842f058e0fbc1f488c303da0b9c4e142c7923210bc4f883ed119207b417389c8856f066c07782af056e0b1c1358593142a10bc1fe42c78b96280c43c92370c0e183450b83c713910ade1f783e3056e231c4f78a0712aa0f1c30689c6856f0fbc18082c704d6164c18182b700060ce41958623058210bc4cf88d1055a07b42cf89d1045a2032181c26b0b260fbc18082c70c46000c19c832b05820cf41998607119a266c0f682ad08621afc4e7891504aa20c2180c003067a0ccc4ee898f118a0c041f481ed13b226fc2cf842f08621afc91c822d13c6242412a8806858f16fc181840107c60fa41638607073a19541359245123119562cb859113e90e7647f89fa858f0fa41f1865504d60e742cb82c68cab198432f8919141a282c2cb8e50880316fc1818a190caa2464135842f0b22100232ac6610cbe165c72883fd246d16fe1f783e707da28645018a3113e10c0e46488d307c60fa44638a3111850abe07785cb0336000c1578210860327741f788be857f0be485842af81de066c4c482af12c60c0c51382bf12de0c0449145118be23a2423c430392de25744b18303127d0c0632e815506023e22181c65d029e0b3479686d11c2e0c0c180c3850cf10afe001832b0672263c4cb898b06020afc6d58a27132225042be83e920350c06001898b0b4e263c4cb865f0a22250451389251e760c02288c0030cbe0b340258f6306033a1c4c842af81de066c001850f0a0a13f428588430602263c4cb898b0a220abc5138941059a012c7b1890313220f8c4c9842f13de267c303899a8a23000c4c7898b132e14444a0814f059a3b5a288c0031342265c19c832b058213f42858a2708f6249422d88608603066c19c8301144e0abc001832b0582218a180c19b01de16fc4b183011086257480d893e860310bc4b783e90602278c4ec860724710c064ae893f0b4e053c1668f050da2385c1808655055a27bc28845bf833603bc485896b12c625bc4ae898d127d03be4b98631040e03ba2ccc9dd055a28622cac59512c5159e2f2880e81df25cc318819b01de159c46488bf0006197c1958333067207bc2cc88d30c4e3e8415f85b70b7236ac17688750b7d166645c8003116e22fc330865f06560ccc19c8623055a0b042cc88d50b6e258442f85750b1a21da2ccc63b059e0bb442b4567800622dc45f832b0672246c0f782c111a622e42cc82ad0eb228bc46a40ef92e626240cd80ef13fa246c1c2897d0b36000c19c832b12360b044b1801b055a3e7c362885f1c2e232a077c9730c62066c0f780030d86265c39d80ef0ace268239dc00307d60f944c888eb1329159e001898b0086263c287850509fa142c7e589910b1a00fc4c98eff0ace268a361c9730c62066c0f7801b10e203bc4498961134e1cec50d89e70d8626f239dc01b112625844d3833906660bb4001832b05821cec4ee89b1055a0b3c429473b92c6055c49682ad0e75269e4f28a19137628dc4738e4f1de9258619983391e2a0bac3ac492d9376375c4d588eb8b1a00fa449c96f12c6006c4498a0d135e1b0e7cf86c311cd224e00d804511d61a5c34a8e091c7e3e7c76f89bb0ace28da077c9730c6207bc4c4819b0006143c32f832b0a0a0ccc32e83390a16162c3138fa10c5e19e471d82bf0b6e16e422a80ef0206274c14784ab087e3a1447d896b12c625bc4c289b7127d21c6438896f07ca25aa438c97307ea25bc1f589668cab276415689fa8c6326240cd89a68b2b0ab44be42af800616544c789a1055e24922cace47055a0acc49642c39b56165c15f863083370b0c0cd8595085e491a173c60b0c1a285c51683e92475066e0cd890b05bf07544c4419b8b2a0b7c0cd896b12ba18ec4c4865f0cba013c44b82e70c7a3d04438857710860c2431842e78a0a142c44981d50955066e4c2895d12d6066c30585bd12f50b7e0f888b51312165413a82df12c20b9a16fc2df067a1414199850b1b6a1afc6f182dd061a12bc2af865485cf262416f81d50006256c4c2896b12de15fc1738ec912f125861f783e703aa280a2cac9610b2a2622161c2c312e50c8619086f09087000c2bf857b1341207600188b7045a23322cfc003067a0cac1228f3f0699166e001895a85c311542f842c383e62624330833d0666197416185b905c207542188e950cf2174c1cc82090b1225842cd859f103a0fac50b8609142920764fc860913e9167e199833d04e625744bd82531085166e468860911990b862dc843d0c0a19e41478268858726240ea8661067a0ccc32e8205058616d484242c380060cf44c482e112d60814195865d0a0a198451a82470412142c255865f0b3e19e41898627103a21dc161895d207232c42cd481d89fa142c2c690770771167e001833d0656091c2858505095627444688a170b3e2b1c1f2881c958f000c4cf822d145928d62c485e685c314142858759146a0b840ea84ac947348443604a358cbe19742db864c9463165c13545998cbe0ccc32e833905da0bac2db85989237000c32f832b0672162c48d8626945f0b3c42b4a2780522896029815b00f5288e2b4864c943f0d1c28d8b6b031511de22484cf08ed284e1448e2c94130f4c79b4a05866a0c9c15f49fd8cba19e24f9c00b1d41))) (q (q (ReplayFast.packedGroup 6 0x7dc611492d82a627aa492cc83124a308c49d8c7703f6322c2d2892d03a631245db8203126d24ee641892518462edc0fd8c8b03a63124496842f192e080c2d089379c1a3162496c1fb19160f8c495cc7713de24562178915192524960e981f91891242e72d8c348c1b11ac7d741d38c1a2df40fd8c8b0c16074a306c60d01761024548460d83f6322c4858a910c1a324c79f868a923710bc63b490b805a242a48ccc77085e24563038c96921718347888c928dfb183464941fb83f631247d18b2912161bf461a490b880e06bc219ce0b184507ee0fd820715222df47d180b7165107ee2198c2303f631241008a911f461a2a484c1fb189110ce5db8433186a07bc6248fa316521bf60fa80bd152110ce21d81af1892081c54880211302261437e8ee307ca320c203843304b91bf60a8820518b1038e06480e288073da463b43cf845a324a0d7c3cf152206bc63b86fd18d2100c479c8e319151bf647986fd16f923ce0d78c77008e10bc64b8ec70d9a382414388dc879f006c0d78c77079e1052471c60b03651d565948f3f19251bf60d7843b886231da20ac43116f90f3e12881af18ee10542f48c93079e10ec64543cf938a1d841e7443b835e23cc63b441580861b043b08ec7036710bc64b41af809e06bc0d9841515220f841f28c6919063e8c594907f192e3b1c30486cd1926382448b843b193510560d983db035e16cc027841518d200941048c590dfa1b3470485e911ba3e7c64982271936238c7d046fd9d8e196c64b843516f9105620781ae83a710d464b41b3835e16cc02781b31522074c63489ef1f46324c5948e7d0d821d8414081d083a706bc0d98a91082a0efc3aa81d3041231620d9c1b30d1702f459441b3803606bc7d18c690b0e3da436085e903660c0664982270bd906be6458301191616cc13a81af03960f6c1f383df07c62a446348c830d1600b44608fb700a21b045be87610cb51a2e6458275035e072c594830107b60f9c1ef83e3152231a4641802711821b0c8b78fbd0a4a0d642368390879f006c2bf86c1050e06ca180c57f1cfd074e0e98bb7121a1a2c36086c7190638fc37e8e59135a120c22a816109c9074e2d9804f06021b3438181d3079e39623aacc7704121d545f24903886209b247fcbb706021cc2470c153029a2edc1e38be4847b007411e48d5803a0fac7e448d38016001c09e48cb9fde37742df4237800608da437c3e510dd22fe2e888be9193010c7634303899e0c0a311c5410c4511de2908476918f161c90741b7856606da0d1c53303450d36195834c918b000c4d2464986fa1922461c589234122fe18b90cc91733f9c8cb48b7862e43e2449c53f0b9219ba43cc44909a2166212ac27504aa2e6c1288cd690ef0e041a0487586ee39a2438c9a9226a2de41298b6890c30d8485f890e815b0d14056485386c647da421c34b1c9920e66c590f6870f117c24b422b84562c9c117c22f162e08b458d427784ee0e1a1fecae9181a05145e442d190720b441fe8bf685a30b4c1688cba907333841688bfe84ab17cc4dc825504a62e123aec409082611f23a3c6850e8d0abe15788388eb3383c78146a9885e12c2234c46917d63292155c2ab1c720554354474d816e2a4a3a2d1790ddd08ae1178c1d0456310a117c231045e304a39dc32305d51b864378ac28d87003400380968d7f23840cf46b381f6368228fc51f011a1aca056c36104fa367405646998a32486a336c113097e414a330c5f30cb115961bf85648cbf180c712465586e60a3c6ca45a986a6148c5f985a9072118de2a286319b4644e4850433d8a520cf2311c451025e12ba2e4c6470c8615d22dfc4bf1fa516a690c83c72151167e29680ac8b330f348fd45958a7219d41bb866e8b23180c6f545798a7e19b22b2c53b1dd6369471344bd8a4640b2120c5ff0bf615d211bc23704820d02200cf9f0c261b043a6864085a30b441668cc087fb2ffc1678bf080df01d40378012878f01fc0178da4873b368c1918194867b145c2a743038a6a3d1a170c5a90e890b1e3298f6f0c990b0e2d380430afe006c16181d3058e01ac17d8f811f890b1e2bf8eda8587169c2bf8e4a849701040a280c90d32092a15bc57b0aca3cba157c2af150a0f7454142af87d60f9462e426b88da387a077c98903aa03ba0cdc02d076d03be077819b0006197c19583390586066c15b800306720cac160885f0b2a256a125c01b008201aa077c2b7055e03bc0cd80030496265c4ee89f105c209ac16386970e620c0c78a894d0e4a23240f6924a8607000c4cb857f12f2286a163c003132e00942bf8e0911ba06d4163859885c3000c4cb857f0cbe280c73b8e8f054616643988ddf1c12172446e84550c6e0b1e2c885e51429092e15b82af01de066c125859b12ce258c2bf865f0a0a19742858dd7058e0b8425e8a0d060600942bf865f1bbe38242e488dd036a115415186370b22179450342e18afe231c4698e771d1e0a8c3988ddf05c21722163c2c712d50c0e39889790eba283a163c68b1bae15fc32f85a51cee3a3c15187310e5e377c71f85c91e421154181893b0c6e07b42c882c6860724fc180c0cb02b600a4370424b8b360abc13582b701de066c31881ed06020f1c4b38577060623743638e090d361cc471b89790b422344519824b1e2a254a181c2270bda25ec30389768603) (ReplayFast.packedGroup 6 0x8146244019803e30d4021801718d2007403380190da61a6c38388e700d6320c0a58be507fe07aa033c0671846005c63483e118ee10c40f14019803231dc00f8c350086074421781d283a310ec00cc0671846007c61a8043002e31a400e81891f9e3bc45f2824f05960744384869d003201ac5db8143006a032c0fb8e8522b107de0338c2303c72df405d890883a3007c4854067803e30d4021801718d200742c3806703a21a5c34a8ddf1c1238fc46e81b51f3e0a9415481e3086207ae72d8c7683c7326c2c58227002e31a44d68e3f0ec2007c61a858712fe260c5be81d31ba6324c11485e1085e31dc2d98fcf1cb21ca412b84450dd618520e9cc35192e26cc7cd41d1803e30d4021801718d2019c2838bb7003a239c3928c8317ca0ffc63b801f186a005c634858708223e2c0da8f9f0546326c7d0846f20c9019e00f8c350086005c634801d07b60f841f58c77190616e41ff843117ca3e841668c9b1f3e1b043b081cd085e26ca00fc01718d207d40f78a911892007c1f0806718ed007e00f8bb703d2308c0fa8a9103e631640f78c49017a2ca40e886971c12074a0e8c0bb0e4a07420e9c01718d207a461181ef189207d4548801d0bd20c0446e411b9892019e05d8414803f005c63481f5152207cc62c81ef189207a4611890d0d8e1a6c05d8b7d087600661f08018802f005c548801f1916019c0fa8c3480cf007c6458017152201061038201189206bc611401f802e2a44204801e802f046c00b8c8b0b1a00dc20383b8802f046c00f83db002e30d40208c770b4a270464d84051906019c61189eb0e5a055c0a6872f18b22f9471f805d05ba423c70c4067802e019c61a40178086007c1ed811b080a0fc46418c771382005c64d41d197ca0f1c5be406780ce312402081e518b21a2c63b85a5003e0f6c0e98be503a2320c2e284b283a7046c1e380bb16f9019e0208c7703a2320c033894c83a3101400f406782ae27ac0f18c2280830fc400fc11b006e36ac64d857b0082007c5488e0b1846006c7cf8e090e62019c8098c930c0e325c0e88e8f123507461f3891a80cf382c6118041023636ac64d801f1522006c7cf8e090e621b143a482ad08aa11b415b83ef1905007e033801f03ce308a00fc1d11906019c020811b1b56326c2bd8981130a074c239801f1c121cc4396922118ed007e08d8dab19360ab47cf81b1003e2ca40f68f3f079e31220e9c11b1b56326c02082ad00ce15ec01b90131926074c0d8822d03da31220e9c11b006e404c64981d1190636ac64d8e090e621cb448c41d180ce046c01b846d03da404c37e8c4880cf046c7d28c8300ce0fbc1f1892b1521019e02085cb023636ac61a85a7193615ec01b8f2f20361cd45f2869b00ce2894548406785ee046c641806302ae084410980670f263ebc59480fb04763a32020c11b1b56326c2bd8c590082308c7d7845508da07dc0fe81e5190631245488c3507de3f14305872f0e66325c3b087171e3e02f45be8b29087a0f1c47086850999010662c811b006e074461a81eb1892010423690130df901060f88a91003607ac62481d3023626044c28c83054e2f94020814d017a16043aa42a7806e032c812815d00ba0b7409e80130a8238540fdc41f08c9074662c81d3023636ac64d857b12fe260c2d381af1892080c548801b008607ec6418fc51e821cc439787351c121d8434d86e7036a074403582a705620d9410b814d05ad074e08d82ab186a06bc624820303a50aae08d81f103a72a441f781d283f73e9408d41d39f4a320a08dc11b18ee0aac1618be507e6100c62c81d3189207ec6458bb708ce326c7dc8ed904be2a42155c11b18ee100c62c82ab03f6322c5db83db081a2a44022893a85870b0c1f9c2ab03f6322c2bf857b1846183464d42c3880631640fd8c8b176e046c63b82ab1f722a440168f9882370aac1f9843305560fcc2018c5903a631240fd8c8b176e046c548802d1d72326c7cc8be51db2097e0f68c348237046c2018c5903f6322c12f8c35122e0b0a12fc2ab07e626044c28db5084e48b4221411b8806316415581d3189207ec6458bb70b4a169c2d08c77186a325c1f981e31f6236d40f6825f18462f942418a911bc638e4020814501920b2c08d440383a631240fd8c8b1282074c624892d176e1cdc6118925126e2a4420180331652119c64d89210d8202dc5be8f690875119e84b82aa88071cdc6118925126e2a4415584031936165c23584050775100e0218bb705562484360840508ce100a49bc1d304063122492c7371846074c624891704062a4248bc3db03f6322c0e5804307ce31dc2338033085e2ca448b86c10ec224940e8491785562edc4908e7d1936245c6494467855626044c289cb192624dc113823116523c042b48fbd22de37fc233849907b124de0fd8c8b176e00840e586e70d821d840e8842f124b10c44d9473783a607dc62442ab83a631241558c59126e07ec64581d318920aac62c89411906249454883ef176e15fc4a987371869254e0e98c49055625360f58c589283169c496c1eb18690aae4968c7703f6322c641892515220fbc0e98c49176e250461182c31c1a0aac61a85a10596325c12f8de2928324b484f8c76925b2edc6418925152207ec64583ef008a24b462c893b9cba0062496c1fb19162edc64189251522074c624892d126f)) (q (ReplayFast.packedGroup 6 0x3543c2836f0a920c047f391c923d23ce48039053133218ec2f9810f013e3cdc75d867f0cc10c0628c836f06b2152418084490a4a03b407f8391056e412c29e83d5120212dc79c90530c76043c83549018a7a47ec74d84aa86030dbc2a491c912560c0479c900720a6266438d863b0be6043c04f853d1e6e3aec85240d58a321e1406a879106b2064c2a4867b120213641db8c6b122322541d4889c92031e440cc88ff892623d629e852d214a244427c845107aa23fa394c53d033247ec284904f09271c6c1b240d586b2064c8f4879106de152433d88f50b3e24048b68841013e043c10c87290cc212dc79c90070c7617cc79b83d50926004c07280d5065a37da330c36f190a472c1e691fb0cc2470a495c35909f211441598391012a0422492c057232123d66cd871b06011e163c287fe91cf219444f838b098a38a23c2c88d11ce249447a90670636152433d8c5b0f0a0bf442b4925911a419c473854905460c6c33d8c5b05fe0be43c541a780f63e6402881a691cf239c3ff491b8256400a48cc3d50961245e0908012922b0484072817092170f3420c406f80de1062484ce63068123fe0098093056523d63459137227e3a1409988f3a0da398c39448e78f22048e82f832d20c2049c0548123099a40da472c35913d9238e82f832d024e439489f42618a5a0982470c2911261224e007800702111e563ce84c511351c062a28f9d221118563ca87008a0702540094233811e179411941c38f2a138c67f41318a322732075c17f061206e414b8f6f140a04c40e1821b01d6004a1bfc379203d0b8e171861d22d5029e07990d080870dfc10c83590f22010c30a80a71e8a140c6d14043823a039402148618696062a42ec05302811f461a88dd08f7f0d441488dc68f5b148c3c88359201a0e4400684cc8f270e0c881879186b246da3c1c319228d1d9e18c829112851d5604984f902463d1406a474da04e144a3a4c3531ba11cf614688f48acb148c2b24737800a1b0235dc2910e0d02fe48086bb017d1cce7de8e151d651cbe635872d8abe317a394c41f22810b7614182dc858f4314163472585224522349ca1f127202e48e245e1813e197a130c6930b3d06760eb8261013e067225ecfe30a4605f432e8539074a165433a84bd08521784814851284bf44dc6db8fc101e613e40498f4504be0cb406a81228e0f0dc418689428e03138c642427f86c609fc6c890148dfb09fc1af8e2c8dd70a5c1848fe08dbb0df4325866e8c4318842ba46d38bf6224a310c44f0c4111161af84448cdf150c33746c78b2e10620d6c54120da06b20d7c285035e1bba35fc3d523f508ee03f816f21ea009c0094217842e08ea337c6810cdd1a2e228812f01d63d42318c375220518561bf80a7034906be0eb81ae8c2337bc785460d86a60dd431845e18aae148c7ab817d0cba0e9421484608bb30f5403d45d7814a462208dc5350235171607785128b4f0e0c8814581877211da2b2c3591b1e024c1c880950ac911be33182cb08dd15fe1db83b5000e474a283c02d00ae01ea266c0e5024512ce14490d488e7148c1ac8d8f078e0e42237c6510c7a005a236c297061640c2233c4f923f5111613e90d4887b192c258443b8cea1582219c34f1ca508f62c383eb04791056018801288070c041ffcddd10850fce1bc8f4a87e3184439e902e85f70fc417d82fd10b10fc63c282f90f190f3e8f9913c87670a2c76943658aa214ac29688008603146469442dd868a214a16bc489090a3002161cccf05a6303215bc013020a042404991ba85670d640ca42b1815609ca155c32d1b85037e6008c05090a300a06dc0db05561d9c06f87908557036406e87d081b71efc3c180db10b90aa62eb85d8854f009c0288e67201a44b20e6c251008e0732152c2b3222206d20c8c18f03220c8c12fc4f71c4d095e0a4815517ed038e22d802101c508ee1b686dc8453118427241f7821e1afa0f5c34310c1078e7a1818e83a7290c1188af4835f36646cd8533035e067a0e8c10f22bd072e75481b3886a41ca0d7d0110cc9046e22484cf095d019e0a7814b150d01065bf874d1655007e23283b320f10066109802b0419005e00c8c8b002e31a400f83ed15220f7c63b842f192e010461181f900cd010608d8c59003e005c634801919160f7c63b804107d2320c1f68a91036605840b38be5176e38e436087611e0a30d40f681af189106ce08d8c59003e0f6c00b8c690032322c1ef8c7700820fb4548805707d2320c0d78c4903da30d4787807b176e002c71c86c10ec23c145f2849d086239aa0d7c0191916005c634801f07be238c63b411b8032322c00b8c69003e0fb454883df18ee10bc64b820300cf182c624404391ca389a00fc0191916010c63b891500ce2ca400f8a91008631dc08d823f0bd9019e00f8a91008631dc05b84148087005c634801f152200643d68c8a8083006464585a10365007e00c8c8b008231dc2d2801f186a005c63481e703e2308c62c80432452383447f404397ca013400c8c8b002e3b2c63440418082007c12f404198920064479401f803e31dc020872f0ec2072c217843116fa011c0e940418032322c00b870118d1007e00b8c690032322c00f87070e6a48a200fc0191916013c792401980322a4400f80411869006600c8c59008607fc6114043803e30d400c8c59035e) (ReplayFast.packedGroup 6 0x141488319061a0c4c1c9866102fa0d442f8892b0ec6166474c80d121ce0d042e485d1037a083c03b84091cf6167411c818e8ec714fc6fe8de323811ca61a08365236612ba09bd18d026d04fe09f8a5b1502055454342a18ad23dda0d2c35106ea069409782a112111c4e286836488bb24cc640845d18bd1c260c08e048e0b3f7412446719bc639d4258461f8d8644b22ecc5530e36366c3f3852d1c5e20f22cfcbc119ba051c5fe45798c0a470a1e2cc3f185e31b477d8b7280b339e402c8918875b00448f08108838b14640e2880286cb142c30f8340838b253c3f84133802600f404341198b3217648fd40e18a32029e4e68802814313642cc406f86961f3a002c0db000a11242bc851900de1fd4330852d09a2154408c85990e36043c6cd86b90b3e0eb46f2883480df15042bc80db000a14642248de720ce198426883cd095618ec88081c5111d01361e28c8c800b02840268549000a379c88580db130e36e46f2857909061f5c33083db079a31e405387031c1219c41b2871b1b3632143f983ad021e0384447404d81b6028433083db079a31e4037804d190901be06d8661000a1f5c2bc80a10a9247240378132875b45b41d646c78be63d6a026c04d0e063824338c2a3044e19c234ec4490956017c75f46938a9241f22bcc69d0af2146c34987fe8d3b072c34e46a79b761c9a34ec57905120d1c28d8853114d072e2a481ca8d1716e42584671880a31ac46381b9184916be3dc859f0f4901be26c83cd02fe0d54093891d00de13e428582971eaa22dc3534579800a1f6a264c7d309861f52262c27d128d12061448938878b0f7c63c43c38a561d8a1d8c58f0ba50eb635c886c85d302343e642e584fa38aa0e2c52b0aa21ca479540a18906028422a844901b607140a184d30cc20f6c1e68599025a321463c8713014d0b261d78418849700b478841c5889215240e283ad0cc2134408cc3cd18f20f6c1658e990b320ba42408c36814f0f1472d83c3009230dc2d58b7f17de3262050c0a1014e04620c2c02d006e05ba08cc0db0cc20f340508005090606142cc8451023101be2cc844f0a1a142c27c83cd09620f6c0cc824b229e1d0432791c30b6e1a9c054807500dd092e04e8383230d06161e68483024204666428c7907b6050c03c8a93008a0f14384869d00d63c8c00a810b177101be5378015028614f4241806f1f6a00dc0c2824b078a1c1438482c90d3a046403580c914d1092e5e38cab04962b720c2cc0d18122fd47248a7881b7152434040a185ca152406d80a10cfe001411383db020e2ee41e68c79009a1c0c0c285f11939013624183c3078a16bc0268900830b377c7048f61036e31ac7da8c24814300142a483b120ce0b943eb867f190a02848e48185239d036e2a484e9000a0b9408385490cfa32145dc80db098613243cb43b185ca15241d6c31b035a441a172c54905c90bfe21a90b685f7197410c8876832f096461740d586b20e42037c4ad0886114403740a789b21982002c0050a7e0d64053852501fe0bec269905101ea3a5c14c83ad032e024c0fb8ebf1ffe3a2c1e880d485f7001405385491fce0b9634081c59c620b940d6c2ff05f621a207ec77f098a2112053c0050a9203f4497907d0a3204cc05382890ffe471490d80a5068620ca053c0fd01e61b1c0028359035a152425b8443085e0c5c05341ad8a921a0429f85790ce20cb418b916082671fcc29685510e36366c2cf883e81fb00142a486811c621b1c8e482fd0d8e4724002854901fa473c29685190aa241f439386f711e903f600285490d020e0c04e8eb10c860904172868b035a07148c38443086a04cc07e8077076200ea363c549122e1a0447f40a7814e239403c8eab0b161b1a47fc54911fd0bfe17d82fe922f15243408c8509d20f6c34084831d7610442028c79191a31ac2be8f489203005c24f8be685cb38c417248ffa2b6321217fc78905fe215a47ac38f04fa213a17ec87b05fa1e7a0d6c093012a3a140d648e7807a0aca14cc8e720a103561ac80f305320352479c4f91f1d239e8058e96917311248fd47858ad216dc1de84188e530db49024133826604bc47946a79d0a114421c91fa8cc31524221450389f6021a1eac21905160d6488c4301a38647ea15fc343057d07de0958916830b14f4295854923de47142a8871b0be6027c852850922e103868e583cd0e5103560cb803d8126140a002c17d0a921e1488580d50602001401e8fe70a32028482a80a50f4221449038db910f902863d084c5113d00f628c83610a5a00f42a787270dee1e841c58864807b0d841ac84b7007a149407680ff07220adc1b0852d0f42219429e83d506860bfc0fb8ffe807b239c3d040058f0a0c040c2854902861e4428c8661054636dc07982991f8219ec27c84f701262ee4009803d02562f9c06488f5096e136482a88b9014231ac01180e1000a1a9a47ac12b095a015c0b746618f0a0c0406a852d06c22194249c34314250c0644780d58f0a035418084930a3244dc7f3836f0a5a152433090550a9e3ce48039053013e1c6c31d85f3021e3cdc75d88f48cc3066425b88fe892714641b783590a7a124c224852501da03fc1c882b707aa240425b8f3903a2414a249c53d06de14b42a4892b0926153c79c90530e3618ec08790a51d7612d2249c53d033212dc85284928603))))) (q (q (q (ReplayFast.packedGroup 6 0x16be2b790b686d721041b587f4858f16f416345a1843e149a2bec27d1b050f260e885a1114212fc2a4867f190a198427183db08aa10441fc84050826323463c8c6b15260f242be8ed51d89168645385af0b41173631e870e8b5f074445084bf06a615242d783750b9916be28c81d1114216bc3ff45cd8cee321431b84e28b43173404d81d10b4217b42ecc3cd0f61173629f85c10a5612fc28c854b0b9a27343dc45cd8e3a1a9438d8d990a56393418e86670bee213a2e0c1d1114116fe44488688b5f0dbc33645a1914216fc38e86a5215620aa1b5c36b0cd90f36047890683a30f346f381d08a7f15248c541d183a21e7a28ac77921561daa141c283068a1a6220dc31312ad07463ff852d0a321544390868f0d461c74374854908360f3400281d10a5a14642a8871b1b3638bc8bd881483a30744288851483a31c8434786a30e3a1ba428c8549083600143f0800503a21c74390868f0d461ba428c8549105a106e04785e5050e1094061860f08361b1a0e8c71b03a21982293c3791ca50ade38482b68a2b480c85145118a5a428a283c0ef1c1d13be8f69048879b213c28c821d04c20f3413c808f0ffe15048aa809f01861a8435186e90e42154427785e508490f36002882a83a30f340e841c78f02481c41e419796e6065c63f41038c5a040c0e345038fd6252c3d345018bca1f8a266c5e5102d12ae3c087b9129620ca237c75f1c7507466cc8d9b0a7a413c8b686650a120742099ce63026503ae1aa80ea84670a1c11942a7854e3ab2219c0f10999057e025815e84371b5c10d433d89720cf2210c37108650fde2c48dca8797120c237406f868601ba1d9c00511410e861fb8506873b08641d94365851a397a19dc53d0eb109ee29e91d682bf16c40af425586be0d843f242458bca09ec30742238e3a4134390421d800a088c10d821c84470014144821d8526036c625421b85020a1c40241c586be458c41541a59b460cbc281839c83171084111410d817a2a0207fc26703160cea07ec5b9095501de8d9890880230a441a89018800b00140088fe500ed038612a89b880ef0014008911f000a0d94008835107420dd41b883a3189601dc64c80fd16fe4564086866110f2038207ec0bb152608243058c8c81c3146407e80ff238e038209bc21b096104be7db85a104a62802050c1f7014103362d983ca80ef10d41b28011000a0e8c00283190a920d94008800506a20e8c22180770b6a07fc2e885010c0a08748694077800a004403b86f90b9901de21785490886071412286c301120014008835111c20d948b983a303ca0d3403b812f006206f42808ecf0e82069409b887909621f5c25b80cc8a030ddc3694077804e01da122c00506ca00441d18b0106a207f47398244838b00141b280111eea14041a8917303ca17341a685f3085246a428c81c501fa098407f450186ca00448bf800486cb0a4400240b18632084a008c00500221f4405882e683cb099c454818b8bbe4252058c00500220dcc146821906a219748bd865f1bea180c05889b50d0e19540f2914d0bbe099c1a083651bf614643308599096e062a274cded02ed10f6096843c89a304b40c340fda39e098407e44a58b123b0224fc53f22190ec62b6875a875b0b3441d423583764492008c00505220d44008839b06ee0b9a10dc44f0c9d06a622481d5035201ea043c21b010d0756016802908f106a602980571ffd061e29e910d0c961aa2066c5530e361c746cd86a5030e21842d740959bc601c42dc821280e3084c1d8820a80b7084c105858f1c750046038801109a21982008c07103aa001418c854909d210441fc841307260c4c186829106a214f404a843508560334008914b11523b94293849480230eb4008915902fa24ac0c781a9096a19dc02d91b30c8e190c10790e7037a15d2066c53d0a920e4c713849f1dc9025600283190a9201c4274853d03aa10441fc8413096e0e4c189830d05220d4447c8b01012a1b0c09b80cd1e6e12d42868365046a04be10785c103c103363618e751da2083c8c29170812b2c0429e817d1256025409782350682129489880cc894b05f421485130a2a062a1e2cb7b188e02ec547418b90f61ffc903879e830f20c48e387e8825f14f4107812f22620e444498e7b1cea12d2097ced10b8246e425a40ed8a2211ea03bc1fd1cd901c603880050a92061c1a882910632110c224839306260c342cc8e991e4e03440c580ed02fe04bc87381bb00ee083c2e885c90ced062e189830d06320a441a888f91d4618cc09b8b0103fa1d743658e6c826f3a8c3618136830f00141c98313061a0c6414883510cc2061c0c5843122b203b48f084b109f21404284850b0a1a0d94732821d1c661e1485e85d1037a083a0c5c18700e2062c00242398006144a0c5c5410726389c2a4843508560b9c2a0817f0cba42dc29384a4830f001447c866107b60c641898071020e0a441a883cd0fae061c0f88077081207f47368959078a1f5c8e7862904c2211a0c3c6fb1602473c044852d04c2154438d871d1b361a942d7818b030e0c741a5819f02921df2097c53d1c4e04bc74240ff8bb21e02076d1590b3101c6002829106320c3418983930cc205f41a885490cee197429f82390892149407f80ed0ec60e440ca82b700e21a748d990e70682172411a85d1041d08e62a486770cba) (q (ReplayFast.packedGroup 6 0x29c7e08db709f6027418a90df0a9245c4654916f09ee03cc0be834f05890f1e28c8260858b0ddc2368dfd0bfe17ec8628575058a0704108807908850bfe1e3817485cf1f8c2a687a685b3227c261889684bf47447d042178bee085a10ec21d114104962969058822f086c88a40eb822e1ae204ec0eb013a0494418883f0f7e097c16c83751b8a09d4754809f0e9e202216cc2e706ea371418a834f02fe197486e8ea9010a3d9c1a087b91fce03cc7e082d908ea3ab475582c50421097e85381bfa2a2030a092c09d04bd030e4258651002e214431e883a813b04940df809d05fe1e4c1d985291d52027c3e0851b0502154439086a3011a030a17fc09d10ca027409283b3037e00148a88651002e18f442b42258a363e1a092c09d024a0a041128ea9013e1f043a7880c8537430485b4225824a151c1c1865d037e0274075817f1b5a3aa476e811d10b60d4c042834123660bfa092c1bf013a0494853829b114208943e1429b837e152433b8782844b14a482c880c837f027427a4125813a03ac42c40859d52151c1c190b9010a361c85b409d824a0e0c04e912101d6223204ec125044a151c1c1809d069e0c5486e8ea91ece18c43cd81bf00e622dc87d821102ee0a6c89782c51f42137c317409d824a0894075809d04363aa404f836c813b152449787cd0a8e0e0c1ab8dad01390db63a7881a844b04941b6822507064482112c12506da3aa4112809f038a1dec3b682790e9d15f63a7882a844b3aa405483830a8e44e40e890d90afa0c1c112436d81d607143c641258ade03ac173888f0b9a0db42ed80050bc218ec09285be8bc3146c8fa45db8b9a14ac82c881a8b9b0b9c2e645d989721f52173c37505ce40d22e6c7cd111e03cc6e484f71b5a173432885bf002d17361ab905f02460cb445b45af879621ea2bec37512860d3c2a291551c4e44e405490d9244e11d47bd91128adf07143cf454da3da418a281c4bf09721e6227ac1c50f0d08962a3838322723b7446990b51d520d5c7f391cd044a436a276c1c50f4503ae075884e84bf07143bf40eb81d6218a0e5c8230986207a04ec66f0d0215bc04e40eb81d6072c13e825e897b122c63c425f870a152412f85da839712f41d98529039513a628d90f2897b09f41af91dd071a0bf637881c38d4a20ac83187da81d712f40e184e90766229c07582fc838709f40e88549070a3f9c340829303850bf63cf82fd097e27a2275c5171c5913a61c285490cc619ec7f381d10c2912f625e84e3838a1daa25ec4bd076614a41a3851b0df912f61a3851b04fa0d7c1c686b70dea1bb40e888a110523f4a255c51b068e284a16cc7b71f81096e2f9825a844b19740bf82d9044a0d0224ac4d309d1124600580070281123e63e8a8b02a62eca246cbaf1742053452d447b806e0ee2082c0070209111e197833506220baa212c3250e750b1e14e80e9200902760bf8ea907063ac404e90b9058d03de18b855481cf039c07b801287e3134c7a343c98bee0a041f843218c7a1e2213bc52108f5087e193821f219502461af82f9052a0c8413b408f811e17941e48090879b27541e4c4eb0e7d0ef661f8c4107d230ea1c5cadf11321b821b5c6750b2a14e41d2865d02fa148c25e88f108521252112c5af04490a962c282a4863b12fc29583690c7a0c742768f38863b14bc08a85cc84ef0d141af8276838f045408987ec838b14640e881c7070a0f2445084bf0a52153c39386f70a920c743408de504360714427431d838e0f241e6851903a20c7445084bf0a52153c39386f70166213c1af83bd07160daa1e6c1c70b82146425f85290a9e1c6c6cd8f950ffd0ef62be887a86d703ac431431d838e0f240e888a10a520e142a486811bca213c0e5c5190dfa0d1c3ed41c7911a072c1e481c70a8e14640e885490b8214a425f854d0e361c3418e8ea90c1a379c2f680af1dba1984271810f07b631f421a8431216e31fc636863b13ee17542d5848f185e111c72d87030bc61caa18ec1cb013617b41e6882a84470a1c40d41cb8446071c0e583c884470f240e380b3076612fc1e481c70a8e07442a482231d52183405780a91dba138c330843508620f6c85b8c6d13ee30bc72d87031bbe1aec46990c11b4a0ef45d78c5f1ec237846404223909e1f6c1e48519076612fc294854d0e421a8c38e86a5038e0744046914301ae0c741118f672312027c720835105220c4c0dc860a84470d44111431d8a320ecc25f85290a9a1c74352884310c5088e0dc83071ef5071e0e383c90b82152483e851906d5071e28c81d1114212fc294854d0e3a1ba438d870d038e0f242a1831d0a0210943f386031df218ec3f1808f050e088a212c5010a86146425f85290a9a1c84347871d0dd21c6c38683770502183c2f986730c761f8c0478223884a088c27a83bf09190c762a18519097e14a42a6871d0e221a9438d870d1b3642cc336811320020c7c18e809f1c9a12ac3018ef90c7612441df843f2262107c28183532195140e2f6809b0bb112ae1198808838f12ac0be8351079219740e881c704320bec3018ef905c626d20e3c519076612fc294854d0e36366c3ff83b3097e42cc35d81c689570f241bb91210a320ecc25f85290a9a1c6c6cd8503216640042f084aa8b5f02142d7419d86ee0a3c0ce89568c2b152430a460ba21e082a1b2c31306c9) (ReplayFast.packedGroup 6 0x130c0e591c701ea01d61a98dd1109d00c601880db00ea130c3fb822510bd01d628b84ef00ea0684042423b85fe05da112c5170a5a0be43e942178a5a13dc2a741a18a5a1f5c3ed89351139040644183a9110103d644681010a5a085c28c80f5044a15441a1851906c214b438d87271b361bdc6c281a120f60e34087809f102a0bdc13a826105aa201a112c5190a5a3a0c15f40f5842e03d2080c101042f0a0c0e541ff825a36c20e5c0310ffd06ce1ae83888327008c39b890c8323134c6df411f823e0b1a08bc12b0d7d040601887e081eb036c406407580621e9201dc10b03023cca018c5490062024403a90870c623aa404d803b0062152408040758a9202440d980f4807702bc0548ded088610c41d78075059200ec0ff81768203137c22140f59d52024601880911142134c22481270d7e41840548ded02de01cc47140d187fe1542048c03101b615240488193064603d422185452206137c1d780751b4640f423e84310896189c1644091812214a424180d10a36379c8a88101139a030a068c0910a52034404885290a8a379c6d6809d0f961eac3e287b5069209fa068c3750a8a379c8a88da30f961eac3da809f050e085a048c7db0a8a379c04883751b46027c1e58225105902462a48116810b036c3e04031913a02440188edd021e0e0c497865d02fe036c6f380851142213c0c883530682034485b85f3097214a428b854b0e421a3c122882a83231524337863b1b7a1a3438f833c8063227404880db0a92229c6f3809d0396228485381270be219ec09180f1032200c47484221801603c411d81908397454425c852b0a2e152c38d8d9901ef14bc43d40918122072c07b90a7110503de04888a10faa03dc41141cb9bce024441187d50a361adc42240918122072c8538ea9013e08841428de7107e206c13c836c850b08841a38de7013a05e435286f1098a213a110c1cb214e1f340e590a70122379c04e87a90a921b7414282fd071d072e06d81cb114214a425c833d20ba1c7435281791019072e3d88de701220e0c2a38da3013e1eec13c8220812302440e5851b05ba429c6f382d90a560c1c82c8818860f14ac1b184aa85b30b6444342dd8396024416e852b060e41644104307a2a20c1c1e58812860f418c3588d990a5e21ca16ec89b104e14a48f2905c85b3209c35b884883971f54048c51701220b7416c852b03960be682b817885b3036c16c86a50e3a0cf445090a7111d0b7604885171bce02740bc86a50e3a34a404e81790d4a1bc41a384c510a10b660bc9089102102468a8809105b2429c3e642d98a2e1f7429585030a9e1c6c6cc88a10a5e1f1a048c5451b5a379c04e82d909e213cc29587b30f9602443de42d99bce027416c8343070a1ea427542d986be0d8c3de429786224102142c2f90f8d098e3ee863d0f8d08862be87da8397379c04e41c3912243bc43540db83860a8c06d809d0ffd070e06d8125878e213a080c1c31029036e6f380db0ffd03de294905881b7022c07b80fb01b604940e5882b0202228443d890f1b361bbc4a4410186c2022c080810f1b0a366c37782848397022c843888c82030404292831701f6134c224817300f21772092c357062e04940cec0031ef5036e288808b062e14b407b80fb0e361c9c6cd86f7033a0d848ee8d8503420e340878171013e09d426983091142243c06d419d8e36366c04583170a5a072c375819d0a9219dc20d889083971c6c6cd808b062e14b407b80fb01b60d9c4878475033d036e06d87c8833b1a4c1a7819c838741643e540f79bce03dc3ff4125862e0d5c14b8263060e3fd487e801281ef03dc32a869281ef070c07b81cb024a0d1428c836f0a5a284a092c5490cee106c44640f7896e022c09280f301ee0b620e5c4b70116049407980f70395070e04581250a9220ac33b841b111a43a4296854f0e4e1bdc4a4412583860b9c0458549024a13d40e584fb1142106c14788bf044219da092c4c9024a1f5c2a4867708360b72264c08b024a176445084c90a9241f4110828f117d088677c85c90bda0882092c12505cd0b763ef82dd0f9d0b9e6f387fe83871f5c173852d0a9e070c38e45038bb21f6227dc7af0902206a27ac4b9104511d6450810f22510b9e6f382e686cb00cc80543078306168206dd059102d022e18382a3011615241b2910b08ea36e406d898688eb087418383b309ea0a8c23a808a843b0a8c045821d08eb152483e8365860e0a8c1b2808a843b0c1c1aa82a30116086423a85490cee3f9410e83b3000a442c27d89870a4d08762a482a3011611d418386771fca0d5410c83b32216261c293821c89db140c3ca430788ea07142e082c50e4e1bdc3b983070f1e25243bd4307838a11d42e082c50e36366c3b9890f0f160a5c151808b06f20c1c7ea84ed038a11d42e082c50e36366c3b9890f0f160c1c28a83570a520a8c0ce808a8a2b07142e082c50e3a1a9428a44fb827624f427a44f78c561c721c5cadf07162264437885489eb120c328801706430c843d0430986120b5209bc1370959106e1a7841a88eb0a8c6f3808a863b15b42b486568117213c04581c5013a0c74162446d8e36366c859431d8e36366c8598770858b14a4851421d8fde0c7440040a783f23dea045c8a1109e1464130884f013a029c00287a701161f8a053c21d03a21464427809d0766))) (q (ReplayFast.packedGroup 6 0x97406d889503e60814138821b0df630ec1f58a7e81d700c4047808b114202cc39984d70a6a148c2b0808902fa19e42688895071610bc213861b01a20a4c1de40db811622840ff89fd02fa05d40bb812b1c1e03c40fb841f087e19ac71d86030b1e0a4c6fe820a81a30a2411140b39d2e410c1b29050813b020439440898112022c450809d09ae246c806409d81121d9c1bb8677223d0226018808b114214d429184d70ac219e46c78089201a04ac7fc86bf0cd21424822809f23620bdc44682890d21022e0458091a07600c2045c08b10c5023e2208030811700e43a4808b0072223443d828903d60b9a045c0311fe61ffc446808f00620244446808f0072229c4158311011502461a1803906f2086480681df114e0d8414487450719023e0188ff30072120c44683430ffe0a2429883611b3e0e3404f86ef1b3637940cf810f06f2075c1888297088e0a7c794827281170d8c0d7406f83ae45d201cc0312076218c4278031011601bc01c87ad0686229c047882a80df00c404580391fe6120c32885a900dd022e01c8031011609f476e8ea908e6027c0878ff310f60d7c0d986ef0db61b7c38c863b216e096c415408b8b52223203ac3db00d501be04280168073213c3ff8039068643fa021c005109900e642787ff201e2234018836b114d00c6452800580ea379c021803101b6022c03a873d000a0984294809100721fc43fa8369044100e601880db011601d439e809100de010c1308039060e070a048c0750062036c10c808b0e7a0d5401c85490cfa261c4c4852680df00143d380430062036c04580750e7a00142a48261007243bc33e90eb0f91010e04880310116036c03a873d0072200c2408890806300c403a806f0a360274021852b20b2203c7bc8de70fd502760378031013a0c1c42d409d8072219a037c00500621f02021c03910ca00c60218031013a100c037409d800a03cc0684031813a03ac00282610a3214a4018807500721f742a88351051a1c6c6cc852f1b9e1f1a04ec09d111a0c1c059409d813a00e4002851902621f72079c4bf0ed5034607a80ff0ed101be00280f501a1010e02180f301ee14ac037851b0a9e1c743528fef0a56146c2a7871b1b321e2c82e852f07661dea037c04301e601ba07bc04301e6049404840f384c203cc7e9871b1b3203dc0188075007215248c580f304c23f4c39386f7007221f415f888e81e70244130800507961f22021c043026a03ca092c94b024904d628d8075026a14ac2a7871d0d4a3fbc3cf41358696146c01c87a3119603644508217026a200a079c04300df00142714043808601bc075c403016501be059800500de02741b186a70aa502ce01c88a6813b00143e64091800a0682021c07512a200c2002c0f50f3e0014048809d00ea00c40218261016614641b191f50c7a1fc2059c09d06c601d4018851923321962056c3cb0fdd027603a8031008602743fa4091800a01d401880430159001628c8261016643bc43d80050166024403a82610a520f0c2a8863b0e36366c8b6810f0dca218a048c0b3000a0dbc0c74005816600c4002807501221a247bc85be812301d40188091111902ce13080b301d600e443f40b3816601d4018835902fa00e40df886701e636e4185819c837f0d840c7c2610a52124a059c0750072224404ec031007214fa048c28d133901d607a809d0efe02cc04e80750a56063c0488005007206fa048c03901221dd482c8764826314ac1b1849280eb01d404ec1310139063e059818f0f3d027607a8039013a1e8401c8031076614a40e8835f04fa13a43ef41d1806202cc3df822481a3146401c80ff0ede0874068409d813a0744092409d81fe22842948519016602741228343031e0d7c01c84ed05c909162a28039044a0dd48aa8e2701521e8c7a287910061089601c8890834300e43ee412580721e82059c1250072146407f87fd0aa21c6c6cc80ad202a1f92056c039100101d64288039807201d40d080b310c501d6059809d0ffe02cc03a884f015a0ecc162884f015a11b41d940ad8a5a036c01880ad0eed088625587a683a337cc018418f831e00c207fc1d1000a00c2059c0f5016500e601c8692816708843cf8005114201d407f82250166213a112c343098a1bd4376833d113a37cc22287da81ff01d41a18005114214a43ff851906c2284a03ac88d007301d41128005051a0d4477c8603136a03fc01c82fa80eb01d407a822104c609143cf42638a32098c0e888a10a52154438e86a510861daa131c51900620ecc131871d0fb61a9442142638a521542130c3b30061089607a856f044a1efc11042258f3e0884112824586ee1d9a112c84f044a0f1c3d342258a3609843ff422180621e7a0d2c5bb05e1063e0c780e508660694006803c831f1e44881832d06b2063c3aa8390834b151407880e508663a140d2421d8a5214ac3ce4123a0c2048c09382208397098c3ec41c5864a0bba042c085111d028622880a0810b120c2df4039807202120d9c343036506860a1821c81eb050c0e24085866a0b8a010c021054900c641581cb0a5a416407a8031210e1f6a018c82b0062227203ac0db10c500c60e58085006201d426c80f506a6145c130831900f237440ba810f025a1ae441e407581ea02140e588a10972145c8e38074810b072c29690590fb500c644a80310a2e) (q (ReplayFast.packedGroup 6 0xeec1a242b98572318416e8c6e85730b9c17e8c5c83bb2c841738b2482bf0dd42dc837708620ae46d98db523f2001c2168427085e09b40af8a4b156e2a84538825906ce010c45e88bb0a42144c450844b05de12243cf8abb03ba194a1b3d1eb06d20ac4556415f85fe10bc2dc91f91b6a10c47d085d307ea33b42bb8b8719d633a465e8bf90baa096411e815f0cc609bc67742b986ea10c41bb85b91826109c21782b905fe0dec21782ff03e610c413685b91f420fd423b8b8719d60d9c65e437b803610bc21885b91f4207cc2e983f519da09b465e8577170e33ac67485ad04b2011c2ea88450d9a3824395862503690ae629e837b05723a4c556437b956e292c45e88bb024e07cc136836715410ae61bd8a6107120ae455c845703e60da655b836914950ae62c582b91b9618d430c84ae87132adc52581f302ba09b45508259108a0b243bf437b956e292c22c81f306d309b41b48aa086ef1aac1bacc3d05ca0b5c556858d211a30f41728c13156a0b9416b8aad1f4628f42c6907f156e16ac6e585d3157616ec2428aa11cfa013c51c436fa31e042a1b6c91511410da612c884486cb00b41b2436784b2010a1b2c3b9033615a4159430d9b6a0bc2122c30d0cfd052e62b8a8d02962f8206fc0df048a34442458d18848b121c1224321950231440a68bd4858f0c8416343638a460d9201cc52300720d8a1b2c08b06c73ff4450435b88320d12190c321123e35aa1abc8f31ff90d56314845c853f320414f8be2868b0d146378c7b05ae3182057cb0916462c940578b1e8697321463582f919190d264ef90c0868b0d1417182f918b90d1663682d918bd0d0e63d848917b90cf62448b10866b14842f74321890e1214608430b99ce33d416b8cf8861333941718ce2833f067c5ee430787b60eaa17fc3eb11290bf61f6889485f30fa444a42ef89822252174c4bb11290b9e1f3889485cb0f9444a42e387c6225216ec3e111290b661ef889485af0f7444a42c58782225212dc3ef112904d61ac813484af102c16240b3a15e02ca055c0090155011e02382568073093c01c423d808e095c367873904b216b42ea85f880d7148c75980290ea101160228a8d07ca0fac63983f518c90116546889508220fec20385cf18fe096c6398c65008a235400e8c9500d61a5c34a8e090ec238fc76f80170c2e363461981ef03d2311460f88ed047a161c46e8c8f08aa06d411382a30bd5085e2c6847a820b003c08241eb912a085c12e81ea85ab2f0c6498cfb197e340467485b11e750b262638894818f031c48242c79aae351c60384b109122282162c79f09ba0972034c06911290afe2f681c123ce2c9a09fc177027e1e7a069c0cf01a60a960b782a4810f1424228808700250ace02b8427024e0f62026c895009a31aa158c3a9112902ce6ed80b2855f112478d42a584421e7a14fc48718e90a5e7d79200850b127c26b842f08790a0e1dc922b076d01be1bc806e8357148c7598391225a01440d5427f8502010a13cc0470ec2095a139c969064109be2b68a2284c704dc2c042578b5a3cc20d0c59f02af095c5d1814f1775052659a8b0b02922c3a06cc0d901ba1f5209bc477006e3682093c5210dfd00062d880008247048c0938be9029a2a52093c14f02ae29b2091cbed193e052c54c410186b243c2050c0a10153135c01840a18062049c047810100e605d417b906101523fcc82f835b024624bc0508541086212c409b85b70716147c3e94101a0c2049c2a0826e815f11640d040a9824e418482f832d015205bc81b8262815343b409380311fe6418405786710152048c05090a70286120c6f68273088209e47428015005e0ba40808b2f167a28fc7248431167509e683081270a82384a139d061024e1504014826f9c263a12131c0731d0902864978127030a049c83080a91d0a114405091fb07a6419c3118efd0c4643941d883ba84c3382c88241739c2a0edc016817284b731fc62b81571519091616b8d14828b2f7c5458145176508961128c210b06305a112c5870b0a319a111c49923b508862468221028a054c5ed4221950e0524535421f8a7210ea10ec44908a2042210bc217241a2ac210bc8b107d60f9467141eba35607ac67983ef19e907ae1f283e719f1078e2df80851115077e09080e9206d0746147884e83872a2c59380b716ed07062f2882e82a331545458151176506fe2d48030836f1d8446441b3838218820d7c4270a25001622d8005036d000616786130802190400087530daa39820d0c3e90e2a1c2a002c6c50e2e00120cfcc7b090e31ba002c005099506760c283b6831f0ec46e54135800e003c0f182b28263157c20c4125873a10d48c9410d952605145dc40ff8cf23f8c33b407f80fe460a07bc2192116370207ac5231b6e02ca00fc00d083e007a079cc39021a2c7206dcd311c223592063c68506f6005a059c08b114200c426b85350a461584059892f0cf102ce04588a1006202cc04784d70a6a148c2b0867901b6022406880630e6617b44468ba90ffe0d841c686f30d4603cc6218c3b0846031a079c5230116228426b8203052607b403989150702087c30182b081b7148c26b844903aa0a62055c3810c0602ac13740b381162284018808f0166036c26b84310e6603ae157889481b700c404588a109ae14d42918561011203ac33c808f0166) (ReplayFast.packedGroup 6 0x33424190c1023a10d45718af902c60b4c53b411d949e295c0b182d30239063e0af81f30412163c2c4856d152e2a8c56a89210d821d843048ad7086a29340e6865b059616c456d8e7115b904563cf824f1242063c36087611c7e07cc1048a6f02be16342c485d1028a08b453e92311de23b1c066811514ee10d408e424f8412163c53d418f8ba2110c16b815f03e608242c7858912421b043b08e3f049e063c552822d009e3b1c41b82bc849f07cc104858d0b1617442b585690ab6157c15c84e508fe113453e8fcf1de2093c16588d3218204ec7588e850af10ae62418aab019b013c066415f8ba2110c2e8858d0b1e082410282b90862057c2af812082bf057c079c0f319e50afe2e88442857300c415c82050abe312a15cc58f040a08242e882b8857b293c5528a9924622b4215cc15f0df508a62138fad04510ac652882ff17210a6e2ae85c4852f08242c685890ba2077a0c7c18f15aa0b5c5704277994e0b7454e425f8abe0d12123c96d12ca0bfc041422b9d5e0c32111c3791b6a40cc740421589ae07fa0f4cd2d1a460b9456541df9516318c16e8c7083932a4c63581bd85ba31e20dbcaf51aa60b7469c419383262b5457082d71591064e0c78d2b05ca34820c7c2ff05ba350a0c4ca8705c62a12041ca8901062a1a09bc55d069504c65918b1f05f22c92090ccf119ee0b7455e411d96c62d8416e8a4681e72ac416e8ce481d30b9416b8aac81cf0c2c18482d905f233ca05fc23105a902f60348a92812b0b2404a40af95de0be4567409585622b12041c2f9150501de5748aef05c62b72038ca8505ae2a0a02dcb03160a0be4583405980b22d245a282d7167d016602c8b3d05b22d0a02cc2e305f22cea01fc2ad058d00d60c98170803300c413a804b023a088c18c83a30cea00fc00c81890a6a00d402c8055042a08342b485c700e601e41f8836680b300d40188319007e012c13a811d044600641d186750312424c001808300e2016402d81e70ebe06f4438837a80e30c64849800301063ed403880b11216378c03e407180f210c41a2405b84ea00c4111831921260474025803f00320e8c33a8189006a000c041805900e601e40f383bb068a09d4217807080b30c641d180b11bc63ed4098807c806b00c413a822306320e8c33a811d009600fc0c480590b1e00d202cc319074619d400c891b22ae016c10588c30ebe018c02c807190e2213a02cc3a30cea027c02c8fd11f0a0afc3ff8e1b017d016e29a8319236a16e42da82a11e1210fc02c8f85045620aa01ac031009609d41118319074619d408e803f0312246c29a9093070a050c00181e9040205d40bb8121006a004c20f81270882016c03880950ae20a8421f82b5015e027c11d82a320763eac07980bd057e0c143ff8e1b008a1b8c05f81b71631006618c83a30cea0064220818e80330c641d186750ca2246c73a83b10c76424c8618213003201e403b83bb068a3c542e181710c9e15cc30e85e7015e40ec6e28fab01ce0cbc3ff809b057e3fc481540af86320724044836f1f0901de03b86b3039100fe13a803106320e8c33a804b007e005c32883b122ca185c8bb8e8b0a4211248a785b701f63af423c8e0b041900fe13a80310632424c1d186750446012c31d8189007e02bc195834f010617c2057c3190906424c0a1839b065a0ccc04185f123a240ec02a81b920d2155414b809b1c3602ba041c5210606383c08d403f83ca162c18c891b01061484181811b007e383a041c5f123a2097c0f080790aaa0af41054077928a194429a8521089201dc78d834c80ef251432884491fbe37cc29085350a2601dc196832f0726077c1a88f1b1f0a091c04186c3082901de4a286510a6a0ec41a88dc507363a2c6d0813702ba03a47ff807707a2098a11cc3691141088e18c8687050e20aa0c9cda11a8209da025c04b02cf1384018404b8062012c13a81670abe0e8a0c4c2810185059e18c804a819310a472140b98116228203ec2b900f9028e8608dca809700c426b804b04ea0e3c051831103ae41c403885b70b6a0fca051c55f1bca0dd2019c0331ccd025e5b882e716e901f65418a8905b22a12037ce63048d012e018807300da05ac0b0816704ea137426b80f5114201bc2ad855f0aae088c0f280a3009602e45bf404b831207d47a68201185a2eb45ec8c4f1642306402580c9012e01f40c94189965609d404b918f010631e46da91db04722302051c27503ca0b640c480b901462c945ee8973012e463c24580830e9a005a051c0b903ea08040518b0d17a22f3c04d82272461028e162848b002e0fdc0518c55185223a460a40a3817230940518bb311d22e9a051c0c90326243403e80a30d82460c3b08fcf1631062616c8b5f16ba2db45ba81f504022da45b381891b522432111c06d00de155c2ad84d7114203d426e807302c209d40f2819b12ce2dbc5eb80b9163e025c8c780830a26088c813892680df058426b838f0abe379413a8375086a01ba13fce1d061909f632880c3002e09f40f1411d84fe0e2c13a8de704360284450838d1dba04747f98f671d523a1403981bb041e14ec1c1912f088210d414d85d2817b2a1c05e8b22871f0a24140883e871b0e2c13f8ff309060dd21c5cde70f7e0e26140837b850e201a13fcde704fd0dde144888c86eb194400b828903c50da62d788a686cf)))) (q (q (ReplayFast.packedGroup 6 0x10c2c7858d0aee1574022820703ea019c06880ff0206047463182d718e1047608e8c751832158c62e411d85ae305c6158c67045a0ab40d888df071d03fe6218c3b184e0b5c61e8de9085e08f462240d1808a081c61f858d057e1cb42c585890b1e010c01f82bf0cea011410385d100ce03bc2ae81f5020631b406880ff1ac233346568d6304a6093a081c543086210bc2138f4d00ae09c4405821b094e0b1c33940ff8b1e010c01f82bf008a019c0fa867501a230bc07f8609195d03fe02785690ada23b436087611c7e3b1c7788e61019a0b2c7738d6681a3180c1c74067840e19d41bb8c38808b1744021858d052e0afc2ae85d101de010c2c685890ad201144ba819300e205d43cf806700d229d2038ce0f23f101162e885890b1a163c021803f057e01142ae80710a86198c0778431085e109c08e815f01a2040c11e80fe823b07bc6da82c703ca129c339410396de0bfc52440ff857a29f2068c6fb16e607bc11e8c2e808b157433a854301de01140388431085e109c37d81ef05263be4155896d094e088c30d40458cea03fc17f80d100e2198c218842f008a29fc52481ef047a29f207fc6750cc6034461d81ef0526180c0228071185608f42188b6e819f22141b084b2807f19dc33c858b0a6e162401f89750ba2010c2c7858d0ad615a42b6855f019e3f8c7e88353005e01bc6ff8e6f013245bc14d808101fe040c1cd901906e621d41d881e1087e324c1058f4d09060e246098cbf19be0004681410392ea03bc103839503260d046d98fcd03fe087207fc679019e3f442c4858f00860d4c037916f1fc600bc73781bf0abe00fc4ba85d101de16342c582a323e636541b482c10caa40ec10381ef03a20ec46fd846f0f3e0a04649814b0246324412c8613199a1d0c66240cf8cf200fc2c7858901fe0e5416380ce81ff157c33c803f0086163c2c685890ba203fc037839b0136081c0c98431038503fe33c803f06a21624067c09b1c362c9a01fc929007d01be1488fec807f19dc021858f0b1a16242c585d10cf2040c01f813f01fe081c067811d01361b0c8c7835100dd04762c7858d0b16129411783551049033e039879f06ce244462f403f861a1744021858f0b12162c01f8029023a0b4c0678308823b19e414881d1051e07042fb846f02bd033e2c7858d0b16047415682d514f500fe08186790cee14dc18685d10086163c2c4858b0b9615a42b6834d21260b4c184818d019e032c14d842711fa2284326803f08d10636021858f0ad2042c0848fd1031a1c1c044916f1ba20784185820a820719e433b830d0ba2010c2c7858d0b12162c2b4856d08ee11f4450864d02060c244898017090a12241b782ad0562289c5f1436f85aa30647a68a7a869b0a440e8839503821c041a641038086163c2c585cb23e644846ca81030e02070428083c903a10da6867842086cf0bbc16488a108ee22721a6c3c90a010c3633b80430b1e162433c8305008616342e882970616026c70d8b1c861707d410380430ba23f8c7e88707144e469c1d884cd00320b42184c6790ace0c1614888f685ab244c17f8c16823b047421883c485a747cc6ca8678858f0c8c7f5424f849e3f3a162c5890b16354469b82dd15e506f60f981bc84ef09dc57e42bd85fe30aa15ccccb05ba2aaa038c071150e1cbc16e8c6c80e301c417f82e518b90ac66338a8f05fe320214bcc5115020bfc626415f808a31fa08ec15f02390a061588b8a84ef34f416e8d5884a32b0457d8afd159e2a7c023824f804a1d2a122c16113e63e620dec1bd0e5d07ce0f982e505fe349a0f9cadd05ae2b3a0afc15f159a0b5c56c418f85ba352a0afc2e505fe349208ecd2f1a8e0b74572411599b2336c16b8cdc80871624104815f023a010c05d8a8a8087047408a804302be07cc104858f031e093c53d8a7d11da36a4122424f823a02ec0af42458ad215b432d81cd0b620b2c7008016831f0454021815f0ba2063c17f8609085e31fa0c7c043023a04540af81f30412163c53d8a7d11da1b043b08047085e2a320b4c42f1ad10476021811d0862057c30486c8823b10c42c48b76822b010c0af858d0b12318c304842f18c9010e021858d022a3172021c58d0412045454182970ba20b940c7858d022a1cb40af8609031e15b42c6858f022a05a433b82451942047421a8ef9170209440214245803617a4360876105023f3a0c7c115041216345418c5d0b12163408a8c63022a163c2c68c170b1a057c08a8169003617a4360876111921c8c5c684351a7505a60f98c2a822b174408a82dd02be16240b48c730c1231c20b4c5d1022a0b740af843501762dc208ece710cd2091208ac209150a174416b8115023a08240f98a7c822b0454104858f0d8229ec0af82090b1217442bb802511ba23b40da8f97044e20744ba8ae1054629040b4844302c700bc29b8dff013211848ce411d8ba208240af82d7022a16343b08ef1059616cc32d804f1d8e38fc08e80cd0906058c27384e50a6e063c52988d1119e10ac230418f886a10a445688ab08c1058e41b8a4e822b057c0f982090b1e16242c585d102c6008c08a827715b22aa457985e911d2395c3608a550ec23b1c21a8af682c7298c52f8a5d14ca013c01285e911d21b0452287611d8e10d45334115831e045418c837702bd04762d9804f0ec238fc7788ec70cb6) (q (ReplayFast.packedGroup 6 0x22409d80df0a6e148c0be859104da0c742fe86010191035e6288bd5090e313a052c03106b2402204ec651027602746028ce10512071a04ec13b03c609cc1448bf681271aec01885650ffe00c404e868701120bdc1b9828d1fc6035c3cf836b0432024c35e886701ca21fa049c0311fa2024c34383731fc60d6410c81f1014a22d438440e582220a540ac817b0d5d038600085d281a303cc06880e919c503761b88d971b9d034607980e905fe2aba066cdb3000e3d6205fc009000e009c30840af84b633d2040c53507320e5426b829b01163ef4389808103ee004c0ba8057040e097a04ec0631fc602ec3cf83630abe02bc05f839302ba02e429183630ab2157c7f180e5207602247e8835302fa110486580ef013902fe05d879f00c602e429183630abe02bc00c85591fa23f8c01780891bfe421c81d835302fa05d40fb8081088203bc14d8e0f0e260e540f540bb888201a2057c0b9061e1d5a052c3d503b2004a045c03109ae04b4045811f0892147490585210d7e109c07784a70306004c6f681d50321022e01884d7025a0c4410a909900e6022c052855d01de02bc6e7899d1b26071408580bb1e0d02be096831100620854039808b014a03bc2ae84d700ce05cc0f682f101760d12052ca73074607b4212408b811600c410a8073062202bc096806701de02fc05d84ff0aba029464640bf806204b426b831102e60d1205dc427094e420490b408b8062135c057812d011502be1428030814b00c409684d7062205cc04585cb01de0d142138137094d022e33c835680cf0c44000806680eb096c17f8d3480df02bc5744067809e06942e9404f8002372a024cc090912356a022cd1b1a1e0b6468b4043808a103c61f80430f3e0124104811502aa053c0278a2717f20b5c5fd404f977e0b5c5de40438086009c0788eb2808702242f6804501de010c020804e8087022c05c820906da004c0fb91b100ae010a027c0890172148c29b817d083e062c2898001089e15d42dc80f523860d4c8644045809e02e4022819b005a0a62022c04f0a4614dc07780b902fa039c02b83d3008a10bc2138e0f005203940b28513094e004c227806703ce02e48288089207617b40c585750be21672033c2d105e221ea027c5230a6e05f43cf8c3f05920bbc45081a90336039c02b8ee100f644b4080802b20de304c1958e0f084e17b40ab8149094e07c405f88248093015c7a6879f1dc206ac03d912d041207d483781a1064a0c8c75184a905d901167f180f4808702e41808041800238ea01fc675224500e61a78313224206e48f9895900dd008e01187310e6a377c704869b060e06d406e8074804b0b9417182d714fe31042078c3a800316242c78043007e00043928589004a25d40228041007e162c2c78043000200c42c685d10ad615a41d19209040e0744147860500721e7c0a8804f020e04140248477157e34346d982dd1a25013e29b8fd111e2407419981628093026c0244039806200e404d8c55009301248f38b2d055a2192024c09b1c3617dc5ac4025808a010401f858b0b1e010c00080310b1a17442b585690746081c14881d1051e070430292090ace01243cf8039004a10c42fb80ff1a7501260348a7b055a2a02022c03f008600041d1803f0b1616342e8820704ee00042c5803f0062011414881d1086242a428080a517390116020803f0b16010c00085890ba215ac2b483a3040e07bc0e8828f058a334c30284311af209645cb4041807e00040219021086a00c41b580258746081c148801d81360102000c0450ba200fc2c7858d0b12162c0008d391afa32dc0128f9f0d821d8400e8b99086210d40db8d531af6081c0fa8d051f1a335200ec01d1a0a01240db8d5303ea33542d9865a809310bc6bd804719aa07d405d8af4803b081c0f781b719aa10bc0238d7a8003011401f80430b1e16342c585d1003a0004033804f06ee040c67b81210d8201240fa87611c7e330c73080cd1a15013e2e8803f003a162c2c6858f00860114000803100ce0344304804f0d9a38244768b83086a32e2068c58d1712048415384231671013e033803f008a00c42e8858b0b1a163c021801d00021824027843501fe0a9c2118b5a809f00fc2c785d1171e2e0c16e88ed14b21b040fa8e3f170a013c73080cd173d019e01f858d003a0ddc6784001886210bc00081f51b6a0344213842f01de019c3048afb01762e6a033c9d7157a0bfc67f922d0061000610580e11e9a120c06880011986182466b4001823a00042d6804700ce073c78a82cf173d00066838d7f19722e6c00081cd1b020b3478a8c0e823b1b34704810311da182465c41039826484c68440d199e2182469d401d808a00fc021858f0b1a162c2e8820703de00745678d3d198e328c00d8f9f0d821d8471f8ef51a7e03346938431085e3c540338d3a819b15a42b68ef11dd2033200ec58b0b1e163400e82b904ee040c54f8add004a3e7c02780d0820706f401840ff9aaa0b7457d40d18d821d8471f8e611de2033457f82cb0906430200ec58b0b1e1634218842f0206007417f8c990862162c2c7856901fe034461b40ff97262e0c70380fe81a3011c0688c24820729641288aaa81ff03440338c3681a31b347048f9f1939019e2d680471e0a2d92022c03f0086316a01fc2bf0abe00fc15f86750b16162433185d101de) (ReplayFast.packedGroup 6 0xca47ec88b71d45061e7ed824b027d060e71190b682cb27cc71e40e781ce055e0ab808281cf02ec043c165010500be07085df04ce02ec01791c3010e0d12064c0a50176019478d4087814a02ec0328f1b1c2100be01780e1010e0bcc6da820e810f019405280ef0bbe099c0388427032a0efc01780e1017609ec82284a11c2219e42c881870ce619c4191832f041e08d40008924805f177c13380651c16090c0dd80e7084e06540179045010d00be07080bb05e636d401780c9071d039e70580e101760d6c07381e704da0e3a017c02f19ce33e417f8ab2830310c47078e6a82a72a2463d815302ae3f6c5d8416584b60bf4099415798f60bfc63041558312096c1738c6c823f322463f825b1519045e164889c819f040c07881a881670b7457140ab9a8a07a417f8ad68143028410380ea814315a4102820708f605da048c0f301e2036202ac205027d00ee000807900e605541db89c102b6045a018c1830499000601d800100f202a41a281ed040601e403980a9085e055c02a829103a210c4050817d008a063404880b3122a0d4c6ff80308143022404d8e1b00b5022604d8e1b0112028412c8b2f05f22cc2050cb4105f22d32044cb5504b22cca02ac079085e07b4101808b015203d402a815b086202ac14580430142033c17c8c53186232240448bdc819f30bc5ed8197075a3142050cbd7189a30ac6328089859a3c4a021cb6f16e60be45ba403b800206d4054803b008603d40ab8055062e02842f88355019e1fe202ac0a900f201cc0b881f70306128c0818427036d010e03c80a906320e8c8498171014a141a01dc157030213e4284850b089e1284044816500f210bc04583d30076047c3178dd1233d00ee08180a902ca01e404580730032010c01d86550072371402a85ed065e10740d94089820606040ab84f9015203642508451011102ae04d8e1b0261022607a807300da056c03c842f011610c433c8013015202ac8b486710111060603c806d00e6040c05484270372004c0c081b6837301e40548103084e060c0dbc19506950226197808922cd055e03c806d0152040c224816302b637b40778ebf0306170c0ab40898112438c08541b5800201e40d8c0a90689000600080790ba616e462e80790002174c2dc804f024216d405481a502b607d41048201040e022c0d88017175a30b462782cf08b221ca0d8ccf3199234446528bc51a8a35244868da905c106b62dc80e0823f0aec2f8411d868e3622067c0cf0fa9045e08e811f089202a408181170b3237b4077801f029d068608181a081fb040c070804f01f906ae1a391e2834b0384027868a834303c41574081892205041db80d302e500c60408030807f00fc0184043808600c20cac29b0061064612f8030831b0d8c018417b86ca00c20b9c3350061058e7b6803082bf087c0184035806a00c20acc257006101ae035803082af0acc0184155850600c20a7c2630061049e0938030829706ac01841499ffa00c207ac0f5006104ee3998030826f1cbc01841338e5a00c2096c2a70061046e08d8030824716540184121860600c208fc477006104766d0803082333f4401841159fee00c2088ceb3006104161d28030820714d401841018aae00c207fc4cf006103de26e803081e714dc01840f18a4200c2074c5390061039633a803081b3158401840bb8abe00c2052c55d0061024e2ad803080cb156401840458a4600c2017c02f19ca0bf4558402f84b60be45564023914e18f443d40038062142c27e8505067e143c022802f012603bc01884e10826136c1fc8411080a17c43cf8107014a248c001806512ce166c4b58973044a008c2d2911c814b22bc04ec0d910c500be0178093854600c42af88c501de0fe42088405142228ac73b89fe805f00c401784db01dd00be018855f06c613f40ca8391005e14141998e7b1c4e024c26a88a10f3e1ffc089893e812700c427e83910abe0d8c44991a30f3e01a445a40458ac2110414d403d806202ec0ec828b03ae0f54049808906b208642b2817d035a0c6c01e80a501d20114284850b06820994099845101390116018856501260a2c01e80e9011202ec0eb831b03b607641ea80e50ca20ec4078895f099e13541dd80e10abe0112078c03101760d6401e81d70aca024c14581d901d2039432885350112148c0788df9095903c601e80bb03ae194404980e901120c6c0d683d509520224492832081cb00c4044831b035a0d642918df90062148c0be809d0a6a12bc25a84d501de3eb2052c089017607641ea835904320cb419c82b70149027604e88a0807b00c41ac8523072200c40be835905f60e0429c865d0176076414581d704321c24811803d01ee11c206fc3fd01be44ec53c40df82a605345d240c9885e240a05dc03101121e7c0648125012606b418d80bb1501032601880c9024a024c0448359043215941ea828b01be135426d8417035a0c6c450820d00060394074c0890f3d039605281090e120e0404e40df80620a2c1ea80c901120d6410c8523242a01ec136826900ae037c1c84045835a011206fc00f024a024c044826b035a0c6c3008da701c20112064c125012602240d6803101120f540648053088201ea064c0c907aa022408c821d014903261ea8089124a04940448093063600c41ea8089024a0a2c06484412429032601888a10aca))) (q (q (ReplayFast.packedGroup 6 0x11c00380f300120c3c6e78d93133a05dc0ba9093065600dc0658129002607ec0854009801e001c004808f00320052004c047000e01740b78003011e00240578e1480bb01742188f7080bb01740ae805f008e00c4047808080bb011c018817702ea00dc065805f0c620502023c007001e00c41ad804700ca029404784270862091c6da83190b8a3dc40ba80d31e2a017c06e8140808f001c18c83a2800f023c0798031001e001c02380d9073205dc0ba91f90ad211ec01e40478062003c078857f0079001e01888a1001e0d6c02380f1014a0ed470a83b702ee05bc003830f01024304758802300c1011e007835b1c16000c07980d9073205dc0ba847b1c2a007c6f6805d0421003e039800f011e0284070400f80e60c640478041008e003a039c3fb035900c6018808f063202a407e850d09f20694027804100060cec039812d047501ce0548031011e03f418c911b034a128c07080a11f0a04640458e1b00322c6a018c03101ce00ec1df80a9020603c4039844907e222e40ad80ec81cf023c01880e700760efc0d840e78812066a018c319015205dc018808f1c2a00f2018c0a902ea04ac001810301e21124018849480e7023c03940a782aa2a2463d82e518dd01ce18b80f71b5e01cc07b8daf01f605c402980f1022a0004053867900ca03bc0b984490896113400980e708fa18b4120818b0c92169c42e40e78a1a14242318260814f03dc07d834f062a36bc0b8805300e605cc3188449089a05040538d9281ab052c0148a27242a3cd2001c32b000503460cd80cf81fe033a066c0cd01a223645a140d1890a0cf2066cb15169e121c5a340c99876310416c8c3c804b30f40128c3e80c301840c440b5816a005a025c017009602d204cc0d50132044205ac9db17a502ce25e8be680430b7c2158020816300b40d3406f874607b4212919a80ab02ec549401b80362a2c02a8c7105ce321a02ac01b03be01bc0588fa31c16085c08880550492386a037c06f02860562037c6ad0b1a25d4477800b000e056412e814502a201bc07f813d13e60b6c2158e3481633e8c5934047842e04fa010c0930202144c03783870ada0ed200dc01b035a2a2c17e8c868037006c0108a2111d627d2010c021003625d421384310162011c0938fbd04ba2d4c05b8b94808f25d40438e0b086210bc6da857f019a02bc02340b1803606b4699404799662e546b88cd11ae62f2c0238da91241008600d897515922bac466858d076a0ee40788007243e36ca00dc97500362b24466802115e6021e85680f3084e118a010c08715c223344ba8021192610b478a8a751c162a6c21380ab0afe11944508a6505de038a055c4271e2a049c70a82a48043184c46689751c162a6c055845500422994057c0f3084e1192055ce0b1536021c5708e1514ca116c0104087810e12747d281450105021e6da8aa7119a25d47058fa50afe2a6c53280f108d6117c079843915e6144c5288921086e1b0413c8af0803725d46318087003615fc078845f01e6109c2e2401b803612747d28144810f318c00d825b12ea28540438427024e38542474087942a25d407984270afe1194247401b84b6020c0438db5199a10c42178b910f3e382c6b080b9195a3bb43668e0900361b9c05b822701362d2a043c25b010628544ba8103010e03c422481ae810f3ef45a58431016e2e42041c79f01ee02a42bf40758126040475384270b8a1e7c07b849680e310340cd406180c22b6c1718aec80c30b9412d8d4c802b01840d0400f81a2003c000801480df03c4080845f0b8900560c986090029018603082e5015d018655782e31565010e08180f10892171201ec08302ae0bf412d8c5e805f01bc03a8d5f05fa34c2015cc8d15260bf46354015815607a416b80b2802331e400882d905ce2b3a008caef05ba34d2007c1f31a62063c57440098632424a000c0bb0056005400782a101c23f5c2f685df086210bc14880111c4a099c6f1800100ae083c10982a5056a0e4c11b4001802a003c2f68291054210c42178e250022378c0728fd70c9e00ac1df80e100120f6408d802f0f3e0004058402f9bc6045c0cb884e8057005400782a10bda177c07780a500e20a44133401585420384073400fa23600241a2801501ea10c4217802b001a003c003805f00ae01841eb82a500863f9c2f6803d026a46b40174043808a1d440848099047e431a015c01502fa03bc0228065084e144c01580450bda1134473402b802a03d43cf80090056021c0a9402b924a44b4005806a802b039c2188015016a1e7c0048117026600ac63d82fd150d00ae073842700ca00240158195085e029400a80b50f3e03bc49280570c3e002c0148181210604c48ed86391412386c101802e805725944b682f912e1005607380b50f3e0024218842f0bda089c02180150192058c12380291249005607880ef0a1a112491088a105de04cc6178c7f18f60bf402380830d9a2494704801500561b9c60d40e780120d1205ac009068a02d400480e6816b00241df800100da0a841ec40099c16164c79f818700120e641cb87050bd900261258fdb054a164c7888e1100ca17b41508fd70cf2179c78c814f1e22001c004824b1fb60a940c391f9055206a40c180b483530a946f381250101068667c8ab105ce33ca0c4cae71aba0b9c6a4414f8342053c24f817f066e) (ReplayFast.packedGroup 6 0x7f40f88143009a10bc02b912d191a30dc6258c25193204bc5954013828600540088005002600a4492804c8027004c5f34015800a2f9c00a80090412004a004c00500121e7a00ac005002a08041038029124a48540fa801118d631e461b8b7f1896309414392308027316c0a38bb880230014016801101220eda008c005005a003c08083a1016203447ac8016800b0014007801b000a003c3cf801100323232008c0050026024c080800f096e03bc2e5801d0022235c114401d85fa04da00dcfa50f3e004e0868be6800b004c0178027000a2ba46af801b1ade357c1738d4b143a0e9c077808701e610bc2188d6d1ad22e4c2bd86130056007475f860701b500ae2d18ccf05863bb412c86d11e2e1a0c2fa863e80372ba41738d4b143a03bc21885c301562e4c3cf802b07b10016013801317ce001400d807704b60b946a7401b806200bc077801b010e382c057803504b62a7c57e80e314d100d66ba8cb501c62f32018c8d704b628a200dc0ab0afd00160138013005e2f9c01884891142040c75f8fb51c223ef400d90ad006212240178e15000900c657f825b1aed0016018825b15fa2a7c53481d3000900c66ba8cb516ae2f341188004804f004c01780ef17ce037c01b802705de0b240a688a100ee235c08180ab1d7e2272013c02f15d2357c1738d4b1396006c30381688027004c01881a51142009c0278d6e8063004c5f38487034a2282009c1ad034a228402780128057063436180b716a1009e24584851819002e005802700d500967cc8a27004e044200fc1651142031c0278024802f005c012801f0f3e0edc016803713e6088200fc091002f003c27280f1004a117c08080bb1142261c00f85c5048a00b405988ef0852005c1a4826e804b0d1405d804c80433f94427401582b60022007c0bb02ce003c00a8143004200540b381c8801f003c0b380a9028636d409c8074803f007c549401582c2005200ec08f1b69003e004801d02de023c0078e15004700f40d680ea801f023c001800902de03cc007401d8012050c0b3801d0176008654981590106007e64682e718f100760b3800901760064004802a801f03c407c81150002006c00780eb02aa3ffc7ac819f1141003e04780f3084e10bc0d6803d023e119430389708013023c00e83bf00760054004800100ae3c746d99127003a0efc01d80f300ae3c747578063002a36d400f88a11b66005c1a1800f0ce60cc4077848905f205ec5eb400f8172001c0f18289001d007e18882f0803b00740278015003d007600a801d003f12c406388a0803b002400a80ef032206141db83b9002a22e407990c1062205c400f806d1bd9005605d8009811e0022009c0491a95002607980150012004c07b801c802703641a580f10339002600980091bca36d402b8eaf1e3a10c417a8013047100560098f4d1142013c1038015018d0076038804c802b012c45040098012004e054803b02920efc233400980f2004c188822b002601e40338009062205c400388a101ae0d146d5829f071e312c0f681f9079e3d3c1568862802700244508079031a004c07480d901e2066c00a80a31d5e0d1200ad0bb085e031a009c0071142018c3288012801305ac00388a100f206340318009085e09fc75790bb0027005c13e8085001f04740e540099142003c03c800901ee004c86080148027004c03c8009020203dc003837d13be191400e8071071e032200ec101012605ac07b807903da485c175829d08a610a42e2401380f2002407b801304de0056722804c80272284007c0b3002d002600388a1009e01041038067217609f405a40078632004c1d182750012001c01880930202003c03181611efe01bc00a8105024600fc2fd85bd085243041948e42802b030c00a80c50a6214cc45140158ff602b4400400f800e059c00a802100fa004c218800f223e0072010c007002a004c0b3801981c216e40e44015800e050c0ac800702ce00540bf8f7f00423dc200ac00701ee059c18c8013002a3ef40a1802306523e940b6807500420062011c00701ee059c18c8013002a3ef4004803102860e7c53983311f4a05b447d807500332a4c0ee80b7012d005600380f700e1004e05d8006801f00c405c4009806202e4003800901763f92004c0070176026c70d8b2a800f023c0078009040e001a007c00f006202e40118008801f001c00a842b0862014404f80310172002400980f3001e000c13a831900c60164060802d0336236c34f863108ca0a440e88d9b02e2043c00c81a3114d006628083cd1001005600a80310172002400988a1001e00641a28db505220744011808900b5008e1488e1a8033001c018802d03360ee42b4826f05e6470c0b9815b018d00560038009001e10bc1038345005a0ee4147875e80270a4404d400f8012001c082815f085e081c078807903360d12004c0090062001c18c83a31142039405c918f013601fc1a886871ee2373c328801910ba1d1c6f182d110f50026004803106320e8c450808f00023e14009800f1b9e0c941938b1b0712088c02c804106fd004e01880b91c35003e07280310ca200640118b368013001c016803106320e8c45080e5212602e400189ef0812382c1dc817b0c6209bc004830501350026207802d08120ee42cb819b1c1627bc1248e1b019a014c0ad8035041a075c1c48024800f)) (q (ReplayFast.packedGroup 4 0x22006c79f1656023c30f80bc801700043ed800b111a43dc1a386b50d4a1b64378800d0512435441c81ab063e095404f8233073a1f82006c28921ee1a9437890d503560d743f7400b8002379c00887da800b1f6c000c08f002a1e7c005800f002e02fc03d800d00a602640028001002a002c05f807b00a6001405d80f3002a002c05f807b00ae035445082ef000605f400f821708ca10a48934017802a1e7c005800f11420bbc0348a87002a1e7c0348054801f0054001817d01fe010c0678009084e013c053400b802a003c047813b002e006c005892500f6014c258804f0689006e04780170276008a00bc00f011e04ec001817d0176005c00280250391003e010808f002a1e7c450800f00d20bbc00d801d0ff100864508015011e003c174879f027601a401080950016249400f4021802a1e7c034801d81aa2a1a00dc0690332044c543816517b5006624d80aa8013002408d401781263eb2005c0bf0015005600380f480271f6c44e82a3013a17c4003810702f21ac435a8d9b0d46023400987ff1ee22c2404f8033013646241aa80bb0041004e151809d011a001c08385d7109e07440098125004221ec0729117114d004e04d882b050e2c2a007c00f09c900464278445111900260788e0f024100160048015002200145f380130406) (ReplayFast.packedGroup 2 0x1008a000c04d8e1b014a2caa001c0010006011407880070f3e004c01c886280070004446800306c20d7c3ff8de7109d000e144804521aa1f6a000c08f0002002c0038005011a1e7c00680bb0006187c59182ef05922284067889c800701a400188b314762a1c01182ef1f7a3e8c45080a70032))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24872 : (runProg 6 (evenMask 217) (s24872,get4 s24872 0) p24872).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H4_R1.H1 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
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
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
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
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z883 := (m.sepC 17 (by decide))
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
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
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
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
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
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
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
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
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
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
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
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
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
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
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
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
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
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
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
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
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
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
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
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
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
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4721 := (m.poolC true [59, 61] [16] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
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
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 58] [60] 0 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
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
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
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
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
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
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  intro h8 h16 h56 h60 h62 h64 h72 h80 h84 h102 h103 h104 h120 h124 h126
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u40 := (R u104 Z2030 104)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u17 := (R (R (R (R Z4721 u60 60) u62 62) u124 124) u126 126)
  have u81 := (R (R (R (R Z4722 u60 60) u62 62) u124 124) u126 126)
  have u33 := (R (R (R (R Z4723 u60 60) u62 62) u124 124) u126 126)
  have u97 := (R (R (R (R Z4724 u60 60) u62 62) u124 124) u126 126)
  have u38 := (R (R (R (R (R Z5814 u60 60) u62 62) u102 102) u124 124) u126 126)
  have good : Claims4 f s24872 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z5311 u60 60) u124 124),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u84 Z1031 84),Z6574,(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z1853,Z7344,Z1853,Z1853⟩,(R u103 Z2832 103)⟩,⟨⟨(R u65 Z226 65),(R (R Z5714 u60 60) u124 124),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u56 (R u8 Z1211 8) 56),(R (R Z6782 u16 16) u80 80),(R u56 (R u8 Z1211 8) 56),(R u56 (R u8 Z1211 8) 56)⟩,⟨Z2188,(R (R Z7471 u16 16) u80 80),Z2188,Z2188⟩,(R (R (R Z3316 u120 120) u124 124) u126 126)⟩,⟨⟨Z504,(R (R Z6110 u16 16) u80 80),Z504,Z504⟩,⟨(R (R Z1437 u20 20) u60 60),(R (R Z6886 u16 16) u80 80),(R (R Z1437 u20 20) u60 60),(R (R Z1437 u20 20) u60 60)⟩,⟨(R u109 Z2318 109),Z7673,(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3642⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z6342 u16 16) u80 80),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1594 93),Z7085,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2529 49),(R Z7851 u64 64),(R u49 Z2529 49),(R u49 Z2529 49)⟩,(R (R Z4977 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z5488,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u93 Z1083 93),Z6656,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u109 Z1917 109),(R (R Z7408 u16 16) u80 80),(R u109 Z1917 109),(R u109 Z1917 109)⟩,Z2942⟩,⟨⟨(R u8 Z302 8),(R (R (R (R Z5860 u60 60) u62 62) u124 124) u126 126),(R u8 Z302 8),(R u8 Z302 8)⟩,⟨(R Z1304 u81 81),Z6806,(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨Z2229,Z7527,Z2229,Z2229⟩,Z3393⟩,⟨⟨Z542,(R (R Z6174 u16 16) u80 80),Z542,Z542⟩,⟨(R u29 Z1483 29),(R (R Z6937 u16 16) u80 80),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2356 109),Z7736,(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3761⟩,⟨⟨(R Z748 u16 16),Z6392,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R Z1656 u80 80),(R (R Z7173 u16 16) u80 80),(R Z1656 u80 80),(R Z1656 u80 80)⟩,(R u49 Z2576 49),(R (R Z5055 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z5540 u62 62) u126 126),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1139,Z6726,Z1139,Z1139⟩,⟨(R u104 (R u103 Z2061 103) 104),(R (R Z7428 u16 16) u80 80),(R u104 (R u103 Z2061 103) 104),(R u104 (R u103 Z2061 103) 104)⟩,(R Z3023 u60 60)⟩,⟨⟨(R (R u8 Z376 8) u40 40),Z5990,(R (R u8 Z376 8) u40 40),(R (R u8 Z376 8) u40 40)⟩,⟨Z1355,(R Z6838 u64 64),Z1355,Z1355⟩,⟨Z2251,Z7576,Z2251,Z2251⟩,Z3488⟩,⟨⟨Z564,Z6240,Z564,Z564⟩,⟨(R u93 Z1499 93),Z6997,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2421 109),Z7776,(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3829⟩,⟨⟨(R u84 Z924 84),Z6454,(R u84 Z924 84),(R u84 Z924 84)⟩,⟨Z1774,Z7231,Z1774,Z1774⟩,(R u113 Z2614 113),(R (R Z5124 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z5635 u60 60) u124 124),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1187,Z6752,Z1187,Z1187⟩,⟨Z2166,(R (R Z7447 u16 16) u80 80),Z2166,Z2166⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨Z480,(R (R Z6042 u16 16) u80 80),Z480,Z480⟩,⟨Z1396,Z6864,Z1396,Z1396⟩,⟨Z2286,Z7641,Z2286,Z2286⟩,Z3574⟩,⟨⟨Z600,(R (R Z6304 u16 16) u80 80),Z600,Z600⟩,⟨(R u29 Z1556 29),Z7058,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R Z2484 u80 80),Z7823,(R Z2484 u80 80),(R Z2484 u80 80)⟩,Z3884⟩,⟨⟨(R Z988 u81 81),Z6516,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1822,(R (R Z7303 u16 16) u80 80),Z1822,Z1822⟩,(R u38 Z2744 38),(R (R Z5219 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5429 u62 62) u126 126),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u84 Z1035 84),Z6586,(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨(R u104 Z1857 104),(R Z7369 u64 64),(R u104 Z1857 104),(R u104 Z1857 104)⟩,(R u56 Z2844 56)⟩,⟨⟨Z247,(R (R Z5740 u60 60) u124 124),Z247,Z247⟩,⟨(R u56 (R u8 Z1221 8) 56),(R (R Z6787 u16 16) u80 80),(R u56 (R u8 Z1221 8) 56),(R u56 (R u8 Z1221 8) 56)⟩,⟨Z2199,(R (R Z7475 u16 16) u80 80),Z2199,Z2199⟩,Z3324⟩,⟨⟨Z509,Z6128,Z509,Z509⟩,⟨(R u84 Z1441 84),(R (R Z6902 u16 16) u80 80),(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨(R u109 Z2322 109),(R Z7686 u64 64),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3651⟩,⟨⟨(R Z694 u16 16),(R (R (R Z6348 u16 16) u64 64) u80 80),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R Z1628 u64 64),(R Z7117 u64 64),(R Z1628 u64 64),(R Z1628 u64 64)⟩,(R u113 Z2549 113),(R (R Z4999 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5496 u60 60) u124 124),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1102,(R Z6670 u64 64),Z1102,Z1102⟩,⟨(R u104 (R u103 Z2006 103) 104),(R (R Z7412 u16 16) u80 80),(R u104 (R u103 Z2006 103) 104),(R u104 (R u103 Z2006 103) 104)⟩,(R Z2970 u60 60)⟩,⟨⟨(R u103 Z341 103),Z5954,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1318,Z6815,Z1318,Z1318⟩,⟨Z2235,Z7537,Z2235,Z2235⟩,Z3417⟩,⟨⟨Z546,Z6186,Z546,Z546⟩,⟨(R u93 Z1487 93),(R (R Z6944 u16 16) u80 80),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2383 45),Z7748,(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3765⟩,⟨⟨(R Z773 u80 80),Z6408,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u38 Z1723 38),(R (R Z7191 u16 16) u80 80),(R u38 Z1723 38),(R u38 Z1723 38)⟩,(R u49 Z2586 49),Z5088⟩⟩,⟨⟨⟨(R u1 Z101 1),Z5571,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1144,(R (R Z6733 u16 16) u80 80),Z1144,Z1144⟩,⟨(R u109 Z2110 109),(R (R Z7432 u16 16) u80 80),(R u109 Z2110 109),(R u109 Z2110 109)⟩,Z3043⟩,⟨⟨(R u1 Z408 1),Z6004,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1359,Z6843,Z1359,Z1359⟩,⟨Z2260,Z7598,Z2260,Z2260⟩,Z3496⟩,⟨⟨Z569,Z6256,Z569,Z569⟩,⟨(R u29 Z1505 29),Z7016,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨Z2435,Z7780,Z2435,Z2435⟩,Z3847⟩,⟨⟨(R Z934 u81 81),Z6468,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨(R Z1789 u33 33),(R Z7277 u64 64),(R Z1789 u33 33),(R Z1789 u33 33)⟩,Z2626,(R (R Z5136 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u8 Z159 8),(R (R Z5660 u60 60) u124 124),(R u8 Z159 8),(R u8 Z159 8)⟩,⟨Z1195,(R Z6763 u64 64),Z1195,Z1195⟩,⟨Z2175,(R (R Z7451 u16 16) u80 80),Z2175,Z2175⟩,Z3242⟩,⟨⟨Z489,Z6064,Z489,Z489⟩,⟨Z1406,(R Z6868 u64 64),Z1406,Z1406⟩,⟨(R Z2294 u124 124),Z7647,(R Z2294 u124 124),(R Z2294 u124 124)⟩,Z3591⟩,⟨⟨Z607,(R (R Z6314 u16 16) u80 80),Z607,Z607⟩,⟨(R u29 Z1566 29),(R (R Z7069 u16 16) u80 80),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2506 113),(R Z7829 u64 64),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z4915⟩,⟨⟨(R u84 Z1019 84),(R Z6532 u64 64),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1832,Z7309,Z1832,Z1832⟩,(R (R Z2782 u120 120) u126 126),(R (R Z5244 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z5442,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u84 Z1039 84),(R Z6600 u64 64),(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨(R u104 Z1861 104),Z7395,(R u104 Z1861 104),(R u104 Z1861 104)⟩,(R (R u56 (R Z2865 u40 40) 56) u64 64)⟩,⟨⟨(R u38 Z267 38),(R (R Z5752 u62 62) u126 126),(R u38 Z267 38),(R u38 Z267 38)⟩,⟨(R u84 Z1238 84),(R (R Z6791 u16 16) u80 80),(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨Z2214,(R (R Z7480 u16 16) u80 80),Z2214,Z2214⟩,Z3337⟩,⟨⟨Z518,Z6144,Z518,Z518⟩,⟨(R u84 Z1447 84),Z6923,(R u84 Z1447 84),(R u84 Z1447 84)⟩,⟨(R u109 Z2326 109),Z7698,(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3722⟩,⟨⟨(R Z719 u80 80),Z6364,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R (R Z1632 u16 16) u64 64),Z7153,(R (R Z1632 u16 16) u64 64),(R (R Z1632 u16 16) u64 64)⟩,(R u113 Z2553 113),Z5014⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5518 u60 60) u124 124),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1114,Z6692,Z1114,Z1114⟩,⟨(R u104 (R u103 Z2010 103) 104),(R (R Z7417 u16 16) u80 80),(R u104 (R u103 Z2010 103) 104),(R u104 (R u103 Z2010 103) 104)⟩,(R (R Z2994 u124 124) u126 126)⟩,⟨⟨(R u103 Z345 103),Z5968,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1325,Z6822,Z1325,Z1325⟩,⟨Z2239,Z7550,Z2239,Z2239⟩,Z3451⟩,⟨⟨Z555,Z6200,Z555,Z555⟩,⟨(R u93 Z1491 93),Z6964,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2395 45),(R Z7753 u64 64),(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3794⟩,⟨⟨(R (R Z905 u17 17) u20 20),Z6424,(R (R Z905 u17 17) u20 20),(R (R Z905 u17 17) u20 20)⟩,⟨Z1754,(R (R Z7196 u16 16) u80 80),Z1754,Z1754⟩,(R u49 Z2590 49),(R (R Z5100 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z5585 u60 60) u124 124),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1154,Z6743,Z1154,Z1154⟩,⟨(R u109 Z2122 109),(R (R Z7437 u16 16) u80 80),(R u109 Z2122 109),(R u109 Z2122 109)⟩,(R Z3048 u124 124)⟩,⟨⟨(R u65 Z446 65),Z6016,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1370,Z6849,Z1370,Z1370⟩,⟨Z2270,Z7618,Z2270,Z2270⟩,Z3503⟩,⟨⟨Z579,Z6276,Z579,Z579⟩,⟨(R u93 Z1528 93),(R Z7021 u64 64),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R (R (R Z2459 u16 16) u40 40) u64 64),Z7788,(R (R (R Z2459 u16 16) u40 40) u64 64),(R (R (R Z2459 u16 16) u40 40) u64 64)⟩,Z3855⟩,⟨⟨(R (R Z959 u17 17) u20 20),Z6480,(R (R Z959 u17 17) u20 20),(R (R Z959 u17 17) u20 20)⟩,⟨Z1800,(R (R Z7294 u16 16) u80 80),Z1800,Z1800⟩,(R u84 Z2670 84),Z5150⟩⟩,⟨⟨⟨(R u84 Z177 84),(R (R Z5669 u60 60) u124 124),(R u84 Z177 84),(R u84 Z177 84)⟩,⟨Z1199,Z6767,Z1199,Z1199⟩,⟨Z2179,(R (R Z7456 u16 16) u80 80),Z2179,Z2179⟩,Z3261⟩,⟨⟨Z496,Z6084,Z496,Z496⟩,⟨Z1410,Z6874,Z1410,Z1410⟩,⟨(R u45 Z2304 45),(R Z7651 u64 64),(R u45 Z2304 45),(R u45 Z2304 45)⟩,Z3615⟩,⟨⟨(R Z614 u80 80),(R (R Z6326 u16 16) u80 80),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u93 Z1580 93),(R (R Z7073 u16 16) u80 80),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2512 113),Z7833,(R u113 Z2512 113),(R u113 Z2512 113)⟩,(R (R Z4934 u60 60) u124 124)⟩,⟨⟨(R u84 Z1023 84),Z6544,(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨(R u104 Z1845 104),Z7320,(R u104 Z1845 104),(R u104 Z1845 104)⟩,(R (R (R Z2786 u102 102) u120 120) u126 126),(R (R Z5256 u62 62) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z5457,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u93 Z1070 93),Z6644,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1868,(R (R Z7402 u16 16) u80 80),Z1868,Z1868⟩,(R u113 Z2927 113)⟩,⟨⟨(R (R Z296 u72 72) u102 102),(R (R Z5840 u60 60) u124 124),(R (R Z296 u72 72) u102 102),(R (R Z296 u72 72) u102 102)⟩,⟨(R u93 Z1286 93),Z6799,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2220,(R (R (R Z7485 u16 16) u64 64) u80 80),Z2220,Z2220⟩,Z3355⟩,⟨⟨Z534,Z6156,Z534,Z534⟩,⟨(R u84 Z1456 84),(R (R Z6933 u16 16) u80 80),(R u84 Z1456 84),(R u84 Z1456 84)⟩,⟨(R u45 (R u38 Z2331 38) 45),Z7716,(R u45 (R u38 Z2331 38) 45),(R u45 (R u38 Z2331 38) 45)⟩,Z3756⟩,⟨⟨Z724,Z6382,Z724,Z724⟩,⟨Z1650,(R Z7166 u64 64),Z1650,Z1650⟩,(R u113 Z2557 113),Z5041⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5526,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1131,(R Z6712 u64 64),Z1131,Z1131⟩,⟨(R u103 Z2016 103),(R (R Z7423 u16 16) u80 80),(R u103 Z2016 103),(R u103 Z2016 103)⟩,(R (R Z2998 u124 124) u126 126)⟩,⟨⟨(R u8 Z356 8),Z5980,(R u8 Z356 8),(R u8 Z356 8)⟩,⟨Z1349,Z6826,Z1349,Z1349⟩,⟨Z2243,(R Z7563 u64 64),Z2243,Z2243⟩,Z3460⟩,⟨⟨Z560,Z6220,Z560,Z560⟩,⟨(R u93 Z1495 93),(R Z6981 u64 64),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2411 109),(R Z7762 u64 64),(R u109 Z2411 109),(R u109 Z2411 109)⟩,Z3821⟩,⟨⟨(R u84 Z920 84),Z6436,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R (R Z1761 u97 97) u102 102),(R (R (R Z7201 u16 16) u64 64) u80 80),(R (R Z1761 u97 97) u102 102),(R (R Z1761 u97 97) u102 102)⟩,(R u113 Z2604 113),(R (R Z5112 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z5605 u60 60) u124 124),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1167,(R Z6747 u64 64),Z1167,Z1167⟩,⟨Z2151,(R (R Z7442 u16 16) u80 80),Z2151,Z2151⟩,(R u45 (R u29 Z3121 29) 45)⟩,⟨⟨Z471,(R Z6028 u64 64),Z471,Z471⟩,⟨Z1389,Z6853,Z1389,Z1389⟩,⟨Z2277,Z7633,Z2277,Z2277⟩,Z3531⟩,⟨⟨(R Z586 u16 16),(R (R Z6294 u16 16) u80 80),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u93 Z1534 93),Z7027,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u104 Z2469 104),(R Z7795 u64 64),(R u104 Z2469 104),(R u104 Z2469 104)⟩,Z3875⟩,⟨⟨(R u84 Z968 84),Z6496,(R u84 Z968 84),(R u84 Z968 84)⟩,⟨(R Z1815 u97 97),(R (R Z7298 u16 16) u80 80),(R Z1815 u97 97),(R Z1815 u97 97)⟩,(R u113 Z2713 113),(R (R Z5180 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u84 Z187 84),Z5697,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R u8 Z1204 8),(R Z6778 u64 64),(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨Z2184,(R (R (R Z7460 u16 16) u64 64) u80 80),Z2184,Z2184⟩,(R (R (R Z3312 u120 120) u124 124) u126 126)⟩,⟨⟨Z500,Z6096,Z500,Z500⟩,⟨Z1414,Z6879,Z1414,Z1414⟩,⟨(R u109 Z2314 109),Z7667,(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3620⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z6334 u16 16) u80 80),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1590 93),(R (R Z7078 u16 16) u80 80),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2523 49),Z7843,(R u49 Z2523 49),(R u49 Z2523 49)⟩,(R (R Z4963 u60 60) u124 124)⟩,⟨⟨(R u84 Z1027 84),Z6556,(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨(R u104 Z1849 104),Z7333,(R u104 Z1849 104),(R u104 Z1849 104)⟩,(R Z2813 u39 39),(R (R Z5295 u60 60) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z5312 u62 62) u126 126),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u84 Z1032 84),Z6576,(R u84 Z1032 84),(R u84 Z1032 84)⟩,⟨Z1854,Z7346,Z1854,Z1854⟩,(R u103 Z2833 103)⟩,⟨⟨(R u65 Z227 65),(R (R Z5735 u60 60) u124 124),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u8 Z1215 8),(R (R Z6783 u16 16) u80 80),(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨Z2189,(R (R Z7472 u16 16) u80 80),Z2189,Z2189⟩,Z3317⟩,⟨⟨Z505,Z6118,Z505,Z505⟩,⟨(R (R Z1438 u20 20) u60 60),Z6891,(R (R Z1438 u20 20) u60 60),(R (R Z1438 u20 20) u60 60)⟩,⟨(R u109 Z2319 109),Z7679,(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3644⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z6343 u16 16) u80 80),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1595 93),(R Z7094 u64 64),(R u93 Z1595 93),(R u93 Z1595 93)⟩,(R u49 Z2530 49),Z4981⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5491 u60 60) u124 124),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u93 Z1088 93),Z6660,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R u38 Z1943 38),(R (R Z7409 u16 16) u80 80),(R u38 Z1943 38),(R u38 Z1943 38)⟩,Z2946⟩,⟨⟨(R u8 Z303 8),(R (R Z5861 u60 60) u124 124),(R u8 Z303 8),(R u8 Z303 8)⟩,⟨Z1307,Z6809,Z1307,Z1307⟩,⟨Z2230,(R Z7530 u64 64),Z2230,Z2230⟩,Z3395⟩,⟨⟨Z543,(R (R Z6176 u16 16) u80 80),Z543,Z543⟩,⟨(R u93 Z1484 93),(R (R Z6939 u16 16) u80 80),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2359 109),Z7737,(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3762⟩,⟨⟨Z750,Z6396,Z750,Z750⟩,⟨(R Z1657 u80 80),Z7176,(R Z1657 u80 80),(R Z1657 u80 80)⟩,(R u49 Z2577 49),(R (R Z5056 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z5548 u60 60) u124 124),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1140,(R Z6730 u64 64),Z1140,Z1140⟩,⟨(R (R u104 (R (R Z2082 u72 72) u102 102) 104) u120 120),(R (R Z7429 u16 16) u80 80),(R (R u104 (R (R Z2082 u72 72) u102 102) 104) u120 120),(R (R u104 (R (R Z2082 u72 72) u102 102) 104) u120 120)⟩,Z3037⟩,⟨⟨(R (R (R u8 Z377 8) u16 16) u40 40),Z5992,(R (R (R u8 Z377 8) u16 16) u40 40),(R (R (R u8 Z377 8) u16 16) u40 40)⟩,⟨Z1356,Z6839,Z1356,Z1356⟩,⟨Z2253,(R Z7577 u64 64),Z2253,Z2253⟩,Z3489⟩,⟨⟨Z565,Z6244,Z565,Z565⟩,⟨(R u29 Z1501 29),Z7002,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 (R u103 Z2422 103) 109),Z7777,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,Z3830⟩,⟨⟨Z926,Z6456,Z926,Z926⟩,⟨(R (R Z1786 u33 33) u39 39),Z7233,(R (R Z1786 u33 33) u39 39),(R (R Z1786 u33 33) u39 39)⟩,(R u113 Z2615 113),(R (R Z5125 u62 62) u126 126)⟩⟩,⟨⟨⟨Z141,(R (R (R (R Z5650 u60 60) u62 62) u124 124) u126 126),Z141,Z141⟩,⟨Z1190,Z6755,Z1190,Z1190⟩,⟨Z2170,(R (R Z7448 u16 16) u80 80),Z2170,Z2170⟩,Z3211⟩,⟨⟨Z483,Z6046,Z483,Z483⟩,⟨Z1401,Z6865,Z1401,Z1401⟩,⟨(R Z2291 u124 124),Z7643,(R Z2291 u124 124),(R Z2291 u124 124)⟩,Z3581⟩,⟨⟨Z601,(R (R Z6308 u16 16) u80 80),Z601,Z601⟩,⟨(R u29 Z1557 29),Z7059,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u49 Z2492 49),Z7824,(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3885⟩,⟨⟨(R u84 Z1016 84),Z6520,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1826,(R (R Z7304 u16 16) u80 80),Z1826,Z1826⟩,(R u56 (R u38 Z2746 38) 56),(R (R Z5220 u62 62) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5436,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z1036 84),Z6588,(R u84 Z1036 84),(R u84 Z1036 84)⟩,⟨Z1858,Z7380,Z1858,Z1858⟩,(R u56 Z2847 56)⟩,⟨⟨(R u8 Z261 8),Z5742,(R u8 Z261 8),(R u8 Z261 8)⟩,⟨(R u84 Z1228 84),(R (R Z6788 u16 16) u80 80),(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨Z2209,(R (R Z7477 u16 16) u80 80),Z2209,Z2209⟩,Z3328⟩,⟨⟨Z510,Z6132,Z510,Z510⟩,⟨Z1442,Z6905,Z1442,Z1442⟩,⟨(R u109 Z2323 109),(R Z7687 u64 64),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3672⟩,⟨⟨(R Z695 u16 16),Z6352,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R (R Z1629 u16 16) u64 64),Z7132,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,(R u113 Z2550 113),(R (R Z5000 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R (R (R Z5506 u60 60) u62 62) u124 124) u126 126),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1107,(R Z6672 u64 64),Z1107,Z1107⟩,⟨(R u104 (R u103 Z2007 103) 104),(R (R Z7413 u16 16) u80 80),(R u104 (R u103 Z2007 103) 104),(R u104 (R u103 Z2007 103) 104)⟩,(R (R Z2972 u60 60) u62 62)⟩,⟨⟨(R u103 Z342 103),Z5958,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1321,(R Z6817 u64 64),Z1321,Z1321⟩,⟨Z2236,(R Z7538 u64 64),Z2236,Z2236⟩,Z3422⟩,⟨⟨Z547,Z6188,Z547,Z547⟩,⟨(R u93 Z1488 93),(R (R (R Z6945 u16 16) u64 64) u80 80),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2385 45),Z7749,(R u45 Z2385 45),(R u45 Z2385 45)⟩,Z3767⟩,⟨⟨(R Z774 u80 80),Z6412,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R Z1736 u33 33),(R (R Z7192 u16 16) u80 80),(R Z1736 u33 33),(R Z1736 u33 33)⟩,(R u49 Z2587 49),Z5090⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z5574 u60 60) u124 124),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1145,Z6736,Z1145,Z1145⟩,⟨(R u109 Z2115 109),(R (R (R Z7433 u16 16) u64 64) u80 80),(R u109 Z2115 109),(R u109 Z2115 109)⟩,Z3044⟩,⟨⟨(R u65 Z434 65),Z6008,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1360,Z6844,Z1360,Z1360⟩,⟨(R Z2265 u60 60),(R Z7604 u64 64),(R Z2265 u60 60),(R Z2265 u60 60)⟩,Z3498⟩,⟨⟨Z573,Z6260,Z573,Z573⟩,⟨(R u29 Z1506 29),Z7017,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R (R Z2456 u40 40) u64 64),(R Z7781 u64 64),(R (R Z2456 u40 40) u64 64),(R (R Z2456 u40 40) u64 64)⟩,Z3849⟩,⟨⟨Z936,Z6470,Z936,Z936⟩,⟨(R (R Z1791 u33 33) u39 39),Z7278,(R (R Z1791 u33 33) u39 39),(R (R Z1791 u33 33) u39 39)⟩,Z2628,Z5137⟩⟩,⟨⟨⟨(R Z165 u20 20),(R (R Z5661 u62 62) u126 126),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1196,(R (R Z6764 u16 16) u80 80),Z1196,Z1196⟩,⟨Z2176,(R (R (R Z7452 u16 16) u64 64) u80 80),Z2176,Z2176⟩,Z3246⟩,⟨⟨Z491,Z6078,Z491,Z491⟩,⟨Z1407,Z6869,Z1407,Z1407⟩,⟨(R u45 Z2297 45),Z7648,(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3596⟩,⟨⟨Z611,(R (R Z6316 u16 16) u80 80),Z611,Z611⟩,⟨(R u29 Z1567 29),(R (R Z7070 u16 16) u80 80),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2507 113),Z7830,(R u113 Z2507 113),(R u113 Z2507 113)⟩,(R (R Z4918 u60 60) u124 124)⟩,⟨⟨(R u84 Z1020 84),Z6534,(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨Z1833,Z7311,Z1833,Z1833⟩,(R (R Z2783 u102 102) u120 120),(R (R Z5245 u62 62) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z5447,(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨(R u84 Z1040 84),Z6632,(R u84 Z1040 84),(R u84 Z1040 84)⟩,⟨(R u104 Z1862 104),(R (R Z7399 u16 16) u80 80),(R u104 Z1862 104),(R u104 Z1862 104)⟩,(R u49 Z2895 49)⟩,⟨⟨Z281,(R (R Z5776 u60 60) u124 124),Z281,Z281⟩,⟨(R (R Z1251 u72 72) u120 120),(R (R (R Z6792 u16 16) u64 64) u80 80),(R (R Z1251 u72 72) u120 120),(R (R Z1251 u72 72) u120 120)⟩,⟨Z2217,(R (R Z7481 u16 16) u80 80),Z2217,Z2217⟩,Z3339⟩,⟨⟨Z519,Z6148,Z519,Z519⟩,⟨(R u84 Z1450 84),Z6925,(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R u109 Z2328 109),Z7700,(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3725⟩,⟨⟨(R Z720 u80 80),Z6366,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨Z1639,(R Z7157 u64 64),Z1639,Z1639⟩,(R u113 Z2554 113),(R (R Z5018 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5519 u62 62) u126 126),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1119,Z6696,Z1119,Z1119⟩,⟨(R u104 (R u103 Z2012 103) 104),(R (R Z7419 u16 16) u80 80),(R u104 (R u103 Z2012 103) 104),(R u104 (R u103 Z2012 103) 104)⟩,(R (R Z2995 u124 124) u126 126)⟩,⟨⟨(R u103 Z346 103),(R (R Z5970 u16 16) u80 80),(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1327,Z6823,Z1327,Z1327⟩,⟨Z2240,Z7552,Z2240,Z2240⟩,Z3452⟩,⟨⟨Z556,Z6208,Z556,Z556⟩,⟨(R u93 Z1492 93),Z6965,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2398 45),Z7754,(R u45 Z2398 45),(R u45 Z2398 45)⟩,Z3797⟩,⟨⟨(R (R Z906 u17 17) u20 20),Z6428,(R (R Z906 u17 17) u20 20),(R (R Z906 u17 17) u20 20)⟩,⟨Z1758,(R (R Z7197 u16 16) u80 80),Z1758,Z1758⟩,(R u49 Z2591 49),Z5101⟩⟩,⟨⟨⟨(R u65 Z116 65),Z5588,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1155,Z6744,Z1155,Z1155⟩,⟨(R Z2133 u97 97),(R (R Z7438 u16 16) u80 80),(R Z2133 u97 97),(R Z2133 u97 97)⟩,(R Z3049 u124 124)⟩,⟨⟨(R u65 Z447 65),Z6020,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1380,Z6850,Z1380,Z1380⟩,⟨Z2272,Z7624,Z2272,Z2272⟩,Z3505⟩,⟨⟨Z580,Z6280,Z580,Z580⟩,⟨(R u93 Z1529 93),Z7022,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R (R (R Z2460 u16 16) u40 40) u64 64),(R Z7790 u64 64),(R (R (R Z2460 u16 16) u40 40) u64 64),(R (R (R Z2460 u16 16) u40 40) u64 64)⟩,Z3857⟩,⟨⟨(R (R Z960 u17 17) u20 20),Z6484,(R (R Z960 u17 17) u20 20),(R (R Z960 u17 17) u20 20)⟩,⟨(R u103 Z1808 103),(R (R Z7295 u16 16) u80 80),(R u103 Z1808 103),(R u103 Z1808 103)⟩,(R (R Z2675 u120 120) u124 124),(R (R Z5154 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u84 Z181 84),(R (R Z5690 u60 60) u124 124),(R u84 Z181 84),(R u84 Z181 84)⟩,⟨Z1200,Z6770,Z1200,Z1200⟩,⟨Z2180,(R (R Z7457 u16 16) u80 80),Z2180,Z2180⟩,Z3263⟩,⟨⟨Z497,Z6086,Z497,Z497⟩,⟨Z1411,Z6875,Z1411,Z1411⟩,⟨(R u45 Z2305 45),Z7653,(R u45 Z2305 45),(R u45 Z2305 45)⟩,Z3617⟩,⟨⟨Z615,(R (R Z6328 u16 16) u80 80),Z615,Z615⟩,⟨(R u93 Z1581 93),(R (R Z7075 u16 16) u80 80),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2515 113),Z7834,(R u113 Z2515 113),(R u113 Z2515 113)⟩,(R (R Z4935 u62 62) u126 126)⟩,⟨⟨(R u84 Z1024 84),Z6548,(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨Z1846,Z7323,Z1846,Z1846⟩,Z2787,(R (R Z5265 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R (R Z5461 u60 60) u124 124),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u93 Z1076 93),Z6648,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1871,(R (R Z7404 u16 16) u80 80),Z1871,Z1871⟩,(R u113 Z2933 113)⟩,⟨⟨(R (R Z297 u72 72) u102 102),Z5842,(R (R Z297 u72 72) u102 102),(R (R Z297 u72 72) u102 102)⟩,⟨(R u93 Z1287 93),Z6801,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2223,(R (R Z7486 u16 16) u80 80),Z2223,Z2223⟩,Z3357⟩,⟨⟨Z536,Z6160,Z536,Z536⟩,⟨(R Z1462 u124 124),(R (R Z6934 u16 16) u80 80),(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u45 Z2333 45),(R Z7722 u64 64),(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3758⟩,⟨⟨(R Z745 u16 16),Z6384,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R Z1653 u80 80),(R Z7169 u64 64),(R Z1653 u80 80),(R Z1653 u80 80)⟩,(R u113 Z2558 113),(R (R Z5044 u60 60) u124 124)⟩⟩,⟨⟨⟨Z87,(R (R Z5529 u60 60) u124 124),Z87,Z87⟩,⟨Z1133,(R (R Z6716 u16 16) u80 80),Z1133,Z1133⟩,⟨(R u103 Z2021 103),(R (R Z7424 u16 16) u80 80),(R u103 Z2021 103),(R u103 Z2021 103)⟩,Z2999⟩,⟨⟨(R u8 Z359 8),Z5982,(R u8 Z359 8),(R u8 Z359 8)⟩,⟨Z1352,Z6827,Z1352,Z1352⟩,⟨Z2244,Z7567,Z2244,Z2244⟩,Z3464⟩,⟨⟨Z561,Z6224,Z561,Z561⟩,⟨(R u93 Z1496 93),Z6992,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2412 109),(R Z7765 u64 64),(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3823⟩,⟨⟨(R u84 Z921 84),Z6440,(R u84 Z921 84),(R u84 Z921 84)⟩,⟨(R Z1762 u97 97),Z7227,(R Z1762 u97 97),(R Z1762 u97 97)⟩,(R u113 Z2605 113),(R (R Z5113 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z5606 u62 62) u126 126),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1172,(R (R Z6749 u16 16) u80 80),Z1172,Z1172⟩,⟨Z2152,(R (R (R Z7443 u16 16) u64 64) u80 80),Z2152,Z2152⟩,(R u45 (R u29 Z3124 29) 45)⟩,⟨⟨Z472,Z6030,Z472,Z472⟩,⟨Z1392,Z6854,Z1392,Z1392⟩,⟨Z2279,Z7634,Z2279,Z2279⟩,Z3536⟩,⟨⟨Z593,(R (R Z6296 u16 16) u80 80),Z593,Z593⟩,⟨Z1553,(R Z7033 u64 64),Z1553,Z1553⟩,⟨(R u104 Z2472 104),(R Z7796 u64 64),(R u104 Z2472 104),(R u104 Z2472 104)⟩,Z3880⟩,⟨⟨(R u84 Z969 84),Z6500,(R u84 Z969 84),(R u84 Z969 84)⟩,⟨Z1818,(R (R Z7300 u16 16) u80 80),Z1818,Z1818⟩,(R u113 Z2720 113),(R (R (R (R Z5190 u60 60) u62 62) u124 124) u126 126)⟩⟩,⟨⟨⟨(R Z189 u72 72),(R (R (R (R Z5705 u60 60) u62 62) u124 124) u126 126),(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R u56 Z1205 56),(R (R Z6779 u16 16) u80 80),(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨Z2185,(R (R Z7468 u16 16) u80 80),Z2185,Z2185⟩,(R (R Z3313 u124 124) u126 126)⟩,⟨⟨Z501,Z6102,Z501,Z501⟩,⟨Z1416,(R Z6880 u64 64),Z1416,Z1416⟩,⟨(R u109 Z2315 109),Z7668,(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3633⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z6336 u16 16) u80 80),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1591 93),(R (R Z7079 u16 16) u80 80),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2524 49),(R Z7845 u64 64),(R u49 Z2524 49),(R u49 Z2524 49)⟩,(R (R Z4964 u62 62) u126 126)⟩,⟨⟨(R u84 Z1028 84),Z6560,(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨(R u104 Z1850 104),Z7334,(R u104 Z1850 104),(R u104 Z1850 104)⟩,(R u103 Z2827 103),(R (R Z5300 u60 60) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z5420,(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨(R u84 Z1033 84),Z6580,(R u84 Z1033 84),(R u84 Z1033 84)⟩,⟨(R u104 Z1855 104),Z7351,(R u104 Z1855 104),(R u104 Z1855 104)⟩,(R Z2835 u120 120)⟩,⟨⟨(R u65 Z232 65),(R (R Z5736 u62 62) u126 126),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u56 Z1216 56),(R (R Z6784 u16 16) u80 80),(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨Z2197,(R (R (R Z7473 u16 16) u64 64) u80 80),Z2197,Z2197⟩,Z3318⟩,⟨⟨Z506,Z6120,Z506,Z506⟩,⟨(R (R Z1439 u20 20) u60 60),Z6894,(R (R Z1439 u20 20) u60 60),(R (R Z1439 u20 20) u60 60)⟩,⟨(R u109 Z2320 109),(R Z7681 u64 64),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3647⟩,⟨⟨Z671,(R (R Z6344 u16 16) u80 80),Z671,Z671⟩,⟨Z1606,(R Z7106 u64 64),Z1606,Z1606⟩,(R u49 Z2531 49),(R (R Z4988 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z5492 u62 62) u126 126),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1091 u81 81),Z6664,(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨(R (R u38 Z1948 38) u40 40),(R (R (R Z7410 u16 16) u64 64) u80 80),(R (R u38 Z1948 38) u40 40),(R (R u38 Z1948 38) u40 40)⟩,Z2956⟩,⟨⟨(R u8 Z308 8),(R (R (R (R Z5866 u60 60) u62 62) u124 124) u126 126),(R u8 Z308 8),(R u8 Z308 8)⟩,⟨Z1309,Z6811,Z1309,Z1309⟩,⟨Z2231,Z7532,Z2231,Z2231⟩,Z3397⟩,⟨⟨Z544,Z6180,Z544,Z544⟩,⟨(R u93 Z1485 93),(R (R Z6940 u16 16) u80 80),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2362 109),Z7738,(R u109 Z2362 109),(R u109 Z2362 109)⟩,Z3763⟩,⟨⟨(R Z771 u80 80),(R Z6400 u64 64),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R Z1658 u80 80),(R Z7187 u64 64),(R Z1658 u80 80),(R Z1658 u80 80)⟩,(R u49 Z2578 49),(R (R Z5070 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z5569 u60 60) u124 124),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1142,Z6731,Z1142,Z1142⟩,⟨(R u45 Z2084 45),(R (R Z7430 u16 16) u80 80),(R u45 Z2084 45),(R u45 Z2084 45)⟩,Z3038⟩,⟨⟨(R (R (R u8 Z378 8) u16 16) u40 40),Z5994,(R (R (R u8 Z378 8) u16 16) u40 40),(R (R (R u8 Z378 8) u16 16) u40 40)⟩,⟨Z1357,Z6841,Z1357,Z1357⟩,⟨Z2255,Z7592,Z2255,Z2255⟩,Z3493⟩,⟨⟨Z567,Z6248,Z567,Z567⟩,⟨(R u29 Z1502 29),Z7003,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 (R u103 Z2423 103) 109),Z7778,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,Z3841⟩,⟨⟨Z927,Z6458,Z927,Z927⟩,⟨(R (R Z1787 u33 33) u39 39),Z7258,(R (R Z1787 u33 33) u39 39),(R (R Z1787 u33 33) u39 39)⟩,(R u113 Z2616 113),Z5127⟩⟩,⟨⟨⟨(R u8 Z146 8),(R (R Z5651 u60 60) u124 124),(R u8 Z146 8),(R u8 Z146 8)⟩,⟨Z1191,Z6759,Z1191,Z1191⟩,⟨Z2171,(R (R Z7449 u16 16) u80 80),Z2171,Z2171⟩,(R Z3234 u64 64)⟩,⟨⟨Z486,Z6052,Z486,Z486⟩,⟨Z1402,Z6866,Z1402,Z1402⟩,⟨(R Z2292 u124 124),Z7645,(R Z2292 u124 124),(R Z2292 u124 124)⟩,Z3582⟩,⟨⟨Z605,(R (R Z6310 u16 16) u80 80),Z605,Z605⟩,⟨(R u29 Z1564 29),(R Z7067 u64 64),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2496 49),(R Z7826 u64 64),(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z4907⟩,⟨⟨(R u84 Z1017 84),Z6524,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1827,(R (R Z7305 u16 16) u80 80),Z1827,Z1827⟩,(R u56 (R u38 Z2750 38) 56),(R (R Z5232 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z5440 u60 60) u124 124),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u84 Z1037 84),Z6592,(R u84 Z1037 84),(R u84 Z1037 84)⟩,⟨Z1859,(R Z7382 u64 64),Z1859,Z1859⟩,(R u56 Z2853 56)⟩,⟨⟨(R u38 (R u8 Z262 8) 38),(R (R (R (R Z5750 u60 60) u62 62) u124 124) u126 126),(R u38 (R u8 Z262 8) 38),(R u38 (R u8 Z262 8) 38)⟩,⟨Z1229,(R (R Z6789 u16 16) u80 80),Z1229,Z1229⟩,⟨Z2210,(R (R (R Z7478 u16 16) u64 64) u80 80),Z2210,Z2210⟩,Z3333⟩,⟨⟨Z511,Z6134,Z511,Z511⟩,⟨(R u84 Z1444 84),(R (R Z6917 u16 16) u80 80),(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R u109 Z2324 109),Z7692,(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3716⟩,⟨⟨Z714,Z6354,Z714,Z714⟩,⟨(R (R Z1630 u16 16) u64 64),(R Z7136 u64 64),(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,(R u113 Z2551 113),(R (R Z5009 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5507 u60 60) u124 124),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1108,Z6676,Z1108,Z1108⟩,⟨(R u104 (R u103 Z2008 103) 104),(R (R Z7414 u16 16) u80 80),(R u104 (R u103 Z2008 103) 104),(R u104 (R u103 Z2008 103) 104)⟩,Z2992⟩,⟨⟨Z343,Z5960,Z343,Z343⟩,⟨Z1322,Z6819,Z1322,Z1322⟩,⟨Z2237,Z7547,Z2237,Z2237⟩,Z3427⟩,⟨⟨Z548,Z6192,Z548,Z548⟩,⟨(R u93 Z1489 93),Z6954,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2386 45),Z7750,(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3774⟩,⟨⟨Z776,Z6414,Z776,Z776⟩,⟨Z1752,(R (R Z7193 u16 16) u80 80),Z1752,Z1752⟩,(R u49 Z2588 49),Z5091⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z5578 u60 60) u124 124),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1147,Z6739,Z1147,Z1147⟩,⟨(R u109 Z2116 109),(R (R Z7434 u16 16) u80 80),(R u109 Z2116 109),(R u109 Z2116 109)⟩,(R Z3046 u124 124)⟩,⟨⟨(R u65 Z440 65),Z6012,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1368,Z6845,Z1368,Z1368⟩,⟨(R Z2266 u60 60),Z7613,(R Z2266 u60 60),(R Z2266 u60 60)⟩,Z3500⟩,⟨⟨Z574,Z6268,Z574,Z574⟩,⟨(R u29 Z1508 29),Z7018,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R (R Z2457 u16 16) u40 40),Z7785,(R (R Z2457 u16 16) u40 40),(R (R Z2457 u16 16) u40 40)⟩,Z3850⟩,⟨⟨(R (R Z957 u17 17) u20 20),Z6472,(R (R Z957 u17 17) u20 20),(R (R Z957 u17 17) u20 20)⟩,⟨(R u103 Z1796 103),(R Z7282 u64 64),(R u103 Z1796 103),(R u103 Z1796 103)⟩,(R (R Z2652 u20 20) u60 60),(R (R Z5145 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u84 Z175 84),Z5662,(R u84 Z175 84),(R u84 Z175 84)⟩,⟨Z1197,Z6765,Z1197,Z1197⟩,⟨Z2177,(R (R Z7454 u16 16) u80 80),Z2177,Z2177⟩,Z3258⟩,⟨⟨Z492,Z6080,Z492,Z492⟩,⟨Z1408,Z6872,Z1408,Z1408⟩,⟨(R u45 Z2298 45),Z7649,(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3613⟩,⟨⟨(R Z612 u80 80),(R (R Z6322 u16 16) u80 80),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u29 Z1568 29),(R (R Z7071 u16 16) u80 80),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2508 113),(R Z7831 u64 64),(R u113 Z2508 113),(R u113 Z2508 113)⟩,(R (R Z4919 u62 62) u126 126)⟩,⟨⟨(R u84 Z1021 84),Z6536,(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨Z1834,Z7313,Z1834,Z1834⟩,(R (R (R Z2784 u102 102) u120 120) u126 126),Z5247⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z5451 u60 60) u124 124),Z35,Z35⟩,⟨(R u84 Z1041 84),Z6636,(R u84 Z1041 84),(R u84 Z1041 84)⟩,⟨(R u104 Z1863 104),(R (R Z7400 u16 16) u80 80),(R u104 Z1863 104),(R u104 Z1863 104)⟩,Z2916⟩,⟨⟨Z290,(R (R (R (R Z5786 u60 60) u62 62) u124 124) u126 126),Z290,Z290⟩,⟨(R u29 Z1255 29),Z6795,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2218,(R (R Z7483 u16 16) u80 80),Z2218,Z2218⟩,Z3351⟩,⟨⟨Z522,Z6152,Z522,Z522⟩,⟨Z1451,Z6930,Z1451,Z1451⟩,⟨Z2329,Z7703,Z2329,Z2329⟩,Z3726⟩,⟨⟨(R Z721 u80 80),Z6368,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨Z1641,Z7158,Z1641,Z1641⟩,(R u113 Z2555 113),(R (R Z5039 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5521,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1127,(R Z6700 u64 64),Z1127,Z1127⟩,⟨(R u104 (R u103 Z2013 103) 104),(R (R Z7421 u16 16) u80 80),(R u104 (R u103 Z2013 103) 104),(R u104 (R u103 Z2013 103) 104)⟩,(R Z2996 u124 124)⟩,⟨⟨(R Z347 u72 72),(R (R Z5972 u16 16) u80 80),(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1341,Z6824,Z1341,Z1341⟩,⟨Z2241,(R Z7556 u64 64),Z2241,Z2241⟩,Z3455⟩,⟨⟨Z557,Z6212,Z557,Z557⟩,⟨(R u93 Z1493 93),Z6975,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2409 109),(R Z7758 u64 64),(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3799⟩,⟨⟨(R (R Z907 u17 17) u20 20),Z6432,(R (R Z907 u17 17) u20 20),(R (R Z907 u17 17) u20 20)⟩,⟨(R (R Z1759 u97 97) u102 102),(R (R Z7199 u16 16) u80 80),(R (R Z1759 u97 97) u102 102),(R (R Z1759 u97 97) u102 102)⟩,(R u113 Z2602 113),Z5103⟩⟩,⟨⟨⟨(R u65 Z117 65),Z5592,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1158,Z6745,Z1158,Z1158⟩,⟨Z2136,(R (R Z7439 u16 16) u80 80),Z2136,Z2136⟩,(R Z3050 u124 124)⟩,⟨⟨Z455,Z6024,Z455,Z455⟩,⟨Z1381,Z6851,Z1381,Z1381⟩,⟨Z2273,(R Z7626 u64 64),Z2273,Z2273⟩,Z3506⟩,⟨⟨Z581,Z6284,Z581,Z581⟩,⟨(R u93 Z1531 93),Z7023,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R (R (R Z2461 u16 16) u40 40) u64 64),(R Z7793 u64 64),(R (R (R Z2461 u16 16) u40 40) u64 64),(R (R (R Z2461 u16 16) u40 40) u64 64)⟩,Z3866⟩,⟨⟨(R Z962 u17 17),Z6488,(R Z962 u17 17),(R Z962 u17 17)⟩,⟨(R u103 Z1809 103),(R (R Z7296 u16 16) u80 80),(R u103 Z1809 103),(R u103 Z1809 103)⟩,(R u49 Z2682 49),(R (R Z5175 u60 60) u124 124)⟩⟩,⟨⟨⟨Z182,(R (R Z5695 u60 60) u124 124),Z182,Z182⟩,⟨Z1201,Z6774,Z1201,Z1201⟩,⟨Z2182,(R (R Z7458 u16 16) u80 80),Z2182,Z2182⟩,Z3300⟩,⟨⟨Z498,Z6090,Z498,Z498⟩,⟨Z1412,(R Z6877 u64 64),Z1412,Z1412⟩,⟨(R u45 Z2306 45),Z7654,(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3618⟩,⟨⟨(R Z616 u80 80),(R (R Z6330 u16 16) u80 80),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u93 Z1582 93),(R (R Z7076 u16 16) u80 80),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 (R (R Z2521 u81 81) u97 97) 113),(R Z7841 u64 64),(R u113 (R (R Z2521 u81 81) u97 97) 113),(R u113 (R (R Z2521 u81 81) u97 97) 113)⟩,Z4952⟩,⟨⟨(R u84 Z1025 84),Z6552,(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨Z1847,(R Z7331 u64 64),Z1847,Z1847⟩,(R u56 Z2789 56),(R (R Z5266 u62 62) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z5467,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u93 Z1077 93),(R Z6650 u64 64),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u109 (R u103 Z1911 103) 109),(R (R Z7406 u16 16) u80 80),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,(R u113 Z2934 113)⟩,⟨⟨(R (R Z299 u72 72) u102 102),(R (R (R (R Z5850 u60 60) u62 62) u124 124) u126 126),(R (R Z299 u72 72) u102 102),(R (R Z299 u72 72) u102 102)⟩,⟨(R u93 Z1292 93),Z6803,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2224,(R (R (R Z7487 u16 16) u64 64) u80 80),Z2224,Z2224⟩,Z3359⟩,⟨⟨Z539,Z6164,Z539,Z539⟩,⟨(R u29 Z1468 29),(R (R Z6935 u16 16) u80 80),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2336 45),Z7734,(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3759⟩,⟨⟨(R Z746 u16 16),Z6386,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1654,(R Z7171 u64 64),Z1654,Z1654⟩,Z2574,Z5046⟩⟩,⟨⟨⟨Z88,(R (R Z5530 u62 62) u126 126),Z88,Z88⟩,⟨Z1134,Z6719,Z1134,Z1134⟩,⟨(R u103 Z2022 103),(R (R Z7425 u16 16) u80 80),(R u103 Z2022 103),(R u103 Z2022 103)⟩,Z3018⟩,⟨⟨(R u8 Z365 8),Z5984,(R u8 Z365 8),(R u8 Z365 8)⟩,⟨Z1353,(R Z6828 u64 64),Z1353,Z1353⟩,⟨Z2246,Z7568,Z2246,Z2246⟩,Z3465⟩,⟨⟨Z562,Z6228,Z562,Z562⟩,⟨(R u93 Z1497 93),Z6994,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 (R u103 Z2419 103) 109),(R Z7767 u64 64),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,Z3826⟩,⟨⟨(R u84 Z922 84),Z6444,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨(R (R Z1763 u97 97) u102 102),Z7228,(R (R Z1763 u97 97) u102 102),(R (R Z1763 u97 97) u102 102)⟩,(R u113 Z2612 113),Z5114⟩⟩,⟨⟨⟨(R u65 Z128 65),Z5610,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1180,Z6750,Z1180,Z1180⟩,⟨Z2156,(R (R Z7444 u16 16) u80 80),Z2156,Z2156⟩,(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨Z475,Z6034,Z475,Z475⟩,⟨Z1394,(R Z6855 u64 64),Z1394,Z1394⟩,⟨Z2281,Z7636,Z2281,Z2281⟩,Z3540⟩,⟨⟨Z594,(R (R Z6300 u16 16) u80 80),Z594,Z594⟩,⟨(R u29 Z1554 29),(R (R Z7038 u16 16) u80 80),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u104 Z2475 104),Z7821,(R u104 Z2475 104),(R u104 Z2475 104)⟩,Z3881⟩,⟨⟨(R u84 Z970 84),Z6508,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1820,(R (R Z7301 u16 16) u80 80),Z1820,Z1820⟩,Z2731,(R (R Z5191 u60 60) u124 124)⟩⟩,⟨⟨⟨Z194,(R (R Z5706 u60 60) u124 124),Z194,Z194⟩,⟨(R u8 Z1209 8),(R (R Z6780 u16 16) u80 80),(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨Z2186,(R (R Z7469 u16 16) u80 80),Z2186,Z2186⟩,(R (R Z3314 u120 120) u126 126)⟩,⟨⟨Z502,Z6104,Z502,Z502⟩,⟨Z1419,(R Z6882 u64 64),Z1419,Z1419⟩,⟨(R u109 Z2316 109),Z7671,(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3639⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z6340 u16 16) u80 80),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1592 93),(R (R Z7080 u16 16) u80 80),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2525 49),(R Z7847 u64 64),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z4966⟩,⟨⟨(R u84 Z1029 84),Z6564,(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨(R u104 Z1851 104),Z7336,(R u104 Z1851 104),(R u104 Z1851 104)⟩,(R u103 Z2829 103),Z5302⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R Z5428 u60 60) u124 124),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u84 Z1034 84),Z6584,(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨(R u104 Z1856 104),Z7367,(R u104 Z1856 104),(R u104 Z1856 104)⟩,(R u56 Z2841 56)⟩,⟨⟨Z244,Z5737,Z244,Z244⟩,⟨(R u56 (R u8 Z1217 8) 56),(R (R Z6786 u16 16) u80 80),(R u56 (R u8 Z1217 8) 56),(R u56 (R u8 Z1217 8) 56)⟩,⟨Z2198,(R (R Z7474 u16 16) u80 80),Z2198,Z2198⟩,Z3320⟩,⟨⟨Z508,Z6124,Z508,Z508⟩,⟨Z1440,Z6895,Z1440,Z1440⟩,⟨(R u109 Z2321 109),(R Z7684 u64 64),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3649⟩,⟨⟨(R Z693 u16 16),(R (R (R Z6346 u16 16) u64 64) u80 80),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R Z1627 u16 16),Z7108,(R Z1627 u16 16),(R Z1627 u16 16)⟩,(R u49 Z2532 49),(R (R Z4989 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5493,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1095,Z6668,Z1095,Z1095⟩,⟨(R u104 (R u103 Z2004 103) 104),(R (R Z7411 u16 16) u80 80),(R u104 (R u103 Z2004 103) 104),(R u104 (R u103 Z2004 103) 104)⟩,(R (R Z2969 u60 60) u62 62)⟩,⟨⟨Z340,(R (R (R (R Z5872 u60 60) u62 62) u124 124) u126 126),Z340,Z340⟩,⟨Z1316,Z6813,Z1316,Z1316⟩,⟨Z2232,Z7536,Z2232,Z2232⟩,Z3412⟩,⟨⟨Z545,Z6184,Z545,Z545⟩,⟨(R u93 Z1486 93),(R (R Z6941 u16 16) u80 80),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R (R Z2381 u102 102) u126 126),(R Z7740 u64 64),(R (R Z2381 u102 102) u126 126),(R (R Z2381 u102 102) u126 126)⟩,Z3764⟩,⟨⟨(R Z772 u80 80),Z6404,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1712,(R (R Z7189 u16 16) u80 80),Z1712,Z1712⟩,(R u49 Z2579 49),(R (R Z5071 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z5570 u62 62) u126 126),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1143,Z6732,Z1143,Z1143⟩,⟨(R u45 Z2095 45),(R (R Z7431 u16 16) u80 80),(R u45 Z2095 45),(R u45 Z2095 45)⟩,Z3042⟩,⟨⟨(R (R (R u8 Z379 8) u16 16) u40 40),Z5996,(R (R (R u8 Z379 8) u16 16) u40 40),(R (R (R u8 Z379 8) u16 16) u40 40)⟩,⟨Z1358,Z6842,Z1358,Z1358⟩,⟨Z2257,(R Z7596 u64 64),Z2257,Z2257⟩,Z3495⟩,⟨⟨Z568,Z6252,Z568,Z568⟩,⟨(R u29 Z1503 29),Z7007,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2424 109),Z7779,(R u109 Z2424 109),(R u109 Z2424 109)⟩,Z3843⟩,⟨⟨Z929,Z6460,Z929,Z929⟩,⟨(R (R Z1788 u33 33) u39 39),(R Z7264 u64 64),(R (R Z1788 u33 33) u39 39),(R (R Z1788 u33 33) u39 39)⟩,(R u113 Z2617 113),(R (R Z5135 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u8 Z148 8),(R (R Z5652 u62 62) u126 126),(R u8 Z148 8),(R u8 Z148 8)⟩,⟨Z1193,Z6760,Z1193,Z1193⟩,⟨Z2173,(R (R Z7450 u16 16) u80 80),Z2173,Z2173⟩,(R Z3235 u64 64)⟩,⟨⟨Z488,Z6062,Z488,Z488⟩,⟨Z1404,Z6867,Z1404,Z1404⟩,⟨(R Z2293 u124 124),Z7646,(R Z2293 u124 124),(R Z2293 u124 124)⟩,Z3585⟩,⟨⟨Z606,(R (R Z6312 u16 16) u80 80),Z606,Z606⟩,⟨(R u29 Z1565 29),(R (R Z7068 u16 16) u80 80),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 (R (R Z2505 u17 17) u33 33) 49),Z7828,(R u49 (R (R Z2505 u17 17) u33 33) 49),(R u49 (R (R Z2505 u17 17) u33 33) 49)⟩,Z4911⟩,⟨⟨(R u84 Z1018 84),Z6528,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1828,(R (R (R Z7306 u16 16) u64 64) u80 80),Z1828,Z1828⟩,(R (R (R Z2781 u102 102) u120 120) u126 126),(R (R Z5233 u62 62) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5441 u62 62) u126 126),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u84 Z1038 84),Z6596,(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨Z1860,(R Z7394 u64 64),Z1860,Z1860⟩,(R (R u56 (R Z2864 u40 40) 56) u64 64)⟩,⟨⟨(R u38 (R u8 Z263 8) 38),(R (R Z5751 u60 60) u124 124),(R u38 (R u8 Z263 8) 38),(R u38 (R u8 Z263 8) 38)⟩,⟨(R u84 Z1232 84),(R (R Z6790 u16 16) u80 80),(R u84 Z1232 84),(R u84 Z1232 84)⟩,⟨Z2212,(R (R Z7479 u16 16) u80 80),Z2212,Z2212⟩,Z3335⟩,⟨⟨Z512,Z6142,Z512,Z512⟩,⟨Z1445,Z6920,Z1445,Z1445⟩,⟨(R u109 Z2325 109),(R Z7696 u64 64),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3719⟩,⟨⟨(R Z718 u80 80),Z6360,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R (R Z1631 u16 16) u64 64),(R Z7144 u64 64),(R (R Z1631 u16 16) u64 64),(R (R Z1631 u16 16) u64 64)⟩,(R u113 Z2552 113),(R (R Z5010 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5508 u62 62) u126 126),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1111,Z6680,Z1111,Z1111⟩,⟨(R u104 (R u103 Z2009 103) 104),(R (R Z7416 u16 16) u80 80),(R u104 (R u103 Z2009 103) 104),(R u104 (R u103 Z2009 103) 104)⟩,(R (R Z2993 u124 124) u126 126)⟩,⟨⟨(R u103 Z344 103),Z5964,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1323,Z6820,Z1323,Z1323⟩,⟨Z2238,Z7548,Z2238,Z2238⟩,Z3432⟩,⟨⟨Z551,Z6196,Z551,Z551⟩,⟨(R u93 Z1490 93),Z6961,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2394 45),Z7751,(R u45 Z2394 45),(R u45 Z2394 45)⟩,Z3793⟩,⟨⟨Z883,Z6416,Z883,Z883⟩,⟨Z1753,(R (R Z7195 u16 16) u80 80),Z1753,Z1753⟩,(R u49 Z2589 49),(R (R Z5099 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R (R (R Z5584 u60 60) u62 62) u124 124) u126 126),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1148,Z6741,Z1148,Z1148⟩,⟨(R u109 Z2121 109),(R (R Z7435 u16 16) u80 80),(R u109 Z2121 109),(R u109 Z2121 109)⟩,(R Z3047 u124 124)⟩,⟨⟨(R u65 Z441 65),Z6014,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1369,(R Z6847 u64 64),Z1369,Z1369⟩,⟨Z2269,(R Z7617 u64 64),Z2269,Z2269⟩,Z3501⟩,⟨⟨Z575,Z6272,Z575,Z575⟩,⟨(R u93 Z1527 93),Z7020,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z7786 u64 64),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3854⟩,⟨⟨(R (R Z958 u17 17) u20 20),Z6476,(R (R Z958 u17 17) u20 20),(R (R Z958 u17 17) u20 20)⟩,⟨Z1799,(R (R Z7293 u16 16) u80 80),Z1799,Z1799⟩,(R u84 Z2664 84),(R (R Z5146 u62 62) u126 126)⟩⟩,⟨⟨⟨Z176,Z5666,Z176,Z176⟩,⟨Z1198,Z6766,Z1198,Z1198⟩,⟨Z2178,(R (R Z7455 u16 16) u80 80),Z2178,Z2178⟩,Z3260⟩,⟨⟨Z495,Z6082,Z495,Z495⟩,⟨Z1409,(R Z6873 u64 64),Z1409,Z1409⟩,⟨(R u45 Z2303 45),Z7650,(R u45 Z2303 45),(R u45 Z2303 45)⟩,Z3614⟩,⟨⟨(R Z613 u80 80),(R (R Z6324 u16 16) u80 80),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u29 Z1569 29),(R (R Z7072 u16 16) u80 80),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 Z2511 113),(R Z7832 u64 64),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z4920⟩,⟨⟨(R u84 Z1022 84),Z6542,(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨Z1838,Z7318,Z1838,Z1838⟩,(R (R Z2785 u102 102) u126 126),(R (R Z5255 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R Z5452 u62 62) u126 126),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u29 Z1044 29),Z6640,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1864,(R (R Z7401 u16 16) u80 80),Z1864,Z1864⟩,(R u113 Z2921 113)⟩,⟨⟨(R (R Z295 u72 72) u102 102),(R (R Z5787 u60 60) u124 124),(R (R Z295 u72 72) u102 102),(R (R Z295 u72 72) u102 102)⟩,⟨(R u93 Z1281 93),Z6797,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2219,(R (R Z7484 u16 16) u80 80),Z2219,Z2219⟩,Z3352⟩,⟨⟨Z531,Z6154,Z531,Z531⟩,⟨(R u84 Z1453 84),(R (R Z6932 u16 16) u80 80),(R u84 Z1453 84),(R u84 Z1453 84)⟩,⟨(R u45 Z2330 45),(R Z7704 u64 64),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3729⟩,⟨⟨Z722,Z6376,Z722,Z722⟩,⟨Z1645,Z7164,Z1645,Z1645⟩,(R u113 Z2556 113),(R (R Z5040 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5522,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1128,Z6704,Z1128,Z1128⟩,⟨(R u103 Z2015 103),(R (R (R Z7422 u16 16) u64 64) u80 80),(R u103 Z2015 103),(R u103 Z2015 103)⟩,(R Z2997 u126 126)⟩,⟨⟨(R u8 Z354 8),Z5976,(R u8 Z354 8),(R u8 Z354 8)⟩,⟨Z1348,Z6825,Z1348,Z1348⟩,⟨Z2242,(R Z7560 u64 64),Z2242,Z2242⟩,Z3456⟩,⟨⟨Z559,Z6216,Z559,Z559⟩,⟨(R u93 Z1494 93),Z6980,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z7760,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,Z3800⟩,⟨⟨(R Z908 u17 17),Z6434,(R Z908 u17 17),(R Z908 u17 17)⟩,⟨(R (R Z1760 u97 97) u102 102),(R (R Z7200 u16 16) u80 80),(R (R Z1760 u97 97) u102 102),(R (R Z1760 u97 97) u102 102)⟩,(R u113 Z2603 113),Z5104⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z5595 u60 60) u124 124),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1165,Z6746,Z1165,Z1165⟩,⟨Z2150,(R (R Z7440 u16 16) u80 80),Z2150,Z2150⟩,Z3051⟩,⟨⟨Z459,(R Z6026 u64 64),Z459,Z459⟩,⟨Z1383,Z6852,Z1383,Z1383⟩,⟨Z2275,(R Z7629 u64 64),Z2275,Z2275⟩,Z3528⟩,⟨⟨Z585,Z6288,Z585,Z585⟩,⟨(R u93 Z1532 93),(R Z7026 u64 64),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u104 Z2466 104),Z7794,(R u104 Z2466 104),(R u104 Z2466 104)⟩,Z3868⟩,⟨⟨(R u84 Z967 84),(R Z6490 u64 64),(R u84 Z967 84),(R u84 Z967 84)⟩,⟨(R u103 Z1810 103),(R (R Z7297 u16 16) u80 80),(R u103 Z1810 103),(R u103 Z1810 103)⟩,(R u113 Z2708 113),(R (R Z5176 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u84 Z183 84),(R (R Z5696 u62 62) u126 126),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1203,Z6775,Z1203,Z1203⟩,⟨Z2183,(R (R Z7459 u16 16) u80 80),Z2183,Z2183⟩,(R (R (R Z3311 u120 120) u124 124) u126 126)⟩,⟨⟨Z499,Z6092,Z499,Z499⟩,⟨Z1413,Z6878,Z1413,Z1413⟩,⟨(R u109 Z2313 109),(R Z7659 u64 64),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3619⟩,⟨⟨(R Z617 u80 80),(R (R Z6332 u16 16) u80 80),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u93 Z1583 93),(R (R Z7077 u16 16) u80 80),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨Z2522,(R Z7842 u64 64),Z2522,Z2522⟩,Z4953⟩,⟨⟨(R u84 Z1026 84),Z6554,(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨Z1848,Z7332,Z1848,Z1848⟩,(R u56 Z2796 56),(R (R Z5274 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),(R (R Z5470 u60 60) u124 124),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u93 Z1082 93),(R Z6652 u64 64),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u109 (R u103 Z1912 103) 109),(R (R Z7407 u16 16) u80 80),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,(R u113 Z2939 113)⟩,⟨⟨Z300,(R (R Z5851 u60 60) u124 124),Z300,Z300⟩,⟨(R u93 Z1293 93),(R Z6805 u64 64),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2225,Z7515,Z2225,Z2225⟩,Z3392⟩,⟨⟨Z541,Z6172,Z541,Z541⟩,⟨(R u29 Z1474 29),(R (R Z6936 u16 16) u80 80),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 (R u38 Z2338 38) 45),Z7735,(R u45 (R u38 Z2338 38) 45),(R u45 (R u38 Z2338 38) 45)⟩,Z3760⟩,⟨⟨(R Z747 u16 16),Z6388,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R Z1655 u80 80),(R Z7172 u64 64),(R Z1655 u80 80),(R Z1655 u80 80)⟩,Z2575,(R (R (R (R Z5054 u60 60) u62 62) u124 124) u126 126)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z5539 u60 60) u124 124),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1137,Z6721,Z1137,Z1137⟩,⟨(R u103 Z2029 103),(R (R Z7427 u16 16) u80 80),(R u103 Z2029 103),(R u103 Z2029 103)⟩,(R Z3021 u60 60)⟩,⟨⟨(R (R (R u8 Z375 8) u16 16) u40 40),Z5988,(R (R (R u8 Z375 8) u16 16) u40 40),(R (R (R u8 Z375 8) u16 16) u40 40)⟩,⟨Z1354,Z6834,Z1354,Z1354⟩,⟨Z2249,Z7573,Z2249,Z2249⟩,Z3467⟩,⟨⟨Z563,(R (R Z6236 u16 16) u80 80),Z563,Z563⟩,⟨(R u93 Z1498 93),Z6995,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2420 109),(R Z7768 u64 64),(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3827⟩,⟨⟨(R u84 Z923 84),Z6452,(R u84 Z923 84),(R u84 Z923 84)⟩,⟨Z1765,Z7229,Z1765,Z1765⟩,(R u113 Z2613 113),Z5117⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z5614 u60 60) u124 124),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1181,Z6751,Z1181,Z1181⟩,⟨Z2164,(R (R Z7446 u16 16) u80 80),Z2164,Z2164⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨Z478,Z6036,Z478,Z478⟩,⟨Z1395,Z6863,Z1395,Z1395⟩,⟨Z2283,Z7638,Z2283,Z2283⟩,Z3572⟩,⟨⟨Z595,(R (R Z6302 u16 16) u80 80),Z595,Z595⟩,⟨(R u29 Z1555 29),(R (R Z7053 u16 16) u80 80),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u104 Z2478 104),(R Z7822 u64 64),(R u104 Z2478 104),(R u104 Z2478 104)⟩,Z3882⟩,⟨⟨Z979,Z6512,Z979,Z979⟩,⟨Z1821,(R (R Z7302 u16 16) u80 80),Z1821,Z1821⟩,Z2734,(R (R Z5192 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R Z5707 u62 62) u126 126),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u56 Z1210 56),(R (R Z6781 u16 16) u80 80),(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨Z2187,(R (R Z7470 u16 16) u80 80),Z2187,Z2187⟩,(R (R Z3315 u120 120) u124 124)⟩,⟨⟨Z503,Z6108,Z503,Z503⟩,⟨Z1425,(R Z6883 u64 64),Z1425,Z1425⟩,⟨(R u109 Z2317 109),(R Z7672 u64 64),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3641⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z6341 u16 16) u80 80),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1593 93),(R (R (R Z7081 u16 16) u64 64) u80 80),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2526 49),(R Z7850 u64 64),(R u49 Z2526 49),(R u49 Z2526 49)⟩,(R (R Z4976 u60 60) u124 124)⟩,⟨⟨(R u84 Z1030 84),(R Z6568 u64 64),(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨Z1852,Z7341,Z1852,Z1852⟩,(R u103 Z2830 103),(R (R (R (R Z5310 u60 60) u62 62) u124 124) u126 126)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24872 ok24872)
