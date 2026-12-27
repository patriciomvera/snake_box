import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H4_R1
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
private def s21119 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 9297870665461944008728) (lf 57349) (lf 57349)) (node (lf 91277957943850287122137102) (lf 138004682096648) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 7584096329) (lf 1044936275599491104) (lf 7584096329) (lf 7584096329)) (lf 16309182643)) (node (node (lf 5301854223) (lf 105565196386356) (lf 5301854223) (lf 5301854223)) (node (lf 135802102669463) (lf 138001057775664) (lf 135802102669463) (lf 135802102669463)) (node (lf 14564368537) (lf 1153051261475323992) (lf 14564368537) (lf 14564368537)) (lf 141304224686273)) (node (node (lf 10671546503) (lf 9298023791147809767454) (lf 10671546503) (lf 10671546503)) (node (lf 16980091053) (lf 140747017928712) (lf 16980091053) (lf 16980091053)) (lf 1892581) (lf 3424597)) (node (node (lf 1351717) (lf 9298167918430513791028) (lf 1351717) (lf 1351717)) (node (lf 1646665) (lf 140746883858444) (lf 1646665) (lf 1646665)) (lf 16175145161) (lf 13691805772))) (node (node (node (lf 7158066364012550996100) (lf 7822284261949826400280) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 4362477613) (lf 85221681004558) (lf 4362477613) (lf 4362477613)) (node (lf 117112149942421) (lf 1098997064119549984) (lf 117112149942421) (lf 117112149942421)) (lf 134705544077493)) (node (node (lf 3288604687) (lf 109964048269376) (lf 3288604687) (lf 3288604687)) (node (lf 4362543157) (lf 1130511270958104632) (lf 4362543157) (lf 4362543157)) (lf 1810635) (lf 3326217)) (node (node (lf 48929945329673) (lf 8264952087519248678956) (lf 48929945329673) (lf 48929945329673)) (node (lf 12819292319) (lf 108856349032456) (lf 12819292319) (lf 12819292319)) (lf 7852597349) (lf 3178857)) (node (node (lf 11745419399) (lf 918839882334961728) (lf 11745419399) (lf 11745419399)) (node (lf 5973286921) (lf 1098956382188994574) (lf 5973286921) (lf 5973286921)) (lf 132507057823949) (lf 1008913529518686238))) (node (node (node (lf 1105927) (lf 98966650126366) (lf 1105927) (lf 1105927)) (node (lf 64324987297813) (lf 1130531059885998102) (lf 64324987297813) (lf 64324987297813)) (node (lf 16577667283) (lf 891820483057057840) (lf 16577667283) (lf 16577667283)) (lf 7986815065)) (node (node (lf 1220629) (lf 131955086458956) (lf 1220629) (lf 1220629)) (node (lf 499755) (lf 140754334285892) (lf 499755) (lf 499755)) (lf 8389369941) (lf 3309863)) (node (node (lf 118759605084308) (lf 8855446056262632734764) (lf 118759605084308) (lf 118759605084308)) (node (lf 565315) (lf 17180262408) (lf 565315) (lf 565315)) (lf 16443547813) (lf 3187075)) (node (node (lf 1400875) (lf 1080987063388209230) (lf 1400875) (lf 1400875)) (node (lf 7315497029) (lf 7969822183543728963604) (lf 7315497029) (lf 7315497029)) (lf 7449960527) (lf 1135006073083625524))) (node (node (node (lf 9597722763) (lf 11543363628) (lf 9597722763) (lf 9597722763)) (node (lf 9002857884217955877012) (lf 1130512369127571492) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1108004269683425430) (lf 1153030369411907652) (lf 1108004269683425430) (lf 1108004269683425430)) (lf 1711436585663037500)) (node (node (lf 954862087250813060) (lf 7822194193255813709854) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 1400987) (lf 1130534364192292972) (lf 1400987) (lf 1400987)) (lf 1843423) (lf 3375425)) (node (node (lf 53328528793625) (lf 1135002771931119662) (lf 53328528793625) (lf 53328528793625)) (node (lf 112713432342661) (lf 140751984590856) (lf 112713432342661) (lf 112713432342661)) (lf 15638257863) (lf 10201096216)) (node (node (lf 130304812884133) (lf 137999849668616) (lf 130304812884133) (lf 130304812884133)) (node (lf 61028197523471) (lf 1153029266813255702) (lf 61028197523471) (lf 61028197523471)) (lf 7584194665) (lf 100065759117336)))) (node (node (node (node (lf 1204357) (lf 783709903281045528) (lf 1204357) (lf 1204357)) (node (lf 855780147877691534) (lf 138005219033096) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1745107) (lf 891820483057057824) (lf 1745107) (lf 1745107)) (lf 8389566565)) (node (node (lf 96217938911367) (lf 116560312827956) (lf 96217938911367) (lf 96217938911367)) (node (lf 9076653869361651925142) (lf 138001997414448) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 123709622493385) (lf 9076897090125446414440) (lf 123709622493385) (lf 123709622493385)) (lf 141304157569216)) (node (node (lf 1253401) (lf 918821190637289502) (lf 1253401) (lf 1253401)) (node (lf 4362592287) (lf 972858889278226440) (lf 4362592287) (lf 4362592287)) (lf 1876131) (lf 3440987)) (node (node (lf 12148121765) (lf 900819986267308086) (lf 12148121765) (lf 12148121765)) (node (lf 40136939708425) (lf 140746883989516) (lf 40136939708425) (lf 40136939708425)) (lf 16040943819) (lf 1597518))) (node (node (node (lf 2483101701) (lf 8265042148516679974936) (lf 2483101701) (lf 2483101701)) (node (lf 1466419) (lf 1130493676355878932) (lf 1466419) (lf 1466419)) (node (lf 119311307415701) (lf 1108015258624950304) (lf 119311307415701) (lf 119311307415701)) (lf 1103514964915290292)) (node (node (lf 106505) (lf 123158187999296) (lf 106505) (lf 106505)) (node (lf 12416639157) (lf 1130533261190987832) (lf 12416639157) (lf 12416639157)) (lf 1827019) (lf 3490073)) (node (node (lf 48932092911641) (lf 8855301941074556616748) (lf 48932092911641) (lf 48932092911641)) (node (lf 11806208975238779568176) (lf 134148203479048) (lf 11806208975238779568176) (lf 11806208975238779568176)) (lf 7315693605) (lf 3244397)) (node (node (lf 100617059360903) (lf 1080969471202017344) (lf 100617059360903) (lf 100617059360903)) (node (lf 128107668906183) (lf 675621310113693716) (lf 128107668906183) (lf 128107668906183)) (lf 132507057627309) (lf 900814494413422636))) (node (node (node (lf 2617368583) (lf 112160789856286) (lf 2617368583) (lf 2617368583)) (node (lf 101716973740197) (lf 16844718112) (lf 101716973740197) (lf 101716973740197)) (node (lf 16577667271) (lf 7305793459875714990136) (lf 16577667271) (lf 16577667271)) (lf 7852597305)) (node (node (lf 99516071190675) (lf 16107044942) (lf 99516071190675) (lf 99516071190675)) (node (lf 1564861) (lf 1130537660177088582) (lf 1564861) (lf 1564861)) (lf 16980386013) (lf 3506479)) (node (node (lf 1269899) (lf 8264961095818015064110) (lf 1269899) (lf 1269899)) (node (lf 1614019) (lf 1044936275599491080) (lf 1614019) (lf 1614019)) (lf 7449944167) (lf 3416479)) (node (node (lf 15772000427) (lf 85221546491912) (lf 15772000427) (lf 15772000427)) (node (lf 130306960629957) (lf 8707908119275567382548) (lf 130306960629957) (lf 130306960629957)) (lf 132507192058031) (lf 1008911880586788928))) (node (node (node (lf 7453250302387237781643) (lf 138550008840236) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 31339772796951) (lf 1130534359360454692) (lf 31339772796951) (lf 31339772796951)) (node (lf 6510288981) (lf 8707908145663846449220) (lf 6510288981) (lf 6510288981)) (lf 141304224719085)) (node (node (lf 10256632912558071889926) (lf 783713201815928862) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 1548349) (lf 140754334679156) (lf 1548349) (lf 1548349)) (lf 6510288929) (lf 3522881)) (node (node (lf 4362346521) (lf 8264961099116549947444) (lf 4362346521) (lf 4362346521)) (node (lf 8412670172896167502018) (lf 1108015258624950280) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 16040911015) (lf 10603749406)) (node (node (lf 1062944631225090188) (lf 138001057775624) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 647245) (lf 90163174998048) (lf 647245) (lf 647245)) (lf 132507192107241) (lf 10201186328)))) (node (node (node (node (lf 1204359) (lf 810731501045317656) (lf 1204359) (lf 1204359)) (node (lf 1071961176664227982) (lf 85221546786828) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1728659) (lf 1071964470836232224) (lf 1728659) (lf 1728659)) (lf 68727329300533)) (node (node (lf 95668115988618) (lf 105565330604086) (lf 95668115988618) (lf 95668115988618)) (node (lf 1515577) (lf 138004279394352) (lf 1515577) (lf 1515577)) (lf 1008925627771322520) (lf 3350935)) (node (node (lf 18143619768329) (lf 1134993975838097438) (lf 18143619768329) (lf 18143619768329)) (node (lf 516151) (lf 82465519747080) (lf 516151) (lf 516151)) (lf 1892515) (lf 3408225)) (node (node (lf 15369412773) (lf 918834384776822838) (lf 15369412773) (lf 15369412773)) (node (lf 48933166964745) (lf 1153049057351761932) (lf 48933166964745) (lf 48933166964745)) (lf 68726792478765) (lf 15033172035))) (node (node (node (lf 4630683653) (lf 1008889885857792024) (lf 4630683653) (lf 4630683653)) (node (lf 12148170899) (lf 1130522263658627092) (lf 12148170899) (lf 12148170899)) (node (lf 134704470204565) (lf 9076626836764408348708) (lf 134704470204565) (lf 134704470204565)) (lf 974951)) (node (node (lf 3288604681) (lf 13422411848) (lf 3288604681) (lf 3288604681)) (node (lf 12416639129) (lf 140754334187576) (lf 12416639129) (lf 12416639129)) (lf 2056403) (lf 3490079)) (node (node (lf 101715094462613) (lf 9298059827641410191404) (lf 101715094462613) (lf 101715094462613)) (node (lf 11806208974138999439392) (lf 1062940778772611080) (lf 11806208974138999439392) (lf 11806208974138999439392)) (lf 15906709733) (lf 3342703)) (node (node (lf 15637733541) (lf 8855355999663247949896) (lf 15637733541) (lf 15637733541)) (node (lf 127556839325892) (lf 81367081943060) (lf 127556839325892) (lf 127556839325892)) (lf 9298240007368016167084) (lf 819750794189783086))) (node (node (node (lf 10134610055) (lf 131951999451166) (lf 10134610055) (lf 10134610055)) (node (lf 101716973625493) (lf 138005219033120) (lf 101716973625493) (lf 101716973625493)) (node (lf 14161600663) (lf 9076770962947600744504) (lf 14161600663) (lf 14161600663)) (lf 1693418338862694456)) (node (node (lf 117108257235077) (lf 138552693194836) (lf 117108257235077) (lf 117108257235077)) (node (lf 2056381) (lf 1130534362850115672) (lf 2056381) (lf 2056381)) (lf 1135030266232471756) (lf 3359031)) (node (node (lf 86441664369572064459407374) (lf 8855301942174068244526) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 46734412161093) (lf 1062957271447273480) (lf 46734412161093) (lf 46734412161093)) (lf 7986864231) (lf 3359103)) (node (node (lf 59926672416811) (lf 85222083428360) (lf 59926672416811) (lf 59926672416811)) (node (lf 1062970472097464516) (lf 82466593570838) (lf 1062970472097464516) (lf 1062970472097464516)) (lf 131957436268718) (lf 109962102161480))) (node (node (node (lf 94567463469188) (lf 109962840309806) (lf 94567463469188) (lf 94567463469188)) (node (lf 65424633159703) (lf 91269867372582) (lf 65424633159703) (lf 65424633159703)) (node (lf 5973385241) (lf 8707908146763358076998) (lf 5973385241) (lf 5973385241)) (lf 9445872513899808129212)) (node (node (lf 100615985504407) (lf 8264952079822667284510) (lf 100615985504407) (lf 100615985504407)) (node (lf 4094074925) (lf 972854491231649800) (lf 4094074925) (lf 4094074925)) (lf 123709958095064) (lf 3227973)) (node (node (lf 303139) (lf 9298023803242437673012) (lf 303139) (lf 303139)) (node (lf 8412670172895966150788) (lf 639588115048153100) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 1908841) (lf 12080930868)) (node (node (lf 1433647) (lf 138001997414408) (lf 1433647) (lf 1433647)) (node (lf 7584096335) (lf 140748494503968) (lf 7584096335) (lf 7584096335)) (lf 1153054011731837160) (lf 138548666662936)))) (node (node (node (node (lf 1335435) (lf 819738700300075032) (lf 1335435) (lf 1335435)) (node (lf 62125695688749) (lf 1130534357749841932) (lf 62125695688749) (lf 62125695688749)) (node (lf 102762974726248130400632900) (lf 140750776483872) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 134706483601589)) (node (node (lf 122893) (lf 116560447045686) (lf 122893) (lf 122893)) (node (lf 35737953558553) (lf 138005084799024) (lf 35737953558553) (lf 35737953558553)) (lf 778267) (lf 3383707)) (node (node (lf 18143619751945) (lf 7379481350381815316524) (lf 18143619751945) (lf 18143619751945)) (node (lf 12953575607) (lf 140747554865160) (lf 12953575607) (lf 12953575607)) (lf 1990819) (lf 3539297)) (node (node (lf 1368103) (lf 1135007169977630774) (lf 1368103) (lf 1368103)) (node (lf 4899512329) (lf 1098956382188863502) (lf 4899512329) (lf 4899512329)) (lf 132507057873101) (lf 16107724912))) (node (node (node (lf 13221601413) (lf 9298113859841822457880) (lf 13221601413) (lf 13221601413)) (node (lf 8929043885775664726162) (lf 1130493676490096662) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 9002984002601856041108) (lf 8707908129171172032550) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 135805928259766)) (node (node (lf 1543675923) (lf 138551887888456) (lf 1543675923) (lf 1543675923)) (node (lf 12953526425) (lf 1130531062973005892) (lf 12953526425) (lf 12953526425)) (lf 1810525) (lf 3326245)) (node (node (lf 118757524684948) (lf 1008900880974069804) (lf 118757524684948) (lf 118757524684948)) (node (lf 1153027620231151800) (lf 108856349163528) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 16443613413) (lf 3408249)) (node (node (lf 127555698213028) (lf 8265096218100487585864) (lf 127555698213028) (lf 127555698213028)) (node (lf 15772262603) (lf 1098959680723746836) (lf 15772262603) (lf 15772262603)) (lf 1957999) (lf 1008913530592428078))) (node (node (node (lf 13355901063) (lf 100067101294636) (lf 13355901063) (lf 13355901063)) (node (lf 6936804533563976614036) (lf 90170355744804) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 16577519767) (lf 9076897063737167347768) (lf 16577519767) (lf 16577519767)) (lf 2056435)) (node (node (lf 954846693886673028) (lf 6420241643651337650206) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 2056383) (lf 1130534363923857512) (lf 2056383) (lf 2056383)) (lf 6510338079) (lf 3391803)) (node (node (lf 999903581552459918) (lf 9298059828740921819182) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 97926681115941660810297348) (lf 1062958370958917640) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 7986798631) (lf 3473791)) (node (node (lf 59926672416781) (lf 10402136072) (lf 59926672416781) (lf 59926672416781)) (node (lf 1062970472097415308) (lf 140747554947094) (lf 1062970472097415308) (lf 1062970472097415308)) (lf 7584211053) (lf 86871619387416))) (node (node (node (lf 918828891447050372) (lf 123156980039726) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 93696104703966975552176150) (lf 1130522264866586662) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 5973286937) (lf 9003056061838852423768) (lf 5973286937) (lf 5973286937)) (lf 210014640521278)) (node (node (lf 12282175639) (lf 9297978755151535980574) (lf 12282175639) (lf 12282175639)) (node (lf 12953559213) (lf 78068546912264) (lf 12953559213) (lf 12953559213)) (lf 140752589652184) (lf 3211591)) (node (node (lf 1351843) (lf 9298059832039456702516) (lf 1351843) (lf 1351843)) (node (lf 12027736546106338197510) (lf 828739301008474124) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 16175145191) (lf 12885450816)) (node (node (lf 61026049810471) (lf 138004279394312) (lf 61026049810471) (lf 61026049810471)) (node (lf 630857) (lf 134148203610144) (lf 630857) (lf 630857)) (lf 140753663525096) (lf 7379409281792660979736))))) (node (node (node (node (node (lf 155653) (lf 7084324427007554584600) (lf 155653) (lf 155653)) (node (lf 96218744414351) (lf 134150821412872) (lf 96218744414351) (lf 96218744414351)) (node (lf 794697) (lf 1098979471933243424) (lf 794697) (lf 794697)) (lf 9224480056519836713138)) (node (node (lf 5301985295) (lf 109963242962996) (lf 5301985295) (lf 5301985295)) (node (lf 135801968320663) (lf 107762541953072) (lf 135801968320663) (lf 135801968320663)) (node (lf 15101272265) (lf 9076897081329353392216) (lf 15101272265) (lf 15101272265)) (lf 141304224555201)) (node (node (lf 12282224791) (lf 900806792127774750) (lf 12282224791) (lf 12282224791)) (node (lf 1564735) (lf 675621309442588680) (lf 1564735) (lf 1564735)) (lf 1925349) (lf 3211609)) (node (node (lf 10773348923200854310916) (lf 7379562420672666271798) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 4899528773) (lf 7969732107153134878732) (lf 4899528773) (lf 4899528773)) (lf 1080992019110461640) (lf 639011))) (node (node (node (lf 1089541) (lf 8265006119719660945432) (lf 1089541) (lf 1089541)) (node (lf 62126769446957) (lf 1130504671069667342) (lf 62126769446957) (lf 62126769446957)) (node (lf 134705007239381) (lf 140751984590880) (lf 134705007239381) (lf 134705007239381)) (lf 1135041812513980628)) (node (node (lf 270351) (lf 112163071557696) (lf 270351) (lf 270351)) (node (lf 3825639449) (lf 1130512370469748792) (lf 3825639449) (lf 3825639449)) (lf 2056413) (lf 3195157)) (node (node (lf 48932092846101) (lf 819749695416352812) (lf 48932092846101) (lf 48932092846101)) (node (lf 12819226783) (lf 118753161641992) (lf 12819226783) (lf 12819226783)) (lf 7047258181) (lf 3211625)) (node (node (lf 15503581351) (lf 7822338327135587500096) (lf 15503581351) (lf 15503581351)) (node (lf 7047028745) (lf 1107963581577953294) (lf 7047028745) (lf 7047028745)) (lf 132507057823917) (lf 1080953531370700830))) (node (node (node (lf 1543577607) (lf 100066161770526) (lf 1543577607) (lf 1543577607)) (node (lf 93091568025198314593337380) (lf 1130537656955863062) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14564352151) (lf 1062968266563715120) (lf 14564352151) (lf 14564352151)) (lf 7986815033)) (node (node (lf 46732801155093) (lf 138552156323916) (lf 46732801155093) (lf 46732801155093)) (node (lf 516147) (lf 1130522267014070342) (lf 516147) (lf 516147)) (lf 8389369933) (lf 3326247)) (node (node (lf 253979) (lf 8264952088618760306734) (lf 253979) (lf 253979)) (node (lf 581699) (lf 882806686598234120) (lf 581699) (lf 581699)) (lf 15369543845) (lf 3219847)) (node (node (lf 3154485291) (lf 8855446078252865290324) (lf 3154485291) (lf 3154485291)) (node (lf 7315496973) (lf 9076626827968315326484) (lf 7315496973) (lf 7315496973)) (lf 7449731119) (lf 900819991971561526))) (node (node (node (lf 13624254603) (lf 116559775957036) (lf 13624254603) (lf 13624254603)) (node (lf 9002857885867424645268) (lf 972867689868099620) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1108007568620961942) (lf 8560262135479863541828) (lf 1108007568620961942) (lf 1108007568620961942)) (lf 1711436585662906428)) (node (node (lf 1237015) (lf 8264916051025648255006) (lf 1237015) (lf 1237015)) (node (lf 2056363) (lf 1130537662727225452) (lf 2056363) (lf 2056363)) (lf 15101321375) (lf 3408193)) (node (node (lf 4362346527) (lf 8855446057362144362542) (lf 4362346527) (lf 4362346527)) (node (lf 125907571875973) (lf 1062977062656868360) (lf 125907571875973) (lf 125907571875973)) (lf 15638257831) (lf 900827138058944536)) (node (node (lf 130303739076749) (lf 10402267144) (lf 130303739076749) (lf 130303739076749)) (node (lf 5302231113) (lf 1153030366324899862) (lf 5302231113) (lf 5302231113)) (lf 62129722695729) (lf 105563317338136)))) (node (node (node (node (lf 1335429) (lf 7822203197156533583896) (lf 1335429) (lf 1335429)) (node (lf 1071961176664260774) (lf 17181138952) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 16309199059) (lf 972885277557686304) (lf 16309199059) (lf 16309199059)) (lf 8389566549)) (node (node (lf 783713206178758790) (lf 123157382692916) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 9076626847213796245654) (lf 118757658394672) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 123709622493337) (lf 1153055660595642472) (lf 123709622493337) (lf 123709622493337)) (lf 141304157438144)) (node (node (lf 18143619768341) (lf 954849988058923038) (lf 18143619768341) (lf 18143619768341)) (node (lf 532543) (lf 1062930883167813640) (lf 532543) (lf 532543)) (lf 1925351) (lf 3490139)) (node (node (lf 11611185285) (lf 8265042165009354391606) (lf 11611185285) (lf 11611185285)) (node (lf 5973286983) (lf 8707836057283482812428) (lf 5973286983) (lf 5973286983)) (lf 9224444023324234301610) (lf 14228414548))) (node (node (node (lf 4630585349) (lf 9298059816646293913624) (lf 4630585349) (lf 4630585349)) (node (lf 3691421747) (lf 85222083657748) (lf 3691421747) (lf 3691421747)) (node (lf 134704738771093) (lf 140753461166112) (lf 134704738771093) (lf 134704738771093)) (lf 1135041811574325428)) (node (node (lf 3288604685) (lf 131954281152576) (lf 3288604685) (lf 3288604685)) (node (lf 101717107974297) (lf 1130534360702631992) (lf 101717107974297) (lf 101717107974297)) (lf 2056415) (lf 3359007)) (node (node (lf 48932092846089) (lf 7527172396562072010796) (lf 48932092846089) (lf 48932092846089)) (node (lf 11806208975238779568160) (lf 135247849324552) (lf 11806208975238779568160) (lf 11806208975238779568160)) (lf 7852564549) (lf 3162479)) (node (node (lf 127005875364007) (lf 8265096213702441074752) (lf 127005875364007) (lf 127005875364007)) (node (lf 128107668906181) (lf 7969669061156398088212) (lf 128107668906181) (lf 128107668906181)) (lf 139104127590573) (lf 900814488306475052))) (node (node (node (lf 4764852231) (lf 10603839518) (lf 4764852231) (lf 4764852231)) (node (lf 134702591025331) (lf 138001997414432) (lf 134702591025331) (lf 134702591025331)) (node (lf 14564253847) (lf 8560181064089500958776) (lf 14564253847) (lf 14564253847)) (lf 7852466233)) (node (node (lf 117108257235091) (lf 16912449614) (lf 117108257235091) (lf 117108257235091)) (node (lf 1548467) (lf 1130538759688732742) (lf 1548467) (lf 1548467)) (lf 14832804045) (lf 3277107)) (node (node (lf 1302559) (lf 8855256906177794457646) (lf 1302559) (lf 1302559)) (node (lf 1630403) (lf 891820483057057800) (lf 1630403) (lf 1630403)) (lf 7986815079) (lf 3441021)) (node (node (lf 11745452171) (lf 137998104625160) (lf 11745452171) (lf 11745452171)) (node (lf 121509793800333) (lf 1153049057888632852) (lf 121509793800333) (lf 121509793800333)) (lf 131957436268774) (lf 1008913531800387648))) (node (node (node (lf 5167751181) (lf 98967723868206) (lf 5167751181) (lf 5167751181)) (node (lf 31339772698647) (lf 1098968479434702884) (lf 31339772698647) (lf 31339772698647)) (node (lf 53332287332377) (lf 1153049061109858372) (lf 53332287332377) (lf 53332287332377)) (lf 141304224719037)) (node (node (lf 87421443301523) (lf 8264925058224903012382) (lf 87421443301523) (lf 87421443301523)) (node (lf 4362575925) (lf 140754334695542) (lf 4362575925) (lf 4362575925)) (lf 12986944728738600517664) (lf 3547567)) (node (node (lf 6509830169) (lf 7379562419573154644020) (lf 6509830169) (lf 6509830169)) (node (lf 7822338331541218279556) (lf 140753461166088) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 16577781959) (lf 11544059948)) (node (node (lf 1062952877763674252) (lf 107762541953032) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 6510207049) (lf 972867685371379744) (lf 6510207049) (lf 6510207049)) (lf 141303419363565) (lf 116558433779736)))) (node (node (node (node (lf 1335431) (lf 8264952076524132401176) (lf 1335431) (lf 1335431)) (node (lf 8781505959233624260750) (lf 1130504670935449612) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1744981) (lf 140750642249760) (lf 1744981) (lf 1744981)) (lf 68727329169461)) (node (node (lf 95668115988614) (lf 109963377180726) (lf 95668115988614) (lf 95668115988614)) (node (lf 35737953558581) (lf 129752774836272) (lf 35737953558581) (lf 35737953558581)) (lf 778333) (lf 3416479)) (node (node (lf 48930482233367) (lf 9298113863140357341214) (lf 48930482233367) (lf 48930482233367)) (node (lf 4228243487) (lf 828744798566531080) (lf 4228243487) (lf 4228243487)) (lf 1990891) (lf 3440993)) (node (node (lf 99517413499013) (lf 8265060179407863906358) (lf 99517413499013) (lf 99517413499013)) (node (lf 57729259986953) (lf 78068547059726) (lf 57729259986953) (lf 57729259986953)) (lf 68727060930637) (lf 15033983072))) (node (node (node (lf 4630814725) (lf 1080947480969461784) (lf 4630814725) (lf 4630814725)) (node (lf 16308936883) (lf 1130531059751780372) (lf 16308936883) (lf 16308936883)) (node (lf 9003002018649834406084) (lf 8707836070477622345764) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 974903)) (node (node (lf 270345) (lf 116561655005256) (lf 270345) (lf 270345)) (node (lf 12953526453) (lf 1130512371275055172) (lf 12953526453) (lf 12953526453)) (lf 1728667) (lf 3178789)) (node (node (lf 119307280507029) (lf 8265060173910305767468) (lf 119307280507029) (lf 119307280507029)) (node (lf 141300197744825) (lf 140748628738056) (lf 141300197744825) (lf 141300197744825)) (lf 16443580645) (lf 3482023)) (node (node (lf 15637880999) (lf 1008916274136858696) (lf 15637880999) (lf 15637880999)) (node (lf 1044953874296258756) (lf 828743699054985236) (lf 1044953874296258756) (lf 1044953874296258756)) (lf 9298240007368015970476) (lf 878301994572759086))) (node (node (node (lf 11208351879) (lf 138549069316126) (lf 11208351879) (lf 11208351879)) (node (lf 134702591025317) (lf 17181138976) (lf 134702591025317) (lf 134702591025317)) (node (lf 16577618071) (lf 9003056044246666379320) (lf 16577618071) (lf 16577618071)) (lf 1693418338057388088)) (node (node (lf 117110136316053) (lf 131956428636256) (lf 117110136316053) (lf 117110136316053)) (node (lf 1564851) (lf 1130537661385048152) (lf 1564851) (lf 1564851)) (lf 1826911) (lf 3408183)) (node (node (lf 855771350710796430) (lf 900815588220796974) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 97926681115943860034904130) (lf 140750642249736) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (lf 7449927751) (lf 3383707)) (node (node (lf 59926403964965) (lf 137998641561608) (lf 59926403964965) (lf 59926403964965)) (node (lf 990904631520952460) (lf 828744798566613014) (lf 990904631520952460) (lf 990904631520952460)) (lf 131957436235950) (lf 1080973874818842696))) (node (node (node (lf 112159649513604) (lf 112161863598126) (lf 112159649513604) (lf 112159649513604)) (node (lf 93694038668630720082395158) (lf 137999849750566) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 6510288969) (lf 1153049061244076102) (lf 6510288969) (lf 6510288969)) (lf 9335178535360133824700)) (node (node (lf 10671562903) (lf 9297969747952281223198) (lf 10671562903) (lf 10671562903)) (node (lf 8389107765) (lf 1062926485121237000) (lf 8389107765) (lf 8389107765)) (lf 1153045214564942040) (lf 3293509)) (node (node (lf 319523) (lf 7527172400960118521908) (lf 319523) (lf 319523)) (node (lf 1630279) (lf 639588116121894924) (lf 1630279) (lf 1630279)) (lf 7584161865) (lf 12215148598)) (node (node (lf 26941189316623) (lf 118757658394632) (lf 26941189316623) (lf 26941189316623)) (node (lf 794703) (lf 101158828245024) (lf 794703) (lf 794703)) (lf 132507124990184) (lf 6346391613663047041048)))) (node (node (node (node (lf 1597579) (lf 8264961083723387158552) (lf 1597579) (lf 1597579)) (node (lf 4362477615) (lf 85221680873486) (lf 4362477615) (lf 4362477615)) (node (lf 102762974726248130400632852) (lf 1044953867785797664) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 139104664461525)) (node (node (lf 2214715401) (lf 123157516910646) (lf 2214715401) (lf 2214715401)) (node (lf 4362543159) (lf 135250333057072) (lf 4362543159) (lf 4362543159)) (lf 12765570287955020955674) (lf 3178761)) (node (node (lf 31338296188949) (lf 783720898397323308) (lf 31338296188949) (lf 31338296188949)) (node (lf 12953575599) (lf 3221487624) (lf 12953575599) (lf 12953575599)) (lf 8929278100447367282850) (lf 3195235)) (node (node (lf 10847144907794593103878) (lf 8855446061760190873654) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 48933166948361) (lf 140747018076174) (lf 48933166948361) (lf 48933166948361)) (lf 132507057873069) (lf 16912769148))) (node (node (node (lf 11074183301) (lf 8855446045267516456984) (lf 11074183301) (lf 11074183301)) (node (lf 1482805) (lf 85222217875478) (lf 1482805) (lf 1482805)) (node (lf 9003002017000365523092) (lf 1153049059096592422) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 7986913385)) (node (node (lf 10134659219) (lf 13690847308) (lf 10134659219) (lf 10134659219)) (node (lf 864792845495992472) (lf 1130533261996294212) (lf 864792845495992472) (lf 864792845495992472)) (lf 6510321749) (lf 3162407)) (node (node (lf 972878684850667668) (lf 1135001672419491884) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 140750441922748) (lf 118753161773064) (lf 140750441922748) (lf 140750441922748)) (lf 15906676933) (lf 3424633)) (node (node (lf 15570616484) (lf 9298113886230101524552) (lf 15570616484) (lf 15570616484)) (node (lf 13758980235) (lf 140747420729364) (lf 13758980235) (lf 13758980235)) (lf 7584211051) (lf 1080959579020197934))) (node (node (node (lf 13356032135) (lf 105564659515436) (lf 13356032135) (lf 13356032135)) (node (lf 9002857885867424759972) (lf 137999715532836) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1108007568621060294) (lf 1153055657374416952) (lf 1108007568621060294) (lf 1108007568621060294)) (lf 2056427)) (node (node (lf 954862087250813074) (lf 6715389548831227346974) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 1466539) (lf 1130537662458789992) (lf 1466539) (lf 1466539)) (lf 778319) (lf 3506491)) (node (node (lf 8191210140077751713934) (lf 954858784151945262) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 97926681115943859833552900) (lf 140750776483848) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 6912794663) (lf 3506559)) (node (node (lf 59926403915789) (lf 90170355646472) (lf 59926403915789) (lf 59926403915789)) (node (lf 7449731143) (lf 972859988790083606) (lf 7449731143) (lf 7449731143)) (lf 7584211049) (lf 94568200896536))) (node (node (node (lf 112161729912964) (lf 131953073193006) (lf 112161729912964) (lf 112161729912964)) (node (lf 93696104730989123407757334) (lf 1130533259983028262) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 12691792317210304249880) (lf 9076843038133824847960) (lf 12691792317210304249880) (lf 12691792317210304249880)) (lf 210014103650366)) (node (node (lf 100615985488019) (lf 864777995108745246) (lf 100615985488019) (lf 100615985488019)) (node (lf 16980123837) (lf 972855590743293960) (lf 16980123837) (lf 16980123837)) (lf 843877) (lf 3293511)) (node (node (lf 1368227) (lf 7822338320538517733428) (lf 1368227) (lf 1368227)) (node (lf 15503794375) (lf 972854491231813644) (lf 15503794375) (lf 15503794375)) (lf 15638257865) (lf 13422362691)) (node (node (lf 91276186993368266130636814) (lf 129752774836232) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 7584096333) (lf 135247849455648) (lf 7584096333) (lf 7584096333)) (lf 16577896691) (lf 711652309242986520))))) (node (node (node (node (node (lf 1106053) (lf 8264916047727113371672) (lf 1106053) (lf 1106053)) (node (lf 131403384938639) (lf 138005084798984) (lf 131403384938639) (lf 131403384938639)) (node (lf 925769) (lf 1107986671322202144) (lf 925769) (lf 925769)) (lf 2007157)) (node (node (lf 43433863667727) (lf 112162266251316) (lf 43433863667727) (lf 43433863667727)) (node (lf 7010591510958326464662) (lf 138001863180336) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 15101272217) (lf 1153055659521900632) (lf 15101272217) (lf 15101272217)) (lf 141303419248833)) (node (node (lf 12282159239) (lf 8265042151815214858270) (lf 12282159239) (lf 12282159239)) (node (lf 4362592311) (lf 81366008102920) (lf 4362592311) (lf 4362592311)) (lf 1990885) (lf 3359067)) (node (node (lf 10773348927598900822020) (lf 864791189248278582) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 48933166964805) (lf 828739301008605196) (lf 48933166964805) (lf 48933166964805)) (lf 7449976939) (lf 1335374))) (node (node (node (lf 872488965) (lf 9298023787849274884120) (lf 872488965) (lf 872488965)) (node (lf 7583703085) (lf 1130485979774369812) (lf 7583703085) (lf 7583703085)) (node (lf 121510599237781) (lf 1099005860212703264) (lf 121510599237781) (lf 121510599237781)) (lf 1135041812513980596)) (node (node (lf 401423) (lf 12885540928) (lf 401423) (lf 401423)) (node (lf 4362543129) (lf 1130522266074546232) (lf 4362543129) (lf 4362543129)) (lf 1810587) (lf 3277079)) (node (node (lf 31338296188937) (lf 8264961094718503436332) (lf 31338296188937) (lf 31338296188937)) (node (lf 1581121) (lf 127550328406024) (lf 1581121) (lf 1581121)) (lf 7047258149) (lf 3309929)) (node (node (lf 12282290311) (lf 954868679756595264) (lf 12282290311) (lf 12282290311)) (node (lf 119310502125765) (lf 140747018207246) (lf 119310502125765) (lf 119310502125765)) (lf 139104396091597) (lf 1080950779504255006))) (node (node (node (lf 2617319431) (lf 105563719991326) (lf 2617319431) (lf 2617319431)) (node (lf 93091568025198314593337364) (lf 137999849668640) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14967054535) (lf 140753863868464) (lf 14967054535) (lf 14967054535)) (lf 7986683961)) (node (node (lf 10182981059645284720658) (lf 14227767374) (lf 10182981059645284720658) (lf 10182981059645284720658)) (node (lf 417835) (lf 1130531063107223622) (lf 417835) (lf 417835)) (lf 15101305045) (lf 3391789)) (node (node (lf 1302683) (lf 7379517380278345973806) (lf 1302683) (lf 1302683)) (node (lf 614467) (lf 891813885987192840) (lf 614467) (lf 614467)) (lf 9003074085041038983332) (lf 3375485)) (node (node (lf 11745468587) (lf 9298167936022699835476) (lf 11745468587) (lf 11745468587)) (node (lf 130305886871749) (lf 9002893894868871446548) (lf 130305886871749) (lf 130305886871749)) (lf 110620845065368920025317422) (lf 900819985864613942))) (node (node (node (lf 11476787339) (lf 123156845821996) (lf 11476787339) (lf 11476787339)) (node (lf 1499191) (lf 1130531060825522212) (lf 1499191) (lf 1499191)) (node (lf 1108007568218308758) (lf 8707836088069808390212) (lf 1108007568218308758) (lf 1108007568218308758)) (lf 1711436585126035516)) (node (node (lf 17044108140563) (lf 9297933719155262193694) (lf 17044108140563) (lf 17044108140563)) (node (lf 2056347) (lf 1130538762373087342) (lf 2056347) (lf 2056347)) (lf 1826975) (lf 3440961)) (node (node (lf 6509830175) (lf 7084369478396991160372) (lf 6509830175) (lf 6509830175)) (node (lf 125908377247941) (lf 140753058463752) (lf 125908377247941) (lf 125908377247941)) (lf 16577847527) (lf 954852741401444376)) (node (node (lf 846771849111306380) (lf 16844718088) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 6510207053) (lf 8707908120375079010326) (lf 6510207053) (lf 6510207053)) (lf 7584194609) (lf 109961363914776)))) (node (node (node (node (lf 1597573) (lf 6715425574329711493144) (lf 1597573) (lf 1597573)) (node (lf 1071952929991475342) (lf 17181925384) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 14295916691) (lf 1044942872669356064) (lf 14295916691) (lf 14295916691)) (lf 8389566517)) (node (node (lf 86871016292486) (lf 131953475846196) (lf 86871016292486) (lf 86871016292486)) (node (lf 9076653869361651826838) (lf 138003205521456) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 119311307448473) (lf 1153056760107286632) (lf 119311307448473) (lf 119311307448473)) (lf 141303352131776)) (node (node (lf 13745439023113) (lf 1008893184392675358) (lf 13745439023113) (lf 13745439023113)) (node (lf 4228309039) (lf 1098959680723648520) (lf 4228309039) (lf 4228309039)) (lf 1990887) (lf 3318163)) (node (node (lf 15369347237) (lf 8855337975369133785142) (lf 15369347237) (lf 15369347237)) (node (lf 7047028807) (lf 1153040261258608652) (lf 7047028807) (lf 7047028807)) (lf 1941613) (lf 14227767363))) (node (node (node (lf 2483134469) (lf 918817892102406168) (lf 2483134469) (lf 2483134469)) (node (lf 92487031301390908245950482) (lf 882790749048438804) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 134705007206597) (lf 140753863868448) (lf 134705007206597) (lf 134705007206597)) (lf 2023543)) (node (node (lf 270349) (lf 138551351017536) (lf 270349) (lf 270349)) (node (lf 12953526455) (lf 1130537659237564472) (lf 12953526455) (lf 12953526455)) (lf 1826971) (lf 3408159)) (node (node (lf 84628054252200188107210772) (lf 900814488709169196) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 11806208975238779502624) (lf 17180131336) (lf 11806208975238779502624) (lf 11806208975238779502624)) (lf 7852564517) (lf 3211631)) (node (node (lf 8486322024707295297670) (lf 9298113881832055013440) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1044953874296258756) (lf 8707538824106122330132) (lf 1044953874296258756) (lf 1044953874296258756)) (lf 139104127393965) (lf 918828892922937388))) (node (node (node (lf 2617434119) (lf 116558836432926) (lf 2617434119) (lf 2617434119)) (node (lf 134702322573477) (lf 138004279394336) (lf 134702322573477) (lf 134702322573477)) (node (lf 16577667223) (lf 8560262128882793775160) (lf 16577667223) (lf 16577667223)) (lf 7047159865)) (node (node (lf 117110136283283) (lf 123159530176596) (lf 117110136283283) (lf 117110136283283)) (node (lf 1548459) (lf 140754334302278) (lf 1548459) (lf 1548459)) (lf 16980353237) (lf 3391797)) (node (node (lf 86441664369572614550798358) (lf 864786791201767470) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 1663171) (lf 972885277557686280) (lf 1663171) (lf 1663171)) (lf 7047274567) (lf 3506557)) (node (node (lf 15772016811) (lf 85221680726024) (lf 15772016811) (lf 15772016811)) (node (lf 130305886822541) (lf 1153055654958497812) (lf 130305886822541) (lf 130305886822541)) (lf 1080995317913796782) (lf 918844286085726280))) (node (node (node (lf 112711552835723) (lf 100067235512366) (lf 112711552835723) (lf 112711552835723)) (node (lf 65424767508519) (lf 1130537657895387172) (lf 65424767508519) (lf 65424767508519)) (node (lf 5973385289) (lf 1153055658179723332) (lf 5973385289) (lf 5973385289)) (lf 141304224653533)) (node (node (lf 10268893331) (lf 810734799580200990) (lf 10268893331) (lf 10268893331)) (node (lf 4362575917) (lf 76967961526280) (lf 4362575917) (lf 4362575917)) (lf 141302345474265) (lf 3178821)) (node (node (lf 53330676293657) (lf 7822284277342989189172) (lf 53330676293657) (lf 53330676293657)) (node (lf 8412634141899923931268) (lf 140753863868424) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 16577781927) (lf 11678277678)) (node (node (lf 8707709974640019669132) (lf 138001863180296) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 7583948873) (lf 1062939679260966944) (lf 7583948873) (lf 7583948873)) (lf 141303419363561) (lf 123155503644696)))) (node (node (node (node (lf 1597575) (lf 7084369463003828371480) (lf 1597575) (lf 1597575)) (node (lf 35737416622125) (lf 1130511268005314572) (lf 35737416622125) (lf 35737416622125)) (node (lf 48933972254741) (lf 972886377069330464) (lf 48933972254741) (lf 48933972254741)) (lf 139104664576213)) (node (node (lf 783713206178758790) (lf 112162400469046) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 31339772813337) (lf 138004547862576) (lf 31339772813337) (lf 31339772813337)) (lf 761883) (lf 3449251)) (node (node (lf 31337759301641) (lf 8855446048566051340318) (lf 31337759301641) (lf 31337759301641)) (node (lf 516143) (lf 972859988789870600) (lf 516143) (lf 516143)) (lf 1925315) (lf 3490145)) (node (node (lf 125906229502117) (lf 954863182198456374) (lf 125906229502117) (lf 125906229502117)) (node (lf 5973286981) (lf 972855590743441422) (lf 5973286981) (lf 5973286981)) (lf 68727060930605) (lf 16107462768))) (node (node (node (lf 10000375941) (lf 1134990677303214104) (lf 10000375941) (lf 10000375941)) (node (lf 12282388627) (lf 1130538756333289492) (lf 12282388627) (lf 12282388627)) (node (lf 8117540287063797563540) (lf 8707908128071660404772) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 16577880247)) (node (node (lf 401417) (lf 123158724870216) (lf 401417) (lf 401417)) (node (lf 106115288703129) (lf 1130522266879852612) (lf 106115288703129) (lf 106115288703129)) (lf 2056395) (lf 3195173)) (node (node (lf 119309428007063) (lf 8855355984270085161004) (lf 119309428007063) (lf 119309428007063)) (node (lf 106115624304824) (lf 101158828245000) (lf 106115624304824) (lf 106115624304824)) (lf 15638241477) (lf 3252619)) (node (node (lf 15637880997) (lf 1080973869248528456) (lf 15637880997) (lf 15637880997)) (node (lf 127557845983430) (lf 972858889278324756) (lf 127557845983430) (lf 127557845983430)) (lf 9298226494919463764140) (lf 900815593925050414))) (node (node (node (lf 13355835527) (lf 95669054717996) (lf 13355835527) (lf 13355835527)) (node (lf 134702591025301) (lf 17181925408) (lf 134702591025301) (lf 134702591025301)) (node (lf 14966907031) (lf 9076843020541638803512) (lf 14966907031) (lf 14966907031)) (lf 1693417238545760312)) (node (node (lf 117110136283269) (lf 138553498501216) (lf 117110136283269) (lf 117110136283269)) (node (lf 1564843) (lf 1130538760896692312) (lf 1564843) (lf 1564843)) (lf 6510338127) (lf 3424567)) (node (node (lf 999886538786652302) (lf 8265042160611307880494) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 97926090784102505085681668) (lf 972886377069330440) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 7449927719) (lf 3408255)) (node (node (lf 26941055082509) (lf 85222217662472) (lf 26941055082509) (lf 26941055082509)) (node (lf 1062962225558880396) (lf 972859988789952534) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 131407344877742) (lf 1008922875703066708))) (node (node (node (lf 918828891447050372) (lf 11677581358) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 93696104730989123407855654) (lf 1130504672680280102) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 53332287234073) (lf 1153056757825585222) (lf 53332287234073) (lf 53332287234073)) (lf 210014640652382)) (node (node (lf 100615582834823) (lf 819741998834958366) (lf 100615582834823) (lf 100615582834823)) (node (lf 8389107757) (lf 140746883694600) (lf 8389107757) (lf 8389107757)) (lf 140752589668572) (lf 3342661)) (node (node (lf 352291) (lf 7822320306140008218676) (lf 352291) (lf 352291)) (node (lf 98531217785703672605851654) (lf 738667307118886924) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 13282160193960349040712) (lf 12214362166)) (node (node (lf 61026184060967) (lf 138003205521416) (lf 61026184060967) (lf 61026184060967)) (node (lf 925775) (lf 118753161773088) (lf 925775) (lf 925775)) (lf 140753663541484) (lf 6420178589958019465240)))) (node (node (node (node (lf 1335443) (lf 7379562404179991855128) (lf 1335443) (lf 1335443)) (node (lf 62126769446959) (lf 137998239006734) (lf 62126769446959) (lf 62126769446959)) (node (lf 119311307530389) (lf 1062968266563715104) (lf 119311307530389) (lf 119311307530389)) (lf 139104664461493)) (node (node (lf 3288457225) (lf 131953610063926) (lf 3288457225) (lf 3288457225)) (node (lf 3825655833) (lf 138005219033136) (lf 3825655833) (lf 3825655833)) (lf 1827037) (lf 3211529)) (node (node (lf 48930482233365) (lf 8855220876281263800364) (lf 48930482233365) (lf 48930482233365)) (node (lf 12953575583) (lf 101158828113928) (lf 12953575583) (lf 12953575583)) (lf 1876069) (lf 3260771)) (node (node (lf 10847144912192639614982) (lf 9298167919530025418806) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 57729259970569) (lf 828740400520232974) (lf 57729259970569) (lf 57729259970569)) (lf 139104127639757) (lf 16912449603))) (node (node (node (lf 13221666949) (lf 94568603549726) (lf 13221666949) (lf 13221666949)) (node (lf 31339638464533) (lf 137998776008726) (lf 31339638464533) (lf 31339638464533)) (node (lf 9003002018649834291348) (lf 1071957873766367280) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 7986913369)) (node (node (lf 14161207443) (lf 116561923440716) (lf 14161207443) (lf 14161207443)) (node (lf 516157) (lf 1130537660042870852) (lf 516157) (lf 516157)) (lf 6510321741) (lf 3211559)) (node (node (lf 972878684850667668) (lf 8265096202707324796972) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 140750441922744) (lf 134148203610120) (lf 140750441922744) (lf 140750441922744)) (lf 15906676901) (lf 3449251)) (node (node (lf 15570763942) (lf 1080976068271784012) (lf 15570763942) (lf 15570763942)) (node (lf 1053954476615417994) (lf 9002749779680795328532) (lf 1053954476615417994) (lf 1053954476615417994)) (lf 7584211023) (lf 1080971124630487086))) (node (node (node (lf 4899151881) (lf 109962706092076) (lf 4899151881) (lf 4899151881)) (node (lf 9002857885867424759956) (lf 882795697320525860) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 999917878626533526) (lf 1153056756886061112) (lf 999917878626533526) (lf 999917878626533526)) (lf 2072701)) (node (node (lf 7822230218758660702340) (lf 7379472335485979164702) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1466523) (lf 1130538761970434152) (lf 1466523) (lf 1466523)) (lf 6375989279) (lf 3522875)) (node (node (lf 2214846489) (lf 1008901980485697582) (lf 2214846489) (lf 2214846489)) (node (lf 117111747322053) (lf 1044953867785797640) (lf 117111747322053) (lf 117111747322053)) (lf 16040927463) (lf 3539327)) (node (node (lf 90671650296583557193433100) (lf 137999715434504) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 5302181903) (lf 7969822184643240591382) (lf 5302181903) (lf 5302181903)) (lf 62129856913457) (lf 95667712540696))) (node (node (node (lf 1171471) (lf 138550143057966) (lf 1171471) (lf 1171471)) (node (lf 101717107859607) (lf 1130538757541249062) (lf 101717107859607) (lf 101717107859607)) (node (lf 15101272277) (lf 1153049062452035672) (lf 15101272277) (lf 15101272277)) (lf 1720439936224313406)) (node (node (lf 10671546515) (lf 7822284265248361283614) (lf 10671546515) (lf 10671546515)) (node (lf 12685058221) (lf 1062927584632881160) (lf 12685058221) (lf 12685058221)) (lf 876647) (lf 3342663)) (node (node (lf 1400995) (lf 1008905279020580916) (lf 1400995) (lf 1400995)) (node (lf 13490512007) (lf 1062926485121400844) (lf 13490512007) (lf 13490512007)) (lf 16175145189) (lf 13423370312)) (node (node (lf 91277957943850287122169894) (lf 138004547862536) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 794701) (lf 17180262432) (lf 794701) (lf 794701)) (lf 16443662515) (lf 7822131139562495524888))))) (node (node (node (node (node (lf 1138821) (lf 7379481339386699038744) (lf 1138821) (lf 1138821)) (node (lf 131404458745999) (lf 135250333057032) (lf 131404458745999) (lf 131404458745999)) (node (lf 925793) (lf 140749836845088) (lf 925793) (lf 925793)) (lf 68727329415221)) (node (node (lf 96217938911371) (lf 12080234548) (lf 96217938911371) (lf 96217938911371)) (node (lf 9076653869361651925158) (lf 108862053597232) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14564270233) (lf 1153056759033544792) (lf 14564270233) (lf 14564270233)) (lf 141304157569248)) (node (node (lf 6715326495144419672198) (lf 9298059819944828796958) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 4362592303) (lf 828743699054886920) (lf 4362592303) (lf 4362592303)) (lf 1876163) (lf 3391835)) (node (node (lf 88255274414894044026257412) (lf 8265006136212335362102) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 57729259987013) (lf 972854491231944716) (lf 57729259987013) (lf 57729259987013)) (lf 16040960235) (lf 639043))) (node (node (node (lf 1409359877) (lf 7822320290746845429784) (lf 1409359877) (lf 1409359877)) (node (lf 7583834161) (lf 738675560972320788) (lf 7583834161) (lf 7583834161)) (node (lf 134704738771141) (lf 140753058463776) (lf 134704738771141) (lf 134704738771141)) (lf 1135041812513849524)) (node (node (lf 3288440841) (lf 116561118134336) (lf 3288440841) (lf 3288440841)) (node (lf 106115288719541) (lf 1130531062167699512) (lf 106115288719541) (lf 106115288719541)) (lf 1827027) (lf 3424537)) (node (node (lf 48930482233353) (lf 8265006130714777223212) (lf 48930482233353) (lf 48930482233353)) (node (lf 96716463925156082222497824) (lf 129749620097032) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (lf 7315693637) (lf 3178861)) (node (node (lf 15503646887) (lf 1008911876090347584) (lf 15503646887) (lf 15503646887)) (node (lf 128106595147973) (lf 8707745986390446866446) (lf 128106595147973) (lf 128106595147973)) (lf 139104396091565) (lf 783720904101576748))) (node (node (node (lf 4764803079) (lf 109961766567966) (lf 4764803079) (lf 4764803079)) (node (lf 93091568007182266614972436) (lf 10402267168) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 14967054487) (lf 140753998102576) (lf 14967054487) (lf 14967054487)) (lf 7852597337)) (node (node (lf 10182981059645284720644) (lf 15033172046) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 11584834534455200006170) (lf 1130534361642156102) (lf 11584834534455200006170) (lf 11584834534455200006170)) (lf 15101305037) (lf 3457327)) (node (node (lf 1269907) (lf 819750794927980590) (lf 1269907) (lf 1269907)) (node (lf 680003) (lf 972878680487821320) (lf 680003) (lf 680003)) (lf 1892455) (lf 3391869)) (node (node (lf 11611234443) (lf 9298239993616737894484) (lf 11611234443) (lf 11611234443)) (node (lf 112713566560397) (lf 9002983966861419020308) (lf 112713566560397) (lf 112713566560397)) (lf 132507192090799) (lf 900827140072210486))) (node (node (node (lf 13624270987) (lf 131952938975276) (lf 13624270987) (lf 13624270987)) (node (lf 31339772796967) (lf 1130533259848810532) (lf 31339772796967) (lf 31339772796967)) (node (lf 1777753) (lf 1153040265016705092) (lf 1777753) (lf 1777753)) (lf 14020088509751603462204)) (node (node (lf 30238650343447) (lf 7084333437505344225310) (lf 30238650343447) (lf 30238650343447)) (node (lf 9224227824150015983770) (lf 1130538762775740532) (lf 9224227824150015983770) (lf 9224227824150015983770)) (lf 1843297) (lf 3506497)) (node (node (lf 53330676293663) (lf 7379517383576880857140) (lf 53330676293663) (lf 53330676293663)) (node (lf 117111747289221) (lf 1099008059235991560) (lf 117111747289221) (lf 117111747289221)) (lf 16040911047) (lf 10940039198)) (node (node (lf 1062952877763674276) (lf 101165472088072) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 7583948877) (lf 1153049058022850582) (lf 7583948877) (lf 7583948877)) (lf 7584161841) (lf 112160387203096)))) (node (node (node (node (lf 1138823) (lf 7084360455804573614104) (lf 1138823) (lf 1138823)) (node (lf 1071961176664260750) (lf 1130493675819008012) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1990867) (lf 1062957271447273504) (lf 1990867) (lf 1990867)) (lf 7852433461)) (node (node (lf 95667109314694) (lf 138550545711156) (lf 95667109314694) (lf 95667109314694)) (node (lf 9076653868811560468630) (lf 127553751547952) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 123709622395033) (lf 1153056760912593012) (lf 123709622395033) (lf 123709622395033)) (lf 1157563658807279808)) (node (node (lf 48929945346069) (lf 1080950779504345118) (lf 48929945346069) (lf 48929945346069)) (node (lf 4228309023) (lf 140747420631048) (lf 4228309023) (lf 4228309023)) (lf 1892547) (lf 3375457)) (node (node (lf 12148056197) (lf 9298059833138968330294) (lf 12148056197) (lf 12148056197)) (node (lf 4899528713) (lf 8707908114877520871436) (lf 4899528713) (lf 4899528713)) (lf 68726792478797) (lf 15033720928))) (node (node (node (lf 2483200005) (lf 954846689524039704) (lf 2483200005) (lf 2483200005)) (node (lf 12282405043) (lf 1130511268542185492) (lf 12282405043) (lf 12282405043)) (node (lf 121510330671253) (lf 972867685371478052) (lf 121510330671253) (lf 121510330671253)) (lf 974963)) (node (node (lf 401421) (lf 112163608428616) (lf 401421) (lf 401421)) (node (lf 106115288719513) (lf 1130538758749208632) (lf 106115288719513) (lf 106115288719513)) (lf 1728715) (lf 3440927)) (node (node (lf 84628054252200188107194376) (lf 8855337969871575646252) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 11806208975238511067168) (lf 1062939679260966920) (lf 11806208975238511067168) (lf 11806208975238511067168)) (lf 6778560549) (lf 3285391)) (node (node (lf 12416508069) (lf 8855446067257749012544) (lf 12416508069) (lf 12416508069)) (node (lf 118760746303684) (lf 1153003977911222292) (lf 118760746303684) (lf 118760746303684)) (lf 9298240007368016167116) (lf 819750800632234030))) (node (node (node (lf 4765048839) (lf 123155906297886) (lf 4765048839) (lf 4765048839)) (node (lf 103916265447589) (lf 138004682096672) (lf 103916265447589) (lf 103916265447589)) (node (lf 16577618119) (lf 9002983986652628320312) (lf 16577618119) (lf 16577618119)) (lf 1693418338862825528)) (node (node (lf 99516071190661) (lf 131955623329876) (lf 99516071190661) (lf 99516071190661)) (node (lf 1548443) (lf 1130531064315183192) (lf 1548443) (lf 1548443)) (lf 16980353229) (lf 3424565)) (node (node (lf 86441664369572614550798350) (lf 8265006131814288850990) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 1613893) (lf 1044942872669356040) (lf 1613893) (lf 1613893)) (lf 7047274535) (lf 3539325)) (node (node (lf 1417261) (lf 137998238859272) (lf 1417261) (lf 1417261)) (node (lf 130306960629901) (lf 1153056754470141972) (lf 130306960629901) (lf 130306960629901)) (lf 1080995317913796782) (lf 918844288233209928))) (node (node (node (lf 112711552835717) (lf 105564793733166) (lf 112711552835717) (lf 112711552835717)) (node (lf 65424767508503) (lf 1130538757407031332) (lf 65424767508503) (lf 65424767508503)) (node (lf 48933972287513) (lf 8560262136579375169606) (lf 48933972287513) (lf 48933972287513)) (lf 9445872513900345000124)) (node (node (lf 87421443301511) (lf 7822230222052832739358) (lf 87421443301511) (lf 87421443301511)) (node (lf 8389140541) (lf 76969035268104) (lf 8389140541) (lf 8389140541)) (lf 1153045214564942040) (lf 3195205)) (node (node (lf 6510092321) (lf 8265006135112823734324) (lf 6510092321) (lf 6510092321)) (node (lf 8412670170696942895236) (lf 140753998102536) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 15503777959) (lf 11677491246)) (node (node (lf 1062952877763625100) (lf 108862053597192) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 647241) (lf 1071946878649925664) (lf 647241) (lf 647241)) (lf 141303419347177) (lf 131951596797976)))) (node (node (node (node (lf 1204363) (lf 7379517368183718068248) (lf 1204363) (lf 1204363)) (node (lf 3288719405) (lf 1130531059214909452) (lf 3288719405) (lf 3288719405)) (node (lf 64327135043605) (lf 1044943972181000224) (lf 64327135043605) (lf 64327135043605)) (lf 139104664576181)) (node (node (lf 2214715405) (lf 12214452278) (lf 2214715405) (lf 2214715405)) (node (lf 3825655861) (lf 138004682096688) (lf 3825655861) (lf 3825655861)) (lf 778323) (lf 3547567)) (node (node (lf 48929945346057) (lf 7084333445201925619756) (lf 48929945346057) (lf 48929945346057)) (node (lf 516127) (lf 1062931982679457800) (lf 516127) (lf 516127)) (lf 1925283) (lf 3514795)) (node (node (lf 8412526040113556504708) (lf 1008906378532208694) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 7047028805) (lf 1071934784021987342) (lf 7047028805) (lf 7047028805)) (lf 110016824881924623630630988) (lf 16107044931))) (node (node (node (lf 11074117765) (lf 8265096191712208519192) (lf 11074117765) (lf 11074117765)) (node (lf 16308953267) (lf 137998775877654) (lf 16308953267) (lf 16308953267)) (node (lf 9003002018649834406036) (lf 1153049058962374692) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 16577781943)) (node (node (lf 401441) (lf 131954818023496) (lf 401441) (lf 401441)) (node (lf 12416622745) (lf 1044942876092203076) (lf 12416622745) (lf 12416622745)) (lf 9224371956932425629850) (lf 3309861)) (node (node (lf 101165338640532) (lf 954857684640317484) (lf 101165338640532) (lf 101165338640532)) (node (lf 1153027620231151800) (lf 107756703318024) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 15638241445) (lf 3375481)) (node (node (lf 12349391012) (lf 1135017065582280776) (lf 12349391012) (lf 12349391012)) (node (lf 127557845983428) (lf 1062930883167911956) (lf 127557845983428) (lf 127557845983428)) (lf 9298240007367613317292) (lf 900827139535339566))) (node (node (node (lf 11208417415) (lf 98967589650476) (lf 11208417415) (lf 11208417415)) (node (lf 134702322458773) (lf 1130494776941264932) (lf 134702322458773) (lf 134702322458773)) (node (lf 16577716375) (lf 1153049060304551992) (lf 16577716375) (lf 16577716375)) (lf 2072827)) (node (node (lf 810731505810817156) (lf 138554572243056) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 1564827) (lf 1130533264412213352) (lf 1564827) (lf 1564827)) (lf 794719) (lf 3359035)) (node (node (lf 999903581552459926) (lf 8855337970971087274030) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 97926681079912863791333380) (lf 1044943972181000200) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 7986798663) (lf 3441023)) (node (node (lf 59926672416805) (lf 137998775795720) (lf 59926672416805) (lf 59926672416805)) (node (lf 1062970472097464460) (lf 1062931982679539734) (lf 1062970472097464460) (lf 1062970472097464460)) (lf 1974385) (lf 1135023665269669972))) (node (node (node (lf 112161729912970) (lf 116559910174766) (lf 112161729912970) (lf 112161729912970)) (node (lf 93696104730989123407855638) (lf 1130511269750145062) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 6510288921) (lf 8707908156658962727000) (lf 6510288921) (lf 6510288921)) (lf 210014640652350)) (node (node (lf 10268893319) (lf 8264961087021922041886) (lf 10268893319) (lf 10268893319)) (node (lf 12953559221) (lf 78067473170440) (lf 12953559221) (lf 12953559221)) (lf 140752589668568) (lf 3162439)) (node (node (lf 417827) (lf 8265042163909842763828) (lf 417827) (lf 417827)) (node (lf 12027736542807803314182) (lf 76969035431948) (lf 12027736542807803314182) (lf 12027736542807803314182)) (lf 132506789404873) (lf 12886237248)) (node (node (lf 61026184060943) (lf 127553751547912) (lf 61026184060943) (lf 61026184060943)) (node (lf 7583932489) (lf 129749620228128) (lf 7583932489) (lf 7583932489)) (lf 140753663541480) (lf 7084261376612771282968)))) (node (node (node (node (lf 1597587) (lf 864774696573861912) (lf 1597587) (lf 1597587)) (node (lf 7583703087) (lf 1130493675953225742) (lf 7583703087) (lf 7583703087)) (node (lf 134704470319301) (lf 1071975465952673824) (lf 134704470319301) (lf 134704470319301)) (lf 139104664330421)) (node (node (lf 122889) (lf 138550679928886) (lf 122889) (lf 122889)) (node (lf 35737953542169) (lf 17181925424) (lf 35737953542169) (lf 35737953542169)) (lf 1810643) (lf 3293449)) (node (node (lf 31337759285257) (lf 810742496161595436) (lf 31337759285257) (lf 31337759285257)) (node (lf 12819292335) (lf 107756703186952) (lf 12819292335) (lf 12819292335)) (lf 7315726437) (lf 3342691)) (node (node (lf 12282355879) (lf 900825483825446976) (lf 12282355879) (lf 12282355879)) (node (lf 7047159881) (lf 972855590743572494) (lf 7047159881) (lf 7047159881)) (lf 139104127639725) (lf 86866653634590))) (node (node (node (lf 13221798021) (lf 95668115193886) (lf 13221798021) (lf 13221798021)) (node (lf 64325255864357) (lf 1130511268676403222) (lf 64325255864357) (lf 64325255864357)) (node (lf 14564352199) (lf 140749836845104) (lf 14564352199) (lf 14564352199)) (lf 7986913337)) (node (node (lf 7748434236364146507923) (lf 123158993305676) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 499763) (lf 1130538759554515012) (lf 499763) (lf 499763)) (lf 8389402717) (lf 3260711)) (node (node (lf 118759605084310) (lf 9298113870836938735660) (lf 118759605084310) (lf 118759605084310)) (node (lf 140750441906360) (lf 135247849455624) (lf 140750441906360) (lf 140750441906360)) (lf 16443547845) (lf 3539321)) (node (node (lf 15570763940) (lf 1080980466318344270) (lf 15570763940) (lf 15570763940)) (node (lf 1679437) (lf 1098959680723877908) (lf 1679437) (lf 1679437)) (lf 7584210991) (lf 954862087988478004))) (node (node (node (lf 9740205143286557491204) (lf 112161729380396) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 9002839869819446395028) (lf 1130511269615927332) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1108007568621060246) (lf 7969885260326791331908) (lf 1108007568621060246) (lf 1108007568621060246)) (lf 1711436585663037532)) (node (node (lf 954862087049461892) (lf 7527046288075924013086) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 2056371) (lf 140753058881640) (lf 2056371) (lf 2056371)) (lf 778271) (lf 3350935)) (node (node (lf 35736342749209) (lf 1080959575597367342) (lf 35736342749209) (lf 35736342749209)) (node (lf 125907840344261) (lf 1062968266563715080) (lf 125907840344261) (lf 125907840344261)) (lf 16577798375) (lf 10939990040)) (node (node (lf 103915460010125) (lf 91269867290632) (lf 103915460010125) (lf 103915460010125)) (node (lf 7449731087) (lf 8707745990788493377558) (lf 7449731087) (lf 7449731087)) (lf 7584210993) (lf 98966247473176))) (node (node (node (lf 3154370575) (lf 100067638165556) (lf 3154370575) (lf 3154370575)) (node (lf 135802102669479) (lf 140754334040102) (lf 135802102669479) (lf 135802102669479)) (node (lf 14564368585) (lf 8781713147352444665944) (lf 14564368585) (lf 14564368585)) (lf 141304224686305)) (node (node (lf 100615985488007) (lf 8265006123018195828766) (lf 100615985488007) (lf 100615985488007)) (node (lf 16980091061) (lf 1098956382188716040) (lf 16980091061) (lf 16980091061)) (lf 106994141370981130044981282) (lf 3391829)) (node (node (lf 1466531) (lf 8265096207105371308084) (lf 1466531) (lf 1466531)) (node (lf 1035937878814244998) (lf 1098955282677235724) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 15638241481) (lf 13690830915)) (node (node (lf 91277957943850287122169870) (lf 130852286480392) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 925773) (lf 972878680487821344) (lf 925773) (lf 925773)) (lf 16577880275) (lf 8264852997332330070040))))))
set_option maxRecDepth 524288 in
private def p21119 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x127c21e4d7d809e35f26f3c2f903c90dbe1a4836e9bc7372c1bb4dcd869200e46f14d7d9b9a372c074c1731af902e605c80e89bcb143c28880208d3f0d0c138869f1ba6372e6e586fa874f0d2c2988039074e378e1e6836c87970f2c1e384b69bc303e409f4ddf8e861c6c27f4ddd82e601146bec5591af9376e1a0802b06b137662f48d209ba30d246e8446388c616ba6ebc5fb0cd2188a6eac1730ab209c40ce4dd1807a37426e9c1730ab606726e8c3ab06dd07ce0f9819a9b9f0d0c2ad83769b9b0d0c34f4da38642368a3a0c005002a14fc213836e8def1bdc08a87410d36017a37cc6ef0df1372e38686c0888f111c22184b69b9335743904dc783ea066a253c5b108c7144c311446188c2129c2314d1f80b6347a6e2c4811b87102422f4cbf869232fa34fc55706ed0a36392805f0e1a1a7a145c28b05a60a32352c1730d4937060048005020d36fe0b9819b1ae6017a352c54f009a06721bfc72f0d49098e02a837e84bf098c165825e9b7b050c26b83170cf232840a64dbb898a36e627084f09b6f03cc272845e976736d45d9812117fd36d608f812b176936ce18484d91a9118ae05d80d68c4f131424484f08b6f18ac28286268b6716dc28185b29b63132433f84f49b5f183430789ac9b5b150c0cb4421884212da6d5c3f5118d36a603080709b4f17ec3124da589921a226d1c2610575368618f82849b3f11a43f54d9d80d622fa6cdc0610115366603080749b2f195c3454d958b5a1a1a3ffc3ff117d06b60bd856d035919c61a484c5098e0dc227cc6710ffd13de27c849d09ed1bae34285d08dbb1d7416386eb0db9364e13b8d918eae1b5639e86d48fff1fb40ae884e8fef36443ff816f02ca1fda3ffcd910ffe058c4114d9182ba05ac0b488fe9b1f079c0f781c700e50a0e31c828308b93636140845c867f0cfc6c5c16f02d61f8a6c4c4e309e1361e6c3816902c61f626c3c7e302ba21126c2c06100e5102e20586029b0701840464b73814602b405b8b729b0305f40e380209aff15742e54d7d84da06726bdc31b066935e6009851a9aef156c1bac34306e9320e64186490c8e3142641cc590c9a320a626c63f0c7a31326bac17b0ad2146a6b9c6bb0d35359e2b48d669ae31aec3904b7f815e02dc5bf4d6f8022005c0464d6d87460e344f84d6b838a08226b4c4190e961c0639e87009acf17ac2e545ff8a3619642ff84b69acb0eac2c14d63853a0a944c1418782e234340c34747860e0ca2349c7470d261c442754d618e961cee32886958d2a1cea1abc34106ad357e3598d5d8e821bda0c1c1710305356e450884702be1f922e7c2090b9d356617986609aaf15742c14d558682148c1cb83569aa70714032808a9aa302bc0528b709a9f187c3374d4d8176036203dc0f309ca056a03bc077000e01ea660c321198135266a484ea9a97050c18780e7029934de0a18313010a053a30dc3071a6d185630d86150a3535261968d478e2a1c5c3734157828a055a6a2c7ef02ba2142338c16b02ca1f6219fc7ed02d222a2070c4cf0ce1036e06d800901c10cf619f82c90679350e01e836a9a8319ec69fc7510e1d1a9e39e86a69a7b14d41b4442d8a4a060a20fc41f085a12da69dc23705cd34e611782869a6f0bbc1964d35869205e401f80209a67102425b4d318a760f241b44d2f838a0792351c7430d451cae3a0872a9a5b150c01f836c8de71c3437946b58e861ad2695c5611a511ae605d803b04ae0372348c6910d7101a60a480689a530d2c1bf4d278ace15bc1054d1f8696347a692cd0714411aae0c5802081a303443554d238b72083a690c5870b95347e2b7837e9a3b05ec0d64d1b8176041a068c7530e1d032e06580d10041346626584349a2f102421d473585f60cea394c7350e51345626383d29a27132417f8d118cae19c2377c7430ddd1b163a486c49a1f32a43884d0d8de61c3435b4d0b85f23392684c6ef0e861c8a683c14502920232682c60d05e6198a681c1c5041534062af858299ff140431c4cfd99fa191c3248bfe99fb30043258c1a9807300c610864d184933ee28685130b9533e628085030b9533de26d8cb099eb159431c4cf38ea21d12678c2f9066933be17c8ced85720cd264ec2b5193933ae150832884270a3c16d821299d305f40bf82e699cf338c1954ce5838a07aa671c3310cf532662de8c9899c3195c18085ad0ce5337e31e863b18353376028808c8d331a64368827699b733241954cd999920ca266bc2bb17e533560c482fd03c90566044815899a71b8c366c7490d993346037819303d9333e1178cca999b0bbc45c4ccb838a0bf41734cc999521b8a663c1690fc9331611582769987034c0a04cc1828a03c40ab4cbf8a7e0dba65ec6b30d771d0435d46e98cf2174e198832e8ba3174428585d28127020465140918122003c04946978d2e1ba265dc5bf0c6619da65cc5bd09b618cc33a40f5856203d409f4cb78cf61cce0ff87590d8f1ccc3634cb58b7e32ce26f867a996316f433d4caf81760082656c14502b132ae204843699531d243a34ca78dc232963a986aa994713740a185bd062e19ec0a78ca18eb61ac638b86b08ea31d4c3a84c9f8566327617b833499370bf40f34c998616136c33d8c97865a0cc63a887530dc10cbe19882bd065d32560a184d906120532649c3b907a1324614c8305065d) (ReplayFast.packedGroup 6 0x1b543574e91890a13da688c4c91a213a3e262848b1b711cfe34b873e9a2319fc6884e8d8cfe13da743c8a102ce22d273bc7451a091b3e12286cf0e96198a736c2b9027d080617c8e87040239dc19a831905aa0b4c2eb833d0d0e137c18b88930c6619e43ab86d51d12220c14b822b1cda09d42b8819903793a260c48e8b0cd2079a736c2f91d0e0cd418c889309be0c5c31986790eae1a5436a82d31cda194c32784670c0a3a2c74488829d17062412d4e89845609dc071813e9d0f0ae47364e8585f2392a741c40908b939de7368e3f1d0608047368e77055e0ad44498e7f11713a0e34088b69cef39dc45c4e818c1e194273bce7705f20cd418c88931cff137c7228755195222d425f8d05110539ee2e189889cef0be419a8319112622e417c833505a6137c7228755195239dc73d4e7d81a6181412e4e7b9166034c73cc18904b139de17c833505aa182c260865f0b1a39d60c481e6987b22dc15c8748840339b41008e3e8dd7138424284f284d718cc2338650840339b415c8685116e33c426f8317040239bc33d420184d616fc100426b99e221c2100ccf105f20cd418c875b0d621d6436384df062e224c03f821f02a2080413586eb187939ce33286610982181430688b3110639c6069825c9cdf16fc2de895292eb182c30689749cdb05743f24d118b4e3442735c60b1cd318cc7278e449ccf0a743198e450c1611c47274cc585220acc4418633198939962608d049cc702144584e618b7a22c24d9c0851365397e2718cc09cbb0c5c33c8e5b9942053a72cc5c30cf5395e3aa8e5599523412130c26105b6079a729c4c10c16198a728ccf30cc5393e3288e4d8d2a1d5a36dc6db0eb5106638084189c970c6c19d4e498636083a723c4db1c8b0c44721c6330cf138f62708e3c9c8313142794e3f85720cf271ec47d09e538ee34a874a9c7318b433c4e37877a12da71ac0e30c5a0a22719c19f04111a6e34d805e995f01446574e038ab6066a6f7c6290c4608bc6f7469b9c061a6a6f8c4e502ad14ae02a8df0882f105c2954dc984ca3722711c5431c4538c62728cac9c5f17f411c4e2d806a037a715c03906d536fe1d28dbe9c33149470c4e298a8600fc1b84e2786323272712c02b00bd388e01f836e9b8f111421f84b6985310a46a144478a92176c1ed844696d330a45b44cbf807a32fa296c5551b8d08fe11f852c80b301646954e218a5e0d5a296c52d0309162e1dc858a9c3f08bc1444e1d8ac2098a614c0b31851386e2f3838d0ae91bfe18c8c9e888f1bfc1ba44238846111a684c3571a1215d270cc02d03aa060a11ec031047a061270bc22f063e0a2270ac49d08bd384e17e8ce49c23034c65540bf81da02fa707c31b193d383635a87230ae9382e37a869103093826027855b1b8d381e1c583769aef15746bb4e0585f20cd416a81ea87b313940aa40498a9e01221eac3d509420f62701cd5d06ed38062ad804f03ea0f6c39e4dff8b5217ca212c54d0e461c843778d5d1aaa0fa41ba441d884a10726fec2af066937ee18c83369bf3073428d4df7863a0cea6fac3c11aa9373e12a84329acb0c6c19c40498092179c6b240cd819a02fa295c52b06b137266e4819c9b7f10a41b74db585920a3a6d9c4a909e935de2f685828df31be41bb4d7189c6055265fc431197d01a61dd806884270c7c1094d659ae233f26a7ccfd0a4600c439186ef06b107ce2a68374809301240f94cfd8a4615d2626cdcb1ba51cf639e8d76980714ec1b647538bce179461a47498d0a0cf23a1c4e319591cf637e86c303351cbe0278dce850715b4141471f808a36fa38ec1671b651c5e28f87428e2b33f4601469f809e1a7a386c63b189910b60b8842c8e1704946da47098cae353a1bcc5351ac9053e0a1814e830b05c40c2435386820d4a1aac34106a90d6e1a0835a82a3050c0a8414d828605320cdc17303350566191815886870d0c1bc46db8e2e1b6a36fc7170e291aa638b86a88d431b7c35046fb8e1a1bea367c73d0d9d1b663a486d88d971d2436547058ea61c12368c7530da108b6397822c89ff1c7c27f47078e3a13fa24dc70909351c16382849a8db71c2c24d46d98e0e126a163c6db058d1b2e36c82c6845b1b2c11644a78cd214e42534dbb88fa36ea6e9c04f1ba5098e1a582629b5b05e46d6440b8cb2102a6bbc04f1aed01ee0a2807a81c3195c0704d3789ba34da6a1c3491a8533c618d8cf09a630d246984d3d869234f205fc147017d180e32c8602877b0d341de4c9582ce32520cbc179032d0dae1a4836a86e30d241b8458b8cb6162a337c6570cdd08e60bf823882ab05140aa415b828a056a0a9c14502a519ce32b867286db0d241b6436986920da2696c3491a5933862678ce09be70b6c16a828683df102422d40eb81d600820f4c1e9059a07ba6f8c5671a51378e2c385ae9b470b4c1648da29b9b14ec6e64ccf863e333a361c6df0d8537261a18de28dff37242ba442f8e921bfa1bbc34306ed1086217842086b30d041ac419d82e606726f7c2ff05cd375e29c8dd69b8f05cc6e341f38a9e07ca2eec5230a9217742ba4ded89ca11923a1c5e30ae91cb61c08d28883b107425b471b8b0a171427f872d0e861c6a6f5c4cb086d37a618c82888e63171436186df0e61374629a84291ba11b5e3a986d7058d07ce0b981f2887b17ec31c44398872)) (q (ReplayFast.packedGroup 6 0x3434376437586ea0d2c54989c913f60524513c07903c606ea128c375069627244fd8149004600ac01480271526094429d83cd1b9a0dc403c83a503c6298c5358a2684a32974516853d03c6065c12881bc86eb272405a8375150d1bb61df83cd1aaa2a0a359c9fb039e078c2168a58884b05247834375808e27ec0a48f0713f605241ba807300e20efc1e681cf03c62a0c6aa8a590dea1a4421643758a9a00e401b8ee1150629642128077039e10b435986b71aba1bcc1ba83e906ad109601c8a831dc215341df83570dda10946ae8cfd07ea0dd26afc42d1abe0dd2784c1cf00f13c1e011802b00522a0c52c83cd03c601e2782c52306ad17362c385eb0b993c0e278868694d710c43238a6a9e0303e409d4eff945610545414cbd997a060a77ec2e1059e05240398077006e079a549c147029205ec02d802093f72a4c05a89fa9df7137c0a7409580aa025277ccca706553bde3bb875f02da1e3a77ac4df1d3e32846a54ef3856e06da778c5310bd2355a777c5ef14153bb60a28ee69dd727bc1c389ea9dd30e8c1cb89ea9dcf08044ec462b807a18aa772c04706ed3b8e2c38d7487670d241a583b29b9f051c25284b301b2373c06b427f84fe18e2770c5230a4a2a0c01f8a589bcb051c0a48de49dbf1a4427f4a11828a080452349c99392284405489e2939302d405789c88173136472640438086043405c40958292051404a4edd8b020ec276dc30906553836706842c8e13133417f87089ae705bc6b94ed9833e0ac40de45998b32168428d4ed7897e336c332410181fa04040104ed58b4a133c204847f06ba39ec2198c930c293b4e204847f08693b461a4834d07a13b3e30b861d0a353b0e26b8eaf1a7e13aa73ec1c3010639f274dc32109ca040c0ab4e8f8a1a14043144e87864203c40a94e8189ca03cc0aa4e7f89ca03cc0ab4e7d842e32de18a85c3196d39ee2bb837b075912a625784a908bd39360a780d181a213aa6b9c1651089356e1c18399168908660cf820c840308641008d5a937735cc0ce42018432211c1008e86928b15040cb4211856206940db420d84220b5410642019376086442382011289390e0cf828a92cf0a8414d89669be70c7c661c19f196337cc10549558cf239346584945914221744a2848512a932c61508e8092ab0bb418488b11d1a22dc1118cb10eba1a5c194829b1bc2224a4a2c8a10612251426f89550e8a1d4433c862d09c2121407c8cc309e1255645088b910ba0bb47298e8e928b21744498e9f114222e417687551952394c4598955128926ee15b89ba987b170c0ff49bb85622514423498f89c2121427849459106224c2428e9b115e131c6dc45f18c1a183c4dd42198402211c2f882191289263625f8d04928b217415c8945187a22dc760898d05ee220a4c6c2b91bfa0cd41698883116a3b1c45c889309b212fc72287551952394c3318e7d1165251661e8317116a39fc73784d905e2050c4a28957038637f436e898c928b39bc15c8ec11bfa0c5c26c82f10286251472186dd0eaa1d5c0e186cd0daa1a547618958928b263c4a284bf1a0a1d143a88e7b196539fe26c823b05720b2c16482fb117212fc18b8e7f1a0a224c3a287510cf218b47684e7385f61a0c19d4cc3893e117a10cc5f1108e080410c885c93130bdc15a833892ab122c66142199c7e3b4c4aa89890d061d5465482190b2a0bd415c833505a639ca10cce6f12b208647674e6f857235ea4c4ce6f055e137c6588e45131139be7698d7b1cde32ca380c7010e953b4e16582c905d20bec17b82b911721654441860d062e137c33087450ea219e4722862d11263b4607c828899670c5c6594ecf89be0c5c0e185bf0cf61d6436381ff010a26da4aac95505720bec2eb8e638d0e0cf24d9c3f11161255642e82b91af6398c4aa83130432070c26f85bf0cf61d6436389b303fd398e26c8d7b10e20c4c10c81c30b7e19ec3ac86c71cc607fa65ac31319693b1e17a88b89c970c6c64e4cc58986199236ec63304561b7433c45f18be2211c10083171d8e217466288b905f61a0c72588b11cde21c467b81c3043202143994cc59d8e0bd466287551952394c765cdbb116539ae3a88cc5996222c2415c2f7067117c645b884709be0804763868509ee1d2423382911d9612e426484c51d9e0a9c44985f1105639ac41345f185220c5c073885d117218cc17a85f119893b3e44180db0b6e1f9445c88b30c1a3b360618bcc9d97211c76386851d793b263288e4d0cf1348e03e8d229d8f1f940b088b49c7b131471e4ec5833e082a761c22b0622183414b86330486193c13a81810ae206640dc4ec18d020cf275fc2b50679390e26b8e429d7b138427a47018e02106a75dc1a91b413ae62d1859b0a353ade1858678840308044234dfd863237f22f8c6d30daa1b4465487570e6e199433b86530b1a16e42b885f09d6b0ab419a4eb38e1e3ac63a88eaf89ae3912756c6330ca134461808d109d57131c2784cb189ba0c5c6584e999d3222ba754c4c909e139e61178e789d4f158c2c14ea58b7e19ea751c189036d3a3e74788b299b333643314ea18e8a1d4474fc4df1c8938ee26086511c76198a74eccc90cc93a6e242830f1d3222dc27b867f09be18cc45c86790986395a74cc3e7116108060b182009d2f12bc1eb42018402228274ac19904e91b3e17986ce9d27) (q (ReplayFast.packedGroup 6 0x27fe26f89fe956f226c32e868b156d2a6e13789c281df3bec42740eb81de03aa51dc2ef14760cb24b1ca9b12c5355e03f8878858b06240dc41f9858a07e413a414f8626053a665c1470462332a545c089151535560c980cf04bd354e30584711c75354604089a69a7f0a6c44d4d25995a01844f54d218c460972686c84f09ba231a40dc2a50536206a4f1c4cb13c53316653832c939b16044e64c8386ba0f52627cca7029d2ade14d8c06953701fc48a4a93806a0362547c2db059a0b845354a8b810e0082354c6a90dcd2a1e26188be95070bf46658ce90466146a39ec4cb06ba1cf421943d380ce01841e94a7180720eda535cce91bf20b9a531c997010223da52ec309060a23da52cc0371b5128461838a1094771b8c516cca9047d28ae7498078944f35445bb8099172528866a98d9b19a928461828948940f02a45bb4a0384660b9a4ffc07f029d27de1738ce90392146a4edc2fd13b527ce4f9895d010223aa4f9c07f010624324f7cef91a9527ae0ab8cad00a2023a4f3c03906e1278e1ae83d089bb020426e814e9283089c110894093bf0d74246843893b7079c124c24905cd275617e821b044e258c0c486f493a3086c30d49cd833e06f24e1c69706551f562c085f28f870c240a7476586420b9a130c2fd0312098239ec4af07a11cd62c98cc48df306440df419585fa065437ac1c503cd1bce2e385c90a3502561c380948ddb0bbc76b4447871a111a35bc54d1c351a7e18a8ea48d37136c73e469189be39722e6c2fd1d1508b60bb822c882f137c20b44e9807a36fa259cc830c76190c3208c4e82b305140ac41e38a7a078a231c34b152500fe01f8dac88530c5c6528751085110d618e8e7e8853137c20b814d0c5a038c22f442589c6122c27941f789be1d143a78ca50ea21a5c0a78cb303ee186a20bc3170cf110560cf8da0864f0bb4110832684df137c6528751029a09bc33c43c989ae13aa1d5c3a90a3619641198cca8753068c2e48d02874f0a9419743a585aa0b240f342dd843a1d1a163c6810e690b0e271868509e909ee2758d3f0cf109e618f8e3284cf03c4190828484a30b6c1658e74847f0bbc729423d8b5a03820fdc305042a070c19382c704ce07ea0f1c03703c6065a0cdc3c5079212da04ac02b0a9a025434d41319aba3b9204ac54d0056148c23886f906b101e613d82c304f1016e0a381490dd9012611d85b68083001469440238262278c01180a51399008e098804900aa27bc01189f300a2275402989df0ab601044f189fb07163804703869f13fe1bf450386c30aca380c0f885cd14150126011813113e627244fd84ad094a05144ec84f109d2016c4f5839504020ebc1db834b028a27cc4f58395040213a40a381490b0201244f589f313c6272425284b3006a298c4e8843513fe10542ef89c280b7051c0a48349007201263c78020805f14bc11f4023805e0d2c09889fb1392278c02d838107520e944fb89eb0bce148c0248a93004600d401b89d113b601e45018539012a1c8c2ee857513fe152c2c38d750bf6281a04ac6ef0d6a35540c183bf039e01da024c3a513d60ea44fb89e30bce0e044ef854f009233f44e687210d7602540f8844b033601344ea405b805e04c411e89f71c3a04c44fd802f047a27dc22589d513c60b8416b82dd139a3bc44ff820f07be07dc695844900b6281c14783a713bd08f611e89c913f63734774423d82623bb2017c13113f60514017823d139237347758ee6847b08f409889f68483013c39e423f80661092017c23d026227ec0a489c9076200bc01c83cd144d01e620b82411c1500be4fb89ef0a9a05ec1c089fb028e05241d883490a7600e41e6802106e201e402080530852073c0f189cd13a2276c1ee802f1abd08f609889fb1dde04c43e183ab13c608f43b2855d04a108f609887c3075627ac4e4838113f606c40d9823d047e282c23f8dd6847f279c4ed80330a5e051c16782dd04b6280c11f86b70de60d6420b84131c5a274211ec1b302620eac4f589fb0362276c1c0853113ce1f54505866908c61bd43488183047a073c4e8842b1459118e019852f1c420d641df841308c51f564f38a070c7e280a3e1c9fb0a621f0c75387c313f614c46ab813113c604c44fd87d51391060e019852f03051f566e687648f8727ec2f7813114151d964f789ff13d6277c1c18e008d6716a403943a784e2251a098c0b502610dd60298d8284a334844fd4015802a35e2098c6b302622a1c1c7825106ea157c1d38de486eb094417082d7028a0dd404f8a2100a629741058090884b0d5c6868182874f2a6c04f8a2100a60144538869f147504c60988055013e2882098c34b0d662a4c538804504a227ec0a381491392008421283a702f22a0c52c852f07321f0c5458a11026228ec08b805f0d3a1bbc35a8e2103060efc784413182f206dc54584ad094a12cc3b28131086a3bfc52384f109d21f523b2ca8b094a373c7698a2b1dfe04843b24a1184a227ec4e483a715060e6450847c394e20b5c16e844908960ea454d828f147609c43e14a638ac2376252ecdd913f51cf62ad873c945b17bc253423d8a5e08f2128c9fb139209441c08dcd1dd209444e489fb070237341cc8ab684a3094405a8a8e8ddb05e401b802084a30944359c005016a0dd604f8d2484a309444e4837513f6052405a80710d66) (ReplayFast.packedGroup 6 0x3b9a4dcca6311fd09be110826e906f20dc23c8471137120de41b846d10513bae03b8d5116f13ba611088a89037206c4544ee7842235ee17b8d7a9dc303bc64e8211063603ba1bdc37b07693b5e0e98660935f024c46349419282249c11289ae9da7249c492893905de3aee18584db06560cc47224ea5904608844024e938b7201f41064e8b88fe1024744c35d1a311f2e3e589869cfb18cc04086909cf305f40bd820a8433067c10c4e6383523aec028820c84e73a4c1394e5b99660c5c26f8e5a9cb320144718ef5124938d60d1820c8407080c6d04e1b881211fc07fc4cb06ba10ca07dc0ff01f60082501c6591405381e16d81cb00e237e601a8df89bff18cc44d4dd9899634ca6ebc005011d367617f801f01c235445c04d8f803e21926a8cd9d10c934362fd8cff0c453246204843b086e11fc6e6493d8c0a187c3288471127930f6176832c9527137c18b8a9296e318cc6a94a93994a1d446eb4a1184b2150412e4765845e1d924eac2f51ca519f63ad867c89bb0c5c26e47ff899e1694339473b96e223aa368c751082d084643c801f042110be185832c83f30c343a886d103f21b5a0eec1c303b9106e01c8da884c3332419641ff862a020c61e41c9862a16fc0ff415b89ca040c0ad40bb892e10bc20d401f8176007c67081c90b4e1ffa128c227065d072600f80bb19c2062417e82611cc6386a00fcd510176007c2d386691152234c1138bfc803f0bf40c486f51cb2007c15482910176187c3028dd90fda233443c889b08e2086c64886330e761b9200fc0bb05fa062437a89d5047a35446ec868d0c3a185c30f818905fa094470d825903ce2a4c0be81c9003e3b3c0db85791aea37fa4eacdd91cb239e41548a111b1e2754469889b1a1a21e471a86e09b1f396473c82a90176062417e81e71b1e05f40e4800d1d9e15e40dd856d10f2226c10d8e069cf302ec73c87ff8ffe234a73cc18905fa094470d82591cc700d46c74e5d9b3600146c24e599aa222a2703c63317f51f2e3e588fe8aef15dc2f94de5816a2c726eccd5101df03bc454424d85b609340f34d5185fa02ec159833505660bf416982d51d120cf24edc65705fa276c0f384a504a619ca65dc30d1975328e1b88e290072079228ac50f0a2a172a4cdc6910c66266a19cc31d06712dc6049895c94c7137c18b822f050e27cc510c62d01c637923e5c6331aa21a4205dc7cb0566398c05d82d505fa06240f3833d107717bc0df40bb907602ec4544a1d862e137c6ec8cb2933723dc4cd899714c6328a05dc2b30175286e18b8e06817733c405d49f3845e0a1205dc0bb0f9720ec45440bb856602ea359c6b303c91f260ab80511959069e311825a834b18cc34840bb90760bf419a87cb0f92253c75181891cb208bc0d281a70b9a09640df85331d3623fc510807f15ee286c5c98a1d014e27cc1738b710a3600d42fd8d8101760a2272cc1891d460bf419a894f037e158c68e805300ae054c47f807f15ee02d45c94e3b8abe18e271cc949133623dc710c3131c4138d63a88cba9c0f07141048d0300fa16e47038efa9c670c7464f4e218b7e27fc703cca1196520ee192883a832b168c0ca4dcf81ce09da69fc4df1a9520ee137822711a609bc69f883b1b7f0c7c0e282fd03120aa40cf81e71a0617a40dc4d3f91aa34fc0e282fd01de1fb473a82ef0b1a16a454386650e9e1a5c44d830505320caa69fc26f1077086c43c4831907632644184d0d90360cba61fc2ef0cc51ee66cb8a5488c3071417f85a70ce6094c0f340ef81de35e407787b905220aac1858d3f08c11ee607787b9156e0c2c19686e1194a1d4461f822f1b7e34323dcc0ef0f712ade17688648f7321e4108c8650d36231a077c2b70422089c469821101de0bfc6e78ab70b4e086c17f8ce1031209440f38e0702fa07243dc8ecf0af206fa6d6ccf7118d084615b82110cef1a345fe421181de169c33b80cf01920bfc6d681890422079c3c98d809a7f1b843a88c3f913618cc33c84db118d19de07782ff1cf219dc0e280ef05fe062412f81e70cd234fc61f467781de0bfc0c4825904a2226c14d830b065e1b843a888791976234a128c5a704a107e60fc86769c3b034c12f4e1b831207a2077c0ef11a9382e1558f009c0f0714701c2ff1d1138063468c069bf3063c12c49df8c3e277a6e7c0e1156f0bfc0c485a71b1e09444e1c0cf04b11186193886481c31694070437d89b63962077c2b701dd09be3458bfc826b04d40ab426786121372063c9c30eb9031607b837d08c1000e0638003018903be13780ef05de0c2c55b822f063e373c1968221033e1054143826701c618b447184df1bcb105c6eccca10299373e18f86e1194a1d446e7884f09be375e20b8e350299373e37087511b7d2ade1378ab71af308844324ab786160bbc19686e10ea2226c72388c68433086410581cb011909be1378d79156d09be077826f0312067c0db4d239966348c77d426f8616071417e82ef0312079c2c685a90b36168c0118a870cca1d143a7869711360cac3c9878f04de0eac191884e956f03bc6d68a49156d36fe18f80f1118e0a2426d8e389b5b226c14d8bf29af3089c4694d5f8b52361255bca47199d03be43c80ef156d27ce32d81c905cd03be183821b05de0cb43708ca50ea2357c4f980ee9abf08bc19080f1051218b433b85c3118d)))) (q (q (ReplayFast.packedGroup 6 0x11a442640bf819202fa126c53504993cde29f837091cb01fc472414f80fe053a796c00f000a01c257bc56f0a35279e1e689e68da31b4479680b515ed2bee05280b515f5291e26b8eb684b70b4c164825a80eb005c004807493b3291c05a89d89e6705e47994f35897e22e2206c3fd080622ba066c40d01991d960a287649aab169c769424d80720dba0c9c2fd0326355412682589e6705f40f3442f85de10ba208c58d004502fe20880be9e633cc442d821b10a93cc6110821710dd3cbe69683691a8614fc12f45338a6614dc12d4aef8a6a0dba4d6c4bf097626b2126c2fd0499281e17f8ecf0ce509ee26b827a815f02bc056c0b3015a02dc57740af815e281a790cc4f1db53c1e15b80d31e0d08c60bc8f20819b08c406640bf846202fa796c0a50da13cae310825a9e5312fc25e88c29e4f05bc45049f785fa27da792c1670ecd3c8e25f84bb11a13c860bd81b69e3f14ec1b449e78a76279a627c2ed05de21a2368c6d11725034626c80d102992c6e0358848849f0c246274249849e0922576c44d02ad02be05780b515d9281e5038b1a80a7014402989f2858b0adc1624f1d99920cba78dc50d0a02188a0d3c17902fe069a779c0531de509861778261187d3bce0c48ef2834f146428481a699b708fc1778cda985f088410d88d8970f2e1c0ed8c2e9c9b11dc72648e5862602e230dc3070c3630f44724f1989ce1fda726c4691041348626c83091c9928465088d209e2f004400280de8853102421442458c0a091278ac5b712fe31124e2c5410c4925fe4bf89c5130125fe306897e9baf001c6eb4e77800e00140464499893239da789c8a902c6213a788c2ef05263994664874690570acc41549ff862a27fa787c4e51b85201618f880492ff182c4bf4dcf85d60bb4490449985e607e63a881f9093239122fdc43d0bf6092a2ffc56b0bfd34fe6e78d3e9c730ae47604dcf8d5e1b543198d0784560a546e7424581820912510c07d1a0d258e18f819f062e137c20a8a21050d245671c8963034a2452786ccf91bc508f6180823c9e1706bc0f24eed83163bb2784c5b919cd3c1e24681409e030c041734eff831a07a22c3c1e50b0e14f42d7408b8032004c0454efb802e00440474ef189263952777c29504ed271630789c48bfb17f43124eed80de0792300c601082208e2775c3311d3d26ae77589ab12dd3bae1508297130d3ba611b82869dc3067c18f8a1a848708ac1214ce7833e0c7c6814b898616339a5bccb79015e2fca57acaf5168202a45c44af5815e02d457a4eb597fa3a960528b9a9933089c64c4e958a22145c2e54e63802e00240394e59802e01ca193cca50ea20c9a55bc2f9156d381e30984c101861b3a33ac5b90ce938063438e849bff0bac6914def86323ad20fcc22b03f136b610d8bfc9b57030c4664d9d81862eea6bcc18b037d33b618e8cec9aa30c7417c833a83f318cc0fc4d238616208a674c63319d1341e071862d0b72084a674c311052e08ac0a184df082e1a4436e875700fa070436a8e95041132c66d588d2956f0c6c75a4a6b8c1e0912531c5610a3526e6165828893570a6c4b4415b8642056a4c4c5fb1d1e18e2163c31d058d25060cf8212927b0c7c0cf82ad127a1ac43ad8417196618b42dc8cb0927b0ab418b84df1b1e053403e80e3106309e416d841490470a84195481b83520822402cca50ea22a4c16d83268f4314dc0f446e586ca1512334c6cd04851946182832a864f0c5c691426f84561d543ab86cd0daa1a541228277021e1942125c5010c490866299862484230064005807281df1ffc346401f8496007c0778211054e0c9a108c01f04961bfc4548ab701de25047708e01054a20c2077c24b055209bc108824b063e0bfc32b801f0cd203bc3ff86170c3a27246748e9b033e0c7c11787a10de6398c10c40ef803e0844137824b01de19a44cd831f1aa23bac0cf8b771d4a3a6c15289b88cd30c7c11782ff0cae01dc3ff861f0c2e18747748e07000a37bc683827881df0844137899b01dd092e4c4801f14c6206c125894111520cbc19889aa84972624125826f05fe007c33487ff1aa22ddc6bc88a88cd326245318d9d14d6206c125826f003e181430f866904a6208c49e832f16ee2fdc5f486e503b61a544024d9d9312298c40d826f05fe007c77587ff115224f45f94a6b8496367413749ab861636b4469424b9312007c1258327928219da125c98914c6206c00f8eef00ee0844193832304de0bfc32b814519d21ffc2d286050c3e185c30e88230de624f46ff824b135629aa6ffca631312206c5f94a6381de2626159821104de0bfc193832306691b4604f8b1a864f2624776881b003e39645318a5d064e213c6ff86d10dc1298e77688a893370c6c163498981de09bc108831b13121a044cd49c1861633da4d5c5790be524f61108925127218cc40284db0e6e1d4475b4805924a2014319893c9047208c4d589a7130e11c472386331c9d1ba6182863309b61ba24d7c00501b11e8653187a086eb083c1ba820a9337213c4d789c10102266a777c01b001a01c2774ce0700e2052417349c3831e270a773c4df062e0532769c2ff0c3e13343394d8f862e3bea137c26f11a934661b380d51a3109be1378d8f0d163ba45fe426f84de0aa46c7801f04de0a447694d8f856609be7738d8f04de3b9c4544eed8566) (q (ReplayFast.packedGroup 6 0x154c56e8ad90c72067c2ea404781d206c40d78027154e011c04a85410a862b6c55c863f0c9600ac56e8acf089a3b9437b8a40812b03a40d881af004e2a9c02383730cb212ac2588095157200ac08f8adb0c7e2b7477286fd0d42017c141844d022a290208fc02b01d206c40d78aa70cb6196432b89c50c46062412b84131466047c02f869d0dde3d1c1aa8ad7077e16d204ac0e9036206bc55386590cae3d542b68f5f15b9009e07480271eaa15b404a86490c9a190c56a8f5d15cd025607480271eaa15b40d78aa3155d009e1c9854d01d206bc098802715022a8455681e3031e062404a824119f9025601587230dde3c141df80a7013a284c6cc8a22804f04c407481af004e02541298ad3051a04545218643089a2b9a146c393008e0a342eb8f5915d1094e02386590cae15040f1825704a6389434e86ef0c46104c1bb4253812a047c08a8a31144a11343218a3483c7196432b89c4804f04c455e8027021204ac08f8115156a28bc51f842b0d71009e0988abd150a0e4c2a680471dca1bf437d86a10e4a017c0548717004e285455d8a2f04ae078a098c0e9035e04c43248aa0826303a40d7839304a61c841c9854d0261094e2a68cfd0c9209062eb8a7481d303a44f080b514e503a61a787210d7603a419b89e50482094c502863b0c8e28244fa851504ca0a0435289d68a2b19642248cf513e23824500434f81d20cdc4f282410a9e196c25a82e50956128c0bc834f13da0d242a185e704a62814290863b0aea28242ff8d6c869f03a419b89e50482153c1a78a050c8e27d431d8a09141a14541c3844913e1145632c865719fa17742eb8a010d120ab467a434f84a603a219bc241066e0d3c1c98f5086ef148c1ce8dda869f0cdc35d87210482153c0748253069e3d541bb8521016a2a621bbc3a30aea179c2ed434f81d2094c19b86bb0e421af437782411e9e0e8c2a78575069e179c542434f8a9e15d401583ff1e090cde0748241016a153c022819d04ca19641298a990c76191c54e8a8d0c72112419b8a8884a7196432b8252866f148431d8a9d0aca111c54b42879a4a02ba129c25313890a162b38ac4848303a40da89f9026702d454840e9837a03a43db828505a212ac16c82df096205e429b8a63048215e42af857b050e0d3c22d8f59066e0ddc28a865905a2195c16f84810266284228acd63102e0a6c40e437792ce260c14b896a869f05e429b8a63095612c45608e23071e2b2c552845a848305e429b8a6301d21edc142865b0cb23d5428d824104db02d4544424185b20b7c136802b07120d3c143824105be0b641438d7d06ee160431987c686ef3d6453f424185c60b6454e8a7d0ab60ddc2c0851504162b940fa82410b7a1ef21bbc5830f8e0a7438f8aeb03ea17b4572434f84da0e2432c82d105b2195c31c844d01f209941a78a7902561d8c2c08ac314fd0d3e626872e84db196453b855b04da2afc31c844d04ca2acc6e98dcb1dc909b653b855b1bba1b0437d8047071e0dda074cf610f6e0a140bc89f90a6e298c4f880e91eaa0d3c4f640e993c2156c02789e505c60b6416f85790abe15741438a0904162804074826d03ea1b044a586fb0b7a0d0a1a7c34f14c627c44f0865b0cb2146c3d98a091b9211345594dc98ab6013c32c8dc90c711ece4f289e10cb60b6416f862d04da0a1c7b187c70f6616047ad4f63870627c2531c65b0cb20d2c5314f5d8a86196432b8f5c956319245024aab8c862822552c4270c7e2b22551c6570c762a9455684271e351ede3db8aa11eaa3d84553857914eb3d6455847b7837a27a47b18aa3071229d417182d902f214dc54087b70af215ec2ae820b155607d412089578b7a255a3dbca8114ea196c171865905b2146c7b2820b155607d412087b70b7a16043de4f658a2a17b455847b385c60b642dc81f5041618cc3d94f638cb619640bc834b1ec22a9c29b8a629ec315c40de4f5f8c7e191456d8acf1ebb109c3114f5b8b962802712c39d1c490a1616f82d9050a12ac25881bd1c763d6c2b0846495833d645668ac1071228327adc17905be0b6414281bd0a6e38ec32d86590a3612ac258834b08c93d6616882d90cae2b0e19a868895672acc4fa8ac307122ad2559cf5913da0e445594f59870a0e6c4f84e3b8cb238ea7abcaa30c922b22789cd731e25197e302858d0cbd2a9632186411549176e2ed8a890ace2a5a7aac65b0cb205e41a485430a353d4e3248ae29ea31b0437d872e848307d41204f4f8a46148455e4b8383ae2e0a7a6c53f195519f626f83151a6e170c358867c9e7f0c2c25f8f3e9e9711a425d83c88ca30a6c3284f4989c60c740ab4f478056149c1ac41878a5e061a146c02b0a9a0a3467e4b1382262c4a7a2c40307fa26c21adc4cb0865061e0c3835a935f00444d74f4381ce0c3c0684cab898a11f46554f41844630f279fc2ef079209ec388871919521a5c61f863f065539c611782ab1ce135866b08c3e9e7b0be46fe4b7385f61a04070459d89ce1a322c5c59d0b15208e17588228e031a3411e46139cca184c38049df81a6277a543cb73144d273615889cc812b011c04a46c9897e2a1a1bec31506f91096262842485c30b84011858d059e07aa0fdc6c903f51b7618886dc92ab0c2c4aa41f7860e07da6a0c4d71a8213aa79dcb4d072e2d7279cc2f50cc53c9679287768193) (ReplayFast.packedGroup 6 0xb440f3865b0cb229940eb83c10bca24ac49a87ad070617cc142851a80bf003425184b507a2009c17182d103ce196c32c85470a36017c53281d707821eb202fc39707821f32018c02b008e128c25a83d1004e0b8c16881e700be00c42a5854f072e0f0449581d714de03a452b405f8c0a009c17182d103ce00ac14884ab05b229940eb83c10bca24ac49a8383072a17cc32a8ac50b7214ac39b8cad0ea232cc46f4031872e178c29380490782009c32b85751a121c8c01886ef14520d4c12a84130b6d01262f185270066075c7064047804e195c5338ad70bce00cc2978397008e017c67e87230dde1ad409981850826012202fc54b0a9e2da40748a7a808f003456b80270cb619642a28ae3008e151c2a7851b02f629ea023c02714ce14bc0198cfd0e461bbc35a81330c1e0612015c1b30d4a196c17182d90056011c2b0852b0bda173a023c131004e0b8c16884ab05b2128c32b86b90416079c02f809514022b4457086bb074217943d48047125d025601385df016a27844ee89fd03ea075c48e87a7008d017e0138a8d14e6296c54b89e5152a155402283a10b0a14a402f8459153a02543198173033a1f1435e862f1bbd025632c86570552086404a405f804e296c0148045151a12ac258845f147a38ec08b82651376017a098c2e305b211241058131149202cc4f2413185be0b64225828f02620b9405b8a4485cb13fc17280b714a113fe22580b7146d0b960b882e5016a2802172c559009a09c40ce86c303ea1ec43d78a630c5e14742be84ff0b76252a098c2df05b20a3c0138a6914ae29bc51c81f50bbe09c43d7894b008f15f4531402b8d4a003435580270cb60b8c32c82d105b200ac2eb85ed0bde15e42be820b03ce146c023838f0fa21ea43da85c30d762a5a023c9e113ca280417289fc80571aac17182d90262082c023838f13c227940158a00808f0b8c16c820b008e28040598a4e808f011c4ab89528d77009c53481d715c11ae62f78f028d57292c05989f08d4b283405a8a9e8be317c44ba89788acf102423e8432869b274465389fe869300340f581e700c21aaa0a4c00d063e07141178ccf199605241708df90042014c40d4177968a0e345a4405b801a016c4e4400d801a1e4c0bb8566866f0df46508d3684db0aac70b417784da05da146c221187905de0bb828c803708bc549400d801a0d341a4801b0f120fd41f487811a2a0cdc03885a90f31143e25f850e8d430bac14f832a8d3b0bbc38e428d851a1e4a2edc3190bb519361538d388c93135c34f46438636340a31fc4691d8517fe17c8e6e8bc30be46f745db854e387a2bdc60b1e71159e3be83eb0f11155e349866482ef120c0bb452d85c614b22a9c2af19e115360b289fe869f0bdc1a7454385f233b22a0c5230066342229ec53d0a82323431f8c568a8318ec3248c5c8a7b316c6478643191514b601381e68a43009c17182d103cd145617787348a1f0bbc6a44507880e3d1227ecd47065513ee72a87108767169c37a435599923b6a1a7c2a71bf50d2e1778cd8862b0c546a0428d86aa1e620bbc28d069e05da146c34b06920ebc14683b302ed10ae1878d3e82ef05dc3be43dd863a38c21d6c31b1ad50b961ed858505c90dde1918e7e85cb154c172435983aa2e2a0bbc17706b1061e019818686b30d2c1a48359169a0e0c5aa435986960d241c7839918bd0d5e1918cac86ab0fc43c4434f86960d242c083ac866f131c76842e5809e07d4398852c851b143c283858282ef0e841a58349072a0e2c5a5417582ea05dc36542838ea20df213fc32302ad09b61a583491db9094e292857484832bec5cf8b3b01362fd20f1c61f1ce106c626284f0831f149435b413380660d62098c65b1afd012e02583dd03e503a632c856d04fd025631e8a98808f170c2df89b48057177c0fa83db12bd009e07480270702347c0f14027808e03a40138179005615040c7826c8057011c07481b102f2025409881e30ade063c7aa851d026617842ba87230dde00ac05a8a8483c7011c013826c805700ac6fa4131808e04c429e80b5152904c6098802701d206bc0bc8f57031f196c32c834b15ed04c601380e90362196c32c8179158a2b5c1a5856f031d0256023802701d206bc0d8865b0cb205e42a38f55012a04c45628ad70696063e29e851a826303a40d881af004e011c2a38f5502f20254098865b0cb215240c7853d0a360d2c1d88ac70fa617ac566418f9ea62aa2098c0270cb612d417284ab094605e409885e70a962a2454e8a95069614f42ff4131804e03a40d8865915222b1456b85df069614f47718ad8812b02542f285e11521025625a84a30b1a0f442a3865b0cb204c41e080950df2146c1a583b10f9d04c65508ab90c922af204ac4b5094616341e884fb09fa00ac1e083570de21ca42cb81330a9602545648aad15ce19342248ad2812b182c30684a3096225ec4b9847f0865011e01380e9035e06c432d865902f227e44f489f1069615bc098851a804f009c04a89ed008e03a40d889f90a9a06bc4f486590cae063c3248a05141a271431182571eb2104c4e985d71a9d063e07481b1004e27e40d789e902631504558411f8ad2196c1ee85d5040a273a04ac0e90362009c4fc81af13d23d542b68aaa808f03a40d8802713f20dcc6b64027871e03a40d880270cb6196402385470aae))) (q (ReplayFast.packedGroup 6 0x36e22e5c0371b0916d65fd80b51655166617a82231e3a19922b3c1c504f1147e240851e8acb0c64326426f898a159a0f1c2ff03c5060e16a818283f70a5c1374173832a05ca0c9c6e703f5033e06781928a9f059c690454185361ba2124c02704910c3e1878d0685c70adc4e1418385c6060a146c309051913f627e84ea8a371a146a841ed8ed607b4045876d0aaa087c3ca45178cae3c020f6c76b0a2e14440bd808b0c8615542e5408b8eee000e0098002808b0bac0228eda80e33a5461581791d2a2fbc00982c902fa146c18e831b0ad207940e78f33011607b41e68b97077e30440388405005d146e009868888f7123c27b4129825215a2208c21d0ba632d2009c0130f1e0fcc3c243b386020eca08ec11d0f1d0a3e18d8128823b05943b340718a9e1e8a00cc31f051d004e08e867f00e21324009801909ea138c2b2411d8f2a0fd43c2407180160064038811d00e5097e3b685bf0f2909662648d8883df3ac437041d78616336a0d3c1031e1d05fe154851a800705fc6dd830b0f36000c3af82a505de1e2c2da8d5302be18cc3b38e9b0ee505fe3cd80030ebe0c9477b85990f1d01163708ca50ea21772001c1a70ee601143198002808b069c28885190c71000e02281a70ee60a6c3cd830502120c940bf81791862104411d85410826120420480d318a2097c12c8bc30c0a0bf4001876b0d461c0c0f78db7097e3c9437681d7069507be209851100261e3c23d872d03dd15063cd85090a321e2c31185408823142428c86250ee2104462c40458f360bbc0d38773060a0a6c02280e301e61d9c2f2878f1b761e2c2f3cea1047d17961928f2509b20532022c79b034e1dcc2f3878f097e0adc3b885e508ce18cc02245e78bce121415b85e5834e1dcc14d879b0ee2104411586cf018204e20d3c2b10f363a6c3b380f9034e1dc42f2878f08220bbc0bd828b0c5a105c3aa8ca90cc6179e25c898e834f05ec0bf8179055627cc164825901a6069a2f2c4bf02ce0d5617782a106aa34122a0c60b18b114e624184f683ab07545be85390a822dd22f1c4bf187d177e23b8ec28bbb363c7498cb28bb311a412945d5995226322e7c4d908ee16ee25f84ea8b6b1e2c66d879a8b6311ac12945af8a2214240bd81790b0606ea2d6c4bf04c115263af85490f15166623b8f3e8b1f0c2c6718d228b170cac39f86528aeb12fc79c452f8bb219ea296c52f0c1a14b22b4c00b003201c40574565811a2a1a208c60d0f3504a60be817f05f23ccc20882e6823b16b41808f328237046c08e812702522c1a08dc565168e046c58445658e1604645e045578aae15940888119175515962ab8b0902162c522abc11d024e044c5814125824a04445ee41ed8a2e14240be8179042216bc0f6455585f2002c0be817900321acc79944298dc21384214454f80fe1eea2a5c30b1cca3324350454981861dc22a2c0e31dcd15060eb8b76849f093c19741d58a722fb40ea8bf68a73076c0ec8be88a5f1f0430787d68a5b182c3df452384563bba28fc61f1c21146e0cf8d3889ff101c1f98832896b101c1f9890e8957083c73c81f28947003c0028072888f0c74739414d9df20532216cc0517fe190460043d18612086c662814e878307342c543ab842a1d1a1a9c2ef1d3a0cb21a6c4d709761a4c73242e5886e18ac219412f825e1aa419542df82c60d32142c2ff0cdd0676185827a808b18341508d60805300a40228cbd0339003603080350019094e25d84ea83df13840f74231898e13d2006c00d195d086600689f683eb003450340fb801a03ea075c00d01d507ce0068a8a831f00345414183801a2a3a0b9c00d075505c60068eb8826700343794101801a0402065c00d019504c60068ed4823f00342cc40e9801a3b3a054c00d1b0102560068d7480bf003430a404b801a146a010c00d00410126694850b0779011e25f84d70aad00ce66388a08063130430940018062195c352800105a20b64019857d158500ce00680270cb61964118851b0ac606da018c001004e06fa000c031000202cc524403180022792015c91b01022362000c031008e00ac35280270092017c05480010ea6299453389dd14c20e8c497851f0d6e17cc39081bb1aba012c04a8a1e8003009c0198d6d0a4a06ec07487230e421ad46ae842d000200a44f8844703e6047c50040e98bce063c129863101d22b2a054c05f008e196c32b853b1b9a16c42da85eb026227e40548a168263003409885d7004e19646b687a9125a16640dd85470346094c48c87230b861ad470c8a188263009c099405f804e017c6e68131026727740548a0e8263075405a89ca80bf02d402f40958cb615a410285d480bf009c4ee81d713f901260158d1f0091011e01382e305a207946e6852c806300ac0188033816e2932018c6a5005600c402383970bce196c02480b50066359c5004033804e277401985230cb6195c2a485dd0a821c8c1df86ef0d6a04cc0c18185039e16d429c860f1409012601381ba808f02d44f640318056009c17184b505a2128c32b81e707a200c452f8ab9157605c429481d7008e24c449587ab0b1e06ec4f680e900522afc216854b0c5e3b7a023cab9074627b2018c4a3096a0f440158027008e00c42a2805f001a02542f180270cb619641e08397136201243e685f314da146c2b2863b14dd0256006802705c6) (q (ReplayFast.packedGroup 6 0x1bec25f840307e626da381c36506b51bf605480688df71024272828f08ca119c316827a8df3347c2958d028c07103c30146f781f209b21e6c0f707991bd623489a48de7169c67246f181ee04e231cc47708d220ba11ac2350a2d144e0c483b28a170ef4289850b0c711bbe2728323195a055c07e812e8ddb0fcc1fe89a08dd311a447e46d981ee39b20f5c1eb09ce3c4c27c81650db212d236dc0f90bb51b660b286d91c72214a36cc16505f237f44218eaf0eaa32a425f8d051082327416a86d9109216a473a46d982ca0fa442543cd81da0082186ceaf0c660a5c727424780aa00820f5c4e503d60c8c73f8cad02ae021c08084e7067e05ac3f482f9038a062c0f2806f07d21f9a0f5ce9b09ca07ac21a82f9063a055c64f833501c60a440b587dd0fc21f7c115830d0c66364c75741eb82de362c20388ab03d6121c36c41eb82de362c74d88911d5e1d543668e7f05aa0b2474080f3027204fc0608291056e22040dc822b115a169c0f581e7006a06046c283cd048d1b662018f26879b18143ff40dd8022001406e4019845e06ac00c401d9906278c00e8f2d07991b3e6a383c88d9711dc5ca46c3863e3b1224bc469092d1b062518d828d770bd426b85d88d73196469d46b78312326a141c28313a103fe07f87068d6701f40718d708ca711e42b986528d570dd478544ab864605142d482fd038a06547098a030a4201bc08e8ccb09551aa608b8bd882530bf409481890b361bd2331c29913dd12be25786628d472014387469f88ee12fc1a04693864207b403087428417047c105467b80fa0eb233ace5319e63aba32ac30b043a325c34f4611854a13f2303c30b05da0df410a8c968bb3394c68785d88b771b843878745065616ec32585e28bd718146f54331845e0aa44b1432d85de39141988650801b03fc26f831705d60cb437087510cf619e42a88ca51b1e16b42f5800d0c0e18441ef871a8c9b1ab43aa84171dce18b407185da80370c64153801a8c6319142da462b8a7e0da2312c2a71af516be31e866280070c74272800307b91666175865089f716542cc434189f613aa187c30f0daa0d02001c00302ad03fe07f879107e61e1a2b4c4450896055a1a0c757082d03fe1a084e101fe15a43bf877b04621a143cb83ed0f0d15a607f877b07c61e1a2aaccb307be363a1a0c3410ef1142634284f6868b132434184f2868313841a284c70aaa14242b4847d0f2e1e341a084f50cfe1e722b4ceab068b0d143bf45558f0e0fb4284401380ba004a1a0c46d0681117e270845e8a93187c670452f898e3622296c36d04dd0d166dd83448a331174288c56b04c5122e264848a8a1303fc3bd4345868a1e3407f846d0ef5125e3078c20891719fc27943458f1a13841a287971b620d043ce434587ce1e1a12cc4830ba6369427b40ff868a03fc241879d04b21e7c1fa8e8d0f49096607f848304b21e7207fc48301fe13146c4848a81ff03fc24b82ef068a1da43c68761047e39fc72f874f06461dd434b876f0536086c3a3449b8536336a07fc49702d20c2c07f8497054a336c3c640ff89c2125c0b4830b05de03fc24982a506561b843a88e451d6e18b46e1849b091503fe24b816906160bbc152832b0dc632a433186050812104c07f83e90f0d12be30286650b1a1cf224bc779092e1e1a24dc1030ee9125e1fa848b0f2e0b0c1f484c70efd122e1a287688833324c0254345868a13242e943cf854a336a1a9c2270986164c1a94349994a1ac4370875b1db6191475b434589060d241a284f70d0a1de21a2c79d068a0d1e26385d2868b137c0a18347068a1dfc3cb878709860f3a1a4c4df0f3a0d2420c84b90ba503fe3bf80ff0f1910660a18347068a1c1436c87450eaa30fc31e8416879f0c5c36d8cf686930d243ce43cd8776032a1a4cdbb0f1a050c26f834886830d041a3860b098235a411f434989820d041a383450c16106424d428f89ca3a0a014c2710051097e3028f38842311dc40f420b838a0b2c11a81e719ca00dc01041f58fce230c44288bd0a96228a018c46b1cca00c43a684970dbe16c20f9c29b053a0a5c40740d9806a396406c41ed89c603ec0ab41b9897e395c757417d863e0ab4661417b86321054721819f05b618b433a820a82f30c2c1778f3f097e0cac322864b1ca2291a0b9c01f12ed003637087510616135c29785ea8007000c0064149800605220b8c003069104ce0018a628263000c0fa40fb800603ea075c00301d504be00181f28253000c0b9411f800605c208ec0030265040600181008197000c06540e9800604c2045c003023d01c600180e880bf000c02f404b8006012a010c003004101360b08f42805f01346ea401d93c612bc744401382d204ba005c4df1cd1000e0bd81790006022c2b482f9039e3ccc0f68a4917fa04a41478333037217bc12f80708007004c0018509001605f400e851902f21ddc2b4862b05f215540e781e704220f3c1df83cd023a0ae415985af01ae18941c08c910a121464312800b003a035c0bc85490a5a2ef40178bc4823b000c3bb856905f205e40be81e70c5608441e785550a2214240bd81b9066a0c7408e85d30b0506c624581b08c2b08540e183070c2918ae0be81791bce15a2141c2830dc118561be85c30e65184e262848909dd17ae25f835288bf102423e845e8bcb133c33945d38906) (ReplayFast.packedGroup 6 0x1942381c3f1117519d617a86748dfb0a74178822b018629aa0bdc2ad02f517262e48e3480b713544884027804e016a379c2ef10a51bb6176883c8d471a8c27546ab82ca05ac3fa45cf8b9e1d12339c4770fb519b623b87e88c2311cc23b87f88b9f1d441be884a8b3f167c5c045ab88ee11cc403459f80d621522cdc47708e611a4413455b95da308a28fc46910150cce01e851e82470b9c199411b8236048a0f6c32103d905860b085ce82db05b438340cd85d60332133c16304cd156618086f282ff0c7c0bf4517856616da0c9c2ed03250536184814c87a3058c1e845078602169c33944ad897e12b2268c4bf09a1093e1528085042a093a268c2ef09f90ec61d88442895b0bbc221c4770c210fee1fd83e5119110f614f82eb17110ec6176891a875b0c1c10a8c3c8757270443d43758202055a1a1c2ed07550cee319881486670ccc4a88225122d0cce10f821712510b9e113821b0442247202dc1c500b50a1e2b0845a849320ec0f34239896631e2105c4d90bb108162df8314835f0c7421e40bf8c6a3ba2014c5590051014605f80511d0a06ba0f5c361076106be05f805105f20cec18e81eb17fa024475241a98ab60d0a0a4ceaf1031029639280b5014a2c02037c2b90379016e0d4820b00b60b9a028c0bf050e17fc05f8287156e052405f828709ce1bd4685806f038a0be40f3831b03d633c4377837500a21b4410281af13b209220d7c99b06360fcc50d866c80a31bd468581c506360dd417c81e70d0e33ec67c8ce113b633d431481af08120eb46b78d83047201540288517095a11920a4c0bf050e2adc0f58149066508e618d81c505f208e467d86ab0c85052614380bf0dda0c6c2218c9f1336139418d815701fa0f7404386ef02b2071417c84e7029205c40c583a90b36047c69783bd0cb2000c01c84b705ce1344717843908fe1032221c0bf07ba021c272831b02ae071417c84e70d0e195c103859f0b561024228844319460ebc283466d91da24440dc88f4840f071417c82068b3f19b42cf8e368deb16a46ca46ed804627242c68efc841708dc0d5820a8d9f183c4894601819605022e5c5310f411676207819a8a0b141467f45379d86251a143c28703d602fc17c8335063a0244368451f980632fc33945139a3a06f439681b6896306f40db85371aed10f617c84e507ba1f240ab80fd1bae02a60548170813b2e645fc809d16510cce1fe83f3105a242477a8990850f02fc19981eb050e1b420cacdc109460652143c09109ca0a1a103cd0b0b96079a0cace59020d063e02c845a82472ecc5828b1d02462c8a0c3c3f3080e23220a4c4b10c020b9a066c2f3115902fe0ca80bf02921b3c0f586ed0b522954066818f030d03363768195019a065405f81490d9e07ac27386ed0b52081c0c387b9031d081e05f86ed047a3c8c0a481eb1d360fcc4c286f51d8506560a484a8830f02441eb8b9a817f02fc2ce86cf09ce144c34540bf8d9e139c2ce82070b3a139c3458d97032a052436781eb0dda338430b861d0dfa121c05f851f018b0fcc37a40bf890e051405f80c5030e10f237ec1490df51bb60a486ec8df70fcc201899e832b1b3c2ce8195029207ac72683f3134a253425d84d71d8613ac4c2870f1d3632942a688fa8a3f02441eb8b948957133428f44a987e6101c4d443d787ae1ccc47d43d78102020c47343d581f20aac09f43bb81a63a2a181cdc11a9908662af843c840f355434541959aaa1c12062c321043102fe079870b095216a406283d7032a02fc17e807b0dfa0b54668419580da023a0c3c56b0abe0ed20a4c6cf03d6139c0a481871aaa1a3c2d487b906061a2c0c7cbfd14a606542fa85c70b9202940c7820717350c0e0a481870d1e03340f586cf09ce02446aa868b1d6905563108702819b139c0f586cf0f7216a42658d550812051427284ab096e0eec4f5830309ca0f5408080cd02aa008402a828f08fe1bea382c4e70d151a3e1f9875e830f052436787050a920efc20484130d9e08ec0f581cf09ce1a3c3948e1b06ba304c0c3847f1d12095c5f84761921608fc48847019d5e26520a4c3f30291118623488d085130a6c44f41498d9e0bf40f584e70ec21c3c3888ca519521d7c14487b9118a212c3a984bb047e15344658875099e08f434684611d86052444b42898ebe1d8438c86970e2232a436781eb028a1c0425588c510ea08fc10d88cb065e195c670861d0c2e0a44152829b0fd2225c079822f0642086414447018ebe1d843888ca909ce231411f870111951d9e74d88968ec7086c43d4131899e04c23b0c1eb1e9623123afc3fd11751d4e23488c48e9b0c2c27e46cf8e861cc40f583f3080e0ff444388c9117637fc37186cf195223144c680e911951b3e23484bb0d9d1d1e23484fc8e870fcc452473f88e6240a39ec4bf11591cd625d88a68e6701fc4a643d586ce01bc1ea473187e61cbe20188b08a3303cc27285191b6d1cb629b85828e530fcc201840713691c965d2809f16811c8601e81388dfb1bf403680208e3f0c2441145898b12019c1de41f38e4207cc38f472183e61c82391c2bb180d1c8615282a110191c7e40a82a312c91c6e6d789710c1625b238bc30b0e1e2a6c38c470b893e385237ec6fd0041005631b863500291c1e18586a0843308bc31b82188e0b101c1f983fd137900c606180308df7))))) (q (q (q (ReplayFast.packedGroup 6 0x1b6a130c3371191081610a805b00360f24102816500361a3c5b98261097e0cdc465426191ca093e1f9866c840b059410284e701221a1c03f8b9a840b1a3c10286f70e51081610288e5080e13fc2358548842b0f240b342118dfe23e20c9c7f310021aec3fe416787e6212a0aac3371175016e02d868e810b0cdc41a405b879235cc0aa805b00360c540288167010a064c06984811c15064e10884bc82cf0c4c26c824f02ce0fec69b84ac810b0c4c0c9808508ce135420484cb01a60eec21b86050a6e16ac130821508e624b22d5c473136d14de69b86ad194a0fac65486e1187e0eb449844d589aa34dc3a944d5989e0c4c26c8ca50dc20eb42dd8469127d064e0a184bf1196227c0c98868810b313c2a7871d010a085443044bd86261364791878f0a9e13ac10a80850e2224ec516893687f7329437083ad0ce5093e26c84bf0fe2232c1278868862b139c077820511ca084619b8752840b12ec19b88c482cf13642a784eb010a1c6434b83ad10c1055602d801b02aa08140b383bb0df5059e00d8167066e0842102c205135a11a447241558626139c0778205097611a40aa4205866e26920b3c73d0626055605c80851149016e0b3801b0792139c102884500b61fdc42983d702aa102406984811bd618142e78c3e82ab21342e7823e80b70c542048845040a05540698481077637ac302805107ae0c1c02d873f07f6085423988dc87f716b41f5890687af12fc429405b860e016c10a883c80b716b402d825e82ab132c2048845040a0fec233861102aa386c1ae86191cf60f5a1fdc30700a230bc26a4315840a0c5442243f188d2238218ac051185e186c3718ca907e61d82102cd73040a1694769825b0b4a3b4c1838051185e135c064825f8dda352212dc4bb109908162d28ed311fa1ba425d82051ae60c52102c5c311f5059e1e482050952059c42884a902ce096a102c01b04be081425483f10f2e235a1f8c4bd043a0fc4189846709b212b44658753097e098420480d30bd60fea25ec21d07e21a74465420584be006c25482050a6e12f22a4c337137d14de23b84690fde12ac467450f8976233a25ec8c90a1e021446084bd0a9d143e4648d37010a32942a786e109760eb4467854910cd0816347801b040a0fc43a984ab0cd908161f88205118a1bdc20088b0840b12ec10244d59096214c26a850e84bf0f2425a425b87e2212a091c2ed07a1006e435801b0792048c29b82f7097e20fc12f8dfd10da3a7c3aa8ca904b5097e41f82b505ee12fc2d580d310aa389c64e886d05a63a7c12e825f0ea916ae713887710aa19d44364537879214dc09184bf02f221ba091c01b024621f43b887a082470f240918537907e059c4374123803614dc091887c8a6f0f2441f887d10de006c255867700a2136427587190d2e0a3442a4123895611a443b402b96e61a3a00dc86b079200ac34787dd0f4220fc355812302c21c3c00d86ab024611dc25f83f30a6d048e5b9879280570f2409180510055147e17f80e080571a3c01584670b56147c20cc4cb06ba102470d8e7b02aa18641ebc08b083100ae01583d70f6a1e443c9869d897e1a723dac3f311d100ae34784e701de00ac28fc4770a3d00ae01583d70f2308843c843d787e62532015c4e701de3c640488b930056135c1eb82ed0616352433bc3f30976256a091c05109ce0f2478c81230ced092e286824a8f670bec67643c98792187a3d8c1911e5515ee41288210af6200a324c37d0c911ebe1f488a48f571a6c45243c987921eaa3d6c29d1d591eae71987428f53391444b46498c922322381c4af10e10fee1fd87028f4f233c1f888c48f4b11dc6cf47a3864a0a9439641dd85da08540ee43c987921e7a3d0c40707e6257a3cfc3f310e91e4e1f9896087930f2430fc3f3110d0f26028868f0f260f2430f8799043605bc183879b09ae3524176879d87e621823cdc3f30ea5187e17f861f13be1ffc39443c98f261a3c19284e701de086c0b7879907921c6434b83ad065e0a943ed479989761c261f988c4879305bc1f98639079103be17f861f01de1c223cbc4bf02f11e561f989988f270c94273868b02de36b2256c7e9095a232a3c8c3f312351e3e6278f231a9118062408600848708ac17886e30f1e1b34121478f8dc21b8c36b8ca91dad1e363c48f3a8f170b2c6da4789872a0e7c1d08b4e8f0f30745938121176d1e165da8ba9022e2c123c0c03d06d91dfe0848cd68efb1ffc30b861d0b4a04741e085f30af204c23b8c6811d7d0d0e178877106851dee4a788ff066e269a3b4c1fb0cf11a6615f86988cc70c140af86628def187c70d46b38c5a1bda32fc2ab045e03e420a44998526090a1d2c29709310b763b487e68387070c10a8cb683930a6c65d875d0d2e1d6436387570daa18cc16e82c1057e0724359827684b706241598c9f074a197c12d437589ca0dd23bcc4e11b611dde15687488eeb1f8426d832c8ee73c7c69e85f88ee307e437041939a6e021435881928edf3bac6ff40c7818e3ada3b6c2930fc11dae67d8cf50b691da61f487e88ebf066475147338b6a337c6108641184908d60e2831f04691cb640c829b103d1c9640287fa8e0f137c196425f9952097a382c477068116be15489f2845b0b6c166825c81ff08b407f417985de0c2c26b8f3f02f216ec3718751195216bc52341ef83de) (q (ReplayFast.packedGroup 6 0x1340388047017220f4176800907ae05e442940098012078c0f788428173013400480471c96211204ac4011365013602680b900e2025465286e11e42002432f80c5097e0a22062c0710172013404a8ca50e1e13642758c4f0691025600482b701a632540718481027501363a180090cbe01c4204848101920adc05c80d305ee0c6c6b2804d097212fc7948437113e18cc30c869100fa0252026c2f700e210240048481009a032415b80d301a20bd406287451e721994302858d1c3a097421c8deb032208cc696811d0fa90346004865f00e2120415b80b901a60344358875b01a9031600482b700e2034c06240d18a8a04ea062c31b05ee1d4465283270bba068c062404d817204c426c80d109d6002415b807101a6197c233804d0c6636f4071813c81a3002432f8eb30099032603880091e0e1ca2062c1830c3208b205cc009095601c602380710172096c00483f11d86197c46d40b980e2073403888630976002418b827b0d660852038c1d1008e01c412d80c50192011c00480b9108a0bb40ce81ef0c5a0702062c04700e2096c42880ff108a088c0648047042101c606880c505da01c4234817480e3034406282ed00e205d60f7817480e30344062830905da13640e884bb04a6153c27e870f00fa0a440388717100a0eec44a40c583a2002405c8735018902e617f82b5017103460688309001208344678f410dc21d4475784170d662262068c0d101fe229a068c4bb0012392c062c009018a0c5c13d8ec301a218b444880e304d9083625d846906120bb426c84eb0e3a153c27e80d10e32088c03e829101c61a5c4188651113907460e88f2300120834725817910b5083643481d1808e0744106421189ae0c2c12f41d184223c8c00482131c960bd426c81d10bb2229a0e8c4d909d61c4465482f50cca3ce43878ca502860c2438e854f09a232540e8807d01c61b5c19d826901dd084e26c84eb0e321a5c3878ca50012392c45682ed0a9e325403e80e30676194444f42119e4600242308e4b02f20312106c8530d7621320e6c46910c5064e27584070a1d04c625f886881ff392c00440ef8c16226206aceaf0f2902e63408d64808f0c8c73f800980a2002200ccd4104f602e451080d080131a3c0c38019001211cc023846708321f92023c7a5001300242738187008e035400c80ef0d1608ec1fd8c2300b6039423f84d909d61c3c65283171a8209ec7738d8f0b7218b4071807d0426347c60c83e1106a3cfc40f40ef8012139c0c3804701aa006407783fb054e08ec02d84d90d4503be27380d507f6039676187e08013002400c87d881ab2dcc07740478032011c07280090476016c0c984d909d61c4465480d50af6039426c84eb0e1e0c5c62784fd0e2e0a4440287e081cb12fc25d883881ab011c00c83fb00121f6426c84eb0e1e1d446528ee71b1e105c65980e30c5a176c1ef80d4808f061c11d836700b5006623b80e5003203fc79f8ef50476016c448831f10b608ec023805a8033039477a801901ca0c5c26c80ff030e08ec02d84e70262083407781cd184611fc25683eb1e69083625d8ef502eb0cc444c41319dea0c5c26c80b91a82110c03e85b9189e0bb41e085a510b208340d58130803303fc273801901de22b200cc0e5062e03fc0c3823b00b622b439a85a501a2350413d80e30b7218b41e08891003204c2072c0e501fe05d20e0c17f108505d60048f3f1089039607f800902ea139c077890107ae03920bac25b108a039618584d70dda110a026c3f31245011e25f84d909d61c3c3a884170c5e1c44654804d05ea3ce402386090b22039207fc4770dfe08ec02d831b042211ac26c84bf09d61c3c3a8841719661c44654804d0c5e225c42c85c105ea15d430480e58ea232940a18317064e3b9c6598417038203942a8817501fe1b5a235c6ff042212fc00485df1085084637f8211030e2dcc77a889e8423061c5b9800907ae11dc761821087cb3b0c44e43bf871e31ba107c49f1d2d08261f988ca839b03bc345409585ee17240e6808b0306082410785c7012a18840c886e483070b6c3d88182839b0bdc2f68e49041a0b6c0e685630a66012a1b3c2ff0ef90cee15488308013002418ac23b1c1e016a0acccf91aed035638787510e0212ec18a407185fe16943ff861d0c2e04741e0820d0be6158c0384069839601a2004c23b00b61a3c37780d506ce0024233846b0f490026273823b00b613941918cad0dde3a6c0ac808700120fec345855b0b6a0f940bc833a80131a3c11d805b09ce0bfc2d280ef0ffe187430b811d078201c425e80090b360d8473d436789fe03560c3847709ce08ec02d868f077e1bbc272832302ae01443458c230896306426a84cb01aa0d9c23f8d17182618143108619023a30ac26b8527097e13ac3888ca91e72178c42d452787060f6c4db44d59d363c8c26b84eb0e1e1d441f987a8877f08ec02d84e5064632b404381590dde11dc004c68f05fe1ffc11d805b0c3a185c08e83c100e2151c27380ef0b4a19742eb8009077e07c425e8c1d183e161426a85970e4e1cac1f985c489ab149c2948c0b1a6a2faa25ec577092111ae2048d1887f712fc3f843e587e620d21ddc3e5062b225c3a98ec2842b216431f8862840b20f4429884d0cea210a02dc21502ca081400d821500b613640a786b10eb60df420b87a90c5a) (ReplayFast.packedGroup 6 0x2478a40c980121dea05cc009003a1dbc4a440958d162dbc0588c46810b0c14179832906961254121405b843a0722028c29703f1011e004899707d2264a018c0091961006e0048d568033269c004c175001100362dc817c801305bc0b5800d00a20022006c61f001a05d4127400d801a12fc26b8340801b0824006868f030e03a4398400d80323c8c26b84eb0e2232a40068ec301fd003626b8019001a006c3f5869f11a1006e00c8f23001a00c426b84eb0e261a9c3878751069a1fc402388ac801b3c8c00d800d00b60c2c7848d4080b7003400d805b0aa6229a02dc00d00360d342a988ac803300640ba805b05d602143cc8130810b0a7c3b6405b89ae1a3c00c805b09761cd444c8b730622143c0c9870f00e31d4467b88c480b71a3c00c817509ae0144275870f0ea2039402d8b7300e222644678cb9118901c63478b73003205d406d8051042a0f9406182251761016e27587110d9a229c42d86fd1121006600c8799006100660ba84d70d1e006425d87350fd62dcc0c9870f0e261d44353805a8033135c34784eb0e1e1c4c3a886a700322dcc064805b89ae006c023893d02f6040c42640478186135c00d82a3025a038c0bd401980363a6c4228317003100c618582eb003606740988d410c5a0a442dc8df280573a2c1228e1a8033067c00c4027838a0c7c35c811d038a0c7c35c8d030356009c08f81e68037006c01880848037006c015805b0f41006e042868f00b6006c1e484d700e20bac14f830b02da1b8c3738ca90dbe16c443b804710fa12fc268846708ea1c0a023c05b010a006c1e4807102da135c37386df0b6221dc3708751008e02e2042c05b02ea1f72038c86f00b701c4042805b005600c600d83f300620f22038c05b010a135c00d83c900e20bac14f8b890b860252018c031119502560f7876680e301c404a868f09ae11dc275873d01d21bea038c4d7012a16c445380711189025638787190ea21a5c1be816d1149016e04285d1012a11dc02d88c90b860fac60f847f116d016e2df805a812b021426b86490eb61b7c2d887a6810b006c1e48175010a03441be8e9b02910216042801b02ea0254064c17509fd025616387f0810b006c1e4808502ea135c17587e90b86163a042c1750fc501c62e1843c80b7060c04a401b8036059a018c4bf09ae1c1200dc79f00b601442a68ca50e1e1ab46548091001a00c400d833700e205842a6800d0d5a32a419b8071080601fc0aa847f0d9501c6408898d010900c600d81790062011e34780e9080621c2018c17900a200ac0048313066e153465286e101920eb4091401b808e01c41f9870900360144006896100621f72038c0471e461e6c038404782f21a3c0288b73008e19dc0c84047801a13642a683f3194a1c3c31c807104a6011a0c8c00d062e13641f98809076225320c1c47f183d05e625a817910f6024c43a81799c4206441f9807f02f205d40c180910e5211fc5ca41919c420fcc0388175030711dc4194179897626fa0bac051001905be1f987e882cb030c453415592b20cdc4db41538c66224a0a3c5570f0904ee150834281ab054c46940d385d6126203dc59b106d01360a38234803b006c4a1400d8f3a1a3c0268731030e01ec17a848d097e12bc3a2800d003a168432e80d50012059470d85fd0ea2136406984170f5203e431682af1bd101ee09d8209030e003406a816513360ff403d413b830e00345b98208809b04ec026886280e30594472404d809a01c409d800d0012215c4348e650e8a1d4474f841710b218b415783191bfa03e44dc404d8276055400682fb001a04ec0e6860f061a01320aac00910ad01c6038883d02771c240ba816f02760bc40aa818309b205e20c1c487001a01c40c1820482ab05bc0ba813b090e00242db807102aa125a09dc071001204ec0c882f5041621020c8c009111d060e1578de082f305942ec4175830e05d42348165001a2dcc03b8681097623944cd859f10e505d60b78187001a2dcc03b868100e22c6c2348487171905be038816f08060804763884709b2176445c416f801a100c0b78b73081905be20388b682ab0594429415382ca214209ec13d170e07645c1413d98660d64621413b82ca2102098c4d70e99048e411891e81ff227c7328898801b1a3c3a1879d09ae061c0388d7300120bb406a8221051a0f4437386b10dbe099c4438783001a232c2d280ff003a1cba07fc8c50ea6094a06ac07102cd034e65287510aa9032e19b88b080f7055443940718d1e01c4740807b0902102427280f308ba132c28c8055011e0d741e9407b8902102427280f308ba0c8c03d851900aa021c065405f8902102427280f308ba37142b581450cae37641dc805f1c360d6c28c819b02a60b242f2401d891a0072065c0cb1d1103462ea875480e301c40688377086a0322068c37706160342038c37710ee218c03888c50c0e10d445340d1879201c417584d709760a843a340c990b61eac43740718d1e1c2421a80c908d239fc1648e9b0012034c03880d50372034206ac7ff0c0a0c32064c3770191034e0b7888081a305bc45640c989520f2418580b90eba1a5c17382eb19d502e632483ab10e9002618a80b91b160022062c30b19ee212a05cc00904760c546b98377079101c60b7889080b708ec02d404d9bde2162023c86302461cd2004c23b00b6))) (q (ReplayFast.packedGroup 6 0x76442d815f061203dc27082a519b6122c43441e38fb607860ec885b02be0c2407b84e11c7a36c443183cf10d1076607b86851c7a03dc34281d90fb611ec42e81e110d22dcc42f83e310c1078643180f70d0a11ec42e846d03c20ad43a441e190c6182c32e80f70b6e121464241d981ee1a1408481e110d2137c0ec41e18ef203da0ecc8630fb619743058e6703b1077e27086850461076642c834f10ae036c2db8ecc83871a2c2db81d1185902360ec817c80df05d4037829b01a101be0ba81d900de0a840c8833f003d01be0ba806f054205b2037c22f02ea0a44018801f1e2603c46608e87082a134c03e806f030603540e180f68033026c04680fb0d360062064cf13019107661528174839b07240e6832a801300246d54173801205ca0e8c00912fd073600489aa803f002400f41c9801229720e3c00911d507060048968837b00244c541b98012261a0dac009133906b600489048357002442741a3801223da0cec00911e1064e004892083230024409418d801225ba0c3c009130105f600487ec82f3002441441558012249209bc00911c5047e0048938823b002449940fb8012249a07bc00910c903ae00488b481d3002445f40d78012233206ac009118d02b60048996811b00244a7405f8012243202ac00912f9008e2828d00802b339c011801500be015417c8689165a02d45fe40558046339c00a805f05f202342ae85cb00aa07a40da8583033e0b2c6d0810304b203e43fb408d8046339c00a805f05f2023476c833f04b200ca046c015011a23041f188c8811b0fdc1f688ba806f0fe41f488b0802b0c7c01182e1038a339c04e811d0d7200540f085e9033e06ea00ac31f00460b840e28ce7013a047435c82f90752012c11b8cd50ace067c0f4818b002a005c043808d05620b7406b80ad0c6a00dc3018dbb0b6d00de789868b006d02b62c480ac817f04345dd40ad8c6a08dc05685b70c0502b611b878b0846102a046c31f19ce008c04e811d033e02fa00ac02303d2062c673809d023a08dc2b3819f002a06d40568da0802b008c0f4818b063e0b840e28ce7013a047435c82f90b8e159c0cf85f90d1607b4056808d002a1e2a056c0fb19b902762d18efe812b2cb43548c22806f2cb45dd81211845008e2b38ce700460be417e81df033e06ec0db8037012a0ac41488571013a230c1ff88d6813b002405682dd05a20b3c2c4860d013a035446088d3098605a41aa854b10a2233c27184c51a6503562c980cf87ea22ea056c88507fe223204ec2e90cc21d2c34a864f0c5a1e2c08186c0812b22ac1ff88a2806f008c0ef819f03761604013c02711620fa4457402787f20fbc45d40238ace01840e280950046079c01b8072804716342d18023004d02566738567033e07142518e631b0a05c40c58de30a6206ea02fc1c50b0e339202ac5311bc5012e32c865b009501460048011013605b474d80d106ee01542c685a70b5201b406686c90c1a199c3a287511c8e01444ae40559d02033c1bb8efb00aa003c05482c91cfd015600880cf1d02026c1bb8efb1d3603ac0108055012a0c040568d8519c202740f3818d00be2624314840f1bd9027616a8e7e812b0344319816d0d1601b404a860d0a0a369c04e8c4481a3002444d40cf8012062c04d80111cfe03cc16482d503ca079c01a81390b4e1204345897f0b6e034404ec0b116d9026e004801102f2007a037c06f02f607140e38efb1de60082037c2fd056e35e406782e30af208cc08f406d80122352031c00911a5004615c8cef1c7e0b4c16a80110312380c64d883b0d0d004600485ff1e7a0ae42a1806f00222454004873b0012087c5f98e2111ee0a5c47840118a8633bc2ff806f1c7e1a1c0c880d50306087c16c82d70572004472e8e6300da121c0a0813f048200d406f83cd0812133403184b70136115c322809c81372e7404d8b3480db1014100401199de0b542ff8f3d05720be4776806d19c200441e68601027e3a3c2438512813b0be42a18cef0bfe0b54037819101aa060c10f809d167e3bb404d80111b362e8a04ec0d50306087c72e80a3174501be2ff8543030e150c04e8f3d0bfe0ae476080e91af200440be8d9b00120ae403781ad029212044bf80a181420552074ccef05aa17fc71f82b90a860be42f78e0503ce062c0088d9b01d102762a18cef0bfe38fc15c82d505f202742f78e0503ce062c0088d9b0da1027600485431e7a17fc15c8ec102fa06446bc80111b3601bc04e81ad12fe16d42408cde80230ae400880f70db204dc24080de832317fc2a1818781222a1a0bec54319de17fc71f82b91d8216dc24086d905f20b5412489c50a1a05f4048858104820504368843104020e2c694839507422d2a0c1c00910f105f615c8ec10b6e0be479e8e3f0bfe33bc16a8249138a143424086d91a3a06f20bcc00905fa05e416982e305aa3c4c7408cb102f71adc6af8cd482f333bc73f8f1282eb0024454416f87ce21820b6c009111505ae26f87c282cf058c0b388ef0c1623ca0b3c60d0d9d055659e8ba1013602720a4c14902a90586318842c82ab08e42598c530c8a32220a4c6050e1a12cc63d864b18a904c600487ca825b1e343c483a30732318a091c0091b9d03fe59480b517f1028605880a115fd03a605180b3016e2be2072c00902c601144be8e7d12d101160b1804481a3) (q (ReplayFast.packedGroup 6 0x3440b6806b062e1dbc1158297082e1a440ba875700fe1b540c18275063633a40cc82f11436004a041c68508f501f6117888c808f121409c401d84ce035200cc01d003205f200dc16d05d605d200cc06d00c6006400d8377008d01ae31980d080bf136c06a404796e6011c0ba809b00be0bac0b6405f80de0354068813b1d75011e0c1804581aa1a6c009401b80c601b400c8b7300d6007c2d2801b015a01f473b805f008a08f402340458c0a39dc6b7806f003e19ac0988047076602a40c081a10122020c02281a2812303940ce408381a6334c2cc40479b5225140ea8155008e064a02fc01f099e2dcc3ff850705d204c40e686e1194a05ac0d1813700be08842a0404781f61dbc09b401b80c601b400c8b7300d6007c048801b172604c410d80b9038d006e00d81c70106017a00cc06300da00640358e39023e011c2ac811d02ea08840094047808e032208fc06300da128c00c8d83015b1b44035ce391e25006603680630f66006411d806b015a0ddc09d40ad8f6605d2035c17500de03441758ebb01a9011e06a80470a82086c0c140198032007c0b640199c7205b40358377003101ae0378051056e05fc03b822100d62e1200ec01d015a05d4084833f003e047c0e0854100a9047e084833f003e0a7c3bf401d80da02b400e8063023e05d410d81230356060c0c586ee82470ecc0c1411f82120cfc00f81b503720a540ba801f0442048c75d811e837306341108192836b06e41108154823b01dc5bb820b00d604720c3c4e506ad02b60368063003a0b1c0d5401d8212018c0a580ad030e13e44cd801f16e6011c2158633003a19f402a4187836a057400f842b030d02b610280ad037204240a587f7003e070414f8722815b052c08482030fee08140dc81c9003e070435086e1194a099c05642058212052c3fb8ef48407018c340806c83f30b6c10141ef83f207bc1028b54837f06fc75381b6846f349c69442358c1a183c468423382222c2a118c0db083a3902117c60d0c1e271a116c65d1c0101ae03580e88427084c2964223823204445d74215961e042c58c416582ca2202109c26f007a32aa108c8b91142152c459420d8c6606f2105c06b0025016e438805b116d04ee0b6818301a200c4028813b02fd08262eb8030821b2f9c5b2810d179508160fc838d16b907e60f7839f07162d5a0f7c3a307420efa0f6c84b02be22920a3cdbb0ba60dba095cbd7164e04345db410f8aae043a090c12b17a9043e0a3810f021a04845ea410f9646043c58841e985021cca0f3c4a11b650796385898e829b11c40a641d9911a030c46740c78616031a0d3c687105505be27b8da509e10566229850b096d053614e81d88027056407b8013029a20f4271817f10b60d1443482f31e92038c0b787db0c1a3a6c42c83110c66148c0fd86791de21b4a0bfc17f10ce05640b787db05d605a464c886082ff0c2c0b787db0026056407b814d107a138c2458eab10d2217c2618d050e9e1a5c0b486a082df004c0ac80f7029a20f42718e5f10b20ddc42a816f10d23aac42f84c3074905be0a6883d086a216c1bb885501ee397c42c83110026138c245805b10cd004e07b816f02b2079443180c3034e119c0a6883d01ee3a6c241885910ba0c4414b817f10b60bac00941e59b7603da0d3c0f71c7a056411d814d107a03dc4318e9b090a21643ed80db0c66183c0618bcf13122f320b7c4850fb505660d3886910c2136c0ac885b029a20f40b78f311d360ddc42c87db02d20cb20b7c1a710d203dc6dd816e834f21840d380f70cfe0fd4433416f90c613040b741e38c1613046b041e1899213d20d3c15910b6215c07b814d107a138c43084db034e05a43ed8e5f084a2164431829b0c663adc3aa875719521a5411f886909920bfc33784f30c0a09aa0d3c86109b6056442d830b029a20f407b81e110d2313c19688591cbe1f6c152832b19b61b8443187511d6e18b423e81a683c321841fa886710ae147c1f4885e82df056442d830b029a20f4305834b05363a6c42c415990ae053441e80f709c610d43ed816f10ba07844318e3d08fa1a140ac41e1829a20f474d8859086a1f6c18e817f1055076631983110c161eb46a986990e6d05fe07b868310d2399c26d886082df053441e80f709c6120c755885f02fe1a140b7417f8a7203da0b7c16f10cd053607b814d1b76218a0a6c0f702fe0784433867f10d2076442d814d0fb6179c11f88590e8a03e43a88485131e105c316870a83c307840a687db01ee131c4c7417f81ee053474887da829b03dc0bf8483029a216c0ec80f710ce138475581e182de217a0bfc14d10b60764433817f10b9056623c815882ff0fb4430415990ce21742b980f7068a3aac43485b310be164c63b8c8110c216f40ac8c7e829b057c152814d10ae3bd442c817f10ce1044198885482ff057c152830901ee078c0f0847d0cfe218c66d8868829b137c14f82eb02be0c2407b86a10cc605345c486e110b2038c2dc8ca50ea2363c20b807d0c5a117c431817f0a9621a433f88670caa250442a417f8826057c084817f10ae036c6ce417f83ca18cc42c815f0c5a0a940f08867082205fc42a41e581ee0c240af82a519b621a4264847109be25547648605050a215a0f1c1e510c6076442d815f061203dc15281e3189e10a419541e3821203dc33f81e283cb) (ReplayFast.packedGroup 6 0xfc0c382bb0ad201540a28129083602ba02ac05500be310405a8b4a80bf02441cc80b7164101561c1838f163e02dc047403f8a5e002201dc4e3026a3622004c5d7003219740c3808907020c8c02f8d2b1a3e1be4131856b00d210d4004801f00d60152004c501049600240dd84cb0812065c01f803b087501a619180690071017e01c832300be01a60348e7f057501a600f80a1067d017e2eb801900720acc14884350cba0e0400484cb07021974004806908ce017c306816c80bf034402f8e6880730c8c73f803900f6131c16181f300e6021c046872d0fe21dd43f1408d854a0232043c08702d2023614e8890810f1f8414d87e280f702346bd80d1052e0a740c8406988121394147845b0bf60b92004c07b092216dc06d81d100122f1a01cc18701120e0401c80bb0a5634ac03485f6807302bc043832300720dd2034c08907020c8c034852b046e17cc27282cd0b4a055c19a844b1d561a2a034c06902ed02ee6ad8b43071e3122039c2ff00e5023e59c8383166d01ce33f80e080cb0ed40f7802080a7197403f8053003e1bfc19f405385fe195c03980bb05560c843b28e8701e2019402981f9011d02ee32e807f84120062039c01f1e2601fc15a80b300e502e603f80b38d360352050c01f03e20ddc78982b500e501d61a8802080cf019c12340739af6060a034c3a3071e312a030c18301aa1854009405b88f2008202bc3110ed1012e081815b051e1444787403386220a7431987ad1d921ce424980ba804700cc6458023191d00ce019863b0c8e321a019cc8d0c7a31f2011c641190900260be800902d900860758021117200cc100884700ae1a0c33f88a1116e137c011888305d60a847308b888047012c019884701d6008445c8057062e137c33f86831142080402d8893053618cc2da8eb7018e008c3ab82bf05da1b5413a885d03320b1202dc04b0066211c07580211172015c18b84df0cfe22dc34188a104020aac1988871196a19542df821d0eb20b0417686c703fa1d7c42e404b8066211c07580211172015c33f88b70fca012c73586e0809700cc42380eb004222e402b867f116e080434188a1054a10444388ef511260c5c350804a80af03ac01088b909923af2019c0eb0066008445c84c90dd603ac01088b9088e22840198e5f11260c1433f837700b500ce07580211172111c45087e50066015c33f88b7044e0e9c3708751138222c202bc0eb09c600840f088b88043008445080eb00ae0804423806108fa22cc2608073112601a468288830c4a032c438407381d6018424287e500ae211c1008ef480d3015c10080eb00c212143f288471dea224c01088a1055a00844508057040203ac03084850fca211c77a8893063211f4459874519522a4c326822911060a8c703406180422284075806101d613847558e9880c3142445b4057804222840758e9b112610d43f28ecb004222840758f4901c60532010c65d01d60c946668021040200cc74d8e81090a0ddc73f8893061622c428c887105a61a6c1be8409043621743aa875d116632a434b84c11e2230fc19488830c0a0a442e6402180c201a402b88930042211c32e8ccd064639fc3f28299018e136c458406180c221c2034c15300af0084423865d00c2015c4384061850622c202bc0eb1cbe1f940818321199a0c940cf88b10b5e136c1528883018e0844316847d1e1d008616f887100421c1c11088931dc22172010c42f0dc23294010404b8662220a010c2671161005e00b80f303660084025898f09c206c426482b70b6e02bc4f3812d076e08042f880fe8097005c07981b304fa0664071829100e602bc03083cc8043005c07680f3036609f402b819901c60a44034802100e6138415c816f0be616e402580c91a3d01ce0578a71007204b410081ad02e606f418b8ee7045609ca030c061057202b2034c01701e601cc15c80ad131e0adc27081b1099216dc034407380c202ba034c2b9056e02b44c784c90da202840b3871a809707bc1da8201143a211a00bc1b304fa015c05c8d1d01660edc00b804b0a760d7c1b185210dde041c6b78075150d005e13e81b301660ed4039845108aa0edc02b80b91a3a005c1b083cb01ca03f4080812f00d1039613e8057020e35bc5434073828a3704231401784fa015c0728dc1020e005c03940e5836602cc05c827d00ae3474069c6ef019329c405740b3836602cc68f81ee80e701cc05740bd86da3d341b540b39a3e09f402b819901c60a4405e8201016618b442387e51126137c5158d4a817b13940758eab004d02e60d9827d00ae06641bd856f0ada07bc05984e508b6127c27284f101d502ce0718291020e080405e845b09a613840d68179037a352c35786d5041a01e2056cf130da102461cc8b3880ff03dc00884f880ab02cc05b8b3e8057034400f802b00de00c400d85d7003201fc306818d1d76015203fc02b0062175c00c865d0d16024400f807f0d16070c61684e501e617ec6e2409180de007c391402b80fe007c0b6806b06220a5c048843501aa05f426d86790eaa1d440fd860d0d9a1cdc00c80d5052e08ac18880a907ce194c0fd80e901d6183c01580d68123007c0b682c105e6006405487570eb21b5436380910306087c0ff80d4815332e406a4091803e05b4178801305e600642eb822b062201ac13a81990ed6190a03fc01f0356)))) (q (q (ReplayFast.packedGroup 6 0x2206ac4830011034626280088173123c00440b58cfe0022059c4e3001102b6342800881531a0c004409b89ee002204bc4f50011023e2778008811713b4004408989920022042c4c7001101fe3f7800905ba131c2e981290fd101ee1598688804300845918c1501da302a03ccbd1024e2f6a039c073024e0492039c155022a0482005c00b1d220022005c00b00331214004400b81f2006409f800b00df263c004401b820603c40478b4a803303e468f801905160abc3c5870b1d3602ec09c801b00761584039401b80de1a2c34687ff06650066227801b0c6e34a407c801900e7098c09f82af0159006607c8dbb0272006478b4045808a3402037c00909c206c4004848509c201bc75485b680df0024008898e80d704c4091806a8067182c0a6810b006501b6022858280d704f40094021816a008407f8c08809f013c0d440458afa01142bf812d1191018e08e8b26808b15fc08f400f8f0210842808045001e34a2030c4c109f5015e02b80e101fa2d4a02bcb5b023a3182029c11d16c5014608e810318c901363058032808b140c1b283bc806f04ac01b811902162c5a01bc233175900c617680128057030c420401f81a631f200ec01d18ce04745b0401d811e040c5a9401b8a32056a008c009098e006416e801d02d2131400884ed003e006a008c009098e006416e801d02d213140088d3d06d2350c797853f03d2043a008c009098a131c00c82dd002200ac08740118012131400e84c700320b740b48011020a00c4695800a80630b7408d802b81b202ba00ec019003a3a6c37f8d86803b0024263801905ba131401586ff003a13b40188d311a8638ac3c3805b11460f0c5bd40319816022c01b89a2803b00ac00e800880571bfc00484c7098a039200fc11d1659007626284c70037304c69e8c2701a62cb200cc009090a0f52008c13b02c9002e24e849f1b1a116a004c00b005600240ba800b003e05b46ff86e1194a3a6c00e400b80120cfc7898031001205b400d8019001205d41bb8183060e002c00880130526014403183290dc21d44054403180120cfc008809b0025006674d80d0802300240ba82210616004406882ed00de0ca43708e9b194a002400e81748023099403f800902ea088400c801f002100660188018802305b414980108063002419f83771e250066004833f02ea088418282ed039e060c03783290dc21b8c3a886c51952275406b801102da0adc00c834b0c0a38740c081dd012e018200cc4931c8900463068084801300440d58009030601140048d5100e606bc37a80e88023052c0048183017202ca004c0190012015c3a287510062034472380d48013006418d803101a20af415f82e9028e0cd4008829102fa00240d580e70099002600c82f302da0c6c32e80310012069a00cc31b0062034400c806d00a605b4035822b052e0c4403c80d519ee1d5c36a827701c637c203cc0b300da0bec73784f880af015c0098cf1052200440be803101a202240358311001206ac0738e9f09be1d5c3ad86d50d6201e40a881990cf50026004807a8113015c116801280af02240d58031086a05f4707805681130c6c01880d1028602240be8c9d02da08ac14b860d1a0a35642498e9f0dba1d540e986688113052c7078031011102ce01580319d3600c42f0801301ee02cc0c140f78356035449e84f9139a04b2019c4710065039e06880e70355015e03580d501a205b430684db05e6015a07ac0b71771039645380751145037e05b8de4816b2c840728b1e80cf35bc06f404d80d609dc6c88e9e8017058c0b7802b009a01bc033800b01ea0ac405a81cb0c0102d613c8d8316f101360378067001605d406b81ab044e088418480630026336c0e2801900da09e407a804d0602169c0b8400b890e119c05a848502a6004403380f701a2089410b80190306383c0b6860d052e002c0d54153816a121400882af1bfa0cf407b82cd042e060c0cf84b10d8502d6242803100ce3c4c00f85d700de379415880190cba02d424081d102a5058e0338f1282c3058445140b1909602ae0b188a480cf05ac1bb8066814f02ac59180a716f502ae05880ab15e1019e2718145090a39fc0798e811bae3bec16c8177056e019c06f813880cf13142048e8300ce12da0bbc0f3090a04fa0b9c8ab043e21ba0b5c37702d600440b7c183043605d20b5c3770026085c0c1416789c237620b2cc0d011e306a0b0c1631091055658e8bff022e2f4a0a9c5b71651051e17a80128277041c0658c0a826f22ec4648353119504d64628cdb119504c645381631099007600e81aa80430e6c010412f873a0082096c3ef004104a61f68020824711b4010411f880a008208ec3990041041e1cb802082070e8401041018726008207fc391004103f61c7802081f70e3401040f187160082076c389004103ae1c3802081cb0e1401040e187060082069c3a30041032e1cf80208193088c10a40c785363aea05dc48503c902862338160812305943f1408f872a0082046cdc30812063a045c46f0041022606881ab02da01ac18740878ec622aa02ec05d004101ee074807387d20352034c671028d017e2b9802080ab3a3c694403f90f60984428403b825a0edc010400980760024010858109ca0c8c0ab844b01a500ee00480210b0207ac37740398b3a022a004c0390012131c16183230076) (q (ReplayFast.packedGroup 6 0xcc0b485b501e2099400e85051a1a00bc01084590052016c02e8b228053007c019802d02d2099400585810e2a00f415d80c7006200a4031402181ca046407880210b020ed2010c369004100be078801d003e00cc0b485b504ca3434016829b060a119c06a8449089a00bc2b8858b05de033401880630052223a019c0e5003e0a6c00e800b05ba0464233863301e21fac0f187f0805b057c77a401f80161f8c319801f01e2229a00fc4710826099400e801f0b6a3434016860b1842035402e8b28805b0074456402981ca055c16a82d307b2002c0c4817b0b9a02bc01a80e0803f007401988ac803b03940744019812a019c089811116c1003e20480e300ba016c02f816516b9002601e88c8800b0074002800901a6041c5a98571005a11245b78d290e82003a004c005003a034c2b8802d0ad600045058b6f020e2d4c004800f8c762db2004c5010a1a109c747862306d2022400483c51b8d0016033800f16ca00640078b65000a007c5ad8263001e2d9403680390bd22dac0148b008073003c5b28005003e2d6c01c852b014900e60078b650bea01b200fc37300ca015a002c00f16ca00745058001003e015c002844101ca0f2c57a401f8086007200cc5630aba15842af8b3316d62d6c03e827107b6013a002c00506f2039407f803900b21192007c00f0032015c03480ec8033007400c801f00d701fc034c12d0079010e0428445012d00a61ef803c803f019c00e8dd1019202fa007c11d003a0064021800f05ba30a4086400f823a010c00e806715be00b400080e501fe112421f83cb1c4632340cd8b91186e347c014800e803b0074034801f0196040c5b2401f803a01a400f8b6080d3039407f808f010a34f2014cc3b0a52076c01440678252019c5f180fd1631019e034812900ce2f84002cd2b000a03fc577406982522f9c0698b1880cf2c64094811c80cb03fc69e404f9ba6372c0274063806204143794059849a083a02ac0790222045c5fa4049816609fa023c00b00de02140244041812e021402a403d807a0104042812a80830164462804100c60164023803d1176229446580f70c1603543b980750a2e31b2020c06300b201040238467064a0a941858065119604d40f181ed0c661d9a032c0591189018e01e80890255016601e80fe808f00f404d404180161fa201ec00b0fd2010401e80ad03da229417782a501e23a6c4628b71112d00f601e8041816a232a01ec063061603c405a800b05de011c66d8e5300820a4415287a30e8a00f474d8724808f03c4462404185de0c2c66d8e53054a1e8c0fb8e9b0ff500f64048961079e256a01dc07316260552011c40902ca010200dc00b05ba035408c400b81ca006408c803b003603c41b48e2b013a00ec005801b01e20da4282801b007603c43158d3d00323c7c7158d431a5a04e40798023015a01ac399401b807a00ec00c815b003634ac02c80190de204fc15b8f16807b00640688409086600ec00580e502b60864046403b817203c40a68047028204fc03284590b0200ec01e8f370291019603283af007a01a2023c14d01e202e404c80bb008e03e42c0850500761c841b8404781e2026402382b7029a020c03380b107d20582033c0671cc638b2033ca271cee019a04cc0b9002e0534078858102a600ea03ecc7501fa2dba031c0ad11490156094802680a7022408a40518152026a024c049019e2302024c3e907fe2322017c02f01fa034c60b404396a6034c635404181c600ea01bc2351112182c447402f964a03ec590402d820200b407e8b64805b03ec08040258b6e01f4586400f801e00945ac80fb16c5009606980fd18e1003e0128053001d0096007856104c600940518062804b047457e400f801e00b402a80370082012468f8c3913f6014400c844b08922f945b48271005e1af435f86b506fe039421f80e300860f2c7118bc9171e30d427480250a3a14040c28d2904760372028c10318ed01260208d2b000a03c45774041805a00dc634856104c6027c5d3400f805a015401b89fb001e31a402c804100a1003e072800f017a001c0028d29009214041b4841f0279015656b8abb0a6a04ca020c019025e0b7201bc02d16a22d8c29a8561006e01041b640378ac214d44fe89fb1a56098c0028afd06de05441e3809915e500b60698b51005a032c5af402d889600b4614803702cd00b60718e23165e14942258b1708922da421f80e513fa27ec1e58af31a3e00b4598802f0d7a1ad40c2823b0c762d9c3a08054801f003c6a1416780320b72097cbdf181e04445a8410198e6034c5ad40ed8ac201b2075c0eb18e631840978b5a81d703b4075810116a503b65b280ed18d50436069810c80a7041c02940e19b46055a00dc01b02ce2d340708b5482cf03f408e8c5e80d314d4034416581ca01b4022828682c70c1424d415b803200ea0a9ce29037500266898008808f011c0044083810600220a8c167001105361a380088287077c00440bd817a002209ec213001104ee11880088263111c00440bb81760022095cebd001101a60348008825314e4004412783ce0022092c7770011048e28d800882431a4c00441199d56002208ac5d30011042e3098008820b344400440ff9c7a002207cce5f001103de3a4800881e336ec00440e99b620022073c62700110396270800881c711f400440d78912) (ReplayFast.packedGroup 5 0x8fc3a78697065e09440078015006d001e008800700131ebc4514007854a05a400380350616094403886e0800f008c0b480110072051432b80891d3600dc31985b50012003c3778049000e013a004c541001100e62388169044e017c08f4023801a0a940b4802d04a21b843a8800d018a00b2008c14d023e04b400440018002038c204801100462d1c02082bb01fe3b4c036402381c6008a006c03907ea00340238064801b011401e800d006100f601c815d008a137465286e10102069401b8e5b0b72052c01f8ce7007900360ae80390296011401f8081034a00dc348862d001a396a022c15d012600e201ec3a7008a1c7c19880328073019c004807500c601e401e806300a6057432e80130b2a2fdc0398038807b05740318053002623142ca82250c162fdc5fe803d17f101e60ae8225043e246c77a893d124501d6055806300a6002400988a5044a0c2451d88c50036047a031c06300cf011c3f440638012014c32e815d00c6229418482a500ce04d4039c14d0015018e0ae800900c60c6c0ae8ef51436067c44b405391960024029811e80c7388443a405f81aa2fd2007c063044e017a005c00b001d0096005802480df002c786406d801601ea034c00b00d9019e005813680cb002c3f74063801605ca02fc00b010d00fe005803e80b3002c0df405780160762027c0e502b1012e072810a808b002c173404381ca3492020c0e5033500f600584a68077002c6a24039801616ca01bc00b113900d600588ce8067002c4464031801622aa017c00b11ad00b600588508047002c011402980160112010c0e50231007e2268004803b002c344401b81ca039a008c0e30095002e00880290042007c00e800b112222b400d88a7005a00bc0a38dbf10de3a6c4228337007900be72987451d36329442284df0662053c437402d81b602442db871b177100a607280ad008100860058021005a007407885b70022007c00580db1122050c16e889f113203bc014887e805b004400f802d11220acc07b402d80160086092802c8023002c1928021002200b674d8d868037039400d401181ca004400dc0e700d100460728011003601a2008c02d003a0044192800b010a07d41f4803c8023008415482a5180e00b4045801117fe1604050803b08b20ed2016c11500d10086072801f003a01a400d80e702d2227c44c82a503ad007e072800b003e02b404b808505ba03dc00e80d10a2e1a9425282b3024e04ec01b8021188a2dfc01780770186048c016884c805f039400f80ad012e034407b82b30016021416e801d0a2e00dc5bf807702462104016c0b71de900a6061802181ea2efa00fc633003e))) (q (ReplayFast.packedGroup 4 0xf74004800b015e048452c81b7033e375a005c2ad000100262f08000800b000437f800500020ab4006884d08e2000c0048bc1160e035402e4009801a00aa002c0010dfe003415188408007000c004800b001a003c0018001109a1bfc00680030002001405480c110a601344214009801a00040078003021203540a680f1109a036423880a700121bfc181400f821203c406d400b81c6042402d805d001600ec591400980aa2cea001c001000602ba002c005021203fc06d4005802209540048cbf04ae003c07180050c3a0162002cf1b00d203ac22580048023002400780e300020bdc08480110672004c01480690ac6159418180048027007c29e401185660002007c05d00b62d82004c04b00020bdc08489af0012003c19c834f1a35003e08489af00020bdc1538df71a35002606a8018800f003408f802c80030004003802680030004003c01b000d0006084800700b600240a2805d001e0a94000400f823e00c2004c00d00462112003c0090026003c00383f511960024009800f07ea0044152816900c22312008c0090026003c1fa88a4801f001c0188035005e05a415282211e3a2752004c009010a001c00e812a8013003c0b48008801f001c00482a5001e00bc4688471023e035400e8c22801f003c45e80350a2a3324128400f82c6) (q (ReplayFast.packedGroup 2 0x1c09880050006038c08f800b00120092005c11f000a038c02b8009800238cc003c00501aa001a002c003000a0424004810f0042065405740098042000418e83dd00a2000c087811b015e005c03b80431a0601bc103400580021bfc0028001055a000c08d80d700ba047c01982a301be2cd2002c001000a) (ReplayFast.packedGroup 0 0x80470006035403540038002011c01082dc8003001406a805d0002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21119 : (runProg 6 (evenMask 217) (s21119,get4 s21119 0) p21119).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H4_R1.H2 := by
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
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
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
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
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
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
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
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
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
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
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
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
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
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
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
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
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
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
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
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
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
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
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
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
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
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
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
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
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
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
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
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
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4157 := (m.poolC true [13, 38] [16] 0 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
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
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h8 h14 h40 h60 h63 h64 h68 h78 h80 h84 h88 h103 h104 h107 h124 h127
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u43 := (R u107 Z2189 107)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have good : Claims4 f s21119 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4935,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1173,(R Z6016 u68 68),Z1173,Z1173⟩,⟨(R u40 Z2047 40),(R Z7438 u80 80),(R u40 Z2047 40),(R u40 Z2047 40)⟩,(R u113 Z2939 113)⟩,⟨⟨(R u8 Z309 8),(R (R Z5116 u14 14) u78 78),(R u8 Z309 8),(R u8 Z309 8)⟩,⟨Z1396,(R Z6452 u88 88),Z1396,Z1396⟩,⟨(R u107 Z2272 107),(R Z7826 u64 64),(R u107 Z2272 107),(R u107 Z2272 107)⟩,Z3305⟩,⟨⟨(R u107 Z556 107),Z5266,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u93 Z1535 93),(R (R Z6747 u64 64) u68 68),(R u93 Z1535 93),(R u93 Z1535 93)⟩,(R u113 Z2506 113),Z3710⟩,⟨⟨Z883,Z5645,Z883,Z883⟩,⟨Z1818,(R (R Z6945 u64 64) u80 80),Z1818,Z1818⟩,(R u84 Z2673 84),(R (R Z4156 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z5005,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u8 Z1215 8),(R Z6122 u88 88),(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨Z2171,(R Z7471 u80 80),Z2171,Z2171⟩,Z2992⟩,⟨⟨(R u8 Z361 8),(R (R Z5138 u14 14) u78 78),(R u8 Z361 8),(R u8 Z361 8)⟩,⟨(R u60 Z1426 60),Z6496,(R u60 Z1426 60),(R u60 Z1426 60)⟩,(R u109 Z2315 109),Z3359⟩,⟨⟨Z580,Z5438,Z580,Z580⟩,⟨(R u93 Z1591 93),(R (R Z6784 u68 68) u80 80),(R u93 Z1591 93),(R u93 Z1591 93)⟩,(R u49 Z2524 49),Z3793⟩,⟨⟨(R u84 Z968 84),(R Z5717 u103 103),(R u84 Z968 84),(R u84 Z968 84)⟩,⟨(R u40 Z1836 40),(R Z7115 u88 88),(R u40 Z1836 40),(R u40 Z1836 40)⟩,Z2772,Z4236⟩⟩,⟨⟨⟨Z88,(R (R Z5060 u14 14) u78 78),Z88,Z88⟩,⟨Z1327,Z6272,Z1327,Z1327⟩,⟨(R u107 Z2218 107),(R Z7643 u88 88),(R u107 Z2218 107),(R u107 Z2218 107)⟩,(R u60 Z3060 60)⟩,⟨⟨Z459,(R (R Z5161 u14 14) u78 78),Z459,Z459⟩,⟨(R u29 Z1470 29),(R Z6568 u64 64),(R u29 Z1470 29),(R u29 Z1470 29)⟩,(R u45 Z2335 45),Z3505⟩,⟨⟨(R (R Z617 u68 68) u80 80),Z5499,(R (R Z617 u68 68) u80 80),(R (R Z617 u68 68) u80 80)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R (R Z6828 u64 64) u68 68) u88 88),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u113 Z2557 113),Z3866⟩,⟨⟨Z1042,(R Z5828 u103 103),Z1042,Z1042⟩,⟨(R u40 Z1936 40),Z7241,(R u40 Z1936 40),(R u40 Z1936 40)⟩,(R u63 Z2801 63),Z4462⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R (R Z5094 u14 14) u78 78) u103 103),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1358,Z6368,Z1358,Z1358⟩,⟨(R u107 Z2239 107),(R Z7740 u64 64),(R u107 Z2239 107),(R u107 Z2239 107)⟩,(R (R Z3180 u61 61) u64 64)⟩,⟨⟨(R Z511 u78 78),Z5215,(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R u93 Z1496 93),Z6676,(R u93 Z1496 93),(R u93 Z1496 93)⟩,(R u109 (R u107 Z2409 107) 109),Z3614⟩,⟨⟨Z784,(R Z5564 u103 103),Z784,Z784⟩,⟨Z1751,(R (R Z6868 u64 64) u68 68),Z1751,Z1751⟩,(R u113 Z2604 113),(R (R Z4051 u14 14) u78 78)⟩,⟨⟨Z1139,(R Z5980 u68 68),Z1139,Z1139⟩,⟨Z1996,(R Z7361 u64 64),Z1996,Z1996⟩,(R u40 Z2852 40),(R (R Z4909 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4971 u103 103),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1195 u88 88),(R Z6024 u68 68),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u109 (R u107 Z2110 107) 109),(R Z7444 u80 80),(R u109 (R u107 Z2110 107) 109),(R u109 (R u107 Z2110 107) 109)⟩,(R u60 Z2957 60)⟩,⟨⟨Z343,(R (R Z5120 u14 14) u78 78),Z343,Z343⟩,⟨Z1409,(R Z6460 u88 88),Z1409,Z1409⟩,⟨Z2279,Z7840,Z2279,Z2279⟩,(R (R Z3312 u124 124) u127 127)⟩,⟨⟨Z565,(R Z5277 u103 103),Z565,Z565⟩,⟨(R u29 Z1556 29),(R Z6757 u68 68),(R u29 Z1556 29),(R u29 Z1556 29)⟩,(R u113 Z2510 113),Z3737⟩,⟨⟨(R u84 Z920 84),(R Z5664 u103 103),(R u84 Z920 84),(R u84 Z920 84)⟩,⟨Z1822,(R (R Z6981 u64 64) u88 88),Z1822,Z1822⟩,(R u113 Z2719 113),(R (R (R Z4160 u14 14) u78 78) u103 103)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z5016,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1254,Z6180,Z1254,Z1254⟩,⟨Z2177,(R Z7481 u80 80),Z2177,Z2177⟩,(R Z2996 u124 124)⟩,⟨⟨(R u40 (R u8 Z366 8) 40),(R (R Z5143 u14 14) u78 78),(R u40 (R u8 Z366 8) 40),(R u40 (R u8 Z366 8) 40)⟩,⟨(R u84 Z1441 84),Z6516,(R u84 Z1441 84),(R u84 Z1441 84)⟩,(R u109 Z2319 109),Z3437⟩,⟨⟨Z584,Z5460,Z584,Z584⟩,⟨(R Z1628 u64 64),(R (R Z6790 u68 68) u80 80),(R Z1628 u64 64),(R Z1628 u64 64)⟩,(R u49 Z2529 49),Z3813⟩,⟨⟨Z979,(R Z5728 u103 103),Z979,Z979⟩,⟨Z1852,(R Z7173 u80 80),Z1852,Z1852⟩,Z2776,Z4330⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z5064 u14 14) u78 78),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1335,(R (R Z6304 u80 80) u88 88),Z1335,Z1335⟩,⟨(R u107 Z2223 107),Z7688,(R u107 Z2223 107),(R u107 Z2223 107)⟩,(R u60 Z3067 60)⟩,⟨⟨Z488,(R (R (R Z5168 u14 14) u78 78) u103 103),Z488,Z488⟩,⟨(R u93 Z1484 93),Z6592,(R u93 Z1484 93),(R u93 Z1484 93)⟩,(R u109 Z2358 109),Z3542⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z5527,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6833 u68 68),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u49 Z2576 49),Z3875⟩,⟨⟨(R u93 Z1077 93),(R Z5954 u68 68),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1967,Z7278,Z1967,Z1967⟩,Z2820,Z4534⟩⟩,⟨⟨⟨Z244,(R (R Z5100 u14 14) u78 78),Z244,Z244⟩,⟨Z1363,Z6388,Z1363,Z1363⟩,⟨(R u60 Z2254 60),Z7754,(R u60 Z2254 60),(R u60 Z2254 60)⟩,Z3195⟩,⟨⟨(R Z536 u43 43),(R Z5227 u103 103),(R Z536 u43 43),(R Z536 u43 43)⟩,⟨Z1500,(R Z6708 u64 64),Z1500,Z1500⟩,(R u40 Z2453 40),Z3619⟩,⟨⟨(R u8 Z794 8),Z5593,(R u8 Z794 8),(R u8 Z794 8)⟩,⟨Z1759,(R Z6876 u68 68),Z1759,Z1759⟩,(R u113 Z2614 113),(R (R Z4123 u14 14) u78 78)⟩,⟨⟨(R Z1144 u88 88),(R Z5988 u68 68),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u40 (R u8 Z2034 8) 40),(R (R Z7399 u80 80) u88 88),(R u40 (R u8 Z2034 8) 40),(R u40 (R u8 Z2034 8) 40)⟩,Z2867,(R (R (R Z4913 u14 14) u78 78) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4983 u103 103),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1199 u88 88),(R Z6054 u88 88),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u109 (R u107 Z2122 107) 109),(R Z7449 u80 80),(R u109 (R u107 Z2122 107) 109),(R u109 (R u107 Z2122 107) 109)⟩,Z2964⟩,⟨⟨(R (R Z350 u72 72) u103 103),(R (R Z5127 u14 14) u78 78),(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨Z1413,(R Z6472 u88 88),Z1413,Z1413⟩,(R Z2294 u124 124),Z3328⟩,⟨⟨Z570,(R Z5290 u103 103),Z570,Z570⟩,⟨(R u63 (R u29 Z1566 29) 63),(R (R Z6764 u68 68) u80 80),(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,(R u113 Z2514 113),Z3759⟩,⟨⟨(R u84 Z924 84),(R Z5672 u103 103),(R u84 Z924 84),(R u84 Z924 84)⟩,⟨Z1827,(R Z7026 u64 64),Z1827,Z1827⟩,Z2743,(R (R Z4171 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z5031 u103 103),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u93 Z1286 93),Z6208,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2182,Z7520,Z2182,Z2182⟩,(R u63 (R u60 Z3004 60) 63)⟩,⟨⟨(R u8 Z370 8),(R (R (R Z5149 u14 14) u78 78) u103 103),(R u8 Z370 8),(R u8 Z370 8)⟩,⟨(R u84 Z1447 84),(R Z6532 u64 64),(R u84 Z1447 84),(R u84 Z1447 84)⟩,(R u109 Z2323 109),Z3465⟩,⟨⟨Z594,Z5471,Z594,Z594⟩,⟨(R Z1632 u64 64),(R Z6813 u68 68),(R Z1632 u64 64),(R Z1632 u64 64)⟩,(R u113 Z2549 113),Z3825⟩,⟨⟨(R u84 Z1019 84),Z5757,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R (R Z1867 u68 68) u104 104),(R (R Z7190 u80 80) u88 88),(R (R Z1867 u68 68) u104 104),(R (R Z1867 u68 68) u104 104)⟩,Z2782,Z4375⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z5069 u14 14) u78 78),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1347,(R Z6344 u80 80),Z1347,Z1347⟩,⟨(R u107 Z2230 107),Z7716,(R u107 Z2230 107),(R u107 Z2230 107)⟩,(R (R u60 Z3075 60) u64 64)⟩,⟨⟨Z500,(R (R Z5176 u14 14) u78 78),Z500,Z500⟩,⟨(R u93 Z1488 93),Z6640,(R u93 Z1488 93),(R u93 Z1488 93)⟩,(R Z2381 u78 78),Z3572⟩,⟨⟨Z750,Z5538,Z750,Z750⟩,⟨Z1723,(R Z6843 u68 68),Z1723,Z1723⟩,(R u49 Z2586 49),Z3880⟩,⟨⟨Z1099,(R Z5962 u68 68),Z1099,Z1099⟩,⟨(R Z1971 u104 104),(R (R Z7295 u80 80) u88 88),(R Z1971 u104 104),(R Z1971 u104 104)⟩,(R (R Z2837 u103 103) u127 127),(R Z4558 u103 103)⟩⟩,⟨⟨⟨(R (R Z294 u72 72) u78 78),(R (R Z5105 u14 14) u78 78),(R (R Z294 u72 72) u78 78),(R (R Z294 u72 72) u78 78)⟩,⟨Z1380,(R Z6402 u88 88),Z1380,Z1380⟩,⟨(R u60 Z2258 60),Z7782,(R u60 Z2258 60),(R u60 Z2258 60)⟩,Z3208⟩,⟨⟨Z544,Z5242,Z544,Z544⟩,⟨(R u29 Z1505 29),(R Z6724 u68 68),(R u29 Z1505 29),(R u29 Z1505 29)⟩,(R (R Z2483 u80 80) u104 104),Z3635⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5606,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1763,(R Z6886 u80 80),Z1763,Z1763⟩,Z2628,(R (R Z4138 u14 14) u78 78)⟩,⟨⟨Z1148,(R Z5996 u68 68),Z1148,Z1148⟩,⟨(R u40 Z2038 40),(R (R Z7410 u64 64) u80 80),(R u40 Z2038 40),(R u40 Z2038 40)⟩,(R Z2888 u88 88),(R (R Z4919 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4994 u103 103),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1205,Z6088,Z1205,Z1205⟩,⟨Z2157,(R (R Z7460 u64 64) u80 80),Z2157,Z2157⟩,Z2982⟩,⟨⟨(R u40 (R u8 Z357 8) 40),(R (R Z5131 u14 14) u78 78),(R u40 (R u8 Z357 8) 40),(R u40 (R u8 Z357 8) 40)⟩,⟨Z1419,(R Z6484 u88 88),Z1419,Z1419⟩,(R u45 Z2305 45),Z3341⟩,⟨⟨Z576,Z5421,Z576,Z576⟩,⟨(R u93 Z1580 93),(R (R Z6778 u64 64) u68 68),(R u93 Z1580 93),(R u93 Z1580 93)⟩,(R u113 Z2519 113),Z3764⟩,⟨⟨Z936,(R Z5685 u103 103),Z936,Z936⟩,⟨(R u40 Z1831 40),(R Z7079 u80 80),(R u40 Z1831 40),(R u40 Z1831 40)⟩,Z2763,(R (R Z4176 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5040,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1304,Z6240,Z1304,Z1304⟩,⟨Z2186,Z7618,Z2186,Z2186⟩,(R (R Z3047 u124 124) u127 127)⟩,⟨⟨(R u1 Z408 1),(R (R Z5155 u14 14) u78 78),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u84 Z1456 84),Z6548,(R u84 Z1456 84),(R u84 Z1456 84)⟩,Z2329,Z3496⟩,⟨⟨(R (R Z613 u68 68) u80 80),(R Z5483 u103 103),(R (R Z613 u68 68) u80 80),(R (R Z613 u68 68) u80 80)⟩,⟨(R Z1655 u80 80),(R (R Z6820 u68 68) u88 88),(R Z1655 u80 80),(R Z1655 u80 80)⟩,(R u113 Z2553 113),Z3859⟩,⟨⟨(R (R u84 Z1037 84) u88 88),Z5769,(R (R u84 Z1037 84) u88 88),(R (R u84 Z1037 84) u88 88)⟩,⟨(R u109 Z1905 109),(R Z7199 u80 80),(R u109 Z1905 109),(R u109 Z1905 109)⟩,Z2787,Z4404⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z5090 u14 14) u78 78),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1354,(R Z6354 u88 88),Z1354,Z1354⟩,⟨(R u107 Z2235 107),Z7730,(R u107 Z2235 107),(R u107 Z2235 107)⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨(R Z507 u78 78),Z5208,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R u93 Z1492 93),Z6660,(R u93 Z1492 93),(R u93 Z1492 93)⟩,(R u45 Z2386 45),Z3591⟩,⟨⟨(R Z774 u80 80),Z5549,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1736,(R Z6851 u68 68),Z1736,Z1736⟩,(R u49 Z2590 49),Z3884⟩,⟨⟨Z1111,(R (R Z5970 u68 68) u80 80),Z1111,Z1111⟩,⟨(R Z1976 u104 104),(R (R Z7306 u64 64) u80 80),(R Z1976 u104 104),(R Z1976 u104 104)⟩,(R u40 Z2843 40),(R (R Z4904 u14 14) u78 78)⟩⟩,⟨⟨⟨(R Z298 u78 78),(R (R Z5110 u14 14) u78 78),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1384,Z6424,Z1384,Z1384⟩,⟨(R u60 Z2262 60),Z7820,(R u60 Z2262 60),(R u60 Z2262 60)⟩,(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩,⟨⟨(R u107 Z548 107),Z5256,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R u93 Z1528 93),(R (R Z6736 u68 68) u88 88),(R u93 Z1528 93),(R u93 Z1528 93)⟩,(R (R Z2487 u80 80) u104 104),Z3644⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5615,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1791 u43 43),(R Z6935 u80 80),(R Z1791 u43 43),(R Z1791 u43 43)⟩,(R u84 Z2661 84),(R (R Z4147 u14 14) u78 78)⟩,⟨⟨Z1161,(R Z6008 u68 68),Z1161,Z1161⟩,⟨(R u40 (R u8 Z2043 8) 40),(R (R Z7431 u80 80) u88 88),(R u40 (R u8 Z2043 8) 40),(R u40 (R u8 Z2043 8) 40)⟩,(R (R Z2892 u88 88) u104 104),Z4927⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4955,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1186,(R Z6018 u68 68),Z1186,Z1186⟩,⟨(R u40 (R u8 Z2048 8) 40),(R Z7441 u80 80),(R u40 (R u8 Z2048 8) 40),(R u40 (R u8 Z2048 8) 40)⟩,Z2942⟩,⟨⟨(R u8 Z310 8),(R (R Z5117 u14 14) u78 78),(R u8 Z310 8),(R u8 Z310 8)⟩,⟨Z1406,(R Z6454 u88 88),Z1406,Z1406⟩,⟨(R u107 Z2273 107),Z7830,(R u107 Z2273 107),(R u107 Z2273 107)⟩,Z3306⟩,⟨⟨(R u107 Z557 107),(R Z5269 u103 103),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1553,(R Z6748 u68 68),Z1553,Z1553⟩,(R u113 Z2507 113),Z3726⟩,⟨⟨(R Z906 u20 20),Z5653,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u40 Z1819 40),Z6952,(R u40 Z1819 40),(R u40 Z1819 40)⟩,(R Z2675 u124 124),(R (R (R Z4157 u14 14) u78 78) u103 103)⟩⟩,⟨⟨⟨Z35,Z5007,Z35,Z35⟩,⟨Z1216,Z6128,Z1216,Z1216⟩,⟨Z2174,(R (R Z7473 u64 64) u80 80),Z2174,Z2174⟩,(R Z2993 u124 124)⟩,⟨⟨(R u40 (R u8 Z362 8) 40),(R (R Z5139 u14 14) u78 78),(R u40 (R u8 Z362 8) 40),(R u40 (R u8 Z362 8) 40)⟩,⟨(R u60 Z1429 60),Z6500,(R u60 Z1429 60),(R u60 Z1429 60)⟩,(R u109 Z2316 109),Z3413⟩,⟨⟨Z581,(R Z5446 u103 103),Z581,Z581⟩,⟨(R u93 Z1593 93),(R (R Z6786 u68 68) u80 80),(R u93 Z1593 93),(R u93 Z1593 93)⟩,(R u49 Z2525 49),Z3794⟩,⟨⟨(R u84 Z969 84),Z5718,(R u84 Z969 84),(R u84 Z969 84)⟩,⟨(R u40 Z1837 40),(R Z7116 u88 88),(R u40 Z1837 40),(R u40 Z1837 40)⟩,Z2773,Z4238⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z5061 u14 14) u78 78),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1329,Z6284,Z1329,Z1329⟩,⟨(R u107 Z2219 107),(R Z7668 u88 88),(R u107 Z2219 107),(R u107 Z2219 107)⟩,(R u60 Z3061 60)⟩,⟨⟨Z475,(R (R Z5163 u14 14) u78 78),Z475,Z475⟩,⟨(R u29 Z1473 29),Z6576,(R u29 Z1473 29),(R u29 Z1473 29)⟩,(R u45 Z2337 45),Z3506⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z5516,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z6829 u68 68),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u113 Z2558 113),Z3868⟩,⟨⟨(R u29 Z1044 29),Z5843,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u40 Z1940 40),Z7246,(R u40 Z1940 40),(R u40 Z1940 40)⟩,(R u63 Z2807 63),Z4474⟩⟩,⟨⟨⟨(R u65 Z227 65),(R (R Z5095 u14 14) u78 78),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1359,Z6374,Z1359,Z1359⟩,⟨(R u107 Z2240 107),Z7748,(R u107 Z2240 107),(R u107 Z2240 107)⟩,(R (R Z3181 u61 61) u64 64)⟩,⟨⟨Z512,Z5217,Z512,Z512⟩,⟨(R u93 Z1497 93),Z6680,(R u93 Z1497 93),(R u93 Z1497 93)⟩,(R u109 Z2412 109),Z3615⟩,⟨⟨(R u8 Z785 8),Z5577,(R u8 Z785 8),(R u8 Z785 8)⟩,⟨Z1754,(R Z6869 u68 68),Z1754,Z1754⟩,(R u113 Z2605 113),Z4084⟩,⟨⟨Z1140,(R (R Z5982 u68 68) u88 88),Z1140,Z1140⟩,⟨(R u40 Z2031 40),(R Z7369 u64 64),(R u40 Z2031 40),(R u40 Z2031 40)⟩,Z2853,(R (R Z4910 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4972,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1196 u88 88),(R (R Z6026 u64 64) u68 68),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u109 Z2115 109),(R Z7446 u80 80),(R u109 Z2115 109),(R u109 Z2115 109)⟩,(R u60 Z2958 60)⟩,⟨⟨(R Z347 u72 72),(R (R Z5122 u14 14) u78 78),(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1410,(R Z6466 u88 88),Z1410,Z1410⟩,⟨Z2281,(R Z7841 u64 64),Z2281,Z2281⟩,(R (R Z3313 u124 124) u127 127)⟩,⟨⟨Z566,(R Z5285 u103 103),Z566,Z566⟩,⟨(R u63 (R u29 Z1557 29) 63),(R Z6759 u68 68),(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,(R u113 Z2511 113),Z3739⟩,⟨⟨(R u84 Z921 84),Z5667,(R u84 Z921 84),(R u84 Z921 84)⟩,⟨(R u40 Z1823 40),Z7017,(R u40 Z1823 40),(R u40 Z1823 40)⟩,Z2731,(R (R Z4162 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z5019,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u29 Z1255 29),(R Z6186 u88 88),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2178,(R (R Z7485 u64 64) u80 80),Z2178,Z2178⟩,(R Z2998 u124 124)⟩,⟨⟨(R u8 Z367 8),(R (R Z5144 u14 14) u78 78),(R u8 Z367 8),(R u8 Z367 8)⟩,⟨Z1442,Z6520,Z1442,Z1442⟩,(R u109 Z2320 109),Z3460⟩,⟨⟨Z585,Z5464,Z585,Z585⟩,⟨(R Z1629 u64 64),(R (R Z6791 u68 68) u80 80),(R Z1629 u64 64),(R Z1629 u64 64)⟩,(R u49 Z2530 49),Z3818⟩,⟨⟨Z980,Z5733,Z980,Z980⟩,⟨Z1858,Z7181,Z1858,Z1858⟩,Z2778,Z4331⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R (R Z5065 u14 14) u78 78) u103 103),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1337,(R Z6316 u80 80),Z1337,Z1337⟩,⟨(R u107 Z2224 107),Z7699,(R u107 Z2224 107),(R u107 Z2224 107)⟩,(R u60 Z3068 60)⟩,⟨⟨Z489,(R (R (R Z5170 u14 14) u78 78) u103 103),Z489,Z489⟩,⟨(R u93 Z1485 93),Z6596,(R u93 Z1485 93),(R u93 Z1485 93)⟩,(R u109 Z2360 109),Z3559⟩,⟨⟨Z724,Z5528,Z724,Z724⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6839 u68 68),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u49 Z2577 49),Z3876⟩,⟨⟨(R u93 Z1082 93),(R Z5956 u68 68),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1968,(R Z7282 u64 64),Z1968,Z1968⟩,(R (R Z2834 u103 103) u127 127),Z4536⟩⟩,⟨⟨⟨(R u8 Z263 8),(R (R Z5102 u14 14) u78 78),(R u8 Z263 8),(R u8 Z263 8)⟩,⟨Z1368,Z6390,Z1368,Z1368⟩,⟨Z2255,(R Z7758 u64 64),Z2255,Z2255⟩,Z3197⟩,⟨⟨Z539,Z5230,Z539,Z539⟩,⟨(R u29 Z1501 29),(R Z6712 u64 64),(R u29 Z1501 29),(R u29 Z1501 29)⟩,(R Z2458 u64 64),Z3620⟩,⟨⟨(R u8 Z795 8),Z5598,(R u8 Z795 8),(R u8 Z795 8)⟩,⟨Z1760,(R (R Z6880 u64 64) u68 68),Z1760,Z1760⟩,(R u113 Z2615 113),(R (R Z4130 u14 14) u78 78)⟩,⟨⟨(R Z1145 u88 88),(R Z5990 u68 68),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u40 Z2035 40),(R Z7404 u80 80),(R u40 Z2035 40),(R u40 Z2035 40)⟩,Z2868,(R (R Z4914 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4986,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1200,Z6060,Z1200,Z1200⟩,⟨Z2136,(R (R Z7452 u64 64) u80 80),Z2136,Z2136⟩,Z2965⟩,⟨⟨(R (R Z351 u72 72) u103 103),(R (R Z5128 u14 14) u78 78),(R (R Z351 u72 72) u103 103),(R (R Z351 u72 72) u103 103)⟩,⟨Z1414,(R Z6474 u88 88),Z1414,Z1414⟩,(R u45 Z2297 45),Z3331⟩,⟨⟨Z572,Z5296,Z572,Z572⟩,⟨(R u29 Z1567 29),(R Z6768 u68 68),(R u29 Z1567 29),(R u29 Z1567 29)⟩,(R u113 Z2515 113),Z3760⟩,⟨⟨Z926,Z5675,Z926,Z926⟩,⟨Z1828,(R (R Z7070 u80 80) u88 88),Z1828,Z1828⟩,Z2748,(R (R Z4172 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z5032 u103 103),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u93 Z1287 93),Z6212,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2183,Z7547,Z2183,Z2183⟩,(R u63 (R u60 Z3006 60) 63)⟩,⟨⟨(R u40 (R u8 Z371 8) 40),(R (R Z5150 u14 14) u78 78),(R u40 (R u8 Z371 8) 40),(R u40 (R u8 Z371 8) 40)⟩,⟨(R u84 Z1450 84),Z6536,(R u84 Z1450 84),(R u84 Z1450 84)⟩,(R u109 Z2324 109),Z3488⟩,⟨⟨Z595,Z5476,Z595,Z595⟩,⟨Z1639,(R (R Z6817 u64 64) u68 68),Z1639,Z1639⟩,(R u113 Z2550 113),Z3830⟩,⟨⟨(R u84 Z1024 84),(R Z5763 u103 103),(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨(R Z1868 u68 68),(R Z7191 u80 80),(R Z1868 u68 68),(R Z1868 u68 68)⟩,Z2784,Z4376⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z5071 u14 14) u78 78),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1348,(R (R Z6346 u64 64) u80 80),Z1348,Z1348⟩,⟨(R u107 Z2231 107),Z7720,(R u107 Z2231 107),(R u107 Z2231 107)⟩,(R (R u60 Z3077 60) u64 64)⟩,⟨⟨Z501,(R (R Z5183 u14 14) u78 78),Z501,Z501⟩,⟨(R u93 Z1489 93),Z6644,(R u93 Z1489 93),(R u93 Z1489 93)⟩,Z2382,Z3574⟩,⟨⟨(R Z771 u80 80),(R Z5543 u103 103),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1733,(R (R Z6847 u64 64) u68 68),Z1733,Z1733⟩,(R u49 Z2587 49),Z3881⟩,⟨⟨Z1102,(R Z5964 u68 68),Z1102,Z1102⟩,⟨(R Z1972 u104 104),(R Z7296 u80 80),(R Z1972 u104 104),(R Z1972 u104 104)⟩,(R (R Z2838 u103 103) u127 127),Z4576⟩⟩,⟨⟨⟨(R (R Z295 u72 72) u78 78),(R (R Z5106 u14 14) u78 78),(R (R Z295 u72 72) u78 78),(R (R Z295 u72 72) u78 78)⟩,⟨Z1381,(R Z6404 u88 88),Z1381,Z1381⟩,⟨(R u60 Z2259 60),(R Z7786 u64 64),(R u60 Z2259 60),(R u60 Z2259 60)⟩,Z3209⟩,⟨⟨(R u107 Z545 107),Z5245,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R u29 Z1507 29),(R Z6726 u68 68),(R u29 Z1507 29),(R u29 Z1507 29)⟩,(R Z2484 u80 80),Z3639⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5608,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1765,(R Z6889 u88 88),Z1765,Z1765⟩,(R u60 Z2645 60),(R (R Z4142 u14 14) u78 78)⟩,⟨⟨Z1154,(R Z6002 u68 68),Z1154,Z1154⟩,⟨(R u40 (R u8 Z2039 8) 40),(R (R Z7423 u80 80) u88 88),(R u40 (R u8 Z2039 8) 40),(R u40 (R u8 Z2039 8) 40)⟩,(R (R Z2889 u88 88) u104 104),Z4922⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4997,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u8 Z1209 8),(R Z6110 u80 80),(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨Z2159,(R Z7468 u80 80),Z2159,Z2159⟩,Z2989⟩,⟨⟨(R u8 Z358 8),(R (R Z5133 u14 14) u78 78),(R u8 Z358 8),(R u8 Z358 8)⟩,⟨(R u60 Z1420 60),(R Z6486 u88 88),(R u60 Z1420 60),(R u60 Z1420 60)⟩,(R (R u45 Z2312 45) u61 61),Z3351⟩,⟨⟨Z577,(R Z5423 u103 103),Z577,Z577⟩,⟨(R u93 Z1581 93),(R (R (R Z6781 u68 68) u80 80) u88 88),(R u93 Z1581 93),(R u93 Z1581 93)⟩,(R u113 Z2521 113),Z3767⟩,⟨⟨(R Z959 u20 20),Z5698,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1833,(R (R Z7081 u64 64) u80 80),Z1833,Z1833⟩,Z2764,(R (R Z4182 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5047,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1307,(R Z6246 u88 88),Z1307,Z1307⟩,⟨Z2187,(R Z7622 u64 64),Z2187,Z2187⟩,(R u60 Z3054 60)⟩,⟨⟨(R u65 Z434 65),(R (R (R Z5157 u14 14) u78 78) u103 103),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1462 u124 124),Z6552,(R Z1462 u124 124),(R Z1462 u124 124)⟩,(R u45 Z2330 45),Z3498⟩,⟨⟨(R Z614 u80 80),(R Z5486 u103 103),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R (R Z1656 u80 80) u88 88),(R (R Z6822 u68 68) u88 88),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,(R u113 Z2554 113),Z3860⟩,⟨⟨(R (R u84 (R Z1038 u68 68) 84) u88 88),Z5772,(R (R u84 (R Z1038 u68 68) 84) u88 88),(R (R u84 (R Z1038 u68 68) 84) u88 88)⟩,⟨(R u109 Z1906 109),(R (R Z7201 u64 64) u80 80),(R u109 Z1906 109),(R u109 Z1906 109)⟩,(R u63 Z2789 63),Z4406⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z5091 u14 14) u78 78),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1355,(R Z6356 u88 88),Z1355,Z1355⟩,⟨(R u107 Z2236 107),(R Z7731 u64 64),(R u107 Z2236 107),(R u107 Z2236 107)⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨(R Z508 u78 78),Z5210,(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R u93 Z1493 93),Z6664,(R u93 Z1493 93),(R u93 Z1493 93)⟩,(R u63 (R u45 Z2396 45) 63),Z3595⟩,⟨⟨Z776,(R Z5559 u103 103),Z776,Z776⟩,⟨Z1737,(R (R Z6855 u64 64) u68 68),Z1737,Z1737⟩,(R u49 Z2591 49),Z3885⟩,⟨⟨Z1114,(R Z5974 u68 68),Z1114,Z1114⟩,⟨(R u40 Z1983 40),(R Z7336 u88 88),(R u40 Z1983 40),(R u40 Z1983 40)⟩,(R u40 Z2846 40),(R (R Z4906 u14 14) u78 78)⟩⟩,⟨⟨⟨(R (R Z299 u72 72) u78 78),(R (R Z5111 u14 14) u78 78),(R (R Z299 u72 72) u78 78),(R (R Z299 u72 72) u78 78)⟩,⟨Z1385,Z6432,Z1385,Z1385⟩,⟨(R Z2264 u43 43),Z7821,(R Z2264 u43 43),(R Z2264 u43 43)⟩,(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩,⟨⟨Z550,(R Z5260 u103 103),Z550,Z550⟩,⟨(R u93 Z1530 93),(R Z6741 u68 68),(R u93 Z1530 93),(R u93 Z1530 93)⟩,(R u49 Z2490 49),Z3649⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5618,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u107 Z1799 107),(R Z6939 u80 80),(R u107 Z1799 107),(R u107 Z1799 107)⟩,(R u84 Z2664 84),(R (R Z4151 u14 14) u78 78)⟩,⟨⟨Z1169,(R Z6010 u68 68),Z1169,Z1169⟩,⟨(R u40 Z2044 40),(R (R Z7432 u80 80) u88 88),(R u40 Z2044 40),(R u40 Z2044 40)⟩,(R u113 Z2921 113),(R Z4929 u103 103)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4961,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1193,(R Z6020 u68 68),Z1193,Z1193⟩,⟨(R u40 (R u8 Z2049 8) 40),(R Z7442 u80 80),(R u40 (R u8 Z2049 8) 40),(R u40 (R u8 Z2049 8) 40)⟩,Z2946⟩,⟨⟨Z320,(R (R Z5118 u14 14) u78 78),Z320,Z320⟩,⟨Z1407,(R Z6456 u88 88),Z1407,Z1407⟩,⟨(R u107 Z2275 107),(R Z7831 u64 64),(R u107 Z2275 107),(R u107 Z2275 107)⟩,Z3310⟩,⟨⟨(R u107 Z558 107),Z5272,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R u29 Z1554 29),(R (R Z6749 u68 68) u80 80),(R u29 Z1554 29),(R u29 Z1554 29)⟩,(R u113 Z2508 113),Z3733⟩,⟨⟨(R Z907 u20 20),(R Z5655 u103 103),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1820,(R Z6971 u88 88),Z1820,Z1820⟩,(R u49 Z2682 49),(R (R (R Z4158 u14 14) u78 78) u103 103)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z5010,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u8 Z1217 8),Z6172,(R u8 Z1217 8),(R u8 Z1217 8)⟩,⟨Z2175,(R Z7476 u80 80),Z2175,Z2175⟩,(R Z2994 u124 124)⟩,⟨⟨(R u40 (R u8 Z363 8) 40),(R (R (R Z5140 u14 14) u78 78) u103 103),(R u40 (R u8 Z363 8) 40),(R u40 (R u8 Z363 8) 40)⟩,⟨(R u60 Z1432 60),Z6508,(R u60 Z1432 60),(R u60 Z1432 60)⟩,(R u109 Z2317 109),Z3427⟩,⟨⟨Z582,Z5449,Z582,Z582⟩,⟨Z1606,(R (R Z6787 u68 68) u80 80),Z1606,Z1606⟩,(R u49 Z2526 49),Z3799⟩,⟨⟨(R u84 Z970 84),(R Z5725 u103 103),(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1846,(R (R Z7117 u64 64) u88 88),Z1846,Z1846⟩,Z2774,Z4239⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z5062 u14 14) u78 78),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1330,(R Z6300 u80 80),Z1330,Z1330⟩,⟨(R u107 Z2220 107),(R (R Z7686 u64 64) u88 88),(R u107 Z2220 107),(R u107 Z2220 107)⟩,(R u60 Z3062 60)⟩,⟨⟨(R Z482 u14 14),(R (R (R Z5165 u14 14) u78 78) u103 103),(R Z482 u14 14),(R Z482 u14 14)⟩,⟨(R u29 Z1477 29),Z6580,(R u29 Z1477 29),(R u29 Z1477 29)⟩,(R u109 Z2356 109),Z3528⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z5522,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6830 u68 68),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,Z2574,Z3873⟩,⟨⟨(R u93 Z1070 93),Z5845,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1956,Z7254,Z1956,Z1956⟩,Z2810,Z4475⟩⟩,⟨⟨⟨(R u65 Z232 65),(R (R Z5097 u14 14) u78 78),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1360,Z6380,Z1360,Z1360⟩,⟨(R u107 Z2241 107),Z7749,(R u107 Z2241 107),(R u107 Z2241 107)⟩,(R (R Z3182 u61 61) u64 64)⟩,⟨⟨Z513,Z5220,Z513,Z513⟩,⟨(R u93 Z1498 93),Z6696,(R u93 Z1498 93),(R u93 Z1498 93)⟩,(R u109 (R u107 Z2421 107) 109),Z3616⟩,⟨⟨(R u8 Z786 8),Z5587,(R u8 Z786 8),(R u8 Z786 8)⟩,⟨Z1755,(R (R Z6873 u64 64) u68 68),Z1755,Z1755⟩,(R u113 Z2612 113),Z4094⟩,⟨⟨(R Z1142 u88 88),(R (R Z5984 u68 68) u88 88),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u40 Z2032 40),Z7383,(R u40 Z2032 40),(R u40 Z2032 40)⟩,(R u40 Z2856 40),(R (R Z4911 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4979,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1197 u88 88),(R (R Z6028 u64 64) u68 68),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u109 Z2116 109),(R Z7447 u80 80),(R u109 Z2116 109),(R u109 Z2116 109)⟩,(R u60 Z2959 60)⟩,⟨⟨(R (R Z348 u72 72) u103 103),(R (R Z5123 u14 14) u78 78),(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨Z1411,(R Z6468 u88 88),Z1411,Z1411⟩,⟨Z2283,(R Z7842 u64 64),Z2283,Z2283⟩,(R (R Z3315 u124 124) u127 127)⟩,⟨⟨Z567,(R Z5287 u103 103),Z567,Z567⟩,⟨(R u29 Z1564 29),(R Z6761 u68 68),(R u29 Z1564 29),(R u29 Z1564 29)⟩,(R u113 Z2512 113),Z3756⟩,⟨⟨(R u84 Z922 84),Z5668,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨(R u40 Z1824 40),(R Z7021 u64 64),(R u40 Z1824 40),(R u40 Z1824 40)⟩,Z2734,(R (R Z4163 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z5021 u103 103),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1278,Z6194,Z1278,Z1278⟩,⟨Z2179,(R (R Z7487 u64 64) u80 80),Z2179,Z2179⟩,Z2999⟩,⟨⟨(R u40 (R u8 Z368 8) 40),(R (R Z5146 u14 14) u78 78),(R u40 (R u8 Z368 8) 40),(R u40 (R u8 Z368 8) 40)⟩,⟨(R u84 Z1444 84),Z6524,(R u84 Z1444 84),(R u84 Z1444 84)⟩,(R u109 Z2321 109),Z3462⟩,⟨⟨Z588,(R Z5465 u103 103),Z588,Z588⟩,⟨(R Z1630 u64 64),(R (R (R Z6792 u64 64) u68 68) u80 80),(R Z1630 u64 64),(R Z1630 u64 64)⟩,(R u49 Z2531 49),Z3820⟩,⟨⟨Z988,Z5736,Z988,Z988⟩,⟨(R Z1865 u104 104),Z7183,(R Z1865 u104 104),(R Z1865 u104 104)⟩,Z2780,Z4334⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z5066 u14 14) u78 78),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1342,(R Z6328 u80 80),Z1342,Z1342⟩,⟨(R u107 Z2225 107),Z7712,(R u107 Z2225 107),(R u107 Z2225 107)⟩,(R u60 Z3072 60)⟩,⟨⟨Z495,(R (R Z5173 u14 14) u78 78),Z495,Z495⟩,⟨(R u93 Z1486 93),(R Z6600 u64 64),(R u93 Z1486 93),(R u93 Z1486 93)⟩,(R u109 Z2361 109),Z3564⟩,⟨⟨Z747,(R Z5534 u103 103),Z747,Z747⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6841 u68 68),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u49 Z2578 49),Z3878⟩,⟨⟨(R u93 Z1083 93),(R Z5958 u68 68),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1969,(R Z7291 u64 64),Z1969,Z1969⟩,(R Z2835 u127 127),Z4554⟩⟩,⟨⟨⟨Z283,(R (R Z5103 u14 14) u78 78),Z283,Z283⟩,⟨Z1369,Z6392,Z1369,Z1369⟩,⟨(R u60 Z2256 60),(R Z7767 u64 64),(R u60 Z2256 60),(R u60 Z2256 60)⟩,Z3198⟩,⟨⟨(R u107 Z542 107),(R Z5239 u103 103),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u29 Z1502 29),(R (R Z6716 u68 68) u80 80),(R u29 Z1502 29),(R u29 Z1502 29)⟩,Z2473,Z3632⟩,⟨⟨Z796,Z5601,Z796,Z796⟩,⟨Z1761,(R (R Z6882 u64 64) u68 68),Z1761,Z1761⟩,(R u113 Z2616 113),(R (R Z4134 u14 14) u78 78)⟩,⟨⟨Z1146,(R Z5992 u68 68),Z1146,Z1146⟩,⟨(R u40 Z2036 40),(R Z7406 u80 80),(R u40 Z2036 40),(R u40 Z2036 40)⟩,Z2871,(R (R Z4916 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4991,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1203,Z6064,Z1203,Z1203⟩,⟨Z2151,(R Z7454 u80 80),Z2151,Z2151⟩,Z2978⟩,⟨⟨(R Z352 u103 103),(R (R Z5129 u14 14) u78 78),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1416,(R Z6476 u88 88),Z1416,Z1416⟩,(R u45 Z2301 45),Z3333⟩,⟨⟨Z573,Z5303,Z573,Z573⟩,⟨(R u63 (R u29 Z1568 29) 63),(R Z6772 u68 68),(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,(R u113 Z2516 113),Z3762⟩,⟨⟨Z927,(R Z5680 u103 103),Z927,Z927⟩,⟨(R u40 Z1829 40),(R Z7075 u80 80),(R u40 Z1829 40),(R u40 Z1829 40)⟩,Z2749,(R (R Z4174 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5034 u103 103),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u93 Z1292 93),Z6228,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2184,Z7552,Z2184,Z2184⟩,(R u107 Z3041 107)⟩,⟨⟨(R u40 (R u8 Z372 8) 40),(R (R Z5152 u14 14) u78 78),(R u40 (R u8 Z372 8) 40),(R u40 (R u8 Z372 8) 40)⟩,⟨Z1451,Z6544,Z1451,Z1451⟩,(R u109 Z2325 109),Z3489⟩,⟨⟨Z601,Z5477,Z601,Z601⟩,⟨(R (R Z1653 u80 80) u88 88),(R (R Z6818 u68 68) u88 88),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,(R u113 Z2551 113),Z3854⟩,⟨⟨(R u84 Z1030 84),(R Z5764 u103 103),(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨(R (R Z1869 u68 68) u104 104),(R Z7195 u80 80),(R (R Z1869 u68 68) u104 104),(R (R Z1869 u68 68) u104 104)⟩,Z2785,Z4382⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z5088 u14 14) u78 78),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1349,(R (R Z6348 u64 64) u80 80),Z1349,Z1349⟩,⟨(R u107 Z2233 107),Z7721,(R u107 Z2233 107),(R u107 Z2233 107)⟩,(R (R u60 Z3078 60) u64 64)⟩,⟨⟨Z505,(R (R Z5185 u14 14) u78 78),Z505,Z505⟩,⟨(R u93 Z1490 93),Z6648,(R u93 Z1490 93),(R u93 Z1490 93)⟩,(R u45 Z2384 45),Z3575⟩,⟨⟨(R Z772 u80 80),Z5546,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1734,(R Z6849 u68 68),Z1734,Z1734⟩,(R u49 Z2588 49),Z3882⟩,⟨⟨Z1107,(R Z5966 u68 68),Z1107,Z1107⟩,⟨(R Z1973 u104 104),(R Z7300 u80 80),(R Z1973 u104 104),(R Z1973 u104 104)⟩,(R (R Z2839 u103 103) u127 127),Z4654⟩⟩,⟨⟨⟨(R Z296 u72 72),(R (R (R Z5107 u14 14) u78 78) u103 103),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1382,Z6408,Z1382,Z1382⟩,⟨Z2260,(R Z7796 u64 64),Z2260,Z2260⟩,(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩,⟨⟨Z546,(R Z5250 u103 103),Z546,Z546⟩,⟨(R u29 Z1509 29),(R (R Z6730 u64 64) u68 68),(R u29 Z1509 29),(R u29 Z1509 29)⟩,(R (R Z2485 u80 80) u104 104),Z3641⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z5610,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1788,(R Z6932 u80 80),Z1788,Z1788⟩,(R Z2651 u20 20),(R (R Z4143 u14 14) u78 78)⟩,⟨⟨Z1155,(R Z6004 u68 68),Z1155,Z1155⟩,⟨(R u40 (R u8 Z2040 8) 40),(R (R Z7427 u80 80) u88 88),(R u40 (R u8 Z2040 8) 40),(R u40 (R u8 Z2040 8) 40)⟩,(R (R Z2890 u88 88) u104 104),Z4923⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z5002,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1210,(R Z6112 u80 80),Z1210,Z1210⟩,⟨Z2166,(R Z7469 u80 80),Z2166,Z2166⟩,Z2990⟩,⟨⟨(R u8 Z359 8),(R (R Z5134 u14 14) u78 78),(R u8 Z359 8),(R u8 Z359 8)⟩,⟨(R u60 Z1423 60),(R Z6488 u88 88),(R u60 Z1423 60),(R u60 Z1423 60)⟩,(R u109 Z2313 109),Z3352⟩,⟨⟨Z578,Z5427,Z578,Z578⟩,⟨(R u93 Z1582 93),(R (R Z6782 u68 68) u80 80),(R u93 Z1582 93),(R u93 Z1582 93)⟩,Z2522,Z3771⟩,⟨⟨(R Z960 u20 20),Z5700,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1834,(R Z7107 u88 88),Z1834,Z1834⟩,Z2768,(R (R Z4183 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5058 u14 14) u78 78),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1321,(R Z6248 u88 88),Z1321,Z1321⟩,⟨Z2188,(R Z7639 u88 88),Z2188,Z2188⟩,(R u60 Z3055 60)⟩,⟨⟨(R u65 Z447 65),(R (R Z5158 u14 14) u78 78),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u29 Z1468 29),Z6560,(R u29 Z1468 29),(R u29 Z1468 29)⟩,(R u45 Z2331 45),Z3500⟩,⟨⟨(R Z615 u68 68),Z5489,(R Z615 u68 68),(R Z615 u68 68)⟩,⟨(R (R Z1657 u80 80) u88 88),(R (R Z6826 u68 68) u88 88),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,(R u113 Z2555 113),Z3861⟩,⟨⟨(R (R u84 (R Z1040 u68 68) 84) u88 88),(R Z5792 u103 103),(R (R u84 (R Z1040 u68 68) 84) u88 88),(R (R u84 (R Z1040 u68 68) 84) u88 88)⟩,⟨(R Z1920 u103 103),Z7212,(R Z1920 u103 103),(R Z1920 u103 103)⟩,(R u63 Z2795 63),Z4408⟩⟩,⟨⟨⟨(R u8 Z159 8),(R (R Z5092 u14 14) u78 78),(R u8 Z159 8),(R u8 Z159 8)⟩,⟨Z1356,Z6362,Z1356,Z1356⟩,⟨(R u107 Z2237 107),(R Z7732 u64 64),(R u107 Z2237 107),(R u107 Z2237 107)⟩,Z3158⟩,⟨⟨Z509,Z5212,Z509,Z509⟩,⟨(R u93 Z1494 93),Z6668,(R u93 Z1494 93),(R u93 Z1494 93)⟩,(R u45 Z2397 45),Z3596⟩,⟨⟨(R u8 Z782 8),(R Z5561 u103 103),(R u8 Z782 8),(R u8 Z782 8)⟩,⟨Z1749,(R Z6863 u68 68),Z1749,Z1749⟩,(R u113 Z2602 113),Z3886⟩,⟨⟨Z1116,(R Z5976 u68 68),Z1116,Z1116⟩,⟨(R u40 Z1984 40),Z7346,(R u40 Z1984 40),(R u40 Z1984 40)⟩,Z2847,(R (R Z4907 u14 14) u78 78)⟩⟩,⟨⟨⟨Z300,(R (R Z5113 u14 14) u78 78),Z300,Z300⟩,⟨Z1394,Z6444,Z1394,Z1394⟩,⟨(R u107 Z2269 107),(R Z7822 u64 64),(R u107 Z2269 107),(R u107 Z2269 107)⟩,(R u63 (R Z3237 u61 61) 63)⟩,⟨⟨(R u107 Z551 107),Z5261,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u93 Z1531 93),(R Z6743 u68 68),(R u93 Z1531 93),(R u93 Z1531 93)⟩,(R u49 Z2495 49),Z3651⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z5627 u103 103),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u107 Z1800 107),(R Z6941 u80 80),(R u107 Z1800 107),(R u107 Z1800 107)⟩,(R u84 Z2667 84),(R (R Z4152 u14 14) u78 78)⟩,⟨⟨Z1170,(R Z6012 u68 68),Z1170,Z1170⟩,⟨(R u40 (R u8 Z2045 8) 40),(R (R (R Z7433 u64 64) u80 80) u88 88),(R u40 (R u8 Z2045 8) 40),(R u40 (R u8 Z2045 8) 40)⟩,(R u113 Z2928 113),Z4930⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z4969,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1194,(R Z6022 u68 68),Z1194,Z1194⟩,⟨(R u40 (R u8 Z2050 8) 40),(R (R Z7443 u64 64) u80 80),(R u40 (R u8 Z2050 8) 40),(R u40 (R u8 Z2050 8) 40)⟩,Z2953⟩,⟨⟨Z340,(R (R (R Z5119 u14 14) u78 78) u103 103),Z340,Z340⟩,⟨Z1408,(R Z6458 u88 88),Z1408,Z1408⟩,⟨(R u107 Z2277 107),(R Z7832 u64 64),(R u107 Z2277 107),(R u107 Z2277 107)⟩,(R (R Z3311 u124 124) u127 127)⟩,⟨⟨Z559,Z5275,Z559,Z559⟩,⟨(R u29 Z1555 29),(R Z6753 u68 68),(R u29 Z1555 29),(R u29 Z1555 29)⟩,(R u113 Z2509 113),Z3735⟩,⟨⟨Z908,Z5658,Z908,Z908⟩,⟨Z1821,(R Z6975 u88 88),Z1821,Z1821⟩,(R u113 Z2708 113),(R (R (R Z4159 u14 14) u78 78) u103 103)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z5014,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u8 Z1221 8),Z6178,(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨Z2176,(R (R Z7478 u64 64) u80 80),Z2176,Z2176⟩,(R Z2995 u124 124)⟩,⟨⟨(R u8 Z365 8),(R (R Z5141 u14 14) u78 78),(R u8 Z365 8),(R u8 Z365 8)⟩,⟨Z1440,Z6512,Z1440,Z1440⟩,(R u109 Z2318 109),Z3434⟩,⟨⟨Z583,Z5459,Z583,Z583⟩,⟨Z1627,(R (R Z6788 u68 68) u80 80),Z1627,Z1627⟩,(R u49 Z2528 49),Z3810⟩,⟨⟨(R u84 Z971 84),(R Z5727 u103 103),(R u84 Z971 84),(R u84 Z971 84)⟩,⟨Z1847,Z7132,Z1847,Z1847⟩,Z2775,Z4314⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z5063 u14 14) u78 78),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1331,(R (R Z6302 u80 80) u88 88),Z1331,Z1331⟩,⟨(R u107 Z2222 107),(R (R Z7687 u64 64) u88 88),(R u107 Z2222 107),(R u107 Z2222 107)⟩,(R u60 Z3066 60)⟩,⟨⟨(R Z485 u14 14),(R (R (R Z5167 u14 14) u78 78) u103 103),(R Z485 u14 14),(R Z485 u14 14)⟩,⟨(R (R u29 Z1483 29) u61 61),Z6588,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,(R u109 Z2357 109),Z3540⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z5524 u103 103),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6832 u68 68),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,Z2575,Z3874⟩,⟨⟨(R u93 Z1076 93),Z5848,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1957,Z7275,Z1957,Z1957⟩,Z2817,Z4476⟩⟩,⟨⟨⟨(R u65 Z233 65),(R (R Z5098 u14 14) u78 78),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1362,Z6384,Z1362,Z1362⟩,⟨Z2242,(R Z7753 u64 64),Z2242,Z2242⟩,(R Z3183 u61 61)⟩,⟨⟨Z518,Z5224,Z518,Z518⟩,⟨(R u93 Z1499 93),Z6704,(R u93 Z1499 93),(R u93 Z1499 93)⟩,Z2435,Z3618⟩,⟨⟨Z787,Z5588,Z787,Z787⟩,⟨Z1756,(R Z6875 u68 68),Z1756,Z1756⟩,(R u113 Z2613 113),(R (R Z4122 u14 14) u78 78)⟩,⟨⟨(R Z1143 u88 88),(R Z5986 u68 68),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u40 Z2033 40),(R Z7387 u64 64),(R u40 Z2033 40),(R u40 Z2033 40)⟩,(R u40 Z2859 40),(R (R Z4912 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4980,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1198 u88 88),Z6048,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u109 (R u107 Z2121 107) 109),(R Z7448 u80 80),(R u109 (R u107 Z2121 107) 109),(R u109 (R u107 Z2121 107) 109)⟩,(R u60 Z2962 60)⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R (R Z5125 u14 14) u78 78),(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1412,(R Z6470 u88 88),Z1412,Z1412⟩,⟨Z2286,(R Z7852 u64 64),Z2286,Z2286⟩,(R Z3316 u124 124)⟩,⟨⟨Z569,(R Z5288 u103 103),Z569,Z569⟩,⟨(R u29 Z1565 29),(R (R Z6763 u64 64) u68 68),(R u29 Z1565 29),(R u29 Z1565 29)⟩,(R u113 Z2513 113),Z3758⟩,⟨⟨(R u84 Z923 84),Z5670,(R u84 Z923 84),(R u84 Z923 84)⟩,⟨(R u40 Z1825 40),Z7022,(R u40 Z1825 40),(R u40 Z1825 40)⟩,Z2742,(R (R Z4170 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z5029 u103 103),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u93 Z1281 93),Z6196,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2180,(R Z7505 u88 88),Z2180,Z2180⟩,(R u63 (R u60 Z3000 60) 63)⟩,⟨⟨(R u40 (R u8 Z369 8) 40),(R (R Z5148 u14 14) u78 78),(R u40 (R u8 Z369 8) 40),(R u40 (R u8 Z369 8) 40)⟩,⟨Z1445,Z6528,Z1445,Z1445⟩,(R u109 Z2322 109),Z3463⟩,⟨⟨Z591,Z5469,Z591,Z591⟩,⟨(R Z1631 u64 64),(R Z6801 u68 68),(R Z1631 u64 64),(R Z1631 u64 64)⟩,(R u49 Z2532 49),Z3823⟩,⟨⟨(R u84 Z1017 84),Z5743,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R (R Z1866 u68 68) u104 104),(R Z7187 u64 64),(R (R Z1866 u68 68) u104 104),(R (R Z1866 u68 68) u104 104)⟩,Z2781,Z4374⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z5068 u14 14) u78 78),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1344,(R Z6336 u80 80),Z1344,Z1344⟩,⟨(R u107 Z2229 107),Z7715,(R u107 Z2229 107),(R u107 Z2229 107)⟩,(R (R u60 Z3074 60) u64 64)⟩,⟨⟨Z499,(R (R Z5174 u14 14) u78 78),Z499,Z499⟩,⟨(R u93 Z1487 93),Z6632,(R u93 Z1487 93),(R u93 Z1487 93)⟩,(R u109 Z2363 109),Z3566⟩,⟨⟨Z748,Z5537,Z748,Z748⟩,⟨Z1712,(R Z6842 u68 68),Z1712,Z1712⟩,(R u49 Z2579 49),Z3879⟩,⟨⟨Z1095,(R Z5960 u68 68),Z1095,Z1095⟩,⟨Z1970,(R Z7292 u64 64),Z1970,Z1970⟩,(R Z2836 u103 103),Z4556⟩⟩,⟨⟨⟨Z292,(R (R Z5104 u14 14) u78 78),Z292,Z292⟩,⟨Z1370,Z6396,Z1370,Z1370⟩,⟨Z2257,Z7776,Z2257,Z2257⟩,Z3207⟩,⟨⟨Z543,Z5240,Z543,Z543⟩,⟨(R u29 Z1504 29),(R (R Z6719 u68 68) u88 88),(R u29 Z1504 29),(R u29 Z1504 29)⟩,(R Z2482 u104 104),Z3633⟩,⟨⟨(R u8 Z797 8),Z5603,(R u8 Z797 8),(R u8 Z797 8)⟩,⟨Z1762,(R (R Z6883 u64 64) u68 68),Z1762,Z1762⟩,(R u113 Z2617 113),(R (R Z4135 u14 14) u78 78)⟩,⟨⟨(R Z1147 u88 88),(R Z5994 u68 68),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u40 (R u8 Z2037 8) 40),(R Z7407 u80 80),(R u40 (R u8 Z2037 8) 40),(R u40 (R u8 Z2037 8) 40)⟩,Z2877,(R (R Z4917 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4992,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u8 Z1204 8),Z6080,(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨Z2156,(R Z7455 u80 80),Z2156,Z2156⟩,Z2979⟩,⟨⟨(R u8 Z355 8),(R (R (R Z5130 u14 14) u78 78) u103 103),(R u8 Z355 8),(R u8 Z355 8)⟩,⟨(R u60 Z1417 60),(R Z6480 u88 88),(R u60 Z1417 60),(R u60 Z1417 60)⟩,(R u45 Z2302 45),Z3339⟩,⟨⟨Z574,Z5420,Z574,Z574⟩,⟨(R u63 (R u29 Z1569 29) 63),(R Z6774 u68 68),(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,(R u113 Z2517 113),Z3763⟩,⟨⟨Z934,(R Z5682 u103 103),Z934,Z934⟩,⟨(R u40 Z1830 40),(R Z7078 u80 80),(R u40 Z1830 40),(R u40 Z1830 40)⟩,Z2755,(R (R Z4175 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5037,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u93 Z1293 93),(R Z6236 u80 80),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2185,(R Z7556 u64 64),Z2185,Z2185⟩,(R u107 Z3045 107)⟩,⟨⟨(R u40 (R u8 Z373 8) 40),(R (R Z5153 u14 14) u78 78),(R u40 (R u8 Z373 8) 40),(R u40 (R u8 Z373 8) 40)⟩,⟨(R u84 Z1453 84),Z6546,(R u84 Z1453 84),(R u84 Z1453 84)⟩,(R u109 Z2328 109),Z3495⟩,⟨⟨(R (R Z612 u68 68) u80 80),(R Z5481 u103 103),(R (R Z612 u68 68) u80 80),(R (R Z612 u68 68) u80 80)⟩,⟨(R Z1654 u88 88),(R (R Z6819 u68 68) u88 88),(R Z1654 u88 88),(R Z1654 u88 88)⟩,(R u113 Z2552 113),Z3858⟩,⟨⟨(R (R u84 (R Z1036 u68 68) 84) u88 88),(R Z5766 u103 103),(R (R u84 (R Z1036 u68 68) 84) u88 88),(R (R u84 (R Z1036 u68 68) 84) u88 88)⟩,⟨(R (R Z1870 u68 68) u104 104),(R Z7197 u80 80),(R (R Z1870 u68 68) u104 104),(R (R Z1870 u68 68) u104 104)⟩,Z2786,Z4384⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z5089 u14 14) u78 78),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1353,Z6352,Z1353,Z1353⟩,⟨(R u107 Z2234 107),(R Z7722 u64 64),(R u107 Z2234 107),(R u107 Z2234 107)⟩,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨(R Z506 u78 78),(R (R Z5188 u14 14) u78 78),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R u93 Z1491 93),Z6656,(R u93 Z1491 93),(R u93 Z1491 93)⟩,(R u63 (R u45 Z2385 45) 63),Z3589⟩,⟨⟨(R Z773 u80 80),Z5547,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1735,(R Z6850 u68 68),Z1735,Z1735⟩,(R u49 Z2589 49),Z3883⟩,⟨⟨Z1108,(R Z5968 u68 68),Z1108,Z1108⟩,⟨(R Z1974 u104 104),(R Z7302 u80 80),(R Z1974 u104 104),(R Z1974 u104 104)⟩,Z2840,Z4666⟩⟩,⟨⟨⟨(R (R Z297 u72 72) u78 78),(R (R Z5108 u14 14) u78 78),(R (R Z297 u72 72) u78 78),(R (R Z297 u72 72) u78 78)⟩,⟨Z1383,Z6412,Z1383,Z1383⟩,⟨(R u60 Z2261 60),Z7818,(R u60 Z2261 60),(R u60 Z2261 60)⟩,(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩,⟨⟨(R u107 Z547 107),Z5253,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R u93 Z1527 93),(R (R Z6733 u68 68) u80 80),(R u93 Z1527 93),(R u93 Z1527 93)⟩,(R (R Z2486 u80 80) u104 104),Z3642⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z5612,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R Z1789 u43 43),(R (R Z6934 u80 80) u88 88),(R Z1789 u43 43),(R Z1789 u43 43)⟩,Z2660,(R (R Z4146 u14 14) u78 78)⟩,⟨⟨Z1158,(R Z6006 u68 68),Z1158,Z1158⟩,⟨(R u40 Z2042 40),(R (R Z7429 u80 80) u88 88),(R u40 Z2042 40),(R u40 Z2042 40)⟩,(R (R Z2891 u88 88) u104 104),Z4926⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z5004 u103 103),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u8 Z1211 8),Z6116,(R u8 Z1211 8),(R u8 Z1211 8)⟩,⟨Z2170,(R Z7470 u80 80),Z2170,Z2170⟩,Z2991⟩,⟨⟨(R u40 (R u8 Z360 8) 40),(R (R Z5136 u14 14) u78 78),(R u40 (R u8 Z360 8) 40),(R u40 (R u8 Z360 8) 40)⟩,⟨Z1425,(R (R Z6492 u64 64) u88 88),Z1425,Z1425⟩,(R u109 Z2314 109),Z3357⟩,⟨⟨Z579,(R Z5435 u103 103),Z579,Z579⟩,⟨(R u93 Z1590 93),(R (R Z6783 u68 68) u80 80),(R u93 Z1590 93),(R u93 Z1590 93)⟩,(R u49 Z2523 49),Z3774⟩,⟨⟨(R u84 Z967 84),(R Z5709 u103 103),(R u84 Z967 84),(R u84 Z967 84)⟩,⟨(R u40 Z1835 40),(R Z7111 u88 88),(R u40 Z1835 40),(R u40 Z1835 40)⟩,Z2769,(R Z4223 u103 103)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5059 u14 14) u78 78),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1322,Z6256,Z1322,Z1322⟩,⟨(R u107 Z2217 107),(R (R Z7642 u64 64) u88 88),(R u107 Z2217 107),(R u107 Z2217 107)⟩,(R u60 Z3056 60)⟩,⟨⟨Z455,(R (R Z5160 u14 14) u78 78),Z455,Z455⟩,⟨(R u29 Z1469 29),Z6564,(R u29 Z1469 29),(R u29 Z1469 29)⟩,(R u45 Z2332 45),Z3503⟩,⟨⟨(R (R Z616 u68 68) u80 80),Z5492,(R (R Z616 u68 68) u80 80),(R (R Z616 u68 68) u80 80)⟩,⟨(R (R Z1658 u80 80) u88 88),(R (R Z6827 u68 68) u88 88),(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,(R u113 Z2556 113),Z3864⟩,⟨⟨(R (R u84 (R Z1041 u68 68) 84) u88 88),(R Z5819 u103 103),(R (R u84 (R Z1041 u68 68) 84) u88 88),(R (R u84 (R Z1041 u68 68) 84) u88 88)⟩,⟨Z1924,(R Z7235 u88 88),Z1924,Z1924⟩,(R u63 Z2796 63),Z4442⟩⟩,⟨⟨⟨(R Z165 u20 20),(R (R Z5093 u14 14) u78 78),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1357,Z6364,Z1357,Z1357⟩,⟨(R u107 Z2238 107),Z7734,(R u107 Z2238 107),(R u107 Z2238 107)⟩,(R (R Z3179 u61 61) u64 64)⟩,⟨⟨(R Z510 u78 78),Z5213,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u93 Z1495 93),(R Z6670 u64 64),(R u93 Z1495 93),(R u93 Z1495 93)⟩,(R u63 (R u45 Z2398 45) 63),Z3613⟩,⟨⟨Z783,(R Z5562 u103 103),Z783,Z783⟩,⟨Z1750,(R Z6864 u68 68),Z1750,Z1750⟩,(R u113 Z2603 113),(R (R Z4050 u14 14) u78 78)⟩,⟨⟨Z1138,(R Z5978 u68 68),Z1138,Z1138⟩,⟨(R u40 Z1987 40),Z7357,(R u40 Z1987 40),(R u40 Z1987 40)⟩,(R u40 Z2850 40),(R (R Z4908 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u8 Z308 8),(R (R Z5115 u14 14) u78 78),(R u8 Z308 8),(R u8 Z308 8)⟩,⟨Z1395,(R Z6448 u64 64),Z1395,Z1395⟩,⟨(R u107 Z2270 107),Z7823,(R u107 Z2270 107),(R u107 Z2270 107)⟩,Z3304⟩,⟨⟨Z555,Z5263,Z555,Z555⟩,⟨(R u93 Z1533 93),(R Z6745 u68 68),(R u93 Z1533 93),(R u93 Z1533 93)⟩,(R u49 Z2505 49),Z3708⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5633,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1814 u103 103),(R Z6943 u80 80),(R Z1814 u103 103),(R Z1814 u103 103)⟩,(R u84 Z2670 84),(R (R Z4155 u14 14) u78 78)⟩,⟨⟨Z1172,(R Z6014 u68 68),Z1172,Z1172⟩,⟨(R u40 (R u8 Z2046 8) 40),(R Z7437 u80 80),(R u40 (R u8 Z2046 8) 40),(R u40 (R u8 Z2046 8) 40)⟩,(R u113 Z2933 113),Z4932⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21119 ok21119)
