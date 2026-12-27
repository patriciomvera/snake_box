import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1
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
private def s31358 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3227973) (lf 57349) (lf 57349)) (node (lf 55528894308389) (lf 112159850332176) (lf 55528894308389) (lf 55528894308389)) (node (lf 565315) (lf 8265060189303468556360) (lf 565315) (lf 565315)) (node (lf 1892547) (lf 8560172032700990390284) (lf 1892547) (lf 1892547))) (node (node (lf 9740205138888510980100) (lf 3219847) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 61026049810471) (lf 8855355975473992138780) (lf 61026049810471) (lf 61026049810471)) (node (lf 1044953874296258756) (lf 1130537656821645332) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 16040960235) (lf 135250937036836) (lf 16040960235) (lf 16040960235))) (node (node (lf 11745239183) (lf 1335336) (lf 11745239183) (lf 11745239183)) (node (lf 134702591025317) (lf 11677319208) (lf 134702591025317) (lf 134702591025317)) (node (lf 14430134419) (lf 1130531062973005892) (lf 14430134419) (lf 14430134419)) (node (lf 134706416615604) (lf 1153012775078117412) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 14429642887) (lf 15033983072) (lf 14429642887) (lf 14429642887)) (node (lf 516139) (lf 98967723868206) (lf 516139) (lf 516139)) (node (lf 1827037) (lf 6789149491433807593480) (lf 1827037) (lf 1827037)) (node (lf 3375377) (lf 1153055657374416952) (lf 3375377) (lf 3375377)))) (node (node (node (lf 1335443) (lf 3211601) (lf 1335443) (lf 1335443)) (node (lf 88859811120685952419553314) (lf 810733698323644444) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 8412634141899923931268) (lf 1130480481410842632) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 6778560549) (lf 101164599672846) (lf 6778560549) (lf 6778560549))) (node (node (lf 11476787339) (lf 1080971122617221136) (lf 11476787339) (lf 11476787339)) (node (lf 131403384938639) (lf 6641602572536254922782) (lf 131403384938639) (lf 131403384938639)) (node (lf 59928820162635) (lf 15570526312) (lf 59928820162635) (lf 59928820162635)) (node (lf 1080994218401956012) (lf 130854232637496) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 1225023080250851340) (lf 963865988708352046) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 65424767508519) (lf 1080969471201902632) (lf 65424767508519) (lf 65424767508519)) (node (lf 48934106488855) (lf 138004279394384) (lf 48934106488855) (lf 48934106488855)) (node (lf 7986913385) (lf 1153030367264423972) (lf 7986913385) (lf 7986913385))) (node (node (lf 14563844233) (lf 6641539514444890226704) (lf 14563844233) (lf 14563844233)) (node (lf 2056363) (lf 7084369478396991160372) (lf 2056363) (lf 2056363)) (node (lf 6510321741) (lf 8707745983091911983112) (lf 6510321741) (lf 6510321741)) (node (lf 3473695) (lf 8781695121958818873412) (lf 3473695) (lf 3473695)))) (node (node (node (lf 13221568645) (lf 3375457) (lf 13221568645) (lf 13221568645)) (node (lf 31338833158153) (lf 8855211860285916020764) (lf 31338833158153) (lf 31338833158153)) (node (lf 1646665) (lf 1130531058946473992) (lf 1646665) (lf 1646665)) (node (lf 7449927719) (lf 134150351650836) (lf 7449927719) (lf 7449927719))) (node (node (lf 95117487743115) (lf 918823944650850332) (lf 95117487743115) (lf 95117487743115)) (node (lf 131954281660560) (lf 7084369466302363254814) (lf 131954281660560) (lf 131954281660560)) (node (lf 130305886822541) (lf 1130512369127571492) (lf 130305886822541) (lf 130305886822541)) (node (lf 62129856913489) (lf 135253218738246) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 7748434236364146507923) (lf 900819985864613942) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 100617327796375) (lf 16107044904) (lf 100617327796375) (lf 100617327796375)) (node (lf 135804116066455) (lf 1130538762775740532) (lf 135804116066455) (lf 135804116066455)) (node (lf 2056427) (lf 1153022670817132582) (lf 2056427) (lf 2056427))) (node (node (lf 1286173) (lf 7084324422609508073488) (lf 1286173) (lf 1286173)) (node (lf 864795044384964764) (lf 8855446060660679245876) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 15101321431) (lf 8707836055084459556872) (lf 15101321431) (lf 15101321431)) (node (lf 3375405) (lf 9076843028238220197958) (lf 3375405) (lf 3375405)))) (node (node (node (lf 2617434119) (lf 3309933) (lf 2617434119) (lf 2617434119)) (node (lf 1417261) (lf 7084369465202851627036) (lf 1417261) (lf 1417261)) (node (lf 57729259970569) (lf 1130533258238197772) (lf 57729259970569) (lf 57729259970569)) (node (lf 57731139051561) (lf 17181098006) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 7527046280383705464964) (lf 918841536971112478) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 31339638579237) (lf 8855355976573503766558) (lf 31339638579237) (lf 31339638579237)) (node (lf 1071978770662473870) (lf 140754334040102) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 1153054011731837160) (lf 134155988795496) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 1237015) (lf 963880284506996808) (lf 1237015) (lf 1237015)) (node (lf 4362543159) (lf 7527136367765052981292) (lf 4362543159) (lf 4362543159)) (node (lf 729161) (lf 107761266884616) (lf 729161) (lf 729161)) (node (lf 3195139) (lf 9076680890955053170744) (lf 3195139) (lf 3195139))) (node (node (lf 86441664369572064459407374) (lf 8264961079325340647440) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 12819292319) (lf 8855401025763917086774) (lf 12819292319) (lf 12819292319)) (node (lf 123709958095064) (lf 108861046964236) (lf 123709958095064) (lf 123709958095064)) (node (lf 3277113) (lf 9003056061838852423768) (lf 3277113) (lf 3277113))))) (node (node (node (node (lf 1106053) (lf 3211591) (lf 1106053) (lf 1106053)) (node (lf 88255274414891845003001860) (lf 131951059927056) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1614019) (lf 8855401035659521736776) (lf 1614019) (lf 1614019)) (node (lf 1925283) (lf 1044912086343876620) (lf 1925283) (lf 1925283))) (node (node (lf 9740205152083120300036) (lf 3408255) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 11142328850567594852390) (lf 8855446047466539712540) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 1044953874296258696) (lf 16845668388) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 62129722466349) (lf 11140726822) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 96217938911367) (lf 819749701120606252) (lf 96217938911367) (lf 96217938911367)) (node (lf 134702859460757) (lf 1008905279020367912) (lf 134702859460757) (lf 134702859460757)) (node (lf 5973254165) (lf 1130538759554515012) (lf 5973254165) (lf 5973254165)) (node (lf 974963) (lf 8707691955289546227748) (lf 974963) (lf 974963))) (node (node (lf 118209782145171) (lf 5829873768000938803216) (lf 118209782145171) (lf 118209782145171)) (node (lf 1564861) (lf 100067235512366) (lf 1564861) (lf 1564861)) (node (lf 1810587) (lf 8707610875103090622472) (lf 1810587) (lf 1810587)) (node (lf 3195157) (lf 8560181070686570725444) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1409359877) (lf 3391829) (lf 1409359877) (lf 1409359877)) (node (lf 100617059360903) (lf 918820090991149084) (lf 100617059360903) (lf 100617059360903)) (node (lf 56630687899719) (lf 16845438984) (lf 56630687899719) (lf 56630687899719)) (node (lf 15638241445) (lf 129751902421006) (lf 15638241445) (lf 15638241445))) (node (node (lf 24740957888523) (lf 13087408144) (lf 24740957888523) (lf 24740957888523)) (node (lf 16174669997) (lf 8855211861385427648542) (lf 16174669997) (lf 16174669997)) (node (lf 44535388872717) (lf 15973179502) (lf 44535388872717) (lf 44535388872717)) (node (lf 7584210991) (lf 108864805060676) (lf 7584210991) (lf 7584210991))) (node (node (lf 9731956877) (lf 13087653934) (lf 9731956877) (lf 9731956877)) (node (lf 65425170161703) (lf 1008916274136809512) (lf 65425170161703) (lf 65425170161703)) (node (lf 103367511432038939215151174) (lf 1130531064315183192) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 7986815033) (lf 9076770951952484466724) (lf 7986815033) (lf 7986815033))) (node (node (lf 118757323341960) (lf 8855148803294062952464) (lf 118757323341960) (lf 118757323341960)) (node (lf 4362575925) (lf 7527136372163099492404) (lf 4362575925) (lf 4362575925)) (node (lf 6241755165) (lf 7969885227341442498568) (lf 6241755165) (lf 6241755165)) (node (lf 3195173) (lf 8781713136357328388164) (lf 3195173) (lf 3195173)))) (node (node (node (lf 11074183301) (lf 3490145) (lf 11074183301) (lf 11074183301)) (node (lf 10920724715757726105608) (lf 7527055294175667142684) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 40136939708425) (lf 1130538755527983112) (lf 40136939708425) (lf 40136939708425)) (node (lf 16577798375) (lf 882786896194338836) (lf 16577798375) (lf 16577798375))) (node (node (lf 86321394720901) (lf 10469531676) (lf 86321394720901) (lf 86321394720901)) (node (lf 3557187603) (lf 100066161770526) (lf 3557187603) (lf 3557187603)) (node (lf 1062970472097464460) (lf 1130537657895387172) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 1657386792662138960) (lf 15838576720) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 29139004465157) (lf 12214362166) (lf 29139004465157) (lf 29139004465157)) (node (lf 135801968320663) (lf 7084360466799689891884) (lf 135801968320663) (lf 135801968320663)) (node (lf 9076770979996205891734) (lf 7969624018563054534664) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 210014640521278) (lf 9076689888258703278118) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 103914386137229) (lf 94567664025616) (lf 103914386137229) (lf 103914386137229)) (node (lf 4362592287) (lf 7527136373262611120182) (lf 4362592287) (lf 4362592287)) (node (lf 14967038111) (lf 9003056017858387312648) (lf 14967038111) (lf 14967038111)) (node (lf 3359023) (lf 1062968266563715152) (lf 3359023) (lf 3359023)))) (node (node (node (lf 10134560903) (lf 3309935) (lf 10134560903) (lf 10134560903)) (node (lf 11068532865973856059404) (lf 8264961085922410414108) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 57730333745161) (lf 16845488142) (lf 57730333745161) (lf 57730333745161)) (node (lf 7047028777) (lf 1153049058022850582) (lf 7047028777) (lf 7047028777))) (node (node (lf 1171471) (lf 10603749406) (lf 1171471) (lf 1171471)) (node (lf 64325255864341) (lf 123155906297886) (lf 64325255864341) (lf 64325255864341)) (node (lf 62128917192781) (lf 1044936279022436408) (lf 62128917192781) (lf 62128917192781)) (node (lf 16443662547) (lf 134156257230956) (lf 16443662547) (lf 16443662547))) (node (node (lf 10256632915856606773254) (lf 963882483530252364) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 3825639465) (lf 8265042159511796252716) (lf 3825639465) (lf 3825639465)) (node (lf 14564384969) (lf 127552476479496) (lf 14564384969) (lf 14564384969)) (node (lf 3293443) (lf 1062950674377605176) (lf 3293443) (lf 3293443))) (node (node (lf 999903581552459918) (lf 7527136352371890192400) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 1441187619047702584) (lf 131953610063926) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 140752589652184) (lf 129751768203276) (lf 140752589652184) (lf 140752589652184)) (node (lf 3506491) (lf 9076897081329353392216) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 1597573) (lf 3342663) (lf 1597573) (lf 1597573)) (node (lf 810742502000967812) (lf 7084261378811794538524) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 1613893) (lf 131954818023496) (lf 1613893) (lf 1613893)) (node (lf 7315726437) (lf 8707836057283482812428) (lf 7315726437) (lf 7315726437))) (node (node (lf 13490004101) (lf 3539327) (lf 13490004101) (lf 13490004101)) (node (lf 11745452199) (lf 783713199668396062) (lf 11745452199) (lf 11745452199)) (node (lf 5167996939) (lf 13154607172) (lf 5167996939) (lf 5167996939)) (node (lf 132507057873101) (lf 130853024677926) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 6420178585566483398790) (lf 918841537910636588) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 9002857885867424759956) (lf 900819985864507432) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 12544200349672228290580) (lf 1130522267014070342) (lf 12544200349672228290580) (lf 12544200349672228290580)) (node (lf 7986896983) (lf 7305793448880598712356) (lf 7986896983) (lf 7986896983))) (node (node (lf 7896026205551422750854) (lf 7084252365015470014480) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 2056381) (lf 105564793733166) (lf 2056381) (lf 2056381)) (node (lf 1826971) (lf 8560117987306438590472) (lf 1826971) (lf 1826971)) (node (lf 3375389) (lf 1044942872669454404) (lf 3375389) (lf 3375389)))) (node (node (node (lf 2483134469) (lf 3424599) (lf 2483134469) (lf 2483134469)) (node (lf 1035927981061849222) (lf 10469310492) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 98531217821732469624815622) (lf 1130494775062216712) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16443547845) (lf 6789149494732342476814) (lf 16443547845) (lf 16443547845))) (node (node (lf 42334217707533) (lf 89620666974236) (lf 42334217707533) (lf 42334217707533)) (node (lf 12953428113) (lf 7895990176750040891422) (lf 12953428113) (lf 12953428113)) (node (lf 100344237589254090412032012) (lf 16510050422) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16175194347) (lf 129755526299716) (lf 16175194347) (lf 16175194347))) (node (node (lf 1543675923) (lf 900818886352986164) (lf 1543675923) (lf 1543675923)) (node (lf 93696104730989123407855638) (lf 1008918473160097832) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 103367511432038389123694614) (lf 1130533264412213352) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 7852466233) (lf 1153049058962374692) (lf 7852466233) (lf 7852466233))) (node (node (lf 118759605043336) (lf 864770297587630096) (lf 118759605043336) (lf 118759605043336)) (node (lf 4094074909) (lf 105565196386356) (lf 4094074909) (lf 4094074909)) (node (lf 123160135041180) (lf 1153030365385375752) (lf 123160135041180) (lf 123160135041180)) (node (lf 3162407) (lf 972886377069412422) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1105927) (lf 3195235) (lf 1105927) (lf 1105927)) (node (lf 1400875) (lf 6715425576528734748700) (lf 1400875) (lf 1400875)) (node (lf 57730333745223) (lf 10403020812) (lf 57730333745223) (lf 57730333745223)) (node (lf 16040911047) (lf 90170020102166) (lf 16040911047) (lf 16040911047))) (node (node (lf 112710479126669) (lf 783715955963707422) (lf 112710479126669) (lf 112710479126669)) (node (lf 12282405043) (lf 8855301933377975222302) (lf 12282405043) (lf 12282405043)) (node (lf 13624729743) (lf 1130511269750145062) (lf 13624729743) (lf 13624729743)) (node (lf 16175194349) (lf 127557845188696) (lf 16175194349) (lf 16175194349))) (node (node (lf 10537312403) (lf 963877535526600768) (lf 10537312403) (lf 10537312403)) (node (lf 9076626847213796245654) (lf 8264952087519248678956) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 6510288983) (lf 8559928836122088685576) (lf 6510288983) (lf 6510288983)) (node (lf 17248944352) (lf 8560262118987189125158) (lf 17248944352) (lf 17248944352))) (node (node (lf 990895282651873428) (lf 6715425569931664982032) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 516151) (lf 7527172402059630149686) (lf 516151) (lf 516151)) (node (lf 12986944728738600517712) (lf 1153055654153191432) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3277107) (lf 1062977062656868432) (lf 3277107) (lf 3277107)))) (node (node (node (lf 11208351879) (lf 3457393) (lf 11208351879) (lf 11208351879)) (node (lf 12684992677) (lf 8265006121918684200988) (lf 12684992677) (lf 12684992677)) (node (lf 110514274869385) (lf 1130531059349127182) (lf 110514274869385) (lf 110514274869385)) (node (lf 1080992019110461640) (lf 107763145932836) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 25840603750407) (lf 98966985670696) (lf 25840603750407) (lf 25840603750407)) (node (lf 101716973740197) (lf 864785690750451752) (lf 101716973740197) (lf 101716973740197)) (node (lf 53331750363153) (lf 1130538758749208632) (lf 53331750363153) (lf 53331750363153)) (node (lf 16309182643) (lf 17181818990) (lf 16309182643) (lf 16309182643))) (node (node (lf 10256777044239291965446) (lf 13690830915) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 12416639157) (lf 8855401020266358947884) (lf 12416639157) (lf 12416639157)) (node (lf 761939) (lf 17180983304) (lf 761939) (lf 761939)) (node (lf 3547567) (lf 8560262128882793775160) (lf 3547567) (lf 3547567))) (node (node (lf 352291) (lf 105562780467216) (lf 352291) (lf 352291)) (node (lf 175926223028280) (lf 109964048269376) (lf 175926223028280) (lf 175926223028280)) (node (lf 106994141370981130044981282) (lf 6789140486433576091660) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3408193) (lf 1153051262549065832) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 1597575) (lf 3391821) (lf 1597575) (lf 1597575)) (node (lf 8412526040113556504708) (lf 8855148809891132719132) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 112713432342661) (lf 123159664394326) (lf 112713432342661) (lf 112713432342661)) (node (lf 7315693637) (lf 1153055654421626892) (lf 7315693637) (lf 7315693637))) (node (node (lf 1006739467) (lf 900827137522073616) (lf 1006739467) (lf 1006739467)) (node (lf 11745419407) (lf 900806791724859422) (lf 11745419407) (lf 11745419407)) (node (lf 1925323) (lf 1269840) (lf 1925323) (lf 1925323)) (node (lf 132507057627309) (lf 12348686392) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 44531361898505) (lf 13087637548) (lf 44531361898505) (lf 44531361898505)) (node (lf 1499191) (lf 12214255656) (lf 1499191) (lf 1499191)) (node (lf 1761367) (lf 1130534361642156102) (lf 1761367) (lf 1761367)) (node (lf 135805928259766) (lf 7969885242734605287460) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 12416376969) (lf 8855139796094808195088) (lf 12416376969) (lf 12416376969)) (node (lf 2056383) (lf 117659421818926) (lf 2056383) (lf 2056383)) (node (lf 1663131) (lf 7305793433487435923464) (lf 1663131) (lf 1663131)) (node (lf 3490077) (lf 140750642348100) (lf 3490077) (lf 3490077)))) (node (node (node (lf 4630814725) (lf 3440987) (lf 4630814725) (lf 4630814725)) (node (lf 57727112241189) (lf 7084324429206577840156) (lf 57727112241189) (lf 57727112241189)) (node (lf 15503909063) (lf 1130512367248523272) (lf 15503909063) (lf 15503909063)) (node (lf 7047274567) (lf 9076897040647423164430) (lf 7047274567) (lf 7047274567))) (node (node (lf 42334217805837) (lf 819740898585133084) (lf 42334217805837) (lf 42334217805837)) (node (lf 105564794618000) (lf 7527082316872943042590) (lf 105564794618000) (lf 105564794618000)) (node (lf 130305886871749) (lf 2097403) (lf 130305886871749) (lf 130305886871749)) (node (lf 1080995317913796782) (lf 13288210502) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 12013707411) (lf 12080144436) (lf 12013707411) (lf 12013707411)) (node (lf 105015777091751) (lf 1080981565829988392) (lf 105015777091751) (lf 105015777091751)) (node (lf 135804250415303) (lf 1130534364192292972) (lf 135804250415303) (lf 135804250415303)) (node (lf 1693418338862694456) (lf 1153056755543883812) (lf 1693418338862694456) (lf 1693418338862694456))) (node (node (lf 1286299) (lf 1008885487810969616) (lf 1286299) (lf 1286299)) (node (lf 12953559197) (lf 8265060178308352278580) (lf 12953559197) (lf 12953559197)) (node (lf 6510338079) (lf 1098953083654373384) (lf 6510338079) (lf 6510338079)) (node (lf 3326247) (lf 8560262136579375169606) (lf 3326247) (lf 3326247)))) (node (node (node (lf 4764803079) (lf 3309929) (lf 4764803079) (lf 4764803079)) (node (lf 11745452171) (lf 7896017197248293535772) (lf 11745452171) (lf 11745452171)) (node (lf 57729796874309) (lf 1130511268005314572) (lf 57729796874309) (lf 57729796874309)) (node (lf 15503777959) (lf 118757322850326) (lf 15503777959) (lf 15503777959))) (node (node (lf 112711552835717) (lf 878301993499017246) (lf 112711552835717) (lf 112711552835717)) (node (lf 16308953267) (lf 8265042151815214858270) (lf 16308953267) (lf 16308953267)) (node (lf 122059348295822) (lf 1130533259983028262) (lf 122059348295822) (lf 122059348295822)) (node (lf 141303419347177) (lf 135254426697816) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 12147990677) (lf 12885450816) (lf 12147990677) (lf 12147990677)) (node (lf 35737953558581) (lf 7379517379178834346028) (lf 35737953558581) (lf 35737953558581)) (node (lf 6510288983) (lf 8559955857719852957704) (lf 6510288983) (lf 6510288983)) (node (lf 141303352131776) (lf 1153049059096592422) (lf 141303352131776) (lf 141303352131776))) (node (node (lf 10551816850382935736334) (lf 8264952072126085890064) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 12953575607) (lf 7896125297933001785398) (lf 12953575607) (lf 12953575607)) (node (lf 1585320401323098192) (lf 90169349013516) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3408183) (lf 140753058463824) (lf 3408183) (lf 3408183)))) (node (node (node (lf 13356032135) (lf 3449251) (lf 13356032135) (lf 13356032135)) (node (lf 15906218125) (lf 8855337961075482624028) (lf 15906218125) (lf 15906218125)) (node (lf 128107668906181) (lf 1130504671472320532) (lf 128107668906181) (lf 128107668906181)) (node (lf 1925227) (lf 127554355527716) (lf 1925227) (lf 1925227))) (node (node (lf 87420906365063) (lf 109964249595944) (lf 87420906365063) (lf 87420906365063)) (node (lf 134702322573461) (lf 864786790262095912) (lf 134702322573461) (lf 134702322573461)) (node (lf 12396716465226405969936) (lf 107762542051396) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 958517) (lf 6789149506826970382372) (lf 958517) (lf 958517))) (node (node (lf 10671546503) (lf 14362001475) (lf 10671546503) (lf 10671546503)) (node (lf 516157) (lf 131952938975276) (lf 516157) (lf 516157)) (node (lf 778315) (lf 8560027915313891016712) (lf 778315) (lf 778315)) (node (lf 3326217) (lf 9003056044246666379320) (lf 3326217) (lf 3326217))) (node (node (lf 1400995) (lf 8855337954478412857360) (lf 1400995) (lf 1400995)) (node (lf 12953559225) (lf 8855401031261475225664) (lf 12953559225) (lf 12953559225)) (node (lf 1876163) (lf 7231952416195958210572) (lf 1876163) (lf 1876163)) (node (lf 3522881) (lf 1153056760107286632) (lf 3522881) (lf 3522881)))))) (node (node (node (node (node (lf 155655) (lf 3293509) (lf 155655) (lf 155655)) (node (lf 29140078338053) (lf 8265105194513416765456) (lf 29140078338053) (lf 29140078338053)) (node (lf 581699) (lf 8855355999663247949896) (lf 581699) (lf 581699)) (node (lf 1892515) (lf 1153029266142167052) (lf 1892515) (lf 1892515))) (node (node (lf 79791760605864921497911300) (lf 3416479) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 61026049810447) (lf 112160655638556) (lf 61026049810447) (lf 61026049810447)) (node (lf 972888033719779464) (lf 140754333892628) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 16040943819) (lf 17181212708) (lf 16040943819) (lf 16040943819))) (node (node (lf 96217938911371) (lf 1597480) (lf 96217938911371) (lf 96217938911371)) (node (lf 134702591025301) (lf 819754091852234792) (lf 134702591025301) (lf 134702591025301)) (node (lf 16309182611) (lf 1130533261996294212) (lf 16309182611) (lf 16309182611)) (node (lf 134706416615604) (lf 7305739405685070168100) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 14429905047) (lf 16107462768) (lf 14429905047) (lf 14429905047)) (node (lf 516123) (lf 7084369475098456277038) (lf 516123) (lf 516123)) (node (lf 1810643) (lf 747672310303211528) (lf 1810643) (lf 1810643)) (node (lf 3457297) (lf 1153056756886061112) (lf 3457297) (lf 3457297)))) (node (node (node (lf 1597587) (lf 3244369) (lf 1597587) (lf 1597587)) (node (lf 88859811084653856798556166) (lf 819740897712603164) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1026930679425286276) (lf 1130481580922486792) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 15906709733) (lf 108861181181966) (lf 15906709733) (lf 15906709733))) (node (node (lf 13624270987) (lf 9663963152) (lf 13624270987) (lf 13624270987)) (node (lf 8781505959233624260750) (lf 7084324430306089467934) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 59928551710733) (lf 16846225512) (lf 59928551710733) (lf 59928551710733)) (node (lf 1067481769849749676) (lf 134152767569976) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 1225023080250851336) (lf 1008901984982138926) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 65424767508503) (lf 12885426216) (lf 65424767508503) (lf 65424767508503)) (node (lf 65426915254295) (lf 138004547862608) (lf 65426915254295) (lf 65426915254295)) (node (lf 7986913369) (lf 8560262117887677497380) (lf 7986913369) (lf 7986913369))) (node (node (lf 14564139157) (lf 7084261372214724771856) (lf 14564139157) (lf 14564139157)) (node (lf 2056347) (lf 8264961099116549947444) (lf 2056347) (lf 2056347)) (node (lf 6510321693) (lf 9076680864566774104072) (lf 6510321693) (lf 6510321693)) (node (lf 3490079) (lf 9003056050843736145988) (lf 3490079) (lf 3490079)))) (node (node (node (lf 10000375941) (lf 3408225) (lf 10000375941) (lf 10000375941)) (node (lf 57728185999397) (lf 94568469331996) (lf 57728185999397) (lf 57728185999397)) (node (lf 44535120453701) (lf 1130533257969762312) (lf 44535120453701) (lf 44535120453701)) (node (lf 7986798631) (lf 135249863294996) (lf 7986798631) (lf 7986798631))) (node (node (lf 112709673787531) (lf 963856087936163868) (lf 112709673787531) (lf 112709673787531)) (node (lf 131954281644176) (lf 7379517371482252951582) (lf 131954281644176) (lf 131954281644176)) (node (lf 1062970472097464516) (lf 1044925283906158628) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 62129722695761) (lf 17181491270) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1220629) (lf 963870381587324982) (lf 1220629) (lf 1220629)) (node (lf 135801968418983) (lf 7527055302971760164908) (lf 135801968418983) (lf 135801968418983)) (node (lf 9076798002144061571270) (lf 140754334679156) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 7986864191) (lf 882796791798988838) (lf 7986864191) (lf 7986864191))) (node (node (lf 10478164998020038606868) (lf 7379472327789397770256) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 1564735) (lf 123157382692916) (lf 1564735) (lf 1564735)) (node (lf 1843423) (lf 1153040260990173192) (lf 1843423) (lf 1843423)) (node (lf 3391789) (lf 1153049061244076102) (lf 3391789) (lf 3391789)))) (node (node (node (lf 4764917767) (lf 3162479) (lf 4764917767) (lf 4764917767)) (node (lf 59926403915789) (lf 7379517370382741323804) (lf 59926403915789) (lf 59926403915789)) (node (lf 57730333810761) (lf 1130537656284774412) (lf 57730333810761) (lf 57730333810761)) (node (lf 7584161865) (lf 6789140491931134230550) (lf 7584161865) (lf 7584161865))) (node (node (lf 7527046286980976582794) (lf 963857187447791646) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 29140480991253) (lf 112160789856286) (lf 29140480991253) (lf 29140480991253)) (node (lf 53331750395977) (lf 1130511270958104632) (lf 53331750395977) (lf 53331750395977)) (node (lf 1990771) (lf 135255500439656) (lf 1990771) (lf 1990771))) (node (node (lf 30238650327059) (lf 13423108168) (lf 30238650327059) (lf 30238650327059)) (node (lf 3825655849) (lf 7896071249239915102252) (lf 3825655849) (lf 3825655849)) (node (lf 6510288969) (lf 108860778528776) (lf 6510288969) (lf 6510288969)) (node (lf 3219847) (lf 9076689898154307928120) (lf 3219847) (lf 3219847))) (node (node (lf 855771350710796430) (lf 8855256889685120040976) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 12819226783) (lf 117659958689846) (lf 12819226783) (lf 12819226783)) (node (lf 1153045214564942040) (lf 9395896332) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3359035) (lf 9076843038133824847960) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 1138821) (lf 3227975) (lf 1138821) (lf 1138821)) (node (lf 88255274414894044026257412) (lf 711654505716105244) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1630403) (lf 117661166649416) (lf 1630403) (lf 1630403)) (node (lf 1990851) (lf 1062926485121794060) (lf 1990851) (lf 1990851))) (node (node (lf 9731907719) (lf 3441023) (lf 9731907719) (lf 9731907719)) (node (lf 11142328842320922066958) (lf 123155772080156) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 1044953874296242312) (lf 11141341222) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 59930162339885) (lf 118758396592166) (lf 59930162339885) (lf 59930162339885))) (node (node (lf 10671480967) (lf 864785697394393132) (lf 10671480967) (lf 10671480967)) (node (lf 134702322458773) (lf 1080962874132037672) (lf 134702322458773) (lf 134702322458773)) (node (lf 7852466197) (lf 140754334285892) (lf 7852466197) (lf 7852466197)) (node (lf 974935) (lf 9002839860469435924516) (lf 974935) (lf 974935))) (node (node (lf 100615985488007) (lf 702640709391581200) (lf 100615985488007) (lf 100615985488007)) (node (lf 1548467) (lf 7527136368864564609070) (lf 1548467) (lf 1548467)) (node (lf 1827027) (lf 9002758780282980319240) (lf 1827027) (lf 1827027)) (node (lf 3162391) (lf 8707755023276515573828) (lf 3162391) (lf 3162391)))) (node (node (node (lf 2483101701) (lf 3424597) (lf 2483101701) (lf 2483101701)) (node (lf 819750800901554310) (lf 963856087935942684) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 47833655336967) (lf 738675560167014408) (lf 47833655336967) (lf 47833655336967)) (node (lf 16443613413) (lf 135249460641806) (lf 16443613413) (lf 16443613413))) (node (node (lf 42333143932939) (lf 734173611149213724) (lf 42333143932939) (lf 42333143932939)) (node (lf 12953444497) (lf 94568603549726) (lf 12953444497) (lf 12953444497)) (node (lf 59928820162573) (lf 16846274670) (lf 59928820162573) (lf 59928820162573)) (node (lf 7449960495) (lf 13153992772) (lf 7449960495) (lf 7449960495))) (node (node (lf 9731956873) (lf 819754099167117364) (lf 9731956873) (lf 9731956873)) (node (lf 65424633159703) (lf 1080973869248479272) (lf 65424633159703) (lf 65424633159703)) (node (lf 103366625961301253300994070) (lf 1130533263338471512) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 7986683961) (lf 1153040262869221412) (lf 7986683961) (lf 7986683961))) (node (node (lf 118759605059732) (lf 86871082516496) (lf 118759605059732) (lf 118759605059732)) (node (lf 4362575917) (lf 7896071253637961613364) (lf 4362575917) (lf 4362575917)) (node (lf 15101305037) (lf 8560181037701221892104) (lf 15101305037) (lf 15101305037)) (node (lf 3227941) (lf 9003074065242245660740) (lf 3227941) (lf 3227941)))) (node (node (node (lf 13221666949) (lf 3514795) (lf 13221666949) (lf 13221666949)) (node (lf 10920940896786378440740) (lf 7895990175650529263644) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 48933703852103) (lf 140754333794312) (lf 48933703852103) (lf 48933703852103)) (node (lf 15638257863) (lf 8560172037099036901396) (lf 15638257863) (lf 15638257863))) (node (node (lf 95117487743109) (lf 13087506460) (lf 95117487743109) (lf 95117487743109)) (node (lf 7717953587) (lf 7379562407478526738462) (lf 7717953587) (lf 7717953587)) (node (lf 8707854107422429315212) (lf 1130538757407031332) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1657386792527921232) (lf 16375513168) (lf 1657386792527921232) (lf 1657386792527921232))) (node (node (lf 1946329093) (lf 900827140743299136) (lf 1946329093) (lf 1946329093)) (node (lf 7010591510958326464662) (lf 7379508371979579588652) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9076798002144061472918) (lf 8559919828922833928200) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 210014103650366) (lf 1044926379995037734) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 121506572181645) (lf 8264925050528321617936) (lf 121506572181645) (lf 121506572181645)) (node (lf 532543) (lf 7896071254737473241142) (lf 532543) (lf 532543)) (node (lf 1826975) (lf 9076842994153359736840) (lf 1826975) (lf 1826975)) (node (lf 3457327) (lf 1098997064119550032) (lf 3457327) (lf 3457327)))) (node (node (node (lf 11208302727) (lf 3342703) (lf 11208302727) (lf 11208302727)) (node (lf 11611234469) (lf 100066027552796) (lf 11611234469) (lf 11611234469)) (node (lf 99135754527527676485877768) (lf 1130494775464869902) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 108807456308923179341512744) (lf 9076897045045469675542) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 17043571204107) (lf 13087522846) (lf 17043571204107) (lf 17043571204107)) (node (lf 64324987297813) (lf 131951999451166) (lf 64324987297813) (lf 64324987297813)) (node (lf 53331750395921) (lf 1130531062167699512) (lf 53331750395921) (lf 53331750395921)) (node (lf 16443662515) (lf 135255768875116) (lf 16443662515) (lf 16443662515))) (node (node (lf 10256777031044682629126) (lf 1080976068271767619) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 4362543145) (lf 109962706092076) (lf 4362543145) (lf 4362543145)) (node (lf 15101272265) (lf 129751499767816) (lf 15101272265) (lf 15101272265)) (node (lf 3449251) (lf 1098979471933440056) (lf 3449251) (lf 3449251))) (node (node (lf 8191210140077751713934) (lf 7896071233846752313360) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1441187619047702584) (lf 7527172407557188288576) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 843877) (lf 130851279847436) (lf 843877) (lf 843877)) (node (lf 3522875) (lf 1153055659521900632) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 1138823) (lf 3457353) (lf 1138823) (lf 1138823)) (node (lf 1026919682631049378) (lf 7526983236581629083676) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 5167980613) (lf 117661435084876) (lf 5167980613) (lf 5167980613)) (node (lf 7852597349) (lf 8707908114877520871436) (lf 7852597349) (lf 7852597349))) (node (node (lf 13490069641) (lf 878288798419763216) (lf 13490069641) (lf 13490069641)) (node (lf 11745452175) (lf 810734797835272222) (lf 11745452175) (lf 11745452175)) (node (lf 12175328511995280900106) (lf 16845930564) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 132507057873069) (lf 135251071254566) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 1187857) (lf 11543085091) (lf 1187857) (lf 1187857)) (node (lf 9002839869819446395028) (lf 918834384642424872) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 12544308438262711205908) (lf 1044943975603830854) (lf 12544308438262711205908) (lf 12544308438262711205908)) (node (lf 7986896951) (lf 7969876235535350530084) (lf 7986896951) (lf 7986896951))) (node (node (lf 10134659209) (lf 7379400270195359711248) (lf 10134659209) (lf 10134659209)) (node (lf 1564851) (lf 7896107279136445759534) (lf 1564851) (lf 1564851)) (node (lf 1728715) (lf 8707691939896383438856) (lf 1728715) (lf 1728715)) (node (lf 3391773) (lf 1062957271447371844) (lf 3391773) (lf 3391773)))) (node (node (node (lf 4630618117) (lf 3490135) (lf 4630618117) (lf 4630618117)) (node (lf 8486322024707295297670) (lf 6420241642551826022428) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 14430052551) (lf 828747552714588168) (lf 14430052551) (lf 14430052551)) (node (lf 16443547813) (lf 747675608838094862) (lf 16443547813) (lf 16443547813))) (node (node (lf 24740957888517) (lf 783715955829489692) (lf 24740957888517) (lf 24740957888517)) (node (lf 16174817453) (lf 8855220868584682405918) (lf 16174817453) (lf 16174817453)) (node (lf 100344827885064449117683724) (lf 16846340214) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 16175194343) (lf 134153572876356) (lf 16175194343) (lf 16175194343))) (node (node (lf 3422740499) (lf 918833290969448500) (lf 3422740499) (lf 3422740499)) (node (lf 93696104703966975552176150) (lf 1080976068271767592) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 119311441748167) (lf 1130534363923857512) (lf 119311441748167) (lf 119311441748167)) (node (lf 7047159865) (lf 1153051257985663012) (lf 7047159865) (lf 7047159865))) (node (node (lf 237595) (lf 900799095143464976) (lf 237595) (lf 237595)) (node (lf 4094009373) (lf 8265042163909842763828) (lf 4094009373) (lf 4094009373)) (node (lf 1826911) (lf 972852292208951304) (lf 1826911) (lf 1826911)) (node (lf 3211559) (lf 1044943972181082182) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1006706695) (lf 3309923) (lf 1006706695) (lf 1006706695)) (node (lf 3154485291) (lf 7084360458003596869660) (lf 3154485291) (lf 3154485291)) (node (lf 48933166964745) (lf 16845471756) (lf 48933166964745) (lf 48933166964745)) (node (lf 16040911015) (lf 91269531746326) (lf 16040911015) (lf 16040911015))) (node (node (lf 112711552868493) (lf 878297595452440606) (lf 112711552868493) (lf 112711552868493)) (node (lf 12148170899) (lf 105563719991326) (lf 12148170899) (lf 12148170899)) (node (lf 14966907023) (lf 1130522264866586662) (lf 14966907023) (lf 14966907023)) (node (lf 141303419363561) (lf 129756868477016) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 12147925139) (lf 1008911876090257472) (lf 12147925139) (lf 12147925139)) (node (lf 9076653869361651826838) (lf 8855247897879028072492) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 5973401673) (lf 7231790284410349322248) (lf 5973401673) (lf 5973401673)) (node (lf 17248944320) (lf 1153040263003439142) (lf 17248944320) (lf 17248944320))) (node (node (lf 990895282651873420) (lf 7084360451406527102992) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 4228243487) (lf 7896107283534492270646) (lf 4228243487) (lf 4228243487)) (node (lf 1585320401457348696) (lf 1153056753664835592) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3424565) (lf 1071984262045827152) (lf 3424565) (lf 3424565)))) (node (node (node (lf 13355835527) (lf 3482023) (lf 13355835527) (lf 13355835527)) (node (lf 11611185293) (lf 8855301932278463594524) (lf 11611185293) (lf 11611185293)) (node (lf 128107668906183) (lf 1130533258372415502) (lf 128107668906183) (lf 128107668906183)) (node (lf 128108541542600) (lf 108862657576996) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 9961448974183116652550) (lf 100066497314856) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 134702591025331) (lf 918828887084204072) (lf 134702591025331) (lf 134702591025331)) (node (lf 62127843385361) (lf 140754334187576) (lf 62127843385361) (lf 62127843385361)) (node (lf 2007157) (lf 135256305746036) (lf 2007157) (lf 2007157))) (node (node (lf 10671546515) (lf 13691805772) (lf 10671546515) (lf 10671546515)) (node (lf 12953526455) (lf 117659287601196) (lf 12953526455) (lf 12953526455)) (node (lf 761931) (lf 6125057697579801018376) (lf 761931) (lf 761931)) (node (lf 3178761) (lf 9002983986652628320312) (lf 3178761) (lf 3178761))) (node (node (lf 417827) (lf 7527172381168909221904) (lf 417827) (lf 417827)) (node (lf 175926223011896) (lf 7896125303430559924288) (lf 175926223011896) (lf 175926223011896)) (node (lf 1892581) (lf 7231862344203410636812) (lf 1892581) (lf 1892581)) (node (lf 3440961) (lf 1153052362060709992) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 1204363) (lf 3457357) (lf 1204363) (lf 1204363)) (node (lf 1368103) (lf 86871887822876) (lf 1368103) (lf 1368103)) (node (lf 125907571875973) (lf 131955757547606) (lf 125907571875973) (lf 125907571875973)) (node (lf 7315693605) (lf 82472901722126) (lf 7315693605) (lf 7315693605))) (node (node (lf 9597722763) (lf 918813493921341456) (lf 9597722763) (lf 9597722763)) (node (lf 16040452263) (lf 1008893184392364062) (lf 16040452263) (lf 16040452263)) (node (lf 1663115) (lf 2056272) (lf 1663115) (lf 1663115)) (node (lf 1080994218402152652) (lf 118759604551736) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 44531361882121) (lf 819750800632234030) (lf 44531361882121) (lf 44531361882121)) (node (lf 31339772796967) (lf 918839882200645672) (lf 31339772796967) (lf 31339772796967)) (node (lf 48934106587207) (lf 1130537660177088582) (lf 48934106587207) (lf 48934106587207)) (node (lf 135805928128694) (lf 8560181053094384680996) (lf 135805928128694) (lf 135805928128694))) (node (node (lf 14563860617) (lf 85771570872336) (lf 14563860617) (lf 14563860617)) (node (lf 1466539) (lf 8855446057362144362542) (lf 1466539) (lf 1466539)) (node (lf 9224371956932425629850) (lf 882780299124572168) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3522845) (lf 8560262135479863541828) (lf 3522845) (lf 3522845)))) (node (node (node (lf 9463472261) (lf 3490139) (lf 9463472261) (lf 9463472261)) (node (lf 31338833174537) (lf 7527046286976412385308) (lf 31338833174537) (lf 31338833174537)) (node (lf 14430036103) (lf 137997836746760) (lf 14430036103) (lf 14430036103)) (node (lf 7047274535) (lf 90169885884436) (lf 7047274535) (lf 7047274535))) (node (node (lf 81000833945388945089052676) (lf 864776894657355804) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 131954281660588) (lf 8264952079822667284510) (lf 131954281660588) (lf 131954281660588)) (node (lf 112713566560397) (lf 1130494776941264932) (lf 112713566560397) (lf 112713566560397)) (node (lf 1974385) (lf 118760544075846) (lf 1974385) (lf 1974385))) (node (node (lf 14161191059) (lf 13087703092) (lf 14161191059) (lf 14161191059)) (node (lf 101717107859607) (lf 14362001448) (lf 101717107859607) (lf 101717107859607)) (node (lf 119311441649815) (lf 1130537662727225452) (lf 119311441649815) (lf 119311441649815)) (node (lf 1693418338057388088) (lf 828753596270444582) (lf 1693418338057388088) (lf 1693418338057388088))) (node (node (lf 1302683) (lf 9664004112) (lf 1302683) (lf 1302683)) (node (lf 12685058221) (lf 112162266251316) (lf 12685058221) (lf 12685058221)) (node (lf 778327) (lf 1107960283043332104) (lf 778327) (lf 778327)) (node (lf 3375401) (lf 8707836089169320017990) (lf 3375401) (lf 3375401)))) (node (node (node (lf 1543626759) (lf 3342697) (lf 1543626759) (lf 1543626759)) (node (lf 15772016811) (lf 8264952078723155656732) (lf 15772016811) (lf 15772016811)) (node (lf 44535120437257) (lf 1130512367516958732) (lf 44535120437257) (lf 44535120437257)) (node (lf 1908841) (lf 127553416003606) (lf 1908841) (lf 1908841))) (node (node (lf 112711552966797) (lf 878307491057238046) (lf 112711552966797) (lf 112711552966797)) (node (lf 16308920467) (lf 109961766567966) (lf 16308920467) (lf 16308920467)) (node (lf 130855441318030) (lf 1130534359494672422) (lf 130855441318030) (lf 130855441318030)) (node (lf 16175177961) (lf 17181638744) (lf 16175177961) (lf 16175177961))) (node (node (lf 12147925125) (lf 918844280247222339) (lf 12147925125) (lf 12147925125)) (node (lf 31339772813353) (lf 7896026213243641315372) (lf 31339772813353) (lf 31339772813353)) (node (lf 5973401673) (lf 90169080578056) (lf 5973401673) (lf 5973401673)) (node (lf 141303352131776) (lf 9076897053841562697766) (lf 141303352131776) (lf 141303352131776))) (node (node (lf 10551960965571011592206) (lf 8855247882485865283600) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 12953575599) (lf 8265060179407863906358) (lf 12953575599) (lf 12953575599)) (node (lf 141302345490649) (lf 91268860657676) (lf 141302345490649) (lf 141302345490649)) (node (lf 3424567) (lf 1099008059235991632) (lf 3424567) (lf 3424567)))) (node (node (node (lf 7305658333200028598407) (lf 3506553) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 130303739076749) (lf 109961632350236) (lf 130303739076749) (lf 130303739076749)) (node (lf 119310502109321) (lf 137998642053140) (lf 119310502109321) (lf 119310502109321)) (node (lf 7449976939) (lf 129753378816036) (lf 7449976939) (lf 7449976939))) (node (node (lf 9731956871) (lf 112161125400616) (lf 9731956871) (lf 9731956871)) (node (lf 103916265447589) (lf 900815587817930792) (lf 103916265447589) (lf 103916265447589)) (node (lf 101553901350691461164236816) (lf 138001863278660) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 16443654372) (lf 7969741127546529169444) (lf 16443654372) (lf 16443654372))) (node (node (lf 12282224791) (lf 15033172003) (lf 12282224791) (lf 12282224791)) (node (lf 499763) (lf 7084360467899201519662) (lf 499763) (lf 499763)) (node (lf 778267) (lf 8707601867903835865096) (lf 778267) (lf 778267)) (node (lf 3195149) (lf 9076843020541638803512) (lf 3195149) (lf 3195149))) (node (node (lf 1466531) (lf 109960827043856) (lf 1466531) (lf 1466531)) (node (lf 17248559293) (lf 117660629778496) (lf 17248559293) (lf 17248559293)) (node (lf 1876131) (lf 8707691942095406694412) (lf 1876131) (lf 1876131)) (node (lf 3547567) (lf 9076897093423981297774) (lf 3547567) (lf 3547567)))))) (node (node (node (node (node (lf 548871) (lf 3342661) (lf 548871) (lf 548871)) (node (lf 55528894341157) (lf 117657408552976) (lf 55528894341157) (lf 55528894341157)) (node (lf 614467) (lf 112163608428616) (lf 614467) (lf 614467)) (node (lf 1990891) (lf 8560181039900245147660) (lf 1990891) (lf 1990891))) (node (node (lf 9740205152082650513412) (lf 3359103) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 61026049777679) (lf 8855401011470265925660) (lf 61026049777679) (lf 61026049777679)) (node (lf 1044945627757707400) (lf 16845553686) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 9224444023324234301610) (lf 101166210285606) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 10671480971) (lf 783720904101576748) (lf 10671480971) (lf 10671480971)) (node (lf 103915996881045) (lf 864790088797028392) (lf 103915996881045) (lf 103915996881045)) (node (lf 1089988771729391762) (lf 1130534361507938372) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16443539636) (lf 7969822192339821985828) (lf 16443539636) (lf 16443539636))) (node (node (lf 100615985488019) (lf 16107044931) (lf 100615985488019) (lf 100615985488019)) (node (lf 417835) (lf 7896026214343152943150) (lf 417835) (lf 417835)) (node (lf 1810635) (lf 7969741112153366380552) (lf 1810635) (lf 1810635)) (node (lf 3522833) (lf 891820483728162884) (lf 3522833) (lf 3522833)))) (node (node (node (lf 7158066364012550996100) (lf 3342673) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 88859811120682653817520134) (lf 864776894657396764) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1026932878448541828) (lf 1130485978969063432) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 16443580645) (lf 9530114062) (lf 16443580645) (lf 16443580645))) (node (node (lf 7453250302387237781643) (lf 10939924496) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 12953444525) (lf 7527046288075924013086) (lf 12953444525) (lf 12953444525)) (node (lf 51132727140421) (lf 15838961772) (lf 51132727140421) (lf 51132727140421)) (node (lf 1080994217999302828) (lf 135252279214136) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 1225023080250834952) (lf 11678277678) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 65424633258023) (lf 918844280247222312) (lf 65424633258023) (lf 65424633258023)) (node (lf 65426781003799) (lf 138005084799056) (lf 65426781003799) (lf 65426781003799)) (node (lf 7986913337) (lf 8781623046772594769956) (lf 7986913337) (lf 7986913337))) (node (node (lf 14564139145) (lf 7526983229984559317008) (lf 14564139145) (lf 14564139145)) (node (lf 9224227824150015983770) (lf 8855256909476329340980) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 761933) (lf 1153029265873731592) (lf 761933) (lf 761933)) (node (lf 3522847) (lf 9076843027138708570180) (lf 3522847) (lf 3522847)))) (node (node (node (lf 11074117765) (lf 3440993) (lf 11074117765) (lf 11074117765)) (node (lf 57727112224777) (lf 6715398554930970476572) (lf 57727112224777) (lf 57727112224777)) (node (lf 48933166964805) (lf 1130534357481406472) (lf 48933166964805) (lf 48933166964805)) (node (lf 6912794663) (lf 17181081620) (lf 6912794663) (lf 6912794663))) (node (node (lf 95118293049483) (lf 1008892084880957468) (lf 95118293049483) (lf 95118293049483)) (node (lf 1466419) (lf 8264961087021922041886) (lf 1466419) (lf 1466419)) (node (lf 990904631520952460) (lf 1130533259848810532) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 1657386792662171752) (lf 14496235600) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 29139004465171) (lf 963877534855512118) (lf 29139004465171) (lf 29139004465171)) (node (lf 105015642742935) (lf 8264925065921484406828) (lf 105015642742935) (lf 105015642742935)) (node (lf 8191327264458147414166) (lf 140754334695542) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 210014640652382) (lf 8560172046994641551398) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 10478164998020038606860) (lf 7527046280379342618640) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 4362592311) (lf 131953475846196) (lf 4362592311) (lf 4362592311)) (node (lf 15101321375) (lf 8707908112678497615880) (lf 15101321375) (lf 15101321375)) (node (lf 3457325) (lf 9076897071433748742214) (lf 3457325) (lf 3457325)))) (node (node (node (lf 4765048839) (lf 3211631) (lf 4765048839) (lf 4765048839)) (node (lf 11068316684945203691532) (lf 7527091322972686172188) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 48933703852041) (lf 1130538755796418572) (lf 48933703852041) (lf 48933703852041)) (node (lf 7584161833) (lf 8560027923010472411158) (lf 7584161833) (lf 7584161833))) (node (node (lf 7527046286980775231620) (lf 963877533244899358) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 31339638464533) (lf 8855401012569777553438) (lf 31339638464533) (lf 31339638464533)) (node (lf 62127843418185) (lf 138001057972280) (lf 62127843418185) (lf 62127843418185)) (node (lf 7986896947) (lf 17181769832) (lf 7986896947) (lf 7986896947))) (node (node (lf 47830836371475) (lf 13422362691) (lf 47830836371475) (lf 47830836371475)) (node (lf 35737953542185) (lf 8265006130714777223212) (lf 35737953542185) (lf 35737953542185)) (node (lf 123709622509769) (lf 9127460872) (lf 123709622509769) (lf 123709622509769)) (node (lf 3227907) (lf 972878680488017976) (lf 3227907) (lf 3227907))) (node (node (lf 999886538786652302) (lf 100065222246416) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 864796144030826654) (lf 8855446061760190873654) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 140752589668572) (lf 118756651761676) (lf 140752589668572) (lf 140752589668572)) (node (lf 3391803) (lf 1153049062452035672) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 1204357) (lf 3260743) (lf 1204357) (lf 1204357)) (node (lf 99517413499013) (lf 6346391615862070296604) (lf 99517413499013) (lf 99517413499013)) (node (lf 1663171) (lf 8855446071655795523656) (lf 1663171) (lf 1663171)) (node (lf 1990819) (lf 140746884251660) (lf 1990819) (lf 1990819))) (node (node (lf 13490004103) (lf 3473791) (lf 13490004103) (lf 13490004103)) (node (lf 11142328850567594852366) (lf 131951865233436) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 1663051) (lf 16845684774) (lf 1663051) (lf 1663051)) (node (lf 13429734148749317144652) (lf 127554489745446) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 11745222791) (lf 900827139401121836) (lf 11745222791) (lf 11745222791)) (node (lf 6936804533563976614036) (lf 12080021544) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 7852302357) (lf 108862053679174) (lf 7852302357) (lf 7852302357)) (node (lf 974903) (lf 9076626836764408348708) (lf 974903) (lf 974903))) (node (node (lf 118208171532423) (lf 6420169578360718196752) (lf 118208171532423) (lf 118208171532423)) (node (lf 1548459) (lf 7896071250339426730030) (lf 1548459) (lf 1548459)) (node (lf 1827019) (lf 1153012773199069192) (lf 1827019) (lf 1827019)) (node (lf 3211543) (lf 1153030369411907652) (lf 3211543) (lf 3211543)))) (node (node (node (lf 4630585349) (lf 3539285) (lf 4630585349) (lf 4630585349)) (node (lf 1035927981531652258) (lf 1008892084880736284) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 12027664485213765386246) (lf 1130493675550572552) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 15906676933) (lf 17181032462) (lf 15906676933) (lf 15906676933))) (node (node (lf 24740957921293) (lf 711654507528044572) (lf 24740957921293) (lf 24740957921293)) (node (lf 16174817455) (lf 7084333437505344225310) (lf 16174817455) (lf 16174817455)) (node (lf 59928551661581) (lf 16846323828) (lf 59928551661581) (lf 59928551661581)) (node (lf 7449927727) (lf 118760409858116) (lf 7449927727) (lf 7449927727))) (node (node (lf 9731940489) (lf 864790088797028387) (lf 9731940489) (lf 9731940489)) (node (lf 93694038668630720082395158) (lf 13422362664) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 103367511432038939215151126) (lf 1130537661385048152) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 7852597337) (lf 8707908128071660404772) (lf 7852597337) (lf 7852597337))) (node (node (lf 972878684649324680) (lf 774698303698042896) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 4362575901) (lf 8265006135112823734324) (lf 4362575901) (lf 4362575901)) (node (lf 15101304989) (lf 8707754990291166740488) (lf 15101304989) (lf 15101304989)) (node (lf 3260709) (lf 9003083072441500418116) (lf 3260709) (lf 3260709)))) (node (node (node (lf 13221798021) (lf 3539297) (lf 13221798021) (lf 13221798021)) (node (lf 10920940896786378440712) (lf 8264925057125391384604) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 57729796874311) (lf 1130481581190922252) (lf 57729796874311) (lf 57729796874311)) (node (lf 15638257831) (lf 891794095449096212) (lf 15638257831) (lf 15638257831))) (node (node (lf 112709673787525) (lf 89620801191966) (lf 112709673787525) (lf 112709673787525)) (node (lf 7717969971) (lf 7527136360068471586846) (lf 7717969971) (lf 7717969971)) (node (lf 1062970472097415308) (lf 828753601303609382) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 132507192107241) (lf 16509747280) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 3557007381) (lf 918839888039215168) (lf 3557007381) (lf 3557007381)) (node (lf 9076653869361651925158) (lf 7527082324569524437036) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9076798001593970114710) (lf 78074452492296) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1720439936224313406) (lf 1062940778772955174) (lf 1720439936224313406) (lf 1720439936224313406))) (node (node (lf 846763051944411276) (lf 8855220860888101011472) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 4228309039) (lf 8265006136212335362102) (lf 4228309039) (lf 4228309039)) (node (lf 1843297) (lf 1153049057083326472) (lf 1843297) (lf 1843297)) (node (lf 3506479) (lf 1108004263508508752) (lf 3506479) (lf 3506479)))) (node (node (node (lf 13355786375) (lf 3375473) (lf 13355786375) (lf 13355786375)) (node (lf 11611234445) (lf 7527136358968959959068) (lf 11611234445) (lf 11611234445)) (node (lf 119310502125765) (lf 1130504671069667342) (lf 119310502125765) (lf 119310502125765)) (node (lf 1080992019110461640) (lf 91270471270436) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 25840603766799) (lf 94568939094056) (lf 25840603766799) (lf 25840603766799)) (node (lf 93091568025198314593337364) (lf 810742494416699432) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 62127843418129) (lf 1130533261190987832) (lf 62127843418129) (lf 62127843418129)) (node (lf 16577880275) (lf 17181802604) (lf 16577880275) (lf 16577880275))) (node (node (lf 10256777044239291965458) (lf 1080976073842098252) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 11511056563710617616424) (lf 8265060173910305767468) (lf 11511056563710617616424) (lf 11511056563710617616424)) (node (lf 123159866687688) (lf 134149546344456) (lf 123159866687688) (lf 123159866687688)) (node (lf 3482023) (lf 1107986671322398776) (lf 3482023) (lf 3482023))) (node (node (lf 303139) (lf 8265006115321614434320) (lf 303139) (lf 303139)) (node (lf 1441187619047702584) (lf 8265042170506912530496) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 827427) (lf 135249326424076) (lf 827427) (lf 827427)) (node (lf 3350935) (lf 1153056759033544792) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1204359) (lf 3293515) (lf 1204359) (lf 1204359)) (node (lf 1026915284114751620) (lf 7895918118056491204636) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 97926681079912863791333380) (lf 123158993305676) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7047258181) (lf 9003074034455920082956) (lf 7047258181) (lf 7047258181))) (node (node (lf 900799099506311300) (lf 878297594512916496) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 16040452267) (lf 819741997224230942) (lf 16040452267) (lf 16040452267)) (node (lf 1679563) (lf 13288824902) (lf 1679563) (lf 1679563)) (node (lf 132507057823949) (lf 17181229094) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 9346855575561) (lf 11544059948) (lf 9346855575561) (lf 9346855575561)) (node (lf 9002857884217955877012) (lf 963870381587218472) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 12544308436063285182484) (lf 1130531063107223622) (lf 12544308436063285182484) (lf 12544308436063285182484)) (node (lf 7986667575) (lf 8560172045895129923620) (lf 7986667575) (lf 7986667575))) (node (node (lf 12416376981) (lf 7526974222785304559632) (lf 12416376981) (lf 12416376981)) (node (lf 1564843) (lf 109962840309806) (lf 1564843) (lf 1564843)) (node (lf 2056403) (lf 9076626821371245559816) (lf 2056403) (lf 2056403)) (node (lf 3440925) (lf 1098986069003206724) (lf 3440925) (lf 3440925)))) (node (node (node (lf 2483200005) (lf 3359067) (lf 2483200005) (lf 2483200005)) (node (lf 31338833174565) (lf 6641602571436743295004) (lf 31338833174565) (lf 31338833174565)) (node (lf 15503794375) (lf 1130504670667014152) (lf 15503794375) (lf 15503794375)) (node (lf 15369543845) (lf 9002758783581515202574) (lf 15369543845) (lf 15369543845))) (node (node (lf 42333143932933) (lf 810737553593761820) (lf 42333143932933) (lf 42333143932933)) (node (lf 16174653585) (lf 95668115193886) (lf 16174653585) (lf 16174653585)) (node (lf 100344827939109294114947084) (lf 2097179) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16175194287) (lf 135253084520516) (lf 16175194287) (lf 16175194287))) (node (node (lf 82814444134824463330082835) (lf 963869287243235380) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 93696104730989123407757334) (lf 13690830888) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 119311441748119) (lf 1130537662458789992) (lf 119311441748119) (lf 119311441748119)) (node (lf 1693418338862825560) (lf 1153052357497307172) (lf 1693418338862825560) (lf 1693418338862825560))) (node (node (lf 253979) (lf 918813493921382416) (lf 253979) (lf 253979)) (node (lf 12953559221) (lf 8855337974269622157364) (lf 12953559221) (lf 12953559221)) (node (lf 6510338135) (lf 1044909887320621064) (lf 6510338135) (lf 6510338135)) (node (lf 3260711) (lf 1062958370958999622) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1543577607) (lf 3178857) (lf 1543577607) (lf 1543577607)) (node (lf 11745468587) (lf 7379508363183486566428) (lf 11745468587) (lf 11745468587)) (node (lf 57729259986953) (lf 1130494775330652172) (lf 57729259986953) (lf 57729259986953)) (node (lf 16577781959) (lf 108861718052886) (lf 16577781959) (lf 16577781959))) (node (node (lf 95118293049477) (lf 810737553727979550) (lf 95118293049477) (lf 95118293049477)) (node (lf 16308936883) (lf 7527172388865490616350) (lf 16308936883) (lf 16308936883)) (node (lf 16040648847) (lf 1044926383417786406) (lf 16040648847) (lf 16040648847)) (node (lf 16175194345) (lf 130856380121176) (lf 16175194345) (lf 16175194345))) (node (node (lf 99516339626131) (lf 12885426211) (lf 99516339626131) (lf 99516339626131)) (node (lf 9076653868811560468630) (lf 98967589650476) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 729175) (lf 7305577260705321746440) (lf 729175) (lf 729175)) (node (lf 17248813248) (lf 8707908129171172032550) (lf 17248813248) (lf 17248813248))) (node (node (lf 8117414155484147122316) (lf 7379508356586416799760) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 516143) (lf 8265042165009354391606) (lf 516143) (lf 516143)) (node (lf 1585320401457348688) (lf 78074720927756) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3522869) (lf 1099005860212703312) (lf 3522869) (lf 3522869)))) (node (node (node (lf 11208417415) (lf 3252619) (lf 11208417415) (lf 11208417415)) (node (lf 15906218149) (lf 105563585773596) (lf 15906218149) (lf 15906218149)) (node (lf 119310502125705) (lf 140754333843470) (lf 119310502125705) (lf 119310502125705)) (node (lf 131957033582792) (lf 11006509092) (lf 131957033582792) (lf 131957033582792))) (node (node (lf 87420906365067) (lf 105564055535656) (lf 87420906365067) (lf 87420906365067)) (node (lf 99517816152213) (lf 1008900880973791272) (lf 99517816152213) (lf 99517816152213)) (node (lf 62128917192721) (lf 891820488761327684) (lf 62128917192721) (lf 62128917192721)) (node (lf 958579) (lf 17181868148) (lf 958579) (lf 958579))) (node (node (lf 12282159251) (lf 14362001443) (lf 12282159251) (lf 12282159251)) (node (lf 12953526453) (lf 8855446056262632734764) (lf 12953526453) (lf 12953526453)) (node (lf 761883) (lf 6789140484234552836104) (lf 761883) (lf 761883)) (node (lf 3211529) (lf 9076770962947600744504) (lf 3211529) (lf 3211529))) (node (node (lf 1351843) (lf 7896107262643771342864) (lf 1351843) (lf 1351843)) (node (lf 12953575609) (lf 112163071557696) (lf 12953575609) (lf 12953575609)) (node (lf 1925349) (lf 7231871351402665394188) (lf 1925349) (lf 1925349)) (node (lf 3473729) (lf 9076897090125446414440) (lf 3473729) (lf 3473729))))) (node (node (node (node (lf 1335435) (lf 3490125) (lf 1335435) (lf 1335435)) (node (lf 30239724216359) (lf 774704900767809564) (lf 30239724216359) (lf 30239724216359)) (node (lf 1026932878649893058) (lf 131956428636256) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 7852564549) (lf 90169483231246) (lf 7852564549) (lf 7852564549))) (node (node (lf 11476770955) (lf 918841536031588368) (lf 11476770955) (lf 11476770955)) (node (lf 16040583343) (lf 1080950779504033822) (lf 16040583343) (lf 16040583343)) (node (lf 1679437) (lf 14496784472) (lf 1679437) (lf 1679437)) (node (lf 1080994218402152620) (lf 127555697705016) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 1224988445433233416) (lf 918829992434565166) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 34638441930791) (lf 963875879145439272) (lf 34638441930791) (lf 34638441930791)) (node (lf 52232775721031) (lf 138003205521488) (lf 52232775721031) (lf 52232775721031)) (node (lf 1112522164304265398) (lf 9002902910864219226148) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 14564139159) (lf 711647908646338576) (lf 14564139159) (lf 14564139159)) (node (lf 1466523) (lf 123156980039726) (lf 1466523) (lf 1466523)) (node (lf 1810525) (lf 7969876220142187741192) (lf 1810525) (lf 1810525)) (node (lf 3359007) (lf 8707836088069808390212) (lf 3359007) (lf 3359007)))) (node (node (node (lf 10000343173) (lf 3539291) (lf 10000343173) (lf 10000343173)) (node (lf 57728185999399) (lf 7895981168451274506268) (lf 57728185999399) (lf 57728185999399)) (node (lf 15503777927) (lf 1130522262853320712) (lf 15503777927) (lf 15503777927)) (node (lf 7986864231) (lf 107762072190996) (lf 7986864231) (lf 7986864231))) (node (node (lf 81000834017446539126980612) (lf 864780749122306076) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 131953073684624) (lf 8855247890182446678046) (lf 131953073684624) (lf 131953073684624)) (node (lf 130306960629957) (lf 828752501791981604) (lf 130306960629957) (lf 130306960629957)) (node (lf 62129856946281) (lf 127556637229126) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 12013723795) (lf 864791194952532022) (lf 12013723795) (lf 12013723795)) (node (lf 135802102669479) (lf 1080987063388209192) (lf 135802102669479) (lf 135802102669479)) (node (lf 135804250415255) (lf 1130537662861443182) (lf 135804250415255) (lf 135804250415255)) (node (lf 1693417238545760312) (lf 8560118003799113007142) (lf 1693417238545760312) (lf 1693417238545760312))) (node (node (lf 1269907) (lf 6420241635954756255760) (lf 1269907) (lf 1269907)) (node (lf 12685058205) (lf 8855401024664405458996) (lf 12685058205) (lf 12685058205)) (node (lf 6376054815) (lf 140746615816200) (lf 6376054815) (lf 6376054815)) (node (lf 3424553) (lf 9002983994349209714758) (lf 3424553) (lf 3424553)))) (node (node (node (lf 2617368583) (lf 3195245) (lf 2617368583) (lf 2617368583)) (node (lf 15771984011) (lf 8855247889082935050268) (lf 15771984011) (lf 15771984011)) (node (lf 57730333745221) (lf 137998105182220) (lf 57730333745221) (lf 57730333745221)) (node (lf 7584161895) (lf 134150485868566) (lf 7584161895) (lf 7584161895))) (node (node (lf 6346382602072256233604) (lf 900806791725080606) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 8929043885775664726162) (lf 7896125284738862252062) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 130856783528078) (lf 1130537658029604902) (lf 130856783528078) (lf 130856783528078)) (node (lf 17248952557) (lf 129757942218856) (lf 17248952557) (lf 17248952557))) (node (node (lf 99516339626117) (lf 918844288233209928) (lf 99516339626117) (lf 99516339626117)) (node (lf 3825655861) (lf 8264961094718503436332) (lf 3825655861) (lf 3825655861)) (node (lf 6510288969) (lf 91268592222216) (lf 6510288969) (lf 6510288969)) (node (lf 3162371) (lf 1153056755678101542) (lf 3162371) (lf 3162371))) (node (node (lf 10551960982613777399830) (lf 98965710602256) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 12953575583) (lf 112162400469046) (lf 12953575583) (lf 12953575583)) (node (lf 141302345474265) (lf 101164465455116) (lf 141302345474265) (lf 141302345474265)) (node (lf 3473719) (lf 1108019656671526992) (lf 3473719) (lf 3473719)))) (node (node (node (lf 1122313) (lf 3539321) (lf 1122313) (lf 1122313)) (node (lf 8707709974640019669132) (lf 7896125283639350624284) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 128106595131529) (lf 1130522263658627092) (lf 128106595131529) (lf 128106595131529)) (node (lf 7449960523) (lf 130852890460196) (lf 7449960523) (lf 7449960523))) (node (node (lf 96217938927759) (lf 112163272884264) (lf 96217938927759) (lf 96217938927759)) (node (lf 134702859493557) (lf 1008901980485435432) (lf 134702859493557) (lf 134702859493557)) (node (lf 712787) (lf 1130522266879852612) (lf 712787) (lf 712787)) (node (lf 134706416615604) (lf 8560036937906308562980) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 14429708439) (lf 15033720928) (lf 14429708439) (lf 14429708439)) (node (lf 499755) (lf 7527082325669036064814) (lf 499755) (lf 499755)) (node (lf 680011) (lf 9002749773083725561864) (lf 680011) (lf 680011)) (node (lf 3162383) (lf 1153049060304551992) (lf 3162383) (lf 3162383))) (node (node (lf 1351717) (lf 8265060158517142978576) (lf 1351717) (lf 1351717)) (node (lf 17248559289) (lf 123158187999296) (lf 17248559289) (lf 17248559289)) (node (lf 1925351) (lf 9002839847275296391180) (lf 1925351) (lf 1925351)) (node (lf 3178821) (lf 1153056760509939822) (lf 3178821) (lf 3178821)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3162439) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 88255274378863047984037892) (lf 123154966773776) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 680003) (lf 8265105225299742343240) (lf 680003) (lf 680003)) (node (lf 1925315) (lf 972854491232206860) (lf 1925315) (lf 1925315))) (node (node (lf 9740205152083120300038) (lf 3383707) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 11142112669538808283150) (lf 117658213859356) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 8560262138234951729288) (lf 738672804676984854) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 1941613) (lf 108862791794726) (lf 1941613) (lf 1941613))) (node (node (lf 11745222795) (lf 810742501865848876) (lf 11745222795) (lf 11745222795)) (node (lf 134702859460773) (lf 963869282075574312) (lf 134702859460773) (lf 134702859460773)) (node (lf 7852466245) (lf 1130537660042870852) (lf 7852466245) (lf 7852466245)) (node (lf 2023543) (lf 8560118002699601379364) (lf 2023543) (lf 2023543))) (node (node (lf 118208171532435) (lf 16107724912) (lf 118208171532435) (lf 118208171532435)) (node (lf 11584834534455200006170) (lf 8264961095818015064110) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 2056413) (lf 8560036922513145774088) (lf 2056413) (lf 2056413)) (node (lf 3490067) (lf 7969885260326791331908) (lf 3490067) (lf 3490067)))) (node (node (node (lf 872488965) (lf 3375445) (lf 872488965) (lf 872488965)) (node (lf 88859811120685952352403462) (lf 900805692213231644) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1630279) (lf 10402988040) (lf 1630279) (lf 1630279)) (node (lf 15638241477) (lf 127552879132686) (lf 15638241477) (lf 15638241477))) (node (node (lf 1155085) (lf 9664225296) (lf 1155085) (lf 1155085)) (node (lf 11745468561) (lf 8264916051025648255006) (lf 11745468561) (lf 11745468561)) (node (lf 59928820162629) (lf 16846258284) (lf 59928820162629) (lf 59928820162629)) (node (lf 1957999) (lf 17181376568) (lf 1957999) (lf 1957999))) (node (node (lf 79724190736521) (lf 11677491246) (lf 79724190736521) (lf 79724190736521)) (node (lf 65424633258007) (lf 963880277192015912) (lf 65424633258007) (lf 65424633258007)) (node (lf 65426780905495) (lf 138005219033168) (lf 65426780905495) (lf 65426780905495)) (node (lf 7986815065) (lf 9002983975657512042532) (lf 7986815065) (lf 7986815065))) (node (node (lf 101165137297544) (lf 8264852992934283558928) (lf 101165137297544) (lf 101165137297544)) (node (lf 1548349) (lf 100067638165556) (lf 1548349) (lf 1548349)) (node (lf 761885) (lf 891787498379329544) (lf 761885) (lf 761885)) (node (lf 3178789) (lf 1153049061109858372) (lf 3178789) (lf 3178789)))) (node (node (node (lf 13221601413) (lf 3473761) (lf 13221601413) (lf 13221601413)) (node (lf 57728185999369) (lf 7084333436405832597532) (lf 57728185999369) (lf 57728185999369)) (node (lf 57729259987013) (lf 1130537656016338952) (lf 57729259987013) (lf 57729259987013)) (node (lf 16040927463) (lf 7305793440084505690132) (lf 16040927463) (lf 16040927463))) (node (node (lf 112710479093899) (lf 10940022812) (lf 112710479093899) (lf 112710479093899)) (node (lf 3691421747) (lf 8855256897381701435422) (lf 3691421747) (lf 3691421747)) (node (lf 1062962225558880396) (lf 1130534359360454692) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 1657386792662171728) (lf 15570108496) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 1946329107) (lf 12215148598) (lf 1946329107) (lf 1946329107)) (node (lf 135802505322663) (lf 95669054717996) (lf 135802505322663) (lf 135802505322663)) (node (lf 9076798002144061571222) (lf 76974940848136) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 210014640652350) (lf 9002893904764476096550) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 85837127663780156267462668) (lf 8855211853688846254096) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 4362592303) (lf 7379562420672666271798) (lf 4362592303) (lf 4362592303)) (node (lf 1827031) (lf 8781695088973470040072) (lf 1827031) (lf 1827031)) (node (lf 3506477) (lf 1044953867785797712) (lf 3506477) (lf 3506477)))) (node (node (node (lf 9597689991) (lf 3285391) (lf 9597689991) (lf 9597689991)) (node (lf 11068532865973856059428) (lf 7896026204447548293148) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 57729796874249) (lf 10403037198) (lf 57729796874249) (lf 57729796874249)) (node (lf 62129453998121) (lf 9076536757075279380502) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 7527046286980976582788) (lf 10940039198) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 64325255864357) (lf 117658348077086) (lf 64325255864357) (lf 64325255864357)) (node (lf 44535388905489) (lf 1130522266074546232) (lf 44535388905489) (lf 44535388905489)) (node (lf 16577896691) (lf 130857722298476) (lf 16577896691) (lf 16577896691))) (node (node (lf 47832447049751) (lf 13423370312) (lf 47832447049751) (lf 47832447049751)) (node (lf 4362543157) (lf 105564659515436) (lf 4362543157) (lf 4362543157)) (node (lf 15101272279) (lf 118756383326216) (lf 15101272279) (lf 15101272279)) (node (lf 3260675) (lf 1044936275599687736) (lf 3260675) (lf 3260675))) (node (node (lf 999903581552459926) (lf 7379562399781945344016) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1581121) (lf 123157516910646) (lf 1581121) (lf 1581121)) (node (lf 140752589668568) (lf 127552744914956) (lf 140752589668568) (lf 140752589668568)) (node (lf 3473723) (lf 1153051261475323992) (lf 3473723) (lf 3473723))))) (node (node (node (node (lf 1335429) (lf 3293511) (lf 1335429) (lf 1335429)) (node (lf 125906229502117) (lf 6641539521041959993372) (lf 125906229502117) (lf 125906229502117)) (node (lf 1728707) (lf 123158724870216) (lf 1728707) (lf 1728707)) (node (lf 8929278100447367282850) (lf 8560262104693537964044) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 9731907717) (lf 3506559) (lf 9731907717) (lf 9731907717)) (node (lf 11142328850567594819598) (lf 774706000279437342) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 7181279307) (lf 16845832248) (lf 7181279307) (lf 7181279307)) (node (lf 110016382146554406048989228) (lf 129753513033766) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 11745353871) (lf 918828892922937388) (lf 11745353871) (lf 11745353871)) (node (lf 9002857885867424759972) (lf 864791188308672552) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 12544308438262711205956) (lf 138001997496390) (lf 12544308438262711205956) (lf 12544308438262711205956)) (node (lf 7986667575) (lf 1153022670682914852) (lf 7986667575) (lf 7986667575))) (node (node (lf 118209782210711) (lf 6641530507245635469328) (lf 118209782210711) (lf 118209782210711)) (node (lf 1548443) (lf 8265006131814288850990) (lf 1548443) (lf 1548443)) (node (lf 2056415) (lf 828737103596027912) (lf 2056415) (lf 2056415)) (node (lf 3277079) (lf 972885277557784644) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1409392645) (lf 3359063) (lf 1409392645) (lf 1409392645)) (node (lf 1035923583015338118) (lf 1080949679992406044) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 12027736542807803314182) (lf 747682759421771784) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 15906676901) (lf 6125057700878335901710) (lf 15906676901) (lf 15906676901))) (node (node (lf 42333143965709) (lf 878288799225069596) (lf 42333143965709) (lf 42333143965709)) (node (lf 16174669969) (lf 7379481342685233922078) (lf 16174669969) (lf 16174669969)) (node (lf 100344827939109294114947140) (lf 16509747227) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 13503521126143666995246) (lf 127556503011396) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 79724123619464) (lf 864790095440904244) (lf 79724123619464) (lf 79724123619464)) (node (lf 93696104730989123407855654) (lf 963882476215304232) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 103367511432038939215052822) (lf 1130538760896692312) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 7852597305) (lf 9003056033251550101540) (lf 7852597305) (lf 7852597305))) (node (node (lf 118759605059720) (lf 819734300642836496) (lf 118759605059720) (lf 118759605059720)) (node (lf 4094074925) (lf 8855301945472603127860) (lf 4094074925) (lf 4094074925)) (node (lf 14832738461) (lf 9076689871766028861448) (lf 14832738461) (lf 14832738461)) (node (lf 3309861) (lf 1153055658179723332) (lf 3309861) (lf 3309861)))) (node (node (node (lf 7231862348606289805445) (lf 3162467) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 10920940896786378424328) (lf 95667980976156) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 44535120453641) (lf 1130484879725854732) (lf 44535120453641) (lf 44535120453641)) (node (lf 16577847527) (lf 1044916484390387732) (lf 16577847527) (lf 16577847527))) (node (node (lf 95118293082253) (lf 774708756708950046) (lf 95118293082253) (lf 95118293082253)) (node (lf 92487031301390908245950482) (lf 8265006123018195828766) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 16040681671) (lf 1130504672680280102) (lf 16040681671) (lf 16040681671)) (node (lf 141303419363565) (lf 2097232) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 10182836931262867980292) (lf 918841539252813888) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 9076653869361651925142) (lf 7896017206044386557996) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1777753) (lf 6124958618387998687240) (lf 1777753) (lf 1777753)) (node (lf 141303419248833) (lf 140748629082150) (lf 141303419248833) (lf 141303419248833))) (node (node (lf 990878240020267148) (lf 95667175669776) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 4228309023) (lf 105565330604086) (lf 4228309023) (lf 4228309023)) (node (lf 12986944728738600517712) (lf 9076897037348888281096) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3195187) (lf 140751984590928) (lf 3195187) (lf 3195187)))) (node (node (node (lf 10134610055) (lf 3408241) (lf 10134610055) (lf 10134610055)) (node (lf 15906218155) (lf 7896071240443822080028) (lf 15906218155) (lf 15906218155)) (node (lf 128106595147973) (lf 1130511268139532302) (lf 128106595147973) (lf 128106595147973)) (node (lf 131957033582820) (lf 101166076067876) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 25840603750411) (lf 95668450738216) (lf 25840603750411) (lf 25840603750411)) (node (lf 93091568025198314593222676) (lf 819749693805658152) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 62128917192777) (lf 1130537659237564472) (lf 62128917192777) (lf 62128917192777)) (node (lf 16577880243) (lf 135255903092846) (lf 16577880243) (lf 16577880243))) (node (node (lf 10256777044238822162438) (lf 13691543628) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 106115288719541) (lf 112161729380396) (lf 106115288719541) (lf 106115288719541)) (node (lf 778333) (lf 135249057988616) (lf 778333) (lf 778333)) (node (lf 3514795) (lf 140749837041720) (lf 3514795) (lf 3514795))) (node (node (lf 319523) (lf 8855301925681393827856) (lf 319523) (lf 319523)) (node (lf 175926223028284) (lf 8855337980866691924032) (lf 175926223028284) (lf 175926223028284)) (node (lf 843843) (lf 17181016076) (lf 843843) (lf 843843)) (node (lf 3375425) (lf 9003074085033454960744) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 1335431) (lf 3375437) (lf 1335431) (lf 1335431)) (node (lf 1026919682161262724) (lf 8264852999531353325596) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 125907840344261) (lf 131955086458956) (lf 125907840344261) (lf 125907840344261)) (node (lf 7047258149) (lf 1153051256375050252) (lf 7047258149) (lf 7047258149))) (node (node (lf 1138699) (lf 900799095143686160) (lf 1138699) (lf 1138699)) (node (lf 12819226791) (lf 864777994169024542) (lf 12819226791) (lf 12819226791)) (node (lf 13758980235) (lf 16845946950) (lf 13758980235) (lf 13758980235)) (node (lf 132507057823917) (lf 108863999754296) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 44531361898509) (lf 11543273516) (lf 44531361898509) (lf 44531361898509)) (node (lf 9002857885867424645268) (lf 1008906378532012072) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 12544308438262711091220) (lf 1130533262130511942) (lf 12544308438262711091220) (lf 12544308438262711091220)) (node (lf 135805928259798) (lf 1153029267752779812) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 14563860629) (lf 8264843985735028801552) (lf 14563860629) (lf 14563860629)) (node (lf 1564827) (lf 112161863598126) (lf 1564827) (lf 1564827)) (node (lf 2056395) (lf 1153022668803866632) (lf 2056395) (lf 2056395)) (node (lf 3473693) (lf 1107993268392165444) (lf 3473693) (lf 3473693)))) (node (node (node (lf 4630683653) (lf 3391835) (lf 4630683653) (lf 4630683653)) (node (lf 22542605918217) (lf 6715389547731715719196) (lf 22542605918217) (lf 22542605918217)) (node (lf 13490512007) (lf 1130511267736879112) (lf 13490512007) (lf 13490512007)) (node (lf 7449944167) (lf 9002893891570336563214) (lf 7449944167) (lf 7449944167))) (node (node (lf 42334217674757) (lf 819744752848519196) (lf 42334217674757) (lf 42334217674757)) (node (lf 16174817425) (lf 7084360459103108497438) (lf 16174817425) (lf 16174817425)) (node (lf 100344827939109294114897932) (lf 2097307) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16040911023) (lf 17181474884) (lf 16040911023) (lf 16040911023))) (node (node (lf 10134659219) (lf 12080930868) (lf 10134659219) (lf 10134659219)) (node (lf 101717107957927) (lf 1008923970718318632) (lf 101717107957927) (lf 101717107957927)) (node (lf 122610110881991) (lf 140754334580840) (lf 122610110881991) (lf 122610110881991)) (node (lf 1693418338862825528) (lf 1153055656032239652) (lf 1693418338862825528) (lf 1693418338862825528))) (node (node (lf 221203) (lf 963849490866176016) (lf 221203) (lf 221203)) (node (lf 12953559213) (lf 109963242962996) (lf 12953559213) (lf 12953559213)) (node (lf 794719) (lf 1062924286098538504) (lf 794719) (lf 794719)) (node (lf 3309863) (lf 1107994367903793222) (lf 3309863) (lf 3309863)))) (node (node (node (lf 2617319431) (lf 3211625) (lf 2617319431) (lf 2617319431)) (node (lf 11611234443) (lf 7527082315773431414812) (lf 11611234443) (lf 11611234443)) (node (lf 48933703852101) (lf 1130504670935449612) (lf 48933703852101) (lf 48933703852101)) (node (lf 16577781927) (lf 10066984982) (lf 16577781927) (lf 16577781927))) (node (node (lf 112710479093893) (lf 819744752982736926) (lf 112710479093893) (lf 112710479093893)) (node (lf 12282388627) (lf 7896107270340352737310) (lf 12282388627) (lf 12282388627)) (node (lf 130856783528134) (lf 1130531060959739942) (lf 130856783528134) (lf 130856783528134)) (node (lf 17248952559) (lf 134154915053656) (lf 17248952559) (lf 17248952559))) (node (node (lf 10537312389) (lf 12886237248) (lf 10537312389) (lf 10537312389)) (node (lf 1515577) (lf 7084369473998944649260) (lf 1515577) (lf 1515577)) (node (lf 53332287348809) (lf 666607517010395144) (lf 53332287348809) (lf 53332287348809)) (node (lf 141303352131776) (lf 9003056034351061729318) (lf 141303352131776) (lf 141303352131776))) (node (node (lf 1302559) (lf 7527082309176361648144) (lf 1302559) (lf 1302559)) (node (lf 516127) (lf 109963377180726) (lf 516127) (lf 516127)) (node (lf 1585320401457315920) (lf 6124958620587021942796) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3359031) (lf 1108013059601662032) (lf 3359031) (lf 3359031)))) (node (node (node (lf 13355901063) (lf 3424633) (lf 13355901063) (lf 13355901063)) (node (lf 12684992653) (lf 7527172387765978988572) (lf 12684992653) (lf 12684992653)) (node (lf 128106595147913) (lf 1130493676355878932) (lf 128106595147913) (lf 128106595147913)) (node (lf 131957033566408) (lf 118758262374436) (lf 131957033566408) (lf 131957033566408))) (node (node (lf 9731956875) (lf 109955995164712) (lf 9731956875) (lf 9731956875)) (node (lf 134702322573477) (lf 11543085096) (lf 134702322573477) (lf 134702322573477)) (node (lf 12396644407632368042000) (lf 1130512371275055172) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 958565) (lf 17181884534) (lf 958565) (lf 958565))) (node (node (lf 14429642899) (lf 14362632278) (lf 14429642899) (lf 14429642899)) (node (lf 105565532897460) (lf 123156845821996) (lf 105565532897460) (lf 105565532897460)) (node (lf 778323) (lf 7969732104954111623176) (lf 778323) (lf 778323)) (node (lf 3293449) (lf 8707908139066776682552) (lf 3293449) (lf 3293449))) (node (node (lf 1368227) (lf 8265042144118633463824) (lf 1368227) (lf 1368227)) (node (lf 17248559295) (lf 8265105220901695832128) (lf 17248559295) (lf 17248559295)) (node (lf 1990885) (lf 747674509326467084) (lf 1990885) (lf 1990885)) (node (lf 3506497) (lf 1153055660595642472) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 1597579) (lf 3178833) (lf 1597579) (lf 1597579)) (node (lf 88858040197222780681601030) (lf 783712100156768284) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 918844288368394372) (lf 137997836312584) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 7852564517) (lf 91268994875406) (lf 7852564517) (lf 7852564517))) (node (node (lf 13624254603) (lf 963877532305375248) (lf 13624254603) (lf 13624254603)) (node (lf 16040452239) (lf 10603528222) (lf 16040452239) (lf 16040452239)) (node (lf 44535388921925) (lf 16846094424) (lf 44535388921925) (lf 44535388921925)) (node (lf 8855504637150434525356) (lf 129754720993336) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 10035389073414974177288) (lf 918841538044854318) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 31339772698647) (lf 1008911876090232872) (lf 31339772698647) (lf 31339772698647)) (node (lf 65426915254343) (lf 127553751547984) (lf 65426915254343) (lf 65426915254343)) (node (lf 135805122822326) (lf 9076689887159191650340) (lf 135805122822326) (lf 135805122822326))) (node (node (lf 12416360585) (lf 6346391609265000529936) (lf 12416360585) (lf 12416360585)) (node (lf 2056371) (lf 131953073193006) (lf 2056371) (lf 2056371)) (node (lf 794717) (lf 8560172030501967134728) (lf 794717) (lf 794717)) (node (lf 3408159) (lf 1153040265016705092) (lf 3408159) (lf 3408159)))) (node (node (node (lf 11074084997) (lf 3318163) (lf 11074084997) (lf 11074084997)) (node (lf 57727112241161) (lf 8264916049926136627228) (lf 57727112241161) (lf 57727112241161)) (node (lf 8486466154191170060422) (lf 1044920334828765192) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7449927751) (lf 118757188632596) (lf 7449927751) (lf 7449927751))) (node (node (lf 86321394720907) (lf 900805692213452828) (lf 86321394720907) (lf 86321394720907)) (node (lf 1080969475363537040) (lf 98966650126366) (lf 1080969475363537040) (lf 1080969475363537040)) (node (lf 121509793800333) (lf 1130504672546062372) (lf 121509793800333) (lf 121509793800333)) (node (lf 62129856946257) (lf 134153707094086) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 14161207443) (lf 878307492667850806) (lf 14161207443) (lf 14161207443)) (node (lf 135802102669463) (lf 15033172008) (lf 135802102669463) (lf 135802102669463)) (node (lf 118211661586583) (lf 1108019659154571380) (lf 118211661586583) (lf 118211661586583)) (node (lf 2056435) (lf 8707691956389057855526) (lf 2056435) (lf 2056435))) (node (node (lf 1269899) (lf 6641602564839673528336) (lf 1269899) (lf 1269899)) (node (lf 12684992669) (lf 117659824472116) (lf 12684992669) (lf 12684992669)) (node (lf 778271) (lf 8560262102494514708488) (lf 778271) (lf 778271)) (node (lf 3457321) (lf 9003056051943247773766) (lf 3457321) (lf 3457321)))) (node (node (node (lf 4764852231) (lf 3244397) (lf 4764852231) (lf 4764852231)) (node (lf 8633859947400709554314) (lf 98966515908636) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 48933166948361) (lf 1130531059214909452) (lf 48933166948361) (lf 48933166948361)) (node (lf 7047274537) (lf 135249997512726) (lf 7047274537) (lf 7047274537))) (node (node (lf 7526974222789667537028) (lf 900827138461597726) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1482805) (lf 8265060166213724373022) (lf 1482805) (lf 1482805)) (node (lf 130856783495310) (lf 1130538757541249062) (lf 130856783495310) (lf 130856783495310)) (node (lf 17248952553) (lf 130857453863016) (lf 17248952553) (lf 17248952553))) (node (node (lf 810733704834072708) (lf 963880277192015939) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 35737953558569) (lf 100067101294636) (lf 35737953558569) (lf 35737953558569)) (node (lf 794713) (lf 101164197019656) (lf 794713) (lf 794713)) (node (lf 3187075) (lf 8560172056890246201400) (lf 3187075) (lf 3187075))) (node (node (lf 10551960982613777399822) (lf 7084369458605781860368) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 12819292335) (lf 8265105215404137693238) (lf 12819292335) (lf 12819292335)) (node (lf 1153045214564942040) (lf 107761535320076) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3506487) (lf 140753863868496) (lf 3506487) (lf 3506487)))) (node (node (node (lf 40134926016521) (lf 3187075) (lf 40134926016521) (lf 40134926016521)) (node (lf 1433647) (lf 8265060165114212745244) (lf 1433647) (lf 1433647)) (node (lf 128107668906121) (lf 1130533258775068692) (lf 128107668906121) (lf 128107668906121)) (node (lf 7449960491) (lf 134151425392676) (lf 7449960491) (lf 7449960491))) (node (node (lf 10671497359) (lf 117660831105064) (lf 10671497359) (lf 10671497359)) (node (lf 101716973625493) (lf 1080959575597105192) (lf 101716973625493) (lf 101716973625493)) (node (lf 16309215443) (lf 1044942876092203076) (lf 16309215443) (lf 16309215443)) (node (lf 16443654324) (lf 9002758795676143108132) (lf 16443654324) (lf 16443654324))) (node (node (lf 12282159239) (lf 15033172035) (lf 12282159239) (lf 12282159239)) (node (lf 516147) (lf 8264952088618760306734) (lf 516147) (lf 516147)) (node (lf 12765570287955020955674) (lf 1153011673687425032) (lf 12765570287955020955674) (lf 12765570287955020955674)) (node (lf 3244303) (lf 9076897063737167347768) (lf 3244303) (lf 3244303))) (node (node (lf 29140078370853) (lf 8855355968876922372112) (lf 29140078370853) (lf 29140078370853)) (node (lf 1153027620231151800) (lf 131954281152576) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1990887) (lf 7969876222341210996748) (lf 1990887) (lf 1990887)) (node (lf 3195205) (lf 1153056760912593012) (lf 3195205) (lf 3195205)))))))
set_option maxRecDepth 524288 in
private def p31358 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x45260e4815ea27f012c89f51478c9a451636f866ea28707bc3228224a2831934845513f88f2108a89ec80f0f6e088a89dc77922731fb440890e2a26f0a6c844427784ee09b41d25135a0c620223dbc83f0f6d44ce32788710c0b181435c513184f21304070512fa1622152896c69d2257181437d50c388062034216454b881611c486145498a92162c2a551298dce18c430751278c624312813c409204d444e1959112a24b100c218816b062e2032891c0850eef20fc3bb43538caa01b421f435186a20e4c1a951218076049c38f511f8c4a19ca851c1ed2145444e0f791128eff21d43bf511d8c1617fc88dc53b087d44660f7823b0446445e86d8084a22b18342ff829900e208ba889c63b00c2089218bc8670f1d0c4e18b838b062544462e384330a85418603c9060a21f170c2f2510d9762442e1d483ab16a94426884910b1cf2090474e510b848a091c73751099ad2357c1218d5aa20f3bd474182eb1c8944160fa804504211c161e485b9213d1bfe24a84d88d4b1c142fb86fe8d431a942fa86a08f8b21cc3e2510389be135c0518110a20318d410c50ff813603721c7c6e70df907a61c783890b8a07a287ec105004943ee35384d69c1702c470550f987be0d2a87bc5f3204317d435c4fcb8b1e13627b5d0210519216e3f6885a9ecb3d947ea8fc70e623d9a103c1ed0062098c1034f659ed63f2c3978f649ed71ccc3968f6aa1eb026c088471f8136038238dc71b0bfe1c7a81fc1bb207e166a879c5ab214943be2c090eea1e3170c2f090ef8b0a135a2f4c4090b5610920f3c5cb03cd179e2f485810bcd1fae44883870ff61faa876c33111161f6e43c87daa1d710243188424a0db0f8c83641d38372074a874c3db0d71439e2e285e0a19b07e412b8024900f0164866475f8ee61d7c403842ea1cb005c30750e38c8a10be201842e883b102420e4fe9853a1ae27bacfe90e5e1cb47ba4fe99efe1ccc7f450e18806019421850df85a20e927b8c7250e463dc286ec1f70ca6183a86dc7b10ee514d609f85350a0943662e184d881cf019c07350d78df2277286ac0830f531ea4869c8810ee943463d88854a19f42c440f50cd880610bc04190cb900e21fc3b94885910a221c41350c988ce113461c50c799de0b94640482b90f220aa862c40908f6430e0208422a1831bc41d250bf8c1e1cfc376859aa17718ac367869d21761d4a85ec4790cd942ee37d85ff054a1ae285cc6470cdd42de37586faa16b0f1c1f550b38cd22c8243bc3ad07d91dae3b58876882b100420a50b190fe201a857c5890b321312856c1ed040d42ae37d86e98e7e1ba2854c4010c2a116420a50a78c561bea852c5c30bc11ba6374859aa1470b9430b80350411039e12a80a10221038e071800b01cd42862758120a0530f84814509fa132174a84ec70b0e89426e2ea909987de425e424884b0fed12de0dd81e6896712cc2b984b6a12b167c2ae85cea12707d401f86330602085a848c04b083d1d8e3ba8761800e1d8c3b0508f8baa3a1e3a58e57a01a2102711c627083908ce02a805700b2014c0288e571c463954743829903ee422475e82330cae3b043948e97067608aa119d0891d7a07dc84582331d2e0d243948ec0a11b185c1034e578236015472b811b00ae014c0288e251d120a6432c908920d6422c76383491d321ca4766508b83ee0cec118508983ee193411750878c4a19ba16cc2d907494216168834c9f9b3f347b28f670e4e3db27e6cfcd1f8e1cac7eb4fcd8e661ca47e647e190ce1f823c4c8810f11218e43f8862a10718d40268420900720fc401508191021ea283fc139074941f629c871c814b06fc052507b852e0a441d250798b5641de24a84c48ee31e942ea8771109941ce00d81908f3b41cc3ce50758cae08c2802c5ad200941ce4438840a0e3181437e506f89aa3ae2836c5cb0376043c0f4505983724162835c1f70cb208ca82bc1b920ad217e43a885ea0d31b9c37d5067983a1a645bb50658b5613123eac7710fa9418e44087fea0c31964118505f90be21d4400482f910e20ba82ec79310851f0e44187c29067212c419505b8ed620c23efc83310961f7a82cc5af20af0ee40e95055900620fc3d750078b5e401a3e9c7d310f21e52829c7ff1102215a828c6810d391b1e43686c6a09f17cc38c46778cee1cb43978e9a8cef3a743988ed08ceb19d42f98676a09b3a8c76b87331dc121c6327871890db2214443886c8edb1db4438504b86aa0e6c151504983f207ec1d250478e461c8476850458fe21e4e4418792a0870eac5b55041821207a281fc13f03cd40f6206840f0b3540ee2aa84fd0a2540e627e852ca06f0364106827ca06b0b448185033875a29ea818c25507760e92817c3bd205b05640e8502b858e0cc2814c1bb02f6079a813c63108451ec643f87b0a04b40241bc502391220fac3fcc7710ff1213e3af884f0be1408680d874aa03f05fc0d7501d851a406e44687cb90e61f2a3e4c8870f91406609b8024a02f06ec0f45015836a0f241f781df20271fbc808c8870f39403e44787a390961e8a806c8871109402e1f79009910a221c3f750078372036c802c3bf03a51dbe1e383f3875a06cc1f780ad0fee07141f8c76f0f3107460dc81d086f30fcc1bc83f0a00706cc2d183ad038517660da85b9079207722ebc5d90ade175a800c49909ad) (ReplayFast.packedGroup 6 0x46f426d89f51cde022c85e91391cd942768ef909c9e1b1fa44004e67a3be0d4c7864e65863e08f45884e639cca398c3948e669e1b42740cf8f0ca13b39dc8dd8e3a9e2b427403688871e2a3c4c22c8f22a3cf475442551e58b8a07924fac9f523c739cc73b85211ca1477e8ec91dea3c339b47379139a2720c7c7285139a27208f473c5139a27239ca8efc041234e45ac20f862d2339477673c87331cdd476e7828f23047a3bea8ecc041238b01b48e251d78dbe19d28eac06d110d474e32384daa3a3189c8b5484b9096136a24bc4970149412e1ef904aa39f172c0f251cd895210522f5c5eb0829469670e81171bb13c368d28f0ca397414c8e44f1588c6115c78a51c98c2a19aa8e3c651087d471621f85f322d546f68de81991cdd470e73c8e770e4e3a02786cf051e1a1c9c78351c1869239b28dfc4a9215146f6034819b0326469444384db0c8e46f433886d31d0546f671d8e770c4e46ee2848e70a25344a487151b19cf21ca474051a59cee1ccc73c518f8b16164c26c517d8dae0aea8b4c0bf004945662e29016a27b16b40e75041a0823c642268f22a25320443dc8222a24b1b4c33a5119a14a170c8d650bd853642ee329822ea13b427478c84431e25427622b844b1e2142362e186fea09b172c80b504188c6112c78d4f718cb210fa443c64b087d220e0778760910342942e191a4827f40f409f487f80c6449243cc057223121d6327918e90e718fc89e48678d0242ea33bc6772099214e03891b09097191c8be484980c245a241fc62322b120f6204912890771c847b848378dae3fa241ac1ed2119208e2dd909c903b189c85e41c38366070a0ecc1b503b1077e0da81de841707b4105420983da08220e2c1b30389071e0d981c683c306d40f041dd836a07720edc1b503b5089e0f78226843f07bc10f4431880610c2111c1ef044508860f782208ff70f8c82047a58ff61e923cdc7fb0f351e163fd87848fcb212c3f24135909604d240dc84b10911fb6425881c8ef31fb43bc4493907e124a3b4c83f0ed1203e41f880e903321cc40d481390e6204a3dfc8730f7d1e0e43987828f7b21e43de47d191061f423c3c8830f0d205644188188fcf221c3f347d7910e1f5a3b3c8670ecd1fa643a8822859f2204167477b91021dea3aec87f0eb917c642985f08aff20f42bf47e7906a15fa3f2c83b0afd1f4641b857e8927205424943878fd20e1a3e7c7e7070d1e1e3f28386859f1f3c16747678fa20b3a09ac7870269001e3b380068ecb1d94003475d8eba001a3b4c769000d44b6315912ca2b7017c8ad51b98b5a439a88ec0772239450e032914286a7102c1a9510183ea4402103c61b040d14d62078534a1c7019487150a38486428a848c4092121388e2048e22a00b06e48024141837a050212fc1f904bd08be0fb822e845b07dc11641cd837207320e7c1b9039d07560dc81d4843307d410c421783ea085a109c1f5042508560fa8214845707dc115441f8812107a212c40908491a163a08684887f102c21f42dd83f60b72282c40f0a0908460fa821083cb06ec0f241eb837607aa0f1c1bb03c510862048420869301d41a4517f8caa45fa8a0c0752281457e038915ea0d701e483550838812420a8dbc39b072a0d328dac0250c0208ba8d9c173004946c60958094a35f01ac0fb8299045d46b62c284dca35718c42a551a988ea102c29c8352a34f16048d2c58509b1453e316914ea06b0f7c81a47998f320e1c42587e8867b01ac19e47b98fda1ee28b3c23d22cd468e19b83a4a343044415c90f5058202848cfc6dd04f9467624a84c8a1a3193c38b508fa1a219aa83ac5b7211d0d260fb834920e944be897866aa3371d8440451998b2615328cbc49509ad08c60fb8231045e0cdc83d433d83ee0cf28cac8431053220c4145185a08a0fa2374c403230904fe374859b027e14128c9c2790585464609d859aa31f181438b506183ee01e432c9061045e0cdc83d82fd0d4946360f78285044508960f78224a2cf07bc31d9166a27b07bc8ad828522791d7e31c875ea31718e4217518383ee460a8c4c0290109461e0838024a30b148421848398a5220c62bf883110f220e28c1c33b20c10cf632b833c90b71de442d866aa23701dc88d518189a6166a8bfc40b00ee150421f517d8daa19c242ec88110b9137e36a84db89b6163426f477d90fe1df2435c6af0f721fb4435513f8c4e44fa211c409008e108a8bdc09701e51f8e44387e3070d430e32590c2a2f317f4337427784ee04ba8bbc3bb0629177e2e185dea2eb1b9c38b480b9016456a8b9d16f010145c631186810d9a1a7a2f5c5eb085d45be3bc87ed102210b6201842ca273019489c9142a2db07dc8305139a2721ee28b5c4090845202e079877f101544ee324866e8fff1ffc440806522751e2e43f878aa2d317b42f59167863e08928a7c409008e453a8b2c49509b9458e33d868e83cf079c87a5161826205ba88dc64b081611cc88d515f853242228aec6010c0600923dbc7b7101d453e2608420a187189c8a7478f8f1e219c861515b8c7e10ba8acc6db0cdd0d1e1a183470749214644088510be1455e0fb8230a2ab192c23791538c4e19ca8a8c3030e0144ee40490e2811344ec0404087810e0004044514f88de19b219ec33d046144fe204913ea29b44ac34d514b8daa19d2869d0d30ffd)) (q (ReplayFast.packedGroup 6 0xfc10a51d588ee4752922c2e50f52021a0e5c04302be06e40e5859aa03301bc80c413982720b72921c61700561dd43b990810f6220d41048f03075e094c9214233810a08cc04352438c76015c7818225058e0f3414687cb0f9d490623c916aa47f044c40342a180e20a828a4c62913d5220e021914902be41248b448218fc61f0413445ef808a085210fc7730f161ec43ba81ef23e60c7c09885ef043e220c410523d87ee0e9291dc4730ce948660249218a473172480b52378012085a8a4c0432291472e31a804d239548d602486330616085a25fc4bf2467011c20f523188da45aa917c635009a1092916c7f107d948ae0168084a45314ec2368f70a44f0c0410b5225804e18dc08d885b8d82216c04152238c6a01348b545378a6e14cc2cd5221850a3c0a897c637225d487e02691daa43b012c813521b88de45aa8c0c4d123014866314921785fe085a908c2e724214856312866ca427188420a52118c3e08228e6c621239918fe31f80270236201a907c64b0ce14836168834ea41747443b952098c4e11e4339520786a20c7c588520580f208c286dc64100ae0464142808321b6088a901c64b08e619ca900c07523b547fe8fe82310be6085c10a82f104d641ec1d28339045547f613882fb042147ee32c822ea3f309ac1d251f780a6456c8658080a3eb1054829866a85cb00dc1728208a3e7018418f8224a3e318cc10b4f1d9e3a215a8f7c2d107be0d3a8f5c5810a8d47a60bb8140a3cf00fc03591daa3c718a410a51e18c4e152a8efc58b0bc147768ef866aa377191c8dd51db8c9a18a48e5d157045e085c81a8214a36318d410b519b8c6a08528a3cf1509b544d6020841ea19f09cc10a50bb8806466c3744f29807e0842793c5c722c93c7e840835d04113c7684082089e3701b423b80949e33172c25b4f13808211f404a4f1182b20ef42d781d09e0b00e430b866b10ae418c8408415215a127413091209e0718ec11f822285c71dd43b990810f6208248568223044a0ebc1718253079a1e1c3ec83309ce717343ac44cd80ae08fc8c444c7898e16142664e718cb204041174e51a0ee12542c084d685430a8485d4c87804a06140884a03a39646f243fc3e1069d208609881688dd3018c37445eb806612a42f547bd8ba61f4442145eb89f2208440f9063216217aa3ddc2d106191dfe32b822e84b7096c30744a58b16164c26e433d894a1dfc3dd833d1d021ef423f8e770e4639fc7418625228d1ef63de81a51ced1eee3dd8427094a1dfc737887f08fe39dc398872b23dd21fe7378e790e521cbc740887f1cfd26de89a915a90e717f434d47bb894a1dfc4398f05136e104432d87bb0902069478187290e5e3c7c78e887f8cae45d2439c87310fe39ca4dbc9b71e3611fc78c49b788ea11dc79147bb8f761dfa3dec7bd1cf121fe3bf84771cf121ce252865b0f7b4774393833d1d011eee23a8e768a3b191c31186cd0cdd137e2d78b92894b3874736877f10e611fc73b877f0126110478890e310121914201805d03de21cc23e847708fe196c03e84df0332067c73884a51c7639448f18131006e1d84075887e894b0d5c252855923da1ef2252ce75219e26dc252849f049e1eec50185210a3a146c64387e69407220450144df8efe21cc23b84df1e2639bc39891ee9e271cac3918f0b09b6189485c4f118efe21cc23b8e7290e71dfc8f388731e263c42792c4a721513c4e736805f0882438c40887b91cee06948f58e789e231dfc78884751ce53c468f38e769e1b3c3427c4873a3ce1dfc4398e749e0b3c1423a8f109e0b3c642388f1290e711040cd81991e463bec8ed8f050e5e18ec02e87291e4e3ca48d88f2510e60a143608f19044611c43d891e11e25479e8f891e90efe153c20884811cf21cb43938e8123ce39fa4dbc555136d47c62138e790e4e1cb48f7d1ef09b547a6738877f08e23c6c393872d23d23c7a867d0e3219e13da4f5c6d521711fce1fe86d705811ef64db89eb049e1ef43f98378a3df3a048d88e7ea2cf01848b351ed87fa3a0a8f5ce6f22ce3942788c47b1e2147a678e91b109b5479e32a9174a3c321548e4512f885e1b0489751df90aa474685890e2a37f16ac26151bd806646fa8d8c6e721a11d961c4835481e71d94079514b8082189c2104e678b1a1792731c5f3218927d632486728eff27d4733877f1cc646f48d8914b09b546c601d91b1025a46928d8c1a523c12e4e1dc81d095af0f740f149f59c3a399c3bf8e63237a04b473a84db1102473c4fa8ad701da478c5c98c070d6a13d46044ad7a3c62b5a733c06d06a6221c73381a5236239ba8e2c09f01bd470e16981409ccf01b4443835323851dfe73a8e670efd46ee369866ca34b01ac04a50418c9245d2733d0411cce398c01d841f0dfe170c2b6513985ae0502820ce671cc600ec73a91d12081399e731803b238939962d781ce9cc739d48de91df1cce06943bf8e631cca068473884db0c8e447c71d850d1cfd39966ec8e7523be399c8de81a50efe398c73884a91cea469426d91a720ee27cc0458e6f1cf22c9485e823d1cd9398e0368353110e3dc41a88e631cde39e47328e6c8eff1dfc73984431ce11dfe03688871ce2116473c47658efe1d9284ec58d0bc1399e73391df23ce189473b8e710a0e39fa78ac06b2179399e84e819f1cea469473391df1e2a) (ReplayFast.packedGroup 6 0x40e29c6c17b07c20d2a9c5c62904f94e069c084dca713012c95253878b5e074a9c2c77103bd4e0e05781c4a70343d403984d6a6ff16842ea44bd878a094c1f4838706360a1a19ac4b9097a166a199c33506fe0cca781c0571e054df602584248f6f1ba43db91f2a29b18ac8a6505580ee45fc82a534585d60822847c065225d415629d93449a1b423c1114c9d992232742228c9499f3188482a4cf599ea34342238cf8a25301948945055807241529bdc039242612748a653798072188485650e58032439282ac41520aa42b29bbc2e522461eba894c64522514dbe36c912ca48b188492242e58c420b928bcc62d008e13042124d138c2a105213dc04504f533361fe87529987012496d4cbd809a4b6a61fc5ff0df530ce0388d12985730ac6618cbc985730cc6158c3e985f333461f8c2f047a30ca674c6230db645e49b74cd58202010c0974ccd99aa333265ecce9048a32f2661c24719853336674823f1999347e316841c99ab091c11d8cd49857090c1238c2a998730fc1208cc299ff33fc68f5375830606aa9a8c6db0c9a4d42689c1bf03760a64088427b8c5e09ec10a483f8c9a20fa67fccff1a254dce01f92daa6e304ac26e536f8db6188c34f520f8db6188c907534d837a06fc9a652db84ea4b6a913c633244d4db63fe827f0f62088a9b5c8b3015a24129b4c7a921454d9e224842ea37711bc8dd50d58c4200e486a90aca6cb16642c881bf0376044414f84d6a6c716640dc8589037e038c06e804709854d8607484d895e7091c0434a29846e020a4c5c98b15e602b4514535f8b7e077a9aec611047e19aa9adc6dd196d4d6611c8e74a6af404c1f651fb80f247ea9aac4670c2e091491253538f8a1fd231fc44f0c7d4d463118670a69f1484925534d8bf217ec0124cf5889a116467a534b8816135a67fc44319fd26b64f989930172270a4c5c98b136a02e44d64761828e1d8293bc5bf24ed08660248218937b02e44de443180b210c29a4c30b02bd437634090dca2bb06f40df915ca68f17f4351432186422c0a9a2c1bd072e0e740dd8191033a0d329a1c5b9263d4d0628c831900aa458299fc539069d4cf61e483eca397196403c91ca8d2b02e40e246918d221a5430746838e821a0c2cd533b8832122a99cc187031a009210cc30b04314cde2db92bd1cae174a99ac3e10b92063c25b53338bfe17cc380533187c205ec0f1532f8b9205f40f2532d8b9205f425b532b87c2062c0f153298b464c62993c5a3263241742e953258b464c6482e85d48243175c09087858f0a2132991c07f02494c862c9858d0a8d4c7e0ef931d8f3a174a98dd00d20220f5c97281df0d4e03a427051998b8e46642705319876602b40e253179f2236d42248fb2a62b116c22c8dcca6273e646d284671f4d4c4607d843b09b507861eb81e0a16f42dc186530f82b20c4a10cc6330431127e2be849f0a214c362e3843b09c14b7e1de92dea61701cc21f48858b7a0f5c27e85a50df22212984c181035d4a363a4927306ce4a32983c70b10f94c162d6902ea6070fac8048748a60303440e752ff8e9e179a97ec65704594bee2808140a5e703b435492f2a5f310ec37f52f7807a025297ac66516594bce14687cb111a4b92978c3b506ea0ffa977c07104554bb61298689017209a27f9c6651fe54bae129821d05114ba68bf8f7106994b9e35492e587ae16fc3a552e38faa1cf2177c3af03fe0da417752e18936029296fc15903994b7627486c6a5b718bc10a50718c5641c434f46058bfe181296cc5ad21494b5e376850482731bbc09c52d58e7249cc3a441e1a01e0782969c07504554b4631782128f9b1e8c3e645798b5a443a25ac4b50af2173a967c6a90e8d4b363e383f1038d4b2e2cf855f0b9d4b260689058a58f094c13452c5892a130a956c6b50202137243ec4fd0aaa14b23eac7d510f91a5e24d92ac8d271a5c349860ea5870f2c94ac5bb25294b0638592bf87961d2295ec5b724d54aee1df80cf039a05440ab925b0b0a022c01290cd257304ac05252b789fa22162aa870b0a2622143a452b58b561782957c0cb255d4ace1b283eaa5631aa43a552af81820092956c0f701494aae2c684c8a5531d4c2f352a7893e143a952c62d22d54a8e383816106a14a862df926aa53f199439d529d82a2009294dc65304591cde386874924e61cda949c3bf25254a663cd882ca52f1fe443e52958e161d22949c5ad24b54a4633286caa51f0564188528d8df21ce2945c21d065d4a2606781cca50f0b1c386821d065e1f6c445926a97a71c345e952858b82159c2f1528382860c4a940c567214949fe35486c6a4fb16b493e430386061a92363c6c70e9549f63a7910ea4f7171481447cf858e08743e787cb05112abe1ea83d7155d498e1f19262a4f315642eb527787ae1d2480781de9ffb1c347fe52758e7249ce3b5888aa4e31f94447526f8b5a2e4a936c7150e9149ae1e8870d0e9149a616387e2a4bf497c2585267875e169405c9265829a071a931c0fd22b14986326822ca4bf20643cb525d9066223a92dc0cf03a5496602482109c2b0584383834e9bf737ec70887311c29495e3148212a4ab16b482b5253842608442f98009045d49462d681d2a49f0f641b983fea14302c407681df21421e0c3d0524d87be468c151524b80ae114c3228085219610c2924c629248f))) (q (q (ReplayFast.packedGroup 6 0xb441a5548b896e01bc80b415d8776057406a81cca913403493641e78376079c0f154878b02161427054218e0e508493b8a9aa90b2c5ca108a9b29071c3493b54818866171c26b5439a87236329efc5c727bd51fe38d8e92a8fb195c038822e986730cc63483a4a8f70c8c715547980ce02540058110a8ef198c3645471a8e22e1aa3ac5050b3551ce2de83d724da059ca0a547197ca5124562546fa8de090411d8e6ca8df357411a8d5aa8db51b411e823b1ad151b674682471ab9511e57e8b3d162e2a6c1e69446a8d70f5494a54698c921c74a33c5f70cdd51961218e8ca8c70bd41d254618ea20ffaa2fc21d28955166168938d82f651649c6545d9e8236341208f00a867172c25b9433202d516e1218e6ca8b30d3c32b822f00e2078a619cc3318cd386e03880751c35515e3868ef6a8ab509c085544987a6511aa22d44517fa0dd4a2454538e0e1d32a24d44915d251145fe82a5173a0f4c1599451a88e3072a27c06b0efd5126a228bfd28920acc3a8544d80d6455aa25c3631d0951261ee83bb07fd511e35493c9201e4b92a22c3e703a9510e0c7834ea8774a6ca1d544180ea4662a1fd18f0a8950f697e906b045601d42a4543ba0d64bbc26d54399afe08e46e65437a7922ba2a13c2d3026e0c32a12d42717cd508e3aa8cb8a7d71f143d052cf8fde0de2833c39305a621fe08590168ff71a9ca1147478e1a4b3a197c32f0e8d09461d6942483ab044c43f83bd02b21fec5bb81d516ee0eac3aa825106e22f9c83382b884a30f2c1d583ef0fe21f0c0ac83bd03724fac5f382d1061a07f4132825104a62e741ef83a5167e0dac679540182fa06aa3fdc87f130225f41e5943706e22cfc5f3870d272e1fbc8069295274e1d2460c8ae90b661fec0be81e5173a03a4a0054378eaa3a9c1b58b3ea86b171c7b8540d8f224e8a9ddc3bb27760c3243fca8b075a0f2c43f942f16ed21fe3aa8cb715160eb443f8b9d20ce50345f3506787960d8438683ed0fde403494a93a718325044574487f875a0f2c1f787ef0fe24044806879327924a549c18ae9183230542e4817d20ce1c1c3868be705a20dc443f506784c21d243a3856f0d4e1aa40e28c1d20ce029c24a86e109ae455426341d5814e02c40ea85af182950ce0b9810aa7bf4f7c2a254318866120aa17d3f3274550b69f99382a857050c2d381c2a79f4f3c9308e1ea8530eb49c15427967e08745ce54258b4e0712a11c0e922c9508657e80ed1535507e033806f035150760ce84b6a83710cc26d54198ada06c2a0bd3a7282b403c0ee4e15a74e38540ee541384ca07f4189540986d60de2816c1fb27c51fee1dd83e325be40b406280d50b02161c3fd9409004950460be81eaa81f32dca06ccb920694aae2c092aaa817167481753c98b7e4f22192c325051146ce0bc91b2a7c3019c04a50fd81b64f82085c10b21f950063eb87c9043a0d7ca00432f870a0a04197518787a6077a086c10d230d50260de82d3206104262b481ae820704240815407841a056c18954059c424bbc74254038f8a1e5a9fac36b27e950069458385050d4ffe87a80090e3d4ff637d830ea7f701d41174599837e166426b84dd086e04429fcc6fb06214fde82f868ea7eb0d8458b53f3a08a0fba9f8c17b03d5404e80983eea7df18cc37d53eda026077a9f5c3611d4d4fa62d7919ca7cf0e6c1c6830e8207040c01253e582a60092342c30f0622012410a449989321a129f1c2d300494f862d781d4a7bf164c26b53638b1216649b184c8a7bb3b1c73a82391d114f6e70f8e1d0472389a9eac1d127aa074a12dd04904b60e929ecc04523c54f5e0389156a7ab010c07053d383a60744021871ea7a3087470f53cf9c3a389c12282391a9a4f1470f53cd85aa0e929e5c409081612029e4c0ed03bd4f1e2fb85f30e394d669dd83148f57217c3d5534b881a4d2a7a6d3591e9947e61dd82f123f11bb6376860ea78b01ac11553c385e20e929e0c5bd03bd433e02290cea77f059c9dec5bd03b94eee1cd827ca7731ac4359860ea6cf0ef40e8535d8b8e137210fc061043d42861e990a0a4ff0f5493f473787a21cda912c467244917ae22185ea8f6f19143db508f889a423a9a2c6dd199915ce31d935c893f15cc24f52058cb24812405c05f101544be226912e9407116450152b187aa4ac281cc5b5207146ee30f934499ff189c8dd4cf599ea33fa947c05926cd48861de928e8467009c11944cd88d21332738c0791ce1473602b9220a26300c48e641b7808e44c209ac1b702691d9e0f98766859f07cc1674493880a124a9dbc3b30d294e9e2df93a6a4db0f4493653b58b8645929d9c5ab2339484e01c9212a4b70efc92d53b1809648c2914c07724513dd61ee91589ee73dd439087290e4e3dca3fdc1bb0ff507ae2e581eaa6fb18c49be519b809a466a8a5c47d22953dc603c8f70a203013488053ad87ae404480693aca75f0f7499653ad8b7e4e9c0ee870702c2151a9d5c5a109d2175234ac5a90d294ea62d483ed208a1a529d3c3d70e9149b62dd926ca74b0eac1f453a38b4e4c629d0c5bf202240340ee83230e914e0e2d4938283d70f8c08781eaa73f16dc2e9539d819e4b7a9cdc8410ba54e662da85a30ba50c96806874b0e8e15ec19287e2a72f0d7c1bc539581fe04ba9c9c5cb272303fc80b538f8ba6395c3a450398aa2) (ReplayFast.packedGroup 6 0x534243cc4530c8a21e280ac3cb0b7e40541f780e90fde404480681dd274e4b940b087070d4e412aa68c6a70545533e0749276a99b222494a54cba98e0fbaa64c64b0c1d531e3f894c58f2652e2a61d00d25611a5696394030d29530637393330e312e1e1ea83d1170d52fe1b383ec85c30e141708264a1db0f4438a90ed24d952f61e483eea97718a410b428fa0224d7a145c28f07020a2aa5cc3b10b4e05340e153bf879e4efaa5bc793038546c61228f7c8fa701348d842ed8fa60bb2a5ac04523e1529ea538e9ca9670114021830ca963038c6f754918e1a5242a57c4bd0fdd52ae1d58266a9170eac134548580260024070547f803e004406e547b8b7e0f5c0ee53a187ae4e82a36c03b23494d7e1eb935e83ab0ef4a3240a3814607529d1d3a3007e0c32051c375014551960ac85ef25bd028e05183b528a30f6ca22d43f07fd510ea5582a2a87f0ab43a854378d6a45926c6c23d1b1950be12c80c7092d50ae1e283e8a5071bcc94154218c5218941895413886650162e3943ea79f408c3a552e184b24b829e6c76d0d894e8e1868e3304294bce317869c831717f434e418583160614012432787a216fc9d3832703b9488639f93cc9abb35a46ae82391ab542ae3c99318a0cf1b9c82786fa8147028ca22811306ea0ae2826d25d0a51410616883e1288521fe2e5903d10fd40761d583ee9ca7086c1a54323862238cc85540a38646028c3aa85cb07ba522c59f8d4f17ce5094115944a8bdf38cc2f7830c8647028c19187549c2b16fc1eb9011201a3852719c30d0c660c42718c7070a9938be2e590668147028c0ea4e27902a20a4258857d0a1d07560ea8bfc97ef0f549794797861e18bc34240a381461e5c5c7d22107264bc23cbc0a3288a0ef40ac92df25e20e4c18686330bdd12f680693a6864b500c13440a381462a2a185c3d50f920c9208ec18f2919028e0519445186612f45ce83e7078e0eb4a228b7704a61e5c80881b305be4f243f18ae9058a172c1858389202e03a408e4b658f261fc45a2c3cb07dd0cbe1e6900d0fae0cbc3f1495384a60992348c04721fd12f65fe83b50366028c5ce86910766094c25e82c507aa1f8c056879787661e443e0942b282512f6056830b87660c3c18881fd061650aa051c0a3097a075453844bd8146511425e89530f2d047608e93a292a702b41d981b305be07549d18791023a20bc07480ed159e172c814932f239e2f345fb81610e1a13f42aa85bb0a591e5ea2281d516c912f65c78b45075a0f2ca1742cda1ea002487f411d87aa094c3c887970f260fc43e487e30f061f143f8828d050e07cc08e826904ca1ab43558057046e186c01582090f4e1ec411282cd097a254c4274e1b8d520f5480e92b09baf129c9094d8787aa1aa41464d8187ba405a6b9c6550e31353e2e590288f9b1c3c27e855502ce14b23b1c76301091e061ea945115d10c8e5ce83d51bae0c8c1ec869104a62ba4a0b93c904361f32348d44516ed0c8e5ce8be71bae520c574430ba8060992051c113288a0af418583b5288a1a4405183dd275e4134191817b1ae50c8e074871b25de0c8c57a8a2d162e2cdc05687151bd90c8ea128d4e81470c2c1da80a305a20f6418683231ae6064c1ff86df0f0135ce168948d28fa0d3a191c0a307b20c2c1da8b9d1bae2cfc1ff8e1d1c421b7c1218e2681470c2c1da80a3064603a49778b9d17ce2cfc10e8d4e8f9b1f341434d4f87fe501473686df28c930ce5bb80ad151530be6c08d730486361a191c30b1865028e18583b502260e4c186815b185e03a49778b9d17ce2cfc10e94051cda51bc12180670326025474681111ca61b540518323290251fa617c691288a30bc5ce8be71a9e08ac97e8e2128f6386a6a7cdd51c3e0874719469186160ed4a2281130d220f741ff86df209a43fc01d8781a2122cfa348c113288a038c18583b51a9e1e04168830d02b643fc06e801d003e06fc04e809f074a161c2c7873f0e821a426a8d48d0efe0d3a348c4dd0d66183c348863109851e061858c2f0226029c5ce8be7079a1e0408e8e2f001600240888d509c5f029ca228b9d17ce0f343c0811d022643fc06e80131aa308aca42821d1c62090471747818f024044a1b4d4f8226511418583b507260f64186815b21fe30ce6178b9d17ce521410e93ce985f375c5ce430ba88a0ed40898633042a0c2c0068009007e52bc61783ff034e0af436f817b045641340748b3f28da3a74a02823f1abd30be6a781130c66511410a800b00120444185800d007e52bc17b83b5173a375c617822f0bfa097c6194c2fa88a52341a681830dce1c5c82085fd04be50846178d5118da0e926a8cc2f1aa231ac1d24e3395ea02b45164d51847a08ec6a84d4f822618cca22821500160024088803f008a08aca428b9d1bae2f9c10e8d4e9baf03b45744d4f9bae38cc08d8d4ea95f0f641ee822b0362069c0c885690df617fc88f9485295b51b46af8e85047e3a72a55d16d09c152a60bc91cea94f08e47424747879a1d1aa52c3dd07fd528e32986b8a82f16fc1eb82d1069a52343838161282d519e32494670e31528654486a9149916362c6949f818a0292a4ec10b239d526e3859276a93310d426d5497892a5202a4ac21d1d294f4607693d0a9270584a0ac3d70b7e505497253678b0e4d9aa48c70b17bd523e2238da6a91b)) (q (ReplayFast.packedGroup 6 0x18c42d882d3061d4cee269840b28aa12da191c59f23f60ed421984d309a21734a8881bb096e4cec2a7846d032e40a419185b1098e0114617952b135f4cdc4d7552b8b6e174c420900d2a564c9c57b552b943e51ac515432385a60c8a99dd33b091551962e68754a71f16dc9c74b13877a1b7c07485cd0eaa0ff415682b323f6056481794651e224b7c0d8859d05a2029c38f854f008a30bc4dd8c2f0243048499b8b1285a70b4ca3a533b801a4cec025804d0b620c34a3ac39f05aa51d2a94c7bb032149ce939873caa4f16bc26150b7a16e0c4aa92c3d72685548e98e933caa430f1484f49a5933e26249db89a4aa3f02bc50654b3a9660392a8ec0cd00492be61e98af8aa3718bc92351e985a647a29a3c5f3268d54661d68704aa2f168c2d08a82aa2b35942308eaaaa27168450054a7a94e39ba6bacd7527ba046c6ae5511801600240884d75931602bc0588a1c944f35d45138b25015e26ca5f5c4eb17d5543e0d881af02a60642a85c559150d4f9602193e49f633ec47e384551b6537967688d671bca08fc74553c38a6e15b29acc39307120c52560c03d27c92a56560836b06c22a52027c15b009d4c761d683ab14853d467108e99022e377279ec3c716e935366a68f231bc604546b24f23822e04646a34e2580da00fc04a4d4d9c4a375408d8d4c9e0f16e498e81dc9dfb02c40568a129df70f249f64ef985f64f0a6c8cb5713be4c9c5304d798b6a174a6bad50b136530be6bc8d911aea08e41228c2e9b2335e4123823d185d35d66ba823f1df135e66bc8d91046a09046174d919e7a08dc6c84d799e0e3bf411d8d789b0b056c0a9810a936b13c427189b49aef3c8c6bb8239048a36126bbcd77047e3bea791cf231b7e08dc7a852258c621bea76ac3bb008e012c9ac483d907a0c3a6f2cde51da23b1476a8e8b1da6359c308805724494b3e80892ceaa1b10fc2ff8504aa0b0b4ca82550b82422c92a82c153028154060be85690a8953f62788c04a7c741249f183a4a98706c40d3853b0ad952862ff85f30df54fe60fa81fb27f104862758120a7fb03449c353f98c1a17ec9fe53cd8b720f249c2531f87a64d0a560ca9706c62b02975c4eb16494a2e1e6928aa50f160c0a050fd8b720f2498f50458b261382373c3110dce2f92811c3ab13912f9671993f8978316d42944b9b81fe4cba5c3c0150012057a5bad3b7208a407257ec3cb20464a5257ad4c3258d1a561f09392851302e4344869482db08a40b6828917822c244ec939125922aec5dc82ab16fe1aa4158866516a22a269728689149b4f34446428985120ac4a82428982da0ee4a8292c929fe2cfc1448a3f83fe2dda144d4ef0d423cca0b6d505272254040b68bc116122aec5d183d705111f3e35492ea85130ac41558b5116fe1aa410e8253051105b6a8293912a020ac4155816d170e43f457a87cf14d228fc52694a1075e53f23e7d50505562e741d895052722540415882ab170e05b457a90fd0d522a242df8b870f9e2d741ad928695eb43f457a8afd162e0b1ca7a88890e8d2a2655394fd15891f3e35483b104a61f3c5f3416d970e43f45448b7517362f941d88253058e1f8c0b6550197865404a84c369167d541e8cd92d1220a131aa61d4c30f81408685c864720410bb637c82eca723172c1ee9390aa0b08a450354ffa20a49640e654fb868641eaa73c6330df9538e37c8bc2a6ef00b49bb50e58e72439430754e1a9c62f0aa38c0d5288f055c0e6542f833212da950c01b002a0442376d03d0dda166a94ec2351ce94396872801f0221499626a8480a49b0ec42d39264a1fb06cc0da8a16a1db16bc0ab94faa02b408c9364289851230ce3e5888d0e8d2f7e0b390ec8af70efc87e422981462f0c6198bdf28e2511c65b857b183a2ff41e583a907de1fbc80692a107960ea41f787ef04aa0efc1148b3f182a2ba41b284ed201a4b94353901126be03a49d38f6f249a165c9ae870b183108a61df90fd02a2055c1d4898112fa2ba480a810d04520efc87e942f02ae4a72a23c113288d51c65ef8bfd07960ea41f794578fe21e4ca5c8a8aa88f41b41604bdf98660edc152924f288e2f7c2bd5447a94a3a9ca38835b288d2f7e1b983dd275e515c5ef871b29c13c661ee8f18a7930f549e44c33a9ce044c61982c329fe2ddaa81c1ff1d0553fe0518b3f03fe53fc05380b120b23052619cc3316ed54061b98ea698672cfc0ff80a3186653fe6f791051d0553f612987cea5432f9c9508ae8a9f7035c0e7526b831e07aa3c0c279057d01ee21d807a8af71e045ce4171a01a05c42bd926aa953042ca548024a17f195485f54f98d4a3bd2a7bc4fd0826143aa7ac253075e1e1aa79c0e909b553c6828868129b953be60a8b770d123072380c6310e0149a6317869a85db0ec417694b89ca715bc0e14739803a005c08842c58e1e155439c4287870a0b1472982868de30f3493442dd8de2140416e54ed86b250aaa75d009254146b62c091aca79f0f2c9e75457a8ae4cb438d54e987525352a73c0a317850cbea62879e82e30b1c197416d8f2252e2001c171000605b2a72c433091150b61d6942ca9c70d645f354e18e163bda176c14d05d9537e01d80dea9bb17cc35c54db85ae0d3a197c70d065d5366a6383eca9af0a3c3f754d5879652faa69c7ef29a3403494a504ba02240349af92e501d2) (ReplayFast.packedGroup 6 0x195e39f86570e2d334eac78cd329ce3374ac8872119bd564639f8538ab1f102c3a085970746163c2c381f50e4e337c85f86330e5a33726b9c73f1ae514e632a85390e2d5636683872d19f9562e2308cfaa9cf1cfc18094e6a5e71b4497941e1a74e16fc0f054c98e821cfc20594c8ab130114139871f82521c7aac3c7410b2e0e8c2c785871a1233dc20590beab0b1ccc3978d2cab071cfc37d5349809a4d22ac0c0270236020aabfc4ad08294bce3a0827525e555f62209222aaf7118491555798a0e34a25c2c70b170925163858944aad755e467e84591a3933c6ab58cf10e5e3502ab5c7292ad555e622e846319f555de31a854aaaeb349cab9c72919c935163948ce299e733cc3948d44aae355c4226845919ed55c6687844719f555be2f08754aadb1cbc69d556b8e4233baab4ca090d122802ab3c3b9039910be22184a70c3210bc0008414aacb1afc33d82630d1d45f61fe917c9a1b18ec68655639aba091411f8e6caac316ac887555f8abe167c9cf428d87de0df414650758d5241d2aaec3c90b72426aa15c361285552d62e283dd096d484618094b48f6f08d43db47a98f5248421cbc39d072e0d2aa2ed45d047608d46bf48f191e623d41ac88f0945300ac514555b84e6466a870c27327b13a1632290e09abf39bc74282371abd35ae1318d6aaab34fcc80155578aa24e62aaac389071645fc7b8834a9b0708d46c149ff8b72175472b93a693f355544fc84e313fd555627884eb1805554e5c392f693e713bc27a89f2aaa31a2457b5195a32a174243dc76d108d20ce419887aaa9f0f5c94a54bf875252faaa6c6651d391fae12987eb2561552e2da85590ba5552603890888a5f1c2c2975533aa66136aaa3c3d5271d1f362de87cc971f0dd45c753a9875a4ea2a36c12d28d94b861dc94a4a37700d48dd4107820e4b82171c03505c5490e11f92428ec310043b0537b8c564dea98dc5bf26354ade2dd92b6a177018c85d4c8780de321a974c07725d14a361e5928ca6cf06e417f93671df155162fc8672aa87138c2eb4b8387a22e0a4cec3ad13395506421939eaa7f167c743c5b71d0e174aa9ec53b2a7136766ce84591b7d54ee187921d0619543e99b8a6aa7cf137424d80e4a7870ecc0e253a987662d9a066c0cd22d54c7e106804ea59f004c00480e4824317340908754a36b07dc8da499da30a071217cd2cf26bd09760a982f882430adca3281210dae41148d684db0dbe1b7412e93a905660ff415683f70a9e1734817899d092a4b149b1846d278526762cf80e323f652b46a6899ca36f16e42e98841201a4b928c3c0ed263d37960b08143034d21de1e488768b3303b48c3425d84ba0aa436b812109b647ec36f86dd0d760b7c2af8de504e61662822c58f0b2e1372589c5c70a8920f69be93e684bb1b5c36f8b130362054c0ad81af2752048426d840b00ee51941da93f9004a06fc24d84dd26ba163ca8782d107b20ab41d292e923f60974a4c848b236e466c41e458b8b164112a9cc077087d54de009800901b954d632c860e935f52140e9499da3f626744d75533a6ba10fa1a4c3490a8554c6269841e944f282c513552f8b6e0f2c1d6909a944f36745138dbeaa5b17cc21f552b8766070aa8ac5b7257d530e1c99016a8eb0e4c1c4830ea8ab4a6c995822ea83316dc1e583ab2135505e2db83cb21354ea62e581210b9a4ea29ebc5d7212e0de29d4d01707ba1d5299dc01b001a0382975c4ad1bc5048636b8120a543163c2cb84d6a3d311847c745999aee166288ad22304e6131a24cc89d09c62262090c499024142de207860b0c021c642a64f87875a0712505ca0b1f3611247dc4b458f261fc4547c3cb07d9289e2238da8941711542308f86936b4cdc5e349a58c5e1a8a2cccec51ace3b4423385988d0b0f2c46d42f98a0247a2166c3ab168904862e6812105f21d541ba83b527f226d485b859f092a03a436e86df055a1a1416684c921de530c0a194ad0abe16dc2e98841108640443c989a526be070c1d98a8e936b0dd49d79115283126969af8a0a933b505c4ce498b875a269217cc1210b9a1d541da837527f23c7436e86df055a0fdc34290b7144e153c0d781b100de445408881bf0142038c4c594ad074a26d417c8eab0a0e3b2a513c5cd216e0dd478e80e9144d44ae0c1948ca22b172c9a58d84944f52b44da8a272a2a3b1a85bc375205e0564a6190ee8d0b445434249b5936a4bac4d945038a062f9278ed083083a424431883128d0b01c411792ef0be60b4437d86849dab18ac89586a2987f30fc3424e2f8c4a18a41874d758b3e4cda589c5cd07fa1d524d2c5b70796427a2ccced11ace3b4c7458e770c2215cc0158f1c89a7013476a412182421266159946486471c3453341218dba173419190ef09a6166487f86df090a1d541da859f0912153c8cd840901d246741fe842527f217cc318830f05a238bc9eb8c2f093235d409044998b6e167c24c45b187664ea22ccc32321de40ba269c3230dbe121420d804b009a51941da83fd216d12662e98841108640443c9935f13490c8e58986df0dba10cc03984d309a2102c2e6946507fa0ab415983b507ee4fe48fd832321fe126426385b1286604449508599014251d41d2898ba95a324c6298ca7095a262a24cc433086a01cc26984d123364cec08885990142126491090e5082e)))) (q (q (q (ReplayFast.packedGroup 6 0x4112620d1a9033606941a74c3d995631342538c8d1a2a30f411e8b34987b07d439f8741081619443078633187a06946474c3d987a14242868d2c987b30f43969217033e320261ecce7033e31f2601c3a108161d0439f81f518823114328860f0c66218662387210e5a3124ac88c3c8743313433d86bf0742310461b8611094e218461091bd0d1b200442f868c90c31a9c68a958920890e861d086a710c217cc3198c4f08ea300cac64c4f80da165c712843f02564d72601c8610c660e8435386870b1e161c23a8c030dc2313c90b83fd2add313e696850d18fa067c8c44c03989a129c68a86bf182d21861d0803f042a09cc47e81f518aa00fc10a82610b1e102c0fa85870e82165c1d190bf0c223134253868f10c2200c8de8f2518ca00dc3938ce50342313a1d0c03f189a1afc33d843d1a02186425383a1042a433c1308c0318bd0e86036803f08160e841cf859503ea18cc63a84752b263894012812d0d2d31d669a95791a0131b611f80571a1931ae47e8c9698bb34ec39095911dd5315e681862f18ab338cac34c4d91fa343ca648d21189623f468794c91a42102c3a085970746163c2c381f50c6642fca739574934b1d044d24c4b9a4a1c843968d272b223472601d3f72ab523f664d956b229255ac6498c03094e12a462588fd1a2a109c2cb858f1a461b5c62e8d3118c2336413990cf047a44143198ced05fe320a625cd15084e165c2c7926919e63182601d56b192634546258c0324d234c430c843d1a52335c7e5958918ea317a601cc4b2ad63454213843d0e821cfc1c8839f189a300c2408485007e3f2c14f8c7b0d7217cc0d08be5042d3136ab58c4b1a52345493488fd084e165c2c786c319b208fc11e8c4319da31ec26c4c4b989655ac47e8d15084e165c2c78c5d21a24bcc626958918aa08fc11e8c2118f6315a626c3a1073231ac626823f047a09cc6118c6d220a04b49b380e2a5e7109c2cb858f26c1434621385970b1e317c679c04504e61c7c26c4c4b8d7655ac6498427087a165c2c792b90dae31746258d3119ae186463ac7ff2ab5312e2c78597084e55ac62e8c9300be46f43fe90632162215c21e873f19c23a1428c8c4b21a233ca625cc930c2a18e4213843d18ea31ec62552b99a2a348a02fc05f022e17aa934c74124d1462e32386b920a70a7c26c4fcb884e165c7e54d238e8218bc13a86a298f700fc033812b012a069424048fd91fa324a631c05f2315317615084d891fb345463192b911fa18a462e48fd98c631ec01b843d11fa18cc6918d330a1a3492699cf2520a655b2691c50d1a6923f66318d1511fa4ae469048fd91fa318c68a8c5d094e1b0c5994c5d98c634548678c5d095a2cd247ecc630c3231ec01b843d0e7e1aec47e86390cd6215c28690631e4a4bca47ec6bb18c6186463d80371a2a109c21e873f03ea34842538b2511fa10542428801007e217c10a826122c64ee46994c6398f61cfc6318d230c5e1434979c6fb1a49318e63d8cdf18c6143469d956b0a3a34d2631ccdf18f618e46318a030d82143469e92f31a75318e63d8cdf0a1a318aab6c6390d864722631cd3b04f6318a63dcc7b1935556e019957e98f731ecaad84a7095255b40248629219e4b6c630556d8952129c91a95772b0648d413d8ced2ada34c2ac1cc5718c61cbc62f5577884e10f459681a3090155ae21392a0aab7345459a4c7b9a2a31ec59a84a7095231fc13d8c4ea573129c59a52178e5a1ccc67751898e5e339a864d0b10c724a3a6a1c0592311312e625866a8e271c4c4284d298e820a6ca514c4b989608fc6704c839a86342c2868c8299f7012490b4ce58e42560c696443d888233946949083087a4324227844919f5432661d8443186d10f667284411a52420c21e8c3919ee116c6874d298882488c68ac5970b0e131413d84c299fb432461d84551a1d339667280670b1e10f42cb84d889c3163c2cb84e099cb00fc21e8cfd081217e4300821708820e441cf8ce52ae2565488f8d119a2a341e68084431a4133f61c8839f19fa341cabb87d299fb110401f809519fa006c21e8391073e07d467281a1034a344495785ef0421344601f84410b2e0e8404a92b919fb00fc2208095073e16540fa80252b2633f2683c441007e025421e8ce523360ad433a8d071a22343c2288d209a23118c2258d149a0f3444694844d1a3933f621e84410b2e161c9b9812d0992420c672cce519fa34442218d1c99fb115c2228d0e99cb33dc67d844b19f910f622083a10b2e161c1cf859503ea102c21e8d0719ca00fc712806d2ab64dcc096812b0992029484180252ad6564e0cd81a1028155de8939594aab75324abb8d00997b165c2c38cbd2ab61322683cd07299210f4abe8d009a0f10f42208469244614e639f8cfd19c614e46844ce38e521c8467194e71a0d1a3e33d86bd0d1d339621e957d186d10f620587410e7e07d4672860f087a3394ac9845908ba11842208c3b03ea102c1d0839f0b2a00fc71282151a3a066c0d08141004a4abc34b5595834206941884ce5ab26116423084110c6630ecab58d25034a1cbc6725593994653260fa8629299141f639f865520f94cfe8b6933f1ee1563e02a957a995b32b43978c8eab0b5614677872d19cd54d60168f24a7df1d0439f840b2a69217642e868c8caf45bc042453d8a7a195a66fc73f27dd) (ReplayFast.packedGroup 6 0x1c843978f8298bb3e047ff87291fed261e2238dcc92e73b2448cc98712321a244b94893878e0fba411ceab25d63b22342c9870c02181c35c840b081a317434286010c0e1ae46698c910a9e1a9c4c084f51a5d1a1634286010c0e1ae464886a719a6153c30085f908161024411889325ca16fc445888f20b6206c45789810b8616ac2b3856b113e19b444c870b09fa33d433185291a0e40f2457c59f0ba5208e669840b081a102408091a709b213142e385c301a226042a7882307ae54fa411c8af11ca208c72b93989a6f03a49af46858c02181c35c840b081a1a1462ec5c320a5251638689448d0b180430386b919221a9c3a889810d0a2284767468599a6102c206810109b216cc2a782ab1302347434248cb98ba232a698d31526251a162e98841201a3a1c97286849a5f34bc2eb428987660a22697c841201a4b944754cd3881610342e5810f09b125b630385f9081251fc34e84c69143334c45084eb12d934162d78d049a5b18042fc840b081219bc2404cd389d2334a635cc6b081610247558eb9088e3b1a4fcc5a3075a55724f9c9f909d227ca630c40b0812318498b844708aa366a630c40b08123e146308fb2903320644234d2ba12e0fb2691c56d18e5348611b8e749a3b16844b9479d8f3a174268cc36f07fd345e1f0817b2419345620585c902fa4cd485b4d0f824e069a685c5a70df240ea5a2cb450385144ea5c92990a25341606884c49a071a4c71f4d01a52e1cf2675c3cb19d533de2d7930099e711246b44ceb8752534ca6a4ce78eb208a2672c2c706ba2f7a671c5c92a01338604981b098bb25cc30385f90022102400f80e50d46246405c93b71c06385c3c984a718b9337e9db8cd7a0ba175a669c4f5113933461ea8e86997b0f2c9c74c9d9ae208dc74a4c95a8de357a640c4eb0ba9316672b85ce98af102c2048c568bc732446408c590bcd16462c885e29923320430085f90cdd320e3448de8990331cc9e5896698ff147c72c4c7d8b82151263dc3dd247131ce2b08c7298eb16040e84c7388163aec22086010bf219cc2048ed1088e3ab2638c6012a89282e505845308d2117c7c44c6d888a11446cf493b8df224ea632c45d1b55316636985c3269531362e1859a9883102c2048c4118ca313464e8c9508863162632c40b192e111c2218c6f194531366268c41081a103c63285db0bba166a632c40b18da31bc29c4c4d9882102c7618c65088a316476d4c41989a102c2048c931d6e3aa4648844b18823ab2637cecf088218042fc86df0cd931b622b84431d7531ae205840918d63aa42268eae98d7110c22c8ebc98cb102c2048eb708863b0a630c461291d317e1b8912a98bb210c2eb4c5b83e207cc3c34c599932326c6208ece98af024c2414c55815e497a626c4091d5531062ee85db207930f6205840d0b9603fc26c4c0d89563ac2601c55f0ba525a62ac896909d6024c44f4bd1830621c259ec89309d62382592c33923452696029811908ce020a42fc05510bd23f630b866a90bf00ac12080849017026408a880a9003010481347ff8c32556a29cc5391da23b142268eba8fd319a43318a9c8a3f147c72a85231d81147e290851f1cbd1a4e3498e3d0a0e3902349c50b0a123aca319d08301a6466a29cc5391d8e114475c453988c6112c75e44f988861ffc6eb44f78d02537434d443d887a2cf43318b28887b19943348c0c874711e491143a18b1e161cab742ff85fe32f491742ff98d60bfc8fd807918a90bfe17f8c6b29920e84626843d0746340466b802d0c32129c02b8415100220143f487790a72020c11d8ceb09ee13e42e686bb1a6e0ff43ab453998d653241d08c4d1a2a046408d8c712b12317a1d1c2ff0742313468a843d0e821b0c30883a319a208fc2b98c6d10aa09fc3d885390956316486795890be631bc8e68d050d721b5c685453998d653241d0807d1a2a10f4592848b0a9e14e21d1cc4d05fe1b0c63583a1087a54d483188570ae60e8c1238cd3199d0e8e21e83a105fe3134361953520c6215c2b984a71a2a2ccc8e4863719c21b5c66d42ff98d653242058c4d0e821cfc0fa83a32572340c69884a918c201143498d390ca2183c3198d3b04e60844286872f18fe0bfc6764693a57231ac3498cd923f61a9c6274693a57231341d18d030952318463594c91a620e840168d15087a08fc86d958918e50e8e68a83a31a46340a1d1cc6b2992345460183a1005a01f463594c9189a0e8c24590a90ffa1ec495c869318d60e8442f8cd90c76015c11283190e1a41f4775485f98d607d49f7863318b91a4e63583a11a2a091c6918ced29ce31721d1cc6b29920e8468a843d0b2e2c946918d31047e33648fd865900f242f414c953287430e8447e94c9187249241308cf70c52313468a843d0e82165c2c781f51a46433c68b8c5b0c32129caad880110be0e8c35d86bf231634621d1c7410e7e458c68c86470daa25b430743a191fa325c68a83a1187a0e8c6918c42874723f40fa8c5717a2102c68a873f03ea337c1d1872d0e4e34ec6a09269134a195434943a388161d042cb83a30b1e161c0fa8d2b1a5a18bc39090bf1a5d2f466268d15087a0e641cf847523523104632819b22da12a46428bd1191a0cac6594c65994e09ec6294c3d87423454601cd231a610e861d08c031946324c0368c3d23f6315685e8c4f8532)) (q (ReplayFast.packedGroup 6 0x1b0430b823911fa423c42b88551872418c84087b112c2308c0398031014e026c094840d000a00040308209106a30941d7826122fe31241948221050219fc13f90f5057e063c36e843f1886180c6eb8c87008e30da33fcbc70e861aac1f588510fde1b943f14329875e00140f78329058e1c4c33f867b1041103617f8c2d047218ec47e88550f62089418c8d731892444c61283fd0b1e161c3aa819d0bc100c617f8c2d0e82165c2c38c210062081c41a8c4304c21b74206869c920721841d08cb9128a253c2cb858f120613724b0c28500ba3432481c2ff0722163c1cc8067033204ac1fe8c85096e323464d8cab191201848d086c10c2e08e413f8d0c90c3240c65143a19206328c65c886107fa0e82430c1a510c225444aec95d08ce116461b495dab1630ea430ccfd10c2119c62549518e7e48924a7c3fd0dae1d4a4a2ccb9128a1b5c694494baae234424a2d2a1189e47ea49dc6cf29e124a617f8c889207475c65c48ff96060d8458248e58be61c5a46fc6f9176d236609d903f0712074244ac3c9075a168c36cd3f303891326264938920ed18b627a909a881f10e48cc440d8d4218b426240c38022030ca8e440b802203248b4428d851a102c70384a71bfd102e25584ad1f1d0a367e48e1109523e72008c8951302157c008828d112a2604205840d0b8e557c98d884080230a3400883cb112a2604205840f0b3e4e3c38388d903061b6226bc37123dd0a36146889509ae239469188de91cb2394494927691cb1c2c44a828d1a462582146c28d0816136c07488e529362394146840d290200441e58895130224ec4818559271d2396205828d09b603a420694810022135c47288ff06d60be246cc4d70e1a236249fc5b7258124ee26b870b11c924a6146840b29e5247e2938eba92330ea49594911875a50aa46dc70b251903f607e93308bc70b4470a40118022246446d83d70bc626042cf8011051a102c2af93431e0e4e3c07481610e0e1c2c4884919802234544a885e31302167c2a8939f1082403448c45e38022178c2b58c41129524669368d4f127d24468cc8950921b13d49eb460b87961c2c2cf938e8c0f168c9cf90970c030eb454745f984824dda008c011056217e426bc28d081a102c2e584d68bf30044152828d0c0e18042fc840b0c16439426d4903912a167c4c047eb87b21faa47cc5b7256123ae27a88e187aa41d2469c55f266d22a62db8c80913b316495e4899a9f643e23f5c36f24191b662e3854c8d0b50e411b82451eb1126664e8e82881342ac4214023848e090c6bf401f815a37ba00cc3d50fd5004600882b7003d004600880190c0217e42058409004625b42d783b903a234b40d0866f0909008e14684090032102c011947f1ca1008e00888951302006420684090b5e0ee4a93902f03a224ec2fc860b0e06102c204855f1dea3b5c36c81a109090046008801f8032181c2fc840d0812007c34e84c2803f0a3420590ee80230adc0118019051a102c0088409003e037472840238032334c4b38895130222a42788c6f18d5006644a89810d0a008c24c8d1d0c020064206828d2a6603a420584d70b8e040461e8d23155e237c4b085592685008e3428c710c0e17e4351889d0d0a102c2048fb51f263f44223889908163ed42048f93088e17e401180190022007c15591b5042a3d3447c489992ba2434008801f01c2382c44c489d913a1a1400c80111232259c15b809518c1227663886858c0e17e4342869f113a25ca465c5b7264d227e344927e8d0b227400c88cb0d0a11fc9248e75113e0ab436f90891e9e3dbc11a8902913f18042fc840b0c1606641b983750e321bf42a4893b128a3f72342c28d0c0e17e43518011003e227c072889d0046006430586e1055a0ff48da86850df63f447ed872f1ed1232e44f88951302102c2048483090a153c36f88ca914336f411b8f4e913f007c15b83b9051a102c87793d4913b0a34205840d09ae172c475840b051a136c074889d0a9e22544c08d1d2a492276205889513020a3430386010bf2103430584d709b6172c62b88a1055a4392146c28d130222562f1856b1882259a342c0110bf2085473a840912061a141318911095a3d0c11c8f908d0b37dc11c8e08851b0a3434286d71d9d0a361468c3d12521a9c44a889d12ba238463983d70a9e54fa44ec685112a1ad42db86a70816168427188df155e4b94743888f0a9e1e8c40d81df03ba03a40b094052a96258244ac28d12521a1435386b5113a238446985a107aa2254743489d851a1a9c1eb953f112b153c62b428d8b6e24a434286a708160064206801f051a22742d086b5112a0f543a5888f1036247c08884d90b8e552c44f491f8d4e16dc14686851252227435a889507aa1d2c447881b0b424e7c24c840b0812103c2a7848319c625a2146c5b712521a14353840b081a13ac35a891f07aa1d2c446888f11221f2c3d187f927922cf42e584d901d234e4146894e9a7313ac49486850d6a247c35385b707aa1d2c44787a327922cf42e5849907ba12dc342840b08121b54242819b0901126624c84eb09e22572697c4eb1d9d341e2c0854c930f36944c38db0925310342048d070986167434286a70d6a24a41ea855f1d0d341e36886849a0b1e4c9e14cf58952129c6f44cd3881a10246824c918792407262ecc5d19223fe43928f7c9923) (ReplayFast.packedGroup 6 0x37407085af0bf607dc0fa850b28de08d4121819b1d1a40bc74586df071e1cc477a450b83ee07d4a5386df1d4d096e0fb81f51bb2376c11a8ddc83930f0408981f7001e005c0fa81c918a637646ed8c51120208e411b8cbf0586379c6a38f1b1e261b6c6f08ddf1bc613e46f441c99202044c007801d01ba096c1de81c906e617ec30681f505861a8c71d88fb1ab6069473b86fd0a1639fa47dc1f503ee39b411f8e790dbe3a0a351c113001e007406e825b077a07fc49b425b8226003c00e80dd06e603842d781b90c0617ec0fb860d03f607d40e8890105720f7c12d8c89191a08dc0cf8c288783044c1e08ccb01621a8c4588cc107720ae2351cccb0d460f041ef906d0162029c0fb81f9116223ec466905907ae23d49d2904b0fdd333677d837899970f0447646a38d462452660c0a711624e1c47d46a3878222c41ab80a725be1a8c656c6f9126d1a8e05392df0bf61834381860903ee07ec0fa8e7f04c63ba435185af1cca074c765838902360d2c0c98d6c87830f046568915016225ba499c3d9077241221e0c9150c1217ec0fb81f5078239bca5382631d3e1b6c34e43c1815a02c4053811306e20dcc15c82c307be0f04660811b1265331e1318e78926707dc0fa88b59a423a221e0c11303f207ec0fa819f034a24cc73283c1116a07fc6638c890749331e9ad9362926717ec007860d03ea24cc0ff8703084a1a4c73b43c19cca0f02660c1f703ea35746ad86db1ad532fe1ec8cbb87f241221f4c11303ee07e41b88373120e0ae4161890b07be0f241d483e90fde404435a8d3705450d561f093350c0607dc30681fb02f61c5c1aa4cad8226003c00b81f503ee51bc0538cbb0226003c00b81f503ee51bc0538235048632b47464cbb9cda08f473c8cad9e363c4c263851d1ca122c647680ad1161329e0378077234d327eab489c88247048c3c285d4993b028c4fb4c9b814626e264bcc6d1b31037e009800901bd324e2e384330dfd321e0b3835d0e1e0f3c8154c85a6ae0772640c2d106e20c4263cc5a9015e267263bcea51d361c9c74e4c738792404c2cc4c7181fe473a637c7571dd931ae3fc901c98c313ac9bf4c5789d61684aae41d982c20762627d40509b60584353941498971be495b4c498c4a41a2457c55f115d30ee1dc85ad24a230ec0e84c458b6a22ba621c4eb0bad310628081870a8d30f684b85d2987752d45608f74987316e42cc4c3788662c4a61ac5d518632104616d00d2a9d2d161d68b44984b1d4c2f24c238b8a456400884b68a27169c0a68512984304b46174c1f88b600c259ec091011a0092583c23d23812b0604d80430021021e22f8086955f405c514c38903a526068cd951b098d25ce3408651081925b67668e2b023235ba4b4c5bf12cf0f5c808900d26be1d2c07486a7276914ae27e85b50a5525762d585e492a3194c14d8b250459253e30a86370d7a12b48fa4011802240624a5c011205925160088d84920700449f1488380224f92430c01115810616008818490430044a544807802246ca3bfc01129391d0e00893b88e830044a19410d80220432085c0110215040e008810284b7004412d471f80224372389c011267119fe00888828c1f0044957453d80224aea270c01121991036008860e804b004401243a188b6375a112c63b00ae090401583a1044a021430b8f1f0ee90e8602b82410056445a1cfc2790e3d0c3e36d919285d7015c921800485d31d4411442218232201a030c04923b50006000886105d60c3c1d082e905fe0e441cc839f081a13848bf953d0a760d342f9819b12ba4ec4186895100c22c0c1108b0708ce1c5469344e1881a0e641cf834b20fa13844a8853d1a4e1164684453d8a7a1164ab9453d92a23512270c40d07320e7c1a5907d19e110361cf8cfd0cb6252c893839903360d2c678873f1cc61c621d0c00110c20c3c1748b2c8653018c897430f874200041758399073e1034000830f09c221841758329034e14f4678432985fe0e7c1c8830d0652196c39f86fd12a21c4a187c4e10002218417583290cb60bfc39f8391073e068433f830f243a1bec389c62b22120bfc64b8c891852324c64d8ca7005634ca33fc00110c21a9465644e18742000443082eb065233f41cc839f081b01ac0cd832087430004175832905360a642704329873e0e6432c953d267d0c863bf834f04550ba617f832105d232fa190c2ff048608f465d42eb90c2000464f8733191d0ba61218239199d0b9e17f8cef199208d466e428197762d543448bc48443312417f8c2d186a0e641cf8c31069a08d4190406185fe018465f8cc905d231da030d0c705ce0bac63c4031a262434cac0400580ae28a2000ccb905fe218400086170c224d146624001800232e44a283a110c201840188c8d00ae0c6417f8221000a215442c90b10eee0ca41408cca8653015c17f8d730e3614647428cc1050300ac04240058c7600143354221928a218400080610e1a00c2030c2ff047e091465d4031800221841d08cb9128a253c17f8031198e336c1fe863b00ae08943d8875310aa1aec47e4031800221841d08cb905fe18dc0308057044a00c43d88e7510aa0ff436085730ea61b746624061928a3232018c637044a1ec442a88fd000b1aec66640018022240c43083a1197225144a7835705fe30ec6188c45185a307c1fe81ef0c76))) (q (q (ReplayFast.packedGroup 6 0x3bba044ce431db200a40378e2b00a601f46ff8e5f00ee01d47608e9308a625b40444dff80fa0e8e0b081a885d738ac029807d00f23b0428f896d08a645ca037ce4305d6019c03980711ade3b04749802900de3a041d18ed91c76114c73290cb1d090e8e23c91d71ded0bae1758e811bfe0e8c76c4dff99620bac7408e631d8237fc7498e431ca235bc0148453241639968708ded00ae020408d8ecc9cc711bc9114e5188fa488a175ce4305d6457c749461ba2f23baa175c1b71ade08dc7288ec108de13547778ecd05d604a46f6861b241e3baa728c0351d9a15ce32281b71ade08dc175844f247d01be0db8d6f046e00ac313800900de01cc72f8ec1269e490476c4423a3a23b02175c0651dc606dc6b7823700560bac02b84230ee60212211c0651dc606dc6b7842308de3b0417591d08847019477181b71ade08dc17586271366046c2118dec85d7189c22784651d82480c76c41b780ce04ac789406580ca37b4023809b025206dc77586c305d635bc0338573088202522b9c0670252011c11c863b0c2e19ac42a91d11c9a3b02175c0651bda04a404d81b71dd61b0c11c80570056119c2b9912310b101960748caf00ca35bc02b846702364d5417540658472185c033812b1ca23b04032912f1dde0a7c731847b1db208e476080650c2e44bc77787331d4a1fcc77b4e638082025272cd1271cab1cbc7794e51808204ac0338e4d88e2025242ec2471add10be253867b0d8218dc30a868f085e2174404468f8cf61a32183cf151dde3a941218e81007e4dcc7758e4708f63ad476684a70e5e3bcc91a91f1060e0bdc72193a3006e0984792905f0d1d391e3998ed89c833b646588cb30e661cb47528ef321263a0411c8e9320c2196c2404e3d8e663a9271dc06f00e6147a514c3730e351eae0f281e30b0228a230dc4ab0c36081c3d595649c430eb484f4e1786ce34aa708c6a71e4d14be2dd852e8a5715442954e0b85fe472a030c2ff00c1342e0a68d0a98db114c63648f1848e563a347c6110d1d0f061e088f0873b0a841ce4e038b7242826ffc2ff243d37de17f9200988317246204c63889a318a0edc5bf03b537ae17f91e6998b0bfc6624cc985fe33221bfc05724850a1e1bf828690ff06ec43f4761806e1d82329cd1f2a610e76329945485a70e7416947cf84ea44521e6c3cd0f9d0b861bd82e09bc30bfc8fc4ddd848249126d8c2ff23fd366617f8ef89b0b13c427a8b2a9aeb171ca1b4d73986249e2695cd2b0ba52be61e48af89ad70b5c0ba90f89abf0e249c9492183ee3a540fa8e83050a38b415a812b025235c46f78ecf046e015c9aa88ed1dca098c36d8eec8043246c46880170042064449081671cc1356e6ad8ef107ee1d4a6aec6090c0643a26adc6090c063fa241bc6090c0607dc74a88371d2135562b585e69a8b182430186b90bf607dc30681f50e3219bc6a2870d1e723d7411c8ff89a8b246c3548ff291df23bc47986a90e323ff26a0d02525cd34ee2af8d749a73167caae49f9875a0f242dc89f907de045c9f64d37987213d43b84d3389ea34b62d1952e9a4f07dc0fa8dd91bb637546f38deb050a08e44774d23875a5562484c3ab18e522de45b80ad121124be1e5942c92570ec49c143c1878224bc1af892a9a4315948524d1d8e1a4c0a68ac5350b350fa61e583e89a23159ca004d0d87ea3882684c3a918ad33f60fb81f51d2239f411c8ede99e30eb42d481c299831aa4a0a4caba39e180c00b812f09b605f4049843e949b29349724c8b86d62bf21a6c34d12f923560fb81f903f6322c74a8c8d247912f61fe8e94823b0f8408e434d8bf6183437d834d097a231c655837119820d5c2b385c1075a169c1f687f10f26070c0a18cf1256a2352660c3c3265a3302655c357075a24dca5c82ed0f260dfc91644bd897a231c1e583ad299624da25ec34d118e0eb40fb93f9071244ac9968cc111ce0fbc3f78c3d097932a60fc81fb195232ac1d24cf183f607d48bb45918b12164266dc0ff223124d63fc90b491ab24542d8896e869b231c66d83cb0c1a180c38b81f703f633c41ab836706a20d340b0838907c24fe446a8935252a403ca3d4cf1879633c266dc8c70796336c678c6010fde403494a897699b70d844a34cd38b56439a667c1f703ea23ea665c5650bcd33061e483c511ad32fe2db874a99134a5c39d47998f32499a61ec70d128d24f649e8914960f180c2fd866e927b260c344896e926711648fa49078e9e5582338c6030bf607dc007801703ea025433888fbaac6357474682371cf11a8e2f490a48a17142c3518e4d08b6391a351c449089e3922285cd551aa6110c6ab43e9875253621e0c35b06ca24f21c7c78724590d563928ea6861f30f41bc41c982260f040e4830f06ae0d541f488ce861f23b40fb800f002e07d400e825b01ba03842d7838f191e529c6af850b1e260c3c962438f801e007406e80e10b5e23b41c7890b1e220d94483450b837224ca0e4c1c912010e3e0dc86030bf607dc0fd81f507b20ee41ff8b93069641240c98c89191a00046148441044a451465141c983920f0408981f7001e07ec0fa801d04b6037407081b90b5e0e3c1ec83b917260d2c824819328de323a1c7c00f003a037407085af03ee005c0fd81f505720b0c1ef90f9069a0e3c737946f160e39e478986db25890e3e161800f003a) (ReplayFast.packedGroup 6 0x3b640fa8143195e100c22982211c562b040088ded012e009c119876310f2492c3ba87730a361dec3d89143063a0c6c09a922f093a3b3408d80bb017a0ecc1298386844301bc74080051dc632c4026804b05d6397c6fb8e930c8a4864752823b21c237b4766802704410bae02680051dc644fc0378e81243201f40b081ae81131cc4779406f809a00147718627009601bc90d8ec080df00ac02680051dc644fc76c807d08a601bc11b82411d263a948af91411c5625b41758dfe80df01340028ee3227e3b642298059084e00ac037851f0cad01be0378e93009a0014771913f1db2114c015807d00ea457c715896d1bfd01be766802b000a3b8c32282210ae638aa002c0051d9a01bc9178e80800b0014749833b1d82082c220807d009a105c766806f1d02022467d80711d4a38ac4b68c6321962bca037c0051d260cec7608639048a00ac1108e2b00e20222002c20b00de105c266804d000a33ec74040059d9a01bc00287730f623c0c13f877710b21dd484084cd047e18ec105844100fa00ac41a88fd00ca098435d86c31dee3bac1fe84c1025e0afa037c23f041601349be8ef30e5a3b64236922f1d823b341bf8e80800b082c220807d00de3a040028ecd00ca25b2037c4cd00de0132266c23f041611040268ea5044a3a0430884cd1bda09cc10c8e548c2301343b987b122ce1cbc72f8ef3026e4df410c90072691133602b84410f010cee03c833a811301340258cb10112091c1228ea51b623a02044c089217a3bba044c33b1d820164766912f0c7e1844044433b841611046588ecd217a3bbc31b86c11c163a04122802b11fa21643bb89a51c560a648fd420b809a4874779872f1d4a0cec6b7861b04162cb2218c72d1db10dfe31d802b10010cee0cf804c841701341058ea500de3a041228207833e35ba037c63519f501360378ee3009a3a941bf82070417090c19d4207809a3a940378ee31caa0dfc1038ec1009a3a94105806f1dc6390c8938d6f244611546a193691d010dfe1038ec1009a3a94105806f1dc6390c220847b1ade091c02c875e840f082c23682070677488c740420784160134752806f1dc6081c72c8d6e84473b343608eee840f0134752806f1dc6081c74984310449081e0268ea51c8601bc77190a30f5e1ddc10592291cbe186c42f404d80de3b8c02681ed8c722034760404d841601bc7718e43196232cc1118e93034a35bc0f680291d02013431a91fd1c1636c486782151d8201c46f6826b08aa38ac4a881151ca107b610582231d2606946b7806f1dc6185c122833b217a3bbc26681ed08da3b047668059225d07b61118e93041606946b7833b217a3bbc0378ee3048a081c6f6914f1dd619ec35e86171c8600d40f688f711fa215c8408851237608243718ef305be1c0219dc06f1dc60914721803500e201e47158ec104423b32103c20b06763bcc8938d6f0862081c119433b84463a4c105806f1dc6390c8dd87a70f160cec1d1844108aa3b048c1916d1ee24d0472f433b9c8646ec3d787770c2608cc6b7422380de3b8c721833b1d0208e426686131ade015c11180471bda0dfc42d8ef286ff088c0238ded06763a040378ee3047213343098d6f00ae1e04103c06f1dc6185c72180350eea1ddc8408859106a081c33582611dd61aec896422386763a040378ee3047213343098d6f00ae390c01a820b195e088c6f68e3b1de618c48b5846d1d823b3431f822106fe560271dc05700de3b8c11c8e4310b746ec3d787770f035604766422386763a040378ee3047213343098d6f00ae185c721885b1de646ec3d387af21021ec43bb885704460014335827f02261aec77b83fd0f020b8c775485b80de3b8c11c8e43006a082c318916b08da3b34760880180ca08847154613834a082a266c20b074610c6037861b1dc50ceeabe8635041601bc771833b047e43146b7433b809a18d496d8eeb219e37b49138ef3041601bc771833b074706946b7433b8c2608cc3bb88590cd60b8e3618ecc841701bc7718ed910023a94218806f1dc60cec7608801101a3b641058d6f1c8632bc30b824510b63a4c02b84cd07460b8a42dc06f1dc6082c6b782450c2e0cec76088011d4a20347218ed908d200a48c180791cbe42f48fd80551dde0a64766896d10b5203631d86371d263bbc03c90bc900301bc7238ee28677390c76c820b1ade01bc771846900b20cec75282470ebf1d7c6a1433b80de3b8c7218ed9041635bc19d84319d0201349138e3a86770d5c02c8639084e11a40148caf0c2e091404287750ee63bdc84090b107fa082421886e905be147c1718e9306760dda105ced900de3b8c72180411c7a3a0430b8e7d1cca3b0431c87331d4a3bdc74483fd101220343c49081062e2004742803503da04c4031852122c242ec18c809706ee024c16f820b029e098405481c101ba37b2400ced900de3b8c39688011de53a260378ee30c721ba4742c1991cbd399676c806f1cca3b8a73ec06f1dc6118c7664e3d80de3b8c76c8e3d212638ea73bd0e31d2539968d58e3b8e5a3bca30dc4671d99022630d8dec80df01bc0448e3b23a64822728d1f71ddd38ee31392028443113c110408980de02246b7884ba3c2189c23e884a81133b640378e4300520224715807d1d9a25b42328dff1d82430c36f8ef69bff014c04087732162438c8fb8e93226e)) (q (ReplayFast.packedGroup 6 0x3bac8388ef2806300c46b7806f1c86067c0378e4300a63a0404380311ade01347498ea5012e3b6404484771d821edc05e408980a63a040268e931d4a08d40378e43010e00c46b781930111025e0298e81009a3a4c7528235006235bc043847f033602269038e5e80df013474980531d02021c0188d6f000a3ad40448ea5046a0b9428487a71db242c423f806f026902260028eb5012e00c41d14053806235bc0028eb5036e390c044909300a507be4db8eee811300c46b780891db2066c72f847f2492021c0268e931d4a0d4418f8b110cea0acc1b58bc6836f00c46b780890237068476c40898236390c90c8088823700142848eb481133a9491a8088810f001475a80871db2115c76640878882001475a806f1d82110c766406f800a3ad40188d6f0c96068488f8e4300a714347794031800a3ad40298031010e01bc31289ea80df00141038eb48063021c0028eb5006218941034031800a3ad40438207009a3a4c0378ea5023648647408eef00623bac33d80051d6a186432081ef08024544371884f0ffa0e84766411b810e02ee00282771d6900c6043806f1d4a013474980051d6a00c411b80ba8063021c0378ea5000a3ad401880bb9d02486413b40319dde3b34043804d1d26015c0028eb50a12390c36d8641005a00c486d8ded1c5609e409480bb26da0af2043c04d1d26015c0028eb5005a3b640438e81046e3b340188ded02363bbc86d8e2b025206dc9018ec1225213e413f8eeb0db609e415e41b7800a3ad431086231dd60e8425386bf0d1d046e76c804d1d26021c7408ecd000a3ad428e86d51dd619d41d0847308461ff2043ced90c52480c760806f1d4a48647218629009a3a4c02b80051d6a43846f68ecd023627ac77785eb0d761afc3378eeb0a1a17fc8538ef280df01347498057000a3ad4016823b00de445c0268e930476015c0028eb5005a021c1058804810f021c740804d1d2608ec02b80051d6a00b403e82331c563b344b68083036e397c424821f082a390c2538cc31dd506de0028eb5036e3b040438e8122363b642838ef3246a09de2848e42846706dc76080871d020134749823b000a3ad426a8eef0c8247cc72f90e1223637b476c87ff0a123bac6618e42836f0134749823b00ae001475a802d036e2044105c779010906de0268e76810f0134749823b00ae001475a806f0bf2390c043877520c642049bc826101763b3209ad0e31d8102ee0028eb5242612740268e9300ae00b401883a11bda3bac0219171073e3bbc86d8e2a810f01347498057000a3ad4037823b245501be0028eb500a7116c766404d809a390c0028eb5010e35bc766845b026a01bc7528ddd1d0200dc8af90e11c5637b40298099095202043ba90630ef6105405d85ed0ec104d68af896c80df021c6b791411cbe01540028eb508b60134721803701021dd4831850d1de604d46f6921100de3a0209ac0051d6a44c474083010d49021e09a80051d6a013472185091db206940268e430c9a06ac043847f223e3bca09ac0051d6a0134721819b012f142476c4087800a143475a40619e2a3bba026c04d0a3201846b781a123aa3b640c9851e80c33b340028eb5196201f4016845b026a397c02a80871d02018491a80711de625b430e80810eea418c20a84a709523bac13d8dec810f04d472f80051d6a3b3422d807d0c9a32c465981b71d4a457c715896d012e08b419c8337107e3bac0438eef1dee45f413b87f2836f001475a862108b600b4120822110be3bcc3ba906321020e848568eeb04c2082a09acecd0c9a07dc6588137228201d49fd8ea500c209fc0db8e81026a001475a845b005a014c08c8c1f010a37b43b980430efa45ec012422190be09043d442078a0e3bca026c0051d6a013490c8e811d9a081c84491fb00a201ac7608d6f089210b4404906300df0e840374207809a081c02692191d0204d476680978232001475a845b05363bbc0378087894e375c35f8f0c809b001475a8ea5009a35bc043915f1c563b344b6845b012e06dc4d982af26a20a6c5958eeb0d7e3bba04bc0051d6a116c029802d23f645cc7604087809a35bc7528cb10882025c760847300f247ec76c8061036e3a048af80051d6a141c7798d6f1d9a38ac4b68053010e43543ba826120c60e84775820ba6de3bda04bc441000a3ad40268d6f005a016404b954912da45ca04bd15f1d4a01346b781b70882025a0dbccb119660904740804923c652ec14b82f52061025e6b78059000a3ad4016896d22de020a026c19300d64224326944d07be32c46f58e811cbe47bc1a7804d088211dc7668ec100c6025a09ad15f1c55025e0028eb5085a20248318dd700df20fc775404d807a07dc035864d289a0b5c012839b21120f7c6588cb3234a19fc34b4005809a3b8c0028d6f00cb06dc425404d800a35bc0268193000a35bc0378065012e451c7494097800a35bc72f813510221ee40269167033e3a92032c0971d0201bc76080051ade082c7668617009a019474981931e2a067c72f8eef060e0ca209ac0051ade082c23d8ed9088201bc7608639009a1ba405ec1931cbd025e0268097246a3bca04bc20b000a35bc23d843080df00146b791e108e2082c7714005800a3b8c0378e81012e398c7604097809a0014771806f1d0248647528cb100960bac72f8df71d2608ec02b81ef227e) (q (ReplayFast.packedGroup 6 0x1fbc1bc83ef12320d5ca3783a7126e0d2c0c9830c810b16fc0fb81f906be4e5ca398ccd0fde25dc0749011201a412c2e3843328f64afc14e858b01070584718401f914a007c4be8083057a0f6c042906d11cd02162db84f503ee07e482588412595020e1db82a50105007e30486030bf607dc00e801f03720ee42d6808307b60a9448090490d3a4f542c785971252323426182390bc2207465140838c12180c49286b90d52356c654406198a632ec12d401f914a020c65b8cb9003e0edc0309048803f231c007801d122a037400f408387fa0fec46a86030bf607dc0fa89010cde1994a5382351cf101e66628cd9046a33b2037cc6718d24122035c56b21490186306860307b60f646ae83f71a8a23ba02fc1f703ea39ec7478e2904720a1476e86d51dcd014e95193a6807b23ec36f8498807345b41a44033868a0d041d240318262016c3ae401380b602640794005800a3ad40188ee3002611647664013800a3ad40188ee3007235bc0168ecd00261dd48318d132a6a46f424e8eeb1bda3bdc13c86dd0d41004e01e8ea50062001401c8033090a3b3475a8d6f005a004c77189a511e238ac72f805300ae3a4c32c829927f5014e00280391ade3ad40168013010900f60188033000a00e42428d6f0026014c42c87770079014e01c8d6f006200cc00284850176017c7668eb500263b8c8e486bb0d821b0c7778eeb1dee0ff402987750ee642043d881b7010e0aea029c0310066001401c84851d6a35bc0168013010613544b6404d98ea12da01cc013000a3ad40188ee30c2a01347758ecd0d86129c0298933140600dc01c8ded1c863a0413982191de6141c08d405380623b8c31d863700c23a4a026d3731d02014c7778f151d2601340188ee3006601ac779872d1db211d409a406b8da21a040028eb5002618ac828869b04c2127467c4053800a3ad49b98e810072004c01980311dc6185431b805323ea19ac24e885710aa4204858886326f209847668a031bda00ec0968f05290a0384715801d22b625847608e9308ea1964a268ed9045e0f7c396850904fe3bcc72186af0c56067c0c98679081a1bac1a74053806201bc771401380263bac029806b1add014e03c8e9300623b8c6588cb3048e091475280531d0101ae01980311dc600140448e81048601aa044c013011101e60188ee3047e08e46b793731d01004e019800500623b8c0098e93047e08f46b7806b9d4a069472040138066001475a80311dc6004c74082451ade390478a84751dde3b042178ecc802700cc03580051d6a00c477186151962004c85e8eef0d7a19ec6d880451bda1ffc256868c80d700c47718ea5060e2172009c0311dc6001475a8cb11966004c004807100d601e47158d6f1d82091c75291fd012e09cc1358ded12a207bc3ff4097a3fa084410a82f10be617d483d822d04be2c92029c62f04ea4b6c109800b00120bec178823120f617f412f8b25045500f60028eb500623b8c05d957a80673bdc0198d6f000a3ad40188ee3005a014c8318d131d9a12a46f68f251dd6025c0f6849d0c2a081c77786370cd621643bb89a51c5600f4ac48e80807b42040028eb500623b8c30a82090df200f477940978062025c7714207800a3ad40198d6f005a014c83180311dc63b347928eeb03da1b3c60841ed80623b8c0028eb5006635bc016805320c6344c24e90810c2a1aec3328ecd09521b047928ded1dde3bac77b82790d02219c34f8ef30c5e1be41048e80836f00c477180051d6a098413a8e81048a4de209dc2790d41025e122827b1d01014e0198d6f00623b8c0028eb5101221940298247047e0914332865f1d4a3a4c7408097196232cc8fd920504fe0a6c13882fb1dde4b44357867b1dd502ee02b80551d26460c72f4097a51e3b02043c0311dc609fc14d8f031d25017e01881ed1dc5014e42b8775000a3ad40188ee30c2a014c33586390c6e3b0402f8eee80a71dd40188ee30cba014c760805f044501be3608ecc80bf001475a80331ade00b40188ee309aa38ac4d28ecc80a720240028eb500664a3c6b7403da0c642049099379093a098476a4033810e00c4771806f1d26001475a8f1528da3bbc6f68033129e3bac01e8ed90e663a949a28ef6807b001475a80311dc601bc7498f151dde021ca368ded0066253c775803d1d82017c74081a11c86143477981a51d4a014c36e8ef6810f00c477180971d02090c752808700623b8c04b8e8104863a940cf80ba812f00f4760806f1d26017e01f80311dc6001475a8f1528da214c7778ded1c563b34360805e807b01bc7498f71286a01ac0fb80051d6a51b48fd8107012e3b6401e8276817b0b5c97d403d807a064c012813b0a8d025ea3691fb020e0a5c8b683190cb246bc7158f710a3201ac0fb80311dc6068429d8e431cbe04c402d81a51d4a4cfc16b816f004a1e3401f908121463a02043c1a51db101be0378e8100623b8c043823d1d4a424c77981a50861021e0378e81010e02269b98eea810f01bc74080311dc618ec0028eb50c2a021c335885720c61ffc6f680891d8204b47124089800a3ad40188ee30c7618548ee808780620b8c771406f80623b8c11c8b2c80a700c477180051d6a428c3d7880326f501360028eb5007200c477182390c761854404880f20c6420442c8d13106a08248e4849d04c21a2416f86f90d76) (ReplayFast.packedGroup 6 0x107c20e80092a590c1e2df81b50796153c2008407080a0c1c2d685a50fce1fbc4138511028607441d383ee860f16942df81b5080e10143f383070fde209c44493a70a9e100420384310ace230c28787250c0111b67568ed121863aea216c15104310fe62b08ec487430eb41e481b5080e10143f287e707421fdc3c88161267a070c1ab814303550e3e2b292a8831f0fe41c780ff031e15941d1c4331101063e0c783cb071e31c40b089790b764a5492e83a2871f0e3c216846d11d246e4464446d871e23a4453818f085a11b4669897088db50a43c987f1122249ec4a4443187961052217c6f90a25038638d80e0885b063c1e585650a9e25e420ac40708061052211d04d2529105638592950b7641320fdc43316264f7ca0284ff0a021b4c93281fb0836042a206c7d12999102e2c18c36831f063c45383f9272225621fcc38f11d1063e1c7895911d208cca5a88c902c206cc2d3818f071e23a42e28407080610142d592b51a42153c4bc85bb106214ba0c7c959071e23a411988c90b4e06cca5a811312e202bc1fc897111d210042038405130a13b4258881720da40343f389270e8e16ec4a4818f12f10fe63a782b329610f062008405285216a462a43a3880e100c3858530874306d420384050afe1e940ee438f871e0e842aa8978874315ac8528583086644444408707299d0e3e1c389790ad6100c1c7439f812604ba1c7c4331d750dfe2198c4e86030dfc18043878b7a101c201870b0a520dfe82d888b2a9d0d3e4b487ee869b0ed486f43498a2a15c428b43458146281a19dc3cb04a60eac1c743399efa373411d8f58866f0cdc7d384491f850cde23084551f190ca6a7e8c14863b0b9c18dd05d12550c1e20284070fa10c062b8856f0e1614a217dc6c910da4b9217ac073110d03cea3a948c812f03cc04b41858b8a061425b42eb8b9612542d7810b05d60e641c884b700220742175c1b911b2166a173c5a111510b9664e8bb285c70964052429d8b86465a13cc4f52649003e0078b3c84ef003c4b9425b801e308a119c00f187508c6007840a8187003c0614011801e0042116c00f0dd9089600789448447003c441421f801e21820c2c00f0309086600788208417003c4034207801e1dfa0fdc00f0e8507e6007874083ef003c43f410d801e0432085c00f0215040e007810283eb003c38941ef801e183a0f6c00f0a790096007802483a707340e783890393160425b41b788ea469a09ac3d51ed5046e2d6928081c31c3c00240dd84a6361a04bccf51bbd021e9898d311fb211846de40798abe4d0a00fc0d127d1003e0078900803b4034973400f803e003c30485fb03ee021c04b812d01ba038415883fb07ee1a7400e919d127a329403c904881e7208c67a8c0c81c3007c3a9808681bb021c1fe801f0ea50266098802f0025025e00f81f703ea2c1c47d4089a8ba3d0478782371b2d021e00f81f703ea2c1c741806f9dca08e474a4061a0da4e4415d405f846a3d62010cf7d1e8208e4787401f801e0abc492801f1202003c0fb81f51d2a3a0c49082391de21b54772401f803e2404010800f056e0ad415781f703ea1b5c36e86df235a0184096919d1a4e33f49ee93db00de021c04480970132017c14284ab1cda098c4874099920a2dd448e4097878e0f244684089801e0abc46088b30956017a043c90b117a02e44a6406f83a6073c1c483bd03ee07ec0fa8193033e0d2c1e094a680c31b7c667890080a73d4c79582371b85007e0079393120200840fa801f025a32ac35386d70daa20dc74182391dc90086029800f01fe03a415b82b5055e008447688cd15f2535c80e4053801e0adc01088f4807b1a14a1c8f01047e3cc2010c00f0256007e0fb81f5007900762c385892091005e80690110b7e014c0ee400f8bf607dc306801f010e005c1fe86df07f60fdc36b800f03724124000844127f21c0c6568cef1a6a34946648cdd05ce34f41128617211e311c68d84752b09003e00f80870566003c00e80dd002e0fdc1fd83fd114a235401081bb209224a46478c53046a22c2010c8a5003e021c15981c9001e007406e80170dae1b7c1fe82ad0c12180c2fd860d21ca24046938f5106c622da00bc01f010e0acc15688a50c12180c2fd81f7001e183400e809921ca24040e4801701ba008403088b727a24daa030cc5100c20fd412d4021839207dc46788d11156025c46b4017914a007c04382b30392026430685fb0c120ab430190e5120207dc1dc806f0af2005c076949511ad005e30685fb0c12180c87281f7001e005c0fa891b1246008424c808919260252037c1f703ea387c70e806f046a343204cc01f010e0acc45286030c1a072404c88f30e3202ee38680048133229400f8087056607241ee81bb055a07dc007801d0132037403088b726d60874646904907f2512a04cc3dd037607dc1dc92e12092163c4948c8d096e08dc0cc8c28812f02b410e8dda811307dc74a821d1a5e2472043c8a5012e25f400f8755010e3b3c27584f1013225bc4b186b51926022499a8738813313ac278896f292e258a04bc5cd12ae0d342d69281010d0226301860d0e3230f400240878c0618344bb8717010b1c2c002401f9306007c3048603010a239c83689250d721aa43a98ef0810b007c4ab83cb114a07dc0fc81fb03ea512449289010ce202144a383df2096)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xd3c60946858bc62b9c2df93c920221fbc342930529d22efa346cbfb0846281460d868107961a3454383ad285a0fbc60987ef0d1f41b44b48ae68d1b0f2c2d69305200a401c5df80a718260ea427683ef0fea01ac3c18c0b024a01fc59d4681884628142f585e3a4f614f2211c5e30566178c1548c19140a2fec5cc842315ce16e43408685950e0eb46394681940a30645fd8b9908462b9c340900718251a0661c9011108216e4630442397320f1c60c84231826401c543867f8b460eb42db86218abe427a211cb99140a18842118a868c4330643108a048983157c260462189d61684a0b83a903922efa2f1c621054a306460d8a050bc6401c54385a30cfd18862f18c19140a306c27a8bfb200e34b454345e39832281460d8c130bc61a0457386210b72168469b4681a0da28146098c190b42306c33fc4f511c22e622f1cc190b42306c27a8bfb0cfe2b9c62b85b9279a0ea49d580ed177e21044268b990ff20de41ab93a117c60f7c2f1467f8c06168447546378e3618dc00246798d4a3862338c6a905f519ae9c086188cbf0efca384635877218d232ec3d906e605fc1434635a05218d499846578c3a17c2322c70d16b50d6e5338a5906b628aa31fd0110aff210445742eb8b9643b42d782eb239e15fc557463b8cca0da439e407987a603b403c4639848e3632138c26b04e20e9231bc70d170902ee05d8bd88c6b16049e9462f8b721dc461c462b82b206aa2fec15701aa559a1a7c3cb069e40742fe462381c61a846414621854a2e6216cc73f05b1061e0a080248063061c0184013830e004a003c187000d17c60c385f08c3b061c3b4461b81d205848f24619a7664a9483c46178e9e37ba04bc0971045185600091808c2748cc848913c8c23126ca4f460f8d4e4f3a306c2a91731182691087168c0741b45cc45f9977e2cec1dc8b7329fe07fc2fc8e828a7b14f45f145fd85522dca2fdc9f9112917e61fe8e6e84f32a1c60d827916e517b62af93268bd72b9c5cc944918351746977822b00ea2b5a2cbc66505de0da497141858b5a49440e8804307c2061404d91588393057481792df02b2160c062820b03920e4c0a0821887032dd434480b9276e0e04a01948a8b1f1a9c27794768b170f2c80592b08aff031c1054571a9721e4c2b84573829a348a2b8c843115d156e3fb853f903622ba193c3d7036a404480683270fc5026604c8f868a7b1c6c05d453187ae14be80e851b8fee206caaf45178abe1c1204cc1870132400a28ac3951c2914261fe8ef4880f08c4a2344058c6210721e0c54f0829061e1e085b7030e168c20384050366157c3de4507814e1a1c8ce44ad875a059c2de8c8488470f1ca164187830e0f0220ad32126b9035e06380d70049061e2af81868807026c0d4941f00760092200c15904ba4b7c1188181011606a20c7c18f265e055c0a880f4870f094c09a42eb820a0baa0ebc3bf2511063e0be932d265e074c1c9838901f207449438230830f075c1e0818f12f2167c0c388e9275e25620c7c3c107ce16dc0c78407080a167c3de87551969061e2038405036a16e43de41558a02061c0aa91c283af0e1c0eb88ad0806353c45c41d7870e10040eb84ac88030e1c0c7859f11890e1e28383870801100e2dd84070806108a200c18f0802101c453897112fe13ac2da85a1082a050c8ca8510882b063c4bf85a10b6a13ac2008405082a17444218815096202c448b83bf039910560c7897f0b4216d42758401080a029c20a446d82ea05fc1184387870e063c236859f12fd11b60c78401080e100c284814302ae0544474897f08da14444a48827105e1c545e0451381ea1eaa284c8e90a26032405f85088a27357c0e64509841631c207ac0f901e911b6998846d01eb03d40124507878216d41c388e91e22167c8038939122e0ebc6a789490a0e54844ac4507a1da13e61ee81f883c70f8c08181e288db03e499544158b9e206425843c1831e25fa1d0c06d238d0e0e1ee81c917250cce10e8332860f0534288418f860e0f040c783830b4e23244bc823307410e0e1e089790aaa11b41c18414895b22b40da846c88470f4438a84228743259447483d7074111b62038403080a16ec38588388783159c1e0443181d24ed21e0c3c1060f0c1c4ac43c1895a10c4200818f0782127427c874f0cc6158423644f99db63adc711841f1dca01042348d708783179c3a783c121e61d3c0c7895b0cc611b40c7856112b511b6200840308d910c62f3874f13090c1e183843109590c1e183856721e513363a99560886310c44bc4307860e25c2256c18f12c910c62ad843083d7011c813410f892a16ac0dd85c303d6043c9da86ff0d6e54e429f80010b350f06879896a8743156c20a4307831e25941d0830721ce12b41d085ad078210c45cd89788783229c1e088c8895b0e842b084ad031e225c0c785c5205225041e5830706c231e48dc88be895b063c2b085551736257a1d0c4ad0742101420384cd036a16942df87e70fde063c2b094e9260a24c2266c18f09990e860c784cd0742158445f44cd8ac223721d0c5a5060e16fc1d044ad8862169418384ac89831be476b44ad92f223a494085bf0b5a0e8446443c189ce0f0223ac16118e10c1e183847481c30c6407044a98e36001223ac54f0ace11d42e290290e360014218870d128511d621888e288e7) (ReplayFast.packedGroup 6 0x130e2618a8c8d635454383837906ae4cdc8208a6a8ac721048088c391435130e47c8a4e882f2adc116d4b91421036606c84c680c7158c4f3403780c61da41168771292e1ad464980e90b9a167c35287551dea05542af90fd006e4e7a116c0630ed21a6424a85c703761dc421994970d621acc0be856919c615242c18595045a105c2614771806a1dc43b1477b8abe55023b8c6a5006a17343aa877b02aa1dc45f8477b8b9a1d54352855f0ef61be477a477b8b3e262c52f477189e23f7a3b4c6a528ca3bd486b9465006a1da40b587711d9d06362b4818c8ed300d43b487638ec61dde421955e8ed31da4a32816a8ed35194352876902aa3bd23b4c0350abe1da42eb884d0ff24cd41e594bf14be24445d3477189e21dc45f8477589d618ba3b8cadb0bf629ea3b4c5cd09d60ca23afd011201a15ee9af87fb25c9018e03185690ebd018e031859f0abe1da42bd89ab0b72174a3b4c0630abe00d4a0889fb0ec61fc442185d709de276c4e689ef078e52fa3b1c793133652e44ee4701932252e44e9435593e63b3a031c0630a9e39cc2cf86a51dea055465e86a51dea15a41aa854f06ae24343b184f10bae21343fc87008ec71be45da47618ec21d8c2238cf28ec73af42308d628ec33aa475784551ac11c061ab837880c7018c380949719260a7c16047019ce61a9477a8edb0cea1c02308c041009606a2031c5190ec211042198e730ec60c640c18ec31cc2184400180630f1d1d8e7398edb06ee3a9c39587311dee530477a476193e639cc767475f8b9a1d64028457b8af626aa3aec627084915ee42687f913e20f24a5f89dc81b7036c2bd4743a106189c617474189c63b3a264c5b92709036e2d780db092a13220c6c43303191c063968ee4806f21343fc8ab5078e00dc1f741558df22ec201ac1550b9a1d5401a90072a26157c99785b70ba62104808900d13564e9c972947b0e0e1a9c0b087250e020dc426b835123f6466239fc58323d51a7e0b0869e8e73157c392d33713c9055607485cd0eaa00d43808035200e544c2af81550e2716dc2e9884120224d7c4d547038b9a1d5402847018d4a435c77a46398c720ce2376c2ff28c51bae1e586e987aa2e0a371c5d70f0a049219bc337130d1b262788bea8d7f161405246bd8abe4e7a35cca9506f11ade1d494ec8d1f21343fc94be8a67060434740d5818a035201ac0350b72173432f8533205e097496f87550b3e16042c280c5004a10ec028931b0a9e4e6a299c59f0a651a7e35391988a6700d429983d70b7217343aa86a51dea01442a785d3271e21343fc872506f118462a4870724ee03a4a024533a00e0efc2cf865f07ae17343aa869f18724d7ca3d8b9101d2058412a86110b8e01442a7938f1d0e1c1c3539199087614cc012815103a205042c2839305ae510a34fd01110820b9c5fa465da66e2f3a0b5c56900a3157c76d403787522afa01ac65d0cbe401c0e085cd0a321a7c55f815904ba4b7c3aa8e45018a009402881811cc204c40b5878d0f12053c0148035006e35c47418eb7011a420a34fcad30a37146ca7441558b3e4cb41e1932f02fa172432f8155205e056496f8583018a100c012854f00e638c49c7469d86c64a2a348c4e321291a3e0bb80248d1b1be4342d2bd0e1a0d7493a468182ee05440d541f58ad200940079308831b440c0c093de82bb05540ae8207021606340fa84e10c21197632f8623a65a0e4c997817d020a086421692fa8c4316dc47c84ef1cae4252306c5b72649180e34892c48bf3158437c873c8bd7005421f42e18f860b822f1d3eb279116361d586208ab70eb436c4205a12e4e7a06ac0d50049080e10182050cad14f62ad83ee896705bc211c317000d0fce1e585a307e50d3ea57891084f31c345e541e38e1a2f82081c2c706ba0bb206ec70d162901361f18255077e197c02681e30206082c2c69016809b05cc0a8804c81af28142118b7301ae03741a7874f04f22b9c93e8a8709660ab45cc44b381da4d7c3cf87932ac24edc609434f81ba035c2118b73140a2fec13c8ae7069e2a1c259869d17310d3e5b984b317324c145df85ad00d6302c1a786a518261be42738eca896716fc48442798bc6035a06ec0d708462dcc5028c1b09662a1c13c8bfb01ba2b9c2df853d12ce503229eca0509662a1c2118b73183602b43118c1281bb180c12980dd17ee2b9a06ecf7524f603a45f18c3301b909e62118b7309662a1c1d980d7140a0f2c5ba901d18261fbc34782788967035c2118b73260a2efc25983b9167653fc35281ff06d21be478583fd1e6d12ce5fd842316e6035c9828bbf075e16b460d8a05079640743f787f10fea01ac40a87830eda302c279827920da2b9c4b48c130d1202c436584b308c2049213ccc1b173217ac12986a924f60c2c5f140d78846281460c860d04f2035c1568b73150e4ca43c89011173230e429e8ae681af183413c82ad0c1a30642118b73140a2e641ea853d15ce06d470180ed1872304c3cf87a11e2216bc82c87cb177e2e4ca7a8151058e035c32e8be28a7b353c29e42799832108c50285b704f2183450284231832306c59d855f09ea2dcc2eb88470eda4a443448c131e222efc1b485f88c1b30642118b7317f614be1e5852e8847108c30683b70d021d3c927853c8d03183415286808c1b108c5028bfb0d1a1a14306469d925e)) (q (ReplayFast.packedGroup 6 0x1c4e058951e8e0710cc04146fd8d122aaa2c9c2b10b29020e80690110b8e4c6ca3d93a70b26020a376c6ed015e02c451946ed937a2632374c3ab16dd1afe57084ef15a9035627080d4895b0f3c2564407801a101a216c157085905ae302816a8d3f0c14376462b86ea18aa341c55118890d361ec834c81c31464070422180560882317c5ad00d5165601080d68a9b11c48ec454b875a162a187c5b9061d15261e383c91565147601089c489ff168c1d68d2a878316e4444879f10864e9c972947b26be174c38386a702c203a41e044f787ae10cc2e39011201a077c0ee80e902c2506c8c786a728a615321a0c253068113261b092bd097b402423ec3ab21690d061d981b3058e1e6215fc5b7113909de01082be84d7405c1ca86bf155d05ae87b8276806b4ea40e24021806a0acc01040e79ee63f82010c59f006a0edc3d4924f004226ec0b586750abe3b9433280e6842f150c0c1946682470f6468c41198b421ac208ac6a919a1039e99b89e281b3282497389aa80df463c34184da804300d415280d900de525c64982a101d210cc01a82b30f560edc9d78569042e01f4073808d26ca43d408a81190c0a048c0108275233a160c3748bd12221046628e847c81b300d408c87af00de0acc06c4119806a1eac9d782b30cea04641a0826b00e251f41178343a94231721a0c0350f5601bc159867506e608ac3c741198b3e4ebc15983b7023209ac927822a84d7167c33a854a82334ebc33a83731dca38b46b8822b097a08fc08c87a10c5d045e27f854880df00d403785c7022e09ac3d7806708664ebc881426b806a0d0408b915f275e544407487ab04d50d0601a93af022e03a43d582b306820d0c1b992ef06ab3b941a3cd71047e3a521a1c5c70f720ce2135c2b3196e35c474a834104761264753826b29760fd46cc43418e26132217bc8b51ac90b7629986e884fb008c6e64117806a0acc03787ab09b610cc1aa406f80de135401a83b7275e544408b87af00ce039c87a827d13d614749c5427d8ad20acc240826da1ee109208ac37306ea0fd40cc8114822f00d4159806f09aa045c10bc5690f9d045e3d58354822b0b74374406f806a0acc87b89eb05ee045413980df217a01ba08ac035056643dc4f5811507ba0f641fa822b006a0acc3d58ea706aa38b47728e951bde10cc11e81170d3d045601a82b321ee1eac1db826d07fe32dc7168def1bc2085c08a803f1ae109b601a82b321ee27ac302826d076e09f438f803500df31ec03742f7806a0acc87b89eb0b8e360417b83d904561fa4139806e85ef00d42e38d8103720acc87b89eb0c0a09b43d583b705ee09cc037822b1a522c941a3834d0dfa3172037c03505661eac741835500de10cc389869e85ef06e415990f713d60edc27b827d05fe0e942ca82f7045647ec1a183410e05165667d956685ef06e417f83a50c0a43dc2ca82d105ee21c462e4595842e00fc19c859489ef0acc27b426d872a09b412b839b0f5600d415983b707fe37bc1aa8e2d022a35c40cf819925f6003a3f4c03505661eac82b818906a91a7e2cf869e8e0708ac8cc920d217a43dc91b469f8b6e17544209011201a1c0c4ff947b25ca1c1c34f47cf8912120c31390b88f7b48bc41e47b9a3f60a8403891028f6f17dc82747afa75e51e2317cafb0c5e2a623d5c03505661ea62e687508f4b1ca400247a18fd218bc3318afe89ff13fc38c479d84ae0292341c6832945062621991a6817b062405e478f8f9e23ec6c28ece8f0b39d43c28d8f046e3cea3c2c2411b051e067a7929d1edd11f623e806721ea131a31cd4a70c7208f4a2d46399cf208d4746405f808243aa010c02100be08f41218f008a97152c19cc3390c72365c11f8f408a9736142a5870301da2c023bfce750efe090c11a8f4a8eff3d9c11c8f3a80bf017c79841238b3e16dc09184f516811df62f988728a973614264c59f0e060f5c264450d9a063b5c2868eac81b3171c79386ff21ee1814036854b04ee036404a4771837a41fa115d06b25de4a6c11592fd28811da62dc879d18711d0695290768e4b14ec8d347039522238454e45958b3e1c4c3818b0085bb165416e83a481ab009406a80a48e2713d42758b328e0723845a046e98ad230da01bc46908ba366a01ac03513e200dc1549465006a1c0c2cf86e91d9e13c42db855f0ba621048068bf1292e1a9c9728e8707aa2ab2374c7030b3e00d499a871309e21c94a4b86a70abe1ba474347258abe26d2389d4651d9d1c0e01a859f0e261c0c2758b8b00f22b32381c713006a157c38147138b3e519401a93351d9e13ac4698bc8806f0b04389855f006a167ca3280370b9a508c65b9337206a277a389d465006a3b3c27a8bfe8e07175c420901115a630e45c846b189d22382329c4810082122201ac6b1006e00d465c8cb7206a194a358c035055239ca01ac2c10e06153c01a859f006e1ac434c87250b6e1c4c2e980e910823c9c80686a725ca26aa392c25d07764cb49978395206e042a358c70328ca15a401a8a010e8227ea329c7030a9e00d42cf8724823b0dc408e4577883a18c4329456388664f7a261c577115d00d601a83ad0796426401a85a30d7900d601a86b12abe210401b84c30552158c52744c38b9a508c80684c30eb232dc81a859f0abe543a358d55f109a1fe4420900d006e00d42cf855f0d61) (ReplayFast.packedGroup 6 0x353c4209489174d144e2da855107d5141e2da83c70b3e1544aa383eb0e0e1c5468b8a6a85cf0b9c1758bba89974c742cf909e87d7168c710432d877253fa125c3c90061061e047819f030d009e01382b702db1d440b64027804e2ff211cc17529b5009e5e183670752144c1d4802715d20f241f587f10f2608e4a5c824b151508e61d48ae907920fac3f7900d047230740138b77065a03442d78507173a2cfc0ff875725ca1a9c24a810120ee136c26590c31cea1b047984507a5ce307227dc69708fb0dec097432d87522ba41e4945707d5093e1ef8e14849716bc92d423997862ff415a910b0a262ff459f82b522160abc0138365151e1fbc3f89011201a1f0c5bb8b9d15d207fc12985070b0215ea02bc2391afa3cbc11f8efe804f2cfc02b802705622dda013c0270659015e01382610d4253bc19682ab00ae2f0c13094ef0d4207fc3a88f3280af3ca4929816d24ae0ff444a4027967e0ad412592570dbe009c15b8057178628fc787424b967e0adc02b84fb025a0ad47948027178628fc7878df10dba156c60a405797fa0d945e14027856a2ddc15a82b7004e0d5c5e18b3f17fa0f2c88583eb0fea1efc794807d03fe39d412787550126069460784631e55009e1ab82af056e0ad435d84fb0cb61b7c36d86d524ae2f0c59f8bfd0796442c1f587f10fea1f0c3df837706322ddc0ff8e751afe092c10d8027089e116c79091551e2d009e08981ff1e6635fc79a8f0108fa015c320881f104a1ec43bc82270102009c4a944fb855e0adc15a84fb167e494c3aa86a529c63fdc79b82451ba113ee45282b7056a13ec88091050eaa21b23ecc0370fb121b604386e110da303a27dc2b70eaa225a23ec11303fe39d427d84ab08f921b64368484914b0abc15a86d1268e22948fd822f00e2136a452c2b525a21b7444b476587161d9244ec00d0012064244bc03d167d08e644b8239048a362a44bcf57046e372244ac895112e08f41238d88912f3d5411d8dc48487225c44e82410486371244ecd93048a3dda44bcf091e5a091c6bd447d875e07fc5fe8b9d08fa4d4c4a94037912e00dc40e489788ae118c2328d9e912b3ddc6c9823f1e7d20e66da8fb108a2369a3eccd9d1b651f5602584208f1b2a9c41c8aba8e1347ec617422386420d2a105c7d50bf10796997825d01e903e610585830b0212dc0f2839301f203d411181408d17023c10544b38766094c16687ef064e169c1d987ef0fe240443c9935f28f63e1c0e1805b016602a425942cf8ff20b320b7d3a3034d04ce09983d70b7e553c3a4816f0e120b3c3c640b78d1602da3c3c7870fb21a72300d4af0c01220e2b08bec82e30ebc0b8847c879b0f3480d92e690ff0ecc97648798d5219945444861a98e53a241cc1ff1535132e88092d10995141ea55850704c91f261e587c8906303a470847d787921f26a69901c8967051c2594109812604223b3c70b24ea51aa372c71b29220012330cbd502ce301a05bc0b70cad18760ff8b168be31dac33485f88ab739d42558f08870b0dc40ea432d97fa0cb4430838515d22a2c1d685138d2a2e6c9fa8be7040230621c2d25b077e197c0678585039a054457480d5819e03d4289817901a90cb619682a710c10cb660e85bf10c20cb49ce83cb173a2cfc5e192e7201224621bdc0fb00490cb654583ad0b162e72183c4fd060d0c2e5ef837b04010a0e9c98c71072a05cc0bc820b03de1a5a124c7d70f92403435492b1043a0c2c2d9828b070a03a4196816103c908061e59014816b0b1c1ac8bde815716a42ad4031875a20e2003c3ad0b7e0f2c1f78b650fde1fc43fa883119e2404480687bf015602d4a3d81df25ca4e9c098805b00621ab43558283050a187400387730f0e0c9c37285f10ece08041b2824b04921984040451587361452439c011035d21b626a812e8fbf1c3c3ef4867825246b23efc36302ce1f343ef833290cb493494c8d0a90c7022c01241d585a20752430d4ef0d4231ba03dc0fb00f5217e1cf856d0355076607481d9035121760a9815b0049095e12b869690b715a4a0944ad86c212b242cc4fd0aaa10ba0f9c1f103e61f8a42bc70b09fa49c43a648559a164a649334853886643bc6904851876602e42df8af4909f19d47f8484b9c1a48cc7cc47478ece001a30dcc7101fe329c1bed1ad238e469a198c3610e8e22443fc888d0f96222c3ed870d216a0df41bd8d870c360cc23f2c1b50b7a155427e87e490934b9c1d48367126a224241fc2f509b920f66358890881b13f4206417182e21fba41cd4b906ca4612192c3b304a60c9219dc359058e0cea41bd4eb29d120d692e887c906316a47c348238d521b12410c56528610d3e386834e903b3e447e3845f1b6920662b08fc6902f289c5058c969023122c3258482901f4084772480d83fe202610e8e6c900f07fc6ec436f86de1eea3f2d2a70fc920164e093b713211ee63dc884690071c549c740858e360212400c70b2a8d1ffe27785d68ffb0eac1d48b4c8ff70eac1d68a3a881310242eb47f387560ea44df47ed87be437a35ec5a10d791fa61d58a0c8e8b13a43a247b98eda4a423d7c6a70202506a25ac68909d212d43e392c6896b168440d87ed09691eae2af82be8f530d8c19947458b6e31643a247a18d122a32192d3b701720c923ccc4e309d6270a3c7c4e309d627ea38fd33716bd))) (q (q (ReplayFast.packedGroup 6 0x1d060388ad289ff20943d581630e823c441e985b9150e157c27f836b16751d064128bfa803f16bc00f80d10e811da627887689063167c98e8704904b1eac400c5c70b72167c601875f10811eae13b816300e21eaa3f4c5a314351eae3f2855f0f551f9615a8594883315a420c47ab9e222b4c2db83c709951dfe42687f9059a2aaa33fd09f07d61fa22c7c55d14f1156e3548a4c84ef09dc0b1855b0cfe163c3d5877f150a1ec62af87b08f5729bc2af85a3022a2fe22c7c1630cfe09dc2ad87ab0b1e157c54687b18b4654622c7c55f07a6163ca8b81148b1f167c2dc83eb21fa3c1c2e980e902c2211c42d8f270eda163c53d47ab97fe157c3d544d981ee136220cc4330126324c24180fb01ee10623d5c16314ea1e062d181148eff157c3c081628cff01c40b182770ab619fc3bf454b8b6e152a33fc3c70c6e19fc50c47818b3e04523bfc07102c62b4431bc59f0c6b157c08a45d18b8e4be22add39d057509de13b80d68a2b168c24c416382c62e0224ccc312a950af60a182bc892f0b441de815925be11b40b740998b460f242dc8841108640443c980988833106401240998bb202640ef42bf89c60afa0e4c09306ea0724649856902b603dc439439ba05e161c0ac81b906ea0ed41ec82d104e21eea0e4c56919c1058e03881c902c50e0e41487e483932ad41c182b70abe0f5c4e785b90392293c2d193270a260e6a0e4c5b906ea06e481785870b3a174c99b884103922e221cdc595168d0e0e1ba83b50b9a1d449278ea717120d8c58042bd86ea0ed40ee81df02c203a40d3816f0116023c1cd84971295058e2af82bc805f16e480893a10bb2077c4ce8b4502c600ba15ec071057a0e0c5c88b990792144c2ce85a3205e293a1cecc2d10821a0a1c1caad0ab62ac215ec071156a16e45c883c9057a0f242dc825d02b20e0c96f939d0b3e02fc0648231168e14cc04583ab034e0d5c6954383804205e45a342f798624e6215ec3eb149d00be0178012843346dc4189342839314541a641798756167c382407180e205e40e48b7b275e079e6a7863683932e441ee93af06ea516431b407180e24e440e48179176101c603885950042353c04240898ea2493a038c07103922772038c2bd07061eac9d780d700e2545c10c40718f56072403884f909e22c34a83839d011232541fe8498811302445db40718f560f740e485cb161a01c41ce9507285e0bda038c7ab07ba072458680890c6a1744814817b00e2079c36e92aa8c6b1b7ca83877e81130f74a52838b271a17440448f290f010e0e3d581c905d60e0c2758bba870718d41dc87b129fe2c342e8838307fa20021c1c199033e0e0a400c8a11ce91ec61dc92e10dbe53fc58685d10efd1eae0e481790b6e172c3d88ba90b4213ac81487ab17411ec6175855f16924c9c52947a98b2a1d162cf82188db3101c52945f594be4c9c5aa439d8b9647ec1ce919680e301c4995425f8bea097a044c08924ae0ce213cc363253d07260bc81c927221de45cd8c7102c2075c1ea85b70e92222c3ed905b20722f2c3d48b1c83af1c2c13c41c982f2072436c93af03ad1b6e01087b08db307241ea82b90b2a101e2d18512839307241ee93af080d07260e48a74880f035c1ea85b7252a222c82d85cb104a12da173c4eb2649079627a8cd72651075e06b85590b4620020bcc17903ca2e020bcc40703ca0b9c0eb86db173605e40b985a114ba1b6452c46db8a0e0b9a0ebc2e7080e07940eb46d98ab21c2c3a2440783ca0b9c44a85a30db108662ac880082f3295c0b9c0ff0b964e4c638838902e605e4118840704d608620ebc69517360eb42db858b177a2e9436d8b0a81ab075c92d865f02a2161406a489587ce2e6c34a8c7102e605e434582b5046228848868a590db6294236cc3ad078e1a2c05386d88d174e4c1ca8c71272a1a5c34547ff8b6e1aa434492dc83cb0b9c0f28779173618da0f2c2e703ca0cce141808f01964e520f2c0f90ef207945cd87fe83cb0eb40f287790b6e162c5cd81e38e36078c00241e58ef2141c0f280f91736225415a8a3d146e51ac385836111161f6c63881610666287244ac3ab0992299c6458a228fff4c743ff8a3d191628723ffc4c914d507960f2871b000a1c343858bd91e7a0ad432241e5856a07923bcc3e105a20dc49c641e583ca4cb40be856302b60e4c1c4816f0a9e0d5c30347458d521d120f1c70b03c51dbe2ae87fe8c170eac4a94507973603fc2e58c7102e605e428340f9a05e4b7c06480bf01f1158e0f2815b03ca05f404781a88a0f1bfc0619165073e471a173c2e71702141c17389ce8a0f0b9c3bc85068ab7156430545078a0e158c527450787e62d1a173c50713ba141c173855b0b290b9e283876f07ce443444987f710360b9a3b7c50714be168c3b78b548ef3008406b85b50b3e21b42e98779108121b62ac80d6904b0584983481f807643fa3d8c0d70a27552ca6888408a0f144c2838f111a9e544c39c45138a0e0f1c4cd87b10a2616523d8c52f1391141e283856387ce07260e482b88a0f158c2ca850706ae0de43f78779a01a24fa2b1c3c7263a0fbc3f7900d0ac624fc06b456382fa0f1c98e83ef0fee206c3f7900d0b6e1d2c353859f099617542a784f10ac629ec3b78b6a8e2b1c54936925d20711b6e1af82008c5b168c1d6862c8ab70f1c2898a5f05ce) (ReplayFast.packedGroup 6 0x228c4e481230166051c0a193a305a227941e78f0700264d0a0a7d06d13560146015800300a2053c0b4859f0cb905a61de85cd02d1053e0ac83bd05a20dc49d14051805601442dc814f07b60dd41da85cd2889053e53a932716cd0146015800300fa41b40a7805082d30dd4a28414f82b22b4c788956715c6029c27586e280a341b450d88cb155500ae2af802b029e502c187870506d60142015c14f02b20ef41f3800320da00ac1ab8a9505a24e8a0a7c55f106216dc83687e900ab0f2c33f40298e263bf455240038abe00a4001837106ea0d5c83685cd00aa16e40a7902f0b3a174c1878b230eaa35c476d856909de01fc4f8414f80aa16e4001837106ea0d5c2cf85d3109a1fe4a9193371b210156001837506ae41b4569802b8b3e08141bc402985be000c1ba80d706e241b413f85cd0eaa1c6c6b880050ab20d5c76d819d03463984722813100aa149c0148ec322da3a541958643044e1ecc3da8789062e053c0b485a3041200aca398b0e805716d42cf83c91e0e34ac0b3802a841316d410485d31082213480887f9277e50245e742098b3e174c42687f928122b4a028c3ab15ed00ae1d58aee8007000c2e68051287e1d52011c02304fa365a011c02323623c3a011c24100463cc2001c5cd000600ac1da83db28c100ae104854f20da00aa104c3df0006173416183b528c1000e836854f055a000c01541d59c5e19ca015c5cd0eaa35c47538a950056069c0b0859f07ae3c1a015c5b902b605642cf85d3109a1fe4015824704823b948f18e8280572c8c648824480070ab42e687551d4e35c4a1181d50a9e09fc2cf8003030616dc2b6844100562c8c11d823d04823a547728e8305320a6c88d93d91c5a3bc4761880b1bdd00ae1e584ca80073a9c6b88cb70632153c16f85cd034e39841c183a706120c1477a8e830c3e00ac1208221041211043d387ad0ada1e2c3f0851900061c141b644ef9082213480687f9257a2b0c5ac8c91178d0e0e168889909ad0a5e40289e8848b2bc45778911143908f665b8247047e09147538e951d060a5c11e42e7a96e210a15eca27102e282c6368c648523113c7dc423d852236620e4c07522ad04ce28c808482470ecc2d181c282434f0c4e44117822e151208cc8890706223a061c3b5024501e6003874502c5001e0038079002e0adc06b4079800e164c0b1801700f2046460d407980e2058c00380170186304c090807916e228f42d1863480f304841e985b90c6e2a142d18079057a22ba03cc5a300f22812090d2c901ad030e57280c302322b72061cae50abe035c96487811429005e00380c3002e0adc09041258abe1c7a090c1630b4201c4092877502421ce2092c2b70042049450d85b715560b9c4d54125804212741ba902f02b24b7c05393ff0d7a2104423900d0f0626ac27583d5197e1a9c092807d0362069c29d9486802f058c00b80070186168408c83d30abe3c1caa3933702c21c1c3f58be8802f001c061816300e2005c09982b10b42072411e86b1155108f69db87930eed04ce01081330393283450c83d50ffd04ce099899f051226a2099c5a1026623ac554413389d6183200bc00701860dd42d0816300e213bc00b4121876a0f640c1924f18be1faca2781208187001c06182b702c608f440081c92a2e04ca0e4d02f0b3a04ce03c8a008187001c11e81630266030c60b837509de030ca8b863481870f4c15884ff06ea13bc2cf81c90a2e0ac41da85cd0ea219d4927822b0abe030a28bc58f043113fe0e485cd0ea219d47678ee50d821b0c77894f11dd9030e1ba825d0b724d0c2e980e9057a1744061812f130218e457b42bd90861e4c420901107664f0c0e180a7057913be12e815925be02fc06482310a66022c0d34133800e08f4038816309de167c01083d30b7206d431a84ff00f2271c2af88af04a60ecc99b93431e0e21043f180f1201a04ca27fc55f230e2662277c0210b9a40bc788858525be4ffc9ae860521ee1d4437d8b8e847b001c0b18071047910ee3108aea881f023c431423d881e08f415b85b715c223e429f888e847b0adc1ba83b50b9a1d449278ea7039208ac33a8ecf08763a5477284ef047a2a6221dcac728be2a72207cae31e221fa401089ab1556286c99487930ef5079657589ab1556079450d401795d623ac4d54007802e035c0b18071081e10ec57385b9022613fc54381b512ea001c59d44ffa73a2dcc1e385a10b1912ce1d585168877005c5fd440f802e13fc60940178c0e005c0b18277081e10ec3f2855f0b4216e42e9884d0ff250242dc85a10ba621343fc82cd09660eb450e44b38b421c1221dc74104ba1dfc2d087752046145a207c607002e058c27f8277081e10ec15a859f0ff6145a21dc5b900421fec63989950a3a226c259440f8e8205641e985b904ba1ba42cf8c731402100496f854f046234ac045818106ae069a00bc4ff02c6181c13b843b0b3e005c3f285b9115e29d45b388430172341200bc59f07a616e42af88af230e4d0c7838841266e4e3c74389e901d205845e487070d4e0dc400b840f262208ba3a0d39d0b2910ee2cf83d304ba157c8c3934313e203a481792df087608c2303c07109fe181c3a0477fa05e4b7c11880fb087710ec8d346078efe286c2af860706d62a7a3bfcae30abe1eac200939d0ad21dfcaa18ada8f5700844d5877f1885)) (q (ReplayFast.packedGroup 6 0x48a098c52301ad048e0228a0d0006283c02a85b7079640743f7900d0e961a9c79380f199d6035a059c04500aa26242dc80030fe6263c0bd80d706ce183c7934099808a000c12789a0805716e42d185d3022a00aa02dc175004900ae420901128f6210c3c985a30766048c9e180b3026240440da83d703e600aa02ac55f00b6026400180b70b72167c2e988430f260c9c420900d202201541eb947b25ca4e3c0b086a70e0e105494a8a6e8133016c05b85b90b3e174c421879301e252e402d80b70b72167c2e988430f262104022809881e316e42cf85d3108240341eb92e50d4e08b205bc04500060c6a054c11502c5016e02d87b1016d00be01783ad0b460f242dc81b5059a2d943f78d23038a404480681f30292051405485d903be1d2429180f108464582017c1b506760eb435b802f0fdd02de2cf80b70abe000c18b8a3482f316e470b40b78b7202dc07788ae816f02dc1e485b902f2058431f81dc82f3000c52b85b902f20b3c42641798d221a0c52a885b14b102de2dc88af016e03be1e4868e816f16e4001857f202240340bc85510af6171c52c405b808a157c1104055808a000c2a780550b3e0c2402d83190b72174c4218793064d016e18480550b3e153c022800314da294c51c88bb14220ebc0da85b90ba6210c3e181f1148e094c1e98f072686016c0778cd129ea1ab435582cb0592080c13380b704c907c6157830900aa167c2a78045000607c42dc85d310861e4c1878327864e52e45a44327a76e048c0a68ba8861f153c02a8045061207c4539830900aa167c2dc8a6d14720c3c51241f194222a8c56681f115a10c3e2a781648613167c2a7830f0b720f242e9884d0ff252fc2a7804507d60c2218dca110633093c55b422d8b3e3c9c18d4099a01a40442cf811300062adc5298b49125a4b949af947b02464f0c1d986a70262052c0098f2704a62eac193809884330ea42db83cb1c2d05e60018179146901562a7804500aa0c642cf85b70ba6210c3c9822d29720f5c2cf854f04320c6e2898a6e86330c3c2a7859f062f0ea4382430f8a9e01141104055800601142a78055156e167c1eb8e870d4e3c9c36c8baa80ab153c02283090b460eb438280548613000c51a8179141d0c160af81bd23210b0e2e6878f0652280214dca5513aa4ca45a5423d863617520e9cceb138105ee4c78ceb1321011614d817b00061734161906d00e208f406b93af02fa1a943aa862302ae074c0229106858b00340ab840303a508f603885511a9e08f416284eb048f2e5c1238bdc858b15442db859f0b9e2104806926d28d62e2211ec9e524da222c3b5823c85870bac0bd429b82e605ea127d4b90f26210c2af84c3085d08f637c824e82f705ec2db8571047905ee6a7829b02f64ebc69d8a6082f7172c14d906d0b3e05ec2db82c307ba157c25b85d302c22104417930701ad0b0e2cf8a6101ae1bac2a88802853716dc836807107960ea429e4299a4da294213ed26d20121ada0bdc59f20da01c413e94b907621e443c9900d0fe2210c28382990d0601c42cf82c507960a6c1f6902902f60d5c1b285b30ba6153c2ae82c2858b4cb41e1817d265e0fb41ab85b7257e4e7c383854f188206bc04780f4858706bc0498b2685371adc1668b5a84fb4e448368b9b0d2a09f45378a4b147a13245334299a722000c14c829b20da4e4c5cd869507862fcc5b18b8d06822f2a14dc07128222eaa14cc1b30b6a154427e823d029a1a5463881610e2a2f245ab92670f221e543c987e71056210c24f85ce84fb08f407f939318e20f0c0b0827d0f821a2c0538715146e29145308a2303fe182a13ed00d105e32fc29586a7084e136a127c35d0589091e37c835d0ecd091657584e915c5090644e92cf20e6039211ed06d00e101e603c92ca82cf059c38a41658d1213a43dc85ce824304844d5409987a63c1c0b2934301de0264aa3407990f61b2a001c2df000601e2102c0ed29350266388820480a32fec0b38bce80070144001902f0b02161495680510006049411e83e7013241b435c815919ee1fdc40d82410802153c2b485d70d7e13a457542418b3e157c6bc8ae6847b0264836800305562b4a0dbc5b90baa0dfc3cc412586e2125a04cc55f00a202642dc859f0ba604941048840813306dc11e940b013108f62dc859f0ba6210480883d7271e51ec383816109ae1972113c49916c508862cf805483e313a466f402f8b4617ec1e4802f03e20c9a104c2d106e2093a0a7d54f140902661d5870480a341b40288aab00a2053c2cf8a4313920aac5b38099055e2de204cc913139209fc04c8101273e555c3b7854f16e60dfc5b5405180a2157c0a7859f20da26ac1558ad300ab16dc02a42058b72174c4218841036a3c1c9a18c5b0fc6016c3a340518abe167c2dc85d3109a1fe40a7805113360aac6488a7480a3157c2cf85b90ba6210c3c988412022053c13f93c32a5602cc10288a300a1081615585b90ba6210c3c993c3016654ac420901104fe051c10283b30e0908164aa802a836f0aac001416999221fbc2e385b9283213c43af84f714ed053e089800282434c9c50d4051828e00aea3d801326bd000e2af802b0006014409089f102b240bc7889567055a521435091210076327c04a81b71da50486028859f0056000c13f89f1076a0dd40a785b91336174c42187930242) (q (ReplayFast.packedGroup 6 0x4620a2d0ed20b2031c0fa4123828a16e4059814f049e05142dc80b3029e000c352859f00522a342af950f0df20dcc0918a30829f000c2f68a5e828b00ac0228003157e0ebc50d855f028905262af80eba30e0592059c02b01d601e42dc88af10824034059814e81d700ac0228003029102ce381884080f3167c0148045000605e403c80b30abe2b6c8c382ad172902ce35285cd01d62eda03cc1790052059c2cf80030aba13c435280b30b721da403c81650df23b2a03cc5cd00f203ae37c816880f300a41dc800329fe19d4278859f0aba173c4238783178a2c343318079198e4c8a059c00302f213c40148167008a2afc37c80eb02862e4cab385af014e16dc2ae859f0b9e210c0598ae281d703ac54f41198b9a1d44927811882f300ac4fd802b0abe00a40b38045000626ac4ee85b902f20b0c2cf85cf137621141b485f082f30ee42d781d1028603ac4dd41698ea23bd20b3c55f008a059c0b48adb0b724c9c53d416982ce167c01484f1081205a40bc8769036f0ab45274179808a286a0b4c59f09e21024022800302d216e452f85cf151a2114331876b0bf20da4518416989e2102450d416780560114001899b076626ac02989dc82cb0ab40b140538b3e053402941499342093c4c441458b3e053402981e4826301fc333846a81e322740d3402b8abe00aa029c5b905ce174a015c02b056e00a2015c0f10052000c2e6802b25920ee4155859f0d421d44927832d02620ebc2e68751028a024c2b48fe7287a3cac0298263166a2d0425a8b00828b17343a89503166a2c6415f8b2c826317343a886a100060a047764109978a05145dd402b81e200a400185cd0ea200ac1b9818307b2493c1c582ab06960c840458055970e069a015c00300aa00ac127868d14d5015601480f1008a04c41b9818302120aac02a8ada8263000c08c8abe81530aac05440f180520adc07841198d1a2b22078c1190b9a00a407881310772306c0b3808917d104662e6802901e20aac09885b90772046434484e90ea2493c93f8b9902ce2e22098c119005201142db82ab026105162d08165161904c624e824515d6227c55a411980520adc01481192592304c0148003026200a42e683b925921d44155924f048d04c69648bba823300a415b80f180060114078824f150e011400180f1073a0462091c36903fe199478592571ef104661278a1a81e32afc015c113005503be1b4866524e623e2017c3690ecd00ae52f802b178900a6017802916cd02ce2098e268053157c0178045000617342cf80290d4a055476b80b30ad22b4c2dc85d3108620544148bf109c603ba059c02f000600a402280b315a500a6017802917e903be5d884130df21a94287857d096212bc13187551f5e440479b40eb8df20da4334820b05dd02ce5fd8bb10df21a942d085cd0eaa3f7c08c954e80c71be4a7b402f816600bc014800300c602dc2d083c90b72157c001910b1c2d02de0018b5480c71ff40318b4c816700bc0228029154a16842af800304322a82017c0b3016e00ba068c361174d02de2d084b2816714c405940638abe167c03140b380520114001851b1571018e1e481788053011401480630b6e02cc45780d10d7616dc24e8841108640448068ad3036a16649af947b274e4b9407480eb0d4e18f4077859f0fa2149405b40ef8cfa1abc249886881a316dc45789a307ae2104808900d26be4b9494a80e90d4e02de79380d68167018c2e6875900060554a7c4063aabe14bc0228063079221343fc800322160fba031c84d0ff2018a04cc5b7079634aa014c029003f4ff41c68cf702a243b4068869709f6003c00f405588762ad2014c09900aa00a405b80e9016502de02a80b68167000c9af879f0f2652e45d8409980aa29d2031c00329d22a8202ac029005e16e407483c903be404442085b9115d00be022851b00062afa014c04500060154014802f0b4602640318aa313822d845a485b909d608f2031c04500aa00a4017809901c6000c05985b900c602b49928dd50d9213ac7918ba901222c6c108880680c716e42d182970f221e4c80688430ba6153c031954f06fe035a059c003156e268c18e8acc813300bc2d18029008a000c04c8aa3169202cca6283c08167168c1134099808a00a42db802f0b46015404c80b326324c9c3c983c110d902ce0228055005200bc04c85a30006145406b83c10f261c0204cc5b713464c9c99284f11596324c436402f94ea00a6014802f008a0fcc1e585fb000615cc550402f8052168c02a80990b7203c4001802f137e03bc2e9854f138a06dc0e98a04805f015407880990052000c01785a313ae02cc9db40f1813200a402a83ad0b4603c2059c5b90f221e4c808900d10860f042ec95150166174a078c3c90e0a0fbc3f79011201a1d7c2ec95150b8e02ce2918a04805f0f242dc83ad0b4606cc3828d2307de00bc0a481450fde1fc480881f30f2617640ef80131f0d02660148055013100a602a8045016603c407180290006048c1d58c570b3e04c2091ca351a1228ea014ca13005213ac6f140f1816601544ca8003008a26243f98d3909c6264c0bd80d70ad20dfa059c1230b7202cc02a800303e2071451a83a918e628cc6ba80f0826316e41d583c9213e32443f790110bb24034a8a8169026107c609180b3000607145208a3509ea0ea469c41c58a62) (ReplayFast.packedGroup 6 0x1c2c0aa855525aa0da459140c7aac21a82015c0c70ad600aa041c003010604fc00c82ad175a000c041801920da2aec0a287d716a1051600c82a9027f000c04189d9026b000c174408381061464098c0030dc9020e00c8083077250fc92741238df215542cb4083800633ac5fe40198032020c9828b81023f047c28c808324f6021208fc11f01064c1400c8205157d047e04193050032277206cc0030689020e001801901b2020c05189ca81b3047c00180d8823f00640018345000627641028aba8147000c05140998006028c4d3947313c1006600c80990006006406cc5191a9e1b9204cd27b026500be0018ce68053000c01440218006524200ccceb0006008400c802f24fa2e72017c021003249f400182df29c61554a848766805318745ae4019804200a42d790071726050c00c8b9f168e155437c8597160100661ea8021005216bc5c9814320b2029c80385bb005e2bac00c8aaa805f00840149059014e401c0da802f01da06d41ea80210052401caa788891116223444787db0f961e8c64381db02c251245f48b7907b20dcc14394f4805f16ec16f8a09139203641d7888921ae15540174019a562155437c8c4b075e22243b3857505c20062017c01905c21d9a014c021005249bc0a1802f156a22145cb402f804200a4937814307aa155437c92b70ece16941b48b348053000c2dd8c15140e30745748b9d0b4a1aa427681b507ae03b427e92e50ce21b1c444888d0fa21e0c3e584a3023e0a2c11f8b3e804316ec01090ed200e001c5b38b9104a627c456980ed026a1a9c24a862f0b8619aa010c2df13e2000c5fe8bf50c5e2fc430984e708261a940aa8f94800f2ff4001c02120da00a40018021055200a40018021054a04fc00381230b6a02640178ac915a60f44098402f805e14540914099804200a40018255054a0eec2e68757196e32e43f6402f828a04fc50d802900060084152813f0b9a048ca398757281e29aa014c007028a053c0108029054a026401785a30b6e174c420900d024649b40b188430f2604fc01093f105ee268455e8d33082d058e5d089d11a662e920a7c551024500be010813f013216dc2cf898f14ba13d42ea8841201a048c14c93f1005e283a04cc55f0b3e16dc2e988430f2652e42cf8163075202641b2814e82c700a409f8021054a29d20a7ca31027f053c09f41498372058a09fc149079604fa0b1c15906e21eec17f87ec82930084014804d02922b4a0a7c59f0932048a0a4c2a50051051601082a9005100860108123800e048a010c145004214640f3414587aa04fe003813f00510086003814500422ad20a2c7a9005100862cf80210932035a09fc59f0db504c650d89ab0c5a2baa010c02100510496823800482471654014409f813e04fa085c5cb02ae0544216810b04d50486997862302fa0b1208cc70b0645045638187908213441492c81ce81fb053471f40cf96ae2c3c0ff8ba0808b05d489c4017802e1062003c029054e00a41588006802f0034067400781fa005c2d18045022a058c0848007023218d45d74119875a16e42c58bc482130f5c084404581fa005c014811502c6011413b83d5021101160228abd0a962ada08ac24f002d0426203801681fb0ad4014401780520ad401482b1002d035603c837a819f140416e4017802e00a406783bf039a054432f81ed00a701e423e401794ea2a3400b80530b720ea407e858b149d014e01483cb1436141c07f869517360a0c02980cb09d20e7c06a4017951a297c07e8163002e167ca85811481fb0a9c01440d5805201141d482df01aa0a9c02985a101fa299c5258a2b06b61adc12487ee81fb16d407e85570b9e2104426900d0ff224649588a1e80a700a406a804514fa014c9368a6481fb09f453140ef8aaa236a075c36702e103062dd9306806f153c01b40b785fe09c2059d39d0249005e28c8016815303f43bc408382c62dfa003c2df000d01e6060825680e3171c0c64053875222443fc94ed0d2a2992022c2a700e100ae007901f004900a601580290b3e011402980790abe27248c382ad168d01e601482b700a7014c0148079077200ac2e6855f0df21a143a8924f16bd01e601580b680a701142dc859f0056014c059855f0ba6210c42287930ed652e437c863b1439014e015804500a616e42cf800316a626fc45784f51082210c4238793102627fc6b98083169e1c0c57680790535014e0158045015202cc07583b10abe014a075c0290056157c37c82ab143a03bc51940b3849e2902054c59f0052000c5a9855f0151020e808947b084e149c0418b4e80f313d42ae8130808b01140158aaa805f16e461a402b80520114001807902121a94017802b016615a426040b38b3e052455f402b800600a401580b313ba0ee4352855f21ae1a1409040b380f200bc05980eb0ad2000c35284c081d701140018abf0b72157c2fa402f821200ac01480450006035c08c85510b3e03ac1ce85510df20ab455a802f153d03ae0758abe823300a408c802b01ae000c02283b90d4a26ac4ee90d719ca04864dd89e503fe0da41b994ff1e15046601581090052011408c80d70b6a1544993859f0242461c0db411980061d8a084c0030d4a0464014812300f2053c2b484c10ad216e42af8edb07fa1a040a28108829f0464015839d01ad0466001802902460ee40228abf0abe))))) (q (q (q (ReplayFast.packedGroup 6 0x1d5c01e81f485cf05a4069807909aa04bc049808b081e09748e342e584ba05a2170ced10a423af2001c0030cc10b7600182e4859f000c64d42cb800610f2114c00304510b2600194e2858b000ca7742c380064fd215fc00328490a6e001897a8533000c4f042978006272a146c00317390a2e0018c1c850f000c60a428380062a2a140c00313d909f600189fc84ef000c534427180062e8a135c00317b5099e0018bcc84c7000c5f3425b8006306212bc00315b109560018a16849f000c56f424980062b12123c003157509160018ace847b000c5f6423380062d42116c0031771089e0018bac8443000c5e1421980062dda108c00316d9082e0018b36840b000c584420380062a6a0fec003162d07de0018b1e83eb000c59f41f3800629c20f8c00314fd079e0018a5a83cb000c4cb41e1800628b20efc0031661074e00189b8839f000c59441cd8006281a0e2c00315d106de0018c0e831b000c6004179800627da0b6c00316d10526aa981ae822f045c35993de824b04940a4406980ee01a4242410b8ad606ba04dc09b024e537a079c5ad205e020a00dc00317fa018c00d856717f501462e08c7101fe1c942f2401f8b8a186c612401b82f2007c001851917fa1aec00d818d00a20dc4266810b17e2198c35d806317ea3c7427284131f0a3e447b8911b0c9619b4314921501e501465e785bd0a3201440b68b22831b000c0858bf1085610a42138bfd0b861aec2de81b50ea60f5c4ae85e517ea104c0c6401b803629d442c8bb082471aec3a9401f803e2ffa031c00302162ff42e181b717f61784031861b17fe007c5694063800606dc5fd810b17e22ff42d58bf50246139420980631f1d06de0018bfd0bce000c0858bf117fa170495a8bf50bc206dc2b080630dba1b5c433828c836f000c5fe85c102162fc495a8bf517fe062627283f88217000c0858bfd02e315ac954410b821605c45fd818902f305e45694189821605c400f8bfa82e3000c2c18bfd0312159461b911101d203fc0b0870703c22b4a085c00300d62ff200dc00317fa16b42bc928117f6006c569801f0ea5006e0018bfd237216b4175810b02e2006c0e8838907220efc9c9933b03ed006e216801b032e081a0b8c5c50b5a2abc89e9251020a0e2412d410b800605c45fd8bfd036e042c89e41b7819200620b8c00302362ff20b6c70f0aaa21f4419827880c7000c5fe85ab245e10442d68a7517ea110420e841f2466388c2f980090082018c5b380b91c1e3524233816c80c70a9c1178d771645007e0018bfd0e1616f427e8555003e2fd403180930ad618bc53a93a71112222c414905b1a161f342968bb1179e05841b881ae803f000c5fe855509fa1c2c2de85ab2ac2007c53a93a71112222c414905b1a161f34296852917622f3c0b0842706e2423414e80fb01ee1b3c42e8d0f2339018e5f885550e1612742d293a71112222c806882920b6018c3e68bb1179e0dc478e8170831b000c2d2855509fa1c2c4aa8bfd0b5a43bc53a86a70e9a215c444848f092220a4288850f0296051c37a86f70cad05e60018bfd0aaa13f493d8bcf0e1e16ec0bc888b20b611d4296417980062ff493d926d179d05c62d2841309fa05c40fe817900062ff49828a750f822d9c9d480b9055e254c5c8417980062ff49828a7503662c8c33484fd0826169422083bb02f2209c288850f02e2050c379820f19022f3c38783631ec227d47af417980062ff427e85a5201a20bc2e1833315a60f5c2de870b0fce14a43a6848d084e43ea0b8c5112506143a0b6cf8f2466381a0b3c06d087d05960038027804e2efc4308a86804f1f2401341638a3e247c002402782c6009c00183cb19d630645b9816524f6498c5f1833117310596573884902c9009e0018167004d058e0b181698006009a0b1c16302cf2efc0b38a5f03660f2c94a888b20b616ec3858555157e170c27e85a7081a14a42469277084e4d820b3c33316a9058e0b18ceb16e5058e15a816282cb0a9c5cc416386ce33ac1f48a84829f1be455f40e7829e039c7b98f790e563fd20a7c6f310763dcc7f187311ef5052676b8ee10e4e00120a2c003110500de3ec8037028a207422d8f9a828b119c8f4413f80061e32086c01901ae046c08641338df22c32086c0830566000c0b640d18302068403681d10b06341a04cc00329c1025633190b2810700ac2d6804d80324a0406b402b80061a94a7187551de9006600c906d00564c140268385013101360159305077a006412a804d02920262015c0190106034401583b907b649bc0a881570b5a14640dc862f0b86000424a810d22ca166c14a90c10a0900ae00c808301a249bc0ab9255055a00ac2d68133021252143508281161a04fc31785df0cea02541fe8242827f15ac0d081a30cea090a099c019054a03460158083026604fc8868145157e49ec0688afc828b0f245aa883d2a9d04fe0158bb08267006415480830ea615e2091c55317e100ae099801901060ab4119802b02462bac54f8ac90b761be433283690e6d048eaa7888b0fb61dac6438be9163219941b486f90aaa1cf2015d26f02860ab411982a500562bac54f8123155500ae937815102ae050c92a83732a9e222c3b5888910520f5c38585bd0df2155495b83490e6a4b5418085a506d2111c596802b166904ce0998ceb010649ec56985bd07ae) (ReplayFast.packedGroup 6 0xe4c93d817d275e06a46888e25062a0dda011d3af0056008c0be932f044a06a2011d32f00fa09745cd9411020a003c9d782df0046028c16e82cf05020a5ca0486690fea1efc126821b043a047414c41ada122107c02081ac80c3007c35d8060854319bc4088674852309d42268dbe84eb08d411b8463089636aa11bc46708ca0a4211ac8391f6211a42298fb28453160c8ef41d99a4245aa0c4cd531aae11646ac40dd8e360014060c70b01b9025609591a7074246b2043c47f23ad020625584a71bea37cc11a8df880c714dca86404fa3f642f4877402d8cea00da00fc2b1056a007c0b88002803f00b402782b50562007c00190f3182e018c5f78b21082619d404a85611f36488c20f9091083a35dc0048611036217cc8454063805a000c0318229010e0a9c027802d003e000c8798063056a305c2a4808101822b92043c063003e0ad40019293056208da031c063003e000c949802d009e0ad415385c1256a305c2bb808714f228bc20986750cd215847cd40878ac6170495a8c170a922bac040c3ad0b4a0202031c2b5003e000c949802717362f145468b4104962baa00fc003005a0ac4031801f005a42942ce80872526013c15a83c903120eb4040c3ef0fde1fc48088793010106268798a831462139433386751031007e016801f010e43cc0c48ae2810f4a4c016804f0562007c852859d15b6018c1e4903307de1fbc3f890110f2629ec040c3c91f0e070c053814303b204ba02cc23b1e8900b615a82b10ea60ac400d8081054e013c001856b2ac20ad433a85672526044c0138577005a47ec02c4081809e000c2b59561056a19d42b392930102009c2bb80868103000c2b582b1056a013c04086750ace4a4c2bb86a502aa02547fb40818ad619d404340598cea3b941a38b2c805b0cdc7728ec31d6e35c402c802d010243243b941ed83ae0012027c003025604b40f682b505621d4c2f38567034a06840cd82730f3a09d41dd804e84eb1a940aa8ef484e716147334155804e0552137c585213909a68e3911884731cfc940403380664b4a027c08f0116103c4a5804e846f29cc0608a8481df17cc61f40c1818203bc06083c9075a402c94a40c195d60f2c94a888b20b611d406040ef851616f4546930501de2f1200fc6bb003e4e4400185070eae0b1435082cb109d07f60fe929480a306dc00fd3910d761d4c028801e8453186c852421f8cc61994593405180a2179a04fd4b3013e0c42107c5670ac508361e49013278105de38585bb296a05840bb420b8ace4ad20fed25d018106561468195055a04d20f7c0050e16035a0e9c1bd1ad653ec11c4195851a0aac0e6418b87664b34134418785560ab41fe8229039906061dc94ff0d4a0b2473f4177906a49b20b5c4950b8642340b584dc82eb16ac30193b282cb1bb40568a4882a754dc8e3908c81a717cc0c540cb8b564b1205ec6fd15c502ae52087a1150101ee9d79391007b006406b40238056001c051836b03a5005e19793c880070ad41588079002e000c03d816901a61d6c19983bb054e00f4011885d034e06c405580bd245e509ca9440bda73a121406591fb004a0ce40ba80bc815721741dd84792842032c337894b29420c42011c2b50562005c001807b02d2034c3ad8333273a0a9c07d8437073e136c05382730156408401140d3856a0ac43ad80d2815707dc10181df03c20f2405540cb81964c7a069c2b501a503563ad80d280f7024c0458079056207b401e8165043e0eec001808f12960c44719856d294210fc3398539036d00f603c803d05ca103a01ec003007a06bc15882b50eb6054a01ec003002e01e429980cb02d20ad40ad9407041a45349dd4003856a000a010d4a1223d000e0b482a706e250ec15881690eb6000c0d2939d033a31c406a807b06e202f4010803c81ab0a9c158816906e2000c0ce8c71034a09cc10682f1025e03540de818080070ac40b4875b06e24e74153807b00f2000c0cc819525a60ccc44e80bd02ee03ec06a894b037a0d543ad802103030f9405b4021a8d2008479c8f5d046e374a0bbc2b10eb605a41dd8079025e09cc069803d030e189c3128483062a01dc4a540bd8416078410181fd095a07da001c16900f2000c07d812b0179000e158875b0006024c069400382d20dc419982b10eb601ec03c80030302061c31381770905061e33790b929310606001848902ef10dc05ec85d0351000e33a82cb1fb23f947348dcd08ca000c12b407b80f201ec2998177030207bc0ce81990b8e005c0b482b505624c7c3ad80d30866106c32987cf20021a6c33794a109a501ee03c80bd02d20ad415382b106e208ac3ad8153035201ec42e41538ad2034e33a82cb1dc902f603c840f033e02f428085c7034a151c97d82db162610e438c40538332061a027c5032a09005e069807902d2005c0ad8153081e014a00bc01702d20eec15882a7056a034c0fa804f05a20dc41868275233a469c877812b05424084a56404fa8761d6c15f8e94802f05a415380d30a0e01e4173804f04ea083c106919d098e160c8d6916b01aa005ca82817503ea071414682630fbe096a027c2e702d20eec15882a701a6141c24a807905d604bc17480fb098e1314857804f04de160c2c384fb120654140ba83e485d7022c047812b081e087c4a584a52a0a066418642e9856a430c15382b123f6)) (q (ReplayFast.packedGroup 6 0x1c2009cd4100260be2105c6270fa9076622b8018839f0aec00f82c0836f509c18687bb298606420c7c6a11ef23fbc6e48f57047607ea0c6c243245e122a0b1c16318fd062605e8aea82cb059403e8b42823b028c1da83750e9e0ffc1c98113023a044c051930501c6179c6a681a1274504763a78d55076a0dd41ff8393023a0064a5282ad28f24bfc2b380ef03aa4c2c3b041859a9e07120bcc5e903b105de68094e882eb28940a68b0482db0a8401b415d8cb2193406d4037806e122c00c402d805a00620a9c4e5003104ee00c8189110e142a091c70b140904768cd953a8237122411a8018822f18cc9ec80da8207079c67581f281b71214068c7610031031615e80188163104c00c40178146005a00cc01901b501362f18952803306dc02680190ace179a00cc04d00320b7c35288df1de900660268bb701860062026c0b1009a1d3c028c6bb013101360588bd7009a4ebc0288177036d014606b805118110136058804d036e30142d580c4809b02c45eb81b715b6304400c85670e1a520c00293a701d222243c9804d13f60aac8999118809b013453d93b702062daa058c0b1036e1d3c93d8c0501a22b6c5b58c1105620a944fd9449172903461308c11023a013453d811705120aac5ca40b1836e16ac3a7927b250202c41558c0b0e16001443a8adb086249da058c5ab250249ec3a780d70e16001414085ab009a2b6c4fd8c1124ee51240748b95276a0a94828810e809b02c42d780db2592013405880db25920b740e78179014604340c081ff02d902c606d80b124fa046c60840b181a208f40ca80d1047a01ec12b811b05160634091817905ba03b415981cf02da07fc05883af04a6099414787c08247034411e8291023706dc091925502361aec98286a511be04ec7744123824615e208dc11d2526036c03d89fb15b6040ea2482a51729036e5f880d182062e54068904307960fbc3f7900d01b64e9c8368ada81b7036c6088103172a1ad40db811b0796034482183ef0fde403494a80d720221c1c3868bd724d62b6c9af947b01d205842b384148207046c1e589fb01a2410c1f787ef201a4a5406b90112792008c56d40d18416036c60880d115b616fc081903302a5040e0db83e7020503460688bb7077606dc0ba8a7b030a057400c4175831e036c60881b70b56401c34c82a914f640cc5ca88930fe21e4c8ce80a704a1034610583e7036e046c0798a7b079605d456d927b17ae0d640688c79180905d606d8c1104160ea42df815398e60aa45ca410f82ea46740a993b481b7036c13a86bb023606dc1f3810f0581036e56d827714f609d40db896901b61fbc6488b6a84ef2b6c1e583ad07de1fbc13a8969036d09d60c78a7b07ce06dc08d80f28417046c4fd418f82360f2c4fd942d1809046e13b818f04ea06dc2e092810ace046c2c193ad14f61e443f7820a831f063c5cd8ada831f06dc0c7801924f62a6213bc1b704ea4a042d58c0484eb063c596424d8ace4aa2124c24d1fee09247ff424d849a1c843968fec849b3fe43918fe484931c9c7f5420b869e33c443b8bd702860d5c9ba418f98160f2c94a88910ff250220c4c189031e39242338e4a831f118422d8e4e82b3148475f413187fa53e208bc0e30d42045c6f44103a52603ca068c5c504160062062d281003312a43858bd2802f07d41b4822080070064001802f032a0acc14586a905660a2c0ca8003039a512415282b305160dcc00b80c51d424084aa640c581a20314126824681a3353c0814017802e4ebc0988d4f002f0314102801903c2000c0e680170405031600180d88033000c2fe83b7021a00640ac92df205e0e6c1ba80d7018a161412e8533004a18ac0d380d100ce1b9c16a88712619040e9d78130805f09d40e680a3005e095413b81e7031e20dc93b81f301da0652017c1cd005e09240518103048d00be0e680990d7651240ca802e857f1c2c30042b5876a0dba153c74f1aa90a6637c8bc4852f159c0d4427184e2089c1d681e684e30ea41d881f2805300a4138418f8e1a09da0bec11302f903e606c82208133026408980d90516026407c82b304c6088438683d1058e03e40fa8219075e07fc14b828d04a6063c3c380ad036a0a0c03d81c4852f0ab407c418f8d3a254c3e287dc81f307d41318113000e0f140518221010600c41414099852e07341458099055e001c146818f273a086407c81c504c607d41af80070b7e1c3425e92be831f001c1318283054e001c1d68b9b04b60b0c57e4099852e001c0e682630442026414c825b031e0a0c16382ec854f0d3c0e2418f800e0264131818f038a16fc110800707520f1468e429984c60a5c00381cd0a32009c1108ce502e6071214bc1cd05230adc1454275804604c20bec07d02fa084200bc017032908de1b8816880a7022c0294235846a09d411b82911b510a062fb88e484fb4ccc8ba424d86d2080a112c66325e9086e2d58495189907ee5a095511669079603081c482fb05f413e80b903c905f605880ad03e10526320918c824343bc36f910e823b30143448b6a822f01f44d64105a1de443a03ec0af0162290a011d3af0046159c015807d0046159c051407d9736008c2b381cc804701f4011817d275e0e3c0fd8cca80fb008c090932f24f62e6c0be93af0b9208e495481170f6e41a403e822506ee052203ed32d0712) (ReplayFast.packedGroup 6 0xacc10882ad056e0ee408f94ff01ae01c4135822b101901c61dc82b329fe077c108822d03fe0ab415b924f0dae1b7c35286f900e20944797401d855a065400e927d149100760e0801c81130acc15b92ff0112159c08e80d7012a02b45b7409590ca2eea044d27d1505007615982b701c60ab40b286170329004e0b480130112007404a828701ea0abc14580b3015103d600e828d078e02540098287011205a45ba80fc803b007c10c801301ea0a2c030816901120a1c0e2801b032a007407ec0b30505007600e887e81eb044c15b823c811302240f2809881c31944a9c40a987020a0a044c0510112044c11e8089039e007c00982c5051602541e4828704c607d41af93a50fde1fd4417876d0f9a1994948825b0d8a1ebc0a94095803e0862044c01f032a0adc1458061038a086413183cd03e9007600e87c0802705a400f8219015207140098195056e07d41458089079a098a044c3b50111004e0b480a9038a3c4414185a7003e08641d98113003652f404a87ef0fe20a343c982af03863e1c0fa81470296004c104826280270a2ca5e87ef20220a6c1af801328f502a603080a90131025600f821902d23c4414185a700360b343f887931f0e029c1d981c302861fbc80883c7012a096c10693bd277e03a40b0826302d20dc442f40958036007c10c82cd0fde171c3af408da3f649849e280da807f069c0d880db048214d482a9181025d00c6413882d20221e6c0ed8de5038d00be2d480b1060d00a62b38026800f087c1288b3880070694001800707fa179a010c0070006069497f4007800e02540cf81a502820dc400380030332040c01090672942014c11c8166800f001c0188029000606640d2819f06ae024c07e8229005e003c046803f04b205041b880e10b0e16ac081906705e60bf40028239074a075c0918119078631e457140e180d6000a046c1a50006024c0038031033211c407a80d702c61c6c1b886a501c100fe0498007033e06640d28003045200bc07e808d012200fc1b881418d4a040a01fc5c30bc2161c081803f09c20ae208ac73f2509040e349850c81fb06fc0de800e81c3053c76b81591cb9025600181a521e644d2041c0952149014e0818ebd1da209d47574031806203f433a8003034a43cc89a808300a5023e04782c305b63b12047cead04ae3aaa041c0310ea501e60ec8ec680a73b6c75b82db1dc900c601880fd000606640d2819f214a160c2c2802f00a60504045840f01060352029c003034a06640a640318052000c0cc81a5033e0d5c1e480e10b8642942c1802f00621cfc3838053081e01e498e83ed275a1fba029c115133500c60d280fd006201b4443843f06a652840924031800606942f380fd21e644d4014819921e2040c01886d300a6023a081c10305620b6c75441039d7609dc7564031834a066406b81630e0e038407e802906ae1c6c140837113ea05ec0188251020503860018199034a03840a6d0a50e7e1c1ca6781458bce04fe36b911881c3044c06b802901c103f60148003034a024c07e80d7027e0504070c0e106ae0afc5358ceb06e2297a0a0c0d7047a526c07480ed22321ad45c8413f834a4aa400140fd800606640d280fc822b180411e41038c0226c207ec40b214903d62e084710452151206ac5c309b1020e8e38082811f05543528fa31fc209d47df408381ee4462029c08b012642941149505081e03dc1be403f86ee0f9417982fd074900bea82913906ed00a600180f3033e16b40e8838b227a069405f822900a5001e0cf81a50332000c003819f034a066400180290b8a12dc1f18395071200fc01d81cf0572467c2f340298b8a12dc1c991e5011e03d41148140800f171425b8393214a4a1c10340038006353c00183710442000c1b88373000e024c041802903e60914017885901ad00c61708e5a805f0dc41b98093010607cc08a94b88053000c1b88373000e024c014802f079600c2017c0070126000c1b883730052020c12a83c912321fbc081870301ad00a6041820503c221840fb400780060dcc1b883570052020c1388007266a00bc0fb81e104060f248c294b9040900be001837106e600a404181a5033e00bc11381f3028a03f2017c00306e20dcc014808304a20d5c01781e7059e1be40bb402f80060dc4003819f266a06940178247029a0b3c71f402f80060dc41258220800f000c1b9802901ae0dc4041802f000d01ee14089f4805f0d5c1388afc805308dc001c003039a00a41ba81688053000c0e6802901260abc06a402980a2073a001c2e702260dd40018f29005e00a40fa8187032a4f14404402f86ea000c089802903ea067c0c38195278a0874017956700f6137c09f86a5059244840768e34805f044c017402985d2099c001837500523ca48f642e987ce0734173c0a306ed006622f801885cb199c00c42dd88c2006216dc45d003101fe03f801885ab139c00c42cf8ac20062165c4f300310b1e22d80188587116400c42c188ca006215ec45500310aee22980188563114400c42a1889e0062148c44d00310a3e225801884ff112400c4277888e006213ac44500310996221801884c3119c00c425788c60062128c6690031059608981648473159c11c41fd88f2388a0a4c3cb03f9049e093881e80bb01740a4411f84fe047a121c11301e508f600d89f0846b16ec20640718046))) (q (q (ReplayFast.packedGroup 6 0x32615e8d64817f41b40e740ab8156290c3448a82817b004400d40b180a23592054c0a91f3e3f3c1638dc2815302a47cc82c11b4902a60ec80191b79028e1c4908481330a7ca884095a45e1074848863126b1023e75b8ecf04ca3b0a040c0810b56159c1b8825d030606b404781af081e179c07b9119224a00c2047c0810ace060c2c1858106e215140d7937500da4bda018c08f006101be03780951d5e099475e409585860a447544089a2220cfc61b407f80fe35a2040c01301b101e61b882d102de0e24111407180260732037ceb91d5609dc763406b9ac609d46b04069a942039a02ec00518ee1cac3948ed080b33e5c7db827f1b75014676382dd1d55013e2e186ff238a4362026c67b00ba1904142886a80933dc41a840319d5e01e4768402f97ca17fc0ea4011806205840088095198200bc24e939100262a7c02480a8805f00bc04a80110d52524c018402f805e01340089391012a007c05e8aab15c6199443f87c310de208a026c03100224e4404a82b700260aac00f8a9f15ee2cd40fd832514620ee4928926f019204a409b855b0462196c112843700d209b426d403180224e4404a82b7003e01640358031153e2bdc59a81fb10a100c6009803107fa013c085804f056e00c4155804d204201ac02c81c107fa007c00981af034e159c84880cc809f0adc01882ab009a43dc810801f07fa3c549238638809b01ac018804f07fa004415b8013009a024c33a82e51dbd013608581a70cea0b948488fd31b8e0b1c7d04049802616ac1fe82b70556007c024804d00a101ae00985ab009e4e4404a82b70556007c0358a9f15ee16fc1c380e9214a12549da908d02d646fc02890f7008e48c2035c0130b5600c41fe82b70556007c0358051009101ae009803107fa0adc155801f009b04a40968495276a423402690210e110166009803107fa00449c88095056e0aac00f802f0b564b245188a431436094c2df86651c36156c0748687092a4ed4846919d009a40848fd8c20805f00449c88095056e004c00f802f153e28c459a81fb0b7e16b493f806b02a500be0089391012a007c0178a43143621e4541402f856e00c400983fd07ee0fec15581b924a216b40178129025a32548fd85c300dd013e00886a90129012605180128063004404a86a9002600c404a8011003e2bdc2bc8a310512558459a403180223bc433282ab056e203a008c2b7003e00445bc402f817e004c93781b90556007c19690cf04be1a7a008c01100260adc04c8b41182e00c492a802f01722a32018c013056e02649c88aeb002201c41fe8b41182e0aac09680312466011c2b5842521ee4462018c0310ad644648108036806319d4058825101b63d7c6cf91fb00b100be097839f226a19d40444011856e004c04a809927222bac03883fd04a62d0460b82ab01d203ec07b812b0252495454680b90b520ecc018802f214a06c40d7804f028600440c58049009602043c2402f9682153c2b585670cea094460d8c17016200bc7008f1d178901c600985e7012a0adc04c83d5003e1a8460b81b50af2443c546859d01722d0460b856b0ace19d405882511836212c0388ff0816737247ea82a11f7d026600985ab056e0aac00f956100d612541fe86751682026449d805121ee02ca066c0db018f194426a843f01874b3c09740a9aac22b8a053d1ad221d025615b82ab173e029c1558013012a2c0433283fd056e007c33a80a902a62e5c2d58099092a43dca788051016703348df40a985564e4455a801f168e2c041fe82b705f61a9c04c86a1172e1a247e840a780260aac00f8b470ad6024c053868921e62e5a053c01305560254580866527222ad400f8b4707fa0adc52686a725b243cc85290f1149e1a845cb8867086a063405c90871bf5028e15b90f3053a48ec04cc0130556007c9da812b053a12548fd804d185d025604a82b700260aac00f8099168e2e7c9c88ab5160219940518b990b8215944ae8675172e1a247f840a3973e2c04332854f0e16553c445856b0ed619d413c873b1fe22e241b486892ac2030c5be4099856e004c00f80c6812b179c0094051a9e2467200bc2b7002e073415382b7002e07343a7956100a21b5415b8017039a1d3c88785e7020a46b42b382f480a30adc00b89bb056e005c0e6874f00a21b8415b8017039a1d3c159910f0bce04148d693470ace4c2a028c2b3056e005c0e6927d01c6266c50089c90172014489a808984a202c47004051856e005c0e686d114020acc4e4927d133602e407182511c12352c70984a705820a847008e0f00a23812038c4a1046901368cd91bf04f6419200bc01d120e005a00ec2b701f20acc00b8219075e07d40ff8195003a254c3e383f10f82404435d8099009a0a0c9e1856f0b320612026c1f5056608640ff82df0301007605380ad20b20a0a00bc089009a0acc15b801701c60074156809507fa036403e82c90d4a01c46fe83690465025602682b3003a005c15b80e301b20252038c07d044207fc038409580fa0b2433c4089809a07d2038cdd924a6495c7948ddb1bce08fc6a340518ace11ca026c2b3003a005c03e874f05660adca584017856e49f406c804d06e60b2435280171d45013693e8050803b00741598089014608440ef822d04a607fc1d7807102fa07c44a981b30f821bc41358d4f009a093a038c22d03be) (ReplayFast.packedGroup 6 0x5496b859b099e0a8c0e786bb0dba001c01cc8fb0265001e02b80068017004c01486a50b5a007c084856b0ace11cc7b88045034e0d4461781510caa555409992d7087e170c2bc925100e600040e584cf00161aec36e8007800e37247ea82c71f45001e00380391f5a3d1c0268e3680730b0c16e8db8800f001c7d5400b82661a940c781fb0d42002a014c0130ad6159c2398f71008a004400f8027007200a421f85f30caa4ccc1098351034604ec0ba815500ad011600985670ad6000c045819b226a011402d806f06a6012202dd08900f60d42022c12d008a0b5c083840e808b004c2b585670256066c001805b228e43e2021c0050026007c16883710086024c04580450ace066c0d0913500f20abc02d80778cea01ba022c08b025a04ac009801f045209bc03b840f10ba011203bc37105a202941718395071a4e8c0c98d50808700141b88013260a02340d781b102c205fc02190bd00ee39c488c40778026179c0ad8143003e046c67486df010601dc3ae80a280870dc400981af02fe06c442e826f01aa0dc40d781b102b6060c02180a3245e10949be947505024212051c0130bce122c36f80aa811b00141b882d100264c1400f856b0ace3c7404682af014e02d406d8039087e195405140b58ad60dc416880b50c92028e05180ee816b0dc416881d50ce60e24a1081970695029e00f8f7102ba036c117915f0185023678e82d1002219d40e780d100b70f7c7b892e921f1010e7b88013003e00e421f85c30086195407b805b06a100e603980c28053007c00988870b860232010c19708da44f2005c6a5000e3eac7d48f930d820a62003c2c305ba36da002c013000e002c2b38021000a1c6c00881ec800b004c2b3856b0a9e0d5c00f871b079600a401c8005017500e65218a2b023203e2002c0050b621912014c01f263a0d5c57e401b80260044014801a8043001c0098011260a0dda005c00b0042004c1378ccb002205c436b94808043004c00380112552004c2f380210dbe00dc20e87b70c620492017c5c122da00e463e400b800e029c008802f0026000c2f3800b083e00b601b86df0059029e00380130022024c2f380a7006e1b7c0b840a7814e024c00f919b0c4e046c8b68058815700440b88012814f004401780130126179c00586a31022451401b400b8016002444e81a910ba0dda046c00901f6010a03bd09100ed020e017801f017a0624055931d07920fbc3f787f120221e4c72981dc80ef01dc6d68dc104ea368203bc0771f3a0aec7c54077803209fc7dd403f8362424401b4033a5b2004a012c0830025001e0198007004a04ac0098145004a04ac009803f0b86469c26d86d70bc900fe009812d034244f40cd82af278a022c049812b0022007c1a9843f0be65284923833d0626009c0aa81d7019e3dfc735831f1eb5009604986750116007c89a80dd00de3dc421f86390be6491a003c0250066004c03b856b000e19d401780eb01b5001e0088025039e01dc01f8cd5002200940e78013006601dc2b5801f000e170c08085790085001e0198077004a00440e780130ad63dc400f85db0202001c021c12f018e4f9a003c0330e3601dc00985dd0ad6009433a802f0022007c9828109185e03040218007011a2a5c5878ce5160902366758b0311fe0c2c54940078cea001c59781531fad010e5f48bc5153a2c8405a8b38807f004c2b58011034e54f408086510ea6029a012c02f002600cc03b856b01d6007c35d82af017e023406d80e90dae1b742ee80010e36010c01281a72a7a447482a85f3294214d401f8215261e460407840258066004c03b856b0d7602fc01780eb01b603a42ee800100861c6c36e86d70bb60abc046801f004a04bc26e849b01ca4c1408486a501e330bc09980c11ff63bac7ad804d1c71009603980f709a2217401281510609010e38d802f00220034004889d2a1a10fc0d394a10086055c0ad812f004e05548c081d71a7d03ae20f909101e103a6009801f0af2443c06386e1235a4d1c98540bf802601dc2b580330dbe1b5405f82f5014d02fe00986d5024101de0198013005e06bc0d88137032201dc05f85e7019b1b7c08d40bf8026027e00892a880c300440304033802200cc030c24d002500ce00985670bce1b5c36f8033036200dc42990908067004c2b3826f0b824dc2017cb9b0d2a00bc01980130ad603346aa40598e36001447d80c0806701840f1402f802202fc07581c10a0e007c34592cf025a00bc00985c501fe405c1cc81e923ca06ec836839500660e4c008923300b2221ca9c82690c3617cc0ce8197013e433c617817502750166283868b002648cc07581c1003e4b3c09680ff0022171480b83e1005e075c1cc81e923ca06ec836839500661c6c08b80db00b21b7c2f3819d032e03a40db813b0d4a05540ba80f51b9d00be00985c501fe405c1c981e923ca03ac0e0801f005e06640c993a3004d00be07581c10a0e007c00980ff025e00bc2e29017072607a48f29233006e06740cb85ef004d00be00985c501fe405c1c981e923ca03ac0e086df0bce06740cb802f004d02562e280db02363c7404a941c81d7007c0758173148503e6128901d06d63222075c1730d2a41b45278a3101f2004c1b583ab14d608040758a87041e297a07cc01114e903d611d82a11e9103a67b68d9505423d8a066c6d719b5)) (q (ReplayFast.packedGroup 6 0x1c40c194e501d2004c1bb400b803a01e4002803d00e2004400580431c46003600680468087018c05380ab001a3b1c064906e80230004039801101f600240518c99184e09846508cff00850046003888705ea0044051912500850046003807301be3534500809701621b3406284dc8017002c008401d80f2001401e8071000201ac02b8075011e059c036854d003a41dc01d915c811f01d403586d70155021e031806e803b01b48e3854d003a41dc04f8699024d01d607c806b00e201d48d4808700dd01d6002807903dd01ae0d2807100f201ac8d4816723aa0d0a035c071014603e4047406381464494055400d82020a841308ebc801301440678335254a01ac006800900c5011e75c80c91d8d0116070809880871254039883f0155009e87b80aa803f007c0228027032e00140cd819d008e035c070922300860ad435280748087353c07081610086488c88480b3012a02d2059c1491361010e20e82810e16010a023c001004e05fc02284bf246601cc023401f808a0264055801e808f011c25d916b269a17dc68a401f833a011404c819b2446101400f8074813348a488e847320aa027c29a80510c29025604c8d4c80eb442409980b31d7e0af46b6404380863f5c6e582a11f81009e03c802680d712e468f4027808a01d40358027092a1012013c0cb008a025420f92a5004d02560229223032e0674189807500d6066c0048495244611cc20e85f3278e455c61780c080eb01140cd805108e6107c20e8405001222742fb85f3033a025438e91570e860302035c0450002067406e819b244630ac617807522ae17fc2f9853522d6166c035889c819701140cd9223008e07ac8b585f32a7a01e49e3819d032e0c4c06081c9185d030609980c101950116002819b008900868d68020808b036c29d80d722fe1c2c02241019ad20a446b1400b801609941638d6281ff022c04440fd841606c200ec01d092a014429b80cf804e033c023916b0bee17cc2f5850481f701e423940f988f644d207bc0710355010e0218daf04c23eda065cfc500863fd2058c6dd1a3e01dc3be8005084e02c400a81668163006433a8d1f0161013602680ca81eb191c05540f381d2017c0488015084e01e404080c30a8a060c02dc08100b6030c240808b0f6e150a02fc015084e01e404080c3042e1512018c0790091006e03c8052802b01e4040805f0186000c018801b08ee150c6248ebb002a3a5a032c6d3017500c603c805f01e600c202fc05f000a03d40018e9680bf019400280f51d7a1ccc0408079000a03d40328fb9014a017c3978fbc81eb01040368e4c802703cc219801281e719d4078c0790dbe0182009c0790102030c03085430026189c36f913a8027020403c80c30a8603c43db808100f2030c2a18c490c92004c07887190dde19cc241800306260c441dd9246802701e4040815b018615140c980c70906004a063c627018d03c603c818301862c4a00dc0790035032e7568ebb04ca3b12034c65500d10076065801c81df0a5c00e4095812a0072017c02f0039007e00f801c81d7045400e40e9854e0072027c04f003903966aa801c81b3043c00e40d58b220072068d0f10039033e10d801c818f05e400e40c584e60072061c229003902fe942801c817b090c00e40bb90a6007205cc821003902d630c801c81570a7400e40a7a11a0072052d2b50039028eab0801c813f4ed400e4093a2320072046c8810039022e2f4801c8113429400e4083a0f20072040c5c1003901ee2ed801c80f3159c00e40738b860072038c56b003901ae2e2801c80c3179c00e405b8bc2007202bc5dd003901462d5801c809b013475c82751d55013614781d91d5100963858024809343cc00e4045808a01246dd82c31b95012616e82c71fad01167d28da304c23e5a021c291057a36ea016c01d0b861bfc14f829c804f4ecc00e401b80360072010d10f0039006600c80211401008e24380c48027004c6b38ebb04fe3ab200ec071003a04d2010c1530032282200bc0170ace008404090a48043005c2b390f3000a060c01081af26ea554c97b85ad01e6009c1dc89ae8043005c2b390f30306000c0d49091005a179a00bc021000a073400b828b032a008ca2481c480430014010403382660b9414c402ba27e069a014ca01133602e44e44027a60a0432012c5bb0796402c95f401d82260074010c0d90055007e2b58f1c80370e8c932885280330b2c16a8c16802b1cc475f401180223aaa009c06b00320aec75440119aca09fc75c400b9ac20a8475440078162001c6b082c31ad1001e1308eaf058e0142002c0050022004c26684950026170cab086dd0dae4ecc09484dc800b001402180070026002c0948015055e027a00ac0130bce0044010400b802a00cc009801f003600940958037023644048fd80290d4a009c008801f02aa015c00540298452060c0d786110112107a012c0130bce004400d8021827e073a00dc2af020204bc04980610049005600985e70dbe02ac33a400b944a2c1458e8af110aa2c6a003c0050086001c00980210035001e0028043008a004c2b580070016475c06d86130035002e02180130af2006a003c0130ad600a42d6800723ae443a003c01300521a942d6801f021206e42b5856708e63dc402280110016068c89e81d102520e241c683910eca195421f85c30af2) (q (ReplayFast.packedGroup 5 0x4400d8005007a000c00b803b0136537c027809d01264754328801c802f012403083fb0022006c0018017012602348ea80251f99005e04485890b0e01841fd83f70022006c0018031020e0a7c14980d1074a15348ea8029002d00c601880890022006c002800b2a2251e4011803501a2120487b808a806b006c033808900220014001803128f2002c011806107ee0fec2c48111014210d400ecfcd0c120072018c04900c20fdc008801b000a000c005906d03f2024402080230032005c029402f8036000c008867700ba52848ba4029801e1dc409e80f6804b002c01486a10c9e006c78a8011000600bc1ed82950e360a0438b924705b20094652402f8022002c43a40298022002c1528874804b18e40fd4023a3aa4084068401d9f9a09f47b2401b8022001401e801b0092007404480e50b0e162401b811b07fa10dc0d881af026e012c27c815f03221ef41a6401d803a0044024801b08e600da00ec11b0037006c008800503de00440058675050228a424181b1009603fa00dc01100160054237801b050205b200dc011000a07ba00ac00b0ce9004600580150cea002c00a805f002202ea00ac01d0046009400a84270035009601880f32269008e012837500461f4c1b9807907fa02fc2c1802f007200941ba81308047009401480ef060614240128375026600a4077802506e601e4011916d06ea23ec1fe83f524b203540758139016d00a6012807900460dd42a086a507fa0922012c079009201e401f801d80f203cca7240138052004c03e80ad1505004e014807d16dd004633a90b90c4e02e2005c011001603a40128ad3003a009400580e9009a2fd4023870b002602bc2d4805701da002c0748b91274e22243c982a90069015ea4d8046809b011c00580e9002602f453a8025801603a40238013017a4b0c0128891075a1fe4a048a30802300446a78085008f004400280d68027001400580e9047a004401e899b075a322c4dd400b8026002c030804700060332023c00b002600440268003008d013603082f5224a024a023c011001600dc0248472803b002c0244013801600740088013008e00dc0348166808f475436f80a88027004c00ec01d008e002c008804d229603f2026c11b00821084318828101cd011e00e8047000a01049f080a6808f002c00e811b01ea454a00ec00b009200442394017806e0d4c7e6401380160132008c08100f202940098011080a388c03c8017083a1edc0924013802201e407880370026014a008c071002200740d884330236120c02580c6803b01c40618061012200542138b130306019402d4013884e0052008c0710022030c61b40118006) (ReplayFast.packedGroup 4 0x800b0ea60014051800b00c201c400c8ece8003002c008800f00e2004c00280010006001c0cd8f19000e19d4a3c806f02ce19440104003801e01c400080a300290006001800f00e20044005807b0002005c00d8009001a066c021400d801600440078071000601ec000801700360024009800d004e4312006c00b0022003c038800300f6000400b801b001200ac0064009a44601148618f710a9a00241cb80588037005c007807b000a004c03880110016001c0cd8f190036059c24a80830ca24e0200dc00f00e2021c00bc011000a003c00180710016006400a800700ee3a648ea83530f4a3b1a003c675000d00560fe80f901f60032001c375001e1a94005800507fa01c4001801500663bd200ac6a50cea0054099807f21ad005633a8ff68027004400982ab0079004e00980a3000a014400a800f00e2004400582a507fa00b400f80d901a644b400b816700aa10fa00ac00f00e2005200bc05107b6003c00883b506ea4bc4152879700f61254169401385560a94005800f00e2006407180131bc5003e008800b00360014001803d00c20fdc1fd80d7009202242c380170032007415280e3020e003c0e98084803b006c0058011004600ba00bc0890b12012403083fb07ee)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31358 : (runProg 6 (evenMask 217) (s31358,get4 s31358 0) p31358).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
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
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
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
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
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
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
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
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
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
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1498 := (m.upC 28 1 [12, 60] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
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
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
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
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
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
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4041 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4145 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4361 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4425 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4545 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4685 := (m.poolC true [42, 61] [16] 0 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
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
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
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
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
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
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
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
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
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
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [12, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6237 := (m.poolC false [10, 17] [12] 0 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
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
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6345 := (m.poolC false [15, 63] [12] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [57, 58] [12] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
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
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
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
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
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
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 63] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h16 h42 h60 h62 h63 h64 h76 h80 h84 h88 h103 h104 h106 h124 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u24 := (R u88 Z1201 88)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have good : Claims4 f s31358 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3635,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z898,(R (R Z4874 u62 62) u126 126),Z898,Z898⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5756,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2513 113),Z6995,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R Z163 u12 12),Z3868,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1161,Z5161,Z1161,Z1161⟩,⟨(R Z1865 u104 104),Z6224,(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨(R u113 Z2708 113),(R (R Z7409 u16 16) u80 80),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u103 Z336 103),(R (R (R Z4306 u62 62) u84 84) u126 126),(R u103 Z336 103),(R u103 Z336 103)⟩,⟨Z1348,(R (R (R Z5338 u62 62) u84 84) u126 126),Z1348,Z1348⟩,⟨(R u109 Z2122 109),Z6548,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R (R Z2996 u106 106) u124 124),(R Z7500 u64 64),(R (R Z2996 u106 106) u124 124),(R (R Z2996 u106 106) u124 124)⟩⟩,⟨⟨(R u76 Z547 76),(R (R Z4704 u62 62) u126 126),(R u76 Z547 76),(R u76 Z547 76)⟩,⟨(R u29 Z1474 29),(R (R Z5519 u62 62) u126 126),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2313 109),Z6807,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3392,(R Z7731 u64 64),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3690,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z958,(R Z5075 u84 84),Z958,Z958⟩,⟨Z1761,Z5956,Z1761,Z1761⟩,⟨(R u49 Z2532 49),(R (R Z7071 u16 16) u80 80),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u65 Z232 65),Z4036,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1193,Z5209,Z1193,Z1193⟩,⟨Z1927,(R (R Z6326 u16 16) u80 80),Z1927,Z1927⟩,⟨(R Z2784 u126 126),(R (R Z7440 u16 16) u80 80),(R Z2784 u126 126),(R Z2784 u126 126)⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z4398,(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨Z1369,(R Z5369 u84 84),Z1369,Z1369⟩,⟨Z2198,(R Z6608 u104 104),Z2198,Z2198⟩,⟨(R u60 Z3054 60),(R Z7538 u64 64),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨(R u76 Z606 76),Z4771,(R u76 Z606 76),(R u76 Z606 76)⟩,⟨(R u93 Z1497 93),Z5587,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2331 45),Z6843,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3464,Z7755,Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3758,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1003,Z5098,Z1003,Z1003⟩,⟨Z1818,Z6008,Z1818,Z1818⟩,⟨(R u49 Z2588 49),(R (R Z7199 u16 16) u80 80),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z276,Z4154,Z276,Z276⟩,⟨(R u88 (R Z1252 u84 84) 88),Z5247,(R u88 (R Z1252 u84 84) 88),(R u88 (R Z1252 u84 84) 88)⟩,⟨Z1969,Z6368,Z1969,Z1969⟩,⟨Z2846,(R (R Z7459 u16 16) u80 80),Z2846,Z2846⟩⟩,⟨⟨Z455,Z4475,Z455,Z455⟩,⟨Z1400,(R (R (R Z5413 u62 62) u84 84) u126 126),Z1400,Z1400⟩,⟨Z2235,Z6704,Z2235,Z2235⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7587 u64 64),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z671,Z4802,Z671,Z671⟩,⟨(R Z1552 u126 126),Z5643,(R Z1552 u126 126),(R Z1552 u126 126)⟩,⟨(R u109 Z2409 109),Z6864,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3527,Z7785,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3816,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1095,Z5127,Z1095,Z1095⟩,⟨Z1834,Z6084,Z1834,Z1834⟩,⟨Z2644,(R (R (R Z7306 u16 16) u64 64) u80 80),Z2644,Z2644⟩⟩,⟨⟨Z296,Z4220,Z296,Z296⟩,⟨Z1309,Z5281,Z1309,Z1309⟩,⟨(R u103 Z2029 103),(R Z6448 u64 64),(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R Z2887 u104 104),(R (R Z7476 u16 16) u80 80),(R Z2887 u104 104),(R Z2887 u104 104)⟩⟩,⟨⟨Z512,Z4568,Z512,Z512⟩,⟨(R u60 Z1420 60),Z5455,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u60 (R u42 Z2256 42) 60),(R (R Z6783 u16 16) u80 80),(R u60 (R u42 Z2256 42) 60),(R u60 (R u42 Z2256 42) 60)⟩,⟨Z3319,Z7695,Z3319,Z3319⟩⟩,⟨⟨Z750,Z4844,Z750,Z750⟩,⟨(R u93 Z1591 93),Z5694,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R (R Z2483 u80 80) u104 104),(R (R Z6937 u16 16) u80 80),(R (R Z2483 u80 80) u104 104),(R (R Z2483 u80 80) u104 104)⟩,⟨Z3585,Z7820,Z3585,Z3585⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3644,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z907,(R (R Z4899 u62 62) u126 126),Z907,Z907⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5775,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2517 113),(R Z7010 u104 104),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R Z167 u12 12),Z3882,(R Z167 u12 12),(R Z167 u12 12)⟩,⟨(R Z1170 u24 24),Z5183,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨(R Z1869 u104 104),(R (R Z6296 u16 16) u80 80),(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨Z2750,(R (R (R Z7415 u16 16) u80 80) u104 104),Z2750,Z2750⟩⟩,⟨⟨Z343,Z4322,Z343,Z343⟩,⟨Z1352,(R Z5347 u84 84),Z1352,Z1352⟩,⟨(R u42 Z2151 42),Z6564,(R u42 Z2151 42),(R u42 Z2151 42)⟩,⟨(R u63 (R u60 Z3000 60) 63),Z7517,(R u63 (R u60 Z3000 60) 63),(R u63 (R u60 Z3000 60) 63)⟩⟩,⟨⟨Z554,Z4751,Z554,Z554⟩,⟨(R u93 Z1484 93),(R (R Z5530 u62 62) u126 126),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2317 109),Z6813,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3413,Z7735,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3708,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z979,(R Z5079 u84 84),Z979,Z979⟩,⟨Z1773,(R (R Z5972 u16 16) u80 80),Z1773,Z1773⟩,⟨(R u113 Z2552 113),(R (R Z7077 u16 16) u80 80),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z255,(R (R Z4044 u62 62) u126 126),Z255,Z255⟩,⟨(R u88 Z1231 88),Z5218,(R u88 Z1231 88),(R u88 Z1231 88)⟩,⟨Z1937,(R (R Z6334 u16 16) u80 80),Z1937,Z1937⟩,⟨(R u63 Z2796 63),(R (R Z7444 u16 16) u80 80),(R u63 Z2796 63),(R u63 Z2796 63)⟩⟩,⟨⟨(R u88 Z382 88),(R (R Z4416 u62 62) u126 126),(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1378,(R Z5377 u84 84),Z1378,Z1378⟩,⟨Z2210,Z6632,Z2210,Z2210⟩,⟨(R u60 Z3061 60),Z7550,(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨(R (R u76 Z613 76) u80 80),Z4780,(R (R u76 Z613 76) u80 80),(R (R u76 Z613 76) u80 80)⟩,⟨(R u29 Z1501 29),Z5599,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2338 45),Z6849,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3489,Z7759,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3762,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1010 u24 24),Z5106,(R Z1010 u24 24),(R Z1010 u24 24)⟩,⟨Z1822,Z6024,Z1822,Z1822⟩,⟨(R u113 Z2603 113),(R Z7249 u104 104),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z284,(R (R Z4183 u62 62) u126 126),Z284,Z284⟩,⟨(R u29 Z1260 29),(R (R Z5256 u62 62) u126 126),(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨(R Z1974 u104 104),Z6392,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R (R Z2865 u24 24) u64 64),(R (R (R Z7463 u16 16) u80 80) u104 104),(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩⟩,⟨⟨Z476,(R (R Z4507 u62 62) u126 126),Z476,Z476⟩,⟨Z1406,Z5432,Z1406,Z1406⟩,⟨Z2239,Z6724,Z2239,Z2239⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),Z7603,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨Z714,(R (R Z4811 u62 62) u126 126),Z714,Z714⟩,⟨(R u29 Z1556 29),Z5654,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u109 Z2421 109),Z6871,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3536,(R Z7798 u104 104),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3824,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1119 u24 24),Z5133,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1838,(R (R Z6112 u16 16) u80 80),Z1838,Z1838⟩,⟨(R u60 Z2648 60),(R Z7387 u64 64),(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨Z300,(R (R Z4247 u62 62) u126 126),Z300,Z300⟩,⟨Z1323,(R (R Z5305 u62 62) u126 126),Z1323,Z1323⟩,⟨Z2044,Z6510,Z2044,Z2044⟩,⟨(R u113 Z2927 113),(R (R Z7480 u16 16) u80 80),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R Z533 u12 12),Z4600,(R Z533 u12 12),(R Z533 u12 12)⟩,⟨(R u60 Z1428 60),Z5468,(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R u76 Z2277 76),(R (R Z6787 u16 16) u80 80),(R u76 Z2277 76),(R u76 Z2277 76)⟩,⟨Z3325,(R Z7707 u104 104),Z3325,Z3325⟩⟩,⟨⟨(R Z774 u80 80),Z4850,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R (R Z1627 u16 16) u24 24),(R (R Z5703 u62 62) u126 126),(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R (R Z2487 u80 80) u104 104),(R (R Z6941 u16 16) u80 80),(R (R Z2487 u80 80) u104 104),(R (R Z2487 u80 80) u104 104)⟩,⟨Z3595,Z7830,Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3651,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z930 u84 84),Z5062,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1712,(R (R Z5784 u62 62) u126 126),Z1712,Z1712⟩,⟨(R u49 Z2523 49),Z7017,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u76 Z182 76),Z3886,(R u76 Z182 76),(R u76 Z182 76)⟩,⟨(R u88 Z1175 88),(R Z5194 u84 84),(R u88 Z1175 88),(R u88 Z1175 88)⟩,⟨(R u45 Z1880 45),(R (R Z6310 u16 16) u80 80),(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨Z2763,(R (R Z7419 u16 16) u80 80),Z2763,Z2763⟩⟩,⟨⟨Z347,Z4336,Z347,Z347⟩,⟨Z1356,(R Z5353 u84 84),Z1356,Z1356⟩,⟨(R u42 Z2158 42),Z6576,(R u42 Z2158 42),(R u42 Z2158 42)⟩,⟨(R u63 Z3011 63),Z7522,(R u63 Z3011 63),(R u63 Z3011 63)⟩⟩,⟨⟨Z564,Z4757,Z564,Z564⟩,⟨(R u93 Z1488 93),(R (R Z5540 u62 62) u126 126),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2321 109),Z6833,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3451,(R Z7742 u104 104),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3719,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z986 u84 84),(R (R (R Z5086 u62 62) u84 84) u126 126),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1789,Z5980,Z1789,Z1789⟩,⟨(R u113 Z2556 113),Z7096,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z263,(R Z4126 u84 84),Z263,Z263⟩,⟨(R u88 Z1241 88),Z5229,(R u88 Z1241 88),(R u88 Z1241 88)⟩,⟨Z1946,(R (R Z6342 u16 16) u80 80),Z1946,Z1946⟩,⟨(R u103 Z2816 103),(R (R Z7448 u16 16) u80 80),(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨(R u1 Z408 1),Z4431,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1383,(R Z5385 u84 84),Z1383,Z1383⟩,⟨Z2215,Z6656,Z2215,Z2215⟩,⟨(R u60 Z3068 60),(R Z7556 u64 64),(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩,⟨⟨(R (R u76 Z617 76) u80 80),(R Z4788 u84 84),(R (R u76 Z617 76) u80 80),(R (R u76 Z617 76) u80 80)⟩,⟨(R u29 Z1506 29),(R (R Z5606 u62 62) u126 126),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R (R Z2381 u106 106) u126 126),(R Z6855 u64 64),(R (R Z2381 u106 106) u126 126),(R (R Z2381 u106 106) u126 126)⟩,⟨Z3498,(R Z7769 u104 104),Z3498,Z3498⟩⟩⟩,⟨⟨⟨Z88,Z3767,Z88,Z88⟩,⟨Z1042,Z5115,Z1042,Z1042⟩,⟨Z1826,(R (R Z6042 u16 16) u80 80),Z1826,Z1826⟩,⟨(R u113 Z2613 113),(R (R Z7293 u16 16) u80 80),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z288,Z4198,Z288,Z288⟩,⟨(R u93 Z1281 93),Z5264,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u103 Z2016 103),Z6412,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u88 Z2870 88),(R (R Z7468 u16 16) u80 80),(R u88 Z2870 88),(R u88 Z2870 88)⟩⟩,⟨⟨(R u76 Z486 76),Z4532,(R u76 Z486 76),(R u76 Z486 76)⟩,⟨Z1410,Z5438,Z1410,Z1410⟩,⟨(R u42 Z2243 42),Z6742,(R u42 Z2243 42),(R u42 Z2243 42)⟩,⟨(R (R (R Z3311 u124 124) u126 126) u127 127),Z7612,(R (R (R Z3311 u124 124) u126 126) u127 127),(R (R (R Z3311 u124 124) u126 126) u127 127)⟩⟩,⟨⟨(R Z720 u80 80),Z4826,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u63 (R u29 Z1566 29) 63),Z5663,(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R Z2457 u16 16),(R Z6882 u64 64),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3559,(R Z7803 u104 104),Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3829,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u88 Z1132 88),Z5143,(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨Z1848,Z6148,Z1848,Z1848⟩,⟨(R Z2677 u84 84),(R (R Z7401 u16 16) u80 80),(R Z2677 u84 84),(R Z2677 u84 84)⟩⟩,⟨⟨Z317,(R Z4262 u84 84),Z317,Z317⟩,⟨Z1335,(R Z5316 u84 84),Z1335,Z1335⟩,⟨Z2048,Z6528,Z2048,Z2048⟩,⟨(R u113 Z2939 113),(R (R (R Z7485 u16 16) u64 64) u80 80),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R Z537 u12 12),(R (R Z4615 u62 62) u126 126),(R Z537 u12 12),(R Z537 u12 12)⟩,⟨(R u76 Z1442 76),Z5495,(R u76 Z1442 76),(R u76 Z1442 76)⟩,⟨(R u45 Z2298 45),(R (R (R Z6792 u16 16) u64 64) u80 80),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3339,Z7712,Z3339,Z3339⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z4857 u62 62) u126 126),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R Z5715 u62 62) u126 126),(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨(R u49 Z2505 49),Z6948,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3615,(R Z7836 u64 64),Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3672,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z934,Z5069,Z934,Z934⟩,⟨Z1751,(R (R Z5855 u62 62) u126 126),Z1751,Z1751⟩,⟨(R u49 Z2528 49),(R Z7035 u64 64),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u1 Z195 1),Z4012,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u88 Z1180 88),(R Z5198 u84 84),(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨(R u109 (R u103 Z1911 103) 109),(R (R (R Z6318 u16 16) u80 80) u104 104),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2776,(R (R (R Z7436 u16 16) u80 80) u104 104),Z2776,Z2776⟩⟩,⟨⟨Z360,(R (R Z4364 u62 62) u126 126),Z360,Z360⟩,⟨Z1360,(R (R (R Z5361 u62 62) u84 84) u126 126),Z1360,Z1360⟩,⟨Z2189,Z6588,Z2189,Z2189⟩,⟨(R (R Z3047 u124 124) u127 127),Z7532,(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨(R u76 Z599 76),Z4764,(R u76 Z599 76),(R u76 Z599 76)⟩,⟨(R u93 Z1492 93),(R (R Z5575 u62 62) u126 126),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2326 109),Z6839,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3456,(R (R Z7747 u64 64) u104 104),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3737,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z993,Z5091,Z993,Z993⟩,⟨(R u103 Z1808 103),Z5996,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u49 Z2578 49),Z7170,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z267,Z4143,Z267,Z267⟩,⟨(R u88 (R Z1248 u84 84) 88),Z5238,(R u88 (R Z1248 u84 84) 88),(R u88 (R Z1248 u84 84) 88)⟩,⟨Z1956,(R (R (R Z6348 u16 16) u64 64) u80 80),Z1956,Z1956⟩,⟨(R Z2835 u127 127),(R (R (R Z7453 u16 16) u80 80) u104 104),(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4463 u62 62) u126 126),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1391,(R Z5404 u84 84),Z1391,Z1391⟩,⟨Z2223,Z6676,Z2223,Z2223⟩,⟨(R (R u60 Z3075 60) u64 64),(R Z7566 u64 64),(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z4794 u84 84),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1529 93),Z5620,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u45 Z2386 45),(R Z6860 u104 104),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3506,Z7776,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3799,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u93 Z1082 93),Z5121,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1830,Z6064,Z1830,Z1830⟩,⟨(R u113 Z2617 113),(R (R Z7300 u16 16) u80 80),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z292,Z4208,Z292,Z292⟩,⟨(R u93 Z1293 93),Z5272,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R (R u103 Z2025 103) u104 104),Z6432,(R (R u103 Z2025 103) u104 104),(R (R u103 Z2025 103) u104 104)⟩,⟨Z2877,(R (R Z7472 u16 16) u80 80),Z2877,Z2877⟩⟩,⟨⟨(R u76 Z497 76),(R (R Z4547 u62 62) u126 126),(R u76 Z497 76),(R u76 Z497 76)⟩,⟨Z1414,Z5444,Z1414,Z1414⟩,⟨(R u60 Z2248 60),Z6758,(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨(R (R Z3315 u124 124) u127 127),(R Z7622 u64 64),(R (R Z3315 u124 124) u127 127),(R (R Z3315 u124 124) u127 127)⟩⟩,⟨⟨(R Z745 u16 16),Z4833,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u93 Z1580 93),Z5674,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R (R Z2461 u16 16) u64 64),(R (R Z6932 u16 16) u80 80),(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,⟨Z3574,(R (R Z7807 u64 64) u104 104),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3861,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u88 Z1137 88),Z5153,(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨Z1858,Z6192,Z1858,Z1858⟩,⟨Z2681,(R (R Z7405 u16 16) u80 80),Z2681,Z2681⟩⟩,⟨⟨Z331,(R Z4276 u84 84),Z331,Z331⟩,⟨Z1343,(R Z5329 u84 84),Z1343,Z1343⟩,⟨(R Z2053 u39 39),(R Z6538 u104 104),(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨(R u60 (R u42 Z2962 42) 60),Z7490,(R u60 (R u42 Z2962 42) 60),(R u60 (R u42 Z2962 42) 60)⟩⟩,⟨⟨(R u76 Z543 76),(R (R Z4687 u62 62) u126 126),(R u76 Z543 76),(R u76 Z543 76)⟩,⟨(R u29 Z1468 29),(R (R Z5504 u62 62) u126 126),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2303 45),Z6800,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3359,Z7720,Z3359,Z3359⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4864,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u88 Z1643 88),Z5739,(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨(R u113 Z2509 113),Z6982,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3619,(R Z7842 u64 64),Z3619,Z3619⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3639,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z900,Z4889,Z900,Z900⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5757,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2514 113),(R Z7000 u64 64),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z164,Z3875,Z164,Z164⟩,⟨Z1164,(R (R Z5163 u62 62) u126 126),Z1164,Z1164⟩,⟨(R Z1866 u104 104),(R Z6232 u64 64),(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R u113 Z2719 113),(R (R (R Z7410 u16 16) u64 64) u80 80),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z340,(R (R (R Z4308 u62 62) u84 84) u126 126),Z340,Z340⟩,⟨Z1349,(R Z5340 u84 84),Z1349,Z1349⟩,⟨(R u109 Z2128 109),Z6552,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R (R Z2997 u106 106) u126 126),Z7513,(R (R Z2997 u106 106) u126 126),(R (R Z2997 u106 106) u126 126)⟩⟩,⟨⟨(R u76 Z548 76),(R (R Z4714 u62 62) u126 126),(R u76 Z548 76),(R u76 Z548 76)⟩,⟨(R u29 Z1475 29),Z5521,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u109 Z2314 109),(R Z6810 u104 104),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3395,(R Z7732 u64 64),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3691,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z959,(R Z5076 u84 84),Z959,Z959⟩,⟨(R Z1762 u106 106),Z5960,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u113 Z2549 113),(R (R Z7073 u16 16) u80 80),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z4041 u62 62) u126 126),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1200,Z5211,Z1200,Z1200⟩,⟨Z1934,(R (R Z6328 u16 16) u80 80),Z1934,Z1934⟩,⟨(R Z2785 u126 126),(R (R Z7441 u16 16) u80 80),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z4402,(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨Z1370,(R (R (R Z5371 u62 62) u84 84) u126 126),Z1370,Z1370⟩,⟨Z2199,(R Z6612 u104 104),Z2199,Z2199⟩,⟨(R u60 Z3055 60),Z7546,(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨(R u76 Z607 76),Z4773,(R u76 Z607 76),(R u76 Z607 76)⟩,⟨(R u93 Z1498 93),Z5593,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 Z2333 45),Z6846,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3465,Z7756,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3759,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1004,(R (R Z5100 u62 62) u126 126),Z1004,Z1004⟩,⟨Z1819,Z6012,Z1819,Z1819⟩,⟨(R u49 Z2590 49),(R (R Z7200 u16 16) u80 80),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z277,Z4167,Z277,Z277⟩,⟨(R u88 (R Z1253 u84 84) 88),Z5248,(R u88 (R Z1253 u84 84) 88),(R u88 (R Z1253 u84 84) 88)⟩,⟨(R Z1971 u104 104),Z6378,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z2852,(R (R (R Z7460 u16 16) u64 64) u80 80),Z2852,Z2852⟩⟩,⟨⟨Z459,Z4491,Z459,Z459⟩,⟨Z1401,Z5422,Z1401,Z1401⟩,⟨Z2236,(R Z6708 u64 64),Z2236,Z2236⟩,⟨(R u63 Z3229 63),(R Z7589 u104 104),(R u63 Z3229 63),(R u63 Z3229 63)⟩⟩,⟨⟨(R Z694 u16 16),Z4803,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1553,(R (R Z5645 u62 62) u126 126),Z1553,Z1553⟩,⟨(R u109 (R u103 Z2410 103) 109),(R Z6868 u64 64),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨Z3528,(R Z7786 u64 64),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3818,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1114,Z5128,Z1114,Z1114⟩,⟨Z1835,Z6092,Z1835,Z1835⟩,⟨(R u60 Z2645 60),Z7309,(R u60 Z2645 60),(R u60 Z2645 60)⟩⟩,⟨⟨Z297,Z4231,Z297,Z297⟩,⟨Z1315,(R (R Z5283 u62 62) u126 126),Z1315,Z1315⟩,⟨Z2041,Z6496,Z2041,Z2041⟩,⟨Z2893,(R (R Z7477 u16 16) u80 80),Z2893,Z2893⟩⟩,⟨⟨Z524,(R (R Z4582 u62 62) u126 126),Z524,Z524⟩,⟨(R u60 Z1422 60),Z5458,(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨(R u60 Z2259 60),(R (R Z6784 u16 16) u80 80),(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨Z3320,Z7703,Z3320,Z3320⟩⟩,⟨⟨(R Z771 u80 80),Z4845,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u93 Z1593 93),(R (R Z5696 u62 62) u126 126),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R Z2484 u80 80),(R (R (R Z6938 u16 16) u80 80) u104 104),(R Z2484 u80 80),(R Z2484 u80 80)⟩,⟨Z3589,Z7821,Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3645,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z908,(R Z5057 u84 84),Z908,Z908⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5777 u62 62) u126 126),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2518 113),(R Z7011 u104 104),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u76 Z172 76),Z3883,(R u76 Z172 76),(R u76 Z172 76)⟩,⟨(R Z1171 u24 24),(R (R Z5185 u62 62) u126 126),(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨(R Z1870 u104 104),(R (R Z6298 u16 16) u80 80),(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨Z2753,(R (R Z7416 u16 16) u80 80),Z2753,Z2753⟩⟩,⟨⟨(R u103 Z344 103),Z4326,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1353,(R Z5348 u84 84),Z1353,Z1353⟩,⟨(R u42 Z2152 42),(R Z6568 u64 64),(R u42 Z2152 42),(R u42 Z2152 42)⟩,⟨(R u63 (R u60 Z3005 60) 63),Z7519,(R u63 (R u60 Z3005 60) 63),(R u63 (R u60 Z3005 60) 63)⟩⟩,⟨⟨Z555,(R Z4752 u84 84),Z555,Z555⟩,⟨(R u93 Z1485 93),Z5533,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2318 109),Z6815,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3422,Z7736,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3710,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z983 u84 84),(R Z5082 u84 84),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1774,Z5974,Z1774,Z1774⟩,⟨(R u113 Z2553 113),(R (R Z7080 u16 16) u80 80),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z256,Z4122,Z256,Z256⟩,⟨(R u88 Z1235 88),(R (R Z5220 u62 62) u126 126),(R u88 Z1235 88),(R u88 Z1235 88)⟩,⟨Z1940,(R (R Z6336 u16 16) u80 80),Z1940,Z1940⟩,⟨(R u63 Z2802 63),(R (R (R Z7445 u16 16) u80 80) u104 104),(R u63 Z2802 63),(R u63 Z2802 63)⟩⟩,⟨⟨(R u88 Z385 88),Z4422,(R u88 Z385 88),(R u88 Z385 88)⟩,⟨Z1380,(R Z5378 u84 84),Z1380,Z1380⟩,⟨Z2211,Z6636,Z2211,Z2211⟩,⟨(R u60 Z3062 60),(R Z7551 u64 64),(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨(R (R u76 Z614 76) u80 80),(R (R Z4782 u62 62) u126 126),(R (R u76 Z614 76) u80 80),(R (R u76 Z614 76) u80 80)⟩,⟨(R u29 Z1502 29),Z5602,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2357 109),Z6850,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3491,Z7760,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3763,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1011 u24 24),Z5109,(R Z1011 u24 24),(R Z1011 u24 24)⟩,⟨Z1823,(R Z6028 u64 64),Z1823,Z1823⟩,⟨(R u113 Z2604 113),Z7251,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z285,(R (R Z4184 u62 62) u126 126),Z285,Z285⟩,⟨(R u29 Z1261 29),Z5258,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z1975,Z6396,Z1975,Z1975⟩,⟨(R (R Z2866 u24 24) u64 64),(R (R (R Z7465 u16 16) u80 80) u104 104),(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩⟩,⟨⟨(R u42 Z477 42),Z4516,(R u42 Z477 42),(R u42 Z477 42)⟩,⟨Z1407,Z5433,Z1407,Z1407⟩,⟨Z2240,Z6725,Z2240,Z2240⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),(R Z7606 u104 104),(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨Z715,Z4821,Z715,Z715⟩,⟨(R u63 (R u29 Z1557 29) 63),Z5657,(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R u109 (R u103 Z2423 103) 109),Z6872,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨Z3540,(R Z7800 u104 104),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3825,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u88 Z1122 88),(R (R Z5136 u62 62) u126 126),(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨Z1843,Z6120,Z1843,Z1843⟩,⟨Z2651,Z7395,Z2651,Z2651⟩⟩,⟨⟨Z302,(R (R Z4248 u62 62) u126 126),Z302,Z302⟩,⟨Z1327,(R (R Z5308 u62 62) u126 126),Z1327,Z1327⟩,⟨Z2045,Z6512,Z2045,Z2045⟩,⟨(R u113 Z2928 113),(R (R Z7481 u16 16) u80 80),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z534 u12 12),Z4607,(R Z534 u12 12),(R Z534 u12 12)⟩,⟨(R u60 Z1431 60),(R (R Z5471 u62 62) u126 126),(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨(R u76 Z2286 76),(R (R Z6788 u16 16) u80 80),(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨Z3333,(R Z7709 u104 104),Z3333,Z3333⟩⟩,⟨⟨Z776,Z4853,Z776,Z776⟩,⟨(R (R Z1628 u24 24) u64 64),Z5708,(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u49 Z2490 49),(R (R Z6942 u16 16) u80 80),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3596,(R Z7831 u64 64),Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3656,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z931 u84 84),Z5064,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R u42 Z1723 42),(R (R Z5805 u62 62) u126 126),(R u42 Z1723 42),(R u42 Z1723 42)⟩,⟨(R u49 Z2524 49),Z7022,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u76 Z185 76),Z3984,(R u76 Z185 76),(R u76 Z185 76)⟩,⟨(R u88 Z1177 88),(R Z5195 u84 84),(R u88 Z1177 88),(R u88 Z1177 88)⟩,⟨(R Z1894 u39 39),(R (R Z6312 u16 16) u80 80),(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨Z2764,(R (R Z7421 u16 16) u80 80),Z2764,Z2764⟩⟩,⟨⟨Z353,(R (R Z4361 u62 62) u126 126),Z353,Z353⟩,⟨Z1357,(R Z5354 u84 84),Z1357,Z1357⟩,⟨(R u42 Z2159 42),Z6578,(R u42 Z2159 42),(R u42 Z2159 42)⟩,⟨(R u63 Z3012 63),Z7524,(R u63 Z3012 63),(R u63 Z3012 63)⟩⟩,⟨⟨(R u76 Z593 76),Z4758,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u93 Z1489 93),Z5545,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2322 109),Z6834,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3452,(R Z7743 u104 104),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3722,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z988,Z5088,Z988,Z988⟩,⟨(R u103 Z1796 103),Z5986,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u113 Z2557 113),(R Z7099 u104 104),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z264,Z4134,Z264,Z264⟩,⟨(R u88 Z1242 88),Z5231,(R u88 Z1242 88),(R u88 Z1242 88)⟩,⟨Z1947,(R (R Z6344 u16 16) u80 80),Z1947,Z1947⟩,⟨(R u103 Z2819 103),(R (R Z7450 u16 16) u80 80),(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨(R u1 Z420 1),Z4434,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1384,(R Z5386 u84 84),Z1384,Z1384⟩,⟨Z2217,Z6660,Z2217,Z2217⟩,⟨(R u60 Z3072 60),(R Z7560 u64 64),(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z4789 u84 84),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1508 29),Z5612,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨Z2382,(R Z6856 u104 104),Z2382,Z2382⟩,⟨Z3500,(R Z7770 u104 104),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3773,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u29 Z1044 29),Z5116,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1827,(R (R Z6044 u16 16) u80 80),Z1827,Z1827⟩,⟨(R u113 Z2614 113),(R (R Z7294 u16 16) u80 80),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z289,Z4200,Z289,Z289⟩,⟨(R u93 Z1286 93),(R (R Z5266 u62 62) u126 126),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u103 Z2021 103),Z6424,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨Z2871,(R (R Z7469 u16 16) u80 80),Z2871,Z2871⟩⟩,⟨⟨(R u76 Z488 76),Z4535,(R u76 Z488 76),(R u76 Z488 76)⟩,⟨Z1411,Z5439,Z1411,Z1411⟩,⟨(R u42 Z2244 42),Z6754,(R u42 Z2244 42),(R u42 Z2244 42)⟩,⟨(R (R (R Z3312 u124 124) u126 126) u127 127),(R Z7617 u64 64),(R (R (R Z3312 u124 124) u126 126) u127 127),(R (R (R Z3312 u124 124) u126 126) u127 127)⟩⟩,⟨⟨(R Z721 u80 80),Z4827,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u29 Z1567 29),Z5666,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z6883 u64 64),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3566,(R Z7804 u104 104),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3830,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u88 Z1133 88),Z5144,(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨Z1852,Z6152,Z1852,Z1852⟩,⟨(R (R Z2678 u84 84) u124 124),(R (R Z7402 u16 16) u80 80),(R (R Z2678 u84 84) u124 124),(R (R Z2678 u84 84) u124 124)⟩⟩,⟨⟨(R Z323 u39 39),(R Z4266 u84 84),(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1337,(R Z5318 u84 84),Z1337,Z1337⟩,⟨Z2049,(R Z6532 u64 64),Z2049,Z2049⟩,⟨Z2946,(R (R Z7486 u16 16) u80 80),Z2946,Z2946⟩⟩,⟨⟨(R u76 Z539 76),(R (R Z4616 u62 62) u126 126),(R u76 Z539 76),(R u76 Z539 76)⟩,⟨(R u76 Z1445 76),(R (R Z5497 u62 62) u126 126),(R u76 Z1445 76),(R u76 Z1445 76)⟩,⟨(R u45 Z2299 45),Z6793,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3351,Z7715,Z3351,Z3351⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4859,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),Z5719,(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2506 113),Z6949,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3616,(R Z7839 u64 64),Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3675,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z936,(R (R Z5071 u62 62) u126 126),Z936,Z936⟩,⟨Z1754,(R (R Z5858 u62 62) u126 126),Z1754,Z1754⟩,⟨(R u49 Z2529 49),(R (R Z7053 u16 16) u80 80),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u65 Z221 65),Z4013,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u88 Z1181 88),(R Z5203 u84 84),(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨(R u109 (R u103 Z1912 103) 109),(R (R (R Z6320 u16 16) u80 80) u104 104),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R Z2781 u126 126),(R (R Z7437 u16 16) u80 80),(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨Z366,Z4374,Z366,Z366⟩,⟨Z1362,(R Z5364 u84 84),Z1362,Z1362⟩,⟨Z2191,Z6592,Z2191,Z2191⟩,⟨(R (R Z3048 u124 124) u127 127),Z7533,(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩,⟨⟨(R u76 Z600 76),(R (R Z4766 u62 62) u126 126),(R u76 Z600 76),(R u76 Z600 76)⟩,⟨(R u93 Z1493 93),Z5577,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2328 109),(R Z6840 u104 104),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3458,Z7748,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3739,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z997,Z5093,Z997,Z997⟩,⟨(R u103 Z1809 103),(R Z6000 u104 104),(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u49 Z2579 49),(R (R Z7188 u16 16) u80 80),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z269,Z4145,Z269,Z269⟩,⟨(R u88 (R Z1249 u84 84) 88),Z5242,(R u88 (R Z1249 u84 84) 88),(R u88 (R Z1249 u84 84) 88)⟩,⟨Z1957,Z6352,Z1957,Z1957⟩,⟨Z2840,(R (R Z7454 u16 16) u80 80),Z2840,Z2840⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4464 u62 62) u126 126),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1394,(R (R (R Z5406 u62 62) u84 84) u126 126),Z1394,Z1394⟩,⟨Z2224,Z6680,Z2224,Z2224⟩,⟨(R (R u60 Z3077 60) u64 64),(R Z7580 u104 104),(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R (R Z4797 u62 62) u84 84) u126 126),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1531 93),(R (R Z5623 u62 62) u126 126),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u63 (R u45 Z2394 45) 63),(R Z6861 u104 104),(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩,⟨Z3508,Z7777,Z3508,Z3508⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3800,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u93 Z1083 93),Z5122,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1831,Z6068,Z1831,Z1831⟩,⟨Z2628,(R (R Z7301 u16 16) u80 80),Z2628,Z2628⟩⟩,⟨⟨Z293,Z4212,Z293,Z293⟩,⟨(R u93 Z1299 93),(R (R Z5275 u62 62) u126 126),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R (R u103 Z2026 103) u104 104),Z6436,(R (R u103 Z2026 103) u104 104),(R (R u103 Z2026 103) u104 104)⟩,⟨(R u88 Z2879 88),(R (R (R Z7473 u16 16) u64 64) u80 80),(R u88 Z2879 88),(R u88 Z2879 88)⟩⟩,⟨⟨(R u76 Z499 76),Z4555,(R u76 Z499 76),(R u76 Z499 76)⟩,⟨Z1415,Z5448,Z1415,Z1415⟩,⟨(R u60 Z2250 60),(R (R Z6779 u16 16) u80 80),(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨(R (R Z3316 u124 124) u126 126),Z7630,(R (R Z3316 u124 124) u126 126),(R (R Z3316 u124 124) u126 126)⟩⟩,⟨⟨(R Z746 u16 16),Z4834,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u93 Z1581 93),Z5675,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2467,(R (R Z6933 u16 16) u80 80),Z2467,Z2467⟩,⟨Z3575,(R Z7809 u104 104),Z3575,Z3575⟩⟩⟩,⟨⟨⟨Z139,Z3863,Z139,Z139⟩,⟨Z1140,(R (R Z5155 u62 62) u126 126),Z1140,Z1140⟩,⟨Z1859,(R Z6204 u104 104),Z1859,Z1859⟩,⟨(R u49 Z2682 49),(R (R Z7406 u16 16) u80 80),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u103 Z333 103),(R Z4278 u84 84),(R u103 Z333 103),(R u103 Z333 103)⟩,⟨Z1344,(R Z5330 u84 84),Z1344,Z1344⟩,⟨Z2056,(R Z6540 u104 104),Z2056,Z2056⟩,⟨(R (R (R Z2993 u106 106) u124 124) u126 126),Z7494,(R (R (R Z2993 u106 106) u124 124) u126 126),(R (R (R Z2993 u106 106) u124 124) u126 126)⟩⟩,⟨⟨(R u76 Z544 76),(R (R Z4701 u62 62) u126 126),(R u76 Z544 76),(R u76 Z544 76)⟩,⟨(R u29 Z1469 29),Z5510,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u45 Z2305 45),Z6801,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3373,Z7721,Z3373,Z3373⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z4866 u62 62) u126 126),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u88 Z1647 88),(R (R Z5741 u62 62) u126 126),(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R u113 Z2510 113),Z6987,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3620,Z7849,Z3620,Z3620⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3641,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z901,(R (R Z4892 u62 62) u126 126),Z901,Z901⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5759 u62 62) u126 126),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2515 113),Z7003,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R Z165 u12 12),Z3880,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z1167,Z5179,Z1167,Z1167⟩,⟨(R Z1867 u104 104),(R (R Z6236 u16 16) u80 80),(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨Z2731,(R (R Z7412 u16 16) u80 80),Z2731,Z2731⟩⟩,⟨⟨(R u103 Z341 103),Z4314,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1350,(R Z5341 u84 84),Z1350,Z1350⟩,⟨(R Z2133 u106 106),Z6556,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R (R (R Z2998 u106 106) u124 124) u126 126),Z7515,(R (R (R Z2998 u106 106) u124 124) u126 126),(R (R (R Z2998 u106 106) u124 124) u126 126)⟩⟩,⟨⟨Z550,(R (R Z4715 u62 62) u126 126),Z550,Z550⟩,⟨(R u29 Z1477 29),Z5526,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2315 109),Z6811,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3399,(R Z7733 u104 104),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3696,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z960,(R Z5077 u84 84),Z960,Z960⟩,⟨(R Z1763 u106 106),Z5968,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u113 Z2550 113),(R (R (R Z7074 u16 16) u80 80) u104 104),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z244,(R (R Z4042 u62 62) u126 126),Z244,Z244⟩,⟨(R u88 Z1229 88),Z5213,(R u88 Z1229 88),(R u88 Z1229 88)⟩,⟨Z1935,(R (R Z6330 u16 16) u80 80),Z1935,Z1935⟩,⟨(R Z2786 u126 126),(R (R Z7442 u16 16) u80 80),(R Z2786 u126 126),(R Z2786 u126 126)⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),(R (R Z4414 u62 62) u126 126),(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨Z1375,(R Z5373 u84 84),Z1375,Z1375⟩,⟨Z2205,(R Z6620 u104 104),Z2205,Z2205⟩,⟨(R u60 Z3056 60),Z7548,(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨(R u76 Z611 76),Z4775,(R u76 Z611 76),(R u76 Z611 76)⟩,⟨(R u93 Z1499 93),Z5594,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 (R u42 Z2334 42) 45),(R Z6847 u64 64),(R u45 (R u42 Z2334 42) 45),(R u45 (R u42 Z2334 42) 45)⟩,⟨Z3467,Z7757,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3760,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1005,Z5103,Z1005,Z1005⟩,⟨Z1820,Z6016,Z1820,Z1820⟩,⟨(R u49 Z2591 49),(R (R (R Z7201 u16 16) u64 64) u80 80),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z281,Z4171,Z281,Z281⟩,⟨Z1254,Z5253,Z1254,Z1254⟩,⟨(R Z1972 u104 104),Z6384,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R (R Z2862 u24 24) u64 64),(R (R (R Z7461 u16 16) u80 80) u104 104),(R (R Z2862 u24 24) u64 64),(R (R Z2862 u24 24) u64 64)⟩⟩,⟨⟨Z465,Z4492,Z465,Z465⟩,⟨Z1403,Z5426,Z1403,Z1403⟩,⟨Z2237,(R Z6712 u64 64),Z2237,Z2237⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),Z7591,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R Z695 u16 16),Z4804,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u29 Z1554 29),(R (R Z5648 u62 62) u126 126),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2412 109),Z6869,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3531,Z7794,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3820,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1116 u24 24),Z5129,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1836,Z6096,Z1836,Z1836⟩,⟨(R u60 Z2646 60),Z7314,(R u60 Z2646 60),(R u60 Z2646 60)⟩⟩,⟨⟨Z298,Z4232,Z298,Z298⟩,⟨Z1321,Z5299,Z1321,Z1321⟩,⟨Z2042,(R Z6504 u104 104),Z2042,Z2042⟩,⟨(R u49 Z2908 49),(R (R (R Z7478 u16 16) u64 64) u80 80),(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨Z525,(R (R Z4583 u62 62) u126 126),Z525,Z525⟩,⟨Z1424,Z5459,Z1424,Z1424⟩,⟨Z2273,(R (R (R Z6785 u16 16) u80 80) u104 104),Z2273,Z2273⟩,⟨Z3321,(R Z7705 u104 104),Z3321,Z3321⟩⟩,⟨⟨(R Z772 u80 80),(R (R Z4847 u62 62) u126 126),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R Z1604 u127 127),Z5698,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R (R Z2485 u80 80) u104 104),(R (R Z6939 u16 16) u80 80),(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩,⟨Z3591,(R Z7822 u64 64),Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3647,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z926,Z5058,Z926,Z926⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5779,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2519 113),(R (R Z7015 u64 64) u104 104),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u76 Z176 76),Z3884,(R u76 Z176 76),(R u76 Z176 76)⟩,⟨(R Z1172 u24 24),(R (R Z5188 u62 62) u126 126),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1871,(R (R Z6300 u16 16) u80 80),Z1871,Z1871⟩,⟨(R Z2755 u62 62),(R (R Z7417 u16 16) u80 80),(R Z2755 u62 62),(R Z2755 u62 62)⟩⟩,⟨⟨(R u103 Z345 103),Z4332,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1354,(R (R (R Z5350 u62 62) u84 84) u126 126),Z1354,Z1354⟩,⟨(R u42 Z2156 42),(R Z6570 u104 104),(R u42 Z2156 42),(R u42 Z2156 42)⟩,⟨(R u63 (R u60 Z3006 60) 63),Z7520,(R u63 (R u60 Z3006 60) 63),(R u63 (R u60 Z3006 60) 63)⟩⟩,⟨⟨Z556,Z4754,Z556,Z556⟩,⟨(R u93 Z1486 93),Z5536,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2319 109),(R Z6817 u64 64),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3424,(R Z7740 u64 64),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3715,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z984 u84 84),(R Z5083 u84 84),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R Z1787 u39 39),Z5976,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u113 Z2554 113),(R (R (R Z7081 u16 16) u64 64) u80 80),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z261,Z4123,Z261,Z261⟩,⟨(R u88 Z1236 88),Z5224,(R u88 Z1236 88),(R u88 Z1236 88)⟩,⟨Z1943,(R (R Z6340 u16 16) u80 80),Z1943,Z1943⟩,⟨(R u63 Z2805 63),(R (R Z7446 u16 16) u80 80),(R u63 Z2805 63),(R u63 Z2805 63)⟩⟩,⟨⟨(R u88 Z391 88),Z4425,(R u88 Z391 88),(R u88 Z391 88)⟩,⟨Z1381,(R (R (R Z5380 u62 62) u84 84) u126 126),Z1381,Z1381⟩,⟨Z2212,Z6644,Z2212,Z2212⟩,⟨(R u60 Z3066 60),Z7552,(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨(R u76 Z615 76),(R Z4784 u84 84),(R u76 Z615 76),(R u76 Z615 76)⟩,⟨(R u29 Z1503 29),Z5603,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2359 109),Z6851,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3493,Z7763,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3764,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1014 u24 24),Z5110,(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨Z1824,Z6032,Z1824,Z1824⟩,⟨(R u113 Z2605 113),(R Z7257 u104 104),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z286,(R Z4190 u84 84),Z286,Z286⟩,⟨(R u29 Z1267 29),Z5259,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R Z1976 u104 104),Z6406,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨Z2867,(R (R (R Z7466 u16 16) u80 80) u104 104),Z2867,Z2867⟩⟩,⟨⟨(R u42 Z478 42),Z4518,(R u42 Z478 42),(R u42 Z478 42)⟩,⟨Z1408,Z5434,Z1408,Z1408⟩,⟨Z2241,(R (R Z6733 u16 16) u80 80),Z2241,Z2241⟩,⟨(R u63 (R Z3237 u61 61) 63),(R Z7607 u104 104),(R u63 (R Z3237 u61 61) 63),(R u63 (R Z3237 u61 61) 63)⟩⟩,⟨⟨(R Z718 u80 80),Z4822,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u29 Z1564 29),Z5658,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨Z2435,(R Z6873 u64 64),Z2435,Z2435⟩,⟨Z3542,(R Z7801 u104 104),Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3826,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u88 Z1124 88),Z5139,(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨Z1846,Z6128,Z1846,Z1846⟩,⟨(R Z2675 u124 124),(R (R Z7398 u16 16) u80 80),(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨Z308,(R Z4254 u84 84),Z308,Z308⟩,⟨Z1330,(R Z5314 u84 84),Z1330,Z1330⟩,⟨Z2046,Z6516,Z2046,Z2046⟩,⟨(R u113 Z2933 113),(R (R (R Z7482 u16 16) u64 64) u80 80),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R Z535 u12 12),Z4608,(R Z535 u12 12),(R Z535 u12 12)⟩,⟨(R Z1434 u12 12),Z5476,(R Z1434 u12 12),(R Z1434 u12 12)⟩,⟨(R (R Z2289 u106 106) u124 124),(R (R Z6790 u16 16) u80 80),(R (R Z2289 u106 106) u124 124),(R (R Z2289 u106 106) u124 124)⟩,⟨Z3335,(R Z7710 u104 104),Z3335,Z3335⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4854,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R (R Z1629 u16 16) u64 64),Z5712,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u49 Z2494 49),(R (R Z6944 u16 16) u80 80),(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3613,(R Z7832 u64 64),Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3668,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z932 u84 84),Z5067,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1735,(R (R Z5809 u62 62) u126 126),Z1735,Z1735⟩,⟨(R u49 Z2525 49),Z7028,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R Z190 u84 84),Z3996,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u88 Z1178 88),(R Z5196 u84 84),(R u88 Z1178 88),(R u88 Z1178 88)⟩,⟨(R u109 (R u103 Z1899 103) 109),(R (R Z6314 u16 16) u80 80),(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨Z2772,(R (R (R Z7422 u16 16) u64 64) u80 80),Z2772,Z2772⟩⟩,⟨⟨Z354,(R (R Z4362 u62 62) u126 126),Z354,Z354⟩,⟨Z1358,(R Z5357 u84 84),Z1358,Z1358⟩,⟨(R u42 Z2160 42),Z6580,(R u42 Z2160 42),(R u42 Z2160 42)⟩,⟨(R u63 Z3018 63),Z7525,(R u63 Z3018 63),(R u63 Z3018 63)⟩⟩,⟨⟨(R u76 Z594 76),Z4759,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u93 Z1490 93),(R (R Z5549 u62 62) u126 126),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2323 109),Z6837,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3454,(R Z7745 u104 104),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3733,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z991,Z5089,Z991,Z991⟩,⟨(R u103 Z1797 103),Z5988,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u113 Z2558 113),Z7104,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z265,Z4138,Z265,Z265⟩,⟨(R u88 Z1243 88),(R (R Z5233 u62 62) u126 126),(R u88 Z1243 88),(R u88 Z1243 88)⟩,⟨Z1948,(R (R (R Z6345 u16 16) u64 64) u80 80),Z1948,Z1948⟩,⟨(R u103 Z2823 103),(R (R Z7451 u16 16) u80 80),(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨Z429,Z4446,Z429,Z429⟩,⟨Z1385,(R (R (R Z5388 u62 62) u84 84) u126 126),Z1385,Z1385⟩,⟨Z2219,Z6664,Z2219,Z2219⟩,⟨(R (R u60 Z3073 60) u64 64),(R Z7563 u64 64),(R (R u60 Z3073 60) u64 64),(R (R u60 Z3073 60) u64 64)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z4790 u84 84),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1527 93),Z5613,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2383 45),(R Z6857 u104 104),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3503,(R Z7771 u104 104),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3793,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u93 Z1070 93),Z5117,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1828,Z6052,Z1828,Z1828⟩,⟨(R u113 Z2615 113),(R (R Z7298 u16 16) u80 80),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z290,Z4202,Z290,Z290⟩,⟨(R u93 Z1287 93),Z5268,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u103 Z2022 103),Z6426,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u88 Z2873 88),(R (R Z7470 u16 16) u80 80),(R u88 Z2873 88),(R u88 Z2873 88)⟩⟩,⟨⟨Z491,(R (R Z4545 u62 62) u126 126),Z491,Z491⟩,⟨Z1412,(R (R Z5441 u62 62) u126 126),Z1412,Z1412⟩,⟨(R u60 (R u42 Z2245 42) 60),Z6755,(R u60 (R u42 Z2245 42) 60),(R u60 (R u42 Z2245 42) 60)⟩,⟨(R (R (R Z3313 u124 124) u126 126) u127 127),Z7618,(R (R (R Z3313 u124 124) u126 126) u127 127),(R (R (R Z3313 u124 124) u126 126) u127 127)⟩⟩,⟨⟨Z722,Z4828,Z722,Z722⟩,⟨(R u63 (R u29 Z1568 29) 63),Z5667,(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R Z6886 u16 16) u80 80),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3570,(R Z7805 u104 104),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3854,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u88 Z1134 88),(R (R Z5146 u62 62) u126 126),(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨Z1853,(R Z6168 u64 64),Z1853,Z1853⟩,⟨(R (R Z2679 u84 84) u124 124),(R (R (R Z7403 u16 16) u80 80) u104 104),(R (R Z2679 u84 84) u124 124),(R (R Z2679 u84 84) u124 124)⟩⟩,⟨⟨Z328,(R Z4270 u84 84),Z328,Z328⟩,⟨Z1341,(R Z5322 u84 84),Z1341,Z1341⟩,⟨Z2050,Z6534,Z2050,Z2050⟩,⟨(R u60 (R u42 Z2949 42) 60),(R (R (R Z7487 u16 16) u64 64) u80 80),(R u60 (R u42 Z2949 42) 60),(R u60 (R u42 Z2949 42) 60)⟩⟩,⟨⟨(R u76 Z541 76),(R (R Z4685 u62 62) u126 126),(R u76 Z541 76),(R u76 Z541 76)⟩,⟨(R u76 Z1451 76),Z5499,(R u76 Z1451 76),(R u76 Z1451 76)⟩,⟨(R u45 Z2301 45),Z6795,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3352,Z7716,Z3352,Z3352⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4862,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u88 Z1637 88),(R (R Z5723 u62 62) u126 126),(R u88 Z1637 88),(R u88 Z1637 88)⟩,⟨(R u113 Z2507 113),Z6961,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3617,Z7840,Z3617,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3677,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z941,(R Z5073 u84 84),Z941,Z941⟩,⟨(R Z1759 u106 106),(R (R Z5864 u62 62) u126 126),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u49 Z2530 49),(R (R Z7068 u16 16) u80 80),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u65 Z226 65),Z4016,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u88 Z1183 88),(R Z5204 u84 84),(R u88 Z1183 88),(R u88 Z1183 88)⟩,⟨Z1924,(R (R Z6322 u16 16) u80 80),Z1924,Z1924⟩,⟨(R Z2782 u126 126),(R (R Z7438 u16 16) u80 80),(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z4386,(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨Z1365,(R Z5367 u84 84),Z1365,Z1365⟩,⟨Z2194,(R Z6604 u104 104),Z2194,Z2194⟩,⟨(R Z3049 u124 124),Z7536,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨(R u76 Z601 76),(R Z4768 u84 84),(R u76 Z601 76),(R u76 Z601 76)⟩,⟨(R u93 Z1494 93),(R (R Z5579 u62 62) u126 126),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨Z2329,Z6841,Z2329,Z2329⟩,⟨Z3460,Z7749,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3741,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z998,Z5096,Z998,Z998⟩,⟨(R u103 Z1810 103),Z6004,(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨(R u49 Z2586 49),(R (R Z7192 u16 16) u80 80),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z270,Z4146,Z270,Z270⟩,⟨(R u88 (R Z1250 u84 84) 88),Z5243,(R u88 (R Z1250 u84 84) 88),(R u88 (R Z1250 u84 84) 88)⟩,⟨Z1967,Z6358,Z1967,Z1967⟩,⟨Z2841,(R (R Z7455 u16 16) u80 80),Z2841,Z2841⟩⟩,⟨⟨(R u65 Z446 65),Z4470,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1395,(R Z5408 u84 84),Z1395,Z1395⟩,⟨Z2225,Z6692,Z2225,Z2225⟩,⟨(R (R u60 Z3078 60) u64 64),Z7582,(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4799,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1532 93),Z5639,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u45 Z2395 45),(R (R Z6862 u64 64) u104 104),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3510,Z7779,Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3811,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u93 Z1088 93),Z5123,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1832,(R Z6072 u104 104),Z1832,Z1832⟩,⟨(R u60 Z2633 60),(R (R Z7304 u16 16) u80 80),(R u60 Z2633 60),(R u60 Z2633 60)⟩⟩,⟨⟨Z294,Z4215,Z294,Z294⟩,⟨Z1304,Z5279,Z1304,Z1304⟩,⟨(R (R u103 Z2027 103) u104 104),Z6440,(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,⟨(R u88 Z2881 88),(R (R Z7474 u16 16) u80 80),(R u88 Z2881 88),(R u88 Z2881 88)⟩⟩,⟨⟨Z502,Z4556,Z502,Z502⟩,⟨(R u60 Z1417 60),Z5449,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u42 Z2253 42),(R (R Z6780 u16 16) u80 80),(R u42 Z2253 42),(R u42 Z2253 42)⟩,⟨Z3317,(R Z7632 u64 64),Z3317,Z3317⟩⟩,⟨⟨(R Z747 u16 16),(R (R Z4836 u62 62) u126 126),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u93 Z1582 93),(R (R Z5678 u62 62) u126 126),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨Z2473,(R (R Z6935 u16 16) u80 80),Z2473,Z2473⟩,⟨Z3577,(R Z7815 u104 104),Z3577,Z3577⟩⟩⟩,⟨⟨⟨Z141,Z3864,Z141,Z141⟩,⟨Z1146,Z5159,Z1146,Z1146⟩,⟨Z1860,Z6208,Z1860,Z1860⟩,⟨(R u49 Z2693 49),(R (R Z7407 u16 16) u80 80),(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨Z334,(R Z4280 u84 84),Z334,Z334⟩,⟨Z1346,(R Z5335 u84 84),Z1346,Z1346⟩,⟨(R u45 (R u42 Z2084 42) 45),Z6544,(R u45 (R u42 Z2084 42) 45),(R u45 (R u42 Z2084 42) 45)⟩,⟨(R (R Z2994 u124 124) u126 126),Z7495,(R (R Z2994 u124 124) u126 126),(R (R Z2994 u124 124) u126 126)⟩⟩,⟨⟨(R u76 Z545 76),(R (R Z4702 u62 62) u126 126),(R u76 Z545 76),(R u76 Z545 76)⟩,⟨(R u29 Z1470 29),Z5512,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2306 45),Z6803,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3382,(R Z7722 u64 64),Z3382,Z3382⟩⟩,⟨⟨Z883,Z4871,Z883,Z883⟩,⟨(R u88 Z1650 88),(R (R Z5745 u62 62) u126 126),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u113 Z2511 113),Z6989,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3632,(R Z7851 u64 64),Z3632,Z3632⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3642,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z906,(R (R Z4896 u62 62) u126 126),Z906,Z906⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5774,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2516 113),(R Z7009 u104 104),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R Z166 u12 12),Z3881,(R Z166 u12 12),(R Z166 u12 12)⟩,⟨(R Z1169 u24 24),(R (R Z5181 u62 62) u126 126),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z1868,Z6237,Z1868,Z1868⟩,⟨Z2734,(R (R Z7414 u16 16) u80 80),Z2734,Z2734⟩⟩,⟨⟨(R u103 Z342 103),Z4318,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1351,(R Z5346 u84 84),Z1351,Z1351⟩,⟨(R u42 Z2150 42),Z6560,(R u42 Z2150 42),(R u42 Z2150 42)⟩,⟨Z2999,Z7516,Z2999,Z2999⟩⟩,⟨⟨Z551,(R (R Z4716 u62 62) u126 126),Z551,Z551⟩,⟨(R (R u29 Z1483 29) u61 61),Z5527,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u109 Z2316 109),Z6812,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3408,Z7734,Z3408,Z3408⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3707,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z962,(R Z5078 u84 84),Z962,Z962⟩,⟨Z1765,(R (R Z5970 u16 16) u80 80),Z1765,Z1765⟩,⟨(R u113 Z2551 113),(R (R Z7076 u16 16) u80 80),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z247,(R (R Z4043 u62 62) u126 126),Z247,Z247⟩,⟨(R u88 Z1230 88),Z5217,(R u88 Z1230 88),(R u88 Z1230 88)⟩,⟨Z1936,(R (R Z6332 u16 16) u80 80),Z1936,Z1936⟩,⟨Z2787,(R (R (R Z7443 u16 16) u64 64) u80 80),Z2787,Z2787⟩⟩,⟨⟨Z380,(R (R Z4415 u62 62) u126 126),Z380,Z380⟩,⟨Z1376,(R Z5376 u84 84),Z1376,Z1376⟩,⟨Z2209,(R Z6624 u104 104),Z2209,Z2209⟩,⟨(R u60 Z3060 60),Z7549,(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨(R (R u76 Z612 76) u80 80),Z4779,(R (R u76 Z612 76) u80 80),(R (R u76 Z612 76) u80 80)⟩,⟨Z1500,(R (R Z5596 u62 62) u126 126),Z1500,Z1500⟩,⟨(R u45 (R u42 Z2336 42) 45),(R Z6848 u104 104),(R u45 (R u42 Z2336 42) 45),(R u45 (R u42 Z2336 42) 45)⟩,⟨Z3488,(R Z7758 u64 64),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3761,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1009,Z5104,Z1009,Z1009⟩,⟨Z1821,Z6020,Z1821,Z1821⟩,⟨(R u113 Z2602 113),Z7248,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z282,(R (R Z4182 u62 62) u126 126),Z282,Z282⟩,⟨(R u29 Z1255 29),Z5254,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R Z1973 u104 104),Z6388,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R (R Z2864 u24 24) u64 64),(R (R (R Z7462 u16 16) u80 80) u104 104),(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩⟩,⟨⟨(R u42 Z466 42),(R (R Z4506 u62 62) u126 126),(R u42 Z466 42),(R u42 Z466 42)⟩,⟨Z1404,(R (R Z5429 u62 62) u126 126),Z1404,Z1404⟩,⟨Z2238,(R (R Z6716 u16 16) u80 80),Z2238,Z2238⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),Z7594,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨Z696,Z4809,Z696,Z696⟩,⟨(R u29 Z1555 29),Z5653,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z6870,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3533,(R Z7797 u104 104),Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3823,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1117 u24 24),Z5132,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1837,(R (R Z6110 u16 16) u80 80),Z1837,Z1837⟩,⟨Z2647,Z7318,Z2647,Z2647⟩⟩,⟨⟨Z299,(R (R Z4246 u62 62) u126 126),Z299,Z299⟩,⟨Z1322,(R (R Z5301 u62 62) u126 126),Z1322,Z1322⟩,⟨Z2043,Z6508,Z2043,Z2043⟩,⟨(R u113 Z2921 113),(R (R Z7479 u16 16) u80 80),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z531,(R (R Z4584 u62 62) u126 126),Z531,Z531⟩,⟨(R u60 Z1426 60),(R (R Z5462 u62 62) u126 126),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u76 Z2275 76),(R (R Z6786 u16 16) u80 80),(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨Z3323,(R Z7706 u104 104),Z3323,Z3323⟩⟩,⟨⟨(R Z773 u80 80),Z4849,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1606,(R (R Z5700 u62 62) u126 126),Z1606,Z1606⟩,⟨(R (R Z2486 u80 80) u104 104),(R (R Z6940 u16 16) u80 80),(R (R Z2486 u80 80) u104 104),(R (R Z2486 u80 80) u104 104)⟩,⟨Z3594,(R Z7826 u64 64),Z3594,Z3594⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3649,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z927,Z5060,Z927,Z927⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5781 u62 62) u126 126),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2521 113),Z7016,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u76 Z178 76),Z3885,(R u76 Z178 76),(R u76 Z178 76)⟩,⟨(R Z1173 u24 24),(R Z5193 u84 84),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨(R u45 Z1879 45),(R (R Z6308 u16 16) u80 80),(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨Z2757,(R (R Z7418 u16 16) u80 80),Z2757,Z2757⟩⟩,⟨⟨(R u103 Z346 103),Z4334,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1355,(R Z5352 u84 84),Z1355,Z1355⟩,⟨(R u42 Z2157 42),(R Z6572 u104 104),(R u42 Z2157 42),(R u42 Z2157 42)⟩,⟨(R u60 Z3009 60),(R Z7521 u64 64),(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨Z557,Z4755,Z557,Z557⟩,⟨(R u93 Z1487 93),Z5537,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2320 109),(R Z6831 u104 104),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3427,(R Z7741 u104 104),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3716,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z985 u84 84),(R Z5084 u84 84),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R Z1788 u39 39),Z5978,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2555 113),Z7082,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z262,Z4124,Z262,Z262⟩,⟨(R u88 Z1237 88),Z5225,(R u88 Z1237 88),(R u88 Z1237 88)⟩,⟨Z1945,(R (R Z6341 u16 16) u80 80),Z1945,Z1945⟩,⟨(R Z2810 u39 39),(R (R Z7447 u16 16) u80 80),(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨(R (R Z401 u80 80) u104 104),Z4426,(R (R Z401 u80 80) u104 104),(R (R Z401 u80 80) u104 104)⟩,⟨Z1382,(R Z5384 u84 84),Z1382,Z1382⟩,⟨Z2214,Z6648,Z2214,Z2214⟩,⟨(R u60 Z3067 60),Z7554,(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨(R (R u76 Z616 76) u80 80),(R Z4787 u84 84),(R (R u76 Z616 76) u80 80),(R (R u76 Z616 76) u80 80)⟩,⟨(R u29 Z1505 29),Z5604,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2364 109),Z6854,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3495,(R Z7767 u64 64),Z3495,Z3495⟩⟩⟩,⟨⟨⟨Z87,Z3765,Z87,Z87⟩,⟨(R Z1015 u24 24),(R (R Z5113 u62 62) u126 126),(R Z1015 u24 24),(R Z1015 u24 24)⟩,⟨Z1825,Z6036,Z1825,Z1825⟩,⟨(R u113 Z2612 113),(R Z7266 u104 104),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z287,Z4194,Z287,Z287⟩,⟨Z1278,Z5263,Z1278,Z1278⟩,⟨(R u103 Z2015 103),Z6408,(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨Z2868,(R (R (R (R Z7467 u16 16) u64 64) u80 80) u104 104),Z2868,Z2868⟩⟩,⟨⟨(R Z480 u12 12),Z4520,(R Z480 u12 12),(R Z480 u12 12)⟩,⟨Z1409,Z5437,Z1409,Z1409⟩,⟨Z2242,Z6735,Z2242,Z2242⟩,⟨Z3310,(R (R Z7611 u64 64) u104 104),Z3310,Z3310⟩⟩,⟨⟨(R Z719 u80 80),(R (R Z4824 u62 62) u126 126),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u29 Z1565 29),(R (R Z5661 u62 62) u126 126),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R Z2456 u64 64),Z6881,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3555,(R (R Z7802 u64 64) u104 104),Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3827,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u88 Z1125 88),Z5142,(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨Z1847,Z6132,Z1847,Z1847⟩,⟨(R (R Z2676 u84 84) u124 124),(R (R Z7400 u16 16) u80 80),(R (R Z2676 u84 84) u124 124),(R (R Z2676 u84 84) u124 124)⟩⟩,⟨⟨Z314,(R Z4258 u84 84),Z314,Z314⟩,⟨Z1333,(R Z5315 u84 84),Z1333,Z1333⟩,⟨Z2047,Z6524,Z2047,Z2047⟩,⟨(R u113 Z2934 113),(R (R Z7484 u16 16) u80 80),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z536 u12 12),(R (R Z4614 u62 62) u126 126),(R Z536 u12 12),(R Z536 u12 12)⟩,⟨Z1440,(R (R Z5479 u62 62) u126 126),Z1440,Z1440⟩,⟨(R u45 Z2297 45),(R (R Z6791 u16 16) u80 80),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3337,(R (R Z7711 u64 64) u104 104),Z3337,Z3337⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4855,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),Z5713,(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u49 Z2497 49),(R (R (R Z6945 u16 16) u64 64) u80 80),(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3614,Z7834,Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3671,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z933 u84 84),Z5068,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1750,(R (R Z5812 u62 62) u126 126),Z1750,Z1750⟩,⟨(R u49 Z2526 49),(R Z7030 u64 64),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z194,Z4011,Z194,Z194⟩,⟨(R u88 Z1179 88),(R Z5197 u84 84),(R u88 Z1179 88),(R u88 Z1179 88)⟩,⟨(R u109 Z1906 109),(R (R Z6316 u16 16) u80 80),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2773,(R (R Z7435 u16 16) u80 80),Z2773,Z2773⟩⟩,⟨⟨Z357,(R (R Z4363 u62 62) u126 126),Z357,Z357⟩,⟨Z1359,(R Z5358 u84 84),Z1359,Z1359⟩,⟨(R u42 Z2162 42),Z6584,(R u42 Z2162 42),(R u42 Z2162 42)⟩,⟨(R (R Z3046 u124 124) u127 127),(R Z7530 u64 64),(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨(R u76 Z595 76),Z4763,(R u76 Z595 76),(R u76 Z595 76)⟩,⟨(R u93 Z1491 93),(R (R Z5557 u62 62) u126 126),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2325 109),(R Z6838 u64 64),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3455,(R Z7746 u104 104),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3735,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z992,Z5090,Z992,Z992⟩,⟨(R u103 Z1798 103),Z5992,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u49 Z2576 49),Z7134,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z266,Z4142,Z266,Z266⟩,⟨(R u88 Z1247 88),Z5236,(R u88 Z1247 88),(R u88 Z1247 88)⟩,⟨Z1950,(R (R (R Z6346 u16 16) u64 64) u80 80),Z1950,Z1950⟩,⟨(R u103 Z2832 103),(R (R (R Z7452 u16 16) u64 64) u80 80),(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4462 u62 62) u126 126),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1388,(R Z5403 u84 84),Z1388,Z1388⟩,⟨Z2220,(R Z6672 u64 64),Z2220,Z2220⟩,⟨(R (R u60 Z3074 60) u64 64),(R Z7565 u64 64),(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R Z4793 u84 84),(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u93 Z1528 93),(R (R Z5615 u62 62) u126 126),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u63 (R u45 Z2385 45) 63),(R Z6858 u104 104),(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩,⟨Z3505,(R Z7774 u104 104),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3794,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u93 Z1076 93),Z5118,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1829,Z6060,Z1829,Z1829⟩,⟨(R u113 Z2616 113),(R (R (R Z7299 u16 16) u80 80) u104 104),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z291,Z4206,Z291,Z291⟩,⟨(R u93 Z1292 93),Z5271,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R (R u103 Z2024 103) u104 104),Z6428,(R (R u103 Z2024 103) u104 104),(R (R u103 Z2024 103) u104 104)⟩,⟨(R u88 Z2875 88),(R (R Z7471 u16 16) u80 80),(R u88 Z2875 88),(R u88 Z2875 88)⟩⟩,⟨⟨(R u76 Z496 76),(R (R Z4546 u62 62) u126 126),(R u76 Z496 76),(R u76 Z496 76)⟩,⟨Z1413,Z5443,Z1413,Z1413⟩,⟨Z2247,(R Z6756 u104 104),Z2247,Z2247⟩,⟨(R (R Z3314 u126 126) u127 127),Z7620,(R (R Z3314 u126 126) u127 127),(R (R Z3314 u126 126) u127 127)⟩⟩,⟨⟨Z724,Z4829,Z724,Z724⟩,⟨(R u63 (R u29 Z1569 29) 63),(R (R Z5670 u62 62) u126 126),(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R (R Z2460 u16 16) u64 64),Z6888,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3572,(R Z7806 u104 104),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3860,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u88 Z1135 88),Z5148,(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨Z1854,Z6180,Z1854,Z1854⟩,⟨(R (R Z2680 u84 84) u124 124),(R (R Z7404 u16 16) u80 80),(R (R Z2680 u84 84) u124 124),(R (R Z2680 u84 84) u124 124)⟩⟩,⟨⟨(R u103 Z330 103),(R Z4275 u84 84),(R u103 Z330 103),(R u103 Z330 103)⟩,⟨Z1342,(R (R (R Z5325 u62 62) u84 84) u126 126),Z1342,Z1342⟩,⟨(R Z2052 u39 39),Z6536,(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨(R u60 (R u42 Z2960 42) 60),(R (R (R Z7488 u16 16) u64 64) u80 80),(R u60 (R u42 Z2960 42) 60),(R u60 (R u42 Z2960 42) 60)⟩⟩,⟨⟨(R u76 Z542 76),(R (R Z4686 u62 62) u126 126),(R u76 Z542 76),(R u76 Z542 76)⟩,⟨(R (R Z1461 u84 84) u124 124),(R (R Z5501 u62 62) u126 126),(R (R Z1461 u84 84) u124 124),(R (R Z1461 u84 84) u124 124)⟩,⟨(R u45 Z2302 45),Z6799,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3357,Z7718,Z3357,Z3357⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4863,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u88 Z1641 88),Z5738,(R u88 Z1641 88),(R u88 Z1641 88)⟩,⟨(R u113 Z2508 113),(R Z6963 u104 104),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3618,(R Z7841 u64 64),Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3689,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z957,(R Z5074 u84 84),Z957,Z957⟩,⟨(R Z1760 u106 106),Z5874,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u49 Z2531 49),(R (R Z7069 u16 16) u80 80),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u65 Z227 65),Z4028,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u88 Z1184 88),(R (R (R Z5206 u62 62) u84 84) u126 126),(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨Z1925,(R (R Z6324 u16 16) u80 80),Z1925,Z1925⟩,⟨Z2783,(R (R Z7439 u16 16) u80 80),Z2783,Z2783⟩⟩,⟨⟨(R Z376 u24 24),Z4388,(R Z376 u24 24),(R Z376 u24 24)⟩,⟨Z1368,(R Z5368 u84 84),Z1368,Z1368⟩,⟨Z2197,(R Z6606 u104 104),Z2197,Z2197⟩,⟨(R (R Z3050 u124 124) u127 127),Z7537,(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩,⟨⟨(R u76 Z605 76),Z4769,(R u76 Z605 76),(R u76 Z605 76)⟩,⟨(R u93 Z1495 93),(R (R Z5582 u62 62) u126 126),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 (R u42 Z2330 42) 45),Z6842,(R u45 (R u42 Z2330 42) 45),(R u45 (R u42 Z2330 42) 45)⟩,⟨Z3462,(R Z7753 u64 64),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3756,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z999,Z5097,Z999,Z999⟩,⟨Z1815,Z6006,Z1815,Z1815⟩,⟨(R u49 Z2587 49),(R (R Z7195 u16 16) u80 80),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z275,Z4151,Z275,Z275⟩,⟨(R u88 Z1251 88),(R (R Z5245 u62 62) u126 126),(R u88 Z1251 88),(R u88 Z1251 88)⟩,⟨Z1968,Z6360,Z1968,Z1968⟩,⟨Z2843,(R (R Z7458 u16 16) u80 80),Z2843,Z2843⟩⟩,⟨⟨(R u65 Z447 65),Z4472,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1396,(R (R (R Z5410 u62 62) u84 84) u126 126),Z1396,Z1396⟩,⟨Z2230,Z6702,Z2230,Z2230⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7583,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4800,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1534 93),(R (R Z5641 u62 62) u126 126),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u63 (R u45 Z2398 45) 63),Z6863,(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩,⟨Z3512,Z7784,Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3813,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1091,(R (R Z5125 u62 62) u126 126),Z1091,Z1091⟩,⟨Z1833,Z6080,Z1833,Z1833⟩,⟨(R u60 Z2637 60),(R (R Z7305 u16 16) u80 80),(R u60 Z2637 60),(R u60 Z2637 60)⟩⟩,⟨⟨Z295,Z4216,Z295,Z295⟩,⟨Z1307,Z5280,Z1307,Z1307⟩,⟨(R (R u103 Z2028 103) u104 104),Z6444,(R (R u103 Z2028 103) u104 104),(R (R u103 Z2028 103) u104 104)⟩,⟨(R u88 Z2884 88),(R (R Z7475 u16 16) u80 80),(R u88 Z2884 88),(R u88 Z2884 88)⟩⟩,⟨⟨(R Z510 u106 106),Z4567,(R Z510 u106 106),(R Z510 u106 106)⟩,⟨Z1418,(R (R Z5452 u62 62) u126 126),Z1418,Z1418⟩,⟨(R u60 (R u42 Z2254 42) 60),(R (R Z6782 u16 16) u80 80),(R u60 (R u42 Z2254 42) 60),(R u60 (R u42 Z2254 42) 60)⟩,⟨Z3318,Z7691,Z3318,Z3318⟩⟩,⟨⟨(R Z748 u16 16),Z4838,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u93 Z1590 93),Z5693,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R Z2482 u104 104),(R (R Z6936 u16 16) u80 80),(R Z2482 u104 104),(R Z2482 u104 104)⟩,⟨Z3578,(R (R Z7816 u64 64) u104 104),Z3578,Z3578⟩⟩⟩,⟨⟨⟨Z160,Z3866,Z160,Z160⟩,⟨Z1148,Z5160,Z1148,Z1148⟩,⟨Z1864,Z6216,Z1864,Z1864⟩,⟨(R u49 Z2694 49),(R (R Z7408 u16 16) u80 80),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u103 Z335 103),(R Z4292 u84 84),(R u103 Z335 103),(R u103 Z335 103)⟩,⟨Z1347,(R Z5336 u84 84),Z1347,Z1347⟩,⟨(R u109 Z2121 109),Z6546,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R (R (R Z2995 u106 106) u124 124) u126 126),Z7498,(R (R (R Z2995 u106 106) u124 124) u126 126),(R (R (R Z2995 u106 106) u124 124) u126 126)⟩⟩,⟨⟨(R u76 Z546 76),(R (R Z4703 u62 62) u126 126),(R u76 Z546 76),(R u76 Z546 76)⟩,⟨(R u29 Z1473 29),Z5516,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R (R u45 Z2312 45) u61 61),(R Z6805 u64 64),(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,⟨Z3385,Z7730,Z3385,Z3385⟩⟩,⟨⟨Z894,Z4872,Z894,Z894⟩,⟨(R Z1655 u80 80),(R (R Z5748 u62 62) u126 126),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2512 113),Z6994,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3633,(R Z7852 u64 64),Z3633,Z3633⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31358 ok31358)
