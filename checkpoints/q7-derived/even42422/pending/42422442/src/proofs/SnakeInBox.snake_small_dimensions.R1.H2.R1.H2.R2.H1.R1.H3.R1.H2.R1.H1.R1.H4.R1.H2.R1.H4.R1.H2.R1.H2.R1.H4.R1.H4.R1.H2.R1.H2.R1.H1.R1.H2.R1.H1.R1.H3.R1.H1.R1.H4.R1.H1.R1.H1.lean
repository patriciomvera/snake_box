import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H4_R1_H1_R1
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
private def s36897 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3522863) (lf 891790796242944014) (lf 57349)) (node (lf 8412490009117514285188) (lf 1134990677302771728) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1630403) (lf 9297978755151535980574) (lf 1630403) (lf 1630403)) (node (lf 1892581) (lf 16845668388) (lf 1892581) (lf 1892581))) (node (node (lf 79791760533807327459983364) (lf 3318163) (lf 127554489745446) (lf 79791760533807327459983364)) (node (lf 1062952877763674276) (lf 1135019264605519888) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 5302231115) (lf 7527136367765052981292) (lf 5302231115) (lf 5302231115)) (node (lf 7449976939) (lf 14496784432) (lf 7449976939) (lf 7449976939))) (node (node (lf 26939175837705) (lf 13087473688) (lf 1107976775717486630) (lf 26939175837705)) (node (lf 9002857885867424645268) (lf 1134990677303214104) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 121510599237829) (lf 8265060184905422045248) (lf 121510599237829) (lf 121510599237829)) (node (lf 8389566565) (lf 1130538761970434152) (lf 8389566565) (lf 8389566565))) (node (node (lf 31337759285257) (lf 94569275613228) (lf 140753998905462) (lf 31337759285257)) (node (lf 1548459) (lf 123157516910646) (lf 1548459) (lf 1548459)) (node (lf 778323) (lf 1130537656284774412) (lf 778323) (lf 778323)) (node (lf 210014103650366) (lf 1152999579327774732) (lf 210014103650366) (lf 210014103650366)))) (node (node (node (lf 1597587) (lf 3506491) (lf 9932505108) (lf 1597587)) (node (lf 127005875364007) (lf 774706000279355408) (lf 127005875364007) (lf 127005875364007)) (node (lf 7822338331541218279556) (lf 864785697729937452) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7852597349) (lf 15838961772) (lf 7852597349) (lf 7852597349))) (node (node (lf 900812294652502150) (lf 3228009) (lf 107764488110136) (lf 900812294652502150)) (node (lf 91277957943850287122169870) (lf 116558433779736) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 13758980293) (lf 7527091332868290822190) (lf 13758980293) (lf 13758980293)) (node (lf 16980484331) (lf 1130531062167699512) (lf 16980484331) (lf 16980484331))) (node (node (lf 83418980840614172431630340) (lf 11678277678) (lf 127557845188656) (lf 83418980840614172431630340)) (node (lf 135802102669463) (lf 11544100908) (lf 135802102669463) (lf 135802102669463)) (node (lf 65426781003847) (lf 698136016694919176) (lf 65426781003847) (lf 65426781003847)) (node (lf 1103514964915290292) (lf 78074452492296) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 972878684850667668) (lf 918828892922937388) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 4362575917) (lf 116561923440716) (lf 4362575917) (lf 4362575917)) (node (lf 2056395) (lf 1130511268139532302) (lf 2056395) (lf 2056395)) (node (lf 3383707) (lf 17181016076) (lf 3383707) (lf 3383707)))) (node (node (node (lf 13221568645) (lf 3227975) (lf 90170020102166) (lf 13221568645)) (node (lf 128105521160329) (lf 123156577386512) (lf 128105521160329) (lf 128105521160329)) (node (lf 1035937878814244998) (lf 864791195288076342) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 16443547845) (lf 1130511269615927332) (lf 16443547845) (lf 16443547845))) (node (node (lf 42334217707533) (lf 3375481) (lf 127556637229126) (lf 42334217707533)) (node (lf 1369129474381430800) (lf 963862689435271192) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 12322920488879339946054) (lf 1135002771931119662) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 7449960527) (lf 1130537660042870852) (lf 7449960527) (lf 7449960527))) (node (node (lf 30238247673875) (lf 13690830915) (lf 1108004267937939512) (lf 30238247673875)) (node (lf 3825655833) (lf 109962706092076) (lf 3825655833) (lf 3825655833)) (node (lf 135804250415303) (lf 1130531058946473992) (lf 135804250415303) (lf 135804250415303)) (node (lf 1112522164304265398) (lf 127552476479496) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 105014031999119) (lf 1135002771931029550) (lf 105014031999119) (lf 105014031999119)) (node (lf 4228309039) (lf 819747501761806366) (lf 4228309039) (lf 4228309039)) (node (lf 1135030266232471756) (lf 1130511268542185492) (lf 1135030266232471756) (lf 1135030266232471756)) (node (lf 3277077) (lf 8707691942095406694412) (lf 3277077) (lf 3277077)))) (node (node (node (lf 4764917767) (lf 3539279) (lf 1044953870872936470) (lf 4764917767)) (node (lf 26941055131685) (lf 1135002771930857488) (lf 26941055131685) (lf 26941055131685)) (node (lf 13490512009) (lf 1135023665605214292) (lf 13490512009) (lf 13490512009)) (node (lf 16577798375) (lf 118758397141030) (lf 16577798375) (lf 16577798375))) (node (node (lf 43433863553039) (lf 3408255) (lf 17181802604) (lf 43433863553039)) (node (lf 93091568025198314593337364) (lf 7527082313574408159256) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14295916691) (lf 8265096207105371308084) (lf 14295916691) (lf 14295916691)) (node (lf 2105581) (lf 140754334302278) (lf 2105581) (lf 2105581))) (node (node (lf 118209782161559) (lf 16912449603) (lf 1044953874094161990) (lf 118209782161559)) (node (lf 7084382990303170461848) (lf 138550143057966) (lf 7084382990303170461848) (lf 7084382990303170461848)) (node (lf 119311441764505) (lf 137998104920076) (lf 119311441764505) (lf 119311441764505)) (node (lf 1711436585663037500) (lf 1153029265873731592) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 10773132750418740527108) (lf 963880284506996808) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 1441187619047702576) (lf 6715398556030482104350) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 193520556818524) (lf 85222217875478) (lf 193520556818524) (lf 193520556818524)) (node (lf 3227941) (lf 91268994875406) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 1138821) (lf 3326257) (lf 1107963581577953294) (lf 1138821)) (node (lf 10846928735012479320070) (lf 11677319184) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 46734412161093) (lf 8265006123018195828766) (lf 46734412161093) (lf 46734412161093)) (node (lf 1876131) (lf 2056240) (lf 1876131) (lf 1876131))) (node (node (lf 9740205143287027277828) (lf 3473761) (lf 135251071254566) (lf 9740205143287027277828)) (node (lf 1062952877763625100) (lf 1135023662652096528) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 15772262603) (lf 918828887218683948) (lf 15772262603) (lf 15772262603)) (node (lf 16040943819) (lf 129752774836272) (lf 16040943819) (lf 16040943819))) (node (node (lf 1225005488064790536) (lf 963853888912908312) (lf 1044953871946678310) (lf 1225005488064790536)) (node (lf 31339772698647) (lf 94568603549726) (lf 31339772698647) (lf 31339772698647)) (node (lf 119311307415701) (lf 9298113881832055013440) (lf 119311307415701) (lf 119311307415701)) (node (lf 7852433461) (lf 1130537662727225452) (lf 7852433461) (lf 7852433461))) (node (node (lf 84122774184073) (lf 107214464679988) (lf 9076897093423981297774) (lf 84122774184073)) (node (lf 1564843) (lf 12885540928) (lf 1564843) (lf 1564843)) (node (lf 1827037) (lf 140754333827084) (lf 1827037) (lf 1827037)) (node (lf 141304224555201) (lf 90169349013516) (lf 141304224555201) (lf 141304224555201)))) (node (node (node (lf 1409359877) (lf 3408193) (lf 127553281785876) (lf 1409359877)) (node (lf 8486285992611741450374) (lf 864777994168942608) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1630279) (lf 1008900885806055468) (lf 1630279) (lf 1630279)) (node (lf 7315693637) (lf 16375832692) (lf 7315693637) (lf 7315693637))) (node (node (lf 80396297311661228071944203) (lf 3195245) (lf 129754720993336) (lf 80396297311661228071944203)) (node (lf 855780147877691534) (lf 6346391613663047041048) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 14832738501) (lf 8264961095818015064110) (lf 14832738501) (lf 14832738501)) (node (lf 130307900154029) (lf 1130538758749208632) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 99516071190661) (lf 12080144436) (lf 17181638704) (lf 99516071190661)) (node (lf 7010591510958326464662) (lf 12886278208) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 65426780905495) (lf 10402988040) (lf 65426780905495) (lf 65426780905495)) (node (lf 974951) (lf 81372987424776) (lf 974951) (lf 974951))) (node (node (lf 1269787) (lf 954857684640227372) (lf 1269787) (lf 1269787)) (node (lf 8389107757) (lf 14227767374) (lf 8389107757) (lf 8389107757)) (node (lf 6510321749) (lf 138003205963790) (lf 6510321749) (lf 6510321749)) (node (lf 3326217) (lf 8707601870102859120652) (lf 3326217) (lf 3326217)))) (node (node (node (lf 11074183301) (lf 3424585) (lf 107762206408726) (lf 11074183301)) (node (lf 8560118005452542083208) (lf 918828887084204048) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 57729259987013) (lf 1135007172930797622) (lf 57729259987013) (lf 57729259987013)) (node (lf 1892455) (lf 1044925283906158628) (lf 1892455) (lf 1892455))) (node (node (lf 112711552835717) (lf 3506553) (lf 15571026024) (lf 112711552835717)) (node (lf 92487031301390908245950482) (lf 7084324427007554584600) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1679561) (lf 7822239241346715402292) (lf 1679561) (lf 1679561)) (node (lf 13503516619794991923246) (lf 118760544624710) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 30238650327059) (lf 1597518) (lf 1153056756886061112) (lf 30238650327059)) (node (lf 4362543129) (lf 117659287601196) (lf 4362543129) (lf 4362543129)) (node (lf 118211661586583) (lf 1130537656016338952) (lf 118211661586583) (lf 118211661586583)) (node (lf 7986913337) (lf 17180983304) (lf 7986913337) (lf 7986913337))) (node (node (lf 999903581552459926) (lf 954862087988478004) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 516143) (lf 92369580572702) (lf 516143) (lf 516143)) (node (lf 794719) (lf 138003206012948) (lf 794719) (lf 794719)) (node (lf 3293463) (lf 972886380558991372) (lf 3293463) (lf 3293463)))) (node (node (node (lf 11208302727) (lf 3473749) (lf 11006246948) (lf 11208302727)) (node (lf 59926672416805) (lf 1135006070465789968) (lf 59926672416805) (lf 59926672416805)) (node (lf 14564270277) (lf 7527055302971760164908) (lf 14564270277) (lf 14564270277)) (node (lf 16040911047) (lf 1062940781927301158) (lf 16040911047) (lf 16040911047))) (node (node (lf 81605370723237347941498886) (lf 3539327) (lf 17181868148) (lf 81605370723237347941498886)) (node (lf 134702322573461) (lf 819738700300075032) (lf 134702322573461) (lf 134702322573461)) (node (lf 1744981) (lf 8265006136212335362102) (lf 1744981) (lf 1744981)) (node (lf 7986913395) (lf 130856380489838) (lf 7986913395) (lf 7986913395))) (node (node (lf 100615985488007) (lf 878296495940796446) (lf 140751985492038) (lf 100615985488007)) (node (lf 864792845495894168) (lf 112162266251316) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 123709622493385) (lf 1130511268005314572) (lf 123709622493385) (lf 123709622493385)) (node (lf 141304224719085) (lf 1062968268442927112) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 88255274414894044026257412) (lf 1135024762163740739) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 141300197728441) (lf 7822203200455068467230) (lf 141300197728441) (lf 141300197728441)) (node (lf 23623114846) (lf 1130511268676403222) (lf 23623114846) (lf 23623114846)) (node (lf 3162407) (lf 108861181181966) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 1138823) (lf 3424565) (lf 1044953870336065550) (lf 1138823)) (node (lf 88859811120685952352403462) (lf 13422362640) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 97926681079912863791333380) (lf 963857187447881758) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1892515) (lf 16845930564) (lf 1892515) (lf 1892515))) (node (node (lf 92919001325701) (lf 3162467) (lf 13288128560) (lf 92919001325701)) (node (lf 26941189316623) (lf 94568200896536) (lf 26941189316623) (lf 26941189316623)) (node (lf 1679437) (lf 1135001672419491884) (lf 1679437) (lf 1679437)) (node (lf 68726792478765) (lf 138005084799024) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 14161191059) (lf 10603749406) (lf 140751985229862) (lf 14161191059)) (node (lf 34638307581975) (lf 105563719991326) (lf 34638307581975) (lf 34638307581975)) (node (lf 134704470204565) (lf 8265105227498765598796) (lf 134704470204565) (lf 134704470204565)) (node (lf 134706483601589) (lf 140754334629998) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 119307280507017) (lf 11274928163) (lf 119307280507017) (lf 119307280507017)) (node (lf 1466523) (lf 138551351017536) (lf 1466523) (lf 1466523)) (node (lf 1810587) (lf 10403037198) (lf 1810587) (lf 1810587)) (node (lf 3187075) (lf 107761535320076) (lf 3187075) (lf 3187075)))) (node (node (node (lf 2483134469) (lf 3522881) (lf 17181081620) (lf 2483134469)) (node (lf 92919941079177) (lf 1134993975837704208) (lf 92919941079177) (lf 92919941079177)) (node (lf 56630687948871) (lf 900815594260594734) (lf 56630687948871) (lf 56630687948871)) (node (lf 6778560549) (lf 16846340214) (lf 6778560549) (lf 6778560549))) (node (node (lf 11476787339) (lf 3162479) (lf 17181376568) (lf 11476787339)) (node (lf 1071961176664227982) (lf 7526983234382605828120) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 121509793800333) (lf 864786791201767470) (lf 121509793800333) (lf 121509793800333)) (node (lf 16980484301) (lf 118760410406980) (lf 16980484301) (lf 16980484301))) (node (node (lf 810731505810817156) (lf 13087719478) (lf 140753863868464) (lf 810731505810817156)) (node (lf 9076653869361651826838) (lf 14228455508) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 12618104422856248573974) (lf 137997836484616) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 7986896983) (lf 8707538817509052563464) (lf 7986896983) (lf 7986896983))) (node (node (lf 1269907) (lf 878300895061114926) (lf 1269907) (lf 1269907)) (node (lf 12685058221) (lf 117661971955796) (lf 12685058221) (lf 12685058221)) (node (lf 8389369941) (lf 1071941932995690510) (lf 8389369941) (lf 8389369941)) (node (lf 3195149) (lf 7305658327697637818380) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1105927) (lf 3440973) (lf 129752439291926) (lf 1105927)) (node (lf 3154485291) (lf 819750793317302288) (lf 3154485291) (lf 3154485291)) (node (lf 1477220814650114056) (lf 1008911880922333248) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 7047274535) (lf 1130538757407031332) (lf 7047274535) (lf 7047274535))) (node (node (lf 112161729912970) (lf 3391869) (lf 16510550134) (lf 112161729912970)) (node (lf 12282388627) (lf 6641611576436974796824) (lf 12282388627) (lf 12282388627)) (node (lf 1728595) (lf 7822284277342989189172) (lf 1728595) (lf 1728595)) (node (lf 16040960233) (lf 1062958374113345606) (lf 16040960233) (lf 16040960233))) (node (node (lf 84022336846697872777953286) (lf 14362632278) (lf 1062968272469459012) (lf 84022336846697872777953286)) (node (lf 101717107974297) (lf 100067235512366) (lf 101717107974297) (lf 101717107974297)) (node (lf 9076798002144061571270) (lf 698139315498287116) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 206716105818168) (lf 118756382998536) (lf 206716105818168) (lf 206716105818168))) (node (node (lf 319523) (lf 900827140072210486) (lf 319523) (lf 319523)) (node (lf 12953575583) (lf 6420241643651337650206) (lf 12953575583) (lf 12953575583)) (node (lf 6376054815) (lf 1130534358286712852) (lf 6376054815) (lf 6376054815)) (node (lf 3359007) (lf 140751985016844) (lf 3359007) (lf 3359007)))) (node (node (node (lf 13355835527) (lf 3473751) (lf 129753378816036) (lf 13355835527)) (node (lf 90673421238059478307651620) (lf 1135007169977434128) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 119310502109321) (lf 9297942734051098345516) (lf 119310502109321) (lf 119310502109321)) (node (lf 15503777959) (lf 1130537658029604902) (lf 15503777959) (lf 15503777959))) (node (node (lf 86871016292486) (lf 1597456) (lf 1098968476816900132) (lf 86871016292486)) (node (lf 134702591025301) (lf 7527136356769936703512) (lf 134702591025301) (lf 134702591025301)) (node (lf 12544308438262509879316) (lf 8265060179407863906358) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 16443662515) (lf 17181925592) (lf 16443662515) (lf 16443662515))) (node (node (lf 7895918115861830975622) (lf 900827138461597726) (lf 1071984269159415912) (lf 7895918115861830975622)) (node (lf 499755) (lf 123157382692916) (lf 499755) (lf 499755)) (node (lf 1008925627905638600) (lf 138003205947404) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 9445872513900345131228) (lf 9003074032256896827400) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 99517145063557) (lf 774702701744422928) (lf 99517145063557) (lf 99517145063557)) (node (lf 140750441922748) (lf 810734799580200990) (lf 140750441922748) (lf 140750441922748)) (node (lf 15101305049) (lf 138003206029334) (lf 15101305049) (lf 15101305049)) (node (lf 3309863) (lf 130851414065166) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 1204363) (lf 3277113) (lf 1153052356020912142) (lf 1204363)) (node (lf 100616656707719) (lf 14362001424) (lf 100616656707719) (lf 100616656707719)) (node (lf 117111478853765) (lf 9298167906335885885470) (lf 117111478853765) (lf 117111478853765)) (node (lf 1990819) (lf 1769627) (lf 1990819) (lf 1990819))) (node (node (lf 756688309476966532) (lf 3309923) (lf 15972810800) (lf 756688309476966532)) (node (lf 61026049810471) (lf 105563317338136) (lf 61026049810471) (lf 61026049810471)) (node (lf 59928551661581) (lf 7527082325669036064814) (lf 59928551661581) (lf 59928551661581)) (node (lf 13429788191944845590572) (lf 1130511270958104632) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 1220629) (lf 11543085091) (lf 118759604289584) (lf 1220629)) (node (lf 101717107957927) (lf 116558836432926) (lf 101717107957927) (lf 101717107957927)) (node (lf 9002984002601856041108) (lf 9298167936022699835476) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 134705544077493) (lf 76974940848136) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 119309428007061) (lf 878297596391964716) (lf 119309428007061) (lf 119309428007061)) (node (lf 2056347) (lf 117661166649416) (lf 2056347) (lf 2056347)) (node (lf 1826971) (lf 1130494775464869902) (lf 1826971) (lf 1826971)) (node (lf 3350935) (lf 129751768203276) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4630814725) (lf 3227973) (lf 1062968269248233492) (lf 4630814725)) (node (lf 128104447402121) (lf 105564391079952) (lf 128104447402121) (lf 128104447402121)) (node (lf 98531217821735768159698950) (lf 900818892795478068) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15638241445) (lf 90170355744804) (lf 15638241445) (lf 15638241445))) (node (node (lf 1155085) (lf 3309935) (lf 134153572876356) (lf 1155085)) (node (lf 35737416622097) (lf 9297870665461944008728) (lf 35737416622097) (lf 35737416622097)) (node (lf 43435743043599) (lf 918829986730311726) (lf 43435743043599) (lf 43435743043599)) (node (lf 130307497500845) (lf 1062957274601717828) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 954862087049461892) (lf 13087801408) (lf 972886383511781432) (lf 954862087049461892)) (node (lf 31339772813337) (lf 95669054717996) (lf 31339772813337) (lf 31339772813337)) (node (lf 119311441748119) (lf 891797947497889800) (lf 119311441748119) (lf 119311441748119)) (node (lf 135805189939383) (lf 101164197019656) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 10551960965571011592206) (lf 918841538044854318) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 4362592311) (lf 138552827412566) (lf 4362592311) (lf 4362592311)) (node (lf 16980386013) (lf 10403086356) (lf 16980386013) (lf 16980386013)) (node (lf 3457297) (lf 118756651433996) (lf 3457297) (lf 3457297)))) (node (node (node (lf 4764803079) (lf 3408207) (lf 9076545764274534137878) (lf 4764803079)) (node (lf 11745452171) (lf 95662746484752) (lf 11745452171) (lf 11745452171)) (node (lf 128106595147973) (lf 1135017068535447624) (lf 128106595147973) (lf 128106595147973)) (node (lf 7986798663) (lf 882796796832153638) (lf 7986798663) (lf 7986798663))) (node (node (lf 17043571204107) (lf 3506557) (lf 134155988795496) (lf 17043571204107)) (node (lf 31339638464533) (lf 7822203197156533583896) (lf 31339638464533) (lf 31339638464533)) (node (lf 7718232147) (lf 8265060178308352278580) (lf 7718232147) (lf 7718232147)) (node (lf 1958121) (lf 1098987171132375110) (lf 1958121) (lf 1958121))) (node (node (lf 100615985504407) (lf 15033172035) (lf 140751985475652) (lf 100615985504407)) (node (lf 106115288703145) (lf 11677581358) (lf 106115288703145) (lf 106115288703145)) (node (lf 9076798002144061472918) (lf 738675560435449868) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2056435) (lf 972878683709046792) (lf 2056435) (lf 2056435))) (node (node (lf 1368227) (lf 1008906383028650038) (lf 1368227) (lf 1368227)) (node (lf 1581121) (lf 7895981169550786134046) (lf 1581121) (lf 1581121)) (node (lf 15101321431) (lf 10403102742) (lf 15101321431) (lf 15101321431)) (node (lf 3490079) (lf 81373390077966) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1122313) (lf 3440987) (lf 11140464678) (lf 1122313)) (node (lf 130303739125925) (lf 918844280247222288) (lf 130303739125925) (lf 130303739125925)) (node (lf 15638012041) (lf 8264952087519248678956) (lf 15638012041) (lf 15638012041)) (node (lf 15638257833) (lf 107762541953072) (lf 15638257833) (lf 15638257833))) (node (node (lf 783713206178758790) (lf 100066497314832) (lf 1062968270321975332) (lf 783713206178758790)) (node (lf 9002857885867424759972) (lf 9298023787849274884120) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 134704738771155) (lf 8265105215404137693238) (lf 134704738771155) (lf 134704738771155)) (node (lf 9224480056519836713138) (lf 1130534363923857512) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1253401) (lf 963857187447791646) (lf 140753327816812) (lf 1253401)) (node (lf 417835) (lf 112162400469046) (lf 417835) (lf 417835)) (node (lf 1008925627771322520) (lf 1130533258238197772) (lf 1008925627771322520) (lf 1008925627771322520)) (node (lf 9335178535360133824700) (lf 6051171644292049518604) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 125906229502117) (lf 864774695634010128) (lf 125906229502117) (lf 125906229502117)) (node (lf 581699) (lf 7379517371482252951582) (lf 581699) (lf 581699)) (node (lf 876645) (lf 1130534358420930582) (lf 876645) (lf 876645)) (node (lf 3457325) (lf 747675606690611214) (lf 3457325) (lf 3457325)))))) (node (node (node (node (node (lf 90117) (lf 3178801) (lf 118756785651726) (lf 90117)) (node (lf 8412526037914533249156) (lf 10603446288) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1663171) (lf 7527136360068471586846) (lf 1663171) (lf 1663171)) (node (lf 1925349) (lf 11141341222) (lf 1925349) (lf 1925349))) (node (node (lf 9740205138888510980100) (lf 3375457) (lf 129753513033766) (lf 9740205138888510980100)) (node (lf 1062944631225090188) (lf 116553870327824) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 7181279307) (lf 864785691690139692) (lf 7181279307) (lf 7181279307)) (node (lf 7449960523) (lf 16846094384) (lf 7449960523) (lf 7449960523))) (node (node (lf 1224988445433233416) (lf 92369916723224) (lf 140748628820006) (lf 1224988445433233416)) (node (lf 1499191) (lf 9298113859841822457880) (lf 1499191) (lf 1499191)) (node (lf 134705007239381) (lf 954868679756595264) (lf 134705007239381) (lf 134705007239381)) (node (lf 8389566549) (lf 140754334580840) (lf 8389566549) (lf 8389566549))) (node (node (lf 1261038683667218452) (lf 95668787241006) (lf 1153051262549065832) (lf 1261038683667218452)) (node (lf 1548443) (lf 138550679928886) (lf 1548443) (lf 1548443)) (node (lf 778267) (lf 1107970729880502284) (lf 778267) (lf 778267)) (node (lf 1720439936224313406) (lf 6051198665889813790732) (lf 1720439936224313406) (lf 1720439936224313406)))) (node (node (node (lf 7158066364012550996100) (lf 3522875) (lf 101165002326036) (lf 7158066364012550996100)) (node (lf 127005338427527) (lf 783713199668314128) (lf 127005338427527) (lf 127005338427527)) (node (lf 8412634141899923931268) (lf 94569274916908) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7047258181) (lf 16846258284) (lf 7047258181) (lf 7047258181))) (node (node (lf 900812294652502148) (lf 3309929) (lf 108863999754296) (lf 900812294652502148)) (node (lf 91277957943850287122137102) (lf 117657945423896) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 15906480331) (lf 819750794927980590) (lf 15906480331) (lf 15906480331)) (node (lf 15906726093) (lf 1130533261190987832) (lf 15906726093) (lf 15906726093))) (node (node (lf 99516071190675) (lf 13087653934) (lf 129756868476976) (lf 99516071190675)) (node (lf 135801968418983) (lf 11678318638) (lf 135801968418983) (lf 135801968418983)) (node (lf 47834326425623) (lf 1130481580922486792) (lf 47834326425623) (lf 47834326425623)) (node (lf 1135041811574325428) (lf 639585917098639368) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 7969822186296669536392) (lf 918841537910636588) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 8389140541) (lf 117661435084876) (lf 8389140541) (lf 8389140541)) (node (lf 1663131) (lf 891797947900542990) (lf 1663131) (lf 1663131)) (node (lf 3178761) (lf 6789140486433576091660) (lf 3178761) (lf 3178761)))) (node (node (node (lf 10000375941) (lf 3293511) (lf 91269531746326) (lf 10000375941)) (node (lf 828755251310133384) (lf 138549740404752) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 8486466154191170060422) (lf 900819992307105846) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16443547813) (lf 891802896575283236) (lf 16443547813) (lf 16443547813))) (node (node (lf 9887652990688889487364) (lf 3408249) (lf 129755660517446) (lf 9887652990688889487364)) (node (lf 1369129474381414416) (lf 1008898685709058072) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 12322848423038629232654) (lf 8265105211006091182126) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 7449927759) (lf 1130538759554515012) (lf 7449927759) (lf 7449927759))) (node (node (lf 30238650343447) (lf 13691805772) (lf 1153049060304551992) (lf 30238650343447)) (node (lf 35737953542169) (lf 112161729380396) (lf 35737953542169) (lf 35737953542169)) (node (lf 119311441649815) (lf 1062934733338279944) (lf 119311441649815) (lf 119311441649815)) (node (lf 135805122822326) (lf 129751499767816) (lf 135805122822326) (lf 135805122822326))) (node (node (lf 122606218043535) (lf 1135014320159031342) (lf 122606218043535) (lf 122606218043535)) (node (lf 4228309023) (lf 864783498035593246) (lf 4228309023) (lf 4228309023)) (node (lf 1826911) (lf 891797948303196180) (lf 1826911) (lf 1826911)) (node (lf 3162391) (lf 972885281047347212) (lf 3162391) (lf 3162391)))) (node (node (node (lf 4765048839) (lf 3375445) (lf 1062968269382451222) (lf 4765048839)) (node (lf 59926672416811) (lf 98961281417232) (lf 59926672416811) (lf 59926672416811)) (node (lf 128107668906183) (lf 1135030262674980960) (lf 128107668906183) (lf 128107668906183)) (node (lf 15638257863) (lf 138003206160422) (lf 15638257863) (lf 15638257863))) (node (node (lf 43432789794827) (lf 3441023) (lf 135255903092846) (lf 43432789794827)) (node (lf 101716973740197) (lf 8264952076524132401176) (lf 101716973740197) (lf 101716973740197)) (node (lf 16309215443) (lf 9298167918430513791028) (lf 16309215443) (lf 16309215443)) (node (lf 2105577) (lf 127557845606504) (lf 2105577) (lf 2105577))) (node (node (lf 100615985488019) (lf 16913031292) (lf 1062968272603676742) (lf 100615985488019)) (node (lf 864792845495992488) (lf 100067638165556) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 123709622509769) (lf 828747552983023628) (lf 123709622509769) (lf 123709622509769)) (node (lf 1711436585662906428) (lf 972886380290555912) (lf 1711436585662906428) (lf 1711436585662906428))) (node (node (lf 10773348927599370608674) (lf 117660831105102) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 1441187619047669808) (lf 7084333437505344225310) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 193520556818524) (lf 137998776008726) (lf 193520556818524) (lf 193520556818524)) (node (lf 3260709) (lf 9529851918) (lf 3260709) (lf 3260709))))) (node (node (node (node (lf 1204357) (lf 3277107) (lf 140747018207246) (lf 1204357)) (node (lf 10847144912193109418018) (lf 12080021520) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 42336097181701) (lf 9298023791147809767454) (lf 42336097181701) (lf 42336097181701)) (node (lf 1925351) (lf 12349300792) (lf 1925351) (lf 1925351))) (node (node (lf 92919001325703) (lf 3490145) (lf 17181229094) (lf 92919001325703)) (node (lf 1433647) (lf 1135030259721961488) (lf 1433647) (lf 1433647)) (node (lf 13758980235) (lf 8265060173910305767468) (lf 13758980235) (lf 13758980235)) (node (lf 15772246187) (lf 138004547862576) (lf 15772246187) (lf 15772246187))) (node (node (lf 1543675923) (lf 1008913529116033048) (lf 1062968270456193062) (lf 1543675923)) (node (lf 65424767508519) (lf 95668115193886) (lf 65424767508519) (lf 65424767508519)) (node (lf 134704738771093) (lf 8265105220901695832128) (lf 134704738771093) (lf 134704738771093)) (node (lf 68727329169461) (lf 140754334613612) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 101715094462613) (lf 100066833752118) (lf 1153056760912593012) (lf 101715094462613)) (node (lf 1564827) (lf 116561118134336) (lf 1564827) (lf 1564827)) (node (lf 1810643) (lf 698139315632504846) (lf 1810643) (lf 1810643)) (node (lf 17248821441) (lf 91268860657676) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 2483101701) (lf 3440961) (lf 129752305074196) (lf 2483101701)) (node (lf 8486322021408760414342) (lf 900806791724777488) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 47834058006599) (lf 1135001675372658732) (lf 47834058006599) (lf 47834058006599)) (node (lf 7315693605) (lf 16846323828) (lf 7315693605) (lf 7315693605))) (node (node (lf 9597722763) (lf 3244397) (lf 130854232637496) (lf 9597722763)) (node (lf 1071961176664260774) (lf 6420178589958019465240) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 15906480325) (lf 9297978763947629002798) (lf 15906480325) (lf 15906480325)) (node (lf 16980484325) (lf 140754334187576) (lf 16980484325) (lf 16980484325))) (node (node (lf 117108257235077) (lf 13087703092) (lf 1108016358136594480) (lf 117108257235077)) (node (lf 9076653869361651925158) (lf 13423149128) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 12618104422856248672326) (lf 16845438984) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 974935) (lf 972858892499451912) (lf 974935) (lf 974935))) (node (node (lf 253979) (lf 1008900885470511148) (lf 253979) (lf 253979)) (node (lf 12953559221) (lf 14362001486) (lf 12953559221) (lf 12953559221)) (node (lf 6510321741) (lf 1044920335231418382) (lf 6510321741) (lf 6510321741)) (node (lf 3457291) (lf 9002749775282748817420) (lf 3457291) (lf 3457291)))) (node (node (node (lf 13221666949) (lf 3457353) (lf 108861718052886) (lf 13221666949)) (node (lf 1044936279962468488) (lf 94563234840592) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 40136939708425) (lf 900825489865244736) (lf 40136939708425) (lf 40136939708425)) (node (lf 7449944167) (lf 1062939682415673380) (lf 7449944167) (lf 7449944167))) (node (node (lf 94567463469188) (lf 3187075) (lf 15839461484) (lf 94567463469188)) (node (lf 12282405043) (lf 7527046284777389129752) (lf 12282405043) (lf 12282405043)) (node (lf 1843405) (lf 8264961099116549947444) (lf 1843405) (lf 1843405)) (node (lf 16040943791) (lf 138003206422598) (lf 16040943791) (lf 16040943791))) (node (node (lf 47832446984211) (lf 14228414548) (lf 972886384317087812) (lf 47832446984211)) (node (lf 11511056563710617616408) (lf 123156845821996) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 135804116164759) (lf 1130538755527983112) (lf 135804116164759) (lf 135804116164759)) (node (lf 7986815033) (lf 8707601867903835865096) (lf 7986815033) (lf 7986815033))) (node (node (lf 999903581552459918) (lf 954862082686738484) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 516127) (lf 954855490583167006) (lf 516127) (lf 516127)) (node (lf 6510338079) (lf 1044920335634071572) (lf 6510338079) (lf 6510338079)) (node (lf 3424537) (lf 1153030365653811212) (lf 3424537) (lf 3424537)))) (node (node (node (lf 13355786375) (lf 3359063) (lf 101166076067876) (lf 13355786375)) (node (lf 59927477755949) (lf 864791188308672528) (lf 59927477755949) (lf 59927477755949)) (node (lf 15638012101) (lf 783720898397323308) (lf 15638012101) (lf 15638012101)) (node (lf 16040911015) (lf 1130533259983028262) (lf 16040911015) (lf 16040911015))) (node (node (lf 96217938911371) (lf 89620398407696) (lf 17181884534) (lf 96217938911371)) (node (lf 103916265447589) (lf 7822239225953552613400) (lf 103916265447589) (lf 103916265447589)) (node (lf 64327135158341) (lf 9298023804341949300790) (lf 64327135158341) (lf 64327135158341)) (node (lf 7986896947) (lf 138004682965102) (lf 7986896947) (lf 7986896947))) (node (node (lf 118208171532423) (lf 878297595452440606) (lf 1153049061244076102) (lf 118208171532423)) (node (lf 864792845361676440) (lf 12080234548) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 123709622493337) (lf 891797947766325260) (lf 123709622493337) (lf 123709622493337)) (node (lf 141304224719069) (lf 1108004264716713992) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 99517413531813) (lf 10200743952) (lf 99517413531813) (lf 99517413531813)) (node (lf 106115624304824) (lf 7895990176750040891422) (lf 106115624304824) (lf 106115624304824)) (node (lf 23623114844) (lf 891797948437413910) (lf 23623114844) (lf 23623114844)) (node (lf 3211559) (lf 14496677902) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 1204359) (lf 3359031) (lf 1062968268845580302) (lf 1204359)) (node (lf 100617059377319) (lf 13690830864) (lf 100617059377319) (lf 100617059377319)) (node (lf 97926681115941660810297348) (lf 1008893184392675358) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1990891) (lf 13288824902) (lf 1990891) (lf 1990891))) (node (node (lf 110511187370117) (lf 3195235) (lf 1769520) (lf 110511187370117)) (node (lf 61026184060967) (lf 95667712540696) (lf 61026184060967) (lf 61026184060967)) (node (lf 59928551710789) (lf 8265105209906579554348) (lf 59928551710789) (lf 59928551710789)) (node (lf 59930162339885) (lf 138005219033136) (lf 59930162339885) (lf 59930162339885))) (node (node (lf 12013723795) (lf 13087522846) (lf 1153052357631524902) (lf 12013723795)) (node (lf 65424633159703) (lf 109961766567966) (lf 65424633159703) (lf 65424633159703)) (node (lf 9003002018649834406084) (lf 1135023662652096590) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 139104664461525) (lf 1130538762775740532) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 119309428007063) (lf 123156577386531) (lf 119309428007063) (lf 119309428007063)) (node (lf 2056371) (lf 112163608428616) (lf 2056371) (lf 2056371)) (node (lf 1827027) (lf 16845488142) (lf 1827027) (lf 1827027)) (node (lf 3195139) (lf 108861046964236) (lf 3195139) (lf 3195139)))) (node (node (node (lf 4630618117) (lf 3547567) (lf 828743699055116308) (lf 4630618117)) (node (lf 128104447402149) (lf 94569274638352) (lf 128104447402149) (lf 128104447402149)) (node (lf 47834057990151) (lf 95668786544686) (lf 47834057990151) (lf 47834057990151)) (node (lf 15906709733) (lf 2097307) (lf 15906709733) (lf 15906709733))) (node (node (lf 13624270987) (lf 3211631) (lf 108864805060676) (lf 13624270987)) (node (lf 8781505959233624260750) (lf 711652309242986520) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 130305886822541) (lf 7822284274044454305838) (lf 130305886822541) (lf 130305886822541)) (node (lf 16980484269) (lf 138003206406212) (lf 16980484269) (lf 16980484269))) (node (node (lf 954846693886673028) (lf 12885426211) (lf 140753998102576) (lf 954846693886673028)) (node (lf 9076653868811560468630) (lf 14362673238) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 103367511432038389123694614) (lf 1130504670667014152) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 7986798679) (lf 90169080578056) (lf 7986798679) (lf 7986798679))) (node (node (lf 1269899) (lf 819750800632234030) (lf 1269899) (lf 1269899)) (node (lf 16980091061) (lf 123159530176596) (lf 16980091061) (lf 16980091061)) (node (lf 8389369933) (lf 1130534357884059662) (lf 8389369933) (lf 8389369933)) (node (lf 3244301) (lf 8707610877302113878028) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1006706695) (lf 3457357) (lf 134150485868566) (lf 1006706695)) (node (lf 11745468587) (lf 864786790262095888) (lf 11745468587) (lf 11745468587)) (node (lf 1477237857281671176) (lf 1135012670488936512) (lf 1477237857281671176) (lf 1477237857281671176)) (node (lf 7986864231) (lf 91269867372582) (lf 7986864231) (lf 7986864231))) (node (node (lf 918828891447050372) (lf 3416479) (lf 2097368) (lf 918828891447050372)) (node (lf 16308953267) (lf 7084333434206809341976) (lf 16308953267) (lf 16308953267)) (node (lf 5839167571) (lf 8265006135112823734324) (lf 5839167571) (lf 5839167571)) (node (lf 17248936173) (lf 1130533262130511942) (lf 17248936173) (lf 17248936173))) (node (node (lf 84023517546404981246148614) (lf 14362001475) (lf 1071975471724216388) (lf 84023517546404981246148614)) (node (lf 106115288719529) (lf 105564793733166) (lf 106115288719529) (lf 106115288719529)) (node (lf 8191327264458147414166) (lf 698140415009931276) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 206716105719864) (lf 1044909887320358920) (lf 206716105719864) (lf 206716105719864))) (node (node (lf 352291) (lf 954863182198366262) (lf 352291) (lf 352291)) (node (lf 12819292335) (lf 6715389548831227346974) (lf 12819292335) (lf 12819292335)) (node (lf 778319) (lf 1130537656821645332) (lf 778319) (lf 778319)) (node (lf 3408159) (lf 1153049057351761932) (lf 3408159) (lf 3408159)))) (node (node (node (lf 11208417415) (lf 3490135) (lf 134151425392676) (lf 11208417415)) (node (lf 90673421238059478307651596) (lf 105558351282192) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 128106595131529) (lf 7084360466799689891884) (lf 128106595131529) (lf 128106595131529)) (node (lf 9076870068535266164902) (lf 1130538757541249062) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 95667109314694) (lf 13087604752) (lf 8707691955289546227748) (lf 95667109314694)) (node (lf 134702859460757) (lf 864774696573861912) (lf 134702859460757) (lf 134702859460757)) (node (lf 12544308434414017740820) (lf 9298077847537477845046) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 16577880275) (lf 1062977065811017832) (lf 16577880275) (lf 16577880275))) (node (node (lf 7896026205551489900690) (lf 107212987547678) (lf 1099005866923688040) (lf 7896026205551489900690)) (node (lf 516147) (lf 138550545711156) (lf 516147) (lf 516147)) (node (lf 1008925627905638552) (lf 1044920335097200652) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 9445872513900345131196) (lf 1153051256106614792) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 125906229469349) (lf 783709901133381648) (lf 125906229469349) (lf 125906229469349)) (node (lf 140750441922744) (lf 7822230222052832739358) (lf 140750441922744) (lf 140750441922744)) (node (lf 17248821469) (lf 1044920335768289302) (lf 17248821469) (lf 17248821469)) (node (lf 3326247) (lf 134149948997646) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 1335435) (lf 3359035) (lf 82473304375316) (lf 1335435)) (node (lf 127005875314855) (lf 15033171984) (lf 127005875314855) (lf 127005875314855)) (node (lf 125908377247941) (lf 783720904437121068) (lf 125908377247941) (lf 125908377247941)) (node (lf 8929278100447367282850) (lf 2056408) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 900803497552822404) (lf 3342691) (lf 16375513136) (lf 900803497552822404)) (node (lf 34637770711055) (lf 109961363914776) (lf 34637770711055) (lf 34637770711055)) (node (lf 12249124504285601153092) (lf 8264952088618760306734) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 13429720636300764741676) (lf 891813891691561016) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 29138736029715) (lf 11544059948) (lf 1062950674377408560) (lf 29138736029715)) (node (lf 105015777091751) (lf 117658348077086) (lf 105015777091751) (lf 105015777091751)) (node (lf 9003002017000365523092) (lf 137999849668635) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1135041812513980628) (lf 972854494452875272) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 119309428007049) (lf 810742501865848876) (lf 119309428007049) (lf 119309428007049)) (node (lf 9224227824150015983770) (lf 123158724870216) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1728715) (lf 85221681004558) (lf 1728715) (lf 1728715)) (node (lf 3449251) (lf 130851279847436) (lf 3449251) (lf 3449251)))) (node (node (node (lf 9463472261) (lf 3293509) (lf 1098997066267262996) (lf 9463472261)) (node (lf 101716168319113) (lf 109962437656592) (lf 101716168319113) (lf 101716168319113)) (node (lf 118210990497927) (lf 954862088324022324) (lf 118210990497927) (lf 118210990497927)) (node (lf 16443613413) (lf 137999715532836) (lf 16443613413) (lf 16443613413))) (node (node (lf 24740152582155) (lf 3342703) (lf 135253084520516) (lf 24740152582155)) (node (lf 35737416605713) (lf 810740302104395800) (lf 35737416605713) (lf 35737416605713)) (node (lf 61029271330887) (lf 8265060175009817395246) (lf 61029271330887) (lf 61029271330887)) (node (lf 139104127393965) (lf 1130533261996294212) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 954862087250813060) (lf 13422362691) (lf 1153030368606601272) (lf 954862087250813060)) (node (lf 3825655861) (lf 98967589650476) (lf 3825655861) (lf 3825655861)) (node (lf 122610110881991) (lf 1130512367248523272) (lf 122610110881991) (lf 122610110881991)) (node (lf 135805928259798) (lf 107761266884616) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 10551960982613777399830) (lf 963865983540813870) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 4362592303) (lf 138553498501216) (lf 4362592303) (lf 4362592303)) (node (lf 14832804045) (lf 1130494775867523092) (lf 14832804045) (lf 14832804045)) (node (lf 3522833) (lf 1044912086343614476) (lf 3522833) (lf 3522833)))) (node (node (node (lf 2617368583) (lf 3440975) (lf 1107967979624464406) (lf 2617368583)) (node (lf 15772016811) (lf 954858784151683088) (lf 15772016811) (lf 15772016811)) (node (lf 110514274869385) (lf 117659019165774) (lf 110514274869385) (lf 110514274869385)) (node (lf 7986798631) (lf 1130511269750145062) (lf 7986798631) (lf 7986798631))) (node (node (lf 25839664226315) (lf 3539325) (lf 135255500439656) (lf 25839664226315)) (node (lf 64324987297813) (lf 9297942723055982067736) (lf 64324987297813) (lf 64324987297813)) (node (lf 5839151123) (lf 9298077846437966217268) (lf 5839151123) (lf 5839151123)) (node (lf 2105583) (lf 1130537660177088582) (lf 2105583) (lf 2105583))) (node (node (lf 118208171548823) (lf 15033983072) (lf 8707908145663846449220) (lf 118208171548823)) (node (lf 106115288703129) (lf 116559910174766) (lf 106115288703129) (lf 106115288703129)) (node (lf 9076798001593970114710) (lf 1130493675819008012) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2056427) (lf 1153022668803866632) (lf 2056427) (lf 2056427))) (node (node (lf 1400995) (lf 1135007172595253302) (lf 1400995) (lf 1400995)) (node (lf 11806208975238779568176) (lf 8264916051025648255006) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 15101321375) (lf 16845553686) (lf 15101321375) (lf 15101321375)) (node (lf 3522847) (lf 82472901722126) (lf 3522847) (lf 3522847)))) (node (node (node (lf 13745036271621) (lf 3473755) (lf 101166210285606) (lf 13745036271621)) (node (lf 103915460010125) (lf 963880277192015888) (lf 103915460010125) (lf 103915460010125)) (node (lf 128107668906121) (lf 9297969755648862617644) (lf 128107668906121) (lf 128107668906121)) (node (lf 15638241449) (lf 138001863180336) (lf 15638241449) (lf 15638241449))) (node (node (lf 9346855575561) (lf 117660831105040) (lf 140751985213476) (lf 9346855575561)) (node (lf 9002857885867424759956) (lf 918817892102406168) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 119311307530389) (lf 9298167919530025418806) (lf 119311307530389) (lf 119311307530389)) (node (lf 2007157) (lf 1099005862830047336) (lf 2007157) (lf 2007157))) (node (node (lf 13745439023113) (lf 963877533244899358) (lf 140753462034542) (lf 13745439023113)) (node (lf 11584834534455200006170) (lf 12214452278) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 778333) (lf 1071941932861472780) (lf 778333) (lf 778333)) (node (lf 210014640652382) (lf 639588116121894924) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 125905692565637) (lf 900803493189845008) (lf 125905692565637) (lf 125905692565637)) (node (lf 614467) (lf 7527091324072197799966) (lf 614467) (lf 614467)) (node (lf 876647) (lf 1130537656955863062) (lf 876647) (lf 876647)) (node (lf 3359023) (lf 972868788506902542) (lf 3359023) (lf 3359023)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3211569) (lf 1044913185855242254) (lf 77978150488493595035746308)) (node (lf 8412526040113556504708) (lf 1376272) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1728707) (lf 864777995108745246) (lf 1728707) (lf 1728707)) (node (lf 1990885) (lf 16845684774) (lf 1990885) (lf 1990885))) (node (node (lf 9740205143286557491204) (lf 3408225) (lf 130853024677926) (lf 9740205143286557491204)) (node (lf 1062952877763674252) (lf 123151745400848) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 5302214667) (lf 7896071249239915102252) (lf 5302214667) (lf 5302214667)) (node (lf 16040960235) (lf 127553751547952) (lf 16040960235) (lf 16040960235))) (node (node (lf 1225005488064806924) (lf 774708756306296856) (lf 972878685722312742) (lf 1225005488064806924)) (node (lf 31339772796967) (lf 9298167903037351002136) (lf 31339772796967) (lf 31339772796967)) (node (lf 121510599237781) (lf 963875879145553984) (lf 121510599237781) (lf 121510599237781)) (node (lf 8389566517) (lf 1071986464089030764) (lf 8389566517) (lf 8389566517))) (node (node (lf 1261038683667218440) (lf 107214062026798) (lf 1153055660595642472) (lf 1261038683667218440)) (node (lf 2056381) (lf 109964048269376) (lf 2056381) (lf 2056381)) (node (lf 680011) (lf 1130538755796418572) (lf 680011) (lf 680011)) (node (lf 17249050849) (lf 82472767504396) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 1089541) (lf 3350935) (lf 108861583835156) (lf 1089541)) (node (lf 6715398561535624495238) (lf 810734797835190288) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 8412670170696942895236) (lf 954857690277511212) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7047258149) (lf 15973179502) (lf 7047258149) (lf 7047258149))) (node (node (lf 1138699) (lf 3342697) (lf 14497022008) (lf 1138699)) (node (lf 96218744414351) (lf 123155503644696) (lf 96218744414351) (lf 96218744414351)) (node (lf 13758980237) (lf 7822239238048180518958) (lf 13758980237) (lf 13758980237)) (node (lf 15906726061) (lf 1130534360702631992) (lf 15906726061) (lf 15906726061))) (node (node (lf 117108257235091) (lf 12080021539) (lf 130856380121136) (lf 117108257235091)) (node (lf 135802505322663) (lf 12080971828) (lf 135802505322663) (lf 135802505322663)) (node (lf 65427317907527) (lf 1130484879457419272) (lf 65427317907527) (lf 65427317907527)) (node (lf 2023543) (lf 972855593964519432) (lf 2023543) (lf 2023543))) (node (node (lf 972878684850667656) (lf 94568939372588) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 4094074925) (lf 123158993305676) (lf 4094074925) (lf 4094074925)) (node (lf 9224371956932425629850) (lf 1130512367651176462) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3211529) (lf 7231862344203410636812) (lf 3211529) (lf 3211529)))) (node (node (node (lf 11074117765) (lf 3342663) (lf 10066722838) (lf 11074117765)) (node (lf 1044936279962468516) (lf 783720896249823248) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 1035945575395639430) (lf 100066833055798) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15369543845) (lf 1130512369127571492) (lf 15369543845) (lf 15369543845))) (node (node (lf 81000834017446539126980612) (lf 3424633) (lf 135253218738246) (lf 81000834017446539126980612)) (node (lf 1466419) (lf 6420241640352802766872) (lf 1466419) (lf 1466419)) (node (lf 12322920488879339945998) (lf 9298167915131978907694) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 7449927727) (lf 140750642962500) (lf 7449927727) (lf 7449927727))) (node (node (lf 47830836387863) (lf 1335374) (lf 9076897063737167347768) (lf 47830836387863)) (node (lf 4362543157) (lf 11543363628) (lf 4362543157) (lf 4362543157)) (node (lf 135804250415255) (lf 1130533257969762312) (lf 135804250415255) (lf 135804250415255)) (node (lf 1112522164304265398) (lf 134149546344456) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 855771350710796430) (lf 878301994975412276) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 516151) (lf 900812295054622750) (lf 516151) (lf 516151)) (node (lf 6510338135) (lf 1130512368053829652) (lf 6510338135) (lf 6510338135)) (node (lf 3211543) (lf 8707745985290935238668) (lf 3211543) (lf 3211543)))) (node (node (node (lf 9597689991) (lf 3391829) (lf 1098997066401480726) (lf 9597689991)) (node (lf 33538393350181) (lf 954862082686615568) (lf 33538393350181) (lf 33538393350181)) (node (lf 119310502125705) (lf 6641611587432091074604) (lf 119310502125705) (lf 119310502125705)) (node (lf 15638257831) (lf 1044926383417786406) (lf 15638257831) (lf 15638257831))) (node (node (lf 43433863667727) (lf 3473791) (lf 17181818990) (lf 43433863667727)) (node (lf 101716973740181) (lf 7084369463003828371480) (lf 101716973740181) (lf 101716973740181)) (node (lf 14430134419) (lf 864791189248278582) (lf 14430134419) (lf 14430134419)) (node (lf 140753462198504) (lf 138004280311912) (lf 140753462198504) (lf 140753462198504))) (node (node (lf 118208171532435) (lf 92369916772382) (lf 1098997069622706246) (lf 118208171532435)) (node (lf 864792845495992472) (lf 105565196386356) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 123709622509721) (lf 1130504670935449612) (lf 123709622509721) (lf 123709622509721)) (node (lf 1711436585126035516) (lf 1153030365385375752) (lf 1711436585126035516) (lf 1711436585126035516))) (node (node (lf 10773348923200854310916) (lf 963886874261880899) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1441187618913452080) (lf 7527055295275178770462) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 193520556818524) (lf 1130504671606538262) (lf 193520556818524) (lf 193520556818524)) (node (lf 3309861) (lf 101164599672846) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 1335429) (lf 3375413) (lf 972885281181564942) (lf 1335429)) (node (lf 10847144907794593103878) (lf 12214255632) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 97926681115943860034904130) (lf 918821190637289502) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1990887) (lf 16845832248) (lf 1990887) (lf 1990887))) (node (node (lf 110511187370119) (lf 3514795) (lf 12348489776) (lf 110511187370119)) (node (lf 26941189349415) (lf 86871619387416) (lf 26941189349415) (lf 26941189349415)) (node (lf 15772246155) (lf 954857684640317484) (lf 15772246155) (lf 15772246155)) (node (lf 9224444023324234301610) (lf 130852286480432) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 10134659219) (lf 1134990677303123992) (lf 1071975469710950438) (lf 10134659219)) (node (lf 65424767508503) (lf 98966650126366) (lf 65424767508503) (lf 65424767508503)) (node (lf 134705007206597) (lf 9298167925027583557696) (lf 134705007206597) (lf 134705007206597)) (node (lf 139104664576213) (lf 1130537662861443182) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 119307280507029) (lf 107215269986368) (lf 119307280507029) (lf 119307280507029)) (node (lf 2056383) (lf 117660629778496) (lf 2056383) (lf 2056383)) (node (lf 1810635) (lf 698140415144149006) (lf 1810635) (lf 1810635)) (node (lf 141304157438144) (lf 9395634188) (lf 141304157438144) (lf 141304157438144)))) (node (node (node (lf 4630585349) (lf 3473729) (lf 134150351650836) (lf 4630585349)) (node (lf 8486322024707295297670) (lf 954849988058529808) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 43435608825863) (lf 819750800967778350) (lf 43435608825863) (lf 43435608825863)) (node (lf 7852564549) (lf 16509747227) (lf 7852564549) (lf 7852564549))) (node (node (lf 11476770955) (lf 3309933) (lf 134152767569976) (lf 11476770955)) (node (lf 1071952929991475342) (lf 6715326495137909162008) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 13758931085) (lf 7379562416274619760686) (lf 13758931085) (lf 13758931085)) (node (lf 15906676941) (lf 891820488761327684) (lf 15906676941) (lf 15906676941))) (node (node (lf 117110136316053) (lf 12215148598) (lf 140753461166128) (lf 117110136316053)) (node (lf 9076653869361651925142) (lf 13691584588) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 12617996332616565440534) (lf 1130493675550572552) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 974903) (lf 82472499068936) (lf 974903) (lf 974903))) (node (node (lf 221195) (lf 1135001675037114412) (lf 221195) (lf 221195)) (node (lf 12953559213) (lf 15033172046) (lf 12953559213) (lf 12953559213)) (node (lf 8389402717) (lf 1130531059349127182) (lf 8389402717) (lf 8389402717)) (node (lf 3490059) (lf 1153011673955860492) (lf 3490059) (lf 3490059)))) (node (node (node (lf 13221798021) (lf 3293515) (lf 14496743446) (lf 13221798021)) (node (lf 1044936279962452104) (lf 1008900880973791248) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 57729259986953) (lf 105564391194688) (lf 57729259986953) (lf 57729259986953)) (node (lf 7986815079) (lf 1130533259848810532) (lf 7986815079) (lf 7986815079))) (node (node (lf 112159649513604) (lf 3219847) (lf 15973679214) (lf 112159649513604)) (node (lf 12148170899) (lf 7895981166252251250712) (lf 12148170899) (lf 12148170899)) (node (lf 1843401) (lf 7527136372163099492404) (lf 1843401) (lf 1843401)) (node (lf 16040911023) (lf 1044943975603830854) (lf 16040911023) (lf 16040911023))) (node (node (lf 30238650327047) (lf 14227767363) (lf 1153030369411907652) (lf 30238650327047)) (node (lf 106115288719541) (lf 138550008840236) (lf 106115288719541) (lf 106115288719541)) (node (lf 135804653068487) (lf 140754333794312) (lf 135804653068487) (lf 135804653068487)) (node (lf 7852597305) (lf 1153011673687425032) (lf 7852597305) (lf 7852597305))) (node (node (lf 8191210140077751713934) (lf 954870335466537012) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12953575607) (lf 963862689837924382) (lf 12953575607) (lf 12953575607)) (node (lf 6376054863) (lf 1130531059751780372) (lf 6376054863) (lf 6376054863)) (node (lf 3490073) (lf 1044953870201847820) (lf 3490073) (lf 3490073)))) (node (node (node (lf 10134610055) (lf 3408215) (lf 108862657576996) (lf 10134610055)) (node (lf 59926672416781) (lf 100060793061392) (lf 59926672416781) (lf 59926672416781)) (node (lf 13490495625) (lf 7895990184446622285868) (lf 13490495625) (lf 13490495625)) (node (lf 16577781959) (lf 1071947981182058534) (lf 16577781959) (lf 16577781959))) (node (node (lf 96217938911367) (lf 1335312) (lf 828752495148138532) (lf 96217938911367)) (node (lf 101716973625493) (lf 8264961083723387158552) (lf 101716973625493) (lf 101716973625493)) (node (lf 64327135043605) (lf 8265042165009354391606) (lf 64327135043605) (lf 64327135043605)) (node (lf 16577896691) (lf 138005085618292) (lf 16577896691) (lf 16577896691))) (node (node (lf 118209782210711) (lf 878300893987373086) (lf 1153051260267364422) (lf 118209782210711)) (node (lf 516157) (lf 116560312827956) (lf 516157) (lf 516157)) (node (lf 119311307448473) (lf 1130512367516958732) (lf 119311307448473) (lf 119311307448473)) (node (lf 141304224719037) (lf 140751984984072) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 95119098552453) (lf 711652306021711888) (lf 95119098552453) (lf 95119098552453)) (node (lf 1153027620231151800) (lf 8264925058224903012382) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 15101321433) (lf 1130512368188047382) (lf 15101321433) (lf 15101321433)) (node (lf 3227943) (lf 127552879132686) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 1335431) (lf 3408183) (lf 1071975468100337678) (lf 1335431)) (node (lf 96218610196615) (lf 638992) (lf 96218610196615) (lf 96218610196615)) (node (lf 97926681115943859833552900) (lf 1134993975838097438) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1925283) (lf 16845946950) (lf 1925283) (lf 1925283))) (node (node (lf 110512261111941) (lf 3228003) (lf 15570108464) (lf 110512261111941)) (node (lf 61026184060943) (lf 98966247473176) (lf 61026184060943) (lf 61026184060943)) (node (lf 42336231399437) (lf 9298167914032467279916) (lf 42336231399437) (lf 42336231399437)) (node (lf 68726792233005) (lf 17181925424) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 14161207443) (lf 1376419) (lf 9076897053841562697766) (lf 14161207443)) (node (lf 93696104730989123407855654) (lf 112160789856286) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 8117540287063797563540) (lf 1008923970718318670) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 139104664461493) (lf 140754334679156) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 101715094446217) (lf 783720904101576748) (lf 101715094446217) (lf 101715094446217)) (node (lf 1400987) (lf 13422411848) (lf 1400987) (lf 1400987)) (node (lf 1827019) (lf 738675560569667598) (lf 1827019) (lf 1827019)) (node (lf 3219847) (lf 14496661516) (lf 3219847) (lf 3219847)))) (node (node (node (lf 2483200005) (lf 3178821) (lf 140747420860436) (lf 2483200005)) (node (lf 101716168335497) (lf 95668786282512) (lf 101716168335497) (lf 101716168335497)) (node (lf 98531217785703672605851654) (lf 1008901985317683246) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16443580645) (lf 2097403) (lf 16443580645) (lf 16443580645))) (node (node (lf 13624500363) (lf 3244399) (lf 14497120324) (lf 13624500363)) (node (lf 35737416622125) (lf 7822131139562495524888) (lf 35737416622125) (lf 35737416622125)) (node (lf 8707854107422429315212) (lf 7896071250339426730030) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 15906480301) (lf 1044942876092203076) (lf 15906480301) (lf 15906480301))) (node (node (lf 954862087250813074) (lf 12886237248) (lf 972885284000137272) (lf 954862087250813074)) (node (lf 1515577) (lf 15033761888) (lf 1515577) (lf 1515577)) (node (lf 119311441748167) (lf 882790748243132424) (lf 119311441748167) (lf 119311441748167)) (node (lf 7986667575) (lf 91268592222216) (lf 7986667575) (lf 7986667575))) (node (node (lf 1302559) (lf 819750794189783086) (lf 1302559) (lf 1302559)) (node (lf 16980091053) (lf 138552693194836) (lf 16980091053) (lf 16980091053)) (node (lf 15101305045) (lf 698140415546802196) (lf 15101305045) (lf 15101305045)) (node (lf 3162383) (lf 1153012773467504652) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1543577607) (lf 3490125) (lf 135249997512726) (lf 1543577607)) (node (lf 11611234443) (lf 900815587817930768) (lf 11611234443) (lf 11611234443)) (node (lf 13490512069) (lf 109962437705800) (lf 13490512069) (lf 13490512069)) (node (lf 7449927751) (lf 137999849750566) (lf 7449927751) (lf 7449927751))) (node (node (lf 112161729912964) (lf 3441021) (lf 129757942218856) (lf 112161729912964)) (node (lf 8929043885775664726162) (lf 7527055291976643887128) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 7718215763) (lf 9298023803242437673012) (lf 7718215763) (lf 7718215763)) (node (lf 1958125) (lf 1071965573368102982) (lf 1958125) (lf 1958125))) (node (node (lf 100615582834835) (lf 14362894422) (lf 1098997069488488516) (lf 100615582834835)) (node (lf 106115288719513) (lf 109962840309806) (lf 106115288719513) (lf 106115288719513)) (node (lf 9076798002144061571222) (lf 10403020812) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 206715971502136) (lf 1062924286098276360) (lf 206715971502136) (lf 206715971502136))) (node (node (lf 417827) (lf 963870381587324982) (lf 417827) (lf 417827)) (node (lf 12819292319) (lf 7084324430306089467934) (lf 12819292319) (lf 12819292319)) (node (lf 6375989279) (lf 1130538756333289492) (lf 6375989279) (lf 6375989279)) (node (lf 3440927) (lf 1153051256375050252) (lf 3440927) (lf 3440927)))) (node (node (node (lf 13355901063) (lf 3359067) (lf 135250937036836) (lf 13355901063)) (node (lf 90673421238057828838834188) (lf 954868679756480528) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 15638143177) (lf 810742496161595436) (lf 15638143177) (lf 15638143177)) (node (lf 1908841) (lf 140754334040102) (lf 1908841) (lf 1908841))) (node (node (lf 95668115988618) (lf 94568939094032) (lf 972885282657959972) (lf 95668115988618)) (node (lf 134702322458773) (lf 7822284261949826400280) (lf 134702322458773) (lf 134702322458773)) (node (lf 12544308438262509764628) (lf 1008906378532208694) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 16577880243) (lf 1130533264412213352) (lf 16577880243) (lf 16577880243))) (node (node (lf 7896026202252887867526) (lf 954849988058832926) (lf 1108013066178445416) (lf 7896026202252887867526)) (node (lf 516139) (lf 105565330604086) (lf 516139) (lf 516139)) (node (lf 977398781112287384) (lf 1130531059214909452) (lf 977398781112287384) (lf 977398781112287384)) (node (lf 9445872513900345000124) (lf 1153056753664835592) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 125905424130181) (lf 810731499300257808) (lf 125905424130181) (lf 125905424130181)) (node (lf 140750441906360) (lf 8264952079822667284510) (lf 140750441906360) (lf 140750441906360)) (node (lf 17248821465) (lf 1130531059885998102) (lf 17248821465) (lf 17248821465)) (node (lf 3375405) (lf 135249460641806) (lf 3375405) (lf 3375405))))) (node (node (node (node (lf 1597579) (lf 3391803) (lf 972859992816402452) (lf 1597579)) (node (lf 127004935774343) (lf 16912449552) (lf 127004935774343) (lf 127004935774343)) (node (lf 117111747289221) (lf 810742502201393196) (lf 117111747289221) (lf 117111747289221)) (node (lf 1876069) (lf 15570526312) (lf 1876069) (lf 1876069))) (node (node (lf 900812293645844612) (lf 3178857) (lf 16509747248) (lf 900812293645844612)) (node (lf 61026049777679) (lf 112160387203096) (lf 61026049777679) (lf 61026049777679)) (node (lf 12249052438445024641036) (lf 7084369475098456277038) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 13429788191944845393964) (lf 1130512370469748792) (lf 13429788191944845393964) (lf 13429788191944845393964))) (node (node (lf 29138736029701) (lf 11543273516) (lf 118760409694256) (lf 29138736029701)) (node (lf 101717107859607) (lf 123155906297886) (lf 101717107859607) (lf 101717107859607)) (node (lf 9003002018649834291348) (lf 138001057775643) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 1135041812513980596) (lf 8707493781512778776584) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 828746454143238280) (lf 810742495423397932) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1548349) (lf 138551887888456) (lf 1548349) (lf 1548349)) (node (lf 2056403) (lf 1130504671069667342) (lf 2056403) (lf 2056403)) (node (lf 3482023) (lf 134149814779916) (lf 3482023) (lf 3482023)))) (node (node (node (lf 10000343173) (lf 3162439) (lf 1153055654958497812) (lf 10000343173)) (node (lf 128105521160357) (lf 11274928144) (lf 128105521160357) (lf 128105521160357)) (node (lf 1035945575462789314) (lf 1008905283852566580) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 15906676933) (lf 828752501791981604) (lf 15906676933) (lf 15906676933))) (node (node (lf 42332338626571) (lf 3482023) (lf 17181474884) (lf 42332338626571)) (node (lf 1369129474381430828) (lf 819747501359153176) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 52232104501263) (lf 963865983540903982) (lf 52232104501263) (lf 52232104501263)) (node (lf 9298226494919463764140) (lf 1071964473856475204) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 1237015) (lf 13423370312) (lf 1044953873154637880) (lf 1237015)) (node (lf 35737953558553) (lf 100067101294636) (lf 35737953558553) (lf 35737953558553)) (node (lf 135804653084887) (lf 118757658787848) (lf 135804653084887) (lf 135804653084887)) (node (lf 135805928259766) (lf 108860778528776) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 10551960982613777399822) (lf 1008913530592428078) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 4362592287) (lf 774711505488019486) (lf 4362592287) (lf 4362592287)) (node (lf 16980353237) (lf 137998641790996) (lf 16980353237) (lf 16980353237)) (node (lf 3178773) (lf 1098955282677366796) (lf 3178773) (lf 3178773)))) (node (node (node (lf 4764852231) (lf 3457359) (lf 140747555078166) (lf 4764852231)) (node (lf 15771984011) (lf 963865983540641808) (lf 15771984011) (lf 15771984011)) (node (lf 14564270279) (lf 123156577386574) (lf 14564270279) (lf 14564270279)) (node (lf 6912794663) (lf 891803996086911014) (lf 6912794663) (lf 6912794663))) (node (node (lf 25840603766799) (lf 3359103) (lf 17181769832) (lf 25840603766799)) (node (lf 93089501971846011145191444) (lf 6715425574329711493144) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 14430150867) (lf 1008905279020580916) (lf 14430150867) (lf 14430150867)) (node (lf 17248919785) (lf 1107994370387132486) (lf 17248919785) (lf 17248919785))) (node (node (lf 100615582834823) (lf 16912449571) (lf 1153049061109858372) (lf 100615582834823)) (node (lf 101716973658265) (lf 117659421818926) (lf 101716973658265) (lf 101716973658265)) (node (lf 123709622509781) (lf 747682759690207244) (lf 123709622509781) (lf 123709622509781)) (node (lf 2072701) (lf 972885280778911752) (lf 2072701) (lf 2072701))) (node (node (lf 1466531) (lf 1008911880586788928) (lf 1466531) (lf 1466531)) (node (lf 11806208975238779568176) (lf 9297933719155262193694) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 14967038111) (lf 738675561106538518) (lf 14967038111) (lf 14967038111)) (node (lf 3178789) (lf 675618012652552206) (lf 3178789) (lf 3178789)))) (node (node (node (lf 40133852274697) (lf 3490139) (lf 108862791794726) (lf 40133852274697)) (node (lf 130303739076749) (lf 1135017065582231568) (lf 130303739076749) (lf 130303739076749)) (node (lf 8560262138234951729288) (lf 7896026213243641315372) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 15638012073) (lf 108862053597232) (lf 15638012073) (lf 15638012073))) (node (node (lf 26939175854093) (lf 10939990040) (lf 1153055656032239652) (lf 26939175854093)) (node (lf 9002839869819446395028) (lf 7822338305145354944536) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 134704470319301) (lf 8265042170506912530496) (lf 134704470319301) (lf 134704470319301)) (node (lf 7852679253) (lf 1130537662458789992) (lf 7852679253) (lf 7852679253))) (node (node (lf 31337759301653) (lf 1008913529518686238) (lf 1108019663248212084) (lf 31337759301653)) (node (lf 1564861) (lf 116560447045686) (lf 1564861) (lf 1564861)) (node (lf 761939) (lf 1130534357749841932) (lf 761939) (lf 761939)) (node (lf 210014640652350) (lf 7305550241306580729868) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 125906229436549) (lf 83568118398992) (lf 125906229436549) (lf 125906229436549)) (node (lf 680003) (lf 7896026205547059920926) (lf 680003) (lf 680003)) (node (lf 843843) (lf 1130538756467507222) (lf 843843) (lf 843843)) (node (lf 3457327) (lf 1153012773601722382) (lf 3457327) (lf 3457327)))))) (node (node (node (node (node (lf 1106053) (lf 3244337) (lf 1062927584633159694) (lf 1106053)) (node (lf 1368103) (lf 11543085072) (lf 1368103) (lf 1368103)) (node (lf 1613893) (lf 7822284265248361283614) (lf 1613893) (lf 1613893)) (node (lf 1876163) (lf 1269808) (lf 1876163) (lf 1876163))) (node (node (lf 9740205143287027277830) (lf 3440993) (lf 134151559610406) (lf 9740205143287027277830)) (node (lf 8707709974640019669132) (lf 138546787237904) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 99740291179273090748661770) (lf 8265006130714777223212) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 15906726091) (lf 138004279394352) (lf 15906726091) (lf 15906726091))) (node (node (lf 1225005488064806920) (lf 954846689523949592) (lf 972885282792177702) (lf 1225005488064806920)) (node (lf 31339772796951) (lf 11275583518) (lf 31339772796951) (lf 31339772796951)) (node (lf 134704738771141) (lf 1008911876090347584) (lf 134704738771141) (lf 134704738771141)) (node (lf 7852564533) (lf 1130534364192292972) (lf 7852564533) (lf 7852564533))) (node (node (lf 1261038683667202056) (lf 98967322124340) (lf 1153056760107286632) (lf 1261038683667202056)) (node (lf 1564851) (lf 112163071557696) (lf 1564851) (lf 1564851)) (node (lf 12765570287955020955674) (lf 140747891376140) (lf 12765570287955020955674) (lf 12765570287955020955674)) (node (lf 17249050817) (lf 972859992279531532) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 872488965) (lf 3375425) (lf 14496727060) (lf 872488965)) (node (lf 8486322024707362447522) (lf 819741997224149008) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 8412670172895966150788) (lf 963864889532268588) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7852630117) (lf 16846274670) (lf 7852630117) (lf 7852630117))) (node (node (lf 1006739467) (lf 3178861) (lf 127555697705016) (lf 1006739467)) (node (lf 131403384938639) (lf 138548666662936) (lf 131403384938639) (lf 131403384938639)) (node (lf 112713566560397) (lf 7896026214343152943150) (lf 112713566560397) (lf 112713566560397)) (node (lf 139104127639757) (lf 1130537659237564472) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 117110136283283) (lf 12080930868) (lf 135254426697776) (lf 117110136283283)) (node (lf 135801968320663) (lf 12215189558) (lf 135801968320663) (lf 135801968320663)) (node (lf 52232641372183) (lf 1130485978969063432) (lf 52232641372183) (lf 52232641372183)) (node (lf 974963) (lf 1152999579059339272) (lf 974963) (lf 974963))) (node (node (lf 972878684850651272) (lf 107213927071788) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 8389107765) (lf 138552156323916) (lf 8389107765) (lf 8389107765)) (node (lf 1810525) (lf 118757658837006) (lf 1810525) (lf 1810525)) (node (lf 3293449) (lf 972867688861040652) (lf 3293449) (lf 3293449)))) (node (node (node (lf 13221601413) (lf 3408201) (lf 101165136543766) (lf 13221601413)) (node (lf 1044928033423917192) (lf 900814488306286608) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 1646665) (lf 1008906383364194358) (lf 1646665) (lf 1646665)) (node (lf 9003074085041038983332) (lf 138003206144036) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 112711552835723) (lf 3449251) (lf 17181491270) (lf 112711552835723)) (node (lf 3691421747) (lf 6715389545532692463640) (lf 3691421747) (lf 3691421747)) (node (lf 12322920488879339913230) (lf 7084369478396991160372) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 7449731119) (lf 140754334285892) (lf 7449731119) (lf 7449731119))) (node (node (lf 47832447000599) (lf 639043) (lf 1153055657374416952) (lf 47832447000599)) (node (lf 3825639449) (lf 116559775957036) (lf 3825639449) (lf 3825639449)) (node (lf 135804116164807) (lf 1130534357481406472) (lf 135804116164807) (lf 135804116164807)) (node (lf 7986913385) (lf 135249057988616) (lf 7986913385) (lf 7986913385))) (node (node (lf 999886538786652302) (lf 107214463942708) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 4228243487) (lf 918826693564137502) (lf 4228243487) (lf 4228243487)) (node (lf 6510338127) (lf 118757658886164) (lf 6510338127) (lf 6510338127)) (node (lf 3277079) (lf 1153029266142167052) (lf 3277079) (lf 3277079)))) (node (node (node (lf 10134560903) (lf 3424597) (lf 140751985098774) (lf 10134560903)) (node (lf 26941055082509) (lf 1008905279020367888) (lf 26941055082509) (lf 26941055082509)) (node (lf 128106595147913) (lf 6715398563727063498796) (lf 128106595147913) (lf 128106595147913)) (node (lf 16577847527) (lf 1130531060959739942) (lf 16577847527) (lf 16577847527))) (node (node (lf 81604190059559036492267526) (lf 3506559) (lf 135256305746036) (lf 81604190059559036492267526)) (node (lf 134702591025331) (lf 7527091320773662916632) (lf 134702591025331) (lf 134702591025331)) (node (lf 8929188018558074372242) (lf 7896071254737473241142) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 1990771) (lf 138004548747372) (lf 1990771) (lf 1990771))) (node (node (lf 118209782145171) (lf 774708756708950046) (lf 1108004268877463622) (lf 118209782145171)) (node (lf 833265998702641304) (lf 109963242962996) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 119311441666201) (lf 882790748511567884) (lf 119311441666201) (lf 119311441666201)) (node (lf 14020088509751603462204) (lf 1044953869933412360) (lf 14020088509751603462204) (lf 14020088509751603462204))) (node (node (lf 10773348927598900822020) (lf 1135023665269669972) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 141300197744825) (lf 783713201815928862) (lf 141300197744825) (lf 141300197744825)) (node (lf 193520556818524) (lf 882790749182656534) (lf 193520556818524) (lf 193520556818524)) (node (lf 3326245) (lf 107761669537806) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 1597573) (lf 3391797) (lf 972886380693209102) (lf 1597573)) (node (lf 10847144912192639614982) (lf 12885426192) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 97926090784102505085681668) (lf 9298077834343338311710) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1892547) (lf 13154607172) (lf 1892547) (lf 1892547))) (node (node (lf 110512261111943) (lf 3539297) (lf 13153894448) (lf 110512261111943)) (node (lf 26941189349391) (lf 11275534360) (lf 26941189349391) (lf 26941189349391)) (node (lf 1053954476615417994) (lf 1008900880974069804) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 1941613) (lf 138004682096688) (lf 1941613) (lf 1941613))) (node (node (lf 12013707411) (lf 10940039198) (lf 1108004266729979942) (lf 12013707411)) (node (lf 30239992635415) (lf 100066161770526) (lf 30239992635415) (lf 30239992635415)) (node (lf 121510330671253) (lf 9298113888429124780108) (lf 121510330671253) (lf 121510330671253)) (node (lf 139104664576181) (lf 1130538762373087342) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 101715094462601) (lf 109964250382408) (lf 101715094462601) (lf 101715094462601)) (node (lf 1466539) (lf 123158187999296) (lf 1466539) (lf 1466539)) (node (lf 2056413) (lf 1130485979371716622) (lf 2056413) (lf 2056413)) (node (lf 3162371) (lf 101164465455116) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1409392645) (lf 3506497) (lf 135249863294996) (lf 1409392645)) (node (lf 101716168335525) (lf 1008893184392282128) (lf 101716168335525) (lf 101716168335525)) (node (lf 47833655336967) (lf 864786797241565230) (lf 47833655336967) (lf 47833655336967)) (node (lf 7852564517) (lf 16510050422) (lf 7852564517) (lf 7852564517))) (node (node (lf 13624254603) (lf 3342701) (lf 135252279214136) (lf 13624254603)) (node (lf 1071961176664260750) (lf 7084261376612771282968) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 15906480269) (lf 7527136368864564609070) (lf 15906480269) (lf 15906480269)) (node (lf 15906676909) (lf 1130512371275055172) (lf 15906676909) (lf 15906676909))) (node (node (lf 117110136283269) (lf 12214362166) (lf 1108019656671526960) (lf 117110136283269)) (node (lf 9076626847213796245654) (lf 1376334) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 12618104422856248672278) (lf 1130494775062216712) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 7986667575) (lf 972859992011096072) (lf 7986667575) (lf 7986667575))) (node (node (lf 1302683) (lf 810743601377476654) (lf 1302683) (lf 1302683)) (node (lf 16980123837) (lf 16912449614) (lf 16980123837) (lf 16980123837)) (node (lf 6241820749) (lf 1062934733740933134) (lf 6241820749) (lf 6241820749)) (node (lf 3178765) (lf 6789149493632830849036) (lf 3178765) (lf 3178765)))) (node (node (node (lf 7231862348606289805445) (lf 3391821) (lf 127553416003606) (lf 7231862348606289805445)) (node (lf 1400875) (lf 810743593928343568) (lf 1400875) (lf 1400875)) (node (lf 57729259970569) (lf 954868685393788992) (lf 57729259970569) (lf 57729259970569)) (node (lf 7047274567) (lf 1071946881670430756) (lf 7047274567) (lf 7047274567))) (node (node (lf 918828891447050372) (lf 3375485) (lf 16376332404) (lf 918828891447050372)) (node (lf 16308936883) (lf 8264916047727113371672) (lf 16308936883) (lf 16308936883)) (node (lf 15034056904) (lf 864790089736650804) (lf 15034056904) (lf 15034056904)) (node (lf 131407344877742) (lf 1130531063107223622) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 47832447049751) (lf 14228676692) (lf 1044953873959944260) (lf 47832447049751)) (node (lf 101717107974313) (lf 98967723868206) (lf 101717107974313) (lf 101717107974313)) (node (lf 135804116066455) (lf 698136016963354636) (lf 135804116066455) (lf 135804116066455)) (node (lf 1693418338862825528) (lf 8707610875103090622472) (lf 1693418338862825528) (lf 1693418338862825528))) (node (node (lf 303139) (lf 1135006073083625524) (lf 303139) (lf 303139)) (node (lf 12953575599) (lf 1008898686111711262) (lf 12953575599) (lf 12953575599)) (node (lf 778327) (lf 1071941933398343700) (lf 778327) (lf 778327)) (node (lf 3522841) (lf 1062968268711362572) (lf 3522841) (lf 3522841)))) (node (node (node (lf 11208351879) (lf 3424599) (lf 14496858148) (lf 11208351879)) (node (lf 59926403915789) (lf 1008906378532012048) (lf 59926403915789) (lf 59926403915789)) (node (lf 128107668906181) (lf 8264925065921484406828) (lf 128107668906181) (lf 128107668906181)) (node (lf 16577781927) (lf 1130534359494672422) (lf 16577781927) (lf 16577781927))) (node (node (lf 783713206178758790) (lf 548880) (lf 118758262046756) (lf 783713206178758790)) (node (lf 134702591025317) (lf 9297978751853001097240) (lf 134702591025317) (lf 134702591025317)) (node (lf 12544308438262509879364) (lf 918834384776822838) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 16443662547) (lf 138005219836022) (lf 16443662547) (lf 16443662547))) (node (node (lf 6715326495144419672198) (lf 878301993499017246) (lf 1062977069904658536) (lf 6715326495144419672198)) (node (lf 499763) (lf 117659824472116) (lf 499763) (lf 499763)) (node (lf 123709622395033) (lf 118757658820620) (lf 123709622395033) (lf 123709622395033)) (node (lf 139104664527037) (lf 1153049057083326472) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 125905692598437) (lf 92369177477136) (lf 125905692598437) (lf 125905692598437)) (node (lf 1153027620231151800) (lf 9297942726354516951070) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 17248821471) (lf 118757658902550) (lf 17248821471) (lf 17248821471)) (node (lf 3260711) (lf 129751902421006) (lf 3260711) (lf 3260711))))) (node (node (node (node (lf 1597575) (lf 3424567) (lf 140751985033230) (lf 1597575)) (node (lf 127005338443943) (lf 14227767312) (lf 127005338443943) (lf 127005338443943)) (node (lf 117111747322053) (lf 9298113863140357341214) (lf 117111747322053) (lf 117111747322053)) (node (lf 1990851) (lf 1769499) (lf 1990851) (lf 1990851))) (node (node (lf 110512261243017) (lf 3260771) (lf 15838576688) (lf 110512261243017)) (node (lf 25841409253391) (lf 100065759117336) (lf 25841409253391) (lf 25841409253391)) (node (lf 59929625468997) (lf 6715425586424339398702) (lf 59929625468997) (lf 59929625468997)) (node (lf 13429788191944845590604) (lf 882806692436803640) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 7748434236364146507923) (lf 1597608) (lf 1153055656166457382) (lf 7748434236364146507923)) (node (lf 93696104730989123407855638) (lf 10603839518) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9003002018649834406036) (lf 1135030259721961550) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 139104664330421) (lf 140754334695542) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 119307280490633) (lf 783720897659125804) (lf 119307280490633) (lf 119307280490633)) (node (lf 2056363) (lf 116561655005256) (lf 2056363) (lf 2056363)) (node (lf 2056415) (lf 747682759824424974) (lf 2056415) (lf 2056415)) (node (lf 3293443) (lf 127552744914956) (lf 3293443) (lf 3293443)))) (node (node (node (lf 4630683653) (lf 3195205) (lf 972878684514353172) (lf 4630683653)) (node (lf 128105521160359) (lf 100066832859152) (lf 128105521160359) (lf 128105521160359)) (node (lf 98531217821732469624815622) (lf 864790095776448564) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15638241477) (lf 747687708499165220) (lf 15638241477) (lf 15638241477))) (node (node (lf 7453250302387237781643) (lf 3285391) (lf 127556503011396) (lf 7453250302387237781643)) (node (lf 26941189365777) (lf 8264852997332330070040) (lf 26941189365777) (lf 26941189365777)) (node (lf 61028197556295) (lf 8265006131814288850990) (lf 61028197556295) (lf 61028197556295)) (node (lf 139104127590605) (lf 1130531062973005892) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 7822230218758660702340) (lf 12885450816) (lf 1153029269094957112) (lf 7822230218758660702340)) (node (lf 35737953558581) (lf 16912810108) (lf 35737953558581) (lf 35737953558581)) (node (lf 135804250415315) (lf 1130511267736879112) (lf 135804250415315) (lf 135804250415315)) (node (lf 135805995245751) (lf 9127198728) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 10551816850382935736334) (lf 900827139535339566) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 1564735) (lf 123159664394326) (lf 1564735) (lf 1564735)) (node (lf 15101305037) (lf 1130485979774369812) (lf 15101305037) (lf 15101305037)) (node (lf 3244303) (lf 828739301008605196) (lf 3244303) (lf 3244303)))) (node (node (node (lf 2617319431) (lf 3359055) (lf 17181098006) (lf 2617319431)) (node (lf 15772000427) (lf 918829986595848208) (lf 15772000427) (lf 15772000427)) (node (lf 119310502125765) (lf 954873083440300104) (lf 119310502125765) (lf 119310502125765)) (node (lf 7449927719) (lf 1130504672680280102) (lf 7449927719) (lf 7449927719))) (node (node (lf 1171471) (lf 3473789) (lf 130857453863016) (lf 1171471)) (node (lf 1482805) (lf 783709903281045528) (lf 1482805) (lf 1482805)) (node (lf 5704933395) (lf 918833285265195060) (lf 5704933395) (lf 5704933395)) (node (lf 17248936169) (lf 1130534361642156102) (lf 17248936169) (lf 17248936169))) (node (node (lf 118207768879251) (lf 15033720928) (lf 1108004268743245892) (lf 118207768879251)) (node (lf 101717107875993) (lf 112161863598126) (lf 101717107875993) (lf 101717107875993)) (node (lf 9076770979996205891734) (lf 16845471756) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 2072827) (lf 140746615554056) (lf 2072827) (lf 2072827))) (node (node (lf 1351843) (lf 963877534855512118) (lf 1351843) (lf 1351843)) (node (lf 12819226783) (lf 7527046288075924013086) (lf 12819226783) (lf 12819226783)) (node (lf 778271) (lf 140754333892628) (lf 778271) (lf 778271)) (node (lf 3473695) (lf 1153056753933271052) (lf 3473695) (lf 3473695)))) (node (node (node (lf 13356032135) (lf 3391835) (lf 17181212708) (lf 13356032135)) (node (lf 95119232770189) (lf 1008911876090232848) (lf 95119232770189) (lf 95119232770189)) (node (lf 14564270217) (lf 7896017206044386557996) (lf 14564270217) (lf 14564270217)) (node (lf 1621353597059760200) (lf 138001057775664) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 95668115988614) (lf 98966985670672) (lf 1044953871812460580) (lf 95668115988614)) (node (lf 6936804533563976614036) (lf 8265006119719660945432) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 119311307530437) (lf 1135007169977630774) (lf 119311307530437) (lf 119311307530437)) (node (lf 16309182643) (lf 1071984265065775208) (lf 16309182643) (lf 16309182643))) (node (node (lf 7896026205551489900678) (lf 954870333990141982) (lf 140753059381352) (lf 7896026205551489900678)) (node (lf 516123) (lf 109963377180726) (lf 516123) (lf 516123)) (node (lf 1008925627905540248) (lf 1062934733606715404) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 9445872513899808129212) (lf 78074720927756) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 99517413499013) (lf 819738698689216528) (lf 99517413499013) (lf 99517413499013)) (node (lf 565315) (lf 9297969747952281223198) (lf 565315) (lf 565315)) (node (lf 1153045214564942040) (lf 1071941933532561430) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3391789) (lf 17181032462) (lf 3391789) (lf 3391789))))) (node (node (node (node (lf 1335443) (lf 3473723) (lf 91269397528596) (lf 1335443)) (node (lf 100617059360903) (lf 92369580179472) (lf 100617059360903) (lf 100617059360903)) (node (lf 8412670172896167502018) (lf 819749701456150572) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7315726437) (lf 16846225512) (lf 7315726437) (lf 7315726437))) (node (node (lf 7379454317793297612932) (lf 3211625) (lf 2097200) (lf 7379454317793297612932)) (node (lf 91276186993368266130636814) (lf 10201186328) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 12249124504285601153036) (lf 7379517380278345973806) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 13429788191944442740780) (lf 138003206307896) (lf 13429788191944442740780) (lf 13429788191944442740780))) (node (node (lf 46732801155093) (lf 13087637548) (lf 118760543928368) (lf 46732801155093)) (node (lf 135802102669479) (lf 138549069316126) (lf 135802102669479) (lf 135802102669479)) (node (lf 1761367) (lf 698134917183275016) (lf 1761367) (lf 1761367)) (node (lf 1135041812513849524) (lf 1152998479547695112) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 972861642219094152) (lf 819749701120606252) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 4362575925) (lf 13690847308) (lf 4362575925) (lf 4362575925)) (node (lf 1728667) (lf 882790748645785614) (lf 1728667) (lf 1728667)) (node (lf 3547567) (lf 135249326424076) (lf 3547567) (lf 3547567)))) (node (node (node (lf 11074084997) (lf 3211591) (lf 1153056754470141972) (lf 11074084997)) (node (lf 128104447385737) (lf 117659019165712) (lf 128104447385737) (lf 128104447385737)) (node (lf 963880284776317062) (lf 1135006073419169844) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 15906676901) (lf 882795697320525860) (lf 15906676901) (lf 15906676901))) (node (node (lf 42332338626565) (lf 3252619) (lf 14497136710) (lf 42332338626565)) (node (lf 1369121227842879504) (lf 864783497632940056) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 61028197523471) (lf 1008901980485697582) (lf 61028197523471) (lf 61028197523471)) (node (lf 1957999) (lf 1130534361507938372) (lf 1957999) (lf 1957999))) (node (node (lf 17044108140563) (lf 13691543628) (lf 1098997068683182136) (lf 17044108140563)) (node (lf 4362543159) (lf 105564659515436) (lf 4362543159) (lf 4362543159)) (node (lf 122610110881943) (lf 138003205914632) (lf 122610110881943) (lf 122610110881943)) (node (lf 135805928128694) (lf 14496628744) (lf 135805928128694) (lf 135805928128694))) (node (node (lf 86441664369572064459407374) (lf 1135002774548742190) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 532543) (lf 783718704742776862) (lf 532543) (lf 532543)) (node (lf 16980353229) (lf 882790749048438804) (lf 16980353229) (lf 16980353229)) (node (lf 3195157) (lf 140746883989516) (lf 3195157) (lf 3195157)))) (node (node (node (lf 2617434119) (lf 3490127) (lf 972878684648570902) (lf 2617434119)) (node (lf 1417261) (lf 1008901980485435408) (lf 1417261) (lf 1417261)) (node (lf 15638012103) (lf 1008922876038611028) (lf 15638012103) (lf 15638012103)) (node (lf 16040927463) (lf 1130512369261789222) (lf 16040927463) (lf 16040927463))) (node (node (lf 43432789811215) (lf 3383707) (lf 135255768875116) (lf 43432789811215)) (node (lf 93091568025198314593337380) (lf 7084360455804573614104) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 16309199059) (lf 1135006070466002996) (lf 16309199059) (lf 16309199059)) (node (lf 1941737) (lf 1130538759688732742) (lf 1941737) (lf 1941737))) (node (node (lf 118207768879239) (lf 16912769148) (lf 1153051260133146692) (lf 118207768879239)) (node (lf 106115288604825) (lf 123156980039726) (lf 106115288604825) (lf 106115288604825)) (node (lf 119311441764553) (lf 85221546786828) (lf 119311441764553) (lf 119311441764553)) (node (lf 1711436585663037532) (lf 8707745983091911983112) (lf 1711436585663037532) (lf 1711436585663037532))) (node (node (lf 1351717) (lf 1008913531800387648) (lf 1351717) (lf 1351717)) (node (lf 1441187619047702584) (lf 6641611579735509680158) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1843297) (lf 747682760361295894) (lf 1843297) (lf 1843297)) (node (lf 3195173) (lf 90169483231246) (lf 3195173) (lf 3195173)))) (node (node (node (lf 9739988966106397196292) (lf 3539291) (lf 14496874534) (lf 9739988966106397196292)) (node (lf 846771849111306380) (lf 112155421147152) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1663051) (lf 8264961094718503436332) (lf 1663051) (lf 1663051)) (node (lf 1049465172316979368) (lf 138001997414448) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 26939175854089) (lf 10201096216) (lf 118758396264486) (lf 26939175854089)) (node (lf 9002857884217955877012) (lf 9298077831044803428376) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 117112149942421) (lf 918839882334961728) (lf 117112149942421) (lf 117112149942421)) (node (lf 7852679221) (lf 1108013062084804712) (lf 7852679221) (lf 7852679221))) (node (node (lf 31337759301641) (lf 1134996726899245086) (lf 140753864687732) (lf 31337759301641)) (node (lf 1548467) (lf 117659958689846) (lf 1548467) (lf 1548467)) (node (lf 761931) (lf 1098963530625744908) (lf 761931) (lf 761931)) (node (lf 210014640521278) (lf 8707502790911056789516) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 8412526040113757855906) (lf 1008889885857349648) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1614019) (lf 8264961087021922041886) (lf 1614019) (lf 1614019)) (node (lf 106994141370981130044981282) (lf 11007123492) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3506479) (lf 882783596853985294) (lf 3506479) (lf 3506479)))))))
set_option maxRecDepth 524288 in
private def p36897 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xbf6180837f05f9485603b9214a61f056c2ee855498f7150421e4c7398f633541d48c7298f70e8c1cf83a118f505de8528181204d05ce0bb801302e54c361de85cb24f91c8e08681308e3f1c8c302871ea61716cc060927f0d2a09cc46b87f9917a1fe2684c7050e123422984c64504094c1e1938321048913fe27f85a4a60b02ac06553038dda1c720e5c38306fa176c0e5530187a60ca297fc10d02e14bf60608ba4914b209445241e5839e00c413781e4a5f702ac07952f9815603ba97bc0ab019d1d0e3ab878c8e7f1cfc3068742a3a706bc8e985a4a5eb0764116c66f04594bce1e7922ca5e303cc12a80ab050d4bbe1c48280a5db0e041c483f0904723a41bd883310454bae18b92e991c6205e4638816a5cf0a04144825501994b9639e873b064e154a971c3210aa54b8605580cca5bf06cc06652dd89be1be296dc0ab01e10b961728130a24f449c89052d983b6095401152b180b24ac296bd19b06be04c296ac30b041d4b4e1e783eaa5a3005430d52cf8cba10d61fc8434a59b45f43a69140a5970fe40318436a5930b2c1cd513d8e9244f2963c383072a09fa962c1d90cd6186a961c20f258346dc3d152bf822a14e427352bd846a19ac0348228a57708ec13f4a65a57629a43818a64a5771c143848a88a573020c3efc7df256f23343d24807917e201a95ac677041a4ace8db889c9007232c40152b187f210d404188dd907a232c3d1486391ba237c43152af8e8e38aa956c013003203c2955c7471d254aa612982a8a54f13bc46a8867918e219a952c3ff08e24a8e0208424a543186c3ac86f30b4907a60e7920f03d10f761dd83dca53f2354462c7510f371e6c462529d8b5a1d7a208c3f708214a6e465883ca533073c0f2529780ce026a949c75925254a563d987e0a5271bbc2d2529185b2189401a81e6a51f094c05880eea51b1c5c3ba528b821a04ca944c4810b56127206ac15b0bba0732068c0d1001203528dec3d523794a1e0d583c3028606ea942c1ab078e03940de526187764982941c7130e1a186a940c72b0ef549fe1d486950ec949f62f383e124f7222c446882e839306bc0e452798b52178293bc52f0eef21bc3ea43f58b7e1dda09dc7570eea1ddc376863b0c3504d609a800b02750fce0eb803f0c860bbc11d820281470fd41be83f28143028c00380a0a4eb012c210479589ca008400985550aa619b42204793800a1e543c952738d12123a222c075088949c62f3878124df467c44147cb918e1f2a222c4010a9e19b42225127a2321d2c893526d8c6e107a935c1d9063a08dc115525d80b2040492e9090a4d318940f2525d8202015c028925ca48b1004922525da0f219c492e52678a1615ca286c541088513f627e850d0b49492e193924aa4cb0b4c1cd510f8e96443a931c2cb065549861d183e0903322dc40c443f880210fa92fc455247d497691f845d2125496e1ff81d7009a008a92cc4dd0b49495e22c9246a4ab094c13f47bf919a1efa458c8cb1161494e6d98db10b494946926889ea49f191402684229077220441d524d919a1f7a925c6ed0e8110fe2a1845d087d492622f92478cc648fa922c54308ba110a3f3c10d00920bd409b47998f321f9a05bc1b3016d490e05980f0a483100421f523f8802110291ec669247719c41555235880248d2918c1ed00451e7e3ed85e70f3e223a3e8d2310fa148e635f82aea46f130c8d7c79d0fad21768d7885ca46b19c4220523383b208b2918c8df110548be092812b004548b612982aea45716ec28a522988021112913d2130bcd48960ec86710459488e26e851aa44320e43d9c8bf0f65487e1d783f090af237c42b47c1916e1f02455c8bf11554876376871aa43716e41d992198eae1dda90bc8cd106d4856338822a90d7237c435479d8f3a21723fbc8d30fed484e4688884a42321ac46f88ce90e72234439486f8f3621ba907c83b11021f92906c3ad23d5482e0ad81a4a41320dc466889ea40f06bc0d980f0a40b1c141d38762901b237446f880ca407094c15552018c021cf28ffd0c90e9a42928fec6670e792fe61e58bf8a3f7467c46751f9875a0faa8fbc3ad23eb0d7c1f551f386b646628f8c333071e0aca8f7c1db03ba0e6a8f6d1e907bd47ae1298284a3d3464c3c051e78eae0ed435d8778a3cb1d1c86451e380ca027400480f0a3c301b407847a18f42204c18b51dfa3860f7a8eec79d0f7204128edd1c307b947661b2908ca3af07ac1d8827ea3ab03b40e551d3822a07228e8c829101f234c40751cf880610142d251cd89a614ba8e5c0c903ee0a1a8e4c2cb2389471e1d18b9ca38b094c1d8839aa387234441451c186ae06928dfc12d034d46f60d78159039146ee3208424a3731f748dbc8cb0fd146d63bf919307c503de06e8fe281eb03d400880f6a36723a41ee88318f3e20c2400c79f100146c6396877a9123174c3c047918f2222442ff51af917a23928d6c357011605740d247fd8f020a8447288bd0ff946ae2eb87808ff7237c3fd51a9835e072a8d3c4dd0a2d234646988d0a34b209c8d1c8df0fa1468647387d9911a1f628cfc8df11b946762bf84c4a3370d648ccc3ab07d5465e1d88280a32b0f848c9c8dd11be209a1f2c5c70bcd0f8e1f2836d07c546460d585cb077a06ea2f5c097034d17a62f5857b0bd1463e19e83b907c5463634683950b49) (ReplayFast.packedGroup 6 0x4b9631e8422a56b1e2c051528d87aa4a062ed91a8a4d321143f9820ca3ff19ac11451d58ce2110a8c6c663088504568e78114a27b19bc972510f80ae4c5a882c6512569237e30f867691a7195499d48cd87524c2a465d10f2209231e3ad918c917b47fc86748b787fe4eca44dc0532719226602b933e912f0ffc994489580c64d62446c3f92649222e031937085cb043c17248818e8e44f243fc1cf24d121f63ab928c90f7173c94041b7835606da0dec1ab0379078e0e781e283c3073c0f041e7839e079a206c3f70819103e1fb840e882b0fdc20a41bf835606fa0ddc1ab037506e60d581b884230744108420983a2082221bc3f9086d08360e8820c84170744105483387ae475221cc3f908711f6e41987da8f9f20cc3e747bb90661eea40ec88d103902a644680a890bf22344454855911a217a412c88d10a91f3644687cc9013209440447a9904a1ea2243c881090d1e5e44087969087220442147c991021f223c7c8bd0f1d214e45e8852909722f442547b9917a1ee2424c8c71091204646388109017234c40547ab91a61eaa427c8d3109d207e46f881e9027237c40942c9916e0b223d8c8cd0f61001646580048bff226c2ff4879913217fa43bc8970bfd21d644a85fe8b0f21fc2c3484d90f2161a410c87b0b0d207e43a8586903b21f42c3480b90ee161a243c84d090d0dee410837a8f5b207c1bd47ab903a0dea164c80b059102a63d680a88f1f1eac05440058f1e00123cbc79700094dce02e9372a623066c988534380c64d0a198c40106610c062008300a613075c98452bd83b24af296ec75925b9079631581e4a57f101495f52cf80c64b3a06ac1af01a949ce201927287eb1d5c1fa52858baa4a1293ac3ff24e94ed61e791f8887f01d421f526d87fe49b2922c0752489045e0d881168df31d6437c422983b208a2113c1d9044d123e201848e840b075c102420383ae080a0ffc1d703fd08060eb8200844b0764112442187fe1082213c3ff084d1a363ad868c8eeb1d5c3ba47738eae1dca3b8c7570ee1110e200844285ab077416a44e7880a139a0e3c1af038d07360d781cc838b06bc0e247798eae1de2211c3ff0845107e1ff841ea6ff19b49bf526b80e649aa912c0772449493e1ff924ea3cf16fc8f353b3895a108a9d8c38f07120caa144c4dd0aa10a0e141838105114ebe22d923ea75b19b491f53ab80d64ea6334923ea74f11942008541066112c631e84b0a3930f4c8e453a585ae04da9a6c069046a4d323f9c8250fe54e8e2c58550a7430c641cd539f8cce4cc48fe539d8cce1cea95ac1d105264ad2959d2b30ced4e6e05980f2a73317249385397801203ca9a6c1d9269931ee3368c7aa72b2214432c8d310c94e4e16b8120822b4a4c2d2811509cd143e08885a489ff143c27f441387ee104a107c1d1041d4d8e0e8865126c54e461d9839aa67707449b9829d26754e3e07d8082845b01cc0ec832704594d2631d9348a42b076490a52a383a24a8a90ac31d24294e36328933ea71701c491453898c46192c33b53878202020a96ac6ed0c824b529a6c66f26994e16337873a914b1ea44528676a70722943d44837906e02129bac19526e91536960807e8a1b153428653818fe617fc412889a89f713ec2d2537f880201d42a7844291271b242ff88b3119a224a989c05f26254df62dd8516a6f7198c220c40100d6110245fc6810d9122a646688a88f6b232c3da48b5917e22d29bcc26d0c5212649b053778fd20afa160c1d105814dd601e809e91771b243f9882511754d0631b85092681206e46f881b06f54cfe0e8933ea6e7195425f8434a6e30c249a1536f832e00f404d536d8dda1cf29b5c4010cc6119c220451d83b2485228cc5190b161472212c3ff08491ede21a80e981d21edc4204803871e0aa2160c20d05821fa640187e8a6d30e0415453678cfe181439d5365879a0ca41bf83eaa69f199411c8473269d1f0e46587c2a6c70c2410744b187fe011c258408983a202229b0c6810d354d7e0858152a6bb183c3088022a6b70a2c079535987f20c4c9929343266b4cd442144b18966108a253c4b1094e1692286c5470b49118e200866108c614329abc16103494d56378839aa6a70c8c192839aa6a3233444985fe84570764115534f8c6e19fa96ac51105e21c82044c65b25a9021e043800101114d3618f822aa6970fdc0168412a6830ffc9a053498dda1da438d52b784b60e6a41bd2b7106d4d1e0e8865b0626083a9a2c6ed0e754d060259340a687074432e820ea4d71994935534188de1092961c1d102fe0c249618086a67f0a44106533d851603e299dc843266a083299cc04325154cde00380170c82141c212483d907a05fc46587a301094cd644087f0a667199c3a293318c261b3a29fc53f0a721692951c29304191566200845b2545155e2ab85930ab14cbe03b9234a65b1584995c4dd0aa94ca637686410c354a963208507254946ee1ff91baa64f0c4c98a53258cb214a421b5323914602143d3c8810f4d4c860c88067013d0cc6336806b08850cbe197838706614c7e01d92f6a63b18d433f5291839e4a4298ac1d126291ede45f87b6a637002c003816ea633001c0b8531783a208349608084a62b194402f820e887b100421e531383a2042c0be8309041e054c3f787c7916e1f1a988c24108f60282180c0710881)) (q (ReplayFast.packedGroup 6 0xebc90c5533875e1e241f843ef87560d6c1f75531a6fe4754195552faa3623528d5c3cb235554b631f820085430a8440084c4aa570f3c8f955298f124862411c72d058e208c3bf55278de6139a81ec11f207954963c191a1037d48e606b923890c316d4430552384260aaaa90c7870145547e1ad80a28ecf1a542d98766aa3b16cc93f449f8902127aa8dc86709e1546610f9300aa2f1abc352861aaa2b0efca76c5cf29d9544e3959511877e1dfa9f3c3cd27cd543e1e683f0aa1b21cc297550b86a60faaa84c8832a0f467ca82c5c9292d218e269872b09e2218c3bf55038ba2467ca80c3cb29d953fe16582faa9970ed4a6554fd8c7a10928edd1db0ec553ee467919f29f3175ca4b54918b621d44a488762a9ef120424d4811874e2042a7ac3c30ba2053c39781bf062e53ce40b87d4a99716e4a6554f18c82108aa77c4e1022d532e3c294caa9db1cac3bf54eb919e4812a74c5d501ca06faa73c27f29cb18fc101481185c2204446a8762a9c70d7c04581a4a9c307aca6f87690501537e0f582f8a9bb0eb4a5154db89ba154aa6cc7090ea1535e2ec85650bed53563968750a9a7120426254d1825a0beaa67c06f00455336045824ca9971acc90c54c98e5a52a4a4b54c786821cb4a4b87032951027e11d809ea98b2e74a61c5b1240946be8d784c4a983176c8de54bf87961dfca5ed1a1037952ee336843ca973174c240885ca96f4a4c39054b58d8e1e02a59c8e129632344902485d8f02217426254af871e0a02a56c5b10e061d8aa55d1fb0ec552a63a894a78f36238a412c82511cd529643384eea9470f3c1f854a1879e0abaa4fc42b0a61527639a877ea9371cb40a38316a933174ca4bc3c50e5a1dfa430c5d910c152562da85f6a9270d7c05148618aba17da400c80110c152463cd88d4813f00fc04f487390e6239aa47c66d08815236392877ea917209446c54898c8607faa43c48f0b49235e46b8853093d46661e6834d2331521609e87250659520e10982a8a5ff01d4920518d879a0d541f747ad8f721f5a3c7c631282d12160c492fe88cf18e4188c03f04010c3e233918c84cb014c07f807e84c3073c1fc87a50f4649348db929b25324d0c21a843704ca0984188830f02961eb43c984850f1d520632e820ca7231c8438d82cb27214ae6a0b8101257151fe22a9478a7d301bc9f4547d8056040495c9462a8f7021492e8086a8f301c49d453d189da4f423fac6210ced141690b805703a200b431187930826104424285af098a1e74410429b80de141214bc6250056194402987a50f4649348db887f03ce226c994820f058e0e9414b829b10361fd41395477808a08020f0c2d903c1513e322944ea8730124a1c53a58c624e92a3ac5dd235151ce0038202a8e30e6ca37c6f105a951b6322804d14f551ae11491c9045551a6024864305ea080aa33c047084151962568469249d518e3129416a8c319140268426a8bf0f348f9545d8c9e1134015945b8c4a5132a2cc02d0109515e30986030e415156312864b275e505a9c7c02700a64e3aa29c22f040548561179214a8a3150c22b91d4a89f0134212544d914a020aa25c53b0a6a16923f1c7e303cd512622a88b6a88f12b497054458c4650f2a21c50924e9510631b846b116d50fe02693f2a777012c9dd48b7808e22daa1ec413082216bc269943b893e214c41053f384664fca951c657254550e611e8639286f0bb4101543580ee495aa19c657113150c603a9246a85f18c4208445f8cc6117aa12c657004e03eca12542d89121a32a15c2cb065950a6036935a8fc71f8c09047c18f821fbaa13c63708de19faa12c29d2847020c960820c88bf117c18054218cca19faa0fc07327e5237633882288103014c9b988dd010150769cb809aa83711dc050529783224a5a281c5030a7d506603280ab26b5505e01882672531505601b82d903cd11ee23d803f047e4c82a09c05f0612083aa08c5432771503e3218202a81b0b2c1e9832ca817144ca04c5890aa9501e300923ea80b0ec48f55403825a469aa00c157022d4ffe31c8200a7fb0f3c8cd53afa49a4fda3d9c671275d030e3f087b301854fee031865d25454fe690b93f7913e19da9fac03f0505483e3189299241e104a9f9c6650c7229ee1158229040647241004a2b8c8a080a4fdca7b13f6051451553f1875a0fac9f7c38905094fb6020846d01394fae3228200a6d701ac9b547e38f821f8a9d2c0390826079c27493a4a6b7197403191b726b608329f4c2a723ff19ac9194505854e47fa27dc50509f5492e337924aa7cf0d541f553e5879a0fb29f1c5e510162212074c05d26e60a5407453e185960bda9efc25b0c3514462888426a44318a4053803304da03149108410a7bb144c09b536380be4d8a9edc2f10a254f661e783eea7af16d428a53d5892210329e9c685112d4e76376939ca7a318b420953cf828e10da9e6c62322094f2e1be8332a79318dc21153c78cc219fa98bc309262d4f1605780cca6cf19849b353c3997a053c65153c1847201a404e53bf8cc24d129dec5db038d4eee28891baa77301ac920518d80d646329dbc48b016d4ece7218e450b4947c61e991f0a71b0e3c1995371a4124c929acd3250c4600dc44f921708254cee3278434a66b016c9c653298ca20832992c6230ced4c5e967930ba66a4d0a934d269259d) (q (ReplayFast.packedGroup 6 0x186c16c86e7133a319436287909aef192c33b8447089e11346b38d6b1ade012ca2891d5244a35446a9851f0606350e02a817b26bd32261c18395050a06cc0d7957b183525a61c18395050a07fc7128e4b12d226846a78295167125a62c885a3092a010425a8383072a0a140ff8e251c9606cc0d7896903ca1f84455880726f226e40778d9e93730a5407e82be92d301040d981af1c7e1264634829501de36524b3c0f924a507fe1c18395050a168c0d885910366496c25a81ff1d7a26646bd41ff8b22168c0d981b124b612d424a8049007e00941c18395050a1a044b489b91ace347c6a8862912ce357411486490cca07fc6b949b984da26e424c8c690d8e32224dcc26d1a6a04045194969809200fc0d981b124b600944b4826d133234d46df810113723964149865700ae0afc4e1c7e9041926e60d981b124b608bc1198e971d6a060432589b911be4e0ca3d49b987160e44223844d1d5a3ac491291d50ce249144d3c541065926661368499168525a63408049007e06cc0d8925b004a359c68f8d510c52259c6ae82331ae6192c0ff4967836606bc149865700ae08343f687f1116a1e9c3648d6f01f2353c25f82651ad605ec21f8d52892b0e0c1ca828503620e2c0d9849512ce075c0ef925b13723b140118401134e25a4136957f1af6359c6b58d5d2afa0aac1498d73047e19f468f844b136d25a62008395071635dc7828eb91da225a41558e690526248a4b4c655006608c41198d431de6040422580592b09259e24a8383072a0a140d8838b0366259c4e18969055607640118e4b123d25a672581b3035e26644b48f05052a03bc6d74969933206cc0d780f9036206cc99e81d900460ffc4b4557b852a03e46a74e4b9c9655ec6bb49c392ce12541c18395050a168c0d8838b0b2206cc25a83ff0046076415589a1267a266472589c31aed392e133826d1c954cf699e8295052239b299ec5a30b3216442cf8d971d130a4c92949a1836606bc07c4967892a0e0c1ca82850b4606c41c58591036606bc7448d5f1d1a38e44d0826f096a0ffc01181d90556394c4cc829d01f2366a24ac383072a0a142d181b10b2206cc0d784951d12357c7628e3904de268425a83ff0046076430889671ca6260499e81e51cfa1f7432e8063236e083414580f9134a03946cd49a19c7209bc0d881b31342126473c83ff00460764304842308da11ac12389809d8b357c74485a3036216440d981d724b6008c25a8e790932250a4e1cd5d1a9e35641488269133126e60d881b32b05125624a8383072a0a1476281b10366269c134826d1ab2075c011826d036606c41348d5924b616442d184b51aba0e541c592070552353c4e182910d2a26e24e1cd5d072a0e0c1c585910552353c14886db2432270aac1c20103ae181c01149a787060e54142958293470ef41ef49a1836206cc4d089a3004525a60d789a7134625a40728d9f0932353aac1c1b10366246c48f8022892b06c40d98d77092a008c0eb8e4b04ce0e0c1ca828512354cf691f845b08b2091a24ac383072a0a147628e691aee1afc0d981af07fe100475c8ed10066197403184951c96099c3189299267a1f7224ace6908023b44031865d07fe3ae40198607036606bc10084951de608fc6a181010896020c3d1933da36e4cfc99e44959cd2100476880630cba0ffc75c8033072a06a41c584490c46560c41d88430826104421a84370b5e125426985cd1016216426280d705220aa4491558380c619740d981af0fe24cd499ec20d267a36ba762c1b10366076401183ff0802181c7628d771d723b4401995831c96080411882331a863bcc080844f00b2193cac2c6232899560e133891e9d8b16442d183ff096a1004abf82690c56268c7628d671ad600e436c8d730c9e1124ac0d3af10fd3b1624c83ff0db63b12abfc60708020ffcabf826d123d55fe0d88d671ad635643148201045e08c41198d631a3e35cc016844f00b2193c33b889f1146485c3d38413010a13a40bc818102663542abecd7b1aee187c1c18395050a357c0d8838b036635741558293133209a46ac81d724b6008c6b384011ad6018c2249104933306c40d98999132a008aabdc2691ab107fe0d981b124b6359c012803f0092347c6a8844f26b219dc27688a31afe1e9c321957b0302358c11781feaaf706cc0d7826501e2353a43ec5bd076621f2a36c67100ee51b20ffc2ef03fd1ab6109835704951a8e35186ad0c3555e620284010aa555de10b8672aaeb1d6c34485a4aae705940b58022aae313742af85148d571aac350861aaadf1c3c38a861aaadb1724ab5d5052ad349bc2f2555d84a20384aae556787aa17740b681c8aacb18343008720aac70f540ac81c4aac317740ad81c6aabf17740ad81c8aabb0adcaadc3c90d8e1ff2aacc6b10969555e36b82aaaaab037c0de95538fa217a23ddc7bb111d55463cf81bcaa9f084c15648d78d0e123a278c4d309e11d9e2d988d70ecd09ce1d082b504e55536321820485630d5c10c8242855b0ac41c482aca4ff16ac93f554b8b56489c93f427384a209caa80c5d12a015526109832eaa8f0f4c10994d9a7620aaaa53c77f294e0d14a6c5545a3261dfaa94c5b92a51550e1e782aaa9eb0b1c19d80dd29e955063378226aa7f16b4902553d8f16524aa9dc4e5022d54e61e791f4aa6f0ebc3c4918caa6b) (ReplayFast.packedGroup 6 0x3ad43178ef71dfe4f4c77d4ed98186001cacc9433088e3b346b5844f0daa3b62611cd59258e039c06180072b1a38840d795bd0fbe3c14a1995851b46308c60d5433889a112c7718d1f1d693c16ac680e71ab256f42d18599018601442c8859f01061e8c94d8a351e0a38949d94f05ab1a35643ef92c701860144ac681af1e0a51f41338c231b5538966ca93731c9d1f7eacc8e7d1b363a14746864b097e4ac2073c079018601dc0738247071601c41ca82a900a2001c71086d51c4a1f7c7328e371ca63574a198e589c4b115471247df818601443ef8e8d1dee393c6bd8ebd2867113ca3e47df9ab24b1c06180512b1a4f343f887a70106571414e8c1b284a1f7c2279586a84b3a142278e78a79b195c951820d11370a746cd40e7818601c403b807500a2563403c8e212b82092c36a93db01ce3a3473c8e531b363a146af844f2849039e073889b1b6236ac6cb93cd1b3d226eae187a30f4e46dc4519583113650cc77b55839cca39b49c48e58a7b71154adf40e79c42111cadf92952b8a039c22795971cb2379c9ed889b1b7e1fc43d381fe81cf571494a8d731be63994ac180a701cd57166d5844f1b3d039e0738ee30f464f6c0ff8dcaab874e3c6aa55c1ab823a146af80c300e2366c03b8e5300a23884ae194252b7a3a32ae1c447089e56fc73c55c181860e2c038839500ee0aa4ac695bd267a28d2adfc4ab249d56f636a8e20ab771b5477b55b5808a56d2adcc161034156dead9958cab6b18fc13e8200ab6712bc96f55ab836656ac06155b1991256229e1c29d097e4f0c5f355af80760262ad6c0070076030aad5d2df0d6a032a3f1c62f05b61f8aad4c29102fe0c2413292c104114e0e3209382ab4f011c25692deab4b0e541c181b3019a03440228280ab47112c21a55a18086032a3dac03b013917f60d881b303b201dc011414985da145a073c1d10f6a46dc106820901ce17f40a48004ab3f15bc2b2843c9333266491f559d8bae06f2725ce4b04de38e2acdd1a507bd5666742844d1cf9565e2278eb091bb01dc46e47f98ff220b26f7c1451bdd56562eb94f923424a1a782cf051ae5564ea31896992d20afa611cbbd01ca308aac8c49918d14dde14993772545563e1948309185956360618e071aaa03f40808d9100ca34a2ac5c6e107e156267588ee308923b22061c0c30dc238ca644c63d008211b46444a499492383a9d7d4630c4a4ebaac3cd7304ce39223efc7df1acd56162d185990b22167c6b582672765560e6d582911cc91f7e1338e3e83c31f7c0f049678b460e542cc838b0b22167c0d981af0556259aabfc161034555f604192c12545153602b854d25454f6e0d8804905da0664098538388d24e0a94ac027005a359a91dd295018948d68dc92a29ab300ac0138d589a73111c22593a91d9934d622393a91a6a113c22693da9a6b34e42248d349dbb0a5491a8b229db3040401385a30b3216442cf93b31d5a3b54764826728c618f468f84ab0096107c3f087e51b86141c40387a71db20afc0ff874705160a4c6f58edd045a397207cc395071606cc0d780f924760c02abdd38926e6367aa2ecdb11b9e37dc44d810b02f639b40a983032465513677493891d61508602980551b4e49146c653db9d6212547565235a46a091a9c1c507083d4d7618e824ca4433ab47798e3e9e0b35646b58ef380b25172768c06322093b1605380fd01d312fc07447b780ba1eda75cc059086d39a634292c49c7b06c42c8859f02664f6c0984e258c7a32226eec31f0e7936be0d881af0a8605c268fc63d08d232262558422933306c40d9935c918f18dc23794208fbf1f7c03f40c39c0e030c710449588ba4ea20ffc05502f601fa061c383072a0a1424a81ff018634a446380411c1e16442d18041096a2662524ce1308923872463c0251a3e010401f8d671c963564463862910fe493444f8d6f08ee4ea46b584490c9e19da061c1ff018629246b58669247e11746b74a49818607fc24a8025240e353c07f88a5118f1b646b940c383fe12540128383072a0a140808c89118e030c45289a1a40e36aa452c0590c3e1134327944c818704041368025014e22944d08eb5009a392406181e4934304042258a48914b187c226864f114a4e3a463c0251b5e04041368ecd1bba1e943f58805057e0a2c463804b1b8626846d1933504ca39740bd81810cd648cc6f5831d1d35231e2d18591096a231c7564ddd8c3e168c0d885990b22167c0d99217249a07949d9925b1d5a126422784109b5f04042d185910cd248fc223845508ba12d46d7920704da231c6cf4daf820229247584d77836606bc15380f899131b640ff4a49893248824cec8ad107610424b4d24d1009231e24c8a4883ff0e541c581ff240e0aba373c31d26350b660d881af02f206040bd8e3d1bba0c740b741ff83fe0b646ff46c58b96554216cc2d912d207fc7128e4b036606bc0f287e1100e26e436280f91a411b1616c81ff0202392c1c18395050a281a16cc96907060e54142849503fe389472585910b32168c2cf88c7004a356468f862b25321f748db8c8905b23574231c05725450b663408d590c56009494c924d113e1f743e181cf001a003c6bb8d730cca08dc16c8d6707ee118c3c886e70cf6186a231c6530caa360c6b584631add0b666b18d59039e003400783830722012c31b8d5105ee)))) (q (q (ReplayFast.packedGroup 6 0x18c469489b810e11dc6944895810e34a23efd58d072a0e0c5228a35047e09fa3d1c0390c624a6221cce7d00c63a340d7806500ce366c9e68de1097e0a743f88be71866210c0458439028a2b5a24ac6df1c410a5e35a80cc810f388436f8086843b005c96841a98caa197473640f98cba49a2074c6312829039e505811f13d5021e03c8e21072a0e2c0738087088e12c4a1280e9089a113c7568505000e011469a8ebd01f20abc76e8d9e81d3021c0738e21088e12c4a128eb52b663b8c2258ecd005a111c1ca838b000e010c0748d391b963bdc07c8dab055e014c0d4807f0a9a1e8c73287c30ce2475491292450a3e0c0c9af8df2835305e40bd8daf1be5052e0eb8045004503a607f89a0810f387407380791c4203a42008087004a00b401580290bfa12540a540879c421b5407380e9010e06a420082970bfa011c02180451cf2087407f92071b3d0a5e07380e9010e06a471084951cb2481c02b8e791b3e03fc14b8082892b18f4a2442979cf24cf414b41a983523882043c0e71c42021c0d4c0072b65021e71086d5010e188c20380e901ce01e41ca838b055606a47298e8d0a0a01141238e8108ba03e444d8c308353481c99e81a900a60a5c16cc0ff01050a5e3d187a7236e228c99495828353365c14b80572209021e074840101ce01dc2fe8043010e381c07f81a9240e362a0d4c495080217f4022867100ee188c07f829705b2192c44f88a326b249343d381a9010a481ca10449580ee35dc24a8da701fe3a02043c0e701d210042fe80450086188c71080870fbe4e2436a8dce8fbf03a420085fd01ce010c0228623010e1f7c3d287a3242e49348db87c3082656f403b84010bfa011431181a9008601e41ca838b240e0abc46e9225049a0d5c18e88951d02117454d48958ce2508403b840727125134a2e845d0a3e47523efc4010bfa010c0228623010e19c403b808300a650846bb82d9a7120a5e2d185990b22167c9039252810f001c44f88a3242e49343d384130106021c02a8179035236d46d78dc6835306a416c421d835e38fc6df86251d7a192c33b889f114649343d39291010e07fc74b81790dce379a0d4c11f03cd052e71f8dbf0c7e56d413e820505da092a074d5bd01ce3884074814b1cfa3a3402c95b3004a193c05c8e210352011c0228e791c7212bc068825f10fe1f743f2929b107608720a5ce210b4616642c8859f01fe052c14b9253097256ca14bc64f1c420a5c25792df01a20094023804504be38fc3129580852f193c02c80b9035200b49c4889f113a485c94d821d886a10dc25d84b72889052e7108ed5095e56ccad380d1004a0114756825f1c864e24928887e81d3039c0d881af043a076414b80e902963b5432587df2712188c44f88a3242e1e9c2098083010e13a4028805502f237ac0b7831d1d36060499c8dc28fbf38840d881b31d5a0ffc023802312ce0144a2d414b817238840d481b300b2193c95880830f4a1e8c3d39217249a4a6c45184370296308c3ef8ebd112a12cc43f825f01a51f7e2e686230fbe1042611c5cd017206a402380451d7a393c311942f0fbf1204a1e414b9c424e24ad98047008a4882074c1d91c4206c40d98025000600b4015889512ce03a43ef806f00460ffc910827d0295259e2d185990b22167c0d993b312ce3ab244ac1b31d7a259c72747df8366367c4b38d94852f08740738e2103660a5c3ef802518450a5e0379206843b0e541c582ab043a015c14b8e7d1d1a234c44a8d9a984700b40158e791c72259e259827d01a522560d780f48973001c9034297843a015c07380b9035212e42828007004a01140418e4f052e259a282d5b31c4112e602b8e2103664a8c9bb87f104be1e9c0418025029508760738e21036639747798e3704fa01140a5c4af01a5039e71080c32b1a001c02880e7043a01bcade88950296357401380830f4e228cac18d1f1cc1052e061821d00de56f471080e7112a308c03680512b1a19440a59295004e00a46af8d6b1aa612e46bd8d511da24b0c3108d6325aa35fa0a5c65101860144003958d1c42020c3d187a7236e228c994814b05263a0468f93251cf1052e06180510ca2563404187a3236e083c94d87a500da035c0038e2103523b546fb8ee907f24ac421b85cd0a46052c68f85051d79308e06180512b1a3a146b98e651dee009cabe48958186001c76c94331a9e3b3225ccd731aa635746c1844d11290876073821d09723b3471080c3000e1b546b58da31c423b546118d4f888e113cadf8eac984738849c787a711464e247568d1f1d9112e671080c300a2001cac68c23089a193c25c802701064ac43d187a72536228c7248da71a9e36c468f957a9a9f1afc6a74e49818612fc6a7ce21097a353c36a8ee89a9f001c7108d1f0daa3af225ec64f264912e6327844d1c4206a46a795c30f4a1e8c90b929b086a10dc25c84bd1ade347c94a94451acd38962488d598c46104244cc65d1131308e7428dab1ae6030c710800728663b14add421d81ce030c028958d1c420e541c58d591db2020c3d2924d18460874ade82ae98473b3473e958510fe390a10ec0c3184656340288d591c42039c76c80830f464a6c10e95bd1de6389210ec0c300f2091c10e80732b1a01446ac8e2101ce3b6404187a325361e9492680151d0a39246b98dab1be61e3c95c8ec5111a) (ReplayFast.packedGroup 6 0xfd4accc3b303d61acc9738c232b2f04a417b55879b462d2a1fac6b107e952d62e994b49b3f367cac2c35d1669560e3c6909eaafb035c0824c35986a03745e7557b80ca01b40cf555d83260722aacc42b223d55561de91d4a99f09641cd549d9db223a294ad32f0aad367e6cf929507460efca4e82cb07a6533c1f082bb1852084c6d7832b1a6a04f43928bdb0bae54a66da94dfa34206eaa67c3d3104e468c8cf94cf163a175ca42cdb5290a06eaa67c827233e5232a4ecd9f293a52fe15d8b4aa95f162c2cd84b4a93b0efc1d183e1104e467c5c0949917595246aa782ab04b203c26cfd2950762367c1658b3503d6084c6d782f70312090a91cd1ab247256726cfc3bf04a60ec41d18b3503d60a0434786b50d4a1abc043933d0eca233c46d883117020f7c4ad89571b3e365c1eb8b1ca91b0f4c0ac8bad065a174ca46548b97020cfc84653cd8d6a4b8294acb5f252a4f32a40c75b04ae0e6a94ac3bb05720e8c1f088272346467ca4592952901522e16583d502b20cb4392877d0d8e2eb2966c5d725994f365c0875d0f1a4f32a41cd9f1db15206ace8b1ca8f7019404e545da82a42c2a2dc0dd16bd51461d8839b05ee07dc96c51dda3ba1f5aa26c3790856161429943798856130a14cc37905320c52a22c3c7037947160d882cd23894e3e076938ea87b1c0ca484ee9aa3a522c774543381be341a116c22d049150be0fb92e0a84b46a40559268a8432c748ea8baca83f0d2419f8aeca82b0cfc62353eba34a0f8277bc67d1ded4f7e8d281bca7a70d245614ee98b661a5477453d1aae607229e6c33f21614ece0218132a74b0e3c1c0839526514e3e0758022a3a707248e98174a6f70b3c37c535f8f9a20ba99fcc7f067a2b3a99ec5b317494ce610a80ed055930a615d8c28a5bf0aac96f82aea65347bc9ef839aa6130ef41dc8bfe98df0ae415d8c6ea5e3234452c52df80de08aa466c2bb11994a3e94792f923ad4b5605591d6a5a30b3c1cd52cd81ba06f2746ce8d05fd4b1e45587e0a5870e6c8f782570c353c161d88f04a52b4a5465f80df17d94ace0fc8282a52b03740708c12a4ef09540795269839246a4929c06d01e5494603292f0884f011c213524b803205d2910c2b91869483e0348224a3ab037c2ea81bca27f38cc8e44f0585023bfe171839a9df70ae49304ef78426025c1254ee98182127a76ec25728593b6641883de9dab0ef40de48cd8746547446688db06ea3b3641883e09d930f541cd4ebd83d6308c17b4eb5829e17440dd4ead876207ac61182fe9d3739f43724e9784a6465a746c38f050d3a161d881f91d03094c1404e7d8d961b3430d4e7980ae56a2736c65111bd39962e395548c5f08cca0f41a98c5e06a2730c0592b450ac604582b09cbb174caae41ff805207fa72cc5bf2ab1394e2eb94be9c9f009ca3d4e498762537a721c039241d06b602d933e815306b405442c983aa0b22243c3fb090d36d62eb8db49b570f146d5499980d6266271fc039285d38e603194809c6f01949034e03806e4f42242c067090937de2a2924a9be701d4a284c7b880231ea446c061111937be1e89280917f12fc32a8295117d28fe96687470e9644fa419c1af10650ba631f8a3e821f0ba408745118c8214422fec4010bf937ae02693ea9bcf0ebca944467847e119a6f0c07723a9377e02693089b970f2c8d1919f1b95373e1e8955e9b97175c6da81bb0e4a04f42aa4dc78b56179a6e1c5db0ad617da6dfd24f096209fa6dac3cb0efd36c61d9812d0e2e0bea6d7c213260136ae2e7949c9b4f173c1df872b2a8a36326d1c3a105760f6a6cfc5d72346467c0dd830d0efd151e33685470885366e2e485e49b2f365430d8759059e47126cac2170d9a480a6c6c34907c5362e6b88d6f0b49360e93b81ba9aff0e246bdc37d050135de0de87ad020d35ae2e8814503752fe61e28bf89ac71e1c90f4d5d8bca354e937877e9aa30f4ca414d4f890216bc2c34d39a4f6179a69ac15907aa0ca2611c38f06fe07ac1404be785560abc05594ce94bb0ec4a5782f894b30e8ca564a558d6a0a12524c6bb07e90dee0f5824c860b0ee415a825107b60dec182829e947f011413e820493f718ec734410f821e51ba4d0c0572651266623087b492cf485c92693a48a23012c288489588e64dea3efc0390c62104a282c067021a06240ba414b836206cc0a544958a821cfa21ccd5501f636420d4c2db03cd023e959820c810f021c04784951a79023ead68e212b5606a4ad684951c4216642cf806b00d2023c046806500ce154cadb838b072a0aa40d78a3513de287c51f81450fbe37820d4c4951d02125428280c32b1a0e2c034839500ca0aa421c81a900d616642cf80670aa638840d795b10fbe28ec04589fa8fbf377c1488d8c887301ac2cc859f00ce154c0d78a3514ba288c0458def13e506a628280c300d616642cf849500ce154c1c58069072a0194154958d1c421b440d4933d0fbe08fc51a41a9871601a41ca8065055201ac73e8e53035210e23efc0c300d601941c58069072a0aa4ac6933d0fbe295452e8a5908565612282d5ad0a09125644a849500d61194ad689989137026c04e819b048912560438d292b5a226c24a8e21072a0e2c64495b32b6e030c0348065055226844b38e06934301946c8496780d22924701829114a903e603180f891a7)) (q (ReplayFast.packedGroup 6 0xb2c7644c6f98de57bc65b55f9875252b2afbc8e70f0557d6122824d00d248caaf9c0dd1ca557c61e591d4abdb16fcaf655ef85720adc64355ed8d621de2af4c8e70fb235aaaf0d19f1b6933165af82571989570e1df83e0902701b40b742998782467c409829910354ece0328098a31f470c1f04ead8bba05b40e64c238cda1cf214fc207053d26f61e891f29217162428a48c58b3a163c28a46ed8692242a082c0e10209095e37686b3166a095c37691e703d60ec475695e92b79095e37686b307622cd40f58e81137a095c1a783350df6570c5528b5f17020ae48c7872d118a20aa12bc6ed07622cd40f58e812bc2570c38b81eb0762308cade82f7050203249d981db04ae0084009956f0cf20934af5c4c9013557864de8b352bd60d3c37681eb076256f414092e703b6095c007803b2ade19e4123866f16be2e0415c95e0abd71bb459a81eb0762308cade82f72bd3010c97355e78e5e57962698d838ba2360aaf1d567176d5746ad7803b2ba126f64de8b8eabc31cb484e5433a866302242ec5d310b95336a668c50ab9b019403482a8ab8726f4a46c69d171d05760ae9518a7a74f4c6285221a4423142171c7870d664bbc1f6427987620b8c13c49bd937a358c37649bda91a1bb41c483e70d660ec44de8772ab0f0ec40fb95d4aa5317740b581cca91b548437654818bae0f2c165832b188e2776392813d2a511bb6ac386ed13ba0f3c1eb8c0907a633a4a19c72d2866394aa28c6c71fe141763958e5293bb417437683cd07a227745e7c35b06b22f3a4eec6ed07120ec44ee81eb05021b8405149dd8dda0f345c086ed07a22772376d587171e42ac37652fb8e5633e296ac3cb2b994a3e36d83f08ddb4ed43764c4785960ca25e7cbcf15865654623526780fa0612376c6ed20bb561c5c75035a06a05ec82e427984f20e6a14bc29704fd47fe0e4806d23511bb637690ab86b22cd267ed19f1b5530d683c8fe3053a42624eecc35179e1cb472946edab0e0ec41f589df13ba32dc85595e103d633f416582190436392417b92d5049a18d48ff8c09251e03747908d911fc6364c080948107363ddc30d80430dda4b64086832ca3ff0b2c72481eb049a18d41d882f72b0e0fac4ee89df035e559c8ff94811a16499c30d86ed0e56434296ad5872bc20ec467e90ab04320fac65b823925aa302494780dd1fda3f943a58e52a5ab07ac1d882cb05ee3924ac383eb13be559c8ff926724a31e3486951ff835e0b2c09191bd0b2e514267ed5e103d642ac1d883eb196e48948ff824d0cca48cc0378073038a302406e8f211fc63fa40808f77288219f47f3844b19f947fe1d883eb19d257840f590ab196e27744ef806923fe2bdc9288c09251e03740a18fdb291a05ba928d251038a4bec93b91d6a4a34b540f583b1291a575c2ee925123514b560f583b1007a00ecae15251aae64b6496a51ffa15601a4ae795e107620fac6748cb723fe302494780dd1fea3f941868fdb03223faa8ffd1ff2b9e33a465b955f1a16341c39a86c721c542ae1d883eb13ba277caf081eb048609148558ce905960cac1948e4905ee1984a4680670dda18d401e80230c3606cca4050ab87620fac65b95e103d60914121925115ee0d04846907b05220a4c7f290ab0da219f403295bd2b8b00ec04d525187620fac65b95e103d6091412189df0122022c04b8cfd24a2302494780dd1fc63f847f2829306123fc47ed86d1291a5712928ccb72abe342c1878d0701c210ac7f486df24a157861d883eb18a102de1cd85a1016d577e337806f04515776330873cabb7002407754df8ba20f2c6d5814f29bd57661e494ecabaf019c0ba55d5807609faa28c3b10736514409492d8ab9b094c154920301ae1afcae6959c94bb07e452e55d380d208aaae8c0110199573e03492f4a3ff01a48ff55cda34246aaac3c3d92b0d572e16282fe9d0b1abc74242a38d8e0a8aae4c16d0659571e0a18316ab8b4b6414055c3a3ae0e3c17b55bb80fa061aaccc5d7250d5506aa09225044a01cc2ab42a381c20a8aac3d5832b32561c59a83d304a60ec40f5834f04260a0490186d1048956665dd959904a60ec434e8aa52b760a040f58b34ab770e8c34786b5267a1d9446d8831170256ce1dc833d07bd5666ac1958785722d7aac2c0df0baa35daa66cac3067a311aa46c2cd021a0bdaa45c3a30ec551763c690b0a82b1d0c71a513f81ae553a6cfc25307661acc3bc89bd85de0a0234ec9bd297e1a7234fc7251ca51a764de869d066a0d441df869f2b0d1a764de8d9f227e0efc1f088272346467c34e82cb291a50826cfc9bd1b3d44fe1d08b4a9b3f2d7c662cb4b1cba2eb24ded585282a56ec1d987571b3e26f45248cc52b3244fca2e49bd937a566459a49bd8d660ae41d991e7166a07ac61195bd05020bdcad980c9018e076c12b8123137a55bc011867929995056a45835106ba5052a45d5bb0d66570c09481230766522c59a81eb05620a044ad92d8a82b50541df83e30d3f209c8cf869d97021cb43bf85d3175917e634f85f90d39570eadd8b35076607ac17b8c238d66308a14cc2990ef957060ad81a0ab7b07ac14155bb9b3e2eeaadbc3512b7109ce3fc8272ab67094ca70c3b329c156c60f882f6ab5b084c69a55ab840e035c14f55a9812e133aad1cd17104e468c8ea4cc5857248846378cc50762) (q (ReplayFast.packedGroup 6 0x7bc14156658e5e1d42b31c019002603caa58c57b2961598619c83169a331c2468c565f808604c2b2ec6b305ce1dcab2dd19329f15366b2d94d919a5596e1a2833b19d15966169832aacaf084c1e992d485bf0b1c16f565584260f4c90151ed877e47b2b29c46101355946aaf873eac9f427cb26cff701fe3d22b25c01900160332b24c01901992bde8d1919f15ed591e35f877aac8b0e7cb05550b879a542a14cc2c70531590e15c909eac8319f4372563f823e2ecab1ec11f206158e60f68091049958de0eb81d9048958c60f680c9050558a601d80cca3eb0f448fa5625828e48e2b0ac3d12c270eb41f842998e5a0a62b05c3bf273958163588770ac07209caffd19f29d957ae1c0959ca5fb091497e824aabc704f439286bf23e157861e6835307d956c638482e0aafb198c30d54f386fe0cb2a6cc33f19953ab61ea8eaca99f0f446b154bf8b7a1c82a48c21323e152361e9821306a652343ec88e71b6a46ac39286bf29b152361a983cb0bae2adc0dd80d7027a4f4e9e98d50a8430aac1ab93d3871e36ba9cec34507bd4e461688daea67f0aac1c083eaa60f035c6a852fd807e5532975c04326094ade0ac9364a4730f1439a92eb1b5547be10f82a8a1570a040228eb58c72080a705d1a3233e52141c78af69aab18e41414cc58836191a5e7c3b907bd2bde1e59238959f0f0c75a4a2b8c021c724efd4b329f125f6970827e905b0134515476b829e174418b94f303751bb631a871c87b7002c009809885cf0a141408257808a503a0b4c4610aa5058e022804305ed02de66282e707b6095cb1a80b7066a0d3cb128b8f077e0f8c41391a3233e53b4af19420816f0f6cb188cc505ce0f4c16583b30eae095c70580b72bda1c3c38a81631b5e084cac6832b23de1bb4ab38169277e4c1c12581f12bd51bb610983d3059625f473e96152921058e1ed9631198a58d412b9625291902de12b8cc507b60b9cb18882d1c1658d41e982cb07661d5c97e8acf1aaa4f4c8f792b7073636bc10982591f1a0cac57b8bcf2ace05a40b1848f0ed60be40f880b70dda277a3b5c7570e2e1dac9ce81150386553a5e7c349179d382eb1a83d305960ecc3ab80d12bda1c5c38787151c1642acad880072722481c6a84e0ba7a6382ca67482d84ae0f6c1d983f525fa20ae0688fa085cf58dc17383db0766095c41595ed25fa3e34a5f8b8e905758dcb18957d105a4cfc17383db04ae1bec3b482ef2c0658a41f18f8d212e41a4415826f0f3657faabed6372c624cfc1ed83b304ae2b3caf68b8f2c524232416c2e72c0a0f6a173d6372c624cfc12b941f01a202e466295e107ae0f6c1d98757035e47bcaf686fb0e1e1c54b018e7d2c520f8c41687b92c160da4173957d2651582eb189637267e423297dc72d25f55786b189637267e095cb0996392612368c58e960b2bc2209ab1ccb8f2c6f0f6c6629635879e358aad0c3cf0f0e0fbaa67d4cf2b4158be1d08270aafb085cabe82acac530aec63f8c8f0e5a57fc2e988c1233e5442affcc7f0e5a57fab01cd0719d25264ad6c72d2951520631281e6a36b0ee439685d323694a2e1ae95ac92fb52044be4201a5160802ad0d5a128ed568e01e8242ab3b0abc155806f25b5565e0088007019d507e00e800f019542aead880cb03660e6a64ac1f12b2d30662eb83cb03752c161d987170b7a1de255bc3cb2b390f6e1ed8bba8d3b1074097922a87b70f6c582878d283e427a1edcb05156e0f6c12b8c870d3a3064ab3834f2c4a58ba60ccb0504ae2adc19a9628960b42ac55bd6352c0658e4b1a8b8e87b72adcb1b8d0d0d3a2c1460c8257192a0aec1d083bd0692568c1ed563b840200fc17b5637956e58d41ac8c62a91b4f4c8464bcfa902302255bc257179e2adca46834f2c4a560aa46cbcf156e095cb1b948d17b63024b1cc2bb2b05523666283d3291958de5e78cc5156e0f4c16582572c4a2c74b1b94850752209cae18b8eac6f321c1d183bd07c25214413548d842652025e7d199156f2e0455b948d04ae584cac18af7057656546044ab7979e2ada567c0d125fa3e3a55bd6312c6a2b3c5ff8c09156e0cf4a2e4acfac6258d412b8b81159e4cfc846941f85762e3a99fd41f171d2b3e1e18c87267e2b3c1d183df234a5662b1accc52c670eac9695631a91a47cc66283cf291958be6438acf1b4e324ab16c0df202d58ae2be852eac53321c63f8c8f0746589e1df85d307be464ca4b4af795ee0aec567562598523142b11c6bf01ae0ab2b10c55f09ba105e20b922a816f008c9c78259016d05a60b49518ac3f341c7748d00ac3b01cc1565433a86633a2b0dc72d2c33037c729561783b60764155549184265242b0ac21f2a3201b415650eda23643b41378fb6a97b46ac1e585d72979080617b95ef0401584e5678bdb2b2a31fab08c21705594ade3ad92b6ac1f13742af85bb082e144ab06c16902c6008aad6c2cb2b594b463ac92d0ab630e3c12c80cb008656c2b05c72d1701582615782a90cd608aa92cc5bb24b1581e00380f2ac0b0ecc12b83f525fa3e82b01c25716954bf697e8b4a84e709ccafe487390e614aab00c4e50b49572616583d52b9157fe37d8750a67f4cfc64355fd87420f82afdc2fb2bde4a4c38d5477abde51dc17b54858bae0f2c8d1919f290957be17b864305f50a861e480e10d8e174c24082a09d93) (ReplayFast.packedGroup 6 0xcfc5e7575f8bb60f440e4575d805a18a420941e98c6207a212bc2ef04ad4c8e016864f26464c929eac571099e13a49ea5759aeb245a2badc30326855d667b6844b22b15d36031829325461fa63f482bc915b5d34456575780ca026a9c3c027270d5d560158082aea7015c04152cb8cba4b2a4cec499006626749bc5545877e173caa295c2aea316ec25a574f8bb2536ab91d7230f695d3641d8414ae9716ec28941e983d21052ba4c5930bed5d1e1d78772a7a30f449e8574582860f0c3cf57438f121dd28d3c5b50aba469ab12c2c72c495d061d18d9b1aba221444788d11062522c3a483dea9a30b2c1a894d0ae774a7ca45570f875a4f9a764d70f1d921ac4b9d8a0f0b52285cb878b0514165cd61cf9734ae7f0f7cb9ed27b0bd15cee764970f2e730ebc3c383f4ae6f198c21e57358bd249ecb05569faace2832a98d26f0bd150b61a2969e8d4f1a9ca1646b78d6e1c4c3bc539d873e4e72a97c5c50bc952d6a61870b2a5d14c63958530a8e70f246ae4227844e08943009472a56f0d5495b4ef786ae3bda9c8c35727214cf62d6933ca94f0f24a5a4dc38b6a370a0d4c03503511ffe1ca80870d1e0e0c142426180c60982182c7ff06092f9eb0b8be690c7173c4314823878a208a892c0752a6144361df94a6a1ff0f1464e4a5d8c6a2972801d0ff1ff640541499002a1ff443489290feae670ea43b15731803204cab97c5ad12c55cb66d58b0eae57055408b57298e760cba166c12305995c9e4a7870312c5498606e9260ae4b0ef46b5544581ba5112b91c011000e032ab68c6710c355a56b4a96d11e4204047bb5721808e108a213c4b3084d5ae612e868c9d1b3a342104f67a2963d767ae96b91ecd5baeb75851aae3f0ecc3bc571d8b925442b8dc38706fa0be2b8cc5c9077e49f2b8bc5e924f60f8a088c11102655c260eb9708a85f0ec4140942f05095c561df9398ae2702c41cd5711aa0a2e0ab87c5ad14395b862d68b9c944f55b45134ec98b56284a167c2cf2dc126360d78ec8930b1acc58248f3931a261415c88f285830a4c160570d85020114066570b880a185c307873d0ab5452e8a5914f08964582b84c1db05015ae62248f62a2971134227914a943f287c5e155c38746570a50fd6b9143d5c1e31f86bcae0b4c949048d58859b13941664c69857231a2b81d703167e0ae459c570385760adc5a9570182c2311ab59cecb1ae234fc77396b31dc95bfea828bc08caf18d431c82f88583195c16056fd86b21e32b7dd2130ec55be61e683cf24495bde2d585a917413a360268e8cadeb1cb45bf56f38b5655b2b78d56d14195bbe1d9956f0ef135762e48d5caddb5b2c4d145eb86ba04b42f556db83ae5b6ab75d24f05f95ba60f8804ea803182430a86bc862318fc18842cd859a5002b73c04108455b7692796dcadcb1c6417c56e38b5a16ac5d356e18e224b72b6fc5ad0b562a02b6ec51505ea144a961c3b125855a8e2d685a91769314e62996a2adb7076412156d98c7a107a213c63d084d5b5e1c3837d05fd5b5601e82feada72f0c19f8bc0ada303fc07e8f18ad9f569406156cd81861692b65c3a107462d32b64c06b2d8f00fc04e479f8b961e7c0dd56c581822c529efc3bd27bd3bfe01f947a85d70bac77f56c3833e0bb40d24abd957a0cfc55f4e8d8762011c0258e8c9843288461056c188865afe30684e6a53b1c0c94e56bd8c724f1ab5dc06d00de311ab5cc2bb1779303e2d685ab181d5a9615b8cb494735a9451c56af8a8615c2617c29505224212610cbd517c60adc5144a39985e28e4610510d852a0a4488656a5ad5e5a92892c29d22495ade30686010e35463e1d1918f29155ad650f8bc305722efa8efca590746477a510d6b517a20ae451056b5856a0aec51150ef9f7209bc87756b3804e04044525261878e1b125eec3bb24c257f45ee4a39856e28e2687c5ad0b5616a468755518b960ef4aa856b190be17a2b52d6a514695abe15d82b918355ab619f89f6ad570ae415d8ac4ad53171429556a7868229aa925c01124951d9e34a83a90ecd314e62983a918415a9615a8a32ad47313ca568c52ad43004c0038138ad3f0efc8d994ecad3b185c3038720ac5758ac90255c7ab8e0b1cb3b8814ad3713746e5567b878659ea0c2c34103093466321871c99c3338468c8ce299c31c14670569986a60d6416a55db80ca576c04d5689ad12204ab4bc32106c95a567c68f3701f63f8ab49c03b25c1581e0049606ad23002400380f0ad1f080c009860505a95a361ed95d6ad1700fc04c56898032004c077568786ba07c40488242ad0b1bd416a476b87861daab38c5d301c259c2b41c5bd24314bf69df92fca9d7035cab14299853253aa9c8c15527215a060af806503494f462ee93d09aef03746bb52cd87924b32b3fc5dd2655382e1e98e0a99c31c0c6705103853a440ab3ec39f074231e29c0c1d12702082a2c1c3a30ec90a661d3919f0532160ca4b5597ab2e5712950c66d254113c608f84f0aceb59d4acc567b8faa205cae3567986be5482b3ac7d5102e59d2b3bc251074a1eaab3ac72d2b8f0b1c19c95c6ace711dc9b756718d8e534ab37c6010c7e57d2998c60d266157a61e595e929d9578e06b95e293bb0f4c10983cb0bae36bc4ee832a94930ed4524566d8d7e59522f5c56d0bd559ae1da839aacd3084c1ab8d34accf))))) (q (q (q (ReplayFast.packedGroup 6 0x1b92465c0891196386a64fcecb08923aca465c447007e4a5a30ec8b70509111611f8e1e811308fc222861d01123b3a30ec445047e3f548db82311cce3a1c94d80630cba38e49a192cb254606b414583031b76147c9998ef88113111411f8fd5236e08ec75082311cce3a1c30e8df50eb2232c6d6829100b606b410480890c920c0c7be8f00919708fc118823b088a3a1c7ea91b71d42399c30e8df5007e0e5c1c697430556366230ec75b00be504c18492a30c9208247888ef8888b3f5494d91b7047608c43ad838d0726378c2228329193e1944465861d1be1232e99a8651119637946c78db31bfa0c2c9a1820b1bda0a4c23294791bf136ce9d38ded00c638e496592a30516147c9998df8919719443ad861d80be504c993820d25463a94754828b1f8d111611f823104763f546f1861d113e485c22286490ca2232c7d64445846208ec7ea8de3236e1d642228c9f266a083c1818dbb1b6619b47bec54f0e8936ce94d91b72546083c181820d05161cfc3ad851f086e36ca6ddcfd5236e4a8c94d823b1b763aa46ce8ea52e863a7439a92ca9b773f548db80891c61327e1188e0491970e4c1c682310476232c1958401007e1d6c3ac858f0b3a075c7da861b1cb6190c0f98e711c0636ec2828189021a150c9ee48cb88c24dfa222c8cb088a327a6d9cfc71dad327e1188db2919708c411d88cb193e3df4031874b1dbd36ce70a80631c09327e74e80631cad232e118823b1196327a3afc6fb0d1e1d7a465d35b11964d6c6d98e551d5136ce9ad830b1ddd3666033846101ea026caaf92fe993f0e4c1c6823104760cac7ea8de3236e1d6c1cb94110552327c6cc9335052657ec6d94d998eb6366414a95fb1cdd50461c9838d046208ec19583972822327c155974388c251e264fc461193d5046118823b1faa378c3ad828b282239cc1498f0f2bf719a4367541184764d6c72ac74b1d3d378e8db8de31ca94d6e23294109bc739dc9b18de30e963a4c74193a70a8a39fcbad873e9fab08ec11f8757106a3f547438e770e9a3a44321874b1d263a0c9528e7b243a188c27484130a1600dc6de4fd5847e08c411d889d0c3a387a7e9c7590e753f2e300873a9f8f199c3674fb58eb61d640eb83ff0c8a186a788c28b0d9d18763ad85a10732165c2c781d70c3a10047d3864525423c427d3cfa71cae3a6432893249f4f10043ad85a10eb20e642cb858f03ae3e9c950861b0cd23ed47e2c74b1d853ed69c48fb38e963c3a7d4cf0727123aea7d3c63f0c863e9c328874d1ce13e9e46f874d1e11187601f81d70c3a3e9c7d44fb19da61b847704fa99f523eb632786511cbd3ea646f93251d761b4c7634fa78eb61d640eb83ff0c8a186c3338f109efb1d2c7394f119e223a7c75492a50e8e3a9a788c74d1e221d2c7774f11a54a1d2c789461d8c3a3a7476b93890e9a3abc76d92a51d951876327861d11be3c1c3708f108c3b193c9c486770c3a187c3108f7d1f4b3aec3708ec69efb1d6c3ac838d07260ffc30d86731efa018c95187f110864b2c28f873f06523dfc23881910846132c2bb4f8399123a8a7bfcc891dcd3df673892a51cc53de67678eb70896350271bc6230c423b026c4c65d035a46e43d14d6f875e5d0a523c4cb0db61b640688a471fa529e603482350139291e52384cb01a21b6c53c8f1e995b018c0474a798996034436c86d50db613349d58d6f14f23f540688cad1c6e187c7e58fb500c6023c14580f50bb63f442f8806526de193c0318677011e2274145929b26b603d49658009003202cc28f947b0136226c94b823b0ad607241c3837d071a4864afd85a5040a18142734cad80ca32b46c44d8784d24a62656d24f0082108c21093ed195a026c32085b5048a0654ba4851694f335bc26693ab0996034453c86d50db6361c7bc4d899f9611247e34d87a7563f2c2248f910082108c21086030b6a36246c38fd10bda32b427b85a50022123a7bcc4cb01a213347be86251f4a3de47c18f7e9f4b3ecc7c1c26916813df626584cd1efa3ecc7bf8fa91ef2493c3118fc49efb187c7c18fb11efa3de602d8f789f073e0430f805d1f6a3de6148808e9adf13349d584cb01a229e436a86db1ae235bc7d680d1168209a47ea4d6f9f9611246b78fd09ae709a47d34d7180d200fc118809c9adf35bc0208fc69adf01a404d856b08423f1a656c041013615ac2104a798db63efa523c4cb01a21b6c7df8a470996034436c86d50db6133453c8059195a35bc5088f991f16187c04782b7168135be26586db0db203447e94cad889a3f4a53cc4cb01a21b6436d84cd14f23f2c33493a9087a00440039273195a35d46b98fcd1acf17c4a254cad889e32b42f8855d084235a46b3944a995b17647e18d711ade108421184ff14fb19048d34a79899603442668a1101fe3e4ca3c8f76948f132c06886db099a4cbc7e584cb0db603447df84cd09961b6c36a86d901a23f4c2268a4701fe29e45a082bb056e3ddc26682a7256a32b253ccf9901fe11345a08a79045e0a6c7bb4a79857609a415b8f7927d20a9c14d83531959291e2268ef31476291c53c9767045e3ea44528695005a00a453e8fa51f0616e49dd8770aecf01e4126924f1faa22940168fc6aecb197c3358246811f194404755f78bae0f2494286c70fb257daba0c3bf0b5a5d02bb1c5a91b355d8606f9550979f) (ReplayFast.packedGroup 6 0xba421a8eb885d3211442187a91146021472788df005235a475d8dc105ea0ba221ac51f0152113421a8de91f8a1d6433783270e8910d628f8759111a4e147614183815208bc0c1874d1d31060e054822f1b02113402c802d1ada356470184eb097a227445187a71b8a11343278059253610d475c85cd0a3e362c3a68d1d1d52353c44687cf0305362e3ac93849b0311343278759106a4a6c75c87470e9a147c9c28ea8815302a47024c239cc6494c73887f50e8e39ca3fac7590ce51f363a38e70888b1d6461141418892380a054c141113a46dc0448445015234c488792531a921d1c6a58d3f0f9a0c0c19093151a4d1f363ac849523fa34ec9fd8d468283022422280a90eae050469b8d3f1a9a17d4b7e848282830224054910f0ca205046a48d3f0eb21d1c6a59325089234ec339c66d0a821cea0a0d253088902a62229253221e02a48db889d02821134b59910f0282113405491b7113a194422292530ce61fd47484673a21e02a43f887a7236e22740a0844d10864b2c28f8057270e39b42d085970b1e167433984831dce0ba46c546739f6a10a48878445047a0d3c6c0873f0e8e19cc36a90de828302a48db889d221e11140a087cd0ca23acc22793249adb188c227934a8f9b1d643ab8da90f9a4f6c76547cd8f9a111c22a8e6d1da51f363228397070a163c2ce944f116e145c14295fa8283443c222823d24a605040268fb5090611a468f8359249e363caee86671ef91df63a390de8283111492980a9236e22743f887a70fd6485c02b910f0eb61d5c0a0844708ba39fc75793871cda00b46ac8d6d1da6124431f827d0d79050671b8141089e4d2c6e284e902f215e437ec5f51c6905063ab8eaf1d821d1c7638ec30bea12541a9878c8153015c88784450152111c227844d0282494c3be81f30f9a39ec75792a30df91f361ff865100ae083c181875903ae1f349518de32bba47f47becedb0e8e3b7a6f1c75b0b420e642cb858f1e1a3b5c9508d858e8e3c3a3e6c75b0b420e642cb858f1cfe3a4495092aa8efb1df42418e7a8efb4a8c2418eaf0dfb577475f44839bbe0a360268397070a3df20a0ce832546378a054c4450eb21d5c6d48e2b088a443c6c28e0900ae5acc45187a7270e227c90b889d1c6e268414692a3266a194410783030782074419a874728520fdc0168d592696380c6e286fd0f22120c05488e70ef902a63e680a9030605043c956b39c6e194433b54298eb23b0c8fe8ebea4a71d643ab8da89b0b36147044d818c8a1d6c3ab82ef03d63c246c084b30d7936a61778d189b0b015c951910f266a3ed44d0828b2e86228c3d393872e9219a43338d851b4a3b7c6b693270156494c6f64d859f6a443c328805725465d0c44e88a30f4e4e1cba486670cd24a6c1078445047a022496586d51b5251943978d849b534cd477796b31b524c9c05594291be15d266be94651dd55d0e02b92a31f6a01348878445047a39b4ba186671e0e347c77557439cda015c9518fb52e9219a4ba157499f6a19cc9ed8f06ae873ed433986db0daa39b478555fb85da377aaeec75b072e0e34334947905521b3a887c445047a387a7bed4651a3e0a124e8c64513a251246ba49d1872e0e1405c93db050926de3ac873b0e7a147c181930a888b1114044824a888b19e40eb863928b23df44db84450eb61d647da861b13a23a4e3718ee093a30e341c995dd005a112cafd832b1d260e4c1c6832b0cfa1cb44e84e939d2639cc32e867d13a20d048878f1705261b5c78755fbabba112c3ac873b0e7a147c2a283031cc64c2e98592caabbb1b8c7634f7d9efa02246a0957d8dc63532a2cc75b0eb21004abe54118eb616841cc85970b1e3b0c7578401254120de41b934aa7bb1d3477653a783023722999c6450eb21d5c6fe53138e9a35227eac6671a8d3e0e3a58d4a9caf1d5c3a38e551d4e141cb5b49b7936e3a647da8f7d0cf23a824dbc089049602246998f831d3a112c0eb86390cf239dc72b875b072e1d641c6861b1faa0aac75282930cfa26da7eac6d71d553e0e3ad875903ae10047be8ea10c7255f27bec0890cea092a208c49908213c463a48efd1dca37f6283871a9bc73b2c7598eeb0cd23ed26e2c44f28b136ce200875b0eb2075c30d86431b66378c3a285410eb2165c2ce873d0aa936ce3ac8f010e8a15047724ca7889a113c75749e19dca113469f44458112092c33c844493af1cac65348cb9d8e112c6a6444583ae0e4c1c683290112092c31c84450eb61d647da861b0496165c2ce84010ab60e4c1c683290cfa232c4f089d71a963b7c2258ec293af275c18583131bc927866978e5f0896396a4ebc72b13ad232e2cb859d0802156c1c9838d065227444f087351d5239cc1848dfc888b1d64aee4089846208ec0448447088a232c6d9948f1b8a0e4c1c683290b2e16746e9c5530e7d3716223803f070a0e4c9d38dc50c8a513c952850905f608149d38dc50a124a947d68393071a0ca42238397070a1cfc28f8dd31f061a3c30e4dd38e9a39c46e993131bf537167d68393071a0ca46e284491bd2396c74c87590eae1d3439e873f1d82180428f871b2626142c6e04dc59f5a0e4c1c683290eb21d5c74e8e5f1bda1cfc28f93131b8a1d3439e8edb0c02142c38d4de38e9a3c4a6ddc555277136ce222823b1c1a1d2c7184d998a864bfa6c7c4cb0e86)) (q (ReplayFast.packedGroup 6 0x316462b870b187104de7598ee5029202242c7859d08fa0fcc2898eed026e37241edc4ed26b104de01f82ed032a0f6c09b47318bc602dc61e45258e6214923f9c1490ced1cc61a58e1f24a64aba292c34b0a4a395477242e99dda190c17445258a4a0d2c21a8f028a4b2064311865907f205240449325113e227490b929b111a1d2c68e8de50fe634cc0168eb91cc235b46ac85250a4216bc240881f1106178c3988eab0dc21b6c2fa8ea31d4a264c340935090330d2c3a28eb68fe700fc23b9320896b3c5476381411bad0fb60249436869712d423a834b0c7205241f682e91d663bb43f98dc928721d2474f47f38cb20164701883525361cac21b47cf8dbe437a1f6c4b508ea167431c842901121d6c1cb8759070a165c1c681d70f9e198439e873b227a186cabc86d90dc60c8415583ed11e63a0a3e7c6e31e2d0ba604487590eae51a417444b58f9e022431c86d902921d6c1cb8759071a075c371898f0c363a5433282ab096a39d23e7c6d91c4d12d61498c30869755f431c842901121d6c1cb87590b2e0e341c9859d007e11e436c8eff013a019c6b882b3043a19843f942e9918a1c6a0a4c44702920d2c25a924f0f9e0ba4749834a896b0d2c40c9441096920661a582e91d2605241a587cf8dc6232a25ac0890b42163c3e78deb0dbe12d23e7c397070a29521a5c34b1c3d19ce6538d3b089234da1a5c2e9029238542268d2a82930ba42238089007e19cc0a48eb5105a0d2c7678c9f014201a40338ded1cbe01946d28597071a0e4c0cd87cf1d390d2e0448149105a00fc75a867300ca019c0348447014238441c68397055211247438dad1cce3b94148819b0fcd0526223808902920282146c089051a37aa0a4c38d0ce601942cb8067039a01a400b82e90eb60e5c3ac839303ae0d2c6d28e5f1bda052476786390c360aa473f866105220ccc76f83131946294406f8be0829319cc03382e91bda01a472f80651b4a02242cb838d07261f3c74e819b02911f3e0e6833506120ca451b8bc101be31121a5c67302f20b5c1c680650b2e019c0e6806901120e5c3ab83930f9e112442283350652269c41e888b11be0c243f78a3710320aa41a582b9185920f61c283931be220f46f449a7870a0e4c7318e5b107b065c41e48df86124d8c6248bc10fde1d2c1e588191b6a0d2c47483a31d9921161c283930292066c0cb8e99107b4a9417d414985d2111c2c7859d193e3a7ca2783f302911f3e339838d00ca165c033806905d20e5c1c9859d05521f3c70f86610cbe1fce199855b071a165c0e68e051b26389c9e18dda8fcf37d4733838d0726563c75047cf871a0e5c339806500d20aa400b80890eb61d640eb861b0c7207e474391f314711ea6223809c8ce7111c04496c685d30ba427586731d6e13ac04489d11bd519ce17480890ce637ac7da87a90e961d1c72b9253051a3bb23d4c5970802075c2c7875b0b420e6432292a1011237ac1468eee8ce71d6475987450ce63b0a3a2c74b0e8e3a649298ec08a171d1c78644bd8e8e3522174c2e9089e075c2858183088e1d1469787590eb6100430d86690b2e163c2d083992542352c69f8089071a0e4c21f8d2706660c4c6a38d2f072e0e3415584bd1a611d1604496c88bff016c9bb450b85d2113c22386430c7e180431183f70602501c028807500ee01ac6938d2f1a7e35146a48d230ca257746a38681053a142c3fa8d4a8a17074437483130bfe1fcc10842e985d213ae0eb863928b10ba62238089072e0e3477287f51e0210fc6fa82e90a3a399c18995dd1df23a1c15584bd852630b2174c7f5071a0e4c9978332846714744d38de081531b6c77040898152022470a40a9815208bc11981d70306190c174448380aa05fc6e242e99c3e38ac3a68e0c83071d6c3ac84012da102260c18089090634dc17480a904663504327822f1a661d643ab84bd0e9a352468c871b05ea13a49ac8d24897b02a41198089030635041178d330c864c4a241c0a9046602240c18d41045e34cc7da866f1f050ba605482330112060c6a0822f070a0e4c22384491a6e34fc241944e830710a4054822f046602241c2839303060ba42238f79289e3b94241c5070a120bec2414435870a0e342fa83eb0e85103e36d8f0285d302a411981830eb61d6417486490cb219547808ef90e7a084c36742e9815208cc11781831d42016417486430c8a3bf475b8749005a3c047728d8b0a3e151475c883d1be90ba60548233045e060c750805908521d642cb859d05d23adc016840f1dfa1d247808d8b0a3e3ae442287a9010a44f42a2817f1be9103e01680a9046608bc750875b0eb21d5c68c871b03d60bd42748dcd030202143d292172eba103c77a84910d790ba60548233045e3a843ac87571f6a19bc7888f00830702a40c18fb50cde0ba43a6874b1dde4ccc78942e98152060c7da866f045e395c7544183889a193c02c80a9045e060c1748e771d323a9c21a81f103d64c94016889f1146485c3d38d590106124408080ff1aca4bdc6ce42e9830602a417484bd1dda13ac0bf8dfb0e963c4c2a28d8a89d7113402c9322897b016405487590eae190c21a82f5097a37143d292170e3613a46b644bd830205fc6e48db71bee1d2c6ea44358eb21d5c68c42e983063b041748179030205fc7598dc11bd2142c3f342e983063b04226864f00b2) (q (ReplayFast.packedGroup 6 0xc6e18d93a087db01a49ba407f81f601fa186d1b725364f3c10742e98c4a19da15fc62b1152493434c81e30eba0b5c38e428d89ba242ca6d42338bb617da0fdd0931e7e03fc7f541f98e2e53420a4d4c12ca1050631d8769260504de314814081531454a788516811f16e46b74089809a00cc2fe946c806702240198deb026e02240549469011e3724019882d05de3a7c7da86490292493c236846b08aa34fc7728ecb274e00a402c80850f4e228c33b861f1dce1b847784137872e0e1425684ab050902a60478089006619142c7859d01520fb428b944f09925182054c08f1d3e00cc054846b011e4f740478ee48153022401983850c8a37ac1cb95bf0c39023e146803280ef01b496d4033806604dc03b8ecf026e3a4a03bc4eb0066023c04481f903f619c403b80a9247d07ee7438ef9072e0e3473382ab05261f9c21f8ee483f300cc2758e87011e3be40a48089072e0e342068e6705560a4c61880a988ba3b92047c03309d6103a019c2bf00663afc36d8ec680670afc01981f903f6351c36d8d4c80670afc019813701523b5a019c2bf0066187c0a480890466494c0478f0d0eae0c347378e6d113e3bac90b845d05d25d72186c51d063e3612047c75b0cd21b3c145840d0292308c02b808e84670afc249845d0622117433a814901120e341c98ea5092e491411983291bf2310c1868db2892f19b47d94493857e3bac36d8ef0857f0afc70441fb811207ea15fc08903f207ec0fc864b0066187c0a482bf1a6e19dc44e91b70926396c3388077247e1174759449385262682206c0890b2e1674338851d00ee485418f923f245211742aa42bf857e052433a93891142201c44e88b1113e485c0fc864b00661a0435f861f01120e5c1c6858f0eae1674206975d26b2124c69286c928d2125c285845d0a25125e3478c6118ae1a5437284cd057a0f643c642bf82924e2444e88b103f2192c019868101120e5c1c682bf09261b24285845d1a7d124e145829311ba34ba15fc7570112052401993891142201c44f9217005a35640fc82bf01fe125c249889d07ee192c340861f026e14141cb838d18aa142e35f86c7265e0aac61845058eae133428585d3098614143ce8c631112179a285c8b113221b2462e879105160a4c2e485e709aa23744428d1b101514162e984c310b21e74468888929861cc215fca430d2a28f436382be83f304dc70a4033826e00cc7d841838e8e3b6a019c14901121d6c3ac81d7080213ac0fc8eb71dea56d431f8d750306186c74380331cce19243348ef905260fcc0fd8d4087e7040402b942283f310043ad875903ae07e4334861b0c7e1b6c7854311a65e57720fdc4612d9107e61f981f906223a2c0fd92090a150c460a480890a4a3c1cada83110a0a35f46a384c9020228ea292c1492712227c90b850b02920224773845d1655142e0a480892a5a14140128e2487e704dc0eb8ebb0c7e1d14a0841f9880205243ad85a10732165c2c781d703f23ea49c4863f03064a847d38f0f24a6142a0fdc14927123a3a0fcc1f91d161b8474a41f9913a46dc200875b0b420e642cb858f03ae07e4783863f03064a847378f0f264e37e421f8eea83f3227c90b862308020524044875b072e16843ac8399070a165c2c7875703ae07ec33692a12a2e190c0fc82851e1226646a2934b1dce13a422e83f283f722748db8525080202241cb8759070a165c1c6859d03ae2374338851d00ee060ca8b81fb265e48a41428be708ba059c2aa452581120e5c1c2838d0556149437082851cd6266414989a11a8914960a480891cea0a4c4d08c3108c23532282c75b0eae5c1a208c66b0d9d0d2e3958c5a85d31c0c62c41418066104209bc13702820ba41a5874d1d3d0f6e181851f0a090d2e1748141026e0f6c1a544b5896e207a1edc13708690d2e3a68eaa85d30d2c70f414182820d2c09b8ee51dfa1d5c32187590a4a3c0438d82e91dea346404494691d6e052474384e91b9a00dc31484131072201c41a929b070a0e4c78185f50e861b6c1ec8ef9133a4dcc6ba8dad28ee097c15e828b0526577c73342e98dc23c0a0a0c1410c46187c7d241418282227c44e88a3242e1e9c1748e2b253604dc29281490112075c321946907b63b0c74c8dc1096a11dc69b80590052060404244b5a53646dc3ad8759131e186c33786671cb63afc96786c71c710f6e04494690c86193c0a487590eae1c6c27484131ada000401b84371a4a147c23b93d50ad6506a0a0c64f0fe504de292834b0292494c09b8efd1e26193c71b81410423227433b414185da39c4031864f0eb24a6c21b851f0e76199c7868ed11d2104de2928e31026e0d2c0a4808905da05047338211096a3732108c2111d6d05060a08e0505db1d643378ddc8283494c71b814901120bb436d83db0e163b444db8ebf0c0205041f68dd08e1705240448e7b028236f425ac3ed0c0226da1edc64f27f10bb6929814905da0f6c965851f0e7e0c0c25a934287b70f6c41f44b58fd60f6e90b84b48423380c41a91b725360f6c324866f0cce399c77c806325964b3c28f82110e7d0f6e3ac873b0e7a147c18f92cb1ccd0bb60a4808907da0bb40cc860106ce0c7c4db8e74826f0d2c2148ee50c9e04da108c3030d8e084209bd2531dda3acc7728149026e0f6c6e481490112163c3ab859d28d20bb42898eed07e7) (ReplayFast.packedGroup 6 0x10146249512923f1014395897a8fcf14a485f443f857657f2202c8f1087e10144ad856b0fcd245e6cd8883233e544a202c43f035e003c478974112c61d5c2de91cf0bba255445d84051255219e1ea815906a250aa21fc40f12b6253c4788a551b36220c8cf843f001e544c4aa485190ce2142480c72b096b173c26985a90bc2220c8cf886b0efe1dec29583770969003e007893890c71c0c2d8886291e323c4207895a91e3003c49c88f112020d242fe83bf0bd2220c447919f106254141f18da312620ae448f8917124536761de8e64922f595448b4d8f87ae48b26b2c39f1ac920668d1919f23222064a884d6586860f7a653c3c9185f1b1c9cc401781ae005a4a4c3cd1b1d250e80591032259244e1e79202853b0a7480443ffa3124454149912e853b440414e912a80430eb4a9c4017985e30d2007c94307fe0eb41e683eb2c26005c4ad800f0b925cbc47889490bce220c8d1919f2be2529c48989230dc200824a1c00f002e256cb97956d1261003e1ff800f0d665ce43c39747194e0eb497382ef01450ffe00b895b07fe0ebcb9c8787188655b449895e1122d0ffe00b895b283e172448f89630b5a0ea42f3888511a23594a8e87630d1e250c1ff97269b1f0d34a154d878e065cca6c2d26f24f1360ea8485e89b0303c41564d7d8b5a31126bbc19b031e155a6bac949294e248a6b7c3cb1cc935a6a7993e69acb23444b187650752247a6a0d2270ec92676314899c8e8b0f2436380e110b900761cb8d40802f1f9c2f880171bce1a3c3ab87e70bda021c8e740178fce17b400e800f0996033400b894912c623c43a289429a9f0d5495a4617a3f65472303c5b109a6047ca5a45fd8bfa256c26589430bfa256c3f3800f003a17c42f680cd11e2005c48f80c1148d005e00b80c3239e0e141cb803304fd00861e881af0c0e008400786171a6e094c140839b1e0a5a64101490b86aa4ed2422c3ab121517f635f85fd1a9e1b6c6219399076e358cb0988449a9f17f435f893918865c526a6d2ef2c2524f61e293988bfb1b6c26485fd127935261d691f48807100c6a491870e92450a6a4c7470e9a4522201d14723161d2c8c243ff88060ffcba84d4180660a0269bc033072e0e141404d3383024072698d725234a268a693c5ad07464c322fec3ff0bfa42f24a7c5a9129d349621584c09a3b0d1438287252e75346e93d83de994f0ed452186b32d065a72651c0c11f41316e44185e89893171c2e58972988b489c9024c438b56250a616c3c71aed29ee0198a7a98470f540ac942a94ab10042ee815b2ace5c2a521c3b50d661dca202c12d080920461a287050746481440888db06e63b6251ec5bd14771e1c359953493a347ec8d549a78d663a024c9c78710f926468e189a2931f0d6405148bb877e22ea485c34d27c923ce1d982fa880b0ffc20287170b7a146a46fc72b1b05237685985292175232e8518f39089a429a462c44b1e8122ee1cf96032c151dae163833b0e5e1daa459c3a323b522362949064908b250c4b1891f2a3a5ac446c483d874656ca41cc2cb069a0f3419445fd8802431c2fe844921b9206609e87250aad202644288d129851fce1e696128fcf133432a47a9847e080a2ccc5990bed10e690384391a511d16774891e8e6317642a9470b878659d232ac40b127918fe1e894748c770f3c95444158c56361a205c6550c761054205823f21f618fc39880630e161954205874507fe45648bc861d0fba46dc95186d922f51cc632a84150c76102c11c91108e1744a432ac6e30815187613487a28a1709a46c4440b8e8a18fc31d841507fe142c30e914f202245bc31487310db645c489086550d0212fc14a88bf0a4a1c2c4599109081649341188d8721ed187631f844907fe42d22f7c3d72abd142e0078447002e105404d87450c7e18ec1ff801d0bde124426580f101e60a2c2858449223a454430f861d0dca454c3d48235046244d487a826926c222bc3cc880903c60d1415e47a9a2a61a0430f864f05160f5c88382ab00c608341c087eb23ea22a434b875d0f19187636d91588a17007400b80f30c7e142c32a865d22e20a9c884450b8e8a007400b85ef01e603c428586db22ed142e1ff914f22de18a4890828b07ae12440078447082a18fc31d91710e1610b42858d712212480c10687eb11524c149bc8fcc8a1745bc31490f70c3a142c3d1470ba2de1a0429286c9221222cc11888a90c3a4d822f7c4470e160ffc20095890e6217bc26745258caa14923a2c6df0dc21cc68bb863f08920ffc8ac470b88020ffc64f8ee48c7f100485f463b801e005c3d484148c3b43dc134916e8c1f099c7e7441587fe100420a914b0dc65d6220ac4150dc6183a0f4c03903d1183e20083ff1eb9105620083ff2eb1103e20784cd1279103e207861d0c1e105470c461d8802385422485fd1c3d183e30785ef880610142f785f30b49183e20a90d28bfb10042fe86e3218d17f62fe844708961b8c7a486070c1e427c33f86df047e08e436c90e120ee422c87286290072018c91a8d868bfb0ffc37190bc8a4b018c14988bb2545142e963936083ab0d44b8041d383a607543d54505a33e529a275c3d70391103e20783ff0bde17cc7088e0f239d125e1d583f089270efc1ef443f8b8e17144f144158bea38cc2fa85ed0be238d48e7440f87fe42f2206c4ed0829)))) (q (q (ReplayFast.packedGroup 6 0x24fa6eec13d1831376e2d784812875375e1348f8c9bab18440ec86192e5134e669c83e29ba7266c38289ac9ba3246c49a82bb1f1903de15b80f69b9b22ec4934dc9a7be0f8a6e0cdbd20e2099c84b4dbd84de09b483449e7939e1c244f349c98e0627226ddc2c72cc136de38b94029b67084c9314dad8e5a29ba6d4c0870d1e392a4f1c2af13c60aa26d2c1070f76179a6d1c2af2c2e2afa00ec033072e007413f86d31489368600880070199365e1e895328377566c0dd4d7b859654626bcc12d234d35d6165835105f535861de82b927d651126adc3d725011a9e12d86a69aaf16ac9864d4b828a1e7a6a3cdcb104d35061cf942c87bb0ad41ee46358c6a48723e8d5f10fa20f9269fc5c524f134eeaeb800b252d34be2e48d2d8b52489ca614d118bb620ca66cc6c72971327e1d9877498ab468c9424685877e3572333c1452bc9031613680c48277199c90c8685027527861298d7b24051af64f086850e1a1af216cc05305b11f360bd87cc989301c49204265a66a4b04132407f80a6009c03f42898bb20a22007c00f27a1310e00792c29863003cb774be7801e583255fc00f271d2aee007932894ab003c9d24a45801e2f9a4fdc00f1b2d278e0078e6893c3003c4fd49cd801e545a4e3c00f1cf927160078e9a936f003cab94997801e48ba355c00f0d551a8e00786a292f7003cab74977801e4b624b8c00f258925b600792828277003c09d461b801e186a011c00f0045259e11e96bc92b748fc305848e929f01249f947a9807e1ea21b6c5ad0b9235742f2836d2df524c62d685c91a8110d64bb8e08830738d40c184351c35210e2d894b48feb010421047cd80560154042410d821a062401e89668ce747ec6da44458b2e16742228dd2897b00cc4ad8e3b1ac209bc74542ed8cca08e4ae941838306253c70f4183929e38d40198e0903060bb403c8247097a1b6c1cb838d055630c43e689311cdd12f6226844f1c361b6c3708e15072e0e3415587f5097a19cc73944bd897a1f361498e26897b00cc1cb83850502306c70082691c450c4602b975485db0bb471a894f1c12060c18884bd072e0e341558033070a34bc1238d4705261b84140896d183512f60c18e090b2e1674a4784bd031e066c6dd44bd872e0e3418882ab097a01acae280331c0a355c7008d9312e217f225ec06b28390bb625e8e311c6a0bb470481831c2a1b6c224894f0eb2210c39e873f0c021f342a289e1193e019c0c7804101351f361cb838d0556165c2ce81c90aa617d4370874307b21f340cd8e271c0a018cba692a312b61fb445b88b52bb63aec45f8da0908738d470481831c2a1b6c1c28e1b0bea1b843a183d927ce0d4c05087cd9a5e351c4b6974c897b38d470482ed138a060c7d68033072e0e3425e87cd10863914312897b0db61b841558ed71da61a0414989970e5a1c9c9c0497b8066391413486e11da5210e3928e091c6a165c2ce884312f617d40cd89b692f700cc723826912f527161c286e1003926de370857712b6156c03395c492f73dfc64f4843889238d470481830f9a1d1c70d85f50db61d0c1ec974d1e1a25ec75f47cd9cbe112473186739cb625ec3e642ed9c12060c71a82ed1c2a3814395872d26150bb601982ed1a5e34b46a58d3b0c4a26dc7688fd485db00cc1768e050ce61894311861f1c82322472646739c2a26dc76886671c4d0bb60198e731ca23b7c0318625220a1b6c7874183938a34ac99789c505da060c71a82ed0ce6147c7188e151c3614a42fa8ddb032615da339c2ed006638047188e150c9a210a0c1c44d0ce63b2c76f897b030512f63398d3f12f612f24e2c2350142066c70d49b18db60aba4c4c18f014125ee3ac87570c8237f24bbc0331c02389c70f94551aad25ce6358a4501be2f424b8c5a10b2e163c2ce82911d1125be32782e892db00cc69682691a89256e019896d12b639324b6c26904ce35e24b5c02707e5258e314803904d256024adc26d1ab5253e3718e3492631b1c62a48439d72210c45182e8925708d405045fd81fa17f2491c03d00ce062404d491f89ba157428948f19df646949664819801e0a1414080ab24611ede00783d304a60b2c8e491c503661ffc0b180232d7647ba15fc269057d19561c7838105ed17f61339592881f411c79c817b2045102e2058abf068a2aea205c347069230da0a5c00f0296030a001c7b700064ac2202c00b263110066808cd911763442007c5fd0e4a102c007840f12b6100432a894f077e1e7c09e88f10e5a101449c8930880b103c4ad8655129e101462485e51106467c6ba4655923e206447885610ca917f6007840f12b61014624892288031c94200872d12562712200c40b080217f44aa892b138d2556a5391a1250917f649589b08803247c20088f102c2155c2b0840b001e103c4ad85fd125627342d4955101ae52444c4492b881e256cb9a800e8817247c40c800f077e103c4ad840511e225c4205856112ee16a4bb18d5d11061c94495919f02c225cca53896b12725cd44b6493986a2503248fc00f081e256c2028c49123e248ea989510923f1cac4aa48fb866a382a40cc40f12b6003c2028c4911e2100426489390bce220c8cf971d0e4a23ec2b385571032058449548fb801e103c4ad971d123e248c47d976113c524e62078c4312b524ae202872d12dd248e007840f12b6) (q (ReplayFast.packedGroup 6 0xa2c3ae861103b2005424886b10c2a3e2c7cc83ff0bf2229c26491b7247e38e47c9461583ae3802143c3b5134d076e006801b0e9e076c4a280e11241076e0ed801500360a1c6f180f31eed0a1e0ed86150c2200540eb801b0d6203cc7f78fdf1eee09bc367899528a226920edc1db03ae0ed43598286922b3f847f882931fc5243e1788364920b1cac7eb490389ee4afa47ec3d3066523e62b295c091ef1b5415648eb91d6076c0eb83af04fe007a475c00d00361d3e0658df701991d060c983688c33541c413460982da59fa2ccc6d9048d105e2c8859883770d3c6d940d392be0e8c0dd88fd06920efc0698951293a53b2069c3bf082e257c0dd88fd06920e8c2ec80d30aba13741ef8827233e372c487860902da59fc392877f0ba62512304c95f037623f41d183bf06920f7c413919f125a52644a240d3877e06ec47e834901a5105e4af974112ad077641391a3233e0b020ddc1dd125a105c39681ba882f077430886190e7906ee20b81bb03ba24b419f86090ac24502304c95f0c1218644a5871b0e9d105e0ee892d067e06ec30886190e82254439790ae8377257c0ee892d074606ec4a88bcf19fa209a0ddc1dd125a0cfc4af83b90746105c09e815b121e23dc2bd81ba8ec353ec52c441792be0774496841712ae16b447c88ea882f257c3088609002a18642ec856511ee16c42d98761129624fc38e812d09ba536c20b923e91ef23dc47cc35d122923de0ee892d12be23ae1d18927240a236c4188bce83bb07741ab89148ec315942ec85a70b62252ca6d8ded123d07764af88eb121e1d844a8816103b20774980892111e223b247ac3a3068a264490248eb8ec2559c4a8476192be07640ee8761121e34d4a60815907aa0d444ab8333124e16b468e47618ec20d446e648d58b5a0fa4411d2132a5d1d8628f8dd5027a17441de895f07461d84493834503751d8628f895f0c1218640eb876112961c6c2d884d314b21c0c17e88d50232546a3b0c61103b218640ee81d7025a0bdc1be873b06551d3e3819144897b37047cc83ff9b7a375c7c443e98b5a522a18ac14f2bcd0b0655b962323550a76468953e81ef172c077c5ad0bc9034e4a591df12bd033e1df91e92c15007e30c80cf079a184439e80ef01a60f3c1e883b703b2005400f80f706b20d6c0b7829d12ca175c4c189030e5a050c82c82910526549214ec96512061cb40a1905a81ef24540eb80cf06fa034c0ee82f705f21bec07783d1076e182430c83e90cea548438d812d121e175c396877f11c61e6c3a7834111f903be06783cd1259034e06783cd01ee262c07780cf01ee0f3c1e8898312ca26044c381ab0bae0ea406940f7819e0f341e7829d1366267c07b80ef0eba12f430486190e3a0b043c589d9029a233c8d192cd11f10b061d481d903ae44c488b8e09052627443b0429d81de1d7425e80cf079e0f3430886090c321cf438e829d135e0cec396914507ce462a14ec6090c3203bc3ae871d097a033c30c83cd0c221cf40ec872d23160ffc1f386d72c6d05362d6973281ef033c1e8890e81df033c1e8890f019e208c0a6801f019e0f3400a83d102de0f3c00d80ef076e184430c873d053a267c07b88f8853b076414e80dd05820adc4cd967512090b067fc900906263f7214ec1ab11ee23d4475872d2b8d053606783cd125a186406783cd0c221cf40d585d712fe0f3c00a801b07a203bc1db83d903b226ac47b88f50e5a0cec163967711c220543c18317062a1afc0a682c1053926ae30c80cf079a184439e897f079e005400d83d101de12f406e89ab135a0adcb3c8980935b1cb480449ab8c1218644d6871d0e5a0adc897497f819e0f3c4df83cf2cf2260a411c3cf12411bb635f8943052a0a4c7fe44bd897a033c37d837d0f0e1dd42de89270e12252a25ec0cf1ba60f441e683cf097a1c1449344bd939e25fc4ed89bf074a06ac2eb80d384a2208a067c00d0036034c3768183135612f426480ce9357034c1c2958a92371e2c1f846ed8dda182430c80d30eae1c746e98f150f161bb40698757130226b40c1899b135616b42e4867d240a58dc4678353233e525c4cf46eda33624521f4c3592c6d034e1f4800d003600540ed81dd075e0e6c061973901a50fa630486191bfa0fa4376891b1bf20eac6ff871d001a075c00d89e71bf6003400a89c9013611b423b85189bff0fa43768df9075637ec48d8dfd0c1218640cd871d1c1a27246ff85189c1b182430c871d001a075c00d89e69bff1bb41af83e9002a4fb26fcc1db03ba37e41cd4dfb801a007c0ca81308ddb246c1f58dfd0756245430c96370dda00340eb801b124e37ec4f3c0cb13ce09bc13690f093cf3eac1348fbc87d337f41f48dff0756279a704d13104d243f24f3c6090c32075c38e89e71ba6427c134907693cf075c89889e721f937fe1f883e99bfa076c0ee83e90736075c6ff8e0713cf09a448d43e987d25b6c48a49c993ce1c144e44e05a1e6446c1338fc09bfb24546fe800d0036032c0ec81d7048e1b7c7024dfd922a003400d80cb1bfa38160eb8f991c03370448d4dfd801a0054a0086df0992026c1af96369bf71c144af4df9801a005400d80cb018537de35d83b52e1137d60789694852f0eb400681db03ae006c14b97089be3209c2ec969a9bdb184400a925e9bd30efca618de5a38635926f1c91b0182) (ReplayFast.packedGroup 6 0x22da001c645009a018c86d8e2f00063d1c040823100d2022453d90c50cd6017487184bf1ae2111c99d8ec510823e7c45a95b5117e437a040c0031e8e191403190db21124cd43f587b108da322492788b721be12447cf80fd014e0312001c645009a018c86d902f1c5e38c407f8081030205ec857905521a2000c84493350fe21e9cba98447089a2764862853b25fd000e18e822f242a01cc112822b218a0a2c324866b089a000c25f90e28103078404090c508ae4342040c1e1088e03fc452808106210786132908901fe493c99790c5114a12ac86f4063a05e018c7fa909d03c2431422c88951e8e00a407f9435211200e483a804d24ae513c03a84e920aa05ec0858e7903fe42bc3d2823d0f7e4e4c75a41e1a13a018c7fa902f288211ac7cf802f057e4224130924f03c241d2130d4411f3e029c07e84910956098486f42bfa8823e7c05380fd08d600e483a95bf249e437c2488261818a1ebc45886d9117e438a031d02f00c601b4032806f20aa3d1c84481e520ea4274014810b02f6014400390d108de513c2748261215e08f4a138eb50cbe0b5c87181210f824a8a031d02f1c5e0afc83a89a521124274031823f047a3d1c857826180520984a208f9f020215341864063857e41d402690d108de427471789a52112495c862806327fe097c1ed90e3288251ec7cf8f4702024dda1edc65f284d0afe81781e521124274a20845f1f3e43140f0d0d104ce00d49a78f47020201644638237215e0784130c18121a24d0481741e580724272086c10d215d078e86892a5021b1d34873403983ca3d1c08690c5007242ec44a90db0c4a262c64490e321be0a4c134868104c23fd499a87eb0fda22a4926880726c21a6420a81e3057a16cc01a881084c307947a3810d218a262c87180392176322486f8681112a010422d806b03be081ca3d8301048a226c04d93b90c1a18040ca818f0ab2108c82a84dd002a4df415f87ea807309847fa803903ca3d1c08690c508be262c86d83db10fe1f748db801508c741549ad90d087b7097c134826721be3e7c257931e84c300e40f28f4704c23e7c02d810d218a262c87192a30fd6493420a87a321be097c25780d084c3016c0f28f47021a43143c787dd236e4a8c106c98b21c507961ed90db03ca42ec015810d218a083413043db83ca42ec31880570ca2113c4b191050623437c108c6d521c5079602b810d218a079486d865104224a8c99a90e328fe3fd2108c02b0fd646dc926821128c610542238f9f0962437a130c45f1fe90836148820d082a437c13086df21b50986328844f134246dc108420d80ae1f748db92a3266a438c36c90da83cb0434862845f1fea2254a2096951f3e099c2ff830c821b018c130810d03ca3d1c22590bb28823e7c13381010db24ddc87141e5821a111c130865d00c6079485d803921a24c44857820d0fd6493420a87ce841b08340d6941305163fd482a8065272e4a5a0f2c26100c60792086c26100c60c447a3810d21760796644944121be3e7c0f283db0fb9043613083111e8e11e42148463021a42bc12089888623098403185231f3e252c080862b0622437c36890e28a4700ac1309441217618c429187dd106a4a6471f825f09220342291c06307b746dc951830d8db2438a130d0db061a19749d78260861b436c32e81df040e111c22684491e8e42ec86882610082226ca3180650fba3fd48db81ac84c3436c0ef82071f3e0984223844d08923d1c85d90d1007612b46d0889a84c33e7c312865d00c638b41ed8f47005608448db889913423fd414580ab01e601b482a830d04c20212108c62504210f6e312865d0422083e8db9419266a3fd2086c10d205e03a43ee87e521a24a6c41d92cb0fbe147c27481910ae9043632e8063021a1fac41f820f07b64b2a231d0c508c64c448684463a0aa18c471690af11164c5c18487eb2616485c92685230a4e1f7c71f861d282e376a188c3112582118a52ec74d215d161e2d984810b0d2956003924093f702bc252927293cf16b4382929f2409276e1aa873e93b3108c21284a98952128427b85a4906f00b441b49d18016001c0ba49cf8bea11d42bb49c9963e530c58c49bf868a23aa4d9d03702f63d62298c5cf0a6109ce15a8272935f15846db431587860c524d6c5c92a25253e019894e881b00dc20649ab8c3e4d824d3c3392c492696019943e8c5f00cc317499f80664fca4cdc0b91b510a262ae8288932b0eb49ec491f8b6a247a0fcc3b303f10fb611a83ec8d6f16fc35b47a98bae06e21cbc389072d18e631c87a893231aa476e498b88c24eaa4c3c33b2951260e8ff91d293033a144fd4305905e0c124bfc5cd289909ce1dd827292cb5b64746495f8c6659ba4abc3412935254619f91b485c70ed41714279806609e21bcc5cd06f10a8e1e482a2929700c495c49458c662972175c03305d524fe1ae8c94872f0e5c52a492d9d92249e2d58b2d11da2cbc6ce973916512486a818882922b0ef421f48ed8b5a2cda475cd1b0bc91d3e62a888287ff0cec1ff46158f165852308c6ed20320a4488940d38eae59aa006c00d01a517e61cf81dd83ba268a1ffc2c72471076e55b82952355075e018923b2531006e00b8914802b017c95190e3264e435a006c8ed11d600340eb801b03b60a1c06580151bc6374200ac1db03ae0a1c006801b0196))) (q (ReplayFast.packedGroup 6 0x3162828826814f3c7c1378f72813f16b41f240898e5a000a040c72b0005017652c88cf233e545201cd4ab2a0100be26e855d0aa900b60f78e80805716fc3bc4015849600fc12240038056436c00190bb005a113c7a38449218a262c8718447018a01ac86883f700ba42bc0179075007e427400a87eb0fda1fbc45488b50f8e43ac37090df0d024de47cf87b52b8a08c49b7929702f24224817905503a20a4c184805f006e042c36481510f26038c72940158056436c00190bb005a113c7a38449218a00bc83a909d1316434422380390a86415400a8d71211100e601590db000642ec016844f1e8e11248628447277100be02e90af005a111c00190bb0056436c22490c5018a43442278f47007206440cb9055205e4a443ee91b7282600ba01cc02d088e000c85d802b21b61124862844f1e8e01acae28f9f213a00ac86d8003217600b42278f47089243144c590e3088e188c01c405d8056436c00190bb005a113c7a38449218a262c871806b21a2111c311819b2b8a42747cf809f20ea00e6a0b803904ce1f8484488070ce226e41808ff4805b42740408f47000642ec01680a711461e9c16c8ff50056436c44f92171ab21244926805d026e18747cf907501070114970405d81023d1c00190bb005a029c45187a70056436c44f92171ab235b444e929b00ba38b486f86d521c6192c04485af005a01647308eb9010612ec25b84d3020250ea053d0d10056436c00190bb00ba188c33b864f08ba4312044d0c508ba4342040c05d08ee434202ec05d1e8e000c85d802b21b6188c04092171ada13a405390c5018a19dc45187a7011242bc24190d121d641542fa96ae8113029c86280c5000642ec01590db0112437c086907512c64272086c0a7218a031400190bb0056436c311805d1e8e06648738081242e19dc45187a71ada13a401682ef2aca04320ccc02b21b601747a380032176020490b8d6d09d21d3470190d1215e43ac81785f5033215e2086c301213a0b647fa40c58056436c328802e814f00ac86d864f000642ec02e8f470102485c6b684e921a24c943278059113a228c94d87a71d72371428f81790ae9020684e889f107e1e9400190bb00ba3d1c016802b21b64e2416c90e31fea51e486280590c9e434421b8dc50a3e05e42bb85f521d50176595805d21120204862909d0056436c3278003217608c483a896321be022637090ea81030174017406385a254ea02ec003217600ac86d862300ba437c84e8063218a3b441084063a13a02040318ff48103000c85d802b21b6188c02d91050419018e84e802b21b6000c85d862328f2438c882805f08c501760f29075007e00ac86d8651000642ec3118677113e227490b91b7026e3e7c02e90c5133208ec857936320aa4a5c868405d800642ec01590db0ca2188c33b889f242e04dc7cf889d041e4272029c1911a75013603680812d1100ae37190ea8007000c01590db26824342015c02b08d24342015c0032776439c3a68003005641d4a27850921a100ae85780032776439c310804b00a601340f29089046a42747a3802b21a2142493a94fd0922437c20a82690fc24934455889f0d3617ec33b404d80a6013411a805d1e8d014e0298f4703ca4224031805d889a0172031c1e52112076400193bb21ce012c03190d10a1249d421294fd18ae180430185790b6e1c0c3848c59186230e2031c19921a1014e00183ed009b0794844400380064272017d32f2111000e029802f20ea01340018ff500c6436c8688471254a439ca3d823b14b9020607981c12e25014e017907500063fd4031902f1c5e38c47a3802900a6029c8628081088e513c92790d10a021284a258c48810342247a390db0102022433490e2814f3d1c03190db089a014c844902f005200bc83a80031fea022487186d5014e437a044c65100ae0134149910507e6187c7cf90df096609f497b405380c6436c8178029005e41d402990df01124314053c8a502023e7ca3290d08113000c7fa8671010311541804053805e41d40268d1f21a100be0018ff500c6436c8178035005e029c86f8053113e4934a31887f1f3e097c02384b325ed014e7a390db0102014c86240818072422486d867101121b5404040a79e8e00e484490db006a077c20a87e5249a1e9c44f8053218a19c404482e90f9a192c82a90e305364d749f44089888e0c02029c44d12dd00be01c908921b60104017924d113e014c862864f03c60ba48578447046a51ea029c06f0f6500bea31887f082a3e7c12f90df09664c7a001c02f000611b47a34003805e111c00190750072422403190db205e00d402980ff05b251f404487a50f4e3e7c86f924d114618f4259842710fe06a412f90e70d7a0206871864b05d100be00190750072422403190db205e00d4017828b052a438c04090df014e3d1c07f8088814f018c86d92bd03c642ba044c06321b6000c83a902f006a10543f287a7007242240ff8ef320aa43146f990d08103000c83a80392112018c86d902f006a00bc14a90e30cd60a2c312863d09623e7c07e80a728c6099c0eb87e509221e9c2118007008208a49198f47049a07fc18e9054805f00bc7a380ff0102437c25885fd1f3d020620a826912d100be2fe802f1f3d017699790c4805f010401c9089116e29e4320810c800740bc3228003005e00a47cf8f4708da) (q (ReplayFast.packedGroup 6 0xf6a374caa317721ba450c883d10411a962d6882284cb0ec413281eb0d4a3a0241fcca71a0920f62d68b8d107e2d745d5809f2e2a223c35f8831166620f4b2a8b7e907f0e8c2d682b92e31208e417885f07ca2eaa410c5ad171a202e5a483db85760f6a044c08919f11ba63748bb687ef0fdcb3846e98dd22ee42d685c9101655b43518b7e86f70d641bd481d868e279a374c6e91771202e2d6922710151ba65ae85ad194e2eaa313c08f07520f2c2d685e72732220c44291a3233e2344af88db52e661d9437486530c4e1a44449481190222faa40cc2bb2d4920466538c10901b2344405d20516dd1ff670588828fdb1cb45fe47e5901a36d23f0c3d508b202ac940452384c2148a3efc5c909024a1407286c7235d1f3eb3d928682270d24b8b4073822601ca3e6c34911d51f061df83a1294e0ad48ca47bfa95a484c93c407380e605d23dbc6c72e291ece44788312c891ec607a8ff68f5f0b2c1a789dc8f4b08acace47a38746525c8c98bce8f27220c6e340898e7e0222188c3112b851dc6320841e8d7b16f40f087708d470d34b19463189c64dea311c0912722022c01145fd8bba08440e645fb873e2f3a1fec0ab033e55ec01d802287f711742bc43f98ac249421fbc79d11ca529a047c08f12b20fdc2d689610b5625041fc9739126d0fe6047895907ee16b44b085a9129a16ac4a085e9111e1ac44188b052c8a24a21fbc08f12b217241fb83fd07f64f8c2f28883233e215c4a981ab1222251c04789590b920fe406b8ead292e24ba1fcc3f907f613ce2e384c2895f0f5c13e81c487ef12bc318893709e60fda2c0c5ad10464812299c72b0b0113ce2d585ad0bf912be0478958892b047c27943f787ee0ddc311408f892a023c4a989110796188a24ac495095e023c6f7975f01ae04f44a9853310e21e740478953099a24ec1fd8379128d16061a38750895f023c2e7895287ef0ff41fc83fb0b9e12ba047c8ef0f26250435e855d129a023c1fb88690bf625821fbc6a30d7a1594425858111fd023e2d7849507ee0ff41fd8de7011e1a3c37d849a8f271af42ae894d0922125435e8565099a23fc49d8581108e21942fd85fd8bfa25822fdc3f707fa17ea24ac495126d1af624a8937099613343c588610d791e3e2dc87890bed12562658495128113ce38484f2805f176401747778e2e479a3a2c1830b491b4621e92410c02001c21144b38846247a24ec075247d125624e8495096618762ed86988967244447783bf0c3a251a24ec4b3122225840d583fb07fa16cc2eb882110a6202c3e9881d105e0fdc24e88ee8c8b55840ad932d09ba186e2a9852d8cda0c02259c4cd127623bc4a3849507f6174c3a2852d138218c42d989bb0966559c47086448a5b176c1fe83f907ae356c0e480d7027a186c42c885b109221bc2c0852d096616cc486955f13d112ce70b84b28d3316e434c46bd87ee0fe48ac91690d57108420f8007280d1a8e266893a893b2adc24e80fd2b85187606f861c8d371c2486746998f0a17da2c0c3f707f201f4228457b8c06123a24ac57b0b0212542ae863112a517fe181801e8b0315942c085db237a1cfc00186310e5a27522c0c63112f113be20f96d90c821dc224ac49507ee13bc3c290bc89df16e424884cd083e5b6432087850ee112564b084cd0aea15ec1df84910b660e8c2ff897509de0d241ef882911a25474a45920513521bec4e5896507ee0fe4ab390b3092a02244e944ef89de241a2bdc57b0c6223fc2b289528af715ec2eb81ab077e0ff41fd894d0b5e16041a4881f12c2209ca6583df074224722bdc56b0aba1a642bd89528d3318c448444ef8ad6159431889e48937126c42884ee8af717442bd87772e4919ae1a48d8d26be499a32fc0090845192652a84208c8b52644da4419883255c2318c3bf0c45007e39f801e8c470ff41fc872b29da173c43946218f16584a30ec3f907f6175491b81bc8a670ff41fc872b0a65186e1fc83fb098517fe1fb83fd0e0616c49538a58895f202c25745fdae7225022fdc7030b6213ba2c0c3f707fa0fec38194a5109915ee1fe83f9028a14b2257c86d095d15662ee94da89eb0eac96444f389e615f427a454d83de19ec126453b855228e2293d0351ead148e129837f05a20a048f58045004507761e98213055607741c7833513b914064e48b0c83b7468c8cf81da89770b2c47944b7994e15fc3a244b387f60ff440544b18afa15ec257c72b0a5512aea61884311b2160442f9278890712040de87d30fae213c3dc879d093a040c22584c288df0cfc1a0833b15bd11ae85090a70892428a231c0432c9204ca22cc5db052e072222bc4ab2db110de2d694b32a09109e1e68daf2a92084c1c787252c8e0aaa1f9c6b524190fb62d58d9a87b70e84b8c42a184a20adc1504311905e217c2e480ee84130a4402d8208827708fc77f400d801a04ea186c00d0f6d0b660068818801f003400742bf801a516214dc00d18610a5e0068be684fb003455f4265801a2602130c00d139908ae00689c6844b00344e24211801a26da107c00d132d083600686aa83ff003435141e5801a25ea0f1c00d112d0786006896c83b3003430d4023801a008a0ebc05f268d07469aa8774838312041bc41a98b7e58120ccc5ad026f171c622410d87921ff2071c5d72991007e3978002801b003449a8297003d) (ReplayFast.packedGroup 6 0x2776a82956716e90dc6b9a8371066a0f8c15c8b4e86e31c941df8b4f05721cb4b8c8b6306e23ab4ad5832e9373559c1df89b914b24e745b949b9976a26e4a4549d9adc627742e489d893bb5b8c34249d98bce25b46a949d78e12282a462c9d713b2112446249d9a182113c79e49d7a16642dc2268f3a93ab06c4b0049d38082012c0cf49cd826a2732465c8cb008211aa4e6d02701cf039c50b49cb877a4e724e4d6ad13f1271e1a496a6938b0d9423790a493771a244dbc0b3091d11be4dd846f136d26ee23789ba93830d9485849bb86920d1456e49b9a40a0e8c3818bcf199126de5728347198d26d66848cd50e0633424d4c34118812696541895514b526861df88832906223a4cbca3114c225545434995945a530c512498b8b1650224c4c34f28551ae616583328d531ae435481d8930316b42d48a8892f71b3c372421d8e721cdc10e4979877e35924bac2cb0e72310a3c0c78112c21b1c4b7d505193925b61e490fe8957047c25541098bd21eec08446f989c61be24b4c01909ca521a4b1c613091e4a4a4b0d50519c92566a828cf692a7058449c494d9106467cb7f494b90624e720abc15f02ad251e35991ea81a70b440694941aada33948e48cb0927701acb2949378f66366a49ac48f0c26182c39e492f8abe133a494cd0f2ada33aa48ec38923fe25da488c5dd07ae46a40e4816504f924361ad95209213057ca71490782c225220abc157004523fe6228a3091fb1c24479d5050e5a261a477c3c701ca336246cc9770735231e2e39278917f3614a5348b580e2008a458d27917152266a47932a912f21dc0448279075e1acc52188b10fe6225c8f593d904ae0a1a44bc89711322862458c897011209e443b83af14325784b0983cf11332c6c5ae96f52be5225e13c88772c2921fe1d793e690ef02243c3827890e7085c12348698e7e5bd47eb485b84260d5cb2c48118d7e291213cc279099609e450c8089299620f406887851f41202e165822111f91d56384875480e701cc154427984f22eda3f6c99f055909e613c8b8d143222c41df8b492e7a57f213cc08904f22e3450c887f0de20efc5d58b1b10e6037c35f87ed1ca51bc68f382870c860ed435891eb008a094c0d7884307ae503c0698d950de208ac4c881d88fdb1fb442d96f484f32e3450c82790292202a13ccb8d077e20440448a19076a1acc0a48d9b2e2a220c35f91a304f20a1c12991eb008a4b8415783d710d109e60a48279113217242f397191106223c43b919f10625c741f187252dea0cd461147ed912e1fb213cc14904f1204645a8b8d143217a41df8883111e467c418971d0e4a22fc40882bb159a22446138d6507a606ec63b48bfabfa0f8c1a48acc916b2e341df808914320ed435981491b365c5444186bf2346467cb8e88b5050e094c8f5804525c20abcb7a83d510d122d6551889902252296068883d1f4121de1cf8b6e84f32d7458d80dd2aa105262d58ba2813f15cc89440899772022413c8a19013e052421b88b490831cb4673481987a6548a408c819114920361e786208293027c13c8149086f1e2ca498b32829310dc5c6814916662c6cb2b85d70f462dfa0a4c279013e10dc1eb8149298221da21bca191132022204fcbb7143209e4044809f086e20345a482b716b910de5db809f04f22044a9583ad086d204604f8279143222fc42085ad10222adc3ec88e7020e2d7245fcd491665027e0448a191132027c45acb8d11630aec5a4409f971a2edc2d68bab1666171c04f83bf2732220c35f919f2caa5bd43bf48a598da0ae46424899971a0ae45ae408981122ee2352cda125b5022604482790d4a1e2c95a835513b65bd489946a5971a09e40448a1911320efc5d58b1b0ba6037c35281bc91330e8ca6083bf16fe2eac19f91b32931225eb2a8bcc8d4b4694ae140898d4a0f6404446ad8cf6188c35646a5976e2e3435295c2912b5aec93b4437a7ce2dbc21b8b7e81130224ac18bb704f220362d683cf23e6366c40688849127094c36d86e125be0a043008202907f549c2d247978f2e2142044c279107e02245db8b5d0b5a28649308b1a811328644498cc3112a0d54044489587a2345472e91f91925224e43f8a1891231cb463e487f96ba12dc5d548798e7e21deb7a8002907f342c2d6883f196921064208beb01c2304243ac3a90f7d216639689d6908f0ea42e487be907b2e8c0608b488cb3037c41e427997722a8c32c84cb10b209e44238a1890e721a48d08891175521c62e991ec90db1d649324869963647545d5485d83d6465a42dd6571665120e06f848290b3216413c83a317562ccc2e983490f4647b4b368b7e90b3216413c40c5818a3bea42ccb5d14323bec413919f020d001600287dc820f529c5d5408f80fa041a002c08f0009214e047887490a3023c43c484d811e4d42424c08f10ed1e4604787908f2f023c3cb4847974623345a44279971a196426586590f1628645d1884716360f2c5d580df07ee12047748b5d10ba2d241e786bf075a265412992d525e65674037920701e247ac13f80090d5e09e4a2948478f160f44b098bab1dd22d22421c3d7035e1ad41d882531d0a50149688d37019208ac8e28da29083037406f8cbc8f5b2adc3d68102907b477455b4823a17a1ba62fa90b48cb31ba45db44c18d861dec32c84c084e7030413948218b56)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x26443a794151c660a2c58887d1128126461118929149207a406a88432ace5a8c321c5c92ad2190a494c2231252225484f8a891e9211dc869492983d25bdc11180d5076206bc4d782531d0a0f5c968822b0fda480c34786b304c208842e48b8b0bce2214468929d125125864dc90dc8e9f03d41b88ff6844703542ef8add0e9e07a406a85df04463b2453a8961108628a42e4878d24f255b42df888314d6367c705496183d2088c2ef87430e9e3b2406a83b10f1a55b44a386b314d656948e442238e9e094c0f480d50762177c74289610d6a210ca02885d17ce465c69b80c70f1a16fc8f38d9f0e1e0bd4186822b132256740ec83b70992177c2f48883234629542bc82cd02ae008c0ce822328f60ab252ad0a52da6475462649618e9e094c0f480d50762177cb7b87430f1a0a1c4a386b303d63684ad2942f239258241db83d70b92179c44191a3233e25848ea8b10935f07a452a474f83d21d3c7648a53194e29ca4b7c4c90af11d3e0f485e91106468c8cf8b53259a25bc58843e58e9e0f922acc5bd135d0dc62ac83711809156606f80e117c507a60f48559166638d406a8e3323922f323f6c25307625014140942f0dca36840fb87ec97cf0ec48e54b338ab207a406a83b10bbe50543c68b330b7e367c1868bcd9d925bc2599c3b1128e1acc76495a523925bc2572c88323462854504928514052b7e330936c95bb26143c6455983d21562566c03b25cd259623e86e128c20a0c02392e68ab33b242ac8a14929b0ec475e44f3883e19044b241e981aa0ec42798985129a1ad40f48253050207acba08b3683d30354279894d0bbe122c4c280f50f1a3fdc264849109d20b5c12f90d30ac2427c07e80ff1f423d2425680a1217a07ac0f4407589ba154403a932a8917177c06a94150d6a16ec26e83b1035e177442185a5091649a41c484a505092a2607f81011fee1a947d049dd8abe2252497c5df0f1919c6130866f0ce224bc2a8494d81aa13cc44a855f0bbe261492848958bbe133a0f4c1e920ed13ce06a83b109e6253444a86b513ba094c14081eb160e249cbb049dd951216a4bb08acc912b253427980d50d6a210c4ee8757151216a41f28883111e467c418889507c60ae459181eb2b7a58c4b8e9505232e031c3928b51071208444c44a89896e2d6a4eed6a307ca220c442888f233e234441889dc929b13cc06a83b10bbe5bdc1f29761110a23445448b19282a296458f86b3159a0a1c4a381eb2b4a47244a64acd994e2c2a544c4f32dee0f9444288d11106467c06a83b1035e2a2412983d71d0a4b4411582ab055e50bc34786b304c2160c1109710951313ccb7b83e5111e20c444288d11106467c06a83b113ba1d5c359889507c60ae459181eb2a0a4b9c5a896071d5922561d88335112a12dcb8e872d16a125d619f8b82912b26341ea88951d5913ce06a83b10bbe13cc4418885234623445448975282a2ea458b85a914b24b345d78b590b7e367cab6830d16f525d654484f3111e20c444288d101aa06bc4218ba916b2296415c8baf07c61d5c8f387150e1e0cd41a4833f153e2dec0ad82cb07aa25d41964a8989e622144688883234603545448ba9162e29649668baf16b20a1c0f58b2e957f2c3c9668b5095135bdcab6956716f528b6ab38b5093bb5c7439289dd16b629645b049dd85723bec1f183352ada57245c149a38b522ea24a5c5bf053513cebb18ba881ab03542798a0e8f67171c24084c289e713cc4a580d50f66171c76485e69297035450a4937877e23aa2acc7b7141113ce50580d581aa24dc2798b8916221f442d584c9170d13ce4a585c70bba06bc06a85590abe137449b8a2d0eae16f42d2847f09922e1c2d585e71106467c42b950509e62dd24a5c9371711156649b855917122e2c58885a90fa1156649b8b890b8e2e2c93c8883233e2772279cead02da035c2798558926f035449b8a8912965914413882f2346217caaa83e50b56132458a494b873e0d1458b85cb134620bc42f894b0bcd2a265b58b0d2ec216ac2648b68926f5cd449b974116e60ed45448b6d0b7a12dc5a782530d660a1c3bc82e703da2442279c42909e52a262d4956d2ace2d8a49bc0d5126e252e2d584c9173d24de49b8b6a81ab035450780d51d92252c2e583bd0bce223c418939d141529eeab389f6929703547648a0b140628541cf83450b8e23ac1dc969e81ab252c06a8a799ade2e22516cb65172206645c440d592960354588494b945a0ef42f48e65111e252c5b54a2d81aa28b252ecbf1096e2f7a516d735161927662d68b90938b16a45c549b98892431a1b8c0dd196103561b884dd0bba06bc0c185df145a26e42b0815b0c364c3c2ac8ead01aa1c9433683d726da27144ec4a2d89ba17740d785bd0b4a0ed435985dd099e1294378848b050a27961c49268938b16ecba584a10b4926e63c689e486e326e44e28a2d06e229562f48883233e25beab3864392c212dc4b74371937227140ad8a2d06e2479c2df83b50d6617740d786430712557a321c281050a190c25294b686e317a4447883111061fecb7b83710d0928b61da83d70de20a1c4a3808301a927a615c8b229373177c38f89b9136a1e3487449b9ad4617a444288d1111e20c44dc49c58bbe15e4ab389c493cf513c141461b82b6177430d930e939b177c2bc89cc93cb559c1b2846f2161) (ReplayFast.packedGroup 6 0x28eca5f8a42821f0eb42ee83d10bfa0734b4c816b021e00cc0f688d8857b177c2678ae90c8617a42af8883110a468c46882bd09152ba63a79399079224f41e58be0912754145744773a00a3d4c07d8fba82cb48643b985bd2ac9005e06a801704a60f3c0b28dcf112620141f94bc786be092a291c21f0a46052c1cd4893802e224c06a890b02c9224e06a801715b20594a958dcf079e094c1d6953911265a4495689912b3a2b7416a86050407080c369828091270eb4a9c952b04a60f3cb04800711252cceab3880482cb059406a80170d6a48340648253079e2444402416581aa005c1e7825315b205949da956723320d4c18c96911322201636d959c86334bcc31d831915b91e96110880482cb035400b8ad9079e094c1d693b502ca2ccc17592d11d0a1e9492a4b33a76a0f3c1d68367166608bc36d89129667094c92a8e810da656720b2c01701aa094c31f81650dc250ba0b2c5dd079e07240b2863f10664ed412983ad06ce0b643698abf1225020e12983ad01052b761e78253075a0e6c3698d3695b3021cac68acd8d1e569255fc22f0dc23a02291c2d30442148a544c21f0c7529763848c16923b03845e44063841e069a00bc01701aa0eb43708d3700c603d4b319607035e17741e88511123a3c141f5495985d609fa319c6331aa9249e2d58927178d19c605988d68a230f446e7956706ce0faa184c03f06b635dc10182918c0a4802031c01701aa1e1c31f88ed00c64984583428daa7e2cda031cc330fa22efa026c9992d920a0a00bc0d5075a01341f5838907a20f3400b95210cfa1b84264828510ba0a040f68063012e11b423b8461151258a414680190261018e06a83ad07d6092cb7c80630ace144445e406381aa0eb41f583d1079a018c2af8a891b422502031cd0f1b36220c44291a311a20af4338401781aa01341d683eb07120f441e6952112b201e437086db050a0a0405c82310206018c00b85ad16c10a362ab828d0e4a5a8c56c420985220c243f4820892b3035402683ad07d60f441e6952101ea5a542a686e3116e092cb7c88c52dc2018a3ddc1ed2ba9040e2f487bb0205201639c832e8e3b138c39e465b8e3a1834afa453d89ba10ec1f3809a8877010401e851487cf019c03594da857b4b3452e953f096e30520b3cbef2a7e2f7a07ccb61240a2d3a031c5e91106468cab68abe80b74cbca47832e80af059c03140518dae092a026c0d5075a0f6412f85df06be0d4c1f3804d087613a426e855f03061e1c37086e30db617a444487b9099e0b9424885bb2c6203d402b8079046a08ec04d82830502014405c84a5072a040c08485a5002e14f415e8003100a196c4549085210626ac840405783065a5425284ad12b22314b708bf91aba015c117805a80af015c07c49598a824894a25800300ae381a02dc05b12b2390c79d80ff1fcd256679980ff1fbd016e8478e4320d1015e02d8f211fc2015c32d405b81fe3cd402d865a8877013406a83e706b20d4c1af85df0af217a44418885233e23443c386e10992343c172867124c22974a9f8ca712b10b961d685dd0c7e47fc0e481652c0e09de4bb82d8821f091cbb29232812b3fcc84d80ff1e89013606a83e7075a177c21d86e10dc601342648095021e03d4b038be6821f34dc26e835906a60d7c1d6863f2d2a56946d08a891282091c0f68277019a0e6c00c82e52d0a51bc4c58516809b0d4c1af83ad021e03d469b81af0bba47fc0e4816505b20e3c026410f9a6e0eb41ac835306be133cb18810f0476026c141801300ce01ac25692d70519043e26e9695095a5d2c915810f0e4638f4098839b002609dc4a0824692cb08ec5668282887703541a983ad0dc21b8c56e84c9012a2594912843b048e07b40fd80f52cc617745994095812a08ec9734add81aa0f9c37083ad0bbe133cb188add01ea2f9eb3185dd23fe2cce48e82d895bb035437085df099e58c41af825f03f608d411d809b050601ac25690bf21263fac837907f1b1242d2544d31b1b422a224e1c0330b49196e32d8add13860af256ec01705263fc207ccc3520f242648488fe3097e03e256cd4730ce3122c3384083a41a020c14045fd8032002cb3185fc95a342ac1424a89ac9205ba52ad61501a91aa63ac86a91a6d14460d3851108f928a6a188550937305fc79449af80de0194125400f87a217740d781c9001e02cc29f499184a60eb4a73920c82ef05dc79f497b84a6573404e803f2ba913b681390cf09da42d24a0d22525ea155a494cda12b891d3e2d685ab15fd1bb61e486ec891717a444191a30916172c9438c97194a12ac655448b89162fa2376c6ed273119c656c8ad11a5e2b6a321d1291eda03fc80b448b97de2f7c2558aaa84470e9c5c841e98d5e180c300802d12f503560f48a0f12521374274822303d203541d886430d6a16ec71a8e3321c2122c3a7825323d6472442e8281099212b425290bd0c5219c42b0853f28960da40509057218e42c47a4806102fe112c41b4671ae960bd4915448b8c86122c494464384460354494887d03d25b8c32185c91282179a321c92909ba088c06a83b10bbe06bc2ee864304a63a141eb92d104561fb433892028c8707a411180d5125221f4b7195670c85250671a8e331106468c8cf9505128247245ba494196a64b34588492983d2283c11181e901aa177c4948a492d46)) (q (ReplayFast.packedGroup 6 0xed44a34479802e225a09dc4790275234e03295ae8c5b094c6a841bb87a606ea206c62d0819231e1ac871e860b0e8418248a1868259923f1c0350fc50c361d8830c905b26145b44807876a1acc3bc46ed8b5a1bb23dbc5ad0f6d20161a480e5056a37223dbc3a311d50fce1f987cc8ddb0e8c3e643f3874231aa0edc5ab16ad03560ed86ed07e60ef454987810742035459c43f383b60fcc58546ed96a6076e37683f30f6e20140ed85ab1629076e08981db18b520163db86ed0b92179c447883111065c54363880507e62c5a402c1db1b191ede1f987b70b56300c4aa8cfe8f6f1edc3f9c5c90bce220c8d1928517111ede1f985c90bce220c8cf94a718091bb637683f30f6e1fcc2d5895515f51fce37683f30f6e55440728a9e8f6f2ac42d587b715651fa630f87968f6316ac2d48afc8f030d24b9f45e38776178a1f9c3f316ae2e7c394d531294d178e15a95fc87e716ac1f985e3077e2a7c2e486850bce1c9444788311aca2dacab68b7b165e0f540b689888bc716ac1f985e32ada28b22f1c5ab0f6d041606082b70209148e5c8927f167d0fce5c385ab07e632c42e385e31106467cab3852287e7559c2d58ca707e51bb65798ad30c8e2bc21eec33f2a0a464c1d083dc8da7296490988c68c8f171c2d5861187921b1c93845238b9225b43c04511aada2dd2246ca6d2de629fa1f9d56d19c90db63968684864729fc34a8a4a85c71234b5c42d582023ce2111d6cb044631ca0fac1f50c8e0104123404d8476191a00ec245049600fc04d401781aa0134a6e80d5009a0db400e80168407094c291401d9b9e0fcc12983cf1009005e06a804d06da54ac6e78787079e094c00b83ad063600741aa816110da1e941308d3701060a041cd863b1aa23464191882d040613742b0940a84075b7c2e482e30bc9007606a804d06360db46e7952b079e094c1d68511255a5a4400e839b05aa1814306953904a6080c96f451181aa01341b6831b2a560f3c12983ad25e61b4c56e920d05020114a9c851086db035402683cf04a60db41f98b33002e2f321b6c0d50f0e013400b831b06da1844ab386a3079e1724b4886ed25aa523410f92db13211bb6b6f88ff1449184618c93b486db0354026831b079e094c1d6836d2c660bac370828086db035402693b501aa005c026836d01061b4c48983ad157e0d9a2fec3cb0d890db63c392f30d7e0db2288d68f2c110db6b6f893d14190c6e0438acd0ffd0b9654389fd0956298a171c883110a2bdc468831a835b28244aa8a14809b035402680171b9e17247648ae50bcd059604b867d178d0136171816501aa013451e80170fe606b2171ca5502cb03540268a3d002e05941719199035b18440d685ad28e6289c396895514d90b8e0b280d507a217f42ee81af075a18fc8ff83eb284a581c4bb895882cb03540268a3d002e05942e4836d0bca221446882e305ca2554543953f14c50db62d6899685cb2984a9f8a4e85c72894a9f8a30835b28c4500959514e1059606a83ad0a2203541e886e105c9013606a804d035a547c00b80d5035a0eb4026836d07e20e24b2e83ad231a1acc0b28a491d920d7cb0982e3071207b414292e11b4248cc3768a0886db005c06a81ad1b9e1ec20d6c04d01aa0eb4b0980a307120db44c787290d6606b41424729802e03540269613079a0f44394436d809a0354b098389002e0eb41b686b3148659740b289cd28ae1fa21b6c0d5009a584c1e880170e3e26042e4836d0bca29944418885226223440ed831a8fd31b3cb20404d81aa01341d693e7002e1e1c4c087e923e60edc9cc956d14da1b1c52847e981aa013400b8dcf0f0e1ec650183cb130228744d28d2f2732293c3638a628e5326042e485e51106467c3089473294e1cb4536404d809a005c50246a9807e1aa21b6c9f314c2296c2558a4e86372654518404d81aa1e1c1d6804d06b207ac8cd919907125c6c14082c3ad6e1b74afa404d802e03543c38981009a17242f28883233e0f6412f85df0e3e1ec4532909b219e0db416185790e52201c223867d0636228486c938905d242e4a3090728f634e648d583c914451c7651f9172809b03543c3801707a2466c38f804c86db51cc1b68a608d5300f432a95868c87172c3df461194462944aca89f28637005cb07804d81ce04d40264309941628746968a1684af1cdcb2c41e9a49e36fc140404d94ca40b200bc0d5002e5374026410f84a60884354831a809b043c26482570612043c00b80d5075a02848c686b5009a07a212bc25701ea005cb27448b8c22250a184c10f0d6a095c07a80d5075a005c05192ed050208ecb274257802e29520d6c6b31486095c8cb410f81aa005c1d683f1079a0f44087909f21ca06b4a4980f5112a3fdc223856701fa03fcaa08fa11e92422c4cc88d3218d06b600b909f01aa0eb41f883d1035a03d47fb80fd01fe3e84ae88f48835b043c00b90e5213e03541d683f107a2028c1ec825f0f620a5407f8f49048208d486e908b0c961fa40d642bd8e3a155a087c0d5002e043cb0a80f4839b19ec0ec410f81aa005c08794931b9e1afc0e641e981460eb41848d4c821f1b6400b80d5075a543c08741cdac260edc4939398821f043c35f85e91106467c59385c92361043e00b80d5075a028c08786d512c9043e06a8017075a263c0518ad90d7e07a4998810f057a) (q (ReplayFast.packedGroup 6 0x11d422384e9218e42f47a490dd0c9e4dc46b643198b56267207cc7352a19020e07c872f0b5617242f28883233e36ac04180d1001e0c6418487870e7e241218cc31901a21e1c65183af0f0e578459043198b5617242f28883233e36ac50683af0f0e0a36af08a0481f31cbc2d585c90bca220c8cf8dab010627f4397808301a203e48cc828b0b9216ac2f28883233e0dcc443879b0f962214468886b127a552c0608b7312da0a34395842706a6084c3a88753027a3ebc3839267195a14c207cc5c90b561794441919f2bb217244ca8b3881071cbc0078a2512ca0f441d683f107d6358c39781af233203e418c86e1010503e62d585c90bc222144688883233e576407c472f801e1cba4b2c00f0e5e16ac2e485e51106467c4c489dd0b5617242f2888511a20f348cc8d63163e25943828b0c8e5f286443b8479114914be0a3872f0a5d0b764418885233e203c16e877e94771cd46ae481d8e562072513c5ab144d26066d58980946336acaec8b50944f55a4aec4a258e7e02024fecb832a962cf24eec9892e5926765c68b1113130f2c6a54981abb22f82493d5d916a520e63959472853b0f1c6a5400f801e0a723a7c5a911d5186630c8bce801f003c0f28a13002e2d0c15d8112801f003c0f28b868c630e845a144f5900e2614173429d83ca2a720b3c29d1109003e27a800f03ca059c1d789272dee14442fed5e11659059e27a81e52dc6059c422851082cf17a444288d102cd003e00784f52c6a5b8c00b80d11f42427c0f28a13162a03f42fe44f58f0e5b8c27a81e52ace1446ab68b7889eb1e1c27a81e515620f2c2e58aff0e9e179c6ae88850e5a2344573953f23322b8227ac1e50b921e1cb7185e71106468c27a8511250e2de2288d56d17f513d62e487872dc6179c44288d12332059e0b38ba686db2bcc4fc8ee915f107960f284f50b5614441b686310b8e371c447883107420f6cb56849286db14440f2801709ea16ac1b68ac68c630f6c4fe44f58a22005c0f28630854b06bc756816d09ea0a9441c47df86820e94163811f2b6114463ef81e5001e16acb1a8510928f55b459347df83ca005c2e485ab0fbe552cab68b82925726ec518848e83cb559c0f249278f0e1d5c2ee81af0b7a249ca9a86a112d1109e1a984268c6316ac2e083a10b5617241df87cc83cb07943188a8c8ffb55b454b463d8c7a1904ba346598cb22c023c9c3a11aad18c60f28631002e172c2d585e7111e20c454889eb122a2a62318c00f03ca58d42e586312a962a9a318c7931521123636696108493084c12443fb87a64b22184ca0d01822cf20f2c3ed002e003c44288d103ca2894b1a898883cb005c00785cb06120fec1de848d03ca289a246c5ab2d961f321fdc3091106468c2e59287110a23440078b75091a0796441919f23561afc6da87252346306409e8ab701ae47c411083d30bbe1ff457b89dd04b60794318820d2e3e2c142c5858913160fec2ad448d802e148a184c883001e0f3c18483f107022bda184c883002e0344007848d079e220c57b919f23460b0415283cb0b964a1c1848a0d23aa251a184d6350b9603448cc948d043e0c24b4a89812d161b8425e448d879e2bdc1c083eb2346306409e919f05820a946da87252356172c9439635002e1234223855f0aae3e5484986e108aa432c4ce90b4891b1234506892b2d2912362e5948d01425a541b9c48d140d0b761b982dc9463096c1554a2d84264e346a842038066080a513d59516ea0d242e585ab2e8a1794447883116ea124c1d08b3c944b28941a48b10944b17242d585e5111e20c458883bf07be288e1d08b0893bb220c8cf91a306d6084c16049cd8ffa1792205c36b081642c24d2c6db05591e4e2e583cf04a62bdc3c947678e0a1d9a4ccd5ad2a09191e3238b16932f1724ab4877a932355b458742a185422a7a493c3af0eae17741e881af09ba264c2de92190eea1694350848f016602d4756947082cf54fc5b440d58e4a05b44a4400f801e2d5c0b3800f01aa249ca67956719e65b8cab64927973e255458a4167801e03544938cb90b8e16b43ae85e52ada220c4428ca12346467c4688167183236d4a9f813d0e4a252464c4927801e249cab385ad079217242f3939911061b1c8cf950519dd249e06a800f079216b44938c2f1819249e1e485ad12aa2becaca80f728e61e7c67788850e4a04f446889492a7e335a007c927002e003c2e480d50b56179c441888511a226444cad54b16c126468cf950518e2319ca9f83cd18ca0d3416594852ace2f424c0cb4d168e34bc59d493d969a2344a9f8b3a8fbf16ac2e0d56d16791236aa58a1c886b0304584400f8fbe005c068892701aa18fcab396070bd2220c8cf800f1f2a529c49e848c801f18fc00b80d10bbe27742bc85c1088e003c71a86e30db610d23efc5e91106467c4c085ab24c21f7c50a416791a2559c8cc8166931f1abc9594989963e54745844981a94e2c5a4b6caa7068e2dca47fc8ff091d25963b183a7161925664a18fa0928f2a7c58b959916f5249e49380d5075e16ac2e485e71106467c4a38b232a0a57845a849478b5617242f38883233e005c06894a7142a24f45a282b71f7d250e50480c1167124f60608b44924f1e1c06a48ff8d160e6a20cc5bd083123661e48cd890b70f4c42d44f5879a13d222cc3d508b117fe28f85fe912f) (ReplayFast.packedGroup 6 0x581cbab48b183e65b9242fcaf915ea361c56448418e56210206ac0d5020a26f4458485590be21548ce85e09163283c53585c914a2005c5c695d911ce217c5368a43116129b65c695d911ce217c2e480ef81de2e42528ca51141d29ae5c383f71711294659f8a279cba2e2214fc703166103560828a51053e03542e49739001e2a745138aa294a3035414f88bfae72052214fc0d5053e22fc2e4800f15e2289c13c48bf8b92290c57a88bf15e50a7e06a814914860a7c13c8a5114ea24045394a51879212dc68187fb8e5616a46ae429f8292290c1d9829f2bda1bec53994a711c61e6cab38a6b06670d04a6a429f802e12dc1e485c91906340c12882b70b5249e4a39956d11061c9467287fb07aa0b2c756816d01ae0a7c19940d581aa283c394c4b71711035606a872901121cac528947281ab1ca45d785ad2ada51cc06a8b7a94ab525c5bd4a518b5a2eba527c3591bd52806aec847893e355b45a8499982922a4a42cc73f10b2000a139c33f1331051e2e49568820f28c40834105820a051c52783bf2e7a10fc4f88c64828f04145048105028e09cc4f8c47913e217a2139c27316720aec5ac895107b62d442d481f916b509ce1ec8272828f04140a34273ae06044c5494147ae822d82082c1051416041425b8b6a821b16b45b94105820a04341ec8017028e09e2086c273142a043450345059d920eec2e483dd0bca0ad44418505149509ce139801707b209e448bc5c51d92245a139c3bb1d9209cc15a8a0684e7172413949f1910614468cf89ac87bb3b2493e83a1140d09ce93e8511074227c2082c10508f20eec50085e8820b0f741398a5514a20ae40fc97170bd20cfc4448b7b16f22cf43dc810494ab0f745218a5194a216a425b8ba894a30ae41dd85c924fa0e8425b8b4484e70f7452a814914a22c143478a9104e62a7252aca4314a30ae45288d9b111e20c42f183e306922a42528c5a902262a82521c3b30e2e57b2516d52f140357fc44143dd940228b20a3ca151d921b1c0a3410d84a20ad42e386c707ba0434a758a0c945b5d0450e4a0187b2177c3c6964293fb177c2bb90d293ef5b2cb51927c80c7158403148c38e0a1d4446088c310d62344b1549f5878e53a2426c6c10d8621324f7c37f279527b6025842293bb33848a349cf82f247624d3c389071e0d5c19442f1834a0bc40cf44f58b7a13d2333c3cb0e56199a4cac64f247d1f96168812529dd0b8639687e505c1253665b8c0912aa341a474c9870efd1e8639f92fb00050dbe1b787a090534904aac47f984a2178c3fc962e903b0f4c516480d90060cca158c35110ba07ac4a682b104aa048a20cc61b2ac10b7e39594a92bb1083e011820f083104a619b82de8247048c094802285330cec14c48018b9e1cac8e69211295900e638283a700711e5e1d48a9083ef07dc011475f84a20ad4aad45fd890210ac2fe84c30d7e44fa151d67110020a8a32cc1eb06b2466c6bf875f2e3517f62e684811a490a8655282a10bfa20343c596152c260f344ca8aab15662ab4363872d21ca4e7c00145fd85422a9454e878b10390db61a992b485432a94150865915322a74547879706da0efc12996551aa21afc2fe4797a9962a9a32cc79715390db654f8829152d0a8655282a1153a196456489cf06d9236eb4897568cb3196454848298ba61e8a32cc9cf077e0e8447494ed04f2196415d8a0113de54744d388db13da20c45e78a7a8cb30efcafe882911a2547450080c113ba196455c49ddaace2c044a88aee8cb3196450048e991c223a446888312a3a57f415d8a00939f1e1440e49a7934e209cb228bcf13ea1ebc4fb49a7a346467c6da82c10e5a084c4fb499d8e1e0832334c6690879233610692188f83199415642a1954a1f041508ad3158a27ccb5588cd133a2b6a150ca91054227aa4cec785213d1f065788acb15aa1f0457d49959526255454f4305a50a03943ec830492db596cb224965a93a544249ec3650499241616582fe909318c47d0482b866e2a5a40ec63110551e5e5498a9f07ee27aa397c00323ca433a27ac3b509e919a6624864e81a7094c1e980d28c9f19a499782ac8c6327ac0608a908bfb2a7c06b94b88b23537c57745838bae1e8a298c5ad0b0510ce5b4811f174110c621884330f2d14461a48d3885bb17241e2873501f215f46ae41478e56265a07ccdab028e03e20a4c083001e144416e81492dc65bdc1df8531130a18c41a4949d135914c645d8b6885bb1444041800f05ba2e8a288c083001e14440a496e32dee2e1c1d789930f0e2da44d385fd16f1029e0538f4c8a231cbc29880830b222e1c8cc85108b231644a678b868b232e9c40e8b688a631cbc04195e91629148e1a78c4688eb0ec44c643fb845e53921f5c25907f5020e04183d90b56003c16e827886e70e3c1c082fa85930b2442443198eae472418685911b3d0b76395868481070c642d580830b9203442f2888511a20b74507800f0bbe0dcc59f852301823e542b986e116090b762d5800f04f2177c2f280d116ca283c59f80c1074a3e547d086db139e1b847cd84bd1f2e15dc2b981df1bbe192c3958347088e13a47c8935905b90c66007808304f216ac2e485df0bca220c8cf831906e61e341da81af0bbe50546d58b750e56576443d83d500061afc5a9825326a60aaa1b9d0d30aee15cc22e846908ee)))) (q (q (ReplayFast.packedGroup 6 0x1ce1b48072828b07c4ad18654825f36ac51b407393a208041c7807281db03b414e919910f103b614e82d7013e4ff400782d7013e128c07582a501da051414e80a1035e17740c192590b760f5c25084a5039203ac1d5821125a604bc1779222854b0b5c04f829d27fa0b5c04f829d001e5ce42648183054a16420a2c55f2c4205142bc4591ad46251a2bcc1270045128e31f829c857b0af42a942ef85de013a1e0c259276d0a7613c829d0bbe0b5c04f800f0bba0f5c8d489112ace20cc07583c1282a0a4c01280d7002e06bc3c690d30bd2220c44284c9233e215c4688579112613a492c85bb025e10742e3847f244642f426286fb09461e5c3b143c18bbe003c35882d7013e290c1d995ed0e2a1c3c115896f04d61d740058491219643341e086810d2e22bc3cc802505ae1b8c864948120de0bbc0f88abd21490a7613c85df05ae027c007829d282a244401285dd002e06bc3c6859109d249642dd812f083a488c85e86fb0e321c4411590e50b92128c2d685e5110a2344b9983e9167d128e248861109464382308c6290d0222b434b45918bbe1e34869896f001d0a7616b809f1222003c1d995ed05ae027c38a870f0456177c52186b104d61d7414e43c18c5218ac85a925b20dd0a76012849105ae132437185792192432c866861f0d021a5c4578799290241bc17782f5007e05da0a2c4dd0d39027e0a29199013d0a4e2d68aa6813f0a740a281e50dd6035404f8293078e16442d686ec85272ab455c83c114d9027e28f873f02e6177c4c987870ae6184404f9067230234fc294888322d2467c9129111052621ea308c61115691bb654b814f0f3d0eeeaa98ace86e334cc797429d83ca051406a95e923320b74587428f9106467c4c041458dd607940a2829d01aa2a341478aa707760dc452186478b562a721ddc3710b522a821b8c3bb14590a3e1d185ad03560eec2e288d52a5e1edc69395510df6221419a82b5051e1eac1628a911c922a3a14ec6eb028a035455781e5078e0a7457c85ad0d8a0394579429d8ff62bd4521837115e105160f286eb01aa051432383bb053a554c6b5429d828a191c1dd85c50dda2c7a0a2c149076657b438b88a50776241c0a2829d0afa237a483c8a5077625cc51648a5914a0f1c6b587d911ce5762452cc070cb316a441c464793b20a745884611a9be2baa0f2c1e501aa1bac58d895517550c164528a1883cb0c143758611092216ac0f286470b962434a2f890711de29545d788e111a21964597490791de2ebc5a285cb2a3a233c8cf8a548c8f1bac06a86468c2326b43758611060a172c0d694450fb2239ca538db514aa1c9448349f3943a285c43a8a06935b184418286eb035a003cb9c92610b5a20164aa8bae8c230c1437580d5162a5ce458f8611162d1b4e8cc8c008c23172453a450595522ae44238ab487cb12dc58b43058a0a1bac06a8305163616ac1f28baa860b14141828ba28a0b141430886eb0da611e42d58a208da714143758305100a5b8c3694805801e1564b7b86d3878e1b140728b9e8c23141418286eb171223bc5c345058a0a0c1400786eb01aa184460786d30ac204b4adb89908da7201458c86d3162d201658f8611801e1564308450581aa2c42182c27913e626b4375850508f2201418289f7025a1584adb4805900a2882182ca73035616b45d78b83060a2d32539d6cb2aa24c3407282b5168927de1e385cb2d4627dcaa885e5056a03944428c9125e23232402c5cb0b5a2a9c5d788051699141652185050b5225545d44505a4c21412529c0e51689141600b85049443172caa885e501ca223c41885e3168927ce4d686eb13e61fcc37549f3878e290c51085a913e528864aa8d028fe727643f949f38d8a03945c449ad8dd603544d68b1a93e316b458f49ad935a2c4400b8a212e7a2f724d6c6b1160a184658c85c90b52184458b49738b522c62497c5ad0b52305a490cd27175d0f761ee8a7291570e846b046eb820a2d3a0edc7d116b1041608281db0dd60eac2d693e713e1214e23c8793924254ba375c1db2e822d4a0edc10503b624345b041db81aa1bac3c98b6110a6076c521874e90a7214c1de8a2d16b9214e65a9503110654bc69f85ab1966290c657479397c62fbc5f583bf145a16ac2d48be514862fa2375c0d516162d84082855916a61d3c00b86ea8e9f16a45ad46eb8b96179444788311412245459c434d87421d3a082cb4f01aa04145498b0b0dd60f34165834d290a316a375d59516a10dc62d58a2c820b266406a8105002e0dc426489fc86e3035449785df020a11e400b89850ae617a4441919f01ea3fac4d6837084d70ecc1fa4105820a17a4441888f234620c45a996cb077e0f84610826b0b9625cc0de426b87420aec1ef834913e50416135810502922aac4f98ac515aa5aac3c9426b8eba0ecc1fa86b1148609aa1b8c37114a509ae24885df0bd2220c442919f14fe30840d584c90af2432c36d86e301ea43348648feb0d02192c30f89730d2e0f2c6da826b04c622ac0e9881b0dd6214a53fc96f212529ee2948002820b2b4c0418cae81ab03540828b4f299e2d848cc8b510b5a55b2082c0d5020a2d4a081c08f04da040a515c60d145529c61d791f481ab29c4a6780d516e617245b58a758b5a1842538c0d5020a2d92536c5ad145929ae1258015252d2946b998b3a937b) (q (ReplayFast.packedGroup 6 0x45c1f496d300510c5600a801f02121d5c1d983c1022e0c541f4c35b09450c5613c814d06290f06165835107810f8e2d68b4c82130424594952b00290f0623f963a869b0be4019847e83ff1c0c5be4109940a07fc2e4810883ff0ef4732892102430aec590410987b2007c08b8a1f13e21794442888f11a220c41f183352da62c7c29883e90d1e1bec00a82cb02ba01e408b81091b4a02e406b80550782048c17e803f1bd6008ca57972a80ab10d4b628bd6803f00540ff835b003e04842ac834d138a01541a885cb2ad62dd21a6c055003e04840ff8335053728142e583bd002a156473289a311d60e845904055802a007c090855900a9048600f801503fe0d6c2ef83f90242172c00a81ff06b60cd4b5185e5110a223c46888312dda314a090c01f002a07fc1ad8121002a177c1fc4121802a01560ff835b022e0cd4014c5c90699007e0ff8117002a0d6c13c8351066a0c5400f829b1651007e09684e906b609e41a8817905ae287c84990211e6e1d0401490450216015409087bd0f86007c0a8434d943e25cc2f2888f10620f8c58843158b8a0c541a643b98a22209a18ac29b18820c54627429b8b8a24b41de879f11d6053c14d434d97862f2c5de8bc107720d3225dc0df0d890a6e1d08c1e83ff00540ff81a7237e12ec3ab83b308fe0a6a25dc1ff0bbe434cb19878c89471e1c9ec447f859605741f5812288d301b4b0e429b8b922cc493c8883233e541459341ffac660a6c2ef9633282a045c00a82cb02ba07fc1d983eb024612ec9f095ef0e1e08ac1e9814b157608846c043eb83660faa0ffc01505960f4c08b85df0f1a3d24234812d0ac215b40ff819d0b92449485e813d218e112cb7085e51106468c23f4469822e5a8c2ef878d213e11a450f41ff8a0e07fa23fcbc52322312a18cd0b10e9243a20a6cb27067e2ca208bc3d7002a0534165815910ce0d440ae93010442557c8de95630b2603ac091819d022e12bc01f934505f905360a683d7002a557c177ca2504f10a6e2f4888f10622c84502829b05762ca214dcb2716522c841e295fc829b0f5c8f98015802a0b5c04f85df029a505414d91c91c660c643c6429b802a074e0978478829b005423c82d7013e1a8c097413fa732357436295e30f3d005609f8015053504fe17785df029a290c09f81d30f1a0b5c2e582930bca220c8cf90d3013e1ff4a808aa30abe172c2f2888323460f2c9cc8d5d18322adc35f8725027a035c8f8932f218e12fc580974115e511a62e589cc85df005409f8a8c829b04fc0a682ef002a0b5c04f85050b96179444288d103a6217c17785cb0bca220c1e596cb11d6268419a8e0b152d0bbe2d685a91605074e0a6813f0526005454685cb0bca220c8cf91a3183236d409e872512921ff20a6d739027e00540a681d313d60ef47328a9e83a70054546414d955e2bcc1e58e6513f104fe0e982ef029a5d04aca82d7013e2dd41e98b3f05ae04fc04f42ef83a6565417781d307960b5c04f846908fe290cb65878088ff16a41e58b4707421e02234d5950796172c36293990f9a035c35f96cb07421a9c3588b3d055a08844a5445d87a6087c35c42ef829a0bbc5218b9085df074c1e5814d05ae027c5c889c50d621e7c9cc8d5d027a1afc39286a716ea202c4a5424f84421ae20e9c1d3029a093a164cb0f03762c1a127c0152e822c420e9c14d002a093c5218c0b13e2074a127c9731622074e1df85c914461f3209fc5ad0b961794441919f1b6a1c9c44288d12e8a0ea4b9989310e021a4409f414da3320b5c04f83cf05de11742e585ad0bca220c8cf8db52356221446897450e4e2dec59e86c107520534380813fa33e468c0d583cb15ee30648d58db5049e04fc32981d30592206a22ed19905de16b400a8990871f020404442efa3320bbcb9c959517050bbeb9c801513e255b436942a58f5e2c8214ed4df16f90a6e0a486470b9217940a48883233e2a34a8081c284b704bc0444211825e21da0ffcdeb0a120bf20e1c00f154503b601f96d480b305f44dc401581da147c0d782d7013e00544fe8e350992052409791c901a2212454e4015802a03b40d782d7013e177c0e191990e8647240a4851f0bbe034454e86310dc21b8c2678f991f2e111c30f8f950ae611a422e847709d23e447c98f1900b220da0e1c0ed025f147c51240cb84b60aba04cc0690131005600a85df0196466409740cb802a177c065812f94861e32065c0150b760b5c04f80ed0b8a147c1eb878727fa1cfc00180cb025e13240c186691c2e42fc2948521209a070c4c1847f11da4f8a097c0ed0a3e177c0ff40cb81da0b5c04f884307ae071428f924b13a21714b4680cb2d2a3b242f28883233e04ba0ffc4c90aed01ce1d5848d00e607fc0a282a9055e1b2c4b8871903e633120a2c38f11620e5a039c3ab0dae5284156838f04b6199432b81d8802b0b5c04f807301d60f5c108829d04260d3c2918297028a555c00a42118bbe03b428f82d7013e084414e84c90dc21b8c36d86690f1a16fc353873f2aee0a6a14ec2d7013e03b428f85df0ae6132437186690142432485f8f3f089a2caa108c2d7013e1e1c9fe859080e70b5c04f884301da171428f83d70bbe0714108878d076657b438a870f04560abc1568397091a088403942118bbe15cc16b809f27fa46643c3968d03f627ca100c34f27a5) (ReplayFast.packedGroup 6 0xfb43958a2d11062214a39899706ee215c4278b531712120424f92890d821b0c40f869309b2136c42688510f8a20ec14f8b85082615b400081511f0d0a7e2fe8b288537245c507428f87b62e42131ca0b16d220845b242118422007c59d85c511762cfcb9c8b4d07c63112108c263020e171400f828f1afa5ce428f8211170655b414d84c92dc10846b9c83d10b7605648de83550fca164c0a78211095e0a7c9b2429b8e5636acab688e30afa21bcb54842b175d0a3eb9c83d10b76147c06a8b730b5a55b45b18159237a4adc3f284af0b260844110829a84c7098c00f828f0b8a07fc45d872b0bd213244418b85233e215c435887b124e1afc5c4842b0a5616141bc80d72a9e2ca20ffc8bb2a6207fa147cb65077e0ee421f4263803e098cb9c828e853704ac20e829a853f04ac20e866f05374d1428d428f9d9217145058c451439098e00f8250842f069421d821684a3282c45d8a0e842f12bc09281a083f312043b341e58b8a31145c141d5950e298446c8a808213289450c4107820e2d1c50b81091b9e2e2c0a6c3bf2e7a10fa084c107142e2d1c5d88109171607542e485e91106467c6d58b7d02b2109c5984109820e2ec400f88bb16d9041e0a6810901aa16a42e481e5037a373c08385e5110a2344a61887f029e2d32083c1090b9216a42f28883233e041c5188b5c83cb16a450a8ca71411053608483bf03c9045e1ab9548821316a42f78109022e09e2084c5a90bde0f5c00f8a2502b207e4084814d0b5217241eb85e5110a2344a61815904221c9425a9635175d08461aa8d6882132d945b58355021107e600f88bb03f22cea0ffcdab16e907e61ed8a0a83cb03541cf85c90b5226fa0eacb5b1cba2ea20decb3f144e2d4a0a7ca1d16c239745d7414d92022e220a2d56704f1045e43b8089075e4634ab68b7e821312d43928d68820b0e5c34640ef8c2e525a039c14f168d007e16b801f01aa03bc03989f1021103be07785ab022e01cc16b801f01aa290c58a40ef85ae007c06a8073002a045c0fc81e50b8a0a3c2f24073828a16b4077807305ae007c08289d907c6178c41391a3250a2eba0a2c2d7003e07942e285e5111e20c408283c70d8a03940778073168a178c3f940ef85ae0054039801f03ca147c0a285ad28be03ba0a2c2d7003e07942e285e5110a234408283c70d8a039493080150756045c039814529a21bec5039733150d01ce16b8015022e0534582868f03f21c5c1d9801f020a0f1c0d5812d03ca147c03981bd04a2178c15a83a10ff2209c40d81df2b9506f61dd8b3c829b264c08bc2d7003e03540f285c5029a06f449781170bc906f60a696a305ae007c082814d03ca171493089f2829b0b5c00f81e501aa053408286591631053616b801f020a05340de85a9138a2d1c2f1882723464a145d441bd85ae007c0f2814d020a0f1c2e286c50bca03944478831037a178c5c441bd85ae007c08283c714a61b120dcc0dd20b9053e2d489c51156285a0a6c90d002905161e3879f24c2053c50641179106467caec810482130b5c00f81e510720412014c3c71459007e00f8029022e042458483a1028a5d0458f4145802a07e430c8b0e8213007c00a81172a562c42077cb8307762ee2039cb7507762e3200fc01f029a00a403983bd01de468c4138109011205141f1843f1d910516441952e821301cc0a68029003e03bc8d188272dda005408481450b5a25d20a2c01f0052053403980ef2346220c0ea40ef802a17ac1de83d906ba172c09685df232206e40de813d01ae06840ce848d0ac2022c22180890f1a1cfc53d90c680e705340398089003e07fc2d687af29be2e0a039c145029a172c0778015003e042401484dd0ac20d740a6812d07560f3c9ec81ff0b4e16b4b71851717061cb43888e5301ae01ca0ffc14503ab172c2f34145803e05342e580151106468c0ea8089159e06e45ba801f002a0d74014812d028906e61ae81b883ab220c8d1801f002a00a42b0835d025a37740d04145879e0eac8cf91a315ee0b0410b814483730b2c1e98213272205741949687004604f412c9307037105160a2871106e505362f480150052220c00f835d0e2e04b41b98db1070e2bda0a5c2cb1b5d00a60a681d5022e005401495a117aa0efc4b9956d145a2f4c0a58bd883ab05345a385a9002a0f2c6ae8a2d0b821c944a98b48829b00a408b814d12e6045c00a95a116220e8434286190e4a0b220a5c01507660d443ab847f1aea1c3c16595ef27c205741e981610f4a052c55d414d83aa0e840a6861916fa1ebc598414d83aa0e842d4930d057605320eac029002a56844e2801507963574ab6879f0e4a2dd409e8938829b16a400f87af2de104261e98108805300a400a814d2a565d0459f414d969a00a608b80292d4600540a6952b0752172c0ea87bf171507562e585e5110a23441d487652e66220c8d181ab077a4c34aa887b72322098c06b813d053e206c100830703fd05362e585e5111e20c444191a3002a54ac5c883a12aa2464406b813d166e08045e78b828213084c0ea4029963e211c58c401f802a007c084875707660f040148559042221f2014c029003e042400a8ec90eae0ecc1e096f080530054014835b02120ecc25140298052005418a801f02121d5c1d983c1029a0a6c5ba83c31cca2e22014c015003e04243ab83b30782))) (q (ReplayFast.packedGroup 6 0x17241cf8a9f0d8e033a0dcc02901aa000445d847881ef2a64039c3c900e60002014c029161600a41f28a02813f28ec5874073849211e201bc5ad0b923112014c029006e01cc5b085ad03b501ce01b80730b5a4982039c029100900de5048073013e00a401b40738052000423c80730dd62d842d6803880e701cc0008479005203dc25786ea81ef3b24172403792aa2a1c07b8a62805300a401b86eb037211e40de973516a506e60dc8a3d2e72000421a41b98a3e075201bc2c1037200dc0dec7872e72003c1824037803e0f1c4aa8295259a468c41381bd0bc600da14ac955078e172c76486c527320a541ee41b9878e06e412442c188f206e425f847880e74b343ec88e7098100a603996a300520edc3e882c10dd6131c23c8001198212ac54943b7805201ccb51926085cb0f1c25d8000805328244aa8a8300e62554014801f00020b92014d6a3005211e2039c3b7035a13c4b9c80730e9e0fca039c5cb259a468c441926124f201ca278c3cb08f206e43a78a2c897728b423c43f380020f2c2e584bb15ae0fcc65843b7829213c44f583b7133113c6b7b84db90a600021dbc149076e498226cc7d911ce53b2124cec9145903661e585cb035616a426987d11aba1b149cc93e30e66036412444c78dd62d841118b5a8983280400044bf9d9200a20fbc3b106a20fac1ed82cb27c205740fb411382262a52007c00f002e000225ac0011531059e07280dd142903de0b380f6895f160453044a3a7a626bc00e449f8e565bd2243c149153111feaf48b0c85bf0d1c16f443f8b8a49e42d48709272a13c20eac1d516a510d61d08792883b16acb71882d2ded0fe63968b76861b0d4418643e98d6613d21f1c6fb0e121de42de8b8a87b70d4423f43c18b9a527a1ddc3470ea903e62e780f8829b17740a64129873e04a21dcc179117d0ede3d882a08743052432340d38362034a1bcc6eb1935027e16b809e81071244041414982f205221bbc5d70c4d0a6e1da965c83a306c44b441998ba613020a6c5610c8904de3ac81d0800304dc0008198826f000409b8b45029a000414d8b4311de0a7eb1a8b388537000414d8199969a007c59d819916890a6eb9c814c851b35bc5d74001851a16b43ae81370b96000400f85e7110a2344902829a851b04dc0a6829f051a28742f488832346467c9668b612a0a52345c1429f966e28140a681370bd258d444191a3259a2c8a146d679029904de0008379029a04dc000801f075e1e1c2de93e729261dd437d829f164904de09b8b4706ee0a3409b814d003e2cec5a694c3119e467c1e594ed29f236d45a48b3d0e4a0d541e693e702c253ca1bbc14d0f0e524c09b8b2086530e04a50428d80022c2409bc28d029a000400f8b1906525a8c5b68bb5026e2ea2160d6a305810ca6b9c96f70f0e0ebc1e58d5d0e5a46345be42c18fa22ea2146c329051a0b041bb8567003e1c7c34d43778002007c1bb83a90c862c321bbc01f16e50b0614680890b8a007c0a6800106ee0b0469685c5076d0b0604485a916e62c7c69f92610582220a1bbc5c50b52000400f8377143a00e4501437790ea29a2146c377051a0534b9c80d10f0e16a4930963512b22d5a1bbc14d2e7203443c3800106ee5b147d043778002280a194c377065216a40a683a10b9649842f08883076e34b4160cb6105820d5470543b7803e21d45b943a180020de600f8b1f161a066458b43778652007c5058a1d03322852194c14d2e722252191d7390f0e18f420f428d803e05345058787075e275c479828d14190c5646794c485372dcc505892505362c32188c30916f10c1e18390ef04da35ca183d0f90c1e448a164cb6d0ce652b2160cbb511fa2e0a14fc8f317810a6e2e592610c4d0a3e0b091c084c7172449b42498d061b2424388b8839f0d5c1244037a73a31d2002c037039e00140744223901234fa10bc37d2bd508460d2819d0ada04e20aac1550fc9083e5c194c316f90536000814d141e07fe53c8b10829b00040a68a07161236745a2414d803e05340ff8915105e1f64aaa973516d507fe0a685c9003e282c76483bd074226fa0a6c001029a280a0eac1d50dd5079645d8b6683ab22ec5ae4151aa0a2dd20a7c1390362143a083d3032dce1462000c00103ca041c6e780d11432022443b883d075e46344344107820e000413c85dd02b64cb40f2815103aa5b8c39285c9003e179c342888511a22cfc0a7953f051d07560f28107000209e40a896e3003e088c2ee815b265a1c942b084dd0aa610a42e4956101ae557c2f783b703aa1dfc47088e511a21e743b28323098e1b1c3d98a5682a3041c000827902a207960f283d10002373c43b921f01110796083800104f255842b084dd0992186a0a8c5dd02b64cb42b084dd0aa606bc3ab85bd0a1a054475687e50c3601c4059820e82a317740ad932d035e158426e85530b7a1d5c286866d0e7a184c24780b32ac1053e0a78ccd199e3ba466a414f85760f6c18885ab19b5000600082110b8a007c5a18b3b0b56053c1e88d63188a2d320a7c01f1676051e45d8b3e800308442e28107003e177c00083d102a2358cb7181471b56079462291bd0b12164c1aa8159029e085c2b684ce828f5b8c0a341518b8a03545b496352a962dca000c21101a2171408384e9036a05e400f8263053607fc181815911762e1c49985ab0182) (q (ReplayFast.packedGroup 6 0x4614411d800250ca08dc0010e3e2772089c4410aad040e081800118dd043e000967c821b00046284103800229dc52682b514bd03de07b8c610e0a30ea07bc7030e1230fa06cc00114be28bcafb8a8481ab00042fc8cdd2c36332a05dc0011299027e000837912da32a2042c3d3043e200c0ae40838dea1b3439d407b84265082039c00119ea0fdc6784037888e0212014c5b111e9007e15b8c80802f0004a2d40159a0e0006000801f002a00a41298017006e0f5c05d83b1131a05641a888671b16311a01bc0370002005403981b90bfe2c3a01bc037000200542d684da80e7000400f8015005254ac2ef9415061900de000801f002a06e4014952b006e2c7c588800f130a0efc4b9809e806f000400f8029002a06e414594df006e124435a8d37061a2e0c506877701b20a7201bc001002a06e41e5801f05ae1074516400f8eae034c0fb40018b9201cc01480370002003c1458a0b124a2a5459d83b9021a2dcc03d8b6f06ee179c5868885111223443dc8a510df60ea43b28149001e57e4ab68b6d16c6583c7568b6701ae040a03dc00f006e000454a83b9021a54bc0a4802916d6220c435919f05ba2d8c28f8a0b0b92177c39584c916ce15dc334807d08560f047b1813d084e0282039c00f006e00a4b1a810d08f2000454a814913120b7435a8b0d16c634dc09f4037801e2d9400780372e822dca01bc00f0002282c01b8b3b0576044a01bc00f00022a540a4802908f21bc423f40018002005c0dc8037001e06e45b283bf00e604345164073801e2d941df81b9000200a451685a70b5210744038b6d00e61bec1398b62806f0eb407b402d82de0af2007c00f005a00dc6c18b82805b00dc08d800f00f600a406a802d0112020c2e4802902da17a44418b37233e109a041cb1f291a2cda016caa701061cac5a6834712ba28740168baf0afe17a40de8883110e1bfc383919f10ae21ac3cd887b033212c43a9884d08564fda016c72b074a0d1c2e485e5145a220c4428889110e0dd48cf87f710961f2c3cd887b0a661d4c32586ff0e0e2ebc360884d0f22227c453883504061a5c01640d5954e05242e4802908f203540d7810f0c76244c06b86bf03b62eba087c3ad021e4ed208dc24900f5035650e828d163d01ee03d800f01aa070c0ea829281ab17240078d7d172101ee00781b9117616045c8400f801e01ec06a83b91b062a5a06ac001002e02ee39f8081037101ee00781d300f617a4441888f233e20c44bc815080f701ec54b80d5096901ee00083b503721acc45d83e311e62dd2007c00f2c6a00a2016c11d02360b6c206827104ea040405d867708621142007d735005a04bc03d800f030e09e4ab381fe830f17a4443879b1106467c25a834712661ac424885df0eba147c395853310f61d4c37f87071712192c3608791114e132434b85772195003e016800f005204bc039c3b50b7a01ca097c1490742070c54c407b9d92070c507402d805200044858001076a003c2de8029005a01ce8f386b70e1a08ac039402d837222ec00081b9170e0fb4441919f0581003e01696a30b92179444288d1001e55b4107400f8b9200b40078d7d1769003e01696a3025e17242f288870f361f2c4428865001e12446978aa700f6287209fc1af07a6094c1d6920d0736032406382d104fa2a24011412fad4600a400081b9025e0efc9cc86bf2caa088a097c001005204bc4858b8a825f00040148d2f12162e42016c02d025e06e409f839f030e5cf42494187868620aa09fc00f030e003c016812f0372172423c87fd2e721794442880f17162cfc3ef8b74805b00b40dc813f07b20efc0e182790b523b24ab389731cca2ea209fc00f027e061eb9c89c4827f00b40079739027d01ee08f834707761c2424a95bb030e1d44326807b2e0904fe01482792ace2c441e5813f04262ca2016c8bb0059070e1df839f00521a1413193990e4a0cd41a18a8f0d7e551a016c02d001e5ce454c843f171500b6014800f0a3e00b4507800109220a2c5c586f101b22c42016c3af0002094c8f386bb2aca0b9c016934510b61c82007c029001e5bdc0e180890b8a17944418885233e23446d5830500020a541df93990d7e088cb2a820e84472cc41118b36852b070c0078089060a0b941248294860b003c0448149154e088c55042e5801e02245c582231721070e0e188bb2dee17242f28883233e070c6d5802905ca58d45ba42e5adee17242f281c31106467c0a482c10002121c1d787872bc22a3a160c02907a6094c0698897050e0114408887a838705240dc81c2852b003c51242498052242c000410380fa040a101c3472b7619da0dec72b0ea25ac446440d5873e1862067c25307a621b4115825307a621b490182210406098414040738d66201c129965505cd00a606780730052035401b8b60819f033c1dc81bc83b72154473887a837b033c01480d5037a07561df839f0f01033e03980cf152606e623c8000819f01cc54980cf00020eb40dc41bd80e62d4a067c51f03aa01ce0de8073077200a406784b703b60352067c5c91d92179c441919f019d06f60398029037a03520edc037175d06f62f48883111e467c41894a712f22e22067d4a7142901ce03984b7153e033c00083ad08f206e60148dcf01ef4f9c512407380e627aa067c0cf096e2a7c0dc8728819f00a406a80f70372) (ReplayFast.packedGroup 6 0x2d2205ec039167e05e41de82dd017a17641a491df0d322d3205eca910cce2d22047cb4505ba2a4405e8b4910c22d1c5038039167e06d4aaa80df0fae1f543dc87cb017e158c5a083492b76023c933811f02425c0c09e814316762cf41a7814a817f281c54882dd099a2d0403e8f3f11b63faa05ec039167e0ef426c972480730b7401c8b49099a2d042658b45140e2d0c06f81c10f3a2394a80403985ba1e2c43082dd0f1602fc1e780bd23e654cc01c41ab92fe2d0207cc2dd0f162d1c07c81ab161202fc1e7963507de00e601c8b4c83570b743c58b492ebe0f446cb813d07de2d3459d83a7100103e65a48b4701f22a4205fcb39078e0b745a380bf152213345a081ab169a379cb9c95370d1e2d0c59e8b450bae16bc204872d0d8e53dc412878283570b743c5803906b64ad201ccb470e0616c43ae82dd16761c7c01c917f0aca2d2205fc2dd0f1605e405f8b4d0bae0a7a05fc2dd2e722d0c59c81b5168e13340b380f516820c8c2048fe6817b0b741e78a91017a54cc5a640bd85ba2d142668b41140e037c2eb84cb168612041e591d50fae1e74261842d0852534c36086c300fa1eb405f80bd10961f4c42787db035624642d9858705be2d1c34f828885bf102426a84d729ee1fa4229429f968e2a443ae8703298e2cf44228b3b026a1c7c81e40f989a60b743c580f9167a211459d87090c0e0b7c14f8b4c868b250c5ab40fb9e863e6407d8fee8303103c7968181203506c61b8905e80df0f3c0d981b1072a12e4011806f068a0aaa1c9cdb91a5205ec6ec4345879e0e0c94742758f16528a019c39300660bda039c073092909ce26383b68437070c10d833f02ad086e0e184c7043609cc1a280b707b9086e0e1821b068a06e210dc1c3016e0a5c19a821b081a1ebc249895504e9086e1658867237a558cab38d352516170c06b821b092609d43af93451c920eba26dc3d304260564b3493d3134e0b4c07595230d5a08aa263c349038512d625584b507bd130699e829888e711cc0208424849f0f4c39c824e893712042d7840909350006000963e8543000415044bf80021e8225dc0011b5910060008400896f000467044b580025362258c001299912be0009220895700049844495800229ba249c00114bd12460008bec890f000465444858002332a23fc00119e111e60008cec88b300046744451800233ea21fc001176d10d60008b1c886300045ff442780022fd220ec001181110360008a2e87e7000468643ed800234021f2c00118f10f8e0008a6687bb000457143c18002334a1ddc00119c50ee60008aec876f000455243af800229321d4c00118fd0e960008bda8743000464743978002322a1bbc001190d0dd60008ac2860b000461e42e58002318a16ec00116950b6e0008b9a85ab00045d242d180022eca161c00114350b060008c5e853b000459a42978002290214ac0011a2d0a4e0008bac851b000467a427b8002317213ac001150909ce00089fe84e300045454269800232ea131c001197d095e0008cb68493000460942238002337210fcd47139508265a8967116f107de2b781a4820f595436a83d304121ffc1299655041e08ac43683ad1b2a07dc8eb862d04260a0c0f6821f00220064075810706ae08ec098825704461334928422380020a844dd82492d2e1b6c11142578c5a087c07596550412041c141823b0db251e492788c504c5092616989ef049205c438f86f884930b4c4f792dd0a0605c2083c21f0032004431680eb07a65954104820f0456084c12b82d3260205c477b825323ae1b6412584852cb20644083813d01121c9435f80d70b9e1dec47088e711a21f643d48500843f082414181ed2caa083c11582d30c5a084c124821f2601098eb2b8b128493082414181ed07a61ffc1299655041e08ac4368d9523ae18b4109835704760a2c36d8249052e27bc22c8737099e4e2c7d090c7213e422c7a484470cba25aa124c6db00020a8410f92ad0262088e818905702f63d2210fc29723c1083e357966684135954104827b0c5a02ac10996290b31082631680ab04a65c34067c68f0d5e021c06742039b421ed20ffc22b072e0aba0fbc7590eb607620f7cb2101822cb20edd08d05aa3e3a0b2c37d27dd055e0008b80816f000405b40c780022eea039c00100e632a2010c3ad06be47dcb87949300420e1c1c480c703d65384b8d82f7232e04b416140c7a9261b8c00080c71a925c3c010835f2a42055c1ec825f2c7205940ed92f903de025c45e92970ac23384856905321363fcc86c82090e96421c97a800283df00046a4970f00420d7ca908157018e0594b1c81db25f22f1c04a92f519c2000c2b091e483b70d7c009808b02be24240ce8561027105961af81652925031ea49835f018e059637093f0818f3524b87802129260d7ca9081570dc6031a0abc0010112044c5c08b1d29ea2dc2089c00116bd031e1af95210e3e0eb4b879493004247dc1c481db1a32137c30681ef260607b42b089092466092c0b281130342055c06384230a2a169c0008b5f17022eec14c8b7082271584491811283b70a044af86dd0cb5075642e93cd23ad074e702826904da3e8a0e1c001171d06f63f38002837300045b841998bae3b520c3c18717e61c0c5fb41878e0a29720a8c71d0df6220451f917482930004643961f1a1904fe2569466825f))))) (q (q (q (ReplayFast.packedGroup 6 0x5c7f1811d0572027c2484017802e1244070824880e70b0c063839b2cf202ec0398897072e121e0e18483857600e205dc2c3018e0e6cb3c848300e701cc05d44838586034406386b3076a36841cd92db09063a0425f823b099e159c0fd4483acf2120c6d092db04363f9484680ff2b523ce2241c483112e03d4ad49694890759e410d845181a203047c7439b818e0b0c538827184e2070c10d8157073e589c1494073852601cc4a882b9022509c605b81b8821f059415440d98586036413881c3016e043c24289510445043e05b8343139d0366063827101b2043c0e182b9073610d414e811303da244425f439b850e044a087c0b708a20e6c19c81c3016e0aec087962707410e6e1e082bb07c902d605a839a88ff0054070825688a3116415d83a8825f04bc086439781a23e34060c33f01820e5a138c271018d0f8e05b82c284e30364a67843481b3120c13880d90bae114424a83e309761f3a228d63501b25ce4228870b0e5a0de4afb822288a311fc24392cd0fae1e74b38828c81b358d40da80b709760362138c45104e202dc38583ba89075654241845902f2125405b848506862702241c1b50906565422c8495095602dc2428d65104e468caaa828c89071e1c063447987021b6c155446f8c9e1102232c72b1121118625e803888a748f491f417ba09605ec8124433826a13eca4a442d8c0a3f2a206ca2b2689074e0e990ec87df0f4c40643df8d7e21c414a40c18586030416a43af84be0ebc5c943c989660f1e48f804b234d0efe5ce8b851bd22e5a1d7c33f14210e5650e8a17017a28321b8d5c527e9073633c81cc86df4e8c2fb434f81a204d4150846f06ca40cc7db80e7067e10ca1a6c33d068612121a3c3bf0792095a1a0c72d08f109a61f682b904d10cfe060803882371e3408d4297895e0a5a199d275084201040d1432388ca4ee216fc34913510b161d88904854b0bfc1658368853f41447a1817b20550a66827817b205109aea2596c0849f409c79f817b2099039607291af13e907761a8957e83830efc4b2414b868e052a093c5b9193d047e230844081f3152c49a85a4817f5b644f340bd8682077201cc12705ba02fc01c8b090bb6047c59f878f169a5d7c09e80f9152202f4382814b1692559c59e83c50e5a36ec4c3877f296220520a5c5cf0e56230a08fc3bf01f22a4405f812705ba00e458485db0d32132c5a68b430b66379490240f9824e0b7401c8b0929822cf407c85ef1672047c5a684cb168616cc14c411f80722c2416e80bf0c3903e65a4812700722c2416e94c1167a0b1c2ed80bd247204f4baf81c9167e0f5c6a09703140d02fe16e85f5024e00e458482dd017e2a44a608dc30aca2cf45a38b4901f21cd42e7910d167d02fe05f8b3f00722c2416e975f02f2049c16b814b168e04d407c811f2ace151459e872d207d052e01c8b0905ba5d7c09e812710c22d246cb80bd0b9e1cac4618b4c817f049c16e814b10c202fa0a5c179024e0b5c0a58b46835712647e84127940e093c5a68b450ba6049c59f8039161206ac5a495670f462cf20d5c03916120b742ed812703825c0c1eb81c9027a356c06b8b45167e0efca76872b11c62394437879d099a06aa0e0c2dd0382132c5a141c1824e093c5a68b45167e0b7401c8b090bb60fdc2d98b3903820f5c6888b470392133409e8b410cd62a442b5814d10522d22127c24f0f0a0b72127ca07168a174c0938b3f077e00e458482dd049e2d34b6587a3167a5304548834907be477c4138b47233e5454a888b490e4a1574304424f85ba049c59f8b45167600e458485db035e1d5c2dc887d07661dd41359219168e1bec3878b430d1e1a8410683f71672093c090848d01d613342478b410b4a134424d424f824e2cfc59d803916120b744a88b3d29822a446d38b4902da093a0e0c127167e0efc01c8b0900ba1c0c5a488b3067e559c59e41279676049c8cc8b3c824f0b7401c8b09167607045a4872b0b9e37bcbaf806d027a0f441e28dab11c6205c437879b239a2d1c2da812723e62a42093c303075605e42978957114205d426882c50df6049c17f82fb149e146a0e0c2dd03822d1c10fc78b10c1070601c8b092ace2cf46e78a9107a2070424b41dd8e5a0f143818333287a0dbc46041c185ba1e245a694c70ba62d1205ec03916120b741a3833b1522530459e408f85960d34a7f4039811e2d1c1e58a07053e0b7401c8785167e2d343b08a5911e2477c59e88cf11f62ce2047c0bd03822d2410f8b4d05ba023c548856b0bae281c14f96cb11e21e8c59c86db167a424c0ee8120843f137416e85d9011e2a442b5829f0f12156459f821f167507061e594ed11ce1f6405e81c1140d0a7e1528b3b00722cfc4e5829f140d0a9601c8b3f077a023c54881b505ba0a942b284cb1686281c16f85b5099a21f409684dd1af22d045a685150df61c645a285b3231e108c2ea80df09060404b4880411e4d0b7e16e84cd168e0b740478a910aca281c2658b43036a2d04204915908422d14b48962c854b2d24503872b29be394c59e80dd054a2ce214fc82723460706aaa8b44811f023c05ec039167d023eaf48b4906920ef416e80bd011e15743c28b4723be2d320a5c1352c79023e0bc808e817b02f45a38039167e0ef416e834902965b2c69883df1be22d220a5c17905ba1e1404740bf9176) (ReplayFast.packedGroup 6 0xcd20e0c1bd053a066c0c784cb04065d7c8f1835b06aa16e42da871f03820cd619a86df0db20bb431c82ad05060c1c8018c1a866b1e2c14541c18336063c0de829d0f1612244ed41bd853a065423981c1037a132c19a41bd88e60704020809d00d60a740c7819b04f206f42658490838306540cd829d08e612bc22781c109361252257c5b527ae164c26e85f727721b8c249449b8d32532c2ca9723143e396402a8f8c892b11cc22781c1053a063c0cd8195095e0d4425a84b329ae126c26582030dc2501424a44b5832a066c0e0844f095e0d44239829d031e11d4259c27927721cfc0de44af8e3e13b458c44ab9316535a24dd6b52125125602a80d11f29124e12890c8892310b421143358082082a0e0cb2908e606d48f181c084a342fc22490b4838311cc19a93b90382124439f835104a209e2248c18f033606f413c4335838211cc14e818f0336132c101847529ae1b6c37083350aae01acb648995212611ae1418a38866b4d3400d82ad1411070623981b5053a063c0cd8195066a07048f1846a8913535c23ac58b1316523c398446b8bb21a6426583bd03062b640f18feb01be11aa0e0c27908e60cd40cd85d1031e4ee40de87250e7e394c0e0835101be0e7c5b54473899a0a72235cba923be2eba232c041084202a62da80a883cb16340f241e38bb2078ca6d444f889e063c14e93bd099a51ea227c18f053a176c0e483d72c0e4ef206cc0d90869111e22386768827111c20940bd889e02f2226c44d0179112e22580bc8893112405e442f885e02f2204c40922c103962ea80e4817f519c05f408f86a2023a019c385006510c631b8472824f049c1f1442b816624aa1a6c63713d9078e2da85d9005e13748d3866d0a2a48fc00381e2866f0d3419b4427a6561374514440d90ee09e4a9a808887370e6c3c64409a0c214a48ba41bd837a41321ffc8ff0b490dbe1b7891d177d0dbe06e80df1865069e2ec836e80fb01f405e4181857631a20b8c0672bae4a340b8417f834e05dc150417d82fe05f40c04249833e09220d8d565247d05fe4d981b082fb05f40bf8f2a87f302f44b090bc87cb10ac05e40eb87a64cfa067c2530d5e033c07589e287bb0f5c91e84530cd20c04a9443d98e5628621e2c841057611921dfc6cd0cf255da16fc2df15790ee64e389c8875f1e141fa433787720cdc1ee43ab86ae136a1d4c1b91176070a1d2cf6701790e6e3ae807286ef39741494349881202f21a0c0b311690c561e288e8860b5adc14542e9ac96597a16dc3611e710aa6b03947a851745fc8bb874723010a1e505833f16d1093e88e9003060e5644891405580aa280a124c24f0541016620780590301052e09a80c5029507962ca85f682970a84811810d821a0d0c18240c5876e000600081b8817b0b6c05e8b9d0f0a0b6c05e8b9d299600e406280d1075e3e82062c4cb05b502f60628b8503ca2c4c1e882db017a2d9c1d5891a817b03145c282db03ca2c4cbaf813d017a2e640a58a9b29820ffc5bb414b818a2e1416d81e516265d7c09e80bd02962e620f2c0bd17320794a6f8b7683cb02f45cc80c5170a1d7416d83cb2a0257a439588e111ce467c54d88d10fb20d5460c8003027a07945cb856b034204b45b3840d0e0a433a0f2c0bd17321cac001842d0eba13a44318315295a487408c8b67073a35d205ec2db09962e4c50880bd018a2e1416d878b16262e544aa8ee916aa53745a040bd818a2e1416d956716ee373c54d80bd043e2e5a05ec0c5170a0b6cbaf813d0179031650880c505160a1c5bb8249162607943ae91c707ae557c54d833d0382174c5ca40c5818a2d52145c3f9050f092458981e50eba0a2c5aa828716550a2e50880c5818a2e52143c2db29822a6c0b683d5238e0f641098b950a46174c1a48b6703820efc392855d2cfd092650888f116aa0924595858305762ddcb2b8b408493570c41391a304910796508875d238e2e642e7828703ca2c4c6b094df16aa2ddcb2b8b2a83cb07945c9828703062e642e78a11172a0fdc5aa825311761e8c5b3847516ed07961438b9914222e540628b5510860792143cb99142200e415d872b2a8909c62e7872b06920702124ca112aaa2e52065c48f0d12032a105c42314fa10820f1d1bb0c82078c27e8489084501ee1e9807a83c312340ff41df8372055c3b5843480430b0c010829c8333055c16180b7037203541e282930ba61dfc4c3870500e504a63309262823b0c0c14584470cfa084c7cb8f8b0ca2082c8db889d05d24c947c48ddf1f2103862b2819e81b35554149407381b201cc1db40bb83720e7c0e14073853a031c16180bb00e50356396815681775ce4138409f8586031c0399739016e1ac404f80e101ae5a440cc80d5149202ea06ac6fb2d224ab410d80b70eda047405d828704ee077c10a80d5025217e421840d581aa109a094c12923a217ea05dd3052a9a12f41d480bb07c9066605b85bf2e7257b4403839d023a12d441391a3033210c41d2824905762542070c0e12bda06a41be838113610386246973904364db400182a90dc6132436d8341055a1a9c99781e101c208d4b4a84ad11890aa6246973904361ac41fa837d07020abc36586bd0db20aa410a848d26da000c26484530682038411a9695027e2312070c46b119646ea05dc37712da0e9204fc2c3018e01ccb9c80b701ea)) (q (ReplayFast.packedGroup 6 0x3fc2438065001e001402e80612d2a3fb405e8fe7289204fc25686010ac236842214061860201c407a84cf2d224ab46ca86b506fa09da02ec00f000a121c10d8033046e117c36c801b055a044a019c54d1e72076c07f8fe5116e428422580bd2146117c85340299e763d042248f3c801f0014007829d0ad61594014805d1e8a00cc79c806114721d243a680031e8225149e340619a563d1469482ef011e47241d98b29057630ac3818c2480671594019405d80520a742b2803300520a742b280050bea03fc08080651fee3e8403b80ab033a048c07a8d7b05dd00ce1a882ee80530a742b2856b00ca09e40148c3b186e00cc02e8c3e80532ca424194cb16622c1c0148b36806730dc15d94cb1839003e0078297025e094c1f180610e3e00cc14d4061801e158401ac27907c60ea2019c3b50ed20b9a007c56504f215ac0028065001e28e417783d300660b2c1a8815d006a5adc98e93450886000c1a583e521461d2c8604057ad225a5201ac2cb06a205743ab83b307d60f6ca3b8df4806709e4ab2871f29124c743c280330ede132c37280d1148e12f40a3828680671e142dc8757075e486456c80d1041a5a54377813705a617b405883fe801f15ac00794cb0e3d003e2b2856b000a019400794cb2d6e0bbc1a8934507620b2c07a84cb2d2a2b642f885ed1b42592c0b1822900460cbc19580af071a0452007c5650ad6003cb5b803503260634019830d05dd003e00782ee806b1594177830d1fa624e2002c1970322066c00280350ad61594030805701065adc04286a9013a004404f84cb1b41027eac685f10bda263c26589630e35021651c82ef268a24e2041c2fd06e63bfc6b8808306fa0ec429d4083a9fe0bba030c0350ad6001403280570e3e03dc03091e31fe5018607e8f9d00bf132c1014057806a001402b94cb1471015e01a85b90eae15942b580050336064403280572e4656348f182ef010a0f4c04e85ed0996002400580cb0b4a549c27386f70659015e1da897b07a60bba01ac29d000b001401a821b00bd00d62b0821b006a02dc04140358436147c0cd8191032e05e43ae90472046027c085830300ae029439c85410e6e428c030820d02a642a43e287c9249a1fc49a1907b046241ac01a8414814b02440458117065e040c11883b50d6625dc140409f80ca027a041c19b0235017e0cd819720460644823810b000a0f8c0bc827900be15c4274833121460f9404190a7047e41ac3f193bf2159020e22490a1254a42b43f1906b249e377c8f382230e0a0a5202fc0030a524ee4002819b0436428a002c0910116066c0c881970ad6159413c80830be217d42f681d509962b6406d82a901d24f04187823f20fa409482590a31f2641b402f810b019a029400240e99f420334b2580af218e3784b6089c31135036e56c8449046603f406d8f97209e387c066964b0a5202bc41f800281b703f49e0823f01b63e14821904101a2097c6c440db885e1b7c06d90a920f6142c83540db81fa41dc06d902b0a16407a06dc10b000a03a405280db0fba58a48db8e391f1508ce2248fdb1fb23f947f693c1047e3f847ef888b237203a20eac08b010617b42f8856504f215ac048819103aa17d411982a981fa3fda119c5f5104612b47d041d595b21fd47088fe7209203f47c880cd2c9602bc2d2826b2a4e2372041c0650322066c04580910ad6159407a80f104b201ec2fa83c52996075438f873f0632000a03dc07b022e020c6d74065871e12fca60823300ca15bc2b280532ebe1362032c233097e0e3c0328def099a54f41544139a2ea11248ab406580ca13b425f4065897e08cc1c795612c0e019409c84cd013904e625f823302720ff447c815b071e5304ab080651282025c24486e3048a0bd445e43fd86ba070209cc1af097e176c0ad9561071e598caaf838d2c0e0d041198dcf027223e40e083fd2e0508ce25f85db071e06bc26d841904660d74278955f02b655841c6819f2c0e598c1a0813889e3106411984bf2a7a13b220cc4db097e53042ed838f0aca55741e884d88467136c25f94c1071e132c119878b14720d8c26c83b12abe056cab083892d86581c4be4233897e132ca60838f099a08cc2c5841909b2185406884b889b712fc95a84db09db53041c784d889b7159490544d98e7e216400182b9108112e679f81011f290ff62ed81af0aca557c0ad95612c0e598c1be8389071a12e41ae83410272067c1fe92ba868316d426e94db0682169225cd55f071a0e24ab0815b0aca176cb4088f9034a008c25c80970166475c23a814d029d135e15b8038897f0e3c25f802109ab044c15c81c2897f0e3c1d5c039056e044a1c7c3d70756557c25f92b52c6a276c1c744bf87560f5caaf94c105dd0f1639f83c500050eae25f83ab0539134e26990b708964302269c44d017a42ca268cf93089a3e5a25fc5ef097d131e2fa80a2894b129424744bba4d605fa25cc0ab25b6244407944b58c021102259c8a3088d12be07a80f300da5d7a24dc0070849125682f91390a5245020dec1bd22c90dd603e837489231c7c7a2447382f2028403e8f18889f059491643358db617da0e0c29d099a06520dec88d22f906560de835b032a0a740c7975f06aa066c3c591e3099612240e085f713b6164c23293d7066a58d46f3920f0daa400c59143358996080cbaf91e30e3e) (q (ReplayFast.packedGroup 6 0x426682c3004e01cc01b85270db65954052403782da100484f86db2caa020a013c75d00021334ac14015899a066400a8097002e3bdc1ab81592cc6581c1084015899a0b0c05d8097002e19f400084c900ae3bdc756835704f2092c1a38207002a580c1f040178002133400b80270c5a0e6c84f4027899a0f8c00080170992009c032909f0db65952013d6910cfa000426682c3099205e404b92e11e6e3e3484f9095004e497436d86e1006e426484b87a70c96187c25940658542010c8ec401587da0054151825680870cdc22c83390781005e16180f5002e3f8a000c0570002132426682c300420a8403283e301560f4c060812f008604341299203245a5674b48809906d6076a060c4cd0992000402b806501560b0c1f1965501a2030408e40ab858609a4041c08305250196161829d00ca029614982d501070fdc089406586a6084c0754057899a0662000c0010db61334051829d06a60662000c6db0daa132426680570d7e0b0c01082a1000209a41a3806505720f8c1bc8263073e02aa000c6cb0d9a0b0c01082a107c6000413986bf01060eec1f9839f07bd00061f186bd026a000481840838eba02941d18082814b00540a481070086107406f94bc81070aec438827b020e0e8202bc6bf099213341618021054201cc0418057074e0294146845901570d0c43840a5899a1324039808305860084150805706721d741b2945c813f59cc0b44095850605940f681310e46598c0e24065802a11fca5c405780e6019402b4083899a0f8a032c6bf0782088c19e83a310e1015e1f1848480a30f4c12995cc80872ca415d8039010606bc021805700a2472202bc29d00ca015ca658b371bd22c92032c29d00ca132c150405187aa0e143ac805080af2ca40908057012a532c59b409580ae020c09782c105ca094c1f4405780ca2a3c021814516520e8c1384051819e34da021c051099a015c04f808f0962010c9d981db0156014426480cc80870f8c04f812f011e12c40288043012a076a021c4b111a60324021817f0542052c207855f13a1027e02b808f096201447f280ff1e72025623b90a4811f0084266805080af00841f1836080a301441b4805680f7117c034c6d90559015e034805100f60a8403e80571e7101ee034805700a2132c1ba83e305b501a602882de80af0284028c057000a014425c405780ca478c00280210056014402b806914720254237808e80d3008403291e3000a00ac028805700d21b5403d80a5010501ee36f91e32d9235c447b836f00c501a603291e3000a0a0c6b8807b06de3faa02bc05723c601a202bc05f013e132c141805725c9029692a837d245901a664493ed00d20254141809f8996493a04aca39055a132c0f78a46811f0bb4249408393d22ca203dc8f704a6043a02fc1211651014603280510d4a132c01040518042017c0284063a01a403c224901080a3014400280ff1e7d0146010800500a2132c6d0805d80ba403405e844b2022491c807405da88222dc300923f202211348074051800a3c92022cfcd1f8611247e44035ad6e0542015c0212a7a0084015800500ca4ad40e080f503f500ae01092b500420f3c3108021079e00ac10f80212a66096a015c03506be070401083cf2a6647cc38f802b000a01947a28095020255ec96d8f9c806b0d7c0e08021079e54cc8f9818b006a011438f8f45012a04049758f9c808b062c1af81c100420f3ca9991f3000a0494095825b0bb200bc1488445260638a41a08094806b0d7c0e08021079e54cc00286fb0056096c2ec802f123e536c22a82910cda5124180969480570d7c010953323e603da010c02b00420eac0228035023200ac032829d079e47cc0399539073a06e40ab82c706761c141708434808b00d4015802106aa0eac14e95390146084c1c0936510320624028403580ca10d40158035008a0d549f380a302260a741c0807a808b00ac010800507560a740ab835f27fa0f0c0d081b9027a0b1c19d80d5062e4ba4a7c40358056008426b402b89aa0664022821b07c600140aa829d235a0d5c109945d006a1144358805d00f60e0412c93b10056188c03192fc80f71b6c40c405d87ea06a41c0870d0e2608ac40c403584a600d431640458436019400281c305a210d415d83bd00720a748ef825300e6031c6a891ad01a600d61da86b305b10016002856f0ace00d4002856f00420eac002856f00f63bdc14e4005800a011402e807b8042019416e8157056e01cc089829d27fa06e4382833b01c610d202ec005008a00841aa93e701460b741bf8381056e044c14e82131b5e20640c88050808b00142638565000a10dc4ed80808067584c1d6838915a100160028032801f08dc007401b815e1292007c23d13c1001600d85650ad6003c0028357008a092c1268de1289e00a62698028808b006c002800f00ba019402285f501ea5932022c67b06ae084c1218045040a1b64b2a4045808a015a02ec67906ae1594032805d010601ec0dd818d268a0dcc36c8818810b267409340838996034407a969480bb1b7c158403380361594177401b890e019400783e3000a086c019835700e61d7400d805d0ac2077c13c405d896e124200dc00f000a0194243821b0066040407f805d010608dc11e86df0db2278407a801b0225020e268806109a601de023944680c33fa42268fec80bb) (ReplayFast.packedGroup 6 0x16cadc94db0e6200f404a8032805f00842f985650306022c0b081a5033e0d44371802f2d42019491f87390e5d01962b2819f0bb21cc41d2859b13a6053a017c56502c2067c14785d9011600bcba783c7123e1ce491f84cb0022060c6d080992b1a2812019c59b029d008601988610586008484f403382c200cc021856529ae12ac07081a500ca020c39c96a1247d00ce0b08033008503760c389b514ca03741d1870505910376b0c8cdf0e12344a06bd15522ca11248b940d3863e4a52056c565008502ae1ab81c0813349d4211809909fd022e02180ab2a6e035c04540ab808615942ec80ad03060584069808b0b6a137401780ab29b61cdc39c81410a5a4c0ca47932f247e1b6c68c860309960a3c0088da1055a123c14185a5147256346af899b1465022e02185650306058438f82f12b6e4eec04540d380861e14056c04310c202b41a880dd0e3d02b6056856526ad02b62b281610911025604a94d706a2058402d856509961b8c19980d2811705842b2835100b6155c24482f305ea4d241ed8d4f0116132c371820308d6005a055c5650bb20d440b0812d29b6016c0ee408b8aca1ce439b835105960584055852307160e340568095011604b40f1408b927e037c045971b0c6a0912045c565059a07cc0ec81a50aca1764045833500461b8417140ad82c20d4405640ab86a2058405580ad812e07da055c2cd059624fc10c802303660c9439b87390aca17641a88183012a4d4c055825504ba02b426e81d903e60be49a480e881bf1e1408b40dd8b72535a06bc55d0bb205841aa974f26560694336811e8067159424440278002010c265878b0066039401380d701be037408981190142046c523811d867e2e7a08dd4a1055a0e0411a93d88233010c265811301a2039401380d72d29044e02180e50236009a06ec0df01ba2d62013c0010086132c01982a101ca01f43d681130002010c26580330542039403e80b9004e2adc3ea87cb023a0464188411da91a07ba089c0010086132c01982a101ca01f43d68043024204741e68001099600cc15080e50c420d142eb84d7022504860008043099600cc15080e500fa0f0c0a181b70faa1f2c08c411d8086132c0728b7b156e1f5c3ce820881cb048408e80d7008603943c581671412537413a8a470651048602184cb01ca0f348cc86212a6628745098a15141607e401c411d8086132c01982a10f1600045098a15141a175c1e58481028606fc3eb879d098613141f286c71432282443096350729039602180b9099600cc150878b023a0eb401383f11426285450483cd09021b1c0728a0c804f0eb4021878b036a4f648f586d5004d047602184cb14260474502804309960f2c2eb803305424ad41b6835906120a1c0a1872d2cf606fa08ec0430996284c502836d0072175c184816701de2824b1a8a1c81c707bc50240338086132c07180332a7a2814a9e81ee8067038c05c8043256a54f40e0835506b61e2c26581b5000218841d694dd00660e240f480f5023a281401587731e4602f47ff411d808654f495a83550f1653741ad80e301720eb4310838904fe089c0b286d5036a03d408d848b146900ce36f803281c7010ca9e8a0500864ad41aa84cb0056038c08d80d11f19046e06f80dd0f1653745ac40e380864ad41aa802b2a7a07043c584cb036a000408d8621075a53741c481e901ea3ffc0718f231ef602f46d092492009046e02192b506aa00ac3c584cb01a23efa085c067021504660a18184822f16e4466404d8fea0132089c07d185903960a180e4821f4cbc92783a480df44ec037913681b7456406d8f6c821b16d42b4850909ee141cb75401f8302007a085c5b5013627442ae853c820f08e41554103a2be04062fa804281ff45448b7844922c503de137803881d7454487c91632026362488540e9860e00e2071cf231ffe112c80040db889645a2012c025223d03661278fb881ab17cc3a240d38bea124a067c9ed09fe03363008099002248fa064c2a506d5031e960807e818b45bc8b1844d1ed103067a490bd0896431a05dcf7322da112c8af40b79ed202d68a880bd22dd02ae05a85a4814b3da48a8844b22c50266301841b091d025602185f3008617c48694083808615940b0835108ea0692032c5890b160192039d247060a48fa037c44b1eb50196971855080af18cc33f40438332010c0e182c3016e06e41d49645087e209c8d1956701b1010e0cc8043075a542c14e404380720b0c02183770225010e1e6829d06a6084c051847925a500de15084cb076d009e1e78253075a4bcc489959d00de5a448f5827f05d60fea012cf510896447200bd121223a112488f401586fa4da2000c4cd053a000426682c309920e5c26684c90636005400b83cf2c6a0994083807301aa0a4c0ab81b90e0a174c18a4017899a00542648017075a542c0dc8073022613040ab4017802a19f4000835906f607ac12284772332573c8934015899a0f8c01384c9002a005c12f867d0002133416182e9213e425481086db0dc2031484c909709d2192c30f8447113e22a490b89ab01061324b25800104a60f5c6c78a4500ee0094209908e804f132400a82a1002e00042668027213e1b6c37081650506025444b81072406010c117908c804f005400084cd004e11dc89486e1050608ec1399118804f132400a82a1002e)))) (q (q (ReplayFast.packedGroup 6 0x2b4097811b022e04dc080819b024a0344b259629015e0c6c3a284e72a4e1bbc09586d9080504ae095819b026e045c092811b015a080c068831b2c5202bc3a2964b025e549c0c8969302021b9411c832f055a122c42c412b826e045c092811b015a034418d9629015e1d14b25812f09ce1bbca93810103361b7c2014085810a06fa086c17b089a0a6207dce1d1c1e112405e8e13064634a206fc23911b60ab2067cd3d1dc602f475840c99b320702053c12f026a04ac06480a700060f6403e872b1581029e053812f0256028409a936718f600a2064c12f02560284062c1011e91029e0808037823604bc09a80a7006e142409580a1018a03241e683d106ce05cc02c40c98256493c09b80a709ee049c0b483f101a20e0c3a2811308c10316095924f014e142428396d7092d029e28484f70a0e04bc09580a1024e04dc06f82a1249e033c1b5836901920b141c180c50e8a044c06880a70071037e04181371c6612a2067c12f021a102a062c07d140902de1368038814b0bec17e83b108cd00c601880b7014a430c22690d48177046c08b8137015a04bc20f84210c0a180c004800b091e139c3a240a58062031405d80a4818b046c06280cda882493c0ea40c58202438205bc11b006202dc06280a528823c749278f4b1eaa0a0c0b640c7822e04dc2d281eb1206181420f40b782023dca05ac117026e108420f80090c0a180c481807f891e1d12018c031080e01fc05b81011ee602f4080918280ff1b8c03f86630602491c07d811b1b4101fe0189737028e198c180932f02361b64509807b0692122c52d4031823600c403f8e210132456c371915e81331b4409e8099031a0024003923f12b6180420f84fd031501fe77a8ebb0c6e0afa018c07f1ebe3da405a85430062510c14f81f6806302d409a944f1e9618942a18f310a82437c29a813d1a8a38842538f1d265e00c47a781d70fd649340f382d70e8e3dc499b81b0816b07e428382051ee101fe05a90cb00fe1b4471081f280ff01fc710854303e6510c14f4099819e49d203fc20700fe378488592ff29761b44624906321be12b480981d7018e3f3a03fc2071dce388409e807f024e13742d284a1019a108c004800712b501fe355932f221604fc7e7813d0a3e3b9c71080df09421694286854921be418c18981d70fde1fc43e387a71a8601fc81c90130096026418042079c4207cc0fb420598f61df20fcd24103f210f20fdc0ad025e052c92081f98c02126a0fbc2a1025e02b432441f3822e04dc25081eb0e8a14d4081d241087a004cb5f40b58cea040c05a41a188e21fd209cc13922cd044e0d08d1e81130224089840c83df4f4c7e393d308220cba0f6c12701be519a05dc101017507ae093813709ee1d120f4d32f0882091a0f2c4210381078e7f484491fd9077e09e812709ba1d120eec137022e00240038183091e5b320eccf3f219202f485a41cb9eda45dc05e9158838307048b5914d017a3d9208ac59f0b3a04520e0c1c1089211347b0411589f204520e0cf6f089645720d3c4e10ae9068600488d682db099c01c4105835e05140e4807118920f5c9cd944a815744847a8844d223d02a67b59175089a459a04ec0ab2241025e202824881273cfc86480bd02d9024679f844d217d00f609e81270a7900d61af8194805f046c01a802f012e02440568423084212d40544035807a00bc04b8093291e02b401a83fd027a02740b1871f0e5d00d609e80ad013a025c0b18034813b025c056813d09ba069c0c48898812700f40178097015a124a01ec6e326d6431a017c03d005d02360ec822b020900f60ee80ad00ce01ac046802104a2072c8b0402f838202b485280ad0382027401e81a1012600840ee802f03be14742a781e316620d2408d8b2c83c7441c8ab830b164d077e05690be813b000404e402f827a02b409384dd07ce10ec0d3802f0139077609e80ad03ba0f9c9f641dd815a07740e09139086202b40ee804122c211b48dd874d22c90776020806b08b602720edd01126d6403a0eac28301d1072e2ab8661027a0af20e2c28308c1070e26e81a6806b1104a478034815306dc26e81890151010e6a7804281ab035402141bfa436010a085c10b008503860708042821b043402141bb88ea010a0dcc489008506deba78042836b12ac02141b38e62010a054c0a9008506a62328042834f4f5c021419f8682010a0cec4af008505c60b88042833307940214197882e010a0c9c1a700850636105804283170f2402141878866010a0c2c36d0085060630a804282f3208c021416d8dd2010a0b4c6210085059e3f0804282c71a6402141618512010a0aecd5b0085056648f804282af291c0214155aebe010a0a9cd670085053e6f780428297567c0214149a502010a0a3c861008505169de804282874ad402141418396010a09ec5d9008504de2f68042826b1574021412f8ad6010a095c5690085049e2da8042824b15bc02141238f0a010a090c5db0085047e3c580428237132c02141198bee010a08bc5f10085044e2dc804281bf16dc02140aba23a02f47a8409f8cc64cbc18082ac81331804212409580be2812045c0430b2e0e642d0859d0b1e020c2fb800101a9020e37e804280cb11f41d2405b9e7e42fc22590b48067084c53584a2805f062404f4021808600840c181610bb215942f9802f0156) (q (ReplayFast.packedGroup 6 0x860348064802f5a44003800b001a007c002801706424c6a00bc001005e166c2a384e300ca1b6436f807f055a034c1484015801a001408d80968017003408d8001002a1a3c9728457010e002400588d703d5005600280010236493c006801f05420054010802b0842108c09380a70c06005c09e818d030607440988e9701a2038c25e84731465005e36880168057003400280150042000408d924f0542001c02580470016040408b80a72706107c2778601247e00ac05a810d1e9100ae1c88383087238a417f8a6480175a4402580070016007c002811b054200041248177080a05bc3738321134a04f40cb81930232163c04c40218236000400286e324da0d349e48037028e025a00ac0010236493c00a94410389005600f8001001a00c4002811b249e21cc126824703d2084c10a96cf002e04049c1944306ca1b94b6b82a70029005e04890c8802b1b6c00f8005001a046c1b28265010a0344b4a809e801b001408d8001001a010401a842304f210b4040400d802a0034080801f000a000446d846f07f1005600280010142007c36c80de801b007c002800111b611bc08d800d008200d4211809b04f219042168067037a000c3a38408801b007c002800111b60284237811b001a09e400a809b042a019c47b801700a24f4cacb823b03a9005e39f872b027100560008005001a09e400f80a111b611bc00b8063007600fc202804501fa075436a88f72a9e08d439f83b90929003600f80050002028446d846f002e1234006809b2b8a002c0228021042618b401c88f704da03fa006c001000a009409e80a108de123408d821500ce23dc156801503760af42ab86cb0db607bc100800d043a1c7c026401f8056007c0d6402b9406007e000800502360a8403e801f005604047a4801f000a046c000802b020224a47d0801f0056040407e909e80570004002811b054201f479f89291f2a03f4849401f81ea001408d82a10002007c015807d1b263644790893b277201ac0048feb12b6054a015c01f01ea046c00080051b26364404c8fe7005a3ddc6d08929249200ac05e8fec805b00046c8811b1b2602647f38a1309323fbc3708ff6803f007c01680f5000a046c0008fe9007a28641f28a14807b00d4790806124da04d47f540358fea009609a803c803f00d405c802d000a046c150800100fa009405080410846083c02a811d003e0f2cac24035805a03d408d8001006a3ddc6d0813f2b4e5c84301801b03d6017479240358236000400289291eed00b601680f5023600040028f771fd23f9c494844b1e4100b607a803501ea0004012802d03c63f9a01ac11b142600047f3849903c61b7c7f7401f8236007c02a8a1301ca283c4a182b511de292a016c0050002028408d892901ea1b7c371823f050600b47c0801f8236015419f8345004e007a016c2831ef6401c07b9068804b0004002811b054201f407a8024805734846918001247e4904305801b02a63c92012cf2502023c9a010c13d0059001600080050042029436f8089014a1b7c08d80cd212600ac06c8025019e029436f811b00be02ec101819500ae18cc14181650cfe04a431c402b81b20094067808f0159009601080a52e6e010c01a802b004903660678021014a5cdc36f86e30236284c06d915922f2080c0d540cf814a1b7c08d80bb047e033c06881d4819f029405d8239047e0084b9b86d90dbe1b8c33a811b04be0a0cb49912901d6033c0bc916921f6362488840cfa02a076c7fd868107ca149205dc021014a5cdc37180da815b029437191288153569406882530fda085c56840a58152008405294bb02361b449dc872b22ea455c05e8f6a8153046c01080a50da24ee413c8a19008600ac04e40a5814a124a01ac0350285029608d8021014a01042118641085a1cba052c021015a029413c8043005602aa052c0a507ca02448b040a5965e046c0328021014a02a2056c021143202b4054c72b015102b6502802100ca046c052d24f085a1cfc4f681cf06ae08b40d140578cca015a03fc22b0f820232010c11b004100be09e8553275a1552010c001005e01fc20f94670ee249b401080ad05220a2c0a8811f014a13cc1078362814b00bc000807f015a5b64a33924f01d1027e50980390d2a287203fc147005e000401081230dc201fc0a68a031426493c50a8a1d141a174c47785b313be03bc5048a0b1d2e00e203fc001030600bc01080ad027a049c56c8099036e058403ac2910cbe03e2017c02f000201d405681d8805f01d40568001005e10a4249407580ea000401080ad0dc601fc9b581b90326056c0c4818f0cc21cf40a1813d02c64dac0c986350e4a1bd405280dc80ff02b400086e301b602b400086e30db21b7c08d8075265e117c9249431013e36840da80e1034a259cb50835b06ba0a0c51c80d880eb02b409384dd0a260004010813d00ea2b7c2134075815a000409e807f02c601d203fc1c3036e248c0324075815a070c096812709ba144c5158001004204f4220923f019e00440af807502361114981857b0a190016092812f015a00140a581fb24825cdc081860b002203ec09b8117023601fa002c101000a049471980ba800b040409280c1025602b4191812f02360684080812502d2046c0808fa1217a438424c909f000a284a06ec0dd21d105a636f83f882af046c02a81568257) (ReplayFast.packedGroup 6 0x13ac112827d054e14fc08a81f4802f0004080800b001200443729479000a045c0038121035e1d1408d89bd2c0e079427b81c0802b0014000800f0042001c090811b0542028400b4011800a000408b8007024206bc3a2800f0042020c08d82a10db21b7c00a8011002f029c2ba92bf2ace13ac1b4960702660162008c005001e048433c867b0022073434682e313c9003e271800e802304840d780050021005609081af000a02844de86790cf60046275808d0a7e003e26f857480130404003811b0002001400480b3136e26ec46b86030c161a2c372867f018a26f41eb81068013003c00580070242046c0e3814902ba05041c3838907aa002436f80112d2a0344057970c8023001c0908005023600040509311252e248c23d87bb02160bdcb81834e801300040038121038e3664080811b00221b9408988d70052002494b4011800e000409081c71b3205742cd8117035e046c002957513f649cc36781dd0022180404d84230051003e2cd81170202002c0038121035e046c0008005001e071c0ae8d99002a005caba89fb24e61b3c0ee80110c02026c21181c0802f000408d8007001604040078015000a1b9446b80090022026c062401580160014003814907aa0ee41c481410242071c08d80010dbe03144949311252e11ec0e980390f760282007c59b0242001405989b71376235c30986030c161b94180867f001e03cc93489bd00da0f5439e855b07b23dd2007c9b70d1626ec1eb842b1032041c11b83b91eb5002e00381210236000408f80a3029e0f441f88381070a002c007800d016626dc4dd926911ae180c30595430dca08dc33f400f87a2047c1f883850702125ca67814f014604840d78005023206642c58127030e039c007960707ba3cac05081a90482231c53280d6801f5d5c795400b800e0f4408f83f1070a0e0409091ff0236053c0aa80a3000a000400586d9286249acaa180f3137a581c05993c900b6003600383d102aa04840d78001000a045c29f857513060614053400b800e0f4408f83f1070a0e0424b811b0302053c0aa80a3035e0004002800b022e36640068029014226f40c2823500a610ac29f400d800e0f4408f83f1070a053c0aa81af02360004063811313761b92005c0d1024206bc08c81990b16061c00584b91ea1002e4de81a907ba124a003c01f000e0f3c013811f000a046c150800129ba528c068805502ae280c1c0807d055e236c78f4007800e002c006800f00ca1b8c000800b001a001c06d800f800e002c006801f00020764000932f00f5001e0078083026e001c00b801909f6481c00a4019802e001408b81370106003c005800d003e046c000857508c6275409996910092006401486d90dbe008a00cc005000215d408080831c66054a00bc005000e003c005800d003e046c00085a32486005423180170052256c0049730802f1b6436f82ad129e008a00ac1010016003400f8001028e029c00b827900521b64aa78a24800f0404007801f000200140098007002a04cc00bc1470cd10056080800b001a0004060400f8016003400f800502360a840008017020204dc08b801900560e4c3a2800f002249cc060932f00e20ab2007c017026e00640008117001a001408d82a100560e4c3a28059003e490c007932f18f64ea491f91f1091a0da2007c017026e00640008117001a001408d82a100560e4c3a2924300b2003c00a800b003e00a436c86df055a267c011402b8032005c08b8137002a002c006801f023600046cc80290db21b7c23496cf0e8a490c156862f278a008e22784608033001400b800b001a007c000802d0aea138c95f801f0b36005c041859f000a0004006800b005a15d40a9853709c600a436f802b0042005408d82a100b20da41b5845d0032008a015c3bf005500b62cd81170106000405384df005a00a436f8679005719ec046402189ca069a00cc0170016003400f801904b2166c08b808300020014010802b06ca00b401486d90dbe19e411b823d0cf6023415586ef2dad00b62cf859b289619a2015c00107a6206422986d9005100862cf859b022e04040418001014e09ac060400f802e040400a800b001a007c08d800125c203444ca80290db21b7c00780a8802f007c006800b002e0084002811b08d200ac07892ad102602c41e982ab063a05fa015c017003e0034005802108d2046c00082ad132a12ec032402180021b64366849d00c9005e006811b04910056006811b002a092400280152d22001c005800d003e046c15081770dce00044ca8020802b5a440038009003e046c0008005026e045c00b8015263614e41e980cb0e8a030c18d80d0802b005c09b8083002a5a44005800d003e001408d82a10002016401583d3000a0a841c98007132a20741f7855b06d60884a3584e301a207fc0fe804e80575a44003800b001a007c08d8001000a0da41b281f12dd2265406880290dbe3a5a00bc0152d22002c006801f000a046c15080010aea10140538059091a20741b281f1059e5ba406882611d2d0056b488009001a007c002811b0542000400a8137022e005c2ba8405085a1cfc053839307a6078406586f30e89005e08b8137000a046c15080010a6e151402c83930e8a123c93986130c161a2c39e83d3063e0aca00ad6910016003400f800502360a840008015002e05f498d832726fe))) (q (ReplayFast.packedGroup 5 0x26dc05986030c161a2c079867f0556206411b89c7001e49b4037400f8016001408d82a10002002403e81350211003600581010116001c08d80a302aa053c1e8800d07e226ec4db80b307021a1c0ce86e524d6550a005c0010236001c004800b00f2003c00986e1002a01949278017003e04fc27980e8802f0054000811b000e0024005800f00261b8403c8018802b046c004800f00f20004003808b0016004c0d780990125004e09080790232072c093924f03da13ccb6c80e8801f000408d80070012048403c86e3002a0464093926d01b5002e003812102c6022c000800502360a84004807d035e002c08c8199030e049c38f80e714ca40ea005c0070002001408d82a1001201f403c811f0dc6003c0058a04801f0dac1b2800b02420f54ab381c925fe0c74032924f048d002e126810f04950026004811b0002003c005801327721b440ec40138002001408d800b001e00240038121002e049c08c86e1003224a4009803f03a9004e09097570136071c00981708033001c090811b00020014032924f03aa01dcb258da1008e059c0ba81c6802f3cfc3fa849280170024003812102c606bc08d8001002e006c2a4816b26fe002c91f81410c16006200dc08b000e04840d7811b000200140a284eb0f2a14b44de9607033e155408882488017005c0008007035e046c004812102c615240b5937f247e182c0058019936e03540ef80728017005c000800702d648fc3058549035e046c04580992ace003c004812102c6002c00281490712006409380250386051c0ef8159013a1b8400d8a2b121e0a14b6e824d012900660038149070e000491f81af0236022c04c932f001e0024090816300160014b5b81d9014224ec00e80ed06c9005e0078009023600040028017006a02ac00c801f800e559c09081af0236000409381df02c2536c2d0807480335b6405f9467006202dc78d40178002124a007c009000e0484002811b00021b7c37181190b16003c00a81b302d63db4494809b007e0dc40744015800e0004a18845f0289003e08d800b0012001c37186df2252003c7b6969302760752007c14902ba0f5439f800309b20f62004c007024206bc04181170012003c0e381490a7e0f5439f849f0005003e08b8007024200040d780090e8a0404041800b000a004400a800f0daa005c4de96071a3e0064a2581c08033003c00580090022045c0038121000206bc3a280150daa005cb038d1f000a26f40808c490381005e00380050002045c09081af0e8a0084041933909d614fc0ba827900660c84040400f8016045c0038121000206bc0048745002a0044002800f0042040404186e5002e) (q (ReplayFast.packedGroup 3 0x3c1eb83d500160404001873f273e04d400986e48007001c1eb81452c0e00540058001000a046c150800900fa048400183d9026a156c210859b0021005600581170116001c09080011b320412009c6df000e002c080811b0002002403c812108ae004433880c9038d00460058005000215d408b808b001201e400381af289600a2007c0070236052400986710016001c080800f000204840e48d990116046c0048079035e0042009c00f0002002c0038121039236640a481010116046c0048079035e1b944dd8011818e0702007c0010016001c09081c91b3247fc0a4800d0202001408d82a1001201f403c86d90022) (ReplayFast.packedGroup 2 0x5400581010002002403c8011038200440018007001e0f54006800b001201e40d7811b000200149279383288602d4b6b893d014d0046003800f0006002c002811b000200241ea8015020201e4060926d279204d44e84003800e003c1eb80150016040408d8001001201e40a2960700064f240604003800e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36897 : (runProg 6 (evenMask 217) (s36897,get4 s36897 0) p36897).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H4_R1_H1_R1.H1 := by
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
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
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
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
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
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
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
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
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
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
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
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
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
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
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
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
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
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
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
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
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
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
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
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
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
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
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
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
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
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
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
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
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
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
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
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3368 := (m.bitC 4 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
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
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4129 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4137 := (m.poolC true [13, 25] [16] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4145 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4181 := (m.poolC true [13, 61] [16] 0 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4281 := (m.poolC true [19, 38] [16] 0 0 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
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
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5902 := (m.poolC false [18] [12, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [27] [12, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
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
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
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
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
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
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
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
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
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
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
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
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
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
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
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
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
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
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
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
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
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
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h14 h16 h20 h44 h60 h63 h64 h72 h78 h80 h88 h103 h104 h120 h124 h127
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u40 := (R u104 Z2030 104)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have good : Claims4 f s36897 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3543,(R Z7109 u88 88),(R u1 Z3 1)⟩,⟨Z932,(R Z4749 u72 72),Z932,Z932⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5256,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2506 113),(R (R Z6296 u16 16) u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z163,Z3756,(R (R Z7417 u16 16) u80 80),Z163⟩,⟨(R Z1143 u88 88),(R Z4874 u72 72),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u45 Z1873 45),Z5455,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u49 Z2682 49),(R (R Z6466 u44 44) u88 88),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z365,(R (R Z4052 u14 14) u78 78),(R Z7576 u88 88),Z365⟩,⟨Z1359,(R Z5034 u103 103),Z1359,Z1359⟩,⟨Z2173,Z5720,Z2173,Z2173⟩,⟨(R u60 Z2957 60),Z6668,(R u60 Z2957 60),(R u60 Z2957 60)⟩⟩,⟨⟨Z579,(R Z4254 u20 20),(R (R Z7832 u44 44) u64 64),Z579⟩,⟨(R u93 Z1486 93),(R (R Z5133 u14 14) u78 78),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2302 45),Z6092,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),(R Z6900 u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3595,(R (R (R Z7190 u16 16) u80 80) u88 88),(R u65 Z32 65)⟩,⟨Z980,(R Z4769 u72 72),Z980,Z980⟩,⟨Z1760,(R Z5316 u20 20),Z1760,Z1760⟩,⟨(R u49 Z2524 49),(R (R Z6330 u16 16) u80 80),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R Z192 u72 72),Z3795,(R (R Z7434 u16 16) u80 80),(R Z192 u72 72)⟩,⟨Z1172,(R (R Z4914 u14 14) u78 78),Z1172,Z1172⟩,⟨(R u104 Z1951 104),Z5523,(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R u120 Z2762 120),Z6512,(R u120 Z2762 120),(R u120 Z2762 120)⟩⟩,⟨⟨Z483,(R (R Z4134 u14 14) u78 78),(R (R Z7667 u44 44) u88 88),Z483⟩,⟨Z1396,(R (R (R Z5073 u14 14) u20 20) u78 78),Z1396,Z1396⟩,⟨Z2203,Z5958,Z2203,Z2203⟩,⟨(R Z2996 u124 124),(R (R Z6733 u16 16) u80 80),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R Z614 u80 80),Z4334,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u29 Z1502 29),(R (R Z5158 u14 14) u78 78),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2325 109),Z6132,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3341,(R (R (R Z6945 u16 16) u64 64) u80 80),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3645,(R (R Z7293 u16 16) u80 80),(R u65 Z65 65)⟩,⟨Z1035,(R (R Z4794 u20 20) u72 72),Z1035,Z1035⟩,⟨(R Z1814 u103 103),(R Z5352 u20 20),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2556 113),Z6364,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z263,Z3858,(R (R Z7455 u16 16) u80 80),Z263⟩,⟨(R (R Z1226 u20 20) u56 56),(R Z4946 u20 20),(R (R Z1226 u20 20) u56 56),(R (R Z1226 u20 20) u56 56)⟩,⟨(R Z1998 u40 40),(R Z5564 u103 103),(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R u63 Z2801 63),Z6560,(R u63 Z2801 63),(R u63 Z2801 63)⟩⟩,⟨⟨Z515,(R (R Z4155 u14 14) u78 78),(R Z7716 u44 44),Z515⟩,⟨(R u60 Z1423 60),(R (R Z5092 u14 14) u78 78),(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨Z2223,Z6008,Z2223,Z2223⟩,⟨(R Z3049 u124 124),(R (R Z6787 u16 16) u80 80),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨Z767,Z4415,Z767,Z767⟩,⟨(R u29 Z1564 29),(R Z5196 u20 20),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R Z2381 u78 78),Z6196,(R Z2381 u78 78),(R Z2381 u78 78)⟩,⟨Z3417,Z6987,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3688,(R Z7377 u44 44),(R u1 Z103 1)⟩,⟨Z1096,(R Z4824 u72 72),Z1096,Z1096⟩,⟨(R u104 Z1851 104),(R Z5401 u20 20),(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u113 Z2603 113),(R Z6422 u44 44),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z310,Z3882,(R (R (R Z7482 u16 16) u64 64) u80 80),Z310⟩,⟨Z1330,Z4982,Z1330,Z1330⟩,⟨(R u109 Z2116 109),Z5633,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u120 (R u104 Z2880 104) 120),(R Z6600 u64 64),(R u120 (R u104 Z2880 104) 120),(R u120 (R u104 Z2880 104) 120)⟩⟩,⟨⟨Z548,(R (R Z4183 u14 14) u78 78),(R Z7776 u44 44),Z548⟩,⟨Z1460,(R (R Z5113 u14 14) u78 78),Z1460,Z1460⟩,⟨Z2272,(R Z6056 u88 88),Z2272,Z2272⟩,⟨(R (R Z3180 u61 61) u64 64),(R Z6847 u64 64),(R (R Z3180 u61 61) u64 64),(R (R Z3180 u61 61) u64 64)⟩⟩,⟨⟨(R Z904 u20 20),Z4568,(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R (R Z1630 u16 16) u64 64),Z5223,(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R (R (R Z2456 u40 40) u44 44) u64 64),(R Z6246 u88 88),(R (R (R Z2456 u40 40) u44 44) u64 64),(R (R (R Z2456 u40 40) u44 44) u64 64)⟩,⟨Z3491,(R (R Z7069 u16 16) u80 80),Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3551,(R Z7116 u88 88),(R u65 Z20 65)⟩,⟨(R Z957 u20 20),(R (R (R Z4754 u14 14) u72 72) u78 78),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z1723,Z5263,Z1723,Z1723⟩,⟨(R u113 Z2510 113),(R (R (R Z6304 u16 16) u80 80) u88 88),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R Z167 u20 20),Z3761,(R (R Z7421 u16 16) u80 80),(R Z167 u20 20)⟩,⟨(R Z1147 u88 88),(R Z4887 u72 72),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u109 Z1905 109),(R Z5473 u103 103),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2719 113),(R Z6474 u88 88),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R (R Z379 u16 16) u40 40),Z4099,(R Z7612 u44 44),(R (R Z379 u16 16) u40 40)⟩,⟨Z1368,(R (R Z5058 u14 14) u78 78),Z1368,Z1368⟩,⟨Z2177,Z5736,Z2177,Z2177⟩,⟨(R u60 Z2962 60),Z6680,(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨Z593,(R Z4264 u20 20),Z7849,Z593⟩,⟨(R u93 Z1490 93),(R (R (R Z5140 u14 14) u78 78) u103 103),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2313 109),(R Z6100 u64 64),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3306,(R (R Z6932 u16 16) u80 80),Z3306,Z3306⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3615,(R (R Z7196 u16 16) u80 80),(R u1 Z37 1)⟩,⟨Z985,(R Z4773 u72 72),Z985,Z985⟩,⟨Z1765,(R Z5322 u20 20),Z1765,Z1765⟩,⟨(R u49 Z2528 49),(R (R Z6338 u16 16) u80 80),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z218,Z3811,(R (R Z7439 u16 16) u80 80),Z218⟩,⟨(R Z1195 u88 88),Z4922,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u104 Z1961 104),Z5527,(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨Z2770,Z6528,Z2770,Z2770⟩⟩,⟨⟨Z499,(R (R Z4139 u14 14) u78 78),(R (R (R Z7672 u44 44) u64 64) u88 88),Z499⟩,⟨Z1407,(R (R (R Z5077 u14 14) u20 20) u78 78),Z1407,Z1407⟩,⟨Z2209,(R (R Z5970 u16 16) u80 80),Z2209,Z2209⟩,⟨(R u63 (R u60 Z3004 60) 63),(R (R Z6749 u16 16) u80 80),(R u63 (R u60 Z3004 60) 63),(R u63 (R u60 Z3004 60) 63)⟩⟩,⟨⟨Z618,Z4343,Z618,Z618⟩,⟨(R u29 Z1509 29),(R (R (R Z5165 u14 14) u78 78) u103 103),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 Z2330 45),(R Z6144 u44 44),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3359,Z6954,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3654,(R (R Z7297 u16 16) u80 80),(R u65 Z69 65)⟩,⟨Z1039,(R Z4804 u72 72),Z1039,Z1039⟩,⟨Z1821,(R Z5361 u20 20),Z1821,Z1821⟩,⟨Z2575,Z6378,Z2575,Z2575⟩⟩,⟨⟨Z292,Z3863,(R (R (R Z7468 u16 16) u44 44) u80 80),Z292⟩,⟨Z1278,Z4955,Z1278,Z1278⟩,⟨(R u120 (R u104 Z2068 104) 120),Z5591,(R u120 (R u104 Z2068 104) 120),(R u120 (R u104 Z2068 104) 120)⟩,⟨(R Z2810 u56 56),(R Z6574 u44 44),(R Z2810 u56 56),(R Z2810 u56 56)⟩⟩,⟨⟨Z524,(R (R (R Z4160 u14 14) u78 78) u103 103),(R Z7732 u64 64),Z524⟩,⟨(R u60 Z1432 60),(R (R Z5096 u14 14) u78 78),(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨Z2230,Z6020,Z2230,Z2230⟩,⟨(R u60 Z3056 60),(R (R (R Z6792 u16 16) u64 64) u80 80),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨(R Z773 u80 80),Z4442,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u63 (R u29 Z1568 29) 63),(R (R Z5200 u20 20) u103 103),(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u63 (R u45 Z2385 45) 63),(R Z6208 u44 44),(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩,⟨Z3428,(R Z7002 u44 44),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3712,(R (R (R Z7399 u16 16) u80 80) u88 88),(R u65 Z117 65)⟩,⟨Z1108,(R Z4836 u72 72),Z1108,Z1108⟩,⟨(R u104 Z1855 104),Z5422,(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨(R u113 Z2613 113),Z6430,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z323,Z3886,(R (R (R Z7487 u16 16) u64 64) u80 80),Z323⟩,⟨Z1343,(R Z4994 u103 103),Z1343,Z1343⟩,⟨Z2136,Z5658,Z2136,Z2136⟩,⟨(R u49 Z2895 49),(R Z6638 u44 44),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z555,Z4196,(R (R Z7781 u44 44) u64 64),Z555⟩,⟨(R Z1464 u124 124),(R (R Z5118 u14 14) u78 78),(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨Z2279,Z6064,Z2279,Z2279⟩,⟨Z3195,(R Z6864 u44 44),Z3195,Z3195⟩⟩,⟨⟨Z908,Z4687,Z908,Z908⟩,⟨Z1645,Z5228,Z1645,Z1645⟩,⟨(R (R (R (R Z2460 u16 16) u40 40) u44 44) u64 64),Z6256,(R (R (R (R Z2460 u16 16) u40 40) u44 44) u64 64),(R (R (R (R Z2460 u16 16) u40 40) u44 44) u64 64)⟩,⟨Z3498,(R (R Z7073 u16 16) u80 80),Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3566,(R Z7152 u44 44),(R u65 Z24 65)⟩,⟨Z962,(R (R (R Z4758 u14 14) u72 72) u78 78),Z962,Z962⟩,⟨Z1735,(R Z5286 u103 103),Z1735,Z1735⟩,⟨(R u113 Z2514 113),(R (R Z6312 u16 16) u80 80),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z181,Z3765,(R (R (R Z7425 u16 16) u80 80) u88 88),Z181⟩,⟨Z1154,(R (R Z4906 u14 14) u78 78),Z1154,Z1154⟩,⟨Z1924,(R Z5486 u103 103),Z1924,Z1924⟩,⟨Z2743,(R Z6484 u88 88),Z2743,Z2743⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4123 u14 14) u78 78),(R (R Z7617 u44 44) u64 64),(R u65 Z441 65)⟩,⟨Z1377,(R (R Z5062 u14 14) u78 78),Z1377,Z1377⟩,⟨Z2182,Z5802,Z2182,Z2182⟩,⟨Z2982,(R Z6700 u64 64),Z2982,Z2982⟩⟩,⟨⟨Z600,(R (R Z4281 u20 20) u103 103),Z600,Z600⟩,⟨(R u93 Z1494 93),(R (R Z5146 u14 14) u78 78),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2317 109),(R (R Z6110 u16 16) u80 80),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3318,(R (R Z6936 u16 16) u80 80),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3619,(R (R (R Z7201 u16 16) u64 64) u80 80),(R u1 Z41 1)⟩,⟨Z1018,(R Z4782 u72 72),Z1018,Z1018⟩,⟨Z1782,(R Z5330 u20 20),Z1782,Z1782⟩,⟨(R u49 Z2532 49),(R (R Z6344 u16 16) u80 80),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3818,(R (R (R Z7443 u16 16) u64 64) u80 80),(R u65 Z232 65)⟩,⟨(R Z1199 u88 88),Z4928,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z1968,(R Z5534 u103 103),Z1968,Z1968⟩,⟨(R u120 Z2774 120),(R Z6542 u44 44),(R u120 Z2774 120),(R u120 Z2774 120)⟩⟩,⟨⟨(R Z506 u78 78),(R (R Z4144 u14 14) u78 78),(R (R Z7686 u64 64) u88 88),(R Z506 u78 78)⟩,⟨Z1411,(R (R (R Z5081 u14 14) u20 20) u78 78),Z1411,Z1411⟩,⟨(R Z2214 u44 44),(R Z5984 u88 88),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u63 Z3011 63),Z6774,(R u63 Z3011 63),(R u63 Z3011 63)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4372,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1531 93),(R (R Z5172 u14 14) u78 78),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2335 45),Z6154,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3373,Z6962,Z3373,Z3373⟩⟩⟩,⟨⟨⟨Z88,Z3674,(R (R Z7302 u16 16) u80 80),Z88⟩,⟨(R u29 Z1044 29),(R Z4814 u72 72),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R (R Z1840 u40 40) u44 44),(R Z5368 u20 20),(R (R Z1840 u40 40) u44 44),(R (R Z1840 u40 40) u44 44)⟩,⟨(R u49 Z2579 49),Z6396,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R (R Z297 u72 72) u78 78),Z3874,(R (R (R Z7472 u16 16) u44 44) u80 80),(R (R Z297 u72 72) u78 78)⟩,⟨(R u93 Z1292 93),Z4966,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2083,Z5601,Z2083,Z2083⟩,⟨(R u120 Z2867 120),Z6582,(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨Z533,(R (R Z4166 u14 14) u78 78),(R Z7749 u44 44),Z533⟩,⟨Z1442,(R (R Z5103 u14 14) u78 78),Z1442,Z1442⟩,⟨Z2236,Z6034,Z2236,Z2236⟩,⟨(R (R u60 (R Z3075 u44 44) 60) u64 64),(R (R Z6822 u44 44) u88 88),(R (R u60 (R Z3075 u44 44) 60) u64 64),(R (R u60 (R Z3075 u44 44) 60) u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4476,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1582 93),Z5208,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u45 Z2395 45),Z6220,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3460,(R (R Z7021 u44 44) u64 64),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3721,(R (R Z7406 u16 16) u80 80),(R u65 Z127 65)⟩,⟨Z1117,(R Z4847 u72 72),Z1117,Z1117⟩,⟨Z1859,Z5429,Z1859,Z1859⟩,⟨(R u113 Z2617 113),Z6440,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),(R (R (R Z3980 u14 14) u72 72) u78 78),(R Z7509 u88 88),(R (R Z348 u72 72) u103 103)⟩,⟨Z1349,Z5003,Z1349,Z1349⟩,⟨(R Z2159 u44 44),Z5675,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u113 Z2928 113),(R (R Z6652 u44 44) u64 64),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z560,Z4216,(R Z7819 u44 44),Z560⟩,⟨(R u29 Z1470 29),(R (R Z5122 u14 14) u78 78),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R Z2289 u124 124),(R Z6076 u44 44),(R Z2289 u124 124),(R Z2289 u124 124)⟩,⟨Z3205,Z6875,Z3205,Z3205⟩⟩,⟨⟨Z923,(R Z4736 u72 72),Z923,Z923⟩,⟨(R (R Z1656 u80 80) u88 88),(R Z5239 u103 103),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u104 Z2472 104),(R Z6268 u44 44),(R u104 Z2472 104),(R u104 Z2472 104)⟩,⟨Z3505,(R (R Z7078 u16 16) u80 80),Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3585,(R Z7169 u64 64),(R u65 Z28 65)⟩,⟨Z970,(R (R (R Z4762 u14 14) u72 72) u78 78),Z970,Z970⟩,⟨Z1753,Z5305,Z1753,Z1753⟩,⟨(R u113 Z2519 113),(R (R (R Z6322 u16 16) u44 44) u80 80),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R Z188 u72 72),Z3773,(R (R (R Z7430 u16 16) u80 80) u88 88),(R Z188 u72 72)⟩,⟨Z1161,(R (R Z4910 u14 14) u78 78),Z1161,Z1161⟩,⟨Z1943,Z5512,Z1943,Z1943⟩,⟨(R Z2756 u56 56),Z6496,(R Z2756 u56 56),(R Z2756 u56 56)⟩⟩,⟨⟨Z459,(R (R Z4129 u14 14) u78 78),(R (R Z7636 u44 44) u88 88),Z459⟩,⟨Z1388,(R (R Z5066 u14 14) u78 78),Z1388,Z1388⟩,⟨Z2186,Z5845,Z2186,Z2186⟩,⟨Z2992,(R (R Z6716 u16 16) u80 80),Z2992,Z2992⟩⟩,⟨⟨Z607,Z4316,Z607,Z607⟩,⟨(R u93 Z1498 93),(R (R Z5151 u14 14) u78 78),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2321 109),Z6120,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3328,(R (R Z6941 u16 16) u80 80),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3635,(R Z7273 u44 44),(R u1 Z45 1)⟩,⟨Z1025,(R (R Z4788 u20 20) u72 72),Z1025,Z1025⟩,⟨Z1791,(R Z5342 u20 20),Z1791,Z1791⟩,⟨(R u113 Z2552 113),(R Z6354 u88 88),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z247,Z3824,(R (R Z7450 u16 16) u80 80),Z247⟩,⟨Z1209,Z4935,Z1209,Z1209⟩,⟨Z1990,(R Z5551 u103 103),Z1990,Z1990⟩,⟨Z2779,Z6550,Z2779,Z2779⟩⟩,⟨⟨(R Z510 u78 78),(R (R Z4148 u14 14) u78 78),(R Z7698 u44 44),(R Z510 u78 78)⟩,⟨Z1416,(R (R Z5088 u14 14) u78 78),Z1416,Z1416⟩,⟨Z2219,Z5994,Z2219,Z2219⟩,⟨Z3045,(R (R Z6782 u16 16) u80 80),Z3045,Z3045⟩⟩,⟨⟨(R Z746 u16 16),Z4388,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u29 Z1554 29),(R (R Z5181 u14 14) u78 78),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2358 109),(R (R Z6174 u16 16) u80 80),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3395,(R (R Z6975 u44 44) u88 88),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3682,Z7330,(R u1 Z92 1)⟩,⟨(R u93 Z1082 93),(R (R Z4818 u72 72) u103 103),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1847,(R Z5380 u20 20),Z1847,Z1847⟩,⟨(R u49 Z2589 49),Z6410,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z302,Z3878,(R (R Z7476 u16 16) u80 80),Z302⟩,⟨Z1321,Z4972,Z1321,Z1321⟩,⟨(R u45 Z2095 45),Z5620,(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨(R u120 (R u104 Z2872 104) 120),Z6590,(R u120 (R u104 Z2872 104) 120),(R u120 (R u104 Z2872 104) 120)⟩⟩,⟨⟨Z544,(R (R Z4171 u14 14) u78 78),(R (R Z7753 u44 44) u64 64),Z544⟩,⟨Z1450,(R (R (R Z5107 u14 14) u78 78) u103 103),Z1450,Z1450⟩,⟨Z2240,Z6046,Z2240,Z2240⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z6832 u44 44),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4494,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1606,Z5216,Z1606,Z1606⟩,⟨(R u109 Z2409 109),(R (R Z6234 u16 16) u80 80),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3465,(R (R Z7038 u16 16) u80 80),Z3465,Z3465⟩⟩⟩,⟨⟨⟨Z141,Z3737,(R (R (R Z7411 u16 16) u80 80) u88 88),Z141⟩,⟨Z1128,(R Z4859 u72 72),Z1128,Z1128⟩,⟨(R u104 Z1863 104),Z5438,(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨(R u120 Z2661 120),(R Z6454 u88 88),(R u120 Z2661 120),(R u120 Z2661 120)⟩⟩,⟨⟨(R Z352 u103 103),(R Z4002 u72 72),(R Z7547 u44 44),(R Z352 u103 103)⟩,⟨Z1355,Z5010,Z1355,Z1355⟩,⟨Z2165,Z5693,Z2165,Z2165⟩,⟨Z2942,Z6660,Z2942,Z2942⟩⟩,⟨⟨Z565,Z4231,(R (R Z7826 u44 44) u64 64),Z565⟩,⟨(R u29 Z1477 29),(R (R Z5129 u14 14) u78 78),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R Z2294 u124 124),Z6084,(R Z2294 u124 124),(R Z2294 u124 124)⟩,⟨Z3209,Z6887,Z3209,Z3209⟩⟩,⟨⟨Z927,(R Z4740 u72 72),Z927,Z927⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5248,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2491 49),Z6280,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3531,(R Z7095 u88 88),Z3531,Z3531⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3545,(R (R Z7111 u44 44) u88 88),(R u1 Z4 1)⟩,⟨Z933,(R (R (R Z4751 u14 14) u72 72) u78 78),Z933,Z933⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5259,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2507 113),(R (R Z6298 u16 16) u80 80),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R Z164 u20 20),Z3758,(R (R Z7418 u16 16) u80 80),(R Z164 u20 20)⟩,⟨(R Z1144 u88 88),(R (R Z4876 u72 72) u103 103),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u45 Z1879 45),(R Z5456 u103 103),(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R u49 Z2693 49),(R (R Z6468 u44 44) u88 88),(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨(R (R Z375 u16 16) u40 40),(R Z4058 u20 20),(R (R Z7577 u64 64) u88 88),(R (R Z375 u16 16) u40 40)⟩,⟨Z1360,Z5040,Z1360,Z1360⟩,⟨Z2174,(R Z5725 u103 103),Z2174,Z2174⟩,⟨(R u60 Z2958 60),(R Z6672 u64 64),(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨(R (R Z588 u16 16) u44 44),(R Z4258 u20 20),(R Z7836 u64 64),(R (R Z588 u16 16) u44 44)⟩,⟨(R u93 Z1487 93),(R (R Z5136 u14 14) u78 78),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2305 45),Z6094,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨(R u63 (R Z3237 u61 61) 63),Z6903,(R u63 (R Z3237 u61 61) 63),(R u63 (R Z3237 u61 61) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3596,(R (R Z7191 u16 16) u80 80),(R u65 Z34 65)⟩,⟨Z981,(R Z4770 u72 72),Z981,Z981⟩,⟨Z1761,(R (R Z5319 u20 20) u103 103),Z1761,Z1761⟩,⟨(R u49 Z2525 49),(R (R Z6332 u16 16) u80 80),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R Z193 u72 72),Z3799,(R (R Z7435 u16 16) u80 80),(R Z193 u72 72)⟩,⟨Z1173,(R (R Z4915 u14 14) u78 78),Z1173,Z1173⟩,⟨(R u104 Z1953 104),(R Z5524 u103 103),(R u104 Z1953 104),(R u104 Z1953 104)⟩,⟨(R u120 Z2763 120),Z6516,(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨Z488,(R (R Z4136 u14 14) u78 78),(R (R Z7668 u44 44) u88 88),Z488⟩,⟨Z1401,(R (R (R Z5074 u14 14) u20 20) u78 78),Z1401,Z1401⟩,⟨Z2204,Z5960,Z2204,Z2204⟩,⟨(R Z2998 u124 124),(R Z6736 u88 88),(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨Z615,Z4336,Z615,Z615⟩,⟨(R u29 Z1504 29),(R (R Z5159 u14 14) u78 78),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2326 109),Z6134,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3351,Z6948,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3649,(R (R Z7294 u16 16) u80 80),(R u65 Z66 65)⟩,⟨(R Z1036 u88 88),(R (R Z4797 u20 20) u72 72),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1815,(R Z5353 u20 20),Z1815,Z1815⟩,⟨(R u113 Z2557 113),Z6366,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R Z268 u14 14),Z3859,(R (R Z7456 u16 16) u80 80),(R Z268 u14 14)⟩,⟨(R (R Z1227 u20 20) u56 56),(R Z4947 u20 20),(R (R Z1227 u20 20) u56 56),(R (R Z1227 u20 20) u56 56)⟩,⟨(R Z1999 u40 40),Z5572,(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨(R u63 Z2804 63),Z6564,(R u63 Z2804 63),(R u63 Z2804 63)⟩⟩,⟨⟨Z518,(R (R Z4156 u14 14) u78 78),(R Z7722 u64 64),Z518⟩,⟨Z1425,(R (R Z5093 u14 14) u78 78),Z1425,Z1425⟩,⟨Z2224,Z6010,Z2224,Z2224⟩,⟨(R (R Z3050 u124 124) u127 127),(R (R Z6788 u16 16) u80 80),(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩,⟨⟨Z768,Z4416,Z768,Z768⟩,⟨(R u29 Z1565 29),(R Z5197 u20 20),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨Z2382,Z6198,Z2382,Z2382⟩,⟨Z3422,(R Z6994 u44 44),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3707,(R Z7378 u44 44),(R u1 Z104 1)⟩,⟨Z1099,(R (R Z4830 u72 72) u103 103),Z1099,Z1099⟩,⟨Z1852,(R Z5410 u20 20),Z1852,Z1852⟩,⟨(R u113 Z2604 113),(R Z6424 u44 44),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z315,Z3883,(R (R Z7484 u16 16) u80 80),Z315⟩,⟨Z1335,Z4986,Z1335,Z1335⟩,⟨(R u109 Z2121 109),Z5645,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u120 (R u104 Z2883 104) 120),(R Z6630 u44 44),(R u120 (R u104 Z2883 104) 120),(R u120 (R u104 Z2883 104) 120)⟩⟩,⟨⟨Z550,(R (R Z4184 u14 14) u78 78),(R Z7777 u44 44),Z550⟩,⟨(R Z1461 u124 124),(R (R Z5115 u14 14) u78 78),(R Z1461 u124 124),(R Z1461 u124 124)⟩,⟨Z2273,Z6058,Z2273,Z2273⟩,⟨(R (R Z3181 u61 61) u64 64),(R Z6849 u44 44),(R (R Z3181 u61 61) u64 64),(R (R Z3181 u61 61) u64 64)⟩⟩,⟨⟨(R Z905 u20 20),(R Z4628 u103 103),(R Z905 u20 20),(R Z905 u20 20)⟩,⟨(R (R Z1631 u16 16) u64 64),Z5224,(R (R Z1631 u16 16) u64 64),(R (R Z1631 u16 16) u64 64)⟩,⟨(R (R (R Z2457 u16 16) u40 40) u44 44),(R Z6248 u88 88),(R (R (R Z2457 u16 16) u40 40) u44 44),(R (R (R Z2457 u16 16) u40 40) u44 44)⟩,⟨Z3493,(R (R (R Z7070 u16 16) u80 80) u88 88),Z3493,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3559,(R (R Z7117 u64 64) u88 88),(R u65 Z21 65)⟩,⟨(R Z958 u20 20),(R (R (R Z4755 u14 14) u72 72) u78 78),(R Z958 u20 20),(R Z958 u20 20)⟩,⟨Z1725,Z5266,Z1725,Z1725⟩,⟨(R u113 Z2511 113),(R (R Z6306 u16 16) u80 80),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z175,Z3762,(R (R (R Z7422 u16 16) u64 64) u80 80),Z175⟩,⟨Z1148,(R Z4896 u72 72),Z1148,Z1148⟩,⟨(R u109 Z1906 109),Z5476,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 Z2726 113),(R Z6476 u88 88),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u1 Z408 1),Z4104,(R Z7613 u44 44),(R u1 Z408 1)⟩,⟨Z1369,(R (R Z5059 u14 14) u78 78),Z1369,Z1369⟩,⟨Z2178,Z5738,Z2178,Z2178⟩,⟨Z2965,(R Z6688 u64 64),Z2965,Z2965⟩⟩,⟨⟨Z594,(R Z4266 u20 20),(R Z7852 u64 64),Z594⟩,⟨(R u93 Z1491 93),(R (R Z5141 u14 14) u78 78),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2314 109),Z6102,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u120 Z3310 120),(R (R Z6933 u16 16) u80 80),(R u120 Z3310 120),(R u120 Z3310 120)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3616,(R (R Z7197 u16 16) u80 80),(R u1 Z38 1)⟩,⟨Z986,(R Z4774 u72 72),Z986,Z986⟩,⟨Z1770,(R Z5325 u20 20),Z1770,Z1770⟩,⟨(R u49 Z2529 49),(R (R Z6340 u16 16) u80 80),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3813,(R (R Z7440 u16 16) u80 80),(R u65 Z221 65)⟩,⟨(R Z1196 u88 88),Z4923,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u104 Z1962 104),Z5530,(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨(R u120 Z2771 120),(R Z6532 u64 64),(R u120 Z2771 120),(R u120 Z2771 120)⟩⟩,⟨⟨Z500,(R (R Z4140 u14 14) u78 78),(R Z7683 u88 88),Z500⟩,⟨Z1408,(R (R (R Z5078 u14 14) u20 20) u78 78),Z1408,Z1408⟩,⟨(R Z2210 u44 44),(R (R Z5972 u16 16) u80 80),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u63 (R u60 Z3005 60) 63),(R Z6757 u44 44),(R u63 (R u60 Z3005 60) 63),(R u63 (R u60 Z3005 60) 63)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4350,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1527 93),(R (R (R Z5166 u14 14) u78 78) u103 103),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2331 45),Z6146,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3366,Z6956,Z3366,Z3366⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3656,(R (R Z7298 u16 16) u80 80),(R u65 Z70 65)⟩,⟨(R Z1040 u88 88),(R (R Z4805 u72 72) u103 103),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1822,(R Z5363 u20 20),Z1822,Z1822⟩,⟨(R u49 Z2576 49),Z6382,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R (R Z294 u72 72) u78 78),Z3866,(R (R (R Z7469 u16 16) u44 44) u80 80),(R (R Z294 u72 72) u78 78)⟩,⟨(R u93 Z1281 93),Z4957,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u120 (R u104 Z2070 104) 120),Z5593,(R u120 (R u104 Z2070 104) 120),(R u120 (R u104 Z2070 104) 120)⟩,⟨(R u120 Z2817 120),(R Z6576 u44 44),(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨Z528,(R (R Z4162 u14 14) u78 78),(R Z7734 u44 44),Z528⟩,⟨(R Z1434 u20 20),(R (R Z5097 u14 14) u78 78),(R Z1434 u20 20),(R Z1434 u20 20)⟩,⟨Z2231,Z6024,Z2231,Z2231⟩,⟨(R u60 Z3061 60),Z6801,(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨(R Z774 u80 80),Z4443,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u63 (R u29 Z1569 29) 63),(R Z5201 u20 20),(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R u45 Z2386 45),Z6210,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3434,(R Z7008 u64 64),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3716,(R (R Z7400 u16 16) u80 80),(R u65 Z118 65)⟩,⟨Z1110,(R Z4838 u72 72),Z1110,Z1110⟩,⟨(R u104 Z1856 104),(R Z5423 u103 103),(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨(R u113 Z2614 113),Z6432,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z340,(R Z3974 u72 72),(R (R (R Z7488 u16 16) u64 64) u80 80),Z340⟩,⟨Z1344,Z4995,Z1344,Z1344⟩,⟨Z2144,Z5661,Z2144,Z2144⟩,⟨(R u49 Z2908 49),(R Z6640 u44 44),(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨Z556,Z4200,(R Z7786 u64 64),Z556⟩,⟨(R Z1465 u124 124),(R (R (R Z5119 u14 14) u78 78) u103 103),(R Z1465 u124 124),(R Z1465 u124 124)⟩,⟨Z2281,Z6066,Z2281,Z2281⟩,⟨Z3196,(R Z6867 u44 44),Z3196,Z3196⟩⟩,⟨⟨Z920,(R (R (R Z4733 u14 14) u72 72) u78 78),Z920,Z920⟩,⟨(R (R Z1653 u80 80) u88 88),Z5229,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R (R (R (R Z2461 u16 16) u40 40) u44 44) u64 64),Z6258,(R (R (R (R Z2461 u16 16) u40 40) u44 44) u64 64),(R (R (R (R Z2461 u16 16) u40 40) u44 44) u64 64)⟩,⟨Z3500,(R (R (R Z7075 u16 16) u44 44) u80 80),Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3572,(R Z7153 u44 44),(R u65 Z25 65)⟩,⟨Z967,(R (R (R Z4759 u14 14) u72 72) u78 78),Z967,Z967⟩,⟨Z1736,(R Z5287 u103 103),Z1736,Z1736⟩,⟨(R u113 Z2515 113),(R (R Z6314 u16 16) u80 80),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z182,Z3767,(R (R (R (R Z7427 u16 16) u44 44) u80 80) u88 88),Z182⟩,⟨Z1155,(R (R Z4907 u14 14) u78 78),Z1155,Z1155⟩,⟨Z1930,Z5494,Z1930,Z1930⟩,⟨Z2753,(R Z6488 u88 88),Z2753,Z2753⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4124 u14 14) u78 78),(R Z7629 u64 64),(R u65 Z446 65)⟩,⟨Z1380,(R (R Z5063 u14 14) u78 78),Z1380,Z1380⟩,⟨Z2183,(R Z5821 u103 103),Z2183,Z2183⟩,⟨Z2989,Z6704,Z2989,Z2989⟩⟩,⟨⟨Z601,(R Z4293 u20 20),Z601,Z601⟩,⟨(R u93 Z1495 93),(R (R Z5148 u14 14) u78 78),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2318 109),(R (R Z6112 u16 16) u80 80),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3319,(R (R Z6937 u16 16) u80 80),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3620,(R Z7227 u88 88),(R u1 Z42 1)⟩,⟨Z1019,(R (R Z4784 u20 20) u72 72),Z1019,Z1019⟩,⟨Z1783,(R (R Z5332 u20 20) u103 103),Z1783,Z1783⟩,⟨(R u113 Z2549 113),(R (R (R Z6346 u16 16) u64 64) u80 80),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3820,(R (R Z7444 u16 16) u80 80),(R u65 Z233 65)⟩,⟨Z1200,(R Z4929 u103 103),Z1200,Z1200⟩,⟨Z1969,Z5535,Z1969,Z1969⟩,⟨(R u120 Z2775 120),(R Z6544 u44 44),(R u120 Z2775 120),(R u120 Z2775 120)⟩⟩,⟨⟨(R Z507 u78 78),(R (R Z4145 u14 14) u78 78),(R (R Z7687 u64 64) u88 88),(R Z507 u78 78)⟩,⟨Z1412,(R (R (R Z5082 u14 14) u20 20) u78 78),Z1412,Z1412⟩,⟨Z2215,Z5988,Z2215,Z2215⟩,⟨(R u63 Z3016 63),(R (R Z6779 u16 16) u80 80),(R u63 Z3016 63),(R u63 Z3016 63)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4374,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1533 93),(R (R Z5173 u14 14) u78 78),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u45 Z2337 45),Z6156,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3375,Z6966,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3675,(R (R Z7304 u16 16) u80 80),(R u1 Z89 1)⟩,⟨(R u93 Z1070 93),(R Z4815 u72 72),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R (R Z1844 u40 40) u44 44),(R Z5371 u20 20),(R (R Z1844 u40 40) u44 44),(R (R Z1844 u40 40) u44 44)⟩,⟨(R u49 Z2586 49),(R Z6402 u88 88),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R Z298 u78 78),Z3875,(R (R (R (R Z7473 u16 16) u44 44) u64 64) u80 80),(R Z298 u78 78)⟩,⟨(R u93 Z1293 93),Z4968,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u45 Z2084 45),Z5603,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u120 Z2868 120),Z6584,(R u120 Z2868 120),(R u120 Z2868 120)⟩⟩,⟨⟨Z536,(R (R Z4167 u14 14) u78 78),(R Z7750 u44 44),Z536⟩,⟨Z1444,(R (R Z5104 u14 14) u78 78),Z1444,Z1444⟩,⟨Z2237,Z6038,Z2237,Z2237⟩,⟨(R (R u60 (R Z3077 u44 44) 60) u64 64),(R Z6823 u88 88),(R (R u60 (R Z3077 u44 44) 60) u64 64),(R (R u60 (R Z3077 u44 44) 60) u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4487,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 Z1590 93),Z5210,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u63 (R u45 Z2396 45) 63),Z6224,(R u63 (R u45 Z2396 45) 63),(R u63 (R u45 Z2396 45) 63)⟩,⟨Z3462,(R Z7026 u64 64),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3722,(R (R Z7408 u16 16) u80 80),(R u65 Z128 65)⟩,⟨Z1119,(R (R Z4851 u72 72) u103 103),Z1119,Z1119⟩,⟨Z1860,Z5432,Z1860,Z1860⟩,⟨Z2626,Z6444,Z2626,Z2626⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R (R Z3988 u20 20) u72 72),Z7517,(R (R Z349 u72 72) u103 103)⟩,⟨Z1352,(R Z5004 u103 103),Z1352,Z1352⟩,⟨(R Z2160 u44 44),Z5678,(R Z2160 u44 44),(R Z2160 u44 44)⟩,⟨(R u113 Z2933 113),Z6654,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z561,(R Z4224 u103 103),(R Z7820 u44 44),Z561⟩,⟨(R u29 Z1473 29),(R (R Z5125 u14 14) u78 78),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R Z2291 u124 124),Z6078,(R Z2291 u124 124),(R Z2291 u124 124)⟩,⟨Z3206,(R Z6877 u64 64),Z3206,Z3206⟩⟩,⟨⟨Z924,(R Z4737 u72 72),Z924,Z924⟩,⟨(R (R Z1657 u80 80) u88 88),Z5240,(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u104 Z2475 104),Z6270,(R u104 Z2475 104),(R u104 Z2475 104)⟩,⟨Z3506,(R (R Z7079 u16 16) u80 80),Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3589,(R (R Z7173 u16 16) u80 80),(R u65 Z29 65)⟩,⟨Z971,(R (R (R Z4763 u14 14) u72 72) u78 78),Z971,Z971⟩,⟨Z1755,(R Z5313 u20 20),Z1755,Z1755⟩,⟨(R u113 Z2521 113),(R (R (R Z6324 u16 16) u44 44) u80 80),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R Z189 u72 72),Z3774,(R (R (R Z7431 u16 16) u80 80) u88 88),(R Z189 u72 72)⟩,⟨Z1165,(R (R Z4911 u14 14) u78 78),Z1165,Z1165⟩,⟨(R Z1945 u40 40),Z5516,(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R Z2757 u56 56),Z6498,(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z462,(R (R Z4130 u14 14) u78 78),(R Z7638 u88 88),Z462⟩,⟨Z1391,(R (R Z5067 u14 14) u78 78),Z1391,Z1391⟩,⟨Z2187,Z5902,Z2187,Z2187⟩,⟨(R Z2993 u124 124),(R Z6724 u44 44),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨Z611,Z4318,Z611,Z611⟩,⟨(R u93 Z1499 93),(R (R Z5152 u14 14) u78 78),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2322 109),(R Z6122 u88 88),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3333,(R (R Z6942 u16 16) u80 80),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3639,(R Z7275 u44 44),(R u65 Z62 65)⟩,⟨Z1029,(R (R Z4789 u20 20) u72 72),Z1029,Z1029⟩,⟨Z1800,(R Z5345 u20 20),Z1800,Z1800⟩,⟨(R u113 Z2553 113),(R Z6356 u88 88),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z250,Z3825,(R (R Z7451 u16 16) u80 80),Z250⟩,⟨Z1215,(R Z4939 u20 20),Z1215,Z1215⟩,⟨Z1994,Z5554,Z1994,Z1994⟩,⟨Z2780,Z6552,Z2780,Z2780⟩⟩,⟨⟨(R Z511 u78 78),(R (R Z4151 u14 14) u78 78),(R Z7704 u64 64),(R Z511 u78 78)⟩,⟨(R u60 Z1417 60),(R (R Z5089 u14 14) u78 78),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨Z2220,Z5996,Z2220,Z2220⟩,⟨(R (R Z3046 u124 124) u127 127),(R (R Z6783 u16 16) u80 80),(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨(R Z747 u16 16),Z4399,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u29 Z1555 29),(R (R Z5185 u14 14) u78 78),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2360 109),Z6184,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3399,(R Z6976 u88 88),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3683,(R Z7341 u88 88),(R u1 Z100 1)⟩,⟨(R u93 Z1083 93),(R Z4819 u72 72),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1848,(R (R Z5391 u20 20) u103 103),Z1848,Z1848⟩,⟨(R u49 Z2590 49),Z6412,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z303,Z3879,(R (R Z7477 u16 16) u80 80),Z303⟩,⟨Z1327,Z4977,Z1327,Z1327⟩,⟨(R u45 Z2096 45),Z5623,(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨(R u120 (R u104 Z2874 104) 120),Z6592,(R u120 (R u104 Z2874 104) 120),(R u120 (R u104 Z2874 104) 120)⟩⟩,⟨⟨Z545,(R (R Z4172 u14 14) u78 78),Z7754,Z545⟩,⟨Z1451,(R (R Z5108 u14 14) u78 78),Z1451,Z1451⟩,⟨Z2241,Z6048,Z2241,Z2241⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z6838 u64 64),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4506,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1627 u16 16),Z5217,(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u109 Z2412 109),(R (R Z6236 u16 16) u80 80),(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3467,(R (R Z7053 u16 16) u80 80),Z3467,Z3467⟩⟩⟩,⟨⟨⟨Z152,Z3738,(R (R Z7412 u16 16) u80 80),Z152⟩,⟨Z1138,(R Z4862 u72 72),Z1138,Z1138⟩,⟨Z1864,Z5441,Z1864,Z1864⟩,⟨(R u120 Z2667 120),(R Z6456 u88 88),(R u120 Z2667 120),(R u120 Z2667 120)⟩⟩,⟨⟨Z354,(R Z4028 u72 72),(R (R Z7551 u44 44) u64 64),Z354⟩,⟨Z1356,(R Z5021 u103 103),Z1356,Z1356⟩,⟨Z2166,Z5700,Z2166,Z2166⟩,⟨Z2946,Z6662,Z2946,Z2946⟩⟩,⟨⟨Z567,Z4232,(R (R Z7829 u44 44) u64 64),Z567⟩,⟨(R (R u29 Z1483 29) u61 61),(R (R (R Z5130 u14 14) u78 78) u103 103),(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u45 Z2297 45),Z6086,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R Z6889 u88 88),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨Z928,(R Z4741 u72 72),Z928,Z928⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5249,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2495 49),Z6284,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3536,(R Z7100 u44 44),Z3536,Z3536⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3546,(R Z7112 u88 88),(R u1 Z18 1)⟩,⟨Z934,(R (R (R (R Z4752 u14 14) u20 20) u72 72) u78 78),Z934,Z934⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5260 u103 103),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2508 113),(R (R Z6300 u16 16) u80 80),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R Z165 u20 20),Z3759,(R (R Z7419 u16 16) u80 80),(R Z165 u20 20)⟩,⟨(R Z1145 u88 88),(R (R Z4878 u72 72) u103 103),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u45 Z1886 45),Z5458,(R u45 Z1886 45),(R u45 Z1886 45)⟩,⟨(R u113 Z2708 113),(R Z6470 u88 88),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R (R Z377 u16 16) u40 40),Z4062,(R Z7581 u44 44),(R (R Z377 u16 16) u40 40)⟩,⟨Z1362,Z5049,Z1362,Z1362⟩,⟨Z2175,(R Z5726 u103 103),Z2175,Z2175⟩,⟨(R u60 Z2959 60),Z6674,(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨(R (R Z590 u16 16) u44 44),(R Z4260 u20 20),(R Z7841 u64 64),(R (R Z590 u16 16) u44 44)⟩,⟨(R u93 Z1488 93),(R (R Z5138 u14 14) u78 78),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2306 45),Z6096,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u120 Z3304 120),(R (R Z6917 u16 16) u80 80),(R u120 Z3304 120),(R u120 Z3304 120)⟩⟩⟩,⟨⟨⟨Z35,Z3613,(R (R Z7193 u16 16) u80 80),Z35⟩,⟨Z983,(R Z4771 u72 72),Z983,Z983⟩,⟨Z1762,(R Z5320 u20 20),Z1762,Z1762⟩,⟨(R u49 Z2526 49),(R (R Z6334 u16 16) u80 80),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z194,Z3800,(R (R (R Z7437 u16 16) u44 44) u80 80),Z194⟩,⟨Z1186,(R (R Z4916 u14 14) u78 78),Z1186,Z1186⟩,⟨(R u104 Z1954 104),Z5525,(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R u120 Z2764 120),Z6520,(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨Z489,(R (R Z4137 u14 14) u78 78),(R (R Z7669 u44 44) u88 88),Z489⟩,⟨Z1404,(R (R (R Z5075 u14 14) u20 20) u78 78),Z1404,Z1404⟩,⟨Z2206,Z5964,Z2206,Z2206⟩,⟨Z2999,(R Z6741 u44 44),Z2999,Z2999⟩⟩,⟨⟨(R Z616 u80 80),(R Z4338 u103 103),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u29 Z1505 29),(R (R Z5160 u14 14) u78 78),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2328 109),Z6136,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3352,Z6949,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3651,(R (R (R Z7295 u16 16) u80 80) u88 88),(R u65 Z67 65)⟩,⟨(R Z1037 u88 88),(R Z4799 u72 72),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R Z1817 u103 103),(R (R Z5355 u20 20) u103 103),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2558 113),Z6368,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z270,Z3860,(R (R Z7459 u16 16) u80 80),Z270⟩,⟨Z1254,Z4952,Z1254,Z1254⟩,⟨(R Z2001 u40 40),Z5579,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u63 Z2805 63),(R Z6566 u64 64),(R u63 Z2805 63),(R u63 Z2805 63)⟩⟩,⟨⟨Z519,(R (R (R Z4158 u14 14) u78 78) u103 103),Z7730,Z519⟩,⟨(R u60 Z1426 60),(R (R (R Z5094 u14 14) u78 78) u103 103),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨Z2225,Z6012,Z2225,Z2225⟩,⟨(R Z3051 u127 127),(R (R Z6790 u16 16) u80 80),(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩,⟨⟨(R Z771 u80 80),Z4424,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u63 (R u29 Z1566 29) 63),(R Z5198 u20 20),(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R u45 Z2383 45),Z6200,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3424,Z6996,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3708,(R Z7380 u44 44),(R u65 Z115 65)⟩,⟨Z1106,(R Z4831 u72 72),Z1106,Z1106⟩,⟨Z1853,Z5418,Z1853,Z1853⟩,⟨(R u113 Z2605 113),Z6426,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z320,Z3884,(R (R (R Z7485 u16 16) u64 64) u80 80),Z320⟩,⟨Z1336,Z4991,Z1336,Z1336⟩,⟨(R u109 Z2122 109),(R Z5655 u103 103),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u120 (R Z2888 u88 88) 120),(R Z6632 u44 44),(R u120 (R Z2888 u88 88) 120),(R u120 (R Z2888 u88 88) 120)⟩⟩,⟨⟨Z551,(R Z4190 u20 20),(R Z7779 u44 44),Z551⟩,⟨(R Z1462 u124 124),(R (R Z5116 u14 14) u78 78),(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨Z2275,Z6060,Z2275,Z2275⟩,⟨(R (R Z3182 u61 61) u64 64),(R Z6855 u64 64),(R (R Z3182 u61 61) u64 64),(R (R Z3182 u61 61) u64 64)⟩⟩,⟨⟨(R Z906 u20 20),Z4651,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R (R Z1632 u16 16) u64 64),Z5226,(R (R Z1632 u16 16) u64 64),(R (R Z1632 u16 16) u64 64)⟩,⟨(R (R (R Z2458 u16 16) u44 44) u64 64),Z6252,(R (R (R Z2458 u16 16) u44 44) u64 64),(R (R (R Z2458 u16 16) u44 44) u64 64)⟩,⟨Z3495,(R (R Z7071 u16 16) u80 80),Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3563,(R Z7130 u44 44),(R u65 Z22 65)⟩,⟨(R Z959 u20 20),(R (R (R Z4756 u14 14) u72 72) u78 78),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1733,(R Z5277 u103 103),Z1733,Z1733⟩,⟨(R u113 Z2512 113),(R (R Z6308 u16 16) u80 80),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z176,Z3763,(R (R (R Z7423 u16 16) u80 80) u88 88),Z176⟩,⟨Z1149,(R (R Z4904 u14 14) u78 78),Z1149,Z1149⟩,⟨(R u109 Z1917 109),(R Z5481 u103 103),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2731,(R Z6478 u88 88),Z2731,Z2731⟩⟩,⟨⟨(R u65 Z434 65),Z4115,(R Z7614 u44 44),(R u65 Z434 65)⟩,⟨Z1370,(R (R Z5060 u14 14) u78 78),Z1370,Z1370⟩,⟨Z2179,Z5745,Z2179,Z2179⟩,⟨Z2978,Z6692,Z2978,Z2978⟩⟩,⟨⟨Z595,(R Z4272 u20 20),Z595,Z595⟩,⟨(R u93 Z1492 93),(R (R Z5142 u14 14) u78 78),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2315 109),Z6106,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R (R Z3313 u124 124) u127 127),(R (R (R Z6934 u16 16) u80 80) u88 88),(R (R Z3313 u124 124) u127 127),(R (R Z3313 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3617,(R (R Z7199 u16 16) u80 80),(R u1 Z39 1)⟩,⟨Z988,(R Z4777 u72 72),Z988,Z988⟩,⟨Z1772,(R Z5328 u20 20),Z1772,Z1772⟩,⟨(R u49 Z2530 49),(R (R Z6341 u16 16) u80 80),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3816,(R (R Z7441 u16 16) u80 80),(R u65 Z226 65)⟩,⟨(R Z1197 u88 88),Z4925,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u104 Z1963 104),Z5532,(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R u120 Z2772 120),Z6534,(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨Z501,(R (R Z4142 u14 14) u78 78),(R (R Z7684 u64 64) u88 88),Z501⟩,⟨Z1409,(R (R (R Z5079 u14 14) u20 20) u78 78),Z1409,Z1409⟩,⟨(R Z2211 u44 44),Z5976,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R u63 (R u60 Z3006 60) 63),(R (R Z6764 u16 16) u80 80),(R u63 (R u60 Z3006 60) 63),(R u63 (R u60 Z3006 60) 63)⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),Z4362,(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u93 Z1528 93),(R (R (R Z5167 u14 14) u78 78) u103 103),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2332 45),Z6148,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3368,(R Z6958 u64 64),Z3368,Z3368⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3668,(R (R (R Z7300 u16 16) u44 44) u80 80),(R u65 Z71 65)⟩,⟨(R Z1041 u88 88),(R Z4808 u72 72),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1828,(R (R Z5365 u20 20) u103 103),Z1828,Z1828⟩,⟨(R u49 Z2577 49),Z6384,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R (R Z295 u72 72) u78 78),Z3868,(R (R (R Z7470 u16 16) u44 44) u80 80),(R (R Z295 u72 72) u78 78)⟩,⟨(R u93 Z1286 93),Z4960,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u120 (R u104 Z2073 104) 120),Z5599,(R u120 (R u104 Z2073 104) 120),(R u120 (R u104 Z2073 104) 120)⟩,⟨(R u120 Z2820 120),Z6578,(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨Z529,(R (R Z4163 u14 14) u78 78),(R Z7740 u64 64),Z529⟩,⟨Z1440,(R (R Z5100 u14 14) u78 78),Z1440,Z1440⟩,⟨Z2232,(R Z6028 u64 64),Z2232,Z2232⟩,⟨(R u60 Z3067 60),(R Z6805 u64 64),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨Z776,Z4444,Z776,Z776⟩,⟨(R u93 Z1580 93),(R Z5202 u20 20),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u45 Z2393 45),Z6212,(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3437,(R Z7016 u44 44),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3718,(R (R Z7402 u16 16) u80 80),(R u65 Z125 65)⟩,⟨Z1111,(R (R Z4841 u72 72) u103 103),Z1111,Z1111⟩,⟨(R u104 Z1857 104),Z5425,(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R u113 Z2615 113),Z6434,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z343,(R (R (R Z3978 u14 14) u72 72) u78 78),(R Z7501 u88 88),Z343⟩,⟨Z1347,Z4997,Z1347,Z1347⟩,⟨Z2156,Z5667,Z2156,Z2156⟩,⟨(R u113 Z2921 113),(R Z6644 u44 44),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z557,Z4204,(R Z7790 u64 64),Z557⟩,⟨(R u29 Z1468 29),(R (R Z5120 u14 14) u78 78),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2283,Z6068,Z2283,Z2283⟩,⟨Z3197,(R (R Z6868 u44 44) u64 64),Z3197,Z3197⟩⟩,⟨⟨Z921,(R Z4734 u72 72),Z921,Z921⟩,⟨(R Z1654 u88 88),Z5230,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u104 Z2466 104),Z6260,(R u104 Z2466 104),(R u104 Z2466 104)⟩,⟨Z3501,(R (R Z7076 u16 16) u80 80),Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3574,(R Z7154 u44 44),(R u65 Z26 65)⟩,⟨Z968,(R (R (R (R Z4760 u14 14) u72 72) u78 78) u103 103),Z968,Z968⟩,⟨Z1737,(R Z5290 u103 103),Z1737,Z1737⟩,⟨(R u113 Z2517 113),(R (R Z6316 u16 16) u80 80),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z183,Z3769,(R (R (R Z7428 u16 16) u80 80) u88 88),Z183⟩,⟨Z1158,(R (R Z4908 u14 14) u78 78),Z1158,Z1158⟩,⟨Z1931,Z5501,Z1931,Z1931⟩,⟨Z2754,(R (R Z6492 u64 64) u88 88),Z2754,Z2754⟩⟩,⟨⟨(R u65 Z447 65),(R (R (R Z4126 u14 14) u20 20) u78 78),Z7630,(R u65 Z447 65)⟩,⟨Z1382,(R (R Z5064 u14 14) u78 78),Z1382,Z1382⟩,⟨Z2184,(R Z5823 u103 103),Z2184,Z2184⟩,⟨Z2990,(R Z6708 u64 64),Z2990,Z2990⟩⟩,⟨⟨Z605,Z4314,Z605,Z605⟩,⟨(R u93 Z1496 93),(R (R (R Z5149 u14 14) u78 78) u103 103),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2319 109),Z6114,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3320,(R (R (R Z6939 u16 16) u44 44) u80 80),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3632,(R (R Z7237 u64 64) u88 88),(R u1 Z43 1)⟩,⟨Z1023,(R (R Z4785 u20 20) u72 72),Z1023,Z1023⟩,⟨Z1788,(R Z5335 u20 20),Z1788,Z1788⟩,⟨(R u113 Z2550 113),(R (R (R Z6348 u16 16) u64 64) u80 80),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3821,(R (R (R Z7446 u16 16) u44 44) u80 80),(R u65 Z239 65)⟩,⟨Z1203,Z4930,Z1203,Z1203⟩,⟨Z1975,Z5536,Z1975,Z1975⟩,⟨(R u120 Z2776 120),Z6546,(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨(R Z508 u78 78),(R (R Z4146 u14 14) u78 78),(R Z7690 u44 44),(R Z508 u78 78)⟩,⟨Z1413,(R (R (R Z5083 u14 14) u20 20) u78 78),Z1413,Z1413⟩,⟨Z2217,Z5990,Z2217,Z2217⟩,⟨(R u63 Z3018 63),(R (R Z6780 u16 16) u80 80),(R u63 Z3018 63),(R u63 Z3018 63)⟩⟩,⟨⟨Z724,Z4375,Z724,Z724⟩,⟨(R u93 Z1535 93),(R (R Z5176 u14 14) u78 78),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 Z2356 109),Z6170,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3382,(R Z6970 u64 64),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3677,(R (R Z7305 u16 16) u80 80),(R u1 Z90 1)⟩,⟨(R u93 Z1076 93),(R Z4816 u72 72),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u104 Z1845 104),(R (R Z5374 u20 20) u103 103),(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R u49 Z2587 49),(R Z6404 u88 88),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R (R Z299 u72 72) u78 78),Z3876,(R (R Z7474 u16 16) u80 80),(R (R Z299 u72 72) u78 78)⟩,⟨Z1304,Z4970,Z1304,Z1304⟩,⟨(R u45 Z2089 45),Z5606,(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨(R u120 (R u104 Z2869 104) 120),Z6586,(R u120 (R u104 Z2869 104) 120),(R u120 (R u104 Z2869 104) 120)⟩⟩,⟨⟨Z541,(R (R Z4168 u14 14) u78 78),(R Z7751 u44 44),Z541⟩,⟨Z1445,(R (R Z5105 u14 14) u78 78),Z1445,Z1445⟩,⟨Z2238,(R (R Z6042 u16 16) u80 80),Z2238,Z2238⟩,⟨(R (R u60 (R Z3078 u44 44) 60) u64 64),(R Z6824 u88 88),(R (R u60 (R Z3078 u44 44) 60) u64 64),(R (R u60 (R Z3078 u44 44) 60) u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4491,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 Z1591 93),Z5211,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u45 Z2397 45),Z6228,(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3463,(R Z7030 u64 64),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3733,(R (R Z7409 u16 16) u80 80),(R u65 Z129 65)⟩,⟨Z1120,(R Z4852 u72 72),Z1120,Z1120⟩,⟨(R u104 Z1861 104),(R Z5435 u103 103),(R u104 Z1861 104),(R u104 Z1861 104)⟩,⟨Z2628,(R Z6448 u64 64),Z2628,Z2628⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),(R Z3990 u72 72),(R Z7524 u44 44),(R (R Z350 u72 72) u103 103)⟩,⟨Z1353,Z5005,Z1353,Z1353⟩,⟨(R Z2162 u44 44),(R Z5682 u103 103),(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R u113 Z2934 113),Z6656,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z562,Z4227,(R Z7821 u44 44),Z562⟩,⟨(R u29 Z1474 29),(R (R Z5127 u14 14) u78 78),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R Z2292 u124 124),Z6080,(R Z2292 u124 124),(R Z2292 u124 124)⟩,⟨Z3207,(R Z6883 u64 64),Z3207,Z3207⟩⟩,⟨⟨Z925,(R Z4738 u72 72),Z925,Z925⟩,⟨(R (R Z1658 u80 80) u88 88),Z5242,(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u104 Z2478 104),Z6272,(R u104 Z2478 104),(R u104 Z2478 104)⟩,⟨Z3527,(R (R Z7080 u16 16) u80 80),Z3527,Z3527⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3591,(R Z7181 u44 44),(R u65 Z30 65)⟩,⟨Z972,(R (R (R Z4766 u14 14) u72 72) u78 78),Z972,Z972⟩,⟨Z1756,(R Z5314 u20 20),Z1756,Z1756⟩,⟨Z2522,(R (R Z6326 u16 16) u80 80),Z2522,Z2522⟩⟩,⟨⟨(R Z190 u72 72),Z3793,(R (R (R Z7432 u16 16) u80 80) u88 88),(R Z190 u72 72)⟩,⟨Z1167,(R (R Z4912 u14 14) u78 78),Z1167,Z1167⟩,⟨(R Z1946 u40 40),Z5521,(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨(R Z2758 u56 56),Z6500,(R Z2758 u56 56),(R Z2758 u56 56)⟩⟩,⟨⟨Z473,(R (R Z4131 u14 14) u78 78),(R (R Z7645 u44 44) u88 88),Z473⟩,⟨Z1394,(R (R Z5068 u14 14) u78 78),Z1394,Z1394⟩,⟨Z2188,Z5910,Z2188,Z2188⟩,⟨(R Z2994 u124 124),Z6726,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R Z612 u80 80),Z4319,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1500,(R (R Z5155 u14 14) u78 78),Z1500,Z1500⟩,⟨(R u109 Z2323 109),Z6128,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3335,(R (R Z6943 u16 16) u80 80),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3642,(R Z7291 u64 64),(R u65 Z63 65)⟩,⟨Z1030,(R (R (R Z4791 u20 20) u72 72) u103 103),Z1030,Z1030⟩,⟨(R Z1812 u103 103),(R Z5347 u20 20),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2554 113),Z6358,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z251,Z3830,(R (R (R Z7452 u16 16) u64 64) u80 80),Z251⟩,⟨(R (R Z1223 u20 20) u56 56),(R Z4940 u20 20),(R (R Z1223 u20 20) u56 56),(R (R Z1223 u20 20) u56 56)⟩,⟨Z1995,(R Z5560 u103 103),Z1995,Z1995⟩,⟨Z2785,Z6554,Z2785,Z2785⟩⟩,⟨⟨Z512,(R (R Z4152 u14 14) u78 78),(R Z7712 u44 44),Z512⟩,⟨Z1419,(R (R Z5090 u14 14) u78 78),Z1419,Z1419⟩,⟨Z2221,(R Z6002 u44 44),Z2221,Z2221⟩,⟨(R (R Z3047 u124 124) u127 127),(R (R Z6784 u16 16) u80 80),(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨(R Z748 u16 16),Z4404,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u29 Z1556 29),(R Z5193 u20 20),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u109 Z2361 109),(R Z6188 u88 88),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3412,(R Z6979 u88 88),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3684,(R (R Z7342 u64 64) u88 88),(R u1 Z101 1)⟩,⟨(R u93 Z1088 93),(R Z4820 u72 72),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R u104 Z1849 104),(R (R Z5392 u20 20) u103 103),(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨(R u49 Z2591 49),Z6414,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z308,Z3880,(R (R (R Z7478 u16 16) u64 64) u80 80),Z308⟩,⟨Z1328,Z4979,Z1328,Z1328⟩,⟨(R u109 Z2110 109),(R Z5627 u103 103),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u120 Z2877 120),Z6594,(R u120 Z2877 120),(R u120 Z2877 120)⟩⟩,⟨⟨Z546,(R (R Z4181 u14 14) u78 78),(R Z7758 u64 64),Z546⟩,⟨Z1453,(R (R Z5109 u14 14) u78 78),Z1453,Z1453⟩,⟨Z2269,Z6050,Z2269,Z2269⟩,⟨Z3158,(R Z6841 u44 44),Z3158,Z3158⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4534,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1628 u64 64),Z5220,(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u109 Z2421 109),Z6238,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3488,(R Z7056 u88 88),Z3488,Z3488⟩⟩⟩,⟨⟨⟨Z159,Z3739,(R (R Z7414 u16 16) u80 80),Z159⟩,⟨Z1140,(R Z4866 u72 72),Z1140,Z1140⟩,⟨Z1868,Z5448,Z1868,Z1868⟩,⟨(R u120 Z2673 120),(R Z6458 u88 88),(R u120 Z2673 120),(R u120 Z2673 120)⟩⟩,⟨⟨Z356,(R (R Z4050 u14 14) u78 78),(R Z7565 u64 64),Z356⟩,⟨Z1357,Z5022,Z1357,Z1357⟩,⟨Z2170,Z5712,Z2170,Z2170⟩,⟨(R u60 Z2949 60),Z6664,(R u60 Z2949 60),(R u60 Z2949 60)⟩⟩,⟨⟨Z568,Z4236,(R Z7830 u44 44),Z568⟩,⟨(R u93 Z1484 93),(R (R Z5131 u14 14) u78 78),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2298 45),Z6088,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),Z6892,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨Z929,(R (R Z4743 u72 72) u103 103),Z929,Z929⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5252,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2497 49),Z6288,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3540,(R Z7106 u64 64),Z3540,Z3540⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3547,(R Z7113 u88 88),(R u65 Z19 65)⟩,⟨Z936,(R (R (R Z4753 u14 14) u72 72) u78 78),Z936,Z936⟩,⟨Z1712,Z5261,Z1712,Z1712⟩,⟨(R u113 Z2509 113),(R (R (R Z6302 u16 16) u80 80) u88 88),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R Z166 u20 20),Z3760,(R (R Z7420 u16 16) u80 80),(R Z166 u20 20)⟩,⟨Z1146,(R (R Z4881 u72 72) u103 103),Z1146,Z1146⟩,⟨Z1894,Z5459,Z1894,Z1894⟩,⟨(R u113 Z2713 113),(R Z6472 u88 88),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R (R Z378 u16 16) u40 40),Z4095,(R Z7590 u44 44),(R (R Z378 u16 16) u40 40)⟩,⟨Z1363,(R (R (R Z5057 u14 14) u20 20) u78 78),Z1363,Z1363⟩,⟨Z2176,(R Z5727 u103 103),Z2176,Z2176⟩,⟨(R u60 Z2961 60),Z6676,(R u60 Z2961 60),(R u60 Z2961 60)⟩⟩,⟨⟨(R (R Z591 u16 16) u44 44),(R Z4262 u20 20),(R Z7842 u64 64),(R (R Z591 u16 16) u44 44)⟩,⟨(R u93 Z1489 93),(R (R Z5139 u14 14) u78 78),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R (R u45 Z2312 45) u61 61),(R Z6098 u64 64),(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,⟨(R u120 Z3305 120),(R Z6925 u44 44),(R u120 Z3305 120),(R u120 Z3305 120)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3614,(R (R (R Z7195 u16 16) u44 44) u80 80),(R u1 Z36 1)⟩,⟨Z984,(R Z4772 u72 72),Z984,Z984⟩,⟨Z1763,(R Z5321 u20 20),Z1763,Z1763⟩,⟨(R u49 Z2527 49),(R (R Z6336 u16 16) u80 80),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3810,(R (R Z7438 u16 16) u80 80),(R u1 Z195 1)⟩,⟨Z1193,(R (R Z4919 u14 14) u78 78),Z1193,Z1193⟩,⟨Z1957,Z5526,Z1957,Z1957⟩,⟨Z2768,Z6524,Z2768,Z2768⟩⟩,⟨⟨Z495,(R (R Z4138 u14 14) u78 78),(R (R Z7671 u44 44) u88 88),Z495⟩,⟨Z1406,(R (R (R Z5076 u14 14) u20 20) u78 78),Z1406,Z1406⟩,⟨Z2207,Z5968,Z2207,Z2207⟩,⟨(R u63 (R u60 Z3000 60) 63),(R Z6747 u64 64),(R u63 (R u60 Z3000 60) 63),(R u63 (R u60 Z3000 60) 63)⟩⟩,⟨⟨(R Z617 u80 80),(R Z4340 u103 103),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u29 Z1507 29),(R (R Z5163 u14 14) u78 78),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨Z2329,(R Z6142 u44 44),Z2329,Z2329⟩,⟨Z3357,(R Z6952 u44 44),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3653,(R (R Z7296 u16 16) u80 80),(R u65 Z68 65)⟩,⟨(R Z1038 u88 88),(R Z4803 u72 72),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1818,(R Z5358 u20 20),Z1818,Z1818⟩,⟨Z2574,(R Z6376 u44 44),Z2574,Z2574⟩⟩,⟨⟨Z283,Z3861,(R (R (R Z7460 u16 16) u64 64) u80 80),Z283⟩,⟨(R u29 Z1255 29),Z4954,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R Z2002 u40 40),Z5587,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u63 Z2807 63),(R Z6568 u64 64),(R u63 Z2807 63),(R u63 Z2807 63)⟩⟩,⟨⟨Z522,(R (R (R Z4159 u14 14) u78 78) u103 103),(R Z7731 u64 64),Z522⟩,⟨(R u60 Z1429 60),(R (R Z5095 u14 14) u78 78),(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨Z2229,Z6016,Z2229,Z2229⟩,⟨(R u60 Z3054 60),(R (R Z6791 u16 16) u80 80),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨(R Z772 u80 80),(R Z4440 u103 103),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u29 Z1567 29),(R Z5199 u20 20),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u45 Z2384 45),(R Z6206 u44 44),(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3427,(R Z7000 u64 64),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3710,(R (R Z7382 u44 44) u64 64),(R u65 Z116 65)⟩,⟨Z1107,(R Z4833 u72 72),Z1107,Z1107⟩,⟨Z1854,Z5419,Z1854,Z1854⟩,⟨(R u113 Z2612 113),Z6428,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z321,Z3885,(R (R Z7486 u16 16) u80 80),Z321⟩,⟨Z1337,Z4993,Z1337,Z1337⟩,⟨Z2133,Z5657,Z2133,Z2133⟩,⟨Z2893,(R Z6636 u44 44),Z2893,Z2893⟩⟩,⟨⟨Z554,Z4194,(R Z7780 u44 44),Z554⟩,⟨(R Z1463 u124 124),(R (R Z5117 u14 14) u78 78),(R Z1463 u124 124),(R Z1463 u124 124)⟩,⟨Z2277,Z6062,Z2277,Z2277⟩,⟨(R Z3183 u61 61),(R Z6863 u44 44),(R Z3183 u61 61),(R Z3183 u61 61)⟩⟩,⟨⟨(R Z907 u20 20),Z4666,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1639,(R Z5227 u103 103),Z1639,Z1639⟩,⟨(R (R (R Z2459 u16 16) u40 40) u64 64),Z6254,(R (R (R Z2459 u16 16) u40 40) u64 64),(R (R (R Z2459 u16 16) u40 40) u64 64)⟩,⟨Z3496,(R (R Z7072 u16 16) u80 80),Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3564,(R Z7138 u44 44),(R u65 Z23 65)⟩,⟨(R Z960 u20 20),(R (R (R Z4757 u14 14) u72 72) u78 78),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1734,Z5283,Z1734,Z1734⟩,⟨(R u113 Z2513 113),(R (R Z6310 u16 16) u80 80),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z177,Z3764,(R (R (R Z7424 u16 16) u80 80) u88 88),Z177⟩,⟨Z1151,(R (R (R Z4905 u14 14) u20 20) u78 78),Z1151,Z1151⟩,⟨(R Z1920 u103 103),(R Z5483 u103 103),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2734,(R Z6480 u88 88),Z2734,Z2734⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4122 u14 14) u78 78),(R Z7616 u44 44),(R u65 Z440 65)⟩,⟨Z1374,(R (R Z5061 u14 14) u78 78),Z1374,Z1374⟩,⟨Z2180,Z5800,Z2180,Z2180⟩,⟨Z2979,Z6696,Z2979,Z2979⟩⟩,⟨⟨Z599,(R Z4276 u20 20),Z599,Z599⟩,⟨(R u93 Z1493 93),(R (R Z5143 u14 14) u78 78),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2316 109),Z6108,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3317,(R (R Z6935 u16 16) u80 80),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3618,(R (R Z7200 u16 16) u80 80),(R u1 Z40 1)⟩,⟨Z1017,(R Z4779 u72 72),Z1017,Z1017⟩,⟨Z1774,(R Z5329 u20 20),Z1774,Z1774⟩,⟨(R u49 Z2531 49),(R (R Z6342 u16 16) u80 80),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3817,(R (R Z7442 u16 16) u80 80),(R u65 Z227 65)⟩,⟨(R Z1198 u88 88),Z4926,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u104 Z1966 104),Z5533,(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R u120 Z2773 120),Z6536,(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨Z505,(R (R Z4143 u14 14) u78 78),(R Z7685 u88 88),Z505⟩,⟨Z1410,(R (R (R (R Z5080 u14 14) u20 20) u78 78) u103 103),Z1410,Z1410⟩,⟨(R Z2212 u44 44),Z5980,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u60 Z3009 60),(R Z6772 u44 44),(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4370,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1530 93),(R (R (R Z5170 u14 14) u78 78) u103 103),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u45 Z2334 45),Z6150,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3372,Z6960,Z3372,Z3372⟩⟩⟩,⟨⟨⟨Z87,Z3672,(R (R Z7301 u16 16) u80 80),Z87⟩,⟨Z1042,(R Z4813 u72 72),Z1042,Z1042⟩,⟨Z1834,(R Z5366 u20 20),Z1834,Z1834⟩,⟨(R u49 Z2578 49),Z6386,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R Z296 u72 72),Z3873,(R (R (R Z7471 u16 16) u44 44) u80 80),(R Z296 u72 72)⟩,⟨(R u93 Z1287 93),Z4961,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u104 (R (R Z2078 u72 72) u103 103) 104),(R Z5600 u103 103),(R u104 (R (R Z2078 u72 72) u103 103) 104),(R u104 (R (R Z2078 u72 72) u103 103) 104)⟩,⟨(R (R Z2839 u103 103) u127 127),Z6580,(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨Z531,(R (R Z4164 u14 14) u78 78),(R Z7748 u44 44),Z531⟩,⟨Z1441,(R (R Z5102 u14 14) u78 78),Z1441,Z1441⟩,⟨Z2235,Z6030,Z2235,Z2235⟩,⟨(R (R u60 Z3074 60) u64 64),Z6813,(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4462,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1581 93),(R Z5203 u20 20),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u63 (R u45 Z2394 45) 63),Z6218,(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩,⟨Z3439,(R Z7017 u44 44),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3719,(R (R (R Z7404 u16 16) u44 44) u80 80),(R u65 Z126 65)⟩,⟨Z1114,(R Z4844 u72 72),Z1114,Z1114⟩,⟨Z1858,Z5426,Z1858,Z1858⟩,⟨(R u113 Z2616 113),Z6436,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R Z347 u72 72),(R (R (R Z3979 u14 14) u72 72) u78 78),(R (R Z7505 u44 44) u88 88),(R Z347 u72 72)⟩,⟨Z1348,Z5000,Z1348,Z1348⟩,⟨(R Z2157 u44 44),(R Z5672 u103 103),(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R u113 Z2927 113),(R Z6648 u44 44),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z559,Z4208,(R Z7818 u44 44),Z559⟩,⟨(R u29 Z1469 29),(R (R Z5121 u14 14) u78 78),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨Z2286,(R Z6074 u44 44),Z2286,Z2286⟩,⟨Z3202,(R Z6873 u64 64),Z3202,Z3202⟩⟩,⟨⟨Z922,(R (R Z4735 u20 20) u72 72),Z922,Z922⟩,⟨(R Z1655 u80 80),Z5233,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u104 Z2469 104),(R Z6266 u44 44),(R u104 Z2469 104),(R u104 Z2469 104)⟩,⟨Z3503,(R (R Z7077 u16 16) u80 80),Z3503,Z3503⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3575,(R (R Z7157 u44 44) u64 64),(R u65 Z27 65)⟩,⟨Z969,(R (R (R Z4761 u14 14) u72 72) u78 78),Z969,Z969⟩,⟨Z1749,Z5296,Z1749,Z1749⟩,⟨(R u113 Z2518 113),(R (R (R Z6321 u16 16) u44 44) u80 80),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z187,Z3771,(R (R (R Z7429 u16 16) u80 80) u88 88),Z187⟩,⟨Z1160,(R (R Z4909 u14 14) u78 78),Z1160,Z1160⟩,⟨Z1941,Z5509,Z1941,Z1941⟩,⟨(R Z2755 u56 56),Z6494,(R Z2755 u56 56),(R Z2755 u56 56)⟩⟩,⟨⟨Z455,(R (R (R Z4128 u14 14) u20 20) u78 78),(R Z7631 u64 64),Z455⟩,⟨Z1383,(R (R (R Z5065 u14 14) u78 78) u103 103),Z1383,Z1383⟩,⟨Z2185,(R Z5830 u103 103),Z2185,Z2185⟩,⟨Z2991,(R Z6712 u64 64),Z2991,Z2991⟩⟩,⟨⟨Z606,Z4315,Z606,Z606⟩,⟨(R u93 Z1497 93),(R (R Z5150 u14 14) u78 78),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2320 109),Z6118,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3325,(R (R Z6940 u16 16) u80 80),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3633,(R Z7241 u44 44),(R u1 Z44 1)⟩,⟨Z1024,(R (R Z4787 u20 20) u72 72),Z1024,Z1024⟩,⟨Z1789,(R Z5341 u20 20),Z1789,Z1789⟩,⟨(R u113 Z2551 113),Z6350,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z244,Z3823,(R (R Z7447 u16 16) u80 80),Z244⟩,⟨Z1204,Z4932,Z1204,Z1204⟩,⟨Z1989,Z5537,Z1989,Z1989⟩,⟨Z2777,Z6548,Z2777,Z2777⟩⟩,⟨⟨Z509,(R (R Z4147 u14 14) u78 78),(R Z7696 u64 64),Z509⟩,⟨Z1414,(R (R (R Z5086 u14 14) u20 20) u78 78),Z1414,Z1414⟩,⟨Z2218,Z5992,Z2218,Z2218⟩,⟨Z3041,(R (R (R Z6781 u16 16) u80 80) u88 88),Z3041,Z3041⟩⟩,⟨⟨(R Z745 u16 16),Z4384,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨Z1553,(R (R Z5178 u14 14) u78 78),Z1553,Z1553⟩,⟨(R u109 Z2357 109),Z6172,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3385,(R Z6971 u88 88),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3680,(R (R (R Z7306 u16 16) u64 64) u80 80),(R u1 Z91 1)⟩,⟨(R u93 Z1077 93),(R Z4817 u72 72),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1846,(R Z5375 u20 20),Z1846,Z1846⟩,⟨(R u49 Z2588 49),Z6408,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z300,Z3877,(R (R Z7475 u16 16) u80 80),Z300⟩,⟨Z1307,(R Z4971 u103 103),Z1307,Z1307⟩,⟨(R u45 Z2090 45),(R Z5617 u103 103),(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨(R u120 Z2871 120),Z6588,(R u120 Z2871 120),(R u120 Z2871 120)⟩⟩,⟨⟨Z542,(R (R Z4170 u14 14) u78 78),(R Z7752 u44 44),Z542⟩,⟨Z1447,(R (R Z5106 u14 14) u78 78),Z1447,Z1447⟩,⟨Z2239,(R (R Z6044 u16 16) u80 80),Z2239,Z2239⟩,⟨(R u109 (R u93 Z3141 93) 109),(R (R Z6828 u64 64) u88 88),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4492,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1593 93),Z5213,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u63 (R u45 Z2398 45) 63),(R Z6232 u64 64),(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩,⟨Z3464,(R Z7036 u64 64),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3735,(R (R (R Z7410 u16 16) u64 64) u80 80),(R u65 Z130 65)⟩,⟨Z1127,(R Z4854 u72 72),Z1127,Z1127⟩,⟨(R u104 Z1862 104),Z5437,(R u104 Z1862 104),(R u104 Z1862 104)⟩,⟨(R (R Z2651 u20 20) u56 56),(R Z6452 u88 88),(R (R Z2651 u20 20) u56 56),(R (R Z2651 u20 20) u56 56)⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),(R Z3998 u72 72),(R Z7546 u44 44),(R (R Z351 u72 72) u103 103)⟩,⟨Z1354,Z5007,Z1354,Z1354⟩,⟨Z2164,(R Z5685 u103 103),Z2164,Z2164⟩,⟨(R u113 Z2939 113),Z6658,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z563,Z4228,(R (R Z7822 u44 44) u64 64),Z563⟩,⟨(R u29 Z1475 29),(R (R Z5128 u14 14) u78 78),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R Z2293 u124 124),Z6082,(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨Z3208,(R (R Z6886 u16 16) u80 80),Z3208,Z3208⟩⟩,⟨⟨Z926,(R Z4739 u72 72),Z926,Z926⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5245,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R Z2484 u80 80),Z6278,(R Z2484 u80 80),(R Z2484 u80 80)⟩,⟨Z3528,(R (R (R Z7081 u16 16) u64 64) u80 80),Z3528,Z3528⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3594,(R (R Z7189 u16 16) u80 80),(R u65 Z31 65)⟩,⟨Z979,(R (R Z4768 u20 20) u72 72),Z979,Z979⟩,⟨Z1759,(R Z5315 u20 20),Z1759,Z1759⟩,⟨(R u49 Z2523 49),(R (R Z6328 u16 16) u80 80),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z191,Z3794,(R (R (R (R Z7433 u16 16) u64 64) u80 80) u88 88),Z191⟩,⟨Z1169,(R (R (R Z4913 u14 14) u78 78) u103 103),Z1169,Z1169⟩,⟨(R Z1948 u40 40),Z5522,(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R Z2760 u56 56),(R Z6508 u44 44),(R Z2760 u56 56),(R Z2760 u56 56)⟩⟩,⟨⟨Z475,(R (R Z4132 u14 14) u78 78),(R (R Z7653 u44 44) u88 88),Z475⟩,⟨Z1395,(R (R Z5071 u14 14) u78 78),Z1395,Z1395⟩,⟨Z2189,Z5954,Z2189,Z2189⟩,⟨(R Z2995 u124 124),(R Z6730 u64 64),(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨(R Z613 u80 80),Z4322,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u29 Z1501 29),(R (R (R Z5157 u14 14) u78 78) u103 103),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2324 109),Z6130,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3339,(R (R Z6944 u16 16) u80 80),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3644,(R Z7292 u64 64),(R u65 Z64 65)⟩,⟨Z1031,(R (R Z4793 u20 20) u72 72),Z1031,Z1031⟩,⟨(R Z1813 u103 103),(R Z5350 u20 20),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2555 113),Z6362,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z260,Z3854,(R (R (R Z7454 u16 16) u44 44) u80 80),Z260⟩,⟨(R (R Z1224 u20 20) u56 56),(R Z4941 u20 20),(R (R Z1224 u20 20) u56 56),(R (R Z1224 u20 20) u56 56)⟩,⟨Z1996,(R Z5561 u103 103),Z1996,Z1996⟩,⟨Z2787,Z6556,Z2787,Z2787⟩⟩,⟨⟨Z513,(R (R Z4154 u14 14) u78 78),(R Z7715 u44 44),Z513⟩,⟨(R u60 Z1420 60),(R (R Z5091 u14 14) u78 78),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨Z2222,(R Z6004 u44 44),Z2222,Z2222⟩,⟨(R (R Z3048 u124 124) u127 127),(R (R (R Z6786 u16 16) u44 44) u80 80),(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩,⟨⟨Z750,Z4414,Z750,Z750⟩,⟨(R u63 (R u29 Z1557 29) 63),(R Z5194 u20 20),(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R u109 Z2363 109),Z6194,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3413,(R (R Z6981 u64 64) u88 88),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3686,(R Z7346 u44 44),(R u1 Z102 1)⟩,⟨Z1095,(R Z4821 u72 72),Z1095,Z1095⟩,⟨(R u104 Z1850 104),(R Z5398 u20 20),(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨(R u113 Z2602 113),Z6416,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z309,Z3881,(R (R Z7481 u16 16) u80 80),Z309⟩,⟨Z1329,Z4980,Z1329,Z1329⟩,⟨(R u109 Z2115 109),(R Z5630 u103 103),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u120 (R u104 Z2878 104) 120),Z6596,(R u120 (R u104 Z2878 104) 120),(R u120 (R u104 Z2878 104) 120)⟩⟩,⟨⟨Z547,(R (R Z4182 u14 14) u78 78),(R Z7762 u64 64),Z547⟩,⟨Z1456,(R (R Z5110 u14 14) u78 78),Z1456,Z1456⟩,⟨Z2270,(R Z6054 u88 88),Z2270,Z2270⟩,⟨(R (R Z3179 u61 61) u64 64),Z6843,(R (R Z3179 u61 61) u64 64),(R (R Z3179 u61 61) u64 64)⟩⟩,⟨⟨Z883,Z4536,Z883,Z883⟩,⟨(R (R Z1629 u16 16) u64 64),Z5222,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨Z2435,Z6242,Z2435,Z2435⟩,⟨Z3489,(R (R Z7068 u16 16) u80 80),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3741,(R (R (R Z7416 u16 16) u44 44) u80 80),(R Z162 u20 20)⟩,⟨(R Z1142 u88 88),(R (R Z4868 u72 72) u103 103),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1871,Z5449,Z1871,Z1871⟩,⟨(R Z2678 u124 124),(R Z6460 u88 88),(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨Z359,(R (R Z4051 u14 14) u78 78),(R (R Z7571 u44 44) u88 88),Z359⟩,⟨Z1358,Z5027,Z1358,Z1358⟩,⟨Z2171,(R Z5717 u103 103),Z2171,Z2171⟩,⟨(R u60 Z2950 60),Z6666,(R u60 Z2950 60),(R u60 Z2950 60)⟩⟩,⟨⟨Z573,Z4246,(R (R Z7831 u44 44) u64 64),Z573⟩,⟨(R u93 Z1485 93),(R (R Z5132 u14 14) u78 78),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2299 45),Z6090,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),Z6896,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨Z931,(R Z4746 u72 72),Z931,Z931⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5253,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2505 49),(R (R Z6294 u16 16) u80 80),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3542,(R Z7108 u88 88),Z3542,Z3542⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36897 ok36897)
