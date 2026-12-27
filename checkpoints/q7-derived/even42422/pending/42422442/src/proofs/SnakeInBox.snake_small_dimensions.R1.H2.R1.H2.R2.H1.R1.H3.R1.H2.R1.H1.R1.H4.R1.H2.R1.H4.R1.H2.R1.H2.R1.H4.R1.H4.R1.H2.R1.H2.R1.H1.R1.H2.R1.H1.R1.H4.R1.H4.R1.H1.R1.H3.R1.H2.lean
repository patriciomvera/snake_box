import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1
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
private def s21043 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 810740302104395800) (lf 57349) (lf 57349)) (node (lf 1351843) (lf 1130538762775740532) (lf 1351843) (lf 1351843)) (lf 13758980235) (lf 1112522164304265398)) (node (node (lf 13490004103) (lf 100066161770526) (lf 13490004103) (lf 13490004103)) (node (lf 15906218125) (lf 7969822183543728963604) (lf 15906218125) (lf 15906218125)) (lf 1761367) (lf 3162391)) (node (node (lf 12013707411) (lf 12080283700) (lf 12013707411) (lf 12013707411)) (node (lf 34638307581975) (lf 1071964474460110884) (lf 34638307581975) (lf 34638307581975)) (lf 6510321741) (lf 3440973)) (node (node (lf 31338296188949) (lf 15973179424) (lf 31338296188949) (lf 31338296188949)) (lf 8389107757) (lf 16040960235) (lf 13087473688))) (node (node (node (lf 1089541) (lf 10201235480) (lf 1089541) (lf 1089541)) (node (lf 10846928735012479320070) (lf 1107960283042938888) (lf 10846928735012479320070) (lf 10846928735012479320070)) (lf 130305886871693) (lf 1711436585663037500)) (node (node (lf 42334217805837) (lf 109963243749428) (lf 42334217805837) (lf 42334217805837)) (node (lf 8781505959233624260750) (lf 1071946881334280214) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 135804250415303) (lf 3178789)) (node (node (lf 99516339626131) (lf 16913072252) (lf 99516339626131) (lf 99516339626131)) (node (lf 7010591510958326464662) (lf 140753461624870) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 15101321375) (lf 3490135)) (node (node (lf 101715094446217) (lf 1130537658029604902) (lf 101715094446217) (lf 101715094446217)) (lf 12819292319) (lf 139104127590605) (lf 1597608))) (node (node (node (lf 13221601413) (lf 92369446404124) (lf 13221601413) (lf 13221601413)) (node (lf 11342766217) (lf 1071938084570038284) (lf 11342766217) (lf 11342766217)) (lf 183623811153990) (lf 17249042656)) (node (node (lf 95118293049477) (lf 1135019267558703180) (lf 95118293049477) (lf 95118293049477)) (node (lf 64325255864341) (lf 140748628738080) (lf 64325255864341) (lf 64325255864341)) (lf 5973385241) (lf 3408175)) (node (node (lf 84022336846697872777953286) (lf 1130512367248523272) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 101717040857240) (lf 1071965576119238724) (lf 101717040857240) (lf 101717040857240)) (lf 1153045214430691536) (lf 3391851)) (node (node (lf 1286173) (lf 138004682801220) (lf 1286173) (lf 1286173)) (lf 1026932878649893058) (lf 24696946768) (lf 1638467))) (node (node (node (lf 11208302727) (lf 7896026204447548293148) (lf 11208302727) (lf 11208302727)) (node (lf 59926403964941) (lf 140747018076174) (lf 59926403964941) (lf 59926403964941)) (lf 5839151123) (lf 3383707)) (node (node (lf 783713206178758790) (lf 98967723868206) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 134702859460773) (lf 130856379940896) (lf 134702859460773) (lf 134702859460773)) (lf 1558296054108602394) (lf 3350935)) (node (node (lf 118209782210711) (lf 1130504671472320532) (lf 118209782210711) (lf 118209782210711)) (node (lf 2056381) (lf 9076861052532334362712) (lf 2056381) (lf 2056381)) (lf 8929278100447367282850) (lf 3391869)) (node (node (lf 10551816850382935736334) (lf 1130533263338471512) (lf 10551816850382935736334) (lf 10551816850382935736334)) (lf 119311039013063) (lf 1135041812513980596) (lf 112155823800387)))) (node (node (node (node (lf 1106053) (lf 963862689435271192) (lf 1106053) (lf 1106053)) (node (lf 29140078338053) (lf 666607513789169672) (lf 29140078338053) (lf 29140078338053)) (lf 44535388921869) (lf 974905)) (node (node (lf 11342651529) (lf 112160789856286) (lf 11342651529) (lf 11342651529)) (node (lf 25841409253391) (lf 1071964473386369044) (lf 25841409253391) (lf 25841409253391)) (lf 65426915254295) (lf 3375389)) (node (node (lf 7748434236364146507923) (lf 13423263798) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 101717107957911) (lf 1071971071529975844) (lf 101717107957911) (lf 101717107957911)) (lf 8389369941) (lf 3359055)) (node (node (lf 48932092846101) (lf 138005219033120) (lf 48932092846101) (lf 48932092846101)) (lf 16980091061) (lf 15772246187) (lf 10469531676))) (node (node (node (lf 4630585349) (lf 109961364013080) (lf 4630585349) (lf 4630585349)) (node (lf 100617059377319) (lf 7305658325498614562824) (lf 100617059377319) (lf 100617059377319)) (lf 130306960629957) (lf 141304224719085)) (node (node (lf 9887797121271134789642) (lf 1638568) (lf 9887797121271134789642) (lf 9887797121271134789642)) (node (lf 11678351528) (lf 1071964473520586774) (lf 11678351528) (lf 11678351528)) (lf 135804116066455) (lf 3309861)) (node (node (lf 99516339626117) (lf 138552156323916) (lf 99516339626117) (lf 99516339626117)) (node (lf 9076653869361651826838) (lf 9076734934150581715000) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 1585320401323098192) (lf 3473755)) (node (node (lf 828746454143238280) (lf 1130512370469748792) (lf 828746454143238280) (lf 828746454143238280)) (lf 581699) (lf 1135037413930598572) (lf 112161460944931))) (node (node (node (lf 1105927) (lf 94568469331996) (lf 1105927) (lf 1105927)) (node (lf 12416524425) (lf 130851279208460) (lf 12416524425) (lf 12416524425)) (lf 1712209) (lf 2105568)) (node (node (lf 1171471) (lf 100067101294636) (lf 1171471) (lf 1171471)) (node (lf 93091568025198314593337364) (lf 140749836845088) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 119311441666201) (lf 3375413)) (node (node (lf 100615582834835) (lf 138004682309640) (lf 100615582834835) (lf 100615582834835)) (node (lf 516157) (lf 9076861041537218084932) (lf 516157) (lf 516157)) (lf 1990885) (lf 3408241)) (node (node (lf 85837127663781805736280084) (lf 1130522267014070342) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 1026932878448541828) (lf 16443662547) (lf 13691805772))) (node (node (node (lf 13355835527) (lf 117658213859356) (lf 13355835527) (lf 13355835527)) (node (lf 11068532865973856059428) (lf 1071971070053580814) (lf 11068532865973856059428) (lf 11068532865973856059428)) (lf 48933972369477) (lf 3260681)) (node (node (lf 1712271) (lf 112161863598126) (lf 1712271) (lf 1712271)) (node (lf 9002857885867424759972) (lf 130857722282016) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 2056413) (lf 3227973)) (node (node (lf 7896026205551489900678) (lf 1130537656821645332) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 2056383) (lf 9076897081329353392216) (lf 2056383) (lf 2056383)) (lf 16443547845) (lf 3506557)) (node (node (lf 999903581552459926) (lf 140751984590875) (lf 999903581552459926) (lf 999903581552459926)) (lf 114912455598217) (lf 2023543) (lf 1135024762163740739)))) (node (node (node (node (lf 1138823) (lf 783709903683698712) (lf 1138823) (lf 1138823)) (node (lf 99517413531813) (lf 6124994647185017716744) (lf 99517413531813) (lf 99517413531813)) (lf 51132727140365) (lf 7852466233)) (node (node (lf 1006739467) (lf 138549069316126) (lf 1006739467) (lf 1006739467)) (node (lf 11745452199) (lf 9076861015148939018260) (lf 11745452199) (lf 11745452199)) (lf 12617969311018801217558) (lf 3490077)) (node (node (lf 46731190542357) (lf 123157516910646) (lf 46731190542357) (lf 46731190542357)) (node (lf 135802505339063) (lf 9076861023945032040484) (lf 135802505339063) (lf 135802505339063)) (lf 8389369885) (lf 3539279)) (node (node (lf 48932092846089) (lf 936838892849070116) (lf 48932092846089) (lf 48932092846089)) (lf 1564735) (lf 7315742797) (lf 774706001822973982))) (node (node (node (lf 2483200005) (lf 9298077831044803428376) (lf 2483200005) (lf 2483200005)) (node (lf 6715398561535624495238) (lf 1153022668803866632) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 8707800064226900869260) (lf 9445872513900345000124)) (node (node (lf 13758472331) (lf 15033761888) (lf 13758472331) (lf 13758472331)) (node (lf 12282405043) (lf 1108016360284143638) (lf 12282405043) (lf 12282405043)) (lf 53332287348821) (lf 3260711)) (node (node (lf 810733704834072708) (lf 123159664394326) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 3825655861) (lf 9076770962947600744504) (lf 3825655861) (lf 3825655861)) (lf 1585320401054597152) (lf 3375457)) (node (node (lf 972878684850651272) (lf 138004682702904) (lf 972878684850651272) (lf 972878684850651272)) (lf 1630403) (lf 1135037413527748780) (lf 11678277678))) (node (node (node (lf 4764803079) (lf 6715398554930970476572) (lf 4764803079) (lf 4764803079)) (node (lf 7181017131) (lf 1071957875779633164) (lf 7181017131) (lf 7181017131)) (lf 6510223437) (lf 3195139)) (node (node (lf 9961448981879698046982) (lf 117659287601196) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 134702322573477) (lf 1107993268392067104) (lf 134702322573477) (lf 134702322573477)) (lf 123159866687640) (lf 3359031)) (node (node (lf 118208171548823) (lf 1130484879725854732) (lf 118208171548823) (lf 118208171548823)) (node (lf 516147) (lf 9076861042636729712710) (lf 516147) (lf 516147)) (lf 1990887) (lf 3252619)) (node (node (lf 990878240020267148) (lf 1130538759688732742) (lf 990878240020267148) (lf 990878240020267148)) (lf 1035945575462789314) (lf 7852679221) (lf 14362632278))) (node (node (node (lf 1122313) (lf 918820091528314908) (lf 1122313) (lf 1122313)) (node (lf 11611234469) (lf 6789077440436839301140) (lf 11611234469) (lf 11611234469)) (lf 48933972254741) (lf 3244301)) (node (node (lf 1712265) (lf 138550143057966) (lf 1712265) (lf 1712265)) (node (lf 9002857885867424645268) (lf 135255903092768) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 2056415) (lf 3162439)) (node (node (lf 13745439023113) (lf 1130512368188047382) (lf 13745439023113) (lf 13745439023113)) (node (lf 2056363) (lf 140753462198380) (lf 2056363) (lf 2056363)) (lf 16040911047) (lf 3408255)) (node (node (lf 53328528793629) (lf 1108015258624950299) (lf 53328528793629) (lf 53328528793629)) (lf 7969930299079227113608) (lf 974903) (lf 7526974227183351070744)))) (node (node (node (node (lf 1204363) (lf 100065759117336) (lf 1204363) (lf 1204363)) (node (lf 8412490009117514285188) (lf 1071939183813246984) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 100344237589254090412032012) (lf 2056435)) (node (node (lf 13624254603) (lf 1134993975838146590) (lf 13624254603) (lf 13624254603)) (node (lf 16040452263) (lf 891795194289324054) (lf 16040452263) (lf 16040452263)) (lf 119311441748167) (lf 3490079)) (node (node (lf 83418980732527781374738436) (lf 13691846732) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 100617327796375) (lf 1071964474594328614) (lf 100617327796375) (lf 100617327796375)) (lf 16980353229) (lf 3539285)) (node (node (lf 119307280507029) (lf 1130511269750145062) (lf 119307280507029) (lf 119307280507029)) (lf 4228243487) (lf 68726792233005) (lf 13087522846))) (node (node (node (lf 11074084997) (lf 711654508668895260) (lf 11074084997) (lf 11074084997)) (node (lf 8486322024707295297670) (lf 9076861008551869251592) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 5436432455) (lf 25636552766)) (node (node (lf 13758472325) (lf 117661167321174) (lf 13758472325) (lf 13758472325)) (node (lf 29140480991253) (lf 1107975676205760544) (lf 29140480991253) (lf 29140480991253)) (lf 53332287348761) (lf 3391789)) (node (node (lf 30238650343447) (lf 9298122895628379537484) (lf 30238650343447) (lf 30238650343447)) (node (lf 101717107974297) (lf 1108016362565845048) (lf 101717107974297) (lf 101717107974297)) (lf 141302345441489) (lf 3162467)) (node (node (lf 1286299) (lf 1130512371275055172) (lf 1286299) (lf 1286299)) (lf 1459208065340948484) (lf 16040935598) (lf 12080144436))) (node (node (node (lf 4764917767) (lf 7895990175650529263644) (lf 4764917767) (lf 4764917767)) (node (lf 11745452171) (lf 140753461411852) (lf 11745452171) (lf 11745452171)) (lf 15101206729) (lf 3449251)) (node (node (lf 11745222791) (lf 8265060173910305767468) (lf 11745222791) (lf 11745222791)) (node (lf 134702859493557) (lf 1062963868517138464) (lf 134702859493557) (lf 134702859493557)) (lf 761939) (lf 3359035)) (node (node (lf 100615985488019) (lf 1130533258238197772) (lf 100615985488019) (lf 100615985488019)) (node (lf 1564861) (lf 1108016364176457808) (lf 1564861) (lf 1564861)) (lf 1925315) (lf 3449251)) (node (node (lf 1302559) (lf 130855843004443) (lf 1302559) (lf 1302559)) (lf 1035945575395639430) (lf 68727329169461) (lf 15033172035))) (node (node (node (lf 1188963496369373188) (lf 109962438361118) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 11611185293) (lf 130851816079380) (lf 11611185293) (lf 11611185293)) (lf 102762974726248130400632900) (lf 3211535)) (node (node (lf 3422724115) (lf 9298122879135705120814) (lf 3422724115) (lf 3422724115)) (node (lf 65424767508519) (lf 140753998102560) (lf 65424767508519) (lf 65424767508519)) (lf 2056395) (lf 3293511)) (node (node (lf 48930482233367) (lf 137999849668640) (lf 48930482233367) (lf 48930482233367)) (node (lf 4094074925) (lf 140753999085686) (lf 4094074925) (lf 4094074925)) (lf 15503777959) (lf 3539327)) (node (node (lf 1297089471455674392) (lf 135255903395958) (lf 1297089471455674392) (lf 1297089471455674392)) (lf 972891882211803272) (lf 135805928259766) (lf 86871619387416))))) (node (node (node (node (node (lf 90117) (lf 819747501359153176) (lf 90117) (lf 90117)) (node (lf 1368227) (lf 140754334679156) (lf 1368227) (lf 1368227)) (lf 1053954476615417994) (lf 974965)) (node (node (lf 92919001325703) (lf 7527091324072197799966) (lf 92919001325703) (lf 92919001325703)) (node (lf 130303739076749) (lf 1071957876316504084) (lf 130303739076749) (lf 130303739076749)) (lf 48934106587207) (lf 3211543)) (node (node (lf 14161191059) (lf 117659824472116) (lf 14161191059) (lf 14161191059)) (node (lf 65424633159703) (lf 7674737337554715590692) (lf 65424633159703) (lf 65424633159703)) (lf 8389402717) (lf 3457357)) (node (node (lf 48930482233365) (lf 16846274592) (lf 48930482233365) (lf 48930482233365)) (lf 8389107741) (lf 15906726091) (lf 918817891968114712))) (node (node (node (lf 872488965) (lf 117657945423896) (lf 872488965) (lf 872488965)) (node (lf 1324083581831888902) (lf 140746615422984) (lf 1324083581831888902) (lf 1324083581831888902)) (lf 121510062301381) (lf 1711436585662906428)) (node (node (lf 9887652997285959254020) (lf 918833291304992820) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 1433773) (lf 7305658333195195957270) (lf 1433773) (lf 1433773)) (lf 119311441649815) (lf 3195173)) (node (node (lf 86321931657349) (lf 13690896460) (lf 86321931657349) (lf 86321931657349)) (node (lf 9076653869361651925158) (lf 1071964475802288184) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 14967038111) (lf 3359067)) (node (node (lf 119307280490633) (lf 1130538757541249062) (lf 119307280490633) (lf 119307280490633)) (lf 12819226783) (lf 139104127590573) (lf 13423149219))) (node (node (node (lf 11074183301) (lf 1134999475544096796) (lf 11074183301) (lf 11074183301)) (node (lf 101716168335497) (lf 882782497342226444) (lf 101716168335497) (lf 101716168335497)) (lf 183623811153934) (lf 2105596)) (node (node (lf 112710479093893) (lf 138549740404820) (lf 112710479093893) (lf 112710479093893)) (node (lf 33538661720085) (lf 972878680487821344) (lf 33538661720085) (lf 33538661720085)) (lf 6510288921) (lf 3457327)) (node (node (lf 84023517438318590189256710) (lf 1130533257969762312) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 833265998702641304) (lf 1071971073677459524) (lf 833265998702641304) (lf 833265998702641304)) (lf 1594336947366019106) (lf 3457387)) (node (node (lf 18143888187405) (lf 1130537660042870852) (lf 18143888187405) (lf 18143888187405)) (lf 918844288368394372) (lf 1990771) (lf 1638595))) (node (node (node (lf 13355786375) (lf 13423050780) (lf 13355786375) (lf 13355786375)) (node (lf 33538124849165) (lf 7674584203072756809742) (lf 33538124849165) (lf 33538124849165)) (lf 14430134419) (lf 3178761)) (node (node (lf 1171597) (lf 100067235512366) (lf 1171597) (lf 1171597)) (node (lf 134702859460757) (lf 1098997064119549984) (lf 134702859460757) (lf 134702859460757)) (lf 1827037) (lf 3547567)) (node (node (lf 7895918115861830975622) (lf 1130517865612050452) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1564851) (lf 1153051261475323992) (lf 1564851) (lf 1564851)) (lf 16443613413) (lf 3416479)) (node (node (lf 105014031999119) (lf 138004682965080) (lf 105014031999119) (lf 105014031999119)) (lf 114912455614601) (lf 138554908754100) (lf 112163272949836)))) (node (node (node (node (lf 1138821) (lf 94568200896536) (lf 1138821) (lf 1138821)) (node (lf 10773132750418740527108) (lf 6789068426640514777096) (lf 10773132750418740527108) (lf 10773132750418740527108)) (lf 59928551710789) (lf 7986683961)) (node (node (lf 13490135177) (lf 10603888670) (lf 13490135177) (lf 13490135177)) (node (lf 34637770711055) (lf 1071971070456234004) (lf 34637770711055) (lf 34637770711055)) (lf 65426781003847) (lf 3391773)) (node (node (lf 1220629) (lf 112162400469046) (lf 1220629) (lf 1220629)) (node (lf 135802102669491) (lf 9002947946860493013028) (lf 135802102669491) (lf 135802102669491)) (lf 6241820701) (lf 3408207)) (node (node (lf 31338296188937) (lf 17181138976) (lf 31338296188937) (lf 31338296188937)) (lf 12684992669) (lf 9224444023324234301610) (lf 13087506460))) (node (node (node (lf 1409392645) (lf 963880281621315608) (lf 1409392645) (lf 1409392645)) (node (lf 100616656707719) (lf 7969822176946659196936) (lf 100616656707719) (lf 100616656707719)) (lf 130305886822541) (lf 141304224719037)) (node (node (lf 9887797121271134789636) (lf 13691584588) (lf 9887797121271134789636) (lf 9887797121271134789636)) (node (lf 3691421747) (lf 1071971070590451734) (lf 3691421747) (lf 3691421747)) (lf 8191327264458147414166) (lf 3326245)) (node (node (lf 702645114753925252) (lf 14362001492) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 9076653868811560468630) (lf 1153035866164822072) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 12986944727638820388896) (lf 3490139)) (node (node (lf 972861642219094152) (lf 1130517868027969592) (lf 972861642219094152) (lf 972861642219094152)) (lf 614467) (lf 1067481769849749676) (lf 112163273637964))) (node (node (node (lf 1006706695) (lf 7527046286976412385308) (lf 1006706695) (lf 1006706695)) (node (lf 828755251310133384) (lf 1107962482066194444) (lf 828755251310133384) (lf 828755251310133384)) (lf 6510223437) (lf 17249042656)) (node (node (lf 25840603750411) (lf 13423181868) (lf 25840603750411) (lf 25840603750411)) (node (lf 93091568025198314593222676) (lf 936856480001851424) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (lf 123709622395033) (lf 3391797)) (node (node (lf 118207768879251) (lf 1130537656016338952) (lf 118207768879251) (lf 118207768879251)) (node (lf 499763) (lf 1108016363371151428) (lf 499763) (lf 499763)) (lf 1876163) (lf 3457393)) (node (node (lf 85837127663781805736280076) (lf 1130533262130511942) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 1630279) (lf 16577880275) (lf 1335380))) (node (node (node (lf 11208417415) (lf 123155772080156) (lf 11208417415) (lf 11208417415)) (node (lf 11068532857727317475340) (lf 1153040261392826382) (lf 11068532857727317475340) (lf 11068532857727317475340)) (lf 64327135158341) (lf 3293449)) (node (node (lf 1155209) (lf 11677630510) (lf 1155209) (lf 1155209)) (node (lf 9002857885867424759956) (lf 1108015258624950304) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 1810587) (lf 3260741)) (node (node (lf 7896026205551422750854) (lf 137998775877654) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1466539) (lf 1153055659521900632) (lf 1466539) (lf 1466539)) (lf 16443547813) (lf 3539325)) (node (node (lf 999903581552459918) (lf 140754334449752) (lf 999903581552459918) (lf 999903581552459918)) (lf 119310502109321) (lf 974963) (lf 6641530511643681980440)))) (node (node (node (node (lf 1204359) (lf 9297942723055982067736) (lf 1204359) (lf 1204359)) (node (lf 125906229469349) (lf 6789077433839769534472) (lf 125906229469349) (lf 125906229469349)) (lf 59928820162573) (lf 729145)) (node (node (lf 2885804043) (lf 918821191039942686) (lf 2885804043) (lf 2885804043)) (node (lf 11745452175) (lf 1108016360149925908) (lf 11745452175) (lf 11745452175)) (lf 12618104419557713788950) (lf 3522845)) (node (node (lf 46732801155093) (lf 138550679928886) (lf 46732801155093) (lf 46732801155093)) (node (lf 101717107859607) (lf 1108016361223667748) (lf 101717107859607) (lf 101717107859607)) (lf 15101305037) (lf 3375445)) (node (node (lf 84628054252196339615170568) (lf 1130517866685792292) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 4228309039) (lf 8389501005) (lf 810734798842003486))) (node (node (node (lf 4630683653) (lf 963853888913047576) (lf 4630683653) (lf 4630683653)) (node (lf 8486322024707362447522) (lf 1071964472581062664) (lf 8486322024707362447522) (lf 8486322024707362447522)) (lf 8707854109071898132620) (lf 9445872513899808129212)) (node (node (lf 95118293049483) (lf 16912810108) (lf 95118293049483) (lf 95118293049483)) (node (lf 12148170899) (lf 140753461493782) (lf 12148170899) (lf 12148170899)) (lf 5973401685) (lf 3309863)) (node (node (lf 810733705035423876) (lf 138552827412566) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 3825655833) (lf 1071986466035171384) (lf 3825655833) (lf 3825655833)) (lf 123710025179345) (lf 3408225)) (node (node (lf 237595) (lf 1130537659237564472) (lf 237595) (lf 237595)) (lf 1663171) (lf 16040935654) (lf 11677491246))) (node (node (node (lf 1543626759) (lf 95667980976156) (lf 1543626759) (lf 1543626759)) (node (lf 11745468587) (lf 1071971069919363084) (lf 11745468587) (lf 11745468587)) (lf 123709085556937) (lf 3219847)) (node (node (lf 10671480971) (lf 123156845821996) (lf 10671480971) (lf 10671480971)) (node (lf 134702322573461) (lf 140750642249760) (lf 134702322573461) (lf 134702322573461)) (lf 119311374549144) (lf 3408183)) (node (node (lf 100615582834823) (lf 137998104789004) (lf 100615582834823) (lf 100615582834823)) (node (lf 516123) (lf 1108016363505369158) (lf 516123) (lf 516123)) (lf 1892547) (lf 3375481)) (node (node (lf 990895282651873428) (lf 140754334302278) (lf 990895282651873428) (lf 990895282651873428)) (lf 963880284776317062) (lf 8389566549) (lf 14362001475))) (node (node (node (lf 1188963496369373188) (lf 7896125283639350624284) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 11611234445) (lf 1071939184618553364) (lf 11611234445) (lf 11611234445)) (lf 64327403610133) (lf 3260685)) (node (node (lf 114358739894408) (lf 109962840408110) (lf 114358739894408) (lf 114358739894408)) (node (lf 1499191) (lf 17181818912) (lf 1499191) (lf 1499191)) (lf 1826971) (lf 3211591)) (node (node (lf 48929945346069) (lf 138004682424342) (lf 48929945346069) (lf 48929945346069)) (node (lf 2056347) (lf 9076897092324469669996) (lf 2056347) (lf 2056347)) (lf 16040911015) (lf 3441023)) (node (node (lf 53328528793625) (lf 1108015261108060268) (lf 53328528793625) (lf 53328528793625)) (lf 936859236700815496) (lf 7986667575) (lf 756691609017630744)))) (node (node (node (node (lf 1335435) (lf 900819991233216536) (lf 1335435) (lf 1335435)) (node (lf 8412526037914533249156) (lf 828737101985218568) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 100344827939109294114947084) (lf 2056427)) (node (node (lf 11476787339) (lf 11544100908) (lf 11476787339) (lf 11476787339)) (node (lf 12819226767) (lf 130851950297110) (lf 12819226767) (lf 12819226767)) (lf 119311441748119) (lf 3211553)) (node (node (lf 83418980840614172431630340) (lf 1638484) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 105015642742935) (lf 1071971071664193574) (lf 105015642742935) (lf 105015642742935)) (lf 14832738461) (lf 3359063)) (node (node (lf 101715094462601) (lf 1130512369261789222) (lf 101715094462601) (lf 101715094462601)) (lf 516143) (lf 139104127639757) (lf 918821190502998046))) (node (node (node (lf 13221568645) (lf 774711505353801756) (lf 13221568645) (lf 13221568645)) (node (lf 11342766245) (lf 1153051256106614792) (lf 11342766245) (lf 11342766245)) (lf 5436432399) (lf 25636552766)) (node (node (lf 11611119757) (lf 123158725460064) (lf 11611119757) (lf 11611119757)) (node (lf 64324987412517) (lf 140748494503968) (lf 64324987412517) (lf 64324987412517)) (lf 5973401625) (lf 3457325)) (node (node (lf 47830836387863) (lf 9298167931624653324364) (lf 47830836387863) (lf 47830836387863)) (node (lf 101717107875993) (lf 140753461772344) (lf 101717107875993) (lf 101717107875993)) (lf 1013431976714764496) (lf 3195235)) (node (node (lf 1302683) (lf 1130517868833275972) (lf 1302683) (lf 1302683)) (lf 1459212463387459588) (lf 16040902830) (lf 12215148598))) (node (node (node (lf 4765048839) (lf 98966515908636) (lf 4765048839) (lf 4765048839)) (node (lf 15772016811) (lf 1071938084704256014) (lf 15772016811) (lf 15772016811)) (lf 123159329734856) (lf 3482023)) (node (node (lf 11745353871) (lf 963864884029325356) (lf 11745353871) (lf 11745353871)) (node (lf 101716973625493) (lf 130855843004448) (lf 101716973625493) (lf 101716973625493)) (lf 761931) (lf 3391803)) (node (node (lf 118208171532435) (lf 1130537656284774412) (lf 118208171532435) (lf 118208171532435)) (node (lf 1548467) (lf 140753461968976) (lf 1548467) (lf 1548467)) (lf 1925283) (lf 3187075)) (node (node (lf 18144022421519) (lf 138004682899536) (lf 18144022421519) (lf 18144022421519)) (lf 114912455614661) (lf 139104664576181) (lf 15033983072))) (node (node (node (lf 145137145552902) (lf 94568603549726) (lf 145137145552902) (lf 145137145552902)) (node (lf 15906218149) (lf 1107966880112705556) (lf 15906218149) (lf 15906218149)) (lf 102762089264516544363790356) (lf 3244303)) (node (node (lf 5570207763) (lf 100067638165556) (lf 5570207763) (lf 5570207763)) (node (lf 65424767508503) (lf 7674593222366639472676) (lf 65424767508503) (lf 65424767508503)) (lf 9224371956932425629850) (lf 3342663)) (node (node (lf 31337759301641) (lf 138001997414432) (lf 31337759301641) (lf 31337759301641)) (lf 4094074909) (lf 1108016365720617126) (lf 774702703288090648)) (node (node (lf 1297089471455658008) (lf 138005220016246) (lf 1297089471455658008) (lf 1297089471455658008)) (lf 1663051) (lf 135805928128694) (lf 7526983234382605828120))))) (node (node (node (node (node (lf 155653) (lf 11275534360) (lf 155653) (lf 155653)) (node (lf 1400995) (lf 140754334695542) (lf 1400995) (lf 1400995)) (lf 1679437) (lf 7986913369)) (node (node (lf 10268778629) (lf 9297978755151535980574) (lf 10268778629) (lf 10268778629)) (node (lf 8707709974640019669132) (lf 9076626827968315326484) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 65426915254343) (lf 3277079)) (node (node (lf 12013723795) (lf 123157382692916) (lf 12013723795) (lf 12013723795)) (node (lf 93696104730989123407855638) (lf 7969930278730879074340) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 6510321693) (lf 3490125)) (node (node (lf 31337759285257) (lf 135247849324571) (lf 31337759285257) (lf 31337759285257)) (lf 12685058221) (lf 15906726059) (lf 963853888912908312))) (node (node (node (lf 1409359877) (lf 123155503644696) (lf 1409359877) (lf 1409359877)) (node (lf 1324087979878400006) (lf 7674584199774221926408) (lf 1324087979878400006) (lf 1324087979878400006)) (lf 130306155323589) (lf 1711436585126035516)) (node (node (lf 9887797112474035109892) (lf 98967321477172) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 1433769) (lf 1071947980845924374) (lf 1433769) (lf 1433769)) (lf 135804250415255) (lf 3227941)) (node (node (lf 99516339658901) (lf 117661435084876) (lf 99516339658901) (lf 99516339658901)) (node (lf 9076653869361651925142) (lf 1071965575313932344) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 1843297) (lf 3391835)) (node (node (lf 119309428007061) (lf 140754334040102) (lf 119309428007061) (lf 119309428007061)) (lf 105015575691422) (lf 139104127393965) (lf 13423149123))) (node (node (node (lf 13221666949) (lf 6420241642551826022428) (lf 13221666949) (lf 13221666949)) (node (lf 12416524453) (lf 936825693675978764) (lf 12416524453) (lf 12416524453)) (lf 183623811121166) (lf 17249042656)) (node (node (lf 112711552966797) (lf 95669054717996) (lf 112711552966797) (lf 112711552966797)) (node (lf 64324987297813) (lf 130854232195104) (lf 64324987297813) (lf 64324987297813)) (lf 123709622509769) (lf 3506479)) (node (node (lf 84023517546404981246148614) (lf 130851010732040) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 101717040758936) (lf 9002947964452679057476) (lf 101717040758936) (lf 101717040758936)) (lf 1892581) (lf 3285391)) (node (node (lf 33537050976269) (lf 1130538759554515012) (lf 33537050976269) (lf 33537050976269)) (lf 8412634141899923931268) (lf 13651122103080490516530) (lf 13691543628))) (node (node (node (lf 10134610055) (lf 112160655638556) (lf 10134610055) (lf 10134610055)) (node (lf 59927477723173) (lf 1071957875913850894) (lf 59927477723173) (lf 59927477723173)) (lf 16309182611) (lf 3211529)) (node (node (lf 1171593) (lf 900819992709611566) (lf 1171593) (lf 1171593)) (node (lf 134702322458773) (lf 1108004263508508704) (lf 134702322458773) (lf 134702322458773)) (lf 1810643) (lf 3178821)) (node (node (lf 7896026205551489900690) (lf 1130522263658627092) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 1564843) (lf 1108016364713328728) (lf 1564843) (lf 1564843)) (lf 15906676933) (lf 3441021)) (node (node (lf 855771350710796430) (lf 1130537661385048152) (lf 855771350710796430) (lf 855771350710796430)) (lf 119310502125705) (lf 134706416615604) (lf 963882476215304259)))) (node (node (node (node (lf 1204357) (lf 774702704428941336) (lf 1204357) (lf 1204357)) (node (lf 1315075282931302404) (lf 7969660047360073564168) (lf 1315075282931302404) (lf 1315075282931302404)) (lf 59928820162629) (lf 958553)) (node (node (lf 13490266249) (lf 117658348077086) (lf 13490266249) (lf 13490266249)) (node (lf 1360121175480811558) (lf 1153040261795479572) (lf 1360121175480811558) (lf 1360121175480811558)) (lf 65426780905495) (lf 3440925)) (node (node (lf 29138736029715) (lf 12214501430) (lf 29138736029715) (lf 29138736029715)) (node (lf 105015777091751) (lf 9076734923155465437220) (lf 105015777091751) (lf 105015777091751)) (lf 8389369933) (lf 3457359)) (node (node (lf 48930482233353) (lf 17181925408) (lf 48930482233353) (lf 48930482233353)) (lf 16980091053) (lf 1941613) (lf 107212853379100))) (node (node (node (lf 2483134469) (lf 918817892505059352) (lf 2483134469) (lf 2483134469)) (node (lf 100617059360903) (lf 1071957875511197704) (lf 100617059360903) (lf 100617059360903)) (lf 8707854109071898132676) (lf 141304224653501)) (node (node (lf 10537246859) (lf 1376340) (lf 10537246859) (lf 10537246859)) (node (lf 3557187603) (lf 1071986463753469974) (lf 3557187603) (lf 3557187603)) (lf 9076798002144061571222) (lf 3162407)) (node (node (lf 810733705035423890) (lf 15033172052) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 1515577) (lf 1071975470918729784) (lf 1515577) (lf 1515577)) (lf 1585320401323098144) (lf 3539291)) (node (node (lf 972878684850667668) (lf 1130522266074546232) (lf 972878684850667668) (lf 972878684850667668)) (lf 680003) (lf 1135037413930401964) (lf 11544059948))) (node (node (node (lf 1543577607) (lf 774704903452196892) (lf 1543577607) (lf 1543577607)) (node (lf 3154485291) (lf 140746883858444) (lf 3154485291) (lf 3154485291)) (lf 663629) (lf 3162371)) (node (node (lf 3154239499) (lf 112161729380396) (lf 3154239499) (lf 3154239499)) (node (lf 101716973740197) (lf 1062957271447273504) (lf 101716973740197) (lf 101716973740197)) (lf 123159866687688) (lf 3424565)) (node (node (lf 87421443301511) (lf 1107960283042897928) (lf 87421443301511) (lf 87421443301511)) (node (lf 499755) (lf 140753461870660) (lf 499755) (lf 499755)) (lf 1876131) (lf 3482023)) (node (node (lf 85837127663780156267462668) (lf 138004682817606) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (lf 1468220762288046086) (lf 16309182643) (lf 688195))) (node (node (node (lf 13355901063) (lf 138548935098396) (lf 13355901063) (lf 13355901063)) (node (lf 11068532865973856059404) (lf 9076861011850404134926) (lf 11068532865973856059404) (lf 11068532865973856059404)) (lf 46734814781461) (lf 3326217)) (node (node (lf 14026907785) (lf 117659421818926) (lf 14026907785) (lf 14026907785)) (node (lf 9002839869819446395028) (lf 140753326932000) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 1827027) (lf 3293509)) (node (node (lf 1253401) (lf 1130494776001740822) (lf 1253401) (lf 1253401)) (node (lf 2056371) (lf 1153056759033544792) (lf 2056371) (lf 2056371)) (lf 15369543845) (lf 3359103)) (node (node (lf 8191210140077751713934) (lf 138004683128940) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 119311039013001) (lf 7986896951) (lf 85772107743256)))) (node (node (node (node (lf 1335431) (lf 98966247473176) (lf 1335431) (lf 1335431)) (node (lf 99517413499013) (lf 7305586267904576503816) (lf 99517413499013) (lf 99517413499013)) (lf 59928551661581) (lf 1693418338862694456)) (node (node (lf 9597722763) (lf 7896125284738862252062) (lf 9597722763) (lf 9597722763)) (node (lf 16040452267) (lf 140753461477396) (lf 16040452267) (lf 16040452267)) (lf 12618104419557713690646) (lf 3359007)) (node (node (lf 29139004465157) (lf 918844287360794678) (lf 29139004465157) (lf 29139004465157)) (node (lf 135802102669479) (lf 140753461608484) (lf 135802102669479) (lf 135802102669479)) (lf 16980386013) (lf 3391829)) (node (node (lf 84122774184073) (lf 1107975676205760539) (lf 84122774184073) (lf 84122774184073)) (lf 4228309023) (lf 8389500973) (lf 10940039198))) (node (node (node (lf 4630814725) (lf 86871887822876) (lf 4630814725) (lf 4630814725)) (node (lf 8486285992611741450374) (lf 1071971069650927624) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 8707854107422429315212) (lf 9335178535360133824700)) (node (node (lf 10537246853) (lf 112163609182284) (lf 10537246853) (lf 10537246853)) (node (lf 16308920467) (lf 936838887815544864) (lf 16308920467) (lf 16308920467)) (lf 48934106603545) (lf 3326247)) (node (node (lf 1237015) (lf 138553498501216) (lf 1237015) (lf 1237015)) (node (lf 3825639449) (lf 9076861034940148318264) (lf 3825639449) (lf 3825639449)) (lf 141302345490649) (lf 3490145)) (node (node (lf 253979) (lf 1130538758749208632) (lf 253979) (lf 253979)) (lf 1728707) (lf 131407344877742) (lf 12080021539))) (node (node (node (lf 4764852231) (lf 900815593455075356) (lf 4764852231) (lf 4764852231)) (node (lf 11611234443) (lf 1153040261258608652) (lf 11611234443) (lf 11611234443)) (lf 14027432137) (lf 3293443)) (node (node (lf 11745222795) (lf 138550008840236) (lf 11745222795) (lf 11745222795)) (node (lf 103916265447589) (lf 130855171833888) (lf 103916265447589) (lf 103916265447589)) (lf 1008925627905540248) (lf 3424567)) (node (node (lf 118207768879239) (lf 1130504670935449612) (lf 118207768879239) (lf 118207768879239)) (node (lf 417835) (lf 140753461887046) (lf 417835) (lf 417835)) (lf 1892515) (lf 3408249)) (node (node (lf 990895282651873420) (lf 1130522267685158992) (lf 990895282651873420) (lf 990895282651873420)) (lf 1035937878814244998) (lf 8389566517) (lf 14362894422))) (node (node (node (lf 1188963496369373188) (lf 1134992876326518812) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 15906218155) (lf 828743699054985236) (lf 15906218155) (lf 15906218155)) (lf 51132995510293) (lf 3326221)) (node (node (lf 1204243) (lf 963880283097710638) (lf 1204243) (lf 1204243)) (node (lf 31339772796967) (lf 1108019656671526944) (lf 31339772796967) (lf 31339772796967)) (lf 1728715) (lf 3227975)) (node (node (lf 18143619768329) (lf 1130537656955863062) (lf 18143619768329) (lf 18143619768329)) (node (lf 9224227824150015983770) (lf 1153055660864077932) (lf 9224227824150015983770) (lf 9224227824150015983770)) (lf 16577781959) (lf 3473791)) (node (node (lf 53328528777241) (lf 1130538762238869612) (lf 53328528777241) (lf 53328528777241)) (lf 972888033719779464) (lf 7986667575) (lf 6420178589958019465240)))) (node (node (node (node (lf 1335443) (lf 13423018008) (lf 1335443) (lf 1335443)) (node (lf 8412526040113556504708) (lf 972852292208558088) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 100344827939107644646129676) (lf 2072701)) (node (node (lf 7453250302387237781643) (lf 11678318638) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 16040583343) (lf 1107967979624333334) (lf 16040583343) (lf 16040583343)) (lf 122610110881991) (lf 3244321)) (node (node (lf 86321931657363) (lf 14362935382) (lf 86321931657363) (lf 86321931657363)) (node (lf 135802505322647) (lf 9076861025044543668262) (lf 135802505322647) (lf 135802505322647)) (lf 16980353181) (lf 3408215)) (node (node (lf 119307280507017) (lf 1130522264866586662) (lf 119307280507017) (lf 119307280507017)) (lf 516127) (lf 139104127639725) (lf 86867056287774))) (node (node (node (lf 10000375941) (lf 810740302372831260) (lf 10000375941) (lf 10000375941)) (node (lf 101716168335525) (lf 1108016359344619528) (lf 101716168335525) (lf 101716168335525)) (lf 5436399631) (lf 3129406)) (node (node (lf 13758603405) (lf 138551888248956) (lf 13758603405) (lf 13758603405)) (node (lf 31339638464533) (lf 130853024088096) (lf 31339638464533) (lf 31339638464533)) (lf 6510288981) (lf 3506477)) (node (node (lf 47832447000599) (lf 1130494775062216712) (lf 47832447000599) (lf 47832447000599)) (node (lf 101716973658265) (lf 9076897063737167347768) (lf 101716973658265) (lf 101716973658265)) (lf 1153045214564942032) (lf 3309923)) (node (node (lf 1269907) (lf 1130522266879852612) (lf 1269907) (lf 1269907)) (lf 125907840344261) (lf 131407344877742) (lf 12214362166))) (node (node (node (lf 9597689991) (lf 100066027552796) (lf 9597689991) (lf 9597689991)) (node (lf 8633859947400709554314) (lf 130851413426190) (lf 8633859947400709554314) (lf 8633859947400709554314)) (lf 5839167571) (lf 3514795)) (node (node (lf 96217938911371) (lf 1135001672419541036) (lf 96217938911371) (lf 96217938911371)) (node (lf 134702591025317) (lf 1107999865461932064) (lf 134702591025317) (lf 134702591025317)) (lf 761883) (lf 3506491)) (node (node (lf 100615985488007) (lf 130852286742542) (lf 100615985488007) (lf 100615985488007)) (node (lf 1548459) (lf 1153055658985029712) (lf 1548459) (lf 1548459)) (lf 1990851) (lf 3219847)) (node (node (lf 10551816850933027127318) (lf 1130537660848177232) (lf 10551816850933027127318) (lf 10551816850933027127318)) (lf 119310502125765) (lf 139104664461493) (lf 16912769148))) (node (node (node (lf 145137145552900) (lf 95668115193886) (lf 145137145552900) (lf 145137145552900)) (node (lf 12684992653) (lf 140747420729364) (lf 12684992653) (lf 12684992653)) (lf 102762974726248130400632852) (lf 3391763)) (node (node (lf 82814444134824463330082835) (lf 13423247412) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 30239992635415) (lf 7674674287159932289060) (lf 30239992635415) (lf 30239992635415)) (lf 1810525) (lf 3375437)) (node (node (lf 48929945346057) (lf 138004547862560) (lf 48929945346057) (lf 48929945346057)) (lf 8389107765) (lf 1925227) (lf 10939990040)) (node (node (lf 303139) (lf 17181818907) (lf 303139) (lf 303139)) (lf 630859) (lf 1112522164304265398) (lf 711652309645639704))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 109962438311960) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1466531) (lf 1071933686255026184) (lf 1466531) (lf 1466531)) (lf 44535388921925) (lf 974937)) (node (node (lf 13490004101) (lf 13423067166) (lf 13490004101) (lf 13490004101)) (node (lf 1433647) (lf 1153022669609173012) (lf 1433647) (lf 1433647)) (lf 48934106488855) (lf 3424537)) (node (node (lf 14161207443) (lf 138550545711156) (lf 14161207443) (lf 14161207443)) (node (lf 101717107957927) (lf 8707800041680603316260) (lf 101717107957927) (lf 101717107957927)) (lf 6241820749) (lf 3539277)) (node (node (lf 48929945329673) (lf 135250333057056) (lf 48929945329673) (lf 48929945329673)) (lf 12685058205) (lf 16040943787) (lf 10940022812))) (node (node (node (lf 2483101701) (lf 138548666662936) (lf 2483101701) (lf 2483101701)) (node (lf 10846928735012479320070) (lf 1071946880394756104) (lf 10846928735012479320070) (lf 10846928735012479320070)) (lf 114912724033677) (lf 14020088509751603462204)) (node (node (lf 9887797121270128132100) (lf 109963377967158) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 1417385) (lf 1071957876450721814) (lf 1417385) (lf 1417385)) (lf 122609976533143) (lf 3260709)) (node (node (lf 99516071190661) (lf 123158993305676) (lf 99516071190661) (lf 99516071190661)) (node (lf 9076626847213796245654) (lf 1071971072872153144) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 53332287299617) (lf 3440987)) (node (node (lf 119309428007049) (lf 1130511270958104632) (lf 119309428007049) (lf 119309428007049)) (lf 565315) (lf 1135037413930598604) (lf 13423370408))) (node (node (node (lf 13221798021) (lf 6715389547731715719196) (lf 13221798021) (lf 13221798021)) (node (lf 11342749833) (lf 1062926485121400844) (lf 11342749833) (lf 11342749833)) (lf 183623408467982) (lf 17249042656)) (node (node (lf 7527046286980775231620) (lf 98967589650476) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 93091568025198314593337380) (lf 1107986671322202144) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 123709622509721) (lf 3522863)) (node (node (lf 87421443301523) (lf 130852286693384) (lf 87421443301523) (lf 87421443301523)) (node (lf 101716906541208) (lf 1071975471724036164) (lf 101716906541208) (lf 101716906541208)) (lf 1925349) (lf 3375473)) (node (node (lf 85835946946058649289785356) (lf 1130517868967493702) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (lf 1026930679425286276) (lf 16577896691) (lf 13690830915))) (node (node (node (lf 11208351879) (lf 10469670940) (lf 11208351879) (lf 11208351879)) (node (lf 59926403915789) (lf 1071964472983715854) (lf 59926403915789) (lf 59926403915789)) (lf 1089988771729391762) (lf 3227913)) (node (node (lf 14026924169) (lf 13423198254) (lf 14026924169) (lf 14026924169)) (node (lf 6936804533563976614036) (lf 140751984590880) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 1810635) (lf 3195205)) (node (node (lf 7896026202252887867526) (lf 1130533258775068692) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1564827) (lf 140753462034520) (lf 1564827) (lf 1564827)) (lf 15906676901) (lf 3473789)) (node (node (lf 999886538786652302) (lf 1130538760896692312) (lf 999886538786652302) (lf 999886538786652302)) (lf 119311039013061) (lf 138554908639412) (lf 117653516222531)))) (node (node (node (node (lf 1335429) (lf 95667712540696) (lf 1335429) (lf 1335429)) (node (lf 1315079680977813508) (lf 1071938084301602824) (lf 1315079680977813508) (lf 1315079680977813508)) (lf 44535388872717) (lf 958521)) (node (node (lf 7379454317793297612932) (lf 123155906297886) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 1360121175480811534) (lf 1071986463619252244) (lf 1360121175480811534) (lf 1360121175480811534)) (lf 12618104419557713788998) (lf 3473693)) (node (node (lf 29139004497941) (lf 117659958689846) (lf 29139004497941) (lf 29139004497941)) (node (lf 105015777091735) (lf 1153035864822644772) (lf 105015777091735) (lf 105015777091735)) (lf 6241755165) (lf 3490127)) (node (node (lf 48932092911641) (lf 936838887815544859) (lf 48932092911641) (lf 48932092911641)) (lf 16980091037) (lf 8389501035) (lf 963856087936163868))) (node (node (node (lf 4630618117) (lf 7896125281440327368728) (lf 4630618117) (lf 4630618117)) (node (lf 127005875364007) (lf 9076626821371245559816) (lf 127005875364007) (lf 127005875364007)) (lf 8117504253868195217548) (lf 139104664527037)) (node (node (lf 11610988683) (lf 14362673238) (lf 11610988683) (lf 11610988683)) (node (lf 7717953587) (lf 9076861016248450646038) (lf 7717953587) (lf 7717953587)) (lf 1777753) (lf 3211559)) (node (node (lf 810731505810817156) (lf 16912449620) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 31339772813337) (lf 9002983986652628320312) (lf 31339772813337) (lf 31339772813337)) (lf 1585320401323032608) (lf 3318163)) (node (node (lf 972878684850667656) (lf 1130533261190987832) (lf 972878684850667656) (lf 972878684850667656)) (lf 1614019) (lf 9298226494919463764140) (lf 11543273516))) (node (node (node (lf 2617319431) (lf 7895981168451274506268) (lf 2617319431) (lf 2617319431)) (node (lf 3020251147) (lf 7674584201973245181964) (lf 3020251147) (lf 3020251147)) (lf 794705) (lf 3187075)) (node (node (lf 3154370575) (lf 11543412780) (lf 3154370575) (lf 3154370575)) (node (lf 134702591025331) (lf 130855037599776) (lf 134702591025331) (lf 134702591025331)) (lf 1008925627905540248) (lf 3522869)) (node (node (lf 100615985504407) (lf 1130538755527983112) (lf 100615985504407) (lf 100615985504407)) (node (lf 499739) (lf 1153040265150922822) (lf 499739) (lf 499739)) (lf 1925351) (lf 3359091)) (node (node (lf 846763051944411276) (lf 1130537660177088582) (lf 846763051944411276) (lf 846763051944411276)) (lf 118210990497927) (lf 2007157) (lf 1597524))) (node (node (node (lf 13356032135) (lf 1135017067730141212) (lf 13356032135) (lf 13356032135)) (node (lf 11068532865973856010252) (lf 1108016359747272718) (lf 11068532865973856010252) (lf 11068532865973856010252)) (lf 64327403610181) (lf 3195149)) (node (node (lf 1712269) (lf 123156980039726) (lf 1712269) (lf 1712269)) (node (lf 9002857884217955877012) (lf 134156391448608) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 1827019) (lf 3342661)) (node (node (lf 18143619768341) (lf 1130504671606538262) (lf 18143619768341) (lf 18143619768341)) (node (lf 1400987) (lf 1108016366055506028) (lf 1400987) (lf 1400987)) (lf 16577847527) (lf 3383707)) (node (node (lf 18144022470681) (lf 1130537662727225452) (lf 18144022470681) (lf 18144022470681)) (lf 972891882211819716) (lf 974935) (lf 900805697581842456)))) (node (node (node (node (lf 1597575) (lf 900818891721572376) (lf 1597575) (lf 1597575)) (node (lf 6641602578041397330052) (lf 7674521149379438624776) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 100344827939109294114947140) (lf 2072827)) (node (node (lf 11476770955) (lf 9298077834343338311710) (lf 11476770955) (lf 11476770955)) (node (lf 12819226791) (lf 828744798566613014) (lf 12819226791) (lf 12819226791)) (lf 12618104419007622332438) (lf 3473695)) (node (node (lf 46732801187861) (lf 963880283634581558) (lf 46732801187861) (lf 46732801187861)) (node (lf 135802102669463) (lf 1071957877524463654) (lf 135802102669463) (lf 135802102669463)) (lf 15101304989) (lf 3424597)) (node (node (lf 101715094462613) (lf 1130504672680280102) (lf 101715094462613) (lf 101715094462613)) (lf 516151) (lf 7315497005) (lf 10603749406))) (node (node (node (lf 10000343173) (lf 7526983236581629083676) (lf 10000343173) (lf 10000343173)) (node (lf 8486322021408760414342) (lf 1071986462813945864) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 8707854109071898083468) (lf 3129462)) (node (node (lf 11610988677) (lf 13423149140) (lf 11610988677) (lf 11610988677)) (node (lf 1482805) (lf 130852889853984) (lf 1482805) (lf 1482805)) (lf 6510288983) (lf 3375405)) (node (node (lf 47830433718291) (lf 1135019264605585484) (lf 47830433718291) (lf 47830433718291)) (node (lf 101717107974313) (lf 1153051259327840312) (lf 101717107974313) (lf 101717107974313)) (lf 141302345474265) (lf 3514795)) (node (node (lf 221203) (lf 140754334187576) (lf 221203) (lf 221203)) (lf 1613893) (lf 131407344877742) (lf 12080930868))) (node (node (node (lf 2617434119) (lf 7527055294175667142684) (lf 2617434119) (lf 2617434119)) (node (lf 15772000427) (lf 9076861010750892507148) (lf 15772000427) (lf 15772000427)) (lf 15101206733) (lf 3350935)) (node (node (lf 10671480967) (lf 7896125292435443646508) (lf 10671480967) (lf 10671480967)) (node (lf 103916265447573) (lf 1107994367903711264) (lf 103916265447573) (lf 103916265447573)) (lf 123159866572952) (lf 3506487)) (node (node (lf 118209782161559) (lf 1130517865075179532) (lf 118209782161559) (lf 118209782161559)) (node (lf 11584834534455200006170) (lf 9076861048134287851600) (lf 11584834534455200006170) (lf 11584834534455200006170)) (lf 1990891) (lf 3424633)) (node (node (lf 8117414155484147122316) (lf 1130533262801600592) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 8486466154191170060422) (lf 7852433461) (lf 15033720928))) (node (node (node (lf 145136138895364) (lf 11275583518) (lf 145136138895364) (lf 145136138895364)) (node (lf 12684992677) (lf 972858889278324756) (lf 12684992677) (lf 12684992677)) (lf 64327135043605) (lf 3162383)) (node (node (lf 1543675923) (lf 7896125293534955274286) (lf 1543675923) (lf 1543675923)) (node (lf 31339772698647) (lf 140753863868448) (lf 31339772698647) (lf 31339772698647)) (lf 2056403) (lf 3260743)) (node (node (lf 31338296188951) (lf 1130538756467507222) (lf 31338296188951) (lf 31338296188951)) (node (lf 1548349) (lf 1108019664724607092) (lf 1548349) (lf 1548349)) (lf 16577781927) (lf 3506559)) (node (node (lf 1297054836638056472) (lf 138005085798516) (lf 1297054836638056472) (lf 1297054836638056472)) (lf 972891882211819656) (lf 135805928259798) (lf 6641539518842936737816)))) (node (node (node (node (lf 7158066364012550996100) (lf 112160387203096) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1368103) (lf 130851010773000) (lf 1368103) (lf 1368103)) (lf 114912724082885) (lf 1711436585663037532)) (node (node (lf 1155085) (lf 12080971828) (lf 1155085) (lf 1155085)) (node (lf 16040452239) (lf 7674584207470803320854) (lf 16040452239) (lf 16040452239)) (lf 122610110881943) (lf 3277089)) (node (node (lf 99516071190675) (lf 15034024032) (lf 99516071190675) (lf 99516071190675)) (node (lf 135801968320663) (lf 1108016361357885478) (lf 135801968320663) (lf 135801968320663)) (lf 15101321431) (lf 3424599)) (node (node (lf 119309428007063) (lf 1130533259983028262) (lf 119309428007063) (lf 119309428007063)) (lf 12819292335) (lf 130307900154029) (lf 1376419))) (node (node (node (lf 11074117765) (lf 11275567132) (lf 11074117765) (lf 11074117765)) (node (lf 12416524455) (lf 140753461379080) (lf 12416524455) (lf 12416524455)) (lf 5033746447) (lf 25636552766)) (node (node (lf 13758734477) (lf 112161461010508) (lf 13758734477) (lf 13758734477)) (node (lf 64325255864357) (lf 1107976775717404704) (lf 64325255864357) (lf 64325255864357)) (lf 53332287332377) (lf 3359023)) (node (node (lf 47832447049751) (lf 1130504670667014152) (lf 47832447049751) (lf 47832447049751)) (node (lf 101717040857256) (lf 1153056756886061112) (lf 101717040857256) (lf 101717040857256)) (lf 1153045214564909264) (lf 3359083)) (node (node (lf 1269899) (lf 1130533261996294212) (lf 1269899) (lf 1269899)) (lf 112713432342661) (lf 893009) (lf 1638435))) (node (node (node (lf 10134560903) (lf 7527091322972686172188) (lf 10134560903) (lf 10134560903)) (node (lf 1417261) (lf 1107963581577822222) (lf 1417261) (lf 1417261)) (lf 7718232147) (lf 3547567)) (node (node (lf 96217938911367) (lf 9298167914032467279916) (lf 96217938911367) (lf 96217938911367)) (node (lf 134702591025301) (lf 140751447654432) (lf 134702591025301) (lf 134702591025301)) (lf 680011) (lf 3522875)) (node (node (lf 118208171532423) (lf 1130494775867523092) (lf 118208171532423) (lf 118208171532423)) (node (lf 1548443) (lf 9003074076237361938520) (lf 1548443) (lf 1548443)) (lf 1990819) (lf 3375485)) (node (node (lf 10551816850933027127310) (lf 1130538760359821392) (lf 10551816850933027127310) (lf 10551816850933027127310)) (lf 110514274869385) (lf 138554908754148) (lf 16912449603))) (node (node (node (lf 10268778631) (lf 98966650126366) (lf 10268778631) (lf 10268778631)) (node (lf 15906349229) (lf 7674584206371291693076) (lf 15906349229) (lf 15906349229)) (lf 102762974726248130400518164) (lf 3277077)) (node (node (lf 10134659219) (lf 112162266251316) (lf 10134659219) (lf 10134659219)) (node (lf 65424633258023) (lf 7674728330355460833316) (lf 65424633258023) (lf 65424633258023)) (lf 6510321749) (lf 3391821)) (node (node (lf 18143619751945) (lf 15972171803) (lf 18143619751945) (lf 18143619751945)) (lf 4094009373) (lf 1630362445917274154) (lf 10201096216)) (node (node (lf 319523) (lf 17181925614) (lf 319523) (lf 319523)) (lf 15772262603) (lf 135805122822326) (lf 7895918115857467949080))))))
set_option maxRecDepth 524288 in
private def p21043 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1be265ac079004a29fa659c3a905e60c5c64d8a9f0d6a121c37086fb0799328e6518b0e98470a4c13a809b04b909fe13f8c228c5f169c2d5862f184532c61018236995f0b7c2f24cad85be01f653f807b82fe2ad2000c07b000201f2655c315046d32a61d380290775300e0cb8c02994f320c2d34ca58b8e328e31485de9943096c1ba4c4198821b9a640c0291901327e0ed8ab4993b2c2c2e385f6993707fc1124c99875232441e64c97894a17ea624c1ff02f60bdc624807a992b062c55a4c93977e2c2261fcc3f0799324624085fa802f002400b8b948b7b05f403c866b0e5e1acc2de8b0884e709f41398374991f2f6c3794c8d85be04ba645c72f0d65050e0b681a703422c1453f848701ee050a644c1ff074e2c242de86af0d6a1d74370873b0dce1bec1dc83cd18de16442408b0d0a8615bc2e185f68b7b07fc1128c7504460bcc58682870ade2efc24fc5570b79126e24f849b09f5321e0ff8542990b16a4641c5570bbd32061d3846f07752fd60378bf498ff11c41dd4c7d874e01642468c7b98de31c40a24c378ad230da63cc3af172900160268145000a01e263bc175156931d61818a7698e7184c3068afd05be2c2a0a1c3a9079a050c638c2f10ded31be24683cc98db1cbc3354c6b833a017c04743298aea018c1eb4327864e0d8c1944c4780a6076c0a14c2180a602440034bd983fa308253bc1ff14ed2b0e0ff8223188e01e253bc05704490f461d883d085e31d1434242ed85e20d6c17645e78a3e14ea2f1c06f17b116c60b48a75030e2b0a0b4c185032229da0b2c169002605922a4c5e70a92178a2d6c5b10a8e16b235dc74d0d7531a62ea85d7125d319e321853e98cb15b410e435f8b0216d20f5c35f06b214840f54c638a2a190a630c39f06412eb607f81628d732eb435c420d83fa00b4133820c98bf03fc09745ff8c2e19122fdc5fb0aa217fa5d6c7630ee11de60dd8bad09f515061d78513079114fe2a084e30a7d1b7e3bc83570dc61b7a36ac7730eb21b5262ec3af0ad20f2262dc5f90bee0c7c2554c59862e12aa0eac1b903a9315e290853a98ab081412a801e987f30fc03d42f985f208925b4c2870b6d2cf614c85730b6d0a7614e85b496632cf4307860d16612cf659e861316d1314e2b885b298a30ea402d83cc989f0a7c2dc4c4d85620dd2625c045025531261128c478b76198a622c2430ae6018411a4c4380ee1a8e3518c418eba199261fc6f10eb6198a3b6c76d0ede1c4a61ec5d312d130ee23c8c398eca1c5e3ac8716986f0ebc1f5803b078d172e2b086190b9613ea61ac3a903fe1ab437882250be60f32619c0070d421d6c3264c318eca1d5e30a86598cb21d5a617c5030c3d30b63ad86f08caf195c3774c2b83fa0832538c17f02ea062c5384c2986fa18822e4c6190b91309e3148642984b0e9c1dc46a58ce21a92611c27506e917262e484fa98430af4018820e983f03fc0954c1d87fa140420c4b9787422e5a60dc1b5072a04e40ee4c19836a0e6406781de982f17bc31b4c158702166431241e9837607a2319c5190c65304e2278b5a8267185c31886330b8e158c2b0412d825a00340994c11808a0f0a329c0070ca3194c32843d980da0f62607c52f181b18f4605cb7d0e611a1e3ac868687b30ec4254857507b12ff61d88bfc981315d42e383170bf9301e1588322980b01140974c0381fe059a214c56508520f221e2c56d008e0f12600c75d0d452ffe2e385fc97fb128c1f083d6820304041ba4bfb894217f2355c6570d550a5e00f809d837e0272148c29705220dd25fcc3b107a50f561d883d497eb0ec45fa4bef803205aa34acbef0d292e3632d8696888b111431e870d971a1c325fbc5810b652fd62bc83d497e715dc11b4239840608e25f8c4530a751c263848bef8ede1cc25f6c5570bc12fae1d883d897d32f4c2974be7876215e41ec46718ea219c25f2c67f02352f8e3b7870897c31bac5efc7450cfd1b3e289842e8cbf197c3674bdd8c2e18ca5edc75d0dcd2f662bc82368e371dbc38d4bd78d161cca32dc65b0e192f563b186b897a71d8439947218e6e1c825e8c6590e3d1b5e39087370dad2f360dc8bcc979f1bb439786a8818b146c0624bcd8a3a2f2e1c781d4979317541be8622978f16042d44bc5977a17025e1c5510aae16ca5e0c65d0ed12efe2b785f8977b1db43b7874697232e443af46618cc21db431e474b8cb61d2a5d2c37f17492eee31d8bb996fa1d7a5dbc7710ec22ebe1bd8bae976b0cac1b582a0976708141038374976319843688304975f14442ea86228d171d8c3454bad820e07a2365c7630d952eae1d983b509f52ea6259845d08f92e9e22e8492974b14442ca862484a70ac4129838506e92e8e0d9851103912e861c3812503a52e7e0ea81d1070e04ba5cec2ab06092e6e19d81ae973314443114b978376053c0f44b958ad20f1a5c9c6a10b771d6c35645b98b72153c2dd46c78cbe1b1a5c8c6610eda1ce25c7c5f10c711ce62f886368c9f193c39c8542971b1d343ba40838676020c0a981ae971718f45c4c28f0eea1b0e3a686c28d7f1dbc35f4b8781fe007a5c2c1bb03d51d262e086250e921d863b1876097071dbc34a4b81836a0e7431e81df16ff1ddc34cc7370d312df63b7876c8d23136c22140c5837203141c581d48cbb19743484b7b889e14ba0e9c1b903a5) (ReplayFast.packedGroup 6 0x11dc5f08cb88c5701ec20a80eb149d170e2b785f68afb01ec61b8aff006632dc58685c700f630dc57f8c89160e158c65143bb80f62c140d38a7f0752017c34285c915fe00cc2be8b0b0c0611dc58683bb062e1294375834302ce1d1415b80f517c915f653f807b160a1a142e48aff00660ea431583cd0de61d7403d85c915fe0ea437383b90d5a0c3c18480eb149e2c3c20a857d0b862c1a356c07b034e0d12315c4810c5601ec5828685034e331c401457d80f6264c4c8873b0dce321c1dc857d080a03ac5278415160e18be2b1862e8d0b092403d45c38ac618a42e185de8c570bcc2f98cc08b9300ec1f58c6a88eb089403d8061048616f458685c900f608940d3824300c216f45868a7f1606180c5858c3715fe0c7c54f80f718fa0bcc1a2431f80f6090c0308203046f0c4c11b4225844a1232160c613160908962578afd14fe2c0c03d898f0c562a7c0ce82c115fe0c7c57d81ff0c122c3423a822505e6325a23ac03307521abc35a875d0dc21b9c37d83b907760f3423a846d07fa138438f8492863f01ec3158a9f00be2bf43348ce504060c7c5f94669848201ea160c07b186e0fac160462b95fa29fc581807b01ee1a14586862b15f6018433485fd8aee17f2342c3a918f517f610185fc8cd329fc57e8b0300f618ac1208afa8c5701ec65b860f161a2c2c61b8aff006632245838ca5161d17263038b04846f08dc2b98b088b7b080c65545918ec61c5203dca250d0a2bec027868515f618ac2c885c900f62c1451284810c0e18345868b0b09522a7c3348a7f19d22bfc01485bc8d0b18ac2c8807b160a08fc67e46698b8e19a41798c928cd70e9c63f462b8b221724240807b160a289458183a900a20f3437986f10eba1d6c37386630c1a2c2c67c8a7f0c0e2c346748aff005201e426083ba8bdb08fc67845c98b2201ec5828a250c0e18345868b0b0b8e172454f8317192517263038b0d0c1a2c2c2e48afb009e05f42f68cf900f229fc0148ce915fd17b62e48afb0cda19ac370872f0df61acc53b82f317fe15d458185e3875233da2e4c577062a2ffa2c8c07b091b33d458241078b9213ec083846685f30064098407d80de2f9a03dca2500f6120417c84a1161a128c54f860915fa264c4c88603161e2c2c03e8afb18ea0c0c35686b10eb61d14331868518ee001203ec20300de15e411f85e3046a0c1c14882d90c56152203dc2f9144a123403d804f19e608fc57d407b8b2230d454f848d144a264403e8b0d0c062c3c585807b033e03fc16f84d1025e04b42a48537007a2f2a03ec59105f230d454f806d091a289418b807d1a09164617c8c35153e01b4246819f144a19943358c230eba1cbc57d873b0dce1acc0ff822505e6300c0b38a7f001a009464e8b0d076217b43018b0f1616164457f83dd172916461d383b90a8610142be8591160e158c6704c9d80da300c53f857519be2ffc1ee8b0b15fe325623b8c3f874e0eea61aca25186a31dc6824c358cd61cbc3598c2315f631d46758a769847123417c820300de15e411f85fd999e08d2246cafd05f21824586857519390be65128b0300a20be41d4848d09020f34378875b0cc617f437c872f0d66308c2528d05161a180c5858c4915f607fc11282f3195a0d02611ca9f144a2c0c246848118ee30d22c2c585184530d61d48a2500a230fa2fec16d034a32d2246cb0305f2123454f819f0bfa2c3451280510c062c2c6248afb186a1d6c3318d05156a05fc53f82df01fe134c60283f2989308fc404c313068912362fe8b0d16060be45128051075232dc637848d15f61bc411f875b0cc631dc03c8809004a069453f45fd96060be42fe83170bf501f6601807c8bfb2c0c17c8cd115f62a7c5128c77153e3414335872f0d66339c53b42f995fa33fc57d8c49153e0be42528ce485f333fc57d8afd144a014464a866b0bfa1cbc58686b305f1325657e8a25192a34160008a248bfb07fc335872f0d66089417985fd0ade2c22624ca2500a2312267fcafd19ca0ea4512805119fe12041e686f10eb6198c57e84a51a062a7a67fcafd19ca33fc57e4d0382f60002680c31f0bfb183c2fe85c7161533fe2bb8c9d8c1e3272652c563194919a60268cf90cd205ca678c20319e133f610185e3062a33ee3038b0c99f300940c3807899ef121c1e64cf58c262bf2679c04f19e6080c57d471f8e3e1d643934cf3809e013457d8a9f19e30c4c2f14cef80d22faa676c317192d33ae6738b0c99d3171c657c569195d339e17985fa995715dc6554ce387520f342408ce299cb18245864ce38c1e18245858b0d0b8e15dc2fb407b94fe009403d807899c318a42d3417381ee05cc0a24cd58342335266fc3b100da12a41eb4cdd81ca298a33bc75b0ced336e04880d099b300640704cd78346335601b808e99a71dbc36c83568cd31a143a28668993f03dc0b984710066046a0a1cc9f028516de14a85870b6d334618a85fa98f7123417d8c7a999f0a645844ccd85ee326a665c5c70bf1332610185e2858329fc57e8b0b05da0b0440b4cc7862e17bc5864cc582f22ad2661ca7f02de2ad2660c5fb161932fe53f8a4f13222ad40e187ef03a2145c26b43c7875e0f1a43cc1db10f132f63ad868099770b5c1a342f983fe0be25f0cbe1077532e615b82d705b229fc585847701ee046a65bc3a9060631bc64d8c8b9916)) (q (ReplayFast.packedGroup 6 0xd740ea47238612059a38fc05719991c562b88bea8e1f00bc36c4705827a0f32381c4ef0a791bfe15981088df3323c1e646f589de14ea379c24100c21a7a378c2f70112229a14bc1e709da0a5a376c52103cd1bae04886528dcf018c5fc429783ca079c1b1836509de042414b46e388020272370c39f17691b7625b84c310550c462b883108db7322c21446d9881e3092368c0ad003d1b365e185c28d9314845c246b58a2e0e1c0ea46ad8a2e074234fc2990ae608d234ec5790621041e5d581068d2715dc62d4685809e2b0a340c1b9173d111622784448cff0694646467d80b632da0b4c18b02d119ee2258c1c839306cc0e441df836a077a105c1fd0415083e0fe820e839706cc0e541cd836607320e3c1b3038d07860da81e083bb06d40ee422183fe08821e6c3a90799088e0ff82228ceb1b8c349448d8e6e1232337c7370e6919b639b870e8cd31cdc38246578dc219b2003c72f000d195639786f88b7b1d342de46518e9a1c0a326c7590d9916de3b185b688eb1d8c23a43578ec60d5a07ec76301f918d63b186fe8b8b1dbc2e2457f8ede15fa2bec76f0af918ce3b786d08c631d1434f462b8ea21a722e3c75d0cdd17163a785c48aff1cfc2bf45bd8e8615fa2dbc7410afd150e39e854289c31cb4270458b8e4e13822c2c72909c115f639184e0891b1cac27044758e4a13821abc6db06ad03f633e80fc800f195400344718c52158c64244678a2e315a214c05b1935100e1008c6487af185c31943d5875e30421e9c3af08510f260368bfc821306f4084425d840a097211ac203046908ce1018232878b0ecc20141cf8372073a0e8c1b903a1075e0dc81d6843b080410e421b8402086a10cc201043108c6101823087870ebc1e143c1875e0f221dcc61b0b150ca630b863086230ec41eb430b876a119a10bc201042d079e0dd81e683db06ec0f641e583760792183c6170c690c061c18b9885830ebc1e04143840a1612049c3af078901ee03d82c11606050c02d8afb01260c04183880915f90c1e04982c11606050c02d830715f50c061608b030286016c3348afa80f70b04581814300b62bec049807b03360c1c57e42d3828e007a160c07b0126017c1d882c1160a0f9425183d2858f034c00f42c18126184c303860d15fa2c3458584a91811089e1698374823303fc646409380f6024c0308a9f044e0164581857907aa046457e807b153e089c02c8b0307ca0b02113c1190621050608581ac8233089c03d8119160a024c0308a9f00b20504581422780f60464582809300c2050c0a0c57907ca0f5208cc07b012616f467d40cb87be0f52049ca9f15f60ee423a8b05198a2a7c57d83b9012629fc2be847506162c12049c057028601ec24683df15fe0e9c23a8b05065a07fc4c780f708e20ca401986ed0dca1bac397875b0e8a1acc32686810cfe001c64f81190b6e298c04982c7044e032c0a042c786f60bf418083570db21dbc364860d058d16de072807a8afb01ec045848c848713841ab82430e55123602b814308ea2c1403d806307aa15d467d447580f6015c0a1806307ca11d403d824919aa330a23ac07b19ba01ec02b8143046e2c3418181ff00f6069c0a183e500c6092466a808f01d629fc010803b156a293c07b8aff03b60e9c0a08c210ca21a0a1dccafd05822a7c57d8afd00ae050c03d823719c90c46188848c865300cc3354311953e01ec0a1806307ca0c440d3824919ae03ac53f8ab502de32fa18fc063062f15c41ea431180f6050c11b8b0d0c122bf211bc3e5076212841944143846e050c0b6831115fa0c7c5828607161a0c5c23a431f86222bf411b814302da2c0c1d4807b132626442be8a7f0492172457f803319da2c343018b0f16160d141a3830f06120b641ba80eb01ca2ad45278a631612070c04882950552309c12f8b07014618ac33a865707710c4611b8b030c262c14183831f15f50c1e3098307160908de0a18a9f1986050c0b6830b046e2c12185c07b0c2631cc2e38afc846f01ec54f814302da2c0c4c98991046e2bec18f8afd049232dc5868cbb068a0d1c158831106ea2c242b785b6846f01ec54f8143040608dc37a875101d6039433d8ab5149e298c0bb809103b62bf40688287188a2c2211bcb0319c608dc57e4253873e094a121c7370db908de03d85bd161a090c030820316060ea46378237153d050e581807b02860c2c58286130c0e2bf458681a10b7a2bec65984748b7b018412185bc8617050c03d81a316060c2c57d831f15fa15f454f8cb7161a09241a28311153e01ec4c880e514c62ad40f281db0fe517f637086b48b8f09241a3457d80f6068c01b805f01fe32345858603161a0c5c2528c02863f0ea4307860916162c342e3857d153e333435a86e10df60f34240831e8afb129418fc5c316110c2e03d8143034600dc581806106162a7c18f8afd048616f466b8b0d07d6180c57f8b0b05be0d0c09782f301ea31f218fc07b00c2182458682410bf90c2e18f8afd060f18245868577094a3402112c30706e9050e581807b14fe08941858607161a15f423a819b153e050c66e457d87520bcc18b8a9f090e05cc63883cc88eb01ec12483448777070c052430b844a2c1423a8afb14fe2c0c1d483bb153e1a142be8b0b0c062c34585807b034e29fc1a2834706160bbc3568aff07d603ac65f46ad8066) (q (ReplayFast.packedGroup 6 0x1645084057857a28a402b8a14857b0134027805115450a7e0c282bd05171a8c000428980ca2e1a121c06519b205aa0fcc0270cca198c60085bb1856083c1118379049a07e2011c02316de0a7c3b141f9809e088c64d82ab072607161ab86c1051d03ee03483168057009467c8c410cd5008e0158a3914da012c0118b49005201dc33185bb0ede2c745b78223050e16e204bc5570bc9008e3b78b1d005628e4536804b13e2008c04b8b11004e01dc013804b0cca198c60085bb1856083c1118c9b05560de4144828b01f3334c35b826c812f025c02280f916c2008c52b8a6d0ada1e9c3f7842707bd03e607c802b14721cec00040f98cc616ec04b876f163a00ac51c8a6d00962dbc111828701f1008e04b804501f631e45b98741012e011407d8c7916e61dbc58e802b147229b4048804b16de0f1c1e185450a8e15b42028b1100461abc5b48222804700ac51c80230b8e300405283ff041e070459a82b7034a04b207dca6d01f62d841f383dd07bd03ee3b78b1d005628e453687590cc616ec0258223050e025c5b780f98c262cd43068b73195e154424f40cd808a0f1a051c03f0431025e0668b35005628e4536804b152200940c280730cca30045ec8b11012e2d24023856d01f62d5c21e81c516a1025e3b78b1d005628e40668b3515220094536804b030a01cc33185bb0446199c315809716ae03bc5758a570386033c0fb4097819a2cd40158a39152200943b78b1d14da012c0c280730cca2f6c61f847716e6198c2dd8c9b18022f645888737184a0e9c17a82f304460a2c14482870cce18ac5b789f513e61c3c051845114ae00fc04b8aeb043a03e40fc82e106ea07641d241c58c261fbc5b040fb8ada011c309874d16c103e66008bdb005628e40128809187e087423b82d116e5028e0158a39152200943b78b1d019a2cd4536804b030a01cc33285c703fe27c412f827914ae024405380a30ca6102420881c501f6090a066c2c30ede2c740158a3914da012c54880cd16c210dc33185bb19360bcc11182870cca3004196802513e203cc18880f8858700ac51c8a91004a1dbc58e80cd16c210dc3328c0114da012c33185bb04460a1c64d82f30b8e0cb44f88aeb01de295c04881c30146097c07cc2a9048a2c4410782b9056e04d40d58340819b12bc3b78b1d005628e4196802503fe29b402580770cca198c5ed8c010b7632f41118c9b05120a2c17980cd16a20c9c5ab80f905fa15fc5a483dd065a0b0c2e282b7058a0cfc1228b108b8b00ac51c8025041e1d0c58842c3895e00ac51c802513e22dcc30a85690ea60f1c669804716220b0c107457f874e30fc612847708da101c30a87530afe171432740f994da00ac51c802500961dbc58e80770cc616ec11181ff065a12bc64d828b019a2d445b78571155e01b42518bea819b009402580770cc630b433283a9079a033432980f701f603e418286d709250c9e5b7802b147215c41f083c907a22abc24080f702e20c9a404c737057a2c4239bc56d0ad61cdc5a44803808615ac172821a8fe701041e147ef87ba0f1a253c4a717d51e9e2b6804707811e8e01480788edf2dbc14c87638b722dba3aec5570a8e17923adc02300ed1d660118751809601da3a7c0ff05b604ba24ec56d09391d361f383c68e8b091416e821a893b0f9c24e47438ada127602383c68933127424c84fa8237046c10747418c1a2d8239fc04518f11cf616d821a87ff0afc10743b987fe0ee2353c6ef0cae01da08dc6a702351cee0c68aea8e6f32545b942d584ee0b5410b47358af208d2395c27106e91bce030808e857b00cc15e820e8de31c5c2c546ab85620e7c1924673817e10c231cc14b021118c602f819b011d149e276853a87771bbc355820e864f311c57542418ada086a0fdc6df0c7106562b682188057039453680f116ae2bac0758a5704822d840ca8a910306070c293843d16a20c9c01586730c6207ea015c195152203ac52b802b01ca29b40488aeb038603c45ab83bb014a2d24202803b07851b4e13c821884830394536824107ca0fb41efc6d316a10c4612f827918562c42120c195152203c40758b5715d6295c1208b350492069c403816f155e17245a48431081e22d2120c19515222bac0758a5703860604120824701122c443f782bd039e0e1c40b424195d60654548818101d6039453687a7100e1e8c03f8085033a0a5c43c8aae832b0f7c5a88063006e06545b081a307ca023c1248b3515d62dbc18884a3155e05dc12043df81ca1bc4536421f98020cc4107419581ca29b401b821f155e06541ef8b510de303c4369c43d16ad0f7e02f84af01e20c9c1ef808e843f2bac10f80f116ad0f7e124872a843f03945368179095e087c21e8b50843f0904224821f163a1bcc5b7421f80c6087c193c3df0da5087e10f8135006e335404786f11669090609a8241049202240468b1d064e2cd417b881a8d4f2f7c35346f1864e1bc2397c125070e146c0e9472d8d42083a369cb610da61cae3098b348da72d245ab824901d6295c218840f11550ae63328663180216ec1078c2b0446326c1bc82b9049a0e4c1ab86d3060910de0278cf8886310c42738436858f03fc1638bac8bc701642f147298a5a11d439946e985620b9a2c3c6e90e1d096e12d8560812f161c04b825c8e4f103461243bb8066024420783ba8e4b) (ReplayFast.packedGroup 6 0x14745f045a18a3a1bf2236c8171196168448c851b017a07445e681250a92205c48f80bd0a3607445e6892108da140c48d81230e0e06d42ca86250ebe1da43378a91156a2bec2248bfc95f710bc1fd844f0afa14a42348b449523191c5ba4a7f8ac62fb42d445a19196165c2d04a778ad60872383c38106f2248447e86278a3a30a22d0c5a11242205c5e6891b013e0ff448f84510a02106c31a87330c2314045b945a1923e232c1fe844b036a1684280875f0ece15f43288417123611a40a045a18a023052236c1251236176447e42c9870e31120a0c50113263052066c88714c60b2431388cb019a13f428989190a2a248448d859901420dfc53f875f0ece1da4328865d039a06d41fe857d08da1072066c8cb019a05041fe80a10a1e0dfc2cb844d08361c1c33a81cd02162c740d84141898e246c48e845d0a1e06d41ce8b06819b246422b8a9112420e7463d891d11960dfc53b853b16c213bc3b887730eee1a2c2c88bd10d3217bc0a080cd035a04d448d81e108ba1842066c91911960dfc0858afb039a027c219842f0b420332308c1db0926125c308843d164e1b345944141923a17bc1ce814115f7142c48d4aaf854a22a20a0c91d12361174259814103b6124a53bc457073a31ec48e81b5095e246c285845d0bde18ec3b887730d16164423a8bd107f629dc2498909026a2dbc48d850b0b9e175c47e838905620bac17483070216049c2b381cd078e027c2174a9188ae31ec48e88cb14fe2da43af4a7f8a220dfc54886228c4f221c0da8a6310c6145c53f88cb11fa0de45ab89211912246c2ec8b5f123a1174557862712322bec1fd848d0ed22e7a313c92111fa246c2ec83790c4e322c3b44aaf88ae246431383fd155d2d7e49088fd123617644658379036a131c63d844908ae16b448c862307fa16543b38769091a194420b84690a922d7a645c91b036a11741fe848c9913142448d4b5794fe23f428b81b5179a1bf405e810b123624640778c7b123a117428385d716ad2bee28b80bd15f61ab2643c4690af92bee0918afa978717bc5e14a7f8a2e2e82164ca7f059130a609286fc8593221c53182c91851321605e8bcc8e3317bc22e83fd0a0e19ac31d46fd871e074a164c8fd0a2a0cb4164891b0bae1bf463d891d09661b1e2f786c716191bf65e684491196197e04f80bd1232165c1fe85070cbd0b2646588630592112422b89190b2e143c05083fd0cbf106c58786fc859323f4465851518f6247448d8379065a142c08b85d70966117423e87190cbe0b2445482ab06762422614cc29067622a25a8cb51123530a64438a63185131fe05e81d09853232c47e8909124216542ea8c290ebe1d9c38d874b14ee319c22485c098fb14442084c7b8a3e131c29d4c778a062f2263ac66f18e7113c2944c7196222e92608c39d0bea3042637c067046131961268597014209b262dc24d188d2eae5d58764983b0e6460e4b89971218f2623c0cf051d311609281ce9883159c10c440987320ff406784088887033c1ffc28f07fe110a61ac50d18472c443124c218a1a18920fdc5f103f5307631e824d1713033c5c446598c2a196431d4c11827e18fc5bf81e09807300c1474c0980d608c2601c6990d892ffe27f8bfd897a14a25f9c56b0ace0c1a5b9c4bd16e52f9e280859708a21cea5f2c24d04d9189e2cc850d0c4d2f861c78bdc97bf143460a435186a20b225e5c10b08f52f16044833d03612f0e22e84b309252eee5be8a38976b19843af4bab8e2e11f2116c22d18c11dae3b58736973f0df42ec862297330c9c2494b978be218525cac38b0176073c08e81230622139c03f801f18aa039404e4b878bb20df428384bd0c461da43378b7388a214a25abc4b308fa2d5c3894b6f88fa042c58e81a896d32df45b0c39d14712d5e1fe857c96a30e742f78bbb0e6d050625981e108fa04d40a04b4980da06ba59ac4570a2614ea58ec08911512c1605b8b0496231d7c587cb7d161b0e7431e4b0b889a2c261ce8878960f17bc31d877107fa11d2582c0af003d2c0e15882ea95ff115c05f85a513e12bf6203847895f710cc575c42f156b15941e34aaf891a1da2551c2ab0bb228521efc5090c2a0f7c31146d58bea0c1436a863a953f0ff420b4a918ba6246a53fc33d115129de25784c7123a246c09f85f3174d27d61c589f4942b0df450a4a6d826206aa514c38b1451298e15388a894af19843a34a4f8cea1c6251cc5ef0c7528a628b8310902f205c4314a25819e078250ac2c90c9a1d94311421184220ba2508c0bb179927d605d81ce922f17bc2f8891693e70ff422149f18dea10ca4c9c769132319bc294498f8a122f2243ccbc50c7920ae431881d03de221a40dc521172d205e0f8891e901317d40fdc2ab03f5127e1d1849e87a315d41e8470d8e1a11023f7c3fd0ec5102620484428edf043c0e447638c7a1c34221474d8a12174c31147418ece194439dc3fd08351cde2e983008e232ee431146c78c2a196632c87728d8319a43bb466b891a1dda329c71708f1025e2b180970b5517162fa863a8aff0de428380a10aaf045c0e6449f81b61b221e1c41b07860732208c3970be22eec5e44409971a07821ffc6c70e210f7e32c87648787194434743278e421dda18bc3c509f50c4605d81d485fb010c10b42c38a2e075215ec06d17f1015e15e805700b6)))) (q (q (ReplayFast.packedGroup 6 0x351665182e89a8707c441f4c8d991a1fe40fa8834991b07cc64642c18aca0b02118c565046120ce01b8cc7011d1a56261883283bb1a540ee426f84de0772419c4b7097a20ca6a0c5690bbd34fe25b84bd125534f6159811f021112ae0a884c9095534ee2818501112d300e5d98c0306e932ae05e8caa83bf14bc34a81de9a6b130c69a4d39897a246a49bc5030a0213fc49b4d37896e223269ac4bd104133466888cd09a6723141c088f09a63004c00481309a5f2f9435cc6b91429136626c8bc8977328545dc8c2098c30aac63045e18ad61782201c403043a159c2164d2d8182048c0e7455786f6142c2ab40c38a36048c0614d2b976e2852671c09f179918862ca86208187030c0e845cb8aea172a65bc5ef16d93186126837906ad18862ea862092770e7465b8a3886471684583812e84530e7c114839d18c2338c19148df8ec21884134cbd506ae0aec13448d991b224ec2cb88de91b3164c46c4ca7871a329a694c38d06e9349e2b385a6860b0cbc18245b38aaa156c2d94d2586fa308236ac13d0da932c62888d249013117423d41ed874207b23b2c39310111d5e3b283350ead1b561cb86d4846b16f40a78235196134966928bae83930dec28581170391090602382409a4b1da432e87229a4713bc2174d218bde347e5be86369a3b00240954d1b873a077268cc39d03bd33a667489109a2f345c01c82e689b313642494d1785ce344410c4d158ace16a2650c61b194105760ae8159003d33fe67f88169a2717d42e284b508ba04f45cc40a39a22028c1734d1185ce15ac1754d0f80da059a662c2b119891cae126872a996f1ddc34c8cb69a1b2df450a4d0b87360a3a684c6610d11341e088876a83db148c0b081ec9a0b15d42fc4d018be61174259813f092508d611a832499ff0b7c2d0441b8836137c23e4cfd8c922f7267dc50b02220722116c15304592e3e1c98b8e8e0f04443834cf98aa615642d94ce38bd204d46714cf781922e02670c39d19c22c3267ac2b106410b361c182cc99e707a40328b8499e31d7c676cb7d0b8930e661c861e974713445b642358aee019c11a476b87062e8c33a876a99d70e6c51c4ce9866620925d3c4b5174d0b365d1830102160b324c6c5ff1319339e2dc8af28d7b0e1435e82e6835b0ce40d64ce586ca0a12671ccbd19c32dfc0ee4cdf840e300a66ec4fd17412f0630d825706e90b4e0a682d281bf14441c18bc10391037606f80dc87bf174c26083de97832f041804cd98d761a3a668c5df05d5333e0908129003d33365c18c1886df0dac1ae836f04b5037606e801e998f047c00f48d98b2a2362601c2b3003d1cae60c839918050b362e782ee84b72ecc12d837484bb0e14166872a846301041e0406180c208c204dc09b04b90ee612b83b8998b0e841ba46d3807e1b4a610c59318411af61b582848cd3106c33486bc99870e1c0e94cad873621e257fc51515fd28561cd863c8edf112c50a472386f61dba108c38504211b6601686d8836f041439140fd836e03f258ec37f163917161cb85c4992b0e0c6564b31806a30920b1c06d02c500ce0198c94894f15c4253431187160c4216ac24505a92cbe59886030c12181c5974ca38ad2328a0cac0470329205e28e88168d3b01bc34e4403808e100a660c501197f11442974b1d8a1e2c7265ec39d0c7531861148c60997702ec1644cb98a0a14b265bc13b03b932d62968c0b0c7532ce2588ba689c30ff428384e09963053c1d08320995f2e140664cad8a22072a655c51b03a9329e2d283d6994b00e41238bd8987f00a465280790cca198c5ed8c2d187e12cc5af4ca58052130425d86f9187d088e0278222994701141e04c9f8ac6329a64ec5390c8108e611c82a519610b16162820e992f019407043bb806a0eea647c035191d0eee64a82c50775324e01a8c2a991f30945e78c2a991b07c43f64be997d21892141c03f0505322e0238bd8991303840794c418c920ca21afc57305320d7a0d6c15703590a0e2b3828304311e2e3c581f10fb52f6613d8c408e8b15ac3a2411b858a046a351c6a317b12e4e5c98c2a988700d46218c2a988b07e403b4c2980d60c4c1184c1b813e11240794c15801203825fec1f111112fb628883830c492f863c3877d03de1e5239ac06f0e692e7e39c8b7f18352e2e351820a96e7234c42481f110f52dbe5bd8b0f961e1cc2352c6a5014d29de0218a7696bf01441e642e585ca04c25abc3af07620fd20b1c1bd0376128c0b1428b851608325a2c41518492ca6636800088b714e422d46a78d4e309217fc4a106490a3631f82ff05192c7605081ca960f2f3401e85a095f7056c0af801e952306cc282847494ef0b9453b4a158a021cea415c5db0bba158232fc739181614b2326c3a10a4605840f445518aa215142f245bd8742053c0f2447f8a4605440f3446d8a4605440f4435587362e2a165c3a102ba0792157c1df04df1a54296426b84de0d3413540cd819a20ac443846d123e298c465865f123202f4161838711fa2f3449086ad02160ddc40e87bf0f82175419a891b0a1213043a68a150eca1d9c1aa82af0c9a1c5c165847f08fa082461284df0b2a1b942de864e8cbf221c0668a63119620ac5488bcd089a197c48d4a91873a24842868bb51829205e1c783288e0f117425a847c88db07cc40e40cd910e298c066846c8dfb) (ReplayFast.packedGroup 6 0x10b42548005044211dc22688be844300144f7828312b5086e002821b1006016c1e586170442277417e83f3116e174c45e42fd8442016c17e80eb12ad0bf6110805b085a086c12389d7000a200c4ee8617082a23042e988be85d700bc5a242478c36185c693422184360884207840d000a200c12382eb000a200c1418d7f135d0bae4aa860f12b5091e002880300b60f2c30b873d05b6159c17e89ef12b2269c1f781a5017604b2110c05b085a001445f805b085a001430b88c10ba6086c002805b085a185c401861b0b7e349c4f7421b80b610b400289630442086c45f80050c2e23042f08c3c84430014206840f12ce0a0c4a8421b80b610b44b182210c32185c2ef805b079600141b0861706da25a417589a7043600e41f94221800a0d8430b836d0ace15ac688896712d2103445f88c10bb2228a02dc4a900b612bc36d805b095e0f2c0028c3f048e11bc1104247916e03c41fa405b80b6091c18a860f13590c56123805b12de183c4db418580a200940c28078848f25dc30c86171b0a091a02dc4f70bc2016c123c96f14050886078894a80b713dc123805b12de281202dc4f70c3618644b783430d2617dc2fc8481094a0bcc18a86f900b6170c62885b50df60a1c11046f99332257c4b6803300b21be2349c56f0b8713dc4b789fe8687001439e82db034a15141a183150b86269227bc2470796001430c84f109ee26f44f385e113ca1a4c4b2873d0a8a17dc62c85f88d270f2c30c84f709e21a4c4ce80330dca30b462884810d9a278a4d3c8bd116e1764450497793ca12a62b584a892eb1204268424792ea091c301896f12ed268e30d8b3c934300e41f68c6a92eb17a44ba85e11b151cf6021873c92ef17844f242478bd2091c6c549758c06280a4b8ccaf130525be29c85fe885b001427c84e9085e0a0c216420b800a13e42748c8b041610ca4a7c6090c06269c2f089c2844317f4110469d8c3215d45fd42ff99920bfc34e493d80521c9a11dc61b0c320ec46ae400584760914002474f80861d3a250c6190aea12842fb46db938618344de46b1939e19f630689c88bc3186430b85e08cab198c6168c9118a1178616e85e08b8718642fb85f909020bcc36d8c50842703fc0cc8166800b084c00286190c2e184c304860f1b0a170a303c61b09f20dcc27884e9138a26e41d885ca8c03185c32145c38c32279450084a50b8627da254c6190c2e177a172c04705c9084e10989a71b02015c4d785bf136226dc4d5856f136a091e30b8c9d0c0d084e10989a9048e24fc61f89ad0c2e015c4d785bf136e32744d54213800a12a44da83b1042615c44d842138c361864100856104261952254c619095215d42fb400586d20db419080050c0226d430c8bbf1361195630c86170c0617844d94601800a17a433e84ad13610016304800480af186c30b8056895b186c629405784f63452002c36d06d20c841238619000a015c682894e80af0ec430d84f90c320dcc27884e9040212b44b689a3009a05ec2ba85cb1b0218042b58999094226843d1899d00ae1992256c2f70aea25ba17bc3b10c36186410085610ad6364c30084a10c3213c427b85f90959015e5ed8c80800b0db41b48321048e19546c080570c3200142fc894e800b0bdc002893c85ef18642fc8976800b0bdc0bd871f0c321ac435982f118da001403c8481005218044e2493d8c32360a32ac24700ae0db41b483210caa24f44b6899b1346340c3318c2d1931195612386550ade253c4b7c9770e3e05ec59486b28cab091c02b836d06d20c842bd865505ee151430c86170c1e177c4ba4655848e326c35886b305e231b432a85fb09020f344b8894102f6001233ec99712de26a433e89b49b27183c5004d9193be18244d54d8f991a20946c6c88f03de21aa6c5c9b70c1228126c4c4a3057935ee6be8d7b1359361e30989c89b0b15ac2ef4d838bf2268a303c6090c0e26b26c0c61b0c3208041d7856d0ac127ee30489fa9aff183c4f74d7d8c26181c4da4d7b8c12279a229c74308a61e9a6bcc1e701992fa6228859317d135de25e84ff0a591cae067872a9aeb0e042ca8be89ae707a40664d1d85e616ec2144b5d804e01da105c279032900d601a820a965701ec5ae82bf1655188e0098d1c8c3f14442948bd30601102e15586d4869f12f42e9850d08ba2ffc39887330b221d8423c86230c3e0d3c205857c9ae314943244d6f8a4a192465346df849a1b7c50a4d6d896e14b25d5c98f0bb22eaa0f0c39d03c112562f784949ad70e6c65a4c3f80a230fa162c0310589129e03684a6857300c415c41fb872e07ea163c065058d2fa62818be89ad30e5c4714c0d981a14b26b3c1f30f31072e1bf81ca9acb004400480c69ac7197c4644d61963a2322159c11f0565357e258891c83bb07742974d5d8af21582118c42b046122e645b84b11171356e1c48306948b10545224d598a3a0c1a662c1bb198933d63a182790861333e66781d299a3140427f89228567118c1594c8382ae33d2232c46519a116be2b18c830b5d355e28184ff125d355602282ec9aa7141428084ff10e121862f888608fc7140427f87e29aa30e2441583069a9f21ec58e88348c7302e400f42b3856618e26a6cd3703e2352e25b88689a931e540f8878690eb140c28284ff10e9350e6a18876998f00f46634d478d162c725fecbfd10c9)) (q (ReplayFast.packedGroup 6 0xb4e17b82d281bb0bdc06e425b85ee096a1b7c2f706dd19d617b8afa8cab0bdc415464185ee2c1231cc2f717290b1e17b82c6852f0bdc14b461f85ee3152099c2f70265007e17b801e843f013c013861f1936087c1998078843f087c332461f809e009c35786b3180231b4107833500f1186e02781f90ab9032e03180ca8c3311742848baa8c13009c02680788abb013c5ae45538c32185c6a0446f82061de41ac81d2876b0dac1ae82e687670bdc058863887630bdc05a86d082df05bc54b8a1b02e229d20b7ca71141605bc50943af900a086e19a889e842f086c10b436d8d2a24b449884b510490d0e50a8b7f18310bee19c86aa85ef0bdc3e183af07620ed41b683430faa0bec3ed85530aba17dc32484b7196d0ebe1d883b505ee1f0c1b683430faa0bec3ed84af0f9e17bc227849c86db1e6458787c305ee022c1d883af06da13241fa436d8f860db417dc2fb05ed0db63ea87db0f3212dc3ed87c30f9e0ecc5ff852d08de0db43c54607979616822f5c0db0b790bee26582fa8bc312c42f7849d89fe14a468f873089130bfc50a43cd8a460a0a1d9c7e3091211541d942f78f860bdc04687a085ef12741e6864905ee190a1e6cb570bc233e41d883af147e2d545a68051005201dc3318c2d12ea0f322f0c3b1075e178224ec3b1075e181c2f58cf9093a2bca303c3b1075e35c42f5c7db0bc311641f945df896e14a22e5c39b181d077625e865e827304e40ee45c385fe1ce22c7c5291816305a2bbc37f19f506de0db83748ad7302c5ff456194922adc1338ae88ab30e6c36f454f8b2a32b22a5c99301cd13e6261852c89ef165c65644e1817e10ba256c44d195912ae284845d02262eaa141c0db050512a61c08c228793103c2068a4687670ecc1d783c889432b2c5228ad888d711ac23a43c98a360f2224ecd670f010db605e8bcd06d9122628284ff0f1912162688ae688ef351c399446f88961f22229c09f039510d62268740885b142c1f7c5d717510fb60e48a4f08f90f2605e842e86e7113439d436d8ab2152c1d983af0a3602f421a83110b51075e1c781d686d3146c63f43618bde2edc65e43438a4612aa192c44b02810c561cd8c0c861b1d844c743038c760bfe605852885fb19d427042f78a2a185c1d983b503760bda17dc3b1075e1f0c22c83ee85ef148427d42dd874611b20eec39503b90a0e1d18b84848f0ce4641423b897a174c30f423788262b32112c30d044908862a2854f0b55086e089810f1081085e452883d02222002105c5bb185a1c1464d40e787021654281862480b700ec63c405780ae2a642448ad680af121c2428a9c807303dc61940339a8622c2002c03900ae016c4ea8033000a090430989ab05ba18344ee405b800a00cc12080e705ba082c02d85ff042d024e3998b7a80b70014019824101ce200c16e820b08ae024c1ed83e91b02184c4b0893f135235f42bb899700b610da10bc613136d082e00280e7007200cc12082dd1b0235ec2b789e281cf00e4019861708a6039c32089ea81cf00cc22986170c1a190450140398066127401c405b8cc6347432a4039807200ca02bc033089200e610587a68067086c02b83b10072039c002861b0c320804110805b137e00a42078959007e27b42b885610ad627bc11b899f009e09e410b80770cca2f6c019860f12ce0b6c4d7423780b6015c4f6800500de1a7a110c0e7089210b41108247137d088601c802900e2039c224822107f2309437285bb00b6015c01c8237133e013c64d82f30be21a74011423780ae080411d856b05f908860738449085a001445a405781ce112421680570442091c4e5422180ae26e40738449007201c41f9842d000a103445a403981ce015c01c805b0b7e272a01cc0e7089210b410d8039048e250a02dc0e70892016a01cc0570402088401c80e7089210b425482370c1a091c4f742378762186c27c837309e213a410089e113ca159c30185cb13cd00e601c80e7089210b400284f106d20db41f2823705ee0a0c6358d731992103c4b5891512f20c0c4c4428380720014278836907ca31ac6b9897d0506254a17bc06307ca08dc0478c6b034e0c9210dc5bf01cf015c07389b9095a2702073c21b05ee015c17f80e7128226a417d8d8681cf186c07342ff8c360bfc073c0e718a62522073c4f106d20f8c18f80e712e10bfe2f080571282273c33e82fb800a13c41b489a107da35cc4bd42f78436015c17b89cd0052015c30d89d31346266c17d89a90c1227442b785b5050e1a140c8896f13910bee02b85e112de1ac217bc21b05ee178425689f713fe25bc30689e285ef086c1a184ad07c200141b4836d13620c541e482ff064225cc45382fb05ed0d0e25689e30c2626c218ac57513f50bf64f786030942008a110c9bf0ace253c303421b80ae271c10d8057138e0ec430d84f906e613c427482010ad6172c2f08d9084372774301860d13be12844ea405b885a091a02bc05b00ae10b430d86170436349c4df421b80ae016c2df89ba80af015c10d805b085a001430b82210ad616fc4ee84771186164c45f422180ae16fc02b805b085a0ea4002861b0c32185c10086d312ae105417589db11821eac3d486e50b1e1584327856f0bd6277a02bc05b085a186c30b80571a4e275a02bc05b085a12a410d80050442103c45f847700ae27ba110c21b00b6) (q (ReplayFast.packedGroup 6 0x2ad445b85450a8e135c28985d30bae22f435588a0830b005c39f805d15e900e600b873f15ea00e40b8c1a500b900e600b873f15ea00e402ec60d15c900e600b8045156a008c1ea80391442013c4c38989100e016c02b8427083e108c0818a4b0816083456b86a1041603fc54e4057808a30141ea812b05ae109c21181d48073005c66a805d0571005e00b8ac70ac205c401c8ad7002e2b1c02b8a7b186e28843a181850d462ae20b8c017158e015c1f38add0c1e2bd457c8c270b7e008a01cc05707ba00e402cc743157100e602b8017158e00e42b78a208073005c5638039043e2afa01cc05707ba2fd200bc987131200e455f823f002e2ae4023856d05aa0864138822515e1005e02b8039157e08fc02c8a21030e29ec02b806700de01ac52f8ad7153a10f40b88add0cca0f9c60080170b69016601d83eb034e1bca01cca7b03fe016455c8039144210a40fc8041149607fc02c8ab900722884027875b14f600c43328c011856083412f802308e22be20fcc1ff00b22ae401c8a21009e015c4c2831314960b1457a8569078e0f741f38ad715ba10f40fc875a858b0b1453d431383fe016455c8039144229ec189842995ea0b1616286a918da1572189c0570ad20f041e3842707ba2b7456b808f8b3e15c201cca7b0062015c01d83eb186e092407281a70b92023c07587a515ea297c54e804914960b14048803885e303bc52542b981e2297c031861a80b3011c1228bd90046016402b417381e2016e2df8adc80b32be42df8add0a72192202bcae5099e2b1c02d84cf158e2b9402c8a2114f600944c28057157e013c21b82b90cca198c09a8c010b7606ac1078c9b056e0bcc1a0405780ae2b5c2678173158d061e34f8af082e72bc40378079847e1a7a02bcae5093229ec57280591442015c02dcab9008e1d143574057865a01441e58187004a261403c86650cc63004616820f16be178c15b805705722afc11f8313067d01665728a7b01962b5c3098ac7049218c437b86fb05e217f402d8059153a066c6248345157e0bcc214405980b2121c0b982f301160d1202dcae50c1a016c57a46318076178c54e863107d30fa40728add0ae310f452f40cb819615c457846b381e22b72357c60d15e91a966138af88c430f74267461b95ae10f456e45b5858a2bd22cfc0c9130a039430d8a208adf30dc2b0c60f15e90aee56e82bb15e1133e3098ae48933184c563442d8a0617546188bc888430e3c6ac441383ce0794271856e881713ec24c8533099d059e006800902cd0f8e402887703de20fa1dcc1f50d650dc608b842c86df0cbc20542898db60a2218fc1970e9d098e1b282628133108404c42bf8b3e0ee215dc3e3063d09a61bc826883f3013c0fc429d870e1aba136c27b19e9099e1bc862084bb001412e426386e20dba103cb690e61080628184ff1185072e6668730805b185c694400f8ab6155414e8799001e287c0758a4901e22b6c10380e514ba02441008ab7005a098c0e5402d805a099a103c55b0a9a09b2007c7990b6a0d642ad854d001e006c1038799013e2f343d681cb06fe1e1a136c405082616ac57442678d4a30aa103ca4901de2b6c10385ab018e2ba428e85a1060e328c567840d0c11081e077826d0f51072e0e586bf15e61e644bf8201156e0e441ac87ad04ce18a45778207158a1e7c15282490f62287c126802719a60aec1008ab70f3e083c15282490d521ec450f8c6d0ea20a3a136c40501d610ac50f8609159d099e3cc87ad0402158407787a884cb10f456a41cb8f32080455b85b506b21a2435b87470f9e09943d6826d0b2e099c3e28cab0f0e072c28587ca84db25fc1008ab715e62ba413685c10c52027c016844915de1e7c1038ac50492287c079804f01923112103c20704020cb415f82e90f6d09961008ab70ab615343d6837f04ca1e1c3a08ae88f9f1eb412687b10f930a943cf45b58ab61554101829d15790bd622c84cb18ad007615287b1054e1eb4126878706fe00743ca87b107222e2200ec78703661ec41c8855b0aaa080c007801d0abe0e842da85f90f762e3c2f88b1f0ee20d5c17a82ab16721edc124833d147a1df40bf812b15251f0e04684d68f570b7c1a0432b8406081c2f485f10bde1eec3e88157073e0caa3d4cae90b7e2b6a3d0c44d10f11e66153879e8f1b0814103898113060dd23c5c4570df11e0629081e88ef32f4c6b64741995616aa39dc76118ed075e28e81d68e0b033c608418d9a921f5a0b4c169030606340c78a0a82d305a45158181141905a60b4817f15011be628989f0860b17d418246db8372185c1c78bb2860b0aac18245f3889a27ca0dbc143036d0e5609f83310be60e545ce40118022002436d45738a4215ca372c13b097209ba36fc3a301b6079236dc52105a6035c0f342af819e0aba369c4b90a591b4668687308d6712e465c4439887211d43b8863687db142c1f646b188b214fa1f6c11707d91a9e013804f1726326a304c029009e1a9a2c1cb850adf0d640ea42898a2a14841c781d305862c1c36481e9012a0a22099c56f17ba1604099417182e218222b9c51308ae14f2119c14902a60eca112c5730532089411942f7808208c41e08569060d02662c1809907890a2617b82888d5f0bdc66746ab85ee354234ec2f719bd1a4e17b8c028d0b0bdc663467d85ee20ca0aec2f702b9) (ReplayFast.packedGroup 6 0x22c10c8aff01e606ac3d7809f02160dfc0e342458446116428a893b00561f4a11fc3ad075217bc24b423d87520eac226870d161908de1d683a90bea125a119c7711471088e3218222844b144c5f84223841a1ac210fc59317d9083625784c50996083410f8784841f1424107421f875a0ea42f78223091d08663e38c850f110836262821f0b220864257820d04472f443b98b60843312bc1d383ad0fce08643f485d30a1211e210cc2190a0e142c3f28c850f1d087e26284af0e3a08343e94219895e0e9c1d6847b021604442d0878e841f0e9c1d683ab0ba6194c2c5420d875a0ea409d849084170ccc1988814840b14541834069831a1c9404e406380c601a2101c11d031907fe290811903d107ee281841083f306e423784fa83db03ac12c809c8023284464282210df9003e0078010834b003c1194133801e04ca0c6c00f0761061e00783b2830b003c14e4173801e1aaa0b8c00f0d090576007867c8233003c0ae4103801e0b4a06ec00f01b903ee00786748197003c32a408f801e190203cc00f0c7101ae00782c680cf003c14b401f801e007a02dcaeb0f1501660e781d106b2138c0f4403981920d5200dc387195500562ca844f0a061d22007c5b3001e190c3cc87dd0ab615343d685a90071003e007837707120e341c787b70f5a1e1c0d9879f054a1ec450a824d0eea1ddc0fd86c30cde1eec02e8d0b0f2a03240f685bd03d6016a007c6170b66155400a855f0036003c36d805917661e340dd806b031a2f8407480e118f60cac2fb89f8801f0e4431e87750d86003c3ca87c90f6201743cc87ac80bb033c00ec24d1a15003e00785550abe0e8c1d085f90f7617c43cc805d0f5a007465580670f8a165c011406b840608140dd836712ba1e5415080cf0f6101a61e48a4280cf156c2a687990b55018e25083c9046d01763cc82a880b71e1c3be87d107721f5a02cc4e909d62eca02bc5031326263a026c71116c100e62ca8b70805713142f34017802e2b4402d8a21005200ac56e8059158e00e43328bdb184a24f438784050046292c57c82810b5a18a42b04039802e016c01c802b07f20fcc5688a2100521d4452f806900ae013c55f85790099016602d8a210072005c01583f300ce2b7456880290b7e2bc40118af900ae19943318bdb180216ec654806b00c6016415482451571015e00b805b15a2288401480768057005c568805b144200a40158ad700a201dc0158ad7002e016c2248ad1144200a44c286650cc62f6c6168ca9184a2d7c28383fd08ba16143a580ef14960bac2e0402b80ae00e41f08ae5002e2b4402d8a210052183457a804b005629ec02e8c25080a01e43328c010c262be4563806f00460bac2cb8a4b185600f43a28ab880f3016c510801715a2012c0158a7b0eb21e8c525816d032205f401e8ac702322a7202ec05b1442005c568804b005629ec3068af50dde195c3ac87a3149606440be803d158e2a743a285ed1572157455f404d809a2fac2518a9c80b7016c0b9802280b71acc6528ab915e200e402d8af50c1a2b941f28ad7087a313c52f405b8b02005c568856315f218a45e385a704be101464740599802005c568820f0bae2bd4314805a8073005c5688059144200a402e8bdb184a10146548c0100722b74207872714962bc40118af90502160461385ab15ea159c2eb820f157100e602c8a2100ba005c568802917b630942028af900f22b943068af500de00e203cc0591442017400b8ad100522f6c612840508b62be2037c629193d01ae00b8ad104be09ec6498ab880cf013c0268abf0bda2a72031c2870532088c55f405d8cca017456b8af1002e2b4402c8a21005203ec3a88a5e80bb199400b8ad100b22884014805100ed016e5ed8c011662324c202825f0b5d016602c8ab902e63294011405980b22b5c02d80230b7e0aea02dc05915ae018c02d86a515e9016e00b8ad10c1a0eec3078ae514f62b1c1248cd680b31acc21e80e514bd015e0748a5e8073008c17582f0802f015c56b801714420fa401c4057802e032c5104017802e00e402b8ca315ea01641f3805c80b3019c56e405780de2afc02b8ad700b6016456e406780de2afc02b8ad700b310f452f806700b1016e01c801707ce109c2128ae51496008c02d8ab9051605b40be81711539016e211842700720f9c1de806f157e01c400b804500b2016c009806b035e1a04095406f8072005c03781030cca198c6008c2d011e01e41f383db084e10945728ad71496008c2f1820d153a0c7c55c40798072023c1de806f002e061403c8ab8830b2b7404780710b3e16fc011842b01e5023e01c801719462bd43068ae507ba0f9c3d38ad715ba023c55c41038206157455c417181fe011421384230d02307a081c06f002e15b403cc2450e7901be00b8ac7043e2ae403c806f149609e453b856080f3005c33185bb0e3e183c54e8af501fe328c53b80c505c901be027875a80af01bc02b405b847a1cf202cc03915e201e4563861315ca0f9c56e85bf06be008a02bcaf100ae01e456340578c4200e600b873f15ea183c02c8ac70072015c11f8abe80af2b1c00b873f15ea017401c82491442013c00b8045130e26240d283d5156a008c02d8057084e107c211810301fe292c2058a9d041a0a2c56b820b0d4100e601c8abf0406005c39f8af5008a05c40c283d5078e))))) (q (q (q (ReplayFast.packedGroup 6 0x2c343b8821d8c6a1d8410e4443849a0e641fe84428a57114427b44eb8a020f82274c44b0b85135e1cd8c60899f08a444944bf97ae15da25ac0c903110b9626184bd105102ce30f80b283130e6c172416982d206220ffc3a103fd12ae25a84aa860b0e5c182449d89621272182c13d0609046e0f986e4806300c408d421782da085a04cc44f0131111e22381f308962222251c81d03ea218a235c4c31819032e1c480cb0651111e225881e843b2a7c2358c2e8133111c10e809911d221f424bc50116dd111e04c821d088e14041a18888888f08742e5425784aa095c1e2442792262f7c46444198732125a0fcc50109fe20b20aacd6110b9026604c893703f10266292809902aa087421388e910ca141420c44278a0207e60aa821d098614ac3988b7d0c9a07e220cc4c30da214aa208c11112010556407881f043a14042e5409982aa0262195c4bf00ad010e291832b008602d405682d501f6079a021c523065604a417880fb05aa010a10ec21d0c9a10440f9887d1112130c28084888823207c40784110ff10c4e20e888a82530e1c09481ce843b149410e81f503e60c4c432890b1112130c0aa85c3013224da189c21d0a0210640fcc4290c79026629186170dfa14745e68b07013207e418941558a4606e432285ff0a3a2f342d08b07062604840fc81550132111a10ec81f1032140469a85c283af34d42944043970a0d942138582807f0874021803f03ad121e2808486837b095404e41898b62282450d8189143904060de81008943140c28088308167007c059809c89330e6c43e4497819e077a243c4510b95072e0e58b7a88fb15d41fb447b931e2f4c5bd4479911621fc0e4883488ef141427f8866807700ec02281aa88df011409844638e862ad414244478eba1082105c20b088d116e25e88ea888f206419a88fa886f31a448385d3120110b626b8ae68857174c23e4429873635a2213c4e701390c5e12b828482ab006423183168297055c17d40c182aa052a059c0b30181109632f891288470d94679861e81bb148c1d18b8503d2056c06e441f897a222a20ec4bd0839105e1fe8c87082d052e0a5801e883b114428085d30b26264c617441989860bfa208c399019e0b92205c44b0ad628521f6c44b00ad0fae3848bfe87d312f449743e1942a114417f43db8d2a1212104c4bd11b50306060801e800f082400343c98be2243a112c4cb04490ef61df843080b30e2c6964007800e01621ddc27104ee0dd21dcc5930b2a235a1d9c109003d016602c8542875b0164327400780b2001a031c06309410eae1fd84328753306447643a78c8614f200ac38100290d9e19a842c86bf0df45f44331874207fc04a86c8807300e42de42e588961fba163cb910e9908de0678c19171a17ca0a2c503028908a63a68bd31aed088e2278d74828b2f7c5e98cbe822b0ac419b822880a7346c0298d1881ef11dc66040df8a0a2dba029c0590baa014c6588baf01be1da407b81150cba051464a86eb0d05071e1df83f88127032423f4059838e01642828223075a0eac5488092844701640e3850503660b1c11b8222858f01640e381f10f2d088e11187b2846f0eb41d581c700b22a4438e81f50efe1b7c1e685eb026a1f4c11b87bc80b301640e342b9831a2f3214bc369017a146c061811d058d016602c84bd0f9908f609282b3059206340aa807f03550866064820f849a0d5202cc2b90f12071c10c87d3047a0cc402c820f13ea1dea107c33106d20164192878280b3016414b850307560eb40da857d0e6214a41b4844b041e1f8214bc3690a060a5c0e7809f01760b9214bc3870f260a5c3ce405982a211b423f805906c60d641d9433182161f341b383a70e260d4c33043138a460b540f3835f0b0508f628183310fa61f3414b87970f72148c1c3832b19561f1c11e81d5039e139c09483a8847b140c04f80bb047a1eba10cc7df038e1e2410c87c708960c4c3e64219880a08621d8c15108da11fc1b18359076201641d9c1d3016a139408482d48763048c08e82d487530b541788b8501f60d9404e43a7875a0eac28486f106cf0e9c1d6850908f50d7e05680fa86630eb41d581b503e61ca2195c46302b6048437f43138a020e9c1d5831319c61062189c3a7075a1c0438b8606860f05240a9818c85e30b54209423d874e0eac11e42e5874e0eac3c8823d0f350b1e0ea835905aa07942c1814d058e040a16ac0d705a90b5e2de82cb05ab034c00f42978a120a5a165c0d705950b4e281877917910aee2f782ba858f13bc03442c5871e147417b81d7008a328c1e085650841071e0e387d8843308643ef42bb866a185215cc5ef075a0ea4247829d97a21dcc31b429988ae315a0e3c1c70f81088e1d683ab04450a5e1d383ad131e176461d428b898a00ac144cc630a7d092612483f8848b175c1f6423388ea08ca11fc44d0ec508f65ef85990ece194420e41c7838e0e9c1d6879708b21f3411e87890a2e119c514802b095e1ebc11f87df0a120e042e98c3b0e9908fe3e98517093e0e9c1448bcd071e32141d082f70bde17ec2dc8b4a847b071c3cb87cd093e1ecc1d683ab0366142c111c66b1429083629085170a79071e111851507520eac22c81c700561f4c58687730eea2f4432d823f03b6111a0e3c223047a1f1c22c820d161a2e046708771019204d434582450efe) (ReplayFast.packedGroup 6 0xe5c47780f9124e321443581b30267135c3b8873881f3234c126859701f22f3404f8d2e81f3234c43585b1036603e2038c011104a1934498807107120e3c14184e30c9218342f784bb02662e8a038c0110c9a24c41658825120a0c8c4938c8510d6043c1c780db0dbe04d40ac8187066a12ec60b87730d0e064c03885f7123d0e3e008864d0b721832191c8d3120a0de4412859707fa113419188ef099e21ac2d8810f0a1e0f0a191c44d07fa234c2cb83a1049a0e6c1ff80c903ca0564191886b0b62143c33481b986fe3192008c8250b96363428e838f195606e400885fd0442110a2aac45d0271110e488838f0a3a33a432485f1065233fc2214011904a2444482832f071e147432483410be20ca4008844399962cfa0dcc5cb104a36341c78cab0372110c1cf85550b9620946c6838f1956025a221c8d30b9620946c6838f1956249c221888e8c1b24c44128649097613445b341c5838a024c4984607879a1b5449845cb8b9622c22ffc2a511610d2e1a58bb0851b2df435f828d19a517f61c48cfc8bf3022c2fbc45501e5178e2f4814a8b530cf40d4403f871e14745f9803e8707034c044811f03510bc649385810b5224d41788c210ebe2df41c1888f177223bc16e85eb1262171448843838b5224d42c082f10b2630d2178c37d07060e04482886b1976234a059c0bb05aa0bc40a680b283a3048c0e845a9916216042f182a30b02178c477839b0bee223c2dc85a9122219242f8823f16f2032423f85fa8b530ff4508886b0366193449885a9125917de2cf88ee8bc7178c15288ee8bc7234c2cb85e310d616c41bf8d2e8bdb117433585c48bcf032411f45e38c4e025e32480968b970a943248ce68b77155c52783708887110c47745b580fe007a2d9c0cf0be5047e08f8127003d025e37e8097102d0bb617686290d7916c646980a110d5091622e84b3048910ae22e842a8b5f33c45ef45818b0216ae15388048b4f16441b8458594721db42c2456b836a12cc22e856a8b0320942d3881f093e203c1cd85811015169e2d3881e8b53141c11945a79016165c2268b090ff1167e1cd83fd089a167a17ec1b30afe117417e459f819e1d8a221c44d088516661c38cc3024206340ea423388ba08ca242c5970909162e2cb8b0a8b0b12cc40444858a1e12122c0c5970f4115e622c828a8aeb1e9c142454b8b46081208bc7ed1042045c40a448581422c74347865106e508fe1fe823e823703dc04c811b124a242c25c813908ba248a08dc0f70236026424281f503e62494432888909722f3458383a1142202b422788cd19a2046429481e50dbe1cc406488e90d7e0072267c5230dbd121604c85250c92130c242411b81ee026408d81f503e6249449b888910ca24a4267890b0b8a04f42fa877317a22e9c49144cf8972248c22784ab0a5223fc39884eb16fa15d2245c44f0a9511ae2278488888f1654227874885a731d43bb42cd889e32b2129c44f0b1d046e49b80f70132149449286d30e622df42e2811b0c8e242c07b892901ee1b4c3988b7d09721ccc3b08a150132149407388cd11d2122c07b82d311fd046e04c80f702362494369873116fa1714399892912161d8434581bb142a039c432844711d223341588253070a0014166411b81ee026408d85031a7624ec49c411b88d6046c07b86d30e622df4267446b813203dc44a839d08d504e62e2813d0271133e44b8a390692133a1b3c4b906cd15d650a88e8888f111c43245718dae2e9a2b7c0e3179915ae57e848c87b714941ed43b584e20ed220cc44b08310b363b0868b059913e612c831289d7036c14182cb0dbe138c277815900d20612245c1b904a613444f541398bea2e6207bc0f70a02026427c813908a2122c48784eb11da0a0c271873906221dc446886350ec2165c5ef876f19c624ca09cc50108a204e425c811b0a52220467687308273223448781f3027113e607b8501013213e4227848b059613ac47686df05460564468818d002a2f3449944f98a02114424584510a0222340f9839d181d122e25c84f888eb112c2f040f781ee12e4280856686a70ff431b863d0882122c1a9847481ef140404c886908a207d407b85cb11a20a8c4764569961a22322b3c44b09f314a43988b7d17c618dc31e83fd09f1151e19288c486cf17bc1b344eb8a4a0db42754543889617d424e4523960e317c2d044f988820d4c24bc48b0af9046e1ce811a82ab17bc6b5409982aa207c0aa8099092e07cc1e68888892f02641e681551112130c2278b0f0a61111e39188fe80a72ebc3af8b8300a5077e1ce81de82ab05542918283013105560aa87f9092e05542238c8d14222f344058597013e151a223c155104e150c4104313873e31320aac1550a02130c29684470a51055639984f902aa18d4189889114222f3443d809f17cd158615288768abf035406c801e8aab0ac465086490a3a1bf411080ca89f307cc24b4155991a13e42aa81550abd155627c8555191a157e6608c8d0e661a2c6a7455581320e7c27c8c8d0a4a263432485551316157c158856107120a561ba829515e515862d68aed0ac2165c42445618e661d843458b1d043e23522afc2a50ab513e6151809882ab323428084f90e661a2c5cf81548ab70d1c1d78ac88aab07cc28084f88a9b19bc3624547961a1b043b745438b2606d4228850107fa)) (q (ReplayFast.packedGroup 6 0x53414184f109c60e8c0dd8525040206c408f8259044e3102100c07307120b9414184f109c61b7c1d1846d01b606ec29281990c9217f45118ac9065229f414a84cd15760a7c56983e7046203ca039c2a505ca14943228ac90bd60e8c23685fb002e01cc3058ae680e70b9429286451446036c530804b0dbe05c40ec828702da12bc0cc8a7d004a080444d834f00e614b433187330cee1a2c22984a0852b0b841688294844f0b8c113460d897a248a216c4bd119d0f6e3fe84b10ffd0b96172809907b50b9630682e51ae21834292842c8c1b35c422a844f15bd035612c80d5080202c404e43738b260dca303c5050a021fc2301c7a71aa915ae01b8c1e89a31494268869516d912865308a230096336c526434f9086088c41d40f78182116c0a7860301ee1494129860709421fe440f8821104e2d842e9834f0ee215ac3bb4607991a168408584810d2a149412987f9036a0e64668881f1042101e5b0858504661ddc203899081ef07cc292825301ee2222301c0c10902149426886950b722b8225fc87b070212fa2ffc4ff016514ae295881e87b7149432483da83bb211c0ee884c8b5302142da454781ee208a261c4c30fd912fe114888a8953141427f8838883b140c27f8898855f165425440c188b6053c15780c086e313fc23542af855e22340f981f1104621a439786271256249420e8932855f0abc25f81f10a4a151c1b88033854e00ca2a3c38719560264298c23d0992033225fc891097e20d4227823b111512fe1c38cab093b222c20e8888855f151c157841f03e20c5625e8866855f151c24e40c181820d0c22d412587320aba060c14f08b6030423b841f062903060608125003632ec159c11b1045030615980c10e562342060c0c1097e0e646ab8d35055d12fe3138d351a1a1cc429842b3911a151c2ba8125997612fa060c2b3024a0b2405a80ad031a030403f85a9055114c622785308aeb21ec00a88908a8f189c25fc01b0131116e0eb88e0860f0ac41c3812505920c1c0d44383840e35b20ebc5750706053c0eb887d03e2214c1c38cab1976116c2a388e883af116c1c185750a0614b43998761097e187465d81d68ad716442b545bb889e170a2bac383029e15d443e81f111e2189c4294575829e21f447883830c4e11dc5b742ff85fe2d8225fc8530e6e23aa129c01b1b1d075e47588f11a6608a20a7c1d7097e053c4704235896e094a0a7c14f11c61ce43bb866f046a23aa25fc1d7070723841c1880f0036214c0fa8505098612fc478852d0e621ccc5be87610c6e180c18044bf901e130c00d885303ea14142928575118a23ac25f852c8707203c07b88e883af075c30385bb118e01641c181d70a4a16e43248c1308aa23f22ddca150eea1b0c2ff801d10b60324282847f1206113c2dd460783ae28543bb866f0ee21d8440a811b0c1a241c28180e7118e0314303885a8c1b075c40a811b142a1ddc3378c8510b61414303c1f516f50e0e47f885b0a0212d422583fd142a240c3b887751522122432d8382896b12d423f45ff87620a5c48188ff0a02112c24484b112010dc643680151091075e1b881d68bef11541fb43718a4a19240a785b906e217ec1e48b7886e305c41b884af093b11dc23543c98bde0f22247c50503661174258849d0872123a213c66f0cda1a4429443038bde0c0a166c4271215075e0eb82cd0fda208400d840b103d14ae295880a859b046c29285f70a3217f42c682cc8bef046c00d886d0a06130c23545cb8ee21d843a688668b7712dc17f8cea8b1f0ccc5cb41d78a0a28543bb866f089e075a1dec6950a510e0e241844082ab112c25b858e816712dc0aa405993ea0c4402c811d09ce02ca11ac44f17fd053e1d082b10b7a0ce40a7823505960e0a06bc45501ae0b540c383bc8b6321cc42f88710bea113c24e417197420b2405a80ad02e10dc61b8812706e2054404281aa8aeb14642d285fc8ae335b45dd8730864f17d42e28327196513662ea86150ea61d5438d876109b114761cc8a24876702140d083b286fb0df41518905002223bc49a8a150ee21d844c7892c86fb241446980110c8e24d42ca88b1054a23bc2dc824d073628544fe877106fa237a01cc24d0071143e006800902d5133e0058c148103021c040801e888703fc625406198de0184079401180220a9c45843ff858215d216fc1af05be06aa1d5c15307550f0e0a481c487570524047437188fe0acc16a41718206139427181e903ce0d8c06b82d502e204220d4c1a90112345a182c50b0b760dc422e809f0e260eac2be413d860a17d409e8570871f23bc1a1888e86471b0c1cd8c4685e310f459240f981f2062c0bb8a1881f328b40ba8aa6802317fc15488ef01f2234c008816d05e23214435837f0a3202242fe858d051b09341aa80c9195a306c69740f98bfe03e20e2c089173503e648288d3002205b41788c8510d60dfc0d988ef049a03e41cd803912220aac3b281c481f323bc4478c1d11a501c6079808905510046412801100e224441cb80f9079a1b7c49881350bea18fc3b98bd1174e24b207cc0f9120a0e240388911072e004446985cb11de09342dc860d008621ac19181b306fe249c14685190d6e17f42c68be5038633a4324832916761eac54a432391a621ac35c81b881f301c44888011104a0cbc155860700e2244415588d306f2) (q (ReplayFast.packedGroup 6 0x18ec0fb87710c56135c333894d132a009c03a407191da01c44714097804a149404b413387c2233205cc3e1121501c62a188e880d30a0c36f80db09c613bc0a68147031a01a40e8801e807301c401c80b9024b248c495847f05ba03240c488ea817300e40388d5302aa248a01cc0711aa602e401c40d188d623da05cc0b9024a03442de864d019224940c488ec81a3009406881b3026604fc46884b5118904fe2148d090afd04ce48588cd026623a2092c02501a206cc16e892511a202842bf844b07fa1a24347868b0afa1944399867b08d214a2068c14f05ba240a05cc125004a034409f80250172034209fc8e905fa2312092c02501a21b7c2f58135064e242c17e88c881a3053c2f5813f11f500e60388d5301a204942de864d019200e4439818910b100e625881710bc200e42258856824b01c46a980d1097a049442f83e110a105c642583e1108904962e1844b10c9034603882dd0bd621a42588d53089e14a4398873316fa2f8c1a985b080e311dc03840b9942a169c3b840a589621862039c4b100ad01c603980a500e216f432680c901720e6c31e87750eee1b0c337801d041231ca05cc8eb035223b2038c14f01a201c423f846d01920e4431e877706aa0934227842d084d01c606881b3142a1dc43ba87770d161b0c33781250aae027c03880c9003a113c104848880e317e403884490171049646784d7121903461bd81b311c6231447584290556113c39c87710eea1a2c1ab874b0aae09842e040a580e6219c227884910a6122412684b106aa024c434407385ba01cc36f80db0bd603540a681470206061c0ee80f3054a112445680a50e6202e66af8528814b2df40e14025804a13fc28080a50172046c41640b9804a006c23b40a5804a13f45d08476804b05c40128099089e0ef402ac11b089e0264398873316fa2f8c1598353103d009615b817101ee1494012825301b61b7c1e680d5080a0a1c09281d70232008405c81dd09aa1b7415e864914d629545a7809100aa034433c85c7014a07d440e41dd8172115404380f283af0adc0b880f7004a149412983cd0c9217ec1e484d083871ce4484417183ae009415b814f0dbe051c0a685eb01b601cc0b883a308da14940ee80d5030e047c2fc80f3057a112432482210a4a13342948a55151a1cc40e185fb0a4a13345b689e914d62d3c430843f092d07760eb81dd04430adc0a783a308da34fa0eec2b703ae053c2f583a30dbe053414184e301b614940ee8227045a0c94110422d8b762322113c5bb122508862dd890a83bb19241c485fd065208845fb85db0bba098c11c82a083af04940eb81dd095e08f469b41dd844e075c0ee872f0c4e04941168381064a220c1638892845b22142748896844f049443d41d7856e089c0eb8025018211ac2408d4c844f02cc01241ed8a1e35945f780c6827f17c409f85c48353113c2f0413f8ee62f442474125804a06a400d812503e604fc405881f104e208404c83810a8e01362e9804c827f06a409281dd004a076400d85ad0a620f242fd813f0046233c2ca892e827f16b41ce83c90bf618ec01187710ec20b3409f83b9126506a601281f10a4a07645b9812510da0e0415b81a9018207b402641a98a4a07640128b7303e2049443683811b1e172c39c8b61197a21742f18868827f04fc1934125804a07cc0da812500361684313810b103e02644108d350a8e0e742034125804a07c4433852503b22dcc6c783890c2e0adc0928b610ee61dd45e886c31a022f0c42e813503b60ac419c81a9003a067c0eb4125856e03040ec80b3854a350a012c2b7004a053c06080b3024a10742408d37044e14b2092c2b7004a030425b82b705ca02cc0928cdd10e90496012812481670adc01280c1029e08b405981d705ca189c2ff8838845b0b9431384770459049609281d6845b0adc01281d7018202cc17286270902352c09242278e622df467581d68167141415b8025018202cc0eb414b872e08fa065c933027e244a012c0cb004a052c073c4bf1121032e07380cb1a7d077619c83068197039c25782e5047a032a073c0e7044e052c11681dc844f089c073c14b05ca355c29687310e662e0c3b0839d196a346c2f4813505f6039c21242278296089a116c50309fe2372113c2e51aae0e746b185e31969052e172862701970094065814b10f5082625b82088297032c216814a83bb0e0c468414b81be032c42684ff05ca0e7465a857103ba17a40a5884e819700941168835004a08b420f8025045a12a4113825b0a5a1cc4399871b0d162c7444582e5004a0e7c19c82b107121494324888907ae14642cd80cb045e0c8412381351786223212dc22d004a12a432f8880845b037c43384ff01be0b9418a839d196a197c13785e910ba04d417d4227845a089c01284be845b089c0128890844f21d45b7420185d200140cf41ed8ba6219a0dfc4bd1219067e158822d023e06fc27c402585ca0094039c6df050613bc06d808503da040a012c2e50dbe05340a3828309e2138c1d1846d01b606ec2928073067a067c01283890c9217f457383290ac6176c167825b0442061c2fc88b8804b0b9436f8073032e067c2f583a308da17ec00b828309e2036c0dd828702da14943228a2314c229f4025802504020b3c16c829115862b02100c5250c8a2b9c3028af680e701cc1c482e50dbe) (ReplayFast.packedGroup 6 0x1ce054882d00e620c202bc05702822032038c071014a062440840718312204a02ac0a90a56203a01cc001013202a4411800101be02a402a80f70bbd00ce055814f0fed000e2dc8c12800300e4151800300e20002001c0390006024c01980c0812702cc43f4003800202e4001803301260e6c0614033812e0002001c0b9000200cc001809390fa34ac44840038002000c5da8bae8007034449980930005030e47888ed089e07ec326823b121902e630e80010382030c05c8391093211b4092839b11d9049625b85050acd02e60198001007214943248ca7089e141431e87770cde2ffc2948125083d01662f3847e8067000425b8505089e0c0a001c8f1031224a2000c0390002000c02c80bb062232ec151838b1422073c06284fd021600cc09f81df06be04ca019c87f11220d7c444400380720a8c4298001090e28544328777017219bc43a8b7a8003000c000803303ae06d401c8a11017632ec151831109fa0e2c0e781d10216077c0f281f71a4a1d7c5f185b283ef114449783eb0b65079622888f111d6164c69280570ebe1d9c328841683bf149449489230bb2029449289190992192c2a4860d16d5075e0018001007200cc508849d1121074647f887f120e240422d8593036a11441fe85b3043a1c2a019c001106a000c5fe80390b3e0a8c4294001807201640ec800302da113c43281f70c56199c01c80590546214c1fe850102da16e450a818907c21dd43bb80c90cb611fc220886909061234431808b00022512001c52500720314019840500720314001419f8672067a0e5c099056507263f983fe837f142421541558a122a8a0a2c50b0e0d046e00283ba81ef113c2c040e783f2160206fc0a90c0d02ae15b80f6815305b408d400380720a8c0ec80bf0186187412f816d0a4a191c2dc81f70d36171c52c80ab000602a2061c0c30a0a034401c82a311d228543bb866f0c1a31ca068c0b900720a8c29286470b72304c22a89208187219401c80b90546149432385b91826115443740b99ade00e2059c2a3029d01d6228807480a731f402940978a0a08d203ac4b705fd01c60f880de80d334c40d7803f81fe05aa01cc0250072231c467842d00d2233403a83ed11a900e601c8071007e01a469f8d39012e02cc0a283e8807300fc034802519a2025c05c8549086e2b8c01c84c90a5a1ccc3b08bdf124100e605c803f012e01a466880390a5a039c399876117be030a05cc09700d23344038803f004a16845e6810b013e02e4059852d0e6618d42c8891b11fa165c22885d7083502e60388069012e334401f8039004a14b4398873317062df42c880b912562d8444540b98b42042c06883ef111a0ea415288ae812f01c401f8069004a23fc49183790452025a01fc069004a149401f861d017200fc03480250a4a23fc2ea861d0b5a192c2ca854916e900fe03480250a4a055405c803f00d201c401c80b3019905560348071012f025c49440c39266030c49740d190fe240c061c2070c2100fe012803900e201a401f852500ea02e62d6864b0b2e152421b8b74807f222447f8929124a00fc2d08bcd19a2248c085820307de01fc3898633072a242c455833b0456092a059c5a1179a080c03f82c509920f3c1fa407580d2025c038406980e200946428d5700d201d446388d508f6233a03ac06900e2321401c8075002a0344448407580e201a46428369023a030c05e855f0bf202e2034c07101860da408e80bd19560d7401c80b3190a235401288c703ae01d42af844f00d102ce0e581c900e2321400a815480d301c4034898f0ed219bc01c8c8503ae355c1b4810b00ae033405982a9065a0cec55181be82ab355c47883e902a9072e01c807106d2047406180bd0abe07920e4c071190a00e42ba40b380e2030c1b4811d0abe02f40458c850a3600e401285250a5212bc0d78c97080210cc2018a7f0c962caa03ac6e30b6a03ca038c44f039202cc038850500ea03240ef41c9807202cc0388505004a113c29787330d1611e20b8c0ff026102ce01c807500e207c4064852516e6083c059887c80e301d401c883500e22194064839d047d01c603a8039106a33dc2278039106a01d4064807109b60e743b14071807220d41ce8075019200e46a1808900e2111425783cb0bee0332099c929083223c2068c72b11e102e6111892080eb02e403a8477007203440b8888a81a312f423b802501a204cc0b8c1cb11d504ce29687330d1604cc0e4813f8396116a099c1cb10a502e609984bd08ee01d4012803916de034203ac039004a14945b9807503a207c4445817110fa285409f877117fa1a2c05c809f03cb17e406641d788aa03320e8c52500722dcc41a8171035330744294171807202ca038c2d300e105561cc8c730a9a316a09fc57f19b206e2099c2a51159034623b887f01a21a2c3998c7281a320d40e4888a817320d42ab888a80eb21fc0f8885a80e32c3441a4069802a233a024ca150e761dc201cc03907620a5c03480491a7e334447583e11245012601c806907620a5c024807100ea102c27f84bd01a101d601c804900e212c41b8407180d2053c14b83b100e223dc5c388f880e311d4034829711d1012627f803900d2053c1d88297038207640b680250b422c1c5e6803f023a02b410182d705aa040c024807f0bf607941c88d3f00e202e409983c91ad6)))) (q (q (ReplayFast.packedGroup 6 0x10c22b80731b1212940e185f10eea2d645a988a90d8610f4153801d119501660a28151123a04d402c891a828b02cc29081e702830324021820f027f298c465413d8a7e318c29d41238086248448c85930959003e00785210a2e080c09182d50b05010e021849f11d5044e28a84d318ad010e0218521074207a4326849f11da04d402cc5ef053a2f0a021c059093e203c29088e30086079c0648d1311da052c47484570516239a021c49f11c601644078135022604f40128429008612bc099c3330265010e24f8059101e010c68988ec8087127c03988e9004a010c4298bb5043d04f624f88e300b2203c28a84c10aaa23b409e84c511cd04f624f85210a761164473411380b2127c40788e10226238c197813d02aa009209ec523025a203c47188e1027a23b4089832f068213042f88a81094a2a1202cc49f0b7204fc007881b0a4201642898457052e089463d8bf90bf623d422e88e510aa17d40d9850b16b210e45a9405980b2127c47440599036127c471849f0b7211341cb813f093e050402c88ec82830ff428385ed11ce11644ec413f80e2127c47941398bde12ec26c409b8376331427d82930b12026a099c5f1072e174c2c783df06961d4a092c2b104022c0a08ac19f0dd1039e189850f0d25037651a8175155500ce0b680dd066a02ac15880a5065a000401286450066039c0928095022a1d7c5be8a15025f0a94035412589d6339a08ac301174a173c10880a881cf00040128181031e19340628d210e2606fc065403381860cd4055816d014a037407381150065039e0008645066a02ac0b680a50316063c073801b054e037c2d68b630f8628ea031c0cd00c5045e0cd83b2821f119469e403188e600c2008c617020e356a000c0010021040e000858081ef000445d40e78002363206fc00111b103760008ce881a3000448840cb800224b2062c0011261030e000888e8177000441240b9800224d205ac001124d02ce000891e8157000448240a98002234a052c00111610256000886a80d70004477405f80da017c1f9403d87e614e41fa4037800216040f7844d111100964908001126a15e40128001126a116429083a7000224d422c803710da06cc24f88f1126624bc289892907361c62012c89112660e7401280a4806f000449a806b006e02d43564037800224d428b806b001600240c284670a42011401b8123007a0b0c1ac81e9026a0254497893308ba209c48384af09a610dc1f989330796124438d875305750256000893500562482035c001126a119c257851700d624cc32680dd18f6244c478882706660e4c2f88659008610da035c001012a24d423384af0a421204497845d01521b240f4819900d502a600089350a2e0d641d081d5122604e4413811d001e063204ac001126a148428b86ad0126074c198890706b207ac48981e9012a040c07d882706de24ca012c721125e0094413813b17850096000892f126a1c8404584cb178624bc1ce8481026a032c0d78339065a10dc2f780248127145c66140738a260a62038c45909960a2417a40558a261382024c00106f900e62cb8888806700041c740258966196200ac5950b262332001c4b3037d000600a80010172000c0fa81c10a4a02cc6c74015800202e400181f5038200cc00a8d2b101d00560018001017207d401280b30029009605c800303ea000400a8071015600e40d98525104e203c324882307362854653864d0ee2024c40c40158172070464640038006000402a80b90a4a363c3f6807310b6005442983cd06ce21a200ac055000601cc024885a8007030c05480c50006005402a850319560f341bb8025088e2342012c0c301520314012801500aa140c05d80d10916231a068c055018602a4062801500060da436f80ff01b612ac0128001025e077448d40c38006005400080b3879a01c44114003816600e400a80c5029e015430e85250c8e000c224832b018502ce00a814f00020154059880e802b00e4062800100aa140c05c80d103e6005443d40d18ff20abc40540c3919e153c475405785761d4c3aa8b7d0d960d4431d405580aa21b402a80b90a4a00043f684c31b1e01cc42d805710ba0dbc43483cd10a61b4450a87710186212426b84dd18e5030e6b7803880af02e429280011b1e00e4261844f00ae035436f80db02320774251405790a611dc244405580aa02e42928647000200e4655801b00ae209c0628377120e235422780c312260dbc1558933079a23c42dc89fd0ab1030e05c800100ae1494326836d1aae122447882a5116501ce0008073015503062e78144817712e403840b980020b92059ca150ee20c3441040a58eee28e202bc057104d02662d98b8d0a39025e08b8411021e044c4334093901e2054630880a80eb16943394071800201c40a7881500e70a8c012407180e600e4000807106d2042c052882080e700e40008071190a209a038c09700021fb202bc1f3112101566428038806702ac01981f10fd500e601c80010152207c2808075039500e602a82a3004a00e400080a900e61b7c2918815015203dc04c8071015203dc04c8821104612c402b882680e702a400087f880e301cc4174055800202a401980390132039c02a87fb07b60f843fa40558002015400080ab013202a44fa8a1101760c44085881f1046138c03880c908262e1462f83a102cd) (q (ReplayFast.packedGroup 6 0x2cb453283e505e100be520802f14b5013e593818102ee013a022c029008a01ba027ca8b0ad62aaa023c02900de00440148045810e039407580f1145201641538345008a05540de81ff07c501161538059068e0e141a280e50c0200d437681590846331201aca2900b20a9c1f1401180520a8c2dc8005028228a402c82a704be0114224804f00de04f42628035068e0d140bf817505e60fcc39a80470a6e190c3008075002229cc55282db0d4e2a82008c2b1070a0c3c0b1837504ea095c0084047952a2acc590831f0d4e2c5201ac347068a0ac401a83a107c500d615b8949128e097c12e8273144e281c0238034809f050422480051452016415382a300de013c39a83f2809f03e4027817f03162a0c58b80ff025602dc528840f0c11013e07c825f145a060450780ff025604b405b8215140e289c2078c8e808b00a415185b9028201140388050808b0a8c15381410b7200a4022825f00ee28d406e8b1b02fe2a2c027831f188601ea03bc02900e31164037c01d019901860f383e2808b011461480dd01d211646bc404581f2302418d804500a328d40c58b26808b03a422c8cae80530a8c2dc8005054e097c5678981008a014456d80f101d2287c52e804b00522af460483190636046c037405193020a9c151825f00c2287c0148abd0e6a302418c831b15aa046c028806f98862ada014c02904be013c03b8c430cca2adc5ed827904f629241758ae880c303ac0728060808b001415185b9159e050412f8a9b00de0114562406f82f6287c031c0f101d6039456d806194922974017c02f081e024405386710b0d011615185b902820114078802d0a722bca022c2a30b722bcc15185b915b600145678059054e097c3218347071a01d415b8045040a0a0413d8a49156e03dc023cbcf0db1011603787a8805b2b8450f817d153500ae5708ac50322287a006c4e50a4d00160028a2900b20a9c15183e310ee0d0c44e4005800a03a422b84590d9207ac1b281c8800b00ac03081bb00b20a9c006834507420d1c1c282b117820f1429081e9000a07fc02282ef0c9a0a8c2dc813d0aa6041c3178537021d003601580050a420504514805900c2003413e80eb016e038c19886c903ce0d8c22180fb18ba0ba4038400d80c200ac0028521028228a402c82a7008e0394031800d0a6e145403c812303d2110c35e802c80f3327c1e98603008a00b61d7855b150e05fc518400d8a4206ec29e86430c2e01e41e284fb015e09d42b282c100de0f042628603001a011418583af0b9a05bc0f1802c815f0e3430b85210376048c10281e90936041a031c5210279011e29080f3008e079a030c521054e002c00c80af01a6042407980478b9204f2015c2a30b7202fc15385210ae600140a08a2900b20544321838d0b4a0a141b584430056044c0b0834500c60ebc10b8a82805728a400285210ae6054402c80730c86110c05f85a5071a0a141b582a7028a03cc0698141098a0efc0ff834500c601c2002c521054e0a8c002827904f609c413b856d008e09042a0802b198a315c29e80610b720f1c3d383dd057e190c2fd857b02e500ae01583c682a302fc0f486430b4a048a0a2c0e50b92079a0a0c0590b55048e1ac8ce481ef2b3c01a8ab680e317ec1e4820b002e28bc0bf8a8480c70d1417340598246018c1c280710272050407b845900b20a8c28a8aff028a0bdc1fc414595fe116407983f9099e0f0462e854a8247050409c80f708b2319a034c593086a087a031c071027228a407b814100b20a9c2bc8063067e01a40d84063854601640a080f7027228a422c812318ce0e3457f8145035634c41fc82f7008a0be4031414595fe0e3422c81530756018c1fc800b04aa1e9c1e085a30509048e07b813909c6048a038c13900e203de15380f7003a050402c82a3019a221c0a288e7046e24620a2c457017e1be40a280f3099e2ad20a0c1390996298a09cc2a70149043e5b885bf16b5042616a86ec813324644738099110d01e61c6859d062d018e62b8c8880b301e40a0810f0a2a0164084808b010a04e40a881a300c5054609c8141021e145402c838d01e20394075808b010a01fc15382a3027a053c27684f3037a16a434e815d1a7a052417383a5023504e60a080e501d603c40d38139029e06f203cc141021e145403c805981e2016462b40798116043c0a080f10a2a31ec03c88631236033448e824511f9018e1c680eb01e20ed41768463194a09b40318918821f050407280eb01e2022c321853f00b2069c0d1819d02aa06f40a88385021d05462a4843702a10556273870282a3033457b414f89ce1bd20a5c88911d22494382890a828b144c6918b34821f021403f85a90d3a043a084c14101e214fc0ce81a301ca03ac28a838d0a7a2f7419484ed09de168c13a809d0b52042469e82b50bc9050604582a701ed04e6042807f0d3a03c40458117034e1394276853b0165014e1b0805282471164265813c811f32143214067866a04e202cc07f010a06740d180eb01ca019a00ec01d01660e840a086c8803b02cc0a2849f1212016440e85b9011e007448e8d131235023e05985150a26048a00ec15f02b602cc021801d1232053c3b8814b17aa027c047818d1196218c2cb837f17c9053e5c78908829702cc02185210ee21dd45ea865b0be603242c18863037204fa00ec0b31212) (ReplayFast.packedGroup 6 0x15a004c00b0012143c0d5811f067d00f60008459054a00f2026c545007f2fac677804c807b003c2fd83c90b72052c2268b58806b00040818035011200f400e84590996014c00781af00c601b401f4039807221ea037c11d0d5900d6081802d0069019641f88af115622b444d82fd113d00d60818001008600d202ac0010087132c00e4035820606bc01a800f00c603fc0b5806d00860074000845907e201461628c66808700040d7800f00c603fc0b58065000a07b402180f2806b0004081803500871164454403d8206000400b803580a20002007c001001e005e22c801c801f003c038803500d2010c0008521000a16e409e801d011a0a2c26580770c86015400b83a100f21b24039806e802f06cc21483c90bf6005c5ac803d1042208c21d850b046501e629083a10d9207a40ac80d680ab0004290813d006a16e403b85370c860074265828b00d202340078071000a040c00b83a10d9207a4069807300f201ec1c4812d0b7e015203dc6170a4206ec102810709ea0f1404d875c80e700041d086c90c2e18b403d8143198a04b40398a83141e062c53c4017879217ec00b8a3d02ea05fc5588a930c46084a03dc0010a4206ec1d082cb0d9206dc0f4407995d228dc0c5817502fe2ccc5568a8f0c4604b419b821280ef000429080050ae614f428a85ad002a2dc2037c0c9007b083c405400f800201bc233820d0c8616845838bcd0ade321400780eb066202b437680fb01fe343c26982c5007901c6002884900860004038844908ae13dc4324071800a21240008071004a16540218643073615cc52b801110c901c600288490086000428a8c5700e20e8410c86c880e3010c1cd800510920934000885d171e1dd4361828f01921bb409a807700e221a203bc043171e1dcc5e88bc310cd00560028015004901d62db83ad0e5901c6262801c80df000428b852101de03a42c1404d9aca03ca024c509009900ce126851d06461a5a014cbdf0ece194403840218712185c289845705620ce4037819f00ea028c0ca842f086218a40aa4011889a1702000c011019601240028029004200042d680df004a02d428483810c4a1d9c35d81b917ca025404f82c9020600cc1c38129039e04842e984c10c962dd45b1867f166d008609780a48023008400880c300ee00140548c71012901de00d8048805b022c00e400d8342145c0e9835b0d5a069c07680ad001a00b203ac339022901ce0e0809680e314341b9406f86720492007c11d001d010e0218010805700ac6ad406b83660c12003c1fd000d01a600282a880c706c40b4810280c316e41e48b648027006400980e080af0fe400e4055946a2b6c0bf8a8a80a70fdc00e404787e6007201bc4210b9e00da022c5ef0976196201bc335097617bc02b401d803a03340238045006d011e023801d110d011e0ec80cd008a02cc02384c703b20334059851f008a242402a88630be232f43b88b350d16246458e813e808b1efc059805510c60074066888700c2248402988fd00c6247448d80450ed6207408584c70359018e00e80611242221c02a8b5110c501860598063103a007406680610a2a31ec48e85ef002e221c1e886cd1702099456d4063803a221c1ce80cd00aa218c31e83430ee2239c34582a3119615dc48d4061803a221c06680b300aa218c22b8919046e121447382a31195015602a8c851242006c47e8061110e246c588898e80c301540598c85124232ac1ac829700e61e0440e84af1236134c09a81610266242202cc2670baa1d5a02acaaf11ce2464037801d046e221a028c51f098e04f2027c88d03de21a2023c81d12122e7c443404590c6246c6838920806f17ec48b8016806b127c008402f826e0ab4086846101f900b603f811680571454000401180420014054859507020044035801d055202341464011802200a600280a88023036c01083cd0dbe00740628029017600b4068802b012a004405a80d503ba0462016c0210b5e1ce41b780b50ee202ac3b0801b174a0252014c5bd029a051c06885af005202d2015c4eb009100a60c385f88043000405c40118a2202840344005827200140a082a30b7200442778521005200bc01a802115b61164299802d026a0262010c0110056008415185b90a4200d412f8449191e2adc13d87a880570044290803500420a8c2dc802b15b610342078ae905022922015c1410022147c29080350052008427984f1054616e402c80ef0a662924016802b082a05941848ae9061e09fa017c45700a900a601080110a4213bc15185b9000a0504514805904be03c407580e500aa018c0178a5314d200a420a803703de076c2048852806f32b443e4029805207bc444402f806e1134432402990ae033c41b40218022148428f84ef054616e40028141145201645678021146603c407580e51686299c0de80290dce10f45a04029810200a45a3818302f200ba014c535169900860bf817515122aa43118bac80230a8c2dc8005028228a402c8029002201140108b22808b06040bb818b15122aa42b58a328043004401482a30b7200140a08a2900b20a9c12f8045146605fc0ba8a89155230a407f8b19063e04b40958b01056e00845c5855c805f2a2407f8aa8802300a403782a700b228a40a082a30b7200a400880f1008e013c07280eb04be021c028802f183e0182028c1830302))) (q (ReplayFast.packedGroup 5 0x166400d80090b1a004c00b8015058a10842e7813b09761b1c0c5801d0b7e017c50b40178036003c00280388027006c0078005007224ec004400d83de06a442440098002002402180051016003c3fc8b0d0eea1b0c02e880f054a2012004c00f00121fe40048005100a202c1528c1d101d0026004800d00260a940008457166a0064018851318f60014633802100560b7c2fd83c90046014c25385bf16b1004e0008457002e02c407180310a2631ec03485b9178a004c08f80830bf60f245378b59087a2d4a016c03310a5006600b800108ae00c41188056802f000422b80310a2631ec37c80f30032050c034833d002e06bc158800108ae14fc59a84f309e2001401640318002115c0a7851301d6022c042805a805b319c238838906ea0c7459740198002115c37c80f302862cd427984f10a2631ec00780d501b20a6c08f81ab01ce0e246334017801e0a9419e8243035d004e5e2833d1692047a006c0010012115c00e808b038e0034034801306d202f408e855f0bf1004e034801d0002115c63380170116000422b81c7166a13cc278853f0bf21be43168012802f00042898457003a01a40458c7b038e038c00b81af03560cfc698805300fa1c545f5847d0dc1005e0d2833f02e206c2009c2930536157c1ba8101020a06aa006c009001a000422b808f0a7d00361528001001216e400e808b0a26115c63d81c7001e00340d781ab038a09241e485fb16b204c42df8013004608c42fc400d854a000400485b90a26115c002814f003a022c63d81c70806003c029807d00da0f641258beb0676065c2a8816b0792018407a8b13152600c45bb40098002040c0048035007e003400b8018803f165c4554019803e001401680eb00ae010406380190076055c536403b805a007c07580570082014c02b8005007900b601d802d01e500ee00f8001000a039402b805300a206ac01d83d507820a2c0264051800a007c0ab8064803f007c000801d08b2014402b401f8002039407580f1010a01fc161806f029e007c1ae809c80ab165c47f403f820600b40818009067200d400681af02ae00fc02a807d00a5015600b8000807f0ce40d7815300c6047c093814902ae01a41cf855f04b2301c36682a0807b01341e0403582060154004803502060cec158801d011200045e2845918ce0fe41c487a71a8900d608180090676015404183c3003a000422c853f0112018c32182b908de0fe2004c009001b015408140098002005c08180350012000429f800d00ae0b1432140098012002e00e85790001002600e8035020600f40048545000211640458005007e014a004c00f0002116404580090782) (q (ReplayFast.packedGroup 4 0x1a3401587170181004e0078005002621ea00ac009000f04ec007800302da001449d81ef07c62124152802c8007000c0048015002e00646428bcd0b42027c085801b054a0cd409d81b509760e7451c8045003e001a00dc5a102162f3404f8c8500120cd409d81b509760e7400d88e9147201142cb80078ee21dcc3bb85d117aa00bc13486870d3209ac1278251032607840258006803716840858bcd01d60de4004828d0b1a00da00cc0030012005409d80670049000e0048015002e04ec001801904360a9401988e08033006400180150036009402489008037000c00b8c85179a015404f8d2f11c20a9444f40198006002400a80170f6a04ec000851709760d341a483771956074c16180550216027c2f78a390ee21dcc5ea868717a209ac0c98493004e137c22f8074802f000c00288c70012005419a84bb000a17bc1ce86590bae233a00ac00f0bde000c43f800510f6002425d801500b200e46428024802b003c002887b06f2002425d85ef00b200945e6809f002734bc008c56110f9000e007801b0026000c44485ef0c6e2ef400840038026000435a809f0126042c00d8015004a005c2e980030a1230e200bc005124600a4467401580021ad407580ef00360b14004813b09762d843b98bd1092a0f2c023401380021ad407580ef0a2e) (ReplayFast.packedGroup 3 0x2c000800f000a001c44688d100060094642858b1249000e000800b125600144688381001e1d34001875e800f003c00480010016013c4348001000a002c468892b001215dc344800f00072df42b44001800600240028001127607bc41f82a5001900060008003001e0014012883510f62e943af8b7d19d60042000c001000e115c00780090006005c00a8835111600640d9850b022221f41cd858504660edc1fd86ce800f00240038003001e004c41a4019801e1582009c00f000a21ec1bf8039111202840094017800203bc04f8515000600240078005002a20d443d837f0026163401c888b0a16044403581cd10fe))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21043 : (runProg 6 (evenMask 217) (s21043,get4 s21043 0) p21043).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1.H2 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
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
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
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
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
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
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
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
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1498 := (m.upC 28 1 [12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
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
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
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
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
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
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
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
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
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
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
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
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4425 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6013 := (m.poolC false [3, 54] [12] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6021 := (m.poolC false [3, 58] [12] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6333 := (m.poolC false [15, 54] [12] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [12] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6393 := (m.poolC false [17, 58] [12] 0 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6613 := (m.poolC false [39, 54] [12] 0 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6649 := (m.poolC false [43, 63] [12] 0 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6697 := (m.poolC false [54, 63] [12] 0 0 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  intro h32 h39 h52 h56 h60 h63 h64 h72 h80 h88 h96 h103 h106 h120 h124 h127
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u24 := (R u88 Z1201 88)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u63 (R u45 (R u39 Z2396 39) 45) 63)
  have u49 := Z2488
  have u113 := Z2489
  have u116 := (R u52 Z2628 52)
  have u51 := (R u60 (R u56 (R u52 Z2633 52) 56) 60)
  have u50 := (R u60 (R u56 (R u52 Z2639 52) 56) 60)
  have u36 := (R u60 (R u56 (R u52 Z2645 52) 56) 60)
  have u20 := (R u60 (R u56 (R u52 Z2646 52) 56) 60)
  have u55 := (R u63 (R u56 (R u39 Z2795 39) 56) 63)
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have good : Claims4 f s21043 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4939 u20 20),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u113 (R u65 Z866 65) 113),Z6704,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,(R u109 Z1906 109),(R Z3051 u127 127)⟩,⟨⟨(R u72 Z174 72),(R (R Z5247 u32 32) u96 96),(R u72 Z174 72),(R u72 Z174 72)⟩,⟨(R u88 Z1137 88),Z7241,(R u88 Z1137 88),(R u88 Z1137 88)⟩,Z2189,Z3422⟩,⟨⟨(R u65 Z440 65),(R (R (R Z5601 u32 32) u96 96) u106 106),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1377,(R Z7527 u55 55),Z1377,Z1377⟩,(R u45 Z2331 45),Z3674⟩,⟨⟨Z577,(R (R Z6334 u55 55) u80 80),Z577,Z577⟩,(R u29 Z1509 29),(R u113 Z2708 113),(R (R Z4080 u32 32) u96 96)⟩⟩,⟨⟨⟨Z35,(R (R (R Z5005 u32 32) u96 96) u106 106),Z35,Z35⟩,⟨(R Z957 u20 20),(R Z6791 u80 80),(R Z957 u20 20),(R Z957 u20 20)⟩,Z1960,(R (R Z3180 u61 61) u64 64)⟩,⟨⟨Z267,(R (R Z5342 u20 20) u36 36),Z267,Z267⟩,⟨Z1200,(R Z7316 u55 55),Z1200,Z1200⟩,Z2223,Z3488⟩,⟨⟨Z491,(R (R (R Z5715 u32 32) u36 36) u96 96),Z491,Z491⟩,⟨Z1407,(R (R Z7629 u55 55) u64 64),Z1407,Z1407⟩,(R u109 Z2412 109),Z3722⟩,⟨⟨Z605,Z6440,Z605,Z605⟩,(R u93 Z1591 93),Z2777,(R (R (R Z4272 u20 20) u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5081 u20 20) u106 106),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u88 Z1021 88),(R Z6913 u55 55),(R u88 Z1021 88),(R u88 Z1021 88)⟩,(R (R (R u39 Z1998 39) u47 47) u55 55),(R (R (R Z3311 u120 120) u124 124) u127 127)⟩,⟨⟨Z290,(R Z5388 u20 20),Z290,Z290⟩,⟨Z1323,(R (R Z7422 u64 64) u80 80),Z1323,Z1323⟩,(R u60 Z2258 60),Z3538⟩,⟨⟨Z533,Z5996,Z533,Z533⟩,⟨(R (R Z1462 u96 96) u124 124),(R Z7737 u55 55),(R (R Z1462 u96 96) u124 124),(R (R Z1462 u96 96) u124 124)⟩,(R Z2487 u80 80),Z3803⟩,⟨⟨Z671,(R Z6556 u55 55),Z671,Z671⟩,(R Z1759 u106 106),(R (R u56 (R (R Z2864 u24 24) u55 55) 56) u64 64),(R (R (R Z4515 u32 32) u36 36) u96 96)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z5132,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1105,(R (R Z7081 u64 64) u80 80),Z1105,Z1105⟩,(R u45 Z2096 45),Z3341⟩,⟨⟨(R Z352 u103 103),(R (R Z5510 u32 32) u96 96),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1351,(R (R Z7470 u55 55) u80 80),Z1351,Z1351⟩,(R (R (R u45 Z2312 45) u47 47) u61 61),Z3613⟩,⟨⟨Z557,Z6192,Z557,Z557⟩,⟨(R u93 Z1488 93),Z7825,(R u93 Z1488 93),(R u93 Z1488 93)⟩,(R u113 Z2521 113),Z3874⟩,⟨⟨(R Z750 u47 47),Z6636,(R Z750 u47 47),(R Z750 u47 47)⟩,Z1849,(R Z2994 u124 124),(R Z4595 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4946 u20 20),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z900,(R Z6749 u80 80),Z900,Z900⟩,Z1928,(R u60 (R u52 Z3061 52) 60)⟩,⟨⟨(R u72 Z184 72),(R (R Z5259 u32 32) u96 96),(R u72 Z184 72),(R u72 Z184 72)⟩,⟨Z1160,(R Z7253 u55 55),Z1160,Z1160⟩,Z2199,Z3451⟩,⟨⟨Z455,(R (R (R Z5653 u32 32) u36 36) u96 96),Z455,Z455⟩,⟨Z1389,(R Z7542 u55 55),Z1389,Z1389⟩,(R u45 Z2335 45),Z3680⟩,⟨⟨Z581,(R Z6344 u80 80),Z581,Z581⟩,(R u93 Z1533 93),(R u113 Z2726 113),(R (R Z4147 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z5014 u36 36) u106 106),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z967,Z6809,Z967,Z967⟩,Z1967,Z3195⟩,⟨⟨(R Z271 u8 8),(R (R (R (R Z5363 u20 20) u32 32) u36 36) u96 96),(R Z271 u8 8),(R Z271 u8 8)⟩,⟨(R (R (R u88 Z1249 88) u96 96) u120 120),(R Z7358 u55 55),(R (R (R u88 Z1249 88) u96 96) u120 120),(R (R (R u88 Z1249 88) u96 96) u120 120)⟩,Z2235,Z3495⟩,⟨⟨Z502,(R (R Z5723 u32 32) u96 96),Z502,Z502⟩,⟨Z1411,Z7710,Z1411,Z1411⟩,(R (R Z2456 u47 47) u64 64),Z3738⟩,⟨⟨(R Z612 u80 80),Z6500,(R Z612 u80 80),(R Z612 u80 80)⟩,(R u49 (R u1 Z1675 1) 49),(R Z2782 u120 120),(R Z4277 u20 20)⟩⟩,⟨⟨⟨Z88,(R (R Z5091 u32 32) u96 96),Z88,Z88⟩,⟨(R u88 Z1032 88),(R (R Z6942 u55 55) u80 80),(R u88 Z1032 88),(R u88 Z1032 88)⟩,Z2030,(R (R (R (R Z3315 u96 96) u120 120) u124 124) u127 127)⟩,⟨⟨Z300,(R (R Z5443 u32 32) u96 96),Z300,Z300⟩,⟨Z1330,(R (R Z7443 u64 64) u80 80),Z1330,Z1330⟩,Z2277,Z3563⟩,⟨⟨Z541,(R Z6016 u55 55),Z541,Z541⟩,⟨(R u29 Z1468 29),Z7761,(R u29 Z1468 29),(R u29 Z1468 29)⟩,(R u113 Z2508 113),Z3827⟩,⟨⟨Z694,Z6576,Z694,Z694⟩,(R Z1763 u106 106),(R u113 Z2927 113),(R (R Z4520 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z5142 u32 32) u96 96),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1117 u24 24),(R Z7148 u55 55),(R Z1117 u24 24),(R Z1117 u24 24)⟩,Z2138,Z3355⟩,⟨⟨(R u88 (R u72 Z389 72) 88),(R (R Z5533 u32 32) u96 96),(R u88 (R u72 Z389 72) 88),(R u88 (R u72 Z389 72) 88)⟩,⟨Z1355,(R (R Z7479 u55 55) u80 80),Z1355,Z1355⟩,(R u109 Z2316 109),Z3635⟩,⟨⟨Z563,Z6224,Z563,Z563⟩,⟨(R u93 Z1492 93),Z7830,(R u93 Z1492 93),(R u93 Z1492 93)⟩,(R u113 Z2556 113),Z3878⟩,⟨⟨(R Z773 u80 80),(R Z6649 u64 64),(R Z773 u80 80),(R Z773 u80 80)⟩,Z1857,Z2999,Z4687⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4972 u106 106),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z920,Z6766,Z920,Z920⟩,Z1939,(R u60 Z3068 60)⟩,⟨⟨(R u1 Z195 1),(R (R Z5266 u32 32) u96 96),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u88 Z1175 88),Z7285,(R u88 Z1175 88),(R u88 Z1175 88)⟩,(R Z2211 u47 47),Z3456⟩,⟨⟨Z472,(R (R Z5658 u32 32) u96 96),Z472,Z472⟩,⟨Z1393,Z7559,Z1393,Z1393⟩,(R u45 Z2339 45),Z3688⟩,⟨⟨Z585,Z6370,Z585,Z585⟩,Z1553,(R u56 Z2737 56),Z4195⟩⟩,⟨⟨⟨(R u1 Z43 1),Z5027,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z983,(R Z6838 u64 64),Z983,Z983⟩,Z1973,Z3207⟩,⟨⟨(R u72 Z277 72),(R (R (R Z5368 u20 20) u32 32) u96 96),(R u72 Z277 72),(R u72 Z277 72)⟩,⟨(R u93 Z1281 93),(R Z7393 u55 55),(R u93 Z1281 93),(R u93 Z1281 93)⟩,Z2243,Z3503⟩,⟨⟨(R Z510 u106 106),(R (R Z5738 u32 32) u96 96),(R Z510 u106 106),(R Z510 u106 106)⟩,⟨(R u60 Z1417 60),Z7716,(R u60 Z1417 60),(R u60 Z1417 60)⟩,(R (R Z2460 u47 47) u64 64),Z3758⟩,⟨⟨(R Z617 u80 80),(R Z6520 u55 55),(R Z617 u80 80),(R Z617 u80 80)⟩,(R u113 (R u65 Z1701 65) 113),(R Z2786 u120 120),(R (R Z4378 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z5103,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u29 Z1051 29),(R Z6988 u55 55),(R u29 Z1051 29),(R u29 Z1051 29)⟩,(R u56 Z2044 56),Z3319⟩,⟨⟨(R Z321 u8 8),(R (R Z5458 u32 32) u96 96),(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1342,(R Z7451 u80 80),Z1342,Z1342⟩,(R (R Z2291 u106 106) u124 124),Z3572⟩,⟨⟨Z545,Z6036,Z545,Z545⟩,⟨(R u29 Z1473 29),Z7789,(R u29 Z1473 29),(R u29 Z1473 29)⟩,(R u113 Z2512 113),Z3854⟩,⟨⟨(R Z719 u80 80),Z6596,(R Z719 u80 80),(R Z719 u80 80)⟩,(R Z1812 u103 103),(R u60 Z2950 60),(R (R Z4530 u32 32) u96 96)⟩⟩,⟨⟨⟨Z141,(R Z5158 u106 106),Z141,Z141⟩,⟨(R u88 Z1122 88),Z7177,(R u88 Z1122 88),(R u88 Z1122 88)⟩,Z2151,Z3375⟩,⟨⟨(R u88 (R u72 Z398 72) 88),(R (R Z5540 u32 32) u96 96),(R u88 (R u72 Z398 72) 88),(R u88 (R u72 Z398 72) 88)⟩,⟨Z1359,(R (R Z7484 u55 55) u80 80),Z1359,Z1359⟩,(R u109 Z2320 109),Z3642⟩,⟨⟨Z567,Z6260,Z567,Z567⟩,⟨(R u93 Z1497 93),(R (R Z7845 u55 55) u64 64),(R u93 Z1497 93),(R u93 Z1497 93)⟩,(R u113 Z2613 113),Z3882⟩,⟨⟨Z781,Z6681,Z781,Z781⟩,Z1866,(R u63 (R u60 Z3006 60) 63),Z4912⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4991 u32 32) u96 96),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z932,(R Z6775 u55 55),Z932,Z932⟩,Z1946,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨(R u65 Z227 65),(R Z5296 u106 106),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u88 Z1181 88),(R Z7298 u80 80),(R u88 Z1181 88),(R u88 Z1181 88)⟩,Z2217,Z3465⟩,⟨⟨Z481,(R (R (R Z5708 u32 32) u36 36) u96 96),Z481,Z481⟩,⟨Z1400,(R Z7593 u55 55),Z1400,Z1400⟩,(R u109 Z2363 109),Z3715⟩,⟨⟨Z595,Z6412,Z595,Z595⟩,(R u29 Z1567 29),Z2754,(R (R Z4212 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5066 u106 106),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z988,Z6876,Z988,Z988⟩,(R u39 Z1978 39),(R (R u63 (R (R Z3233 u55 55) u61 61) 63) u64 64)⟩,⟨⟨(R u72 Z286 72),(R (R Z5376 u20 20) u36 36),(R u72 Z286 72),(R u72 Z286 72)⟩,⟨Z1315,(R Z7409 u80 80),Z1315,Z1315⟩,Z2249,Z3528⟩,⟨⟨Z518,Z5805,Z518,Z518⟩,⟨Z1442,(R Z7728 u55 55),Z1442,Z1442⟩,Z2478,Z3765⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z6536,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,(R (R Z1735 u36 36) u50 50),(R (R (R Z2837 u103 103) u120 120) u127 127),(R (R Z4427 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z5109,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u93 Z1082 93),(R (R Z7033 u55 55) u64 64),(R u93 Z1082 93),(R u93 Z1082 93)⟩,(R u72 Z2074 72),Z3333⟩,⟨⟨(R u72 Z332 72),Z5476,(R u72 Z332 72),(R u72 Z332 72)⟩,⟨Z1346,(R Z7463 u80 80),Z1346,Z1346⟩,(R u45 Z2298 45),Z3589⟩,⟨⟨Z550,Z6084,Z550,Z550⟩,⟨(R u93 Z1484 93),(R Z7813 u55 55),(R u93 Z1484 93),(R u93 Z1484 93)⟩,(R u113 Z2516 113),Z3861⟩,⟨⟨Z724,(R Z6613 u55 55),Z724,Z724⟩,(R Z1817 u103 103),Z2965,(R (R Z4535 u32 32) u96 96)⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),(R (R Z5198 u20 20) u36 36),(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨(R u88 Z1133 88),(R (R Z7198 u55 55) u80 80),(R u88 Z1133 88),(R u88 Z1133 88)⟩,Z2157,Z3384⟩,⟨⟨(R u1 Z414 1),Z5575,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1369,(R (R Z7488 u64 64) u80 80),Z1369,Z1369⟩,(R u109 Z2325 109),Z3649⟩,⟨⟨Z572,(R Z6300 u80 80),Z572,Z572⟩,⟨(R u29 Z1505 29),(R (R Z7851 u55 55) u64 64),(R u29 Z1505 29),(R u29 Z1505 29)⟩,(R u113 Z2617 113),Z3886⟩,⟨⟨(R (R Z802 u8 8) u32 32),(R Z6694 u55 55),(R (R Z802 u8 8) u32 32),(R (R Z802 u8 8) u32 32)⟩,(R Z1870 u116 116),(R (R Z3047 u124 124) u127 127),(R (R Z4926 u32 32) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4940 u20 20),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u113 (R u65 Z872 65) 113),(R Z6708 u64 64),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,(R Z1920 u103 103),(R u60 (R u52 Z3054 52) 60)⟩,⟨⟨Z175,Z5249,Z175,Z175⟩,⟨Z1140,(R Z7244 u55 55),Z1140,Z1140⟩,Z2191,Z3424⟩,⟨⟨(R u65 Z441 65),(R (R Z5602 u32 32) u96 96),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1380,Z7531,Z1380,Z1380⟩,(R u45 Z2332 45),Z3675⟩,⟨⟨Z578,(R (R Z6336 u55 55) u80 80),Z578,Z578⟩,(R u29 Z1510 29),(R u113 Z2713 113),Z4087⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z5006 u32 32) u96 96),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z959 u20 20) u51 51),(R (R Z6792 u64 64) u80 80),(R (R Z959 u20 20) u51 51),(R (R Z959 u20 20) u51 51)⟩,Z1961,(R (R Z3181 u61 61) u64 64)⟩,⟨⟨(R Z268 u8 8),(R Z5343 u20 20),(R Z268 u8 8),(R Z268 u8 8)⟩,⟨(R u88 (R u72 Z1230 72) 88),Z7323,(R u88 (R u72 Z1230 72) 88),(R u88 (R u72 Z1230 72) 88)⟩,Z2224,Z3489⟩,⟨⟨Z496,(R (R (R Z5718 u32 32) u96 96) u106 106),Z496,Z496⟩,⟨Z1408,(R Z7693 u55 55),Z1408,Z1408⟩,(R u109 Z2421 109),Z3733⟩,⟨⟨Z606,Z6444,Z606,Z606⟩,(R u93 Z1593 93),Z2778,(R (R Z4274 u20 20) u36 36)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5086 u20 20),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1023,(R Z6936 u80 80),Z1023,Z1023⟩,(R (R (R u39 Z2001 39) u47 47) u55 55),(R (R (R (R Z3312 u96 96) u120 120) u124 124) u127 127)⟩,⟨⟨Z291,(R (R Z5401 u20 20) u106 106),Z291,Z291⟩,⟨Z1324,(R Z7437 u80 80),Z1324,Z1324⟩,(R u60 Z2261 60),Z3540⟩,⟨⟨Z534,Z6012,Z534,Z534⟩,⟨(R Z1463 u124 124),(R Z7744 u55 55),(R Z1463 u124 124),(R Z1463 u124 124)⟩,(R (R (R u49 Z2505 49) u50 50) u51 51),Z3806⟩,⟨⟨Z682,Z6560,Z682,Z682⟩,(R Z1760 u106 106),Z2893,(R (R (R Z4516 u32 32) u36 36) u96 96)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R (R Z5138 u32 32) u36 36) u96 96),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1112,Z7087,Z1112,Z1112⟩,(R u109 Z2122 109),Z3351⟩,⟨⟨(R u88 (R u72 Z382 72) 88),(R (R Z5521 u32 32) u96 96),(R u88 (R u72 Z382 72) 88),(R u88 (R u72 Z382 72) 88)⟩,⟨Z1352,(R Z7471 u80 80),Z1352,Z1352⟩,(R u109 Z2313 109),Z3620⟩,⟨⟨Z560,Z6204,Z560,Z560⟩,⟨(R u93 Z1489 93),(R Z7826 u64 64),(R u93 Z1489 93),(R u93 Z1489 93)⟩,(R u113 Z2553 113),Z3875⟩,⟨⟨Z767,(R Z6640 u55 55),Z767,Z767⟩,Z1851,(R (R Z2995 u106 106) u124 124),(R Z4596 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4955 u32 32) u96 96),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z904 u20 20),Z6753,(R Z904 u20 20),(R Z904 u20 20)⟩,Z1930,(R u60 Z3062 60)⟩,⟨⟨(R u72 Z185 72),(R (R (R Z5261 u32 32) u96 96) u106 106),(R u72 Z185 72),(R u72 Z185 72)⟩,⟨Z1165,(R Z7268 u55 55),Z1165,Z1165⟩,Z2203,Z3452⟩,⟨⟨Z459,(R (R Z5654 u32 32) u96 96),Z459,Z459⟩,⟨Z1390,Z7543,Z1390,Z1390⟩,(R u45 Z2336 45),Z3682⟩,⟨⟨Z582,(R (R Z6346 u64 64) u80 80),Z582,Z582⟩,(R u93 Z1534 93),Z2731,(R (R Z4148 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z5015 u36 36),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z970,Z6832,Z970,Z970⟩,Z1969,Z3197⟩,⟨⟨(R Z273 u8 8),(R (R (R Z5364 u20 20) u32 32) u96 96),(R Z273 u8 8),(R Z273 u8 8)⟩,⟨(R u29 Z1255 29),(R Z7373 u55 55),(R u29 Z1255 29),(R u29 Z1255 29)⟩,Z2237,Z3496⟩,⟨⟨(R Z507 u106 106),(R (R (R Z5732 u32 32) u96 96) u106 106),(R Z507 u106 106),(R Z507 u106 106)⟩,⟨Z1412,(R Z7711 u64 64),Z1412,Z1412⟩,(R Z2457 u47 47),Z3739⟩,⟨⟨(R Z613 u80 80),Z6504,(R Z613 u80 80),(R Z613 u80 80)⟩,(R u49 (R u1 Z1678 1) 49),(R Z2783 u120 120),(R Z4280 u20 20)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z5093,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z1039 u116 116),(R Z6944 u80 80),(R Z1039 u116 116),(R Z1039 u116 116)⟩,(R u39 Z2032 39),(R (R (R Z3316 u96 96) u120 120) u124 124)⟩,⟨⟨Z314,(R (R (R Z5454 u32 32) u36 36) u96 96),Z314,Z314⟩,⟨Z1333,(R Z7445 u80 80),Z1333,Z1333⟩,Z2286,Z3564⟩,⟨⟨Z542,Z6020,Z542,Z542⟩,⟨(R u29 Z1469 29),(R Z7764 u55 55),(R u29 Z1469 29),(R u29 Z1469 29)⟩,(R u113 Z2509 113),Z3829⟩,⟨⟨Z695,Z6584,Z695,Z695⟩,Z1765,(R u113 Z2933 113),(R (R (R Z4526 u32 32) u96 96) u106 106)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z5143 u32 32) u96 96),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1118 u24 24),(R Z7157 u64 64),(R Z1118 u24 24),(R Z1118 u24 24)⟩,Z2144,Z3357⟩,⟨⟨(R u88 (R u72 Z391 72) 88),(R (R (R Z5535 u32 32) u96 96) u106 106),(R u88 (R u72 Z391 72) 88),(R u88 (R u72 Z391 72) 88)⟩,⟨Z1356,(R Z7481 u80 80),Z1356,Z1356⟩,(R u109 Z2317 109),Z3637⟩,⟨⟨Z564,(R Z6236 u80 80),Z564,Z564⟩,⟨(R u93 Z1493 93),(R Z7831 u64 64),(R u93 Z1493 93),(R u93 Z1493 93)⟩,(R u113 Z2557 113),Z3879⟩,⟨⟨(R Z774 u80 80),(R Z6652 u64 64),(R Z774 u80 80),(R Z774 u80 80)⟩,Z1859,(R u63 (R u60 Z3000 60) 63),Z4908⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4977,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z924,Z6768,Z924,Z924⟩,Z1940,(R u60 (R u52 Z3072 52) 60)⟩,⟨⟨(R u1 Z206 1),(R Z5278 u106 106),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u88 Z1177 88),(R Z7288 u55 55),(R u88 Z1177 88),(R u88 Z1177 88)⟩,(R Z2212 u47 47),Z3458⟩,⟨⟨Z475,(R (R Z5661 u32 32) u96 96),Z475,Z475⟩,⟨Z1394,(R Z7562 u55 55),Z1394,Z1394⟩,(R u109 Z2357 109),Z3707⟩,⟨⟨Z589,Z6372,Z589,Z589⟩,(R u29 Z1564 29),(R u56 Z2748 56),Z4203⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z5036 u106 106),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z984,(R Z6844 u55 55),Z984,Z984⟩,Z1974,Z3208⟩,⟨⟨Z281,(R (R (R Z5371 u20 20) u32 32) u96 96),Z281,Z281⟩,⟨(R u93 Z1286 93),(R (R Z7394 u55 55) u64 64),(R u93 Z1286 93),(R u93 Z1286 93)⟩,(R u60 Z2245 60),Z3505⟩,⟨⟨(R Z511 u106 106),(R (R Z5741 u32 32) u96 96),(R Z511 u106 106),(R Z511 u106 106)⟩,⟨(R u60 Z1423 60),(R Z7723 u55 55),(R u60 Z1423 60),(R u60 Z1423 60)⟩,Z2466,Z3759⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z6524,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,(R u113 (R u65 Z1704 65) 113),(R (R (R Z2834 u103 103) u120 120) u127 127),(R (R Z4379 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z5104 u32 32) u96 96),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u93 Z1070 93),(R Z7012 u55 55),(R u93 Z1070 93),(R u93 Z1070 93)⟩,Z2067,Z3320⟩,⟨⟨(R u72 Z328 72),(R (R Z5459 u32 32) u96 96),(R u72 Z328 72),(R u72 Z328 72)⟩,⟨Z1343,(R (R Z7452 u64 64) u80 80),Z1343,Z1343⟩,(R (R Z2292 u106 106) u124 124),Z3574⟩,⟨⟨Z546,(R Z6044 u80 80),Z546,Z546⟩,⟨(R u29 Z1475 29),(R Z7792 u55 55),(R u29 Z1475 29),(R u29 Z1475 29)⟩,(R u113 Z2513 113),Z3858⟩,⟨⟨(R Z720 u80 80),(R Z6600 u64 64),(R Z720 u80 80),(R Z720 u80 80)⟩,(R Z1813 u103 103),(R u60 Z2958 60),(R (R Z4531 u32 32) u96 96)⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u20 20),Z5159,(R (R Z162 u8 8) u20 20),(R (R Z162 u8 8) u20 20)⟩,⟨(R u88 Z1124 88),(R Z7184 u55 55),(R u88 Z1124 88),(R u88 Z1124 88)⟩,Z2152,Z3376⟩,⟨⟨(R (R u72 Z401 72) u80 80),(R (R Z5544 u36 36) u106 106),(R (R u72 Z401 72) u80 80),(R (R u72 Z401 72) u80 80)⟩,⟨Z1360,(R (R (R Z7485 u55 55) u64 64) u80 80),Z1360,Z1360⟩,(R u109 Z2321 109),Z3644⟩,⟨⟨Z569,(R Z6280 u55 55),Z569,Z569⟩,⟨(R u93 Z1498 93),Z7846,(R u93 Z1498 93),(R u93 Z1498 93)⟩,(R u113 Z2614 113),Z3883⟩,⟨⟨Z784,Z6682,Z784,Z784⟩,(R Z1867 u116 116),(R u60 Z3009 60),(R Z4921 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4992 u36 36),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z933,(R Z6782 u80 80),Z933,Z933⟩,Z1948,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨(R u65 Z232 65),(R (R (R Z5316 u20 20) u32 32) u96 96),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u88 Z1182 88),(R (R Z7303 u55 55) u80 80),(R u88 Z1182 88),(R u88 Z1182 88)⟩,Z2219,Z3470⟩,⟨⟨Z483,(R (R (R (R Z5710 u32 32) u36 36) u96 96) u106 106),Z483,Z483⟩,⟨Z1403,(R Z7608 u55 55),Z1403,Z1403⟩,(R u109 Z2364 109),Z3716⟩,⟨⟨Z599,Z6416,Z599,Z599⟩,(R u63 (R u29 Z1568 29) 63),Z2768,Z4219⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5073 u20 20),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u88 Z1016 88),(R Z6877 u64 64),(R u88 Z1016 88),(R u88 Z1016 88)⟩,(R u39 Z1981 39),(R (R u63 (R (R Z3234 u47 47) u61 61) 63) u64 64)⟩,⟨⟨(R u72 Z287 72),(R (R Z5377 u20 20) u36 36),(R u72 Z287 72),(R u72 Z287 72)⟩,⟨Z1316,(R (R Z7410 u64 64) u80 80),Z1316,Z1316⟩,(R u60 Z2252 60),Z3531⟩,⟨⟨Z519,Z5809,Z519,Z519⟩,⟨Z1447,(R (R Z7729 u55 55) u64 64),Z1447,Z1447⟩,(R Z2483 u80 80),Z3767⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z6540,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,(R (R Z1736 u36 36) u50 50),(R (R (R Z2838 u103 103) u120 120) u127 127),(R (R Z4470 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z5116 u32 32) u96 96),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u93 Z1083 93),(R Z7049 u55 55),(R u93 Z1083 93),(R u93 Z1083 93)⟩,(R (R Z2077 u103 103) u120 120),Z3335⟩,⟨⟨(R u72 Z334 72),(R Z5488 u106 106),(R u72 Z334 72),(R u72 Z334 72)⟩,⟨Z1347,(R (R Z7464 u55 55) u80 80),Z1347,Z1347⟩,(R u45 Z2299 45),Z3591⟩,⟨⟨Z551,Z6092,Z551,Z551⟩,⟨(R u93 Z1485 93),(R (R Z7814 u55 55) u64 64),(R u93 Z1485 93),(R u93 Z1485 93)⟩,(R u113 Z2517 113),Z3866⟩,⟨⟨Z729,(R Z6616 u55 55),Z729,Z729⟩,Z1845,Z2979,(R (R Z4536 u32 32) u96 96)⟩⟩,⟨⟨⟨(R (R (R Z166 u8 8) u20 20) u36 36),(R (R Z5211 u32 32) u96 96),(R (R (R Z166 u8 8) u20 20) u36 36),(R (R (R Z166 u8 8) u20 20) u36 36)⟩,⟨(R u88 Z1134 88),(R Z7200 u80 80),(R u88 Z1134 88),(R u88 Z1134 88)⟩,Z2158,Z3385⟩,⟨⟨(R u1 Z415 1),(R (R Z5587 u32 32) u96 96),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1370,Z7493,Z1370,Z1370⟩,(R u109 Z2328 109),Z3651⟩,⟨⟨Z573,(R Z6316 u80 80),Z573,Z573⟩,(R u29 Z1506 29),(R Z2626 u116 116),Z4063⟩,⟨⟨(R (R Z803 u8 8) u32 32),(R Z6696 u55 55),(R (R Z803 u8 8) u32 32),(R (R Z803 u8 8) u32 32)⟩,Z1871,(R (R Z3048 u124 124) u127 127),Z4928⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R (R Z4941 u20 20) u32 32) u96 96),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u113 (R u65 Z875 65) 113),(R Z6712 u64 64),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,Z1924,(R u60 Z3055 60)⟩,⟨⟨(R u72 Z178 72),Z5256,(R u72 Z178 72),(R u72 Z178 72)⟩,⟨Z1146,Z7246,Z1146,Z1146⟩,Z2197,Z3427⟩,⟨⟨(R u65 Z446 65),(R (R Z5603 u32 32) u96 96),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1383,Z7539,Z1383,Z1383⟩,(R u45 Z2333 45),Z3677⟩,⟨⟨Z579,(R Z6341 u80 80),Z579,Z579⟩,(R u93 Z1531 93),(R u113 Z2714 113),Z4099⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z5007 u32 32) u96 96),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R Z960 u20 20) u51 51),Z6798,(R (R Z960 u20 20) u51 51),(R (R Z960 u20 20) u51 51)⟩,Z1962,(R (R Z3182 u61 61) u64 64)⟩,⟨⟨(R Z269 u8 8),(R (R Z5345 u20 20) u106 106),(R Z269 u8 8),(R Z269 u8 8)⟩,⟨(R u88 (R u72 Z1233 72) 88),(R Z7328 u55 55),(R u88 (R u72 Z1233 72) 88),(R u88 (R u72 Z1233 72) 88)⟩,Z2225,Z3491⟩,⟨⟨Z497,(R (R Z5719 u32 32) u96 96),Z497,Z497⟩,⟨Z1409,(R Z7701 u55 55),Z1409,Z1409⟩,Z2435,Z3735⟩,⟨⟨Z607,(R Z6448 u64 64),Z607,Z607⟩,(R (R Z1604 u96 96) u127 127),Z2780,(R (R Z4275 u20 20) u36 36)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5088,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u88 Z1026 88),(R Z6938 u80 80),(R u88 Z1026 88),(R u88 Z1026 88)⟩,(R (R (R u39 Z2002 39) u47 47) u55 55),(R (R (R Z3313 u96 96) u124 124) u127 127)⟩,⟨⟨Z293,(R (R Z5420 u32 32) u96 96),Z293,Z293⟩,⟨Z1327,(R (R Z7440 u55 55) u80 80),Z1327,Z1327⟩,Z2273,Z3542⟩,⟨⟨Z536,(R Z6013 u55 55),Z536,Z536⟩,⟨(R (R Z1464 u96 96) u124 124),Z7745,(R (R Z1464 u96 96) u124 124),(R (R Z1464 u96 96) u124 124)⟩,(R u113 Z2506 113),Z3823⟩,⟨⟨Z688,Z6564,Z688,Z688⟩,Z1761,(R Z2916 u61 61),(R (R Z4518 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z5139 u32 32) u96 96),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1113,(R Z7124 u55 55),Z1113,Z1113⟩,(R u109 Z2128 109),Z3352⟩,⟨⟨(R u88 (R u72 Z385 72) 88),(R Z5522 u36 36),(R u88 (R u72 Z385 72) 88),(R u88 (R u72 Z385 72) 88)⟩,⟨Z1353,(R Z7472 u80 80),Z1353,Z1353⟩,(R u109 Z2314 109),Z3632⟩,⟨⟨Z561,Z6208,Z561,Z561⟩,⟨(R u93 Z1490 93),(R Z7828 u55 55),(R u93 Z1490 93),(R u93 Z1490 93)⟩,(R u113 Z2554 113),Z3876⟩,⟨⟨(R Z771 u80 80),Z6644,(R Z771 u80 80),(R Z771 u80 80)⟩,Z1853,(R (R Z2996 u106 106) u124 124),Z4599⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4959 u106 106),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z906 u20 20) u50 50),Z6757,(R (R Z906 u20 20) u50 50),(R (R Z906 u20 20) u50 50)⟩,Z1936,(R u60 (R u52 Z3066 52) 60)⟩,⟨⟨(R u72 Z186 72),(R (R Z5262 u32 32) u96 96),(R u72 Z186 72),(R u72 Z186 72)⟩,⟨(R (R Z1170 u24 24) u55 55),(R Z7277 u64 64),(R (R Z1170 u24 24) u55 55),(R (R Z1170 u24 24) u55 55)⟩,Z2209,Z3454⟩,⟨⟨Z462,(R (R (R Z5656 u32 32) u96 96) u106 106),Z462,Z462⟩,⟨Z1391,Z7544,Z1391,Z1391⟩,(R u45 Z2337 45),Z3684⟩,⟨⟨Z583,(R (R Z6348 u64 64) u80 80),Z583,Z583⟩,(R u93 Z1535 93),Z2734,(R Z4164 u106 106)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z5022 u106 106),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z979,(R Z6835 u55 55),Z979,Z979⟩,Z1971,Z3199⟩,⟨⟨(R u72 Z275 72),(R (R (R (R Z5366 u20 20) u32 32) u96 96) u106 106),(R u72 Z275 72),(R u72 Z275 72)⟩,⟨(R u29 Z1260 29),(R Z7388 u55 55),(R u29 Z1260 29),(R u29 Z1260 29)⟩,Z2238,Z3498⟩,⟨⟨(R Z508 u106 106),(R (R (R Z5733 u32 32) u96 96) u106 106),(R Z508 u106 106),(R Z508 u106 106)⟩,⟨Z1413,(R Z7714 u55 55),Z1413,Z1413⟩,(R (R Z2458 u47 47) u64 64),Z3741⟩,⟨⟨(R Z614 u80 80),Z6508,(R Z614 u80 80),(R Z614 u80 80)⟩,(R u49 (R u1 Z1679 1) 49),(R Z2784 u120 120),(R (R Z4326 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z5095 u106 106),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u29 Z1044 29),(R (R Z6945 u64 64) u80 80),(R u29 Z1044 29),(R u29 Z1044 29)⟩,(R u56 (R u39 Z2033 39) 56),Z3317⟩,⟨⟨(R u39 Z316 39),(R (R Z5455 u32 32) u96 96),(R u39 Z316 39),(R u39 Z316 39)⟩,⟨Z1335,(R Z7448 u80 80),Z1335,Z1335⟩,(R (R Z2289 u106 106) u124 124),Z3566⟩,⟨⟨Z543,Z6021,Z543,Z543⟩,⟨(R u29 Z1470 29),(R (R Z7765 u55 55) u64 64),(R u29 Z1470 29),(R u29 Z1470 29)⟩,(R u113 Z2510 113),Z3830⟩,⟨⟨Z696,(R Z6588 u55 55),Z696,Z696⟩,(R (R Z1789 u36 36) u51 51),(R u113 Z2939 113),(R (R (R Z4527 u32 32) u96 96) u106 106)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z5146 u32 32) u96 96),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1119 u24 24),Z7165,(R Z1119 u24 24),(R Z1119 u24 24)⟩,Z2145,Z3359⟩,⟨⟨(R u72 Z392 72),(R (R Z5536 u32 32) u96 96),(R u72 Z392 72),(R u72 Z392 72)⟩,⟨Z1357,(R (R Z7482 u64 64) u80 80),Z1357,Z1357⟩,(R u109 Z2318 109),Z3639⟩,⟨⟨Z565,Z6244,Z565,Z565⟩,⟨(R u93 Z1495 93),(R Z7832 u64 64),(R u93 Z1495 93),(R u93 Z1495 93)⟩,(R u113 Z2558 113),Z3880⟩,⟨⟨Z776,(R Z6676 u55 55),Z776,Z776⟩,Z1862,(R u60 Z3003 60),(R (R Z4910 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4980 u32 32) u96 96),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z926,Z6770,Z926,Z926⟩,Z1943,(R (R u60 Z3075 60) u64 64)⟩,⟨⟨(R u65 Z221 65),Z5279,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u88 Z1178 88),(R (R Z7289 u55 55) u64 64),(R u88 Z1178 88),(R u88 Z1178 88)⟩,(R Z2214 u47 47),Z3460⟩,⟨⟨Z476,(R Z5663 u36 36),Z476,Z476⟩,⟨Z1395,(R (R Z7563 u55 55) u64 64),Z1395,Z1395⟩,(R u109 Z2358 109),Z3708⟩,⟨⟨Z593,Z6393,Z593,Z593⟩,(R u29 Z1565 29),(R u56 Z2749 56),(R (R Z4210 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z5062 u32 32) u96 96),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z985,(R Z6859 u55 55),Z985,Z985⟩,Z1975,Z3209⟩,⟨⟨(R u72 Z284 72),(R (R Z5373 u20 20) u36 36),(R u72 Z284 72),(R u72 Z284 72)⟩,⟨(R u93 Z1299 93),(R Z7403 u80 80),(R u93 Z1299 93),(R u93 Z1299 93)⟩,Z2246,Z3506⟩,⟨⟨Z512,(R (R Z5745 u32 32) u96 96),Z512,Z512⟩,⟨(R u60 Z1429 60),Z7725,(R u60 Z1429 60),(R u60 Z1429 60)⟩,Z2467,Z3762⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z6528,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,(R u113 (R u65 Z1705 65) 113),(R (R Z2835 u120 120) u127 127),(R (R Z4425 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z5105 u36 36),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u93 Z1076 93),(R Z7021 u64 64),(R u93 Z1076 93),(R u93 Z1076 93)⟩,(R u72 Z2069 72),Z3325⟩,⟨⟨(R u72 Z329 72),(R (R Z5462 u32 32) u96 96),(R u72 Z329 72),(R u72 Z329 72)⟩,⟨Z1344,(R (R Z7457 u55 55) u80 80),Z1344,Z1344⟩,(R Z2293 u124 124),Z3575⟩,⟨⟨Z547,Z6060,Z547,Z547⟩,⟨(R u29 Z1477 29),(R (R Z7793 u55 55) u64 64),(R u29 Z1477 29),(R u29 Z1477 29)⟩,(R u113 Z2514 113),Z3859⟩,⟨⟨(R Z721 u80 80),Z6604,(R Z721 u80 80),(R Z721 u80 80)⟩,(R Z1814 u103 103),(R u60 Z2959 60),(R (R Z4532 u32 32) u96 96)⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),(R Z5176 u106 106),(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,⟨(R u88 Z1125 88),(R Z7191 u80 80),(R u88 Z1125 88),(R u88 Z1125 88)⟩,Z2154,Z3380⟩,⟨⟨Z406,(R Z5545 u36 36),Z406,Z406⟩,⟨Z1362,(R Z7486 u80 80),Z1362,Z1362⟩,(R u109 Z2322 109),Z3645⟩,⟨⟨Z570,Z6284,Z570,Z570⟩,⟨(R u93 Z1499 93),(R Z7847 u64 64),(R u93 Z1499 93),(R u93 Z1499 93)⟩,(R u113 Z2615 113),Z3884⟩,⟨⟨Z790,Z6684,Z790,Z790⟩,(R Z1868 u116 116),(R u63 Z3018 63),Z4923⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R (R Z5002 u32 32) u36 36) u96 96),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z934,(R Z6786 u80 80),Z934,Z934⟩,Z1949,Z3158⟩,⟨⟨Z244,(R (R (R Z5329 u20 20) u32 32) u96 96),Z244,Z244⟩,⟨(R u88 Z1183 88),(R Z7305 u80 80),(R u88 Z1183 88),(R u88 Z1183 88)⟩,Z2220,Z3471⟩,⟨⟨Z486,(R (R (R Z5711 u32 32) u36 36) u96 96),Z486,Z486⟩,⟨Z1405,Z7625,Z1405,Z1405⟩,(R u109 Z2365 109),Z3718⟩,⟨⟨Z600,Z6424,Z600,Z600⟩,(R u63 (R u29 Z1569 29) 63),Z2769,(R Z4227 u106 106)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5075 u20 20),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1017,(R Z6879 u55 55),Z1017,Z1017⟩,(R u39 Z1984 39),(R (R u63 (R (R (R Z3235 u47 47) u55 55) u61 61) 63) u64 64)⟩,⟨⟨(R u72 Z288 72),(R (R Z5380 u20 20) u36 36),(R u72 Z288 72),(R u72 Z288 72)⟩,⟨Z1321,(R (R Z7419 u55 55) u80 80),Z1321,Z1321⟩,(R u60 Z2254 60),Z3533⟩,⟨⟨Z522,Z5980,Z522,Z522⟩,⟨Z1453,Z7730,Z1453,Z1453⟩,(R Z2485 u80 80),Z3773⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z6544,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,Z1750,(R (R Z2839 u103 103) u127 127),(R (R Z4471 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z5127 u32 32) u96 96),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1091,(R (R Z7078 u55 55) u80 80),Z1091,Z1091⟩,(R u45 Z2084 45),Z3337⟩,⟨⟨Z340,(R Z5492 u106 106),Z340,Z340⟩,⟨Z1348,(R Z7466 u80 80),Z1348,Z1348⟩,(R u45 Z2301 45),Z3595⟩,⟨⟨Z555,(R Z6154 u55 55),Z555,Z555⟩,⟨(R u93 Z1486 93),(R Z7816 u64 64),(R u93 Z1486 93),(R u93 Z1486 93)⟩,(R u113 Z2518 113),Z3868⟩,⟨⟨(R Z747 u47 47),Z6620,(R Z747 u47 47),(R Z747 u47 47)⟩,Z1846,Z2990,(R (R Z4546 u32 32) u96 96)⟩⟩,⟨⟨⟨(R (R (R Z167 u8 8) u20 20) u36 36),(R (R Z5224 u32 32) u96 96),(R (R (R Z167 u8 8) u20 20) u36 36),(R (R (R Z167 u8 8) u20 20) u36 36)⟩,⟨(R u88 Z1135 88),(R (R Z7201 u64 64) u80 80),(R u88 Z1135 88),(R u88 Z1135 88)⟩,Z2159,Z3403⟩,⟨⟨Z429,(R (R (R Z5598 u32 32) u36 36) u96 96),Z429,Z429⟩,⟨Z1374,Z7514,Z1374,Z1374⟩,Z2329,Z3671⟩,⟨⟨Z574,(R Z6332 u80 80),Z574,Z574⟩,(R u29 Z1507 29),Z2681,(R (R Z4078 u32 32) u96 96)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z6697 u55 55) u64 64),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,(R u45 (R u39 Z1873 39) 45),(R Z3049 u124 124),(R Z4930 u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4942 u20 20) u36 36),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u113 (R u65 Z876 65) 113),(R Z6727 u55 55),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,Z1925,(R u60 (R u52 Z3060 52) 60)⟩,⟨⟨(R u72 Z180 72),(R (R (R Z5258 u32 32) u36 36) u96 96),(R u72 Z180 72),(R u72 Z180 72)⟩,⟨Z1148,(R Z7247 u64 64),Z1148,Z1148⟩,Z2198,Z3434⟩,⟨⟨(R u65 Z447 65),(R (R Z5606 u32 32) u96 96),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1388,Z7541,Z1388,Z1388⟩,(R u45 Z2334 45),Z3679⟩,⟨⟨Z580,(R Z6342 u80 80),Z580,Z580⟩,(R u93 Z1532 93),(R u113 Z2720 113),(R (R Z4146 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z5010 u32 32) u96 96),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z962 u51 51),(R Z6802 u55 55),(R Z962 u51 51),(R Z962 u51 51)⟩,Z1963,(R Z3183 u61 61)⟩,⟨⟨(R Z270 u8 8),(R (R Z5353 u20 20) u36 36),(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R u88 (R u72 Z1239 72) 88),(R Z7349 u55 55),(R u88 (R u72 Z1239 72) 88),(R u88 (R u72 Z1239 72) 88)⟩,Z2233,Z3493⟩,⟨⟨Z499,(R (R Z5720 u32 32) u96 96),Z499,Z499⟩,⟨Z1410,(R Z7708 u55 55),Z1410,Z1410⟩,Z2453,Z3737⟩,⟨⟨Z611,Z6496,Z611,Z611⟩,(R u49 (R u1 Z1669 1) 49),(R Z2781 u120 120),(R (R Z4276 u20 20) u36 36)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5090,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u88 Z1027 88),(R Z6941 u80 80),(R u88 Z1027 88),(R u88 Z1027 88)⟩,(R (R (R u39 Z2003 39) u47 47) u55 55),(R (R (R Z3314 u96 96) u120 120) u127 127)⟩,⟨⟨Z298,(R (R Z5432 u32 32) u96 96),Z298,Z298⟩,⟨Z1329,(R Z7442 u80 80),Z1329,Z1329⟩,Z2275,Z3543⟩,⟨⟨Z539,(R Z6014 u55 55),Z539,Z539⟩,⟨(R (R Z1465 u96 96) u124 124),(R Z7750 u55 55),(R (R Z1465 u96 96) u124 124),(R (R Z1465 u96 96) u124 124)⟩,(R u113 Z2507 113),Z3826⟩,⟨⟨Z692,Z6572,Z692,Z692⟩,(R Z1762 u106 106),(R u113 Z2921 113),(R (R Z4519 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R (R Z5141 u32 32) u96 96) u106 106),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1114,(R Z7133 u55 55),Z1114,Z1114⟩,(R Z2133 u106 106),Z3353⟩,⟨⟨(R u72 Z386 72),(R (R (R Z5532 u32 32) u36 36) u96 96),(R u72 Z386 72),(R u72 Z386 72)⟩,⟨Z1354,(R (R Z7473 u64 64) u80 80),Z1354,Z1354⟩,(R u109 Z2315 109),Z3633⟩,⟨⟨Z562,Z6216,Z562,Z562⟩,⟨(R u93 Z1491 93),(R (R Z7829 u55 55) u64 64),(R u93 Z1491 93),(R u93 Z1491 93)⟩,(R u113 Z2555 113),Z3877⟩,⟨⟨(R Z772 u80 80),Z6648,(R Z772 u80 80),(R Z772 u80 80)⟩,Z1855,(R (R Z2998 u106 106) u124 124),(R Z4651 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4968 u32 32) u96 96),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z907 u20 20) u50 50),(R Z6760 u55 55),(R (R Z907 u20 20) u50 50),(R (R Z907 u20 20) u50 50)⟩,Z1937,(R u60 (R u52 Z3067 52) 60)⟩,⟨⟨Z191,(R (R Z5263 u32 32) u96 96),Z191,Z191⟩,⟨(R (R Z1172 u24 24) u55 55),(R Z7283 u55 55),(R (R Z1172 u24 24) u55 55),(R (R Z1172 u24 24) u55 55)⟩,(R Z2210 u47 47),Z3455⟩,⟨⟨Z471,(R (R Z5657 u32 32) u96 96),Z471,Z471⟩,⟨Z1392,(R Z7545 u64 64),Z1392,Z1392⟩,(R u45 Z2338 45),Z3686⟩,⟨⟨Z584,Z6369,Z584,Z584⟩,(R u93 Z1536 93),(R u56 Z2736 56),Z4167⟩⟩,⟨⟨⟨(R u1 Z42 1),Z5023,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z980,Z6837,Z980,Z980⟩,Z1972,Z3202⟩,⟨⟨(R u72 Z276 72),(R (R (R Z5367 u20 20) u32 32) u96 96),(R u72 Z276 72),(R u72 Z276 72)⟩,⟨(R u29 Z1261 29),Z7390,(R u29 Z1261 29),(R u29 Z1261 29)⟩,Z2242,Z3500⟩,⟨⟨(R Z509 u106 106),(R (R (R Z5736 u32 32) u96 96) u106 106),(R Z509 u106 106),(R Z509 u106 106)⟩,⟨Z1416,Z7715,Z1416,Z1416⟩,(R (R Z2459 u47 47) u64 64),Z3756⟩,⟨⟨(R Z616 u80 80),Z6516,(R Z616 u80 80),(R Z616 u80 80)⟩,(R u113 (R u65 Z1695 65) 113),Z2785,(R (R Z4327 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z5096,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u29 Z1050 29),Z6951,(R u29 Z1050 29),(R u29 Z1050 29)⟩,(R u56 (R u39 Z2038 39) 56),Z3318⟩,⟨⟨(R u39 Z320 39),(R (R (R Z5457 u32 32) u96 96) u106 106),(R u39 Z320 39),(R u39 Z320 39)⟩,⟨Z1337,(R (R Z7449 u55 55) u80 80),Z1337,Z1337⟩,(R Z2290 u106 106),Z3570⟩,⟨⟨Z544,Z6024,Z544,Z544⟩,⟨(R u29 Z1471 29),(R Z7781 u64 64),(R u29 Z1471 29),(R u29 Z1471 29)⟩,(R u113 Z2511 113),Z3833⟩,⟨⟨(R Z718 u80 80),Z6592,(R Z718 u80 80),(R Z718 u80 80)⟩,Z1800,Z2946,(R (R (R Z4528 u32 32) u96 96) u106 106)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z5155 u36 36),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1121 u24 24),(R Z7168 u55 55),(R Z1121 u24 24),(R Z1121 u24 24)⟩,Z2150,Z3373⟩,⟨⟨(R u88 (R u72 Z395 72) 88),(R (R Z5537 u32 32) u96 96),(R u88 (R u72 Z395 72) 88),(R u88 (R u72 Z395 72) 88)⟩,⟨Z1358,(R (R Z7483 u55 55) u80 80),Z1358,Z1358⟩,(R u109 Z2319 109),Z3641⟩,⟨⟨Z566,Z6252,Z566,Z566⟩,⟨(R u93 Z1496 93),(R Z7844 u55 55),(R u93 Z1496 93),(R u93 Z1496 93)⟩,(R u113 Z2612 113),Z3881⟩,⟨⟨Z778,Z6680,Z778,Z778⟩,(R Z1865 u116 116),(R u63 (R u60 Z3005 60) 63),(R Z4911 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4981 u36 36),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z930,Z6771,Z930,Z930⟩,Z1945,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨(R u65 Z226 65),Z5283,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u88 Z1179 88),(R Z7296 u80 80),(R u88 Z1179 88),(R u88 Z1179 88)⟩,(R Z2215 u47 47),Z3464⟩,⟨⟨Z478,(R Z5666 u36 36),Z478,Z478⟩,⟨Z1396,(R Z7584 u55 55),Z1396,Z1396⟩,(R u109 Z2359 109),Z3710⟩,⟨⟨Z594,Z6408,Z594,Z594⟩,(R u63 (R u29 Z1566 29) 63),(R u56 Z2750 56),(R (R Z4211 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5064,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z986,(R Z6874 u55 55),Z986,Z986⟩,Z1976,(R (R u63 (R (R (R Z3232 u47 47) u55 55) u61 61) 63) u64 64)⟩,⟨⟨(R u72 Z285 72),(R (R (R Z5375 u20 20) u36 36) u106 106),(R u72 Z285 72),(R u72 Z285 72)⟩,⟨Z1307,(R (R Z7407 u55 55) u80 80),Z1307,Z1307⟩,(R u60 Z2248 60),Z3527⟩,⟨⟨Z516,(R Z5800 u106 106),Z516,Z516⟩,⟨Z1441,(R Z7726 u64 64),Z1441,Z1441⟩,Z2473,Z3763⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R Z6532 u64 64),(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,Z1712,(R (R Z2836 u103 103) u120 120),(R (R Z4426 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z5106,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u93 Z1077 93),Z7029,(R u93 Z1077 93),(R u93 Z1077 93)⟩,(R u72 Z2071 72),Z3328⟩,⟨⟨(R u72 Z331 72),Z5475,(R u72 Z331 72),(R u72 Z331 72)⟩,⟨Z1345,(R Z7459 u80 80),Z1345,Z1345⟩,(R (R Z2294 u106 106) u124 124),Z3578⟩,⟨⟨Z548,Z6072,Z548,Z548⟩,⟨(R (R u29 Z1483 29) u61 61),Z7810,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,(R u113 Z2515 113),Z3860⟩,⟨⟨Z722,Z6612,Z722,Z722⟩,Z1815,(R u60 Z2962 60),(R (R Z4534 u32 32) u96 96)⟩⟩,⟨⟨⟨(R (R (R Z164 u8 8) u20 20) u36 36),(R (R (R Z5197 u20 20) u32 32) u96 96),(R (R (R Z164 u8 8) u20 20) u36 36),(R (R (R Z164 u8 8) u20 20) u36 36)⟩,⟨(R u88 Z1132 88),(R Z7195 u80 80),(R u88 Z1132 88),(R u88 Z1132 88)⟩,Z2156,Z3382⟩,⟨⟨(R u1 Z408 1),Z5553,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1368,(R (R Z7487 u64 64) u80 80),Z1368,Z1368⟩,(R u109 Z2323 109),Z3647⟩,⟨⟨Z571,Z6288,Z571,Z571⟩,⟨Z1500,(R Z7849 u55 55),Z1500,Z1500⟩,(R u113 Z2616 113),Z3885⟩,⟨⟨(R (R Z798 u8 8) u32 32),(R Z6692 u55 55),(R (R Z798 u8 8) u32 32),(R (R Z798 u8 8) u32 32)⟩,(R Z1869 u116 116),(R (R Z3046 u124 124) u127 127),Z4924⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R (R Z5003 u32 32) u96 96),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z936,(R (R Z6789 u55 55) u80 80),Z936,Z936⟩,Z1951,(R (R Z3179 u61 61) u64 64)⟩,⟨⟨Z247,(R (R (R Z5341 u20 20) u32 32) u96 96),Z247,Z247⟩,⟨(R u88 Z1184 88),Z7312,(R u88 Z1184 88),(R u88 Z1184 88)⟩,Z2222,Z3472⟩,⟨⟨Z488,(R (R (R Z5712 u32 32) u36 36) u96 96),Z488,Z488⟩,⟨Z1406,(R Z7628 u55 55),Z1406,Z1406⟩,(R u109 Z2409 109),Z3719⟩,⟨⟨Z601,Z6432,Z601,Z601⟩,(R u93 Z1590 93),Z2770,(R (R (R Z4270 u20 20) u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R Z5077 u20 20) u32 32) u96 96),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u88 Z1020 88),(R (R Z6880 u55 55) u64 64),(R u88 Z1020 88),(R u88 Z1020 88)⟩,(R u39 Z1990 39),(R u63 (R (R (R Z3237 u47 47) u55 55) u61 61) 63)⟩,⟨⟨(R u72 Z289 72),(R (R Z5383 u20 20) u106 106),(R u72 Z289 72),(R u72 Z289 72)⟩,⟨Z1322,(R Z7421 u80 80),Z1322,Z1322⟩,Z2255,Z3536⟩,⟨⟨Z531,Z5988,Z531,Z531⟩,⟨(R (R Z1461 u96 96) u124 124),(R Z7732 u64 64),(R (R Z1461 u96 96) u124 124),(R (R Z1461 u96 96) u124 124)⟩,(R Z2486 u80 80),Z3801⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z6552,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,Z1751,(R u56 (R u52 Z2852 52) 56),(R (R (R Z4513 u32 32) u36 36) u96 96)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z5129,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1095,(R Z7080 u80 80),Z1095,Z1095⟩,(R u45 Z2095 45),Z3339⟩,⟨⟨Z343,Z5501,Z343,Z343⟩,⟨Z1349,(R (R Z7467 u64 64) u80 80),Z1349,Z1349⟩,(R u45 Z2306 45),Z3596⟩,⟨⟨Z556,Z6184,Z556,Z556⟩,⟨(R u93 Z1487 93),Z7824,(R u93 Z1487 93),(R u93 Z1487 93)⟩,(R u113 Z2519 113),Z3873⟩,⟨⟨(R Z748 u47 47),Z6624,(R Z748 u47 47),(R Z748 u47 47)⟩,Z1848,(R (R Z2993 u106 106) u124 124),(R (R Z4547 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u72 Z172 72),(R (R Z5236 u32 32) u96 96),(R u72 Z172 72),(R u72 Z172 72)⟩,⟨(R u88 Z1136 88),Z7207,(R u88 Z1136 88),(R u88 Z1136 88)⟩,Z2162,Z3417⟩,⟨⟨(R u65 Z434 65),(R (R Z5599 u32 32) u96 96),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1375,Z7523,Z1375,Z1375⟩,(R u45 Z2330 45),Z3672⟩,⟨⟨Z576,(R (R Z6333 u55 55) u80 80),Z576,Z576⟩,(R u29 Z1508 29),(R (R Z2705 u55 55) u61 61),(R (R Z4079 u32 32) u96 96)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z6700 u55 55) u64 64),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,(R u109 Z1905 109),(R (R Z3050 u124 124) u127 127),Z4931⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21043 ok21043)
