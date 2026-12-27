import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H4_R1_H1_R1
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
private def s28373 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 100066497314846) (lf 57349) (lf 57349)) (node (lf 532527) (lf 918828887084204062) (lf 532527) (lf 532527)) (node (lf 64327403610181) (lf 139646433083456) (lf 64327403610181) (lf 64327403610181)) (node (lf 140204310323415) (lf 1071984265065775208) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 13490004101) (lf 98966985769012) (lf 13490004101) (lf 13490004101)) (node (lf 1548467) (lf 1144030862041055262) (lf 1548467) (lf 1548467)) (node (lf 16980353237) (lf 108862054031430) (lf 16980353237) (lf 16980353237)) (node (lf 3244301) (lf 1153030365653811212) (lf 3244301) (lf 3244301))) (node (node (lf 1237015) (lf 112161125564492) (lf 1237015) (lf 1237015)) (node (lf 112713432342661) (lf 9371909854331165917228) (lf 112713432342661) (lf 112713432342661)) (node (lf 16040911047) (lf 1044920335231418382) (lf 16040911047) (lf 16040911047)) (node (lf 3375433) (lf 7305793448880598712356) (lf 3375433) (lf 3375433))) (node (node (lf 2617548809) (lf 954858784151683100) (lf 2617548809) (lf 2617548809)) (node (lf 13758980235) (lf 98962489475124) (lf 13758980235) (lf 13758980235)) (node (lf 17248936169) (lf 10402594872) (lf 17248936169) (lf 17248936169)) (node (lf 3228021) (lf 1153035866970128452) (lf 3228021) (lf 3228021)))) (node (node (node (lf 1335431) (lf 6442999838) (lf 1335431) (lf 1335431)) (node (lf 64325255864357) (lf 1144009971319816222) (lf 64325255864357) (lf 64325255864357)) (node (lf 1761367) (lf 9371864833728054919240) (lf 1761367) (lf 1761367)) (node (lf 2072827) (lf 7305541231908302716936) (lf 2072827) (lf 2072827))) (node (node (lf 13758472331) (lf 1144013272338382900) (lf 13758472331) (lf 13758472331)) (node (lf 4362575925) (lf 9371729710346070769708) (lf 4362575925) (lf 4362575925)) (node (lf 942187) (lf 1130517864806744072) (lf 942187) (lf 942187)) (node (lf 3473693) (lf 7305793436785970806798) (lf 3473693) (lf 3473693))) (node (node (lf 10134659209) (lf 116559172075604) (lf 10134659209) (lf 10134659209)) (node (lf 1035945575462789314) (lf 7896026214343152943150) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 7449960523) (lf 1130494776001740822) (lf 7449960523) (lf 7449960523)) (node (lf 3293523) (lf 1107975676206186532) (lf 3293523) (lf 3293523))) (node (node (lf 7046897673) (lf 918834384642424860) (lf 7046897673) (lf 7046897673)) (node (lf 130306155323589) (lf 954862083492184116) (lf 130306155323589) (lf 130306155323589)) (node (lf 16577896691) (lf 1130512371275055172) (lf 16577896691) (lf 16577896691)) (node (lf 3539325) (lf 1153051260267364422) (lf 3539325) (lf 3539325)))) (node (node (node (lf 13221568645) (lf 900827139401121836) (lf 13221568645) (lf 13221568645)) (node (lf 1098981675319459988) (lf 100062001020958) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 122609976533143) (lf 954875276826361932) (lf 122609976533143) (lf 122609976533143)) (node (lf 14093884496544902529086) (lf 936823494652919816) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 95667109314694) (lf 116553870213155) (lf 95667109314694) (lf 95667109314694)) (node (lf 4362592287) (lf 9371765739143089799212) (lf 4362592287) (lf 4362592287)) (node (lf 1925315) (lf 738675560435449868) (lf 1925315) (lf 1925315)) (node (lf 3375413) (lf 7674737328758622568468) (lf 3375413) (lf 3375413))) (node (node (lf 1335331) (lf 1144052852273938499) (lf 1335331) (lf 1335331)) (node (lf 48933703852101) (lf 900815589428756526) (lf 48933703852101) (lf 48933703852101)) (node (lf 15906726061) (lf 1130531060825522212) (lf 15906726061) (lf 15906726061)) (node (lf 3440987) (lf 8560226090190170095654) (lf 3440987) (lf 3440987))) (node (node (lf 3020201997) (lf 109956397858844) (lf 3020201997) (lf 3020201997)) (node (lf 61028197556239) (lf 7896107283534492270646) (lf 61028197556239) (lf 61028197556239)) (node (lf 139104664576213) (lf 1130517868967493702) (lf 139104664576213) (lf 139104664576213)) (lf 95668450738204))) (node (node (node (lf 9597689991) (lf 819750800632234030) (lf 9597689991) (lf 9597689991)) (node (lf 1107989974220161190) (lf 1135017065582231582) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1827037) (lf 117654187327566) (lf 1827037) (lf 1827037)) (node (lf 3260675) (lf 140746615881736) (lf 3260675) (lf 3260675))) (node (node (lf 5570224147) (lf 109956397858883) (lf 5570224147) (lf 5570224147)) (node (lf 680003) (lf 918828887218683948) (lf 680003) (lf 680003)) (node (lf 15906676901) (lf 1071941932861472780) (lf 15906676901) (lf 15906676901)) (node (lf 3408193) (lf 7231871364596804927524) (lf 3408193) (lf 3408193))) (node (node (lf 1026915284114751620) (lf 819749693805658140) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 128107132035271) (lf 9371900848231422787630) (lf 128107132035271) (lf 128107132035271)) (node (lf 69826438324303) (lf 137999850078246) (lf 69826438324303) (lf 69826438324303)) (node (lf 3342691) (lf 17180590136) (lf 3342691) (lf 3342691))) (node (node (lf 7449468971) (lf 139646433083420) (lf 7449468971) (lf 7449468971)) (node (lf 1728595) (lf 109956397858880) (lf 1728595) (lf 1728595)) (node (lf 69826975162423) (lf 1062963869524000848) (lf 69826975162423) (lf 69826975162423)) (lf 117658683621404)))) (node (node (node (node (lf 90119) (lf 109955995164702) (lf 90119) (lf 90119)) (node (lf 3557187603) (lf 94564442800158) (lf 3557187603) (lf 3557187603)) (node (lf 12544308436063486623812) (lf 1144030862041055296) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 17249001717) (lf 140753058619496) (lf 17249001717) (lf 17249001717))) (node (node (lf 2885804043) (lf 900827139937992756) (lf 2885804043) (lf 2885804043)) (node (lf 1564851) (lf 139646433230878) (lf 1564851) (lf 1564851)) (node (lf 17047478486) (lf 698140414741495816) (lf 17047478486) (lf 17047478486)) (node (lf 3244303) (lf 6051198666989325418510) (lf 3244303) (lf 3244303))) (node (node (lf 47830836371463) (lf 116553870327843) (lf 47830836371463) (lf 47830836371463)) (node (lf 8412670172896167502018) (lf 810743594733699118) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15503777959) (lf 1071941932995690510) (lf 15503777959) (lf 15503777959)) (node (lf 3391821) (lf 1153029267752779812) (lf 3391821) (lf 3391821))) (node (node (lf 860199) (lf 1144009971319816220) (lf 860199) (lf 860199)) (node (lf 59928551710733) (lf 900818886755680308) (lf 59928551710733) (lf 59928551710733)) (node (lf 15906709713) (lf 129752774836280) (lf 15906709713) (lf 15906709713)) (node (lf 3252619) (lf 1153049061109858372) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1597587) (lf 138551552344094) (lf 1597587) (lf 1597587)) (node (lf 93091568025198314593337380) (lf 918833285130780702) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 48934106488855) (lf 1135017065582280776) (lf 48934106488855) (lf 48934106488855)) (node (lf 2072701) (lf 738665109437841416) (lf 2072701) (lf 2072701))) (node (node (lf 13758734477) (lf 1135007172595253302) (lf 13758734477) (lf 13758734477)) (node (lf 4094074925) (lf 7527082324569524437036) (lf 4094074925) (lf 4094074925)) (node (lf 548899) (lf 1130531058946473992) (lf 548899) (lf 548899)) (node (lf 3408159) (lf 936826793724870670) (lf 3408159) (lf 3408159))) (node (node (lf 1269787) (lf 1135023662652096579) (lf 1269787) (lf 1269787)) (node (lf 1035945575395639430) (lf 900815587818078254) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15906726059) (lf 1062934734277804054) (lf 15906726059) (lf 15906726059)) (node (lf 3424597) (lf 9076861023945032040484) (lf 3424597) (lf 3424597))) (node (node (lf 7181017131) (lf 100062001020956) (lf 7181017131) (lf 7181017131)) (node (lf 8707854109071898132676) (lf 1135006070466150452) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 2007157) (lf 138001863344196) (lf 2007157) (lf 2007157)) (node (lf 3441023) (lf 1071971067906162768) (lf 3441023) (lf 3441023)))) (node (node (node (lf 11074183301) (lf 94568939372588) (lf 11074183301) (lf 11074183301)) (node (lf 31339772698647) (lf 112155286831134) (lf 31339772698647) (lf 31339772698647)) (node (lf 1108007568553951382) (lf 1144026463994495052) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 9445881521099733975230) (lf 7674728314962298044424) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 14026924169) (lf 10939531328) (lf 14026924169) (lf 14026924169)) (node (lf 8523341879) (lf 954857684640202796) (lf 8523341879) (lf 8523341879)) (node (lf 7315726437) (lf 85221546852364) (lf 7315726437) (lf 7315726437)) (node (lf 3506485) (lf 738672806019235862) (lf 3506485) (lf 3506485))) (node (node (lf 417827) (lf 100059182252060) (lf 417827) (lf 417827)) (node (lf 48933166948361) (lf 7896125293534955274286) (lf 48933166948361) (lf 48933166948361)) (node (lf 16980484325) (lf 1130537657895387172) (lf 16980484325) (lf 16980484325)) (node (lf 3318163) (lf 9076861025044543668262) (lf 3318163) (lf 3318163))) (node (node (lf 130303739125925) (lf 1135017065582231580) (lf 130303739125925) (lf 130303739125925)) (node (lf 12322920481182758551566) (lf 918834385984782390) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 16980549813) (lf 1130531063107223622) (lf 16980549813) (lf 16980549813)) (lf 10939269148))) (node (node (node (lf 10134610055) (lf 900815593925050414) (lf 10134610055) (lf 10134610055)) (node (lf 35737953558581) (lf 963882476215304222) (lf 35737953558581) (lf 35737953558581)) (node (lf 1810587) (lf 1144052852273938510) (lf 1810587) (lf 1810587)) (node (lf 3416479) (lf 1153051256106614792) (lf 3416479) (lf 3416479))) (node (node (lf 29139004465171) (lf 954873085252239432) (lf 29139004465171) (lf 29139004465171)) (node (lf 1728707) (lf 9371864818334892130348) (lf 1728707) (lf 1728707)) (node (lf 1892455) (lf 738668406630473742) (lf 1892455) (lf 1892455)) (node (lf 3178821) (lf 8560036937906308562980) (lf 3178821) (lf 3178821))) (node (node (lf 3691372583) (lf 94563234840604) (lf 3691372583) (lf 3691372583)) (node (lf 114912455598217) (lf 1135002771931267118) (lf 114912455598217) (lf 114912455598217)) (node (lf 13503516619794991923246) (lf 1130533259983028262) (lf 13503516619794991923246) (lf 13503516619794991923246)) (node (lf 3195245) (lf 140753863868472) (lf 3195245) (lf 3195245))) (node (node (lf 25841409253391) (lf 1144030862041055260) (lf 25841409253391) (lf 25841409253391)) (node (lf 102158438002440724053245970) (lf 1135017065582231616) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 17114783987) (lf 140751448006736) (lf 17114783987) (lf 17114783987)) (lf 6442999836)))) (node (node (node (node (lf 286739) (lf 112163272884254) (lf 286739) (lf 286739)) (node (lf 12148170899) (lf 819750793317302302) (lf 12148170899) (lf 12148170899)) (node (lf 121510330671253) (lf 138546787385408) (lf 121510330671253) (lf 121510330671253)) (node (lf 140753999134952) (lf 1099008061853302892) (lf 140753999134952) (lf 140753999134952))) (node (node (lf 1155085) (lf 954862082686738484) (lf 1155085) (lf 1155085)) (node (lf 1466539) (lf 783720897457799212) (lf 1466539) (lf 1466539)) (node (lf 23623114832) (lf 1130494775062216712) (lf 23623114832) (lf 23623114832)) (node (lf 3162391) (lf 7231862345302922264590) (lf 3162391) (lf 3162391))) (node (node (lf 10256777044238822162438) (lf 6443089955) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 8412670172895966150788) (lf 7822230230848925761582) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1908967) (lf 85222083723284) (lf 1908967) (lf 1908967)) (node (lf 3408207) (lf 8781541981979301953572) (lf 3408207) (lf 3408207))) (node (node (lf 466981) (lf 918833285130780700) (lf 466981) (lf 466981)) (node (lf 59928551661581) (lf 7896125296833490157620) (lf 59928551661581) (lf 59928551661581)) (node (lf 140753462198504) (lf 138005084799032) (lf 140753462198504) (lf 140753462198504)) (node (lf 3187075) (lf 8707800060372300988486) (lf 3187075) (lf 3187075)))) (node (node (node (lf 4630585349) (lf 878297596391964716) (lf 4630585349) (lf 4630585349)) (node (lf 134702322573461) (lf 98962489376798) (lf 134702322573461) (lf 134702322573461)) (node (lf 65426781003799) (lf 9298113886230101524552) (lf 65426781003799) (lf 65426781003799)) (node (lf 9445872513900345131228) (lf 747672308692598792) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 43432789794827) (lf 109964249595968) (lf 43432789794827) (lf 43432789794827)) (node (lf 8389107757) (lf 9297969755648862617644) (lf 8389107757) (lf 8389107757)) (node (lf 1990885) (lf 1130534357481406472) (lf 1990885) (lf 1990885)) (node (lf 3522847) (lf 738671706507608084) (lf 3522847) (lf 3522847))) (node (node (lf 1269899) (lf 1135024764781297750) (lf 1269899) (lf 1269899)) (node (lf 57729259987013) (lf 963865983540789294) (lf 57729259987013) (lf 57729259987013)) (node (lf 68726792478797) (lf 137999715598372) (lf 68726792478797) (lf 68726792478797)) (node (lf 3490135) (lf 1044926379994841126) (lf 3490135) (lf 3490135))) (node (node (lf 15772000427) (lf 112155286831132) (lf 15772000427) (lf 15772000427)) (node (lf 8707854107422429315212) (lf 918834384642506806) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 68727329300533) (lf 1130533261996294212) (lf 68727329300533) (lf 68727329300533)) (node (lf 107213926793251) (lf 9076861048134287851600) (lf 107213926793251) (lf 107213926793251)))) (node (node (node (lf 1543577607) (lf 963877534184423468) (lf 1543577607) (lf 1543577607)) (node (lf 65424633159703) (lf 6442975262) (lf 65424633159703) (lf 65424633159703)) (node (lf 48934106603593) (lf 963882476886474828) (lf 48934106603593) (lf 48934106603593)) (node (lf 17249067261) (lf 7674737322161552801800) (lf 17249067261) (lf 17249067261))) (node (node (lf 1712269) (lf 138549404860480) (lf 1712269) (lf 1712269)) (node (lf 12819292335) (lf 1144008871808335916) (lf 12819292335) (lf 12819292335)) (node (lf 7852564549) (lf 891797947766325260) (lf 7852564549) (lf 7852564549)) (node (lf 3424567) (lf 738672808166719510) (lf 3424567) (lf 3424567))) (node (node (lf 1466531) (lf 5234737180) (lf 1466531) (lf 1466531)) (node (lf 57729796874249) (lf 954858784151945262) (lf 57729796874249) (lf 57729796874249)) (node (lf 16980484269) (lf 91269867438118) (lf 16980484269) (lf 16980484269)) (node (lf 3490145) (lf 1044942872669356088) (lf 3490145) (lf 3490145))) (node (node (lf 846771849111306380) (lf 963882476215304220) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 53331750412365) (lf 954863183003811894) (lf 53331750412365) (lf 53331750412365)) (node (lf 139104664461525) (lf 1107994368239648838) (lf 139104664461525) (lf 139104664461525)) (lf 109964249595932))) (node (node (node (lf 13355901063) (lf 107214061289518) (lf 13355901063) (lf 13355901063)) (node (lf 499739) (lf 116553870327838) (lf 499739) (lf 499739)) (node (lf 1826971) (lf 1135023662652194900) (lf 1826971) (lf 1826971)) (node (lf 3547567) (lf 6051207673089068548108) (lf 3547567) (lf 3547567))) (node (node (lf 46732801187861) (lf 109964249792584) (lf 46732801187861) (lf 46732801187861)) (node (lf 46734412128261) (lf 1135001672419491884) (lf 46734412128261) (lf 46734412128261)) (node (lf 7449927751) (lf 1130494775464869902) (lf 7449927751) (lf 7449927751)) (node (lf 3293509) (lf 882795691481956388) (lf 3293509) (lf 3293509))) (node (node (lf 127005875364007) (lf 1135001672419213340) (lf 127005875364007) (lf 127005875364007)) (node (lf 936859236700815496) (lf 819754093462863924) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 16040911023) (lf 140748629434406) (lf 16040911023) (lf 16040911023)) (node (lf 3342701) (lf 8707755023276515573828) (lf 3342701) (lf 3342701))) (node (node (lf 131403384938639) (lf 138546787385372) (lf 131403384938639) (lf 131403384938639)) (node (lf 16309215443) (lf 963882476215304256) (lf 16309215443) (lf 16309215443)) (node (lf 17114783959) (lf 129752774836312) (lf 17114783959) (lf 17114783959)) (lf 139646432993308)))) (node (node (node (node (lf 1335429) (lf 116553870237726) (lf 1335429) (lf 1335429)) (node (lf 1482805) (lf 954858784151683102) (lf 1482805) (lf 1482805)) (node (lf 1098999269653364884) (lf 7822338331533634011208) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 17181884648) (lf 140754334613612) (lf 17181884648) (lf 17181884648))) (node (node (lf 42333143932933) (lf 98966986031156) (lf 42333143932933) (lf 42333143932933)) (node (lf 2056363) (lf 7822203208151649861676) (lf 2056363) (lf 2056363)) (node (lf 827427) (lf 1130511267736879112) (lf 827427) (lf 827427)) (node (lf 3326231) (lf 8560027918612425900046) (lf 3326231) (lf 3326231))) (node (node (lf 12282159239) (lf 138546787237955) (lf 12282159239) (lf 12282159239)) (node (lf 98531217785703672605851654) (lf 7379517380278345973806) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15638241481) (lf 1130531059751780372) (lf 15638241481) (lf 15638241481)) (node (lf 3211601) (lf 8560226089090658467876) (lf 3211601) (lf 3211601))) (node (node (lf 7046733833) (lf 1135006070465789980) (lf 7046733833) (lf 7046733833)) (node (lf 12249124496039062568972) (lf 963869282075787316) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 140753327947984) (lf 17181925432) (lf 140753327947984) (lf 140753327947984)) (node (lf 3416479) (lf 1098987168514900038) (lf 3416479) (lf 3416479)))) (node (node (node (lf 4630814725) (lf 94562295316515) (lf 4630814725) (lf 4630814725)) (node (lf 1098981675319574692) (lf 918834384642424862) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 12618104419557713788950) (lf 9371909869724328706120) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 9335178535360133824700) (lf 8560036922513145774088) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 9961448981879698046982) (lf 5235015715) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 16980091053) (lf 819749695416352812) (lf 16980091053) (lf 16980091053)) (node (lf 1990887) (lf 698136016963354636) (lf 1990887) (lf 1990887)) (node (lf 3457325) (lf 747678905762365460) (lf 3457325) (lf 3457325))) (node (node (lf 1288046537603203086) (lf 138549404860512) (lf 1288046537603203086) (lf 1288046537603203086)) (node (lf 44535120453641) (lf 7527172397661583638574) (lf 44535120453641) (lf 44535120453641)) (node (lf 68726792233005) (lf 936838892849070116) (lf 68726792233005) (lf 68726792233005)) (node (lf 3277145) (lf 882796792335859750) (lf 3277145) (lf 3277145))) (node (node (lf 3020251173) (lf 6442975260) (lf 3020251173) (lf 3020251173)) (node (lf 61028331806791) (lf 1135007169977516086) (lf 61028331806791) (lf 61028331806791)) (node (lf 13724904574675183108148) (lf 140750642962500) (lf 13724904574675183108148) (lf 13724904574675183108148)) (node (lf 116559171977283) (lf 9076870070726705397868) (lf 116559171977283) (lf 116559171977283)))) (node (node (node (lf 4764852231) (lf 107213927219244) (lf 4764852231) (lf 4764852231)) (node (lf 93696104703966975552176150) (lf 109956397858846) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1549287205854937160) (lf 9372081008709192351820) (lf 1549287205854937160) (lf 1549287205854937160)) (node (lf 3187075) (lf 936823495189987336) (lf 3187075) (lf 3187075))) (node (node (lf 1543675923) (lf 139651063988288) (lf 1543675923) (lf 1543675923)) (node (lf 1597507) (lf 7896107278036934131756) (lf 1597507) (lf 1597507)) (node (lf 15638241477) (lf 1044920335097200652) (lf 15638241477) (lf 15638241477)) (node (lf 3506491) (lf 140747555143702) (lf 3506491) (lf 3506491))) (node (node (lf 99517413499013) (lf 138546786844700) (lf 99517413499013) (lf 99517413499013)) (node (lf 99135754527523827993837576) (lf 1144009971320078382) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 130307497500845) (lf 891803996086911014) (lf 130307497500845) (lf 130307497500845)) (node (lf 3195235) (lf 140750776483896) (lf 3195235) (lf 3195235))) (node (node (lf 8707709974640019669132) (lf 116553870327836) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14027432137) (lf 1135007169977778230) (lf 14027432137) (lf 14027432137)) (node (lf 2023543) (lf 138002668650576) (lf 2023543) (lf 2023543)) (lf 13086867484))) (node (node (node (lf 1122439) (lf 1135002771930857507) (lf 1122439) (lf 1122439)) (node (lf 1007679) (lf 139646433083422) (lf 1007679) (lf 1007679)) (node (lf 2056395) (lf 1144031961552781398) (lf 2056395) (lf 2056395)) (node (lf 3293449) (lf 140746884055052) (lf 3293449) (lf 3293449))) (node (node (lf 12147925125) (lf 1144024269602144328) (lf 12147925125) (lf 12147925125)) (node (lf 97926681115941660810297348) (lf 9298113870836938735660) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16577798375) (lf 1130511268139532302) (lf 16577798375) (lf 16577798375)) (node (lf 3227975) (lf 1044925280483213348) (lf 3227975) (lf 3227975))) (node (node (lf 1035927981061849222) (lf 95661806960668) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 7181295691) (lf 918833285130879028) (lf 7181295691) (lf 7181295691)) (node (lf 1144045712696983726) (lf 108862053597240) (lf 1144045712696983726) (lf 1144045712696983726)) (node (lf 3342703) (lf 936856480538820676) (lf 3342703) (lf 3342703))) (node (node (lf 1071961176664260750) (lf 810742494416699422) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 48933972369429) (lf 116553870327872) (lf 48933972369429) (lf 48933972369429)) (node (lf 16577650871) (lf 17180876888) (lf 16577650871) (lf 16577650871)) (lf 95662008287262))))) (node (node (node (node (node (lf 90117) (lf 100060054863902) (lf 90117) (lf 90117)) (node (lf 532525) (lf 94563234840606) (lf 532525) (lf 532525)) (node (lf 48933972254741) (lf 963886874261880896) (lf 48933972254741) (lf 48933972254741)) (node (lf 140204310323383) (lf 1130534363923857512) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 1646729) (lf 98960543318068) (lf 1646729) (lf 1646729)) (node (lf 1548459) (lf 117654187327518) (lf 1548459) (lf 1548459)) (node (lf 16980353229) (lf 698134917183275016) (lf 16980353229) (lf 16980353229)) (node (lf 3293453) (lf 936825694213242892) (lf 3293453) (lf 3293453))) (node (node (lf 30238650327059) (lf 112163273048140) (lf 30238650327059) (lf 30238650327059)) (node (lf 125908377215173) (lf 1135001672419639340) (lf 125908377215173) (lf 125908377215173)) (node (lf 16040911015) (lf 1130531059349127182) (lf 16040911015) (lf 16040911015)) (node (lf 3457353) (lf 7674728330355460833316) (lf 3457353) (lf 3457353))) (node (node (lf 7046750245) (lf 963865983540641820) (lf 7046750245) (lf 7046750245)) (node (lf 1053954476615417994) (lf 1135006070465888308) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 16040927441) (lf 16845045816) (lf 16040927441) (lf 16040927441)) (node (lf 3277173) (lf 1044942872669519940) (lf 3277173) (lf 3277173)))) (node (node (node (lf 1597575) (lf 13087014942) (lf 1597575) (lf 1597575)) (node (lf 64325255864341) (lf 819754091852234782) (lf 64325255864341) (lf 64325255864341)) (node (lf 65426915254355) (lf 954873077803106376) (lf 65426915254355) (lf 65426915254355)) (node (lf 2089211) (lf 8559919828922833928200) (lf 2089211) (lf 2089211))) (node (node (lf 112711552835723) (lf 100066497396790) (lf 112711552835723) (lf 112711552835723)) (node (lf 4362575917) (lf 6715425585324827770924) (lf 4362575917) (lf 4362575917)) (node (lf 876611) (lf 85221278679048) (lf 876611) (lf 876611)) (node (lf 3490077) (lf 7674728318260832927758) (lf 3490077) (lf 3490077))) (node (node (lf 1237129) (lf 116554675683395) (lf 1237129) (lf 1237129)) (node (lf 963880284776317062) (lf 819750796135940142) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 7449960491) (lf 85222217941014) (lf 7449960491) (lf 7449960491)) (node (lf 3342675) (lf 140748494929956) (lf 3342675) (lf 3342675))) (node (node (lf 1400875) (lf 100060793061404) (lf 1400875) (lf 1400875)) (node (lf 114912724033677) (lf 9298113875234985246772) (lf 114912724033677) (lf 114912724033677)) (node (lf 16577880275) (lf 936856485035114564) (lf 16577880275) (lf 16577880275)) (node (lf 3359103) (lf 1153052359779008582) (lf 3359103) (lf 3359103)))) (node (node (node (lf 10000375941) (lf 918828887084204067) (lf 10000375941) (lf 10000375941)) (node (lf 1499191) (lf 1135007169977434142) (lf 1499191) (lf 1499191)) (node (lf 135804116066455) (lf 963882476215320652) (lf 135804116066455) (lf 135804116066455)) (node (lf 141304358953199) (lf 1044909887320424456) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 9597722761) (lf 116553870237760) (lf 9597722761) (lf 9597722761)) (node (lf 8523358271) (lf 900814488306450476) (lf 8523358271) (lf 8523358271)) (node (lf 1990851) (lf 1130493675819008012) (lf 1990851) (lf 1990851)) (node (lf 3391797) (lf 891794095985967124) (lf 3391797) (lf 3391797))) (node (node (lf 303139) (lf 94560953024540) (lf 303139) (lf 303139)) (node (lf 57729796874309) (lf 9298059828740921819182) (lf 57729796874309) (lf 57729796874309)) (node (lf 139104127639757) (lf 1062939682415673380) (lf 139104127639757) (lf 139104127639757)) (node (lf 3473755) (lf 1153035864956862502) (lf 3473755) (lf 3473755))) (node (node (lf 7315234853) (lf 954873077803057180) (lf 7315234853) (lf 7315234853)) (node (lf 61028197523471) (lf 900819987475267638) (lf 61028197523471) (lf 61028197523471)) (node (lf 139104664576181) (lf 108862053744710) (lf 139104664576181) (lf 139104664576181)) (lf 98966985670684))) (node (node (node (lf 10134560903) (lf 95661806960675) (lf 10134560903) (lf 10134560903)) (node (lf 1107989974220161174) (lf 1144024264971190302) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1810643) (lf 1144031961552699470) (lf 1810643) (lf 1810643)) (node (lf 3285391) (lf 8781695088973470040072) (lf 3285391) (lf 3285391))) (node (node (lf 12013707411) (lf 109964249645128) (lf 12013707411) (lf 12013707411)) (node (lf 1614019) (lf 7822338316140471222316) (lf 1614019) (lf 1614019)) (node (lf 16443547845) (lf 1130534357749841932) (lf 16443547845) (lf 16443547845)) (node (lf 3506497) (lf 7305658340891777351716) (lf 3506497) (lf 3506497))) (node (node (lf 1026919682161262724) (lf 94562295316508) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 114912455614601) (lf 963865984212058158) (lf 114912455614601) (lf 114912455614601)) (node (lf 69826438324271) (lf 1044926383417786406) (lf 69826438324271) (lf 69826438324271)) (node (lf 3211625) (lf 1108015258624950328) (lf 3211625) (lf 3211625))) (node (node (lf 3154436111) (lf 963886874261880860) (lf 3154436111) (lf 3154436111)) (node (lf 5839167571) (lf 954873077803057216) (lf 5839167571) (lf 5839167571)) (node (lf 69826975031351) (lf 1071971070926241872) (lf 69826975031351) (lf 69826975031351)) (lf 117653516083228)))) (node (node (node (node (lf 155655) (lf 109964249595934) (lf 155655) (lf 155655)) (node (lf 7717953587) (lf 1135001672419213342) (lf 7717953587) (lf 7717953587)) (node (lf 12544182333624451366932) (lf 117654187327552) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 16577896681) (lf 140754334580840) (lf 16577896681) (lf 16577896681))) (node (node (lf 5033287691) (lf 918833290969448500) (lf 5033287691) (lf 5033287691)) (node (lf 1564843) (lf 1144052852273938462) (lf 1564843) (lf 1564843)) (node (lf 193520556769360) (lf 738675560167014408) (lf 193520556769360) (lf 193520556769360)) (node (lf 3326223) (lf 6051207674188580175886) (lf 3326223) (lf 3326223))) (node (node (lf 47832447049751) (lf 116561319460942) (lf 47832447049751) (lf 47832447049751)) (node (lf 7822338331541218279556) (lf 7379508373079091216430) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 9076870068535266164902) (lf 1130534357884059662) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3457357) (lf 7674737337554715590692) (lf 3457357) (lf 3457357))) (node (node (lf 3825524745) (lf 819754091852234780) (lf 3825524745) (lf 3825524745)) (node (lf 59928820162629) (lf 900818887963639860) (lf 59928820162629) (lf 59928820162629)) (node (lf 17248919761) (lf 138004547862584) (lf 17248919761) (lf 17248919761)) (node (lf 3309943) (lf 9076861041537218084932) (lf 3309943) (lf 3309943)))) (node (node (node (lf 7158066364012550996100) (lf 139648916504606) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 93091568025198314593337364) (lf 98961281417246) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 65426915254295) (lf 1144024264971239496) (lf 65426915254295) (lf 65426915254295)) (node (lf 14020088513050675347516) (lf 7674584199774221926408) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 918828891447050372) (lf 1135007169977540662) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 4094074909) (lf 810742496161595436) (lf 4094074909) (lf 4094074909)) (node (lf 106994141370981130044981282) (lf 1062934733338279944) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3440927) (lf 140747018534926) (lf 3440927) (lf 3440927))) (node (node (lf 237595) (lf 1144030862041055299) (lf 237595) (lf 237595)) (node (lf 1646665) (lf 918829986595995694) (lf 1646665) (lf 1646665)) (node (lf 16040943819) (lf 747687708499165220) (lf 16040943819) (lf 16040943819)) (node (lf 3490133) (lf 882796790993584166) (lf 3490133) (lf 3490133))) (node (node (lf 90068884478223274941366282) (lf 1135007169977434140) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 8117504253868195217548) (lf 1144013269855109172) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 68727329415253) (lf 1044942876092203076) (lf 68727329415253) (lf 68727329415253)) (node (lf 3473791) (lf 1098992666073038928) (lf 3473791) (lf 3473791)))) (node (node (node (lf 13221666949) (lf 107213927071788) (lf 13221666949) (lf 13221666949)) (node (lf 65424767508519) (lf 5235015710) (lf 65424767508519) (lf 65424767508519)) (node (lf 1108003719927611542) (lf 7896161338824648720460) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 9445881521099197104318) (lf 882780299661443080) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 1712271) (lf 6442999872) (lf 1712271) (lf 1712271)) (node (lf 4228243487) (lf 963864884029161516) (lf 4228243487) (lf 4228243487)) (node (lf 7047258181) (lf 137998104985612) (lf 7047258181) (lf 7047258181)) (node (lf 3522869) (lf 7231862349700968775702) (lf 3522869) (lf 3522869))) (node (node (lf 1351843) (lf 4295213084) (lf 1351843) (lf 1351843)) (node (lf 57729259970569) (lf 918829987938271278) (lf 57729259970569) (lf 57729259970569)) (node (lf 15906676941) (lf 140748495478820) (lf 15906676941) (lf 15906676941)) (node (lf 3375457) (lf 891820483057057848) (lf 3375457) (lf 3375457))) (node (node (lf 130304812884133) (lf 1144024264971190300) (lf 130304812884133) (lf 130304812884133)) (node (lf 12322920480632667160590) (lf 9298077847537477845046) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 16443547861) (lf 1062958374113345606) (lf 16443547861) (lf 16443547861)) (lf 4496818204))) (node (node (node (lf 11208351879) (lf 918829992434565166) (lf 11208351879) (lf 11208351879)) (node (lf 3825655861) (lf 112156629106718) (lf 3825655861) (lf 3825655861)) (node (lf 1827027) (lf 963886874932985940) (lf 1827027) (lf 1827027)) (node (lf 3449251) (lf 1153052355618258952) (lf 3449251) (lf 3449251))) (node (node (lf 46731190509587) (lf 963880277192015907) (lf 46731190509587) (lf 46731190509587)) (node (lf 1613893) (lf 954857684640317484) (lf 1613893) (lf 1613893)) (node (lf 7449944167) (lf 738675560569667598) (lf 7449944167) (lf 7449944167)) (node (lf 3195205) (lf 9002758795676143108132) (lf 3195205) (lf 3195205))) (node (node (lf 3691307015) (lf 954857684640038940) (lf 3691307015) (lf 3691307015)) (node (lf 128106595131529) (lf 1144009971320225838) (lf 128106595131529) (lf 128106595131529)) (node (lf 17114718443) (lf 1071947981182058534) (lf 17114718443) (lf 17114718443)) (node (lf 3244397) (lf 7674737355146901635140) (lf 3244397) (lf 3244397))) (node (node (lf 61026049810471) (lf 117654187327516) (lf 61026049810471) (lf 61026049810471)) (node (lf 14430150867) (lf 1144024264971190336) (lf 14430150867) (lf 14430150867)) (node (lf 16577880279) (lf 140754334384208) (lf 16577880279) (lf 16577880279)) (lf 138549404860444)))) (node (node (node (node (lf 548883) (lf 5235040286) (lf 548883) (lf 548883)) (node (lf 16308936883) (lf 95661806960670) (lf 16308936883) (lf 16308936883)) (node (lf 134704470204565) (lf 139646433230912) (lf 134704470204565) (lf 134704470204565)) (node (lf 140753999134952) (lf 1130537662727225452) (lf 140753999134952) (lf 140753999134952))) (node (node (lf 24740957888523) (lf 963869287243235380) (lf 24740957888523) (lf 24740957888523)) (node (lf 1466523) (lf 7379481350381815316524) (lf 1466523) (lf 1466523)) (node (lf 193520556769360) (lf 85221278416904) (lf 193520556769360) (lf 193520556769360)) (node (lf 3211543) (lf 7305649321597894688782) (lf 3211543) (lf 3211543))) (node (node (lf 84023517546408279781031942) (lf 6443089987) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1630279) (lf 810743596881182766) (lf 1630279) (lf 1630279)) (node (lf 15638257865) (lf 137998641856532) (lf 15638257865) (lf 15638257865)) (node (lf 3457359) (lf 9076689887159191650340) (lf 3457359) (lf 3457359))) (node (node (lf 303113) (lf 98961281417244) (lf 303113) (lf 303113)) (node (lf 12249124497688531386436) (lf 918833286473154612) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 130857723298000) (lf 138005219033144) (lf 130857723298000) (lf 130857723298000)) (node (lf 3219847) (lf 1153035867104346182) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1409392645) (lf 810742494416699427) (lf 1409392645) (lf 1409392645)) (node (lf 134702859460757) (lf 1135006070465789982) (lf 134702859460757) (lf 134702859460757)) (node (lf 65426780905495) (lf 9371900862525073948744) (lf 65426780905495) (lf 65426780905495)) (node (lf 9445872513900345131196) (lf 7231871349203642138632) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 25840603750407) (lf 112161125400640) (lf 25840603750407) (lf 25840603750407)) (node (lf 8389107741) (lf 9371756731943835041836) (lf 8389107741) (lf 8389107741)) (node (lf 1876163) (lf 140747891343368) (lf 1876163) (lf 1876163)) (node (lf 3309861) (lf 7305649324896429572116) (lf 3309861) (lf 3309861))) (node (node (lf 1279055281468424212) (lf 1135024762163740739) (lf 1279055281468424212) (lf 1279055281468424212)) (node (lf 40136939708425) (lf 95663954591790) (lf 40136939708425) (lf 40136939708425)) (node (lf 68726792478765) (lf 882795697320525860) (lf 68726792478765) (lf 68726792478765)) (node (lf 3539287) (lf 1098969576328593446) (lf 3539287) (lf 3539287))) (node (node (lf 11745452171) (lf 5235015708) (lf 11745452171) (lf 11745452171)) (node (lf 8707854109071898083468) (lf 100060793143350) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 68727329169461) (lf 1071964473856475204) (lf 68727329169461) (lf 68727329169461)) (node (lf 107214463729699) (lf 1108015258624950360) (lf 107214463729699) (lf 107214463729699)))) (node (node (node (lf 4764803079) (lf 94564442800163) (lf 4764803079) (lf 4764803079)) (node (lf 93694038668630720082395158) (lf 138546787123230) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 53332287348809) (lf 9298122895628379537484) (lf 53332287348809) (lf 53332287348809)) (node (lf 2105599) (lf 891787498916200456) (lf 2105599) (lf 2105599))) (node (node (lf 1712265) (lf 138546787147840) (lf 1712265) (lf 1712265)) (node (lf 17114325175) (lf 7527172396562072010796) (lf 17114325175) (lf 17114325175)) (node (lf 6778560549) (lf 936833944040112140) (lf 6778560549) (lf 6778560549)) (node (lf 3506487) (lf 8560027923010472411158) (lf 3506487) (lf 3506487))) (node (node (lf 1351717) (lf 116553869934620) (lf 1351717) (lf 1351717)) (node (lf 57730333745161) (lf 963865983540903982) (lf 57730333745161) (lf 57730333745161)) (node (lf 15906480301) (lf 137999849816102) (lf 15906480301) (lf 15906480301)) (node (lf 3514795) (lf 140750642249784) (lf 3514795) (lf 3514795))) (node (node (lf 1062952877763674276) (lf 112156629106716) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 53331750412361) (lf 9298113876334496874550) (lf 53331750412361) (lf 53331750412361)) (node (lf 139104664461493) (lf 140750776918086) (lf 139104664461493) (lf 139104664461493)) (lf 112155286855708))) (node (node (node (lf 13356032135) (lf 95663954444323) (lf 13356032135) (lf 13356032135)) (node (lf 1007677) (lf 117653516173342) (lf 1007677) (lf 1007677)) (node (lf 1728715) (lf 1144030862041153620) (lf 1728715) (lf 1728715)) (node (lf 3178761) (lf 7305649320498383061004) (lf 3178761) (lf 3178761))) (node (node (lf 10182981059645083369476) (lf 1135017065582231619) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 97926681115943860034904130) (lf 1144008871808450604) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 7986798663) (lf 85221681070094) (lf 7986798663) (lf 7986798663)) (node (lf 3342661) (lf 891802890870915108) (lf 3342661) (lf 3342661))) (node (node (lf 819750800901554310) (lf 1144008871808172060) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1044949476249747592) (lf 819754094670823476) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 17114718383) (lf 140754334040102) (lf 17114718383) (lf 17114718383)) (node (lf 3244399) (lf 8781541999571487998020) (lf 3244399) (lf 3244399))) (node (node (lf 855780147877691534) (lf 139646433230876) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 14430134419) (lf 112156629106752) (lf 14430134419) (lf 14430134419)) (node (lf 17114783927) (lf 138004547862616) (lf 17114783927) (lf 17114783927)) (lf 94568939094046)))) (node (node (node (node (lf 1597573) (lf 116561319460894) (lf 1597573) (lf 1597573)) (node (lf 31339638579221) (lf 963865983540641822) (lf 31339638579221) (lf 31339638579221)) (node (lf 1098995421161226388) (lf 7896125307828606435400) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 17181868264) (lf 140754334629998) (lf 17181868264) (lf 17181868264))) (node (node (lf 42334217805837) (lf 98962489499700) (lf 42334217805837) (lf 42334217805837)) (node (lf 2056347) (lf 7895990184446622285868) (lf 2056347) (lf 2056347)) (node (lf 876647) (lf 891797947497889800) (lf 876647) (lf 876647)) (node (lf 3375389) (lf 8781388847497343172622) (lf 3375389) (lf 3375389))) (node (node (lf 14429642887) (lf 138551552344142) (lf 14429642887) (lf 14429642887)) (node (lf 98531217821732469624815622) (lf 7527091332868290822190) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1908937) (lf 1062934734143586324) (lf 1908937) (lf 1908937)) (node (lf 3244369) (lf 1044925280483475492) (lf 3244369) (lf 3244369))) (node (node (lf 466953) (lf 1144013269854748700) (lf 466953) (lf 466953)) (node (lf 12249124497688531337228) (lf 98962489589812) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 1990771) (lf 891820483057057819) (lf 1990771) (lf 1990771)) (node (lf 3441021) (lf 140750776631366) (lf 3441021) (lf 3441021)))) (node (node (node (lf 9463472261) (lf 94568939257900) (lf 9463472261) (lf 9463472261)) (node (lf 1098981675319574676) (lf 100060793061406) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 12618104419007622332438) (lf 1135017065582428232) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 1720444884832141422) (lf 1153012773199069192) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 9961593105863866925062) (lf 10939383872) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 138551150149804) (lf 7822239236948668891180) (lf 138551150149804) (lf 138551150149804)) (node (lf 1892547) (lf 1130481581190922252) (lf 1892547) (lf 1892547)) (node (lf 3326257) (lf 81369766494228) (lf 3326257) (lf 3326257))) (node (node (lf 1288063580369010710) (lf 138546787385411) (lf 1288063580369010710) (lf 1288063580369010710)) (node (lf 57730333745223) (lf 900815588220796974) (lf 57730333745223) (lf 57730333745223)) (node (lf 13429720636300764741676) (lf 90170356072484) (lf 13429720636300764741676) (lf 13429720636300764741676)) (node (lf 3293529) (lf 7674737338654227218470) (lf 3293529) (lf 3293529))) (node (node (lf 3020251149) (lf 138546787123228) (lf 3020251149) (lf 3020251149)) (node (lf 44535523106831) (lf 1144014369366474806) (lf 44535523106831) (lf 44535523106831)) (node (lf 16980549875) (lf 140750642700356) (lf 16980549875) (lf 16980549875)) (lf 10938990620))) (node (node (node (lf 2617434119) (lf 1144008874291871788) (lf 2617434119) (lf 2617434119)) (node (lf 93696104730989123407757334) (lf 954873077803057182) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 680011) (lf 116554675683406) (lf 680011) (lf 680011)) (node (lf 3195139) (lf 8560226073697495678984) (lf 3195139) (lf 3195139))) (node (node (lf 3422724115) (lf 918844280247222307) (lf 3422724115) (lf 3422724115)) (node (lf 565315) (lf 900814489917128748) (lf 565315) (lf 565315)) (node (lf 15638241445) (lf 1130531059214909452) (lf 15638241445) (lf 15638241445)) (node (lf 3522875) (lf 7674728322658879438870) (lf 3522875) (lf 3522875))) (node (node (lf 125906229502117) (lf 139646432690204) (lf 125906229502117) (lf 125906229502117)) (node (lf 114912455614661) (lf 7896161322331974303790) (lf 114912455614661) (lf 114912455614661)) (node (lf 139104127393965) (lf 1130512369261789222) (lf 139104127393965) (lf 139104127393965)) (node (lf 3228003) (lf 114355115524152) (lf 3228003) (lf 3228003))) (node (node (lf 1062952877763625100) (lf 117653516173340) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 14027432137) (lf 1144014369366736950) (lf 14027432137) (lf 14027432137)) (node (lf 69826975260759) (lf 1044949473161969744) (lf 69826975260759) (lf 69826975260759)) (lf 116559171977244))) (node (node (node (lf 13490004103) (lf 1135002774548742190) (lf 13490004103) (lf 13490004103)) (node (lf 417835) (lf 963886874261880862) (lf 417835) (lf 417835)) (node (lf 1663131) (lf 9372081014206750490710) (lf 1663131) (lf 1663131)) (node (lf 3326217) (lf 7305793435686459179020) (lf 3326217) (lf 3326217))) (node (node (lf 14295408773) (lf 112161125417036) (lf 14295408773) (lf 14295408773)) (node (lf 97926681115943859833552900) (lf 9371900847131911159852) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15638257863) (lf 891797947900542990) (lf 15638257863) (lf 15638257863)) (node (lf 3260743) (lf 1098968476816965668) (lf 3260743) (lf 3260743))) (node (node (lf 8486322024707295297670) (lf 900815587817930780) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 5302214667) (lf 98961281515572) (lf 5302214667) (lf 5302214667)) (node (lf 16040960233) (lf 138001997414456) (lf 16040960233) (lf 16040960233)) (node (lf 3482023) (lf 8560226106682844512324) (lf 3482023) (lf 3482023))) (node (node (lf 1071961176664227982) (lf 819749693805658142) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 64327135158341) (lf 117653516173376) (lf 64327135158341) (lf 64327135158341)) (node (lf 140204310421719) (lf 17181925464) (lf 140204310421719) (lf 140204310421719)) (lf 98966985670686))))) (node (node (node (node (node (lf 155653) (lf 10939269150) (lf 155653) (lf 155653)) (node (lf 167130062766124) (lf 954857684640038942) (lf 167130062766124) (lf 167130062766124)) (node (lf 64327403610133) (lf 116554675683392) (lf 64327403610133) (lf 64327403610133)) (node (lf 140204310192311) (lf 1130537662458789992) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 1006739467) (lf 107214463828020) (lf 1006739467) (lf 1006739467)) (node (lf 1548443) (lf 1135024762163740702) (lf 1548443) (lf 1548443)) (node (lf 138553297895628) (lf 698136016694919176) (lf 138553297895628) (lf 138553297895628)) (node (lf 3162383) (lf 1062926485121859596) (lf 3162383) (lf 3162383))) (node (node (lf 47830836371475) (lf 1135019264605519939) (lf 47830836371475) (lf 47830836371475)) (node (lf 117111478853765) (lf 1144008871808598060) (lf 117111478853765) (lf 117111478853765)) (node (lf 16577781959) (lf 1062934733740933134) (lf 16577781959) (lf 16577781959)) (node (lf 3244363) (lf 882795692824231972) (lf 3244363) (lf 3244363))) (node (node (lf 466983) (lf 95663954444316) (lf 466983) (lf 466983)) (node (lf 1679437) (lf 1144013269854847028) (lf 1679437) (lf 1679437)) (node (lf 17248936145) (lf 127553751547960) (lf 17248936145) (lf 17248936145)) (node (lf 3342709) (lf 1107993268392230980) (lf 3342709) (lf 3342709)))) (node (node (node (lf 1597579) (lf 138549404860446) (lf 1597579) (lf 1597579)) (node (lf 64324987297813) (lf 98960341893150) (lf 64324987297813) (lf 64324987297813)) (node (lf 48934106587159) (lf 963880277192065096) (lf 48934106587159) (lf 48934106587159)) (node (lf 2056435) (lf 1152998479547695112) (lf 2056435) (lf 2056435))) (node (node (lf 11610988677) (lf 107214598045750) (lf 11610988677) (lf 11610988677)) (node (lf 4362575901) (lf 810742495222071340) (lf 4362575901) (lf 4362575901)) (node (lf 876579) (lf 137997836812296) (lf 876579) (lf 876579)) (node (lf 3522845) (lf 882783598196326414) (lf 3522845) (lf 3522845))) (node (node (lf 1220745) (lf 116561319559252) (lf 1220745) (lf 1220745)) (node (lf 1035937878814244998) (lf 9297978763947629002798) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 16040960235) (lf 137998776074262) (lf 16040960235) (lf 16040960235)) (node (lf 3375445) (lf 9076843009546522525732) (lf 3375445) (lf 3375445))) (node (node (lf 3154485291) (lf 954863182198259740) (lf 3154485291) (lf 3154485291)) (node (lf 130306960629957) (lf 963869282746941492) (lf 130306960629957) (lf 130306960629957)) (node (lf 16577880243) (lf 1130517868833275972) (lf 16577880243) (lf 16577880243)) (node (lf 3383707) (lf 1153055658313941062) (lf 3383707) (lf 3383707)))) (node (node (node (lf 11074117765) (lf 918828892922937388) (lf 11074117765) (lf 11074117765)) (node (lf 31339772796951) (lf 1144014369366392862) (lf 31339772796951) (lf 31339772796951)) (node (lf 1108007568553951430) (lf 112156629123148) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 9445881521099734106334) (lf 140746615619592) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 1171597) (lf 116561319460928) (lf 1171597) (lf 1171597)) (node (lf 4228309039) (lf 918828887084367916) (lf 4228309039) (lf 4228309039)) (node (lf 1990819) (lf 747682759690207244) (lf 1990819) (lf 1990819)) (node (lf 3424565) (lf 936830092259754004) (lf 3424565) (lf 3424565))) (node (node (lf 319523) (lf 95660598870044) (lf 319523) (lf 319523)) (node (lf 44535120437257) (lf 9371846805035894243374) (lf 44535120437257) (lf 44535120437257)) (node (lf 139104127639725) (lf 1130533259848810532) (lf 139104127639725) (lf 139104127639725)) (node (lf 3490139) (lf 140748629147686) (lf 3490139) (lf 3490139))) (node (node (lf 7315234829) (lf 963880277192015900) (lf 7315234829) (lf 7315234829)) (node (lf 12322920481182758551622) (lf 9371846809433940754486) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 16980549861) (lf 138001997561926) (lf 16980549861) (lf 16980549861)) (lf 100066497314844))) (node (node (node (lf 11208302727) (lf 95668450885678) (lf 11208302727) (lf 11208302727)) (node (lf 1107986125593821334) (lf 112155421147166) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1810635) (lf 138546787385422) (lf 1810635) (lf 1810635)) (node (lf 3293443) (lf 1153049057083326472) (lf 3293443) (lf 3293443))) (node (node (lf 7748434236364146507923) (lf 954873077803057187) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1630403) (lf 918828888426643500) (lf 1630403) (lf 1630403)) (node (lf 16443547813) (lf 1130537656284774412) (lf 16443547813) (lf 16443547813)) (node (lf 3522881) (lf 7674593222366639472676) (lf 3522881) (lf 3522881))) (node (node (lf 8412526040113556504708) (lf 900814488306286620) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 128106595147913) (lf 9298122879135705120814) (lf 128106595147913) (lf 128106595147913)) (node (lf 69826438291535) (lf 1130531060959739942) (lf 69826438291535) (lf 69826438291535)) (node (lf 3309929) (lf 140753326932024) (lf 3309929) (lf 3309929))) (node (node (lf 7449468967) (lf 116554675683356) (lf 7449468967) (lf 7449468967)) (node (lf 7718215763) (lf 963880277192015936) (lf 7718215763) (lf 7718215763)) (node (lf 13798732086116386390070) (lf 1071971068778758224) (lf 13798732086116386390070) (lf 13798732086116386390070)) (lf 117660831105052)))) (node (node (node (node (lf 548871) (lf 112155286593566) (lf 548871) (lf 548871)) (node (lf 92487031301390908245950482) (lf 1144008871808172062) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 12544308434414017740820) (lf 1135024762163740736) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 17249001705) (lf 1071986464089030764) (lf 17249001705) (lf 17249001705))) (node (node (lf 13624254603) (lf 107214463942708) (lf 13624254603) (lf 13624254603)) (node (lf 1564827) (lf 6641611587432091074604) (lf 1564827) (lf 1564827)) (node (lf 193520556769360) (lf 1130493675550572552) (lf 193520556769360) (lf 193520556769360)) (node (lf 3195157) (lf 6125057700878335901710) (lf 3195157) (lf 3195157))) (node (node (lf 10256632915856606773254) (lf 117653516173379) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 8412634141899923931268) (lf 7527082325669036064814) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1908841) (lf 140754333843470) (lf 1908841) (lf 1908841)) (node (lf 3490125) (lf 891802892078989348) (lf 3490125) (lf 3490125))) (node (node (lf 7046897703) (lf 98960341893148) (lf 7046897703) (lf 7046897703)) (node (lf 44535388872717) (lf 9371846808334429126708) (lf 44535388872717) (lf 44535388872717)) (node (lf 17248886993) (lf 130852286480440) (lf 17248886993) (lf 17248886993)) (node (lf 3342711) (lf 936857580050448454) (lf 3342711) (lf 3342711)))) (node (node (node (lf 1089541) (lf 139646432993310) (lf 1089541) (lf 1089541)) (node (lf 93091568025196665124454420) (lf 954862082686615582) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 65426781003847) (lf 7896161336625625464904) (lf 65426781003847) (lf 65426781003847)) (node (lf 1711436586065756220) (lf 738665111585325064) (lf 1711436586065756220) (lf 1711436586065756220))) (node (node (lf 1171471) (lf 1144014371850010678) (lf 1171471) (lf 1171471)) (node (lf 8389107765) (lf 7822230229749414133804) (lf 8389107765) (lf 8389107765)) (node (lf 1892581) (lf 1130533257969762312) (lf 1892581) (lf 1892581)) (node (lf 3473695) (lf 9076861011850404134926) (lf 3473695) (lf 3473695))) (node (node (lf 253979) (lf 117654187327555) (lf 253979) (lf 253979)) (node (lf 44535120453701) (lf 95662746632238) (lf 44535120453701) (lf 44535120453701)) (node (lf 9224444023324234301610) (lf 1130494776941264932) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3359063) (lf 936839987327336486) (lf 3359063) (lf 3359063))) (node (node (lf 11745468587) (lf 1144014369366392860) (lf 11745468587) (lf 11745468587)) (node (lf 8707800064226900869260) (lf 9372080995515052818484) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 68727329415221) (lf 1130531062973005892) (lf 68727329415221) (lf 68727329415221)) (node (lf 3506559) (lf 1107999865461997648) (lf 3506559) (lf 3506559)))) (node (node (node (lf 13221798021) (lf 954857684640038947) (lf 13221798021) (lf 13221798021)) (node (lf 65424767508503) (lf 116553870213150) (lf 65424767508503) (lf 65424767508503)) (node (lf 1108007568553853078) (lf 954875277631717452) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 9408965512754617893054) (lf 8560172030501967134728) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 1155209) (lf 13087014976) (lf 1155209) (lf 1155209)) (node (lf 8523341871) (lf 94564442964012) (lf 8523341871) (lf 8523341871)) (node (lf 7852630117) (lf 882790748511567884) (lf 7852630117) (lf 7852630117)) (node (lf 3359031) (lf 7305649325995941199894) (lf 3359031) (lf 3359031))) (node (node (lf 1368227) (lf 109955994861596) (lf 1368227) (lf 1368227)) (node (lf 57730333810761) (lf 9298077843139431333934) (lf 57730333810761) (lf 57730333810761)) (node (lf 15906676909) (lf 140748495216676) (lf 15906676909) (lf 15906676909)) (node (lf 3408225) (lf 936856480001851448) (lf 3408225) (lf 3408225))) (node (node (lf 130303739076749) (lf 112155421147164) (lf 130303739076749) (lf 130303739076749)) (node (lf 1712209) (lf 9371864823832450269238) (lf 1712209) (lf 1712209)) (node (lf 16443547829) (lf 1130533262130511942) (lf 16443547829) (lf 16443547829)) (lf 109962102112284))) (node (node (node (lf 13355835527) (lf 918841538044854318) (lf 13355835527) (lf 13355835527)) (node (lf 4362543159) (lf 1135019264605519902) (lf 4362543159) (lf 4362543159)) (node (lf 1827019) (lf 9298122900026426048596) (lf 1827019) (lf 1827019)) (node (lf 3482023) (lf 1153055654153191432) (lf 3482023) (lf 3482023))) (node (node (lf 29139004465157) (lf 963880277192015939) (lf 29139004465157) (lf 29139004465157)) (node (lf 46734412161093) (lf 963864884029276204) (lf 46734412161093) (lf 46734412161093)) (node (lf 7047274567) (lf 738668412469018638) (lf 7047274567) (lf 7047274567)) (node (lf 3227973) (lf 9076545771971115532324) (lf 3227973) (lf 3227973))) (node (node (lf 88859811120685952352403462) (lf 963864884028997660) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 128107132035209) (lf 9372080992216517935150) (lf 128107132035209) (lf 128107132035209)) (node (lf 16040943791) (lf 1130534359494672422) (lf 16040943791) (lf 16040943791)) (node (lf 3260781) (lf 891820484265033796) (lf 3260781) (lf 3260781))) (node (node (lf 61026049810447) (lf 1135024762163740700) (lf 61026049810447) (lf 61026049810447)) (node (lf 16309199059) (lf 112155421147200) (lf 16309199059) (lf 16309199059)) (node (lf 16577880247) (lf 127553751547992) (lf 16577880247) (lf 16577880247)) (lf 138546787147804)))) (node (node (node (node (lf 77978150488493595035746308) (lf 13086867486) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12282388627) (lf 918829986595848222) (lf 12282388627) (lf 12282388627)) (node (lf 1098999269653364932) (lf 1144052852273938496) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 17181884660) (lf 1108015261108060268) (lf 17181884660) (lf 17181884660))) (node (node (lf 42333143932939) (lf 963869282075697204) (lf 42333143932939) (lf 42333143932939)) (node (lf 2056371) (lf 7527055302971760164908) (lf 2056371) (lf 2056371)) (node (lf 843877) (lf 137997836550152) (lf 843877) (lf 843877)) (node (lf 3277079) (lf 7674584203072756809742) (lf 3277079) (lf 3277079))) (node (node (lf 12282159251) (lf 13087014990) (lf 12282159251) (lf 12282159251)) (node (lf 47834058006599) (lf 9297969756748374245422) (lf 47834058006599) (lf 47834058006599)) (node (lf 1908965) (lf 1130511268542185492) (lf 1908965) (lf 1908965)) (node (lf 3539279) (lf 1153030367264423972) (lf 3539279) (lf 3539279))) (node (node (lf 860197) (lf 963869282075574300) (lf 860197) (lf 860197)) (node (lf 12248998395249496195084) (lf 9298077846437966217268) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 140753462198480) (lf 17181139000) (lf 140753462198480) (lf 140753462198480)) (node (lf 3375485) (lf 1044943972181147718) (lf 3375485) (lf 3375485)))) (node (node (node (lf 4630618117) (lf 810742501865848876) (lf 4630618117) (lf 4630618117)) (node (lf 134702322458773) (lf 1144013269854748702) (lf 134702322458773) (lf 134702322458773)) (node (lf 12618104419557713788998) (lf 963880277863219272) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 9445872513900345000124) (lf 7674593206973476683784) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 43432789794823) (lf 112155286855744) (lf 43432789794823) (lf 43432789794823)) (node (lf 12685058221) (lf 819749694476828716) (lf 12685058221) (lf 12685058221)) (node (lf 1876131) (lf 140746616168456) (lf 1876131) (lf 1876131)) (node (lf 3309863) (lf 7674584206371291693076) (lf 3309863) (lf 3309863))) (node (node (lf 1279055281468424204) (lf 1144031961552699459) (lf 1279055281468424204) (lf 1279055281468424204)) (node (lf 48933703852103) (lf 1135002771931004974) (lf 48933703852103) (lf 48933703852103)) (node (lf 68726792429645) (lf 891802896575283236) (lf 68726792429645) (lf 68726792429645)) (node (lf 3178841) (lf 140748628885542) (lf 3178841) (lf 3178841))) (node (node (lf 15772016811) (lf 116553870213148) (lf 15772016811) (lf 15772016811)) (node (lf 61028331806795) (lf 954863182198341686) (lf 61028331806795) (lf 61028331806795)) (node (lf 13724936101522781798484) (lf 1130534361507938372) (lf 13724936101522781798484) (lf 13724936101522781798484)) (node (lf 98966985793588) (lf 140753998102616) (lf 98966985793588) (lf 98966985793588)))) (node (node (node (lf 1543626759) (lf 94568939520044) (lf 1543626759) (lf 1543626759)) (node (lf 93696104730989123407855654) (lf 139646432968734) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 53332287332425) (lf 1135019264605683788) (lf 53332287332425) (lf 53332287332425)) (node (lf 2105597) (lf 8560181037701221892104) (lf 2105597) (lf 2105597))) (node (node (lf 114358739894408) (lf 139648916504640) (lf 114358739894408) (lf 114358739894408)) (node (lf 17114325167) (lf 900814488709169196) (lf 17114325167) (lf 17114325167)) (node (lf 15906709733) (lf 85221547114508) (lf 15906709733) (lf 15906709733)) (node (lf 3359035) (lf 9076536757075279380502) (lf 3359035) (lf 3359035))) (node (node (lf 3557138469) (lf 117653515780124) (lf 3557138469) (lf 3557138469)) (node (lf 99135754527527676485877828) (lf 95663954706478) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 139104127590605) (lf 882796796832153638) (lf 139104127590605) (lf 139104127590605)) (node (lf 3539297) (lf 936857579513495608) (lf 3539297) (lf 3539297))) (node (node (lf 1062944631225090188) (lf 1135019264605519900) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 53331750395977) (lf 963870382258569270) (lf 53331750395977) (lf 53331750395977)) (node (lf 139104664330421) (lf 140754334302278) (lf 139104664330421) (lf 139104664330421)) (lf 112163272884252))) (node (node (node (lf 1122313) (lf 95668451147822) (lf 1122313) (lf 1122313)) (node (lf 516147) (lf 6443089950) (lf 516147) (lf 516147)) (node (lf 2056403) (lf 9372081013107238862932) (lf 2056403) (lf 2056403)) (node (lf 3211529) (lf 7674584201973245181964) (lf 3211529) (lf 3211529))) (node (node (lf 12147925139) (lf 1135017070347386952) (lf 12147925139) (lf 12147925139)) (node (lf 97926090784102505085681668) (lf 7896161321232462676012) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 6912794663) (lf 137998239203342) (lf 6912794663) (lf 6912794663)) (node (lf 3162439) (lf 936838887815708708) (lf 3162439) (lf 3162439))) (node (node (lf 1035927981531652258) (lf 810743593928343580) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 1044949476249731208) (lf 9297978767246163886132) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 140203773485231) (lf 107762541953080) (lf 140203773485231) (lf 140203773485231)) (node (lf 3285391) (lf 9002902928456405270596) (lf 3285391) (lf 3285391))) (node (node (lf 1071961176664260774) (lf 1144052852273938460) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1744981) (lf 1135019264605519936) (lf 1744981) (lf 1744981)) (node (lf 16577781975) (lf 134148673929304) (lf 16577781975) (lf 16577781975)) (lf 107213926793246)))) (node (node (node (node (lf 1138823) (lf 117653516083230) (lf 1138823) (lf 1138823)) (node (lf 64324987412501) (lf 95663954444318) (lf 64324987412501) (lf 64324987412501)) (node (lf 9003002017000365523092) (lf 918844281589432392) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1024123) (lf 140753863925876) (lf 1024123) (lf 1024123))) (node (node (lf 9887797121270128132100) (lf 1135006073083625524) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 9224227824150015983770) (lf 783720899605282860) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 843843) (lf 1130512367248523272) (lf 843843) (lf 843843)) (node (lf 3391773) (lf 9076536752677232869390) (lf 3391773) (lf 3391773))) (node (node (lf 14429905047) (lf 963886874261880899) (lf 14429905047) (lf 14429905047)) (node (lf 127008023060679) (lf 819750794927980590) (lf 127008023060679) (lf 127008023060679)) (node (lf 7449976939) (lf 1130533258775068692) (lf 7449976939) (lf 7449976939)) (node (lf 3162451) (lf 1062939679261392932) (lf 3162451) (lf 3162451))) (node (node (lf 860217) (lf 100059853537308) (lf 860217) (lf 860217)) (node (lf 130305886871749) (lf 1135006070466002996) (lf 130305886871749) (lf 130305886871749)) (node (lf 7986913395) (lf 891820488761327684) (lf 7986913395) (lf 7986913395)) (node (lf 3473789) (lf 1153049061244076102) (lf 3473789) (lf 3473789)))) (node (node (node (lf 10000343173) (lf 107213926957100) (lf 10000343173) (lf 10000343173)) (node (lf 1098977826827436180) (lf 954863182198259742) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 135804116164807) (lf 1144024264971386952) (lf 135804116164807) (lf 135804116164807)) (node (lf 1720444884832141374) (lf 882780298319167496) (lf 1720444884832141374) (lf 1720444884832141374))) (node (node (lf 11745222795) (lf 5235040320) (lf 11745222795) (lf 11745222795)) (node (lf 4362592311) (lf 819749696624312364) (lf 4362592311) (lf 4362592311)) (node (lf 1892515) (lf 698139315498287116) (lf 1892515) (lf 1892515)) (node (lf 3195187) (lf 140747420925972) (lf 3195187) (lf 3195187))) (node (node (lf 1288063580369010702) (lf 139646433230915) (lf 1288063580369010702) (lf 1288063580369010702)) (node (lf 48933166964745) (lf 7822320302841473335342) (lf 48933166964745) (lf 48933166964745)) (node (lf 16980484331) (lf 90168208588836) (lf 16980484331) (lf 16980484331)) (node (lf 3359067) (lf 891803991590617126) (lf 3359067) (lf 3359067))) (node (node (lf 7315234859) (lf 139646432968732) (lf 7315234859) (lf 7315234859)) (node (lf 61028331806735) (lf 7527172402059630149686) (lf 61028331806735) (lf 61028331806735)) (node (lf 16443662549) (lf 140754334285892) (lf 16443662549) (lf 16443662549)) (lf 4496539676))) (node (node (node (lf 4764917767) (lf 1144008871808360492) (lf 4764917767) (lf 4764917767)) (node (lf 135801968320663) (lf 963880277192015902) (lf 135801968320663) (lf 135801968320663)) (node (lf 1007699) (lf 1135023662652096590) (lf 1007699) (lf 1007699)) (node (lf 3219847) (lf 1153035862943596552) (lf 3219847) (lf 3219847))) (node (node (lf 5570207763) (lf 918844288233209928) (lf 5570207763) (lf 5570207763)) (node (lf 581699) (lf 9298059827641410191404) (lf 581699) (lf 581699)) (node (lf 16443613413) (lf 1062934733606715404) (lf 16443613413) (lf 16443613413)) (node (lf 3350935) (lf 882787996242837526) (lf 3350935) (lf 3350935))) (node (node (lf 810742502000967812) (lf 783720896249823260) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 128106595147973) (lf 954858784957300782) (lf 128106595147973) (lf 128106595147973)) (node (lf 9298226494919463764140) (lf 936839992360697894) (lf 9298226494919463764140) (lf 9298226494919463764140)) (node (lf 3260771) (lf 140751447654456) (lf 3260771) (lf 3260771))) (node (node (lf 1433647) (lf 6443089948) (lf 1433647) (lf 1433647)) (node (lf 1712333) (lf 9372080996614564446262) (lf 1712333) (lf 1712333)) (node (lf 69826975260727) (lf 1130531063778312272) (lf 69826975260727) (lf 69826975260727)) (lf 116553870237724))) (node (node (node (lf 13490004103) (lf 1135002771931029550) (lf 13490004103) (lf 13490004103)) (node (lf 94905178124558540946620442) (lf 116554675683358) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 9224371956932425629850) (lf 1144052852273938528) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3178765) (lf 7674728317161321299980) (lf 3178765) (lf 3178765))) (node (node (lf 14295670933) (lf 112163272900684) (lf 14295670933) (lf 14295670933)) (node (lf 117111747322053) (lf 963864884700430380) (lf 117111747322053) (lf 117111747322053)) (node (lf 15638257831) (lf 1130512367651176462) (lf 15638257831) (lf 15638257831)) (node (lf 3293511) (lf 1107975676205924388) (lf 3293511) (lf 3293511))) (node (node (lf 319525) (lf 918829986595848220) (lf 319525) (lf 319525)) (node (lf 99740291179273090748661770) (lf 954862082686713908) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 17248936173) (lf 114359611818040) (lf 17248936173) (lf 17248936173)) (node (lf 3178869) (lf 8707800059272789360708) (lf 3178869) (lf 3178869))) (node (node (lf 385069) (lf 94562295316510) (lf 385069) (lf 385069)) (node (lf 46734814781461) (lf 6443089984) (lf 46734814781461) (lf 46734814781461)) (node (lf 140204310421687) (lf 1062977065811017832) (lf 140204310421687) (lf 140204310421687)) (lf 98960543219742))))) (node (node (node (node (node (lf 548869) (lf 4496818206) (lf 548869) (lf 548869)) (node (lf 3691421747) (lf 963864884028997662) (lf 3691421747) (lf 3691421747)) (node (lf 64327135043605) (lf 1135023662652096576) (lf 64327135043605) (lf 64327135043605)) (node (lf 9372058511608756486326) (lf 1130538761970434152) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 5033271307) (lf 900818892459933748) (lf 5033271307) (lf 5033271307)) (node (lf 2056381) (lf 138546787385374) (lf 2056381) (lf 2056381)) (node (lf 17114587351) (lf 698139315229851656) (lf 17114587351) (lf 17114587351)) (node (lf 3211535) (lf 9076861010750892507148) (lf 3211535) (lf 3211535))) (node (node (lf 30238650327047) (lf 1144026463994478659) (lf 30238650327047) (lf 30238650327047)) (node (lf 117111747289221) (lf 9372080991117006307372) (lf 117111747289221) (lf 117111747289221)) (node (lf 16577781927) (lf 1130533258372415502) (lf 16577781927) (lf 16577781927)) (node (lf 3293515) (lf 8560172045895129923620) (lf 3293515) (lf 3293515))) (node (node (lf 319497) (lf 1135002771930857500) (lf 319497) (lf 319497)) (node (lf 59928820162635) (lf 7527172400960118521908) (lf 59928820162635) (lf 59928820162635)) (node (lf 17248919785) (lf 138004279394360) (lf 17248919785) (lf 17248919785)) (node (lf 3211639) (lf 140750642413636) (lf 3211639) (lf 3211639)))) (node (node (node (lf 1335443) (lf 138546787147806) (lf 1335443) (lf 1335443)) (node (lf 93089501971846011145191444) (lf 900818886352863262) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 65426915254343) (lf 109957605867592) (lf 65426915254343) (lf 65426915254343)) (node (lf 2056427) (lf 8559928836122088685576) (lf 2056427) (lf 2056427))) (node (node (lf 13758472325) (lf 100062001127478) (lf 13758472325) (lf 13758472325)) (node (lf 8389140541) (lf 7379508371979579588652) (lf 8389140541) (lf 8389140541)) (node (lf 942147) (lf 1044920334828765192) (lf 942147) (lf 942147)) (node (lf 3359007) (lf 891790797451083790) (lf 3359007) (lf 3359007))) (node (node (lf 10067542152) (lf 1135023665269669972) (lf 10067542152) (lf 10067542152)) (node (lf 8486466154191170060422) (lf 9371765740242601426990) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15906726091) (lf 1130531059885998102) (lf 15906726091) (lf 15906726091)) (node (lf 3391829) (lf 1153049058962374692) (lf 3391829) (lf 3391829))) (node (node (lf 3020251147) (lf 963870381587218460) (lf 3020251147) (lf 3020251147)) (node (lf 130305886822541) (lf 9298122882434240004148) (lf 130305886822541) (lf 130305886822541)) (node (lf 9224480056519836713138) (lf 107762542116932) (lf 9224480056519836713138) (lf 9224480056519836713138)) (node (lf 3408255) (lf 1044949469739286608) (lf 3408255) (lf 3408255)))) (node (node (node (lf 13221601413) (lf 918841537910636588) (lf 13221601413) (lf 13221601413)) (node (lf 34638441930775) (lf 109955995140126) (lf 34638441930775) (lf 34638441930775)) (node (lf 999917328870719638) (lf 1135019264605536332) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 9445881521099734106302) (lf 7305793433487435923464) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 1171593) (lf 117653516083264) (lf 1171593) (lf 1171593)) (node (lf 4228309023) (lf 94563235004460) (lf 4228309023) (lf 4228309023)) (node (lf 8929278100447367282850) (lf 1130494775330652172) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3473717) (lf 6125057705276382412822) (lf 3473717) (lf 3473717))) (node (node (lf 352291) (lf 98959536406556) (lf 352291) (lf 352291)) (node (lf 57730333745221) (lf 918829986730311726) (lf 57730333745221) (lf 57730333745221)) (node (lf 130307900154029) (lf 1071946881670430756) (lf 130307900154029) (lf 130307900154029)) (node (lf 3539291) (lf 1153049059096592422) (lf 3539291) (lf 3539291))) (node (node (lf 90673421238057828838834188) (lf 109957605818396) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 12322785372643846045710) (lf 7822338321638029361206) (lf 12322785372643846045710) (lf 12322785372643846045710)) (node (lf 16980549845) (lf 1044943975603830854) (lf 16980549845) (lf 16980549845)) (lf 4295254044))) (node (node (node (lf 13355786375) (lf 107214061174830) (lf 13355786375) (lf 13355786375)) (node (lf 1107989974220062870) (lf 954875276826345502) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 2056413) (lf 139646433230926) (lf 2056413) (lf 2056413)) (node (lf 3326211) (lf 9076861008551869251592) (lf 3326211) (lf 3326211))) (node (node (lf 1220629) (lf 954873077803057219) (lf 1220629) (lf 1220629)) (node (lf 1663171) (lf 9298077842039919706156) (lf 1663171) (lf 1663171)) (node (lf 15369543845) (lf 140754333827084) (lf 15369543845) (lf 15369543845)) (node (lf 3547567) (lf 747687704002871332) (lf 3547567) (lf 3547567))) (node (node (lf 1368103) (lf 918828887084204060) (lf 1368103) (lf 1368103)) (node (lf 128107132035269) (lf 9371909855430677545006) (lf 128107132035269) (lf 128107132035269)) (node (lf 69826438094895) (lf 1062940781927301158) (lf 69826438094895) (lf 69826438094895)) (node (lf 3178861) (lf 140753461166136) (lf 3178861) (lf 3178861))) (node (node (lf 7449468943) (lf 1135023662652096540) (lf 7449468943) (lf 7449468943)) (node (lf 5704933395) (lf 109957605818432) (lf 5704933395) (lf 5704933395)) (node (lf 13798700558169410289718) (lf 140751448268880) (lf 13798700558169410289718) (lf 13798700558169410289718)) (lf 10939531292)))) (node (node (node (node (lf 548875) (lf 112155286855710) (lf 548875) (lf 548875)) (node (lf 12282405043) (lf 810743593928343582) (lf 12282405043) (lf 12282405043)) (node (lf 117112149942421) (lf 1144031961552699456) (lf 117112149942421) (lf 117112149942421)) (node (lf 17248985321) (lf 1130534364192292972) (lf 17248985321) (lf 17248985321))) (node (node (lf 7453250302387237781643) (lf 954862087988478004) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 2056383) (lf 6715398563727063498796) (lf 2056383) (lf 2056383)) (node (lf 23623114840) (lf 747682759421771784) (lf 23623114840) (lf 23623114840)) (node (lf 3277077) (lf 738668407972724750) (lf 3277077) (lf 3277077))) (node (node (lf 10256777031044682629126) (lf 117660831105102) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 8412670170696942895236) (lf 810743595673223214) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1621353597059760200) (lf 1130493676355878932) (lf 1621353597059760200) (lf 1621353597059760200)) (node (lf 3359055) (lf 8560181053094384680996) (lf 3359055) (lf 3359055))) (node (node (lf 7046750217) (lf 900818886352863260) (lf 7046750217) (lf 7046750217)) (node (lf 59928820162573) (lf 918833285265195060) (lf 59928820162573) (lf 59928820162573)) (node (lf 1153052362330144976) (lf 138004682096696) (lf 1153052362330144976) (lf 1153052362330144976)) (node (lf 3449251) (lf 8560226107782356140102) (lf 3449251) (lf 3449251)))) (node (node (node (lf 872488965) (lf 783720904101576748) (lf 872488965) (lf 872488965)) (node (lf 134702322573477) (lf 963869282075574302) (lf 134702322573477) (lf 134702322573477)) (node (lf 47834326425623) (lf 954873078608461896) (lf 47834326425623) (lf 47834326425623)) (node (lf 1711436586065690684) (lf 1153011673687425032) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 25840603750411) (lf 109962102112320) (lf 25840603750411) (lf 25840603750411)) (node (lf 4094009373) (lf 810742497369554988) (lf 4094009373) (lf 4094009373)) (node (lf 1925349) (lf 1071941932593037320) (lf 1925349) (lf 1925349)) (node (lf 3490079) (lf 6125057704176870785044) (lf 3490079) (lf 3490079))) (node (node (lf 1269907) (lf 117660831187030) (lf 1269907) (lf 1269907)) (node (lf 48933166964805) (lf 954858784151830574) (lf 48933166964805) (lf 48933166964805)) (node (lf 1941613) (lf 90170355810340) (lf 1941613) (lf 1941613)) (node (lf 3424599) (lf 91265371144230) (lf 3424599) (lf 3424599))) (node (node (lf 11611234443) (lf 109955995140124) (lf 11611234443) (lf 11611234443)) (node (lf 8707854109071898132620) (lf 900819985864589366) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 68727329300565) (lf 1062957274601717828) (lf 68727329300565) (lf 68727329300565)) (node (lf 3539327) (lf 140751447720016) (lf 3539327) (lf 3539327)))) (node (node (node (lf 1105927) (lf 954857684640227372) (lf 1105927) (lf 1105927)) (node (lf 65424633258007) (lf 117653516058654) (lf 65424633258007) (lf 65424633258007)) (node (lf 53332287348821) (lf 9298113888429124780108) (lf 53332287348821) (lf 53332287348821)) (node (lf 17249067261) (lf 1153029265873731592) (lf 17249067261) (lf 17249067261))) (node (node (lf 14026907785) (lf 138546787123235) (lf 14026907785) (lf 14026907785)) (node (lf 8523341855) (lf 1135001672419377196) (lf 8523341855) (lf 8523341855)) (node (lf 7315693637) (lf 1130511268005314572) (lf 7315693637) (lf 7315693637)) (node (lf 3408183) (lf 7674584207470803320854) (lf 3408183) (lf 3408183))) (node (node (lf 1400995) (lf 112155286552604) (lf 1400995) (lf 1400995)) (node (lf 48933703852041) (lf 9371864819434403758126) (lf 48933703852041) (lf 48933703852041)) (node (lf 16980484301) (lf 140754334023716) (lf 16980484301) (lf 16980484301)) (node (lf 3473761) (lf 107758045659192) (lf 3473761) (lf 3473761))) (node (node (lf 130304812884109) (lf 954875276826345500) (lf 130304812884109) (lf 130304812884109)) (node (lf 44535523156041) (lf 100062001217590) (lf 44535523156041) (lf 44535523156041)) (node (lf 16443416757) (lf 1130534361642156102) (lf 16443416757) (lf 16443416757)) (lf 109955995164700))) (node (node (node (lf 11208417415) (lf 95668451000366) (lf 11208417415) (lf 11208417415)) (node (lf 4362543157) (lf 1144026463994478622) (lf 4362543157) (lf 4362543157)) (node (lf 2056415) (lf 9371909876321398472788) (lf 2056415) (lf 2056415)) (node (lf 3514795) (lf 6051171644292049518604) (lf 3514795) (lf 3514795))) (node (node (lf 46731190509573) (lf 963880284506996808) (lf 46731190509573) (lf 46731190509573)) (node (lf 55531042086981) (lf 94564443078700) (lf 55531042086981) (lf 55531042086981)) (node (lf 7986864231) (lf 747682759824424974) (lf 7986864231) (lf 7986864231)) (node (lf 3260741) (lf 1153012775078117412) (lf 3260741) (lf 3260741))) (node (node (lf 100617059360903) (lf 94564442800156) (lf 100617059360903) (lf 100617059360903)) (node (lf 1044949476249747652) (lf 7527091336166825705524) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 17114718439) (lf 1130537658029604902) (lf 17114718439) (lf 17114718439)) (node (lf 3309933) (lf 8560181070686570725444) (lf 3309933) (lf 3309933))) (node (node (lf 131403384971431) (lf 1144031961552699420) (lf 131403384971431) (lf 131403384971431)) (node (lf 14295916691) (lf 954875276826345536) (lf 14295916691) (lf 14295916691)) (node (lf 17114783975) (lf 138004279394392) (lf 17114783975) (lf 17114783975)) (lf 139648916504604)))) (node (node (node (node (lf 1106053) (lf 116559171977246) (lf 1106053) (lf 1106053)) (node (lf 16308953267) (lf 95662746484766) (lf 16308953267) (lf 16308953267)) (node (lf 990909030104334484) (lf 918844280381472840) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 16510779624) (lf 1130538762238869612) (lf 16510779624) (lf 16510779624))) (node (node (lf 24740957888517) (lf 98962489376803) (lf 24740957888517) (lf 24740957888517)) (node (lf 1400987) (lf 783720898397323308) (lf 1400987) (lf 1400987)) (node (lf 827459) (lf 882790748243132424) (lf 827459) (lf 827459)) (node (lf 3293463) (lf 738668410120208398) (lf 3293463) (lf 3293463))) (node (node (lf 14429642899) (lf 138546787237923) (lf 14429642899) (lf 14429642899)) (node (lf 98530627489893313900199942) (lf 819750793988456494) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 15638241481) (lf 1044920335634071572) (lf 15638241481) (lf 15638241481)) (node (lf 3178833) (lf 936838888352776228) (lf 3178833) (lf 3178833))) (node (node (lf 3825508361) (lf 98962489376796) (lf 3825508361) (lf 3825508361)) (node (lf 12249124497688531386380) (lf 9371864822732938641460) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 140753462165712) (lf 17180876856) (lf 140753462165712) (lf 140753462165712)) (node (lf 3391869) (lf 1071965570348023878) (lf 3391869) (lf 3391869)))) (node (node (node (lf 4630683653) (lf 819749701120606252) (lf 4630683653) (lf 4630683653)) (node (lf 846776247694688404) (lf 900819985864507422) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 12617969311018801217558) (lf 9298122893429356281928) (lf 12617969311018801217558) (lf 12617969311018801217558)) (node (lf 9445872513899808129212) (lf 747672310840082440) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 43433863667727) (lf 112163272884288) (lf 43433863667727) (lf 43433863667727)) (node (lf 16980091061) (lf 7379517379178834346028) (lf 16980091061) (lf 16980091061)) (node (lf 1925351) (lf 140754333794312) (lf 1925351) (lf 1925351)) (node (lf 3244331) (lf 738671708655091732) (lf 3244331) (lf 3244331))) (node (node (lf 10478020865789331144716) (lf 138546787385379) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 57729796874311) (lf 1144009971319963694) (lf 57729796874311) (lf 57729796874311)) (node (lf 68726792429613) (lf 1130512369127571492) (lf 68726792429613) (lf 68726792429613)) (node (lf 3211609) (lf 7674728331454972461094) (lf 3211609) (lf 3211609))) (node (node (lf 1417261) (lf 117653516058652) (lf 1417261) (lf 1417261)) (node (lf 44535523139599) (lf 100062001102902) (lf 44535523139599) (lf 44535523139599)) (node (lf 13724936101522781798452) (lf 1130537660042870852) (lf 13724936101522781798452) (lf 13724936101522781798452)) (node (lf 13086867491) (lf 9076861061328427384936) (lf 13086867491) (lf 13086867491)))) (node (node (node (lf 2617368583) (lf 94564442988588) (lf 2617368583) (lf 2617368583)) (node (lf 93696104730989123407855638) (lf 918844280247222302) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 12691792317210438565960) (lf 1144026463994642508) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 3162371) (lf 1153030365385375752) (lf 3162371) (lf 3162371))) (node (node (lf 1204243) (lf 139646432993344) (lf 1204243) (lf 1204243)) (node (lf 1441187619047702584) (lf 7822320301741961707564) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 16443580645) (lf 137998105247756) (lf 16443580645) (lf 16443580645)) (node (lf 3391803) (lf 1153011674626949142) (lf 3391803) (lf 3391803))) (node (node (lf 88255274414894044026257412) (lf 6442696732) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 99135164195684672269221896) (lf 1135002771931119662) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 139104127590573) (lf 1130511269750145062) (lf 139104127590573) (lf 139104127590573)) (node (lf 3162467) (lf 108857557303352) (lf 3162467) (lf 3162467))) (node (node (lf 1062952877763674252) (lf 1144026463994478620) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 1513254010252525640) (lf 9298122883533751631926) (lf 1513254010252525640) (lf 1513254010252525640)) (node (lf 9298262528114529304756) (lf 114359611883600) (lf 9298262528114529304756) (lf 9298262528114529304756)) (lf 5235040284))) (node (node (node (lf 1188989884648439812) (lf 95663954616366) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 516123) (lf 138546787237918) (lf 516123) (lf 516123)) (node (lf 1728667) (lf 1135024762163822678) (lf 1728667) (lf 1728667)) (node (lf 3260681) (lf 738667310608580620) (lf 3260681) (lf 3260681))) (node (node (lf 14295408787) (lf 1144024264971190339) (lf 14295408787) (lf 14295408787)) (node (lf 97926681079912863791333380) (lf 954857685445673004) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16040927463) (lf 882790748645785614) (lf 16040927463) (lf 16040927463)) (node (lf 3211591) (lf 90165859516452) (lf 3211591) (lf 3211591))) (node (node (lf 1035923583015338118) (lf 819750793317302300) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 5302231115) (lf 900818886352961588) (lf 5302231115) (lf 5302231115)) (node (lf 140203773452463) (lf 138001863180344) (lf 140203773452463) (lf 140203773452463)) (node (lf 3309935) (lf 1153030369411907652) (lf 3309935) (lf 3309935))) (node (node (lf 1071952929991475342) (lf 783720896249823262) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 64327403610195) (lf 1144026463994478656) (lf 64327403610195) (lf 64327403610195)) (node (lf 16577781943) (lf 17181139032) (lf 16577781943) (lf 16577781943)) (lf 95660598911006)))) (node (node (node (node (lf 1204359) (lf 6442737694) (lf 1204359) (lf 1204359)) (node (lf 31339638464533) (lf 1135002771930857502) (lf 31339638464533) (lf 31339638464533)) (node (lf 1098999269653250196) (lf 9298077857433082495048) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 1040507) (lf 7231754255613330292744) (lf 1040507) (lf 1040507))) (node (node (lf 11610988683) (lf 1135006070465912884) (lf 11610988683) (lf 11610988683)) (node (lf 1548349) (lf 9297942734051098345516) (lf 1548349) (lf 1548349)) (node (lf 843811) (lf 936833943771676680) (lf 843811) (lf 843811)) (node (lf 3440925) (lf 140747018272782) (lf 3440925) (lf 3440925))) (node (node (lf 118209782145159) (lf 963886881576763476) (lf 118209782145159) (lf 118209782145159)) (node (lf 118210990497927) (lf 7822239238048180518958) (lf 118210990497927) (lf 118210990497927)) (node (lf 7315742763) (lf 1130537656821645332) (lf 7315742763) (lf 7315742763)) (node (lf 3195219) (lf 1071946878650351652) (lf 3195219) (lf 3195219))) (node (node (lf 860169) (lf 900819985864507420) (lf 860169) (lf 860169)) (node (lf 112713566560397) (lf 1144013269854961716) (lf 112713566560397) (lf 112713566560397)) (node (lf 7986896979) (lf 891820486613844036) (lf 7986896979) (lf 7986896979)) (node (lf 3506557) (lf 9076861042636729712710) (lf 3506557) (lf 3506557)))) (node (node (node (lf 11074084997) (lf 900814488306475052) (lf 11074084997) (lf 11074084997)) (node (lf 9002857884217955877012) (lf 963870381587218462) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 135804653068487) (lf 9372081006510169096264) (lf 135804653068487) (lf 135804653068487)) (node (lf 1720444884832075838) (lf 891787497708126216) (lf 1720444884832075838) (lf 1720444884832075838))) (node (node (lf 11745222791) (lf 13086867520) (lf 11745222791) (lf 11745222791)) (node (lf 4362592303) (lf 9297978762848117375020) (lf 4362592303) (lf 4362592303)) (node (lf 1990891) (lf 1130484879725854732) (lf 1990891) (lf 1990891)) (node (lf 3277107) (lf 7305793440084505690132) (lf 3277107) (lf 3277107))) (node (node (lf 10551816850382935736334) (lf 1144052854756982908) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 57729259986953) (lf 7896107279136445759534) (lf 57729259986953) (lf 57729259986953)) (node (lf 15906726093) (lf 1044925283906158628) (lf 15906726093) (lf 15906726093)) (node (lf 3391835) (lf 936839987864404006) (lf 3391835) (lf 3391835))) (node (node (lf 59926403964941) (lf 918844280247222300) (lf 59926403964941) (lf 59926403964941)) (node (lf 43435743043599) (lf 900819986267308086) (lf 43435743043599) (lf 43435743043599)) (node (lf 16443662517) (lf 936857584546742342) (lf 16443662517) (lf 16443662517)) (lf 94568939094044))) (node (node (node (lf 4765048839) (lf 810743593928343587) (lf 4765048839) (lf 4765048839)) (node (lf 855784546461073558) (lf 109957605818398) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1558312546783019034) (lf 1144030862041055310) (lf 1558312546783019034) (lf 1558312546783019034)) (node (lf 3227907) (lf 1044909887320686600) (lf 3227907) (lf 3227907))) (node (node (lf 3422740499) (lf 109956397858851) (lf 3422740499) (lf 3422740499)) (node (lf 614467) (lf 9371846803936382615596) (lf 614467) (lf 614467)) (node (lf 15906676933) (lf 1130533258238197772) (lf 15906676933) (lf 15906676933)) (node (lf 3375425) (lf 747687701855387684) (lf 3375425) (lf 3375425))) (node (node (lf 1026919682631049378) (lf 810742494416699420) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 110514274869385) (lf 9298113871936450363438) (lf 110514274869385) (lf 110514274869385)) (node (lf 1957999) (lf 1130517866820010022) (lf 1957999) (lf 1957999)) (node (lf 3309923) (lf 134148203937848) (lf 3309923) (lf 3309923))) (node (node (lf 3154468903) (lf 138546787237916) (lf 3154468903) (lf 3154468903)) (node (lf 1712329) (lf 918844280247222336) (lf 1712329) (lf 1712329)) (node (lf 69826975162455) (lf 1062963871671484496) (lf 69826975162455) (lf 69826975162455)) (lf 116561319460892))) (node (node (node (lf 1122437) (lf 819754099167117364) (lf 1122437) (lf 1122437)) (node (lf 1564861) (lf 1135023662652096542) (lf 1564861) (lf 1564861)) (node (lf 14832804045) (lf 85221278965768) (lf 14832804045) (lf 14832804045)) (node (lf 3195149) (lf 7674737324360576057356) (lf 3195149) (lf 3195149))) (node (node (lf 954862087049461892) (lf 954875284275494988) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 125907840344261) (lf 9298122878036193493036) (lf 125907840344261) (lf 125907840344261)) (node (lf 16577847527) (lf 936833944174329870) (lf 16577847527) (lf 16577847527)) (node (lf 3342663) (lf 140748494667812) (lf 3342663) (lf 3342663))) (node (node (lf 3825524773) (lf 95662746484764) (lf 3825524773) (lf 3825524773)) (node (lf 15772262603) (lf 963869282075672628) (lf 15772262603) (lf 15772262603)) (node (lf 16040960209) (lf 138002668585016) (lf 16040960209) (lf 16040960209)) (node (lf 3195253) (lf 8781587035567761784900) (lf 3195253) (lf 3195253))) (node (node (lf 4362461229) (lf 900814488306286622) (lf 4362461229) (lf 4362461229)) (node (lf 64327135158293) (lf 138546787237952) (lf 64327135158293) (lf 64327135158293)) (node (lf 135805995245751) (lf 1130533264412213352) (lf 135805995245751) (lf 135805995245751)) (lf 107214463729694))))))
set_option maxRecDepth 524288 in
private def p28373 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xc3e039900682db3c6418784fb05ca05b41959093064a38aa21ec43f08791da623f8418864b019c192401189de0042187cef50ed238ac187806521611e3628e85688ed33c2c0b6833d1e2d196e3c98768861f3c2c78c8ef5216a05b478b832f1e063c64195833d1c563bd469c90b102f30b8c26c8041061e0c3423f814d02ee05e432d878d1d2a185420c858708e60fbc1d780a100553a5630785bd098e15b429f85948f1b053423f860b0bda10642638473019a14fc1d746858f221a123b9c7890ee51d660e284cf0722429a36ac7a50daa09f2008c51d0bce1e1c3c687930dba1d6434c84ab002204420b6ce9502d93b3e06c8403006e03ca05cc0d9006602e274ace9500ca3b940c28ef49d6b13c41e183189d2b3bd40cd8e2a8d6b0b9435a416da12638ac78c816d1ceb0b9427d86b586ca0c9234ac14d1ffd107e2fc826482db424c7158f19024605b220dc41b08c6107a0b6cecf1e1605b47728ef5049213d402e82dd1e2e10a418d86fb0eea1a5408880d920f505b67858ecf09fa05340bc824302d91a1e2fc844a8cb70b8c26c830d061e03dc01581b3014202f4807416d80ba0b7409280cd018e3c5c75a8e751d2a10a406c803302221a4c34a87930eea196c37d9075093e0c6a05cc4f500be051416e808503c641d433386650cb61b743a487930dfe1ad4343831b02da042c05c50bb85c60c3a85cc319216f02ec34486f8a16b13f485850b388e611b422250b1830a3b92857c29103e542b614181f2a15700dc20180d905f2044437486918f221a42854c24d0bcd428617180472141429e28e853aa14b036408850a3897612f401550a1874e0c3221ec43d08f9427e2f484c6a13b014c844509b8dba1e3284cc7930eb212aa84bc14d02f142562d186eb8dd601da849c19b1de9424637e85690e921dda847c1e50ad1347e34e86a88dd7347c375508d8062168a845c74d0919422616e84f3084e0c6a843c04b024d421680086f6a0ff1bf483f850ea10713fc3039081897e15e283fc7490ec9168e16d84d108020be2226c2e506be168a225c44b08d61132808c073202141f61f58448a0f7049475a507988060be283bc2db00ba0cc4219907720f204423abc2e30ead41e683986faa0ef13cc219831a8cf31d2433c42678a0a019c193426584ca0a24133507580aa021400a46898f121a22190c2e5064141ce3ba8694848301b4192423d84820a0411e5071825a187c167863d1f8a04ea7ffc0731ffd41be8378b8305622a92837c2a705420a8c558506d88ce11841698648a0d717cc8145069829601140ae46b98ef61ae20b2c4e702c9419e207847ca0cb0b4412f50638f5e1b6e13e86e70db5418612b87a90da31e3c368505f87da169a3bfc7930efd06be0a781af0055008601084c6a0bb13d418cc2dd0631416e16e805f06351e0e3ba8782a0b3053428184c69a3f1e4c33a4797a0a61c5a37ac6f50f2219ca394cd91043e347a359c78f0e51168e020830e82af131c31285a308f9050e0a186b302ad19a63cb866920af1d342475055854a0b5a17bc2db05ed414e3c886f4a0a311a423d83aa8c571874315504f85b6132c1a182f6a09b175431a504b86ee0e52824c47f05fa0eaa823c623090e18143245045825a0b2c05b813ca087146c1ec8598a08317442e084c6a07f0ac429c862ea07b1d443a986e2a077115424550398c4212042e38638887310e4335c66b0d5504ce095848f080a04ca31bc4830c6d40de31086350c6e168426e84c6a06b012c185465d802a197432d43298a560e0a038c071065140ce31185e90c9211ac2d35031892218fc817c7a30e950ca617284430a0a0ca2816c2d50c9940ae26c8308a0530b4c323502788fe0eba39cc5cf0c2d198e331873908b11936311864ca04b0b8c0a5804d0055408e26f83a506111b2e1ae901c8017002c00086ca8d1b1e4c3464d099a16342423e502189ce013418646f18e921bc2365c0f30d96116280fc361203b13ec80a40e381c60a72047c131011d406e3ba873886470b94191501585ca0c92808c2e520291a9e80886a6a033157c0fc5017878e3f3e33686ac8e273f3c38950158a120c92809c50702f140463d2874aa01f0e0404740fb81ee03ec015500d835a07e2805c47f082d40261728328a00f0b94284832882f70534284817aa00b193c608476b8dda1a063c486808e1f1e94387468f8eea1a3a39bc7890ed51b2e39b868c8ce319c436550038c4218da800c7930dd53ffe28481788e5b1e943964ffd8d3a1d32336c66d0e253fee3a584909ff33f2c3a647318ea61cc2335c66b0e5d1ace37887490d653fde22c86eb0e6f1e4c39b4ff58d8a1e3c34f46478c46191a7f9c6eb0f261d8a7f8c6c50f1e1e6a7f7c1ad03e93fb6337879e9fd702442978fe49fd31e8c3ca4fe7829e054414e4fe5835a075a7f1c6210572156c31c462d8c3a18b27f0cfd105ad3f7e370869d8f321a72361c7990d853f7617382e908f93f6e1f184389fb3039c2d484189faf083c7eac1ad056a0a727e9c12b02653f467e586e08eaf138c18746e58ce21b9232cc6590eae12aa7e7c77b0f553f361f584189f971e643cb4fc98dbe3f1e3d286a69f8b1eb4357c7530d5d1e8e3d287a29f8702440eb4fc1856a074a351c7a30f4a1b7a337c66f0d453efe09582a502653ef609682c102753eee296829708f9) (q (ReplayFast.packedGroup 6 0x23961eb87190e2e4004829904a91c3016475a81e7216d237e283817691b7085c82f47a5836a131a3cbd07f06311e4620983108f1f1b9c7f9850e8ed7133c0428035038a02743b582f68173020c05c477b8992143a3b0c50120110bd638e869a846302ec11882f48ebb1e5c1eb4753806a1e9224fc4d105f1043e08780ba84a3010426c830c84932c640858b3e8173033405c4247842a03920bcc77b1df2062476f410f8d12197a05cc0b9024605b408781791cde3a447458e97071a0924749842918360494744840307f230b20bcc16d0172043c0918179207e04941288055048e3c347828e771d6e0b741dd8035010a0e3406c88de848f01540b682471e0239cc75982db006a02141c680d908060bd4374865711b623941fcc47f04cf105c23983aa84a33b341dd88e1184905e60b680b9021e048c0bc825104ce3c341dd878e84cf015409282471e023c3c7398eb305b600d43d284cb010a036437490010cae1d8c24f850e84a339c47698ecd1d9613b41dd8059006a3ffc3d24247877610a4612417982da02e4087812300ce099c3ad812504ca05e41238f1b1dce063477b424780aa091c7928ee904a241ea123c3f91de23ac477e8edf05b6132c128824687f306347708eaf1dda0b6c265824d048f10ac85541799da63b240c68ec6821f1d8403387531e0e3c141a18f1a8173048c05c8e8b1cde33ac3ae816d1d2e043c74c903f1d2610a47478c250f1213dc0bc81851d19043e7458ce919da092474982dd00ba10a427688eb06361bdc37d9073203604947448e8f01b200cc852810f0cba091c22c8087027a0fe4358845e84933a2c03382670eb63a747468251085609945e040b98f221d74091816d024a09241dd8c25210a238421484331a763adc79080b909f205e477348e19da2109c76a860d1dad09263c884d9207e010485d830d024a0e143ae812302da3b3469a8e731e1a3bcc7598055010a036401988e11e2213dc0bc8ee320ce09241328f1320f710ac5e0417980ca05e2470c8e111bf237c32e871907ad1e46826875d024605b43c783bb0f211e3e612879120f610a43c78ef6a10b39c42148e76a0f73b4c0ce8ec89e230ef41dd8f108eaf104c3ab504d80ce0c8a81fc0670ea51d7603c80410eba0b8c81f814d09fa05e4098812f005540fe3ae875302da413481f8335030a3b9a833c47f0c161064239857b075d413677983351ded1d760b6904d00ce1d72827c381011d34de69a8d3708f941360b683230eb9412e17b8495063140fe77181851de51e463c88ef29e0f0d341a08f069f770e141eb4e9b89da0c6269cc1bb04361ada3d2c38d209d1e6626f830c8f270b441304791833a3c3a3c7c19d1e351e261dd83b91d351d763ae8f0d066e3c6a3bdc19d030a3ba23bac50302ed1d863b08f0d065a3c123b0c341066a3c023afc68f00291d761a683351e1d1d6e28483268ea713ec193475180c240523a4c6271f751d1e17190668e8b187481f47438c42413239fc3d1209504f6096813c826b04ac09a4137825604da179c2db05e50bd616d82f485f70b6c17d413f825a04fa09dc12d027504e6096813886370b7418d46418c3e190231ec61f0c7918ee30f863a862f0b7418b462f8c3a18ba31fc61f0c7d1b9e1a38d388d631b9c35846a58dce1a92383c7530e0d1cae3a987508e1b1d4c39546dd8ea61c32333c6dd0ccd1aee36e86ba8d171b74345467b8dba19ea35fc7490d7d1af63a486bc8ccb1d24332473b8e921cea37ec7490df91a5e3a486968d071d24341470b8ef61c2a381c77b0e051b163c786c48e0b1e6438246b78f321ada384c7990e111c763d2871c8d9b1e9436646618eea19821bec78906f906ae3c481aa8e371e2438d46d98f261b62106c793041919fe3c9867e8daf1e4436b46578f22195a255c76109551cf63af84aa8e471d7425547218eb612aa22fc74708bd1c7e3a1845e8e3b1cf422f47078e8a117a382c73f08bd0fa639183e88db31c7c1f446d78e3a0fa235fc72107d10df6382837c8d7b1c1c1be427d8db209f235bc6d704f9083635e820c8cc31afc10641ab8d6e06aa00ac6610029197e32f80148caf195c00a46658cca0052333c66700293ad602c8eb484cf0b941335079867a4272120c2e5048105960a58164a0bf189482f505d80be4172194c2e7065118de3108636a06b0b8c81a502385c6408a815c2e32055039609780e48b4f18942d346458c461912324c6230c91192e311864a82ef05340bb4175829a05d21c1c2e70705058e0a5816282bf052c0af4161829605820b9c14d02e50c2e171830a86230b8c188452d8c4e14b231ac6210c6918ce31086328c631884318432785ca0c9a0aec14b02b918e63108638a0ef0acc316430d85c60c32184c2e306113c0e0378f02a08f0b4c823417b80e605ea810c2e320413f8e2418fe2a0eb016402f8e8ca0cf0e8c186502d85220a2c13042318d0a1ba20edc231053907560ea828303b5404e2fc8616a01f0d7c80a4ef580ce40520b6c16d033a3bd269cc0371a71401e28090149fff421418c4fd789be428278cc2d11fad3c5e243902c8bcf179c34cd09b0d313c2e3b2850e9e07053412e90129dcb093483b4e9586ea4052715c4090e9a1c9e3cc87269a730b6c26590788e5f0b7439747418822419a17cc2db05f11cbe214831a864b117c397878f0e81) (ReplayFast.packedGroup 6 0x4bc0988831222a38340f28d67029a00ac25d8176a22b20c409880c1025e04c488d814d00560b8c88a5089a23a422466e510990920a1414b81d708f604bc146846902620ec4171802b029a07d488c911b106244748848cdca23b07040e28d42a237446c0f381e31ad5446e23d847108d211dc67781e51a11446609880c0a213331465c8cc103c6070c4184db9825e04c46dc510782fa05b2424d107050a0a5c0eb812f026221240e181c5198236e60b0814b096600aa424c285052e075c6dc9107221211a423d83b11092211488bc0cb2225211e16082d6908b04bc0988845108e00aa889d113071e0e2c666511399a60e446d14849852e04bc146813103e620c488a802b10921fcc8898844a22b212c42387f5222702dc67b839119714426142829703ae36e40978131204a4424888d10d06d6443e887817d0326323a887cd2b030e322a886d10d032a0624695510d9a7e05f46b15109850a0a5c0eb8131025e0b8c01584b51b7211ec234830d075e44240ca817d0b06358a884c131025e409469580cb026204bc171802b204a0a3487c8ceb03c620c2883c285052e075c6dc812f0262359c883802b02964422883c285052e075c6dc8d67220e44260be8d42a20f12cc0b04db988f604bc2348131029a00ac17184b3076236e466e910702c2350a883c2e31b5e0704423838d1bbe06542c18dfc9b7311a423d82e30762441c0e188471b724424885c19519b14426234847b05c60ec40e188471b7233341c5858319a536e61718391071e368c17185851b71441e25982e3220e0714423839102c234ca883c161198120c60978131106220bc0155089838633023a1c481056e1d0a331c4270cc64222882c09b0269152e29f854b098d440e17482e5088d44061e8809b072e04d287fc4df09ba105287ecfe10c5d43ee313852b8a5611f287cc14f029a07ca180c3d906020dd287bc61f02561c1287ac3eb082d43ce0d981f8a1e30b8c17383a88ba7152429e84c68b87170c2e984c6a1df0dd41b884fb201143b67fe848ea1d73ff424850e988e611b422450e7827a0fee353848e87330fec1cc50e585aa07ee2f884870c9107de0fd828b03ed438e7dc8744872f0ddc1cb50e18a9e0ea286fc3e30e3943762b990d8a1b740b40fa50d985aa192a0bac50702e9434e16785e321a5435e167863e9fe3039c7f850d5855e3c1c2d986a50f4243320dcc1b9044d434e08586411f8a04fa80cc0ad2031057e270815ea1a317cc32450cf8c3e187461f50cd8a7218aa792c5b31e49432e32990c98ae641aa863c5c90c6943160b79064a18715342a084c6a18316a483b50bf858618f285ec2ad0b6618b285bc3130889027e052809ea16b06b416a81f8813f027c01550b1841e08ea855c419214b11cc1d746dd8dba0e4a850c3770725427607e84189e4b0ab4792862ca1371b4435550938a0605d2842c57305aa07d403581f8a0ff1e8c31f507b87de0392833c0bf03e5418e05b813ea09707442708162a07f0acc7ffc52f0c5d3fde1f584469fe316a411d4fbb8aa2400a7dcc79f0e56122a7dbc5530152075a7d9cfcf07913c4e30f85e3040e3c4a7d8c2cf0c7a3e7e7e2813c9f1714141904715816e187c2b383c90e221c5433687050d621eac09f84310c813d8e048852f03ad3d262b3863e9e53042c18a9017027d3c967f8822a8e2718fc38983c89e430c947884f1b8e0e1eb2789d0630c813c4618a85e308a20f8c21a4f0f8bc618f2783c2a9013604de07881369e0313f40ba4397872e3bf638586a08e631cc43d646dd8dba1e7a77cc5390e8a026c3ce870b072d3bde20c8ef3882a012c3cc4ef18202176413142f9880600dc7fb82f89ddb136c01f81609dd30d9481f4ee38e4a1032770c06d200d127e203849e8eeb01ac3ba4ed189ce3b4276bc4e7009a3a2a76ac04909ca08d40b14ed389ce01341884329811a0ca2768c04d21753b361ad874689b313641b387468eaf012c3ab4747808e1d1a38fc70b0e3d3b1e26c8ec68d9701cc365424189f60902765c0fd04753b261bf852c84830d841204ec786ba0c3275bc50902ed399e2788053005e0ee437ac6f5063101ee7b1807b0336399a37ac6f500ed3ace33e809c9d5b13940b14e93841e0b441314e9188c21122743c4ad202901ee03d8e909ce30ad47f2407b9ce201ea70bc0a90759045e08b80e480f73a4403d8f9f1d263ca47d98e17065e0cd47c58fb107ba408270bcec71d663a4c794803f09b6058c70b807b1f3e052c0668e869d1f00fc0328e8e9d0f0eec02c82b51d0e075c0428291036223847dc84f718363e2c17190bb098e173c82f4e1780f63e7c7498f29007e3ecc06380d3019a3ab47d88e8700b20cd41dd8e171f6e3a7626d81609c2f13b418c8c1b0df23e2c38d8fbb204101ee7598eb700f63a4c794803f1c2e38541e6836f1d1e3a72763c0c71d593ade1b58e909d67034c7d84eb188060be274ecf49030a3d8a74cc21504c50c6e214833506353a4e0c88f629d233edc0ce8f629d1f13f426d8e8ba12e05dc0b18f1902c13a2627381629ceb0a2c0eb4e7389ce0582738c0671ce939be39784290cc7198c37d4d3b807e05721d9c06720390eb61d68465076533b62a985928eeb07c43ba410d81b20432397c05d0e5d33a62dd84c6846302141c68230983700d41c688e49783123c475c7050e99))) (q (q (ReplayFast.packedGroup 6 0x6dc60d803f1b71306e43881c11a7e06746974871a2163302435c83106ca0a5c14684fd10d3445c0bb4789838205b225ec11d0bf2098a004c38d00110d966be8c1b005a33bc434828d052e07cc3c48285183607444188365097a20bc3e081c1013634d4435900f20a10d963c48c1b106223ec1b2832b221a11ec238846908ee407443848fb825e04c4171804100550d9643482970f120a1460d81d1106211ec238846908ee0eac88688fb06ca21c64388d5891f7443423d847108d211dc80e8cbd10e305f469b4869983621a2437c64f0c691e2660d878910d333140be8cc08f130a3414b8d7d03e611ec4388285183607446ae8831005a11a43c48869075633dc1c6886f11f607040408ad291f734ac83a8ceb09ea0eec04281e3217121be09781310056211443788fa90d30a3414b81f30f1204bc0988041005633bc434486f83820eec6754869a22221a23c4c12f02620cb467b8041005633ec2bd911b105e21bc0e0878899ef34cc67b8d5503820eec0f18a9699f70cdc19a8dec90e335f414b8c1b005a11ec23482e30756357414681f3211221c4677d11b0af6443260dcd5d106200b423d8297025e0a3423481310296409401f83ab005633ec6be81f3211221c488d857b2146358c6778d55066e0eec02c8c1aa147078c0c48d0090e321b4438838d077633da844ccc519720eec0f188709afb031c4184cfb85ca20c46688d9d071a031c1728d59052e0a340f98cfb03c621b26aecd5d030a35f2770c57d1bcd33866708cd080130cb401a83d718361c64004867f013933861dc8ce09c1b36cc67b87751aa935461dc83d6993f066c6bc48319062354464f4d6b8b76169a6a8c02d1aa2161c0cd8d949aa300b4659c587196533266478c93830a324a65ecd5d1aaa34ac1c681c115a5327e6438ca6992f16240164c8b8afe00b2643c19b1b09238604283c311c132060ca8c8a9063067c0ce8c928ee3149482c476b89be1aea3a8c15903a11aee1d0830c828704bc09890a2810f0bac19586bb02860bda016c831050a0a5c0eb847b08d200b466e8087076236bc3b58cab007e42243a880810ee121261b681951bf91dc66e587711a0a03246ef838d065a2b4a3b8c0d30ee1210e1978df08ee3372c6ef832d07762b523a8c02d10621dac65587510102401a3a8c02d10621dac655803f1a860a5c146817d032a359c6fe84fd02ee0d943a881f88ed700b40f843fd833e37f20f8c19b1b11021e02680411c1a350a016c83100fe0a1414b81d7106200b404381f10ed60ff41c88d6b0b06210a1fec087005a20c4142829703ae07c43b890071936328c0e2884907f931fe042809c909311ec23482eb065e0ec45694771906200b40438285052e075c0f8876b08f611a442482eb07220ec43b848499ad6325c1b38843832a329a3b8c32b106200b40438285052e075c0f8876b038a032c642812910851dae65181c5050a0a5c0eb847b08d20ebc64f838f01aa1dc442182eb0ed60dd2421c967050a0a4c6b58c9702a6012c643830515c603c411b8aa88ee32b4c770833519351dae2c08cb283e311ec2348c83008200fc01e83b1211233040ca8cd90b06444c65e8ccd08d211dc66a841708062b8a043c0870183066c6644087805a20c404380c10ed61dc40cf8d01223207c40c38d628ee3067c3b88dab009a064c69f4771866604a23b5c76b033e371a3b5c50107be4052060c0870ee2210c23d8469075e021c03a802d10620a1414b81d701aa1dac0e2807510922b4c060837490930cac1a88ee11b8d03060268131018207c4886484388f611a41d78087038a01d4142829703ae0c4c3b8876b06720dcc5694771871e1dae0cf8dda8e931d246df834f1b851d2619c833d1bad1aee4b3846908ee4452043c087040b066c0c38d50810f021c016412987221daa043c77500ea160c06a402d840a066c6648d8d08d211ec418847108ee1d2414b828d109207d41028193033e066c63f83b103f200b400c801b050a075c421911d010e0e4488982411b39021e27e8d75038a28044b38129099e1d643b787710d061bc435d82fb05ee021c19590151901447606585929087210c6d584cf0eb20e441998d478ede1bc417b484389e20b740e2851d09fa34bc6ba84db099e1d641c884c70ece210c2cd865898ff013469742059062447410282eb07fb35ac0c88c92840b447464181c518fe0a1414b81d710620a3442481f91a8e00b423d812908d20ec464b84cf0eb20e443b7877112ce280434186f10d760bec043c0ad03ba0274102808705820a9409e86a90d3a1c141fe8fd2a23b0a5c1468849222f031c0fc4d479a8e06446c64d47995e00fc6a34d6b9ad601340208c8a9ad7325c01f8d32909321246b591171916443c0cf817709fa34fa88bcd6b1092443c0c9819502ee13f46534d6b80fe20c2424c831007e21246b58caea22b03c420b8ae29ad7061c0cf8d6b1c02442627e8176909311a423d8131025e40941d88831007e0a1414b81d71092320c0c38cc502ee13f40cf8cd8909304c40e2884907222a5488480c12235442654a8471051a05dc283864d15d2159c5704849992e061c6aa817709fa067c6d54831850a0a5c0eb8db910920a1414b81d7025e0a3409891092112211441881f903ea053401582e3222e0b8c66e8d431b5e0e346ef80c91c1b064c6554831a112) (ReplayFast.packedGroup 6 0xd248464037806e127a647c2b12199322e26d81628f1b0f0c27881e70f190816271820499070b946414c89809a39ca128c36b04a11d6e039875a82cb01340b24c87859e3f1c3d18c85909204ec2ec8101089132068108fd703a1306e3ca8fc70f462d1e09e890f83ce435a424c2cf0c79210e159869d1f963f4c7f890768f2317b42fb854a8ed73f1c3d1813b049a18f23afc5cf08311d2666b8cd508f910e621c813a8deb0214019875e89a7123c23bd02f0c790ff62278fda87670ddc22f43a588c211ac1cec5cf21390db62e4863286cb17c430a43618ab618da149c2d50ae6191a13ac5ef213d096e1ce83a508f9096612d827504b10816025879083e30dac1d941e380ca141c76b41cd8b8e18d2090c1211b8636fc1a08d9c824304846d383351b450486197832d1bad0086011802081830d9c3b5407d86b61daa030c35b009f0e84810402d805a013c03e804f00c20d946538063190101f60cf8c86809f15ec03e806300c20d94027819b1b19013e030807d00c60d94040820500e6327c090806b01820f0c02741218b121d22060c19b19e5013e278806100fa018c1b280c1005e020402786f480c70114031407d80c232cc0c985871a95018e27081cd02c101860668079010100b65a38ddf00c200b46a181f1109232aa016c063002e0114016406380fa3b54030832b00c637f45a38ddf1be20d846e5836d1956014c03e8d1b03c636bc201860b0cc601ea03ecb471bbe01840318dfd06da32ac1b08dcb00a6078c6d780311be20cac84a8e1080c7052c0f18daf00c22d1c6ef812f08e211a423b8131033e32ac1b18df11b960ff470884150802018c03e8121005634a488184d280c72d1c6ef8061033e32ac6f883fd03c636bc1b18dcb09da132c0a5832b025e0a1414981311a3600dc75886e920a61cbc6948063005612cc11d816287fb01845a38ddf033e32ac1b18dcb1be2078c6d784cb0656362476a8d1b05f2063421384291ace38547818d2883c72d1c6ef806106d232ac1b383fc80c32d1c6ef806101a632aa030c19f1bfa01846d78c1b002e2d1c6ef84d9052e0a140eb81931d3a350a030cc1b121e359c6428d671086306c14b8471051a11dc030806700c634140f98dcb1a5237c422381e308522cfa421c84319560d246f848439836019c4218dca9837306c0164c83825e04c40a680730055243e032890e968f2d1c66e8c1b819a243e0f88caa886710cc4874b4781222d1c6828c83183632160c38caa9907359c035808098372d1c682809100c200b25a3c091183632ac5a383bb1b96019c0164b479906359c05683cd08f611a404883af052e0a1414681d703e6078c4bf8b4701362a5a641cc1b19560244032802c983702b41e6809100ea035247dc50f1fe61d4a438c2b30c5d21ae82288699f920b5a422c0731d6d20c603c80d486cb020400b8297050a0d94642806b108a20c4659884581020d94642806b191e0624653436581020d9464d807319911d7e3af80f29063075c74e910e8d770e840eb4365994602b406a80811926323c0378c89085211c423b8313088e320c14b828506ca079c657857f03ae32ac0e28a07016e2bb21b2c0811926323c0378c8908e211dc1898447015a0a5c146836503f21aec2148c83052e0a140eb8cab038a160c1ef8ca706762b6235dc297015a0a342bf81f886cb02040378c89085211c423b8313088e0d9465783c316a50d96040806f191210a423884770626111c2c18ca706760f7c59f40878be21112040c02d10620204043814389be01041b486ba810f021c1b28831108a00fc0a1819d032a34ba422c143106204bc098802b033a0b94238846908ee049409184171a22111c6918d751af2360420184d38852247a1b2c14b029a44320a1c143191602020a1c087010220c41b280c9010e380414b828d03f234040f380871c0233640408831052e0a140648eb702ee34046e38143078600fc0e88d3f03822a5a1b2cd63030a3612043cc97010302044228ee1005902064188365029a23ec04084d3010e0cdc1a18d9c810f134c0408365108a140c0bb81dd10d2157c418814d11f6059c0438d9d1c1a13b402c8085077642e2043c131025e0d940a68087005621a423d8469106223ec1d5838d01062372043c4d3010200b41b28831029a23ec422857b0eea21a401f8087071a1d4c376871b07ae065467583bb1a69134e1b28831029a2114281812f02620b9465e802a810f00fc6624081805a0d9423d84691062053447d83ab108a15ec3ba8869052e04bc14281311b560e3401a808105ca00ac01f803d03a234fc68b81c109a6021c56983411bd9020668088fb1b5604bc0988dc7065a0eec47e8c17010200aa434c845005a21a42bd8cd890d30d944228775197220c40a688fb199a04bc098834310d200fc01582e519a20eec04188e290d30654660484590d620c41b2814d025e04c44228ddb10d20b94015803f032a05b2434c86b108a376c6f1883106ca053447d8da319a636fc19888e1018e33fa422c83106ca0a5c1468845007e050c434484590620d944358c1b08f611a40a688fb07560a5c14281d1108a21c42848cbd81024052438c47b08d20eac65e8ae1198a0e344384cc59b5606546994cbd99c232f41c6808115a60cb41a18dc6997b36741dc8db2908b04bc098802b108a212c1e888589837)) (q (ReplayFast.packedGroup 6 0x18ba8cfc5eb0bea430a0efc1df04a5055e2828156a33b4664354519b858e0b3c5ed5199834a0aa435b5197855a18aa840c4b921010d8615c8360a2cb45947e94ff585563fd48b151958be241f28c9c52f03a946468ad86e0a31f15440228632a31b085c1304229840e08a289cc2c32271462e7e387a31c1945e67e9907701ce45e28c4c5d90895461e1348bd8a30b458c7f690bc8623005c188518385661e9c3d78cf7a13633da8c0c5f90c31073624081cc9feb03c47fa517f8f2a1a6c1558fd3043a41da674c1bf0da9155624185550c6f17143184543890618dc31a85430aaa33a28bec4fb098d45ee2e38630a2f316a47e65177a08a2bba84dc2b3213506e634d869f0daa1b140dc51758592178c8308c96a2e703a40768666a2e305bc0f9516f842e45b62de905ea2d73f1c3d18e15052238328b4c5f9023a107c422844aa2cf136c0ea4d8587b23612805d00b08e6412228fc51f219945961129076a2c70aac0788fd29e4b03c479251618d3a457e370915d857a0b5a8adc2b30d3a3f2c8ad4e0d859e383266cc2c719b1456e6498feb0c5d456636a81a303ad455e2ec90be9d73089475c5155809a3a228a9c69f0d8a089a84dc69d1f963f4c111907684af042c12b909b0275454636286aaa29f068c36a514da29a2dcc1378bb6a29b09ac1368b809feb3fd4115514b8b96131a851c2b32146324a022c1d703a601147564043808a010c11b511da23a1b7a680c5751a0145262e491188ed70b243b5869aa28f0b3c09d45d5856e17542408638a28b0b3c3b5441d859e04f21d8c47f076211cc20e514387763a7a8a0c3bd0c7d44fe26d84d7047944f62af80ad03ed44ee1f5900b85fa402a89cced70c7d44de7e2863c9f3f435c1678f9ea25308dc8948160a26b178c3205133841e17342df8cc8a25f1e8c881861f058e04b47e387a3027a44b4056912f0da944c63d190d6a25f068c0fc512d85922124127813a9a671894699512b83f207cc281909690df0adc2e4886e92032404481802a9c2b0b3c7e387a31c29434616990d0a25308dc272823aa24f1c24393839508b61022892c6af04f9448e0df86b6a24308e42708858a23f120c2a78638a23b1e8c424511b8be6098a88cc51b0c353f467e89076a22f11fc1d451158cde1eb2851c6a52145444e2b786468a7f15ac29f511188c2105a65ec551197944367ef82d688730f8c21c50c582324312117c291045e074a885c3111da6011c0e851058336067c0c38f309c67061471951038abe435a880c2b31fa543f61f885eb0b7e358a866c1ab0cbd40c61679030a17338ec0c48e649be30acc6f850ab841e097a846c091211937f61598dfca1471e84315509f992a0674654509d8522075a0c1c1831c75399e1678c970216399a84ac0e7024d065e79a8e3b032e3bba846c66f1925422610785f304c1378e1598de2a06306b40f98fef015a157c818813ca0eb424c0ba8646a0a3019484b50319f8a435a812c4050c5940662008f52998315346604fff871e18ba037c17502f605cc037844a830738bc0c18e649fb7083c0ad8f190c4a3f6a7f9c47f21553b867708bd89fe30a9c3164fdd8bb221227edc20f1e320b443138cc88a7f14fc7644fd78b9e03f411e4f638caa3d8a7eac51b06e53f2632785f320da18d27b1c55106d93ca62a981d49e2f3f7481b4f0f9a7e141c0fa4ef18a9e18da770c16916d13b5e67b87ae9d6f1a542254eb182360c7c2254e738202097a733cfc5027538564248ef1027538460d682d50ae60a4c69f85071fdd376e1618dda9c1b435c80c813c9c033f2c7ff4dfd8c5e3fb46494df19f961a74649862f1bdb02442978e709bc73f2c34e82b51086324c31782911ec5056e15a815b0b9a08e26efc55f0b25376e3ca87a11baf1dac67b4dcb8a36185a6e3c5cd0a2a186a6dcc15b0b9a08f26d9c65320d50f1e18a83c69b5f0b2c09e4dab825e08447ea4d9d856636747e945198a32173430b4da382b203e411e4d9d9fda41da6c6c3d919d9362603781769b0b0bf41d64d819912106a6becfc9027935e608081269aeb0afc1608a1c9a230bfc68847a585220a0c14b87a49acf03d40154d638426169a42cc239047601240b0485590aa21642634d5d842616fc8194d598be23c5a66ac2110055180e23f82fd19aa10522fec6030bf935566888017008240241b94d3f83ea34fc0fc4d4b808e0dd23d2cfe70f4a0a726a1c2c1057a290269ac2bf1a6934fe03590969a6f146c32985969a6b0af45914d3384260a72697c2e305ca0dba11fc10b027d07660ec823e9a530a747f38d238362131a68dc15b03a9345e02383109a230dd41b780672011341603281729a0315dc26345fd8bfa131a67fc1b11d9133ee15e8fe099ef1b9416b4cf3a0ee33be0738ceb8b52106a670c2c1027933760d8852c99b3042c09d4cd785fa334a66ac4730751334e07e841a99a317b465c4ccd85fa106a664c4c7198a05c413041d985220762662c5ed0bee131a660c2b502b632f60d681d2997315b42b884c699670b1c7944caf8c3e40c2655c2a721f9329e1579100994713ac3bd4c9f8672399a18dc05d06351afe17086be8daf0b8436b46d985c21b621f4c2e107d119860a48660841b052410641ab828e06aa1bec2df06f91af616f86bc99370abc8824c9785923c3a1b6c2b706d9324e1598134893f) (ReplayFast.packedGroup 6 0x13d42788f351ece05348288cd111bd014679a84f51cdd00be30686b51db201441188e79005e01dc3068f610d6a3b6403e8f590852014401c860b1ed21454339867720a6406c82d872f062e116479a84f10dd23d9c1b38f5d0eea450a118c60d1ec21ad476c807d1eb210a4028803909b23d741188e9f07760c5c37c86fb0dfe1a24839867b00ee000c00280bb0222061c0ee824302ea3cd2118c60d007213647ae8f610d6a3b6403e8f590852182c7b485150a361ba4118873520a6416c18d8f3509e21dd47b3407d8c1a00e403a86b51db2421c763838500a214541cf8f5d1d9a01f41208e791eca3a7c017808500ee19d433f81c501390e7e30684f90c16145401c86b506ba01d48438ec7079a1bcc85d8d951b32103c1cf843f0e81103e01c851506ba183430580750d6a421c85d84f91d8e1bcc207847f1b2a366438d825b087f10fc190471b8a2a13e41d78f8b203a0dfc2f580208de701d484390bb08fe3f3419046e987ea101485d804b1d791ad63068f03093f061c79a42318852116201cc60d1ea63d843058f690072391424f86f30cf600c491981871e6a01dc0288f031db100e6919860b0c1a3da47a984d11ec2406427c8d471eba00e473c838d05e61ba437690530e363ba41188f5900ce1ad2118c035071a35447b3905b1e6a3c0c03281770eea3b640ee8e9f00ba0eec118505b89ea416a774c4211dd23d6421484a182463b6201cc60d2466182c7a98f61007612847b28f6900c63bfc01c85a30dde1a3c916817d1e6a3c0c0928ed91d9e3af2916cf6900c648b477f44a18c1a351c7ae92330c163da47a984d11ec240641c582f30dda1bbc39b8783247614ec25085b9043248e46458efea47318343058f6120323da47a984d12466351c7ae838b05e61bb439b923b0a76126c374905309f205f479a8f0320a23b642fc831b247148ee0db81c31dda3bfa6a3d2330c1618347b48f5309a216242c18f651ece351c0678e789a8f0e4401a8d470eb148ce3068f531ec213e419592329f033e041978f92a4733ba47ac5237889e123a80cd0191ed148d634e91009daf3b5c85f5233865e0d247228ef51eb148c6073841aa45f124481788488de311cc232841485f71bc417d522d844a049475e522b8eb648a62fc8694a44f0bb422a8f869e133c541978f08a44b122c7fc90769a3f440468f813aa4470a9c248874b0e9a1e8c7e590bf0c5a17642d48616a443083c76546398b9218e290fc54f242948762a786510c61486e16a8646a43305540b6521789f60c8290ac65522f5484e05b8fb2a4230aac7e9520f859a134a636c2a518d9171615c85c4847f0b1c11f4f49859a3d2214bc297005a14bc14281d6990b0b3c6424f1385923c4a38ac2cf0e29239619688e4a41b274422789cea4170b2458b4f2b854a3caa7a0c19502fa3d0260dc2bf183541fe83f848ea4130b0c15f82bd164d481e72583431cbd1d5e11c8757046d4816158862ca4070abc09a4687823a1a1a6c0c0fd0b9e36047eb51e58e8a258a636c2af23c930de6368c37089e30c2636c45308aa31b2900c91f11de113c474510d803a005c055491f88a6115448f4f2ba21a04d208bc0f5022d38ce7198f2b030e38f2719c19b1c653fb67f68744a3ff1a746498091056a075c1488842a3fb210c64982911f8541561609054a3f7079c20e51f9962e2cdc7338b30a3ef142426351f596be113c5b251f3980e113c6064d17956a399c56543a7874e345a8f8cf03088938fe71e83311c7d011e023830aa3df47648edce4b23b6397a193c4ad064d47b62398465083147ae1578fd28c730adc31c447788ee124283fd07f0e9547a60be81931c6947760a591dca3cf0b0c65751e585662b3a8f1c34b1ef117562a885d4a13f427c8f0c19b033e361a6d1c45314f508be15a81591b4608bc11b51df854a04d28ecd1d91f060ccc7ca51dd829e074a8edc3311ca5476619f834b1ed9475e76883ac87e70404225411787e6045a8eaced1047944160e1816ca06b4084184903509c608f2773cd670b25390e26b84db0471011e0268046845f0ad41174e37a20a38dc0c4819d1c6138de8828e39030a390a716cee71c6e05f47164ee78326061c77351d3a156211a1fdca49042327f464d894a814f029c01541178422045a09cc3fb02714746144905ea39f0ad411d4d29856a34a28e6cbb919b230328e5c69d193547267c68fa7067e39626b3c4df0611345e26f8d16807b00f46b351c5a37a4712855c2a505460a9c4b84d7d821607661fd813a80d70b046be4047856a011c02581d880d301a403590aaa38f1cb421a4cd59fce335414e51c5942607f44fe51c385821a9e24886a70279095615e8254a38309b450851bf90d204f28dec2012377080c4fb51b98582439a8dbca9105622cd2706c7a31f8e06b41688e0ca297458c68f8cd8803f007c00b80fe8b7b16f48a5517b890245ea834c2c305822a220dcc12b01e206e48b1415f9912057c83483aca36b020414e51b381e2454c8b1519385661a747e58c930c5e02448c94fe99fd218ba8d8c207233146be08c91ad82de09928c3d187175117162ab85c50c6546ae24390d884af081c1638256826f0aac09b51a9825604b44ab51a78902105226ec4dd0bad46962e78ecaa2eb042c8ba5135859244d28b5c2d122d53fd61038ff4a3470a8411551a1854e)))) (q (q (q (ReplayFast.packedGroup 6 0x36f42c08db509e215a40ee81e52212355a1cfcc1711fa0e7a268c4571b5a136c0028da500c233e41dd85a309a21be22d1c6270c4a417475a8d571b6a41642cdc51b11c513463b9878d1b6a16046de418d9aae06346bb44a180b20eec74d44959be6018c3a4407b9bfe182c03d443f9c26018c672439f8a26131a1c1c51b06dd0bee2c38dea85f3018c2c38ce682530e2c1c681139a3a018c65f405d8a3634ba002c129213e0e0c0948061000a3b5402e82f90226067468942f980c204a41c180051daa115c02e411380c204a41c180051daa017427684cb0f1d01766d68d190806048c69384291cde125417c400b884e002c3314005870604a403080051b5a381417d84d108520be40928d18800b00140ce8d90800b001402e838300c213b40c48d57080239ba02ec005024634840c68d24800b11d42338415000a04a430b400589da0e0c0308f03000a1cbc1cf40058a0e41441218475062611bc1c18f03088e17641e680610c461bdc37d900120e6406c21f805d08ae10042d180050225115e0ce8d76887f3c0c1cfc19d1a49044e2148c6f08ae48bc0894383825237bc0ce8d8286ff341c6d8805909961e5a18dcd8b034232b2094c51b019603442c1828f053207e4030812919c632ec0f383c3167504a62c1828f053207e418d806108f20a1c237846708ea16240eb8e9d002e44241bf8d091b6a04a4707437f91c2061c678431b8b1210fc18bceed02bb0a64143831680c30cac0ae839f0636408403083830b1a0dfa1c1c38306720ccc6d2438399420cb464c406182ba0cac18d902100c20e7c64e84a11b410c6e1cf815d00c20cac18d8ed107060ea623c84670756018c1d4431b86360e7c02480fd19150e0e2c6838286370574030859b22aa0c6a2cdc46708ea1d7a1cfc59b02ba01846548dc9067a0e7a2cdc15d00c2166c19f867e8b37166c64e4317819e075a0aec0d30656018414c82870d6a035e06b815d1b8a0cb46ec415d86820cbc6e040d79b42369419a8da880c30cac3408061007e019c172829908f2052c06b80cf0192023c015815d022e41320aec299050e05740b184e103ad035e19580d70dd20c5c1958299050e1ad2374c68905320a1c6d686b599123edc810468181ae1a240cf8dad0cb31a240a584e70ce613d60c38d64801f1df43c086590d02003c04e406181ae32641958689195213d46508c8909ce0a64143806109b31d1c0eb40d781ae13641a386b48d97062464846b5829619cc0c48d6089b3035c1a3834b06563a1c0338ca4828b0b9414c8479050e052c067808f03ae00ac08b815c81af1a2419584d91952019c743868909b232a4033803f05ca052c33981631aca015c6ee83411bdd015e0a2821905b60a6423c80c9019e340c66d808f00ae00ac01e80d71a321bd42018dee8d13052c26d840e8cff0d4c6e24677a0b2164a33ac3cd0a1201cc74a46738c4e189417291f68b370cec65244f5869a329226cc3491bdd12861a28dc1093f16346ea443f8b1a32da207c6270c4a0b948be415785ca055a1cfcdef067e32921c1cdd506ff36f41998cb686370c6c6528dc5066636a218dc31b19320cf46d0431b865e0d2464e4317862e36a41a18dd8862f0d1c1a68da485f7048c693405f9af6017c6a942418a0215e2118c6270c4a052c17184e7098d07c6266840107160bca00ec01d07050006196838b099e0c6400082f6832f0f742a9859481831b84371807d8d3a3f2c3958051826641da01cc0390462395a025c4531f5d00d619585150c1613e430680350036005c00c80510096010403e922b02ee425c0608cc50b12160c0da8ec90a5a47b4815407d8c1a00bc01a80510082013403e40c18182065c7cd83391f5d065e19e834f1f2503067308e5d066a395a03ec197031605fc717406580ca3e4c7bb83411f35014601a807d065600fc00b802f0c1a03040c88050818313e480a407d89f20cac01a80170c1a00e40f89015046100d628a84f90656183401a80c10c1600bc03e81f1046248ac7198349030e3d12118cf7706923e6a0f8c02f0c1a395c80881e3830a38ea060c5150c1a13e4305802f006a01f4060819b005d03063068e570c1a1b2c0f18e3a80fb0cac01c82e321760c341fa838500fa0cd419e8e6d1cba136406085831c4a39a473581c5099a147429d876d0f060644717814b1916058410c82b50b72075c2cd8d2280fb066c7304039807239841998f8680730cbc19e8e4e806b183401c803501a601960328f87065a3eba032c313066a3e02028cf091e4500d606680390c1618340288f771f363e9474084d10682100401a8f810b12160c7d08fa30eb20e4417d876e80a313e41958ef48073145419582e321760c3401c807d00ca0f7423f851509f218342a983af0b2a07541bf814b00a101963068065005d078e0c2802e80fb00e41958515061a00bc30680a900cb3bb40c881f11e2900e6306802f007237dc6fd818503223d147478f2280a309d46458e710af100e61958335007218346f38deb005e06440b681e3030a3d0a01cc51507ba0c32017c5150c1a3d8401c802f0656014418680651c8a07c47ac833507ba3d72032c33d1eb21b2c24f40519ec2005c0208e45069e0cf47ae901f1eb100be306802f1c8a12843068039005e39140f88f590a2a3d843058f6906d61ba417184f900fa0194028407d9cde) (ReplayFast.packedGroup 6 0x46448299050e002401bced307461aea004c00122aa0a1c14a8eca800b00140008231006e141c0044037806e00048aa80050a1a1ce201fc2b31fc221c201bc0050a1a000464484e705c6189c3128ed11da600dc82c8d8c806f0014004c189033a354a002c009000200141b583cd046245542738c8905c6189c3128d87030a359482c850719da1ce47694005801200dc002800122aa322403090211da200fc2a98dcc807f03f41fa8219050e0a5411d855300f634740058df2806f0004175835f0dd100260008009006e00fc32c80010462015e0c58dc8807f067c01bc0010012139c0a58c9d0d1219cc3658ca880130c4c1e680010462139c17186270c4a002427e905906e6000464483cd19da4082004c061000208c40048037062600141e68c89007e13dc6ff855306e6408201fc005030e35a46b68063193e331a01bc299051e324465484f703ea32c41dc81e50a262cea004c19f0d950016000852f05c6139c0028009006e32a41e686270c4a062433b8c90806f0004644852f05320a1c06681d680130004644852f05320a1c0eb8005046213a4030868909ee13f400480a904a100c66128c2b177e399c52c4009993a32c4648851d07720794848905c800b14bc1e680010462001434485010b2500160008c8905320a1c0eb82310012144c00240098002322414c828703ae01d41e68373000b02a4810400385320a1c0eb400180020024344800500ea19d40014009800a0004344819f09e9000600080091b92067c0024009800a00046d08031000601840048dcd099e0e2c17b86ed0e6e00dc0db90a7007e373a01bc001000a136c313862502963a7400d818b098d001600183cd07520004030862705321894143814b000a136c3448da1193a3bb40048dcd03ae0e2c01f8dcf073e030c01b403f8b023752004c0010d12161c6ea4005800a002201bc3bd19f9002600080091b9100160a58005007e00dc65684e10ce61b2a01bc03700ae06746c5405785ca189c312814b09c219cc2638501031235b201bc14b006e36c42708673031900de275800300c2132c287876320021d4c02b86e7006e10fc76a811280af11e4237846708ea125201bc06109d6000c265850f0ec6400401b840105e60494094403f800a0b9400183cd0752018431382990c4a0a3c0a58dff1b5a32a403184e119b619cc263838d1aca140470181f503ca020c59c400585ca000c03086270c4a052c002909f007e36b47018501098e13947028def03e21bbc3478123024a349c68c8d8704463b3a01fc457007e019c0a5867309ca1a542849013201100fe001838b099214bc17283cd07520184313862508ce11d40a585930a02131c27281891ade358420a81f1080200fc376849b0e6e14ec1018bee807f07c480087630ef50016297855f00060f342c940038002000c002852f007e015c17d80d319510bee34483171939015e01f80030002015c6e48001093d062e6bd84fd0316356a0a2c18b1ac9015e34491e0807f000c002852f00ae0be401f806706c603240ae8145064e058217cc50d213d015e0008009833a35ea002c001000a37342c58dd4800b052c1728689000a36b46ff84e10ce635940c38ca9007e019c02b8162800b052c002867309c240441b1831a800b06240cf80d31921000e0008dc10d120022000c001000a000c004cddd033a35fa001c00500020bec26d8001000a189c312814b0006131c27e8d5f030a35fa001c01b1d3a0004002800305320a1c0eb8d7f00460a64147819b030a32846af80c303f24422001c001000a16046f540018632018400480030af6160417c838b000234343ba8d73030a366217cc5811c31000e18c800307160e3417c8dff00c6336a17cc0090632000c1c682f900c615f467342f980120c64001838d09a213b41c5806109e20eec1bf4003801200141d4806105f2000c0318cdb06de134465d400385f2002418c8061094237fc66d80011a061dd46b28187018632a2000c4cf00b20eec1eb88e50e321c5c001865b2002414c34280010176126c0fe853a8943002417c806109a213c41dd875d094113c60ce8cf489a31dd42688189033e030c64844d18312331a1b7c31309a10be617c8319000a0ea4030809105320a1c0eb83130b3637fc0e2836f15a50be618c800900c215f42cd8e0a80130c64030800905f2383c0318ce309e2380c2cdc4ed099623ea278c5871c350be6004831900c2133c1c582f91962014c01886eb05ed0be618c838b0a5e002400283a905f2164a268c3bb09e10be6030862705321894143814b09b63bb41cf83bb1a16030c0eb4009800a0ea418c82f9001213422aec4071215002618c83b900c600141d486270c4213842ae81b70012166c1c6819d1995166e1dc800507520c4c03084f186de305a004c00919b5134600283a90632164c17cc3b900c2189c312814b09b60be42cd84c685f30ee427e84db00c2189c14c8625051e052c289839f07160e3417c8d6903ea079459d431988ae36b418c8db10b0e36f218cc0051b4a19fc6da83b90cfe36d4278800509a2115c6d684db1b4a0ea403086270c4a052c1cf85a3071e1ddc66786fd0632014c0618c988cff13443ba8d57030a35da2d1c4571b5a136c00283a900c2189c312814b073e168c27484f709fa36d46ab851d211d168e31386250c42131c010891b0a62)) (q (ReplayFast.packedGroup 6 0x61479e404f8042034c00d8023007212cc25d804f065a000417282e302423d6c74581851e7d013e259801b0976000401182e31b4e3d3c74581851e7100e617280391e1a0b940c88f5680730b94171804f007216242c38064807300841718038809f0084171804f0073034c01c404f809e160c1718086809f00841718087019e07540274087810e0cb40b681911eb5021e78281911e9d013e01080c9009e3c7c78e8e771d2e07141e1884a809f05f40c8804f03860704742404f8976008c172884b062a214434390971e5d00e601c8f7906623e9a01cc337065a3e0a010c2e305ca013c03d80210b1a00e203dd1d9067a0d4c1a48f6e809f0084043858d009e01ea043c2e305ca00e2027c2e505c6013c030c32f06763932014c5c700c10086010802880f70b9417191da80c30b8c17491a680bb121c043404f9c8e00ee1a38e5480530b9417180291c96394c1968e5880530b94171802905ca0b8c7bc83331f19008601082e505c60172012c38f11f90016002803705ca0b8c01280c7024a048c032803b009e3de47b68edd1d4a0cdc1dd8f83006a3e142258432809f0b94171804f065a0d0c7618ea71f2a16043078f971f32106c1de855c809f0b941718f8d1d523b141988fa70b02183c7d48fab08360f0c2ae403b800a0b941718037004a008c03280cd0102048c09280c700760d040278347065e3e3c307858708360eb4030892480770b94171806500763dac76d833b08523dec30780350836112c48f892e80770b941718335069a3a8475f8f6f0b02183c7b98f7508360ef4202890a804b001401b82e505c6009401d805d80ba391c19a8e4880bb0d041978e5080773964172803b065a394a01dc2e31c950096002803705ca0b8c01d80250e9a00842498029868a0ce47b6402186920082012c2b305c61a747e58025192621c4048852f075a204445b8029018201ea01dc00505660b8c41188cd00521b8434e8fcb192621c4297802501220eb44814025806e0b8c02b805d00423de2002c03705660b8c0028143124a034c1ee80d10196009441188cd00761b84014c19b108d009600d8029004a008c48082e302ba24540c5858d0b12393c1c88e6883170b94171818b033a38fa0c5ce651caa389c2c283c31cc5057617282e31c42389470f83310b1a388a0a2cfed1935050e1ee80d1000a0f34011808100c30acc171806109221d2c3a687551f8e1a747e586e5220241dc0a18223028a211c01d88c4828b0b8c0a241438d3a324c88082b30c3a0b8c0a181458076206a0a1c69d02560b648228145027a02d40a14145859e0b1c16088d9114a22dc44288670c463c6464d883c828704ec06c86f50253051c0a486b680c30acc16c87b7102a22fc8e182c109221d2c3a687551f8e1a743728fbd2202324c16b805501b2426c37a4005879a00dc8c2800508aa124c3a6869d1f9621c4297806107ba23f44468c9b23fe212a030c3cd006e001422a84930e9a1a748808fcb20ee0ffc075874b230a04ac30e871d06ee0dec03083cd09261d347e588710a5e1a7464991010066071404882d9013a19f40a18e710ffe1ecc094888482870b643fa87b1107a04a632b80b5237101861e68037000a1154249874d0d3a44047e5907707fe1d2c30e812b0e3a0ddc03083dd10d901861e68037000a1154249874d0d3a44047e5907707fe1d2c30e812b0e3a0ddc7e3904507ba2042002c061079a130425d84b30052008c00d84c305c6009406880d301020f74480891506ee044c297853910aa075400080051c65044e36e887080c30f3401b82ed00c2013c3a6849307ba240a061c0c305ca0b8c069838281870b9417183df06e1021e17282e9010d017634e8fcb19260e44438403780ba0f7c01b405d80ba00da03dc03b11fd018e16182d680bf0f3402e405785661a747e58fff192500ee34e8fcb19e6440201bc8f100761244171874b0e9a1a747e58037220241dc07385a9083623a4030805f1ef100ee47882e505d20f3403187a70d521d3447183d1091e237402b803b08c211142f8880b190a23e2031c3cd05660b8c34e8fcb192621c40488fff0a5e0eb446e40618d3a3f2c880840720ed017e7e3880b11623ef40698d7880af0b9c17190f1075614bc029c0911bf9013e20084031b3900ee17382e305d2480423f8415222e0eac2d4852f0122428c3e840379f961a741719077220216a40738405083623a2010c2e505c60d3c19e8f6a801700ec6a540098f123a0a002c14d098e008400d8e8a80070fac8888ff6800300140018d7f000206746ee4001800600140008d7f046213f40c28d5e8007018c17c800109ce322414c828700060da40a184d88007014c000823109ce052c00180090d1219cc0a28ca88013015c64e40038002322414c8287006e014c001800122aa002476a8231043201841fa804f06ce3464654800b1c0e141c0a2404f8002139c6448299050e013c26c405380060004118806100c632540298d870d1213e427e83670316364c02f8ed107ea198a031c0011912050c0ae40538002139c0a58c9500a635ec339818f1aa5014e0008c950006139c17180610c4e189402980631b2641e433186fd07ea1d94769818f0742354c18d90591946363a031c0010462141c0c48d528007000464480030002360c810836906ce32940d08dee80070e8c1d080028013) (ReplayFast.packedGroup 6 0x5440a5844f091e07643a681011f96097c31690bd04fe16a411c87c28d97080c3df46bb9fa20b5a35ac2a50d091a2e20e913d21ad1a26241921c8d0b0b5c79586df0dc602447e3872b027a124405683cd01a91a062b981f48cff04f405680d48cef0f4c45d4675a23a0e7a339c7a30daa078431f46698ace02dc8694663829a052c0bc4189829a052c0c4465b861a105a32cc14d02a21e4a326c2690c03464c8af45fd8172049a2fdc8491141174e16082c31055170e1038f2484d709ac13788a2883f047420f45bd829a054466c813b1ce621fa2d2c5c71f99168e24391948b373ef4415457d8bde17a41d592148abb09a412b446d8a7a1574325846108da400c141852c8abb09fc145900308ca14b22a5c4332051150e30084ca89ef09a47fa44f58ae61932040c12f026200ac04090f8882b07e420a81f289e3018472344ed90d204ea275c03920423f5a26dc61d0e09116e1ca845b08150a7614e869a89b318042fd8286810f021c2b4418d854a06341cf44d18d3a3f2c8bc44cf81ce48d21c9c3190725132e243864489931a747e591011fb218b214ecfc72089072e9099044839307240e5829c898f13e42d2828688d318d423084690c923f9c13a4403896e083c25c84ad0805130e27f90030a4a0a52191c06d064508362928501050d037e06f8245041a1a4c08844c1875a05940b644bb839a4854140827f2066191c2b783aa896717cc30c449f8f4e1eb434e86af093d12863ca879f1f8e19bc24fc13d0937440437a8c9284973d847da824b1e89046608a8119005100160028d28892b001466a403d800a00f2249c0050b7911e6002919e88eb00142a1446f800a44ca233c0051a01115e00287a4887f00147ed4433800a17f213ac00504e910a60028790882b00143b8440f800a430a201c005199110060028cb88773001466240fb800a03ea1d5c0050ba50ea6002854a86cf00142e1409f800a027a0d7c005035d0d8e002905885cb00148204295800a40da143c005098d00ae002802a844b121c2f88644801f003c2dc422180ce403a0f2ca8d155602dc4fc404180820c2a032c065000206740ca8d3081af237c1318172814f09a48ae406580ca01a60008069192a064464640698002064c0cd8d3080cb029c09280cd00020a54143823700ca0a6423c846708ea07442c3806903ca0b94128841701ae135c1108aa7155a0bb46d48db7080a3452110c0010441035e23a8467082e18840008295050e08dc31285d70b1a035c110c2211a6235241118d0e81af2a9c41a840f01ad08863948221044a344a172c46708ea11e414c82870002074414a823700ca188403481e504a22b9c5548967082e461457141e58b1a0eba0e2cc3f13962e348c28c32838729844a68a27230a296a061c4fd20a1029e0008d410322361a034c001014e01a46a240a78386070466f4069838a330a032c0011a9e06446cc4043800a0b440d6820f1e3236ac0988297008600ac034917080bf01346448e711d1100a600280a1014d008e101894a8043458c502400583ca00a4002401b9e923f148224005800a008c3a581e500be1242002c01b0fa2008c3a5801b03ca001424888f500420d9a011c0c305ca008c0f283630f4642fc2ec8fc700ca3ef4080844b058604f4096863f0036187c477842b08622f041e088e280cb006c40580651052008c1b187a3217e176428d86550c310d8e06183628747123c81e839e81933f1c3d18fbd019242fa1d0d1b903ce41fa1cfc2a500c50e2e169864a83330f7c1bd4181830606040cc8f4682f305e40c8819502fa3cc21c1c51b0c310dfe8c58ffa86f7146c2cb436f8cd218ba1b5d1e902d90da676f81871c510d9e1b388fd07aa238a1b3c3d107a623721b1c01b11f1062679381891ddd0cc672783311cad0d7e0568f9e86873fa486b4081818a0202198c3311cc90cb604880d486370adc86342e3855e071409a412180020a6414381d280bb083c89440378c9e0d82014c0370052030c02e9201006e008417282e302421f643e887e50fbe1f541e9831507c60ddc176848d1b3e366c47541218186017401b802100460a9400d920111c623a446e83d1091a1d3434e813522c604847b18888806f030c00d803686331c2c3a74317862a0f1216cc2d505b10bee81e82d685f30f4424842f786ee2f02179cfc719b100de3e8803711e90ba615c85510c650b9e15c8fba80430f7424180208463083c11842d98ae607e2147c6b30f363fc2118c5c9056e08ea0f8c20f05a6446a0f2c01b018623c20c6cfdf1fa5062e1e890e282bb146c2cc41439ffa124a090c7d111ba026c42040cf8586134a064c101231102ee136915c80cb001400d80c30fa101661699088809f04047de40398b9e334a012d02f0915008e00d80c31161008617382e321c1006e01c801b004a0cd4032804f00460b8c01085810b0e3dfc7be80c7019a3a8c73e80590f1a0f0c0f38085010f1de434580ba804b00840698065004200e400d802305c60b942c38f710b023dcc7b580c7019a3a8473d83ad077a0092032c0390036008417282e3065e0d1c1a0804f1f1e033409285870c1e39fc7608f91075a106c201839111fd013e06980208073008406982e505c60192011c2e505c6008c7b7834d1ed5008e19d83351ef5006e25d84b305ca008c00d80390002013c6e18f571d16))) (q (q (ReplayFast.packedGroup 6 0x11c20a8c6f7029a052c0bc86bf02a2183c11c46f784fe05340a581790d7e053c2c081f508e11afe0a6814b0d7e06140c88eee8d7f05340a58eff02fa3cd2238c4710033080c00c447190ca07f400c418fa3261d3206ec0dd0d7d060e14684710c9506060c081831dde063c793416982d23a3237acfb92179111e1f5907d2452111a379c69523e105d684981750c891bbe2cb85250b31195e06c80550cad043e02a8085021d1bb62f6821704c51ba624085c70caa48542a4853d0c6a1844140851120be0a1a373c4d709aa18c2340c959217a254a32cc12f013e0a5a326d155075918062e7911909d517f63298db30be615ac2b784930c2915f6327857d0977171c25d41c985a20a4410b8414800300040e44061867a0182236c65108d9131e0a884c68b4b12042d244f585aa13d214cc28b053117ee0008e8e8ba7151c67f41b9855e06e22dec2b322f1166e3108f16896b0aac8b2446f85a211ba22bc12d0e2908be07c822e808f359c02342998532115a1d8c48709b219221afc2170b4d0bee32781cc849745ac36f41cf8ca23bc20c4c2fb091d050610a811520c9013e0548f288033050425a814f029606248ee8fc105720064432804f05962012027c14b03aa47743e482b911a202a445988c923261d343d381cf07be146c2c985990abe194c31f88d480330064100824b029621ec02788748313050425a81890a5e053c0a585510496080443d88751bfa02440e882b50032013e1d8804f10c1062625a81890aa2024429788d11bfa1f220c4c4b5029e052c0e882b911a21f248c986a90e9a154c45988c90312073e45783d50921062628d83df0106062406a8653015a201420e88d4828312d41af8805029a053c0a581cf028207420e7c14b0f92166c2978091039e37f465e88d08b3720140a691dd028309fc818814111a90d7e1af84b487630a94326435f86be0a7c15291dd0aa2092a1afc14b06be1eec1d88141104a174c41591930f4e1b8485f805b0bb21964400435f82820d7c0a5859b0fde211c1d886e1232624fa2cdc14d029609b40c2819104de22b46968d2b1e3222821afc14d02960d7c28f827f030a06448ee81790b0e3bba25ac14d1076080441781410fe6216c25a835f0a3e0b4413688368a3f1b9c423435f829a053c0fa81f30abe0d7a262c90f083912d615182a50f7d06561039174831305340c4817d032a3d1a1b4c14d02960da40be81931c6112ae2d484f6894309a410391a2828305340a7814087630ae465e426b84d6147c44043878afe07da0f5c44f03b1006600c888082830b5434040ff8b6216b4255405b856609b416b404f829a107c0a68151009e17cc1698260809f092c00c82a50ba6013c013882b0ba60a940a586df0dc21b8c7e3869d1f961cac2cd813d1f7e45942488101015a039c1e685fc809f006412585d323061874152812b029a053c0a8814b217e18fc2ec804f0dbe1b847e3869d1f96426c7df8c9322ca3fc4438821d01221b540df826104ca196476f827f020207440f58fbd13ed013e152802784de0b5a00cc01907ea092c44c889d01fe009c3a5874d1f8e1a747e58fbf1fe2039c2d4804f11261ed40a087fb058204f47de8055020a126a013c0ff07ea016c01385a907623fc202dc14d01ce3efc34d841f0ff63f1c3d1889305823ef42de848f08560b4c2fd402781fe1874152812b004e04d434d86a51f8e1e8402788711126123c2488453110e33343fd888b1f7a0e1c212871c804f03fc15280270d361a947e387a100b6013e1f58fcd0bf21fec230804f0891009e07f83f5054a0ec4013887087631ed40a681410f2a3f1c20f87fb11260b0409e8fbd00aa041425040ff90fe09b407f4027804e016e02d889281ff0af415286bb22ba00fc79585a90dc21b8c29780910d3a1cac7df80e701fe222c23f83b105fa1344443889303d3114c24740ff854a052c0a286011069016e24784530922221c7ff8ccd1115009e8bc847f11160e3c2484019896a13142eb824b054a05343778019124e22748b1869d0dc21d3491b89310dda0b5c134841f11510066013801901fe016c44781e90ff5147e136887e83d30a940a6814b0582030416b81850322080c1368eeb1d5e20d443f84050dd1016e013801901fe4614152826f0de6016c7df869d0dc21bd202dc26f230a1874152812b029603b4074817d1df6087437a86df0dc21a747e58c9310e23f1c3dc8141102e0b04276813d0daa016c0f48085037e147a37ac847102d1bce0a6814b1dbe3ae4799416b82d205ac86646ef849624e444c918512411bb616088248dd71b941cf46e78dbe3f1c3d1868a8497092c37387c5029a052c136802f02f1092e37387c50fd60a9c125814b1fae1f0c13482bd029a08043e087bb09da0b5c080810b0dbe1f847e387a30b461a2c3f746cb84d2198e1538cfb0c59092e365824b0c1e198a125c6e70f8a1f6c30c824b0a361f32125c14d049611543f346cb8fb61b9c3e287eb0d961f0c3f382690b66372c3e684551ebd1b2e0a8814b04720ad436546e78fd61f9c0a6841f0fc21eec16082a702961b9c3ed8fd70f861bac08086ec8dd705340a8825f20ca09fc16987c10dd61fbc60d852f23411bb6160826f09d91bae0a6815120ca1f040ff91dd0f7d1ba6160814d02a2123c0ec874d02023f2c12f91a104fe14bc8ee46e7829a) (ReplayFast.packedGroup 6 0x1bc63a38934801f088c171800e8dd3144411c46998f2e1e3c21d82e105be0a3c87b87a7217e187c0958bc1054a1bc437d86990dd11e3e3c782e105be0a3c87b82c30dc20a943cdc2d704da200a3cbc43b051e0b8416f90f70e9a124435487a7100e435c20e83bd11791e3e21d828f05c20b7c87b861f02562f04383879f0d521e9c85f85d90f1e040408e8fbd0eba207400c8453104e202483b85a91b951e3e17082df051e43dc3d382c30c7e1e3c3528fbf01ce42fc2ec8265024e020c3cd901108961e5a3cdc43b051e0b8416f90f70e9a124435483d3077a10744044797851e10ec17082df0c3e04ac5e088130de224323c9c5170b311e46240814f0c611e3e147812b05c20b7c30f845e8f1b0a3c16f82e102561c7434d878d051e1d0c2d2888301ce48423c6c8c322c6169c44147898c2614541af814a8f0317cc868846b0f0241b4835856f0ad608e431b814a8f03085c6b547338a3640722d3d0fd06da172411c85f50c2911a6310886f06da0adc2e4846308c2152429e846904ea0a242d386450ade08e2302c43b0c0a247444884530b92446447346058876113c22a8895229223b22e9c28f22c603c434f86b30c09139e01c8fd70b9e139c30a911904ea13ac2b585d319111cbe495894122f619de00c85490a7a17ae2fa85eb029510ee41088cb087624f4147812b05be0b8430f87070f5a42fc2ec845f0d621c7436f839f0cee1bdc43b8101049a229c749826f113519de14788cb087624f4161861f02560b8416f870708be1eb43588b4685eb0a3c09582e105be0bd221dc43b1195149e07385a9216110ee41082c10f02248c399893b051e193c21d88a70cee226c48991630d363f1c09d90450e5e21da21dc43b0e6624ec3278527125a20843c08923051e452c44d85c90c2910ee293892d10420b8416e85d90be610ec45347818e6611e449d477d854a042c27645278e6624ec32885268ef71a948b145278be2121c32484cb05aa232c43b877b0ad6149a3bdc733127607fc17488568a4f149c491828f0be2232c82388a709961ccc49d85a909ee226c2b781508a4f17c42438649051a09fc26587331276188c1f584810c6a400c23e85d10b82083485943678c46192c0c1827f06ce11f429390028ef315ac23647339042244c465828f0566187409582e105be1c74382869b0dbe1e5435491df2202411404888771fe2211c31782230a5e0b8c44d8e7110ad1cbe16a81fb125a042c86488a6851f0a3c3f4466b87b6402a21dc10b19b219ac21d428f8fae1cbc1e887d307a61f3c04187330fc60b6c170851b0a961f2c17e87dd0ef204742fc9181024e185c32a80e70b521fb4147840c8ef31cbc1e987cf01060f3428d83730ee71a5471b47338e66113c3ee875385fa152a397c4910e961c3c3a9855f0e5e1f8c3b987f10ca608923b9c4910e960b8416f861f0ee61c72397c4910e66113c3ee872f0ee704b43de472f8e9a1d2c17082df0e0a1cbc30e87f108f21fb23afc75f00ed1dc6494844f1266099e13388d28edb1eb439582f88df7004c00682e105be04b4160871d0df61b7c088824d05ad1d8e49a844f12551bc617082df025a3c6c378475f8cf23c2a378c2cf0de11d7640e844f10311d66463844f11851ba617082df025a1c14374460585b60b8420544f58c0a13d2133c48705ba0b7c32990dd044a246443e82670abe209c05b83cb1f9e04f23a9c2dd05be0f123a4c5f1090e13d43fc47418ade0892399c7e90f7a1d043f887330fda09dc3a3c64f1bf11d0630f82768e6704b416f82e1089b18745e04327839e20b213bc2e105be04b45e0427185c20b7c24782770e9609cc138871c84ef0b8416f818904ee09e45e0406780ce0c9c226472f85c20b7c30f871c8e53435c1de841c85eb0bd488046dd8dba1d1238fc71902751c6e07d802b060e105a38cc66b086d1c562ca85bb050d1bc637d860388562122133c2bf05821fe2029c2fd04ce16a430186f10a5e014c82446ff8b5218bc29786028dfb1c7c1ca46fb825a0b8416f845f0d6204ea37cc2a7108d1bde8a3813b0582235a374c2c1094e12743d386a90dc2212409d90a9108d1afe04181268d030b8416e810b086e1ccc3588cd88cef0adc2e48fc884431414110434b86963e241998f9c86970d2c19f8f768cb331cc63e89f3230a2eaa2fec681128d13167e387a30989166e0d680448afb0b7c170870484cf11fc6ce907701ce1e7c84682668a97146c1ec837489b3159c65744c38aa2165225dc20f239d01260248c8a8927169c82f846308e60ebc769401980321ba223cc0190af911d600c8658876300641d84471803217f2237c0190a95046600c811888cf006425d420d8032083221fc01909b110ce00c84c28807006420140438032010a014c019005100f600c803c8853006424941578032055a207c01908f1100600c84748773006423743ab8032119a1d4c019087d0da600c843286cf00642cd4275803209d2172c01908510a5600c840e850f0064200426b80320ee207dc01901f508e600c83aa82c300641d4415180320d9a04fc019013d053e00c82e4829b006414a414b80320a1a015c01900550006000816080d314bc6ef40198032054437b814d029605e435f814f110223240348083115e161c2c681d31076055433b816c80d305340a5910f06d201a47f3826b05a2)) (q (ReplayFast.packedGroup 6 0x3d244ed4007800e195a087c007021d03fe00380fe82d7001c0b5449f800e127a24dc007093512760039172892f001c32f4015800e0052234c0070ccd00460038010889b001c390443b800e1cf2219c0072131106600387228803001c332438f800e19721b3c5b3232d0d6e2a98d84864f159431d84f307890bee37f862c85eb083c42142e18aa6410a0efc6a90d561adc36881de85bf0f4416ec37705b7411405b85671f650a7e1b7806920fd0a3e1e8856723cd04363a6869d1f96043213bc7451ff20be2139cc9b04e33ff417c4267859e187c0968fc70f4644b436a4265835a0b4478c90311a6604840b8829484431204173420d8d361e54086c2e310e101de1678f2b0ed6477a033c27f1c29016e1f8814a8027193c234400f857a016a006c69b0e961e546498fff0921001e0038699051e10ec09582e105be20b4006800f103a1d7422980130dbe1c7430e8221104d004e003828f100e0a9400980bb1005004e003843b001a003c3ae869908e220b2007c00f0d32001c416828f100e0a943298749208e0afc3cd400f8d32001c416828f087604ac17082df0dc61b94395881305f2117c407861d104e0c9c328827f03f500361478007087604ac17082df001a2074007844d104d00361478007100e1a6421d84a7001a0b8424e82dd091e09c43a5874d0e5a1a7421b84351f7e093408686970f161792007c43b001e123c1478007100e1d3434e8fbf01ce1692007c0070d3220b432880071032174c3fe82b70876123c00388070d3220b42e987fd051e0b6c170874d0d3a1c9c7df840901ce16a411d828903f5001e21d800704ee187400988d3051e10ec003827704e6123c3a6869d1fa6039c13c81d902021d3c381861d00260b6c16e82710d7e23cc0078075033a0d62007c28f0876001c13b8273091e1d3434e8fd301ce09e46bc81d8800f10ec147812b05c20b7c00780670c3a0acc22f87070afa1a943cf874d20ee18bc09980071185019e007806700261dc421d400f801e187403b80131266099c0334077801e09cc30e801308760a3c22988f300ee1aa47e3869d0e9604d47e984910122039c1e6900b041901de007861d0026108413c806705ba04ec66c8101085622ac2f98265061e3742007c06700260a3c09582e105be117c38386b10f3e01dc00785a920ee0a7c66c847111550a7e147812b05be0b84383879f00ee003c2d4907708be1ac4033801312660a7c7de81010b450a7e009828f02560b7c17087070f3e01dc00785a920ee234a03bc28f02560b7c170845f0d4a004c07382f5242203f444f400f851e004c00782a50566234a007c41b051e04ac16f82e108761c1c3cf8013001e14bc4388077120a0bf43b488f307d6114c4994077851e04ac16f82e108761c1c3cf852f10e215f43a6801300ed003e147843b05be0b84095845f0d4a04d404891ed0afa1d3424883cd0e0e1e7c1fa8013204e003c438820d920a01de17c8918801f0a3c21d82df05c204ac22f86a5026a15f43a6849100260e3c48288b5000f0a3c09582df05c210ec383879f20ee15f43a6849108be1a9409a838f1fa61b9425484a7000e127424b84a30582003c16b4067802610ec34c828f02560b8416f89410c3a0acc17a845f0e0e15f407386a50f3e1d3409a90770c5e12440488fff0b5204cc29783cd120e3fcc49540138026019c1f584810caa01dc243828121fe0a7c31a85c1041a132c2a18366841b10cc1068444853f121c13f82850c9643ec1d84281890e0fac24086210c62400c2e8827f050a0ec4295864a80ef195434c806707ea004c314872e80cf195421d80671bf209da033c28f0256019c16f82e108be1a9437286b1002610843c682a505820b5c7de91df1f7e040404880e7024e020c14086db03760a7c03b4281894e0034140429f8572068c2a881d68503086c06f417f85720d841848d6709c618ca03bc43b109e115441f406780260b746e982db1b761a6421d800d000e127424b80671256115447b808306ba32d43af8e0880cf0b746e982db1b7607ec112904704fe0b54280817b080235c47698d4d02fe365a009c01305020a7c32782fb05ba374c16d8dbb00ce32d403b8de906b61d6c0c38d7080ef0a7c32782db1b760b746e98067196a0034003834f00ee19e43b282dd1ba60b6c6dd849d092e143c70484fb06ba0c82033c08300cd0bee17d801305020a7c327828f02560b8416f845f0dca106416082d704de181220cc43b00260a043ac42fb80260a0414f864f051e0aac302429f8d321d8c21d4281802610ec34c828f02560b8416f828108be1ac4352829f11ae24d437b8fbf08a6040407386bf11ed0a7e2e38481051e193c17d917b04fe0a7c7e980e70836106426f846b0c92192c29282748503004c21d85b708a6088432a869911ae073415c820310b908862e383f50c52129c16d800d000e125c16e864f05f645ec6dd8dd31c3a0a0413f84df0b6a40cc3c2820d0cf6191c03b8221196916de34c84791269004e21d869904ee1bc400983f5087609dc247874b0e5a18a434c84a705c2127424b82dd0d0210d42f287870efe16d42e38df480270a3c21d827704e6123c3a6869d1fa61c9c3a5872d0c521a6425382e1093a0b7437d8681086a17943c3868d0efe004c8b187471255004e25382db0026001c170849701e616dc20446fb8d32) (ReplayFast.packedGroup 6 0x2d2a118c0e701e208c45c0483d8c3e0f8c78d9134907709b452040f980f200aa07ac0f501f200aa41bc10121290a061f582808d1f2b3404d89b886d30da446d40f38d1e03ca41ac14702921b52330c539068510be21783ca802b198400a482fa1be1e522dcc377079e16e2416c573052617bc69f431786ee0f3c18b482b8ca64342389c0b70e251fd6096861f0fea321a414d1910df1099615a8264904f14542a6859889930acc26448258d621f72411c3cf03952086297803e903b131434d432386460c8240dcc9b22d61a6a1e3c0b7078d115e1bb83cf08ad20661e78cb2902f09bc42346e78ca21b9a40ac50f0f4d11d6134877c851b11d400b81ad051a11d464190668a133dec7d383491cb50c8e1918812818b140428480c503ed13c68f7807b09e1204e280901103ed204622884388937036424d46218586460c86b86210d5247ea407c26f0df11b6e28a814a8ce312b42b7846e8c8b25f40ff89668833187c166920f0db6176c2ef841887371de417382e90b8a0e6c23086448a0719c42504059a0d6016428181f08fa71f4c4d946e78ef215cc86e863708c21524373859090170adc2e4836d041e44823fec7fd22f519162dd86450ade052a404c6530ae636cc70844958c460b546d581ad056a0b6484280bd08ea027c3a884948f0f0f443c34807958207fc5934805941a07fc51048038b523fc220cc6610831200632a87428fff0f444bf47fd8032152429e826a84c3186413182610a2236223fdc20d054e376c13381bd10e10ea61d4829b8536010a3fcc2bd058228e2140c48121fe0a023fac3e10e391fce28a829887e30fc46b547f182023ada3efc5710fbd1fbe05e80bf00550ca6194843c8fa31f444de400d856600323f6c2f914051fae34d91628fd30f541e889c08fcf0f541e88c288fcb0b3430f91b08fc7159c1e98cae87e740441f947e18a9a346a281c5031b111f7e28985968efb0b1c3be47dd8c3a0eca000c4e10001132e32884ca8737193c1cd45a78caa169a273c65309cd119e32784668ed30b043b4448d9ec61232236c64f08d91d0632987408f0319443c0440385a2100a0b5c14702d5134615984d08d770a9435d44ed858213b2060c2b301810206146808080870ad402147db857e0b0c1608a208fb30a9c15289d48faf0a940c4429f854e0a7a3eac7d517da0f4c5ef47d587aa0f445f0476b8ca61dac11247d399362b1a3b5c7410ad61daa3e8cc9b15a1100683b859d192621c404c80950a6214d420042f194922fdc00d8bec85df0bc4177840089871954261468f8d1e00523c3c2cb0f0d1f3e4c3874512b91f364bb80a712e91f2e3d1870f059a159c32083c50bb242da3e4d1e5137519de33b921482bb0f7c0ae4025804a3d223e2c0250c7d1f0e03491388f8343f42e6814a855b42ac156906e8f7f31b409a47bd8e9a143e7e5850e8df71bec37f41e3842e052a0c3c1e31e6a061c72241e38336078a037d16900dd17d67a0816c8a1f40fc287450b8bea142a0e9d0211902074a0cfc19f030e3d1a3ddc2c70d4d1ee626a91668f6f38dc42283728bff0fc42ff835e895f12bc0b147b18852184237fc6ff03361ec23dac5eb085218523d2c6190f4a186a3d9c6a91f8e04be34e8fcb0e960142071c12f01c5196e2e5865a8f63061471a47a589ca17aa3cdc29d22c5132e3bc843f029615bc26542ad855a0aac4dd4797a3021e3e28d86f0868f0d4c1a38e488f1b115461f478b8a3646023b5c4290ed501f6159807c8f0f02dc353407d8f4e01f43d647858a22052a3c1c5970b2a144414a477f8362052a3b8c50509f20dca023c30909c6011a2acc5870a2215623b5c5f10ca6184428d84448ed30b0c15e8a44828711540a14765883640840ea44f5890e13d23b1ca4d144a458c4a5475f87d6120415c85c70b4a40e47f18ef28ebb11842de444587d6121c2f885a30ca61114265475ba2c62dea224c449088b111408d90068eb330245c2916313791d3e5d68c7522c627d23a4c65506c11d1e58c826916151cfe5f189af22c62dda0a1c14322c51cf62a892148e770f5424887378e9a1d5437286208e5f1aa47e386df0c411c8e26680108e4309fc73a47078542458c13491608e0709a42e14681971a272c0788c3281471a04051802a870717c41c146ff9c82061c79646fb8b1a38da1c9c37707251bde048873e8deb115437a46f18d0e404420f46eb85861d2c6eb87548d331d2c17c44d987a2136234bc4631d211566296814a8a8f15642a3814a8d031a04015468d8b923f8a0adc15b00090d2e16182cd24150cc61a583308d0306bc827467b9f8e1e8c8a388490202176422586950d1519e608e8e92814f0a84053466797ea2fbc85e8b788ccb06b40e8465f87d611fc1ce465d87aa40ea32bc5731ab1192e2ec82928c6f0da4149459b850e1652246c655057215442cd82e888db15cc23690dd08c20a4c2f785e90c9208e431b439b8b8a09d218cc45505da123418c839a8c9309d490d463b822241cc00a4621854e426c42346058a5e17966ed91a0894f133425345d38e9a1d5484d86ea8ba30aac09a45b985da0e522dbc4051fa516d68228bfa8afb194c88c45438e7610ea253c4a7214d14ae35e843a8803100421d452589223fe43a2450f8d3a47f2279c1ab0899137e8c986e0895316e43c18418894f1cdc22644a393de))))) (q (q (q (ReplayFast.packedGroup 6 0x65c2af88150c7d065e05483dd0aa60eb4027819719da1444306860f0926052a22ec1ff15550ff62f18c970e620ff222bc2b50a1e1e9c3a68c9703d22c6221fc74b062a471a213c5ed22dd10363de923687330f7405485530c9a013a1c6c12d058e187466c86a90d3a1adc0dd8c9286c30b2c83143478ca615cc2cb434187be0dd219dc29903e90c6e30e820d007e33a479542c987be0dca13dc47f0e35097e1ee815e845b045474c413f827e088611083470a1108861a0834d069e39320a8ce5b23920cec728413fa40e396206bc0d704bd04de27f814a809b04fc15c8551026e3f8c0278fb707ba06c470b804d0baa054476885131b1a14040418372809b04fc09b804f0aa20f7470b804d1d5a3f8a09bc13f1ec604da0e3c5b91dfa477a09bc13f0aa2071c32a848d02ba04dc1a5822116662fcc5fe8be706ee159c1e78713045904de09f86550aa20574246873d038e1bc411682cf04422ccc5c089b917e630145fe8c0b016e04da110c13f0caa15440e3815d091a08b41108b9316262e6c22b8b8a844304fc246873d0442274c5a58841189908b65288a6b044228c20e3c13f0c52071c1169005073508b660981c7845a04fc15c81c70d1a02a42ad8fe306c240e47f285a90c9e31cc54489f306362eaa0e3c13f0caa3d8c246839b038d08c60038eb2845b04fc3a4813f1ec612343c081c79756088462b413f827e071c113c4830a9e18e20fdc1ff1439071e0e3813f076219540fd82c90b9244642d382b7039a089c5358c4d18a208b460e4227827e071c1d8865503f60b242e491190b4e0adc0e6822714a2302c6028be7045b042c2f1881083f72edc1138bc8838f04fc00985c0829b053428381f6837310fc609413f827e2b340dc846708b906e609f8acd044e2b9209fc13f04062e0209fc13f0032176490f84790b8219540e6828304fe1ff433b91a9037229446058bb7040e071c599914d081a157c78741c7855206943f28f130d52079c11f41b9844e29ac628855d179104de2b38136827f04fc233820303fa2cca09fc2a9038e04fc6028bf3176e081c4dc914d084d04fe0e3813f0c3e089c3fc8bc9189a09a410381b913a5071e09f861f0caa46a41018c0517e626e4118868f1e0e1a8434f86a50d721c2c3628155038e14bc0ae8be70b722ff20e3c2a9038e09ec1168bfd06ee0e641d9413f8caa04fc241854f0c6216a40fd823913e60e346094239890619542a786310b763bc413f85550ef209d4889814a83f71e041018c12827f19542e0846d0f0218ec6028a5117e62ccc5db8bfd059602dc4dc8f070d363f1c11f813f181604042f881fb0e821a5c144827f0472400a31dc227107d1706609822718ad13e603f8798839f153c3288779039e1e4413f856f0c8e13e42c744f7817a43ca10ac21501ee41ea213c155084d0fc61d380d4847314f42a482390bd60fc2265c9d313ba0f3c4e344678caa120c2a783dd0aaa1c5431841c98caa0b4490a81cd0a7a15240e4828304d645b420a414f8ca21de4338814e88bb080454e42db80520b6a21fc01b17f91036167810b0bc6418489a44098376099a173c2750c250b6e1d683af060e0e04015422b81d618ea110c2270572154432a822102ba0e6c17382e908c611842d482db0812119c69a822b14fa34d409580f1143a29d41bb8567081a290452f84a1079e1f2c360440d86ee187c150840d040e128441e86c10d8e30d436a870b03463f0c2dc440d86ee2f0c5ea82ed087d08ae09582a117b631cc61e8c67040e09a407882ed04561b0436386c90e161c342dc840d012211748ac446782561bc45448a7d14be29d4541861f01e20bb41bb843f87c6437c7714409887e1024378831b16ba316c61784578ace0ddc411431b89ee458c18d8b228813187c095845722c61a6c34f8fc70d6610241bb904521be2d8a204cc2718c20bb41f184510811115e5ae8c5b185e115c635443f96d631cc3cd8c6685b7154432a815d073626144e389f313ba0f3c1bb895705b627721c6cbdb09ee31ca18dc29d179d0a061008a1c844f0a041c6865508da089c18d812b04062af45578b050b92169c3a1861f22322bf457b8adb07c62bbc1bb8f20864b0a24148821308290c6e2368655135227cc4cb861f0b920db418d85a70e86446481189eb13ca271c1f182ed13ba0c8c1bb83151e22366c1924227871a0a041b4820314122af4134820708da2c141508655032a2bf433b8af701e213dc8b185a90d361a7c7e386cd0d8a451c20e8227020202b40be82550bb2112c34b86110d2a18c42bd81f6884f3c1c07891528793080c582414d8ef20a4c86e846102990e3614086e7235219543fe83b106d20e345d58ba1155e187c04d91df0d361a843858b9b06ee16e486f8b8b0f162e921c6c6550ffa0da48d486e704062c1457b861f22c61a6c577837721be1e5c57e4369840625ba125c24b05ad0a061b4828103fe2c141c6884487631954405438d80362bba09bc3770c3e04ac07883e321be1c1434d87250f4e1c4409b864107920f2c1c6842708150a06140836984062a72140c78103fe2af44b78a090502004c557428186d22bf41408af722c61a6c7e3917685031de4328828086d315748a585d908ce2bda140c28109960ec421f85c123a1053e3bc86510f22053c2a48369047121160ff8a0890831e6c622483f83fe) (q (ReplayFast.packedGroup 6 0x1aa47e382b1025d07b611582cb025a439c2479169016e1d2c3a68c0113662ffc5d98fc70f46187c31f82b3225a07b435b43ad83fe46e405b82cb07422bca1b2cbf900363022131c2cb21ce123c0ec80b70e9a26cc5ff88b90d3a31b424d41978266065c32f82628633281422a89fe84c704cc131822707ba08ac08b836503fe0c644a18a0b00fa28121b2c2b50aa63edc05487e10c7208bc0d781b10bd63ac218cc1ff100a3d24501426384c62932184d1d50759098e1138a531496252c03e8f4914aa08ae3298364832f080452740df81be1b520c7c9b3003626f20acc7950f3e3f1c337813b106e4402079c90901e504ce02c8b0900b2283c160815910be25d41528197162a0e64586800d1f8e3ef409e818f0266126a0c7c059141e065c58a815912ea0e64586812d10be0fd40c78b0b08aa19741ea874d021e489434e837722020ffc26d418f80b205641cc8b0d0a36020c1a08b0f1da6063c17c419780b2056432a873d0aa21d242e28b1102ba2c345858309244d056602c8b0900b2080c54641338d3a1d3417c8b0e80b3098c09982b500b208ac3ed840d063214ac0ac8197041e46945b0898116b61ae428787a70d5221241d7c42b1f79065e15a8b2712ee2c7c590850f0b9e115c3d38fdd1b9505668b48159164e2c7c0cb83a507d60ebc58d452b84c604cc02c822b0fb6103418c82430a561b1c0ac89828a570ad428784e98dc2003a0acc9810a5603f47eb80390cbe0cac6dc815906190c6615a861d09d214cc35c80c10a1e113c22a86f90e9a12441e6831922d22cfc314c0830a8f146c3db431986322c640c2819b033a01bc041851b1c7114ce096898912ee45a44c1844f07c646e483f8bc1078225fa274c2a704860e0c4c486eb0a561154247440d80b2098c099822b0fb60a9c15a87f71442103450c80fd0b9e46948f68db924420a441098a11238232ac3318063227214bc28e84cd0dbe157c29687a3029642fc27485dd0951103615389450d7203042278063143645a48e0422b856a284c59b822b165e0e942e7922123f2197c1f5897916560ebe643800c84572cdc4bc807d21ae0ad428786a90e9a107424883bd16590166131813300b208ac273865306ca1b2418c8b1f13022d6c136877c86330c644bb8b2106db113c35c4319858218c42278d7c84570ad44bc84e70ca60d94597840d166106fe874869708960ebc18e854680b3284c15384e70ca60d9450c8a1b246e1d543728059142247048ae41339b020db41318319037e04cc1158a9916c22d6c7338b1f041e26041068fc70f4638547de884904fe10ac17a905684570b04153812d0c3a080c54d8aa1089e0f8c8dc81d906de033c83f8bc100aa14742ef808b045504ce8b4813315322d844c087fb163d04ce153820315422a3c4ae86eb1bb6030482a8ff1228a1a6c099452b8d8a25ea0dfcb37037e360459741bf859e18a48db8a9110c604b430e81bf1662113c91b83e306de134c83f90e70e961c7429c85370a66176c2ef808b078214aa0dfd16912f22c5c0df845516521b16041851b059205ec71b41bf86de123c3a5874d04ce1a740df8c9286db46ec509431989ce0c641b682a70ca60d9436486c516b62c7c08586cd84da13b2364c65300b11b1616086c5089e48dc0ec874d02161a747e58a8f23420b8c4bb46c5964218c64c183838182003a1b6c36d09ce2cba1b6c65306ca2cc491b874b1f8e336402c8b168633284c18c84e714310c664fb865306ca286c91b874d0d3a3f2c8d082e31289098e18c8f63166a261c1528a1f058221e415a826316da0e0c2e7922106d90e0e5b6861f130e0a94160812d10f22d7c318916916ca47d41f19237237241fc5e083c1021f0b043a5874d1f8e1a740874263943e139c329838306ca098a087cfbd027a043c7df43199b020c62360c51b05910d963a08365044a15ac3e043198d820c6459a86b384062a7a318c2c110f20db659286eb0d661242087d1df01de03ac08743198b920adc88f85a70caa0ec4009911906da14bc8fc86c50d8e0c647338631151e472c58d431995422d845a78b4501360f5418c46c79312399c4bb46c596922d9c4c18a9b1642026c03b46c1943e25142e482b713ee447c2d383b10026285450d8a2119361a74318426384c62d921c1cb5f08aa47d41c18b428d730ad43de848e8937015424d8fd28d670eec36f869f84da41521ddcfc70f4645147de813d21ae3cac0c68103077a1a7a131c2c110f204b424791b903b21d2c3a6810100aa0414085872d0d3a2c9410782d304c62d5c05883bb07c6261c7df91df0c8700cc07943bb8bb210d41dd83c3077e0c543828b4307be37a43218de484570f040434093855e480c0498fd3006608aa350c48710551a7e019810e8d1f481483b895e8d1b0c547c6464f82f234ec71b45178a2e3442326c3d90f25191e4d983d3135d0bee17d89b48ac711fc02984d117c9129e7e582fa8833123c3a68fcb20fe187c09582b306de18b409484a681b70b3430f81a5055e04ac247907f241e0dbc3a5874d0eaa158c2f185370daa1a74094841901b63f4a31dc99508a6263a2e0c3df0b8118e6054855323ae013a318c7a70e9a325c91b8b1e8bab0c4c2e0c0831fa916e60ff89688aab07fc578451398c60f4c61c449387b6014a241c9db089e27620cbc0a9056a3edc3f082910362) (ReplayFast.packedGroup 6 0x1bac8b58abe80e7008c56782c112e231b457c8073089e115457f851915b901ce24781d90e961d340808fc70d3a07c47e98abf01ce33640d78afe804704e40118073048a043424742458272080c529413980e6123c3a68fcb0272091430e82b1240a18bc3a285a9099a080c297848f0e961e8c7e389b107ba0a8c4de82cf09a6451c1be868b0bb204044db844b1b964042151c5730ca61652122c203137504e6039848f0e9a3f2c34e82af048a04e200ac48f0e9a1d2c09681d921ce04a436a8055002909e616a8653219620b2122c2e30c5d04e60398203091e1d3434e9203055e1d2c6038139182a45ac2048bb88273195c247874b0e5a3f1c0968bff181a0f8c66c8bb903e2040421b81d9027209e41df8bc0835f43f42f88d590aee15d41d587c1227e185a039c073035e25644a9844f08aa25544a681170106146c164831f12a2052413b894e835f01cc0d78a7f089e11545428a61022e020c28d83df1faa0dd418f8a77029229b476983d1220a329a0d7c073028a06bc53383dd149a091454082c3041a1e8c31f863d0abe0a8c52d845314f643f42aa830924460f4c53843098b0e183c0ed42a38bb22a041ee80830a36372c7ea859300c216fc0b08a3d063a178c53d424587ba0b542b9865309e106be0a2844f08aa024c1018a468127024c5278a6907e603040078a3e8127020c1ef851b1faa045c33c831f029229241c18a3880e701cc04981af13ea279c4dd844f08aa0a8c4f689c9022e19e4041851b07be26ac1b986eb063e12440a489df07a227520d7c073035e080c4da41af80e6113c22a8203035d076e28a85110e260a1c31841af936e26bc08b80830a360b2418f8149136609dc4d8409380e60b5432986572196120c1498dc71aba17bc13a82990a7e483417c82770e963f1c1dc4073855e024c03981af180e31d40ed8c37186219e45e986eb09220f4c62e41db98ea301c0ed82450e1a206c1f98c4e835f024c039844f08aa080c0d741db85820abc041868503b6091418483f31036314a1f9c40300c20f62184c26d17ad0916041851b05920d0408b8679063e0524769869502f1076e63d867904da2f720d7cc0d17d2045c28d808305920c7c0a48bff04e62fd2039c073040606ba064d011019106be0a28219055e30244608bef059e0f740c185d903462f8c2298c030cf22ed40d786a90d3a3f2c90191eb20ee21c404880e70b5214bc18441af830617641679147083a040402a81030896127c808868a8347020c6e581592181060e8388fb10d8e2122039c145089e115403e811b040601cc5f28beb01eb21248a3868b0bb20fca039c51b01060b240c18c0f17e2451c34580a1020201cc07a81268307020c28d82c9022e19e418f814917ee451c345810100f5052605083010055024e31182d50ae6024c32986571aba0a4c6e38183186e17bc14c911903b6037e1ef81ae81270b540a280930ca6195c8658d5d0526371c2f78275053214fc6258bc705e60832049c14504320b5422784550126194c32b8d5d17e2166c5f240938182046c30e82af025a0b041068fbd05ae04f402a80df015a1e7c16c866f03461b540a482450125037e30e82af20ee21c42d581bd01bd19e62fc86788a3343f42f88d590a320eaa398d077240a250a119c695212e13f41b9407b8d2a01ec84b41db8466076a392cbf7192e2ec22e6c7d117ed145e91b83e31c55113614c8ec887b3146c1ec86170bda0b9428b859286fb04b4247874b1f8e1d34167907f09a610748a381290a3a13bc2ed8431089a2f041e0808b06f913c66ae8554836727a473389a4814306cc05e83810142023a1dcc9ed19b226aa03dc5070895018620185cd0b7e0ee414c8161050e3b2201dd1ef09e201ec030803a8e370c3c71b433986723e5238ac4632149067e0cf90b88e270a44141864d9c8621622cdc3d90fbe0584326859a8a2f145c1434607835a0ad43a844b1904a0d82256c4b1095a181a386cc751cce2f4a363d11509350d6e054835a8d8b1e3463a46b988aa16da32ec455004918c6764814a81f301fc07c45b787a600922aac5950b2e0bc6288816083db07fc5034051826601440f68201149e2fc43c38bfa83db0144099820105e2155422187870456169c0f6836508aa2f842dac51b01060f7c3db450f8a1e2ffa2aac22b0b4e294c52a844312960fde5268a4b02560f441bb8f49004a1e9c7e584db07ee41da178c20105e114ce4e6801b13ad110e2e784eb01fa146c04183df0d7e372c221837285e308ac178452b840204ca287c9b3028a2b1a22bd04517fd065e15a87bc825f07fc50040518266065c0288201025d08be0ff8aec835f146c04183730c3201c4093412f97f604bc00d84e7181d04be4db8227181a300c2da811b85661eca028c12f21fa089c0cb8133035e045c32f811b045642ac1178051081a306c40e862d03fe2bac2db8968881b07fc5794051803641143548fc703fe1a747e5874b12e6014457d422f8aaa006c0ff8b06835f04bc0cb8133022e08ac8dc83ad015a0ad42a98fb7015208bc0d783dd106106fe62e801b18e904be099819721fa089c08b865f04560d940f68455025e046e15a85531f6e02a411787e1035e0f740d8811b0c7217ac0df412f859604bc60089b317fe2f84563807d0c7a17646e585a9240a020c0ac412f8036411460a8ad1137a))) (q (q (ReplayFast.packedGroup 6 0x34da263d163230a113c34e86e1014e131c26b81ff0472282a26bca1b0d422842263c3090182121c54244a392a6113c11c865312aa256482385b30d9625221f9c3bf07020fcc0d9849f8406281223ec08307f70cb490143a3877e0e8c1fd8021091d110e21c8ac9087f458c5524439993647ac5f780f116f110de82289688833004c0ee80c1021a2ac2010c74d04061a74010440994ce123c3aa86a519362812060c2d905060302201c979208a26ca1fec2390ca6261c86489aa87f70f740098943091e1d343aa8fcb0dca17f405381ff0a9e1de43288689129225142cc84d70c6d0e8e1c083f304de0e8a1f9ca81230a2a2c2338804877f004c10189f88777258c1ee825f24310ec619691de8703080c4a1437d840609bc8e9806314190dbe8d782d1045a00aa18dc7d317d909ee23f847d070209ea17ac2a90c3e0b0c69c806285e72b148cc8b2a856f10a430d42278dc2029a108c0830ea507c622985b683b709a418d418b80262acc5cf8b9703162eb20d9c0f1035f09bc0c6418f857e0b0c4c4414d937a325c4ce4149992e1a8c05341479306276c4e8876d094504164db898303fe25b2049c7ff12f9019e245903b089e2712011c26d1359005608583fc8027004c10c802300a2016400a809300ce08640118059002a004c247874d0d3a3f2c0ff8a53056218bc171894a81b71d3434e81ff07f5024e6c0844f03fe2932033c0130432008c02885c900ce114c22786551002446452d406784320054009802300b2123c3a6869d03fe08441138a48802b004c01191bd13f9004e10c802300b2014403380150126113c00984e703fe26d2009c219004601442278453002601642108c6d09ce0b2c06d838320ee16a40ff857d17c5036e0ff91f281270054033821900460164165805121ce076405b8101021607c40ff8bb2802b019c00982190046016402880930486005406d81ff0432008c0c7805881b708640118051089e114c02c8013059631b406d8145070641dc2d481ff0432008c02c8105003636045fc410598122fdc66b8bea81b70864011805903fe0864011801300b2305400d8bfe802b123c3a68fcb03fe00544dd89bd0f921874158809786de14dc1be4015891e07fc3a68fcb0d3a1d2c16581d9020a439c05980af034a31b43df83f3012e036c60a861d20ee16ac00a40db8596076408290e7015e187c1df920e8127019c00982190046014402c8d810126113c20440938596076408581ff1776267406d8bb880cf008c04986c900260864011805905960144210806708a6113c0a490ab1b02076c56b8af912d621340a341498432008c0288067089e114c009805905962b3c41c896315a22b0c1598147835e060a033c093002608640118059091e0eb43a6874b041e2b3c4b18ad100ce0bd2049c0130432008c02c82cb00a2108404984e70ca6051c229844f029a2b5c57c896b215644641c18802828f0b2c1dd40938432008c028842100b2051c6c082cb08420adc17983a11581004e10c802300b20b2c0288421080620040098093044e0ec42ec84190366113c21c81490216267220cc421083248dc204441983fe0e22204c1ff03d707ac5da44038b92086401180510806114c22788010caa446456b42b788420adc0ed44038432008c02c82cb00a20764085801301260ec42ec920f15810fce636837923d6480c4678642877f176c00a43bb83b2042c87380b71571008e6c0802287730f4c24843ab8cbe110a1c4c74b0e9a1e8c34e8c9b0e4a2fc21c1c7950f3e3f1c337813b06f33f1c30e812d027a20d424d43098ca643720f5c2c71cce042c0f58c0885e7399c08581db03b10b2633d874a856f113c7338aba83b72bec2278b00829b2b242278aca828f345c568402380460adc0a34149891e033c3a589ef05e626b20a3c5c90b4e0ec432a8013012618cc256853d0c36131c890413984da211a060c5730ca2053490d4093856e19542e4863508c618cc3098d630dd101ce375849105820eec0a382668047008c0398a0b140a250c4fe80c1141a0b0c03e863f217e13bc09c844f021e0c643a687ed012504e64a1807d0c7e0acc247836f0e9a147434e8fcb1fa604d439883ff0b5643dc1c48418818328142b98a030ca6195c1498199140e17644ff8319246e0f8c21f4073804604e4039896b12e6258c85580c1091e124491b8455079a25b44b281170106146c7ea831f12d2052417c896681831d2c375916b12c101ce09c80730046077410c82b305920b0408680c1109a2bec0c185d903462b5c2298af50cf243f455d86eb1bb61244316862f07aa16a42978ae303b6185a060c21903ba008c039813905920434160807d023603042278455021e3ef409e91d30e9a04040568491079a0c2442485d9049a3a4c0d18ab686132c0456f8af3022e020c7ea82f901aa0c7c0148ae885932b4456482cf00fa046c424868b228e17640808e93156a3364565844b04f3068c8084245909206be2ec81a282730b5432982931aba371c2f7829904f1043e159869d1f9640947e9410d85820acc30e812d091e46e40ec874d0d3a3f2c0948fd3026a126c316862f021e03bc04284cd07fe001c26d876706f20ddc29d4073804625c457c8acf18da01cc583810d089e115457f8add022e19e4041851b07be2afc7ea86eb063e1244578814907a22b9a086c48f0e96) (ReplayFast.packedGroup 6 0x1244160869b1f8e04f47de86e10f4604b4009921f030e0d1c1e987290a262e3437880a717890d1e152884704de2e745cc8aab173e1fec3788b70830f124424787a303d210ac21290cf217e1c741db8c2a82d3002405083dd068e020c17e816906ea0dc418781f70b02061a1a3c00900260b8c1ee921f055a0d1c0dec32d072a1bc41dc82c1025a004c4b289c9131e433c0de899e87730b04096801307720e9c24883d312d227844ef89a30c3e06f6053820704d21b8435b81bd19550e9e3aa86e5074d0ee64cd899313160ec61e9839f8dd61242196c45306590d1e1a38013091e1d5437283950de20e7c1d3c0a7040625821cfc20312bd0e56101896c868f1084191831d06020cb61018964863b080c4b4430187a61a32171c0a107ba004c1c080e50d3a1b843a6849104220b8c18083d314ba289c37880a7146d0c065158a73014e1bc451d42e383d2298c513823184de0e7a072cfbf23be039c04880d500f201fc091802b042a0fbc0728289052244aa057c48f0e9a1a740098839154a2a442e89211059600cc87381d9015e08c213dc453158504c604183db05fa0dc431183eb090e44ec0b4831f01ee04c413d42c984de1a120f5c2a503d5091639b83b883d713b4215867483032ac42498aa682d3020c17e83db22760dc418f80fa810f1a741d8407d944e114c517402182da34ec06a40098026008421b800900fa26d4564808717de10e434e874d05f22fe2043cac900260f740438b2f02d22f8c0418bf9208a1aa434e83fa82d32fe40b2c2cb016e0f4c353408787ba2df40438c0317f205945f1808301aa02442e8869b0d3a3f1c3d1874d09221ca432b8c0882cb195c604832b17f21bc41e982c90921021e05083dd0842114c5f1851b08ce0d1c0418341060207ac17f836f0bee17b42eb83d880fb0024010843700261154227816900fa091434d869d0e9a12441718fc705de0f3400987d502ee020c8c28bff0a3619547ea8087068212cc0bd816503010bbe82282f91655021e009817705561e8c7e38209010e131460042e38e9a12440ee801302ee0aac8c280870ae6194c06091ab1819021e00981770f463f1c1048ac7010e3002104c2f90e522fda0bbcb7905f22dea03ec01307ba01f40bb82ab22c6461434d869d0e9a12447e3820908ae2cd2104c7a31f8e0e1417182cb208a04ec09e8ac707ae01540d282390e2e3004348820885c7153c594851b0472195459b91030b1d05de0998b7b208a006c08d8b8504722e0a03ec07d22c6461434d869d1f8e1e8c3a6849108ce2ffc60686570e52305203ec3dd16ee2dfc041851b08ce195c2a580d517062e141d3807d2206164a0b4c009089e11540108437002626344b189af136e146c04183df1faa0d0418e831f02ca26cc0aa816d07a226c4171897922d205dc05b816913390b8e233865701aa26ec4de83a7217a164c3ca855f226100260108013091e1d3434e8fcb00122df44da8ac9055610e412f815505c618bc78e854f180d00260108437091e1d3434e8013001209144d883bd004200240098437091e1d3434e824513623f2c3e4874b0f463f1c06087d1059e10748a390d709a61a2c08080550bb213bc30f87c70e9a1c243a5812d13660ddc1e880b10ac2437c38e89b707ce0f9422582ef20220e5404183df065900260108437091e1d3434e80130806458c55292030122004c1ee825f00422a94247874d0d3a035400480830e7e0f4c5bd4403891e1d347e5874b1f8e004c4c690bd1376119c20144378026252c5128a4d0ec6461434e8a530e9a195491b8a4f0922123c1e68455148e020c28d8fd50682460418e831f02ca425c0c043bd92f21e1c4d94245887210fa0d4cfc70f46180c8a34087859e10740439146804300840d48203048a0ef40d984371532006c575443783660a940ee807315761026160820a877b10241de8afb153210dc571878715d510de11c8aeb15f21066397904488130ef457d82d9018206d457c873709220f340ed43bd854a458c34e86e1102d09160098aad077a2acc122813307e3006c555424580262ab41de8ab305820fcc22a8aa70106146c1f8801315662ac403e824487e70a94009848f0e961bac8b58aa2877b004c1de8aa907e604cc3c38aaa87e7004c20c831908aa0f7c55343bd80260f7455583190266411408d823915610c6616c81b503b5087e1608bd3041709bc1254073854a029c03986de83b715cc1a386530546135432441bb854a081c0ed4135854a0b0409680130fae076424781010e961d3434e8fd3026a039c10d821f0376049c36a8d3b1a7906a600983190406257c4b382a112d20be43aa86e5102d069e009895f05420b041378188810f1e8c02a812d0c3e18fc31e83bd09de021c36a820904ce082c2f34087834e06a404343bf83fe04ca18cc0130406257c15083190dbe205a18cc2c11f8e1e8c09e8319086e257218cc96b0632124491b896d0cae25cc8a089688633004c4af874d1f9642f42338970841304b430f82670daa0824088402180420e041df849f07e6458c8c2844f0d3a1b8405382030632282c50389fb0caa1e2a1f9c013145a27e45148455028a289c51980830a360fc61ef865506820fc40ae43bf877e1024876916287470be44a8402187460f741df83f3094600842638a0514e212441e98a5b09ae07fc50c44d78ae6)) (q (ReplayFast.packedGroup 6 0x2fec3788bb304ce1a6c3ca85bc82af084490f847f070a006c0ab8b3516520f4c04b8491166213443a641bb966e2fac0b28c00831729545098211148e292c09ac2cd0fc500760058009003a021c09a8ad1158e055e167847f243e08445678ac307a612443538caf0e9a0f0426483e121ed053e7e387a30e5104d615783dd08fe0e1490f82110042024c0828be117fe025c5fd84d10f4e1aa407a40978c3e114c04b41058422487c1ee83d317d204145d78e670ac61e9c3548728820b45ac106409397d60f4c6004021802612443a6869d240602440e08020810f004c005898d0012084432383ba803b0024005894b149627f40098a2507ba487c1088a53148e0f4c248874d0d3a3f2c90184b501220082005c009020a002c00e81570126021c0a7818b03fe1e1c15282c108f211c409a8ab9010609a4342414f826606ec0a782f9152d053e3aa87370dca2a7c053814f151d06ee0a28c9b0d3a1d3417c847916ad021e0dd81bd15c205948228ad30d52020c1ef8086837b07fc0ddc2c1025a04cc54a847908e22d340dd8b1a8127055c00e800b020a002432280930f0e16e2049c0130126257424885250eaa261c372814f0f99055e00e800b020a00240ab81bd039b004c0e481ff13f2280c17c87550dca029c23889fa839327dc1398a16837b0414005812e82af250c4a7894501b60e8a017d1c303ce479a00ec00b020a0024009802f01060f7c28d8019055a46f40ab801d031606f41008203152d06f63c382f90e6e1aca00ec01d0f0e0f444c49223130d055e3ed80c50592055a0d3d0450e522d3a0c5c01302661e1c22e4157802604cc0ff8aa8803b16e44bf40198902006432a92150cee3f543b881cd0a9214f42449009050a00740ab412f825e2852017c00b020a00bc0d381c9031606f40f281ff0f0e2b5439d8af083cb1f6c1d783b6837b004c09981ff07e20ee20c5c7db030606f4122818b03fe0eba0dec01303ca06f455441c985c6072450081ed93ee28341478a02834f0d1c062839506020f5424891c323ce1d340f38fcb0f9d00be0058105005e00220c1cb391842006c60b40c58a6625f201ac1330036264a017c0190caa19dc2ec87fd210603140c181a709220f3401782f907aa00c2017c6550ffa00642cb8035005e09a45de41a78e961d543d186e5217e029c4034183802604cc0f282fd07722e2416f8b86818b0b8c40281ed019e05242298a368017002400580ab85b206d4040408d87aa2e22040c5730612194c23584610c92145487f85908017060c00481050026069c15681a707be020c06a910d0122146c7ea83410016031418180ab01024024046831906e2477c34d8fc71f7a040435f84110826372c2f5862708790dc61b8837d074e0c7617c831c874f1d2c10183a722d625ca1bec20312cd0c660098319068e477c34e86e106f90d1e4a1894f12a209dc4ac43198632251a0d3c3df0106035488681a6865b28a417c8a2a834f0f7c0418fd50caa19dc3b081988307041400483f5068e069c0b4818304060914196849105f20f5456a432d854a1d54372837c848b2b84569824515cd062e624824518b1060e15282c1025a004c0c58aa9154e2acc555883315620f5430f83f306ee0be40c1800d0706470c8f384530e3a1bac7e3868f0c5e02d42cf87231f79062e009818b037a051464d87e721d506f65ca8b97170e1fec2298b6f0de22e420c5c2a50026123c0c5874b0e9a1bac34e916b19362dba0d3c009020a0d1c160801302d20ab41b881bd0e961d343aa82031f8e1e8c7e586e5034e25cc4b88fbd027a435c85f862d0c5e029c19680550b6216b400841bd837a123a1b8c01312be26444c9827713310d1e009838102d20c640e48a01141a280c50585d305f107260e4822f14ae0514530422f87aa08ba0e4c4910e9a1d5437281c8863327e4514814514650bd652b822f87a629920e4c69d23be3efc0958c9b05ea29ba0c0c9f9193628a20b4c4810032195490a85c7039219dc25681cd04fe0a0c20a83ed1ded0416004801307ba04140e782ad02d208440c0418980260efc4af4181a37a0f740e78189030204d6009844508e204d4117824903fe2b6423a8ab684931d1c12484ec845f114c1de8165045d04d616081350fae123c1348737157d060609981e507ba073c009844505fa07fc0c042fd82ca114c5cc41e58266004c8dc81ff03c906260098301088a11c432982fd0312114c4c1816513b50626160848f03121d2c1348fc7134641144bb42fd826618ec4c980b71d5505a61ee8319020904c604182fd02620c3c1b84105801205a41a3810504220eb21dcc1ff15650eb63ed847f0026487c1dc83af003620741d683d903fe2bb45788c1b0b790f6622981eb04de2e221d7c13300e60ebc1ebc3d7167e1bc458c43d782660ef43788b1d048a2c921dec13316a609145b243af82660ef45498b43026a460c10690bf1f8e0eba1dec13308a607a409a8737153d0ee61db83b902ca10321dcc1ff15bd0ede0998b6d16b209145a24105868e05a400483dd0422487c082830192ca07fc4bd4105872a004c15687db0602041437883b1003616e21d8c977076225fa180c4530742114c210897f130e0c0490b829e872b26244f0816513950d1e0b491c483db07b450d42e380260efc4fc416980120b8c0b4821107ba0284072869d0e9a) (ReplayFast.packedGroup 6 0x5a40c787c4845f25f44eb89cf139a19744df4035928e00d44cd421f8dd6268210ac44f0a2d07b615591b283cf0b4486d41778a2a05da0f2c3dd0c7107861cc825e814b029430341df896e19c20e7c655073507360998b12838306dc00440518432014202cc21900b106f6161829e83770afc1d0418b858a077a0c0c2b9231d05de2c0855882d3260422a897a82af3d3c7af84071d7500565d18ba7175a00545ba413da1be1d2a08dc083020b146c1a040db87aa0bb422a908b0e121c9c22d40c19832310437883d3073e2f1a04bc1691739024e5d1821f16bd021e53683d114ed014e117903b1b46122a025c5210ad21af43bb401d85fe09ac1b7401387a61bd2004c009003a021c025815700a6194c06d847105aa15cc14980810bde06d469f4009803a021c025815700a60fd40958009015a004c0de861f059e10747d886a721ce1aa47e386af0d621f5434e874b0f5a0cac18d817721ae48441da80e908be108c2cf86d70e6a1162029c04b003a021c00480ad002610dc221869b0d3a1a947e3874d0f42107409e8491037a0b2c029846d03820f44333405385de2cb2025c1bb003a0f7408d80530126194c0608211088a2b1c0258ac28127002c029c013003a021c0dd811b243e0ab404b80130012007404381bb0236487c156847f07ba02b405e80bf01f6014c167841d0d4e1aa434e87bf01220fe4183802b07de1324567810517fd014e23f8c1500a6024c0c0849100421d3470082da8303024c3dd8bba823706ec00e808702560024056801303020ab40e6811b03162b246038bf9165e18741659045034a3f1c357917f04f90736009801d010e002405682ad039a002c0e441cd8256004c30f82cf083a439c3548fc70d3a3f2c3df81cd22c62b24603917f224618ba0e6cb7d021e2e0a0e4cc15181246145c24181815a004c2338239030204f4354869d0eb202bc00d875b06c906ee00e8087002628944fe8a4b086e0aac1ee921f14a6014c52383d309221d3434e8fcb240618bc25a80910a5e13020c5d163230a1a6c59a8fc71b5d046e5be8b830266046c6d74181859e0b2c59b40af8266458c5974087803a252c4b18009015a021c4d880af030226cc1e887870d4e25e416386e7133906064dd8277038102be00e89bd003a252c16780871362002405689b307a21a9a043c01d015e26f44a589b3010e26bc0b2800b12f1021e00e89b30026258c05789bd047226ec1ee898d0552252c0058979208a1aa47e58086815f00744a58009015a107435787ad059e004c4c68963055226cc7a48979015e191c35340af883a1aa47e583dd08ce26ec043d0bd05f5007600e8009010e02bc0c0418983c21ada0c0c0ad2386004c1018181058204f47e386df04de41520c0caa907a22aaa057c0ad058204f47e386df20aa02bc097c26f0a5502be05682c1027a1aa434e8fbf01ce46e47e386df20aa477c04891c3040609bc0098aab07a62a9c3358aad021e119c5584087803a02bc043812f05c628040f68181141646140e68a0483031e0423c89fb0e0e2812097c01d015e021c09781ff0391021e0c082031402280c17c87550dca029c04390cb13f5060600981811ffa0cb2057d1bd003a002c009820313f2280c04386e10dc61a743958fbf23be458c24880e7012228141e9866b13fd021e5068013046227e2010c1150429007600e8009070202b4160813d1f8e1d2c18e837c803b0024056801307020b0409e86a91f8e3f2c36f801d0016062410080a70f9a0ff423890bd1301007605682c1027a3f1c36f80130406257c4b982a1003309bc031400b8ca60f742b982930bd21552004c01d0032002c0048021015e021c06d41698f0e04ca06dc01308f211c40e080db0c3a05a40a28787152105a60968b7916562ec41659045040e0bcc35440db97ea1e1c59a40af8042007400c800b00120e140438211088a0304565827b015d030600983dd039e0ab409683f5042211c432984450156187406080db165a2ecc5fd82cb034a04c6103912519b1036e096804b16522ebc1659045040e4672025c16507a6012c59840c1802604cc5bb82fd04c502ae5ff8b3502ca2fa2043c00901560062010c01d0032002c0048013131a258c4d982a9004226c43c3827712f203044dd402193660f740e789bb015625e40b29045135e129c354401d8016252c4fe80190012292c01080db07ba073c52980530039008652589fd0ae603040fb8a53028a29241ee8131003b00841e98a468033002c00e8019037a036c043816903162cb45f6881d0fa5062e00d8273165505a64bc89b105be26ca06dc9fd1426292452580db05f100660c5800b003a06f4167861f037604b40048019038205a441c8ac5159e0be41e88377001a1d343538477195e1c747e3869d1f9602d4277914701c210020e0c50f17d905a616781c109221a9c657874b0e9a05a41e0869d1f961fd464d84610b7a2fd20e0c3cd029e1f5434d847c82d31d2c8b58388803305a404183df003106f62e68bf704e230020ddc18b003a002c0048963136226f44d982cf0c3e04b417c83d106ee09dc3a584770e3a26ec7e39147086219dc4db418b803a002c4a5815793fa292464d869d0e9a0be452540879522006c563401d810e0024005801d0316004c90f82ad012f084490f847f070a06ec0ab8b2d158e2ffc5f081a5012e)))) (q (q (q (ReplayFast.packedGroup 6 0x202424892230e9a03140b280bf0ed1013e0438a8b14ee29b424891e70e9a157c38485930a5e4282013c019001220240dd84910e9a1d5434e8fcb0dca3efc027802722b641dc15a8059146a28a451683ff21ee0ddc5154059a30a05941618a80804f002400c81bb09221d343aa86e5009e1a748ef8091091a29dc5368a61004e29fc738852f031d013e00c869d1f7e039c7e5800909d6009c8c99077204233aa013c019001212344048a8b046228ca012cbfb089e2fe2009c009004a194c0098553009e0f7470b815d03c2139c76840138012009432980190026139c115805100b2009c029c0df2231009e0e7812b040229245298a4b148e293430e8377027a014a009c0250ca6009c00980830a36018c3604013804a009c00481cf0ca605345298a4b144a291c0098a4d088a293c22983151f364134808832109f6067a0a6c009039e00640d48755029a1b94519800f144506a60dd8490829b1d5437280a71422290c15f8164804f00240e78653003211c441585f31b66077c235856b0f1216a401380df8106041410280de804f06ec0e184910e9a3f2c83b8a33028629fa012c009004a0ad40138fb7052206c48d281e50106146c36082411b19009e0048f6300b2006401380fd89d603f42e7807d81061b0435f80711b95009e1008a4914a60fdc52a402580120e64012807d004e05345098a4914aa1364525414d86962cdc1628bba804f006400492090352020c0829155029a0a94013826f09220b5c26f8086835300640de814d826628ac0a68a34826b0f4c0f483d51885009e15287550dca009a03ec0090caa1cf42a8815d00fa291c5098a5514961ae4526407d8caa00242a8815d00fa04cc5158a35026a289a03ec0090e7a19542a8815d003206ec0d4402580fa00942da86f1148e284c52a8a4b03e2293a012c5b5004907662098126804b006437881bb004a06f60dd87db09221d2c0b287a3143e2a2c7a48a7680fb006400486550e7a15440ae86f1037600940d48a4714262954525865d149900960998a2b146a01f401241bb85ea0f541e88a5883531f6c152812b09221d2c3a687550d3a1b947df916305ae2864540821b04c506061608180817f0f7c05ec2d1035a020c01080bd01aa07cc0b7809e817b02fc05e808301f600843f7830521de106c1ba811d21ea182c34b418184de1ad20b2c2ab0e9a33dc3aa4097812e2e520a6c28f145103266118b3d0f0e3062062ca8b1be228d2033c3c1016a02c438e84690862167c1f440238be21124112401980120064011894b1366194c40489790f0e05944d882e1135d008e00c80091012006401183df0106194c28d8fd50966018e0bd819e804700640048809003200240e7820112fe25ec1e9822e8033002400c89b3137a252c00d82cf12f2008c04183df020a0bac01a8169136100d61e882f9006a1a9a011c019137a252c4d9801b12f20b3c004864709221a9c23b8caf0e9602b42ec855f1f8e1e8c70681f7228e05348088101089626da00cc02307be020c004801913c2256c08282eb00c6019c0b489d680cf0f4417c91c3006b1d3405687090dee035200cc00900c605a400c8063006a008c1ef80830012019c7ea851b018a26441d48772818b146c041810507be3f5400480c501920f4417c92230e9627b40a3ce0d0cf503260d6899313b60ad466083ab22150066004821907320a84031803500460f7c00480670a36051c06489d52446053c36f8018828f0a844ef80cf134609a43e1821e819f0a8420440c987a20be4911874b0dd638344d540c58842399c067830f035240c43a582d105f2268a031c5b5004500d601183df00122544033851b12b206f491183d1129e154c054835b12a6113c1cc8e7100a1008e031803500460e5201ac009018a051c01a8169018a051c01a80090192019c0c040c9818a051c01a806305821fa424891c323ce11dc3a580ad0abe17647e381f71f7a404408080c9054e019c22589ec81930324004403580a200d20a3c0c500c6002421081470aa602a41ee81e5204e11fc23981bb019e39c431d41bb873a00d20a3c06303760022062c00904320e640ec82a100c600240a380c5137e27341e980c8828f076415080630012051c3f480c98922470c8f3874b0dd602b42af8e0d03ee03244d3414783b20a840318245028e0f54378802f0761076610c806300120e640ddc1bb018a26fc22980ce837706ec067845303521a644e040cf9cce187c160812d019e439c0ec848f20fe10c43a58bc11c1a0f044d141bb8c3e0b04096824508a6033c0ec81bb08620bdc4bf406380ca00244a6895112b6019c1e9813512b212444a282a70eaa1b94031826f04da097a131c2cd0c3e19ca12fc9490086251a122c97b138225343c389be847313ac023422f8266261c4a2826f092240f437c40db87aa115481d82ed01b61d3489383ff0df9087e15385e4831f0f5481d82ed072506064c889b10fb227344df894f07520f4c10f849082d3154c02781e1015239c2011c00900ce26f44fa89cb13c2256c1e984910eaa1b9437c802304de0ea44cd40678012154432a815d0012154415c86550c6616ec801846108c640e42e287491ec612340c081b1029614442cc8591079a157c27f822f02d2063c166863f0f561eb4336872b09161124033848313860c5c4f1418f840226f20b4c9791312) (ReplayFast.packedGroup 6 0x4c0e08019001e00541c28009006e001c1e680a2800f0b04152812b238612443a5874d1f8e1a747de91df1f7e00cc0428c7f0cfa001c094861d10f2411448b40158012202400a80190012007c013802f0063194c029402f806200bc0468051032e48dc0f480c8805f00bc8c2841901920f54620402f8266461406483d316a1009e329805309ce11c400f8015058200641528031011a11140b281350402092200fc0190922070400a809704021d3434e8fbf0266024c0788b5e802b073c004400f801200bc0b48009005e06b4013800f010604140318009005e003c041801300320b0435a80550922009c1e686c1051a0414769848d090a146c00a81a302b2141403891a10d7e14bc00f81210b2607541949008802b09bc5ca83d11739003e0178027002601140048019010e0f3400a80a50752330400790fd022e0a1c3f781f70f0640440188de30d523ef4080844b081e18342c940318fce307c1e98c46801f0a9403981971bc604d43d386a90dc200c400783d10e522f32039c7e7186e02f462c86eb091d0056043804503ba006404680150de202a42478073230a02fc0e283d318bd02fe37882a50cf6003406040738d8a01cc05e4015810e02340228019002a123c09a8c37038a461413781eb185902f63f38bca802b077400c81c101260052043c0450012077400c81c123861244056874b0e9a1d547e3869d0dca3ef48ef8fbf20aa040406c809101ce021c06a807900fe0c2c04980a9056a0ea46608e71064a08ec2df8287052a07dc28888130a0e01ec61b8fad1ef23e347728fa68153070400c81dd01261d3434e874b00121d3c0a3801481271d3434e8fbf0e963f1c7de8fcb05820a940b29077015210141bc40158e9a1a743a581dd00320a94004874f002a06cc3758092810f034c04340a9858205940864087803212443a6869d1f7e039c3a58fc71af23ef200acbad1c1a0052022c48d001100be0138013001200bc02283cd010e023e04180a90aa6146c36080d50b2601b43b0842100a20e62043c013004e00bc02cc1e50011011600c800909221d2c3a68fc70d3a3ef47df810101ce1afc0f2402f808a020c017851b00de38da022c019005e1084022805100b2023410083d700e60eda02cc01909221d54372812f20a901160048059079a011202cc0190922016402ac74b0e9a020c7e3869d1f7a20dc7df402f805e0f343148009005e0f340228019018a14aa022c2b90caa3d8c2a884c305d217142cc9081008a14443bf402f803200248e184910e961d347e3869d1f7a477c7df810100aa021407380d900661afc02c8087026600bc8228c6318d203cc1b68b9e810f03c439b81bf16bd016600c84910e9a1a748ef80911f7e002415c86551ec6154417485c502fe075c2dd81b1029614442cc859101a6157c28091e706621a02013c009010e009c32f8398804f01640438013011e0f340048027010602f404ec51b0ee61b02013c3ab011e0f3404e8019054a0234378826f108e1b7c370867b004e1f9c62c4059810e108400480510732004c04380bf010601641e68546817f01641e6809d0842014400c82a5011a09bc42386df0dc23f1c3d18027017d0276160801900120ae481c85a50ebe155c2a280e701ee020c2f58fbf1d621a6c04f8fc70cfd01662488059012d021e0098489010e00240548297013a0f340438009014711fc05485530732409c239839c813b0024054838505820064152812b0382470c24880ad0e961d347e3869d1f7a477c7df8101010a039c019809d024e1afc33e868300f201fc0698065000e1dbc05183f9094a126409483ef04b614ec6f040878026036c047808701bf020c28d871b0d81021e043801909d6037c137808d811a2e3c1e98b86811b0f4404640df85820a94095884709da46fc36f86e10dc6009c39587e7030e314a047c009035a00648e18491015a1d2c3a68fc70d3a3ef48ef8fbf0202024407381270d7e01fc06980df011e039206fc47308ca196c8f640db802614ac0438097003203140418180818b0864062848f026a060c1e88c2507b230aa062c2c10e9605947e387a3017f1f9c0d38c46812f0064248874b0e9a1d547e3869d0dca3ef47df90550202039c35f84eb004e09bc04b40878e7a002202cc009057240e42ad85c700321d2c3a68fc70d3a3ef47df810101ce106c09386bf09f1015e1bb8019025600240c78feb01b5009e004869d1f96464c0278fbe802700240098019091a05a40138a4b14a629241bb83d100ae020c082851b0d820f7c1758313022614bc2c9855f078a1c3c00640578012004c0b48027149629241e883771012295430f848d14a600640958a4700ae293437a818f01b637b451240578012004c0b48027149212345298a4b003213ac51282f90e9a1a747e591932422013e83b902119dd009e00c80090026202424681ad004e020c082851b07be0bac02780571da6464c3a6849100b246141968063856a3304885405994ce0f445384057803200240098809091a009c28d83df01060414175804f00b2015c031800d07a21e8c53c8a2b217e176439c40638032002451482b50752456c2748a3880af0fd419580190012202405f876902ca460c247806314ca28ec02b822680c71da41e8880d14de28e431f863d02921b2c2f085dd0ac211642d8854280b3146c00c8009091a)) (q (ReplayFast.packedGroup 6 0x23a007c003001e00d46358a7d006e00c45e8403780060a9c30e820700320e345ae880915ed00c60018c5b070a432c0188b5d015230ba01ac0032352000c86a80371506318457e8809006900de00185b301e20f8c01580372296458c5e786a50fb900de0018a751482140c3ee400f8006003c5418c6118a231ac0058035a2c60a745b1400f8006003c626800b07322d740ff8af6801f000c32980f10b6600d4535800f006e2f2201ac00b073200ac0018703005f2c8c0ff8abc8057194c01b4021800601340178035000600840268659005600be0018021009a00bc4f88c7d000601345d48003009a31dc63883e30c3e04ac632877b076500be01080030c3a46a40178bab13e631e46338c7306ee02ba017c00320d246a402f8069005e460c8c290bf18d608042f1805901462f42017c0030c3a2a0c53a802f14f901a6001861d13d6277401789e480bf000c8d482a70c3a225c4cb8ba5173628c45d0837707c6437c26d869b0f2a1e9c35487112202324c7ff90bf19c20c9c07580b5080100be1bb882f21790086001804d004200bc01acc55000601341cc8203160500be00180210056315c1cc83c88057000c1539069005e017c1ee839903c200ac1018afc8057000c0a4802b157a08044d4804b148100ae001808b00d2000c834802b0096028c54e402b9836207401584b50069022e001836880bf000c6288c4514d6052400d826f1792092c5a5402f8006265c5d28b93173628c41cc801b00962aba010c003009a022c8348021175231f4001804d150e31dc137819517b2000c152820104962da2015c2a50256056440e862120ee440436f821d04c50086001861d20d20a940958021229a00ac5d58c791512319c5ed855d06ee080c103810b19b2014468f86a90d5a1aac07480ed0d3a1b0c382866d0da2324c211842d04a602540b3817d02d608a429185a9078a00bc1e680351c5900ae30e82a50256051405e91831e56063416b9139007e1aec85f8095043a1b7c27782010a6a14c42d686d5106a13ca010c00320d200845d58c791512319c0018203160a09bc1bb861d054a04ac20c8f2b05ae00fc2768b6b01220e4436f852f03aa017c38e84251e9d0086001802120d20a9404f8201005601645b1402b800641a48c190bf0bb218fc2af814505a2079c8d784f7061e00ac03f80a314ea2824360900d04de297c06583cf0171028e152820a80b3000c8c190bf0c7e13bc30e82a5025628745aa887304de158479582d70d7613b404a86e101fe042402c409f8006051401083f5174a28c45cd8aaf0706028c4389077039a14bc2d482d122d640c434d816f2202027c07381d500be106a05ec003174a28c47338b728173000c5418a7514be0c547aa820106462872045c003009a265c4f589f113e605244ab89a9019e261405189dc8097187c095820d028a3f1c3d19147083a212486b85df08621c7404583c1009502be86f87ea8147187409683771e921e9c3d587ad0e0a19b435780a281570f0438e40a9a08a0ddc18a83cf016e405a051c3610ace02dc217409780062abc58190bd15ed024e09f8221012614241a28f8281270d448f1408f83f62822046c003159a05545c040878006461a042c003166606e452840738bda0d7a038c2d102de42bc86240698406282202ac003021601545fe40678006319a031c29b04c9016e0b0814b0a2a164a02cc69d05564844094849c80af16fc3c24055825a12c2028c12d026100be155821902a64554918802e809f186430d84e504e901162f88618804708942b58741090e146c28a805b004500de6d9856b03be17cc16990cb0966098428a81e2806b031c05c402fa2a64842013c1610b2a1664012c56b0db5007e0cd8e4880333364085812d054209a4103818a802b0f7c28d80830d8206641ba882706221d82009c3df0a360664413801e801f12848a88cd8801b17bc889400981d2019a003c6df101d000e004800f02d2000c004800f000e004c00c8809004e020c1ef81050d82005476991930f4e1aa43a68491091e08240128c0117da0c7c345800d1c1a08ca013c00f001212344048003035a001c00980190faa12443a6802722b609fc15a837f0391009e00387d5001e00242468809000606b40098c07182a2fd45ff8be90c3e0dfc13f805680070024001835b004e000c0418009001e001c00c880907be041428d86c105d60c4c0178bf7180200341e883770e1e044c03483c4804f000c00ac0830012003c0038013101212341ef8105182a2fd45ff82eb059e00d2001c009001e05a4004800700321f54248874d0d3a3f2c00a80130032001c3ea84910e9a1a743a584eb0012003c3d18fc7035a20242468c151706462c706868b228e484413f91cd2022040407381d30005003e01b800f001201141ed8026808b00dc02c800e806f0024007803387ba028a017c013059e00640d185d920e2212408087a7099e1afa007c5b5001d007e377856f04ea1ec200ad193009e4402007c0070026006400487d509221d2c3a68fc70d3a1c9c00780af208a2fb45f08bf908aa0bb40a18b7b056a01441f18cd9042a102c2938bb2801f004c00c80070faa12443a68fcb0d3a002439e80ab056641dc3179101192616a429780e701221d92003c009001e20240e080190026003c00a8385001200dc00383cd003e009e04781e4803f) (ReplayFast.packedGroup 6 0x2e0ac8037009a02540058189045603ac02a87fb006605ae6f186e10d3d002e0ac816b0d523f2c0058051840200d2005c04d012a399c02a800b101201443a28032806f00dc0ac826f001e0b040268095054e0b5c36f86e10d3a3f2c85e81a70ed60fac02a80eb0eba321a0b5ccd902b1000e00181d30432003c11980bc825702a40e98f49011503b6825872080db01b43b04087845200ba023c2a70562041201cc04d0072194c017806901da00bc0d9826d013e0714152877d0cea13b428f816b0bb21fc201cc04d0366021c09580db005e09b40e2817d02420ad40b481c90c02014c0238039032e02540e383cf1e9e02447a684511ce219940b585410b121e920bec203005d04ae01780ed8402073a043c04d048205ac0e281b30262081c0178087039603b40b38203024206ac413812b02fa07840cb417d82fa07b20f0c4bf09721ed20d5c1ad019603441c3872103e504ae41382870f0503b60d98131010e027c872806903ba081c15082bd01da176409582530202112c34a851e825706cc098809f057a1b3c369869d0d5e458c670813b032e02b4080869708961a540fb8fbf0ada15c407384291f9903b606d8069049204ac098820705420af40f082550d9e1b4c368869d0d6e1abc3d48ce10276190405a80b10206158410181ab092e03b47df41cb805e073c0e581ff0241072e0e7813103660e6406d81c906ee09140348567013e411405b81cb0d5a0f341e7866d012a17541e54245838a00bc3b580230be2065c2558610848301340178421001d08ce343841f0bf209e20a8c151048208cc1228e5284c307bc8164135826204f407281450269097e8158ee684b71f6c05782cd011d095e28885150031092630f861d00d105de874861702ee1852122c241066e397a0bac38b02e909060a88233069a0cd472a423386a20d3c19c415182a247241a9833d1f1d08c61618ed6845f01340904229828604140a280f280730bac026811b007202541768196844f0a640bb422584060482110c1ff039d084e2f485bf1aba084c309827f0c99087e33c9168843b08040e9421b8406044a001c0031ae9085600184ca809b000c026420b800620ea104c003229907ee001906883e3000c8d441eb8006466a0f4c00317a9078e001885283c3000c49b41df80062a720e9c0031439073e0018b688393000c62a41c5800627c20e1c003188907060018b22837f000c4d441bd80062dca0ddc003179106e60018bc2836f000c5db41b380062f620d4c00317b5069e0018c2e834b000c5e841a3800630120ccc00316b9065e0018c70832b000c639418f80062bf20c5c00318c106260018c34830f000c5414183800627aa0c0c00318a105fe0018c0a82d7000c63b4165800631e20aec003103d05660018a5e82ab000c4ab4153800629aa0a6c003148105260018a30828f000c528414380062fca09fc00317cd04f60018aae826b000c5c9413380062e02098c003175104be0018baa8253000c55e412180062c0a089c003141104360018aee8213000c572410580062b3207fc00315ed03de001896e81e7000c4dc40f1800627ca075c003138d03a600189d281cb000c4cb40db80063192067c0031221032600189dc818f000c62d40c580062f3a060c00317f902fe0018b4a817b000c4c240b980062d52057c003166502a60018a748147000c5cd409f80062a1a04ac0031875023e0018c128117000c54440898006315a034c00318f9017e0018b6a80b3000c5824055800630f2028c003183900de0018b8a806b000c5a0403380062b6a018c287053207e2017c0031821006631286270295004e001800f14a20134608861d170226e41558c0b16660b2c00a8013159a06940158051176d004e0018b33181629445fe802b176e000c05b804d1822194c1cc8bf306ee01541f18c05002620645f34015810a003e001804d0042003c5d48c7713e22a1c00c801518c9006600182c10ca601345d4808717b2095c103810b19b2176435582930da23b841294015800611c48658c710f362da2007c00323521874010800f132e000c5188ba50ca62e6c00a847116e63364354869d003220240098033006100660018aaf1936006200ac00317362e943298ba1005e2abc4048399002a00c60e68b9301522e2a017c00307c600bc5b98cd90d620ecc00ccb9300160062017d0cb003307fc0e6400f8006008432991a90c3a003c4f58957005e279423889a9000600642ae864b130900be00183e30b66194c30e89dd005e274c1bb90df09b61e543888367191e14bc4b7815d1012132c4e383c7130900be001800b073226140ff896e801f000c010800f08e2350c32991a9054e18740178a8318c22f54103803118a20ddc1018afd1012004c5b18c35208a0f3c3548189039500c6001800b07322d8c0ff8afc805f000c010800f08e2350c32982a70c3a00bc0188035036e2024009803704d2081c085801919b2014468f8b4116aa1ab435580e901da0f3c1bb866d0da232cc18b82530112148c0b5403780062f3c59180a9178500d60018653054e187401a8207003215741c685d905262a7201ac00304062af2018c003040628244048280805f000c23882a70c3a00c40178bc9040e00641c68b4b10122b92017c003054e18740058399005e081c00c838d153900be001802e8063000c535800b0732))) (q (q (ReplayFast.packedGroup 6 0x204002400d81a2032c00b800d004e15cc0e340178196034401a857f0b1615342a0800d000a42d4237815720ea05cc00b83a501d900d60d58027801a00142738023002500560f581fb028d00361ee83cd01a2034c00680150146009c37d83df0c0208e4719820100ad009e15a83df2022009c10780d90076083c14b858909fa095c3908d890dda056a013c7e107be05cc7808017061a00ea00ac0d101c6034c06583dd07be0052006c0e301a6032c06883dd07be003400ac1ab202202da006c03507ba0f3400a80a300de096c05e841f007200348c29183004d00d607180bd01a603441ee80f1035600541e680a304b60f7c20f8039041200d40798e37203a005c64540f39042075201ac3df006a40840ea85890b1615342a0850b0f6900d61ef803b0b1216343dc81d50092078401a40f181c6034c06580d107ba0f7c80880b700de005205bc3df038e08a42c480b681c7034c068857f0b0a160c07182b50fc239c40eb908103620d8c0cf40e387be0f74068857f03aa40840719011200e14040d58017095e15e2072c1c1018a006c0d440b7a04200ea057c08f0182159c05740a3815e023c060814305ba051a02bc0bf006e066201ac5110b06052c66e847308ca105a013c1cb0329006601c82a70252376c00c8ff121fa16a40f9817680330a9c6ed8e672342063c29c8180801b02f401c82a7000a04bc0a481bd1bb6468429780a3003607343fd813d00ee0244390912f0dbe082437c4005800a00d401283dd07be194c6e3802b001a194c08780190ae606d43244025806a0014013865302b216542cc856f0049009e0158035000a194c0ac804f004e014c02b40278ca6009c2b7855480af0014087800d804607f4006404f803214a40ed4035817a008c015800f036e051c0d1817f229604ca002c0230ca620240098dc7006a03440278d5d0009013e15a865305121c8407282370a82162402740358ca600d413a813700ae1852006c1b7028e068c0bf80c1016e02ba002c7e1052e0ad40068005052a4272072c7e1056a194c145872103a215042c4823505cd038e2c180d3007503668108756819f38f47a581931ea1031e0638f791c9206247b540c7818e06cc0be8f8c818f39440ba8e58807b00f415d80e28173338409540b3834600dc0a14021821e04fa003c00701b604340158067004202f4054820d0f4642fc2ec820d1f8e451c0808e9303fe02e2010c0bd0146003c8c28145018e070c10886f0800f001c1d482010171001e05e802b0152036c033800701464614063847f016602e440e8c1b0b7a0082059c067054a1022003c02b016602a406d806701720b440d683a92316001c05140b38152036c05e82a50056033c03381c3103a306c7df907701ca19d489c84ed00d613bc06c80b3080103962d480e7044612ec05140c98406026a035c06b20a902f605e822f01ee032424a823e819302f405d8155019208bc07b80f1075208f205ec0e501e609bc079800f023e02f40aa82c1019201340e282a710d5047e05d815501e601340e282a709ea047c07840bb827203cc02681c5054e06fc0b387af0dca02ea0b3c0f3009a07141538155046603c4160863f0abe0f7c28d86050b2504e6079804d038a0a9c0df815502ce060c11980f1042a040411f813910921764126844b2022147a09cc7af0dca0554079804d038a0a9c09c423f8192055411980f1047b006c05e4215837e03cc02681c5054e1b340aa4167846603c407980c902aa08bc07b8421192e178c08586690f521eac3d680bd0da219b4357823f015a09b412c816703ee05a406f855f042908ce079822f01ee008c0078495040202f210ac0c901d20ddc04a8215078908be10180f282ef187415e84ed04621be408085d9049e1b7c8a7817683fb15cc026802f028603cc06083771012041477c83cd06f6069a05bc0b703f908ae13f90ac8453199413f900c84273f4c6ce869b0b521e8c8ab8616840f023c2f181b683fb065c1f1810b012a1c6411f40a59bc61aa2000c20f056a0a5c0d680a51ce20b4400081d0826f186c30c81370b2d07ce136812883db01640a28088839706647a480c68393020c08d835d1c6d071e390900c826f168409b40ed851609fc076400b86ae002a0dcc355001506ce1a4800a834f0f3c005419788a2002a0c9c33f0015062619e800a82fb0ccc0054175865e002a013c653004d0066329801882b3194c1094157a1b205d2006c65300190546159849a823f0b3c125401985aa20b2002c0190009011608f91ac8047194c0118044827f02bc0fe8104821f080c10081de81d705b40c98e408127024c1ba800a8137013485580f70226026c09480eb1b0203fc10f820103be432c0c7820103be0b4410782c1045e016470a824b0d361c043ca819b033a440483b8405080e043406f800b062a0d62075c2c101ee08bc02690ab027a003c8c2826f22d2047407f824b0b46016204dc2c1009a08bc136877d0cc60b5c0c785a90dbe1b847e5809b012e13441f584610ca6321c02c409b8d3a44040738d81047a03fc644810f02ad025618a800a80ab16043b0805186e60544005403b8076002a01bc2ed0017002c09f40358a8215ac2ca40338a72326c04d8396801701340328037001606e4075817d031200d4019804300a100d60ac809503fe00d402590cb00a905f600586f10371) (ReplayFast.packedGroup 6 0x5c4168852f005a001406080df2012025400a81a70286058421386ed034604041f181970e3d00567aa8191033606740b68e510bf63e3a003c01102e205bc00382d1000a0b940b080a1045a085c07c84bd2012003c02880610b0e1852003c01102e20b4400383a9052a003c10b84bc800f02f486580170a5e00543ca801f03da45ac003401fa19602248b58152802b21c405e4011802217dc2b881e680230b4400f80110a2a15ec19d401185a2007c00a8010803f17b48c64015850e13840bc401185a200142cb81f51fde079c14882830c1244843274007828a044a001c02b011e051c031808480030024000808b002e02f415380030de20474041812701ce146c10940038002002400780df00ca08040e980430435000600b80bd009a002400382a703f6000c6498fd30122039c06a807f010601e409186f1001e0864107800101ae09fc145805d0476075c7db85a90a5e18ac3ca879d07063f1c38583f5208a015c02f80bf029e4282000c0090de2003c1078219002e0a9c05e8fd301ce324c048804d000e07c41688e93000241942ec850700ba0a0c0fc855f00221bb4106809b1b8e00c2008c2a703f601341248fc70f461cb441a8ce1027619040a8816507c6065c04a84348007013400480070d363f1c67080b503f604ec82286a50f42005c153824903e220d43d18243002a017c42490d70c5a4684001859d0aca15841e084cd0022437c254401583f61a6c7e3813b02020054004869b22d6009a00ac0090752003c37885f902361afc6e5816904090026017801f0032005c00480bd002a33847e38036802b002400a80170032007c01780bd006e00d40199145018900de34d8795041a324c43880910a5e082473881f2806b02c405a80bd025a0a9c02682491f8e1e8c41a813b0066451442490d70aca15841e0871d0862167c07081110d260e3c36c843301de16bc6ce403384da06a2017c01f025a006400b8009054e00540268249005e00cc06281a903d213b416b8231227202f421886df015601aa019c005054e13b416b810b0dbe05940c58fc70a3e44e40a78ce1061e0f0c7aa402f8012007c00a8017054e0b5c36f8fc719c202b4370869d0f4613b40808019000a02f4649809101aa020c03c80f500f608ac41480278406016200fc009041601340a6808b02ba02a400c8017002a092410d8169017a07c40a98377054e0b5c11891390d7600fc0c686df0bc217742f18561099a1c7421d83ff01b90066004821d0042007c1cc80bd0412005c0048019025a0a9c00a804d049219d482a80e51bb613b42f086df0dc208040838103106a1a7420080be803f002400b80bd02d6039200cc06700be07fc02c80bd08324114052812e801306dc0a3800902fe042c00a813b001205fc103808f002a44da004c017011e006400280bd018200240a18027005e00cc05981a7206a007c7a640338b821a540e4401f8286001408d80b3034e007a017c1430106010401780b3034e06740c28f7b01863cda017c02f0285009e0d18027036d00be04180410166069c7a64009802e023c00c81a3017a06dc0048027826608242e14009800a045c87e80090042028407c801b0ee6014200dc5150a220bc4143844d00b50026002816903ca00240174019817a030400c865f07320414002814702be02340b6814f041900660608143000a03f400c8125003602740d3401b841203ac8aa80490125006607e814307d6030400d85cb0032118420b802700fe020c186402787d6118420b820922aa009c2208126804f00142e081a701d5006606080050b96009c00c802f034e1bfa017c1c90b81009e03f80830412058c00c81a7220e3cb200dc005028603047e6841b08c201f481081a7003217d4128836a80330fac3798446802f02f4026802f00d200e400b800f023a1bc4041812701ce06bc0984017809a00bc112804d00d200e404f80db0752006c0e7400d8182069c0a1400b821a14e40e140099e0205ec6828050800b002402683dd001a00dc0138005028a02f2002c00d00120f741e68005025200ac00c4005801a041400481df021a001402683dd07be090c05d8113083213ac09a4009800a0fd402683dd001a0f7c1e680170016092401c804700de02ec0f88087006a00ec019814500ee04340f1809909d604d413480a70cea063489c84ed00d6002436f406f8212050c0a9808900de06ea019c0590066019a01dc09f022600cc054403580720314019812880330164084810d02260b740ef4005800a01341ee800d0032002c01b8027021e011c0478105028e02bc330401987ba00341ef83cd00720064060803b020900661e683df001a0f7401c80350032086a01ac0c5006a04a200cc203003101be3fd80e880330f740068039000a04b4026805900de006404b406f808e376a01dc03b028500d60d28035037500de0908221005d009e05f810903fe050a005c3cd07be0f74026800d002e009c37883230016080c037400b8492042407f8113021a063c01b812d06ee065c04a90df0e021e5400581b9012e01d428681a1206a033a01ac037006901be1e681050182050c017803b816600d629c83770db9009e0698027006a16142b8856d056d00d601380cb05a213dc0fb81f902de05c40da80fb024e10a412e8616804f032c168858303ee07e40b884270fe5005e06582d9036a)) (q (ReplayFast.packedGroup 4 0x46bc13082bb023246d2006c01f000a001c1518009002215b42b8800b001a0c8c050816905a20134028807901f2019408a814103de00f412380cd0e29003605080050a36046c6aa801c8017004400f8005000e0a8c004800b00a6020c2e0805500da01c2005c005000e0a8c00480170022157c00f81dd0646003400780150016025401381a702a60224084804b0179002e15380670152002c1a14027800a3d547c98581033a3e3a00ac2a702ca061c0c08661031d003e1d4800e801b00140bf80c1001a02546df80151eaa061479d4011803e001400382a300120b442ca85930022183428d85150a22485c0f3816f045a009c015814b053214b423d802902fe03040068095002900ae0038005054600242c980110b2a18340f3816f05a208b401384f701f2007c28d9217084e097c063800d0053001c00282a30012165400783a90191009e002801b00521c54039401f800a001c15180090bf2011400f8005000e0a8c004878f000a001c15180090ae217e4168841f097a1bc43ba8617042e046c2718030803f164c39985110a2a001400382a3001217e42ca80110bfe42cc1134011800a16543078592800f0014003804f0011001e02682d1000e17e410f84bd0de204746e582170106046c0ec84dc800f001c0bf81472196023c167801102de) (ReplayFast.packedGroup 2 0x7800b000e002400c820f002e003415a8005017a000c42180010f4e1aa405680b8801f001c01191690031003600380208013002400284e70049002600480230017001c0094009800e00648b48012800f002c0028007054600240b480110ada0b44026800d04ae14542c0801b04d6185410b85bf0dda))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28373 : (runProg 6 (evenMask 217) (s28373,get4 s28373 0) p28373).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H4_R1_H1_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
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
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1366 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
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
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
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
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2501 := (m.upC 48 0 [52, 16] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2504 := (m.upC 48 0 [32, 16] (by decide))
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
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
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
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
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
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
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
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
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
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3914 := (m.poolC true [21] [16, 32] 0 1 (by decide))
  have Z3922 := (m.poolC true [25] [16, 32] 0 1 (by decide))
  have Z3923 := (m.poolC true [25] [16, 32] 1 0 (by decide))
  have Z3942 := (m.poolC true [38] [16, 32] 0 1 (by decide))
  have Z3947 := (m.poolC true [41] [16, 32] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4145 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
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
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4197 := (m.poolC true [14, 22] [16] 0 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4217 := (m.poolC true [14, 37] [16] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4233 := (m.poolC true [14, 47] [16] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4317 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4325 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4341 := (m.poolC true [21, 41] [16] 0 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4369 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4377 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4413 := (m.poolC true [22, 61] [16] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4521 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4557 := (m.poolC true [35, 38] [16] 0 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4621 := (m.poolC true [38, 41] [16] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4629 := (m.poolC true [38, 47] [16] 0 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4641 := (m.poolC true [38, 61] [16] 0 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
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
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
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
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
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
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [12, 60] 1 0 (by decide))
  have Z5919 := (m.poolC false [34] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 63] [60] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6113 := (m.poolC false [6, 17] [12] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [60] 0 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6375 := (m.poolC false [17, 43] [60] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6399 := (m.poolC false [17, 63] [60] 0 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6447 := (m.poolC false [18, 63] [60] 0 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6531 := (m.poolC false [27, 63] [60] 0 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [60] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 58] [60] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 63] [60] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6611 := (m.poolC false [39, 53] [60] 0 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6615 := (m.poolC false [39, 54] [60] 0 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6627 := (m.poolC false [39, 63] [60] 0 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6643 := (m.poolC false [43, 57] [60] 0 0 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6671 := (m.poolC false [51, 63] [60] 0 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6707 := (m.poolC false [57, 63] [60] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  intro h8 h20 h24 h46 h47 h60 h64 h72 h76 h80 h84 h92 h103 h108 h120 h124
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u16 := (R u80 Z777 80)
  have u79 := (R u80 (R u76 (R u72 Z808 72) 76) 80)
  have u78 := (R u80 (R u76 (R u72 Z814 72) 76) 80)
  have u96 := (R u80 (R u76 (R u72 Z820 72) 76) 80)
  have u112 := (R u80 (R u76 (R u72 Z821 72) 76) 80)
  have u88 := (R u24 Z1201 24)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have good : Claims4 f s28373 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4206 u79 79),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u24 (R u20 Z1206 20) 24),(R Z5213 u79 79),(R u24 (R u20 Z1206 20) 24),(R u24 (R u20 Z1206 20) 24)⟩,⟨Z2150,(R (R Z5731 u96 96) u103 103),Z2150,Z2150⟩,⟨Z3042,Z6658,Z3042,Z3042⟩⟩,⟨⟨(R u72 Z180 72),(R Z4426 u96 96),(R u72 Z180 72),(R u72 Z180 72)⟩,⟨(R u93 Z1485 93),(R Z5297 u79 79),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2361 109),Z5919,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3375,(R Z7008 u64 64),Z3375,Z3375⟩⟩,⟨⟨Z512,(R Z4602 u112 112),Z512,Z512⟩,⟨Z1751,Z5498,Z1751,Z1751⟩,⟨(R u113 Z2613 113),Z6146,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3652,Z7522,Z3652,Z3652⟩⟩,⟨⟨(R u20 Z992 20),(R Z5108 u78 78),(R u20 Z992 20),(R u20 Z992 20)⟩,⟨(R u109 Z1906 109),(R (R Z5603 u96 96) u112 112),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u120 Z2871 120),(R (R Z6506 u92 92) u108 108),(R u120 Z2871 120),(R u120 Z2871 120)⟩,⟨Z3845,(R Z7747 u64 64),Z3845,Z3845⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z4235 u79 79) u112 112),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1322,(R Z5234 u79 79),Z1322,Z1322⟩,⟨Z2189,Z5760,Z2189,Z2189⟩,⟨(R u109 (R u93 Z3141 93) 109),Z6722,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u72 Z277 72),Z4466,(R u72 Z277 72),(R u72 Z277 72)⟩,⟨(R u29 Z1501 29),Z5430,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u49 Z2499 49),Z6000,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3455,Z7128,Z3455,Z3455⟩⟩,⟨⟨(R u76 Z593 76),(R Z4654 u112 112),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R Z1812 u103 103),Z5526,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u49 Z2693 49),Z6244,(R u49 Z2693 49),(R u49 Z2693 49)⟩,⟨Z3704,(R Z7550 u108 108),Z3704,Z3704⟩⟩,⟨⟨(R u20 Z1009 20),(R Z5129 u78 78),(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨Z1962,(R Z5633 u112 112),Z1962,Z1962⟩,⟨(R u113 Z2921 113),Z6536,(R u113 Z2921 113),(R u113 Z2921 113)⟩,⟨Z3879,(R Z7790 u64 64),Z3879,Z3879⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4332,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1359 u92 92),(R (R Z5253 u79 79) u112 112),(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨Z2233,(R Z5789 u103 103),Z2233,Z2233⟩,⟨(R Z3237 u47 47),(R Z6831 u92 92),(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩,⟨⟨(R (R Z352 u79 79) u103 103),(R Z4525 u96 96),(R (R Z352 u79 79) u103 103),(R (R Z352 u79 79) u103 103)⟩,⟨(R u29 Z1556 29),Z5453,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2516 113),Z6046,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3563,Z7257,Z3563,Z3563⟩⟩,⟨⟨Z830,Z4731,Z830,Z830⟩,⟨Z1829,(R Z5546 u112 112),Z1829,Z1829⟩,⟨(R u120 Z2764 120),Z6380,(R u120 Z2764 120),(R u120 Z2764 120)⟩,⟨Z3737,Z7606,Z3737,Z3737⟩⟩,⟨⟨(R u24 Z1107 24),(R (R Z5149 u78 78) u103 103),(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨Z1993,Z5666,Z1993,Z1993⟩,⟨Z2978,Z6572,Z2978,Z2978⟩,(R Z4134 u78 78)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4374,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1408 u92 92),(R Z5275 u79 79),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u109 Z2313 109),(R (R Z5823 u103 103) u112 112),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3323,(R (R Z6868 u64 64) u108 108),Z3323,Z3323⟩⟩,⟨⟨(R u1 Z421 1),(R Z4559 u103 103),(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5473 u103 103),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2555 113),Z6086,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3615,Z7491,Z3615,Z3615⟩⟩,⟨⟨(R Z932 u84 84),(R Z5090 u78 78),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1850,Z5571,Z1850,Z1850⟩,⟨Z2801,(R Z6424 u108 108),Z2801,Z2801⟩,⟨Z3774,(R (R (R Z7717 u64 64) u92 92) u108 108),Z3774,Z3774⟩⟩,⟨⟨(R u24 Z1152 24),(R (R Z5171 u78 78) u103 103),(R u24 Z1152 24),(R u24 Z1152 24)⟩,⟨Z2083,(R (R Z5709 u96 96) u103 103),Z2083,Z2083⟩,⟨Z3017,Z6611,Z3017,Z3017⟩,(R Z4166 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R Z4215 u79 79),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u29 Z1260 29),(R (R Z5217 u79 79) u112 112),(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨(R Z2157 u46 46),(R Z5737 u96 96),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u124 Z3079 124),(R Z6671 u64 64),(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨(R u1 Z206 1),Z4432,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u93 Z1489 93),(R (R Z5306 u79 79) u112 112),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R (R (R Z2433 u79 79) u103 103) u112 112),Z5966,(R (R (R Z2433 u79 79) u103 103) u112 112),(R (R (R Z2433 u79 79) u103 103) u112 112)⟩,⟨Z3385,Z7039,Z3385,Z3385⟩⟩,⟨⟨Z530,(R Z4621 u103 103),Z530,Z530⟩,⟨Z1759,(R Z5510 u96 96),Z1759,Z1759⟩,⟨(R u113 Z2617 113),Z6154,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3672,(R Z7530 u64 64),Z3672,Z3672⟩⟩,⟨⟨(R u24 (R u20 Z996 20) 24),(R Z5114 u78 78),(R u24 (R u20 Z996 20) 24),(R u24 (R u20 Z996 20) 24)⟩,⟨Z1934,(R Z5609 u103 103),Z1934,Z1934⟩,⟨(R u120 Z2878 120),(R Z6514 u92 92),(R u120 Z2878 120),(R u120 Z2878 120)⟩,⟨Z3854,(R Z7758 u64 64),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4248 u79 79),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1329,(R Z5238 u79 79),Z1329,Z1329⟩,⟨Z2198,(R Z5766 u103 103),Z2198,Z2198⟩,⟨Z3158,(R Z6795 u92 92),Z3158,Z3158⟩⟩,⟨⟨(R u72 Z289 72),Z4506,(R u72 Z289 72),(R u72 Z289 72)⟩,⟨(R u29 Z1505 29),Z5434,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u49 Z2504 49),Z6008,(R u49 Z2504 49),(R u49 Z2504 49)⟩,⟨Z3462,(R Z7145 u108 108),Z3462,Z3462⟩⟩,⟨⟨Z618,Z4667,Z618,Z618⟩,⟨(R Z1817 u103 103),(R Z5532 u96 96),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2714 113),Z6274,(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3710,Z7559,Z3710,Z3710⟩⟩,⟨⟨(R u29 Z1051 29),(R (R Z5133 u78 78) u112 112),(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z1971,(R Z5645 u112 112),Z1971,Z1971⟩,⟨Z2946,(R Z6544 u108 108),Z2946,Z2946⟩,⟨Z3883,(R Z7799 u108 108),Z3883,Z3883⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4338 u103 103),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1368,(R (R Z5259 u79 79) u96 96),Z1368,Z1368⟩,⟨(R Z2238 u108 108),(R Z5795 u103 103),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3260,Z6840,Z3260,Z3260⟩⟩,⟨⟨(R u72 Z386 72),(R (R Z4534 u96 96) u112 112),(R u72 Z386 72),(R u72 Z386 72)⟩,⟨(R u29 Z1566 29),(R Z5457 u96 96),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u49 Z2523 49),(R Z6058 u92 92),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3569,(R Z7309 u92 92),Z3569,Z3569⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z5061 u78 78) u79 79),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1833,Z5553,Z1833,Z1833⟩,⟨(R u120 Z2771 120),Z6392,(R u120 Z2771 120),(R u120 Z2771 120)⟩,⟨Z3756,Z7625,Z3756,Z3756⟩⟩,⟨⟨Z1128,(R Z5155 u78 78),Z1128,Z1128⟩,⟨(R Z2001 u47 47),(R Z5675 u112 112),(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u124 Z2985 124),Z6580,(R u124 Z2985 124),(R u124 Z2985 124)⟩,(R (R Z4146 u78 78) u96 96)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4382,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1414,(R Z5279 u79 79),Z1414,Z1414⟩,⟨(R u109 Z2317 109),(R Z5837 u103 103),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3331,(R Z6877 u64 64),Z3331,Z3331⟩⟩,⟨⟨Z465,Z4564,Z465,Z465⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5480,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2575,Z6113,Z2575,Z2575⟩,⟨Z3632,Z7495,Z3632,Z3632⟩⟩,⟨⟨(R u20 Z941 20),(R (R Z5094 u78 78) u103 103),(R u20 Z941 20),(R u20 Z941 20)⟩,⟨Z1857,(R Z5579 u112 112),Z1857,Z1857⟩,⟨(R Z2810 u56 56),Z6432,(R Z2810 u56 56),(R Z2810 u56 56)⟩,⟨Z3811,(R (R Z7731 u64 64) u92 92),Z3811,Z3811⟩⟩,⟨⟨Z1160,(R Z5177 u78 78),Z1160,Z1160⟩,⟨Z2107,(R Z5715 u96 96),Z2107,Z2107⟩,⟨(R u124 Z3026 124),(R Z6627 u64 64),(R u124 Z3026 124),(R u124 Z3026 124)⟩,(R (R Z4171 u78 78) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4220 u79 79),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u93 Z1286 93),(R Z5223 u79 79),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2180,(R (R Z5745 u96 96) u112 112),Z2180,Z2180⟩,⟨(R u124 (R Z3099 u108 108) 124),Z6678,(R u124 (R Z3099 u108 108) 124),(R u124 (R Z3099 u108 108) 124)⟩⟩,⟨⟨Z247,Z4443,Z247,Z247⟩,⟨(R u93 Z1493 93),(R Z5420 u96 96),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R (R (R (R Z2459 u16 16) u46 46) u47 47) u64 64),Z5980,(R (R (R (R Z2459 u16 16) u46 46) u47 47) u64 64),(R (R (R (R Z2459 u16 16) u46 46) u47 47) u64 64)⟩,⟨Z3422,Z7085,Z3422,Z3422⟩⟩,⟨⟨(R Z536 u12 12),(R (R Z4629 u103 103) u112 112),(R Z536 u12 12),(R Z536 u12 12)⟩,⟨Z1763,Z5514,Z1763,Z1763⟩,⟨(R u124 (R u120 Z2659 120) 124),(R Z6190 u92 92),(R u124 (R u120 Z2659 120) 124),(R u124 (R u120 Z2659 120) 124)⟩,⟨Z3682,Z7535,Z3682,Z3682⟩⟩,⟨⟨(R u24 (R u20 Z1000 20) 24),(R Z5118 u78 78),(R u24 (R u20 Z1000 20) 24),(R u24 (R u20 Z1000 20) 24)⟩,⟨Z1943,Z5619,Z1943,Z1943⟩,⟨(R u120 (R Z2888 u88 88) 120),(R Z6524 u92 92),(R u120 (R Z2888 u88 88) 120),(R u120 (R Z2888 u88 88) 120)⟩,⟨Z3866,Z7771,Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4316,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1343,(R (R Z5242 u79 79) u112 112),Z1343,Z1343⟩,⟨Z2205,Z5772,Z2205,Z2205⟩,⟨Z3205,(R Z6807 u92 92),Z3205,Z3205⟩⟩,⟨⟨Z315,(R Z4516 u96 96),Z315,Z315⟩,⟨(R u29 Z1509 29),Z5441,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u113 Z2508 113),Z6016,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3467,(R Z7204 u92 92),Z3467,Z3467⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4686,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1821,(R Z5536 u96 96),Z1821,Z1821⟩,⟨Z2742,(R Z6360 u92 92),Z2742,Z2742⟩,⟨Z3722,(R Z7582 u92 92),Z3722,Z3722⟩⟩,⟨⟨(R u93 Z1077 93),(R (R Z5139 u78 78) u96 96),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1975,(R Z5654 u96 96),Z1975,Z1975⟩,⟨Z2964,Z6552,Z2964,Z2964⟩,⟨Z3914,Z7810,Z3914,Z3914⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4348,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1380,(R (R (R Z5263 u79 79) u96 96) u112 112),Z1380,Z1380⟩,⟨Z2244,(R Z5802 u112 112),Z2244,Z2244⟩,⟨(R u120 Z3292 120),Z6848,(R u120 Z3292 120),(R u120 Z3292 120)⟩⟩,⟨⟨(R u80 (R u72 Z394 72) 80),(R Z4546 u96 96),(R u80 (R u72 Z394 72) 80),(R u80 (R u72 Z394 72) 80)⟩,⟨(R u93 Z1590 93),(R Z5463 u96 96),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2530 49),Z6066,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3575,(R Z7313 u108 108),Z3575,Z3575⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R (R Z5065 u78 78) u79 79) u103 103),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1837,(R Z5559 u103 103),Z1837,Z1837⟩,⟨(R u120 Z2775 120),(R Z6406 u92 92),(R u120 Z2775 120),(R u120 Z2775 120)⟩,⟨Z3762,(R Z7691 u92 92),Z3762,Z3762⟩⟩,⟨⟨(R Z1142 u88 88),(R Z5159 u78 78),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z2032,(R Z5688 u112 112),Z2032,Z2032⟩,⟨Z2989,Z6595,Z2989,Z2989⟩,(R Z4152 u78 78)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4392 u103 103),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u29 Z1471 29),(R (R Z5285 u79 79) u103 103),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u109 Z2321 109),(R Z5845 u112 112),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3339,Z6918,Z3339,Z3339⟩⟩,⟨⟨Z478,(R Z4572 u112 112),Z478,Z478⟩,⟨Z1730,(R Z5486 u103 103),Z1730,Z1730⟩,⟨(R u49 Z2587 49),Z6120,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3639,(R Z7512 u92 92),Z3639,Z3639⟩⟩,⟨⟨Z980,(R Z5100 u78 78),Z980,Z980⟩,⟨(R Z1866 u108 108),(R Z5590 u103 103),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u120 Z2820 120),(R Z6447 u64 64),(R u120 Z2820 120),(R u120 Z2820 120)⟩,⟨Z3817,Z7736,Z3817,Z3817⟩⟩,⟨⟨Z1193,(R (R Z5185 u78 78) u112 112),Z1193,Z1193⟩,⟨(R u109 Z2121 109),(R Z5719 u96 96),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u124 Z3031 124),(R Z6634 u108 108),(R u124 Z3031 124),(R u124 Z3031 124)⟩,(R Z4187 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4227 u79 79),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1307,(R Z5228 u79 79),Z1307,Z1307⟩,⟨(R Z2185 u108 108),Z5754,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u124 (R (R Z3103 u92 92) u108 108) 124),(R Z6688 u64 64),(R u124 (R (R Z3103 u92 92) u108 108) 124),(R u124 (R (R Z3103 u92 92) u108 108) 124)⟩⟩,⟨⟨Z265,(R Z4450 u112 112),Z265,Z265⟩,⟨(R u93 Z1497 93),Z5424,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u49 Z2494 49),Z5992,(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3430,Z7089,Z3430,Z3430⟩⟩,⟨⟨(R u76 Z546 76),(R Z4643 u103 103),(R u76 Z546 76),(R u76 Z546 76)⟩,⟨Z1788,Z5522,Z1788,Z1788⟩,⟨(R u124 Z2668 124),Z6212,(R u124 Z2668 124),(R u124 Z2668 124)⟩,⟨Z3690,Z7540,Z3690,Z3690⟩⟩,⟨⟨(R u20 Z1005 20),(R Z5125 u78 78),(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨(R Z1949 u46 46),(R Z5626 u103 103),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u120 (R Z2892 u88 88) 120),(R (R Z6532 u64 64) u92 92),(R u120 (R Z2892 u88 88) 120),(R u120 (R Z2892 u88 88) 120)⟩,⟨Z3875,(R Z7779 u108 108),Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4325 u96 96),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1355 u92 92),(R Z5249 u79 79),(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R Z2212 u47 47),Z5778,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨Z3209,Z6812,Z3209,Z3209⟩⟩,⟨⟨(R Z321 u8 8),(R (R Z4521 u96 96) u103 103),(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R u93 Z1535 93),(R Z5446 u103 103),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2512 113),Z6030,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3531,(R Z7216 u92 92),Z3531,Z3531⟩⟩,⟨⟨(R (R Z746 u16 16) u47 47),(R Z4702 u112 112),(R (R Z746 u16 16) u47 47),(R (R Z746 u16 16) u47 47)⟩,⟨Z1825,Z5542,Z1825,Z1825⟩,⟨Z2754,Z6370,Z2754,Z2754⟩,⟨Z3729,(R Z7590 u108 108),Z3729,Z3729⟩⟩,⟨⟨(R u24 Z1096 24),(R (R (R Z5143 u78 78) u96 96) u112 112),(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨Z1983,(R Z5661 u96 96),Z1983,Z1983⟩,⟨(R Z2970 u60 60),(R Z6566 u64 64),(R Z2970 u60 60),(R Z2970 u60 60)⟩,⟨Z3947,Z7844,Z3947,Z3947⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4352 u112 112),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1384,(R (R Z5269 u79 79) u103 103),Z1384,Z1384⟩,⟨(R (R Z2266 u12 12) u60 60),Z5816,(R (R Z2266 u12 12) u60 60),(R (R Z2266 u12 12) u60 60)⟩,⟨Z3318,(R Z6856 u108 108),Z3318,Z3318⟩⟩,⟨⟨(R u1 Z408 1),(R Z4552 u96 96),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1659,Z5467,Z1659,Z1659⟩,⟨(R u113 Z2551 113),Z6078,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3595,(R (R Z7352 u64 64) u92 92),Z3595,Z3595⟩⟩,⟨⟨Z926,(R (R Z5071 u78 78) u79 79),Z926,Z926⟩,⟨Z1842,(R Z5565 u103 103),Z1842,Z1842⟩,⟨Z2779,Z6414,Z2779,Z2779⟩,⟨Z3767,(R (R Z7704 u64 64) u92 92),Z3767,Z3767⟩⟩,⟨⟨Z1146,(R (R Z5165 u78 78) u103 103),Z1146,Z1146⟩,⟨(R u120 Z2068 120),(R Z5700 u112 112),(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨Z2999,(R Z6604 u108 108),Z2999,Z2999⟩,(R (R Z4160 u78 78) u103 103)⟩⟩,⟨⟨⟨(R u76 (R u72 Z172 72) 76),Z4413,(R u76 (R u72 Z172 72) 76),(R u76 (R u72 Z172 72) 76)⟩,⟨(R u29 Z1476 29),(R (R Z5291 u79 79) u103 103),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u109 Z2325 109),(R Z5856 u112 112),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3357,(R (R Z6991 u64 64) u92 92),Z3357,Z3357⟩⟩,⟨⟨(R u76 Z499 76),Z4588,(R u76 Z499 76),(R u76 Z499 76)⟩,⟨Z1736,Z5492,Z1736,Z1736⟩,⟨(R u113 Z2603 113),Z6132,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3645,(R Z7516 u92 92),Z3645,Z3645⟩⟩,⟨⟨(R Z986 u84 84),(R (R Z5104 u78 78) u96 96),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R u45 Z1885 45),(R Z5599 u96 96),(R u45 Z1885 45),(R u45 Z1885 45)⟩,⟨(R Z2839 u103 103),(R Z6498 u92 92),(R Z2839 u103 103),(R Z2839 u103 103)⟩,⟨Z3825,(R Z7741 u108 108),Z3825,Z3825⟩⟩,⟨⟨(R Z1198 u88 88),(R Z5209 u79 79),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2140,(R (R Z5725 u96 96) u103 103),Z2140,Z2140⟩,⟨(R u124 Z3035 124),(R (R Z6651 u64 64) u108 108),(R u124 Z3035 124),(R u124 Z3035 124)⟩,(R Z4199 u79 79)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4207 u79 79),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u24 (R u20 Z1212 20) 24),(R (R Z5214 u79 79) u103 103),(R u24 (R u20 Z1212 20) 24),(R u24 (R u20 Z1212 20) 24)⟩,⟨Z2151,(R Z5732 u96 96),Z2151,Z2151⟩,⟨Z3043,Z6660,Z3043,Z3043⟩⟩,⟨⟨(R u76 (R u72 Z185 72) 76),(R Z4427 u96 96),(R u76 (R u72 Z185 72) 76),(R u76 (R u72 Z185 72) 76)⟩,⟨(R u93 Z1486 93),(R (R Z5298 u79 79) u112 112),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2363 109),Z5954,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3378,(R Z7009 u108 108),Z3378,Z3378⟩⟩,⟨⟨Z524,(R Z4604 u112 112),Z524,Z524⟩,⟨Z1752,(R Z5501 u112 112),Z1752,Z1752⟩,⟨(R u113 Z2614 113),Z6148,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3656,Z7523,Z3656,Z3656⟩⟩,⟨⟨(R u20 Z993 20),(R Z5109 u78 78),(R u20 Z993 20),(R u20 Z993 20)⟩,⟨(R Z1920 u103 103),(R Z5606 u96 96),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u120 Z2872 120),(R (R Z6508 u92 92) u108 108),(R u120 Z2872 120),(R u120 Z2872 120)⟩,⟨Z3847,(R Z7748 u108 108),Z3847,Z3847⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4236 u79 79) u112 112),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1323,(R Z5235 u79 79),Z1323,Z1323⟩,⟨Z2192,(R Z5761 u103 103),Z2192,Z2192⟩,⟨(R u109 (R u93 Z3147 93) 109),Z6725,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z283,(R Z4470 u96 96),Z283,Z283⟩,⟨(R u29 Z1502 29),Z5431,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u49 Z2500 49),(R Z6002 u108 108),(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨Z3456,Z7129,Z3456,Z3456⟩⟩,⟨⟨(R u80 (R u76 Z596 76) 80),(R Z4655 u112 112),(R u80 (R u76 Z596 76) 80),(R u80 (R u76 Z596 76) 80)⟩,⟨(R Z1813 u103 103),(R Z5527 u112 112),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u49 Z2694 49),(R Z6250 u92 92),(R u49 Z2694 49),(R u49 Z2694 49)⟩,⟨Z3706,(R (R Z7551 u64 64) u108 108),Z3706,Z3706⟩⟩,⟨⟨Z1042,(R (R Z5130 u78 78) u103 103),Z1042,Z1042⟩,⟨Z1963,Z5636,Z1963,Z1963⟩,⟨(R u113 Z2933 113),Z6538,(R u113 Z2933 113),(R u113 Z2933 113)⟩,⟨Z3880,(R Z7793 u64 64),Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4333,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1360,(R Z5256 u79 79),Z1360,Z1360⟩,⟨Z2235,(R Z5790 u103 103),Z2235,Z2235⟩,⟨Z3242,(R Z6833 u92 92),Z3242,Z3242⟩⟩,⟨⟨(R u72 Z380 72),(R Z4527 u96 96),(R u72 Z380 72),(R u72 Z380 72)⟩,⟨(R u29 Z1557 29),(R Z5454 u96 96),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2518 113),Z6048,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3564,(R Z7258 u108 108),Z3564,Z3564⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z5058 u78 78) u79 79),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1830,Z5549,Z1830,Z1830⟩,⟨Z2768,Z6382,Z2768,Z2768⟩,⟨Z3738,(R Z7611 u64 64),Z3738,Z3738⟩⟩,⟨⟨(R u24 Z1108 24),(R Z5150 u78 78),(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨Z1996,(R Z5667 u112 112),Z1996,Z1996⟩,⟨Z2979,(R Z6574 u108 108),Z2979,Z2979⟩,(R Z4138 u78 78)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4377 u96 96),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1409 u92 92),(R Z5276 u79 79),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u109 Z2314 109),(R Z5827 u103 103),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3324,Z6870,Z3324,Z3324⟩⟩,⟨⟨(R u65 Z440 65),(R Z4560 u103 103),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5474,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2556 113),Z6088,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3618,Z7492,Z3618,Z3618⟩⟩,⟨⟨(R Z933 u84 84),(R (R Z5091 u78 78) u96 96),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1851,(R Z5572 u112 112),Z1851,Z1851⟩,⟨Z2802,Z6426,Z2802,Z2802⟩,⟨Z3794,(R Z7725 u92 92),Z3794,Z3794⟩⟩,⟨⟨(R u24 Z1154 24),(R Z5172 u78 78),(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨(R u45 Z2084 45),(R Z5710 u96 96),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z3018,Z6614,Z3018,Z3018⟩,(R Z4167 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z4216 u79 79),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u29 Z1261 29),(R Z5220 u79 79),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R Z2158 u46 46),(R (R Z5738 u96 96) u112 112),(R Z2158 u46 46),(R Z2158 u46 46)⟩,⟨(R u124 Z3080 124),(R Z6672 u64 64),(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨(R u1 Z207 1),Z4434,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u93 Z1490 93),(R Z5312 u79 79),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R (R (R Z2456 u46 46) u47 47) u64 64),Z5974,(R (R (R Z2456 u46 46) u47 47) u64 64),(R (R (R Z2456 u46 46) u47 47) u64 64)⟩,⟨Z3390,Z7054,Z3390,Z3390⟩⟩,⟨⟨Z531,(R Z4624 u103 103),Z531,Z531⟩,⟨Z1760,Z5511,Z1760,Z1760⟩,⟨Z2626,Z6156,Z2626,Z2626⟩,⟨Z3675,Z7531,Z3675,Z3675⟩⟩,⟨⟨(R u20 Z997 20),(R Z5115 u78 78),(R u20 Z997 20),(R u20 Z997 20)⟩,⟨Z1936,(R Z5612 u112 112),Z1936,Z1936⟩,⟨(R u120 Z2880 120),(R Z6516 u92 92),(R u120 Z2880 120),(R u120 Z2880 120)⟩,⟨Z3856,Z7761,Z3856,Z3856⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4250 u79 79),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1330,(R (R Z5239 u79 79) u103 103),Z1330,Z1330⟩,⟨Z2199,(R Z5767 u103 103),Z2199,Z2199⟩,⟨(R Z3180 u64 64),Z6798,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R Z298 u78 78),Z4507,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u29 Z1506 29),(R Z5435 u103 103),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u49 Z2505 49),Z6010,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3463,(R (R Z7157 u64 64) u108 108),Z3463,Z3463⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4671,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1818,(R Z5533 u96 96),Z1818,Z1818⟩,⟨(R u113 Z2719 113),Z6350,(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3713,(R Z7578 u92 92),Z3713,Z3713⟩⟩,⟨⟨Z1065,(R Z5136 u78 78),Z1065,Z1065⟩,⟨Z1972,(R Z5646 u112 112),Z1972,Z1972⟩,⟨Z2952,Z6546,Z2952,Z2952⟩,⟨Z3884,(R Z7800 u108 108),Z3884,Z3884⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4340 u103 103),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1369,(R (R (R Z5260 u79 79) u96 96) u103 103),Z1369,Z1369⟩,⟨(R Z2239 u108 108),Z5796,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z3261,(R Z6841 u108 108),Z3261,Z3261⟩⟩,⟨⟨(R u80 (R u72 Z388 72) 80),(R (R Z4535 u96 96) u112 112),(R u80 (R u72 Z388 72) 80),(R u80 (R u72 Z388 72) 80)⟩,⟨(R u29 Z1567 29),(R Z5458 u96 96),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2525 49),(R Z6060 u92 92),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3570,Z7310,Z3570,Z3570⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R (R Z5062 u78 78) u79 79) u96 96),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1834,(R Z5554 u112 112),Z1834,Z1834⟩,⟨(R u120 Z2772 120),(R Z6398 u64 64),(R u120 Z2772 120),(R u120 Z2772 120)⟩,⟨Z3758,(R Z7688 u92 92),Z3758,Z3758⟩⟩,⟨⟨Z1139,(R Z5156 u78 78),Z1139,Z1139⟩,⟨(R Z2003 u47 47),Z5678,(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R u124 Z2986 124),Z6582,(R u124 Z2986 124),(R u124 Z2986 124)⟩,(R (R Z4147 u78 78) u96 96)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4386,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u20 Z1415 20),(R (R Z5280 u79 79) u112 112),(R u20 Z1415 20),(R u20 Z1415 20)⟩,⟨(R u109 Z2318 109),(R Z5838 u112 112),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3333,(R Z6880 u64 64),Z3333,Z3333⟩⟩,⟨⟨Z466,Z4565,Z466,Z466⟩,⟨Z1712,(R Z5481 u103 103),Z1712,Z1712⟩,⟨(R u49 Z2576 49),Z6114,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3633,Z7498,Z3633,Z3633⟩⟩,⟨⟨(R u20 Z944 20),(R Z5095 u78 78),(R u20 Z944 20),(R u20 Z944 20)⟩,⟨Z1860,(R Z5580 u112 112),Z1860,Z1860⟩,⟨(R u120 Z2815 120),Z6434,(R u120 Z2815 120),(R u120 Z2815 120)⟩,⟨Z3813,Z7733,Z3813,Z3813⟩⟩,⟨⟨Z1161,(R (R Z5178 u78 78) u112 112),Z1161,Z1161⟩,⟨(R u109 Z2110 109),(R Z5716 u96 96),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u124 Z3028 124),(R Z6628 u64 64),(R u124 Z3028 124),(R u124 Z3028 124)⟩,(R Z4182 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4223 u79 79) u103 103),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u93 Z1287 93),(R (R Z5224 u79 79) u96 96),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2182,(R (R Z5746 u96 96) u112 112),Z2182,Z2182⟩,⟨(R u124 (R Z3100 u92 92) 124),Z6680,(R u124 (R Z3100 u92 92) 124),(R u124 (R Z3100 u92 92) 124)⟩⟩,⟨⟨Z255,Z4446,Z255,Z255⟩,⟨(R u93 Z1494 93),Z5421,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R (R (R Z2460 u16 16) u47 47) u64 64),(R Z5986 u92 92),(R (R (R Z2460 u16 16) u47 47) u64 64),(R (R (R Z2460 u16 16) u47 47) u64 64)⟩,⟨Z3424,Z7086,Z3424,Z3424⟩⟩,⟨⟨Z538,(R (R Z4631 u103 103) u112 112),Z538,Z538⟩,⟨Z1765,(R Z5516 u112 112),Z1765,Z1765⟩,⟨(R u120 Z2660 120),(R Z6192 u92 92),(R u120 Z2660 120),(R u120 Z2660 120)⟩,⟨Z3684,Z7537,Z3684,Z3684⟩⟩,⟨⟨(R u24 (R u20 Z1001 20) 24),(R (R Z5119 u78 78) u103 103),(R u24 (R u20 Z1001 20) 24),(R u24 (R u20 Z1001 20) 24)⟩,⟨(R Z1945 u46 46),(R Z5620 u112 112),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u120 (R Z2889 u88 88) 120),(R Z6528 u92 92),(R u120 (R Z2889 u88 88) 120),(R u120 (R Z2889 u88 88) 120)⟩,⟨Z3868,(R Z7775 u64 64),Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4317,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1352,(R Z5245 u79 79),Z1352,Z1352⟩,⟨Z2209,Z5773,Z2209,Z2209⟩,⟨Z3206,Z6808,Z3206,Z3206⟩⟩,⟨⟨Z317,(R Z4518 u96 96),Z317,Z317⟩,⟨(R u29 Z1510 29),Z5442,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u113 Z2509 113),(R Z6026 u64 64),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3495,Z7206,Z3495,Z3495⟩⟩,⟨⟨(R (R Z694 u16 16) u46 46),Z4687,(R (R Z694 u16 16) u46 46),(R (R Z694 u16 16) u46 46)⟩,⟨Z1822,(R (R Z5537 u96 96) u112 112),Z1822,Z1822⟩,⟨Z2743,Z6362,Z2743,Z2743⟩,⟨Z3724,(R Z7585 u92 92),Z3724,Z3724⟩⟩,⟨⟨(R u93 Z1082 93),(R (R (R Z5140 u78 78) u96 96) u103 103),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1976,(R (R Z5655 u96 96) u103 103),Z1976,Z1976⟩,⟨Z2965,Z6554,Z2965,Z2965⟩,⟨Z3922,(R Z7825 u108 108),Z3922,Z3922⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4349 u112 112),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1381,(R (R Z5266 u79 79) u96 96),Z1381,Z1381⟩,⟨Z2247,Z5805,Z2247,Z2247⟩,⟨(R u124 (R u120 Z3295 120) 124),(R Z6849 u108 108),(R u124 (R u120 Z3295 120) 124),(R u124 (R u120 Z3295 120) 124)⟩⟩,⟨⟨(R u80 (R u72 Z397 72) 80),(R Z4547 u96 96),(R u80 (R u72 Z397 72) 80),(R u80 (R u72 Z397 72) 80)⟩,⟨(R u93 Z1592 93),Z5464,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2532 49),Z6070,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3578,Z7314,Z3578,Z3578⟩⟩,⟨⟨Z883,(R (R Z5066 u78 78) u79 79),Z883,Z883⟩,⟨Z1838,(R Z5560 u103 103),Z1838,Z1838⟩,⟨(R u120 Z2776 120),(R Z6408 u92 92),(R u120 Z2776 120),(R u120 Z2776 120)⟩,⟨Z3763,(R (R Z7696 u64 64) u92 92),Z3763,Z3763⟩⟩,⟨⟨(R Z1143 u88 88),(R (R Z5160 u78 78) u112 112),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z2035,Z5691,Z2035,Z2035⟩,⟨Z2990,(R Z6599 u64 64),Z2990,Z2990⟩,(R Z4155 u78 78)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4401 u112 112),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u29 Z1472 29),(R (R Z5286 u79 79) u103 103),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u109 Z2322 109),(R Z5846 u112 112),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3351,Z6950,Z3351,Z3351⟩⟩,⟨⟨(R Z483 u12 12),Z4583,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1733,(R Z5487 u103 103),Z1733,Z1733⟩,⟨(R u49 Z2589 49),(R Z6126 u92 92),(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3641,(R Z7513 u92 92),Z3641,Z3641⟩⟩,⟨⟨(R Z983 u84 84),(R Z5101 u78 78),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R Z1869 u108 108),(R Z5593 u112 112),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R u120 Z2822 120),(R Z6448 u64 64),(R u120 Z2822 120),(R u120 Z2822 120)⟩,⟨Z3821,Z7737,Z3821,Z3821⟩⟩,⟨⟨(R Z1195 u88 88),(R (R Z5186 u78 78) u112 112),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u109 Z2122 109),(R (R Z5720 u96 96) u112 112),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u124 Z3032 124),(R Z6636 u108 108),(R u124 Z3032 124),(R u124 Z3032 124)⟩,(R Z4194 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4228 u79 79),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1310,(R Z5229 u79 79),Z1310,Z1310⟩,⟨(R Z2186 u108 108),Z5755,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u124 (R (R Z3104 u92 92) u108 108) 124),(R Z6700 u64 64),(R u124 (R (R Z3104 u92 92) u108 108) 124),(R u124 (R (R Z3104 u92 92) u108 108) 124)⟩⟩,⟨⟨Z267,(R Z4451 u112 112),Z267,Z267⟩,⟨(R u93 Z1498 93),Z5425,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u49 Z2495 49),Z5994,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3451,Z7091,Z3451,Z3451⟩⟩,⟨⟨(R u76 Z547 76),(R Z4644 u103 103),(R u76 Z547 76),(R u76 Z547 76)⟩,⟨Z1789,Z5523,Z1789,Z1789⟩,⟨(R u124 (R u120 Z2671 120) 124),Z6214,(R u124 (R u120 Z2671 120) 124),(R u124 (R u120 Z2671 120) 124)⟩,⟨Z3691,(R Z7546 u108 108),Z3691,Z3691⟩⟩,⟨⟨(R u24 (R u20 Z1006 20) 24),(R Z5126 u78 78),(R u24 (R u20 Z1006 20) 24),(R u24 (R u20 Z1006 20) 24)⟩,⟨(R Z1950 u46 46),(R (R Z5627 u103 103) u112 112),(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨Z2893,Z6533,Z2893,Z2893⟩,⟨Z3876,(R (R Z7781 u64 64) u108 108),Z3876,Z3876⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4326 u96 96),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1356 u92 92),(R (R Z5250 u79 79) u103 103),(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R Z2215 u47 47),(R Z5781 u112 112),(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R (R Z3232 u47 47) u64 64),(R Z6817 u64 64),(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩,⟨⟨(R Z323 u8 8),(R (R Z4522 u96 96) u103 103),(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R (R Z1552 u78 78) u96 96),Z5447,(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨(R u113 Z2513 113),Z6032,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3551,(R (R Z7241 u92 92) u108 108),Z3551,Z3551⟩⟩,⟨⟨(R (R Z747 u16 16) u47 47),(R Z4703 u112 112),(R (R Z747 u16 16) u47 47),(R (R Z747 u16 16) u47 47)⟩,⟨Z1826,(R Z5543 u103 103),Z1826,Z1826⟩,⟨(R Z2757 u56 56),(R Z6374 u108 108),(R Z2757 u56 56),(R Z2757 u56 56)⟩,⟨Z3730,Z7597,Z3730,Z3730⟩⟩,⟨⟨(R u24 Z1098 24),(R (R Z5146 u78 78) u96 96),(R u24 Z1098 24),(R u24 Z1098 24)⟩,⟨Z1984,(R Z5662 u96 96),Z1984,Z1984⟩,⟨(R u124 Z2973 124),(R Z6567 u64 64),(R u124 Z2973 124),(R u124 Z2973 124)⟩,(R (R Z4122 u78 78) u79 79)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4366,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1385,(R Z5270 u79 79),Z1385,Z1385⟩,⟨(R u45 Z2306 45),(R (R Z5818 u103 103) u112 112),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3319,Z6857,Z3319,Z3319⟩⟩,⟨⟨(R u1 Z414 1),Z4553,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5468 u112 112),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2552 113),Z6080,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3596,Z7354,Z3596,Z3596⟩⟩,⟨⟨Z927,(R (R Z5072 u78 78) u79 79),Z927,Z927⟩,⟨Z1845,Z5566,Z1845,Z1845⟩,⟨Z2780,Z6416,Z2780,Z2780⟩,⟨Z3769,(R (R Z7705 u92 92) u108 108),Z3769,Z3769⟩⟩,⟨⟨(R Z1147 u88 88),(R (R Z5166 u78 78) u103 103),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u72 Z2069 72),(R Z5701 u112 112),(R u72 Z2069 72),(R u72 Z2069 72)⟩,⟨Z3011,Z6606,Z3011,Z3011⟩,(R Z4162 u78 78)⟩⟩,⟨⟨⟨(R u72 Z174 72),Z4414,(R u72 Z174 72),(R u72 Z174 72)⟩,⟨(R u29 Z1477 29),(R Z5292 u79 79),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2326 109),Z5862,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3359,Z6992,Z3359,Z3359⟩⟩,⟨⟨(R u76 Z500 76),(R Z4590 u103 103),(R u76 Z500 76),(R u76 Z500 76)⟩,⟨Z1737,Z5493,Z1737,Z1737⟩,⟨(R u113 Z2604 113),Z6134,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3647,(R Z7519 u92 92),Z3647,Z3647⟩⟩,⟨⟨Z988,(R Z5105 u78 78),Z988,Z988⟩,⟨(R u45 Z1886 45),(R (R Z5600 u96 96) u103 103),(R u45 Z1886 45),(R u45 Z1886 45)⟩,⟨(R u120 Z2867 120),(R Z6500 u92 92),(R u120 Z2867 120),(R u120 Z2867 120)⟩,⟨Z3830,Z7742,Z3830,Z3830⟩⟩,⟨⟨(R Z1199 u88 88),(R Z5210 u79 79),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2144,(R (R Z5726 u96 96) u103 103),Z2144,Z2144⟩,⟨Z3037,(R (R Z6652 u64 64) u108 108),Z3037,Z3037⟩,(R Z4202 u79 79)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4210 u79 79) u96 96),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R u24 (R Z1225 u8 8) 24) u56 56),(R Z5215 u79 79),(R (R u24 (R Z1225 u8 8) 24) u56 56),(R (R u24 (R Z1225 u8 8) 24) u56 56)⟩,⟨Z2152,(R (R Z5733 u96 96) u112 112),Z2152,Z2152⟩,⟨Z3044,Z6664,Z3044,Z3044⟩⟩,⟨⟨(R u1 Z195 1),(R Z4428 u96 96),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u93 Z1487 93),(R Z5301 u79 79),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R (R Z2381 u78 78) u112 112),Z5958,(R (R Z2381 u78 78) u112 112),(R (R Z2381 u78 78) u112 112)⟩,⟨Z3382,(R Z7017 u108 108),Z3382,Z3382⟩⟩,⟨⟨Z525,Z4615,Z525,Z525⟩,⟨Z1753,(R Z5502 u112 112),Z1753,Z1753⟩,⟨(R u113 Z2615 113),Z6150,(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3665,(R Z7524 u108 108),Z3665,Z3665⟩⟩,⟨⟨(R u24 (R u20 Z994 20) 24),(R (R Z5110 u78 78) u112 112),(R u24 (R u20 Z994 20) 24),(R u24 (R u20 Z994 20) 24)⟩,⟨Z1924,(R Z5607 u96 96),Z1924,Z1924⟩,⟨(R u120 Z2874 120),(R Z6510 u92 92),(R u120 Z2874 120),(R u120 Z2874 120)⟩,⟨Z3849,(R Z7752 u108 108),Z3849,Z3849⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4246 u79 79),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1327,(R (R Z5236 u79 79) u96 96),Z1327,Z1327⟩,⟨Z2193,(R Z5762 u103 103),Z2193,Z2193⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z6730 u64 64),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u72 Z285 72),(R Z4472 u96 96),(R u72 Z285 72),(R u72 Z285 72)⟩,⟨(R u29 Z1503 29),(R Z5432 u96 96),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u49 Z2501 49),(R Z6004 u108 108),(R u49 Z2501 49),(R u49 Z2501 49)⟩,⟨Z3458,(R Z7130 u108 108),Z3458,Z3458⟩⟩,⟨⟨(R u80 (R u76 Z602 76) 80),(R Z4656 u112 112),(R u80 (R u76 Z602 76) 80),(R u80 (R u76 Z602 76) 80)⟩,⟨(R Z1814 u103 103),Z5530,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2708 113),(R Z6252 u92 92),(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3707,Z7555,Z3707,Z3707⟩⟩,⟨⟨(R u29 Z1044 29),(R Z5131 u78 78),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1967,(R Z5638 u112 112),Z1967,Z1967⟩,⟨(R u113 Z2934 113),Z6540,(R u113 Z2934 113),(R u113 Z2934 113)⟩,⟨Z3881,(R Z7795 u64 64),Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4334,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1363,(R Z5257 u79 79),Z1363,Z1363⟩,⟨(R Z2236 u108 108),(R (R Z5791 u103 103) u112 112),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3258,(R (R Z6838 u64 64) u92 92),Z3258,Z3258⟩⟩,⟨⟨(R u80 (R u72 Z381 72) 80),(R Z4528 u96 96),(R u80 (R u72 Z381 72) 80),(R u80 (R u72 Z381 72) 80)⟩,⟨(R u29 Z1564 29),(R Z5455 u96 96),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2519 113),Z6050,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3566,(R Z7265 u108 108),Z3566,Z3566⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z5059 u78 78) u79 79),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1831,Z5550,Z1831,Z1831⟩,⟨Z2769,Z6384,Z2769,Z2769⟩,⟨Z3739,(R (R Z7617 u64 64) u108 108),Z3739,Z3739⟩⟩,⟨⟨(R u24 Z1111 24),(R Z5151 u78 78),(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨(R Z1998 u47 47),Z5671,(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u124 Z2983 124),(R Z6576 u108 108),(R u124 Z2983 124),(R u124 Z2983 124)⟩,(R Z4142 u78 78)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4378 u96 96),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1410 u92 92),(R (R Z5277 u79 79) u103 103),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u109 Z2315 109),(R (R Z5830 u103 103) u112 112),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3325,(R Z6873 u64 64),Z3325,Z3325⟩⟩,⟨⟨Z455,Z4561,Z455,Z455⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5476 u112 112),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2557 113),Z6092,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3619,Z7493,Z3619,Z3619⟩⟩,⟨⟨Z934,(R Z5092 u78 78),Z934,Z934⟩,⟨Z1854,Z5575,Z1854,Z1854⟩,⟨Z2804,Z6428,Z2804,Z2804⟩,⟨Z3799,(R (R Z7726 u64 64) u92 92),Z3799,Z3799⟩⟩,⟨⟨(R u24 Z1155 24),(R (R Z5173 u78 78) u112 112),(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨(R u45 Z2089 45),(R Z5711 u96 96),(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨(R Z3021 u60 60),Z6615,(R Z3021 u60 60),(R Z3021 u60 60)⟩,(R Z4168 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z4217 u79 79),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1278,(R Z5221 u79 79),Z1278,Z1278⟩,⟨(R Z2161 u46 46),(R Z5741 u96 96),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u124 Z3083 124),Z6674,(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4440 u103 103),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u93 Z1491 93),Z5418,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R (R (R Z2457 u16 16) u46 46) u47 47),Z5976,(R (R (R Z2457 u16 16) u46 46) u47 47),(R (R (R Z2457 u16 16) u46 46) u47 47)⟩,⟨Z3413,Z7082,Z3413,Z3413⟩⟩,⟨⟨(R Z533 u12 12),(R Z4627 u103 103),(R Z533 u12 12),(R Z533 u12 12)⟩,⟨Z1761,Z5512,Z1761,Z1761⟩,⟨Z2628,(R Z6168 u64 64),Z2628,Z2628⟩,⟨Z3677,(R Z7532 u108 108),Z3677,Z3677⟩⟩,⟨⟨(R u20 Z998 20),(R (R Z5116 u78 78) u96 96),(R u20 Z998 20),(R u20 Z998 20)⟩,⟨Z1937,Z5616,Z1937,Z1937⟩,⟨(R u120 Z2883 120),(R Z6518 u92 92),(R u120 Z2883 120),(R u120 Z2883 120)⟩,⟨Z3857,(R Z7769 u108 108),Z3857,Z3857⟩⟩⟩,⟨⟨⟨Z35,(R Z4251 u79 79),Z35,Z35⟩,⟨Z1332,(R Z5240 u79 79),Z1332,Z1332⟩,⟨Z2203,Z5768,Z2203,Z2203⟩,⟨(R (R Z3181 u46 46) u64 64),(R Z6799 u108 108),(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩,⟨⟨Z300,Z4510,Z300,Z300⟩,⟨(R u29 Z1507 29),Z5436,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u113 Z2506 113),Z6012,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3464,Z7165,Z3464,Z3464⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z4675 u112 112),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1819,(R (R Z5534 u96 96) u103 103),Z1819,Z1819⟩,⟨Z2731,Z6352,Z2731,Z2731⟩,⟨Z3716,(R Z7580 u92 92),Z3716,Z3716⟩⟩,⟨⟨(R u93 Z1070 93),(R Z5137 u78 78),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1973,Z5652,Z1973,Z1973⟩,⟨Z2953,Z6548,Z2953,Z2953⟩,⟨Z3885,(R Z7801 u108 108),Z3885,Z3885⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4341,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1370,(R (R Z5261 u79 79) u96 96),Z1370,Z1370⟩,⟨(R Z2240 u108 108),(R Z5797 u112 112),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3263,Z6842,Z3263,Z3263⟩⟩,⟨⟨(R u80 (R u72 Z390 72) 80),(R (R Z4536 u96 96) u112 112),(R u80 (R u72 Z390 72) 80),(R u80 (R u72 Z390 72) 80)⟩,⟨(R u29 Z1568 29),(R (R Z5459 u96 96) u112 112),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u49 Z2527 49),Z6062,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3572,Z7311,Z3572,Z3572⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z5063 u78 78) u79 79),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1835,Z5557,Z1835,Z1835⟩,⟨(R u120 Z2773 120),(R Z6399 u64 64),(R u120 Z2773 120),(R u120 Z2773 120)⟩,⟨Z3759,(R Z7689 u92 92),Z3759,Z3759⟩⟩,⟨⟨Z1140,(R (R Z5157 u78 78) u103 103),Z1140,Z1140⟩,⟨Z2030,Z5679,Z2030,Z2030⟩,⟨(R u124 Z2987 124),Z6584,(R u124 Z2987 124),(R u124 Z2987 124)⟩,(R Z4150 u78 78)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4388,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u20 Z1418 20),(R Z5283 u79 79),(R u20 Z1418 20),(R u20 Z1418 20)⟩,⟨(R u109 Z2319 109),Z5841,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3335,(R Z6882 u64 64),Z3335,Z3335⟩⟩,⟨⟨Z476,Z4567,Z476,Z476⟩,⟨Z1723,(R Z5482 u103 103),Z1723,Z1723⟩,⟨(R u49 Z2578 49),Z6115,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3635,Z7499,Z3635,Z3635⟩⟩,⟨⟨Z962,(R Z5096 u78 78),Z962,Z962⟩,⟨Z1863,Z5586,Z1863,Z1863⟩,⟨(R u120 Z2817 120),Z6436,(R u120 Z2817 120),(R u120 Z2817 120)⟩,⟨Z3814,(R Z7734 u108 108),Z3814,Z3814⟩⟩,⟨⟨Z1164,(R Z5181 u78 78),Z1164,Z1164⟩,⟨(R u109 Z2115 109),(R (R Z5717 u96 96) u103 103),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u124 Z3029 124),(R Z6630 u108 108),(R u124 Z3029 124),(R u124 Z3029 124)⟩,(R Z4183 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4224 u79 79) u103 103),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u93 Z1292 93),(R Z5226 u79 79),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R Z2183 u108 108),(R Z5752 u96 96),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u124 (R (R Z3101 u92 92) u108 108) 124),Z6682,(R u124 (R (R Z3101 u92 92) u108 108) 124),(R u124 (R (R Z3101 u92 92) u108 108) 124)⟩⟩,⟨⟨Z256,Z4447,Z256,Z256⟩,⟨(R u93 Z1495 93),Z5422,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u49 Z2490 49),(R Z5988 u92 92),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3427,Z7087,Z3427,Z3427⟩⟩,⟨⟨(R u76 Z541 76),(R (R Z4632 u103 103) u112 112),(R u76 Z541 76),(R u76 Z541 76)⟩,⟨Z1770,Z5519,Z1770,Z1770⟩,⟨(R u124 (R u120 Z2665 120) 124),Z6196,(R u124 (R u120 Z2665 120) 124),(R u124 (R u120 Z2665 120) 124)⟩,⟨Z3688,(R Z7538 u64 64),Z3688,Z3688⟩⟩,⟨⟨(R u24 (R u20 Z1002 20) 24),(R Z5121 u78 78),(R u24 (R u20 Z1002 20) 24),(R u24 (R u20 Z1002 20) 24)⟩,⟨(R Z1946 u46 46),Z5623,(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u120 (R Z2890 u88 88) 120),(R (R Z6530 u64 64) u92 92),(R u120 (R Z2890 u88 88) 120),(R u120 (R Z2890 u88 88) 120)⟩,⟨Z3873,(R Z7776 u108 108),Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4318,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1353,(R Z5246 u79 79),Z1353,Z1353⟩,⟨(R Z2210 u47 47),(R Z5774 u112 112),(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨Z3207,Z6810,Z3207,Z3207⟩⟩,⟨⟨Z318,(R Z4519 u96 96),Z318,Z318⟩,⟨(R u93 Z1531 93),(R Z5443 u96 96),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2510 113),(R Z6027 u64 64),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3505,Z7207,Z3505,Z3505⟩⟩,⟨⟨(R (R Z695 u16 16) u46 46),Z4691,(R (R Z695 u16 16) u46 46),(R (R Z695 u16 16) u46 46)⟩,⟨Z1823,(R Z5540 u96 96),Z1823,Z1823⟩,⟨Z2751,Z6366,Z2751,Z2751⟩,⟨Z3725,(R (R Z7587 u64 64) u92 92),Z3725,Z3725⟩⟩,⟨⟨(R u93 Z1083 93),(R (R Z5141 u78 78) u96 96),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1980,(R Z5656 u96 96),Z1980,Z1980⟩,⟨(R Z2967 u60 60),Z6556,(R Z2967 u60 60),(R Z2967 u60 60)⟩,⟨Z3923,(R (R Z7832 u64 64) u108 108),Z3923,Z3923⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z4350 u112 112),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1382,(R (R Z5267 u79 79) u96 96),Z1382,Z1382⟩,⟨Z2253,(R Z5809 u112 112),Z2253,Z2253⟩,⟨(R u124 (R u120 Z3301 120) 124),Z6850,(R u124 (R u120 Z3301 120) 124),(R u124 (R u120 Z3301 120) 124)⟩⟩,⟨⟨(R (R u72 Z402 72) u88 88),(R Z4550 u96 96),(R (R u72 Z402 72) u88 88),(R (R u72 Z402 72) u88 88)⟩,⟨(R u93 Z1594 93),(R Z5465 u103 103),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2549 113),(R Z6074 u108 108),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3589,Z7318,Z3589,Z3589⟩⟩,⟨⟨(R u20 Z894 20),(R (R Z5067 u78 78) u79 79),(R u20 Z894 20),(R u20 Z894 20)⟩,⟨Z1839,(R (R Z5561 u103 103) u112 112),Z1839,Z1839⟩,⟨Z2777,Z6410,Z2777,Z2777⟩,⟨Z3764,(R Z7697 u92 92),Z3764,Z3764⟩⟩,⟨⟨(R Z1144 u88 88),(R Z5163 u78 78),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2041,(R Z5693 u112 112),Z2041,Z2041⟩,⟨Z2991,(R Z6600 u64 64),Z2991,Z2991⟩,(R Z4156 u78 78)⟩⟩,⟨⟨⟨Z141,(R Z4402 u112 112),Z141,Z141⟩,⟨(R u29 Z1473 29),(R (R (R Z5287 u79 79) u103 103) u112 112),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2323 109),Z5852,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3352,Z6951,Z3352,Z3352⟩⟩,⟨⟨(R u76 Z488 76),Z4584,(R u76 Z488 76),(R u76 Z488 76)⟩,⟨Z1734,Z5488,Z1734,Z1734⟩,⟨(R u49 Z2591 49),(R Z6128 u92 92),(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3642,(R Z7514 u92 92),Z3642,Z3642⟩⟩,⟨⟨(R Z984 u84 84),(R Z5102 u78 78),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R Z1870 u108 108),Z5596,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨Z2828,(R Z6494 u92 92),Z2828,Z2828⟩,⟨Z3823,Z7738,Z3823,Z3823⟩⟩,⟨⟨(R Z1196 u88 88),(R Z5192 u78 78),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2136,(R Z5723 u96 96),Z2136,Z2136⟩,⟨(R u124 Z3033 124),(R Z6643 u108 108),(R u124 Z3033 124),(R u124 Z3033 124)⟩,(R Z4196 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4231 u79 79),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1317,(R (R Z5230 u79 79) u112 112),Z1317,Z1317⟩,⟨Z2187,(R Z5756 u112 112),Z2187,Z2187⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z6707 u64 64),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R Z270 u8 8),Z4462,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R u93 Z1499 93),(R Z5426 u112 112),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u49 Z2497 49),Z5996,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3452,Z7093,Z3452,Z3452⟩⟩,⟨⟨(R u76 Z548 76),Z4651,(R u76 Z548 76),(R u76 Z548 76)⟩,⟨Z1799,(R Z5524 u103 103),Z1799,Z1799⟩,⟨(R u49 Z2682 49),Z6216,(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3697,(R Z7547 u108 108),Z3697,Z3697⟩⟩,⟨⟨(R u24 (R u20 Z1007 20) 24),(R (R Z5127 u78 78) u96 96),(R u24 (R u20 Z1007 20) 24),(R u24 (R u20 Z1007 20) 24)⟩,⟨Z1956,(R Z5630 u103 103),Z1956,Z1956⟩,⟨(R u49 Z2895 49),Z6534,(R u49 Z2895 49),(R u49 Z2895 49)⟩,⟨Z3877,(R Z7786 u64 64),Z3877,Z3877⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4328 u96 96),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1357 u92 92),(R Z5251 u79 79),(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨Z2229,(R Z5782 u112 112),Z2229,Z2229⟩,⟨(R (R Z3234 u47 47) u64 64),(R Z6829 u92 92),(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩⟩,⟨⟨(R u72 Z329 72),(R (R Z4523 u96 96) u103 103),(R u72 Z329 72),(R u72 Z329 72)⟩,⟨(R u29 Z1554 29),(R Z5449 u112 112),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2514 113),Z6034,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3555,(R (R Z7247 u64 64) u92 92),Z3555,Z3555⟩⟩,⟨⟨(R (R Z748 u16 16) u47 47),(R Z4707 u112 112),(R (R Z748 u16 16) u47 47),(R (R Z748 u16 16) u47 47)⟩,⟨Z1827,Z5544,Z1827,Z1827⟩,⟨(R u120 Z2762 120),(R Z6375 u108 108),(R u120 Z2762 120),(R u120 Z2762 120)⟩,⟨Z3733,(R Z7598 u108 108),Z3733,Z3733⟩⟩,⟨⟨(R u24 Z1099 24),(R (R Z5147 u78 78) u96 96),(R u24 Z1099 24),(R u24 Z1099 24)⟩,⟨Z1987,Z5663,Z1987,Z1987⟩,⟨(R u124 Z2975 124),(R Z6568 u64 64),(R u124 Z2975 124),(R u124 Z2975 124)⟩,(R (R Z4123 u78 78) u79 79)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4367,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1406,(R Z5271 u79 79),Z1406,Z1406⟩,⟨(R u45 Z2307 45),(R Z5821 u103 103),(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨Z3320,(R Z6862 u64 64),Z3320,Z3320⟩⟩,⟨⟨(R u1 Z415 1),Z4556,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5471,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2553 113),Z6082,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3613,(R Z7355 u108 108),Z3613,Z3613⟩⟩,⟨⟨(R Z930 u84 84),(R Z5088 u78 78),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1847,(R Z5567 u112 112),Z1847,Z1847⟩,⟨Z2785,Z6418,Z2785,Z2785⟩,⟨Z3771,(R (R Z7711 u64 64) u92 92),Z3771,Z3771⟩⟩,⟨⟨Z1148,(R (R (R Z5167 u78 78) u103 103) u112 112),Z1148,Z1148⟩,⟨(R u120 (R u72 Z2072 72) 120),Z5707,(R u120 (R u72 Z2072 72) 120),(R u120 (R u72 Z2072 72) 120)⟩,⟨Z3012,Z6608,Z3012,Z3012⟩,(R Z4163 u78 78)⟩⟩,⟨⟨⟨(R u76 Z176 76),Z4415,(R u76 Z176 76),(R u76 Z176 76)⟩,⟨(R u29 Z1483 29),(R (R Z5293 u79 79) u112 112),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2328 109),(R Z5868 u112 112),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3372,Z6993,Z3372,Z3372⟩⟩,⟨⟨(R u76 Z501 76),(R Z4592 u103 103),(R u76 Z501 76),(R u76 Z501 76)⟩,⟨Z1749,(R Z5494 u112 112),Z1749,Z1749⟩,⟨(R u113 Z2605 113),Z6136,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3649,(R Z7520 u92 92),Z3649,Z3649⟩⟩,⟨⟨(R u24 (R u20 Z990 20) 24),(R Z5106 u78 78),(R u24 (R u20 Z990 20) 24),(R u24 (R u20 Z990 20) 24)⟩,⟨Z1894,(R Z5601 u96 96),Z1894,Z1894⟩,⟨(R u120 Z2868 120),(R Z6502 u92 92),(R u120 Z2868 120),(R u120 Z2868 120)⟩,⟨Z3842,Z7743,Z3842,Z3842⟩⟩,⟨⟨(R u24 (R u20 Z1202 20) 24),(R (R Z5211 u79 79) u96 96),(R u24 (R u20 Z1202 20) 24),(R u24 (R u20 Z1202 20) 24)⟩,⟨Z2145,(R (R (R Z5727 u96 96) u103 103) u112 112),Z2145,Z2145⟩,⟨Z3038,Z6654,Z3038,Z3038⟩,(R Z4203 u79 79)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4211 u79 79) u96 96),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u29 Z1255 29),(R Z5216 u79 79),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2156,(R Z5736 u96 96),Z2156,Z2156⟩,⟨Z3051,Z6668,Z3051,Z3051⟩⟩,⟨⟨(R u1 Z201 1),Z4430,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u93 Z1488 93),(R (R Z5305 u79 79) u112 112),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2420 109),Z5962,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3384,Z7029,Z3384,Z3384⟩⟩,⟨⟨Z529,Z4619,Z529,Z529⟩,⟨Z1756,Z5508,Z1756,Z1756⟩,⟨(R u113 Z2616 113),Z6152,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3668,Z7525,Z3668,Z3668⟩⟩,⟨⟨(R u24 (R u20 Z995 20) 24),(R Z5113 u78 78),(R u24 (R u20 Z995 20) 24),(R u24 (R u20 Z995 20) 24)⟩,⟨Z1927,Z5608,Z1927,Z1927⟩,⟨(R u120 Z2877 120),(R Z6512 u92 92),(R u120 Z2877 120),(R u120 Z2877 120)⟩,⟨Z3852,(R (R Z7753 u64 64) u108 108),Z3852,Z3852⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4247 u79 79),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1328,(R Z5237 u79 79),Z1328,Z1328⟩,⟨Z2197,(R (R Z5763 u103 103) u112 112),Z2197,Z2197⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6742,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u72 Z286 72),(R Z4495 u112 112),(R u72 Z286 72),(R u72 Z286 72)⟩,⟨(R u29 Z1504 29),Z5433,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u49 Z2502 49),Z6006,(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3460,(R Z7138 u108 108),Z3460,Z3460⟩⟩,⟨⟨(R (R (R u76 Z615 76) u92 92) u108 108),Z4666,(R (R (R u76 Z615 76) u92 92) u108 108),(R (R (R u76 Z615 76) u92 92) u108 108)⟩,⟨Z1815,Z5531,Z1815,Z1815⟩,⟨(R u113 Z2713 113),Z6272,(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3708,(R Z7556 u64 64),Z3708,Z3708⟩⟩,⟨⟨(R u29 Z1050 29),(R Z5132 u78 78),(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z1969,Z5641,Z1969,Z1969⟩,⟨Z2942,(R Z6542 u108 108),Z2942,Z2942⟩,⟨Z3882,(R Z7797 u108 108),Z3882,Z3882⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4336,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1366,(R (R Z5258 u79 79) u96 96),Z1366,Z1366⟩,⟨(R Z2237 u108 108),(R Z5794 u103 103),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3259,Z6839,Z3259,Z3259⟩⟩,⟨⟨(R u80 (R u72 Z384 72) 80),(R Z4531 u96 96),(R u80 (R u72 Z384 72) 80),(R u80 (R u72 Z384 72) 80)⟩,⟨(R u29 Z1565 29),(R (R Z5456 u96 96) u103 103),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2521 113),Z6052,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3568,Z7307,Z3568,Z3568⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z5060 u78 78) u79 79),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1832,(R Z5551 u103 103),Z1832,Z1832⟩,⟨Z2770,Z6386,Z2770,Z2770⟩,⟨Z3741,(R Z7622 u64 64),Z3741,Z3741⟩⟩,⟨⟨Z1120,(R (R Z5152 u78 78) u112 112),Z1120,Z1120⟩,⟨(R Z1999 u47 47),Z5673,(R Z1999 u47 47),(R Z1999 u47 47)⟩,⟨(R u124 Z2984 124),Z6578,(R u124 Z2984 124),(R u124 Z2984 124)⟩,(R (R Z4145 u78 78) u96 96)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4380 u96 96),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1411 u92 92),(R Z5278 u79 79),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u109 Z2316 109),(R (R Z5831 u103 103) u112 112),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3327,Z6876,Z3327,Z3327⟩⟩,⟨⟨Z459,Z4563,Z459,Z459⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5479,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2558 113),(R Z6100 u64 64),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3620,(R Z7494 u108 108),Z3620,Z3620⟩⟩,⟨⟨Z936,(R Z5093 u78 78),Z936,Z936⟩,⟨Z1856,Z5576,Z1856,Z1856⟩,⟨Z2807,Z6430,Z2807,Z2807⟩,⟨Z3810,(R (R Z7729 u64 64) u92 92),Z3810,Z3810⟩⟩,⟨⟨(R u24 Z1158 24),(R Z5176 u78 78),(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R u45 Z2090 45),(R (R Z5712 u96 96) u112 112),(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨(R Z3023 u60 60),(R Z6626 u64 64),(R Z3023 u60 60),(R Z3023 u60 60)⟩,(R (R Z4170 u78 78) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4219 u79 79),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u93 Z1281 93),(R Z5222 u79 79),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2171,(R Z5742 u96 96),Z2171,Z2171⟩,⟨(R u124 Z3089 124),Z6676,(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨Z244,Z4442,Z244,Z244⟩,⟨(R u93 Z1492 93),Z5419,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R (R (R (R Z2458 u16 16) u46 46) u47 47) u64 64),Z5978,(R (R (R (R Z2458 u16 16) u46 46) u47 47) u64 64),(R (R (R (R Z2458 u16 16) u46 46) u47 47) u64 64)⟩,⟨Z3417,(R Z7084 u92 92),Z3417,Z3417⟩⟩,⟨⟨(R Z534 u12 12),(R Z4628 u103 103),(R Z534 u12 12),(R Z534 u12 12)⟩,⟨Z1762,(R Z5513 u103 103),Z1762,Z1762⟩,⟨(R (R Z2649 u56 56) u60 60),Z6180,(R (R Z2649 u56 56) u60 60),(R (R Z2649 u56 56) u60 60)⟩,⟨Z3680,Z7533,Z3680,Z3680⟩⟩,⟨⟨(R u20 Z999 20),(R Z5117 u78 78),(R u20 Z999 20),(R u20 Z999 20)⟩,⟨Z1940,(R Z5617 u103 103),Z1940,Z1940⟩,⟨(R u120 Z2887 120),(R Z6520 u92 92),(R u120 Z2887 120),(R u120 Z2887 120)⟩,⟨Z3861,Z7770,Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4314,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1342,(R Z5241 u79 79),Z1342,Z1342⟩,⟨Z2204,(R Z5769 u112 112),Z2204,Z2204⟩,⟨(R (R Z3182 u46 46) u64 64),(R Z6805 u64 64),(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩,⟨⟨Z314,(R Z4514 u96 96),Z314,Z314⟩,⟨(R u29 Z1508 29),(R Z5438 u112 112),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u113 Z2507 113),Z6014,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3465,Z7202,Z3465,Z3465⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4676 u112 112),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1820,(R Z5535 u96 96),Z1820,Z1820⟩,⟨Z2734,(R Z6358 u92 92),Z2734,Z2734⟩,⟨Z3719,(R (R Z7581 u92 92) u108 108),Z3719,Z3719⟩⟩,⟨⟨(R u93 Z1076 93),(R (R Z5138 u78 78) u96 96),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1974,(R Z5653 u96 96),Z1974,Z1974⟩,⟨Z2963,Z6550,Z2963,Z2963⟩,⟨Z3886,(R (R Z7802 u64 64) u108 108),Z3886,Z3886⟩⟩⟩,⟨⟨⟨Z88,Z4343,Z88,Z88⟩,⟨Z1376,(R (R Z5262 u79 79) u96 96),Z1376,Z1376⟩,⟨Z2243,Z5800,Z2243,Z2243⟩,⟨(R u124 Z3291 124),(R Z6847 u64 64),(R u124 Z3291 124),(R u124 Z3291 124)⟩⟩,⟨⟨(R u72 Z392 72),(R Z4545 u96 96),(R u72 Z392 72),(R u72 Z392 72)⟩,⟨(R u29 Z1569 29),(R Z5462 u96 96),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u49 Z2528 49),Z6064,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3574,Z7312,Z3574,Z3574⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z5064 u78 78) u79 79),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1836,Z5558,Z1836,Z1836⟩,⟨(R u120 Z2774 120),(R Z6400 u64 64),(R u120 Z2774 120),(R u120 Z2774 120)⟩,⟨Z3761,(R (R Z7690 u92 92) u108 108),Z3761,Z3761⟩⟩,⟨⟨Z1141,(R Z5158 u78 78),Z1141,Z1141⟩,⟨Z2031,(R (R Z5682 u103 103) u112 112),Z2031,Z2031⟩,⟨(R u124 Z2988 124),Z6588,(R u124 Z2988 124),(R u124 Z2988 124)⟩,(R Z4151 u78 78)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4390 u103 103),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u20 Z1424 20),(R Z5284 u79 79),(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨(R u109 Z2320 109),Z5842,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3337,Z6887,Z3337,Z3337⟩⟩,⟨⟨Z477,Z4568,Z477,Z477⟩,⟨Z1729,(R (R Z5483 u103 103) u112 112),Z1729,Z1729⟩,⟨(R u49 Z2586 49),Z6118,(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3637,(R Z7500 u64 64),Z3637,Z3637⟩⟩,⟨⟨Z979,(R (R Z5097 u78 78) u112 112),Z979,Z979⟩,⟨(R Z1865 u108 108),Z5589,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u120 Z2818 120),Z6440,(R u120 Z2818 120),(R u120 Z2818 120)⟩,⟨Z3816,Z7735,Z3816,Z3816⟩⟩,⟨⟨Z1187,(R Z5182 u78 78),Z1187,Z1187⟩,⟨(R u109 Z2116 109),(R Z5718 u96 96),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u124 Z3030 124),(R Z6632 u108 108),(R u124 Z3030 124),(R u124 Z3030 124)⟩,(R Z4186 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4226 u79 79),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u93 Z1293 93),(R (R Z5227 u79 79) u103 103),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R Z2184 u108 108),(R Z5753 u103 103),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u124 (R (R Z3102 u92 92) u108 108) 124),Z6684,(R u124 (R (R Z3102 u92 92) u108 108) 124),(R u124 (R (R Z3102 u92 92) u108 108) 124)⟩⟩,⟨⟨Z264,(R Z4449 u112 112),Z264,Z264⟩,⟨(R u93 Z1496 93),(R Z5423 u103 103),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u49 Z2493 49),Z5990,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3428,(R Z7088 u108 108),Z3428,Z3428⟩⟩,⟨⟨(R u76 Z542 76),(R Z4641 u103 103),(R u76 Z542 76),(R u76 Z542 76)⟩,⟨Z1787,(R Z5521 u96 96),Z1787,Z1787⟩,⟨(R u120 Z2666 120),Z6210,(R u120 Z2666 120),(R u120 Z2666 120)⟩,⟨Z3689,(R Z7539 u108 108),Z3689,Z3689⟩⟩,⟨⟨(R u20 Z1003 20),(R (R Z5122 u78 78) u112 112),(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨(R Z1948 u46 46),Z5624,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u120 (R Z2891 u88 88) 120),(R (R Z6531 u64 64) u92 92),(R u120 (R Z2891 u88 88) 120),(R u120 (R Z2891 u88 88) 120)⟩,⟨Z3874,(R Z7778 u108 108),Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4322,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1354 u92 92),(R Z5248 u79 79),(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R Z2211 u47 47),Z5777,(R Z2211 u47 47),(R Z2211 u47 47)⟩,⟨Z3208,(R Z6811 u108 108),Z3208,Z3208⟩⟩,⟨⟨Z320,(R Z4520 u96 96),Z320,Z320⟩,⟨(R u93 Z1533 93),Z5444,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2511 113),(R Z6028 u64 64),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3521,(R Z7208 u108 108),Z3521,Z3521⟩⟩,⟨⟨(R Z696 u46 46),(R Z4701 u112 112),(R Z696 u46 46),(R Z696 u46 46)⟩,⟨Z1824,(R Z5541 u96 96),Z1824,Z1824⟩,⟨Z2752,Z6368,Z2752,Z2752⟩,⟨Z3726,Z7589,Z3726,Z3726⟩⟩,⟨⟨Z1095,(R (R Z5142 u78 78) u96 96),Z1095,Z1095⟩,⟨Z1981,(R (R Z5658 u96 96) u112 112),Z1981,Z1981⟩,⟨(R Z2968 u60 60),Z6560,(R Z2968 u60 60),(R Z2968 u60 60)⟩,⟨(R Z3942 u103 103),Z7835,(R Z3942 u103 103),(R Z3942 u103 103)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4351 u112 112),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1383,(R Z5268 u79 79),Z1383,Z1383⟩,⟨(R Z2263 u60 60),(R Z5810 u112 112),(R Z2263 u60 60),(R Z2263 u60 60)⟩,⟨Z3317,(R Z6855 u64 64),Z3317,Z3317⟩⟩,⟨⟨Z406,(R Z4551 u96 96),Z406,Z406⟩,⟨(R (R Z1629 u16 16) u64 64),Z5466,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u113 Z2550 113),(R Z6076 u108 108),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3591,(R Z7319 u64 64),Z3591,Z3591⟩⟩,⟨⟨Z908,(R (R (R Z5068 u78 78) u79 79) u112 112),Z908,Z908⟩,⟨Z1840,(R Z5564 u103 103),Z1840,Z1840⟩,⟨Z2778,Z6412,Z2778,Z2778⟩,⟨Z3765,(R (R Z7698 u92 92) u108 108),Z3765,Z3765⟩⟩,⟨⟨(R Z1145 u88 88),(R Z5164 u78 78),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R (R Z2053 u8 8) u56 56),Z5696,(R (R Z2053 u8 8) u56 56),(R (R Z2053 u8 8) u56 56)⟩,⟨Z2997,(R Z6602 u108 108),Z2997,Z2997⟩,(R (R Z4159 u78 78) u103 103)⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u12 12),(R Z4403 u112 112),(R (R Z163 u8 8) u12 12),(R (R Z163 u8 8) u12 12)⟩,⟨(R u29 Z1475 29),(R (R Z5290 u79 79) u103 103),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u109 Z2324 109),(R Z5855 u112 112),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3355,(R Z6952 u108 108),Z3355,Z3355⟩⟩,⟨⟨(R u76 Z489 76),Z4587,(R u76 Z489 76),(R u76 Z489 76)⟩,⟨Z1735,(R Z5489 u112 112),Z1735,Z1735⟩,⟨(R u113 Z2602 113),Z6130,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3644,(R (R Z7515 u92 92) u108 108),Z3644,Z3644⟩⟩,⟨⟨(R Z985 u84 84),(R Z5103 u78 78),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R u45 Z1873 45),(R Z5598 u96 96),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨Z2831,(R Z6496 u92 92),Z2831,Z2831⟩,⟨Z3824,(R Z7740 u64 64),Z3824,Z3824⟩⟩,⟨⟨(R Z1197 u88 88),(R Z5208 u79 79),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2139,(R Z5724 u96 96),Z2139,Z2139⟩,⟨(R u124 Z3034 124),(R (R Z6650 u64 64) u108 108),(R u124 Z3034 124),(R u124 Z3034 124)⟩,(R Z4197 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4233 u79 79) u112 112),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1321,(R Z5233 u79 79),Z1321,Z1321⟩,⟨(R Z2188 u108 108),Z5759,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z6721,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R u72 Z276 72),Z4463,(R u72 Z276 72),(R u72 Z276 72)⟩,⟨Z1500,Z5429,Z1500,Z1500⟩,⟨(R u49 Z2498 49),Z5998,(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨Z3454,(R (R Z7127 u64 64) u92 92),Z3454,Z3454⟩⟩,⟨⟨Z558,Z4652,Z558,Z558⟩,⟨Z1800,Z5525,Z1800,Z1800⟩,⟨(R u49 Z2688 49),Z6224,(R u49 Z2688 49),(R u49 Z2688 49)⟩,⟨Z3699,(R Z7548 u108 108),Z3699,Z3699⟩⟩,⟨⟨(R u24 (R u20 Z1008 20) 24),(R Z5128 u78 78),(R u24 (R u20 Z1008 20) 24),(R u24 (R u20 Z1008 20) 24)⟩,⟨Z1957,(R Z5631 u103 103),Z1957,Z1957⟩,⟨(R u49 Z2907 49),Z6535,(R u49 Z2907 49),(R u49 Z2907 49)⟩,⟨Z3878,Z7789,Z3878,Z3878⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4331,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1358,(R Z5252 u79 79),Z1358,Z1358⟩,⟨Z2232,Z5788,Z2232,Z2232⟩,⟨(R (R Z3235 u47 47) u64 64),(R Z6830 u92 92),(R (R Z3235 u47 47) u64 64),(R (R Z3235 u47 47) u64 64)⟩⟩,⟨⟨(R u72 Z332 72),(R (R Z4524 u96 96) u103 103),(R u72 Z332 72),(R u72 Z332 72)⟩,⟨(R u29 Z1555 29),Z5452,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2515 113),Z6036,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3559,Z7248,Z3559,Z3559⟩⟩,⟨⟨(R Z750 u47 47),Z4730,(R Z750 u47 47),(R Z750 u47 47)⟩,⟨Z1828,Z5545,Z1828,Z1828⟩,⟨(R u120 Z2763 120),Z6378,(R u120 Z2763 120),(R u120 Z2763 120)⟩,⟨Z3735,(R Z7605 u108 108),Z3735,Z3735⟩⟩,⟨⟨Z1105,(R Z5148 u78 78),Z1105,Z1105⟩,⟨Z1990,(R Z5664 u103 103),Z1990,Z1990⟩,⟨(R u124 Z2976 124),Z6570,(R u124 Z2976 124),(R u124 Z2976 124)⟩,(R Z4130 u78 78)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4369,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1407 u92 92),(R (R Z5272 u79 79) u112 112),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R (R (R u45 Z2312 45) u46 46) u47 47),(R Z5822 u103 103),(R (R (R u45 Z2312 45) u46 46) u47 47),(R (R (R u45 Z2312 45) u46 46) u47 47)⟩,⟨Z3321,(R Z6863 u108 108),Z3321,Z3321⟩⟩,⟨⟨(R u1 Z420 1),(R Z4557 u103 103),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5472,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2554 113),Z6084,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3614,(R Z7490 u92 92),Z3614,Z3614⟩⟩,⟨⟨(R Z931 u84 84),(R Z5089 u78 78),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1848,Z5570,Z1848,Z1848⟩,⟨Z2787,Z6420,Z2787,Z2787⟩,⟨Z3773,(R (R Z7715 u92 92) u108 108),Z3773,Z3773⟩⟩,⟨⟨(R u24 Z1149 24),(R (R Z5170 u78 78) u103 103),(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨(R u120 (R u72 Z2075 72) 120),(R Z5708 u96 96),(R u120 (R u72 Z2075 72) 120),(R u120 (R u72 Z2075 72) 120)⟩,⟨Z3016,Z6610,Z3016,Z3016⟩,(R Z4164 u78 78)⟩⟩,⟨⟨⟨(R u76 (R u72 Z178 72) 76),Z4422,(R u76 (R u72 Z178 72) 76),(R u76 (R u72 Z178 72) 76)⟩,⟨(R u93 Z1484 93),(R Z5296 u79 79),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2360 109),Z5875,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3373,Z7001,Z3373,Z3373⟩⟩,⟨⟨(R Z510 u78 78),Z4596,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1750,Z5497,Z1750,Z1750⟩,⟨(R u113 Z2612 113),Z6138,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3651,(R (R Z7521 u64 64) u92 92),Z3651,Z3651⟩⟩,⟨⟨(R u20 Z991 20),(R (R Z5107 u78 78) u103 103),(R u20 Z991 20),(R u20 Z991 20)⟩,⟨(R u109 Z1905 109),(R Z5602 u96 96),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u120 Z2869 120),(R Z6504 u92 92),(R u120 Z2869 120),(R u120 Z2869 120)⟩,⟨Z3843,Z7744,Z3843,Z3843⟩⟩,⟨⟨(R u24 Z1203 24),(R Z5212 u79 79),(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨Z2146,(R (R Z5730 u96 96) u103 103),Z2146,Z2146⟩,⟨Z3041,Z6656,Z3041,Z3041⟩,(R Z4204 u79 79)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28373 ok28373)
