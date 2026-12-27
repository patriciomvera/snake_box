import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s34366 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3309881) (lf 134148203872312) (lf 57349)) (node (lf 31338833174565) (lf 7822338300747308433424) (lf 31338833174565) (lf 31338833174565)) (node (lf 13490495625) (lf 8265060173910305767468) (lf 13490495625) (lf 13490495625)) (node (lf 1941613) (lf 138005219033144) (lf 1941613) (lf 1941613))) (node (node (lf 9740205138888510980100) (lf 3342697) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 12953428113) (lf 105564793733166) (lf 12953428113) (lf 12953428113)) (node (lf 64327403610181) (lf 1135006070466281524) (lf 64327403610181) (lf 64327403610181)) (node (lf 68727329300533) (lf 1153003977105915912) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 44531361882121) (lf 13691543628) (lf 44531361882121) (lf 44531361882121)) (node (lf 31339772813353) (lf 138552827412566) (lf 31339772813353) (lf 31339772813353)) (node (lf 2056395) (lf 9371954912317672259668) (lf 2056395) (lf 2056395)) (node (lf 1153058410315284712) (lf 140746884317196) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 1220745) (lf 136352864206915) (lf 1220745) (lf 1220745)) (node (lf 9371810785588483047582) (lf 1144009971319816232) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 7315726437) (lf 1130511268542185492) (lf 7315726437) (lf 7315726437)) (node (lf 3482023) (lf 8707610890496253411364) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1204363) (lf 3260741) (lf 1098986069003206724) (lf 1204363)) (node (lf 90068884478223274941366282) (lf 1134986279256981520) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 44535388872717) (lf 9371765740242601426990) (lf 44535388872717) (lf 44535388872717)) (node (lf 130307900154029) (lf 127553751547984) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 13624254603) (lf 3162487) (lf 13624254603) (lf 13624254603)) (node (lf 1482805) (lf 123157382692916) (lf 1482805) (lf 1482805)) (node (lf 9003002017000365523092) (lf 9371954895824997842998) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 139104933028021) (lf 74772159856648) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 1543675923) (lf 16912449603) (lf 1543675923) (lf 1543675923)) (node (lf 1548467) (lf 954849988058611742) (lf 1548467) (lf 1548467)) (node (lf 1826911) (lf 1130481580922486792) (lf 1826911) (lf 1826911)) (node (lf 114852565098911132447113276) (lf 1044913185855504398) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 1302673) (lf 116557896908816) (lf 1302673) (lf 1302673)) (node (lf 1613893) (lf 1135007169977434152) (lf 1613893) (lf 1613893)) (node (lf 15906676901) (lf 1062934734277804054) (lf 15906676901) (lf 15906676901)) (node (lf 3375377) (lf 1062939679261327396) (lf 3375377) (lf 3375377)))) (node (node (node (lf 9463472261) (lf 3408215) (lf 129749620555856) (lf 9463472261)) (node (lf 15906218155) (lf 16644292638) (lf 15906218155) (lf 15906218155)) (node (lf 8707854107422429315212) (lf 1008901981559586862) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 69826438291503) (lf 17180876888) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 95117487743109) (lf 3383707) (lf 95117487743109) (lf 95117487743109)) (node (lf 134702322458773) (lf 112163071557696) (lf 134702322458773) (lf 134702322458773)) (node (lf 1108007568553951382) (lf 9298122889031309770816) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 69826975260727) (lf 1044909887320686600) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 14295408787) (lf 100066497314856) (lf 14295408787) (lf 14295408787)) (node (lf 4362575917) (lf 9371765731446508404766) (lf 4362575917) (lf 4362575917)) (node (lf 1843297) (lf 1130534357481406472) (lf 1843297) (lf 1843297)) (node (lf 141304358887615) (lf 140747420925972) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 1466531) (lf 1143993478645350416) (lf 1466531) (lf 1466531)) (node (lf 125907571875973) (lf 1144026463994478632) (lf 125907571875973) (lf 125907571875973)) (node (lf 15638257831) (lf 1130533259848810532) (lf 15638257831) (lf 15638257831)) (node (lf 3440927) (lf 1062940778772758566) (lf 3440927) (lf 3440927)))) (node (node (node (lf 2617434119) (lf 3473761) (lf 1099008059235991640) (lf 2617434119)) (node (lf 11142328850567594852390) (lf 17046683688) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 62127843385361) (lf 900818889037381684) (lf 62127843385361) (lf 62127843385361)) (node (lf 1657386792662171728) (lf 140753327317100) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 96216999387275) (lf 1335336) (lf 96216999387275) (lf 96216999387275)) (node (lf 93696104730989123407855638) (lf 116561923440716) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 778267) (lf 9372081006510169096264) (lf 778267) (lf 778267)) (node (lf 140204310421719) (lf 738667310071709708) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 10671546515) (lf 136351522775092) (lf 10671546515) (lf 10671546515)) (node (lf 8523358271) (lf 9371909846634584522782) (lf 8523358271) (lf 8523358271)) (node (lf 843843) (lf 140747891376140) (lf 843843) (lf 843843)) (node (lf 1157564759124410560) (lf 882787994900561942) (lf 1157564759124410560) (lf 1157564759124410560))) (node (node (lf 1026919682161262724) (lf 810727105280507920) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1761415) (lf 7822230229749414133804) (lf 1761415) (lf 1761415)) (node (lf 136904835915977) (lf 1130533259983028262) (lf 136904835915977) (lf 136904835915977)) (node (lf 3457321) (lf 9076861025044543668262) (lf 3457321) (lf 3457321))))) (node (node (node (node (lf 155655) (lf 3506491) (lf 17180590136) (lf 155655)) (node (lf 57728185999399) (lf 9298077826646756917264) (lf 57728185999399) (lf 57728185999399)) (node (lf 1663051) (lf 954857686519414828) (lf 1663051) (lf 1663051)) (node (lf 68727060930661) (lf 138001863278660) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 9740205152083120300036) (lf 3211631) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 105564794618000) (lf 117659421818926) (lf 105564794618000) (lf 105564794618000)) (node (lf 102762974726248130400632900) (lf 7896107283534492270646) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 13724936101522781798452) (lf 8560027915313891016712) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 1225023080250834952) (lf 14362001443) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 1405154423445291048) (lf 138553498501216) (lf 1405154423445291048) (lf 1405154423445291048)) (node (lf 6510321749) (lf 1135043459767304276) (lf 6510321749) (lf 6510321749)) (node (lf 140754200461544) (lf 1153003977508569102) (lf 140754200461544) (lf 140754200461544))) (node (node (lf 1302683) (lf 117658683834454) (lf 1302683) (lf 1302683)) (node (lf 1441187619047702584) (lf 918833285130780712) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 7852630117) (lf 1062934734143586324) (lf 7852630117) (lf 7852630117)) (node (lf 3211529) (lf 90165859516452) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1089541) (lf 3195211) (lf 1062957271447437380) (lf 1089541)) (node (lf 11745452171) (lf 10603528222) (lf 11745452171) (lf 11745452171)) (node (lf 100344827885064449117683724) (lf 864786793483468846) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 139104127393965) (lf 138004682096720) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 42334217674763) (lf 3342711) (lf 42334217674763) (lf 42334217674763)) (node (lf 31339638464533) (lf 139650057355316) (lf 31339638464533) (lf 31339638464533)) (node (lf 48934106587159) (lf 1117002671636152384) (lf 48934106587159) (lf 48934106587159)) (node (lf 139104664461525) (lf 140746615619592) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 12013723795) (lf 783715955963707422) (lf 12013723795) (lf 12013723795)) (node (lf 1564851) (lf 1144001175226744862) (lf 1564851) (lf 1564851)) (node (lf 8523604055) (lf 1130494775062216712) (lf 8523604055) (lf 8523604055)) (node (lf 139104664527069) (lf 9076861011850404134926) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 1581201) (lf 16644177936) (lf 1581201) (lf 1581201)) (node (lf 46734412128261) (lf 918844280247222312) (lf 46734412128261) (lf 46734412128261)) (node (lf 9003074085041038983332) (lf 747687708499165220) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3178773) (lf 140748494864420) (lf 3178773) (lf 3178773)))) (node (node (node (lf 10000375941) (lf 3178841) (lf 1062977062656868432) (lf 10000375941)) (node (lf 12684992653) (lf 11677319208) (lf 12684992653) (lf 12684992653)) (node (lf 1958111) (lf 1144009971320356910) (lf 1958111) (lf 1958111)) (node (lf 16040943791) (lf 1130534363923857512) (lf 16040943791) (lf 16040943791))) (node (node (lf 774698310208405636) (lf 3506559) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 1098977826827436180) (lf 12885819456) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 53332287332425) (lf 7822338331533634011208) (lf 53332287332425) (lf 53332287332425)) (node (lf 13798732086116386390070) (lf 1153049057083326472) (lf 13798732086116386390070) (lf 13798732086116386390070))) (node (node (lf 14295670933) (lf 123156241842216) (lf 14295670933) (lf 14295670933)) (node (lf 8389107757) (lf 8265006123018195828766) (lf 8389107757) (lf 8389107757)) (node (lf 1585320401457348696) (lf 140754333794312) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 9445881521099733975230) (lf 1098959680724140052) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 29140078338053) (lf 8264916043329066860560) (lf 29140078338053) (lf 29140078338053)) (node (lf 125908377182341) (lf 1135023662652096552) (lf 125908377182341) (lf 125908377182341)) (node (lf 2023655) (lf 140748495478820) (lf 2023655) (lf 2023655)) (node (lf 3178789) (lf 9002893904764476096550) (lf 3178789) (lf 3178789)))) (node (node (node (lf 10134610055) (lf 3162467) (lf 9076861061328427384936) (lf 10134610055)) (node (lf 11745452175) (lf 105564659515436) (lf 11745452175) (lf 11745452175)) (node (lf 12396716473473078722576) (lf 7822338320538517733428) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 7986913395) (lf 140754334629998) (lf 7986913395) (lf 7986913395))) (node (node (lf 10671497359) (lf 11677319203) (lf 10671497359) (lf 10671497359)) (node (lf 135801968418967) (lf 16644669516) (lf 135801968418967) (lf 135801968418967)) (node (lf 1827037) (lf 8265105227498765598796) (lf 1827037) (lf 1827037)) (node (lf 140204310323383) (lf 882782497342423052) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 12282224791) (lf 100066497790006) (lf 12282224791) (lf 12282224791)) (node (lf 4228243487) (lf 136350045962270) (lf 4228243487) (lf 4228243487)) (node (lf 1892581) (lf 1130511268139532302) (lf 1892581) (lf 1892581)) (node (lf 3162371) (lf 82469278318614) (lf 3162371) (lf 3162371))) (node (node (lf 56628003282983) (lf 819734304535265296) (lf 56628003282983) (lf 56628003282983)) (node (lf 57729796874309) (lf 7084369473998944649260) (lf 57729796874309) (lf 57729796874309)) (node (lf 128108541542600) (lf 140748629696550) (lf 128108541542600) (lf 128108541542600)) (node (lf 3457325) (lf 1153056755678101542) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3440961) (lf 1071986461069115448) (lf 77978150488493595035746308)) (node (lf 57727112224777) (lf 9298113855443775946768) (lf 57727112224777) (lf 57727112224777)) (node (lf 15772262603) (lf 9371909854331165917228) (lf 15772262603) (lf 15772262603)) (node (lf 68726792429645) (lf 1062957274601717828) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 13490004101) (lf 3408241) (lf 13490004101) (lf 13490004101)) (node (lf 3691421747) (lf 138550143057966) (lf 3691421747) (lf 3691421747)) (node (lf 117112149942421) (lf 918834387058524214) (lf 117112149942421) (lf 117112149942421)) (node (lf 139104933028083) (lf 747672308692598792) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 9731956873) (lf 15033720928) (lf 9731956873) (lf 9731956873)) (node (lf 499755) (lf 17046683760) (lf 499755) (lf 499755)) (node (lf 8389369941) (lf 1135030259722092640) (lf 8389369941) (lf 8389369941)) (node (lf 2089211) (lf 747675608838094862) (lf 2089211) (lf 2089211))) (node (node (lf 34636696838159) (lf 9664004112) (lf 34636696838159) (lf 34636696838159)) (node (lf 1581247) (lf 1144013269854748712) (lf 1581247) (lf 1581247)) (node (lf 6778560549) (lf 140754333892628) (lf 6778560549) (lf 6778560549)) (node (lf 3326217) (lf 140748494667812) (lf 3326217) (lf 3326217)))) (node (node (node (lf 4630585349) (lf 3375437) (lf 9003056050843736145988) (lf 4630585349)) (node (lf 59926403915789) (lf 100066161770526) (lf 59926403915789) (lf 59926403915789)) (node (lf 112713566560397) (lf 8265060175009817395246) (lf 112713566560397) (lf 112713566560397)) (node (lf 1135037413930401964) (lf 127553751547992) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 9887797105876965343236) (lf 3375485) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 64324987297813) (lf 116560447045686) (lf 64324987297813) (lf 64324987297813)) (node (lf 12618104422856315822162) (lf 918839884616663104) (lf 12618104422856315822162) (lf 12618104422856315822162)) (node (lf 9298276040563618513108) (lf 8707745983091911983112) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 1220629) (lf 918821190502998046) (lf 1220629) (lf 1220629)) (node (lf 1466539) (lf 774706004842872862) (lf 1466539) (lf 1466539)) (node (lf 1843423) (lf 85221278613512) (lf 1843423) (lf 1843423)) (node (lf 9445872513899808129212) (lf 7231862348601457147924) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 1335331) (lf 783705503087001616) (lf 1335331) (lf 1335331)) (node (lf 97926681079912863791333380) (lf 136352864206888) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7047274535) (lf 1130511269615927332) (lf 7047274535) (lf 7047274535)) (node (lf 3326229) (lf 9003074047650059616292) (lf 3326229) (lf 3326229)))) (node (node (node (lf 13221666949) (lf 3342681) (lf 1108015258624950352) (lf 13221666949)) (node (lf 8707709974640019669132) (lf 13422362664) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 53331750395977) (lf 9297978767246163886132) (lf 53331750395977) (lf 53331750395977)) (node (lf 17114718383) (lf 140753058619496) (lf 17114718383) (lf 17114718383))) (node (node (lf 918828891447050372) (lf 9664225296) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 31339772698647) (lf 112163608428616) (lf 31339772698647) (lf 31339772698647)) (node (lf 1549291054346960968) (lf 954873079682203720) (lf 1549291054346960968) (lf 1549291054346960968)) (node (lf 136905775538391) (lf 9076437672385918910476) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 30238650327059) (lf 139648916504616) (lf 30238650327059) (lf 30238650327059)) (node (lf 12685058221) (lf 9371846796239801221150) (lf 12685058221) (lf 12685058221)) (node (lf 17248821471) (lf 85221547048972) (lf 17248821471) (lf 17248821471)) (node (lf 141304359002337) (lf 9003074038853966594068) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 88255274378863047984037892) (lf 7084333429808762830864) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1026937276696404100) (lf 136354475016232) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 57731139051561) (lf 137999849816102) (lf 57731139051561) (lf 57731139051561)) (node (lf 3326245) (lf 1062940778772955174) (lf 3326245) (lf 3326245)))) (node (node (node (lf 1237127) (lf 3342691) (lf 9076870070726705397868) (lf 1237127)) (node (lf 16040452263) (lf 117659287601196) (lf 16040452263) (lf 16040452263)) (node (lf 14295916691) (lf 1117009267900710964) (lf 14295916691) (lf 14295916691)) (node (lf 16577880275) (lf 630578718380752904) (lf 16577880275) (lf 16577880275))) (node (node (lf 10671480967) (lf 12080144436) (lf 10671480967) (lf 10671480967)) (node (lf 135801968320663) (lf 123159530176596) (lf 135801968320663) (lf 135801968320663)) (node (lf 1810587) (lf 136353132970060) (lf 1810587) (lf 1810587)) (node (lf 9372063017957968363702) (lf 1098955282677432332) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 14429905047) (lf 1144014371850010678) (lf 14429905047) (lf 14429905047)) (node (lf 12953575599) (lf 954857684640038952) (lf 12953575599) (lf 12953575599)) (node (lf 1925351) (lf 1062934733740933134) (lf 1925351) (lf 1925351)) (node (lf 3227907) (lf 1153049058022850582) (lf 3227907) (lf 3227907))) (node (node (lf 88859811120682653817520134) (lf 9298023783451228373008) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 57729259970569) (lf 7822284272944942678060) (lf 57729259970569) (lf 57729259970569)) (node (lf 7449976939) (lf 16844980280) (lf 7449976939) (lf 7449976939)) (node (lf 3408175) (lf 1071964470836232248) (lf 3408175) (lf 3408175))))) (node (node (node (node (lf 1335429) (lf 3547567) (lf 140753863868472) (lf 1335429)) (node (lf 1400875) (lf 1008885488885170192) (lf 1400875) (lf 1400875)) (node (lf 1679437) (lf 8264952088618760306734) (lf 1679437) (lf 1679437)) (node (lf 110016382146554406048989228) (lf 1130538759554515012) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 2885787659) (lf 3195253) (lf 2885787659) (lf 2885787659)) (node (lf 12282388627) (lf 109963242962996) (lf 12282388627) (lf 12282388627)) (node (lf 1098999269653364932) (lf 9298113876334496874550) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 139104664576181) (lf 8707610875103090622472) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 9731940489) (lf 917571) (lf 9731940489) (lf 9731940489)) (node (lf 516123) (lf 783713199668396062) (lf 516123) (lf 516123)) (node (lf 16980386013) (lf 129752774959212) (lf 16980386013) (lf 16980386013)) (node (lf 14020088513050675347548) (lf 78071231610894) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 10551960982613777399822) (lf 100065222246416) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 2105537) (lf 954863182198259752) (lf 2105537) (lf 2105537)) (node (lf 15638241477) (lf 1130511268676403222) (lf 15638241477) (lf 15638241477)) (node (lf 3162383) (lf 8781532974780047196196) (lf 3162383) (lf 3162383)))) (node (node (node (lf 2483200005) (lf 3539277) (lf 1153051260133146692) (lf 2483200005)) (node (lf 11068532865973856059404) (lf 116558836432926) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 1062970472097464516) (lf 8265096203806836424750) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 69826572574827) (lf 138004682096728) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 9887797121270329483268) (lf 3473789) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 134702322573477) (lf 16644489270) (lf 134702322573477) (lf 134702322573477)) (node (lf 14430134423) (lf 1117009268706017344) (lf 14430134423) (lf 14430134423)) (node (lf 9298262528114529304756) (lf 1062924286098538504) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 1243039678052057092) (lf 94560953106467) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 2056347) (lf 9371729702649489375262) (lf 2056347) (lf 2056347)) (node (lf 14967038111) (lf 1044920334828765192) (lf 14967038111) (lf 14967038111)) (node (lf 14093884496544902398014) (lf 747678907372978196) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 417827) (lf 954842291477217296) (lf 417827) (lf 417827)) (node (lf 125907840344261) (lf 963882476215304232) (lf 125907840344261) (lf 125907840344261)) (node (lf 13208400242012188368934) (lf 137999715860516) (lf 13208400242012188368934) (lf 13208400242012188368934)) (node (lf 3293463) (lf 882796790993584166) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1543577607) (lf 3539291) (lf 140753998102608) (lf 1543577607)) (node (lf 34637770711055) (lf 15033172008) (lf 34637770711055) (lf 34637770711055)) (node (lf 53331750395921) (lf 9298023803242437673012) (lf 53331750395921) (lf 53331750395921)) (node (lf 62129856913489) (lf 1099008061853302892) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 17043571204103) (lf 864780748316999696) (lf 17043571204103) (lf 17043571204103)) (node (lf 65424633258007) (lf 13422690376) (lf 65424633258007) (lf 65424633258007)) (node (lf 1007709) (lf 136352864534600) (lf 1007709) (lf 1007709)) (node (lf 140204444672183) (lf 675616915288408076) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 47832447049751) (lf 864786796906020910) (lf 47832447049751) (lf 47832447049751)) (node (lf 1564735) (lf 9371864810638310735902) (lf 1564735) (lf 1564735)) (node (lf 942181) (lf 1130531059214909452) (lf 942181) (lf 942181)) (node (lf 141304224751841) (lf 738672807629848598) (lf 141304224751841) (lf 141304224751841))) (node (node (lf 125906229502117) (lf 783705507516235792) (lf 125906229502117) (lf 125906229502117)) (node (lf 1646727) (lf 1144052852273938472) (lf 1646727) (lf 1646727)) (node (lf 108807456308923179341512744) (lf 137999850078246) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3260711) (lf 1107976775717814310) (lf 3260711) (lf 3260711)))) (node (node (node (lf 40133315338247) (lf 3211625) (lf 1153056760375722092) (lf 40133315338247)) (node (lf 131403384938639) (lf 138550008840236) (lf 131403384938639) (lf 131403384938639)) (node (lf 1089988771796639890) (lf 1008905280094470196) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 2007157) (lf 639585919246123016) (lf 2007157) (lf 2007157))) (node (node (lf 1187857) (lf 12886237248) (lf 1187857) (lf 1187857)) (node (lf 1107986125593821334) (lf 139652204838996) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1826971) (lf 963886876006727764) (lf 1826971) (lf 1826971)) (node (lf 136905775554793) (lf 1044912086343876620) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 7896026205551422750854) (lf 1144019869408149568) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 17114325175) (lf 954858784151683112) (lf 17114325175) (lf 17114325175)) (node (lf 1925283) (lf 1130485979774369812) (lf 1925283) (lf 1925283)) (node (lf 3350935) (lf 747687701855387684) (lf 3350935) (lf 3350935))) (node (node (lf 1035927981531652258) (lf 900799097828081680) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 57730333745161) (lf 7527172396562072010796) (lf 57730333745161) (lf 57730333745161)) (node (lf 15906726059) (lf 129752774836280) (lf 15906726059) (lf 15906726059)) (node (lf 3424567) (lf 5906235448) (lf 3424567) (lf 3424567)))))) (node (node (node (node (node (lf 90117) (lf 3359035) (lf 17180524600) (lf 90117)) (node (lf 22542605918217) (lf 8265060158517142978576) (lf 22542605918217) (lf 22542605918217)) (node (lf 15638012041) (lf 918828889500385324) (lf 15638012041) (lf 15638012041)) (node (lf 68727060930667) (lf 17180327963) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 79791760605864921497911300) (lf 3195245) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 105564794618000) (lf 109962840309806) (lf 105564794618000) (lf 105564794618000)) (node (lf 48933972254741) (lf 8265006136212335362102) (lf 48933972254741) (lf 48933972254741)) (node (lf 68727329169461) (lf 6125057697579801018376) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1224988445433233416) (lf 13690830915) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 35737953558569) (lf 139652339056726) (lf 35737953558569) (lf 35737953558569)) (node (lf 1663131) (lf 136353669840980) (lf 1663131) (lf 1663131)) (node (lf 140754200477940) (lf 9076861010750892507148) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 10067542152) (lf 954875282128011340) (lf 10067542152) (lf 10067542152)) (node (lf 1581121) (lf 819754091852234792) (lf 1581121) (lf 1581121)) (node (lf 7852597349) (lf 137998642053140) (lf 7852597349) (lf 7852597349)) (node (lf 3547567) (lf 1153012775078117412) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1335435) (lf 3293509) (lf 1107993268392165444) (lf 1335435)) (node (lf 11745468587) (lf 1143993478645940240) (lf 11745468587) (lf 11745468587)) (node (lf 59928820162573) (lf 7527136368864564609070) (lf 59928820162573) (lf 59928820162573)) (node (lf 139104127590605) (lf 138004279394384) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 11476787339) (lf 3211639) (lf 11476787339) (lf 11476787339)) (node (lf 31339638579237) (lf 12080513076) (lf 31339638579237) (lf 31339638579237)) (node (lf 1098999269653250196) (lf 7527172407557188288576) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 136905641205973) (lf 74772696727560) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 10134659219) (lf 17046986878) (lf 10134659219) (lf 10134659219)) (node (lf 1548459) (lf 1008893184392364062) (lf 1548459) (lf 1548459)) (node (lf 6510338135) (lf 738675560167014408) (lf 6510338135) (lf 6510338135)) (node (lf 141304224719085) (lf 1071934784022380558) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 1581215) (lf 117657408552976) (lf 1581215) (lf 1581215)) (node (lf 46734412161093) (lf 1144014369366392872) (lf 46734412161093) (lf 46734412161093)) (node (lf 16443547845) (lf 1130534358420930582) (lf 16443547845) (lf 16443547845)) (node (lf 3408145) (lf 1071946878650286116) (lf 3408145) (lf 3408145)))) (node (node (node (lf 10000343173) (lf 3424599) (lf 130849266401360) (lf 10000343173)) (node (lf 12684992677) (lf 138549069316126) (lf 12684992677) (lf 12684992677)) (node (lf 1062970472097415308) (lf 1117015864567922734) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 13503521126143666995246) (lf 17181925464) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 112709673787525) (lf 3408255) (lf 112709673787525) (lf 112709673787525)) (node (lf 846776247694688404) (lf 116561118134336) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 53332287348821) (lf 9371909865326282195008) (lf 53332287348821) (lf 53332287348821)) (node (lf 69826975162455) (lf 1062924286098604040) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 117110136283283) (lf 105564055535656) (lf 117110136283283) (lf 117110136283283)) (node (lf 8389140541) (lf 7379562407478526738462) (lf 8389140541) (lf 8389140541)) (node (lf 53332555800657) (lf 1130537656016338952) (lf 53332555800657) (lf 53332555800657)) (node (lf 141304358756543) (lf 882786896194338836) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 1351717) (lf 7084324422609508073488) (lf 1351717) (lf 1351717)) (node (lf 125908377247941) (lf 963886874261880872) (lf 125908377247941) (lf 125908377247941)) (node (lf 16577847527) (lf 1130534359360454692) (lf 16577847527) (lf 16577847527)) (node (lf 3473695) (lf 140748628885542) (lf 3473695) (lf 3473695)))) (node (node (node (lf 9597689991) (lf 3490145) (lf 1108015258624950360) (lf 9597689991)) (node (lf 11142328850567594852366) (lf 95669054717996) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 62128917192721) (lf 1117002670830846004) (lf 62128917192721) (lf 62128917192721)) (node (lf 1657386792662138960) (lf 140754334613612) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 9731956875) (lf 11543085091) (lf 9731956875) (lf 9731956875)) (node (lf 93696104730988573316399126) (lf 117661435084876) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 680011) (lf 954875278705459276) (lf 680011) (lf 680011)) (node (lf 140204310421687) (lf 1153011673955860492) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 12282159251) (lf 864791188510081078) (lf 12282159251) (lf 12282159251)) (node (lf 4228309039) (lf 1008893185466564638) (lf 4228309039) (lf 4228309039)) (node (lf 942187) (lf 140754333827084) (lf 942187) (lf 942187)) (node (lf 1157564759124213952) (lf 82469278122006) (lf 1157564759124213952) (lf 1157564759124213952))) (node (node (lf 8412526040113556504708) (lf 9297969740255699828752) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 126458200129670) (lf 8264952087519248678956) (lf 126458200129670) (lf 126458200129670)) (node (lf 136904835899593) (lf 1130534359494672422) (lf 136904835899593) (lf 136904835899593)) (node (lf 3309867) (lf 1153051258119880742) (lf 3309867) (lf 3309867))))) (node (node (node (node (lf 286727) (lf 3350935) (lf 1062977062656868408) (lf 286727)) (node (lf 57727112241161) (lf 9371864802941729341456) (lf 57727112241161) (lf 57727112241161)) (node (lf 7181279307) (lf 1117009267363840044) (lf 7181279307) (lf 7181279307)) (node (lf 68727060930637) (lf 107762542116932) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 9731907719) (lf 3244399) (lf 9731907719) (lf 9731907719)) (node (lf 12886327440) (lf 123156980039726) (lf 12886327440) (lf 12886327440)) (node (lf 102762089264516544363790356) (lf 900819988549009462) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 13724936101522781667380) (lf 8707601867903835865096) (lf 13724936101522781667380) (lf 13724936101522781667380))) (node (node (lf 79724190736521) (lf 14362632278) (lf 79724190736521) (lf 79724190736521)) (node (lf 1405158271937331240) (lf 139653010145376) (lf 1405158271937331240) (lf 1405158271937331240)) (node (lf 6510321741) (lf 1008923971792142422) (lf 6510321741) (lf 6510321741)) (node (lf 1024123) (lf 7231862345302922264590) (lf 1024123) (lf 1024123))) (node (node (lf 1269907) (lf 123156241973344) (lf 1269907) (lf 1269907)) (node (lf 175926223028284) (lf 954862082686615592) (lf 175926223028284) (lf 175926223028284)) (node (lf 7315693637) (lf 1130533258775068692) (lf 7315693637) (lf 7315693637)) (node (lf 3227913) (lf 1044925280483213348) (lf 3227913) (lf 3227913)))) (node (node (node (lf 872488965) (lf 3244363) (lf 1098986069003272260) (lf 872488965)) (node (lf 15772016811) (lf 94568603549726) (lf 15772016811) (lf 15772016811)) (node (lf 100344827939109294114947084) (lf 9371810776238875213870) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1135037413930598604) (lf 138005084799056) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 42334217707533) (lf 3449251) (lf 42334217707533) (lf 42334217707533)) (node (lf 64325255864357) (lf 105565330604086) (lf 64325255864357) (lf 64325255864357)) (node (lf 52232775720983) (lf 9371846814931498893376) (lf 52232775720983) (lf 52232775720983)) (node (lf 139104664461493) (lf 882780299124572168) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 14161207443) (lf 819744752982736926) (lf 14161207443) (lf 14161207443)) (node (lf 1564843) (lf 6420241643651337650206) (lf 1564843) (lf 1564843)) (node (lf 6376054815) (lf 85221278416904) (lf 6376054815) (lf 6376054815)) (node (lf 9445872513900345131228) (lf 7231799298206673846292) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 1843345) (lf 138548129792016) (lf 1843345) (lf 1843345)) (node (lf 55531042021381) (lf 954873077803057192) (lf 55531042021381) (lf 55531042021381)) (node (lf 1892455) (lf 1130494776941264932) (lf 1892455) (lf 1892455)) (node (lf 3195157) (lf 1062939679261392932) (lf 3195157) (lf 3195157)))) (node (node (node (lf 11074117765) (lf 3211609) (lf 1099005860212703312) (lf 11074117765)) (node (lf 15906349229) (lf 12080021544) (lf 15906349229) (lf 15906349229)) (node (lf 1826959) (lf 7379517383576880857140) (lf 1826959) (lf 1826959)) (node (lf 17114718439) (lf 1130537662458789992) (lf 17114718439) (lf 17114718439))) (node (node (lf 918813498284261508) (lf 3539327) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 9002857884217955877012) (lf 16644571200) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1549291054346977364) (lf 918844282663174216) (lf 1549291054346977364) (lf 1549291054346977364)) (node (lf 13798732086116386258998) (lf 9076861008551869251592) (lf 13798732086116386258998) (lf 13798732086116386258998))) (node (node (lf 117110136283269) (lf 10939662376) (lf 117110136283269) (lf 117110136283269)) (node (lf 12953559221) (lf 9298023791147809767454) (lf 12953559221) (lf 12953559221)) (node (lf 1585320401457348688) (lf 698136016963354636) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 9445881521099197104318) (lf 140747421122580) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 55528894341157) (lf 774698308261478416) (lf 55528894341157) (lf 55528894341157)) (node (lf 1026937276964864197) (lf 1144030862041055272) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 16577781927) (lf 140754334023716) (lf 16577781927) (lf 16577781927)) (node (lf 3195173) (lf 1153029267886997542) (lf 3195173) (lf 3195173)))) (node (node (node (lf 11208351879) (lf 3195235) (lf 1153051262549065832) (lf 11208351879)) (node (lf 16040452267) (lf 109962706092076) (lf 16040452267) (lf 16040452267)) (node (lf 5839167571) (lf 918833287546896436) (lf 5839167571) (lf 5839167571)) (node (lf 16577896691) (lf 1130538762775740532) (lf 16577896691) (lf 16577896691))) (node (node (lf 11745239183) (lf 11678277678) (lf 11745239183) (lf 11745239183)) (node (lf 105015642742935) (lf 138552156323916) (lf 105015642742935) (lf 105015642742935)) (node (lf 1810643) (lf 963882477960216652) (lf 1810643) (lf 1810643)) (node (lf 140204310192311) (lf 76971183112204) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 14429708439) (lf 136351656206390) (lf 14429708439) (lf 14429708439)) (node (lf 8523341871) (lf 1134993975838375966) (lf 8523341871) (lf 8523341871)) (node (lf 1925349) (lf 85221681266702) (lf 1925349) (lf 1925349)) (node (lf 3187075) (lf 1044917583902015510) (lf 3187075) (lf 3187075))) (node (node (lf 56628540153895) (lf 9297978747454954586128) (lf 56628540153895) (lf 56628540153895)) (node (lf 44535120437257) (lf 7822239236948668891180) (lf 44535120437257) (lf 44535120437257)) (node (lf 1117020816129425608) (lf 140754334040102) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3506477) (lf 107757508788280) (lf 3506477) (lf 3506477))))) (node (node (node (node (lf 1106053) (lf 3473729) (lf 1099008059235991608) (lf 1106053)) (node (lf 57728185999369) (lf 9371900831738748370960) (lf 57728185999369) (lf 57728185999369)) (node (lf 13758980235) (lf 1008900882047959084) (lf 13758980235) (lf 13758980235)) (node (lf 68726792429613) (lf 1130533261996294212) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 13490069641) (lf 3457393) (lf 13490069641) (lf 13490069641)) (node (lf 12282405043) (lf 139649654702126) (lf 12282405043) (lf 12282405043)) (node (lf 134705007206597) (lf 9371864823832450269238) (lf 134705007206597) (lf 134705007206597)) (node (lf 136905641320661) (lf 747672310303211528) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 9731956873) (lf 15033172035) (lf 9731956873) (lf 9731956873)) (node (lf 499739) (lf 16913465468) (lf 499739) (lf 499739)) (node (lf 8389369933) (lf 1144037459111051360) (lf 8389369933) (lf 8389369933)) (node (lf 2056435) (lf 1153012773601722382) (lf 2056435) (lf 2056435))) (node (node (lf 52228882882575) (lf 94567664025616) (lf 52228882882575) (lf 52228882882575)) (node (lf 17248559295) (lf 864791188308672552) (lf 17248559295) (lf 17248559295)) (node (lf 107598678076773038304034852) (lf 1130493676490096662) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3195149) (lf 882795692287361060) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1409392645) (lf 3391821) (lf 1153049061109858372) (lf 1409392645)) (node (lf 11068316684945203691532) (lf 105563719991326) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 130306960629957) (lf 918829989012013102) (lf 130306960629957) (lf 130306960629957)) (node (lf 9298226494919463764140) (lf 138004279394392) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 81000834017446539126980612) (lf 3391869) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 93089501971846011145191444) (lf 117659958689846) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 12617996333166656897046) (lf 1117004870659440704) (lf 12617996333166656897046) (lf 12617996333166656897046)) (node (lf 9298276040563618513076) (lf 1153029265873731592) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 46732801122323) (lf 1008895937332641822) (lf 46732801122323) (lf 46732801122323)) (node (lf 1466523) (lf 9297933719155262193694) (lf 1466523) (lf 1466523)) (node (lf 17114603743) (lf 137997836746760) (lf 17114603743) (lf 17114603743)) (node (lf 9335178535360133824700) (lf 738671708118220820) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 303139) (lf 810727101253877776) (lf 303139) (lf 303139)) (node (lf 97926681115941660810297348) (lf 1135017065582231592) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7986864231) (lf 90170356006948) (lf 7986864231) (lf 7986864231)) (node (lf 3162391) (lf 9076861023945032040484) (lf 3162391) (lf 3162391)))) (node (node (node (lf 13221798021) (lf 3359067) (lf 140753326932048) (lf 13221798021)) (node (lf 1433647) (lf 13690830888) (lf 1433647) (lf 1433647)) (node (lf 62127843418185) (lf 7527136372163099492404) (lf 62127843418185) (lf 62127843418185)) (node (lf 1144045712696983726) (lf 140754334580840) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 918828891648401540) (lf 89619861667856) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 65424767508519) (lf 116561655005256) (lf 65424767508519) (lf 65424767508519)) (node (lf 778333) (lf 9371900862525073948744) (lf 778333) (lf 778333)) (node (lf 136905775538359) (lf 1152999579327774732) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 47830836371475) (lf 819750800632234030) (lf 47830836371475) (lf 47830836371475)) (node (lf 16980091061) (lf 7822338308443889827870) (lf 16980091061) (lf 16980091061)) (node (lf 17248821469) (lf 137998105182220) (lf 17248821469) (lf 17248821469)) (node (lf 141304359002305) (lf 9076861015148939018260) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 88255274414891845003001860) (lf 7379481334988652527632) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1026937276964839556) (lf 1135030259721961512) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 62129453998121) (lf 1130511269750145062) (lf 62129453998121) (lf 62129453998121)) (node (lf 3162407) (lf 1071947978161913894) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1368199) (lf 3539301) (lf 1153052362329145452) (lf 1368199)) (node (lf 12819226767) (lf 123156845821996) (lf 12819226767) (lf 12819226767)) (node (lf 16309215443) (lf 9298113875234985246772) (lf 16309215443) (lf 16309215443)) (node (lf 16577880243) (lf 630578719991365640) (lf 16577880243) (lf 16577880243))) (node (node (lf 11745222791) (lf 12215148598) (lf 11745222791) (lf 11745222791)) (node (lf 855784546461073558) (lf 14227996756) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1827027) (lf 1135019264605814860) (lf 1827027) (lf 1827027)) (node (lf 9150697582724241866934) (lf 140746884055052) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 100615985488019) (lf 1144014369366499382) (lf 100615985488019) (lf 100615985488019)) (node (lf 17114341567) (lf 963864884028997672) (lf 17114341567) (lf 17114341567)) (node (lf 1990887) (lf 1130533258372415502) (lf 1990887) (lf 1990887)) (node (lf 3293443) (lf 9076861016248450646038) (lf 3293443) (lf 3293443))) (node (node (lf 88859811120685952352403462) (lf 9371810759746200797200) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 57730333810761) (lf 7896071249239915102252) (lf 57730333810761) (lf 57730333810761)) (node (lf 7315742763) (lf 16845045816) (lf 7315742763) (lf 7315742763)) (node (lf 3457327) (lf 1098986069003108408) (lf 3457327) (lf 3457327))))) (node (node (node (node (lf 1138823) (lf 3178821) (lf 107758045757508) (lf 1138823)) (node (lf 3154485291) (lf 1117015862554656784) (lf 3154485291) (lf 3154485291)) (node (lf 44535388921925) (lf 7084369475098456277038) (lf 44535388921925) (lf 44535388921925)) (node (lf 110016824868412175078228012) (lf 140754334285892) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 5033287691) (lf 3228021) (lf 5033287691) (lf 5033287691)) (node (lf 16308953267) (lf 112162266251316) (lf 16308953267) (lf 16308953267)) (node (lf 990909030104334484) (lf 1008906379606097974) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 134706483601589) (lf 9002758780282980319240) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 1187981) (lf 2031779) (lf 1187981) (lf 1187981)) (node (lf 417835) (lf 810734797835272222) (lf 417835) (lf 417835)) (node (lf 14832804045) (lf 698134917183275016) (lf 14832804045) (lf 14832804045)) (node (lf 14020088513050675347516) (lf 140747018272782) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 86441664369572064459407374) (lf 105562780467216) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 565315) (lf 1008906378532012072) (lf 565315) (lf 565315)) (node (lf 15638241445) (lf 137998776270870) (lf 15638241445) (lf 15638241445)) (node (lf 3211535) (lf 1153029267752779812) (lf 3211535) (lf 3211535)))) (node (node (node (lf 4630683653) (lf 3244369) (lf 1153052359644790852) (lf 4630683653)) (node (lf 11068532865973856010252) (lf 117658348077086) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 990904631520952460) (lf 954858786031042606) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 69826572574823) (lf 138005084799064) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 95117487743115) (lf 3506557) (lf 95117487743115) (lf 95117487743115)) (node (lf 134702322573461) (lf 138550679928886) (lf 134702322573461) (lf 134702322573461)) (node (lf 135804116164759) (lf 9298113881832055013440) (lf 135804116164759) (lf 135804116164759)) (node (lf 9298276040562678857908) (lf 1071931485487497224) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 10182981059645083369476) (lf 95668450738216) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 9224227824150015983770) (lf 7084360459103108497438) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 2089183) (lf 1130531058946473992) (lf 2089183) (lf 2089183)) (node (lf 14093884496544365527102) (lf 1153012774004375572) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 1351843) (lf 1008885487810969616) (lf 1351843) (lf 1351843)) (node (lf 112713432342661) (lf 1008918473160097832) (lf 112713432342661) (lf 112713432342661)) (node (lf 16040927463) (lf 1044925283906158628) (lf 16040927463) (lf 16040927463)) (node (lf 3326231) (lf 91264834273318) (lf 3326231) (lf 3326231)))) (node (node (node (lf 2617319431) (lf 3318163) (lf 1062977062656868440) (lf 2617319431)) (node (lf 61026049777679) (lf 917544) (lf 61026049777679) (lf 61026049777679)) (node (lf 62127843418129) (lf 7527172400960118521908) (lf 62127843418129) (lf 62127843418129)) (node (lf 62129722695761) (lf 1130537662727225452) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 25840603766799) (lf 1008895936393117712) (lf 25840603766799) (lf 25840603766799)) (node (lf 65424633159703) (lf 16644636744) (lf 65424633159703) (lf 65424633159703)) (node (lf 761883) (lf 1135017065582559304) (lf 761883) (lf 761883)) (node (lf 136905775440087) (lf 1153003977374351372) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 10256632915856606773254) (lf 1135002774548742190) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 4362592311) (lf 8265096195010743402526) (lf 4362592311) (lf 4362592311)) (node (lf 827459) (lf 1062934733606715404) (lf 827459) (lf 827459)) (node (lf 141304224751809) (lf 1153011674626949142) (lf 141304224751809) (lf 141304224751809))) (node (node (lf 810742502000967812) (lf 9371729694952907980816) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 15503909065) (lf 7084360466799689891884) (lf 15503909065) (lf 15503909065)) (node (lf 13282128667113555558440) (lf 1044926383417786406) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3309863) (lf 140748629147686) (lf 3309863) (lf 3309863)))) (node (node (node (lf 22541129293829) (lf 3228009) (lf 1153056760509939822) (lf 22541129293829)) (node (lf 8781505959233624260750) (lf 139649520484396) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1744981) (lf 1117015864970575924) (lf 1744981) (lf 1744981)) (node (lf 68727329415253) (lf 9076437670186895654920) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 9346855575561) (lf 12885450816) (lf 9346855575561) (lf 9346855575561)) (node (lf 1107989974220062870) (lf 123159664394326) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1728715) (lf 1008922872280514644) (lf 1728715) (lf 1728715)) (node (lf 141303956300009) (lf 1107962482066587660) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 1237141) (lf 918844286085726280) (lf 1237141) (lf 1237141)) (node (lf 12819226783) (lf 1008901980485435432) (lf 12819226783) (lf 12819226783)) (node (lf 1990819) (lf 1130493676355878932) (lf 1990819) (lf 1990819)) (node (lf 3375365) (lf 7231871364596804927524) (lf 3375365) (lf 3375365))) (node (node (lf 1035923583015338118) (lf 1117002668414926864) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 12101532535098593321028) (lf 900814490990870572) (lf 12101532535098593321028) (lf 12101532535098593321028)) (node (lf 16040943819) (lf 138004547862584) (lf 16040943819) (lf 16040943819)) (node (lf 3178809) (lf 127550328799288) (lf 3178809) (lf 3178809)))))) (node (node (node (node (node (lf 155653) (lf 3391803) (lf 134148203937848) (lf 155653)) (node (lf 57727112241189) (lf 918813496337596432) (lf 57727112241189) (lf 57727112241189)) (node (lf 128106595131529) (lf 7896161321232462676012) (lf 128106595131529) (lf 128106595131529)) (node (lf 68726792478797) (lf 17181139000) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 9740205152082650513412) (lf 3244397) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 12886327468) (lf 112161863598126) (lf 12886327468) (lf 12886327468)) (node (lf 64327403610133) (lf 864791191529979958) (lf 64327403610133) (lf 64327403610133)) (node (lf 64328208916533) (lf 738665109437841416) (lf 64328208916533) (lf 64328208916533))) (node (node (lf 1225023080250851340) (lf 14228414548) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 35737953542185) (lf 15033303136) (lf 35737953542185) (lf 35737953542185)) (node (lf 9224371956932425629850) (lf 1135023662652325972) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 136905708437736) (lf 666610815545278478) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 1269787) (lf 112157702848547) (lf 1269787) (lf 1269787)) (node (lf 1441187619047702584) (lf 864790088797028392) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 7047258181) (lf 137998642118676) (lf 7047258181) (lf 7047258181)) (node (lf 3383707) (lf 882795691481956388) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1335443) (lf 3342661) (lf 140750642348100) (lf 1335443)) (node (lf 11611234443) (lf 1144050654458658832) (lf 11611234443) (lf 11611234443)) (node (lf 59928551661581) (lf 7822284274044454305838) (lf 59928551661581) (lf 59928551661581)) (node (lf 139104127590573) (lf 129752774836304) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 7453250302387237781643) (lf 3252619) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 64324987412517) (lf 16644472884) (lf 64324987412517) (lf 64324987412517)) (node (lf 1761367) (lf 7822320312737077985344) (lf 1761367) (lf 1761367)) (node (lf 136905641205941) (lf 1044909887320424456) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 12013707411) (lf 17046683715) (lf 12013707411) (lf 12013707411)) (node (lf 1548443) (lf 86868935114782) (lf 1548443) (lf 1548443)) (node (lf 8523620447) (lf 1130493675550572552) (lf 8523620447) (lf 8523620447)) (node (lf 141304224719037) (lf 1107963581578215438) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 1843359) (lf 123154966773776) (lf 1843359) (lf 1843359)) (node (lf 46734143692805) (lf 1008911876090232872) (lf 46734143692805) (lf 46734143692805)) (node (lf 16443547813) (lf 1130538756467507222) (lf 16443547813) (lf 16443547813)) (node (lf 3457297) (lf 1098968476817162276) (lf 3457297) (lf 3457297)))) (node (node (node (lf 11074084997) (lf 3490135) (lf 134148203937872) (lf 11074084997)) (node (lf 11611185293) (lf 139648580960286) (lf 11611185293) (lf 11611185293)) (node (lf 1958091) (lf 9298167915131978907694) (lf 1958091) (lf 1958091)) (node (lf 17114718443) (lf 1062977065811017832) (lf 17114718443) (lf 17114718443))) (node (node (lf 112711552868493) (lf 3441023) (lf 112711552868493) (lf 112711552868493)) (node (lf 1098981675319574692) (lf 117660629778496) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 48934106603593) (lf 1008911877164236864) (lf 48934106603593) (lf 48934106603593)) (node (lf 69826975162423) (lf 140746615881736) (lf 69826975162423) (lf 69826975162423))) (node (node (lf 12147925125) (lf 109962102112296) (lf 12147925125) (lf 12147925125)) (node (lf 4094074925) (lf 7527136360068471586846) (lf 4094074925) (lf 4094074925)) (node (lf 12986944728738600517712) (lf 1130538755527983112) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 9445881521099734106334) (lf 81369766690836) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 29140078370853) (lf 7822194185559232315408) (lf 29140078370853) (lf 29140078370853)) (node (lf 117111747289221) (lf 116555749425192) (lf 117111747289221) (lf 117111747289221)) (node (lf 1958119) (lf 1130537657895387172) (lf 1958119) (lf 1958119)) (node (lf 3490079) (lf 882796791798988838) (lf 3490079) (lf 3490079)))) (node (node (node (lf 11208302727) (lf 3514795) (lf 140753326932056) (lf 11208302727)) (node (lf 11142328850567594819598) (lf 98967589650476) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 12396644407632368042000) (lf 9298059832039456702516) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 1657386792527921232) (lf 1130537662861443182) (lf 1657386792527921232) (lf 1657386792527921232))) (node (node (lf 96216999387271) (lf 11544059948) (lf 96216999387271) (lf 96216999387271)) (node (lf 100617327796375) (lf 123158993305676) (lf 100617327796375) (lf 100617327796375)) (node (lf 1007691) (lf 9298113888429124780108) (lf 1007691) (lf 1007691)) (node (lf 135805995245751) (lf 747674509326467084) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 14429642899) (lf 900819991971561526) (lf 14429642899) (lf 14429642899)) (node (lf 4228309023) (lf 9298167906335885885470) (lf 4228309023) (lf 4228309023)) (node (lf 942147) (lf 747682759824424974) (lf 942147) (lf 942147)) (node (lf 1157564758855778496) (lf 882787995705966614) (lf 1157564758855778496) (lf 1157564758855778496))) (node (node (lf 1368103) (lf 9371756716550672252944) (lf 1368103) (lf 1368103)) (node (lf 1646665) (lf 810742498443296812) (lf 1646665) (lf 1646665)) (node (lf 1117020816129425608) (lf 1130537658029604902) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3375405) (lf 1153052357631524902) (lf 3375405) (lf 3375405))))) (node (node (node (node (lf 548871) (lf 3375425) (lf 1071984262045827128) (lf 548871)) (node (lf 31338833158153) (lf 954842293356625936) (lf 31338833158153) (lf 31338833158153)) (node (lf 12175328511995280900106) (lf 9298113870836938735660) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 68727060930605) (lf 138001863344196) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 13490004103) (lf 3285391) (lf 13490004103) (lf 13490004103)) (node (lf 12886311056) (lf 11677859886) (lf 12886311056) (lf 12886311056)) (node (lf 102762974726248130400632852) (lf 1117002670965063734) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 13724904574675183108148) (lf 9002749773083725561864) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 9731956877) (lf 14362001475) (lf 9731956877) (lf 9731956877)) (node (lf 1405158271937314856) (lf 2031728) (lf 1405158271937314856) (lf 1405158271937314856)) (node (lf 8389402717) (lf 9298167937122211463254) (lf 8389402717) (lf 8389402717)) (node (lf 1040507) (lf 738668409583337486) (lf 1040507) (lf 1040507))) (node (node (lf 1269899) (lf 1144037461594194016) (lf 1269899) (lf 1269899)) (node (lf 175926223028280) (lf 1008905279020367912) (lf 175926223028280) (lf 175926223028280)) (node (lf 7852564549) (lf 1130537656821645332) (lf 7852564549) (lf 7852564549)) (node (lf 3260681) (lf 1062939679261130788) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1409359877) (lf 3293515) (lf 1107993268392230980) (lf 1409359877)) (node (lf 8633859947400709554314) (lf 95668115193886) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 100344827939109294114897932) (lf 7822320302841473335342) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1135037413930598572) (lf 17181139024) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 42334217674757) (lf 3187075) (lf 42334217674757) (lf 42334217674757)) (node (lf 64325255864341) (lf 109963377180726) (lf 64325255864341) (lf 64325255864341)) (node (lf 65426915254295) (lf 7822338327135587500096) (lf 65426915254295) (lf 65426915254295)) (node (lf 139104664330421) (lf 882780299661443080) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 14161436819) (lf 864780749256523806) (lf 14161436819) (lf 14161436819)) (node (lf 1564827) (lf 7527046288075924013086) (lf 1564827) (lf 1564827)) (node (lf 8523603999) (lf 137997836550152) (lf 8523603999) (lf 8523603999)) (node (lf 9445872513900345131196) (lf 675621313334919188) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 1843393) (lf 139647641436176) (lf 1843393) (lf 1843393)) (node (lf 97926681115943860034904130) (lf 963880277192015912) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 7449944167) (lf 90170355810340) (lf 7449944167) (lf 7449944167)) (node (lf 3277077) (lf 140748494929956) (lf 3277077) (lf 3277077)))) (node (node (node (lf 13221601413) (lf 3277145) (lf 1108013059601662032) (lf 13221601413)) (node (lf 15906218125) (lf 12214255656) (lf 15906218125) (lf 15906218125)) (node (lf 1958031) (lf 7527091336166825705524) (lf 1958031) (lf 1958031)) (node (lf 140203773452463) (lf 1130538761970434152) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 7527046280383705464964) (lf 1335363) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1098981675319459988) (lf 138551351017536) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 1549287205854937160) (lf 9298077857433082495048) (lf 1549287205854937160) (lf 1549287205854937160)) (node (lf 13798700558169410289718) (lf 1153051256106614792) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 954862087049461892) (lf 16644333608) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 12953559213) (lf 7822320294045380313118) (lf 12953559213) (lf 12953559213)) (node (lf 1585320401457315920) (lf 1130484879725854732) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 9408965512754617893054) (lf 140747421188116) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 55528357404677) (lf 6641611572038928285712) (lf 55528357404677) (lf 55528357404677)) (node (lf 954875284611965060) (lf 117655261069352) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 1892519) (lf 91263223513115) (lf 1892519) (lf 1892519)) (node (lf 3260709) (lf 91265371340838) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1171591) (lf 3228003) (lf 1153052362060709992) (lf 1171591)) (node (lf 12819226791) (lf 112161729380396) (lf 12819226791) (lf 12819226791)) (node (lf 14430150867) (lf 9298077846437966217268) (lf 14430150867) (lf 14430150867)) (node (lf 16443662547) (lf 140754334679156) (lf 16443662547) (lf 16443662547))) (node (node (lf 10671480971) (lf 11677491246) (lf 10671480971) (lf 10671480971)) (node (lf 135802505322663) (lf 139651667968076) (lf 135802505322663) (lf 135802505322663)) (node (lf 1810635) (lf 9298167931624653324364) (lf 1810635) (lf 1810635)) (node (lf 135805189939383) (lf 76971719983116) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 12282159239) (lf 1135007172595253302) (lf 12282159239) (lf 12282159239)) (node (lf 8523341855) (lf 900814488306286632) (lf 8523341855) (lf 8523341855)) (node (lf 1990885) (lf 137998239399950) (lf 1990885) (lf 1990885)) (node (lf 3195139) (lf 140747555340310) (lf 3195139) (lf 3195139))) (node (node (lf 88858040197222780681601030) (lf 7527136352371890192400) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 57730333745221) (lf 9297978762848117375020) (lf 57730333745221) (lf 57730333745221)) (node (lf 136355080093896) (lf 107762541953080) (lf 136355080093896) (lf 136355080093896)) (node (lf 3522861) (lf 107758045659192) (lf 3522861) (lf 3522861))))) (node (node (node (node (lf 1138821) (lf 3506497) (lf 1108015258624950328) (lf 1138821)) (node (lf 10920940896786378440740) (lf 1117010364996435984) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 1925323) (lf 9298167914032467279916) (lf 1925323) (lf 1925323)) (node (lf 68726792233005) (lf 1130534361507938372) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 900799099506311300) (lf 3482023) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 12148170899) (lf 100067638165556) (lf 12148170899) (lf 12148170899)) (node (lf 121510330671253) (lf 954863184077553718) (lf 121510330671253) (lf 121510330671253)) (node (lf 136905641320629) (lf 747672310840082440) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 1187983) (lf 917539) (lf 1187983) (lf 1187983)) (node (lf 1007677) (lf 17047683198) (lf 1007677) (lf 1007677)) (node (lf 15101305045) (lf 1135043460572610656) (lf 15101305045) (lf 15101305045)) (node (lf 2056427) (lf 882783596854050830) (lf 2056427) (lf 2056427))) (node (node (lf 10551816850382935736334) (lf 95667175669776) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 1581245) (lf 900819985864507432) (lf 1581245) (lf 1581245)) (node (lf 15906709733) (lf 1130494776001740822) (lf 15906709733) (lf 15906709733)) (node (lf 3293453) (lf 882795692824231972) (lf 3293453) (lf 3293453)))) (node (node (node (lf 2483134469) (lf 3457357) (lf 9003074065242245660740) (lf 2483134469)) (node (lf 11068532865973856059428) (lf 109961766567966) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 121509793800333) (lf 9371864819434403758126) (lf 121509793800333) (lf 121509793800333)) (node (lf 1135037413527748780) (lf 129752774836312) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 9887797121270329483274) (lf 3416479) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 93091568025198314593337380) (lf 123157516910646) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 12618104422856248672278) (lf 9298077853035035983936) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 9298276040563618382004) (lf 74772696924168) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 46732801122309) (lf 89620801781790) (lf 46732801122309) (lf 46732801122309)) (node (lf 2056371) (lf 8264925058224903012382) (lf 2056371) (lf 2056371)) (node (lf 1827031) (lf 85221278679048) (lf 1827031) (lf 1827031)) (node (lf 2089087) (lf 1153011674492731412) (lf 2089087) (lf 2089087))) (node (node (lf 319523) (lf 900799095143464976) (lf 319523) (lf 319523)) (node (lf 97926681115943859833552900) (lf 1144024264971190312) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7449927719) (lf 90168208523300) (lf 7449927719) (lf 7449927719)) (node (lf 3211543) (lf 1153051257985663012) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1105927) (lf 3391835) (lf 140753461166160) (lf 1105927)) (node (lf 25841409253391) (lf 14227767336) (lf 25841409253391) (lf 25841409253391)) (node (lf 44535388905489) (lf 8265006135112823734324) (lf 44535388905489) (lf 44535388905489)) (node (lf 62129856946281) (lf 1071986464089030764) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1171471) (lf 819744752043212816) (lf 1171471) (lf 1171471)) (node (lf 65424767508503) (lf 117661166649416) (lf 65424767508503) (lf 65424767508503)) (node (lf 761939) (lf 963880278936961096) (lf 761939) (lf 761939)) (node (lf 140204444672231) (lf 666609714423037964) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 30238650327047) (lf 819750794189783086) (lf 30238650327047) (lf 30238650327047)) (node (lf 16980091053) (lf 918821192918990878) (lf 16980091053) (lf 16980091053)) (node (lf 140752589668572) (lf 85221547114508) (lf 140752589668572) (lf 140752589668572)) (node (lf 141304358969569) (lf 1153055654958497812) (lf 141304358969569) (lf 141304358969569))) (node (node (lf 88255274414894044026257412) (lf 7527055287578597376016) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1761481) (lf 1144037459110920232) (lf 1761481) (lf 1761481)) (node (lf 13282160193960349040712) (lf 91269867634726) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3211559) (lf 1098969576328790054) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1122313) (lf 3424615) (lf 9076897092324469669996) (lf 1122313)) (node (lf 16040583343) (lf 11543642156) (lf 16040583343) (lf 16040583343)) (node (lf 14430134419) (lf 8265105214304626065460) (lf 14430134419) (lf 14430134419)) (node (lf 16309182643) (lf 9076428662987640897544) (lf 16309182643) (lf 16309182643))) (node (node (lf 11745353871) (lf 12214362166) (lf 11745353871) (lf 11745353871)) (node (lf 1107989974220161190) (lf 16644735060) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1827019) (lf 1144026463994773580) (lf 1827019) (lf 1827019)) (node (lf 9372058511608756486326) (lf 882782498684698636) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 118209782145171) (lf 105564055928896) (lf 118209782145171) (lf 118209782145171)) (node (lf 12819292335) (lf 1008900880973791272) (lf 12819292335) (lf 12819292335)) (node (lf 1892515) (lf 140747891392526) (lf 1892515) (lf 1892515)) (node (lf 3318163) (lf 1153051257046138902) (lf 3318163) (lf 3318163))) (node (node (lf 100617059360903) (lf 7527172381168909221904) (lf 100617059360903) (lf 100617059360903)) (node (lf 48933703852041) (lf 8265006130714777223212) (lf 48933703852041) (lf 48933703852041)) (node (lf 16040960235) (lf 127553751547960) (lf 16040960235) (lf 16040960235)) (node (lf 3391797) (lf 1107993268392067128) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 1204359) (lf 3195205) (lf 1044942872669454404) (lf 1204359)) (node (lf 3020251147) (lf 9298167898639304491024) (lf 3020251147) (lf 3020251147)) (node (lf 59928820162635) (lf 8264961095818015064110) (lf 59928820162635) (lf 59928820162635)) (node (lf 139104127639757) (lf 10402594896) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 9597722763) (lf 3277173) (lf 9597722763) (lf 9597722763)) (node (lf 16308920467) (lf 116560312827956) (lf 16308920467) (lf 16308920467)) (node (lf 1098999269653364884) (lf 1117015865104793654) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 139104933028069) (lf 1153012773199069192) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 1187977) (lf 2031683) (lf 1187977) (lf 1187977)) (node (lf 94905178124558540946620442) (lf 900806791724859422) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 16980353237) (lf 1130480481410842632) (lf 16980353237) (lf 16980353237)) (node (lf 14020088513050675216444) (lf 882783597659455502) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 10671546511) (lf 109960827043856) (lf 10671546511) (lf 10671546511)) (node (lf 614467) (lf 100063074762792) (lf 614467) (lf 614467)) (node (lf 16443613413) (lf 137998776336406) (lf 16443613413) (lf 16443613413)) (node (lf 3244303) (lf 90165859713060) (lf 3244303) (lf 3244303)))) (node (node (node (lf 4630814725) (lf 3391829) (lf 1153055658179723332) (lf 4630814725)) (node (lf 11611234469) (lf 123155906297886) (lf 11611234469) (lf 11611234469)) (node (lf 1062962225558880396) (lf 8265105211006091182126) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 69826572574767) (lf 138005219033176) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 112709673787531) (lf 3539325) (lf 112709673787531) (lf 112709673787531)) (node (lf 103915996881045) (lf 139650191573046) (lf 103915996881045) (lf 103915996881045)) (node (lf 16577716439) (lf 9371900858127027437632) (lf 16577716439) (lf 16577716439)) (node (lf 2023543) (lf 1107960283043332104) (lf 2023543) (lf 2023543))) (node (node (lf 1243039680132456452) (lf 98959536488483) (lf 1243039680132456452) (lf 1243039680132456452)) (node (lf 1548349) (lf 8264952079822667284510) (lf 1548349) (lf 1548349)) (node (lf 1826975) (lf 1062934733338279944) (lf 1826975) (lf 1826975)) (node (lf 115457101795695841518534718) (lf 882786895388934164) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 1368227) (lf 79172353720336) (lf 1368227) (lf 1368227)) (node (lf 125908377215173) (lf 112157702848552) (lf 125908377215173) (lf 125908377215173)) (node (lf 16577798375) (lf 1130531060825522212) (lf 16577798375) (lf 16577798375)) (node (lf 3359007) (lf 91265371144230) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1543626759) (lf 3375457) (lf 1099005860212703320) (lf 1543626759)) (node (lf 61027123585039) (lf 2031656) (lf 61027123585039) (lf 61027123585039)) (node (lf 62128917192777) (lf 7822320306140008218676) (lf 62128917192777) (lf 62128917192777)) (node (lf 1657386792662171752) (lf 1108015261108060268) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 25840603750411) (lf 10940039198) (lf 25840603750411) (lf 25840603750411)) (node (lf 93694038668630720082395158) (lf 138551887888456) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 778315) (lf 1135043458961997896) (lf 778315) (lf 778315)) (node (lf 136905775440055) (lf 738667308461096972) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 10256777044238822162438) (lf 1144009973803499566) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 4362592303) (lf 954849989938020382) (lf 4362592303) (lf 4362592303)) (node (lf 827427) (lf 1130533258238197772) (lf 827427) (lf 827427)) (node (lf 141303956119745) (lf 747680006884605974) (lf 141303956119745) (lf 141303956119745))) (node (node (lf 1026919682631049378) (lf 6715425569931664982032) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 14430052487) (lf 7379508371979579588652) (lf 14430052487) (lf 14430052487)) (node (lf 13282160193960348811304) (lf 1130531060959739942) (lf 13282160193960348811304) (lf 13282160193960348811304)) (node (lf 3326247) (lf 1153049059096592422) (lf 3326247) (lf 3326247)))) (node (node (node (lf 40134926016521) (lf 3260777) (lf 40134926016521) (lf 40134926016521)) (node (lf 12953444525) (lf 98967723868206) (lf 12953444525) (lf 12953444525)) (node (lf 64327403610195) (lf 9298167918430513791028) (lf 64327403610195) (lf 64327403610195)) (node (lf 68727329415221) (lf 1152999579059339272) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 44531361898509) (lf 13422362659) (lf 44531361898509) (lf 44531361898509)) (node (lf 9076653868811560468630) (lf 14362214486) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 2056403) (lf 1117015867118059604) (lf 2056403) (lf 2056403)) (node (lf 141303956283625) (lf 140746884251660) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 10134659209) (lf 963880277192015907) (lf 10134659209) (lf 10134659209)) (node (lf 17114325167) (lf 95665028186152) (lf 17114325167) (lf 17114325167)) (node (lf 1089999768121016482) (lf 1130494775867523092) (lf 1089999768121016482) (lf 1089999768121016482)) (node (lf 3416479) (lf 747687703466000420) (lf 3416479) (lf 3416479))) (node (node (lf 1035927981061849222) (lf 9298059812248247402512) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 12101532535098593320968) (lf 1117002670293975084) (lf 12101532535098593320968) (lf 12101532535098593320968)) (node (lf 16040943787) (lf 138004682096696) (lf 16040943787) (lf 16040943787)) (node (lf 3211577) (lf 129749620490296) (lf 3211577) (lf 3211577)))))) (node (node (node (node (node (lf 286725) (lf 3473723) (lf 135247849783352) (lf 286725)) (node (lf 31338833174537) (lf 1117004867438215184) (lf 31338833174537) (lf 31338833174537)) (node (lf 127556839309448) (lf 8265096202707324796972) (lf 127556839309448) (lf 127556839309448)) (node (lf 68726792478765) (lf 17181925432) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 9740205152083120300038) (lf 3162479) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 11678351504) (lf 116559910174766) (lf 11678351504) (lf 11678351504)) (node (lf 64327135043605) (lf 9298023804341949300790) (lf 64327135043605) (lf 64327135043605)) (node (lf 13724936101522781798484) (lf 738665111048454152) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 1225023080250851336) (lf 14227767363) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 1405158271937331252) (lf 16644833376) (lf 1405158271937331252) (lf 1405158271937331252)) (node (lf 1810525) (lf 1144030862041284692) (lf 1810525) (lf 1810525)) (node (lf 140754200477928) (lf 675618014800035854) (lf 140754200477928) (lf 140754200477928))) (node (node (lf 253979) (lf 116559172206676) (lf 253979) (lf 253979)) (node (lf 1441187619047702584) (lf 900818886352863272) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 7047258149) (lf 1130531059751780372) (lf 7047258149) (lf 7047258149)) (node (lf 3178761) (lf 90165322645540) (lf 3178761) (lf 3178761)))) (node (node (node (lf 729663413244969092) (lf 3457353) (lf 1044942872669519940) (lf 729663413244969092)) (node (lf 15772000427) (lf 9372080975723843518480) (lf 15772000427) (lf 15772000427)) (node (lf 100344827939109294114947140) (lf 7896071250339426730030) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 130307497500845) (lf 138004547862608) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 1155085) (lf 3309943) (lf 1155085) (lf 1155085)) (node (lf 64324987412501) (lf 138550545711156) (lf 64324987412501) (lf 64324987412501)) (node (lf 65426915254355) (lf 900825486107148352) (lf 65426915254355) (lf 65426915254355)) (node (lf 136905641074869) (lf 1062924286098341896) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 14161191059) (lf 89620801191966) (lf 14161191059) (lf 14161191059)) (node (lf 2056381) (lf 136350045372446) (lf 2056381) (lf 2056381)) (node (lf 6510338079) (lf 747682759421771784) (lf 6510338079) (lf 6510338079)) (node (lf 141304224522429) (lf 140747018469390) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 15101075615) (lf 9664593936) (lf 15101075615) (lf 15101075615)) (node (lf 55531042086981) (lf 105560632983592) (lf 55531042086981) (lf 55531042086981)) (node (lf 15369543845) (lf 140754333909014) (lf 15369543845) (lf 15369543845)) (node (lf 3522833) (lf 1107975676206120996) (lf 3522833) (lf 3522833)))) (node (node (node (lf 13221568645) (lf 3539287) (lf 17180590160) (lf 13221568645)) (node (lf 15906218149) (lf 11543085096) (lf 15906218149) (lf 15906218149)) (node (lf 1663119) (lf 9371954891426951331886) (lf 1663119) (lf 1663119)) (node (lf 140203773485231) (lf 1130533264412213352) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 112711552835717) (lf 3473791) (lf 112711552835717) (lf 112711552835717)) (node (lf 1098981675319574676) (lf 123158187999296) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 53332287348809) (lf 9298167925027583557696) (lf 53332287348809) (lf 53332287348809)) (node (lf 69826975031351) (lf 8707908112678497615880) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 14295408773) (lf 112155286634531) (lf 14295408773) (lf 14295408773)) (node (lf 8389107765) (lf 7896071241543333707806) (lf 8389107765) (lf 8389107765)) (node (lf 12986944728738600517712) (lf 140747891343368) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 9445881521099734106302) (lf 1062930883168305172) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 29139809902597) (lf 7895981161854204739600) (lf 29139809902597) (lf 29139809902597)) (node (lf 125907840311429) (lf 136353669611560) (lf 125907840311429) (lf 125907840311429)) (node (lf 16040911015) (lf 1130538757407031332) (lf 16040911015) (lf 16040911015)) (node (lf 3522847) (lf 8560172046994641551398) (lf 3522847) (lf 3522847)))) (node (node (node (lf 1122439) (lf 3539297) (lf 140753863868504) (lf 1122439)) (node (lf 11745452199) (lf 100067101294636) (lf 11745452199) (lf 11745452199)) (node (lf 12396716465226405969936) (lf 9371846808334429126708) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 1990771) (lf 1130538762373087342) (lf 1990771) (lf 1990771))) (node (node (lf 9731956871) (lf 11543273516) (lf 9731956871) (lf 9731956871)) (node (lf 135801968418983) (lf 13691125836) (lf 135801968418983) (lf 135801968418983)) (node (lf 104576584825608356753915930) (lf 9371900864724097204300) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 140204310323415) (lf 1153012773467504652) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 10671546503) (lf 900819985864613942) (lf 10671546503) (lf 10671546503)) (node (lf 8523341879) (lf 9371954882630858309662) (lf 8523341879) (lf 8523341879)) (node (lf 106994141370981130044981282) (lf 1130494775464869902) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 1157563659344150720) (lf 1153029266813255702) (lf 1157563659344150720) (lf 1157563659344150720))) (node (node (lf 30239724216359) (lf 7379517363785671557136) (lf 30239724216359) (lf 30239724216359)) (node (lf 48933703852101) (lf 9297969755648862617644) (lf 48933703852101) (lf 48933703852101)) (node (lf 136355080093924) (lf 1130538757541249062) (lf 136355080093924) (lf 136355080093924)) (node (lf 3391789) (lf 1153055656166457382) (lf 3391789) (lf 3391789))))) (node (node (node (node (lf 548883) (lf 3408193) (lf 140753058463800) (lf 548883)) (node (lf 57728185999397) (lf 1117009265484791824) (lf 57728185999397) (lf 57728185999397)) (node (lf 1679563) (lf 9371900847131911159852) (lf 1679563) (lf 1679563)) (node (lf 62129722466349) (lf 1130531062973005892) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 9731907717) (lf 3375473) (lf 9731907717) (lf 9731907717)) (node (lf 1466419) (lf 16644423726) (lf 1466419) (lf 1466419)) (node (lf 134704470319301) (lf 9371846809433940754486) (lf 134704470319301) (lf 134704470319301)) (node (lf 13724936101521842143284) (lf 1153011673687425032) (lf 13724936101521842143284) (lf 13724936101521842143284))) (node (node (lf 9731956877) (lf 15033172003) (lf 9731956877) (lf 9731956877)) (node (lf 516157) (lf 16912449648) (lf 516157) (lf 516157)) (node (lf 6241820749) (lf 136353804058710) (lf 6241820749) (lf 6241820749)) (node (lf 2072827) (lf 747675607227482126) (lf 2072827) (lf 2072827))) (node (node (lf 1302559) (lf 86871082516496) (lf 1302559) (lf 1302559)) (node (lf 175926223011896) (lf 1135006070465789992) (lf 175926223011896) (lf 175926223011896)) (node (lf 7852564517) (lf 140747891441684) (lf 7852564517) (lf 7852564517)) (node (lf 3293449) (lf 1098968476816965668) (lf 3293449) (lf 3293449)))) (node (node (node (lf 2483101701) (lf 3342667) (lf 140750642413636) (lf 2483101701)) (node (lf 1417261) (lf 98966650126366) (lf 1417261) (lf 1417261)) (node (lf 130305886871749) (lf 7896125293534955274286) (lf 130305886871749) (lf 130305886871749)) (node (lf 1067481769849749676) (lf 17181925456) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 9887652990688889487364) (lf 3219847) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 64325524299797) (lf 112162400469046) (lf 64325524299797) (lf 64325524299797)) (node (lf 65426781003799) (lf 8265060184905422045248) (lf 65426781003799) (lf 65426781003799)) (node (lf 134705544077493) (lf 8560172030501967134728) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 7748434236364146507923) (lf 918823944785068062) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 2056383) (lf 8264916051025648255006) (lf 2056383) (lf 2056383)) (node (lf 15101321431) (lf 1130511267736879112) (lf 15101321431) (lf 15101321431)) (node (lf 9445872513900345000124) (lf 1153003977911222292) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 123158188507280) (lf 6420178585559972954128) (lf 123158188507280) (lf 123158188507280)) (node (lf 97926090784102505085681668) (lf 109958679560232) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 7986815079) (lf 137999715598372) (lf 7986815079) (lf 7986815079)) (node (lf 3293461) (lf 1153049058962374692) (lf 3293461) (lf 3293461)))) (node (node (node (lf 11074183301) (lf 3293529) (lf 140753058463824) (lf 11074183301)) (node (lf 130303739076749) (lf 12885426216) (lf 130303739076749) (lf 130303739076749)) (node (lf 130856783528078) (lf 8264961099116549947444) (lf 130856783528078) (lf 130856783528078)) (node (lf 16040911023) (lf 140753058463771) (lf 16040911023) (lf 16040911023))) (node (node (lf 918828891648401546) (lf 10939924496) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 1499191) (lf 139650862661696) (lf 1499191) (lf 1499191)) (node (lf 1549291054346977352) (lf 9371864833728054919240) (lf 1549291054346977352) (lf 1549291054346977352)) (node (lf 140204444672243) (lf 1153055654153191432) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 1237015) (lf 138549404860456) (lf 1237015) (lf 1237015)) (node (lf 16980123837) (lf 8265042151815214858270) (lf 16980123837) (lf 16980123837)) (node (lf 1585320401323098192) (lf 1130511268005314572) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 141304359002361) (lf 1153049057888632852) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 88253503491431971867082756) (lf 6715398548333900709904) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1026932878649892996) (lf 123152819290152) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 1908841) (lf 91269867438118) (lf 1908841) (lf 1908841)) (node (lf 3309861) (lf 1044926379995037734) (lf 3309861) (lf 3309861)))) (node (node (node (lf 11208417415) (lf 3309923) (lf 1153056760107286632) (lf 11208417415)) (node (lf 11745419407) (lf 116559775957036) (lf 11745419407) (lf 11745419407)) (node (lf 16309199059) (lf 954862084565925940) (lf 16309199059) (lf 16309199059)) (node (lf 16443662515) (lf 140754334695542) (lf 16443662515) (lf 16443662515))) (node (node (lf 11745222795) (lf 12080930868) (lf 11745222795) (lf 11745222795)) (node (lf 135802505322647) (lf 117661971955796) (lf 135802505322647) (lf 135802505322647)) (node (lf 2056413) (lf 9371954907919625748556) (lf 2056413) (lf 2056413)) (node (lf 9372063017957968363734) (lf 1062926485121597452) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 14429642887) (lf 1135007169977540662) (lf 14429642887) (lf 14429642887)) (node (lf 12953575607) (lf 918828887084204072) (lf 12953575607) (lf 12953575607)) (node (lf 1876131) (lf 1130531059349127182) (lf 1876131) (lf 1876131)) (node (lf 3219847) (lf 140747555405846) (lf 3219847) (lf 3219847))) (node (node (lf 88859811084653856798556166) (lf 864770300809052176) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 48933166948361) (lf 7527136367765052981292) (lf 48933166948361) (lf 48933166948361)) (node (lf 136355080077512) (lf 138001863180344) (lf 136355080077512) (lf 136355080077512)) (node (lf 3359023) (lf 1062957271447273528) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 1204357) (lf 3522881) (lf 140753326932024) (lf 1204357)) (node (lf 10920940888539839889416) (lf 9298122862643030704144) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 1663115) (lf 9371954890327439704108) (lf 1663115) (lf 1663115)) (node (lf 110016824881924623630630988) (lf 1130537660042870852) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 1006739467) (lf 3539313) (lf 1006739467) (lf 1006739467)) (node (lf 16308936883) (lf 105565196386356) (lf 16308936883) (lf 16308936883)) (node (lf 134704470204565) (lf 1117009268034928694) (lf 134704470204565) (lf 134704470204565)) (node (lf 139104664576213) (lf 8560036922513145774088) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 9731940489) (lf 1335408) (lf 9731940489) (lf 9731940489)) (node (lf 516139) (lf 139654889193596) (lf 516139) (lf 516139)) (node (lf 15101305037) (lf 9372081019704308629600) (lf 15101305037) (lf 15101305037)) (node (lf 2072701) (lf 78070694739982) (lf 2072701) (lf 2072701))) (node (node (lf 10551960982613777399830) (lf 98965710602256) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 17248559293) (lf 918834384642424872) (lf 17248559293) (lf 17248559293)) (node (lf 16443580645) (lf 137998776074262) (lf 16443580645) (lf 16443580645)) (node (lf 3326221) (lf 8707745998485074772004) (lf 3326221) (lf 3326221)))) (node (node (node (lf 4630618117) (lf 3490125) (lf 9076861041537218084932) (lf 4630618117)) (node (lf 11068532857727317475340) (lf 112160789856286) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 130305886822541) (lf 7896161322331974303790) (lf 130305886822541) (lf 130305886822541)) (node (lf 1957999) (lf 138004547862616) (lf 1957999) (lf 1957999))) (node (node (lf 9887797121270128132100) (lf 3441021) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 99517816152213) (lf 12214730806) (lf 99517816152213) (lf 99517816152213)) (node (lf 16577650899) (lf 954868681635692608) (lf 16577650899) (lf 16577650899)) (node (lf 9150688575524852891828) (lf 1044909887320621064) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 1243022085866012676) (lf 1144003926154002462) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 2056363) (lf 783713204097630238) (lf 2056363) (lf 2056363)) (node (lf 17114587351) (lf 137997836812296) (lf 17114587351) (lf 17114587351)) (node (lf 14093884496544902529086) (lf 7231871355800711905300) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 352291) (lf 918813493921382416) (lf 352291) (lf 352291)) (node (lf 117111747322053) (lf 954875276826345512) (lf 117111747322053) (lf 117111747322053)) (node (lf 7986798631) (lf 137999715794980) (lf 7986798631) (lf 7986798631)) (node (lf 3277079) (lf 1153055656032239652) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1006706695) (lf 3490139) (lf 140753863868496) (lf 1006706695)) (node (lf 61026049810471) (lf 14362001448) (lf 61026049810471) (lf 61026049810471)) (node (lf 62128917192781) (lf 864790092018352180) (lf 62128917192781) (lf 62128917192781)) (node (lf 62129856946257) (lf 1130534364192292972) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 17043571204107) (lf 819734301515366416) (lf 17043571204107) (lf 17043571204107)) (node (lf 65424633258023) (lf 123158724870216) (lf 65424633258023) (lf 65424633258023)) (node (lf 761931) (lf 9371909869724328706120) (lf 761931) (lf 761931)) (node (lf 140204444672215) (lf 666609716033650700) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 47830836371463) (lf 864786790262095907) (lf 47830836371463) (lf 47830836371463)) (node (lf 1135012671898681516) (lf 9298077834343338311710) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 843877) (lf 137998105247756) (lf 843877) (lf 843877)) (node (lf 141304358969537) (lf 7231862349700968775702) (lf 141304358969537) (lf 141304358969537))) (node (node (lf 99517413499013) (lf 7822203192758487072784) (lf 99517413499013) (lf 99517413499013)) (node (lf 1892553) (lf 139646433361960) (lf 1892553) (lf 1892553)) (node (lf 13282160193960349040680) (lf 137999850012710) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3227943) (lf 140748629082150) (lf 3227943) (lf 3227943)))) (node (node (node (lf 22541129293831) (lf 3178857) (lf 1153055660864077932) (lf 22541129293831)) (node (lf 16040452239) (lf 16644407340) (lf 16040452239) (lf 16040452239)) (node (lf 16309182611) (lf 9298122882434240004148) (lf 16309182611) (lf 16309182611)) (node (lf 9224480056519836713138) (lf 1152998479547695112) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 6420178585566483398790) (lf 12885426211) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 1107989974220161174) (lf 138552693194836) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 2056415) (lf 9372081008709192351820) (lf 2056415) (lf 2056415)) (node (lf 141303956300021) (lf 76971720179724) (lf 141303956300021) (lf 141303956300021))) (node (node (lf 118209782210711) (lf 1135012670153392192) (lf 118209782210711) (lf 118209782210711)) (node (lf 12819292319) (lf 900815587817930792) (lf 12819292319) (lf 12819292319)) (node (lf 1990891) (lf 140754333843470) (lf 1990891) (lf 1990891)) (node (lf 3326211) (lf 1153052356557783062) (lf 3326211) (lf 3326211))) (node (node (lf 127005875364007) (lf 7822320286348798918672) (lf 127005875364007) (lf 127005875364007)) (node (lf 57729796874249) (lf 864785693971841068) (lf 57729796874249) (lf 57729796874249)) (node (lf 15906726091) (lf 138004279394360) (lf 15906726091) (lf 15906726091)) (node (lf 3359031) (lf 140750642249784) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 1335431) (lf 3227973) (lf 1062957271447371844) (lf 1335431)) (node (lf 7181017131) (lf 136349106438160) (lf 7181017131) (lf 7181017131)) (node (lf 59928820162629) (lf 819750797209681966) (lf 59928820162629) (lf 59928820162629)) (node (lf 139104127639725) (lf 16845045840) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 11476770955) (lf 3342709) (lf 11476770955) (lf 11476770955)) (node (lf 8929043885775664726162) (lf 117659824472116) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1098995421161226388) (lf 9298167919530025418806) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 139104933028053) (lf 882780298319167496) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 1204243) (lf 16912769148) (lf 1204243) (lf 1204243)) (node (lf 1564861) (lf 918821190502776862) (lf 1564861) (lf 1564861)) (node (lf 16980353229) (lf 698136016694919176) (lf 16980353229) (lf 16980353229)) (node (lf 14020088513050138345532) (lf 78071231807502) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 8191210140077751713934) (lf 112159850332176) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 680003) (lf 136351656099880) (lf 680003) (lf 680003)) (node (lf 15906676933) (lf 1130531059885998102) (lf 15906676933) (lf 15906676933)) (node (lf 3260687) (lf 1044925280483409956) (lf 3260687) (lf 3260687)))) (node (node (node (lf 78582687194285503361908741) (lf 3359063) (lf 127550328864848) (lf 78582687194285503361908741)) (node (lf 11611234445) (lf 10604118046) (lf 11611234445) (lf 11611234445)) (node (lf 1062970472097464460) (lf 963865985285799982) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 69826438324271) (lf 17181139032) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 112711552835723) (lf 3359103) (lf 112711552835723) (lf 112711552835723)) (node (lf 134702859460757) (lf 109964048269376) (lf 134702859460757) (lf 134702859460757)) (node (lf 16577650839) (lf 963875880890449984) (lf 16577650839) (lf 16577650839)) (node (lf 69826975260759) (lf 140746615816200) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 12147925139) (lf 98966985670696) (lf 12147925139) (lf 12147925139)) (node (lf 4362575925) (lf 8264961087021922041886) (lf 4362575925) (lf 4362575925)) (node (lf 17114587295) (lf 1130533257969762312) (lf 17114587295) (lf 17114587295)) (node (lf 141304358953199) (lf 81369229623316) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 1400995) (lf 136349105848336) (lf 1400995) (lf 1400995)) (node (lf 117111478853765) (lf 1135019264605519912) (lf 117111478853765) (lf 117111478853765)) (node (lf 1908967) (lf 1062939682415673380) (lf 1908967) (lf 1908967)) (node (lf 3408159) (lf 1044926379994841126) (lf 3408159) (lf 3408159)))) (node (node (node (lf 2617368583) (lf 3408225) (lf 140753058463832) (lf 2617368583)) (node (lf 11142112669538808283150) (lf 16912449576) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 53331750363153) (lf 7896107282434980642868) (lf 53331750363153) (lf 53331750363153)) (node (lf 13577312605488510992464) (lf 1130538762238869612) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 9961448974183116652550) (lf 10603749406) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 93696104730989123407855654) (lf 139651399532616) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1007711) (lf 1144050658216755272) (lf 1007711) (lf 1007711)) (node (lf 136905775308983) (lf 7231862344203410636812) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 10256777044239291965446) (lf 900818892459933748) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 4362592287) (lf 8265105202209998159902) (lf 4362592287) (lf 4362592287)) (node (lf 942183) (lf 1130537656284774412) (lf 942183) (lf 942183)) (node (lf 1157564759124410592) (lf 1153012774138593302) (lf 1157564759124410592) (lf 1157564759124410592))) (node (node (lf 1026915284114751620) (lf 7527082309176361648144) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1892567) (lf 7527082324569524437036) (lf 1892567) (lf 1892567)) (node (lf 13282160193960214593576) (lf 1062940781927301158) (lf 13282160193960214593576) (lf 13282160193960214593576)) (node (lf 3424553) (lf 9003074048749571244070) (lf 3424553) (lf 3424553)))) (node (node (node (lf 9740061023700435124228) (lf 3309929) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 11745468561) (lf 100067235512366) (lf 11745468561) (lf 11745468561)) (node (lf 51133264076821) (lf 9371954894725486215220) (lf 51133264076821) (lf 51133264076821)) (node (lf 68727329300565) (lf 675614716265152520) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 44531361898505) (lf 13422362691) (lf 44531361898505) (lf 44531361898505)) (node (lf 35737953558581) (lf 16644751446) (lf 35737953558581) (lf 35737953558581)) (node (lf 1728667) (lf 9298167936022699835476) (lf 1728667) (lf 1728667)) (node (lf 1153058410315284712) (lf 1062926485121859596) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 1237129) (lf 963880277192015939) (lf 1237129) (lf 1237129)) (node (lf 17114325151) (lf 136351119163432) (lf 17114325151) (lf 17114325151)) (node (lf 1876069) (lf 137998641856532) (lf 1876069) (lf 1876069)) (node (lf 3449251) (lf 8560036937906308562980) (lf 3449251) (lf 3449251))) (node (node (lf 8486322024707295297670) (lf 9371846788543219826704) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 15638012101) (lf 9371846803936382615596) (lf 15638012101) (lf 15638012101)) (node (lf 9224444023324234301610) (lf 138005084799032) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3277113) (lf 130849266335800) (lf 3277113) (lf 3277113)))))))
set_option maxRecDepth 524288 in
private def p34366 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xec289bc66d0a0944d615485870072074a899c58507da176a898c3090fa622b43fd512f8d5a1cba29cc16b0a72067a069c53f06fe1d2a067c0cf002a034a896c459020944ae26b8548a253146c1db843aa24f1c4429b86eb0e9144961b987110d9e1d5c3a44f0586ba3c1234bc6a90d2e15f2891c3490c2a1c7a890c3430a1a148c88fc54b09af0e2c216c86310ca2052214c42909ae10b288ec5090992151288dc70f0a3a1a7c399508d8a26182c846510586e61d2a881c77f0f811cc628f8730a203105438a853b0c8a1d2c19585fea1fb1c3c39787310cd616742be50f180a20f323b7c7890edb00443b7876ca19f1c44367874909e619da85ac54b0e7641fe840885c9fa70df43a64f5d8b320f2a791c59b0bd13c762c381d09e230de43a3400b8016040402c805b00ae01547ae90f10f5f06f42e681fa8eeb1dd43d74dd5891e124c2824d6d8a8206ba3e8c1bd0b8207ea03cc6cd0ab2176a005cd6d0fa2040403b807900b6015c788819d1f9a3eec0bd8f391bae375407c80a700aa3c74223844d00163f3c2df83e307fe3f1486784831efa00240dd859b054207840ee8015002e08f4121824701ee05e42ff82730afa0a6c19d400b889a3f4c6eb8dd500aa440487e8f7d1f8a06ec02985a7001603dc888827304d204a488d833a801711347e990fd1f8a44047be85a700a606ec22584470042028c791800b07ae44241e88fd58a3610fa791c5a700a606ec6eb8dd5048e078c150800908f6121488a8fd5216a1412005cfd31bae3f442ff800a9e3b05c41ea8b949e2f0a4c17a4f0586860e2a6b6d1050b9a06f43e8810100ee01e402a907f03f6015c78b8f1f02f63c146b68d6b0b9a01540b883e305ca06f413890fb1e46440c1ff8f1d219e120c78680090b36090c15081dca207015c03a8f21080e440c78685a700a6446e12181dea0ff17340de80550ccf09bc0fd400b8afa199c00547fda1f21ff2005c5ad001a002c2f886550b02159c83f85dca20705ec8808f048013002400091030611433e2c8800d0002120c15483b3219e0c2288cc39505191d36388874ca22f22343ff47d182021f44167805900b6015c02a8f5d21e24342888c1bb00a6009a886c46d0a0944061549100a20704ec3d587fca203002c00085ad0b0e44323e8c7d1059e040403b807901f2016c02b8055220243447e28dd51e22375c0ce80f7088e112c0bd801500423ce47dd8fcd02f2129425f84b907aa141488183d10b4616643828bb0a2034444167810101f2016c02b80551baa3c446eb819d04e609a4223844b222e05e4094812b067614141ca9100a22f01e403b83d514a144562cf843307a5440e23d849322060ab47ea51138a361412888c2cf2209440e004800122051eae45787aa910f22b4443510f869606ba886c5db03a6442e87c8878a213169c02983cea20f216c41147d18fa20b3c080805900b6015488390d11eb9441e0bd810100f203e402d805700aa43447888fcd1e72067407b802102f2129487bc4830012000487b5103827642ec26650f9915e1f2a86cc4a509990496092833a8fa34364167810100b2016c02b90f921e11de63bc87d0a1f305ec881810100ee01e402d805700aa002400091051e223ce47e6827709063f4c87c8fcf0b7e0f8c25290f6a20b01548775103820203e402d805700aa0f548778dd51e22375c0ce844b088e05e40958505220306bc2a98fd6814b063405250ff81f206ba87ec48321f143ee1368267067543e600680010b0a16b42ed90b7076543de266884b115e1eac09c50f5911a2132879c2ad18e143c6783826f1eb943be0de90c6a1db145c875c40f0875437e01081788f7b437c3de50d9a1b201dc13e8a468f0b1ef43c290e790ba152a86cc1a321b2040403b80a70156016402b83a121cd43a62868adca1cf439c0d68a2914b2294c0c3852d032a1ef43c2885d081e152c283843aa1cf0e641b890d314c143962e581fca1c7029401350e1834a28ca86cc35b21b201dc52750df9182217286ec141028e009a86cc07721b1436e28d849aa1b30d940d18a28a1af21142a550d583462912869c7110a7619443a550d1837a17340ff50cf903a22bc3fe47ad911a1eb2442c8a51109433633586b0a17742ec3d550cb8e1e1cc2864c8af1039431e2e681fca18b2214452881e907f230441f47e7916a1f9a422d08b10bd210e43288448eff1dfc42150c3948a068c56750c19046216c3e750bf8a3e110285ec81d217722bc42547478e221d1a85cc5db216f20744578878a16b19b423c50b38bea18b245fc8930cc117be2cb86b30ae617922f6c5ed0ad217ba449c8bf1182223a0a5c14b078a128a3c0c781112542c684088b0a15f0bf4856c33104f542ae0df81c1067542a62098504a14f1c3c1aa86290e6542963c087a50209428e84c8386a143203c3fac8b50fe922464488664a13f0a4c84d509d86862b7284dc22306a20cea84cd08b101d425e2d183d0a12b1f24849c8ad0fa542461c7838c90d3232c40bc3870f071e0c40b476b8ed621a42b347f3912a1fca3f7c8c10fdd423e236849ca11b198438f88919122422e45a88b2a113061c1af838b0332421e406908591821ef2841c8c90f8b21943e25081918222fa83fc877115a21a283ec38b071f22fc460880c871b0e3c187838c8a9f061c293835f032d15362a784d30a99) (ReplayFast.packedGroup 6 0x481640588a8a40722bc4358566a2c343648b08f9d23ef16fc0de81fb04de3c3402b91f71f2648061ff91f98b3247ca8fbc03101021e24457881d238a451a8f9c5bf0bd145862df8f9d23de3e4c01891c31efa016c2f3859722c23e928e1cf9d0b7e470a8f7c5bf23db0ffc8e3c5990bd5470e0de81fb04de3c3402b91e90b32165c7c98fa5006245868e2914f010143667be82071f0d08fe00180de823f16647c9409f8092046c04f823f019102267cf8089023d0ec62df83b107fe3e4c1cd803123850ec61f183b121b1451e7d28db58dfa3ea21d8c47b228d02267ce808900021e24457881d0b7e16542f483ff1f2600c47d4839b0766120437e8fa481133e1c1d88fa700021e3c42d87db01123df40da805b0bcb16dc8b040899f3a00042df81bd1b6a1792000c087000202222f2c5bf0b2a1e243c788af10b620744008309054217948e383ff07363e4a8e3c5bf0b2a17941ff8f93006247141d98fa508f63ea4391863487633e741d88f7d00b6021c3c4878f115e216c40e87db10023e1c8ff805b036a16fc2ca830903e20a842b091731f260ffc2f243b19f0e3e741d8800100b202247ac8789097e0bc4457881d23f10ec67ce85bf0b2a021c3c48791115e202c40e8851238e47e425284cd08f617941ff8f93006247147d283b11f51471e7ce80870f0e22b43d9878f10b620043c8880b10a21e24457881d00ea0b3c1788f5906120a848f78f93073645ca6dac2cf03f932368e3862a876319ac39186b0823f3e7c7d083b11efa3e1c02d8f9d0b7e021c3c4878f115e216c40e87db023e323416882d31eb23e9c25f91f2991b06d40f8896b8b6e478c7d3411f9b6a3e7402d80870f1222bc40e878f10b61f6c400811f1eb225ac1698fa7097e47e24b5c05b036a07c44b58309191a16dc15083ff1f4e45cc7c9411f80b6021c3c488af103a1e3c42d8787115a1ecc40087911016214416883090542047a6dacf9d00b6021c3c488af103a1e3c42d87db100206d42df82cf1b6a07c41848f590ac216dc1508fa723ea47dc8b991eca3ff0b3c16891f923fb12fc7ac51fb836a16fc0f885b51f461cfc2f283d50ddd0ec67c383b11f41451e24084851f26451c79943b18762479a8fcc5bf07c61bcc1ff866b1f2647c47d243b19f3a16fc1678db51eb20ec47c983ff23ed0ec601883b10112453e8a7881ca3ef05c41f143b1873600c41d983b10906022423d84251e661e3c770812310b601244008309054205326dac2cf1f3a016404387890f221e3c3c388af1016216c456881d10a222a440087b306160c24150811f23ea3e9c25684cd099e057c284852706be1b2e7d48db50dfa3e9433486cd0d9616cc85a51f58b7e1b7c8f9c6f907c63e941ff8f9323e300c48e2411f80b23e7403a91ef1f260e6c01883b3076245cc23d8483084a3e9c7998ee1095a012408f815ca3df053c2df83ff07c612940c184cd02ba014423d811f823e05328b9c0310766471423d8fa50b2e45ca8f6c3ff1f2547ae2cb86b6a3d317042f351e78b8247960de81fca2a706d41689153010d478e37d8fa8a3c309c43e851df85420c228eec87f0bb5476e1098f86a3b30fe47ce51d785a20ab48ead1312349474e2d882d1234a45348e551d1849208fc19d51cf89ea10e28e6c5770ca5472e2c085daa39300b40bd8f32a38f15dc35851c5873616348e1c4810765470639f8fa8a29710048a551bd830201cc2e6840107c63e94799817f0a6a12940238fa71eb23e1c8de8f9f0b320f448dfc46d098146f62d781210cd20b5436688a910161eec0ae805d012a03ac78651bb8cd6168c2be51b983023cca8dbc483076546d602c815d000a02128d9c031010946c6024916aa35f00bc0158ee0a35b21fc04291ab90b61e3a8d4c5c905f7019c1f142f985f20ca417d51a78082042c8ba5135836644d28d2c1b52335468e3eb879d914a1e728d0c1b5040e07bc8cfd151010946762bd857304de01ac0fd519b8b6201840f85199836a048416881f102ba0b363ec888d0f6d0b2616683210591465e0c3870d0a4a0db439c9083032d431e03990c6a1a70df48695195a32a31641a48bdaa32b0d0c19f834117cd464e27784e906f21d22788c6d91e211aee0dd804b03b51ad61af8527225518d635d856d0d6918c631a856b0c61464638585130156448c30a8239231f22e43f4c8950fd11fb640c87eca31b1bdc7d4518b8436098a8c4c4910a09461e04e80c8a30b19ac35951838cd6168c359518186ea0bca8bfc57b004d45f62b4856b0ca53ffe7fd8fff0caa3ff2821d043207e1954820517b81562b928bcc80b110145de04e80f6a2eb027406651738cd61ada8b8c1bd22df172c0ff516d8a2a145c1e947f991561fe28b5c09d019545a60c680caa2cf11bc33b5165915e22628b1c1bf044a009a8b0c2d303e1457e13a87410ca54576028849ca2b709dc089828aa2b31f3444ec88d1139455e149833aa2ab06f42e3857ca2a707c48a8d0930f0d1f2e04187cb229f22bc3c4514da12621da6c6cdff055236328a5c04707a145262be87130ce214128a3c05107a145162dd85e6a28706cc86081d491670d741c3477d91661df442f85488e370d0c38d514187360ec289fc4f10a0610ea89ec2d3172907460d981d08e371c2c38d47198e161c6289dc70b068e1c6a89bc713226d44e61cd858507d2)) (q (ReplayFast.packedGroup 6 0x202c3dd913108da12e41e88f5900a201648f551319f3e16fc00283e500e60f8c7ce83ef1f26166429a91311f3e467e0399210a2c33e7c8f18086a2bb3e7c6da8087800a0f947cf85bf2232021c2f585971093060442451199d0e44647ce5131889e13b420783cf22ba3d7288ccf9f000a0fbc8f78f92910722bc44150f7a3c63e7a879c40f0a09438e2c684870d1925ae10382d322620642445c0df0f3322b43cc4803914a222a3ecd199237101de4608803063900167cf807700e63df40368f0d00ce3a1c0388f5900aa004c7c390e312d63e741688207036a454c0f880f901f61f4c3ec8ee1115a22343c387fb0f6e021418591b5000a00c41c184ad02b63e4c7d3818f0b320ffc1e784350df617940d750e39efa3e1c1038f5905a2438c2db8fa71f3a47bc7c98031010a1e243c788af10b620743ed91c51f4a3ea42cb866b23f5438e10382d1036a16fc0f887d3115a1e1c042803123d9437e0908483007604ea135c26b0675259e08d82508bcb14c42aa455d8cd61bba251c5950bea18ba03bcf9f00ee3a1c2ae817f0b7e100c1f184a51eb23e747c380f9012a128c02380431f263ccc87b85e490933e747c98f3309063e1c7d282c9093e43ca251c2cf05a2128a136cf331f0e3e94164826c8abb01dc7438f9f0b7e100c1f1855d097e3e9c7ce8f87094a05f40b88f3313ce3df486c85b712ce21247c989f78b3217a24f3c1bd218d15762ae85bf080606041f18f8713ee3df442590d9023a279a4fbc3e31e663e7429a8db3037a07ec86383750dbe0bdc2608331053213ec23690df012a27dc02384831f25437e04781170222438a450c1910cd21b3490287dc90971b7c17c455d88061572251d1e71ef9127e24f84eb09452126241803b099a212c42788af10b6207445383b30ab21b32365d1b90bcb0484241815d099a1eec40588508abb04744fd426d855a318a0c9c5970bd5021e2e08405238d01ee01d848302420ecc0ae881b115a1eca03bcf9f010e47f403d855d0aae03e47c380771dc2002c07d92191e1a3df410391a1010a094c3c7885b0fb609240f88f59059e43640ce90df01ed01de7c3807b01f236dc6d985e500ee081c7be81bd233e1f44863826d1f3a1b2c0c98f588d970b3c7d385590aae053c25682f70d9a0a4c14c88a1115222b440588490f7613340ae847b02423ccc024814c8bcb17948fe85bf00f615742ab86cb1efa016c042878f10b61f6c0c881f11f4e436437c83e31f4a0ffc2c68f928d9717948fe807b0ab2155c0de86cb1eb24584042805722323c328b0c1bd0b7e03e46db8db30f1e216c40087d103fa09b416782e523a20c2c8a3c383051944666db8db3013a112c223921b24251b2e8fe8059010a1e4440588a90d963e9c16a86cd095a3e72365c789115e20740de8f9d23ea431a2f2d20b00f50ec616a86cc849315742ab815f85a207c203dc15f01f236dc6d98f87040e3df40de85c124321f440fe8ee104da01ec0c9c2e5032643ea08fc40f089d01ee0af8f87040e3df48f08fa301f2092490c8ee100f6467c7d385b30b8206f40fe8f9d059e3d6425691470cd21b3445188a1115e22b440e8849023d064e8e8911882bf45847c391fd049202143c7885b0fb60ec47d381911efa48640af8ee0832306d42f2415f849247f404283b11f4e1e1c45687b30f1e216c4008791101622a442885bf01f236dc6d981bd03fa1f4490882cf06ea3c3418583831f3a057c7ac82e523a20a320afc4ad02be06440c984cd099e142436543b18f22202c4288789115e20748fe86f91f3a3e9408fc3b1238a047a8fed21d235d436616982d123fa3e9a134c81d090622bc42584d0849309a41248ee12432436290ac5f10c310926134824921b147ae799882382420572124c26900f603e46db8db3037a17040fd81fd06ea47841338fa323de3e4c7ce919f10460b94124833a90473e9c2d98f591f4e12b416782f705260a6c90a8823103a216c45788a710961b34266866923d548561cd91c5076647ae7d2847b23d5467e2e081bd03f6099c0fe8db71b664824124c249223109a6134916180b6015c90b8f7c84d309a47d392151efa467c8d79160a33f48547be82691f4e48748b0d19f0b6e06d48b05215a4323b8490a921d8b7e36dc6d98029006200b47c98f330b320ffc1e783d1086a10c41f184912385486e2cc804d07fe0f3c1e88435004e11c4282521981f6485e9088f0ca42b02148f78f930b7e1e244578f9d103a47147d285970bcd484613787d0a3ff15d4013517380b20212134c2691efa45cc2de8db71b6600a401891af1f2616641ff83e3079e12dc25e8435086214128b9cf871f3a016c04287890f1e22bc42d881d0fb620048ff805b036a16f40f883090ac20a848b991eda3da3e4a8fbc4b70a09470e29a850484d316f46db8db3037a3e740fd81fd23de0b9c1788f931eb20e6c0188059010a1e24457881d22e647141d98fa508f6165c33586b106a643ea044c0490195021e7cf80892386021c7ce8f87040e47dc7be424184d20904051822ca387021c8e190d8810f15742ab92111f4e021c90585c10afe17a41ff92139f523e4c37e858d1f4948468f1920aa41f1b3c2be40879efa016c043878f10b61f6c8b0520d859e07fa905c5bf0afe179a904c2e705da0cea8b0c1f105a63e1a044cf9f22c20222903c3ff0bd1) (ReplayFast.packedGroup 6 0x3d6404984011f261b2c0028585037a1734004806703f609c47d185ad04ce431c7ce8db71b6648241cb85d50fa621e21cbc0050caa3e847d4824b072e0a32365cfa7095a1b2a3e9c8af103a46e403cc03b00f11eee2fa862a8f670dd484f478f90161f720afc20902bd1c9e207843e8bfb45342ec45fb8a6e3f4a25ec5c30bea15f2249c03b226642dc03c444b8412475a21ad14d0bb50bc60de82f121c900260028e8723b60022176c53509810b9606f80971dc1090612980de80133a1c00291d9001107fe244812390be027e45a883c80f30e6c2c291b6801300242528e87000a027c02a805b00b2015c7be8f591e1a06f42e684bf04de3e9c0ff82cf02ee01e44058791000203e400591771dc1027e120817b1f0e00147ce80091d0e3d641768fa7013e0f740398f7d21b22ec436f8b94813f00240028f9d1f0e3a1c7ac82ed1f4e0b942e484b7097a09046db8db3013e048c2d685b11f463df413881ff0dbe1bac32985fd0bf648242828fa9072a1c9c3b04123800a048c8de8f92813f00147438f590012129443b887f115a216c3d987d30f1e057c04f91b485d7063c0d742e59f0e06f47be90d9129a1b7c4a042419f0e3a1c0028009094a3ccc88c87910f1e202c42d87db030612fc7d3819100f2027e8e38f7c8013027c0bd8008824700c48d6913280133a1c0048f7d00b600142d88f871e6644643c7885b0fb606447d385c91001002604f80711d0e00142e78db71b6606f42e683e3080e1eec7d385af0926015c786826f0896111c0ff82eb05ca0024799812300a246240138241013a21fc770885b00161e3c0004009813e173403881bd1d0e124c02b8f0d04de07fc17282eb059e111c22580050f763e9c2d785cf07c6101c7c38db71b660024120887d10fe223442d87ff0f1e0c2400082ad00163e9477085a322a6013421a83d2848300146db8db30bb6472c2c18fa11f523e94120872322a60cec219824b0c6100266db8db308f600241568dd51f49124e04f8e8721c600143dd8fa70b5e173c04f80710b9a0f8c2038f9d0f22202c44088a90bb6472c2ac8fa1092606f413885f503fe194c16787350d91124e0028fa70b5e22042ed85831f4a472c7d0857f0ab222a44288db71b663ea41cc872309261fec3b185310aa6454c20784150c55454e89b8505109b04ac23c47fb837a1cd429d86c91fa64832249c72308f6124c24783b709a218ac2a085f70ec614ec28247bb800a027c2e68e871f0e45748bc826f1f463c342d680571002438a04fcf9d1d0e3e1c0028f5900b20bb47d3809f1efa16c48a982d102be474c07c87d31f4222b43c387fb010a0c2c8d783830d6f093414642ed895a1eea04fc0050b9e01cc2e683e3080e06f47438f5900b236dc6d986b7223202140008f33235e03e404f884d237a16b47d1827122de0bb4173920923a20e54144484d90fa22343ff8e871f3a3e1c35b800101f23d6402c8085235e00a488c8f33000a173c03985cd07c6101c6db8db3109a01cc0de8271089211148b791892381213604f884d0ffe01cc2e683e3037a279c90491c1072a46328e0c2cf05da0b9c18491d105420324010814ca31b11ec0a083b709a2009c8b585410142113c29e81aea263049c28248018f1e216c40087911016220400285db239615fc2c18fa11f4a19ac7d486f70e461bcc89886b28d6f1e3c42d88010f22202c44080050b9e01cc2e683e3080e06f47c38db71b66060c02891bd0b5a3e8c1388449088a45bc167830906160a841c186b723124704329918d0ad61c241e9814d024e141428b851f0ec546368e686eea31312548c446b78cd6125c2d1918d0d6d46f602880050bb6472c2bf85831f423e94335849723760f4c30e918d0d611eee16a87bb00f316bc03c43b387360eca8ccc1b503e1057e0da85b102bd09062fc8240a2f309c48ae516181f6020a8aec06f037a0bc48b75131859e477a03cc881115201e23ddc80b0f221eec8da5119805a021287bc0ef004d438e8e480849f3f17dc2824db58f2245e42ec48a3a2f21e4244cc6511fa521ae25e91f68d9b112c28245eb80e212fc1f1423f847e01fa0fec5f1010f190c2b38889115e21aa002cf9f0b7e00141f28f87010e3df40da81fd00ce0f8c25290d91f3a36d42bf85990b2e16547c98fa51f420e6c24085eb1f4e19a487185b70d9a228c457886b103a22642b383b50c0a1a1a871c029006e025408c8ee09b6b3e7c2df800511430f942f4484980c246623d8c51b093917ae87b87b11f3e07f42f58599109117ae7cf85bf000a0f942f547b19f3e16fc00283e5032507f60438f7d1f0e00141f28f9f1d0e016c10387b1002601c47ac82d111423e9c2db8f9d095a0fbc0fe91991f263e947998599092e0f42450cf9f23c644623d8ce87010e3df47c38f9f0b7e00141f28db71b660f8c25290d90a6a1ec47d281fd1f4e12fc25b8f9d07de3e4c2cc818300a20f441e7849521e51ec67cf8db5223107f6103805b0b6e2282043cf871f3e16fc00283e5037a01cc1f18087226207ec0fe86df1f4e45747d2866903023ccc15691bd1e663e947ce8f9321c6227c0b8880b1eb21ec486f515d9b6a3e7a898cf9f00e6478489850b58a4a42d2898ce8722ba458489891c7859e279a898cfa71f4616cc7d286691f3e3e7400283ef1f26166403985bf07ca0f8c25286cd1152))) (q (q (ReplayFast.packedGroup 6 0x16647d1885b236b14d408f51ad873241e2172c0672209033680a80cd05ca41a410486671fc10b9620180cd0226018c04a80451f664054107820120d2467c7f040cd8226018c83181811ea60b9483491a7206e00ec06680451f66164480a82a903a61f343d690df236903360898063012a0f9406651a7808e101404a42e585ca418c0c08f53057640dc0318113008e456e2008094819b044c03180cd20d244162018094819b0334172c5ab0b620b947f040cd819a46b482840cd8082044c0318095019a100481b40cd819a3ecc0318041022602541f291b720a2456c88291a71fc216ac17240cd80c60104089809507ca46dc828809d048a03340ef856907720b9481b91051fc146de04e8041022646dc7d98245019146de1079014a34f00f42c385d910f2432487c914103a2106411791a6a36b05fc7b951af841240528adc0630cb241c413b810b22ee068c8ad51058b6246bc88288aea35f21e443b90c92126418c03c8f5302fa40540af8f72a35b3c0c46091058cb241c483c839922b5286e40e9014888716c410581ee887b10f42768442942b00ec8824881942a286c2618a0e84f309e44404173804e05cc07b48c1918222aa8d1c399035d4686348857ca33721742a44435812e108421a51918a92202442f518d85260b0a8bcc29b107945be115857ca2cf13cc8aec4fb089d454e35386a507a5125e24b83d2a27315c431551358a7a067a897c079224f42dc2ea50e188324382891c5bb10b1446620f91388bbf177c233510589060eba872c40f0871438e1cc8faea1c311ec1e950d98b02196c2ea50c7a1ea133a0afc06102bd09a61348078859b0b6c25682cca15f145424d50a7a17a0eb284fc58503e110d606f8435075d050e0a1812ea11b160c2ed48ab806e22aa7d4c58d07653e9e1bb819e9f4b0c7c17e4f599eb2037a7d1c0471f4316641e74f9d889e3e4e20780a101953e1e2de86f90ab93df614c812e9eb31e740084f338a36126c27d843a9e47120c6644f1d80ca22322efc83b103d17762ef85570bb93c3603280948ab706d4168815f041207c43ea855b0ed93b862cf87269d0f125c84b4db780ce21ca6d9c18109392ec629f819e9303104c052496b86ea42ba4a6c421228125062ca85e8918342dc45748b5a10a065a457c5850bb122b62e283e29157108489c48a98e1219ac38348a58b3e0f3a44cc37505e9225606f91a303dd223613888818b8e07ea43ac5cd07c521ce2df83e290e3016c8d0486f8e164232436c05b12d5219610491d290c70d248c8485b8b7617a2124c061049121662ca85e690af06cc78e48558e16448a429c70f225d20660d690e08297146c0a54195830e06520ccc18703311c86385872083ab06cc0ea41cf8366073a0e9c1b303a50eb61cd83ac875f0e6c1d743b587360ed20cdc1870335065e0c3819683e706d40f941ed836a07b20f7c1b503dd1cde38687368e7b1c3439e47398e1a1ce238ec70b0e391c7e385871e8e771c3439d407987da01e23e3c8190f8d1e9e40c87a690532194414483790ca218a405c865106d1dde40587768f2f202c3cb479190161e423f1c85b0fc51dce42d8772909f216c42747b990b61ee23cac85b0f2920d644a8834904f225441347e1912a1f823d2c8950f4916e645585b88fbf22ac3ef4809916a20223b8c8b50ee120ce45a88329057230441547f791821fda403c8a5100d20ee452883a900b22bc4024793915e1e4a3b4c8ad0ed116e643a85b88b2721cc2c9456790e2159a417c86f0acd20b6436856689cf2164273482b90a6139a414c85709cd202642a84e6881b20bc206480790561032402c82908191f8e416840c863b202418e477b900e0c723b8c805063908863f18220807f1dec01f40118ee200423b4c76900211dce3b980108eef1ddc00848518aee18b241ec71322cd14e60c485388e631c3c398481d841e44d2400c71122091ffe2e08f22825f062c09746778e2619da116c1bf04591d1638887448e931c443a4474b8e221d2a0fdc1bd03f507e60de81f883c706ec0f141e1837607820eec1bb03b9077e0dd81de8bff1c542ff472f8e1e1cba396c70f0e591cae387872a853f070414f41db8376076a0cfc189033d1cce387873285e301bc17847fb8a7622622f5c5c90bd51f761bc912681a71c4406947d980e643423dbc51f214d1e7e198832b05e9124e0b08026886b1e6440d42bb87da124a004c7650d3e1d8a002c00902fe00120f8c5b1036a10d40f8426d85760cea002c00904da3d64002805d1e1a199e2e682e580ca06f4333407b89da113a002cf9d001246e4004807b07ca09b42e6806507c600141f68f930fba3c343ec8047094a3d6441187b7111a1e7c2e6800900ca06f40fd809504a603e408b82e48fbb0014136800900ca01ec1f283ed1f26011c08880948fb3471c13647d3a38a42f426846cb822603da1cbc6550ba90b3603081b510460b348cd426d80123d647be8061000a16c47c3807b04120f947ce87d904da002203dcf9d1eb200240028f8700f63df40da85b104120b448cd87dd1016214444091330bb63e4c2bf8401229611ec266826d894a12b48d48fa680f73e747ac800900ce06f42e690c703f60b3c138826f072e0f8c2528535089e13ec20a84c10dbe1b944c0857d0afe0604799826d00f6168c7c94397837a002486382cf1f3a) (ReplayFast.packedGroup 6 0x3b2c79480571ea600b480a8207039e03e403f8789219202bc2ab85ab0b6241a48318871016300b41f791b6815f3ca40668ecb00ae442c7f08f53005a405410381cf01f201fc3c490c9016240dc82883eb20c646e48db8a151f6615fc21080af1e0604f602581de816302c48348599001616ec90340b1a2163f8480a80cd1d963ca402b8f53005a081c0e780f900fe1e3488b878921f220747d991ad206e014c2d3905101620c3415080af03c502c60e7811b1e523d4c80a910b1fc203347658207039e015c01680f900fe1e1c84991990f1243e440e8fb3235a40dc17f85a700a61eac3c98f03012e02c4870813ca35b414480a80cd1d963d4c016910b1fc2081c7948057039e03e403f8789219222ac08d8f02839f46b47a980cd1d9640548858fe1040e00b4794805723ee155c82880ff00fe1e243c390f9212607bc1298289045e02bc0e78fb2815f03347658f53005a442c7f09015040e3ca402b80ff00fe1e243c9822f048a3c0c04b80aea43f20341c541cf8552073a8fbd051019a3b2c8fb901522163f840668ecb040e3d4c0168f2900ae03fc03f8789243e41a400585bb2192418c8db8870a43f03347658f53005a442c7f09015040e3ca402b80ff00fe46ac43f85b107ee176a8efc5a723bd4876337829ea433013c2d282c103c147e642084b0a3eb03340008ecaa2c3169c02983d2a217002c838c2710b8e01cc0fd423f8056015c8b0400b801646ac43f910b047e41a412090710bba19648284173822a0e64145400ba21605cc7818241019a3b2c8fa800b000147d688580cd1d9605cc781802b048202128efc05307a136d601585ad020219646da8082a2170334765823f221641a20b9c23f20d20334765817322170fe48314173a02a033476591f500ae3ca404e805b1fc206f402c8f7300aa08fc83491f91f66161c83885ad0482043c13787d902e601340249051206e3d4c32c88af2216477a8fac23f20d247e47d9858723ea41c42d68241019a3b2c04291dda35647728fcd1f50482033476591f91e52015c90c8084a3f3043402591f8a433012c8d5887f2431486e12d8442a3eb0334765802f00623ecc81b85a7048a47d290cd071047e41a42d68241048a077c2bf85daa3f309148c351eb80a23a1a366c4470d991e2e41d878aa0f30aac8f5479d8b22450211fc241047e1e748fc9078a3d7163c0e95079a0a23c0c0668ecb206e10f41f591ea8f3b41e47d9905107ca0334765823f1e0600ac3ce82410202020c3c490c923f60ffc81b51fb8b22253283cc5bf20a2486481b91fb0b360334765823f1e0600ac3ce82410202108404187892192179c8a0858d20f21bf483a52198b3616fc903521782920b1a909c4110bfd484614982f6a2bb108408a89b68ffb1ff4184479d819a3b2c02d80571fc2467c794479987ca457211fd05104820334765823f1fc217048cf8f2900ae03fc8fe906300021e243c390c90f3201cc3e8825301be000c3ce9075238a21c681b87d78b32481a3cec5970bce1bf483c423f848241c40668ecb00b616d44388f2901fe096c0f787d70fb61e748d5823e90e341c42da80cd1d96016c80a8241021e02748fe921100da0ffc81b8031010a21c43c38253212603dc8ed819d1ee5484680a89452422067404e80cd1d96397c72e806d10e614d4223921b206e00c407b825310e148460f290151ee60be4902c2d1172947f60668ecb23ef0fd483151f5819a3b2c014802f03be3eca445c5b500b603fc12d808322a207ba120c0cd1d9609048fd888b1e06012c8fa51eda06e033476583ef20c5222e8f690690052004c4458fe1019a47dc765488b819a3b2c8cf87d11e52094c02b809701f602044458786a3db03348fe8eca848347b4781824123f7418c0668ecb07ea4142120c0cd1d9600ac8fd8f2900ae03ec04087890f0e1e4c3cc9205019a3b2c07d809700ae48447d982031fc201cc12087d0a4230334765802b0b36077c11780b30832482c81b920d88424142905c3ff079d47ee0668ecb241647ec834520b80da0334765820b1fc209bc3d75205a0d247f61099014a3f7467c7f091f7840e40528f6c0cd1d9647b48facfb3041a40528f6d015019a3b2c1099069048a47028f5c4211751478e8a090b70bb1477e01d82a903a5476e03082d1233147662d281e0a3af0a4c1ba82f6a3a713a426051cb818a10f28e4c149211d471e0b2812ea383166c0ef51bd88da470a8dcc03d0b2246dc15488250ef2074a8dbc483076546be154881d234f1ff4186515d8b22074486083b2a25f17042cd89f7a3ca07ec0f087b303bd156e2d381e0819b414483180cd07ca156c7f083f307ce41a481b85c113ed177e2d381de819b156c7f08f1d20e201940c08f53019a3c0c0208119012a1004201903720c641a482885ad0cb2161489740cd8ab63f8478e907103023d4c0668f2920a203f48ae8401080640dc831906900f2108432c85dea2bb019443a853502fe4574260455b823a156a50dc24503bd156e0bf855b20d2418c8db81811ea6019c2df8403234e0f8c04a90370a6a011424184c11f6611b45d582012029156e8d785b120c646dc0668f2900be06047a98a1b1f66011480a82bb206e169c0ef82451e06025c019817f1ee604842ad4a1b8b0e286c2d890f910f2176a8dbd05107ca033483183f307ce41a481b806710e6)) (q (ReplayFast.packedGroup 6 0x377a057c23f1a7a4a64057823f1a7a04040058d710a0613c4053843f03160634036911122ba3842057c23f1a7a00ac080800b1a3206146df84651c8a0fdc10885870d96377c02d8db5015e020a365c00b1ae212861378d4a88cb36fc2328e11094208fc2abd29d1a79128611f8d3d0202002c6b883ff022a2672232c23f1a7a00ac080800b1ae20fac8fd8825233e1e446ef805b0406020a11fc00b1ae2140c27880a7087e018c365827704de044c72a8ddf0aae3844210823f1b7e12847228e3507ce441471a85571c2213c427f80431b12119424d8f22894316d432c83e9040a2302232c0431b12155c70884f109fe100c7228e3509360814941423f83160634947400b847e140c27880a7087e002c69e85571c22108407e818907ca100c72288ab103e20ec23285411cc20e646a8423f8a0613c4053843f001634f427c80d50aae38442108067089e08fc6ef818b064a0ccc27f818d112a009c02180451b1236fc4a68e4510b6165c72c82cb09420ac42438c68929b108410283e9175122562b7897b10b60fa4722455780ce011c94984010ade0f3a11fc00b1a7a035428184f91e3a113a005c0d50a0613e422790711bbe4a6494e823f22a2025c07e80571bbe225472a800b1b42140c27880a7087e0cb419985c50aae469472282f30fae2e5c2108e108aaf0b446fc400b9bbe00ac02b929b253a08fc3c487872192155c8499199059e002a2abc5570b6216dc7228e5d0bd60ffc4a68e10a53b0fd471a400b80ae062c0c4807102f212fc00581911bf1225612d85b511294a6e6ef9299840e37e26b5c52d03311b2e0c6818900c61b2a2ecc581041617626a8c11d035d352e03987ae9a3f1fa44094d1b9a3e346c07d80fd1a61346e68d80ff1aa1347e68f8d4b020235aa8aac189035d448e2fa832d0666165489191550da60bda94bc56f004d4a560b886df05ed4a4e0c5818d008e009a948c74f0e5d4a3e0dd8045004d4a3634886769f5314b47d4528b82e2060a84ad09503dd4a262fa874aa50f16bc2ed517f831606348bf5285841a02128ffc18b031a47fa941c483176d4a061698b82a4ff120c570527da286450293dc3e5000149e6293926ca4ef0d7c1c448538a3a0d4c42949fb899227ea93ac59f0b3a12628eec50d23b920461ad82dd07121fe440852738776101a938c46d093549be34c86ab0af91e9e3d3886689eb13ec27a84c0a4db066411dc7bd0a9108de11d8311046d49ae2078440a4d3173c38252678b3a18b42bb86b8a4cb0df4931c6d70a6e1d22930c6d70ff5497e03683e2a4931bac924419b829e03540cd525d8eb2432a92dc78309cd4966299875524af0df43a55255918a1ce2929c38f0e7149462e581f8a49f11d4097524d869e432a035c06b21a1492e31e9246a49305c417b524786da14b439d4ccd8c1e3332922c4170149490e22b88bea48316840ef51cd8ae6473291fc5130e3d049e093923d8ce211e291dc53b100148e62d081dca46f1b643a45235885613742a25233843608e242ac51310a948c63ac922f8d421cba916c6010e6548ae20b80e3014948a60fa9180a44f1dcc417522586c21ce2911c305116548862fa859d0c55198622d8660a3fb0d1c341871ca0eb14641aa85330ea20de486587490e96187c83a40c1818247f2906c305070d033606682f8a40f18f439d51fd8176009a8fbc293058d47d62cf83d0a3db1af40a782f8a3bb0e1c8dbd0990e3d3b2e7658426a35b052424e512d8ff21f02885c5a3079d43862e381f8a0eb170c87e5069a1021cea831c471025d41464488718a06f0f7c2be42df83ce0b7a80ac63d117d21c62b6887090df116c4374fe1917620dc2a248bf917e1cea7d9d18f04691dee14881e70ef61fcc1304fa986da1ce484181989ee711b424c4f5389ba10aa794c82911913c0e36387389087210c4644ecb901622ea743c5a503b9397e45c8835085536de24e849900a2229250ac59d0d6621c62bb862a90af053c35e82f68ffb166c0ee47ab8156036c0cc912d092b1e943e144438906134487a803b104246da218c04503bd0c362018db684f341e415587fc848300f483c90c1238902be2c3802f0f121e1c87c909310ae074c2218345043616c402d844304824662005c0af089a002a120c29106c6098c0f6c7f30ef5078e2998748839f121c7d440cd80d609e2057c2410862405418680cd1d963ca402b81cf206e00c40f180830f0e424c3c490c922163f840578f7305a209240f6914104a60a2c08d920d1e0502be0bd80ae88630e0c80a830d019a3b2c7948057039e40dc01881e301061e3488b80af22163f840bd8f7305a20c2a0f1cf29019a078c765430da3da073e12081ce84b3161c01785b100ae1e243c390f92126215c0e9844323320a441a2825504b201dc3f28238839f3ca40668ecb20a203fc8fe81ce83c703fc82841cfa3ea073c0f19068839f073c78180af00a2002c72f8e5d0b320ffc90583d1086211248c441e38f0e424c8858fe1019a3b2c79480570b62078a0e7c0af00a2442c7f08f29019a3b2c0e79069041616c41868e8720ea160c83183f923ba08fa186d10b1fc2033476581cf20d216c4794820b07ca08fc3c3909300ae078e8cc901522163f8405782d102f63dca0e7c599015e0144905840f015e166402883ff07a2125490580a7087d02be8858fe1019a) (q (ReplayFast.packedGroup 6 0x16a631385a8a5e314ec3a452ef852e19da976c2c5058e013c0ef498b931615f2975c2970d2a433a974c6790d4e1c742888af0a5cf1c7c972d2b711794b8e1be92c9044603d47d182f104f517ee36b85faa5831a9496052e1882a17fa96fc295004d067e29f819ea5bb0d4484d90ab052e15f20cfc17b033d4b6e28d83b725b34ab424c46e38dd21b8a96bc04d080d45be855916f06754b561af835b167d4b4e2898ae4a5a3036c0cc52cf809a0f4a966c6710af94b2e03290d0845b0edc21c40a3814608b2964c53f06fe1d32963c64d0af91b8e371857ca567146c95952c588de1262961c22724254b0638487030bc62ec295fc6d90ff54af61ad90a2a57714ac0cc52b98c8e484a431c34310aa218c45e8317256f1e0c1c552b586ee0cea50dc04b14354ace1db90e4a5630564957c52b032d2246305845b112248fa956c4fb087148fe305923ea5570edc954c149093d4a9e35e8704a54b0a4c0b482f6a54718dc13045a9877216a2950c3b7093d4a7e2be929903ee0bd294ec33104a119ee33d9202a5370944111828aa5331b4c36e857ca52f14d422747ab86d21eaa947c36b202942d638690b49e4714c479145d98b6217628eec34323b923061f488c084d30fb41344da987da36a2903c36b240d3b862078ee0872f16b41cb4db5847e36d26a8c58f1aa149261bc92489f2701247c9521b80b6486a110c1b70441201e1ce8806900b0e74402440d873a10323f1c39d0fc546b629691ac9e070d9c78152838a62047a920c531212938461a98e109bf314ec6fc520f8a2e1c9a3cec03d0f3947f628891fca3e30fbc8f841cf8076073a8a8c5c110b13e8e29e9150892f168c24b45df80a6177a202c4051f4521d60398874897b0dcc40084bd0e91482e1b69085210214b48d681970d7a053c26051fb8a16115c2a551f3917a46c63c18f04a35b0db439c4f038a523c0a8ccc53306f21d228aec52d210a42040cb82d50e7145461bd80f5033d448e2e484b707c544462928548a20b1a9c24e4ee19dc210ea84fd2611aaf1d9c8694d559aae355428250958a2e155216bd0810e761cdc27082d700ed3d4e181838c819b14fc1bf874d02d203342194495833212540834f23889e13b42aa4e61881e147c314843e9cbb152472cd07f0e71395629f837f0e91391627484f31c6b1a9c8d64e2582d20ddc1794e118d421cb26fcc64b0daa1d123d1c6d70e051e8608287a10f4642144198f53033136fe6df844e9beb01448c491f49bbf18a43984ddb8c8a15f26e7c785033136fe036917697631b54907443386fe2ec2217c42f086614126ddc10d2361125e0288496872f16041cb4db58b320ffc905807307a221cc6d6c51b081e46f26d4c209213d32362ce8c8c9aa30ac40e941dd8016091c2d083250666354416381dc8bfb0edc20341ef8bfa07ba0f8c2d103e1368634f872e80d301a40bc4d718b2235c26c4c17f098135c601e8d7083a300f42c881d09ae3450486081d09ab713e4196833309fe19dc39187489a5716148a04d19a1ae1c7a281c8450e3d093e025824e81a3002c68c850301a21ebc69140d18a0603440278d2b0b2a091c0688d3d0096356c2b8913f0c5d356e2ca824703ba034469e804b0bce1a8489f86308a07140c27c84a1089e1704446827100de448c0fc4d51809e034269ec05301a134ae3d783250666348c16382470ff9346600587af1a7a25ee68c897b1ab534666958d191a7134f63d780d11a4e004c4468d509a4f34f469c8d27041234aa691cd711a46349c1008d2a9aa313e428184a1089d34f669e8d509ae335c410682071b5135c66e782031b59356e6fa82111b5925ee109897a9aa337d41058dce9a7b084c1038dda9a33083c1098d2292f734e41068dba8f9717044a0424f8b42093c0ef47af8f5e100c3e5894d823a019c04a47cb812211923d7c7cb008a1ebc3eb88959bea36ec1008dda8faf1f5c10782091b511f5e6d682051b9d1ebe00987ae8f97062c0c687d71bea1b2c6dd82010f96376a3ebc18b031a1b2c3eb820f040a1f2c6e747d7831606346d682091b521f2e0de8065004d1ebe78e850309f21ebc3c3c26f089d1b2e02280d08aaf047414644658b2a47ca12cc18b031a4a5a0c2c18b031a15e401340d1848e4902005c00b1c4902be02080948017002c6ad80d1009a02bc0338401022e0252057c00b1ab6034402684651ae202bc6df8d19030a34f401780ff00ae1f2c11f8ddf1bf2155c04187890f0e096487c90931c8a41e40c891ef1cb21be472e423f831606340de8073004d03460578dbf1c22164401e84f10a0610e42328d710016356c0c6823f01f2046469e83eb00ae1f2c04186cb0f1208bc86480d1009236240588e348f9711940578dbf0a0613e41018ddf00e61f2a11fc4f10a0610e470884651ae202bc6df800b1ab613e411f9169045e004c0208d3d01fe0fac02b86cb0406377c3e5c88d089d1b2e2c8803d0f960742232c0af1b7e002c6ad850309e206340c4810f047e08bc036846501ee384421c825304ee09bc01e859122d239546ef80410b6a34f4101805b212a0742232c00b1ab6013408780af1b7e062c0c6818900da03dc01391ff04ee09bc72a8ddf0fae39141028659129508fe28184f1031a033c064804d087102be0058d5b048a012c28184f1031a03442ef84388017002c6b880af0942) (ReplayFast.packedGroup 6 0x8da987c069261d4e0684091aca6ff079417a537d86c20e2a9bcc21b04654dde36c82f6a30f45dc0099186a6df107c3ce535986d618f4131534b8a3610e29a2c53d023d1bc62e486f08edf1dbc042532180d229ca987c0f9050d3a5e1b4836b16cd028e051833a9d23079c9b84e839d223a0c1078e96a5d713f4277849aa177191485d52c1910a21ea914c16d245148ee2e38652a3ff14ec3a587490c8a1b8a85dc64b24dd420e31b924680d301a49944fe995162dec51e4f8788e61b4434a92ee80d30e440344ee78ca209ea0cfc36d0a5a4d149234069833e2b1c13e80689d2b0a4c1794d618746406a6a3d2f522692d7e1a88b5e986322446184c1da6963a725afc1d90b2e0b125adcd751a8e03ec6b04b3f9c0e394c1078dca80d3352c994806914b22d6c1cc829305e60bd41a8816d02c605c40bf817b058e0b0c33581d903ae08f45af8711167e349c19d4b5f8dde47fc9908f871c0d2d6e14982f526660bcc1a8817f02f60b1c16186f90376349c99a9298969f079c7e1406980d22c1a59fc5e7228a16f43a342658a7609923fcc5bd0de11f060318095002a03da132c365032a1f0c3e087f30ff20994987863726b1132e59f8c1c827711e42824069a6f24ca41cc8a5900d22a2c09d8ab524c6132c5a7815915f52d3e93192eb12662d7c29d937b0e9215ac98f92c1029206045a78b5b00fa131474a4d678c6e48ea265c363147a036c0ca87c30f821fcc3fc8265261e18dc35e87468277079c55a406980d212946b38a8b06a22cfc8418f5f1bd63f0c6f48fdb05aa3fa409d818126ee4dc209dcde91bd60d441508f3b26de0484122823d1dce0cec01982b91fce121409d90bb0995359e0bf8d6721062a2a6b3ce9d26e2091477381011fad01a60348c47167e420c7af8fc31bd20b547f48d6726e23e1c15b81829acf37a46f5835103024dbc11e833b052e0ae437a85bd0e1101a60bf80689acb359c6b2833a80d30d4462390831d3a37ac9b88de9048a08f4773833b01f60a540348f12a6f714ec6fc8ddb0e95420e0f38b3e988f307461e8c47166a2f56295836d1e0605649a24b3f99362cfc6508b7b86d2420a591cb7b179e2e6c5918bd506c6420a7c3c35126f60cec11e82c526e23e1c10482071d914dee6a482071bd54de60d19328a6ef08f49bac2b70675110e79d8f831f963f6c2c88442897b19ac25e53738cf21c129b8cfc31d3a08347c1536f9f863e0c164820f0df23f7299dc2930db20bd2994c19f158d345606d92d10c7a4ca43e1452181b60d9468a85210f861fcc13286372639148606d8c9d03323434290933aa6430d4419d9321028a458a9b6d0e124a21d1a9b5c06523c94b2e9658ea885c744b4171536987ca176a0cfc383033d420e31e92d12106491a9b1c4811fed4d462949206a6973a3c1028ec8a6930a4c99987b30e264d8a9a1d34b193d0b5e1a1871c83bb1bac3a6419f833e077416b922d06c203e41c5880d210a42049a48ab505260dd49a142d7a45a0d841c582d7101a0a4c84287ef160a2a2c53992d10c7a086c51e826103ca389216bd22d06c21c341c5880d0fde2c145458a73156a18f410d82d6a45b0d0453941dda64e4d4458386a106a61c3c0cf936905261ecc16284f1245a07729b4c0f9156a29647a9880d269342049a453678a5a28f29b2c17b1f454d8e14987b306ea1c5494f53618a6a21d29afc6a726bb0524164534d8c6e1cf294ec351253a0b0a965d2cb1f854cde2518708a5131d3c86951938e9e1b648c9872e833f2c2c9a88353160e1a8499b934d01f21d3c708872f09d213c428f935d251204fc0a281af06fe067c85592f4a5130b2416385a106524a24317535da6a22c1c35083530e9e1cbc2788e11266e4d3407c86250c3e06bc0698e5506fe170c36790ab0af933a622d8ce8a6b708ac97047a188b6143c3d053598d7a1d329abc4150c8a17fa9aacf1b00d63f0a9a9c52b21114d4699b8b08a69f1ab4950534d8e221c3c68b534b97a6079c62253499e062bec9a081aea66f03e499b828ca68f0e8c2145345a106065a9a1d303147a14b442bd1ad10ae065a99ece25035d4cee36b8748a673070496f533781f24c9c982933d264e03e40d7834306c20e2c407908b266e4c341a8837b26760b1c09f891126714cee1a1837b06c20e2c407908b266e4c340e0933aa68305ac7d1533da67a2c2a99fc4251fd54cf607c81af264e4b8e32892e2a6770a5499cc361071620348408ab51e062bec97a8538a66f4ba458353358e2a089c19d533386a2076435282c4a5a314b496842d785ae098240bd15d102d4cc61a19300a65f1af4934449382ce124a996c6d925e14cae306821b04694ca63f98264a64f03e4145532583020b22991c695058d4c861a8833b0586075c8b1531f83b21a94164531d8a761d2a852d0a50f854bd607892f4a6370e1498cd087032d4c5e54580db14794c561478076a6274afc6ab531186d2066287bc0f321ed426e0c5829521354c3e12f831b05c54b069608bb0a61b075c0a282c8a5773f5c7b682d12005327606d836925752f465e88303193949c61db9270a61701bc0fd53098d620b1a862d0c50c314c1e36c8706a60b06bc981c1691f4508b628d822ca603421c1c552ff85924bf62ef849ea5f74aac57852f986ba0d7c59a52f79caa06ba97ac0ed004d4bce2f186a50e09))))) (q (q (q (ReplayFast.packedGroup 6 0x1ac031826b0cde40642ad8c4e84d70dec13580d31caa09dc339843302c20a7a337c0f9035e01a480c84cb0ab703d47d18f1b02fe05ec7548f4101f60ac477982451f21132e62a8c7f06860d6c1c2880d21024d047818c7486c716f437a41f980d609f40318363088601a458387090ffa132a035cab51516079c035806903da3f0c0f681f921a217042b4801303c23e4496585218422403a132c0530ab501ae5848ab500c609940d1806b0a420a441c8866f26da2d3c6218b3524c60d943818c3d0d7a1dee0ac852b05c244b40cb466f868e1a0c33781e70fb23f0a337c0691872310c6208b65188e381438485cf1b5a30c2290c1a300d230640f38b3d01b64d52132c063203201ae03483010346306459e8c7b03ce036c1c8806b24c631d40ac826480c7296455a806900c63a1c29042b5870a428415a452188860c04265ca73097b07147c8444380d22a821b1cab500d24572031c0f900c606bc1b18a5900d207b41bd82230312381c19d921d02523e8a1b1ca5900d2018c1b1806903da2a2c5a78ab486c749440fc85c10ae615a438386b283db07b46278305190507b6180830318a9018e13e81a30722018c52c821903da4db41b1852118890d8e5458ab5044a086407c836300da03da1b1c1e706c61c2c2218347060237346b3877a8887079c0348b3d01b63c4a0f6cd1109962a2c74b81e7147a1c2c0c380db00d6097c1a3829103d9018e1c88d15088609442ce806312922c8c29d84bd0e91018e2ce860100d20344031871121560cec3378ef080c701a407c84cb00c6434454581e71e3e036c03583011ba23c3c19d80f700424872035c06918fe2dec63c4063899601a400e921d06762d946b281e700c601ac9b84b6598320c04703444394b234548bb936d00d24b1c2218a8a8a43327c9a1852116c9110e8bb936d08863a4455a444381f245dc9b6871100d20604020809525da42ac19d866f243a04b401080cb21b618d455a81e707ca4dec1dc8442a5db13fc12c916922fe436c35c52e98d4615f2963c711003a48748e880671a4545de07c8b2309962a2c96381e700d645dc0319370a58f01a42658a8b03ce35948688f1f01b63c3c8aec301154135962658069003a48743ec8d649a2b01a407c81bb0b4a476400a8017002603dc90e8d149acb079c78f80db1ac93c7e59e83011f85345686880691a2a1c4419d84f90e9219ac778d37b0d65345668a8b229a23311468b836b1a2134562658a8b03ce4c5c6b24d11988a4d0c68b8b651a2a344276ec09503051a3e011801901951a2e9c0880c8ab31a3c2ac868a9dab0d0411a4e718c8e4b1a034c069265135ae78f8ef701f63ad2689c2c7009e0b12034d30f25d201a43a990d29a0314b41b6819699df0d4c356851d0e6532861039370982f0db48ae47a183024ed215bc0411e19040e1b68d6a80d32c1c03481a3261e0dc497483530d421d6c708872f25da214c28f833105264edc08182b716ce305c6898ca11a0233bc1b293b927110ade03492e90eb60d4c350872f0a3e4e4407c80cf25da3844429871705421e8477882b7038600bc2c782c9028a44547768ee907de47142408821113a1a3a15bc0691dba177c15b8ee91daa121c57847a1a61e0dc40d192e90eb601a41a986a125da0cc4149872f0a3e4e443d0806925d20d4c350872f0a3e4e44976829505260cc40e08e110c024c3c9a687e9046e070c164814521ee39c23d0d2e906a61a84397851f1c2218044298069261e2cbc6098c0718020db43d093b981aa39c699b9398820701a497483530d421cbc28f939101f2033c58581031ce14ede0c086cb0591040e03492e906a61a84397851f272213b42748e11261e040c9a6c8c70f862ad451e83670a5a35ac0cb80d505aa4d349cc41038f4a040c06a9337089d4ed69cd804505854ece06a939993ce09ea974cb0927324c3c98192e8a763082474e426b83121c4413580d2a73303e40d7839925d20d2c51e8b07261e0dd4149806925da4ec4987837500d24e6453952eda5da0b142cd8708a7634cec9d7c2711e214eb629f80f52757103c328844ea5f70d6c1c252e9a6524bec1cc92e9160d4c862cd859705914ba6584930f21a64c8455a8b0b14b201f456b92e921023c0c1ea8afaa5f74ca4583930f0732434c5848b0b156a068c51e8365073214b497d932127564214840915d032e46b475486bd05b61c1c7e191e780ca479a9d5c88f160a296456b860d0ba6118433252fb956a28f41b2932125d242048ae91ad1d521af42018706a5d30d244588b0525d221543068ae525f61c7a9d4c5770ae21bca9d3c46d21b70edc86d53a58b3a18b29d1c5cb0de521a6434873aa48b08a492253a1882a46f29cfc5370e994e7689682dca7370b0c9c381dea53f0a4c3528695253d4e661a4829325d222c442b8b0a8c9f1924327857ca72f11b428d83b709314e562b8862ca5f7144497d42d986ce14b48d682d9032d4e4e024804b05914a461a986a12521443628d910ca72345ec53944bf86fe14fc3a684bf0865210e42184b0a71f11d4282538d871e4e2e1a0838aa713183c9c452a383ca4a8a9c4c0ab0f4140de2278415206d04f69c3813d0585215e296836d10ad4e0e42a918f2705215e842908110ad48de1bc9236a70f0b0c2d282c6a56b0a4c95a431d8f8a0c729c2c2c50b424bb29c1c0ab0c2a) (ReplayFast.packedGroup 6 0x143452f44318b4210c28e3c295238d4ede1af838aa72314342858aea907b1a6c41e53898a1a142c50442c18bbe126c160849881ef005400980f6a7030b24163835103bd4dfe286850915ed4cfe99f8ffca6db2bfc13b8ab8a59f167c1e54fbf8b3e4b3a044cc410112060a7c5c341068629e27bfc15904753de6033804501291ef63de81968477149c11d81969d4b02ac51b4e8985a209e2742c06103e13a0e7448ea51d0a08141088e829d4b3a2410982091d053a16742820b1ef13a267448ea5040208347414ea59f7e080c7524e899f163dfc1038e88833b06740c15355828a04fc97a534d86620c8c1655329852a4ca2996c4b70d994ca609f812ea62f309c13b8c1a85af143416b530f8a1a142c65a52dfa1564b7c19d5309906e152a84cd099071927ee4fd8a0ea5cb0d0c97282d6a5ef0da493c4b3386ba3c149c58b32a5e3219c3c1838ca4db149c1af926ca5db0b1c33592e9a70e4c22968c8370a993c6629184b09ddb3c6475180fb1dd94b362758676a5970074009814c832b0da40c381948d271a4c97452c7881e03147ea52b1889e1414237864ea293147429d91010e56432c34b831f0c961d2a3cfc51d0f3d0a8e1ae852d054530e66fc853b1872187488042a38e1a0cfc10d92071186232c3f38ef10f063b54151838696cf0d841af8b6698731cc461c831f0e9142ce2ef92390d7610f245bc4f1116e034268bd207216248fa16ec1a918a9065684287f700ee065412a82dc98ab00d44d2473d8c7a14b40c3829106ce1c34778821b11861efc39e47f1a1621c7a39ec7f10e7a45241304b8d838a31520fac16d03ea0be2380c5950b3a1c02347c5952165156e1a1908888870dcc978429f9a2e15f2135c461208e40941f78ebe83db03ec77e41e183da2e6c5c682ff174904a6174812880d74b342824035960e156c07c806b25ee156c07c806b0516110c36c81af00d200d41aa826a80d7110c1a6855b06e601a4388806b25621ebc3478247047a0784926872d002e13c4348829f06751a3e2ad837325e2110c1a6855b06e6296403587af04fa4ac49b687110d9e1a3c69190ab26f6156a347c55b0d9e110c1a68a5900d61ebc6ef80f90d1d1ebe312869d0e591a3e1a683730e221a3c9bd81bf21561ebc128468f8d1e4dea958c4cb0ab504a6094921d8ce60a7a3bdc29106ca1dea8d0c187147945ee2ce86b8a28f0d0c17f91fd213222ca7f4c6a7242d156e585806915423fa407c81af01f23fa48aa844322f6088c1bd91a10e1e0d5419d9147260601a47d1855b02c2487480c51479fd2451c52c51a1806a4c0c8bdcfe9264d451e1828ac69fd3110c13e81a31fd22c12650c2051d6d304e1b592d08dbb2f3c0e28c128887110c07c91468887110c5838ac714e6296403481c500d60d3c77186dd1f220c0455a46dd94b20714034834f1dc6372438780f906de0a1c7c890ab19421b748bd4ee39d0e48e43964ca1869e0dbc3878dc91dc642ac06786dd8dba1cc40bf81f719423a3a035c06b14b11b761a786dd0e6207dc17c5177869e310a8aec5352415452616d8196a27712b40cb512d849a0a22868c33f071542861a1871e9e3f107c6654f1387463faa787c5c922913bc610d83450ee11c861a38720964703545914e978fce1dc415282349d231efc3e187710fe60a3c9bf825e9bbf0d546ef4e0386aa1a443974dcda10e4bea6d0c3550675359e2d0862a9acb02fc1284d178046007c07b4d1586f214ec63d86450e9934463a78b069a1b187c31286e299071b5c8df4c7f8db21d3263dc53b0afa1b8c325874c98eb1bac8df407b89d201ea434c36110d111de23b867690230a4417f88108043008400b80ca87f70e8c1fd4c4f866620f2623c69f0f6d0ad614882ff056931160b49134988714746d04c418082032a61ec29905ed22e684290810206491c06a88b898732ec43f4c51f0fd130c60248c198082060a5b2c40f04e2113a591c14f0d7a18dc4b548b98c6e09ea36ec6dd0e6122de300924c8fd3188c34e872a83bb0de40ee47318a3e1cc4397861d0c4646823efc5bf0af91e7e34f872a8f2b421c13b466f84ee2bea2f9c7570e91132e1bc932c84871d5c86940cd8db20332035c1a300d508662cd81e0842f0a6c349883c80d70e640358b08816f099c3cf406b816e00d41b7827d072a434c01a8069147a110c1a38b0514e62c2c30681c50a5a0db45838243046e08d410c84cb042e040c7d487bf0d7a422c035421781a2035407d80fd117e18dc13d81e5241201ac45b87df042e173c383406b80d644ea265ce632472372a121c7e50fd2420445c91ad22761af403540b783460e6401a836f15162c1451e8b7b16164cb4583409982e2352c425406b8cf21c0a031c535237d00d652c8063067a01a407c8b2300d606bc0f68357006a327c663835b070a203484092e31a2e3c0c9a08d0c806b2ad4385806300d201ac1ab822f03da03e40d78b2304a60c9c192833d063e0c848e8824b0486132c1488ac7160a0d6c1c4880d101e422c91f866f1c063bcc80b8f9100ee00d404c80b70be61e5411044cb80d24b8c2654b4f8d461a4c7384b3d8b2e1ae2591c06b264d252629e91be83f31a8c384406b872a018e03580f9035e07e4031828d0cdf4b8c3b1427786ca4ac20fcd32700d70e64031ca59161207e407c828d00d207e40f680f9035e)) (q (ReplayFast.packedGroup 6 0x60479a49cd939a079c18344cd807a08042668fe70f9e120488383b4969b3e4480c803d09020ed4412877903aa0ac40c08f4084bb1bec50186f90afe166c2cc8b750c1a06b420c803504ba11747ef44cd83aa08041558fe684bb1bec2f186f90afe166c2ca859913722dd450185cf0352271413e84190d7a09744e384cd0902120c7db90191eaa08344e4c1811d9d133685384cc938f26e42cc859b0df63e6c7fb8201041a3f2c5b98eb284bb00d426180350a46118c286854b10ba218484287810cc618dc12e8c2d0c7a327466980d31699097631b80350a1a152c43087a510ba420428d849924d613cc0538801020a2b7c541825d0e71271630681ad14d618344e4850d08321af422e84c7099227147f189c7180a1b7c36b8beb181e439e1b38e598a4a39624e3c51b093e051c9359407012927164e29429138d272601a89c8a183146c96c50138a3612627f1c60d00fa3acc7478ea91d9e00f424082ab1ea13a7674e83ef17973e6c1068ff694072dd42cc859b0bc615fc37c86fb14062f2a74ece8f1d5208046a58e9c9407183430581ad0352280c4fa8fdf800a409482b8c55007a12047a8d143076927d622e846313e9315600290570556400a501c03514052f3e2408483179e3d440218f0c979f404c1008fde97971bec2f18595035206b462a905308c611744ce4bc3a02e3ed41008fe297833ed41069016977721d45dcc6df13cd1f4e24087d2937740244dd8fac96eb26e42cd86fb20123eb410682011d8a3f6c5b9c5bd163f01948f286df061926ee1068ec4937316642ca859b0bc61be437d942b163e490437d86f90bc6166c2ca859928562c7c1c1857f17722f045dd860d137626e423d84c927f22db40d186d705022c745e589b516f609f45bb49b987062eec30689bb16e60a0413e89b90a3612642368a57098e29424dccbab178626e45bc86d703462f2c5bd8b2096e72db45b884c70a363dcc5b949bb806a2dd414089ba978310648179067218240bc34190091f5a0e0c01e91a703a52ee637d86f90bc6166c2ca859928562c7c1c1857f175e2f3c5e0902f21ce2f141d28fad20ce40243418bb8a1cf2ebc5e78bc1205e106423d90c19f5a419c804803d20f22f5e86083b4978313242638bc528522f3258fc1ad285e2c7c2898bc1175e2f145e7845127ca131c5e681a30dae11b4a0d8b2521ce2f5a9f2cbc1175e2c7c5e78451208d2f0658f860b07062eee83b90171f6a40e4155803d1773469c83c4b1fa85e50945d48bbd17762edc9f2845d286a131c5dc81a30dae11b4a0d8b1f21ce2f02a1acbbd17522eec22e9046a85f50bca1a8ba9177a2eeca1bc45d0992411aa1ad4350c1650c68328481207150bea179431286b2ebc5e783a32867132481754318c1641daa17cba91776132483350e7893213a4873542da2b21562a15c6f90b2a1beca128a5ea39f145c8e78554a853146c7b95425869e1cb293ac515211d3e7e93a862b0e2a3e7a90bc293242d46de1a1860d236e4e2a9f1c6a127e54f863c08860a293103c29f81890e1e45240698e550c461874325806a98731d3c61c52d3a5a626a2997d2d110294b4e969850913424f8c9f0869f0f6e4cbc4299424a65f4f8c9f0850913421a7c3db899322ee266c1a092d309a61d3c4d389ad06c250a4300838b101a204c8408781244a4cbc33254298d3e1edc6779424a2ef1d6c8bb542786fa1d1aa12c99713262644859d0b3269f071400252d3a5a60f5c9a752d38a1226849f193e10a0e4b4c9a7c99d08ba269a969c8cf076e4394311861d0afa1a5c96252138c3a484a354c6230d521cca95cc149269d1ebe1aa87ae856f046415b524584564ae26a8c50d25a511de01c8d5081df03bc922429d853a11da9adc64926b5508e0178004886b03f421a4d198a1a3462a10cae309862b82834c52520d21522760c59907fe0f42756cead07d23b02a0fc2c523d60b0aa0ec3490e39260e285850913054bf60a486a725fa4d7aa0dc5250a4e2ca2a0cc31f05ed505e42a8a68a82b075c1614475827e11d2a09c50b14a5504629285270a462d82a07c5a307a54bde06d92f69837306c6158bd5184d4c4606d9310a81b036c524540b89ee1404227540980e20f8aa03c01b00260322873d20b21cd50163de854aa80717342be54018a82468a9ffc35f27154ff602683ce9f7f4a5c1f14437886e3efa9fdc21104063f3a9fccbc31756130c5d64bc38992131c5e14bcb976a13245e553f78ad20f8a9fac4fb09da12729f9c3530e654c2698488c89cb339642a55069a0d221729f8c525244931161bb8c4497434f1c5d053ef86520c7c16253ed8a4a0d841a0911ea7d714941b0911ea7d34bc42a653e786c242d29f2c50d0a162efa9f1c50d13552e061b68b80828711c40a153e18a16267a41ec29710794f7e1f8901aa56b062495a53dda3be091421e4cad8a16142465651c786864df2319c5a10c6511d623a91c6a7b70d749c553d986824df29ebc50b0a1228029eac3ef04814f4e88483cb21e2168c16453d18b2e166c16253cf8b320f429e6c50d0a1232ea9e5c199210e4e2a9e4c36122554f1e1b092e4a00f0d6c9724f639ec6401c16d8fbca78b142c2848ae0a7870d4c93787329cbb149472e53c18a3e10e209dc295066a0a5c09d53bf86520b2a9dec0c3004d4eee149837905e5050e14a8142a773) (q (ReplayFast.packedGroup 6 0xd842949253238d0c1e2f18ad90df61be42cd85990bc60c1c4e383a5264a40bc4e289c9179a13145d349c98dbe2e742f589e7076b3d9c1688fca874b271c2cd86f9060e0b2437d85e316ea0e941da83ef0902060474684cd04021b7c4f38e9a876b0e944e383070df61be42f1859b0b7a272436f8293076a0b124e4cfad137608049b58fda874b2dd41d289c70df2166c18382c90df6178c4e489eb173a2f2e2f589e71ede0b447ed49eb859e27ac13c8fac93930fbc24089c8974f4d7c5e24b758b360c1c9af8af2938f280c37d86f90b32178c80489c719a2285e9b1901894071bec2cc900914063fda4e3c59b26be0c1e55185e3060e2b6236ec52526124892183c6fb0df2178c2cd859903f60c1c52d89c7142e1bec2cd8599174e2dd437d81fb06020aac64286df0db92e9e7fb82ab1f35285e24f89b90602321436f8ba7142e06044e24ba7893e06044dd4a17893e0fbc0c084cc938f1bec37c85950bc6166c2cc8a5b060a40241788ff7202e271c62a46dd8b32166c7d68f9b07de0c3474743078df61be42f1859b0b2a16640fd86dd161e0c1c5d38bc50d0627ac5ce82ff142d27ae36f8bcf17990c1e18386fb0df2178c2cd85950b3207ec36e8b0f13d632dc3418bcb0602321436f8cbf179f13148334bcba01213249208cc493d71bec37c85950b3207ec2f1859b0dba2c3c4f5830516eb280c8044a178df61be480c49eb93d632dc1828ff6860f1bec37c85e30b3616542cc81fb0dba2c3c1838cb7178a0c148048ff70df6280e1f39002937340147f983e720010c1e3418307137127ae341902f1fe613141828301197e1b7c64249b98d062e9c5de83a3205e3fcc26282ff179a1b7c5ce46dd9c221e7c3d787e90e56146436e8cc51962315c5fb8ca7174e32dc1d181c509923e5236ecad914b61b741828c7918de27aca1946dd9406285c4dc86dd099231ba50bcf8f1f0a12045794a039fda3e244f581c518120e8c60149eb98de0e8c63546dd8dba31e24dcc1c50dba132460443b5863e0c842f5887505e507ee0fd86f90b2a1bec1da9425161d0ed64dc8a030df61be42f1859503f60ed40d49425035a287422e90029373280c37d86f90bc6166c2ca89b903f60ed40d4942516ea27ac0d68a1c93d713242638a11142e4d7c36f89e3060227aa5baca030df61be42cd8595137207ec0d494251f5a0834762932520ce0aac4f14b5d90ea3a4a50cc2011d25280e37d86f90bc616540fd83b508c2400c37d86f90bc6166c2ca81fb076a118400286fb0df2178c2cd859503f626e41da84610402286462a8a0294330d2c16293250526279c9b84a038df61be42ca942503f62a9a1dad42515b90b9e293854b20fe46b212ec0051d6a08347fc41fb835207ec37d825d05ce2dd426483b4860f419c7db9019207a131410083a319d62ee47f341fb8df61be42f1859b0b2a16644dc825d03f60b9c24a830714064c943418c60860f0a045fd8615060e332a501c6fb0df2178c2cd8599137209741738495264a31840d68a1916ea130c66a90190dbe0c046454495937627142408ecf1f6e083480c42e784ba26e42cc859b0bc61be437d82e7035212524e3d34b07ce3c7a4e2cbcb1d65125624a8ad9035a28644e2807d134d27162668e8f0dbe11b424c851b169a279c74982011d4113362668e8f04023aa2266c87526e112566688a0d00fa3b1466886bd035a28642638cf90dbe1b5c4e343b5835a2862178c4fb09da1262173c25d14062bca0fdc25d0bc61bec0d484cd04fa07ec03a81a3140606b450c82f103f61be42f1859b0b2a16644dc81a905ce41847d88bcf20690bc66688c3b141a2d7422f836901b6149c24a42e78df2166c0fd93250d0627120fdc6fb0df2178c2cd85950b3226e412e81a9099a09f41a680d10b7a0ed4178925103f60b9c1b782c5035a060c50c92cb180a146c24c926b09fa4742266c1ad099930b628a849916e713cc2aa44cd899a0d2c37c859b058a0a4c37d85e30b2a166412e81a9050e28649af8b72980b2d345e0c0051ffa083475c4b738d7a434c4e589c6969b2d344fc845114092d3622f84591995271e6688a0d08be271a4e5d43120ed271e2868d0721ce3252266c6fb0df2178c2cd8595137209740d489c7139606b450c8b4d0999272e0d685990df2127c14389b90b2a166c2f1856f0df6280c50c89cb0a3649ac24c804909e611c487b8b650769286601a8a189397272c5a6c1c51f69272e6018bfb1396116403e8eb89407166437c89cd8302127a4e3c6fb0df2178c2ca8599137209740d489e118c201f44e3849f03023b324e3c25d18de06b44e2c5e30b2a09740d489e118c231e422f84c9208113365fd8c0909921a0c83040afa80e02ba1dac3b51d163a9c1008e98876b0ed410682071f010ed67c682031f810c1e08b843c84bb1bec2cd8595137209745e08ecd16e62f0a12ec25d0df6166c2ca85bd0df215fc2f1859913722dd4501860d0352271413e84190706271c1da8e9d060e3e44754803d0f3a080c41289cd1f850c1e5a684cd0f3a083492888211d9e0b3c88b82ab060d2d367478fb723e200c410388251f0627363c881fb00aa02021daca030df61be42bf85e30b3616542cc89b916ea18340d489c5138e097413e8419264a2dcc5a684cd1f063edc24089cd076a00a417249cd8706208488b89cd055a) (ReplayFast.packedGroup 6 0x103c88941378b223d4201cc121007204dc3d4877521261f3c12481d28abf014402381828ab34dc410382011d1d155e2428b8a899b07ac2de88a0860f16f42f441fb848a177a0f5c4cd092a07ac0e383070b3216542cd85e30df216f437d85eb061a1b7c9b5855707ce001401e81fb257609e482b45579ece3f2c2ab82d11fed155e812845d08a62e6c8e78b96899b125408e85bd092a0c3436f936b0bc617ac0f581c7060e16642ca859b0df20b940148041087a155c2668ff88aaf118422989b6899b00148228f691d123f3224ac5990df6125481786fb092a3b1437d85e3092a40240f5859b0df200c47d6906704f20b3c5e5449583d6071c18385990b2a166c2f1857f0df21bec24a84cd0aae3b3c7478ea9007a1204155942d20f1155e37d86f90afe178c2cd8599060e071c0f58595092a3acc266c3ef1f3640f47fb802f0556074c13c87c90f9a0b3c849889d0d12157c2f589e71f96476c7b344bda2b2074a24ac4951d9a0fbc81c4495892a0fbc7fb903d1f3617ac0178f6704f20b3c16889e71f951256306860b1d1e3b3c759848103a200f45eb41eb838e16642cd85e30b7a1bec0fd81eb138a26ec1f784cd1d1e1b7c100937100e647920f5c6fb03d607ec2cd85bd1f5a080458f8fda83d707ec2cc859b0b7a1bec0f58f9b04022c7c7e541eb83d60c1c24a860d0c16071c2cc859b0afe1be437d83e71fbd12562ca859b0b7a1bec58f8bc283f7280c0e341eb83d6071c18381fb0b3216542cd86fb092a12f42ab85590fa5186e1d1848a8aaf12f424a81eb038e0c1c0fd85990b2a166c2f186fb0aae156622e8453198e473c65a4557800a08341008b5d17723a4a25ec49503d6071c18381fb0b3216542cd86fb097a15648e78cc708ba155c823455983d6125425e81c703f616642cd86f9196a27343438cbb18b20e8c1808c870dbe33042628f95055640aa2abc4c9098e32ec660935f0dbe31641808c86897b071c18381fb0b32165437c8557051a046425e843d1969155e0fd85990b2a155c65a91cb087a01041724557838e07ec2cc859b0df226e44e686871976316440d83a30562060479e44bd88a61e747fe8feb1976109424f8eeb008604641724495897a07ac0e3830703f616642ca859b0afe1be437d85570c36156439b87d308c2114c24a8a1d239633b224ad1cf185a125467247d384ba3fac1f78ea08e6f0c141818737185a125463989eb19311566a1b85588c37047430d473798fa27ac64f461b83d6071c18385990b361be430d81812642127c6398305093e2844230800520020ac479f461b8df616542cc8307038e07aca1b861b239e060439b8aeb0f3b114c789473783d60c1418181c70b321be437d932118a21b7c63b84c5205e419c2438f4c8d0f166c37c93248c3700d450e41d5807a07522acc9c513760fbc7478ea91d9e00f4182855922b207522abc28d0aae3034a1b81ab1829155e6168c1508ba31549af8be6897b0c1c0f581c703f616642ca859b0df21bec11784bd0aae0a3439b860f04621a1c30d845d2006083475f81191df91cde08e8bc108ba114c30d8687a39e30b4672461b99fe430467645579f5a3e6c1f38004897b16642cd86f90df612f47cd8fb709023eb225ec1fb0b32166c37c86fb16ea083425e822f0aad12f64e28ecf09023b120f5c1c7060e07ec2cc85950b361be437d8e110f3e1ebc3f4872b0a3207ac30d84bd286e2a84182897c897b2a7418284bc8c37186c6038be108ba315230dc61b18022f7c26483052011186e1d1861b060a50cc5f1461b87463fda0f5c1eb17b62fc45fa8bef09920e8c8158fed05563e520f5cac303d6183c6298caf038a13247d641eb83d60e8c6298caf038a13247d541eba0523e5c2648b8c838f07ec2f18abf03d60c1c2cc85950bc61be437d81c717661e7c3d787e917562db43ce8ba8838f1bec37c85e30b3616542cc830703d61cdc1828f910df61be42bf85e30b3616542cc830703d61cdc30d83052012071c2cc86f90df640643e98ff68c370c1480490191fee405c7c88a17007a07141d9881f1042221444e86870ac6186c22b8c5492fb071440dcf8f1f0a12047c447378e6e31943cf87af0fd231745ee8c5b0f3b183c4e547379c222b720f5c30703f616642ca859b0bc615fc37c86fb138e2afc4be81eb170e2e741818c4a83d725f437d86f90bc6166c2ca859903f60c1c55f83430afe1af44bf830503d63fdc80c90171f220d841cd867d0c16180c0d9920d0f3a203440d90810ed618ec39b497f972a0bfc7fb90171f22182c3068d7083d725f418386fb0df2178c2cd85950b3207ec55f857f060a3fdc80c90171f220e6c33e860b0c0606cc3ce881b0ed6279c7e181eb12fe12944e4497f84060c34754497d860e1bec37c85e30b3616542cc81fb138e2afc35e86df0db22e9c4be8bb5060a402480b8a170c16334c8608cce92fb1af437d86f90afe178c2cd85950b320c1c0fd89c7157e1b7c36c8ba706860d845e68bad12fa25fc182920d1fee406480b8f91101a19f4305860321021e7439b881b0c761daa5e6c5e303f62afc35e83a4974f319c1d28c5e938f271c55f4b9d9fee405c7c8860b0c1a00f493e49c7a6be271c5288ad306062dd650b9008938f271c3068a6b155a27ae14993329393272436f86d919ad272664486d7191d271e4e58ad2874b)))) (q (q (ReplayFast.packedGroup 6 0x272c86488790bb201e41098dd080f3017c025865b083e175c5de405f93d6001c02585d70b561c5438981bb00be2e547098e47006210846ae80791cae17142be85a51cb6044c6f085b10416016c0878d7301fe020c8d5887f2119044e5ca807920e2395a03ccb9500f237846a58637048901e65ca804b00be384c2108d5d13d6391c00380310bae16ac105888b021e35ca02fc00700ea27ac20389eb000e175c2d5850117522c7c723820b1bc2352c2e68073111a09bc7df40378cae4852003c9eb0bae001c0898037163e34fa01bcb95006e35742eb8b8c806f01e40ef8b951c6e06ec38987151cae17142be85a51cb61204033804b0b561c4401b8653089a094c4468d731bc2017c21a41df8e2a1c4c0dd8e131c2a16840e7c5c50af901e62eb8079163e384a03cc5ad009619642d585850baa21e486488ab03be01e40e78b5d2432280a0efc50109ee13bc27e8b6c839f16ac2d6804b0cb216142ea88792192073c24083ad03022842089c0070bae2c7c7234007809616ac38a87130376044c00381df1c1e39242e2857d0b4a392c719889d10421eb40bf81811b3e361c6fb82ad21bd077e0ef8e1503761c4c38a85c50afa169470b85ab09de13f470684991e3a374c6f7820910ca36640be8def064e0cd46c09387055a155a0efc06703be352c12dc88d048b09bca0541df8b56077c6f1817f1b4621946fe41df8096107c32d85810bae1c5438981bb0b8a15f42d281df1bca13bc27e8499128e37620efc5d70b62077c1048bbc83bf16ac89385ab075a37cc2408938800f044c02585d70b561c5438981bb1a76350469785810cb617141cd841f0afa16946a1825b1a3a077c86c887910ee43248b29119075a001c30b856320e234a412286bb05421a2469682090ed5077e0ef8d3a8507101c5d4425b8cb6160445590c910f217540efc5b120e234a2089c04b0b56195c0898d3b1a5e16b40ef8d1d118222ac40f883b04b6348450b84a11a51096e32b846683bf18dc2eb810f2815044e4db85ad0b02012c32b85f10bae16ac0ef839710f221dc43d8883110e20ec089825b1ad2043c6a78423242a08bc70d864304a60e64141425b8c86094c12d8d4b1ba5044e32b81190226353c2338d6883bf16ac02581df0b4a26dc2d689c50b56012c30c8633083e160432b85d71106432490a88ab045e2e1c6af46338c66227230cc04b083e16b42c085ab1c7618641d690c91389186620f839b0b5a160432b85f10b560e5c43c90c90c2e001c88c41df936e01140ef8245008a077c1178581009616ac5b78d4f08460e5c960861896df01140ef822f0b5a160402585ab083e186444189c590f243624dbc0450096195c2f885ab1c1e162c20f89b703be286c1178b9d1ab126de2d28e4b0096383c20f86570bae13bc27e8e330932251e2408ce283df082c02d81ee927337bc6f98dff00f248646bf4633a19221e41cb424fa38a42dc899404b8bae012c58f8e268097012c70489eb1c4616142d586331c52093c1cb46339be227ac711804b1c1216142d587150e2217143198653048a09c46a98dd7138a26da127c879219226dc1228d52809738244f58e230b0a175c2d583270e1e0cd40dd804b1aa6093c7138425136e432443c89391c56169490c8b9b1d0e19ec5df8b6f276a375c30685d91a6524e67048585136e432443c86791be20e5c7148b710c67084c1048d331e3a375a127c7150e1e18ca025c9eb1c46012c0ef85a5049e389c2eb8b9f16e11dae4a38b6f127218143b549478c0e18544a3876a96e338ac70484ef0e1e13f470f849909022edc5b8861517912e7e6f88213170e34ca5ced0c5136d2e6e2d281df008a37c41098d32972b175c58f4b8d848a2e1e08c80ce88cf108c07e846696eb446470f4b6d9c6e093c6aa4b5d9cb6093c6af49b7806e26da58fc7150e1e359a508c41f0842280e6c5824f1a99271e5d98bab0d062e1a365c7150e2209c491d45d78a0213bc21d824f087116ae1f2850109de280c2d58a111ef2175c3658119087e44244be45d793d6175a2d5ca0313d60f942d585d79c1e1746884850109de34f40fd843e8b57280c1f283f707f217442d58213041638340dd85a70cf637422d5ce0d1142171471c88a10b56271c2eb8d3d1c6d271e88484190bbe08bc43c8883138e18662f886550c31271e69e8e268ba3280c1f287150a020ce427b84ef037615fc2e8867b1e1e375c706832f066a09948ef89c70d4e0bd46f98e3d143b0b4c5cf4a17841234b2508c9eb139234ea501ca0307d20fb470f478f836a19a416d85670f1e07ca501c9eb1c460f9c71949eb8376166c3ef497f80b225fa4e5c031223119ee38a87132805185e441867b0c2d1bbe38987110b961bba378c7130e221bc24e4cd3307e634da4e3c5831c55271685b87c88fbf1c5438987de821f012c122810f22e926e632c8e26936f10948a0497f87e246ca2ebc5810caa175a4bec97d1c1a0fa470f497d87da0fcc70448a18e2a1c4c0dd85a70af922762c48481083e0eb240dc5a324e91f4e22b860b1a311636240858d0d191f262d885da870b1be48c241ef8b6207ba0cac35f067e0a441c281951019098e1ae838b0622098a3cec63d21690c1e23180db060d1dd61af8527223d1cde1a4860d1a310c1e293850d1b9d071e2f681c7060d1a1e1a98519246117ce1b985f28493) (ReplayFast.packedGroup 6 0x34b46928d370bda125437e8d45058a350c15585830b821f2c2f48d3f0b321264697848100b231ca2c1cd45000e3494696832f066a34a417a82b184024a02025c03900aa17b437e82b10b06012c1fa83eb24023832025c007066a0c9c162850109de13f49008465093210e42c6820d0406012c6e8458d8e1e2ebc5d989c71752182c72d4583800e36e41fa80070a0213bc27e920108ca12646d889f50872370420f8cc88563001c0029201056208346f842b18bda1bf40038335064e0b141588e1f1c564f5470442b189fa13bc24c870f1bfe271c6f98def07de34b2156c007056236bc6e282ad1af50ac66c682ab056235fa233c5950c59101616a8de6807300e469d8467007210146ee80071bee36f469d820d065e0cd45df8e4d0bd6367c1799204880b001c6de8d3b005e37dc10681bd080a367c2c184350f12432487c90791c46392c33d80071b7a168c2ce8e0f26de391a2c1cd3b08cf388c1fa8e32880b06f469d85eb0cf638cc20283f51c4510166fb8e33000e36f41938335080a383c2d182c51c961c141558c62880b001c6de820d237205ec6c34039800e36f46fb818102fe361c6cf82a90072046678e81188073377410080388617001c10582111b550916778880e83ab001c2c385831b8906464e483f707f2387a08cc2451a950166334858f0b1a227c3bc8c6f0c1a075202ac0071b96381c08c8d49041a01540c8830b1ca6161c20285eb1c86369c1fc8059086a07c48d58deb10fe45c42ed85ad04e239a2202c30b1cde1c1c1858e53032204646a4840508ce06f433d87d91c86167413883f91cc639a432a8cd888cf381c0038dcb1a92083450e8dea880b0c2c7298e07000e372c08c8d49064e0cd473682c50556318c1fc8e428617381c0038dcb023235241068327066a390c1858e6f080a39b41628703055619a44b0886d08ce37ac70d85990cf510162cb87df061639bc08c8d491c0e390c0c880071b9606f46f582d310da259415483ef1b2247ac70d430b8322381c0038dcb0e2a1c4c19383350b7a10140f586f9099a15f473682c50556257a0c8c1191a9216bc7298191037a19ec0038dcb1c0e00bc10682cf04f239b42d18e1b07e221d4252832f0e1e1c4419a81711b4e0bdc21a86df0f1a390c66f8cdd222e43d418584cf0a1a4f1a2d7c191037a19ec70380071b9604646a4820d005e165c2cc8e6d1c3641e43e7910723e2390a0c8c32f066a0bd42f582f280ab0cbc19a805500e601c4179405580e6015400f8e070e2a140419c84f709de37ac0c88e6f00e21bc47878da71c8607ac38485a305a2394c6d48e1a8323381c0038dcb02323524106802f1bd601540c887db235601fc0368d7701fe38ba202c7130e221fe208cce07000e04642028b3f1ca6172c73785af1289172e71787150e2621dc6f581bd056e3c742e5857d1ac62ee4734859f0b5a19644608e1a90ef001c6e585870b62176c43c887721f2424c40e815f1b2205f46d34945800e372c2c385db10f243e440e81811b21101608c8e07000e372c38a8713064e13bc387833509fa10146f58201128a2efc73785bd0afa165c9e885991cda12644e34bbf865e0cd435e82f52279101615b87cb1771046671781191c360f9c72141199c5e2efc28084ef008e10141728465023210fa5dfce5307e6390a5dcce631c5e001c6e583370a020c9c277843f1ac60944211823117f12ede782908718252ed6231911e975b0dcc9cf44958bda16f424a85e89757071411b4ba7817a4ef25cfcb9f174e3bdc20f8ef4974f108c212901a973f410477f842120512e76539860f16092e6e256912a972b0cfc8954b8d8366164401e9226970f118c9f448ab86c2149428688aa96e3118c2a64b6f8a661d125b6c75b1bbd2da61b7921096bb14949034b4d88c62c7e1b5879c943714942eb48018ea6200250bc75b1c21284660e820304223f72501c213041e3a3a4fbcfe104b527d60038db91b6212046e2477d8efa1c7a3f8c7f1248d27ae2e7866293970d741c549c5818a43b24dbc36d20d1251e1a9922e92730d0c91f48ab868644aa450c2ff067e373413b489d8a1a0d0c3ba488b8e9e132a443c50d06861ad2441cb4d08ae27d241ac83510c121ee216838890cb421413b483b800e27da410c37725491f4635392a88f5b147c948476b86a60b1a3a8c29306f24dda35dc347214647f2344c36f05e518ce1b590688c330d8472e461790be422c8fe45d986f24cea2ebc4590a95175628c85330ea215522e8c6b90e1116ae29785548b431bdc0694581a5a222ea2b1c5370a0904de01e81368373149c1b29404836f06dc0dc8770860f0da4183455780824b5a25ec5690ae218ba233c58f007a12f42c6443580b200bc9424397a1de0dd43e842838d5a485a12dc3490c1a143438f41ef8dee167439191848227044c59341df8936442c24e41138ba62da2041c03d076501e62e491ba80bf11646784007800e22841eb85d1000f001c025cd4b00e6096a003c05f13d6001c02585ab00f2383c6ee80310b16107c02d9141104a1e440898083040e37da089c9eb000e012c2eb80ff020235bc0878d5880f3017c003804b0bae16ac38a87110cb6160403c8dd3041617640f7887704a6424c08984231a9e286c08785691ad2486c3298e14822727ac00380750bae16ac14140798096017c32d80070b56)) (q (ReplayFast.packedGroup 6 0x227e13f87ca90ff074c488850d11de0bfc43ec343257a1c7243cc91f120a144443b88f306b607040dd88790cf21a0c47782c506a223948db891690f3247c482851110ee23cc803891e90ef246c48f81bd0e8a242c0e08e2511ba14ac1a18877029e0d7c980819690ef06f40e082f305f20de435e83a5124521b6299875521291f560c487d49097075440648498a1a152240ec5250e751fe628692e48fab1c441bf90aa8f9f0d243e947cd8692183422e8d188f971df448b47bd8e76195c2a5477d923e183447241d38ef2247c3bc81ad034a23bc0e988f90efa1ef23e4c2ff07191df619f835f21a2203c8458917248248fc48041d391f21d5419f877d07162034407908b123e1ef449189170a5a48fc0e989008f7b069446e4689837a0704344478d807209223bec35f06c224da3bdc1ad11f11de63ac84348e8b05c442546f19c0e42aa373c53719051b8640684d311691b2e3b290ca8d670bfc3bd45ff89da17fa33dc6ad239118d628f822b0e6616542be45f58036004c06545dd8fa244249af45db829249d22e5c35f26024c42115c22b2425170e263845f0a9916be285835f0c2a151a2c7c2b10e91163629181f08b0f1b9c370857c8b0714c426084eb0aa915fe29393108a8f0d0c97344f78a3e1aa438781890a7a0924237840f089e13dc0e7848f0e6513de207844f039e4d2a246c6d70d2210142204123898611ac2a38123091912561d1842688ef0ffc3824465876e322a220c5370e8910d628c85e4880b192c6ed432f80320b92184c03511b50b3629d9124857702440468026856f0d5470187af2196187c2be42b18b86432c2fa90fc849f1b648cc40838b762502017c591005e453c04141cf8bea073a120c343276d07c6284854883ab14b40e9c36d210a4204081873b01aa18dc94141d1866a1c3c193800705861ae20b6c16302da2e9a0c8c5270f7a151a0afc53b082a191422741198a6e1b5c3a24059808e019c20083e3229636b41e740558a1a14943be404b808e0f3201cc059009600e42e7805502322eec3824119837a168c33d405580aa2b6a017c02f22e5016602a804b037a00e400381191b7237cc706867b02be1e2443c81910bd6367421a80588323001c6dc8df3041e161c9438e3c82bf001c6dc803d1be6083c2c390c921f2074c158859d03e1046602a804b0072001c0af8db1000e36bc43a84a5037a19ec2bf81191a4a084c01881910bba21e443e887f219243d48d59141099e000422c80048323001c3658dc30b5a19541278dc10b3a37120afc04b037a19ec02a80390232057c56c86cb0322385432c8e088323083c2bf803d048206440e887cf21f246ac43c9133250e16b46a08e6712fe17ac6d141918afe1c3c11781910b3a18c473284190b5a42e469541918a0213bc3878439032226e472b41918c1a33320afcdef1a5a084401e815f0afe1c3c66d86cb1bfa16b412788af23c637fc43c859d21f237ec30a81d082bf1b2c6fe85ad0caa093c6fd859d1bfd016608c8d3680ab00e402581190321012e01c8055032200e4528800700b2012c6d74059800e083c1048daa80ab00e402a805902fe057a0bec6f70c6a460c24d415f82fa012c38a870f03aa37cc6ec8d9d02be1f5486490f9103a36148f58e0d007a074411793a503e32dd471b41d582fa012c0ea8dd11b2a07c40c08d7c83e31c3c388881d055246bc3e68383222e1d8418486f70809075619a817d0096001c38983270e1e16c40ea8d9703020b0c6bf81f10b461acc37b82cd1c0107c66bf82bb1bdd07560ea81f1030235e20f8c70f0e22207415491af0f9a0e0c88b876106121bdc1698da483ab161c030815f03e21f541f990f9103a25f48f58d8282fb001c19383351b5e36e46d5820903aa0b0c8f5817d1b62364c2c283ed1d0907560038dab1b5e36e40ea817f1b2507562d88209000e1c4c38782d100c236a46d891eb0b4635ec35988490dee12b46e340598072001c0ea80591b5e36e46d58209056e0ab40be8d9300c207c41f98004856f001c6d78dab04120adc6c982d123a90ade0038dc51b720cd419382c50b9e13bc27e817d093a35ec2428c710bd61c1202cc17f0072012c0ea805500b20adc6f98dd91d0a367215bc0590096075415b8dff1ba21f2443c90f908ee06046bf42b789ee016402581d5000e0cd419382c50b9e1c54280833909de1c3c38883990ec21d8c38285412352129415b8de51bae0aac120895f18c2374c787865b0b3e378215bc7c9218e21f202cc97d008e2532025c20f040a374201cc0550072012c2f686fd00b2060415642b19be60aac71d40598072015402585ed0dfa13bc27e80590b32011c6d983d080b300e402a804b0bda1bec37e80590562119427e84ef0932001c19a8327058a14043878441056d0ac619a832f05ea001c19382c513ea12542c184811bfe37941588e6a8b070cd419782f51be637641588e3c892b0cd419782f51bde374c1588e18888331bc639860b087231a215bc4fd09de12640038335064e0b1471b8dfb1c26396c6e08de1090208045c54059800e0cd419382c5066e140419784ef0e1e13f42e082b726d61f2c2f4825105ee16640be849908820ab402c8e13153a38dc2408e5a80b3016424a8bdf0c162f9224ac6150c1a31aa02ccc6d17ce183c640404b80720154003832709de1c3c19a84fd0096) (q (ReplayFast.packedGroup 6 0x6f40dd86890ab315647e18f9104063aa2344c11d003115ee1008fdc872b403c7e182051f210cbe289854686130d2442a86151f65069e5088c1d1f06082c7d740c9837a06fc1be8ee680330c240d38541035e245c00c80c90af215bc0de81bb073209f431688e10efa2f0a184c1a317150b4e29287368363149c39b41a796ea15ec18440c985160e6406481ad061103260d3828b07320e0c2bc85750362194c344887f072a143437880c912ba25440f3897081930cbc16982d1232e068c06489348de30e6470286f0865f23544a98b4d12d106c600c81b1065d0e5634481a7003225dc4ad896d10fe079c4a7432f971600640de81bb07320e5445783090faa1dec69187d7065e22523bdc8d3129e21e449d46898d121dea43cc94b060e249a3bdc57b037a070499e4689834e0e641c883950d1206f40bf81bb02f621e43bd90ab1a46230449f477b837a06ec703855911c115ee00c81b183621dea14fc4592241069e46788eb034e15ec2b785790aea0a7c5c5839907220e5447280db11b923966ba8d77215523660d888f8834f2d9446c88f9034e244246cc8d90032247a46ccb6511b206245c58395115e248c47285250e6e245a5c5cb6511f12dd65b2839911f123660d188d896cb00640d846f187320e441ca86f08e6f118c39b492b8a1a3f848fe49298c16144c1b08546913f0df444f40c9837a24ac49380c912512cfe2868546943b42148408d0123da46b200cc019119d27d62ef804f093d09668c483c904b127263ad834f0e6120ee28f873280cb019402285a510751da6090805d0ed1271e02e80971eb126e63918c8c931b0a6492749658b3616fc20185e880e701cc4b2498b9b5a21d244dc88511352626369829b05ed261e237824883f307ac0fc49838e061334384497f8692426438f46e186be4e2c37091b692fb14dc36b874f06fa1d224bcc80d238d259e29b89668547504c28482a314a925d631b91b485470e0c15142b5867e0ad20e8c71303a1259e0b88c7492cb001c89745ab8a2a16aa4b0c5150bc9257e1b78f1692b314547b9428386a60a0a354c51f0d510e162cb8384849f1d54127494d8c424b0a4a4c0071a4925160038dbc92870d1474b42b586b60ad24a0c375253d24de29a903682770ccc09d4933848e4f72497c26f16c924b61bc8c7a91df0d24995463586f247fa151c35f2772134c47082a311de20348429081032e0664496814f01aa295c13b8a4d14ba1d3c34f8a6114b64d4492391ad149218dc35e837512d60bdc38281f706420a6c31a48ef91de2972496d3b90e1e238447988cd25a523be34f87b711dd23366d6818d03160f845d38027078a44fa191c5371fa608ac2c342a3a7720a8c6218a5c85474ee46ef835f09b6134c52d88ef101a42140cc80d514ba42041928323063e0c846ef8a4710a6292c470870f0fd21a7c3cf88cd0c02187453082a3248e46b452486370d7a36b445c91670cee21d41eb857c92370d3c1b9858e92170a6c33b490588be118c5d7458f8ea6163c40049018e9e310a479c50914aa297407c818f277215048bb81ae91df291c9ff8a4e91b70dcc3ab9262919b238461c487b90f6152245ac29902c64602457c1bf03821c441b9833a83a71c3c6d040c98c7a079c7f24023a122492a00cc1d301f21c3c00c8355004642ac8aa83991199008e1c888b506f64c9a00fc33f1769006607c80190046032400f40258682172a00fc8af0a3e103c21d81d3115e03e446d91550e1e15bc00c801f1b5a0f541e8401f915e147c477853d01f2074c46d91550e1e103c2828575003e00942bd847922520f8a477c8b511b71c3c1a78391073242ac466c8b711c123066c78dc905523812457c70f0af215bc4578399069e0e4485584f10c5e493245ac1d321fd22be07c828c8f57149c3d5489f8a661d2a0e9c1d312352226479890b11ba2f5449141d38d0e074a3a1c57f01b642921c9c31f037e06ec4b385790aea457c08a81a10c0209fc1c9811d0e860de444488af113e06ac3b248af86b206ec4a5893b124e2544296920711961e0c1c591c7067e253c49f872327dd227e1ac839304fe18040d085790aea457c08a811d0e860de48b3807b049a15bc0de857b0376227c2f492010df61bf49f781d307aa43ac24c82f9029e23ac45789331316263431e819e915f50444c188af126a26244c384c3047522be491863d202a067c22b892e913f06f40dd8e82911306f40dd8959128625d449689790a5a18f490388c70f0219742e78e828e8715e42b783810e86113c207862b0e9e246a43fc1bd069a0e641c88deb1bd242aa43cc1c103760d44161438986060e2243bc44d25911fde3aa92628f970d7c8db42e1901e471a16fc2051a5106c648f887711e6246c0d882df120a14441ad81c103764b942a386790d0623bc16283510f950b7e35e835b068606ec9af81d311de244417f82910a1a0e1c40690810fee4fc417089230dae242c291815911ba068488f88cf08c6245a0d8c87711e6246c43c891f070606ec9af81d3122221fc1a1835b11de0bfc1c3880d0a1a203c84590a121021a0433e88cd0362238444f88cf05be23ac3fd89230a4a4fc439d86c5176a07f2408c8890c850b7e1ad82ff070e20343fb908505220b7c0f3857f102223740a789491216148c5cd489f8c02422c48f889f122e0a1491f92c71201) (ReplayFast.packedGroup 6 0x35407a88ed04c618dc3a686d71239003e1bf8538801b003c47d800d01d3068c46f400d801a0e144898523030e03a4492893f233503a60c3800f11f600341c289130a460e7c1ce854923222174385883f12423c643a986bd001e110c47d400f870a244c291800f001a03a4492897312421dfc48e874f1c8103a6386877e801f00341c2891311be03a4492800f102a20dc88840e9801a0e1448983191242148c1cf854910ba20fc78c86bd1caa1d3c48e400f91be00341c28913124a1c341b0855b10861af447a816906ee484486888f0801b0e144898523073e0034468800f11f603a40a784b3108e1f1c2a7815a81d30034468838512260e7c0748f19108e1e0c0ad800f12ee23ea074c00f11f600341c289130a1a248428489070a16240c28385230d7a247434f87b711ce15844928361108603a49ff8705101a421484081990e76035431b9167240212622b0c69f0e9e1c0a0adc1a111bd003e00681a911a1003600688fb070a244c28489070a1a24848bb891c801b0e14489839f12f220fc78c8523096624645b888670f0625dc28489070a16240c286892111ae1594007800d0ac22e1c16a838b02b60d843dc88a70d9125e61c2891310ba2dc448c4977870a244c28489070a16240c286892106be247434f87b72716239a18cc5230631210e294839f0d8e210c78149738e161dfa18cc3430a1a1c2c1cf839d23220c64895477f873e0e740c391908ab7148c1cf8f190ab61dfc18c925491af0cfc1a088f111ae239a378c24908e21bc24b8c51d11f1163e29d858e92df14ec47c496d80ce4fdc8a540e991be234447a853d01d23e9a49fc39f073a1c34294882a8ab70e7c2ad4385870a24fa4b4c41103790e6e1cd8dac92c7103c8de846d031a062c1f0895d8aea009c1e2849a8737062c0c6839b1c160f841e280269263075490f48d78d5a1eda420c0391199133e2678427895a46b21c2c1a5123224741c28517248221043ac8427124a471c49044278a2e2104406892503aa237a1c2c427070a24c2213c427123120c61e789588ab724b48fc4427884e10641c24427834a237a1c2c8d71206109c490855b070a23fc48e869f1305109e213852d124217544924427884e175449044279242061c1c2839b073e0e7428c88ff120e2494229850f0e1a20ac41884270c02183c473835524ba247246bc8d706860e141cd839d11fe240c91f860b08a63b2a4adc35f0a8d0e160d2838511bd2556149924892a719e438f89518c024b6a44fc3b7045a06fc31192c5039d0e161c285190bca156e3ac891c899f061c1cf839d09ce1f1c0cb43b18c16151a1c2c9210356254c1c289510a661c2c0c3839f073a0ec440487bf11a24c444768651113d0ec62838554870b156c4908953127e0f942a08385124a0ec428385e487630d7c3858187073e0e741d843858ab624844a9893f0a82154c2a88385099e24921d8c8090762230c3df913b2449133e2ad8921127e24341d284ad1a0242144bc438587ca129449283b10a2614444818907272e11b41db927102f606040a484c1070a101a1d8c3430e16061c1cf839d1012133c1d849538a5625024a8c7551239253e25683a487630d7c2b2856111861efc40791ad032e0ec493b455b8ab625024a5c093030525061ea890c91af144c48148418a661d542aa455b923a14ac0c3884111ae2484289893f1206156c42591c691af0e7c1ce88090e162482420c1ad035614ac1cf87bf101e210413b84b10d7a25044b788d712c64c444aa87fb238e25ca4a0c80f1242093c49f91c7124924fe0d688fa8ab724944818343035623442e5855b11da0354328928292770d2c8ab493786a61a848c940598b92016249ac293270e15f49084207a01e3b241038fdc8ed70a4c3b5492d873a0e7c40442f18a361a7c1788499269611bc493c61d0379224e3318893248d248e0368872923f142c50d458f86e60d3c28f858e92370ca485647bd902a20dc406908106c2149428687bd167d245e1a193ea909f1d545b7432f8c160cba267c4cf109e229a488c59d0bee06f200cc0191391163e00c858e91f3006448d432380320c8a466c019119913de00c84f68577006415d416d803205b20e7c019039d101600c84048b0f00642c342b180320ac215bc019056d123600c848c91d700645d34079803201e2472c01922911f7e00c87de91c300649e1406b803201aa46ec01926a9236600c8c3891ab0064958469380321a4a469c0191e1d233e00c8d0c8927006424948c1803224b2457c0191a291cc600c8730912b00644a0464f8032193a444c0191ce121fe00c8b4e90f3006485d47d7803224da3eac01926f51df600c8d468c6b006431a477b803243da378c01925e91b8e00c93488d2f0064371468980322ec22bec019253115e600c92928aeb006486e456f803249ba060c01901810e4e00c9074838300648dd41bf80321a5a0dec0190af9009e00c802683770cfc9f540c984364d6200cc8e10032047400c81150d1200642bc85750ade0e640df82850192070418f837b22be0dd403d81ab0ec61d940dd87330c5e46d444441bb837a06ec37e8e82838306f43448019073206fc14280c9037606840d581c11d0615d42b783d50bd107063b281bd038206ec74186fb05ea22220dfc68900320e6437881bf03820e4c0e988d88de306f40dd8d228d13)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x24d6538842b15c524c657f88630a76211c1bf81ae925b1d3c3d782b71c06222436a9426920f1d3c39f48399606241c54447ed8d9e2222215c34108c6142c055860f126247ec26e842b10721e0c3f6892c92630d0442f88670fce1e0c496c239062e4e2a11cc0ab0c1e08e2426c671109924962858ae292432b8c28586109213189430f81bc920f14943de4673a41219cc9d148638a662c022ebc57f210a2174293850b0bad14ce43181ad0a6521462b68850838f1c0c4c181c70e1123e6282867508f123d61e2849e8a67218c29988f9158a241c1a181a511ea2c0c4988a3a920f094c0d2890914762c0c3028ae291f31c6c57f488586be0cba2abc55722d514ce4d18533110a218c0d288f91511221629988631346330c65f8c2716f606945a3453390c62b1457f87552482268c3aa85331109218e4318383120d218e57d81af10c62b1457e855b1605218e562828b134624849d6886292434b8c145491d893e056e388853f130e056a48cc17b0ef9241e4838ac515f609f44d181a31232149c51d482f8ee620ba48ccafd0e6e29c2489c50d0a96211442a48dd86a20624149816906ee311499a88dd1269084e10993b08c232bf43088b02921b101496447858a4e1e142bf490795fa268c56281a315f62a241838a3a9007118c674461195f62d3454446058a5a0d7c19785130686151c972838b0c2218144069081244a491c2d986690c87190c401882c91eb0d841af8b60910b2b8c47a8afc90872214416476990860f42006c00d0ed1240e00689c691ff00345c6478f801a1e3a3b7c00d0edd004600680108eef00343bb482d801a20b2417c00d105d23ee00692028acf00342b34773801a1dca3b6c00d0ed9218e571886314e123e651d8bb7160523d61a185130c1621bc2a3863706b21d2a476d20f11da43b2478d0a5020523b607b91f491cf459c238877a91bf4104967901a8e371d5486944dba1161c2c850871b09b6250a46bc50b27d92346231845919d5226e1a387d28d1b485444d868c914f254c38e4087801a0d241b6850d0a9642d442e885f2102422c8d6941d0e3e19a42d985890c0e021a43bc36d030e1c3460980db04363ea435e8e908fab14ec3ea48478e9e1ebc3ea4843802e11e23eac7490d9e1f523dec36120fa481a004cddf00121eda3cec7bd1e091dfe1ae911e8e7f37e415b46c983b20b122b2c67912a115861b6870d030e421484082d900ed076e0ed8e8713e907f6006852d06da0cfc1c5880d21021cec39c85b30ff22cfc3de867d0d0207f22adc7bd238d150e2d183ca8a731a843b544cf8a7625c225ac6a7272d12ce24692cd08090b361b9853b059a1f540fc874885370a6c946439f8db61b440de439d814e1804393438588da4572192c361271a481a18ac40f22510c4e23992ee82d71894399415b87860f1420286f1023d03a628d8962801b0e140068912801f14ec007400d801a03a428585090a1a240c48389210e1e247434f840f02b620ec1928dad121a131c11688fe82b7003407485430a12241c2868921123a142c481891922ee23ec34f88d702b624941b0838b10261e04406908127e21af430092690cc9056e074850d1242247428588d9120503a60b5890d0a46056c46f891d123203a4231854b10ba21844339081107e1e043c18313124a2d7478188ed260623d2189c523062a23b486987fb01ea1bdc37d8312862b003426189070a46118c18a80d30eae1d3c47d8f0512410c5631b864b0c8a198c34985cf089a0c4e1bf839f226a053c95384b482d7056c46f891d123203a42319341034605ac47688fb06ba1e7449286d704c721dc219415b923a24640748463073e0e740c385270a962174842882b0afe1c3438588ed124a248432884b281d3247446881a911f603a449281a111be149c0c3891904c624340ad892d0e160c54490877511b2115c481426391a206a447d80e9124a068446f8527030e0e7c1ce82630ff623b418988f509961d3c490870b24b63c12189c8d1035223ec48c81a111be003426388ff0986241c0ac81b91142115c47889030d4e4aaa131c39f0d7a1b6447a815904ee440c25a415b8a4e246442f82630a9503a6468815b001a03a448685250e1a0c4a074c5250e1a24641cf839d0342237c0c3836d1012230c42f873b240e23b407491fb120512ce00685fb121a130c483851d22ee1d3c94888fb01a6509c78888f111be1af435988f4888713d494b439b8e7e0ac218cc60d12fd0c4e1cf839d030e3ca41b684ce801f1d9c3a4400d801a24341c28913001e142c284850d1206241c490870f073503a631b80eb2369003e18988fb070a244c00785250e1a0e7c1ce9191030e03a2189c3851226003c292870d073e0e741b09191062644aa007c00d121a0e14489839f073a249429b800f11be061c293831911f6110c25989210ea639048c844b3924a00344868537063223ec22183851226003c46f852712e5110e1c289130a0e143447c892086332464492800f11be0e144898527001a243418c854d10ba219c84287830886234498888ed24c22472221c00f11be0e14489835f0a4e1c44006890d07160c543bf850b0a12240c46689068633003448683851226098e22e83d511fd003e00683851226003c48c845d128223fa007c1a311f60dfc006890d0a6e0e14489854d10ba219c3f78783001e) (ReplayFast.packedGroup 6 0x53c31b86bd01aa110a02ccd4b17ae031c02c839507aa00e4074839080b32f5c089857b018e4b4c1ef8b2503f22fbc38a80e907aa2d844418e2d00b2274a1cac57b02264b4c1ea83948af72f5c5b888db0226031c6a5871101d226441ea83918bda220c8278fd70412400a063cd4b17ae031c08989bf07aa17b44fd85fe818f0f540898b7117ae0e444c892d3007225dc063857b040d0e465b888db022626a2063c8db0722031a3eec50b179118ce31e8632872b26d44de89b113820d3622e8b1e856f1c549d0420ba7ae45dc9c441259446115c5054113822609f45b8411387aa2dc40928391056e00e408980c6824b0adc5b88bd7022604946ef803901d2068c6a5937f0bda082a089c12517ae0adc6ef8b71034614d438880e906e61d2c31b937f02261f7449a85ed040e3de41ca4113920a0d345908b7d0226132433193e10a9904de2128136856f04943728b7103462f5c09283d51106352c15b477394063b2224dc0d901ae1dca15bcfd7209e400c104849b056d1b961ea85ec8ac71c442b1449b91e628a21c8c1a30f810d365bb878516390ade5bf8785164d044e089878516fd0ac62868a9083bb14d422681dc8087011c021849a842711cc109417582ea2632109c6e5121505f60be849c824b2dc413e8bd704262dc41a6839101322e043d7870f056e1c1c38482b1073e1a842788227179a0f5400b801d02ca049476e4bef873e1a4c3814be1800a286475082031f7528661068a1897032c941ea8a4896332c64240848303023d2258cd021030212147a14a498db607ac2f4421387aa084c5eb857b838e1be4592421387aa2dc45eb87070dbe1f6436d870917c2236c10986930e2a03a4524421396e22f5c38386df0fb22f8446d937f04263de458c8395872a15ec104820f1f05084e9bf820b9632081e10382131d52082c7e14b19920a2e04a068b189493220c5244205800a081410782011f9d08167fd82051f7529268018fd71492082482745ff9fb64024104905e8af715ec7d742b78f5e1c1c45486db073e242415b82270bfd2f9e38f8be3868e2a8a5f0c1a316e12ef62928527148929265de8a4897bf15a489c4b81920a4ee458c878517022d4a063c0e9236a45f48e680672296073c063809494934e4458c8785149104960c5812497bb17dc94b45d191521742592c7030e0e165c5ee4b1996522c6458f8b2497bb1c1c1ea8bdb87be17a25ebc39916e12df65be878516492cf689b8b3c979f118c22c8c32979b0e7c90e9334977b118c22c8bbc97970d1c566473f87f20fb475544b3a4c60ca408c86d70f5e12cc39f4bc988ae2c7a5e2c2bb03392f0e55f84c9158519ee28e867a978327d448493e2977f13ac95649f9921238424a6c6a5129925de4418b6113a613244fc46af8d5e25da5ddc071237d2d061b0835b168116a60ec86a50bc616a2399c7330e092ee67a98a608d0b2b7c3428aec91c3147c4704b7596ea2b6a5d9c14f0dcd2ec64448322975f142c5574bad8dd60be25d4c50d15992e9e2848ac2818f031c21e42638dd6098a5cdc36916a52e361a18b16942741f49124a0d808e229232ad04f0caa414a4ffc51d082a105c0df8575093913368bc890880b3133482783ed07f2409475f81f900b123460b2816f11a2458c6b249f99426283458f89d693a7274c4ff8b1f13f125360f58708878f2724063844d087a25341e381bc9717062c9c74b7988b2118c573416b86aa1a740b54b7589922bd25b8c54112e706bc9a0828a8e670d542f086fd12121cca05fc973017e009a5b7c33f0efd2d967e682d11ff12d86441904696a7149c6e74b2196f22c845e4830717892d3e77d8ebd01f63c925a3ceb71d76195475c476f800a06cc02b94230edd017e231805e9437115c3ba4a11867e1ad240bc36110ba205c43349f589d6474a4e4c6270c4206f24b9c973004d084e10982068f6f1a843db49c7887637d421f4983800e4dd24bfc5e10bc606f24bcc47309811e9e2a687a7021107b675f81ed1e4d25de1e1901292e7458c4c0497182e2475a4b1c8bd12a71e0c12048d182de23424a8d1fd08c6435a0e9c29903a524fe284850b16a524d68709251175924c6236851b1c692486228911c91a305940134839940e115c50f468589923582308c80310c6377c49282491346184440190d3106a150440189a310c6377c342892514761e1454446118a8209f4308483583460922401c39904911a1640188d11a15159e30e857c84932bfc43187790491124e3d7868885b320d421442b58d12509a124c2d915f5072e29d837f03121c3c7308249018e02fc23884930ef9072619f83610716203484091ad210a340440787f503921a140e582b485b32bf4498886313462b14146846306aa159c16c851f1bbe18a43b2911b27c62c0c41c93eb0a122bba41cc33f153d0b662318925160614941b093eb27ce152c19f863710ba219c54f90810f064fc41c686bd107228ec9b282d915fd20e68428197182e053c8eb8ab28acf24846ef87b70eca1a8454f833f10710b6611183550d424c348fb82c706520a543bd93988393420492385b30d8205440e48567026a1dda0e4c3452102491c2d990850d82305c16c8151056607240e5882e92632bf449f89a3158a24c4538893506824eb451d85272112035429d93aa92831d3c0698e550fd21fb249fc9310511)) (q (ReplayFast.packedGroup 6 0x1ea409c402b80461cfc062822f25aa078435d87110832046407c8739032a1d9c779811d022a3aa478d802b012e015c05987930f1201fc04083e50ba617b4807419584fe4b5419f8387101a1aec842870b151628f42b88ab515e22ecc0ca473999f603a439c473f80461cc4142473996c6342c4508c9a8e5310f47ea83c312d11a6635586988dff0c847d246cb802e004c0bc46ab8d561cfc5fa46ab87ce0fcc1fa8eae8d333ab475a45e780a20f3a08cc1190532008e0d480228533031473041418532050483145bd85264f442f391e90b7a257a171c15905c609da08cc1a902322b1a337c39905b90466582811914e510ee1e2843a873b0d4c9f186ca84673b541ce82328c9b103c3264587908e25aa08cc587023116ee3a787e912021a7c3cf8321063e433c30e8689037a1d1c2dd86fe8b0f19bc2c3852d1615161e2c3835f0706008c34c938b101a421484081990e761aa606a89748d3319bc5854587831e0e0c2c380d517f5161e2c3866f06be063c1c180230a3e2c2c296879527160dd440690852102065c39d8739029e2c1c31b86bd045625ac17b81f5131207dc14c88eb1dc206f2326cb8b0acd161e337922d0645159e8da839107c21ca2191cb0b0a5a0c8a220c51f0e4e3b842b3432396161ef45454313864618743118bb10b0e1a6418943238a3e4fcc92288e10d561934191438986a614dc28f870f081e158c5c580e301ce23ac013872708763b84028861d00a60e242c384410e9a1c8c9df45638a6e147c387840f023e2e2c0af83e111d610fc77084050b0e11cc6ad856287371aa429d851f023e057c325839b080a06fc6278986908f079410a47318a7603ac9d542b586fa1d3c3f482b50e620c844238889045606f2423c74f0d22433a337c383108e008a2b8c66f15690ad62b8864d0569211e46c8b068fff05042ba88eb13011ca647587268dd33b84457465d8c462382287c21b27b6347c76a449588a61252056c0ad0e5104660d08a3c80472b94563811900462c141b0832f1611008e0118ac6883b1ffc9f74099874e122a011c119004609fc52c81a1147a14b4487825306c203e49168b9d14e60e2c075880d101e421484087e70fea34040cc91ad029e1af442391d715420c1415989351755008e0d086e9160a0d540d091a1147a2c1c29683610e1a2964545863d0f7a492c0118311067e230c463830315421fcc3c08ab50d42485c130809915e2082457d850f0cba224c235841d1011211e1b08a3d14e61e549c58535101a482c84084b7248e12e431b84428dd32a2c582922d26ce1ef2323c74f0c8d19de3a786768d930a4c1aa86e90d2e15bc3644227844e4d5a259c74f09651ebe1bc8c7e8e93022c01345c786f23c5c90885c70e991cae4ff844e8e53114c9a34701827e051401344938e9e3844350861f09261c0a323c37d125a13a492b87490c8e124a259d2370db23c4427984e90c9a191c11f81bd0d3a1c043954119958e068408c8a3d160a2c241af8d5107610e263228879080a161c1894225844a48aa08cc389161604642598b068233344458392630dae0464246831f0dfe128c39643899802300c56381a1071119de3d783551bf2211c48383290cee44044e0872c8cef13ac30f89090e52124c33b4389947a2c2c57d8ab521a62a2c4508aa1160e37e44a38e1109d60e2453989f90c3e1b3c4df438984ee4214406834107122962601cc01160e132c5854c01960e1d3c5854795947a2bec5398ab50f2a4ffa5fdcac7147a2bec539835f0a564f2a0ebc1d7004d2fe631e87f097ef248c227438986ba0e22352c6c70d6509161ae82ff052209143524bf5a03a40fc1f78eb683a7088c1ba81d297df1d5436b858297af1d54932484f8dae213a5e7cbcf13a92f36306825b231e2eaa5e5c3790e9a4a8c17e4b81a162096a5bfcf110bb2171c3a84b7d8682286a18dc22916490ace19f81c51daa0c6c15945038c02140a5bbc45d0a992dc61b0835f16b12dae22e8ca296830d045364935806624d2598c75b128d12fe32880f5097d2c9e1ef8692922711644894b2586ea455a481c4570a9902b6056890296430d0c5214b1da7fe2992405c34114551fae307845710161fac919480b8a1620dc4059234925713244954a4988ae11644ec458188c6160412d44dd8a1613724fdc0ab145521565b588551661171e2e3930a93a71a8438149c18d2206f24dfc56f25dd260e4ca80ab14c520e6573845d15a1017e02f88388247148c09145b780c216da1c8d1cd0721098e52485ec82ef05dc13142bd857a260a249c74f0925056e0c4815a91eb051c47a48478a76211a2c6c4c30b1924ee1b7893a930f1c4c4c349b5867e2f2a4b6c35f1681184602c8610853710044b6423f8da60a6a039c23f00e5065617f819482471424091478f86be4c6a2dbc5b70f1d239628e88e4891b1d3c24649b181aa459c905498d86821ad243dc50d068621ea4bbc34315d5031e46187bf235a491c68080c7020520be285850919c5123634e848c8753142c54243a787520e9c41749358242240a479c35d11e5245e3058b3e920b053c3a844b38e9e12ca30ad32f0715137648988550c2a137472f48f38c2a2cfa459d41715991a961a088b28bff143448b457b8a1639621cacf870d4a06f21c8d17d039d07e67c58bcb232901665b8827d00b1044e35e8e58818f) (q (ReplayFast.packedGroup 6 0x1174655484188ea1a8428f856301ce038c38088eb004e0b2402990ea896b12d442046af86d21eb435793cd08ea0f545e189be91a3132455f44399f0e11d43578351078e192c3228405072a27240ec930d11a210e21e3c0c5044a46d41f0802707be0f1a4dfc6d70e22103c29a8f87047649e40a780d507be27d426091b507c2057c1ca84ff080a23ac38289c726411abe36b87110a6a3e1c353846d07be36b40a58bbb0d5e06140de49af8c1a0d245fc498188c61e12326c74f0f450e2657f814306c6257c1c48acb0c9a2c324bac03901d11936326836912ea2ba448b8b1292eb0f5401c88cd16e919364438b1287130d8c4af8acb07122c321cec50915e50e260a18389073a19ec2b7c3d516e90e7633d93c50a4e152431988670f060e3458a895515720c0c52e438986a6150428f83890eca0e74397861d07be15ba2b1c5350e1e147c2b1864c92bb115c5b5487b8f260ce4074443f946e245c52143dba58e28e21b1c8931481050e53e8099951e224c04c8143035228b44ae83630a1a10fc308834b10f60f6c4ff496985263fa243dcbd506da130c43d495d86c610fc59c8c490352149c286861113b6118c2a5885d12ba421413b8c20928f06a4308487b847625a472e443f86c610fc0d489be8fb329245e7443f86c62cac59c8b370a4a1cdc0d489ae86c728b45488a93151a0d8c3ad89070a122a1422b82e70d7a274a0a1c099151e224c3ab81a9028618445bf843f0a1a28b44ca8a8d14fe118c4a3443f951e050c2498a908287026454788930352236c0a185330a4626020a1c14306c72a448bb8a86828706a451688db02862a4449b8a7e8287142454889951512241c5bc8946813302640a1836315010f6e1498fe9150d0d8e5b28a928287224c5478099145a2a043ec8a7f151e02644498363145a2a041ed843f10f6050c4eb8c3e82870d7c1a185270fa64cc42a7819904ee053c06a8c37185e050c0a486a7029625d40c1487b951e02644498363145a2a041ed835f2662153c0a786e7150d0f6e3ec83db14fd1f661af8751029e4cc42a743db86be14341ed8a8909863dfa1edc43f0dae2a343ec84c91f0e0d7c1a185270fa64cc42a7814f15062a1406283da8fb30b3c1af85270a1a08ec43d82d505a21f647ec443f8c220d7c1a185270a1a1ad4261843f1c8a171c4eb8c1f176a273a4ebc35f12af4cc413b443f92ae275a1edc4f513ea10fc1ed89c896c70d0c2868b6296cb156c5464b6389861ad24abcbb5187510e636b870509ea27d421f843927263b0204cca8f11260d8c04c8a9089af0d7c26b4099908e124c3db83a9145a255c5b1835f0a4e061c1d488e9150e2a345448a93150a27fc261846b0b1a1c3429c926d04761864834919110be04c402e81530d7e1b0c31c809b013e02625b1c07309261edc1d48a8d15262a1453f845703720b9c0a786bd16c9255e29381870f6e255c6128c291846115c8fd885d10be421404f8b6318561c341b68d0105ce42d4081814f00ba1af431d863916ca309c60d84c308d61afc0a98539232204c404d809896cb3e1c1ef8bc096c71a843a789370f464c5a1b1ca8f25fa224c1b18a2c93ff2a4c5ea8a7e86c72a041b189ff151101ce350835305261b7c3a28d13058a01cc38249ff925a298c54383410d6a13241ea8a8293f316fc38249c18a1a096c22e8fe0937f149c4c0ca63151a1cdc4ca4975811602fa4b4c6bd029e2da453f492d8a122a1a1b1c92d06c62a1a4afc8931ad91bb622b8946885b10b49ff45cd8dda173417c495d90ba0dbc14988571525251e0ac81b88d5326dc3549278926b0d0428486b4925b4ffc531490d95262a3453182d31521241e28f8b3091c3068c54b48c7954e299439b8aa2915f183402a48938342068c145484595922b345348ac3158a096c422858c90fb299c2c08ab68b8f1b642e3487986d62b245348739158121a65b28f68908f1ab4677824726b91fd62618af48fd3269c4d5899317022d723d4c9a71356096c4c9479596ba2c323c9cdad07aa00e23c4c4570db91d1e54f84c715311cfe54f84c315391ce6292863d0c1e490a394c4c916ed1ba628f862907390d8e1b188148d8b0d049bc468d95660c0c52b466f8a1a2a9a334cf5314b90e1e9e28ae115f20e1c53746438a162ba22ffcc0b09922ff22c4c50915e915c65748af525662b6a26dc6f712190e96433878317710e1e22c93ec86c720dc2c6432396f2447a18cca7b1e06299a159cf5314bd097e548855b152507861b0850d115617fc261845903c1079e3538fe9242e1c24381829706c507861a1852307164b9459f880d210216241d2873b0d7e1a320cac25f01aa4d120b6c52506b60d0c28691dd25f621f44348589101a17c484093f10cd21b143214139a62a215a059c51b12b902060b6814111d50036337800d158d01fe9638987139100ce1bc86d90057058c61e40238522079c13b815927390036550811916120684011800d04fe0cfc5828323147900360198023160a2d9c51e800d14e5008e39f827f25f21cfc011802b067e04641c5880f211647f403f8767018a18d42b685690c4e1ca467e407f80460cfc1c5880f211647f406286d915e2146c10b86e880670c1452c400d867e1c2c1c5880f030e06dc84591fd0fea1f9c406908506321b8430684d314b2136c1598bab03320874019800d0242) (ReplayFast.packedGroup 6 0x28d415ccf870dae0ae42fd4431857e290c23b8a2a85734bcc444406f80de0ae4290814919de1ab421882c88a4326a4290856f8ade17fe3fa8afe8a4301bc03a8521057a149c2e08861104e2974586846307aa2b6c1fec5d307f9148603782b90e1e0d4c29082bd0a4e170442e908526d917062a6854908c60e7228fc58d14dd0ae64d4851f029201bc53b82bd0a4e24841a582b925fe4ed433c83350b82218c589850d1226507445d88370a96117c07482948b8320bc589941d1162219455c45bd8a1a29e228fc51f0b7a342426184c910c60f5466e45bd8a3e0af42de85270e6e15bc43184c31a0516f62de886307aa17fa2dec4c318150ae61a582b900dd147e28f89a884cf099ca0e451f8a3e2c4a290c29311d64ed228fca770b022c3224dc49b04411376162800711d50af615f8a4085730a4c3d0429587aa2b42136c4c70fea20bc5898adb114e2ba2133c67925fd081e4fd8ea51659051622c84dc827b05643c7406f857e1504887813d0e1e29740378145035e0dc414a88b70d5e099c15e826d05824544396406f8306297409e8541057e443c0d78521052a22dc037816f040e1c3c8f285c121f60b0415c872f0e5a147c25e45218e1e0a4c2de8399116e234214ac2bf280104f62a087e9027a1d7c52e8295028a279c3574295827a15043f4875f14ba060c15f910f00de279c103c6e5040d01be365939b0d5e0a54037817885830b043b98ea885830b042908f90858308345018fae827b150415f910f0526248409e817b11d6475c8c0803907aa1bba09ec3750a821fa43af829323ee46340c19387027a001c0b882c125da4ba478b919d21f638fc5ad88808583001c14983750d360b0449d916f0b9202da160c4ff09e20b02490c541057e06ba475c29324520c6c38047e98a820afc8d190d28637063418d42bf83421fa2136c2bf04d9234687d820690fb039c3824841a0123eb4107820120be479c7ed482f8a1a2c4a405cf03133107fe284858d08d607fa3fccf6d20b212b482347e983460a323e7d0691cba49e4591823a82db471c0b68c1710190a8e0c3854910ba421442f836d20d239740818d01036e17c42d986bf095e20b48c8809b100d08a6231845d13f9031e063825a81c32be45ea8ab0817b0a8c52740a58452038420980bd014919765808277157515ae2b4856b0cb91ede1498b25000e0b123d5c35312011d263a78e108e7321f455d46af840e47042ac455d83ee157221dc5411aad039e2b685690de9038e28d840f01ce038c475843b004d1a26388853b21e51a161ae93db129e4c62012c025128e050c44980250c9a28ec3428a710f561a22342c893028600943268a3b0d0a33ac49286ae8d0b1a140d488628d5f2604344c1a913451a164838afe818f422c063436b9456291451f836b0e71193601281a900b20a1a2eec7e9135916a64d58981161d12d61b48527033249e43e2850911922be49258af2811f023c3a44477947e16044c74439865228fa1e3c71111990e561cc90088713290c4798a2a869b1434521432b901644aa060c509147100960128afd004a0e240a18893018228ec1b4832b158a2c0448b8ae2865724945628ae30656115c2498b1f16050cae4928ae316fa29c2060c02504920e240a1889314760da456280c106560314580889d0ab61fe459f845d160619e43008ad5044e10f42d4868908ed0cae16a850d16010b5653891b71601030629387b70f5a01ce581832514e100961c48143112603045648025147e01cc9c88527069a205441b854907aa17740dccaf309922b62039cac9147e1a84039867b0c9a0f54417852715e62b9c55b8b1115b2114449086dd03720b5497840259126050c1c480c115923e1c51f832b004a184423a8439078e18dc1a6880d2102491c58840259f0e11d4207852706ba0d344069085210206642a780d5029e4a5c31b83e1248e009447584b51621009629389a7004a29d21a6cf05161d03061c48143112603041a683950d0a0f542ee46858f9e21041ea93d30d5e1a1422b897690834e4436b895507aa17749e986af068642744bb8af7157611741d184c903723fb416a902c8d5f4e4435787748f9f1a8433d864d07aa4f4c34286af88ae20e2342d3c5163e1a1457c443f8eea2c7c1a08a7a872b0e541ae843e872b1a84326867b127e28dc5e48a44869b3e1c2a0834d0a4e0f54195847512624dfc357861108721d8c1ca9437213a1ef456f46af9302149c1ea835d1f161dd41c587bd08ba203484281990a9e03540a791b507c2267447584b517fe46dc67044b58dae10144fa8ee0872b2b4c22e889d15ed0d36498832b069a0f5451c83951e0a290a1cac80d102a420441b8b5d0e522d421a6c32b1ada10e4599880f21160ca2195c541108206ba194ca2b04b6290a060c3890286224c519834d0f9e4c3c357930f096a11d41b4852707aa25742a5885d10c242143c08197029e0f7c1f08329018208943808027011e060a194c6d70c620ca431b8645072a27ac38243298dae14d47c3874d06520c7c19592e1072a06f49e887048f9f1a8433d864d195a1abe1ea895d163e2b3a25ac52700b212d49878981138627b43e789f0896b01641b486a10cf619346568981138627b439c89f2869b224c0a18389146615044af86af096a2e9c420876307aa26fc4688cbd069a32924dfc633208e)))) (q (q (ReplayFast.packedGroup 6 0x1c3c381870903d6128c40084bd0c5e15dc2fc893b0de9044e089806f06c5099e03788931455044e150806f004a099c1658113013229dc589834915964f6c479880f04db422c136426784ce044c4174267854201bc01285230a92219c3c180990596044c1338a791e0a29a2165c1a9022601bc04c8b1313520af61838b0c8227044c356814925fd052e2318b10822701bc4498a4102260a84037814b004a2bd45898b631595044e0d482a102964dfc089429581321524433878327b628ca0a5c06f112629042c482a100de009425285ff02960264291854910ce1e0c53b8267a7b62b2a103d3db1a3e1b120a5c1a9054201bc01284a50bfe02640a593c525a6163c06d84b482970a84089c06f0132009425285ff25ee26a2037c11325fa01bc15e4145948628fc39b898e81cb290c4c78a37040e0512037c11325fa044c0378283105e044c037814905a60d7c1418a772716203c8458267162501be169835f052a01bc53b938b101a203c842908b0cba0afc28691b704ee2bf2037c295022601bc0d481490a821c3c28e83530d5a214c677876506fa127c24e85df0b3e13cc27f846f269a0b2c444874d275219cc317891b014a052c072933885af2aac13b8ac4852b044c0a4867b05a60d7c14a8b130a1a46dc58642959f1616f453c832b14ea149c2a5846d0fa61174120880f21160b5c33c87b105290cae4a9886680df044c97e806e8627422c15fcabb04b62ada0b6c85516a9044e15f8113145605b4089872e8573303c2618c10839b2fc42618bf282db149c089816d14de14240f8885d210a42040e682b907f629ec533836d1cba34047818c170d7a053c53883df07c247947b141cd822629da0a8c32b1489044e15f8151018205b451c8a3f022628cc1a081cd1482130c15c8a3b073e291451b845727d5073615f832b148a0ae4520411382a20afc51f80c102da06a44c7846314820ae41fd875b148a28c44e9836702250546293816d06a60c4c1b883410c0e1a841fd815115e62be4558881717aa47ec5778ae11f0e0f7c2b589271075054630383fb0682149c12980df16222adc40b8bd503e211dc57e40df8a120d7c1a08527030e4e2c5da86b50eea203440787830986132422b90852102153c0cc86af0e1a491c0db86390c76195c32c80df15660f5455640dfa10246b4386805d030e15840a886c1043a037c3cd88050eda23ec27383ab039a11f42c946af96060f5456f460795ea15be284856f131914861ea85fe87f70d4c38788eb0a710dc6189816d06e22bcc56181a90a42181c2838b3086e30c4c0b683530a120b4c35083fb15922c440d48a1706e2241c1b689a716f24e1485a8b5306620a4c31b93b287f71a84284860703522b3c1fd869b8986132433fcac507aa2afa1fdc1a90a120db429385491cba08ec43086bd029e209c8eb8aab17aa2b141ea86a90e0a2afc4ae8ac10b9e0fea303c527057e150430384630a9621843c081af0d42285c3ad86010cca173c38446078d42149c1a989ad1336285c1b88907133e4e148fd8331052621744f388b8886325fc382439f9f0e1a841a9856b107618740de839f13f10c4e0b682b908622bd41a08509131a17fc586831314362ba2290c1a900dd10c60b682b905a701bc0d48aca815b183c05642b986fa1d3c3509291056a1d2427493370e9505b615f82b9145610c416982b902da264c53a8a7b0352156c534443185a6149c15c816d132629d40d48a691f161f4c3988a6c85a729e415cc16d26fe0afc15c82d31486263c0d48a33086222ac522443183520e565198a430a8228fc8db835b262628c2195c52506c20caa169c2b926fe149c2a488670f06217c845816d05a61ea40d493ff15990b4e15c937f0a4e152442f908b02da0d2412d87a903521ad456442b982da4dfc15f82d31486290451c898f098613240d48a3b146a28cc29082b912da46dc51f42d385a62bdc26184c90d5e2c02169c2d302da4dfc1ca81a908620d7c8db85d983722bcc2dbc4c30b030f5457e43958a4e269c4d087cd09860e52218c8451592031c567439593460f544ce42d385a64dfc1218431072a2b3457b835f0986132416a82b915b90e56218937f0f960e52218c1b915e60ae42618afc872b498442242d382da26a40d4843a82db05b4169852726fe1a6c2a4885d210a03e4037839514f60db472e90690206340435e863701aa053c8eb8a6702b2110c43143958a4e152442e908501f20afc3b9886304ee4afc39c416d8bb20b4c293937f0d361524433878327fe217484280f902da218c422827706e21ce41498857162e1604588416d8bb21a6c16980f900de4dfc1298521072a05b421843958a4e4dfc2a4885d0e7216dc58b8c17072916de1b2823b0a4e152442f908b10ba094c2c08349283a1c7c5888af30cfe181c72e8c170b6e279c7de45d985a6149c9bf869b0a92219c3c193ff10ba421407c806f057e1dcc431884504ee1d5c39c93af0bb11dce2a0875f91b606ba34dc69b0e5f29bc26184c914e20f54535469b85a6149c07c869b10c6130c396caf30e6e2bda34dc2d30d362bdc26486af87aa2b7234dc5270e6e11de1ea81b888632c3c58b8acd08c64fb20b6c5270e6e2b24588891502da2ada169c2bf145603e415e8431057e290c23b8a3f05a629122fdc96d0715148636f897088ef28e426184c910c6) (ReplayFast.packedGroup 6 0xb2a076c1890a7e261c1bf80ed0d46136c3ea40ed8312146c344847106fe247447a8918814707e40ca806f11ca062428d868908e2103c0ad837f073e4b2405184330efa051c24f81ef217e01040ce40a3873e4b2447288d90312146c3448471275a0dfc29f871102d2059c08f80a301da1c942ba891c873f062429f898702b6103c202862327810e3e43f85a081474ea490e80a2870f146c2828413016507e60d181f90342092418fd341112503c60b48c45028203b4078857517890c664d6845915d90b3e15c8ab885971df40a383c518323cca0fcc1a3063207e40c782cf16f20b2c5738a7511ae2b22165c1f906322de40c782cf0346148c0d0806f063e47ec3ee885d10c2219c84087a50f060b2c622930301aa260c082431f94da2a6c560834505721ef4557930315090c660fc81a100de068c96989ad132e269c4cf899b08ae06ea167d0c314f62c442158aec83f3068c16784a5032a07e418f8b15161a2b2c53b852306821ef45479303157107e629181a100de07e418c8387156e4c0c1444387870e29a439b8acc870f0d8c3de855b121a0dc69818aba86c729ec5888737162d0c664cc85dd26062652167c31900de068c1678b1505722b2a18cc1a1032a15040d1831905110c7e0c4853d0e1e1a7c47a86f106c644d418f84f686c71c3c29e81890d3e23d4378816702f64a84456811e8633062429e8987034603d49b283190ec60d8c351864f023d0d8e95081c686334d9407a840f0a7a146c0c4870f0d3e127c1e188d4859f0b3c5548a6505a62a5c1b3938c85e3131c66c42958d3e4b6c1db83d70c460bc20cac893052a0c649a08295034220d42918af5052a06540d089a114de2bcc39b842b15ee2504570429591264d044498295032a06840d1806f11c209242c6885f211647f45668325a5122b2a189c35b17690a5644981a1070609242c688670f06217c845831323fa1f240ca838d2606434c55d874f05290c4e0d0838304921634433878300de29949c5835b26062a520cac31300de2a745378af9068a14940ca81a315864d0454387bd15e5065618981950633068c561419586262bbc57c81a1134229bc0378a9d070e0d8415c938b156220340b490810fde4fc440e86bd0c6e0be40f29303150e086c0ca4313912606840d1831326820922189c1a300de163442e886721021e0c98182cb86320b4c1658309959e3c0c55542d395523c0c54a42cb8f924f6455e42b99e060e3c3e4429585fe2ae2103c46313ed07365878463135505b65808f03162d044e0c584710d1101be0378893022607340b68507040e4a441a6420782da141c0e68113054201bc0128523112602641a68b31145607ae5198a45064a28fa0b6c1cd054201bc0128893052a130c51c82a100de009414a84c705720b2c04c81eb04360734089852311260524353935f27ea070c169835d06824f6c88f850f040e203c30080a70846422c7ea816d236e2d5a169cb4b16860c249508b4485730a840378025052a130c16581eb039a044c449809914724d7c67781c30c02143c519429585420b2c0f581cd00de009429188930529099e2618a3883d7099c0e6c1eb0226073497e937e839b07ac150806f01320da40898025039a0b4c15c84c325fa0c4a1a5cacd04b62b22189cac315ee46dc57942d38542044c0378025013206a415c84c325fa26844c08af285730a8415c8113039a07ac037809906d20094291823b0a92053c0ac885f0ea20c4a15cc1cd03d60a84037809906d2009429182b905a6131c261834b06c61a14479854725ca2be456f856515d90d8e08992fd15850d2e08992fd15ed0b4e291854910be219c845878327b62b3456788b30e160d2402a861305450ae60e681eb0542044c037802501320d2c15c829306de3fa416984c303522bdc57c89a1069221da169c36f05260a8404c80250a464bdc2a4885d10ae06a44d642b9854201bc01282b909860d2c0e681eb02260264070935f1fd2070c14781a904360da40c385a90e160d243b880770f7e1f9413b8c9d11de27a215cc2a100de02641b4802525ee08ec0ac81a9133107360f582a100de02641b48113004a148c25282d305721d440a7823b032e42144068363039a3e2c1c543638eae2dfa15cc2d303d60a8403780990226009429184a506c60dc426181cd1f164bf415c87bd1811073697e81cc86e30b4c1b181eb054201bc04c8369004a148c5348f8b22550d8e14982a1022601bc012834b1fd2147c1b7829310ba215c53d42d383d60a84037809906d2044c01282cb05a64bf426184a5039a30344ab8bea85a70da4291823b0a9205644338bed23622fa2165c06f03520a1a0f5c113054201bc0128523013207ac16585070a124a44169836305062e9c57c832507390b4e5378a7b05062f5453342cb859607ac08982a100de0094291809905a6130c1b88283126e2be4579832515850dc6150806f004a026408981eb05960b4c26183630f561eb45588af30dda2b821b1c2a100de044c01292fd01c10cae671920719cd0b4e1b48523047615240ac88670f064f6c5648aab0c6624dc56742cb854201bc01282cb0986131c0f58113013229bc53a8a6914d61eac21f8457257229b2165c2a100de009404c8369047605640898a7514ce18cc4458a7a83d70a84089806f004a129459884f109d2241c3ad8a170d42)) (q (ReplayFast.packedGroup 6 0x4cc5158a37145a115c1b5877f09be138429182451476259c51840e1801e28ac51693db101a203c840908b16ba10e452285bb1481037e0078a3f01be003c099806f145e28ac51b8457037629141ca90d30e9e290206fc0a30022003c06f836101c1037e007806f145e0cfc1c5880d101e420484584390e1e037c070c7311489037e05285250e7618dc46691671476070c2638a348147028c0a880df01f203842858ae681f3149c0c3806f01f21364285939107522d0454d8a6d0f7a09145768161955e222c57441518146004403780df02a2142c9c88ae7153629b40f893ff0a9a20344098839210a42043f0854f07aa053c5718159155e02f418281c502c22bb4328853b07b2459c1eb872a82c3491c9f886370cb21af42c340e1942203820a8c0f901bf003c06f81338a1628da06fc06f001e28bc0fc815081470044037851b0146037c1af816102662a3453a8aa304360d049c5880f0fce08cc0e280bc8267004405180df02c2149c099854882c30d7c29381870a3603e42868161067e07c41c5854d101a117484290810a9e053c0c48191032a16f408d8a6a832b0cfc1c5880d107e117428d840f0a760f1c0af811f0c9606540f7c093076e4acc203889f0d1d065626a84d9150643a443a8ad5048a0e6c2588aad0d7a1bfa0c4d24b15222a0c14a8a8e82c303e428685270a3601bc58e8a6502862a9c40a83410f7a20dc554854d081e14ec0af811f08ba192c44f8a9881bf003c51f800f0146004428d806f01be134c1a68a2f145628b40f581610a9a117451a811b881e14ec0af811f07ae227a06fc00f032a003c0a8871102c223342a485231475028e00880df01f206242868b0f0e1e01bc55180a50e6223345888afd05722c3455b869f11ea028c08d8440831303e4286818903de16f40f8854d08ba07d6535829514ed07c619f84d683df03e42868189085a153422e819d0e6206420cec35f27162034842854f029e117484080a527e2491c35e8637023e46d48b381c315aa22840ce41c3a1b60f642ba419da6c225ac55641918d5e2b7c4508315157a02061ec8080831301bc58e8aa7102a20dc2a6845d15320a545524133942201bc2168be481f3149c2a488670f0628440ce40df8022003c07c80df069a28d414a8a4081f3003c07c845d147d03e6007806f0a9a219c3c18a2f145628fc0b093d91489037e007873102a102a630092b280bb003c519401181be2b0c02e80f90022037c5d3800f00de28cc0c385270a92217c3f38a9714d22b245608a81068a183c22b87eb04360da411a819116a602a40f781c3038a2afc1ea8093158a3ad40a9876e81f3004406f800f15861a6c5d38a330a4e152442f908b14d22b24540834b0c662b3c056c8d91595004606f80110d362b0a008c0df1586037c5d3800f002228cc293854910be422c1298a6915820d2c19280df1592115c534860f174e149c2a4885f11ee01bc54b809f1066217484280f9159e040c68080ad157e024c8208a4f24720972056c60f0746125405684e30266122a008c0df00222b0a0b3d0852102026e2138d008023004402ec0df0d350046052841901be2e9c00788f7158628cc56481870a4e07c442e908521021cc4567870d06da26dc0818d01235a1aa431c805d0d7a2b14235830902a64644051809b100e00a4008415b94d2062454b413d85fe04f206fc1f501be4f14070833f02b629b450d8a7482b74f140708a11085a17649e285270a9647eca1083d5107103860378aa315362df453240df83ea038439781f501c2037c0ad8af327fe203c845825b15ee1cc446c85630bfd056e070815b067e0d7c28484c309920e2c407908b23fa08ac0b38b0e84571cc446c856315fd059e56e83d505a9037e0fa80e106be149c06f8af927fe203484290810a9e4fc439d814f095a1af431b844315dd037e0fa80e102b60cfc1af85270986132406f838b101a4214840854f029e1abc9f8873b0d7a18dc2218afd00e62a2206fc4c909860d7c2938253014a15bc9ff880d101e4214840908b0a9e47f40a786af27e21cec35e86370886459c57e8b0115aa037c1158093047d056e0378a9d0986132454f83d5153103861af8527001e056c19f8a1102ce14249bf839d15f229bc9ff87bd101a20544969085210220dc052854f27e21cec2a6814f0d7a18dc22e844322ce08ac5698aef012603842c4823f847e028c4bf927283f3003c51f8a3702c2240a0fac00f03f228e426184c903e907e6007815b001e030451c8a3f02a20584394858d03eb28d41ea8a3a83df183c04f8833092a0e8c27184e5128612220cec35f00de4e2c532419580de28ba0c4d0b3149d059e1af81871422136426a850926fe29bc9c5880d101e42143f7883f0a9e053c398853b023e158c496863715de086c1228ef104c23c64558828f03ca1af41bc82fc82c3003c515885f10ce422c3c183290f924f6c5188a2d096629020adc06f153a299449a8a2e825305340c59130814707d41ba802b004d003e0d181a10a8201bc0ca81f9001e0a2425f87fb21a64d949818fa3019e04a40b3816101de009c05193a90ece17ac1df849f07ae06fa051c37f0e2206243a780a30d9e1b541ab849f079245ba051c38f10fe4b22007c1a3032a06243c981950a3607e41bf853f03121504344898708e2028c076800f0ece034c32586f302d2) (q (ReplayFast.packedGroup 6 0x2b5446d8a3515be2b6423182e70d7a1c0c34e846305ce1af45ed8706814b07147d64019802214240a8800f015e006405288db177a152442f88612116209c8fe87a9161e08a456e807d2836037a052c019015e054443185230102163442f88612116209c3d48add161e073406f807d80fa0ff200cc0af002205443ad8b610032029436d85bf0e0d0296008875b069e2d84007806f1dc60a1c7d682b5038a1424a08854914ae21748428a2914c209dc1b680a5149902be0b0806f001e05442a08a4b2346071c9338e8720ca3eb44dd8231015e3c020c4c8c7132d058600881510eb62d8400c834f201201bc77182871f5a292c0ad820103ee3f6a0adc841137505460d48010818f031c56e414195ee130c58040f984ce28ea06fca5b14be2704528402f8a16149c2a488610f02217c3f3834508b202ac30782391756037c11b86650f4e0c5c1f8802f047503ae65c83a31951037e22b82d923f503261b69279095a3ea2043c5270e6e1e1404340c382ce487a05ec8bb106e2122056c33f256d020630b858c8023248404080ad15822b2422b800f1466142c00880d501d62e6c54040ad801e0204519852714d2004406a8ac9017a2b3c0758a8106d206643df908b015a0d2a05ec0d502061f0c3f980eb01922a02051c163028102060078541035e028c0078a2b0682020451b813300de28bc0088a3f08ae4fac0758a45145a0e243bf8a411116137c2708245146102060078d6d0102028e293801101aa0d7c0cc9085101a01bc8688b1c8103003c0378a2f1456004404084df09c214942918a45147603ac516824503ba28c2040c00f1456004404080eb145a4f6c407908b087223645204081945607ac0758a2c8023003c2a08011035d01ce148831d04ed0176458816700a900460398ac9002201cc02e8081014602f4293806f152e29a4560860f08ae47ec44d8861159a1e0433285cf15961a7c3a78708817b2a0443c8ace814701cc564807314d2028c040805d00e600440378a97017a14ec0af83c7023e2b1432584c701be2afa05eca810a362b3c31e8b5d0e7a067c4618aab029e422c0a0834b0ace02f2051c08100ba01cc008806f152e29a45648a8101462b3c0af853b023e192c06180df881e146c0f740c38a4e2afc4e080ad1599028e5ae873d11922aac41b854d08ba03e455f408180ba149c039801100de2a5c5348ac9068a028c040873115821f4c8fd8acd10ba421406140819592149c56781511582037c566834b0f9a031c4588abf158a420418a808106110546293850b08ae47ec173885d210a0e1468084ad1589037e38788cd017b2b142638acb052a2afa051c06f00e62a5c53483451592017429380a315821f4c8fd8acd10ba421405e80c3959625f425982d6817b01cc564805d0a4e028c56091fb10ba4204008806f152e29a41a287d3159a1474387850b159e0db48348e5d0c6e1af4565869f017a0e145629167061212643e783bf1b6a1c1205ecacf06da42041c28ac50612029643a87ce81471cc40378073152e29a41a28ac9159e028c4578acc81470294008851b00e62b2405e845d157e103c18a92b307ae028a05ec07300de056a02ec07300b9028e061861d0386227c47340738022028c06f80bd00e601bc5468a751546086c9ed8341101a203c3f3811b16220544573850b0b5e1dd4587845115b20f5457e88a1161a222c55b41518682146c11981c514b5046e842854f21020e149f884ad15f901ce05e80df014601cc00840e1831a0e1a039c35f0a4e01bc0398a6514c60cfc0f887bd071647ec53d880d14da0f1c29d9085023e057c538864b098e09dc53b8a6b14ce16ec36c86932566119c38240738a4e0d049ff880d101e2054842908b106e153c12d91fb029e01cc5758a850f7a2bb40708ae30dce2ba2070c27702c101ce9ff880d210a153c0a7880f2116096c1a0852701c201cc08d83c715fd046e37385bb160101ce08d80730f7a158c58b411b95260e1454440e18a364ffc407908b04b62034842854f2102131c13b80e102a20624589811b15b506261bc854f029e16ec36c82f715ba0cc44a583d90ffd054615f8aad052a2ae2070c4ad27e2054458b40bd831202f406f8527014601bc2a08a7515462b9c216850b0a96114456c83d515fa2c340708b110ff6434c3a793130d7a1acc55b40e186820d7c293938b14b62034182908101c21e3a0c8c2f11a1d062639880bd01be01bc55180a501460044588819115fa06244ba4191922a094c2638b0d15b20a540fe8b0e817b037c0518011017a149c037819114da29940f891fa8323149c9ff880d101e20548429081211620dc2a7825b23f62bac54d819115c60e14576926115d10646256819127e22bb20c8c8a115d212cc55740f981020c5205ec25301be028c008806f017a03e453288e314f21cc40fe8a7a81f34ffc406880f210a4204845854f04b61cc458b838527e212b458040bd8146004438780bd119a29c426381f4817b1c3c05280df01460044037834127fe2034409908521021f842a7814f01f21cc446681511606067492393f10eea18dc35e811f22ce13e40e1898b15aa25ac55980bd0d1a0b6c0e285d30429054626384ad27e205420c4d3a707ba15d20a8cb15052a2b7a07cc70f0e6223345548a9f01c312b49f840df8022003c06f8a3f01c201bc0078a2f067e) (ReplayFast.packedGroup 6 0xf6442f8ad9013e186a043c0bb06be149c2a080c7010e142c22b91fb10ba217c84287ef2116065c49c814f154e02e40a1805d0efe038432e80f906220de49dd8767263a079431b80a4810f031c05d835f0a4e003c0438aa7153614341a1827f02861dfc59f888708ba180454c92c707aa1cfa043c0c70176150405c8143004a017407480870ece20bc007801906a20d7c07182930c6a07645af9387058a1c0433c808b25ca0b0452f40e39626044c22e889c810f009400783510a76171c091850726fe4e4471a808702923fa4963867501c64c7c0e7811e824703e422e811386be044c9988b3f110e09dc30084c3155e4b1c558411395d62b7455d80c5062a05640a0823a81f30d7c293889d0a9621748428197120a1972074c0b9004a003c1a8835f0a821d8c07481e715d24b1c3008b3f162503a69bf80e90f3a050431940e9962e2d8c57c40e1963e227458b40c78176003c06380b902861f740708aa90cee2a92070c0bb0a4e031c8fd80b90286142c22b877f06221f741af885d210a065c0a7885f013e1fbc007802504ee03a458a853b15720a4c0708bca81d3142c24986a1157a1dac00c828302621c0457c83d9098611ac30d8ade818f003c14c8a9b0172050c01280c715da124c57440e1919e089c36440c796ba2f544648aaf106e0a0c2c68ae08177068451f8a2f0172009404c805d0a460d7405d834d14860d0c3e992e50efe44ac51b867908ba03e49558a34817702e404c800f053228dc3ee8a450926290205cc27f001d02d622e892a81671c4429b846d0dce05940b780e1016502be26181fe814b0d7413040878a36044a02ec4a50c9901560c581d2805f08bc01740258542009200cc0bb0449000e05c80030169003e007802f010e01bc515852700aa006453c4055805e0044536401994ca226c53a4011805e29dc00c808702a2004443d8862802300bc0088019010e16f453c814514f601bc5328347001e28ac20c805514d601749594055805e004400c814514f601bc53283470e16003c5158527098e0154151860914e9021e0178011003245dc53b402f81d22c340a8802f01d2031c0d889a8805f00bc05280e9162500be0748b1301d22c34037801908f6031c04380e902462c5405783d508c6149c552864315d22bfc2a5802f02ce2172057c0e9015d048e0a880e90032021c06383b7062a4acc05386010c3a2c54586836d0a3a149c4d4846311e222fc06a863722ce0f5c0df849881d3031c0748011003245dc293812306c605163ab82cc824701bc0a88011003245dc06380e90a4e06241a2808702461434489873715ce0f54959886300bb229c300805c81d30064008917702a226ac4d3806f132e021c063852701d2226c4cf40e993560c540538bcd1321039644180e90321021e0a880c70a4e03940438ad90e6e2672043c01101ca1c5c2868151018e149c3e689a7122a117c043819d06c6090c58640e5802200640728add22ee2b6a072c011003201bc07281230bda076c5868a5d0ba60714871412381ca0544008801900de45dc52f81cd03b64d3a072c151018e149c008801900de062406fd1771549031e06f81510032003c52180c7028a0394388852301d214ca06fc00f002200648bb8a40814b0044267801880fb42140c3836d0206126c03b401980fa0064537407d80fa006453b407d814a006403e80df02a2149c284899314ea254453c407d814a006400881a900fa264c008850914ea26041218a6280fb00440d48019014a1d6c1a7806f132629ec771850906da149c5238a7508c6152c1738b53216a217443086bd01ae036431d8639210a209c0cb807d14d60f543818a710cf2130c35f815303fe23fc7d6407d88c6132403e40df80de2992052c00f1456006600c8af50032054400780a5134228e4293872c814b004400c80a500de2a743ad834f15e6118c0b08a54814b00640a889a0803302940ad85270032037c5898737161900660ad80a502a2004403781990032236c3ab8863098602042c681cd10ba421432e81230ffa4c1a00cc151003202940ad8199032a02041ea8862832b037c284815b014a149c1b1836d02a200640cc800f00de15040e68b0f1cb21af41ea91a30e063a1c0ca41998a4e01bc0c440df80de054400c80a5033226ac04080de8333278c4f0825b117620dc2c680de82b7003c52080a50a120544008800f131e031c46d88630a46130c5218207147d031e5de8144814b00640638521018e01bc007801102a22a941a785412346029452e40c780320544063819902b506763c28a8c83330664008834f00de1d6c7718a5b038a16dc7d6419980221d6c1a7806f1dc60f540cac4630246130c9a78a56824740247d682ab038a0aa40918a5682b701bc551819502a200640378011018e1d6c1a785091302118c0a18ee31496066446d84b30e7e056a0ccc5270a9621843c08aa905ce1af438187070d22173c4bf86650c024d6a0cac151003201bc063800f145e28fc23180110eb60d3c007806f14520586771934e818f00440378997018e130c06fc3d51345031e3ad834f00de2644052cee30149006600c8b7500322b6c0638019001e290422f85090a4e1514430882708be2c3403e8a5c818f0064057c1511351006600780190022054426484c3015e218c51a88db15be031c56c40af8992130c284875b133a))))) (q (q (q (ReplayFast.packedGroup 6 0x176293805d018e050c4ec889b13a9031e4cf805d0a4e031c3ee80d2818f004450589e51136288a02ec99501c6268c07480f900ba031c10591770166034c3ee863309862802059c01113590176293801100ba282c4ef80b31409017607189a30a4e142c08987dd13c20cfc35a8167101a01744de4113802227940928b6e81f300445128a1f0fba281a074c011144e28843ee8a08818f00444f989ef13da1f744e840118022031c03792e30225008e1a8831b11d60a4c8c6922903ad00460118aa30066003c06380110046046a008c6110a46008c07c866f01d2031c008854106be2a9c1a19331176a09dc98989dc81f3031c007864701f1046e9718a2e81f3008c55240e9804600440748b3b018e4b8c00740e9806600440c78d6c818f00cc44980f88047044c08d8033001e1844098808102464b8c19f85230046031c4d38a8d15e60d740768322818f00cc00786110262020409192e3004619dc19f85231136031c07680e9133e2de43bf40c79342031c54341318246003c97180230cee0cfc01986110a4607343bf8a908247003c011867726fe03b49c8411b82260044019800f0c22046c040852300462b24561889b01da2b0208dc011001e008c33b8acc818f0d745da40238066003c07c8123018e072c0088acb01c60924321811b0045048e0088acb001e2c3430889a90a461624231854b0237219c3c1838d060a2972089c03301f300446b640e380b2003a063c0c7002210ea063c0c716260044019800f00b209244d48a8f06ba0a7c29183470a1a0d74782880f04da44aa063cacb0023004402fc27d001d008e291805f0a9500460d180330022031c01140118022008c4b7850713522de454787851481034e57389a7151a175c51f40c78cee003a053c611001d004601187531bbe0042011c1a3001e029c0118143006601644318081151e05145434023814e1434019800f00b2218c06980e30eae132c0a280c70046260451c8081145d038e15e8a4081a7029c019800f00b2218c071899701a600cc4d440e3806602044d481451341029e5488033001e01644318b0f01c6118c52185a90afe1d0c9c8937f210a029c18a885d0b862b72071c0331355034e3ab80c786e614ec3ea894d0be502f612b80bc80e7061c03940c388c611645aa40bd85220d9417140bb8dae1c1a011ca8d1546296c55b8023147d02e6190941880470c041b48022816b4acc56f40b3867e1ef2052c53f01a61ebc3b3408790ea287202ec33f244500ce0d4800f00662b240d08a330a4e017405280b917522b344da889b1582021c5628acb01660f5456180b5157d021e0628081010e2b0c2a48503258d02e60528033001e19dc56540a580ba00cc0d08a330a4e2b240078acf014a2ea4566889b1582031405c8a810c662c7c043845d0cfd0296567800f01722a043ee82991581017601981a11466149c564800f152e01740528ac123f6217484280bb159a1f4c1878197029e09fc012827715561d4456540bb952e003c2498aca814b2a5c00780c504fe050c012836905322ea4043823b029e05645558d4b2775021e26384c3157e0c54561405d801e00cc54b8351159215040438ba90ec609fc5678a970286009402e863309862b2c0f38ac2810f00cc5678ac9001e15043748ac10fba09fc5404033810e0cfc01981a1147e149c0528b0f161a02ec05e8ae70a76030c063845115b20f5457e813d156e1b643d786450c961a4c070d1790861031e28680e0817b143429382a1001e031406183c7258e0c5457e860115b22f9c26380bc81872bcc04091fd15fa22ec1ea88370372212205dc033034228fc04380a5161e143419f8b1101722a3435a91f323fa2bcc08d880d1e09029601981a1147e021c00780a50a160a6457340a5801e029433b8b0c814b0cfc588877505322b9c2288ad90b020cfc35a835f018500ce043833f001e1504052852706be00cc283850d01764dfc9c880c501722a443de838b162e20341e392c7210a3b84310865d0c6a1a5c46082170ecd02ee04380a500660cfc0078355017202ec06393c51202190a063c299001d02ee2858527053202ea019c35f0a4e0cfc00780c701c602e401980e90efe0e2c22b845d107220345759085167e4b940cb8ae90c0219e40a783d5044e2b8c08983790db2262421840e99522226c5424033818e038c1af833f001e106406280e108ba00641c586b5101e422c0748b3f23fa18042b891cb258e2b4c1ea83d907762bbc0898033004d03a656e831507aa0502071c35f0a4e0cfc05c825f0f7a1dfc1c58b1701c6203c972908b0d062be448b88a715d9038e22e8adf0ab62b72070c33f0ee9031e293833f001e031c13f867705322a3c3bf845715d1031e0078527067e02e414c8a1b01772a143de8aec814b029405d81a1069902ee052800f03420a6409940a5810e02e400780a5034228b4521835d122e2cfc9728a370c021a0c1ed40a5801e02940d086771481029604380b9067e029422b80bb0a4a068452240bb8efe068451640a5801e0a640d08a36810f02ec0438aa3014a2c3c1a180b9004a0174063853b161a009429385c7156e05643c7830314b5031e58783430a1a003c1a885410ec61ad458684c303ce2bca052caa3001e0a64586800f00322b9c05c80250a16124c5888bd5156e0a0c29c8af302621c04261846b0b1a) (ReplayFast.packedGroup 6 0x269a040c00f0002073413e8037000226d456680d906c20e2c04093031485026602e80370986003c000937f1342030403e8af280bb00dc26384c30a46004457c8b17068e035c68c8601016900be01f80370a46007c9c8802f014e02cc02e81a316f2152c42e8167146e226c51f405d806e00bc05993910a462de42a5885d2102059c04c8f030a460044184805d156d02660009303013228ca059c99f006e148c44d89a6814f00dc017800115d626ac48f885d2102059c7818371148500be008802f162d007e0578033014e031c059800f006e0b3c15c83610a4a030c4cc8ab7188e2ebc00f40b3807e031c05380b281930d9c36384631cb102ce4cd8acb0022003c01b84c306122b0c4648c47106e247c56040a78066029c01f84c70986031c000800f019202cc19f836101b626845798463071602049818a3881b70d5428e869f223605ac30f857d22f21c142df890881670d5456180b3157d032601f80c715961fd44d4800901b9031e019803f018e004455e89ad159e0d6c008800f006e148c2618b1515f2311c5888003003d031e01f8011001e00dc1aa84c3098e2c5457c8adf01671a7c88d86250c3e15f4070403f806600fc0638001001e09f405980370a46004406c850d0192152206ccacd05722aea059c0370a46004455e8b170a1a152442e8867210a1e0c13b87c9218502b62318614807f02bc059803f015a036401b800f002200245bc854d0193217443390810f06032418440d9806e1494969854910ba420440540ad8002003c13e800f0166002406c803f0166036c1b08b790a9a02b443340dd8c8601f458640db801e0d540008ac10a1611649818a3306da0b9c3e78acb0d7a07dc34f84cd2235036601f852525a6266c19f93c8807f02cc00889ad006e036442e8867007e42148408783157a1f2413b90d50611036601b8523001e00442a485c3000618a405a403f801e0d54008851d0e2e21843c08b15007e1a7c88d816b06322c44300861f0cca15f493440c184fa2b0a059c0b3018e00dc06080c385722664558850900fa2ada060c5250186030442e40c38b1a17044d040c18002003c008908104fa0c2202fc05f018502ce05980d300222c445c383050181035e008814b1359034e000801100be2b3a064c33f26f9031e05780c38002150498240c180222982057c00f04fa000204fc40f2385026606181ba8103203440a816725a101f6292805d86c2007a01bc033014d00be00880330e2e038c431852315da226c588400980221504004400191260002001c0110a162bb2000c0330006000451f400380ba00bc01b8003000201f41a68b4d145901f60078c47148101760088001148900be0008003005e28b40608b4c806f000c000802f145a04cc5a6402f80222912012c33f1395000e4c780018a4e0004037835101320094001802f0afe175c84287c510ba23242c685c3013e2f5401b805d161a3fa43e8829308c901762bf908510ba02ba01bc06f06a20044648832b12d233c2017c9a70007000404c802f16f6260418385090006031a017c02500de0d4401780b317aa26644b489a8805f009404c85270166481c46488370b1a2682000c037151a029c000807d006e01740408419056200bc2318bd506da1c340a18527030e152c72c8b53003e42d442e80d70c72421468084af10561f8c1108a9114fe2a041a3836f02710206040803700ba003c6238a8e810301f4000803700ba03240a18a9101022a1a064c92d001e0db40a18527003e2a045b68a8e80fb03a401bc05d000215fc3e288c900fa2dec01b850d073a003c3ca8c47161d00de000857f0f8a232403e924701b63ea45bd87bf00ba4bdc3c2845f019218fc320870d0a4e061c017800f0c221afc2538809081200dc3878629188e08b40724037a11600dc6408c6117c6229a01bd08b06d210640c385a9068e1c745f381b7006d03262bf8b7b210a21740078611015f1634579407d80fa027e0088b1080fb000402e8981060e1424001c003007f00440078b17188e2c52001c01115f100064ca8997014e02cc02e841900fa26ac4d3850d01020d1c38683690a4e061c903863d135e2c7c31988c3118a2324840819f0fe2117425684a9211606dc0ab815301921824301865b10521c7406e840d100e19f43c887970eee207c4168003075a16e412a81e90ee2000415382a5007d01f64d392d30a4e481c46488370b1a2c7c22e800f083218a44d08c470ae10176293818701c6017406981430fb201f438587170a1a0d1c431854b10ba217c845871d0e3e1a0433e809f06da396485a8167036e16cc2f882a311f6226c408409f8286004461a889b189101f60748a8501c62a2448f885d210a34043ec836d0a162d4c85a8e590b661afc257891f10ba059c06b80d90286027c540807d1521027e285836d0a4e2e5203ec07d22ee2a3a03ec02f030e142c293891f10ba059c386919108164214680815310be027c0a18a8711d20e9c24580af026a0a9c157807c81d3004454940d381c600442bf85d701b61efc3e2908b1192034c38b850d060e218c3c28cf518d626147d49247068e00bc35f86c30c7e1c7438f80378d02210c01b40d38afe1f14464908510ba036c2eb85270022031c5bd8fa919e633ac35e86c70b1a170c0078c9119e20cac665835518861a7c28e91790e65031e2eb801115d9)) (q (ReplayFast.packedGroup 6 0x3d20cfc31f033e1d7a0d1c74f0069067e00680c5833e236c0628019213d067e46d819d850a000414540c58eaa03120cdc6d112f106667b584ad2099065e6ea8542806f00dc203805e832b017c2f680368323114c02f418988464cfa00cc1190031061e06d8ee9083e3baa0bbc3a300bd03ce20785310ca21fec22780f3224505be8438d0082d749d41ef81be82cf1c0c59e870682cb183c3304023a136008a0b0c4eb16e5056e21284231e85054e5db860480bf017c56d81530ef22b720a9c153157e06b402f4157a3be507a0a9c15302ae2b7c0ad835b06be2ab40bb8a3482b7055c56f805f15b20cbc568886d15b5055e02f815702b626745db88fd00be471c302880d03aa2b420a9cad500be056c56c815302ad056e0d5805e82af069451a41538a560d7c1a1899d00060cbc844838b15062b4406a880d0a62075408f865115bd05461e7881b0799052e84b85a30382375420883ce828b1dec05f414380b20cfc069401f8a2e103c00f4141837e04e209ec831027325640289274826f14548de40d781ae195432b865920d504d6311892682630f8404a405d9272017208ecfff023a404432d900c823b3ffc08e86592015047632b8ffe822b00149fd8ca11d25044e2968d1681b73fbc7fe84211ddd03665878a8d156e451c57940d7a0e641b432d9054800306ac00040c59f0e213c36b87070e06165c2024093812628ac0d280d68127024c53b40b5852613748fb409381ae024c3ae8a6906be29d43ac8f8b14f21d5453d832f0716212c536409394ea024c53480d706be031453c832f0169031621a80d6816b49045364093835a035a047c27b03360be2045c3990261020e475918c80ff15a49ca40338a2e4392003c335000e0b0a00cc011018100060d081a9003209fc0698119000204d407a4019818a006401982470e4e045403d403380320a0413f80c51a96046408a811d023e01ec29d90eb0ec64804047401984fe352c00680c50032022c03f843d240200cc74180b48067068413f82810032003404580c500fe034c00087270a0e13c427784eb087a4b1c6a58351023224cc029823d07b24ce496f8701004e4ca40b182c7070219e43a08137022600ca03fc4490b8a09fc6a58281001a00643008627048e0e44041807f1d06036a041d14501060f64380813680ff068413f8001023201fc74180d880ff151c28880b5018e034403f408f834e02d2045c0930116023c23a88ac826f0d4498f8405052e4c8a09acd5101660ec402e4133846204da000c00125f1046600081188263000416e4035800200d2092c00116cd048e00091a08237000496a411380022f42085c00104d103e60008b3481eb000458440f1800211a2074c00109a103960008ab481c7000457d40e1800228f206fc001169103760008b2e81b700045d240d980022f4a06bc00114e5034e0008ac68193000448740c780022bc2061c001160d030600089a4816b000452c40b380022c1201fc03f211d02be3828760813b02740858c40815b006c20b8258815316543dd40a78a321d642aa40998e261c540de40858bc61d543ea837300fa06ac145407d8eaa01f4040c37d03c501f63f6925880df0004585406980022a2a02fc00115ad01760008ae4801b0004006405980022a8202ac0010356046201fc2b7164d00de34c86ab006e2fd41f59026806f0fdc9ef403380023f0c9729342805f1b4c485401f8a621412008c00100d100261f28084800714ac2e54001801201bc01b8523045e0a84001803f06c20154286834300022ed40f040018a820044004806f000209f402a87170ec600fc001850d044600cc02c801f06f600bc01b8351133226a436381e70c32130c4d0405580060024037803300b200dc000827d06a200442a0805500ba3c0c46488370b1a247c02f876315ee079c589405f801201bc000827d00221504374884715c1017602a8003007e00240378001044600cc02c801f06f600bc13e80110a822adc55d84630dd22abc28593e70c6e03d49cc4055807e000c004806f0002088c0198059003e0dec017803704fa00442a092d31356269c4cc86e90d8e1e244cf403f807e1434001800900de0004111803300b2007c1bd802f006e09f45558ac90192266a01fc003001201bc00082230066016400f837b005e00dc13e80110a822b345558ac913361ba41b386c708c615ec56040038006034c1a1850d001201bc00082230066016400f837b005e00dc2918011135a2af41898b10800700240378001044600cc02c801f06f600bc01b852304fa00442a08b17159e2af406b86e900060e942a5402f86a2237495a816910421bbc74a401f801200cc037800104fa35b2007c70f00aa008a004c033015e00bc004801f1546156c54b4009807e007c55380df00ba007c54b89971546118c0088aa9007e003c01b805900121d1c54d850b123e1b7442e86c702ce2a540788a2e80bb004400f8aa9152e0d844cb8aa308c600fc2a680ad10ba0d048408a650c220b4c06d8aa4807f00bc00f8a9d0002007c00885250a12265c55184630a962174840803700be0b4a017c01f00222aa200fc033007e00dc263800f003e0004017805d013209f404080a70a1a02a455f807d15b102a61a3850d006e02a415c807d156e14340009303114e258c51f40a9806e148c564846301523462053c99b0ab6) (q (ReplayFast.packedGroup 6 0x40aa063c0c7043a071406f421d9d3e07047f6421b9e4206ec73c403383c2294a000c0330001030606080008117022c000415182a200020efc1df0001085e8578000835306a400041eb83d600020f8c1f1000103e607c80008103020400040f381e600020b5c16b000105860b080008283050400041398272000209ec13d000104de09b8000842b160c000401f803e0002109c9c5000102160428000814f029c000407d80fa0002105c71b0001081e2d5800083ff258400041fd8bb600020fcc24f000107560ea800083cb175400041d9a4ea00020e5d283000107269208000835f483c00041ad872600020d5d16d0001069640c8000834714bc000419b8a6200020cac5150001062e0d680008313069400041878eb200020bac755000105be3ae800082d3155400041598aa600020abc5510001055628c80008297145c000414380aa2f7a098c1c120b5045e08b80368247056455e41198b2a1674382409f8192027c4cf403d807a1e6207ad14d26d103c62f2800081db252416f8d3a81a743b400040b990e6004c7d0404581e21e2c93d404387aa0042012c715066e0ce419388950f6d00460b880251862034c000853502e2011436f84c109fe02e427a80250abe1de40cd87450026173402181ad001a03b407a91e1002103d6382803700ca03d2069c171008a1b7c05c8001004a004c00a870101a503d6382917b253503b600081ad01c30034146409f832203244d34045804a05c400085cd008606b4006809f008e011402090ed01c203b43b0828d06aa4a6c0f289b9042503b60b886eb175a1fec6a540e1804a027c0238001008243b40c0800d0bda038204fc5ed004a05c42af8036804b00040128161008605c404f829301da1d1436f92950172034c0ab8181006e1bf420e40ed92aa00040b081ad0bda1d8407683530302034a076c293008605c401b84b70172055a04fc043004a13ac27e84fb0a6a04a40068171096e060c78682f8804b0f84012809f01cb06340c5802681c7412c81081cd208903864d480c91e96411c812810b209d0096000800d035a490429a855500860f340988025006d027e000853502e2130436f83e10086154c01c809f10d60f3420b802702ea06040ca40438002028c1f080390086009c0c68417026d010e000851502e211b40a380430305036e01b814b014b029406d8e21037634c206dc1c1036e34e2052c0a51a69034e945918d0356011409840cd8a520d8450940c9838e072c57340c79fd63fe402f8ea0818703140e28ec28183352c1388f22816706e40378f5d20b5029670e81b91c61022e3ac879e801b06ac0064077a63217ea037c1c5038240a2034c0db0312061a02ec3410125016682f81b9208d00960128f5d003100d636f817113e9009628a8972803300648179047038a3b1200cc019204a07047594019818a017c75f4011a33e4a5a000c00d000201bc04580c10022050c069801901c20c7c071852903b202cc3de930300d1006604582ea8003006400080e5019a030a000c08b01a6030400880590002038445080e30176030a000c08b01a6030400880590f92203c84580c30166022c06982ff06b60004049867701ea017435d80ed018d00060fc80b30002030a00cc08b035d000604580d3001a030401a8019029e0094037874f01ea000437080e0800300040b480e4804b053c00080e502d2022c06980e102de4ffa00cc00101ca00641bb808b01a60c7c89a8fa301c60354034802506ba203484087ef26a2462c03786371116029200cc08b21fd000604580d3068203241ad800101ea006408c805901820a443e4880d210a420406181a300de1c3415c80e3063e14d409180e100ee46b4680821f043a1af40a78155039246fc0634001816608bc04580d300020a320fcc0590022003406041f5914600220f8c52f210a26c408141ef9dee39cc0dd8ef883d714c44568f9c81031d5404041d980b20ae407240e981d242f40ec41a98a5e44320d0c48123e2049685e80e8823741bc82c865920f503e68c388ec81bf0314751402386ea008a06ec19103d5003608c80f5016603740d482530339000606e800d0a2200041ae81f081bb068400685110002022c0f780f90342037408c860d01be151c08d9313024907be000800d0a2207bc1af81f1a36e024a0f7c08b01a507ae0eb8664801b003406141e98692024a006c00d00024bf406341e7831a062c15d41e586aa242494d4151808e05420f1c99b110a26aa0f0c32f14bd077e02383cd0a2a077a0eed031018a4172078c3e501e1076e1f283b283b30f941d740e987ca03a202fc3ef00bd075e2e9805e83a70fc402f41cd87da017a0e5c45500bd071e230805e838b0fac02f41c387d2017a0e0c3f500bd06fe262805e83770fe402f41b987ee017a0dbc3f300bd01ce1b28072836312ec4264007864e001a0d3c6870031067e02883cf07a212443c6406b813201aa0b3c09925b9056e7a3815b1dad03662cc85e6818b0f9c02f40bb91b603140cf884f02ce123405d8ac90eaa490431b81ab152e266c5608acd136a21ba05dc167091a067c3fb832d0e22213c222813717ae093c06280bb01b22a8a0b3c19f0eaa1e8a05dc19f035619e40cf87f7065a1c4436b884f088a04dc3aa924117de0d64062853702fe02ec0b380850b2e141c02f83cb25ca09ac4d5405d80ba) (ReplayFast.packedGroup 6 0x5e200ed123003a48f2088d18921e104360c58ac9161e2c4451f891502a503f65608a3715da25dc34580f996e20e2a079c1e3131d038e52780df9452030e1af8032815b066c1e680ad079d02ce35c813f0e0211e40bb40a9824e007a04fc19b0a0902765608ac9159e044c540409783da03f407f8e76812b0794589408b801a092203cc07110e5010600685f507c621cc2b493fd006e027402081ea80df2d3c07e81011cf5012e32b873a808f011c033802910e615e414d91a90e0a066c20780391ba9011e023804b141a0f3c045856900f20bea034c00101a6084c086806880ab10540de403fa79e01340d7400b80160e84061805500be3ae2005c00b012a025c037803f0296066c20781af0002013404f85990b7e4f3c0cf91bd2812060a01fc095007e01be7238e130b321f7a01fc097007e01bc80f403f812e0254005803f015204dc7ae9049038202ca01fc097012a00fc054c0b9013d00fe20a8445088e13b404b809507be002c01f809f8262412201fc5991f423d7406c87d7028204e401f866b107a17ba04bc09500163ac47638599012e0f2c1e780d9032a004c439803f23dd025e2cc8d3f0016066c20781af009a0f440d4885b17ed025604a8ec3036e3ae204ac1b903764102034c68f0395018682f902f0386411a02ad02901864102021c0eb00c20154391804302ae05640528037259e123c7cf406180aa1c8c0338bdf07c5015602180550ad2167c01b8067002a0f8a02ac04300aa00dc88492cf114a04f4009887507c6050c5ef809f030e045452e405580aa027c02a8061005246a202ac0670222050c1f180550c561eec5ee4061941a010c38280df002a0604401849f15ea06fc7a284872035010e0ab85950bda061c31580a90bee03ac5fb4029801a005400dc04700ce456a00ac0eb0086006c0bf800d000200a41ea8011002a027c6208ff9173e0182014c0eb0086006c0bf8181001a1b943a28029042a0f54131402980021bf41ea82e512ca027c0208029059221a45cf8c4c80c33f3481f886904122e5a021c04313cd00a60028f4505523fe200dc00d00ce0f5404a804101e6038c77480d300523c54075806900363faa014c00d07aa03cc071817f1ec200444f38fb9094a06240c08f3d00520b6c7fa8def1bda4cb40ac8ff6805301847bc8f8503660484033809500823ba401488230f6a1ee43b687db012e3c543e0844d04a603e47f840e381e6003403383d5012a0104014801113ce3de40c0817f0312129409980e31ef63d5c76f81b500c20484168815d0f6a1ee43b687db012e3c2c3e0844d04a63e6407cc5b503e5038e006818b031206040bf80e307aa00447bc89e701e604cc09a80f9090a297410782011f8e3f242df8192826b038c7bc89e700ce02540208133017604d410080d3013e3f1209aca5500ce02540148135090a11fc52789e7028e061c1da414792da051c9728bd8828f4f1c52f413585522e645c18b9304f22e8c23f81a7174104ce7958f311e6e08041688a4c81f332e45e38303192d03ce07983d5018a00340338095008200444f38f790302038c0bf80d301d6001407c8f2d1e72056c1688201172d03e60628483055203e477281331fa103e61008a5481e70f54062800d00ce0254020818101c6034c075806924fe3cfa00dc0fd133d005600a801b0129036e00689a880f3068c0ca846d040e062c0c08d8900f244140be4079834621ec03c818102f6051c8df85c907aa00e42f680db006e04f41f080ad815a15d203cc3d508da085c0ec887b040e00340ca85ed02a2029415b816b00f21d843fd828a81d7068c0ea80eb03e203cc23693972026076401c85ed085e0604052405d80ba4df2079c0eb01e6087c23983df026903ce0d180eb029605a40ea818b001a1d8407c821f1dc20f54079912c81f303ac07c821f08e60f7c4e440f98316068c075814b02d207543b0862d01d60624006821f02be0f5407980f882ef052c0c690a881d703240ea818b001a18040f883d5043a4b3c2f6809f006e32cc0758227197103260ea800d0c0207c410e80c9134e267c1ea92cf032217b401b8177141d03260eb83d50191075e11485cf044a07940eb81d50c022c3458a86650442223a114c1f1043a075430083d5259e00dc5748af502ef05dc113cb1911bd08960eb835f03aa2ba4589832f1619087e207814b03aa068c1f083d5007214145c5818d004e17b405285790082034a10ec19508da0f546db41f183aa068c2ce81f1043a0654236820707c21c8c3188a150c563e7c1a88149030a0ccca0a421d937232340aa816883e316740ea81a302960724207872310f643343588473226e0f546c485ed0149075e0ea8189148107560c481a3014e075c52180bb0346029c0eb8b1706da14b40eb81d50346029c0c58601161e2b3402183d51576071c45f863703e2203415941d78c02075410e821f044a0db4296818b15920f540e388bf0c6e07c4447866503ae293a112d1c7101a088684092470c6e07c210fc21d0176062c3008acf06be151c289851115da21ec57c421d8176062452281a5031218041b085470a26144451c887b146d07560d180a70312062c0068601017608744cf89ab131e266c4d68343276e0754406421d9356144c4c7895b133507764d98b1b171e2e445c281531711038e236821681bf038c0ee81b70386)))) (q (q (ReplayFast.packedGroup 6 0x151c294804a804700648238ebf1e964094829802d09060494011405d80ba02d202cc059016901460cd80508223066c08841198336065a059c19b0165045e0cd8116801b00340ee410f801a155a086c1650169042e0e380b4811300340444109833604a2037c06f016900860068020820f35ac05a4105801a17d2081c00d0d6d040608380b481ef003407b40ff833604ea07dc19b11a903d60cd88d281e72dec05a40e9801a066c6df40e39a3602d206ec00d1f25036e006916881a3066c89b40ab815602d2067c45b0169032e0cd844e818b003406740bb821202d205cc1050169029e07d80b480e700340654065801a0a22011c58b03b5000e0058b0d0336003451f8383014e008c05d820b049202d458780031519008e0cd80a700462b9c0098a5a8047043405a400b83162b240c58acb0336029c5658a3300162b040098a4e8017003405a8acd083201943058acf0046092401483d50016010c00a814f1a021f0c3c08072804702d45668065159e0db4305851308b6008c46588bd112e46b438c80b90cc9030651f8a431252291205ecb571a0233da05cc6bd0b9e4dca05ac18b001a266c0cd80b5014e036a05ac189001a269c05a899f070603ca05bc1bd13920ee45df40b5801a004c4c8407f833607240c3807f10a20464327925f023d02c625c8182815f066c19a88f8811f16140474077831e01da051c18b015d027600d8120811f0824058405f8342017a00ec4b7003902061ff80b880fb065488a407381ba293a032c1a5001a07e455587170176218c0ba8065152e0d1c564845b0c16144c385827700e61efc3e1908b0f021c8433c90d315021c242e787030cbe1af405e4065833a2b2c0ba8081129a01f202ec7c70e6a1e0c5878acd26fa01746808b7b0cba0cf419f814f15220dd455391d71d2a00942ae80b480471cd40c7810d0f061f1c120852d0e6a116c305928f150201941a381e9152e023c01280230ec238ba047cbd51555019622d860b0a5a22fc31b8735247e22c4840830915962244527860b01a248fc45890810b9e116c20c871703f20274567852d06da46b435e8065023a1c145ef80b703360dd408e808f10e224443c3406586ea173c10787052706001404982230dc6023c13281f700ca00da04bc33f1642069c5174087801a28dc5608977133e4edc407908b101a4204842835f15d6066c8fe8ae101822bb407e8d010a5a040c39d8385012e053c06a863704921a94557844f0146105c044808714a60aec1828eec818328dc5608977276e203c8458aeb23fa2b840ff817515d1025e006814f0d7a12b4031824880c3066c0534025804a008a02cc059012e07b40808e7c80b3025c76940038686000a028c0510b3e18ac0d583d3030a12447cf4045832a441201dcb8d1f522c82004c00d005200ec030801502c21004201818114ba085c384819b0392029c0228009204a296c32d86592072488481d4009802a100c2008061007606040b08217008a297438385c9012200242c2810b1e8202c479d936b1a963df43bd80c0808b40cc7a7848314a900ee004804500c212ac254818b002a058420084030302085c09980f121a6141c0aa8059209e394472790331e9e00ec24180e908362684404845b15f232dc1708d0480b303140858ff7041201647e540c59e82082402c8f3a80c3062c00a840301e207240aa818901c6402482f820900c102c62d882d101ea4692030cfdb00b3199c0604015801a016400c80090162019c00a818102c2018410b8045235222b438381bf095a046c68140b180b2006400a830c80b300640c081610392077a00cc01901620164062904f03823b22062c1bb036e3afa02cc0190162016476240b18162068c103816902963d72058c1c90171016e2af93ce808b062c12440099eda00247b381c9024e3dc40048f6700b607242008e8103fe03c48b081551eb608440588f75086e167c76d87bb02023ddc32c80448163072402d80091ece10047b8800d1d02196c57389a7084603fc76d85571e11016e02d8f71036e3dba02dc1c90012049c7b340098392016c0048403018a3dba02dc1c900123dc47b7810b03023cba004c00d1d0200c40e283a1026e3b6c09c80ff1e12043c6dd8f5b1e5e16447b780370162467c4128f5f0f22016c101800882733a044cf841f1eea04dc76d824d019d04de0808421133d049e7b7819b02d206541ff81b7018a3dc47ae8f66822f44dc2d185051baa1da2035cd271d0601ac3d9826480df2d3c0378ed101fe39d2076c12f057503ae1cc80e080d703b4185894504063772034c3431575004e034801b240201ac009806d07b2072c07581170b3e073a08bc0692402006c093814b022e1c9a075c19b0ada0f44052898680d7066c03481c9081e052c07583d707720eec0068399033a0a3409a857722fe01ac89b829d028904d60de89c926b503ae0e4803900d2006c0a59201014a007c09a87271dc203ac1f188ad0ae6072c3b483c511ce05ca09ac06900364804093811783f63a0a034c14b000243ac034811703161ada034c14b21d600040e4819b0b7e2164053816f00d21ada099c18b033904c604c83b90071006e006801a824f352c0cd892e8243099402985df0b4e45848a98351035605240fe8e3508e247dc089818281531bdc0549380822b07d49b440e381c6296a089c0710312) (ReplayFast.packedGroup 6 0x2bc0ce8025113100562f185e1013200bc4bf8415013e0ccc19682f5004a0672008c00b000600240038005001a01c437d86fd0bc6178404c815907aa1b2c0bc80e502560a7404f841512fd003637d817502b200442018015030601841c183d9001a25b44f38033033a2f84077804f0e02086200ac3830806060c2f185e10132008406280891b76012406d80a10196067407d864904ea059c0a64011870605d4201818300c2033c4bb80f9101a42040088dbb01ba032c51b908315d900461ec818300c2006c380802c801b0f641ea818305f20e5c6a5898905ee00ac077897f066615d420a80ae800b001c00280290619001600480030216001c37d800b070600540bd800501160104491810700de12b473f8f07014e3b62002c00b0006002400386fd001a16fc063810b02ea0184008896d0bd2166c002803313ce286200ac6fd001a16fc063817500c2060ca04801112da042c2f489e72642166c5f08a4d03c20bfc5c4400d9eba03640ec8080800f00240ac800b0706000c0038039021600340218017014a00dc00a87050bd6060c2af80ad022201b40828018802b00dc052810b0b46005408c93fd0d9a006622281ef020e086c0538b46802f042c014817f0302011c04588752352019c02588ad208607340cc400d801a00a402391a900ce103c0698001115a03a4126807e801b05640528037001a0054382801d0bd612440c1401589f647ac0588116801b029400f4007801205d40ac80610016000c00a817f02f6101c03883d5002e001c2fe83b9001a039400f85010e2a074407a8704801b04ac01a4007870605640bf817b002e0f54038840702ea018400c8021018a043c06d8073014205e4003809f006a123c38282ef05d24742003c715000e0f5c06580990ca6168c01282ad00d624f40064019870605640bf817b002e0f540458407029e05d40118113025600641e9940f10f9008e0ac817f002e01c40b180270706006e077819c803301840228018802f0f54203814f02ea018400b86cb077e01341dd8053078200d41eb838301160184011801a806b06c423c866d0145006e04c801b00aa027a011c333065a038c4bd80d509420bd435e80c300760334594401b80c200bc34a8019803603041af801880370e0c0164019a55e4214406838b067e0d0c553401580120564030800b00060054203801b019e060c2af817507060f5404580190bfa008c389803501461a542078108806b1af4369896d006a025c0668013165100d601a8bd500d2033201ac52b171a048c03b40198706125c00c8704804717f41dc83d907ae103c09881bd021203fc05981850045006e005838300b2002c00a80090036000a012c26f04e2032a00dc4070abe060c1c1819d01c21294203817502b20f641eb801b081e17f409883b9021204d434a829722fe008e054870480370e0c1ec819d01c212942038061013a125c028870526b61af400d802101ba036c07a83bd01ce00940a6401b800a088c07782510e0215d419e8327021203342228b47023a08340618b28802b006c00a40198d7a03f200ac00b0052000c00480eb02b2008c067803507060674111808b03ce0244046818102ea018401e8019002a111413a809f066a0bcc097896d017e25dc1c58a37101a421445c8277192500f61eb803507060674111808b03ce024403084fd007a459c06a877b04e604b48e8833b01a60cf49a98a36807b13f427d8383033a079c0ba864904ea00f402e80a301a211e405b909b005900f634989cc806b3c7433391670069008e0058383033a0024075822f0052022c0f38091030205d40ac8061004611ec3e889cd042e1a8c97591d909f600f433380fa807b001402582050079008e00580290006079c04880eb011a01d40ac802309fa0e0c0ce822307ae017c8b380d50ef609bc1398101025a22d43d2833b10260cf42fd405f89f60e0c0ce888d0c92017405182f901a225b432780b70b4a0814019405d8ce248f445a86f480973fac80d8f65203a3d0c7e284ad0896408c37b90208047002c1c1819d03ce02440c081590032008c01a8e09002a111404f402383ce02440c08019006a005401184451be2027a01ac18113ce3c747be80cb082e0aea011c1810122079c00c8015088a027c6cd8e23011e375a00cc77b0d9a0cd409740158302032c48d841701d9002600c8015004600d40048406806b002c1c180030032008c00a80f100c2021401a9025009601661ea808a8097411c00487f91d7e1be402f9056806b052c1c180cf16e225dc1ea838b011620348408a370a564d4c06a807b0c6e1cec576402d810e2a6a011c01501e2008c2f1855f0355008e078814b03fe157ca078708803303c40a581ff00c2002c001817f02f6008c8b0804b003200d44f3855901bd0066078814b03fe45840a780610706022c00c87091152035c2d1940f0d72193c026929d00c90066078814b03fe458400c8061070602142f1802d0356400c75f8f4b000a013407081b3041a0aa494e800c809703c40a581ff22c2006427780610192167c03e8631086e1b2c02c824b01ee020c1ff85d08047002c1c1817f003205ec0a780f10a0e07fc0308003080e173c04283d5011600b48238ebf1e964094011805f0906180451c866520a22be402e8896805b141c0a580cf16e225dc1c5880d210a420495780bd16b2)) (q (ReplayFast.packedGroup 3 0x42148408a5d01160c1404d8ff8801300045204007800229040008ae900160d7c04980058006033c005938b0c1e02ac40788130fce20cc3d28781046e10a405d80b9021a1994018858503a6084402b85ad0229000600480070df61bf4002800d03aa00440bd81d907aa00fc000401183aa0bb40318bbf07fe016a006c00b000600240ba80070df6001400880610706005400685cf124621d40e582f90c6e198c447889721021e0c2fd834302da01a200ac00b000e001403c8383001900461c1810b001b0ffc0698103000100160058383000600240038005001a05ec37d86fd02b20ffc24f801102e2058c00a84fb09fe) (q (ReplayFast.packedGroup 2 0x1400083831572000c58a8bd50116088440686688007002c004835f00060cbc0008094800b000452080070002000c005835f001a0cbc0028b13012606b40078b1501e62a3a006c00115d1001e0008ae9001600241af800100060cbc589800b0012000c067800700020e0c0d68aa5162a0cfc9db880d0442) (ReplayFast.packedGroup 0 0x1890006004c0008a5c80070004574800b0012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34366 : (runProg 6 (evenMask 217) (s34366,get4 s34366 0) p34366).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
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
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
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
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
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
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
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
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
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
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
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
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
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
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1436 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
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
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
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
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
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
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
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
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2548 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2600 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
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
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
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
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3329 := (m.bitC 1 0 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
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
  have Z3903 := (m.poolC true [13] [16, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4129 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4133 := (m.poolC true [13, 22] [16] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4145 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4149 := (m.poolC true [13, 35] [16] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4165 := (m.poolC true [13, 42] [16] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4173 := (m.poolC true [13, 55] [16] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4253 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4261 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4377 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4605 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6405 := (m.poolC false [18, 27] [12] 0 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6529 := (m.poolC false [27, 63] [12] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6669 := (m.poolC false [51, 63] [12] 0 0 (by decide))
  have Z6671 := (m.poolC false [51, 63] [60] 0 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 63] [12] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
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
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  intro h14 h24 h60 h64 h76 h78 h80 h84 h88 h92 h99 h103 h104 h108 h120
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u35 := (R u99 Z1765 99)
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u97 := (R u113 (R u99 (R u65 Z1701 65) 99) 113)
  have good : Claims4 f s34366 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3586,(R (R Z7709 u92 92) u104 104),(R u1 Z3 1)⟩,⟨Z991,Z4869,Z991,Z991⟩,⟨(R u99 Z1848 99),Z5476,(R u99 Z1848 99),(R u99 Z1848 99)⟩,⟨Z2734,(R Z6528 u92 92),Z2734,Z2734⟩⟩,⟨⟨(R Z163 u12 12),Z3800,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u88 Z1241 88),(R (R Z5104 u14 14) u78 78),(R u88 Z1241 88),(R u88 Z1241 88)⟩,⟨Z2150,(R Z5648 u120 120),Z2150,Z2150⟩,⟨Z2964,(R Z6778 u64 64),Z2964,Z2964⟩⟩,⟨⟨Z366,(R (R Z4154 u14 14) u78 78),Z366,Z366⟩,⟨Z1415,(R (R Z5181 u14 14) u78 78),Z1415,Z1415⟩,⟨(R u109 Z2325 109),Z5846,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R Z3100 u92 92),(R (R Z7021 u64 64) u108 108),(R Z3100 u92 92),(R Z3100 u92 92)⟩⟩,⟨⟨(R u80 (R u76 Z602 76) 80),(R Z4579 u60 60),(R u80 (R u76 Z602 76) 80),(R u80 (R u76 Z602 76) 80)⟩,⟨Z1604,(R Z5339 u84 84),Z1604,Z1604⟩,⟨(R u49 Z2523 49),Z6196,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3335,Z7496,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3637,(R Z7745 u104 104),(R u65 Z28 65)⟩,⟨Z1065,(R Z4899 u120 120),Z1065,Z1065⟩,⟨Z1937,Z5531,Z1937,Z1937⟩,⟨Z2770,(R Z6606 u104 104),Z2770,Z2770⟩⟩,⟨⟨(R u65 Z227 65),Z3850,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1307,(R (R Z5122 u14 14) u78 78),Z1307,Z1307⟩,⟨Z2187,Z5701,Z2187,Z2187⟩,⟨Z2985,(R (R Z6831 u92 92) u104 104),Z2985,Z2985⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4183 u14 14) u78 78),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u93 Z1485 93),(R Z5201 u84 84),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2382,Z5960,Z2382,Z2382⟩,⟨Z3183,(R Z7146 u104 104),Z3183,Z3183⟩⟩,⟨⟨(R u80 (R u76 Z808 76) 80),(R (R Z4761 u14 14) u78 78),(R u80 (R u76 Z808 76) 80),(R u80 (R u76 Z808 76) 80)⟩,⟨Z1712,(R Z5361 u84 84),Z1712,Z1712⟩,⟨(R u113 Z2555 113),Z6274,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3392,(R Z7541 u104 104),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3718,(R (R Z7798 u104 104) u108 108),(R u65 Z62 65)⟩,⟨(R u88 Z1125 88),(R (R (R Z5070 u14 14) u60 60) u78 78),(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨Z1975,(R Z5577 u120 120),Z1975,Z1975⟩,⟨Z2805,(R (R Z6651 u64 64) u108 108),Z2805,Z2805⟩⟩,⟨⟨Z285,Z3881,Z285,Z285⟩,⟨Z1353,(R (R Z5139 u14 14) u78 78),Z1353,Z1353⟩,⟨(R Z2238 u108 108),Z5741,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3012,(R Z6863 u108 108),Z3012,Z3012⟩⟩,⟨⟨(R u76 Z489 76),(R Z4266 u84 84),(R u76 Z489 76),(R u76 Z489 76)⟩,⟨(R u29 Z1502 29),Z5257,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨Z2435,Z6016,Z2435,Z2435⟩,⟨Z3246,(R (R Z7247 u64 64) u92 92),Z3246,Z3246⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4798 u84 84),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1754,(R Z5389 u84 84),Z1754,Z1754⟩,⟨(R u113 Z2605 113),Z6384,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3463,(R Z7583 u92 92),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3761,(R Z7824 u108 108),(R u1 Z102 1)⟩,⟨(R Z1170 u24 24),(R (R (R Z5087 u14 14) u78 78) u84 84),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z2049,(R Z5613 u120 120),Z2049,Z2049⟩,⟨(R (R Z2864 u24 24) u64 64),(R Z6686 u64 64),(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩⟩,⟨⟨Z329,(R (R (R Z4126 u14 14) u78 78) u84 84),Z329,Z329⟩,⟨Z1383,(R (R Z5158 u14 14) u78 78),Z1383,Z1383⟩,⟨(R u45 Z2305 45),Z5788,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3037,(R Z6951 u104 104),Z3037,Z3037⟩⟩,⟨⟨(R u76 Z539 76),(R Z4458 u60 60),(R u76 Z539 76),(R u76 Z539 76)⟩,⟨(R u29 Z1557 29),Z5302,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u49 Z2497 49),(R Z6098 u64 64),(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨(R Z3312 u120 120),(R Z7343 u92 92),(R Z3312 u120 120),(R Z3312 u120 120)⟩⟩,⟨⟨(R Z933 u84 84),(R Z4834 u120 120),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R u103 (R u99 Z1809 99) 103),Z5436,(R u103 (R u99 Z1809 99) 103),(R u103 (R u99 Z1809 99) 103)⟩,⟨Z2662,Z6432,Z2662,Z2662⟩,⟨Z3512,Z7625,Z3512,Z3512⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3595,(R (R (R Z7717 u64 64) u92 92) u108 108),(R u1 Z9 1)⟩,⟨Z998,Z4874,Z998,Z998⟩,⟨Z1871,(R Z5490 u120 120),Z1871,Z1871⟩,⟨Z2745,(R Z6540 u104 104),Z2745,Z2745⟩⟩,⟨⟨(R Z167 u12 12),Z3820,(R Z167 u12 12),(R Z167 u12 12)⟩,⟨(R (R u88 Z1251 88) u120 120),(R (R Z5109 u14 14) u78 78),(R (R u88 Z1251 88) u120 120),(R (R u88 Z1251 88) u120 120)⟩,⟨Z2157,Z5666,Z2157,Z2157⟩,⟨(R Z2968 u60 60),Z6800,(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),(R (R Z4165 u14 14) u78 78),(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨(R (R Z1437 u12 12) u60 60),(R (R Z5185 u14 14) u78 78),(R (R Z1437 u12 12) u60 60),(R (R Z1437 u12 12) u60 60)⟩,⟨(R u45 Z2330 45),(R Z5850 u60 60),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R (R Z3104 u92 92) u108 108),(R Z7067 u64 64),(R (R Z3104 u92 92) u108 108),(R (R Z3104 u92 92) u108 108)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z4678 u120 120),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R (R Z1629 u16 16) u64 64),(R Z5343 u84 84),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u49 Z2527 49),Z6214,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3352,(R (R Z7515 u92 92) u108 108),Z3352,Z3352⟩⟩⟩,⟨⟨⟨Z35,Z3663,(R Z7749 u108 108),Z35⟩,⟨(R u93 Z1082 93),(R (R (R Z5057 u14 14) u78 78) u84 84),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1947,(R Z5538 u120 120),Z1947,Z1947⟩,⟨Z2780,(R Z6616 u104 104),Z2780,Z2780⟩⟩,⟨⟨Z257,Z3857,Z257,Z257⟩,⟨Z1321,(R (R Z5126 u14 14) u78 78),Z1321,Z1321⟩,⟨Z2193,(R Z5714 u60 60),Z2193,Z2193⟩,⟨Z2989,(R (R Z6838 u64 64) u92 92),Z2989,Z2989⟩⟩,⟨⟨(R u65 Z446 65),Z4198,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u93 Z1489 93),(R Z5207 u84 84),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2394 45),Z5980,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3201,Z7165,Z3201,Z3201⟩⟩,⟨⟨(R u80 (R u76 Z820 76) 80),(R (R (R Z4765 u14 14) u60 60) u78 78),(R u80 (R u76 Z820 76) 80),(R u80 (R u76 Z820 76) 80)⟩,⟨Z1730,(R Z5373 u84 84),Z1730,Z1730⟩,⟨Z2574,Z6350,Z2574,Z2574⟩,⟨Z3412,(R (R Z7545 u64 64) u104 104),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3725,(R Z7803 u104 104),(R u65 Z66 65)⟩,⟨(R u88 Z1135 88),(R (R (R Z5074 u14 14) u78 78) u84 84),(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨(R u103 (R u99 Z2020 99) 103),(R Z5583 u120 120),(R u103 (R u99 Z2020 99) 103),(R u103 (R u99 Z2020 99) 103)⟩,⟨(R u103 Z2829 103),Z6660,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R Z294 u78 78),Z3885,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R Z1357 u92 92),(R (R (R Z5144 u14 14) u78 78) u120 120),(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨Z2253,Z5754,Z2253,Z2253⟩,⟨(R Z3021 u60 60),(R Z6873 u64 64),(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩,⟨⟨(R u76 Z501 76),(R Z4294 u84 84),(R u76 Z501 76),(R u76 Z501 76)⟩,⟨(R u29 Z1509 29),Z5263,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z6028 u64 64),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3260,(R Z7269 u104 104),Z3260,Z3260⟩⟩,⟨⟨Z900,Z4808,Z900,Z900⟩,⟨Z1758,(R Z5401 u84 84),Z1758,Z1758⟩,⟨(R u113 (R u99 Z2615 99) 113),(R Z6398 u64 64),(R u113 (R u99 Z2615 99) 113),(R u113 (R u99 Z2615 99) 113)⟩,⟨Z3488,Z7594,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3765,Z7835,(R u65 Z125 65)⟩,⟨(R u88 Z1177 88),(R (R Z5091 u14 14) u78 78),(R u88 Z1177 88),(R u88 Z1177 88)⟩,⟨(R Z2055 u39 39),Z5618,(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨(R u49 Z2895 49),(R Z6700 u64 64),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u103 Z335 103),(R (R Z4133 u14 14) u78 78),(R u103 Z335 103),(R u103 Z335 103)⟩,⟨Z1402,(R (R (R Z5162 u14 14) u60 60) u78 78),Z1402,Z1402⟩,⟨(R u109 Z2313 109),Z5802,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3043,(R Z6982 u92 92),Z3043,Z3043⟩⟩,⟨⟨(R u76 Z544 76),(R Z4498 u120 120),(R u76 Z544 76),(R u76 Z544 76)⟩,⟨(R u29 Z1567 29),(R (R Z5307 u60 60) u120 120),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2506 113),Z6132,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3317,(R (R Z7370 u104 104) u108 108),Z3317,Z3317⟩⟩,⟨⟨Z943,(R Z4845 u120 120),Z943,Z943⟩,⟨Z1830,Z5443,Z1830,Z1830⟩,⟨(R (R Z2677 u84 84) u120 120),(R Z6446 u64 64),(R (R Z2677 u84 84) u120 120),(R (R Z2677 u84 84) u120 120)⟩,⟨Z3531,(R Z7632 u64 64),Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3616,(R Z7723 u92 92),(R u1 Z18 1)⟩,⟨Z1005,Z4887,Z1005,Z1005⟩,⟨(R u109 Z1905 109),Z5498,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2751,Z6550,Z2751,Z2751⟩⟩,⟨⟨(R u76 Z182 76),Z3827,(R u76 Z182 76),(R u76 Z182 76)⟩,⟨(R u29 Z1255 29),(R (R Z5113 u14 14) u78 78),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2171,(R Z5676 u120 120),Z2171,Z2171⟩,⟨Z2973,(R Z6807 u92 92),Z2973,Z2973⟩⟩,⟨⟨(R u80 Z384 80),(R (R Z4170 u14 14) u78 78),(R u80 Z384 80),(R u80 Z384 80)⟩,⟨(R u29 Z1470 29),(R (R (R Z5189 u14 14) u78 78) u120 120),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2335 45),(R Z5864 u120 120),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z7099 u104 104),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z741,(R (R (R Z4752 u14 14) u78 78) u84 84),Z741,Z741⟩,⟨(R u88 (R u80 Z1640 80) 88),(R Z5351 u84 84),(R u88 (R u80 Z1640 80) 88),(R u88 (R u80 Z1640 80) 88)⟩,⟨(R u49 Z2532 49),(R Z6232 u64 64),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3359,(R (R Z7521 u64 64) u92 92),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3671,Z7756,(R u1 Z39 1)⟩,⟨Z1114,(R (R Z5061 u14 14) u78 78),Z1114,Z1114⟩,⟨Z1957,Z5554,Z1957,Z1957⟩,⟨(R Z2784 u120 120),(R Z6630 u108 108),(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨(R Z269 u14 14),Z3873,(R Z269 u14 14),(R Z269 u14 14)⟩,⟨Z1327,(R (R Z5131 u14 14) u78 78),Z1327,Z1327⟩,⟨(R Z2210 u35 35),(R Z5721 u120 120),(R Z2210 u35 35),(R Z2210 u35 35)⟩,⟨Z2993,Z6843,Z2993,Z2993⟩⟩,⟨⟨Z459,Z4219,Z459,Z459⟩,⟨(R u93 Z1493 93),(R Z5218 u120 120),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 (R u103 Z2410 103) 109),(R Z5998 u104 104),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨Z3208,Z7205,Z3208,Z3208⟩⟩,⟨⟨Z830,(R Z4785 u84 84),Z830,Z830⟩,⟨Z1735,(R (R Z5379 u60 60) u84 84),Z1735,Z1735⟩,⟨(R u49 Z2579 49),Z6364,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3420,Z7558,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3732,(R Z7810 u104 104),(R u65 Z70 65)⟩,⟨Z1146,(R (R (R Z5078 u14 14) u78 78) u84 84),Z1146,Z1146⟩,⟨Z2041,Z5596,Z2041,Z2041⟩,⟨(R u103 Z2833 103),(R Z6671 u64 64),(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨(R Z298 u78 78),(R (R Z3979 u14 14) u78 78),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1368,(R (R Z5148 u14 14) u78 78),Z1368,Z1368⟩,⟨(R (R Z2268 u12 12) u60 60),(R Z5770 u120 120),(R (R Z2268 u12 12) u60 60),(R (R Z2268 u12 12) u60 60)⟩,⟨Z3028,Z6899,Z3028,Z3028⟩⟩,⟨⟨Z524,(R Z4310 u84 84),Z524,Z524⟩,⟨(R u93 Z1531 93),Z5276,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u80 Z2471 80),(R Z6070 u104 104),(R u80 Z2471 80),(R u80 Z2471 80)⟩,⟨Z3293,Z7284,Z3293,Z3293⟩⟩,⟨⟨Z906,Z4815,Z906,Z906⟩,⟨(R Z1762 u97 97),(R (R Z5409 u60 60) u84 84),(R Z1762 u97 97),(R Z1762 u97 97)⟩,⟨Z2644,(R Z6408 u92 92),Z2644,Z2644⟩,⟨Z3496,(R Z7607 u104 104),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z129 65) 99),Z3774,Z7844,(R u99 (R u65 Z129 65) 99)⟩,⟨(R u88 Z1181 88),(R (R Z5096 u14 14) u78 78),(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨(R u109 Z2116 109),(R Z5635 u60 60),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u113 Z2933 113),(R Z6720 u92 92),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u103 Z344 103),(R (R Z4139 u14 14) u78 78),(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1406,(R (R Z5173 u14 14) u78 78),Z1406,Z1406⟩,⟨(R u109 Z2317 109),(R (R Z5811 u60 60) u120 120),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3047,(R Z6989 u92 92),Z3047,Z3047⟩⟩,⟨⟨(R u76 Z548 76),Z4510,(R u76 Z548 76),(R u76 Z548 76)⟩,⟨(R u93 Z1581 93),(R Z5320 u84 84),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2511 113),Z6150,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3321,(R Z7387 u64 64),Z3321,Z3321⟩⟩,⟨⟨Z960,Z4857,Z960,Z960⟩,⟨Z1834,Z5457,Z1834,Z1834⟩,⟨(R u49 Z2682 49),(R (R Z6504 u92 92) u104 104),(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3538,(R Z7693 u92 92),Z3538,Z3538⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3620,(R (R Z7731 u64 64) u92 92),(R u65 Z22 65)⟩,⟨Z1042,(R Z4894 u120 120),Z1042,Z1042⟩,⟨Z1924,Z5516,Z1924,Z1924⟩,⟨Z2757,Z6564,Z2757,Z2757⟩⟩,⟨⟨(R u1 Z200 1),Z3843,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u93 Z1292 93),(R (R Z5117 u14 14) u78 78),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R Z2183 u108 108),Z5691,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z2979,Z6813,Z2979,Z2979⟩⟩,⟨⟨(R u88 Z391 88),(R (R (R Z4175 u14 14) u78 78) u120 120),(R u88 Z391 88),(R u88 Z391 88)⟩,⟨(R u29 Z1475 29),(R Z5194 u84 84),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u109 Z2358 109),Z5935,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R Z3179 u64 64),(R (R Z7121 u92 92) u108 108),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R Z748 u16 16),(R (R Z4756 u14 14) u78 78),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u88 (R u80 Z1652 80) 88),(R Z5356 u84 84),(R u88 (R u80 Z1652 80) 88),(R u88 (R u80 Z1652 80) 88)⟩,⟨(R u113 Z2551 113),Z6256,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3382,Z7527,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3679,(R Z7762 u64 64),(R u1 Z43 1)⟩,⟨(R Z1119 u24 24),(R (R Z5066 u14 14) u78 78),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨(R Z1971 u104 104),Z5567,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z2789,(R Z6640 u108 108),Z2789,Z2789⟩⟩,⟨⟨(R Z273 u14 14),Z3877,(R Z273 u14 14),(R Z273 u14 14)⟩,⟨Z1342,(R (R (R Z5135 u14 14) u60 60) u78 78),Z1342,Z1342⟩,⟨(R u99 Z2230 99),(R Z5735 u60 60),(R u99 Z2230 99),(R u99 Z2230 99)⟩,⟨Z2997,(R Z6858 u104 104),Z2997,Z2997⟩⟩,⟨⟨(R (R Z481 u12 12) u14 14),(R Z4253 u84 84),(R (R Z481 u12 12) u14 14),(R (R Z481 u12 12) u14 14)⟩,⟨(R u93 Z1498 93),Z5234,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2421 109),Z6006,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨(R Z3234 u64 64),(R Z7219 u104 104),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4792 u84 84),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1750,(R Z5384 u84 84),Z1750,Z1750⟩,⟨(R Z2600 u35 35),(R Z6376 u108 108),(R Z2600 u35 35),(R Z2600 u35 35)⟩,⟨Z3428,(R Z7578 u92 92),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3741,(R (R Z7817 u64 64) u104 104),(R u1 Z90 1)⟩,⟨Z1165,(R (R (R Z5083 u14 14) u78 78) u84 84),Z1165,Z1165⟩,⟨Z2045,Z5606,Z2045,Z2045⟩,⟨Z2846,Z6678,Z2846,Z2846⟩⟩,⟨⟨Z305,Z4006,Z305,Z305⟩,⟨Z1376,(R (R (R Z5153 u14 14) u78 78) u120 120),Z1376,Z1376⟩,⟨(R u45 Z2300 45),(R (R Z5783 u60 60) u120 120),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3032,(R Z6924 u104 104),Z3032,Z3032⟩⟩,⟨⟨Z531,Z4378,Z531,Z531⟩,⟨Z1553,Z5284,Z1553,Z1553⟩,⟨(R u49 Z2492 49),Z6080,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3302,(R Z7312 u104 104),Z3302,Z3302⟩⟩,⟨⟨Z927,(R Z4822 u120 120),Z927,Z927⟩,⟨(R u103 (R u99 Z1798 99) 103),(R Z5417 u84 84),(R u103 (R u99 Z1798 99) 103),(R u103 (R u99 Z1798 99) 103)⟩,⟨Z2651,(R Z6424 u108 108),Z2651,Z2651⟩,⟨Z3503,(R Z7616 u108 108),Z3503,Z3503⟩⟩⟩,⟨⟨⟨Z148,Z3794,(R Z7848 u64 64),Z148⟩,⟨Z1193,(R (R Z5100 u14 14) u78 78),Z1193,Z1193⟩,⟨(R Z2133 u97 97),(R Z5643 u120 120),(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨Z2946,(R Z6740 u104 104),Z2946,Z2946⟩⟩,⟨⟨Z353,(R (R Z4146 u14 14) u78 78),Z353,Z353⟩,⟨(R Z1410 u92 92),(R (R Z5177 u14 14) u78 78),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u109 Z2321 109),(R Z5839 u120 120),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3080,(R Z7010 u104 104),Z3080,Z3080⟩⟩,⟨⟨Z564,Z4550,Z564,Z564⟩,⟨(R u93 Z1592 93),(R Z5333 u84 84),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2517 113),Z6172,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3328,(R Z7490 u92 92),Z3328,Z3328⟩⟩,⟨⟨(R Z984 u84 84),(R Z4864 u120 120),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1838,Z5464,Z1838,Z1838⟩,⟨(R u113 Z2714 113),(R Z6514 u92 92),(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3575,(R (R (R Z7705 u92 92) u104 104) u108 108),Z3575,Z3575⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3589,(R (R (R Z7711 u64 64) u92 92) u104 104),(R u1 Z4 1)⟩,⟨Z992,Z4871,Z992,Z992⟩,⟨(R u99 Z1854 99),(R Z5477 u120 120),(R u99 Z1854 99),(R u99 Z1854 99)⟩,⟨Z2736,(R (R Z6529 u64 64) u92 92),Z2736,Z2736⟩⟩,⟨⟨Z164,Z3811,Z164,Z164⟩,⟨(R u88 (R Z1248 u84 84) 88),(R (R Z5105 u14 14) u78 78),(R u88 (R Z1248 u84 84) 88),(R u88 (R Z1248 u84 84) 88)⟩,⟨Z2151,Z5658,Z2151,Z2151⟩,⟨Z2965,Z6793,Z2965,Z2965⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),(R (R Z4155 u14 14) u78 78),(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨Z1418,(R (R Z5182 u14 14) u78 78),Z1418,Z1418⟩,⟨(R u109 Z2326 109),(R (R Z5847 u60 60) u120 120),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R (R Z3101 u92 92) u108 108),Z7029,(R (R Z3101 u92 92) u108 108),(R (R Z3101 u92 92) u108 108)⟩⟩,⟨⟨(R (R (R u76 Z615 76) u92 92) u108 108),Z4594,(R (R (R u76 Z615 76) u92 92) u108 108),(R (R (R u76 Z615 76) u92 92) u108 108)⟩,⟨Z1606,(R Z5340 u84 84),Z1606,Z1606⟩,⟨(R u49 Z2524 49),(R Z6204 u104 104),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3339,(R Z7500 u64 64),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3639,(R Z7746 u104 104),(R u65 Z29 65)⟩,⟨(R u93 Z1070 93),(R Z4900 u120 120),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1940,Z5533,Z1940,Z1940⟩,⟨Z2777,(R Z6608 u104 104),Z2777,Z2777⟩⟩,⟨⟨(R u65 Z232 65),Z3852,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1309,(R (R (R Z5123 u14 14) u78 78) u120 120),Z1309,Z1309⟩,⟨(R Z2188 u108 108),Z5708,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z2986,(R (R Z6832 u92 92) u108 108),Z2986,Z2986⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4186 u14 14) u78 78),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u93 Z1486 93),(R Z5203 u84 84),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2383 45),Z5974,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3195,(R Z7148 u104 104),Z3195,Z3195⟩⟩,⟨⟨(R u80 (R u76 Z809 76) 80),(R (R Z4762 u14 14) u78 78),(R u80 (R u76 Z809 76) 80),(R u80 (R u76 Z809 76) 80)⟩,⟨Z1723,(R Z5362 u84 84),Z1723,Z1723⟩,⟨(R u113 Z2556 113),Z6280,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3393,(R Z7542 u104 104),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3719,(R (R Z7799 u104 104) u108 108),(R u65 Z63 65)⟩,⟨(R u88 Z1132 88),(R (R Z5071 u14 14) u78 78),(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨(R Z1976 u104 104),(R Z5578 u60 60),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R Z2810 u39 39),(R (R Z6652 u64 64) u108 108),(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨Z286,Z3882,Z286,Z286⟩,⟨(R Z1354 u92 92),(R (R Z5141 u14 14) u78 78),(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨Z2243,Z5742,Z2243,Z2243⟩,⟨Z3016,(R Z6864 u108 108),Z3016,Z3016⟩⟩,⟨⟨Z495,(R Z4270 u84 84),Z495,Z495⟩,⟨(R u29 Z1504 29),Z5258,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨Z2446,Z6020,Z2446,Z2446⟩,⟨Z3247,(R Z7249 u104 104),Z3247,Z3247⟩⟩,⟨⟨Z883,Z4802,Z883,Z883⟩,⟨Z1755,(R Z5397 u84 84),Z1755,Z1755⟩,⟨(R u113 Z2612 113),Z6388,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3464,(R (R Z7587 u64 64) u92 92),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3762,(R Z7825 u108 108),(R u65 Z115 65)⟩,⟨(R Z1172 u24 24),(R (R Z5088 u14 14) u78 78),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z2050,(R Z5614 u60 60),Z2050,Z2050⟩,⟨(R (R Z2865 u24 24) u64 64),(R Z6688 u64 64),(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩⟩,⟨⟨(R u103 Z330 103),(R (R Z4129 u14 14) u78 78),(R u103 Z330 103),(R u103 Z330 103)⟩,⟨Z1386,(R (R Z5159 u14 14) u78 78),Z1386,Z1386⟩,⟨(R u45 Z2306 45),(R Z5798 u120 120),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3038,(R Z6958 u64 64),Z3038,Z3038⟩⟩,⟨⟨(R u76 Z541 76),Z4471,(R u76 Z541 76),(R u76 Z541 76)⟩,⟨(R u29 Z1564 29),(R Z5303 u120 120),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2499 49),(R Z6100 u64 64),(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨(R Z3314 u120 120),(R (R Z7346 u92 92) u108 108),(R Z3314 u120 120),(R Z3314 u120 120)⟩⟩,⟨⟨Z934,Z4836,Z934,Z934⟩,⟨(R u99 (R Z1815 u97 97) 99),Z5438,(R u99 (R Z1815 u97 97) 99),(R u99 (R Z1815 u97 97) 99)⟩,⟨Z2668,Z6436,Z2668,Z2668⟩,⟨Z3524,(R Z7626 u64 64),Z3524,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3613,(R Z7718 u92 92),(R u1 Z10 1)⟩,⟨Z999,Z4875,Z999,Z999⟩,⟨(R u45 Z1879 45),(R Z5491 u60 60),(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨Z2748,(R Z6542 u108 108),Z2748,Z2748⟩⟩,⟨⟨(R u76 Z172 76),Z3821,(R u76 Z172 76),(R u76 Z172 76)⟩,⟨(R (R u88 (R Z1252 u84 84) 88) u120 120),(R (R Z5110 u14 14) u78 78),(R (R u88 (R Z1252 u84 84) 88) u120 120),(R (R u88 (R Z1252 u84 84) 88) u120 120)⟩,⟨Z2158,(R Z5668 u120 120),Z2158,Z2158⟩,⟨(R Z2969 u60 60),Z6801,(R Z2969 u60 60),(R Z2969 u60 60)⟩⟩,⟨⟨Z380,(R (R Z4166 u14 14) u78 78),Z380,Z380⟩,⟨(R (R Z1438 u12 12) u60 60),(R (R Z5186 u14 14) u78 78),(R (R Z1438 u12 12) u60 60),(R (R Z1438 u12 12) u60 60)⟩,⟨(R u45 Z2331 45),(R Z5853 u120 120),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z7085,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4694 u120 120),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),(R Z5345 u84 84),(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u49 Z2528 49),Z6216,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3353,(R Z7516 u92 92),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3665,(R Z7751 u108 108),(R u1 Z36 1)⟩,⟨(R u93 Z1083 93),(R (R Z5058 u14 14) u78 78),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1948,Z5541,Z1948,Z1948⟩,⟨(R Z2781 u120 120),(R Z6620 u104 104),(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨Z263,Z3861,Z263,Z263⟩,⟨Z1322,(R (R Z5127 u14 14) u78 78),Z1322,Z1322⟩,⟨Z2196,Z5716,Z2196,Z2196⟩,⟨Z2990,(R Z6840 u104 104),Z2990,Z2990⟩⟩,⟨⟨(R u65 Z447 65),Z4206,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u93 Z1490 93),Z5208,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2395 45),(R Z5986 u92 92),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3205,Z7178,Z3205,Z3205⟩⟩,⟨⟨(R u80 (R u76 Z821 76) 80),(R (R Z4766 u14 14) u78 78),(R u80 (R u76 Z821 76) 80),(R u80 (R u76 Z821 76) 80)⟩,⟨Z1732,(R Z5375 u84 84),Z1732,Z1732⟩,⟨Z2575,Z6352,Z2575,Z2575⟩,⟨Z3413,(R Z7547 u108 108),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3726,(R Z7805 u104 104),(R u65 Z67 65)⟩,⟨(R u88 Z1136 88),(R (R (R Z5075 u14 14) u78 78) u84 84),(R u88 Z1136 88),(R u88 Z1136 88)⟩,⟨(R u103 (R u99 Z2021 99) 103),Z5588,(R u103 (R u99 Z2021 99) 103),(R u103 (R u99 Z2021 99) 103)⟩,⟨(R u103 Z2830 103),Z6664,(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨(R Z295 u78 78),Z3886,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1358,(R (R (R Z5145 u14 14) u60 60) u78 78),Z1358,Z1358⟩,⟨(R (R Z2265 u12 12) u60 60),(R Z5757 u120 120),(R (R Z2265 u12 12) u60 60),(R (R Z2265 u12 12) u60 60)⟩,⟨(R Z3022 u60 60),Z6876,(R Z3022 u60 60),(R Z3022 u60 60)⟩⟩,⟨⟨Z505,(R (R Z4298 u84 84) u120 120),Z505,Z505⟩,⟨(R u93 Z1527 93),Z5266,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R (R Z2459 u16 16) u64 64),Z6030,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3261,(R (R Z7271 u64 64) u104 104),Z3261,Z3261⟩⟩,⟨⟨Z901,(R Z4809 u120 120),Z901,Z901⟩,⟨(R Z1759 u97 97),(R Z5402 u84 84),(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨(R u113 Z2616 113),(R Z6400 u64 64),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3489,(R Z7596 u64 64),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3767,(R Z7836 u64 64),(R u65 Z126 65)⟩,⟨(R u88 Z1178 88),(R (R Z5092 u14 14) u78 78),(R u88 Z1178 88),(R u88 Z1178 88)⟩,⟨(R u45 Z2084 45),(R Z5621 u120 120),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u113 Z2921 113),Z6704,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u103 Z336 103),(R (R Z4134 u14 14) u78 78),(R u103 Z336 103),(R u103 Z336 103)⟩,⟨Z1403,(R (R Z5163 u14 14) u78 78),Z1403,Z1403⟩,⟨(R u109 Z2314 109),(R Z5803 u120 120),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3044,(R (R Z6984 u92 92) u104 104),Z3044,Z3044⟩⟩,⟨⟨(R u76 Z545 76),(R Z4503 u60 60),(R u76 Z545 76),(R u76 Z545 76)⟩,⟨(R u29 Z1568 29),(R Z5308 u120 120),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2507 113),(R Z6138 u104 104),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3318,(R Z7371 u104 104),Z3318,Z3318⟩⟩,⟨⟨Z945,Z4847,Z945,Z945⟩,⟨Z1831,Z5447,Z1831,Z1831⟩,⟨(R Z2678 u84 84),(R Z6448 u64 64),(R Z2678 u84 84),(R Z2678 u84 84)⟩,⟨Z3533,(R (R Z7689 u92 92) u104 104),Z3533,Z3533⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3617,(R Z7724 u92 92),(R u65 Z19 65)⟩,⟨Z1009,Z4888,Z1009,Z1009⟩,⟨(R u109 Z1906 109),(R Z5499 u120 120),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2752,Z6552,Z2752,Z2752⟩⟩,⟨⟨(R u76 Z185 76),Z3829,(R u76 Z185 76),(R u76 Z185 76)⟩,⟨(R u93 Z1281 93),(R (R Z5114 u14 14) u78 78),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2179,Z5679,Z2179,Z2179⟩,⟨Z2975,(R Z6810 u104 104),Z2975,Z2975⟩⟩,⟨⟨(R u88 Z385 88),(R (R Z4171 u14 14) u78 78),(R u88 Z385 88),(R u88 Z385 88)⟩,⟨(R u29 Z1471 29),(R (R (R Z5190 u14 14) u60 60) u78 78),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u45 Z2337 45),(R Z5865 u120 120),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z7106 u64 64),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z742,(R (R Z4753 u14 14) u78 78),Z742,Z742⟩,⟨(R u88 Z1641 88),(R Z5352 u84 84),(R u88 Z1641 88),(R u88 Z1641 88)⟩,⟨Z2548,Z6240,Z2548,Z2548⟩,⟨Z3373,(R Z7523 u104 104),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3672,(R Z7758 u64 64),(R u1 Z40 1)⟩,⟨(R Z1116 u24 24),(R (R Z5062 u14 14) u78 78),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1967,(R Z5555 u120 120),Z1967,Z1967⟩,⟨Z2785,(R Z6632 u108 108),Z2785,Z2785⟩⟩,⟨⟨Z270,Z3874,Z270,Z270⟩,⟨Z1328,(R (R Z5132 u14 14) u78 78),Z1328,Z1328⟩,⟨(R Z2211 u35 35),(R Z5722 u60 60),(R Z2211 u35 35),(R Z2211 u35 35)⟩,⟨Z2994,(R Z6847 u64 64),Z2994,Z2994⟩⟩,⟨⟨Z469,Z4234,Z469,Z469⟩,⟨(R u93 Z1494 93),Z5220,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2411 109),(R Z6000 u104 104),(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3209,(R Z7207 u104 104),Z3209,Z3209⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4786 u84 84),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1736,(R Z5380 u84 84),Z1736,Z1736⟩,⟨(R u49 Z2586 49),(R Z6370 u104 104),(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3422,Z7559,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3733,(R (R Z7811 u64 64) u104 104),(R u65 Z71 65)⟩,⟨Z1148,(R (R (R Z5079 u14 14) u78 78) u84 84),Z1148,Z1148⟩,⟨Z2042,Z5599,Z2042,Z2042⟩,⟨(R Z2835 u120 120),(R Z6672 u64 64),(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨(R Z299 u78 78),(R Z3986 u84 84),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1369,(R (R Z5150 u14 14) u78 78),Z1369,Z1369⟩,⟨(R u45 Z2297 45),Z5773,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3029,(R Z6900 u64 64),Z3029,Z3029⟩⟩,⟨⟨Z525,Z4374,Z525,Z525⟩,⟨(R u93 Z1533 93),Z5278,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u80 Z2477 80),(R Z6072 u104 104),(R u80 Z2477 80),(R u80 Z2477 80)⟩,⟨Z3294,Z7285,Z3294,Z3294⟩⟩,⟨⟨Z907,Z4816,Z907,Z907⟩,⟨(R Z1763 u97 97),(R Z5410 u84 84),(R Z1763 u97 97),(R Z1763 u97 97)⟩,⟨Z2647,Z6412,Z2647,Z2647⟩,⟨Z3498,(R Z7608 u104 104),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z130 65) 99),Z3783,(R Z7845 u64 64),(R u99 (R u65 Z130 65) 99)⟩,⟨(R u88 Z1182 88),(R (R Z5097 u14 14) u78 78),(R u88 Z1182 88),(R u88 Z1182 88)⟩,⟨(R u109 Z2121 109),Z5636,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u113 Z2934 113),(R Z6723 u104 104),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u103 Z345 103),(R (R Z4142 u14 14) u78 78),(R u103 Z345 103),(R u103 Z345 103)⟩,⟨(R Z1407 u92 92),(R (R (R Z5174 u14 14) u78 78) u120 120),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u109 Z2318 109),(R Z5812 u120 120),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3049,(R (R Z6991 u64 64) u92 92),Z3049,Z3049⟩⟩,⟨⟨Z550,Z4511,Z550,Z550⟩,⟨(R u93 Z1583 93),(R Z5321 u84 84),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 Z2512 113),Z6152,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3325,Z7390,Z3325,Z3325⟩⟩,⟨⟨Z962,Z4858,Z962,Z962⟩,⟨Z1835,Z5458,Z1835,Z1835⟩,⟨(R u49 Z2688 49),(R (R Z6508 u92 92) u108 108),(R u49 Z2688 49),(R u49 Z2688 49)⟩,⟨Z3540,(R Z7694 u92 92),Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3632,(R (R Z7741 u104 104) u108 108),(R u65 Z24 65)⟩,⟨(R u29 Z1044 29),(R Z4895 u60 60),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1925,Z5521,Z1925,Z1925⟩,⟨Z2759,(R Z6568 u64 64),Z2759,Z2759⟩⟩,⟨⟨(R u1 Z207 1),Z3845,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u93 Z1293 93),(R (R Z5118 u14 14) u78 78),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R Z2184 u108 108),(R Z5698 u120 120),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z2982,Z6815,Z2982,Z2982⟩⟩,⟨⟨(R u88 (R u80 Z393 80) 88),(R (R (R Z4178 u14 14) u60 60) u78 78),(R u88 (R u80 Z393 80) 88),(R u88 (R u80 Z393 80) 88)⟩,⟨(R u29 Z1477 29),(R Z5195 u84 84),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2360 109),Z5954,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R Z3180 u64 64),(R (R Z7127 u64 64) u92 92),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z750,(R (R Z4757 u14 14) u78 78),Z750,Z750⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5358 u84 84),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2552 113),(R Z6264 u104 104),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3384,(R Z7530 u64 64),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3691,(R Z7765 u64 64),(R u1 Z44 1)⟩,⟨(R Z1121 u24 24),(R (R Z5067 u14 14) u78 78),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨(R Z1972 u104 104),(R Z5568 u120 120),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z2792,(R Z6644 u108 108),Z2792,Z2792⟩⟩,⟨⟨Z276,Z3878,Z276,Z276⟩,⟨Z1343,(R (R Z5136 u14 14) u78 78),Z1343,Z1343⟩,⟨Z2231,Z5736,Z2231,Z2231⟩,⟨Z2998,(R Z6859 u104 104),Z2998,Z2998⟩⟩,⟨⟨(R Z483 u12 12),(R Z4258 u84 84),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u93 Z1499 93),Z5236,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 (R u103 Z2422 103) 109),Z6008,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨(R Z3235 u64 64),(R Z7226 u64 64),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4794 u84 84),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1751,(R Z5385 u84 84),Z1751,Z1751⟩,⟨(R u113 Z2602 113),Z6378,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3430,(R (R Z7580 u92 92) u104 104),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3756,(R Z7818 u108 108),(R u1 Z91 1)⟩,⟨Z1167,(R (R (R (R Z5084 u14 14) u78 78) u84 84) u120 120),Z1167,Z1167⟩,⟨Z2046,Z5608,Z2046,Z2046⟩,⟨Z2852,Z6680,Z2852,Z2852⟩⟩,⟨⟨Z308,Z4030,Z308,Z308⟩,⟨Z1380,(R (R (R Z5154 u14 14) u60 60) u78 78),Z1380,Z1380⟩,⟨(R u45 Z2301 45),(R Z5784 u120 120),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3033,(R Z6931 u64 64),Z3033,Z3033⟩⟩,⟨⟨(R Z533 u12 12),Z4414,(R Z533 u12 12),(R Z533 u12 12)⟩,⟨(R u29 Z1554 29),Z5293,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2493 49),Z6082,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3303,(R Z7319 u64 64),Z3303,Z3303⟩⟩,⟨⟨(R Z930 u84 84),Z4825,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R u99 Z1799 99),Z5432,(R u99 Z1799 99),(R u99 Z1799 99)⟩,⟨(R Z2652 u60 60),Z6426,(R Z2652 u60 60),(R Z2652 u60 60)⟩,⟨Z3505,(R (R Z7617 u64 64) u108 108),Z3505,Z3505⟩⟩⟩,⟨⟨⟨Z153,Z3795,(R Z7851 u64 64),Z153⟩,⟨Z1200,(R (R Z5101 u14 14) u78 78),Z1200,Z1200⟩,⟨Z2136,(R Z5644 u60 60),Z2136,Z2136⟩,⟨Z2952,Z6746,Z2952,Z2952⟩⟩,⟨⟨Z354,(R (R Z4147 u14 14) u78 78),Z354,Z354⟩,⟨(R Z1411 u92 92),(R (R Z5178 u14 14) u78 78),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u109 Z2322 109),(R Z5843 u120 120),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3083,(R Z7014 u104 104),Z3083,Z3083⟩⟩,⟨⟨(R u80 (R u76 Z592 76) 80),Z4554,(R u80 (R u76 Z592 76) 80),(R u80 (R u76 Z592 76) 80)⟩,⟨(R u93 Z1593 93),(R Z5335 u84 84),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2519 113),Z6180,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3329,Z7491,Z3329,Z3329⟩⟩,⟨⟨(R Z985 u84 84),(R Z4865 u60 60),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R Z1839 u35 35),(R Z5469 u120 120),(R Z1839 u35 35),(R Z1839 u35 35)⟩,⟨(R u113 Z2719 113),(R Z6516 u92 92),(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3581,(R (R Z7706 u92 92) u104 104),Z3581,Z3581⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3591,(R (R Z7715 u92 92) u108 108),(R u1 Z5 1)⟩,⟨Z993,(R Z4872 u120 120),Z993,Z993⟩,⟨Z1860,Z5488,Z1860,Z1860⟩,⟨Z2742,(R (R Z6530 u64 64) u92 92),Z2742,Z2742⟩⟩,⟨⟨(R Z165 u12 12),Z3813,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨(R (R u88 (R Z1249 u84 84) 88) u120 120),(R (R Z5106 u14 14) u78 78),(R (R u88 (R Z1249 u84 84) 88) u120 120),(R (R u88 (R Z1249 u84 84) 88) u120 120)⟩,⟨Z2152,(R Z5659 u120 120),Z2152,Z2152⟩,⟨Z2966,(R Z6795 u92 92),Z2966,Z2966⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),(R (R Z4162 u14 14) u78 78),(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨Z1424,(R (R (R Z5183 u14 14) u78 78) u120 120),Z1424,Z1424⟩,⟨(R u109 Z2328 109),(R Z5848 u120 120),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R (R Z3102 u92 92) u108 108),(R Z7045 u104 104),(R (R Z3102 u92 92) u108 108),(R (R Z3102 u92 92) u108 108)⟩⟩,⟨⟨Z618,(R Z4605 u120 120),Z618,Z618⟩,⟨(R (R Z1627 u16 16) u24 24),(R Z5341 u84 84),(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R u49 Z2525 49),(R Z6208 u108 108),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3341,(R Z7512 u92 92),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3641,(R (R Z7747 u64 64) u104 104),(R u65 Z31 65)⟩,⟨(R u93 Z1076 93),(R Z4902 u60 60),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1943,Z5535,Z1943,Z1943⟩,⟨Z2778,(R Z6610 u104 104),Z2778,Z2778⟩⟩,⟨⟨Z244,Z3854,Z244,Z244⟩,⟨Z1316,(R (R (R Z5124 u14 14) u60 60) u78 78),Z1316,Z1316⟩,⟨Z2189,Z5710,Z2189,Z2189⟩,⟨Z2987,(R Z6833 u92 92),Z2987,Z2987⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4187 u14 14) u78 78),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u93 Z1487 93),(R (R Z5204 u84 84) u120 120),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2385 45),Z5976,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3197,(R Z7150 u104 104),Z3197,Z3197⟩⟩,⟨⟨(R u80 (R u76 Z810 76) 80),(R (R Z4763 u14 14) u78 78),(R u80 (R u76 Z810 76) 80),(R u80 (R u76 Z810 76) 80)⟩,⟨Z1727,(R Z5368 u84 84),Z1727,Z1727⟩,⟨(R u113 Z2557 113),Z6288,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3395,(R Z7543 u104 104),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3722,(R (R Z7800 u104 104) u108 108),(R u65 Z64 65)⟩,⟨(R u88 Z1133 88),(R (R Z5072 u14 14) u78 78),(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨(R u103 (R u99 Z2015 99) 103),Z5579,(R u103 (R u99 Z2015 99) 103),(R u103 (R u99 Z2015 99) 103)⟩,⟨(R u103 Z2827 103),Z6654,(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨Z289,Z3883,Z289,Z289⟩,⟨(R Z1355 u92 92),(R (R Z5142 u14 14) u78 78),(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨Z2244,(R Z5743 u120 120),Z2244,Z2244⟩,⟨Z3017,(R (R Z6868 u64 64) u108 108),Z3017,Z3017⟩⟩,⟨⟨(R u76 Z499 76),(R Z4274 u84 84),(R u76 Z499 76),(R u76 Z499 76)⟩,⟨(R u29 Z1505 29),Z5259,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R Z2456 u64 64),Z6024,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3258,(R (R Z7265 u104 104) u108 108),Z3258,Z3258⟩⟩,⟨⟨Z894,Z4806,Z894,Z894⟩,⟨Z1756,(R (R Z5399 u84 84) u120 120),Z1756,Z1756⟩,⟨(R u113 (R u99 Z2613 99) 113),Z6392,(R u113 (R u99 Z2613 99) 113),(R u113 (R u99 Z2613 99) 113)⟩,⟨Z3465,(R Z7589 u104 104),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3763,(R (R Z7826 u64 64) u108 108),(R u65 Z117 65)⟩,⟨(R Z1173 u24 24),(R (R Z5089 u14 14) u78 78),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨(R Z2052 u39 39),Z5615,(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨(R (R Z2866 u24 24) u64 64),Z6692,(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩⟩,⟨⟨Z332,(R (R Z4130 u14 14) u78 78),Z332,Z332⟩,⟨Z1400,(R (R Z5160 u14 14) u78 78),Z1400,Z1400⟩,⟨(R u45 Z2309 45),Z5800,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3041,(R Z6963 u104 104),Z3041,Z3041⟩⟩,⟨⟨(R u76 Z542 76),Z4474,(R u76 Z542 76),(R u76 Z542 76)⟩,⟨(R u29 Z1565 29),Z5305,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2502 49),Z6118,(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨(R Z3315 u120 120),(R Z7354 u104 104),(R Z3315 u120 120),(R Z3315 u120 120)⟩⟩,⟨⟨Z936,Z4837,Z936,Z936⟩,⟨Z1818,(R Z5439 u120 120),Z1818,Z1818⟩,⟨(R Z2675 u120 120),Z6440,(R Z2675 u120 120),(R Z2675 u120 120)⟩,⟨Z3527,(R Z7629 u64 64),Z3527,Z3527⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3614,(R Z7719 u92 92),(R u1 Z11 1)⟩,⟨Z1003,(R Z4885 u120 120),Z1003,Z1003⟩,⟨(R Z1894 u39 39),Z5492,(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨Z2749,(R Z6544 u108 108),Z2749,Z2749⟩⟩,⟨⟨(R u76 Z176 76),Z3823,(R u76 Z176 76),(R u76 Z176 76)⟩,⟨(R (R u88 (R Z1253 u84 84) 88) u120 120),(R (R (R Z5111 u14 14) u78 78) u120 120),(R (R u88 (R Z1253 u84 84) 88) u120 120),(R (R u88 (R Z1253 u84 84) 88) u120 120)⟩,⟨Z2159,(R Z5669 u60 60),Z2159,Z2159⟩,⟨(R Z2970 u60 60),Z6803,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R u80 Z381 80),(R (R Z4167 u14 14) u78 78),(R u80 Z381 80),(R u80 Z381 80)⟩,⟨(R (R Z1439 u12 12) u60 60),(R (R (R (R Z5187 u14 14) u60 60) u78 78) u120 120),(R (R Z1439 u12 12) u60 60),(R (R Z1439 u12 12) u60 60)⟩,⟨(R u45 Z2332 45),Z5855,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z7087 u104 104),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4706,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),(R Z5347 u84 84),(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨(R u49 Z2530 49),Z6224,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3355,(R Z7517 u92 92),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3668,(R Z7752 u108 108),(R u1 Z37 1)⟩,⟨Z1091,(R (R Z5059 u14 14) u78 78),Z1091,Z1091⟩,⟨Z1950,Z5544,Z1950,Z1950⟩,⟨(R Z2782 u120 120),(R (R Z6626 u64 64) u104 104),(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨Z266,Z3866,Z266,Z266⟩,⟨Z1323,(R (R Z5128 u14 14) u78 78),Z1323,Z1323⟩,⟨Z2199,Z5718,Z2199,Z2199⟩,⟨Z2991,(R Z6841 u108 108),Z2991,Z2991⟩⟩,⟨⟨(R u65 Z452 65),Z4210,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u93 Z1491 93),Z5213,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2398 45),(R Z5988 u92 92),(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3206,(R Z7180 u104 104),Z3206,Z3206⟩⟩,⟨⟨(R u80 (R u76 Z822 76) 80),(R (R Z4767 u14 14) u78 78),(R u80 (R u76 Z822 76) 80),(R u80 (R u76 Z822 76) 80)⟩,⟨Z1733,(R Z5376 u84 84),Z1733,Z1733⟩,⟨(R u49 Z2576 49),(R Z6358 u92 92),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3417,(R (R Z7551 u64 64) u108 108),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3729,(R Z7806 u104 104),(R u65 Z68 65)⟩,⟨(R u88 Z1137 88),(R (R (R Z5076 u14 14) u78 78) u84 84),(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨(R u103 (R u99 Z2022 99) 103),Z5589,(R u103 (R u99 Z2022 99) 103),(R u103 (R u99 Z2022 99) 103)⟩,⟨Z2831,Z6668,Z2831,Z2831⟩⟩,⟨⟨Z296,(R (R Z3903 u14 14) u78 78),Z296,Z296⟩,⟨(R Z1359 u92 92),(R (R Z5146 u14 14) u78 78),(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R (R Z2266 u12 12) u60 60),Z5759,(R (R Z2266 u12 12) u60 60),(R (R Z2266 u12 12) u60 60)⟩,⟨(R Z3023 u60 60),(R Z6877 u64 64),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨(R Z510 u78 78),(R (R Z4302 u60 60) u84 84),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u93 Z1528 93),Z5270,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R (R Z2460 u16 16) u64 64),Z6036,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3263,(R (R Z7277 u64 64) u108 108),Z3263,Z3263⟩⟩,⟨⟨Z902,Z4813,Z902,Z902⟩,⟨(R Z1760 u97 97),(R (R Z5404 u84 84) u120 120),(R Z1760 u97 97),(R Z1760 u97 97)⟩,⟨(R u113 (R u99 Z2617 99) 113),(R Z6405 u92 92),(R u113 (R u99 Z2617 99) 113),(R u113 (R u99 Z2617 99) 113)⟩,⟨Z3493,(R (R Z7605 u104 104) u108 108),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z127 65) 99),Z3769,(R Z7839 u64 64),(R u99 (R u65 Z127 65) 99)⟩,⟨(R u88 Z1179 88),(R (R Z5093 u14 14) u78 78),(R u88 Z1179 88),(R u88 Z1179 88)⟩,⟨(R u109 Z2110 109),Z5623,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u113 Z2927 113),(R Z6708 u64 64),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u103 Z341 103),(R (R Z4135 u14 14) u78 78),(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1404,(R (R Z5164 u14 14) u78 78),Z1404,Z1404⟩,⟨(R u109 Z2315 109),Z5809,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3045,(R (R Z6985 u92 92) u108 108),Z3045,Z3045⟩⟩,⟨⟨(R u76 Z546 76),Z4506,(R u76 Z546 76),(R u76 Z546 76)⟩,⟨(R u29 Z1569 29),(R Z5317 u84 84),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 Z2508 113),(R Z6140 u104 104),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3319,(R (R Z7376 u64 64) u104 104),Z3319,Z3319⟩⟩,⟨⟨Z957,Z4850,Z957,Z957⟩,⟨Z1832,Z5452,Z1832,Z1832⟩,⟨(R (R Z2679 u84 84) u120 120),(R Z6494 u92 92),(R (R Z2679 u84 84) u120 120),(R (R Z2679 u84 84) u120 120)⟩,⟨Z3534,(R (R Z7690 u92 92) u108 108),Z3534,Z3534⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3618,(R Z7725 u92 92),(R u65 Z20 65)⟩,⟨(R Z1011 u24 24),(R Z4891 u60 60),(R Z1011 u24 24),(R Z1011 u24 24)⟩,⟨(R u109 (R u103 Z1911 103) 109),Z5501,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2754,Z6556,Z2754,Z2754⟩⟩,⟨⟨(R Z190 u84 84),Z3830,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u93 Z1286 93),(R (R Z5115 u14 14) u78 78),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2180,(R Z5689 u120 120),Z2180,Z2180⟩,⟨Z2976,(R Z6811 u108 108),Z2976,Z2976⟩⟩,⟨⟨(R u88 (R u80 Z387 80) 88),(R (R (R Z4173 u14 14) u78 78) u120 120),(R u88 (R u80 Z387 80) 88),(R u88 (R u80 Z387 80) 88)⟩,⟨(R u29 Z1472 29),(R (R (R Z5191 u14 14) u60 60) u78 78),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u109 Z2356 109),(R Z5866 u60 60),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7118 u92 92),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R Z745 u16 16),(R (R Z4754 u14 14) u78 78),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u88 (R u80 Z1646 80) 88),(R Z5353 u84 84),(R u88 (R u80 Z1646 80) 88),(R u88 (R u80 Z1646 80) 88)⟩,⟨(R u113 Z2549 113),Z6244,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3378,(R Z7524 u108 108),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3675,Z7760,(R u1 Z41 1)⟩,⟨(R Z1117 u24 24),(R (R Z5063 u14 14) u78 78),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1968,Z5558,Z1968,Z1968⟩,⟨(R Z2786 u120 120),(R Z6634 u108 108),(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨(R Z271 u14 14),Z3875,(R Z271 u14 14),(R Z271 u14 14)⟩,⟨Z1329,(R (R Z5133 u14 14) u78 78),Z1329,Z1329⟩,⟨(R Z2215 u35 35),Z5723,(R Z2215 u35 35),(R Z2215 u35 35)⟩,⟨Z2995,(R (R Z6856 u104 104) u108 108),Z2995,Z2995⟩⟩,⟨⟨Z479,(R Z4238 u120 120),Z479,Z479⟩,⟨(R u93 Z1495 93),Z5230,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 (R u103 Z2419 103) 109),(R Z6002 u108 108),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3211,(R Z7214 u64 64),Z3211,Z3211⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4789 u84 84),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1737,(R Z5381 u84 84),Z1737,Z1737⟩,⟨(R u49 Z2588 49),(R Z6371 u104 104),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3424,(R Z7560 u64 64),Z3424,Z3424⟩⟩⟩,⟨⟨⟨Z88,Z3735,(R (R Z7814 u64 64) u104 104),Z88⟩,⟨Z1160,(R (R (R Z5081 u14 14) u78 78) u84 84),Z1160,Z1160⟩,⟨Z2043,Z5603,Z2043,Z2043⟩,⟨Z2841,Z6674,Z2841,Z2841⟩⟩,⟨⟨Z300,Z4002,Z300,Z300⟩,⟨Z1370,(R (R Z5151 u14 14) u78 78),Z1370,Z1370⟩,⟨(R u45 Z2298 45),(R Z5775 u120 120),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3030,(R Z6906 u92 92),Z3030,Z3030⟩⟩,⟨⟨Z529,Z4375,Z529,Z529⟩,⟨(R u93 Z1535 93),(R Z5281 u120 120),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R (R Z2482 u104 104) u108 108),(R Z6074 u108 108),(R (R Z2482 u104 104) u108 108),(R (R Z2482 u104 104) u108 108)⟩,⟨Z3296,(R Z7291 u64 64),Z3296,Z3296⟩⟩,⟨⟨Z908,Z4817,Z908,Z908⟩,⟨(R u103 (R u99 Z1796 99) 103),(R Z5411 u84 84),(R u103 (R u99 Z1796 99) 103),(R u103 (R u99 Z1796 99) 103)⟩,⟨(R Z2649 u60 60),(R Z6418 u104 104),(R Z2649 u60 60),(R Z2649 u60 60)⟩,⟨Z3500,(R Z7609 u104 104),Z3500,Z3500⟩⟩⟩,⟨⟨⟨Z141,Z3787,Z7846,Z141⟩,⟨(R u88 Z1183 88),(R (R (R Z5098 u14 14) u78 78) u120 120),(R u88 Z1183 88),(R u88 Z1183 88)⟩,⟨(R u109 Z2122 109),Z5638,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u113 Z2939 113),Z6729,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u103 Z346 103),(R (R Z4143 u14 14) u78 78),(R u103 Z346 103),(R u103 Z346 103)⟩,⟨(R Z1408 u92 92),(R (R (R Z5175 u14 14) u60 60) u78 78),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u109 Z2319 109),(R Z5813 u120 120),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3051,(R Z6994 u108 108),Z3051,Z3051⟩⟩,⟨⟨Z554,(R Z4538 u120 120),Z554,Z554⟩,⟨(R u93 Z1590 93),(R Z5322 u84 84),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2514 113),(R Z6166 u64 64),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3326,(R Z7391 u64 64),Z3326,Z3326⟩⟩,⟨⟨Z979,Z4859,Z979,Z979⟩,⟨Z1836,Z5459,Z1836,Z1836⟩,⟨(R u113 Z2708 113),(R Z6510 u92 92),(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3564,(R Z7695 u92 92),Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3633,(R Z7742 u104 104),(R u65 Z25 65)⟩,⟨(R u29 Z1050 29),Z4896,(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z1927,Z5527,Z1927,Z1927⟩,⟨Z2768,(R (R Z6602 u104 104) u108 108),Z2768,Z2768⟩⟩,⟨⟨(R u65 Z221 65),Z3847,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u93 Z1299 93),(R (R Z5120 u14 14) u78 78),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R Z2185 u108 108),(R Z5699 u60 60),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z2983,(R Z6817 u64 64),Z2983,Z2983⟩⟩,⟨⟨(R u88 (R u80 Z396 80) 88),(R (R (R Z4179 u14 14) u60 60) u78 78),(R u88 (R u80 Z396 80) 88),(R u88 (R u80 Z396 80) 88)⟩,⟨(R u29 Z1483 29),(R Z5198 u84 84),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2361 109),Z5956,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R Z3181 u64 64),(R Z7129 u104 104),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R u80 Z755 80),(R (R Z4758 u14 14) u78 78),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5359 u84 84) u120 120),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2553 113),(R Z6268 u108 108),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3385,(R (R Z7539 u104 104) u108 108),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3708,(R Z7767 u64 64),(R u1 Z45 1)⟩,⟨(R u88 Z1122 88),(R (R Z5068 u14 14) u78 78),(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨(R Z1973 u104 104),Z5572,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨Z2796,(R Z6648 u108 108),Z2796,Z2796⟩⟩,⟨⟨Z277,Z3879,Z277,Z277⟩,⟨Z1350,(R (R Z5137 u14 14) u78 78),Z1350,Z1350⟩,⟨(R u99 Z2232 99),Z5737,(R u99 Z2232 99),(R u99 Z2232 99)⟩,⟨Z2999,(R Z6861 u104 104),Z2999,Z2999⟩⟩,⟨⟨(R (R Z485 u12 12) u14 14),(R Z4261 u84 84),(R (R Z485 u12 12) u14 14),(R (R Z485 u12 12) u14 14)⟩,⟨Z1500,Z5242,Z1500,Z1500⟩,⟨(R u109 (R u103 Z2423 103) 109),Z6010,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨Z3237,(R Z7238 u92 92),Z3237,Z3237⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z4795 u84 84) u120 120),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1752,(R (R Z5386 u84 84) u120 120),Z1752,Z1752⟩,⟨(R u113 Z2603 113),Z6380,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3460,(R (R Z7581 u92 92) u108 108),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3758,(R Z7820 u108 108),(R u1 Z99 1)⟩,⟨Z1168,(R (R (R (R Z5085 u14 14) u60 60) u78 78) u84 84),Z1168,Z1168⟩,⟨Z2047,Z5610,Z2047,Z2047⟩,⟨(R (R Z2862 u24 24) u64 64),Z6682,(R (R Z2862 u24 24) u64 64),(R (R Z2862 u24 24) u64 64)⟩⟩,⟨⟨Z314,(R (R Z4122 u14 14) u78 78),Z314,Z314⟩,⟨Z1381,(R (R Z5155 u14 14) u78 78),Z1381,Z1381⟩,⟨(R u45 Z2303 45),(R Z5786 u60 60),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3034,(R Z6948 u92 92),Z3034,Z3034⟩⟩,⟨⟨(R Z536 u12 12),Z4418,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u29 Z1555 29),(R Z5294 u120 120),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2494 49),Z6084,(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3309,(R Z7324 u104 104),Z3309,Z3309⟩⟩,⟨⟨(R Z931 u84 84),Z4826,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R u99 Z1800 99),Z5433,(R u99 Z1800 99),(R u99 Z1800 99)⟩,⟨(R Z2653 u60 60),Z6428,(R Z2653 u60 60),(R Z2653 u60 60)⟩,⟨Z3506,(R Z7622 u64 64),Z3506,Z3506⟩⟩⟩,⟨⟨⟨Z160,Z3797,Z160,Z160⟩,⟨(R u88 Z1229 88),(R (R Z5102 u14 14) u78 78),(R u88 Z1229 88),(R u88 Z1229 88)⟩,⟨Z2139,Z5645,Z2139,Z2139⟩,⟨Z2953,(R Z6747 u64 64),Z2953,Z2953⟩⟩,⟨⟨Z357,(R (R Z4149 u14 14) u78 78),Z357,Z357⟩,⟨Z1412,(R (R (R Z5179 u14 14) u78 78) u120 120),Z1412,Z1412⟩,⟨(R u109 Z2323 109),(R Z5844 u60 60),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3089,(R (R Z7015 u64 64) u104 104),Z3089,Z3089⟩⟩,⟨⟨(R u76 Z593 76),Z4565,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u93 Z1594 93),(R (R Z5336 u84 84) u120 120),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 (R Z2521 u97 97) 113),Z6184,(R u113 (R Z2521 u97 97) 113),(R u113 (R Z2521 u97 97) 113)⟩,⟨Z3331,(R Z7493 u104 104),Z3331,Z3331⟩⟩,⟨⟨(R Z986 u84 84),Z4866,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R Z1843 u35 35),(R Z5470 u60 60),(R Z1843 u35 35),(R Z1843 u35 35)⟩,⟨(R u113 Z2720 113),(R Z6520 u92 92),(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z3582,(R (R Z7707 u92 92) u104 104),Z3582,Z3582⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3594,(R (R Z7716 u92 92) u108 108),(R u1 Z6 1)⟩,⟨Z997,(R Z4873 u60 60),Z997,Z997⟩,⟨(R (R Z1870 u104 104) u108 108),Z5489,(R (R Z1870 u104 104) u108 108),(R (R Z1870 u104 104) u108 108)⟩,⟨Z2743,(R (R Z6532 u64 64) u92 92),Z2743,Z2743⟩⟩,⟨⟨(R Z166 u12 12),Z3818,(R Z166 u12 12),(R Z166 u12 12)⟩,⟨(R (R u88 (R Z1250 u84 84) 88) u120 120),(R (R Z5108 u14 14) u78 78),(R (R u88 (R Z1250 u84 84) 88) u120 120),(R (R u88 (R Z1250 u84 84) 88) u120 120)⟩,⟨Z2156,Z5661,Z2156,Z2156⟩,⟨(R Z2967 u60 60),(R Z6798 u104 104),(R Z2967 u60 60),(R Z2967 u60 60)⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),(R (R Z4163 u14 14) u78 78),(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨(R (R Z1436 u12 12) u60 60),(R (R (R Z5184 u14 14) u60 60) u78 78),(R (R Z1436 u12 12) u60 60),(R (R Z1436 u12 12) u60 60)⟩,⟨Z2329,(R Z5849 u120 120),Z2329,Z2329⟩,⟨(R (R Z3103 u92 92) u108 108),(R Z7060 u104 104),(R (R Z3103 u92 92) u108 108),(R (R Z3103 u92 92) u108 108)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z4658 u120 120),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R (R Z1628 u24 24) u64 64),(R Z5342 u84 84),(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u49 Z2526 49),Z6212,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3351,(R (R Z7514 u92 92) u104 104),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u97 97),Z3656,(R Z7748 u108 108),(R (R u65 Z34 65) u97 97)⟩,⟨(R u93 Z1077 93),Z4903,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1945,Z5536,Z1945,Z1945⟩,⟨Z2779,(R Z6612 u104 104),Z2779,Z2779⟩⟩,⟨⟨Z247,Z3856,Z247,Z247⟩,⟨Z1317,(R (R Z5125 u14 14) u78 78),Z1317,Z1317⟩,⟨Z2192,(R Z5713 u120 120),Z2192,Z2192⟩,⟨Z2988,(R Z6834 u92 92),Z2988,Z2988⟩⟩,⟨⟨(R u65 Z441 65),(R Z4190 u84 84),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u93 Z1488 93),(R (R Z5205 u60 60) u84 84),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2386 45),Z5978,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3200,(R (R Z7151 u64 64) u104 104),Z3200,Z3200⟩⟩,⟨⟨(R u80 Z813 80),(R (R (R Z4764 u14 14) u78 78) u120 120),(R u80 Z813 80),(R u80 Z813 80)⟩,⟨Z1729,(R (R Z5369 u84 84) u120 120),Z1729,Z1729⟩,⟨(R u113 Z2558 113),(R Z6292 u64 64),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3399,(R Z7544 u104 104),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3724,(R (R (R Z7802 u64 64) u104 104) u108 108),(R u65 Z65 65)⟩,⟨(R u88 Z1134 88),(R (R (R Z5073 u14 14) u78 78) u84 84),(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨(R u103 (R u99 Z2016 99) 103),Z5580,(R u103 (R u99 Z2016 99) 103),(R u103 (R u99 Z2016 99) 103)⟩,⟨Z2828,Z6656,Z2828,Z2828⟩⟩,⟨⟨Z292,Z3884,Z292,Z292⟩,⟨(R Z1356 u92 92),(R (R Z5143 u14 14) u78 78),(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨Z2247,Z5745,Z2247,Z2247⟩,⟨Z3018,Z6869,Z3018,Z3018⟩⟩,⟨⟨(R u76 Z500 76),(R Z4277 u84 84),(R u76 Z500 76),(R u76 Z500 76)⟩,⟨(R u29 Z1507 29),Z5262,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R Z2457 u16 16),(R Z6026 u64 64),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3259,(R Z7267 u104 104),Z3259,Z3259⟩⟩,⟨⟨Z897,Z4807,Z897,Z897⟩,⟨Z1757,(R (R Z5400 u60 60) u84 84),Z1757,Z1757⟩,⟨(R u113 Z2614 113),Z6396,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3467,Z7591,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z118 65) 99),Z3764,(R (R Z7831 u64 64) u108 108),(R u99 (R u65 Z118 65) 99)⟩,⟨(R u88 Z1175 88),(R (R Z5090 u14 14) u78 78),(R u88 Z1175 88),(R u88 Z1175 88)⟩,⟨(R Z2053 u39 39),Z5616,(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨Z2893,Z6696,Z2893,Z2893⟩⟩,⟨⟨(R u103 Z333 103),(R (R Z4131 u14 14) u78 78),(R u103 Z333 103),(R u103 Z333 103)⟩,⟨Z1401,(R (R (R Z5161 u14 14) u78 78) u120 120),Z1401,Z1401⟩,⟨(R u45 Z2312 45),Z5801,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3042,(R Z6970 u64 64),Z3042,Z3042⟩⟩,⟨⟨(R u76 Z543 76),Z4475,(R u76 Z543 76),(R u76 Z543 76)⟩,⟨(R u29 Z1566 29),Z5306,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u49 Z2505 49),Z6120,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨(R Z3316 u120 120),(R Z7361 u64 64),(R Z3316 u120 120),(R Z3316 u120 120)⟩⟩,⟨⟨Z941,Z4839,Z941,Z941⟩,⟨Z1829,Z5441,Z1829,Z1829⟩,⟨(R (R Z2676 u84 84) u120 120),Z6444,(R (R Z2676 u84 84) u120 120),(R (R Z2676 u84 84) u120 120)⟩,⟨Z3528,(R Z7631 u64 64),Z3528,Z3528⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3615,(R (R Z7722 u64 64) u92 92),(R u1 Z16 1)⟩,⟨Z1004,(R Z4886 u60 60),Z1004,Z1004⟩,⟨(R u109 (R u103 Z1899 103) 109),Z5493,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨Z2750,Z6548,Z2750,Z2750⟩⟩,⟨⟨(R u76 Z178 76),Z3826,(R u76 Z178 76),(R u76 Z178 76)⟩,⟨Z1254,(R (R (R Z5112 u14 14) u60 60) u78 78),Z1254,Z1254⟩,⟨Z2170,Z5671,Z2170,Z2170⟩,⟨(R Z2972 u60 60),(R Z6805 u64 64),(R Z2972 u60 60),(R Z2972 u60 60)⟩⟩,⟨⟨(R u88 Z382 88),(R (R Z4169 u14 14) u78 78),(R u88 Z382 88),(R u88 Z382 88)⟩,⟨(R u29 Z1468 29),(R (R (R Z5188 u14 14) u78 78) u120 120),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2334 45),(R (R Z5857 u60 60) u120 120),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z7096 u92 92),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z724,(R (R Z4751 u14 14) u78 78),Z724,Z724⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),(R Z5350 u84 84),(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨(R u49 Z2531 49),(R Z6230 u64 64),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3357,(R Z7519 u92 92),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3670,(R (R Z7753 u64 64) u108 108),(R u1 Z38 1)⟩,⟨Z1095,(R (R Z5060 u14 14) u78 78),Z1095,Z1095⟩,⟨Z1956,Z5553,Z1956,Z1956⟩,⟨(R Z2783 u120 120),(R (R Z6628 u64 64) u104 104),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R Z268 u14 14),Z3868,(R Z268 u14 14),(R Z268 u14 14)⟩,⟨Z1326,(R (R Z5129 u14 14) u78 78),Z1326,Z1326⟩,⟨Z2205,Z5720,Z2205,Z2205⟩,⟨Z2992,Z6842,Z2992,Z2992⟩⟩,⟨⟨Z455,Z4218,Z455,Z455⟩,⟨(R u93 Z1492 93),Z5217,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2409 109),Z5992,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3207,(R Z7187 u64 64),Z3207,Z3207⟩⟩,⟨⟨(R u80 (R Z827 u78 78) 80),Z4770,(R u80 (R Z827 u78 78) 80),(R u80 (R Z827 u78 78) 80)⟩,⟨Z1734,(R (R Z5378 u84 84) u120 120),Z1734,Z1734⟩,⟨(R u49 Z2577 49),(R Z6360 u92 92),(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3418,(R Z7556 u64 64),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3730,(R (R Z7807 u64 64) u104 104),(R u65 Z69 65)⟩,⟨Z1140,(R (R (R Z5077 u14 14) u78 78) u84 84),Z1140,Z1140⟩,⟨(R (R u103 Z2027 103) u104 104),Z5593,(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,⟨(R u103 Z2832 103),(R Z6669 u64 64),(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨(R Z297 u78 78),(R (R Z3978 u14 14) u78 78),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1360,(R (R Z5147 u14 14) u78 78),Z1360,Z1360⟩,⟨(R (R Z2267 u12 12) u60 60),Z5760,(R (R Z2267 u12 12) u60 60),(R (R Z2267 u12 12) u60 60)⟩,⟨Z3026,(R Z6882 u64 64),Z3026,Z3026⟩⟩,⟨⟨Z512,(R Z4306 u84 84),Z512,Z512⟩,⟨(R u93 Z1530 93),Z5272,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R (R Z2461 u16 16) u64 64),Z6064,(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,⟨Z3291,(R Z7282 u64 64),Z3291,Z3291⟩⟩,⟨⟨Z904,Z4814,Z904,Z904⟩,⟨(R Z1761 u97 97),(R (R Z5408 u84 84) u120 120),(R Z1761 u97 97),(R Z1761 u97 97)⟩,⟨Z2628,(R Z6406 u92 92),Z2628,Z2628⟩,⟨Z3495,(R Z7606 u104 104),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3773,(R Z7842 u64 64),(R u65 Z128 65)⟩,⟨(R u88 Z1180 88),(R (R Z5095 u14 14) u78 78),(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨(R u109 Z2115 109),(R Z5634 u120 120),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u113 Z2928 113),(R Z6712 u64 64),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u103 Z342 103),(R (R Z4138 u14 14) u78 78),(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1405,(R (R Z5172 u14 14) u78 78),Z1405,Z1405⟩,⟨(R u109 Z2316 109),Z5810,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3046,(R Z6987 u92 92),Z3046,Z3046⟩⟩,⟨⟨(R u76 Z547 76),Z4507,(R u76 Z547 76),(R u76 Z547 76)⟩,⟨(R u93 Z1580 93),(R Z5318 u84 84),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2510 113),Z6148,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3320,(R (R Z7382 u64 64) u108 108),Z3320,Z3320⟩⟩,⟨⟨Z959,(R Z4855 u120 120),Z959,Z959⟩,⟨Z1833,Z5455,Z1833,Z1833⟩,⟨(R (R Z2680 u84 84) u120 120),(R Z6496 u92 92),(R (R Z2680 u84 84) u120 120),(R (R Z2680 u84 84) u120 120)⟩,⟨Z3536,(R Z7692 u92 92),Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3619,(R (R Z7726 u64 64) u92 92),(R u65 Z21 65)⟩,⟨(R Z1012 u24 24),Z4892,(R Z1012 u24 24),(R Z1012 u24 24)⟩,⟨(R u109 (R u103 Z1912 103) 109),Z5502,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2755,Z6560,Z2755,Z2755⟩⟩,⟨⟨(R u1 Z195 1),Z3832,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u93 Z1287 93),(R (R Z5116 u14 14) u78 78),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2182,(R Z5690 u60 60),Z2182,Z2182⟩,⟨Z2978,Z6812,Z2978,Z2978⟩⟩,⟨⟨(R u80 Z390 80),(R (R (R Z4174 u14 14) u78 78) u120 120),(R u80 Z390 80),(R u80 Z390 80)⟩,⟨(R u29 Z1474 29),(R (R Z5192 u14 14) u78 78),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2357 109),Z5868,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3158,(R (R Z7120 u92 92) u104 104),Z3158,Z3158⟩⟩,⟨⟨(R Z747 u16 16),(R (R Z4755 u14 14) u78 78),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u88 Z1647 88),(R Z5354 u84 84),(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R u113 Z2550 113),(R Z6252 u92 92),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3380,Z7526,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3677,Z7761,(R u1 Z42 1)⟩,⟨(R Z1118 u24 24),(R (R Z5064 u14 14) u78 78),(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z1969,Z5566,Z1969,Z1969⟩,⟨Z2787,(R Z6636 u108 108),Z2787,Z2787⟩⟩,⟨⟨(R Z272 u14 14),Z3876,(R Z272 u14 14),(R Z272 u14 14)⟩,⟨Z1341,(R (R (R Z5134 u14 14) u78 78) u120 120),Z1341,Z1341⟩,⟨(R u99 Z2229 99),(R Z5734 u120 120),(R u99 Z2229 99),(R u99 Z2229 99)⟩,⟨Z2996,(R Z6857 u104 104),Z2996,Z2996⟩⟩,⟨⟨(R (R Z480 u12 12) u14 14),Z4250,(R (R Z480 u12 12) u14 14),(R (R Z480 u12 12) u14 14)⟩,⟨(R u93 Z1497 93),(R Z5231 u120 120),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2420 109),(R Z6004 u108 108),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨(R Z3233 u64 64),Z7217,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4790 u84 84),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1749,(R Z5383 u84 84),Z1749,Z1749⟩,⟨(R u49 Z2590 49),(R Z6372 u104 104),(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3427,(R Z7565 u64 64),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3739,(R (R Z7816 u64 64) u104 104),(R u1 Z89 1)⟩,⟨Z1161,(R (R (R Z5082 u14 14) u78 78) u84 84),Z1161,Z1161⟩,⟨Z2044,(R Z5604 u120 120),Z2044,Z2044⟩,⟨Z2843,Z6676,Z2843,Z2843⟩⟩,⟨⟨Z302,Z4003,Z302,Z302⟩,⟨Z1375,(R (R Z5152 u14 14) u78 78),Z1375,Z1375⟩,⟨(R u45 Z2299 45),Z5778,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3031,(R Z6909 u104 104),Z3031,Z3031⟩⟩,⟨⟨Z530,Z4377,Z530,Z530⟩,⟨(R Z1552 u78 78),Z5283,(R Z1552 u78 78),(R Z1552 u78 78)⟩,⟨(R u49 Z2490 49),(R Z6076 u108 108),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3297,Z7310,Z3297,Z3297⟩⟩,⟨⟨Z926,Z4819,Z926,Z926⟩,⟨(R u103 (R u99 Z1797 99) 103),(R (R Z5414 u84 84) u120 120),(R u103 (R u99 Z1797 99) 103),(R u103 (R u99 Z1797 99) 103)⟩,⟨(R Z2650 u60 60),(R Z6420 u104 104),(R Z2650 u60 60),(R Z2650 u60 60)⟩,⟨Z3501,(R (R Z7611 u64 64) u104 104),Z3501,Z3501⟩⟩⟩,⟨⟨⟨Z147,Z3793,(R Z7847 u64 64),Z147⟩,⟨(R u88 Z1184 88),(R (R (R Z5099 u14 14) u60 60) u78 78),(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨(R u109 Z2128 109),Z5641,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2942,(R Z6730 u64 64),Z2942,Z2942⟩⟩,⟨⟨Z347,(R (R Z4145 u14 14) u78 78),Z347,Z347⟩,⟨(R Z1409 u92 92),(R (R Z5176 u14 14) u78 78),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u109 Z2320 109),Z5816,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3079,(R (R Z7009 u104 104) u108 108),Z3079,Z3079⟩⟩,⟨⟨Z557,Z4546,Z557,Z557⟩,⟨(R u93 Z1591 93),(R Z5330 u84 84),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2515 113),(R Z6168 u64 64),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3327,(R Z7394 u64 64),Z3327,Z3327⟩⟩,⟨⟨Z980,Z4861,Z980,Z980⟩,⟨Z1837,(R Z5460 u120 120),Z1837,Z1837⟩,⟨(R u113 Z2713 113),(R Z6512 u92 92),(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3572,(R (R Z7696 u64 64) u92 92),Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3635,(R Z7743 u104 104),(R u65 Z26 65)⟩,⟨(R u29 Z1051 29),(R (R Z4898 u60 60) u120 120),(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z1936,(R Z5528 u120 120),Z1936,Z1936⟩,⟨Z2769,(R (R Z6604 u104 104) u108 108),Z2769,Z2769⟩⟩,⟨⟨(R u65 Z226 65),Z3849,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1304,(R (R Z5121 u14 14) u78 78),Z1304,Z1304⟩,⟨(R Z2186 u108 108),Z5700,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z2984,(R Z6829 u92 92),Z2984,Z2984⟩⟩,⟨⟨Z406,(R (R Z4182 u14 14) u78 78),Z406,Z406⟩,⟨(R u93 Z1484 93),(R Z5199 u84 84),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2363 109),Z5958,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R Z3182 u64 64),(R (R Z7145 u104 104) u108 108),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨Z776,(R (R Z4759 u14 14) u78 78),Z776,Z776⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5360 u60 60) u84 84),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2554 113),Z6272,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3386,(R Z7540 u104 104),Z3386,Z3386⟩⟩⟩,⟨⟨⟨Z61,Z3716,(R (R Z7797 u104 104) u108 108),Z61⟩,⟨(R u88 Z1124 88),(R (R (R Z5069 u14 14) u78 78) u120 120),(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨(R Z1974 u104 104),(R Z5573 u120 120),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2802,(R (R Z6650 u64 64) u108 108),Z2802,Z2802⟩⟩,⟨⟨Z283,Z3880,Z283,Z283⟩,⟨Z1352,(R (R Z5138 u14 14) u78 78),Z1352,Z1352⟩,⟨(R u99 Z2235 99),(R Z5739 u120 120),(R u99 Z2235 99),(R u99 Z2235 99)⟩,⟨Z3011,(R (R Z6862 u64 64) u104 104),Z3011,Z3011⟩⟩,⟨⟨(R u76 Z488 76),(R Z4262 u84 84),(R u76 Z488 76),(R u76 Z488 76)⟩,⟨(R u29 Z1501 29),Z5253,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2424 109),Z6012,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3242,(R (R Z7240 u92 92) u104 104),Z3242,Z3242⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4796 u60 60) u84 84),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1753,(R Z5388 u84 84),Z1753,Z1753⟩,⟨(R u113 (R u99 Z2604 99) 113),Z6382,(R u113 (R u99 Z2604 99) 113),(R u113 (R u99 Z2604 99) 113)⟩,⟨Z3462,(R Z7582 u92 92),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3759,(R (R Z7822 u64 64) u108 108),(R u1 Z100 1)⟩,⟨(R Z1169 u24 24),(R (R (R Z5086 u14 14) u78 78) u84 84),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z2048,Z5611,Z2048,Z2048⟩,⟨(R Z2863 u24 24),Z6684,(R Z2863 u24 24),(R Z2863 u24 24)⟩⟩,⟨⟨(R Z323 u39 39),(R (R Z4123 u14 14) u78 78),(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1382,(R (R Z5156 u14 14) u78 78),Z1382,Z1382⟩,⟨(R u45 Z2304 45),(R Z5787 u60 60),(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨Z3035,Z6949,Z3035,Z3035⟩⟩,⟨⟨(R Z537 u12 12),Z4430,(R Z537 u12 12),(R Z537 u12 12)⟩,⟨(R u29 Z1556 29),Z5298,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 Z2496 49),Z6092,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨(R Z3311 u120 120),(R Z7331 u64 64),(R Z3311 u120 120),(R Z3311 u120 120)⟩⟩,⟨⟨(R Z932 u84 84),Z4829,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u103 (R u99 Z1808 99) 103),Z5434,(R u103 (R u99 Z1808 99) 103),(R u103 (R u99 Z1808 99) 103)⟩,⟨(R Z2654 u60 60),Z6430,(R Z2654 u60 60),(R Z2654 u60 60)⟩,⟨Z3510,Z7624,Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3799,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R u88 Z1230 88),(R (R Z5103 u14 14) u78 78),(R u88 Z1230 88),(R u88 Z1230 88)⟩,⟨Z2149,Z5646,Z2149,Z2149⟩,⟨Z2963,(R Z6771 u104 104),Z2963,Z2963⟩⟩,⟨⟨Z360,(R (R Z4151 u14 14) u78 78),Z360,Z360⟩,⟨Z1414,(R (R (R Z5180 u14 14) u60 60) u78 78),Z1414,Z1414⟩,⟨(R u109 Z2324 109),Z5845,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R Z3099 u108 108),(R Z7017 u108 108),(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨(R u80 (R u76 Z596 76) 80),Z4567,(R u80 (R u76 Z596 76) 80),(R u80 (R u76 Z596 76) 80)⟩,⟨(R u93 Z1595 93),(R (R Z5337 u60 60) u84 84),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨Z2522,(R Z6192 u92 92),Z2522,Z2522⟩,⟨Z3333,Z7495,Z3333,Z3333⟩⟩,⟨⟨Z988,Z4867,Z988,Z988⟩,⟨(R u99 Z1847 99),Z5472,(R u99 Z1847 99),(R u99 Z1847 99)⟩,⟨Z2731,(R Z6524 u92 92),Z2731,Z2731⟩,⟨Z3585,(R (R Z7708 u92 92) u104 104),Z3585,Z3585⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34366 ok34366)
