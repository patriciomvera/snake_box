import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1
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
private def s35469 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3440973) (lf 135253218738246) (lf 57349)) (node (lf 8412526040113556504708) (lf 8264952078723155656732) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12819292335) (lf 1130531058946473992) (lf 12819292335) (lf 12819292335)) (node (lf 7315693605) (lf 138004682096728) (lf 7315693605) (lf 7315693605))) (node (node (lf 9740061028098481635332) (lf 3187075) (lf 9002803832771928522790) (lf 9740061028098481635332)) (node (lf 130304812916909) (lf 1008918473160097832) (lf 130304812916909) (lf 130304812916909)) (node (lf 57730333745221) (lf 10403086356) (lf 57730333745221) (lf 57730333745221)) (node (lf 909415) (lf 9002749773083725561864) (lf 909415) (lf 909415))) (node (node (lf 1204243) (lf 954870334929666092) (lf 9002902921859335503928) (lf 1204243)) (node (lf 31339638464533) (lf 7896107279136445759534) (lf 31339638464533) (lf 31339638464533)) (node (lf 16309215443) (lf 1007704) (lf 16309215443) (lf 16309215443)) (node (lf 17249001657) (lf 91268994875406) (lf 17249001657) (lf 17249001657))) (node (node (lf 31337759301641) (lf 1008889885857480728) (lf 31337759301641) (lf 31337759301641)) (node (lf 11511025036863824265240) (lf 109964048269376) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 2056413) (lf 891809493645049904) (lf 2056413) (lf 2056413)) (node (lf 3391773) (lf 9076590800270807924758) (lf 3391773) (lf 3391773)))) (node (node (node (lf 7158066364012550996100) (lf 3490135) (lf 135255903092846) (lf 7158066364012550996100)) (node (lf 22542605918217) (lf 112160655638556) (lf 22542605918217) (lf 22542605918217)) (node (lf 1153027620231151792) (lf 738675560435449868) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 7986815079) (lf 1130537662727225452) (lf 7986815079) (lf 7986815079))) (node (node (lf 9597722763) (lf 900827138058944536) (lf 8707908129171172032550) (lf 9597722763)) (node (lf 91277957943850287122169894) (lf 7527082324569524437036) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 630859) (lf 1044920335634071572) (lf 630859) (lf 630859)) (node (lf 7315726385) (lf 8560081958509419560968) (lf 7315726385) (lf 7315726385))) (node (node (lf 99516071190675) (lf 12080021539) (lf 1062957271447437380) (lf 99516071190675)) (node (lf 103915996881045) (lf 7527091336166825705524) (lf 103915996881045) (lf 103915996881045)) (node (lf 1098999269653364932) (lf 1130494776941264932) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 2056435) (lf 1062927584633487374) (lf 2056435) (lf 2056435))) (node (node (lf 101165338640532) (lf 8264952076524132401176) (lf 101165338640532) (lf 101165338640532)) (node (lf 1007679) (lf 9371864833728054919240) (lf 1007679) (lf 1007679)) (node (lf 6241820749) (lf 891813891691561016) (lf 6241820749) (lf 6241820749)) (node (lf 3162407) (lf 101166076067876) (lf 3162407) (lf 3162407)))) (node (node (node (lf 10000375941) (lf 3440993) (lf 8560081973902582349860) (lf 10000375941)) (node (lf 57727649128457) (lf 963864884028997672) (lf 57727649128457) (lf 57727649128457)) (node (lf 97926681115941660810297348) (lf 1130534357749841932) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16577781959) (lf 6124958618387998687240) (lf 16577781959) (lf 16577781959))) (node (node (lf 112711552835723) (lf 900805692213452828) (lf 8560172052492199690288) (lf 112711552835723)) (node (lf 8781505959783715618958) (lf 105564659515436) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 13758980293) (lf 792718756635082774) (lf 13758980293) (lf 13758980293)) (node (lf 1675403389523623988) (lf 1153030365385375752) (lf 1675403389523623988) (lf 1675403389523623988))) (node (node (lf 7822122132367603810436) (lf 1144019866924638272) (lf 1153049061244076102) (lf 7822122132367603810436)) (node (lf 65424633159703) (lf 112162266251316) (lf 65424633159703) (lf 65424633159703)) (node (lf 135804116164807) (lf 1098968479434702884) (lf 135804116164807) (lf 135804116164807)) (node (lf 141304358772929) (lf 130851816718356) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 990895282651873428) (lf 7896125281440327368728) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 1400987) (lf 139652204838996) (lf 1400987) (lf 1400987)) (node (lf 23623114844) (lf 107762542116932) (lf 23623114844) (lf 23623114844)) (node (lf 3424565) (lf 17181229094) (lf 3424565) (lf 3424565)))) (node (node (node (lf 4764917767) (lf 3375473) (lf 1062939679261392932) (lf 4764917767)) (node (lf 26941055082509) (lf 1008905279020367912) (lf 26941055082509) (lf 26941055082509)) (node (lf 6912811079) (lf 882790748645785614) (lf 6912811079) (lf 6912811079)) (node (lf 16040943787) (lf 9127526408) (lf 16040943787) (lf 16040943787))) (node (node (lf 122887) (lf 100059182333987) (lf 8707908134668730171440) (lf 122887)) (node (lf 1466419) (lf 139649520484396) (lf 1466419) (lf 1466419)) (node (lf 183625824419854) (lf 1130538756467507222) (lf 183625824419854) (lf 183625824419854)) (node (lf 17114783987) (lf 130851279847436) (lf 17114783987) (lf 17114783987))) (node (node (lf 118207768879251) (lf 14362894422) (lf 118207768879251) (lf 118207768879251)) (node (lf 9076653869361651925158) (lf 109963377180726) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 53332287332425) (lf 1044926383417786406) (lf 53332287332425) (lf 53332287332425)) (node (lf 3178761) (lf 10067050518) (lf 3178761) (lf 3178761))) (node (node (lf 1351717) (lf 918820090991149084) (lf 1351717) (lf 1351717)) (node (lf 12684992669) (lf 16845438984) (lf 12684992669) (lf 12684992669)) (node (lf 1876131) (lf 1130531063107223622) (lf 1876131) (lf 1876131)) (node (lf 3506497) (lf 134152767569976) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3359055) (lf 15972810840) (lf 77978150488493595035746308)) (node (lf 88859811084653856798556166) (lf 100066027552796) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1581121) (lf 1130534357481406472) (lf 1581121) (lf 1581121)) (node (lf 15906709733) (lf 138005219033176) (lf 15906709733) (lf 15906709733))) (node (node (lf 9740205152083657170950) (lf 3383707) (lf 7305739406784581795878) (lf 9740205152083657170950)) (node (lf 8707709976289488486564) (lf 14362001448) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 13490512069) (lf 747682760227078164) (lf 13490512069) (lf 13490512069)) (node (lf 8523735147) (lf 7231871349203642138632) (lf 8523735147) (lf 8523735147))) (node (node (lf 12013707411) (lf 13087637548) (lf 1098979471933505592) (lf 12013707411)) (node (lf 93089501971846011145191444) (lf 8265060175009817395246) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 48933972369477) (lf 15838961772) (lf 48933972369477) (lf 48933972369477)) (node (lf 16443580601) (lf 9530179598) (lf 16443580601) (lf 16443580601))) (node (node (lf 48929945329673) (lf 7084324427007554584600) (lf 48929945329673) (lf 48929945329673)) (node (lf 12416639157) (lf 9371864829330008408128) (lf 12416639157) (lf 12416639157)) (node (lf 2056415) (lf 1044931880975925296) (lf 2056415) (lf 2056415)) (node (lf 3359007) (lf 8560117995003019984918) (lf 3359007) (lf 3359007)))) (node (node (node (lf 2483101701) (lf 3277145) (lf 17181884534) (lf 2483101701)) (node (lf 57727649128487) (lf 116558702215196) (lf 57727649128487) (lf 57727649128487)) (node (lf 581699) (lf 1130500272888872972) (lf 581699) (lf 581699)) (node (lf 7449927751) (lf 1130538762373087342) (lf 7449927751) (lf 7449927751))) (node (node (lf 7453250302387237781643) (lf 10201096216) (lf 1153051258119880742) (lf 7453250302387237781643)) (node (lf 97318524510375) (lf 98967589650476) (lf 97318524510375) (lf 97318524510375)) (node (lf 13758980235) (lf 1130534358286712852) (lf 13758980235) (lf 13758980235)) (node (lf 202317522337840) (lf 7231952413996934955016) (lf 202317522337840) (lf 202317522337840))) (node (node (lf 117110136283283) (lf 900819985864613942) (lf 8707908145663846449220) (lf 117110136283283)) (node (lf 9002857885867424759972) (lf 9371765743541136310324) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 9003002017000365523092) (lf 1130504672546062372) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1720444884832141374) (lf 82473304375316) (lf 1720444884832141374) (lf 1720444884832141374))) (node (node (lf 1286299) (lf 7822239225953552613400) (lf 1286299) (lf 1286299)) (node (lf 1564861) (lf 117661166649416) (lf 1564861) (lf 1564861)) (node (lf 15101305037) (lf 1044936279022436408) (lf 15101305037) (lf 15101305037)) (node (lf 3457321) (lf 129753378816036) (lf 3457321) (lf 3457321)))) (node (node (node (lf 13221666949) (lf 3539297) (lf 828752497295687716) (lf 13221666949)) (node (lf 1400875) (lf 810743593928343592) (lf 1400875) (lf 1400875)) (node (lf 125908377215173) (lf 140747891376140) (lf 125908377215173) (lf 125908377215173)) (node (lf 1908841) (lf 666607517547266056) (lf 1908841) (lf 1908841))) (node (node (lf 11611119757) (lf 963877533110681628) (lf 891809489148756016) (lf 11611119757)) (node (lf 3288719405) (lf 109962706092076) (lf 3288719405) (lf 3288719405)) (node (lf 14832738501) (lf 1130511268676403222) (lf 14832738501) (lf 14832738501)) (node (lf 16443547829) (lf 140746615881736) (lf 16443547829) (lf 16443547829))) (node (node (lf 7822230220957885309060) (lf 13423370312) (lf 1062977062656868440) (lf 7822230220957885309060)) (node (lf 101717107957911) (lf 117659824472116) (lf 101717107957911) (lf 101717107957911)) (node (lf 1108007568553951430) (lf 140748495478820) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 3187075) (lf 6789194534027151147028) (lf 3187075) (lf 3187075))) (node (node (lf 19193315342) (lf 116558433779736) (lf 19193315342) (lf 19193315342)) (node (lf 1548349) (lf 90170356359204) (lf 1548349) (lf 1548349)) (node (lf 140752589668572) (lf 1062957274601717828) (lf 140752589668572) (lf 140752589668572)) (node (lf 3277113) (lf 11811881008) (lf 3277113) (lf 3277113)))) (node (node (node (lf 11208302727) (lf 3178869) (lf 1153049058962374692) (lf 11208302727)) (node (lf 90673421238059478307651620) (lf 1008906378532012072) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1035945575462789314) (lf 85221681332238) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 7315693645) (lf 134149546344456) (lf 7315693645) (lf 7315693645))) (node (node (lf 95667109314694) (lf 109964249595944) (lf 9003074054247129382960) (lf 95667109314694)) (node (lf 92487031301390908245950482) (lf 7896026214343152943150) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1843405) (lf 11141341222) (lf 1843405) (lf 1843405)) (node (lf 17114783927) (lf 8560081960708442816524) (lf 17114783927) (lf 17114783927))) (node (node (lf 118209782145171) (lf 15033172035) (lf 118209782145171) (lf 118209782145171)) (node (lf 9076653868811560468630) (lf 9371864823832450269238) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 12691792317210438565960) (lf 1071947981182058534) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 3326217) (lf 135249997512726) (lf 3326217) (lf 3326217))) (node (node (lf 55528894341157) (lf 6420241642551826022428) (lf 55528894341157) (lf 55528894341157)) (node (lf 4362592303) (lf 1130494775062216712) (lf 4362592303) (lf 4362592303)) (node (lf 1892515) (lf 1130534361642156102) (lf 1892515) (lf 1892515)) (node (lf 3195205) (lf 13154058308) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 1597573) (lf 3490127) (lf 130857453863016) (lf 1597573)) (node (lf 127005875364007) (lf 8265006121918684200988) (lf 127005875364007) (lf 127005875364007)) (node (lf 1441187619047702576) (lf 1130538755527983112) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 16443613413) (lf 1071984265065775208) (lf 16443613413) (lf 16443613413))) (node (node (lf 110511187370119) (lf 3506559) (lf 8781478932684030279718) (lf 110511187370119)) (node (lf 8707709976289488437388) (lf 17046683688) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 13490512009) (lf 828747553519894548) (lf 13490512009) (lf 13490512009)) (node (lf 139654017663206) (lf 8707610875103090622472) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 1220629) (lf 900815587818102830) (lf 8781713129760258621496) (lf 1220629)) (node (lf 99517816152213) (lf 116559910174766) (lf 99517816152213) (lf 99517816152213)) (node (lf 64327403610133) (lf 16375832692) (lf 64327403610133) (lf 64327403610133)) (node (lf 140753999134904) (lf 135249460641806) (lf 140753999134904) (lf 140753999134904))) (node (node (lf 10330573028832560988168) (lf 9371720692151699734552) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 106115288703129) (lf 8265105220901695832128) (lf 106115288703129) (lf 106115288703129)) (node (lf 1728667) (lf 1071953478740197424) (lf 1728667) (lf 1728667)) (node (lf 3490079) (lf 891795195497594902) (lf 3490079) (lf 3490079)))) (node (node (node (lf 4630618117) (lf 3391835) (lf 8560036937906308562980) (lf 4630618117)) (node (lf 31339370061861) (lf 139648446742556) (lf 31339370061861) (lf 31339370061861)) (node (lf 1630403) (lf 1130512367516958732) (lf 1630403) (lf 1630403)) (node (lf 6912794663) (lf 1130538762775740532) (lf 6912794663) (lf 6912794663))) (node (node (lf 42334217805837) (lf 89620666974236) (lf 8560118009296671146032) (lf 42334217805837)) (node (lf 131403384971431) (lf 8264961094718503436332) (lf 131403384971431) (lf 131403384971431)) (node (lf 42336231399437) (lf 1130538756333289492) (lf 42336231399437) (lf 42336231399437)) (node (lf 16443662515) (lf 8707691939896383438856) (lf 16443662515) (lf 16443662515))) (node (node (lf 99516071190661) (lf 12214255651) (lf 1153051260133146692) (lf 99516071190661)) (node (lf 9002857885867424645268) (lf 8265006135112823734324) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 48934106488855) (lf 1130512369127571492) (lf 48934106488855) (lf 48934106488855)) (node (lf 140203773386943) (lf 675621313871790100) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 1279055281468375052) (lf 9371765728147973521432) (lf 1279055281468375052) (lf 1279055281468375052)) (node (lf 2056381) (lf 116561923440716) (lf 2056381) (lf 2056381)) (node (lf 14832738461) (lf 1130534360702631992) (lf 14832738461) (lf 14832738461)) (node (lf 3457325) (lf 96768163708966) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1006706695) (lf 3309923) (lf 1153022670682914852) (lf 1006706695)) (node (lf 11745468587) (lf 954858784151683112) (lf 11745468587) (lf 11745468587)) (node (lf 125908377182341) (lf 738675560569667598) (lf 125908377182341) (lf 125908377182341)) (node (lf 15638241481) (lf 675614716802023432) (lf 15638241481) (lf 15638241481))) (node (node (lf 112710479093893) (lf 1144000075715338268) (lf 9076689893756261417008) (lf 112710479093893)) (node (lf 3288703017) (lf 7896161321232462676012) (lf 3288703017) (lf 3288703017)) (node (lf 130306960629957) (lf 1044920335768289302) (lf 130306960629957) (lf 130306960629957)) (node (lf 2023543) (lf 8781713103371979554824) (lf 2023543) (lf 2023543))) (node (node (lf 3691192343) (lf 13690830915) (lf 1099008059235991640) (lf 3691192343)) (node (lf 135802505339063) (lf 139650057355316) (lf 135802505339063) (lf 135802505339063)) (node (lf 1108007568553853078) (lf 828753601303609382) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 3285391) (lf 1062930883168370708) (lf 3285391) (lf 3285391))) (node (node (lf 303139) (lf 9371954879332323426328) (lf 303139) (lf 303139)) (node (lf 4094074925) (lf 1130480481410842632) (lf 4094074925) (lf 4094074925)) (node (lf 942183) (lf 1098986071620747332) (lf 942183) (lf 942183)) (node (lf 3473723) (lf 135251742343216) (lf 3473723) (lf 3473723)))) (node (node (node (lf 13355835527) (lf 3309941) (lf 1153056755543883812) (lf 13355835527)) (node (lf 97318390292645) (lf 1008911876090232872) (lf 97318390292645) (lf 97318390292645)) (node (lf 1035945575395639430) (lf 1062934733740933134) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 130307497500845) (lf 6493992579054663139336) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 11879440521) (lf 1335336) (lf 1153056756349190192) (lf 11879440521)) (node (lf 12282388627) (lf 7527136368864564609070) (lf 12282388627) (lf 12282388627)) (node (lf 5839167571) (lf 12349300792) (lf 5839167571) (lf 5839167571)) (node (lf 140204310421719) (lf 8707745985290935238668) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 963870386017198226) (lf 7084252369413516525592) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 31339772813337) (lf 117659958689846) (lf 31339772813337) (lf 31339772813337)) (node (lf 12691792317210304249880) (lf 1107976778201088038) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 3522835) (lf 738672808166719510) (lf 3522835) (lf 3522835))) (node (node (lf 88255274414894044026257412) (lf 7527046286976412385308) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 516151) (lf 1130504670667014152) (lf 516151) (lf 516151)) (node (lf 8929278100447367282850) (lf 1107994368239648838) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3342661) (lf 134153572876356) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 1597575) (lf 3359063) (lf 130857722298476) (lf 1597575)) (node (lf 1035927981061849222) (lf 109961632350236) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 141300197695665) (lf 698139315498287116) (lf 141300197695665) (lf 141300197695665)) (node (lf 16443547813) (lf 1130538761970434152) (lf 16443547813) (lf 16443547813))) (node (node (lf 13490135177) (lf 878296495538143256) (lf 1044926379995103270) (lf 13490135177)) (node (lf 61026184060943) (lf 9371729710346070769708) (lf 61026184060943) (lf 61026184060943)) (node (lf 128106595131529) (lf 891797948303196180) (lf 128106595131529) (lf 128106595131529)) (node (lf 139654017630382) (lf 6789194527430081380360) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 29139004465157) (lf 1144021519413788718) (lf 891820484265033796) (lf 29139004465157)) (node (lf 103916265447573) (lf 123156980039726) (lf 103916265447573) (lf 103916265447573)) (node (lf 117112149942421) (lf 16846340214) (lf 117112149942421) (lf 117112149942421)) (node (lf 1040507) (lf 7231916388498450808846) (lf 1040507) (lf 1040507))) (node (node (lf 101715094462601) (lf 95667712540696) (lf 101715094462601) (lf 101715094462601)) (node (lf 864792845495992472) (lf 9371954901322555981888) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 1810525) (lf 140749300785200) (lf 1810525) (lf 1810525)) (node (lf 3227941) (lf 140747555405846) (lf 3227941) (lf 3227941)))) (node (node (node (lf 9463472261) (lf 3539291) (lf 6789194542823244169252) (lf 9463472261)) (node (lf 57728185999397) (lf 864785690750451752) (lf 57728185999397) (lf 57728185999397)) (node (lf 46734412161093) (lf 1130531059214909452) (lf 46734412161093) (lf 46734412161093)) (node (lf 15638257831) (lf 76974940848136) (lf 15638257831) (lf 15638257831))) (node (node (lf 11610988683) (lf 878297595318222876) (lf 9076626843361478115376) (lf 11610988683)) (node (lf 7010555477762724118670) (lf 7527136367765052981292) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 12249052438445024641036) (lf 16845553686) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 1675403390463279188) (lf 8781532959386884407304) (lf 1675403390463279188) (lf 1675403390463279188))) (node (node (lf 117108525670533) (lf 954868679756505152) (lf 1071965570348023878) (lf 117108525670533)) (node (lf 31339772698647) (lf 7896107282434980642868) (lf 31339772698647) (lf 31339772698647)) (node (lf 12618104419557713788998) (lf 1062939682415673380) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 9445881521099197104318) (lf 108861583835156) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 103914386137229) (lf 9371810764144247308312) (lf 103914386137229) (lf 103914386137229)) (node (lf 2056383) (lf 8265105231896812109908) (lf 2056383) (lf 2056383)) (node (lf 1843297) (lf 140749837656120) (lf 1843297) (lf 1843297)) (node (lf 3506479) (lf 127554489745446) (lf 3506479) (lf 3506479)))) (node (node (node (lf 1543626759) (lf 3309929) (lf 8707755005684329529380) (lf 1543626759)) (node (lf 15772016811) (lf 819754091852234792) (lf 15772016811) (lf 15772016811)) (node (lf 8412670170696942895236) (lf 792718756098211854) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16040960235) (lf 96766150443016) (lf 16040960235) (lf 16040960235))) (node (node (lf 1171471) (lf 107213926793256) (lf 1071953475720118320) (lf 1171471)) (node (lf 11879702701) (lf 117659287601196) (lf 11879702701) (lf 11879702701)) (node (lf 5033746447) (lf 1130534358420930582) (lf 5033746447) (lf 5033746447)) (node (lf 13798732086116386390070) (lf 90169349013516) (lf 13798732086116386390070) (lf 13798732086116386390070))) (node (node (lf 5838659603) (lf 963886881576763476) (lf 1153051262549065832) (lf 5838659603)) (node (lf 100617327796375) (lf 8265006136212335362102) (lf 100617327796375) (lf 100617327796375)) (node (lf 48934106603545) (lf 891803996086911014) (lf 48934106603545) (lf 48934106603545)) (node (lf 3350935) (lf 96767089967126) (lf 3350935) (lf 3350935))) (node (node (lf 1351843) (lf 810733698323644444) (lf 1351843) (lf 1351843)) (node (lf 12953559213) (lf 1130484879457419272) (lf 12953559213) (lf 12953559213)) (node (lf 1892581) (lf 140750642962500) (lf 1892581) (lf 1892581)) (node (lf 3375425) (lf 12348751928) (lf 3375425) (lf 3375425)))) (node (node (node (lf 7305658333200028598407) (lf 3277175) (lf 792724799788285990) (lf 7305658333200028598407)) (node (lf 103915728511141) (lf 954873077803057192) (lf 103915728511141) (lf 103915728511141)) (node (lf 40136939708425) (lf 1107970730014720014) (lf 40136939708425) (lf 40136939708425)) (node (lf 130307833036972) (lf 738665111585325064) (lf 130307833036972) (lf 130307833036972))) (node (node (lf 1155209) (lf 878297596391964716) (lf 9002893914660080746552) (lf 1155209)) (node (lf 31339638579237) (lf 105564793733166) (lf 31339638579237) (lf 31339638579237)) (node (lf 5839151123) (lf 16845930564) (lf 5839151123) (lf 5839151123)) (node (lf 17249001717) (lf 8781713105571002810380) (lf 17249001717) (lf 17249001717))) (node (node (lf 1253401) (lf 783709901133512728) (lf 1253401) (lf 1253401)) (node (lf 35737953542185) (lf 139650191573046) (lf 35737953542185) (lf 35737953542185)) (node (lf 1558312547454173258) (lf 828759098861748272) (lf 1558312547454173258) (lf 1558312547454173258)) (node (lf 3326231) (lf 6789194535126662774806) (lf 3326231) (lf 3326231))) (node (node (lf 810742502000967812) (lf 9371729701549977747484) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 1040447) (lf 1130512367248523272) (lf 1040447) (lf 1040447)) (node (lf 7047258181) (lf 127553751547992) (lf 7047258181) (lf 7047258181)) (node (lf 3293511) (lf 127556637229126) (lf 3293511) (lf 3293511)))))) (node (node (node (node (node (lf 90119) (lf 3457357) (lf 17181491270) (lf 90119)) (node (lf 1368103) (lf 98966515908636) (lf 1368103) (lf 1368103)) (node (lf 17114325175) (lf 1062934733338279944) (lf 17114325175) (lf 17114325175)) (node (lf 7852564549) (lf 134150821412952) (lf 7852564549) (lf 7852564549))) (node (node (lf 9740205143286557491204) (lf 3219847) (lf 9076590809066900946982) (lf 9740205143286557491204)) (node (lf 130304812884133) (lf 13690830888) (lf 130304812884133) (lf 130304812884133)) (node (lf 48933166948361) (lf 16845537300) (lf 48933166948361) (lf 48933166948361)) (node (lf 1040495) (lf 1153011673687425032) (lf 1040495) (lf 1040495))) (node (node (lf 1543675923) (lf 963864884028997667) (lf 1153030368606601272) (lf 1543675923)) (node (lf 64325255864357) (lf 109962840309806) (lf 64325255864357) (lf 64325255864357)) (node (lf 14430134419) (lf 2056280) (lf 14430134419) (lf 14430134419)) (node (lf 16577798329) (lf 96766553096206) (lf 16577798329) (lf 16577798329))) (node (node (lf 48929945346057) (lf 10200875032) (lf 48929945346057) (lf 48929945346057)) (node (lf 11511056563710483300376) (lf 7896125303430559924288) (lf 11511056563710483300376) (lf 11511056563710483300376)) (node (lf 1810587) (lf 1130512369932877872) (lf 1810587) (lf 1810587)) (node (lf 3440925) (lf 1153018271696814102) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1089541) (lf 3539287) (lf 17181818990) (lf 1089541)) (node (lf 57727112241189) (lf 9371864809538799108124) (lf 57727112241189) (lf 57727112241189)) (node (lf 1153027620231119024) (lf 1130493675819008012) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 7047274567) (lf 1099009161364930670) (lf 7047274567) (lf 7047274567))) (node (node (lf 11476770955) (lf 918841536568459288) (lf 8781695105466144456742) (lf 11476770955)) (node (lf 91277957880799342247591950) (lf 7822230229749414133804) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 876619) (lf 1130531059751780372) (lf 876619) (lf 876619)) (node (lf 202317522370664) (lf 8707655911099364409352) (lf 202317522370664) (lf 202317522370664))) (node (node (lf 117108257235091) (lf 12080144436) (lf 1071964470836396100) (lf 117108257235091)) (node (lf 134702859460757) (lf 7896026217641687826484) (lf 134702859460757) (lf 134702859460757)) (node (lf 990909030104334484) (lf 792723704772952100) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 2056427) (lf 140747018534926) (lf 2056427) (lf 2056427))) (node (node (lf 828746454143238280) (lf 98966247473176) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 417835) (lf 7896161336625625464904) (lf 417835) (lf 417835)) (node (lf 6241820701) (lf 1130512370469748792) (lf 6241820701) (lf 6241820701)) (node (lf 3211559) (lf 107763145932836) (lf 3211559) (lf 3211559)))) (node (node (node (lf 11074117765) (lf 3473761) (lf 8707655926492527198244) (lf 11074117765)) (node (lf 57728185999369) (lf 1008900880973791272) (lf 57728185999369) (lf 57728185999369)) (node (lf 97926681115943859833552900) (lf 1098963530625744908) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16577781927) (lf 6493893499862860808200) (lf 16577781927) (lf 16577781927))) (node (node (lf 10537246853) (lf 954870333855924252) (lf 8707746005082144538672) (lf 10537246853)) (node (lf 8781505959233624260750) (lf 7527172396562072010796) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 13758980237) (lf 1130500273559961622) (lf 13758980237) (lf 13758980237)) (node (lf 16443662549) (lf 1044909887320686600) (lf 16443662549) (lf 16443662549))) (node (node (lf 7822230220957885309074) (lf 1144021520621748288) (lf 8781713137456840015942) (lf 7822230220957885309074)) (node (lf 93694038668630720082395158) (lf 8265096207105371308084) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 118211661586583) (lf 1130537657895387172) (lf 118211661586583) (lf 118211661586583)) (node (lf 17248821441) (lf 134150351650836) (lf 17248821441) (lf 17248821441))) (node (node (lf 990895282651873420) (lf 112160387203096) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 2056363) (lf 123159664394326) (lf 2056363) (lf 2056363)) (node (lf 23623114840) (lf 138001863344196) (lf 23623114840) (lf 23623114840)) (node (lf 3424567) (lf 101166881374256) (lf 3424567) (lf 3424567)))) (node (node (node (lf 4765048839) (lf 3457393) (lf 1107975676206186532) (lf 4765048839)) (node (lf 59926672416805) (lf 12080021544) (lf 59926672416805) (lf 59926672416805)) (node (lf 6912925767) (lf 1130511268139532302) (lf 6912925767) (lf 6912925767)) (node (lf 9224444023324234301610) (lf 127552476479496) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 385039) (lf 107214597963816) (lf 8781695110963702595632) (lf 385039)) (node (lf 3691421747) (lf 8264952088618760306734) (lf 3691421747) (lf 3691421747)) (node (lf 183625824387086) (lf 140747891458070) (lf 183625824387086) (lf 183625824387086)) (node (lf 16577880279) (lf 135249326424076) (lf 16577880279) (lf 16577880279))) (node (node (lf 100615582834823) (lf 1144031961552699427) (lf 100615582834823) (lf 100615582834823)) (node (lf 9076653869361651925142) (lf 9371846809433940754486) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 53332287332377) (lf 1130531060959739942) (lf 53332287332377) (lf 53332287332377)) (node (lf 3211529) (lf 127553416003606) (lf 3211529) (lf 3211529))) (node (node (lf 29140078370853) (lf 954848888546983964) (lf 29140078370853) (lf 29140078370853)) (node (lf 864795044384964764) (lf 738675560167014408) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 1925351) (lf 1062958374113345606) (lf 1925351) (lf 1925351)) (node (lf 3522881) (lf 135252279214136) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 1106053) (lf 3408207) (lf 16509747288) (lf 1106053)) (node (lf 88859811120682653817520134) (lf 9371765730346996776988) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 11806208975238779568176) (lf 1098963530357309448) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 16443580645) (lf 17181139032) (lf 16443580645) (lf 16443580645))) (node (node (lf 9740205152083657170948) (lf 3408255) (lf 828753596807315494) (lf 9740205152083657170948)) (node (lf 8707655931444491223180) (lf 1144031961552699432) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 128106595147973) (lf 1130494775867523092) (lf 128106595147973) (lf 128106595147973)) (node (lf 8523735087) (lf 7305658325498614562824) (lf 8523735087) (lf 8523735087))) (node (node (lf 14161191059) (lf 1144021519279570988) (lf 140749837107256) (lf 14161191059)) (node (lf 93091568025198314593337380) (lf 112161863598126) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 48933972369429) (lf 15838699628) (lf 48933972369429) (lf 48933972369429)) (node (lf 17248886969) (lf 127552879132686) (lf 17248886969) (lf 17248886969))) (node (node (lf 48932092846101) (lf 7895981166252251250712) (lf 48932092846101) (lf 48932092846101)) (node (lf 106115288719513) (lf 7896161332227578953792) (lf 106115288719513) (lf 106115288719513)) (node (lf 1826971) (lf 1130531061630828592) (lf 1826971) (lf 1826971)) (node (lf 3408159) (lf 8781478923887937257494) (lf 3408159) (lf 3408159)))) (node (node (node (lf 4630585349) (lf 3293529) (lf 6494001601647080685604) (lf 4630585349)) (node (lf 31338833174537) (lf 117658213859356) (lf 31338833174537) (lf 31338833174537)) (node (lf 614467) (lf 882790748511567884) (lf 614467) (lf 614467)) (node (lf 7449927719) (lf 140753461534830) (lf 7449927719) (lf 7449927719))) (node (node (lf 1155085) (lf 13087473688) (lf 7231952435987167510576) (lf 1155085)) (node (lf 105015240155303) (lf 9371756731943835041836) (lf 105015240155303) (lf 105015240155303)) (node (lf 15772246155) (lf 1098963531162615828) (lf 15772246155) (lf 15772246155)) (node (lf 7986913395) (lf 7305739390291907379208) (lf 7986913395) (lf 7986913395))) (node (node (lf 86321931657349) (lf 954870335600754742) (lf 8781695121958818873412) (lf 86321931657349)) (node (lf 9002857885867424759956) (lf 7379562419573154644020) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1098999269653250196) (lf 882795697320525860) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 1720444884832075838) (lf 6124994653782087483412) (lf 1720444884832075838) (lf 1720444884832075838))) (node (node (lf 1269907) (lf 7896026202248525037592) (lf 1269907) (lf 1269907)) (node (lf 1548467) (lf 123158724870216) (lf 1548467) (lf 1548467)) (node (lf 15101304989) (lf 1130531062167699512) (lf 15101304989) (lf 15101304989)) (node (lf 3244331) (lf 130852890460196) (lf 3244331) (lf 3244331)))) (node (node (node (lf 13221798021) (lf 3162467) (lf 8560118002699601379364) (lf 13221798021)) (node (lf 3154485291) (lf 864786790262095912) (lf 3154485291) (lf 3154485291)) (node (lf 117111478853765) (lf 698139315632504846) (lf 117111478853765) (lf 117111478853765)) (node (lf 7047028777) (lf 1153002877594271752) (lf 7047028777) (lf 7047028777))) (node (node (lf 13758603405) (lf 1008892084880957468) (lf 8560181059691454447664) (lf 13758603405)) (node (lf 3288719401) (lf 7822338316140471222316) (lf 3288719401) (lf 3288719401)) (node (lf 15906480325) (lf 891797948437413910) (lf 15906480325) (lf 15906480325)) (node (lf 16443416757) (lf 8707908112678497615880) (lf 16443416757) (lf 16443416757))) (node (node (lf 1237015) (lf 1144024264971190339) (lf 1071984262045827160) (lf 1237015)) (node (lf 135802102669491) (lf 9371909858729212428340) (lf 135802102669491) (lf 135802102669491)) (node (lf 999917328870719638) (lf 792724804284579878) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 3195139) (lf 1153022669609173012) (lf 3195139) (lf 3195139))) (node (node (lf 19193643030) (lf 8265105198911463276568) (lf 19193643030) (lf 19193643030)) (node (lf 4362575925) (lf 107762542403652) (lf 4362575925) (lf 4362575925)) (node (lf 843877) (lf 1130533261996294212) (lf 843877) (lf 843877)) (node (lf 3309881) (lf 127555160834096) (lf 3309881) (lf 3309881)))) (node (node (node (lf 13355786375) (lf 3195253) (lf 9003074047650059616292) (lf 13355786375)) (node (lf 90673421184014633310388236) (lf 12214255656) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 963880284776317062) (lf 137998239465486) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 7315497005) (lf 135249057988616) (lf 7315497005) (lf 7315497005))) (node (node (lf 9597722761) (lf 112161125400616) (lf 1153051258790969392) (lf 9597722761)) (node (lf 12282405043) (lf 100067235512366) (lf 12282405043) (lf 12282405043)) (node (lf 1843401) (lf 16845684774) (lf 1843401) (lf 1843401)) (node (lf 16577781975) (lf 9002803818478277361676) (lf 16577781975) (lf 16577781975))) (node (node (lf 118209782145159) (lf 15033983072) (lf 118209782145159) (lf 118209782145159)) (node (lf 1515577) (lf 7896161326730020814902) (lf 1515577) (lf 1515577)) (node (lf 12691792317210438565912) (lf 1130534359494672422) (lf 12691792317210438565912) (lf 12691792317210438565912)) (node (lf 3178765) (lf 17181098006) (lf 3178765) (lf 3178765))) (node (node (lf 88253503491431971867082756) (lf 6641602571436743295004) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 532543) (lf 792718755695558664) (lf 532543) (lf 532543)) (node (lf 1990891) (lf 1098987171132375110) (lf 1990891) (lf 1990891)) (node (lf 3227973) (lf 127556503011396) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 1138823) (lf 3539279) (lf 134155988795496) (lf 1138823)) (node (lf 819750800901554310) (lf 105563585773596) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1441187619047669808) (lf 140747891343368) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 15906676933) (lf 1130534363923857512) (lf 15906676933) (lf 15906676933))) (node (node (lf 10268778629) (lf 3539327) (lf 1153022670817132582) (lf 10268778629)) (node (lf 1433647) (lf 7084333445201925619756) (lf 1433647) (lf 1433647)) (node (lf 128106595147913) (lf 1130504671472320532) (lf 128106595147913) (lf 128106595147913)) (node (lf 1144045712696983726) (lf 8781397851398063046664) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 29139004497941) (lf 11677319203) (lf 1153051259327840312) (lf 29139004497941)) (node (lf 134702322573477) (lf 9371900848231422787630) (lf 134702322573477) (lf 134702322573477)) (node (lf 64327135043605) (lf 16846323828) (lf 64327135043605) (lf 64327135043605)) (node (lf 135256306679992) (lf 6125057700878335901710) (lf 135256306679992) (lf 135256306679992))) (node (node (lf 10330573028832560971784) (lf 7379481339386699038744) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 12953526453) (lf 117660629778496) (lf 12953526453) (lf 12953526453)) (node (lf 2056395) (lf 1130534360165761072) (lf 2056395) (lf 2056395)) (node (lf 3522847) (lf 1044917583902081046) (lf 3522847) (lf 3522847)))) (node (node (node (lf 2483200005) (lf 3440987) (lf 8707610890496253411364) (lf 2483200005)) (node (lf 26940786647049) (lf 783720896249823272) (lf 26940786647049) (lf 26940786647049)) (node (lf 1663171) (lf 85221547114508) (lf 1663171) (lf 1663171)) (node (lf 16040927463) (lf 140753864188020) (lf 16040927463) (lf 16040927463))) (node (node (lf 9887652997285959254020) (lf 107212853018652) (lf 8707691961886615994416) (lf 9887652997285959254020)) (node (lf 105015105872015) (lf 100067101294636) (lf 105015105872015) (lf 105015105872015)) (node (lf 51132458639373) (lf 140747891441684) (lf 51132458639373) (lf 51132458639373)) (node (lf 16577880275) (lf 8781478916191355863048) (lf 16577880275) (lf 16577880275))) (node (node (lf 117108257235077) (lf 12214362166) (lf 1153052359644790852) (lf 117108257235077)) (node (lf 1499191) (lf 105565196386356) (lf 1499191) (lf 1499191)) (node (lf 65426915254295) (lf 90170356072484) (lf 65426915254295) (lf 65426915254295)) (node (lf 9445881521099734106334) (lf 1153003977911222292) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 1279072875734867988) (lf 7527136356769936703512) (lf 1279072875734867988) (lf 1279072875734867988)) (node (lf 1564851) (lf 117661435084876) (lf 1564851) (lf 1564851)) (node (lf 15101321431) (lf 1130537659237564472) (lf 15101321431) (lf 15101321431)) (node (lf 3359023) (lf 101166210285606) (lf 3359023) (lf 3359023)))) (node (node (node (lf 1543577607) (lf 3178857) (lf 7305793448880598712356) (lf 1543577607)) (node (lf 11611234443) (lf 1008901980485435432) (lf 11611234443) (lf 11611234443)) (node (lf 8412670172896167502018) (lf 1130493675953225742) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 128108541542600) (lf 1153003977105915912) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 112711552835717) (lf 1144021518205829148) (lf 1153030368069730352) (lf 112711552835717)) (node (lf 4362477613) (lf 116559775957036) (lf 4362477613) (lf 4362477613)) (node (lf 130305886822541) (lf 1130531059885998102) (lf 130305886822541) (lf 130305886822541)) (node (lf 69826975260759) (lf 9003074032256896827400) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 5838675991) (lf 13691805772) (lf 140753326932056) (lf 5838675991)) (node (lf 101717107859607) (lf 7527136373262611120182) (lf 101717107859607) (lf 101717107859607)) (node (lf 9076798001593970114710) (lf 1130504672680280102) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3293443) (lf 8781695095570539806740) (lf 3293443) (lf 3293443))) (node (node (lf 319523) (lf 139648178307096) (lf 319523) (lf 319523)) (node (lf 4094074909) (lf 698136016694919176) (lf 4094074909) (lf 4094074909)) (node (lf 843811) (lf 1130537660042870852) (lf 843811) (lf 843811)) (node (lf 3506491) (lf 17181311024) (lf 3506491) (lf 3506491)))) (node (node (node (lf 11208417415) (lf 3162487) (lf 6789194543922755797030) (lf 11208417415)) (node (lf 97318390292621) (lf 12885426216) (lf 97318390292621) (lf 97318390292621)) (node (lf 1646665) (lf 1071941932995690510) (lf 1646665) (lf 1646665)) (node (lf 130307833233612) (lf 6789140484234552836104) (lf 130307833233612) (lf 130307833233612))) (node (node (lf 1171593) (lf 548904) (lf 7305793459875714990136) (lf 1171593)) (node (lf 16308953267) (lf 7822284274044454305838) (lf 16308953267) (lf 16308953267)) (node (lf 7718215763) (lf 16845832248) (lf 7718215763) (lf 7718215763)) (node (lf 140204310323415) (lf 1062926485121859596) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 7896026202252887867526) (lf 7526974227183351070744) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 35737953558569) (lf 9371909859828724056118) (lf 35737953558569) (lf 35737953558569)) (node (lf 761939) (lf 1130538757541249062) (lf 761939) (lf 761939)) (node (lf 3178773) (lf 9076536757075279380502) (lf 3178773) (lf 3178773))) (node (node (lf 99517413499013) (lf 94568469331996) (lf 99517413499013) (lf 99517413499013)) (node (lf 8523341879) (lf 882790748243132424) (lf 8523341879) (lf 8523341879)) (node (lf 1876069) (lf 1130538759688732742) (lf 1876069) (lf 1876069)) (node (lf 3162439) (lf 135253084520516) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 1204363) (lf 3408215) (lf 134156257230956) (lf 1204363)) (node (lf 8486322024707295297670) (lf 9371846795140289593372) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 869299194305118384) (lf 1130484879725854732) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 15369543845) (lf 140754334580840) (lf 15369543845) (lf 15369543845))) (node (node (lf 900803497552822404) (lf 878300893584719896) (lf 1062940778773020710) (lf 900803497552822404)) (node (lf 25841409253391) (lf 6715425585324827770924) (lf 25841409253391) (lf 25841409253391)) (node (lf 15638012041) (lf 1130512368053829652) (lf 15638012041) (lf 15638012041)) (node (lf 7449976937) (lf 7231916385199915925512) (lf 7449976937) (lf 7449976937))) (node (node (lf 46732801187861) (lf 878301994975412276) (lf 8707755023276515573828) (lf 46732801187861)) (node (lf 101716973625493) (lf 9371954891426951331886) (lf 101716973625493) (lf 101716973625493)) (node (lf 134705007206597) (lf 2097307) (lf 134705007206597) (lf 134705007206597)) (node (lf 1007731) (lf 8560081961807954444302) (lf 1007731) (lf 1007731))) (node (node (lf 101715094446217) (lf 9371729699350954491928) (lf 101715094446217) (lf 101715094446217)) (node (lf 516157) (lf 139650862661696) (lf 516157) (lf 516157)) (node (lf 6510321749) (lf 140754334122032) (lf 6510321749) (lf 6510321749)) (node (lf 3260709) (lf 1153051257046138902) (lf 3260709) (lf 3260709)))) (node (node (node (lf 10000343173) (lf 3318163) (lf 7231916400593078714404) (lf 10000343173)) (node (lf 57727112224777) (lf 900814488306286632) (lf 57727112224777) (lf 57727112224777)) (node (lf 55531042086981) (lf 1062934733606715404) (lf 55531042086981) (lf 55531042086981)) (node (lf 16577847527) (lf 8707493781512778776584) (lf 16577847527) (lf 16577847527))) (node (node (lf 13758472331) (lf 878300893853155356) (lf 1153022671488221232) (lf 13758472331)) (node (lf 8781505959783715651750) (lf 7822284272944942678060) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 12249124496039062568972) (lf 738675561106538518) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 1675403390463279156) (lf 1153029265873731592) (lf 1675403390463279156) (lf 1675403390463279156))) (node (node (lf 117110136348821) (lf 12885426211) (lf 140750776631366) (lf 117110136348821)) (node (lf 65424767508519) (lf 109963242962996) (lf 65424767508519) (lf 65424767508519)) (node (lf 12617969311018801217558) (lf 1130533259848810532) (lf 12617969311018801217558) (lf 12617969311018801217558)) (node (lf 9408965512754617893054) (lf 9932832788) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 121506572181645) (lf 7822320290746845429784) (lf 121506572181645) (lf 121506572181645)) (node (lf 1466539) (lf 117661971955796) (lf 1466539) (lf 1466539)) (node (lf 193520556802136) (lf 140754334187576) (lf 193520556802136) (lf 193520556802136)) (node (lf 3522863) (lf 129753513033766) (lf 3522863) (lf 3522863)))) (node (node (node (lf 2617368583) (lf 3342697) (lf 9076689887159191650340) (lf 2617368583)) (node (lf 15771984011) (lf 900818886352863272) (lf 15771984011) (lf 15771984011)) (node (lf 8412670172895966150788) (lf 1130500273023090702) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15906726091) (lf 101164197019656) (lf 15906726091) (lf 15906726091))) (node (node (lf 3154239499) (lf 95668450738216) (lf 1098975073886994480) (lf 3154239499)) (node (lf 12953460911) (lf 9371909854331165917228) (lf 12953460911) (lf 12953460911)) (node (lf 7449665551) (lf 1098963531296833558) (lf 7449665551) (lf 7449665551)) (node (lf 13798732086116386258998) (lf 96766418878476) (lf 13798732086116386258998) (lf 13798732086116386258998))) (node (node (lf 5838921751) (lf 14227767363) (lf 1153052362060709992) (lf 5838921751)) (node (lf 105015642742935) (lf 105565330604086) (lf 105015642742935) (lf 105015642742935)) (node (lf 53332287348809) (lf 1130512369261789222) (lf 53332287348809) (lf 53332287348809)) (node (lf 3449251) (lf 101165136543766) (lf 3449251) (lf 3449251))) (node (node (lf 1368227) (lf 819740897712603164) (lf 1368227) (lf 1368227)) (node (lf 12953559197) (lf 698140414741495816) (lf 12953559197) (lf 12953559197)) (node (lf 1925349) (lf 108862053744710) (lf 1925349) (lf 1925349)) (node (lf 3408193) (lf 127555697705016) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1122313) (lf 3309943) (lf 8560081975002093977638) (lf 1122313)) (node (lf 97318390243469) (lf 963880277192015912) (lf 97318390243469) (lf 97318390243469)) (node (lf 57730333745223) (lf 1130538755930636302) (lf 57730333745223) (lf 57730333745223)) (node (lf 130307430383788) (lf 8560027915313891016712) (lf 130307430383788) (lf 130307430383788))) (node (node (lf 1450125) (lf 810742494416699427) (lf 1153029269094957112) (lf 1450125)) (node (lf 64325255864371) (lf 9371810776238875213870) (lf 64325255864371) (lf 64325255864371)) (node (lf 14430150867) (lf 13288824902) (lf 14430150867) (lf 14430150867)) (node (lf 16577896681) (lf 9003074034455920082956) (lf 16577896681) (lf 16577896681))) (node (node (lf 13745439023113) (lf 810731499300388888) (lf 13745439023113) (lf 13745439023113)) (node (lf 35737953542169) (lf 7527172407557188288576) (lf 35737953542169) (lf 35737953542169)) (node (lf 1827037) (lf 1130504673351368752) (lf 1827037) (lf 1827037)) (node (lf 3424537) (lf 7305703369191469744150) (lf 3424537) (lf 3424537))) (node (node (lf 1026919682631049378) (lf 7084360458003596869660) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 12953575607) (lf 85221278679048) (lf 12953575607) (lf 12953575607)) (node (lf 7047258149) (lf 138004279394392) (lf 7047258149) (lf 7047258149)) (node (lf 3342663) (lf 129755660517446) (lf 3342663) (lf 3342663)))))) (node (node (node (node (node (lf 155655) (lf 3490125) (lf 15570108504) (lf 155655)) (node (lf 30239724216359) (lf 9371756723147742019612) (lf 30239724216359) (lf 30239724216359)) (node (lf 17114325167) (lf 1130533257969762312) (lf 17114325167) (lf 17114325167)) (node (lf 7852564517) (lf 138005084799064) (lf 7852564517) (lf 7852564517))) (node (node (lf 9740205152082650513412) (lf 3416479) (lf 1153018272770555942) (lf 9740205152082650513412)) (node (lf 130303739076749) (lf 14227767336) (lf 130303739076749) (lf 130303739076749)) (node (lf 57729259970569) (lf 738675560972320788) (lf 57729259970569) (lf 57729259970569)) (node (lf 8523735087) (lf 6494001586253917896712) (lf 8523735087) (lf 8523735087))) (node (node (lf 10109185075051545919507) (lf 11544059948) (lf 1062950674377670712) (lf 10109185075051545919507)) (node (lf 64325255864341) (lf 9371846805035894243374) (lf 64325255864341) (lf 64325255864341)) (node (lf 8929188018558074372242) (lf 15570526312) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 17248985321) (lf 107761669537806) (lf 17248985321) (lf 17248985321))) (node (node (lf 48932092846103) (lf 1143997876691861528) (lf 48932092846103) (lf 48932092846103)) (node (lf 106115288719541) (lf 8265060184905422045248) (lf 106115288719541) (lf 106115288719541)) (node (lf 1827027) (lf 96767425839152) (lf 1827027) (lf 1827027)) (node (lf 3473693) (lf 7305739397988488773654) (lf 3473693) (lf 3473693)))) (node (node (node (lf 872488965) (lf 3178841) (lf 135256305746036) (lf 872488965)) (node (lf 31339370061863) (lf 7896161312436369653788) (lf 31339370061863) (lf 31339370061863)) (node (lf 1153027620096901296) (lf 747682759690207244) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 7047274535) (lf 1130537662861443182) (lf 7047274535) (lf 7047274535))) (node (node (lf 13624254603) (lf 954870333587488792) (lf 1153049059096592422) (lf 13624254603)) (node (lf 91277957943850287122169870) (lf 7896017206044386557996) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 614411) (lf 1130533258775068692) (lf 614411) (lf 614411)) (node (lf 1657385143260479536) (lf 9002803816279254106120) (lf 1657385143260479536) (lf 1657385143260479536))) (node (node (lf 99516339626131) (lf 13087703092) (lf 1107993268392230980) (lf 99516339626131)) (node (lf 134702322458773) (lf 8264961099116549947444) (lf 134702322458773) (lf 134702322458773)) (node (lf 1098999269653364884) (lf 1130500274499485732) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 2089087) (lf 1153049057485979662) (lf 2089087) (lf 2089087))) (node (node (lf 101165338640520) (lf 9371756720948718764056) (lf 101165338640520) (lf 101165338640520)) (node (lf 1007659) (lf 116561655005256) (lf 1007659) (lf 1007659)) (node (lf 6241755165) (lf 101165472350264) (lf 6241755165) (lf 6241755165)) (node (lf 3227943) (lf 11006574628) (lf 3227943) (lf 3227943)))) (node (node (node (lf 13221601413) (lf 3490145) (lf 9002803831672416895012) (lf 13221601413)) (node (lf 89464347826477860678582308) (lf 11543085096) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 117111747322053) (lf 1130537656284774412) (lf 117111747322053) (lf 117111747322053)) (node (lf 15503777959) (lf 5534689829625983565832) (lf 15503777959) (lf 15503777959))) (node (node (lf 11610988677) (lf 963856087935901724) (lf 8781532981377116962864) (lf 11610988677)) (node (lf 1450033) (lf 7822320301741961707564) (lf 1450033) (lf 1450033)) (node (lf 130305886871749) (lf 1130504671606538262) (lf 130305886871749) (lf 130305886871749)) (node (lf 16443662517) (lf 1062924286098604040) (lf 16443662517) (lf 16443662517))) (node (node (lf 7822230218758660702340) (lf 954873085252239432) (lf 1153052359779008582) (lf 7822230218758660702340)) (node (lf 93696104730989123407855638) (lf 116560312827956) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 135804653068487) (lf 1107975678689460260) (lf 135804653068487) (lf 135804653068487)) (node (lf 141304291655872) (lf 135249863294996) (lf 141304291655872) (lf 141304291655872))) (node (node (lf 8117414155484147122316) (lf 9371864807339775852568) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 2056347) (lf 139652339056726) (lf 2056347) (lf 2056347)) (node (lf 17248821471) (lf 1044942876092203076) (lf 17248821471) (lf 17248821471)) (node (lf 3178809) (lf 107763951239216) (lf 3178809) (lf 3178809)))) (node (node (node (lf 9597689991) (lf 3482023) (lf 140748494929956) (lf 9597689991)) (node (lf 59926672416781) (lf 900819985864507432) (lf 59926672416781) (lf 59926672416781)) (node (lf 5839052807) (lf 891797947900542990) (lf 5839052807) (lf 5839052807)) (node (lf 1941613) (lf 129751499767816) (lf 1941613) (lf 1941613))) (node (node (lf 11745222795) (lf 109962102112296) (lf 1153049059767681072) (lf 11745222795)) (node (lf 3557187603) (lf 98967723868206) (lf 3557187603) (lf 3557187603)) (node (lf 15101173961) (lf 11007123492) (lf 15101173961) (lf 15101173961)) (node (lf 16577880247) (lf 8707601870102859120652) (lf 16577880247) (lf 16577880247))) (node (node (lf 118207768879239) (lf 1144031966183538774) (lf 118207768879239) (lf 118207768879239)) (node (lf 9076626847213796245654) (lf 7822338321638029361206) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 48933972287513) (lf 1062940781927301158) (lf 48933972287513) (lf 48933972287513)) (node (lf 3260681) (lf 129752439291926) (lf 3260681) (lf 3260681))) (node (node (lf 24741763391493) (lf 1008892084880736284) (lf 24741763391493) (lf 24741763391493)) (node (lf 1564735) (lf 1130493675550572552) (lf 1564735) (lf 1564735)) (node (lf 1990887) (lf 1130533262130511942) (lf 1990887) (lf 1990887)) (node (lf 3547567) (lf 17181376568) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1138821) (lf 3440975) (lf 2097240) (lf 1138821)) (node (lf 88859811120685952352403462) (lf 7822284264148849655836) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 11806208975238779568176) (lf 1130537656016338952) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 15638241477) (lf 1062977065811017832) (lf 15638241477) (lf 15638241477))) (node (node (lf 10268778631) (lf 3441023) (lf 8560118003799113007142) (lf 10268778631)) (node (lf 8707709976289488486540) (lf 15033172008) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 110514274869385) (lf 792718756500865044) (lf 110514274869385) (lf 110514274869385)) (node (lf 140203773485231) (lf 747672310840082440) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 14161207443) (lf 900815587817930787) (lf 8707908139066776682552) (lf 14161207443)) (node (lf 101716973740197) (lf 9371864819434403758126) (lf 101716973740197) (lf 101716973740197)) (node (lf 64327403610181) (lf 15973179502) (lf 64327403610181) (lf 64327403610181)) (node (lf 140753999134952) (lf 129751902421006) (lf 140753999134952) (lf 140753999134952))) (node (node (lf 48932092846089) (lf 8264916047727113371672) (lf 48932092846089) (lf 48932092846089)) (node (lf 12953526455) (lf 116561118134336) (lf 12953526455) (lf 12953526455)) (node (lf 1728715) (lf 1062946279485440048) (lf 1728715) (lf 1728715)) (node (lf 3440927) (lf 1153022669743390742) (lf 3440927) (lf 3440927)))) (node (node (node (lf 1409392645) (lf 3342681) (lf 6789149506826970382372) (lf 1409392645)) (node (lf 57728185999399) (lf 9371909845535072895004) (lf 57728185999399) (lf 57728185999399)) (node (lf 680003) (lf 1130511268005314572) (lf 680003) (lf 680003)) (node (lf 7986798663) (lf 140754334629998) (lf 7986798663) (lf 7986798663))) (node (node (lf 24740957888517) (lf 1143997876692082712) (lf 7305739412282139934768) (lf 24740957888517)) (node (lf 97318524477583) (lf 7527091331768779194412) (lf 97318524477583) (lf 97318524477583)) (node (lf 1053954476615417994) (lf 1130537656821645332) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 16577896691) (lf 828737104132898824) (lf 16577896691) (lf 16577896691))) (node (node (lf 99516339658901) (lf 963870386754863158) (lf 1153049061109858372) (lf 99516339658901)) (node (lf 9002839869819446395028) (lf 7822284277342989189172) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1761367) (lf 1130511269615927332) (lf 1761367) (lf 1761367)) (node (lf 14093884496544902529086) (lf 6493929535256949604372) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 1269899) (lf 8264961083723387158552) (lf 1269899) (lf 1269899)) (node (lf 1548459) (lf 139651399532616) (lf 1548459) (lf 1548459)) (node (lf 14832804045) (lf 1130533261190987832) (lf 14832804045) (lf 14832804045)) (node (lf 3375405) (lf 135250937036836) (lf 3375405) (lf 3375405)))) (node (node (node (lf 7231862348606289805445) (lf 3195235) (lf 8707691955289546227748) (lf 7231862348606289805445)) (node (lf 7181017131) (lf 900815587817930792) (lf 7181017131) (lf 7181017131)) (node (lf 125908377247941) (lf 698140415144149006) (lf 125908377247941) (lf 125908377247941)) (node (lf 13282128667113555558440) (lf 82472499068936) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 13758734477) (lf 10469531676) (lf 8707755012281399296048) (lf 13758734477)) (node (lf 4362477615) (lf 112161729380396) (lf 4362477615) (lf 4362477615)) (node (lf 13758931085) (lf 85222218203158) (lf 13758931085) (lf 13758931085)) (node (lf 134705544077493) (lf 8781695088973470040072) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 1677910035) (lf 954875276826345539) (lf 140753058463832) (lf 1677910035)) (node (lf 105015777091751) (lf 123157382692916) (lf 105015777091751) (lf 105015777091751)) (node (lf 1108007568553951382) (lf 792724802137096230) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3219847) (lf 8707745989688981749780) (lf 3219847) (lf 3219847))) (node (node (lf 19193643022) (lf 117657945423896) (lf 19193643022) (lf 19193643022)) (node (lf 4362575917) (lf 130852286586990) (lf 4362575917) (lf 4362575917)) (node (lf 942181) (lf 1071964473856475204) (lf 942181) (lf 942181)) (node (lf 3359035) (lf 129754184122416) (lf 3359035) (lf 3359035)))) (node (node (node (lf 10134610055) (lf 3228021) (lf 1153051257985663012) (lf 10134610055)) (node (lf 90673421238059478307651596) (lf 900825483422728232) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1035937878814244998) (lf 1044920335231418382) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 13429720636300764741676) (lf 17180983304) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 11879440525) (lf 112163272884264) (lf 1153052358302613552) (lf 11879440525)) (node (lf 12148170899) (lf 9371765740242601426990) (lf 12148170899) (lf 12148170899)) (node (lf 15034056904) (lf 11812429872) (lf 15034056904) (lf 15034056904)) (node (lf 16577781943) (lf 8707691942095406694412) (lf 16577781943) (lf 16577781943))) (node (node (lf 819738705199775878) (lf 17046683715) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 35737953558581) (lf 116560447045686) (lf 35737953558581) (lf 35737953558581)) (node (lf 12691760790363645214744) (lf 1098969578946330662) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 3195149) (lf 6789140491931134230550) (lf 3195149) (lf 3195149))) (node (node (lf 88255274378863047984037892) (lf 6715389547731715719196) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8523358271) (lf 1130500272620437512) (lf 8523358271) (lf 8523358271)) (node (lf 1925315) (lf 1130537660177088582) (lf 1925315) (lf 1925315)) (node (lf 3260741) (lf 129755526299716) (lf 3260741) (lf 3260741))))) (node (node (node (node (lf 1204359) (lf 3391829) (lf 135255500439656) (lf 1204359)) (node (lf 1035927981531652258) (lf 7527172387765978988572) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 1441187618913452080) (lf 140754333794312) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 15906676901) (lf 1130537662458789992) (lf 15906676901) (lf 15906676901))) (node (node (lf 13490004101) (lf 878287699444989976) (lf 8781532975879558823974) (lf 13490004101)) (node (lf 26941189316623) (lf 8264925065921484406828) (lf 26941189316623) (lf 26941189316623)) (node (lf 15638012101) (lf 882790749048438804) (lf 15638012101) (lf 15638012101)) (node (lf 131407344877742) (lf 9002758780282980319240) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 46731190542357) (lf 11677491246) (lf 1153055657374416952) (lf 46731190542357)) (node (lf 134702322573461) (lf 117659421818926) (lf 134702322573461) (lf 134702322573461)) (node (lf 102762089264516544363790356) (lf 16510050422) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 140753999036600) (lf 6493992582353198022670) (lf 140753999036600) (lf 140753999036600))) (node (node (lf 84122774184073) (lf 7895990173451506008088) (lf 84122774184073) (lf 84122774184073)) (node (lf 12416622745) (lf 9371909865326282195008) (lf 12416622745) (lf 12416622745)) (node (lf 1663131) (lf 1130537658700693552) (lf 1663131) (lf 1663131)) (node (lf 3178789) (lf 1062931982679998486) (lf 3178789) (lf 3178789)))) (node (node (node (lf 4630683653) (lf 3473755) (lf 9002758795676143108132) (lf 4630683653)) (node (lf 57727649128485) (lf 810742494416699432) (lf 57727649128485) (lf 57727649128485)) (node (lf 1728707) (lf 137998105247756) (lf 1728707) (lf 1728707)) (node (lf 16577798375) (lf 140754334679156) (lf 16577798375) (lf 16577798375))) (node (node (lf 9887797121270128132100) (lf 774704902311346204) (lf 8781478938181588418608) (lf 9887797121270128132100)) (node (lf 131404458746023) (lf 9371765739143089799212) (lf 131404458746023) (lf 131404458746023)) (node (lf 59928551661581) (lf 140754333892628) (lf 59928551661581) (lf 59928551661581)) (node (lf 9224480056519836713138) (lf 1153022668803866632) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 117110136316053) (lf 13087719478) (lf 1153055658179723332) (lf 117110136316053)) (node (lf 31339772796967) (lf 9371810779537410097204) (lf 31339772796967) (lf 31339772796967)) (node (lf 65426781003847) (lf 137999715860516) (lf 65426781003847) (lf 65426781003847)) (node (lf 9445881521099734106302) (lf 101165002326036) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 1279072875734867980) (lf 8265006119719660945432) (lf 1279072875734867980) (lf 1279072875734867980)) (node (lf 1564843) (lf 123158993305676) (lf 1564843) (lf 1564843)) (node (lf 17114603743) (lf 1107986673805738040) (lf 17114603743) (lf 17114603743)) (node (lf 3408175) (lf 107763280150566) (lf 3408175) (lf 3408175)))) (node (node (node (lf 2617319431) (lf 3211625) (lf 1153029267752779812) (lf 2617319431)) (node (lf 15772000427) (lf 11677319208) (lf 15772000427) (lf 15772000427)) (node (lf 7822338331541218279556) (lf 747682759824424974) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1925227) (lf 90169080578056) (lf 1925227) (lf 1925227))) (node (node (lf 112711552966797) (lf 94560953106467) (lf 1044931877553242160) (lf 112711552966797)) (node (lf 4362477609) (lf 9371900847131911159852) (lf 4362477609) (lf 4362477609)) (node (lf 8707854107422429315212) (lf 1130533258909286422) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 69826975031351) (lf 1153051256106614792) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 47832447000599) (lf 1144026463994478659) (lf 140753863868504) (lf 47832447000599)) (node (lf 135802102669479) (lf 7822284278442500816950) (lf 135802102669479) (lf 135802102669479)) (node (lf 53332287348821) (lf 882796796832153638) (lf 53332287348821) (lf 53332287348821)) (node (lf 3318163) (lf 1153051256911921172) (lf 3318163) (lf 3318163))) (node (node (lf 352291) (lf 774704900767809564) (lf 352291) (lf 352291)) (node (lf 4094009373) (lf 1130481580922486792) (lf 4094009373) (lf 4094009373)) (node (lf 942187) (lf 1107993270875504708) (lf 942187) (lf 942187)) (node (lf 3522875) (lf 107764488110136) (lf 3522875) (lf 3522875)))) (node (node (node (lf 13355901063) (lf 3211639) (lf 7231916401692590342182) (lf 13355901063)) (node (lf 130304007577771) (lf 1144019866924613672) (lf 130304007577771) (lf 130304007577771)) (node (lf 48933166964805) (lf 1130534357884059662) (lf 48933166964805) (lf 48933166964805)) (node (lf 130307833233580) (lf 7231862342004387381256) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 1450127) (lf 1597480) (lf 882806687940509752) (lf 1450127)) (node (lf 8929043885775664726162) (lf 7896071250339426730030) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 5704933395) (lf 13154607172) (lf 5704933395) (lf 5704933395)) (node (lf 140204310192311) (lf 140746884317196) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 963870386017198214) (lf 85772107743256) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 35737953558553) (lf 123157516910646) (lf 35737953558553) (lf 35737953558553)) (node (lf 761931) (lf 140748629696550) (lf 761931) (lf 761931)) (node (lf 3195157) (lf 6494001593950499291158) (lf 3195157) (lf 3195157))) (node (node (lf 125906229502117) (lf 7379481341585722294300) (lf 125906229502117) (lf 125906229502117)) (node (lf 516143) (lf 1130511267736879112) (lf 516143) (lf 516143)) (node (lf 7315726437) (lf 140750777180230) (lf 7315726437) (lf 7315726437)) (node (lf 3211591) (lf 17181474884) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 1597579) (lf 3424599) (lf 135255768875116) (lf 1597579)) (node (lf 26940786663461) (lf 7822338307344378200092) (lf 26940786663461) (lf 26940786663461)) (node (lf 9445602264933595545776) (lf 698140415009931276) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1892455) (lf 1071986464089030764) (lf 1892455) (lf 1892455))) (node (node (lf 1138699) (lf 878301993096364056) (lf 1071947978161979430) (lf 1138699)) (node (lf 34637770711055) (lf 7084360466799689891884) (lf 34637770711055) (lf 34637770711055)) (node (lf 1044945627757707400) (lf 85222083985428) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 7449976881) (lf 7305703361494888349704) (lf 7449976881) (lf 7449976881))) (node (node (lf 83418980840614172431630340) (lf 900818886352986164) (lf 8781541999571487998020) (lf 83418980840614172431630340)) (node (lf 134702591025317) (lf 139649654702126) (lf 134702591025317) (lf 134702591025317)) (node (lf 121510330671253) (lf 2097403) (lf 121510330671253) (lf 121510330671253)) (node (lf 1007723) (lf 8781442890692871716878) (lf 1007723) (lf 1007723))) (node (node (lf 828746454143238280) (lf 6715425574329711493144) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 499755) (lf 7822338331533634011208) (lf 499755) (lf 499755)) (node (lf 6510321741) (lf 882806692436803640) (lf 6510321741) (lf 6510321741)) (node (lf 3309861) (lf 91270471270436) (lf 3309861) (lf 3309861)))) (node (node (node (lf 11074084997) (lf 3375457) (lf 7305703376888051138596) (lf 11074084997)) (node (lf 31339370061833) (lf 918828887084204072) (lf 31339370061833) (lf 31339370061833)) (node (lf 97926090784102505085681668) (lf 1130533258238197772) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 16040911047) (lf 1152998479547695112) (lf 16040911047) (lf 16040911047))) (node (node (lf 95118293049483) (lf 878301993364799516) (lf 7305793455477668479024) (lf 95118293049483)) (node (lf 8781442908838841073806) (lf 7896071249239915102252) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 12249124504285601153036) (lf 1130493676490096662) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 1675403390463148084) (lf 8707754990291166740488) (lf 1675403390463148084) (lf 1675403390463148084))) (node (node (lf 117110136283269) (lf 12885450816) (lf 8707908146763358076998) (lf 117110136283269)) (node (lf 65424767508503) (lf 9371846808334429126708) (lf 65424767508503) (lf 65424767508503)) (node (lf 12618104419557713788950) (lf 1071946881670430756) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 17249067233) (lf 127553281785876) (lf 17249067233) (lf 17249067233))) (node (node (lf 846763051944411276) (lf 109961363914776) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1466523) (lf 9371909876321398472788) (lf 1466523) (lf 1466523)) (node (lf 193520556802136) (lf 891820488761327684) (lf 193520556802136) (lf 193520556802136)) (node (lf 3277107) (lf 130853024677926) (lf 3277107) (lf 3277107)))) (node (node (node (lf 4764852231) (lf 3244397) (lf 1153030367264423972) (lf 4764852231)) (node (lf 8633859947400709554314) (lf 954862082686615592) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1630279) (lf 828747553117241358) (lf 1630279) (lf 1630279)) (node (lf 15906726059) (lf 107761266884616) (lf 15906726059) (lf 15906726059))) (node (node (lf 122891) (lf 107214061027368) (lf 1107982273275953200) (lf 122891)) (node (lf 12953460909) (lf 123156845821996) (lf 12953460909) (lf 12953460909)) (node (lf 183625824419910) (lf 1130537656955863062) (lf 183625824419910) (lf 183625824419910)) (node (lf 13798700558169410289718) (lf 127552744914956) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 84023517546404981246148614) (lf 14228676692) (lf 1153052362329145452) (lf 84023517546404981246148614)) (node (lf 135801968320663) (lf 9371810780636921724982) (lf 135801968320663) (lf 135801968320663)) (node (lf 53332287348761) (lf 91269867700262) (lf 53332287348761) (lf 53332287348761)) (node (lf 3482023) (lf 107762206408726) (lf 3482023) (lf 3482023))) (node (node (lf 1400995) (lf 864776894657396764) (lf 1400995) (lf 1400995)) (node (lf 12685058221) (lf 1130485978969063432) (lf 12685058221) (lf 12685058221)) (node (lf 1990885) (lf 138001997561926) (lf 1990885) (lf 1990885)) (node (lf 3440961) (lf 129754720993336) (lf 3440961) (lf 3440961)))) (node (node (node (lf 40134925950981) (lf 3342711) (lf 8707655927592038826022) (lf 40134925950981)) (node (lf 130304007577765) (lf 13422362664) (lf 130304007577765) (lf 130304007577765)) (node (lf 48933166964745) (lf 140747891392526) (lf 48933166964745) (lf 48933166964745)) (node (lf 1957999) (lf 8707601867903835865096) (lf 1957999) (lf 1957999))) (node (node (lf 1450121) (lf 918828892922937388) (lf 891813887195267128) (lf 1450121)) (node (lf 64324987412517) (lf 7527172397661583638574) (lf 64324987412517) (lf 64324987412517)) (node (lf 16309199059) (lf 16845946950) (lf 16309199059) (lf 16309199059)) (node (lf 16577896633) (lf 1153051256375050252) (lf 16577896633) (lf 16577896633))) (node (node (lf 31337759301653) (lf 819738698689347608) (lf 31337759301653) (lf 31337759301653)) (node (lf 31339638497305) (lf 7896107289032050409536) (lf 31339638497305) (lf 31339638497305)) (node (lf 1810643) (lf 882802294390292528) (lf 1810643) (lf 1810643)) (node (lf 3522841) (lf 792716003695263766) (lf 3522841) (lf 3522841))) (node (node (lf 1026915284114751620) (lf 7527082315773431414812) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 12953575599) (lf 137997836812296) (lf 12953575599) (lf 12953575599)) (node (lf 7852630117) (lf 138004547862616) (lf 7852630117) (lf 7852630117)) (node (lf 3375437) (lf 130855172161606) (lf 3375437) (lf 3375437)))))) (node (node (node (node (node (lf 548875) (lf 3539277) (lf 15838576728) (lf 548875)) (node (lf 88858040197222780681601030) (lf 7527091322972686172188) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1144019871287656622) (lf 1071941932593037320) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 6778560549) (lf 135250333057112) (lf 6778560549) (lf 6778560549))) (node (node (lf 79791760605869319544422404) (lf 3359103) (lf 7231952430489609371686) (lf 79791760605869319544422404)) (node (lf 6936768500368374268044) (lf 1008923970718318632) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 57730333745161) (lf 1130493676355878932) (lf 57730333745161) (lf 57730333745161)) (node (lf 909359) (lf 6789149491433807593480) (lf 909359) (lf 909359))) (node (node (lf 10134659219) (lf 11543273516) (lf 1071957873766629432) (lf 10134659219)) (node (lf 64324987297813) (lf 7822338317239982850094) (lf 64324987297813) (lf 64324987297813)) (node (lf 1744981) (lf 16846225512) (lf 1744981) (lf 1744981)) (node (lf 17248985273) (lf 108861181181966) (lf 17248985273) (lf 17248985273))) (node (node (lf 31337759285257) (lf 6715389545532692463640) (lf 31337759285257) (lf 31337759285257)) (node (lf 101717107974297) (lf 112163071557696) (lf 101717107974297) (lf 101717107974297)) (node (lf 1827019) (lf 138000521166896) (lf 1827019) (lf 1827019)) (node (lf 3522845) (lf 828744800714293270) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1409359877) (lf 3211609) (lf 17181868148) (lf 1409359877)) (node (lf 26940786663433) (lf 8265096193911231774748) (lf 26940786663433) (lf 26940786663433)) (node (lf 565315) (lf 792718755963994124) (lf 565315) (lf 565315)) (node (lf 7986864231) (lf 1108016360619688046) (lf 7986864231) (lf 7986864231))) (node (node (lf 13624270987) (lf 963877532842246168) (lf 8781713119864653971494) (lf 13624270987)) (node (lf 91277957943850287122137102) (lf 8264952087519248678956) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 15772262603) (lf 1071941933398343700) (lf 15772262603) (lf 15772262603)) (node (lf 202317522370608) (lf 1153018270757289992) (lf 202317522370608) (lf 202317522370608))) (node (node (lf 117108525670547) (lf 1144021519816441908) (lf 140750642413636) (lf 117108525670547)) (node (lf 6936804533563976614036) (lf 100067638165556) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1098995421161226388) (lf 828752501791981604) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 1720444884832141422) (lf 8781713106670514438158) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 101165338624136) (lf 7527091320773662916632) (lf 101165338624136) (lf 101165338624136)) (node (lf 11585104751533025017898) (lf 9371900862525073948744) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 15101305045) (lf 138001058037816) (lf 15101305045) (lf 15101305045)) (node (lf 3309863) (lf 127554355527716) (lf 3309863) (lf 3309863)))) (node (node (node (lf 11074183301) (lf 3514795) (lf 1153018272636338212) (lf 11074183301)) (node (lf 89464347826477860678565896) (lf 1144008871808172072) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 125907840344261) (lf 1107970729880502284) (lf 125907840344261) (lf 125907840344261)) (node (lf 9076870068535266164902) (lf 81372987424776) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 13758472325) (lf 963856087936163868) (lf 1153029268558086192) (lf 13758472325)) (node (lf 35737416622125) (lf 7896107278036934131756) (lf 35737416622125) (lf 35737416622125)) (node (lf 130305886871693) (lf 882790749182656534) (lf 130305886871693) (lf 130305886871693)) (node (lf 16443547861) (lf 1071931485487562760) (lf 16443547861) (lf 16443547861))) (node (node (lf 7822230220957683957892) (lf 13422362691) (lf 1153055658313941062) (lf 7822230220957683957892)) (node (lf 101717107957927) (lf 8265105214304626065460) (lf 101717107957927) (lf 101717107957927)) (node (lf 135804116066455) (lf 1130538757407031332) (lf 135804116066455) (lf 135804116066455)) (node (lf 3162371) (lf 17181081620) (lf 3162371) (lf 3162371))) (node (node (lf 4228046863) (lf 7896161310237346398232) (lf 4228046863) (lf 4228046863)) (node (lf 9224227824150015983770) (lf 139653010145376) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 17248821469) (lf 1130531062973005892) (lf 17248821469) (lf 17248821469)) (node (lf 3211577) (lf 108863462883376) (lf 3211577) (lf 3211577)))) (node (node (node (lf 10134560903) (lf 3506545) (lf 8707908128071660404772) (lf 10134560903)) (node (lf 59926403915789) (lf 963870381587218472) (lf 59926403915789) (lf 59926403915789)) (node (lf 98531217821732469624815622) (lf 1130512367651176462) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7315742797) (lf 130851011411976) (lf 7315742797) (lf 7315742797))) (node (node (lf 11745222791) (lf 109955995164712) (lf 8781713125362212110384) (lf 11745222791)) (node (lf 7717953587) (lf 7379517380278345973806) (lf 7717953587) (lf 7717953587)) (node (lf 1679561) (lf 16845668388) (lf 1679561) (lf 1679561)) (node (lf 17114783959) (lf 7231916387398939181068) (lf 17114783959) (lf 17114783959))) (node (node (lf 118209782161559) (lf 15033172003) (lf 118209782161559) (lf 118209782161559)) (node (lf 9076653869361651826838) (lf 112162400469046) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 53332287234073) (lf 1130533259983028262) (lf 53332287234073) (lf 53332287234073)) (node (lf 3293449) (lf 130851950936086) (lf 3293449) (lf 3293449))) (node (node (lf 29139809902597) (lf 10469310492) (lf 29139809902597) (lf 29139809902597)) (node (lf 4362592311) (lf 747682759421771784) (lf 4362592311) (lf 4362592311)) (node (lf 1892547) (lf 1071965573368102982) (lf 1892547) (lf 1892547)) (node (lf 3178821) (lf 108864805060676) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 1204357) (lf 3457359) (lf 129757942218856) (lf 1204357)) (node (lf 100617059360903) (lf 7896071240443822080028) (lf 100617059360903) (lf 100617059360903)) (node (lf 1441187619047702584) (lf 1107970729612066824) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 15638241445) (lf 1130533264412213352) (lf 15638241445) (lf 15638241445))) (node (node (lf 13490004103) (lf 3473791) (lf 8707691956389057855526) (lf 13490004103)) (node (lf 8707709974640019669132) (lf 1144037459110920232) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 15638012103) (lf 1130500273425743892) (lf 15638012103) (lf 15638012103)) (node (lf 140203773452463) (lf 8560036922513145774088) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 7748434236364146507923) (lf 900815593925050414) (lf 1153049060304551992) (lf 7748434236364146507923)) (node (lf 101716973740181) (lf 7896161322331974303790) (lf 101716973740181) (lf 101716973740181)) (node (lf 48933972254741) (lf 16846274670) (lf 48933972254741) (lf 48933972254741)) (node (lf 1153056760913526968) (lf 130851414065166) (lf 1153056760913526968) (lf 1153056760913526968))) (node (node (lf 10330573028832560988180) (lf 94568200896536) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 12416639129) (lf 9371900858127027437632) (lf 12416639129) (lf 12416639129)) (node (lf 2056403) (lf 1130533260654116912) (lf 2056403) (lf 2056403)) (node (lf 3473695) (lf 1153029266813255702) (lf 3473695) (lf 3473695)))) (node (node (node (lf 2483134469) (lf 3359067) (lf 747687704002871332) (lf 2483134469)) (node (lf 57727112241161) (lf 123155772080156) (lf 57727112241161) (lf 57727112241161)) (node (lf 1614019) (lf 891797947766325260) (lf 1614019) (lf 1614019)) (node (lf 7986798631) (lf 1108019659154571380) (lf 7986798631) (lf 7986798631))) (node (node (lf 42333143932933) (lf 1144021517937393688) (lf 828759094365454384) (lf 42333143932933)) (node (lf 131403519221927) (lf 7896026213243641315372) (lf 131403519221927) (lf 131403519221927)) (node (lf 1679437) (lf 1107970730417373204) (lf 1679437) (lf 1679437)) (node (lf 16443662547) (lf 8560117987306438590472) (lf 16443662547) (lf 16443662547))) (node (node (lf 117108525703317) (lf 963877534855512118) (lf 8781713136357328388164) (lf 117108525703317)) (node (lf 9002857884217955877012) (lf 7896071253637961613364) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 65426915254343) (lf 891802896575283236) (lf 65426915254343) (lf 65426915254343)) (node (lf 141304358953199) (lf 6789077440436839301140) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 1286173) (lf 100065759117336) (lf 1286173) (lf 1286173)) (node (lf 1548443) (lf 7896161338824648720460) (lf 1548443) (lf 1548443)) (node (lf 14832803997) (lf 1071957876786708536) (lf 14832803997) (lf 14832803997)) (node (lf 3391789) (lf 17181212708) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1105927) (lf 3228003) (lf 8781478931584518651940) (lf 1105927)) (node (lf 90068884478223274941366282) (lf 918829986595848232) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 117111747289221) (lf 16845488142) (lf 117111747289221) (lf 117111747289221)) (node (lf 15638257865) (lf 6789077433839769534472) (lf 15638257865) (lf 15638257865))) (node (node (lf 95118293049477) (lf 13087506460) (lf 8781541988576371720240) (lf 95118293049477)) (node (lf 35737416605737) (lf 9371864818334892130348) (lf 35737416605737) (lf 35737416605737)) (node (lf 15906480269) (lf 137998776336406) (lf 15906480269) (lf 15906480269)) (node (lf 1103514964915290292) (lf 1153049057083326472) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 1677910023) (lf 954875284275494988) (lf 1071986461069115480) (lf 1677910023)) (node (lf 105015777091735) (lf 9371954894725486215220) (lf 105015777091735) (lf 105015777091735)) (node (lf 1108003719927611542) (lf 1130500274633703462) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3260675) (lf 8707754996888236507156) (lf 3260675) (lf 3260675))) (node (node (lf 157234323701774) (lf 123155503644696) (lf 157234323701774) (lf 157234323701774)) (node (lf 4362575901) (lf 698134917183275016) (lf 4362575901) (lf 4362575901)) (node (lf 827427) (lf 1130534361507938372) (lf 827427) (lf 827427)) (node (lf 3391803) (lf 130853695766576) (lf 3391803) (lf 3391803)))) (node (node (node (lf 11208351879) (lf 3277173) (lf 1153055656032239652) (lf 11208351879)) (node (lf 90673421238059478307602444) (lf 918839882200645672) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 8486466154191170060422) (lf 1130531059349127182) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 130307900154029) (lf 6125057697579801018376) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 1171597) (lf 117660831105064) (lf 1153055656837546032) (lf 1171597)) (node (lf 16308936883) (lf 7379562416274619760686) (lf 16308936883) (lf 16308936883)) (node (lf 1728595) (lf 16845766704) (lf 1728595) (lf 1728595)) (node (lf 16577650871) (lf 1153022669072302092) (lf 16577650871) (lf 16577650871))) (node (node (lf 963853893275631750) (lf 17047249022) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 31339772813353) (lf 8265105215404137693238) (lf 31339772813353) (lf 31339772813353)) (node (lf 12691792317210438467608) (lf 1130537658029604902) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 3244301) (lf 7305649325995941199894) (lf 3244301) (lf 3244301))) (node (node (lf 88255274414891845003001860) (lf 7084324429206577840156) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 4228309039) (lf 828747552714588168) (lf 4228309039) (lf 4228309039)) (node (lf 1990851) (lf 1107994370387132486) (lf 1990851) (lf 1990851)) (node (lf 3293509) (lf 130855037943876) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 1335431) (lf 3424597) (lf 17181769832) (lf 1335431)) (node (lf 1035923583015338118) (lf 7896107269240841109532) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 106115557171377) (lf 698136016963354636) (lf 106115557171377) (lf 106115557171377)) (node (lf 16443547845) (lf 1108013062084804712) (lf 16443547845) (lf 16443547845))) (node (node (lf 110511187370117) (lf 107212584583192) (lf 1153029267886997542) (lf 110511187370117)) (node (lf 61026184060967) (lf 95669054717996) (lf 61026184060967) (lf 61026184060967)) (node (lf 13490495625) (lf 1130511268542185492) (lf 13490495625) (lf 13490495625)) (node (lf 139654017663150) (lf 1153012773199069192) (lf 139654017663150) (lf 139654017663150))) (node (node (lf 46732801155093) (lf 13087653934) (lf 1153056756886061112) (lf 46732801155093)) (node (lf 103916265447589) (lf 9371909855430677545006) (lf 103916265447589) (lf 103916265447589)) (node (lf 134704470319301) (lf 16509788278) (lf 134704470319301) (lf 134704470319301)) (node (lf 140753864818872) (lf 6494001589552452780046) (lf 140753864818872) (lf 140753864818872))) (node (node (lf 101715094462613) (lf 8264925054926368129048) (lf 101715094462613) (lf 101715094462613)) (node (lf 12953526425) (lf 123158187999296) (lf 12953526425) (lf 12953526425)) (node (lf 9224371956932425629850) (lf 1130538758212337712) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3195173) (lf 1071939182068957206) (lf 3195173) (lf 3195173)))) (node (node (node (lf 4630814725) (lf 3490139) (lf 1153012775078117412) (lf 4630814725)) (node (lf 31338833158153) (lf 819749693805658152) (lf 31338833158153) (lf 31338833158153)) (node (lf 1613893) (lf 1044920335097200652) (lf 1613893) (lf 1613893)) (node (lf 15638257863) (lf 140754334695542) (lf 15638257863) (lf 15638257863))) (node (node (lf 10537246859) (lf 783712101566103580) (lf 9002839867066505691184) (lf 10537246859)) (node (lf 131403384938639) (lf 7379562415175108132908) (lf 131403384938639) (lf 131403384938639)) (node (lf 12249124504285601153092) (lf 10403102742) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 2007157) (lf 8707745983091911983112) (lf 2007157) (lf 2007157))) (node (node (lf 99516339626117) (lf 1144021519950659638) (lf 1062958370959065158) (lf 99516339626117)) (node (lf 34638441930791) (lf 7822320306140008218676) (lf 34638441930791) (lf 34638441930791)) (node (lf 65426780905495) (lf 1044925283906158628) (lf 65426780905495) (lf 65426780905495)) (node (lf 9445881521099733975230) (lf 107762072190996) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 10478164998020038557708) (lf 105563317338136) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 1564827) (lf 139651667968076) (lf 1564827) (lf 1564827)) (node (lf 17114587351) (lf 1130538758749208632) (lf 17114587351) (lf 17114587351)) (node (lf 3457327) (lf 11140792358) (lf 3457327) (lf 3457327)))) (node (node (node (lf 4764803079) (lf 3260777) (lf 891802892078989348) (lf 4764803079)) (node (lf 11745452171) (lf 1144009971319816232) (lf 11745452171) (lf 11745452171)) (node (lf 8412634141899923931268) (lf 1130494775464869902) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7449976939) (lf 91268592222216) (lf 7449976939) (lf 7449976939))) (node (node (lf 7527046286980775231620) (lf 94568939094056) (lf 1062946276331159600) (lf 7527046286980775231620)) (node (lf 106114751783085) (lf 8265105209906579554348) (lf 106114751783085) (lf 106114751783085)) (node (lf 7449698375) (lf 1071941933532561430) (lf 7449698375) (lf 7449698375)) (node (lf 13798732086116386390102) (lf 1153055654153191432) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 3691175955) (lf 963886874261880867) (lf 8781713156148537688168) (lf 3691175955)) (node (lf 135802102669463) (lf 7896071254737473241142) (lf 135802102669463) (lf 135802102669463)) (node (lf 48934106603593) (lf 1130511269750145062) (lf 48934106603593) (lf 48934106603593)) (node (lf 3326211) (lf 1153056754470141972) (lf 3326211) (lf 3326211))) (node (node (lf 417827) (lf 783712100156768284) (lf 417827) (lf 417827)) (node (lf 12953559221) (lf 698139315229851656) (lf 12953559221) (lf 12953559221)) (node (lf 106994141370981130044981282) (lf 1130538759554515012) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3350935) (lf 108863999754296) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13356032135) (lf 3252619) (lf 7305703377987562766374) (lf 13356032135)) (node (lf 130303739125925) (lf 918844280247222312) (lf 130303739125925) (lf 130303739125925)) (node (lf 57729259987013) (lf 1098963530759962638) (lf 57729259987013) (lf 57729259987013)) (node (lf 1067481769849749676) (lf 7305649318299359805448) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 11879424137) (lf 783720904101576748) (lf 8707746009480191049784) (lf 11879424137)) (node (lf 1482805) (lf 8265006131814288850990) (lf 1482805) (lf 1482805)) (node (lf 7718232147) (lf 13154345028) (lf 7718232147) (lf 7718232147)) (node (lf 9372058511608756486326) (lf 8707908114877520871436) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 963870385950048390) (lf 9371648634557661675544) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 31339772715033) (lf 9371954895824997842998) (lf 31339772715033) (lf 31339772715033)) (node (lf 1007691) (lf 140754334040102) (lf 1007691) (lf 1007691)) (node (lf 3277077) (lf 6789149499130388987926) (lf 3277077) (lf 3277077))) (node (node (lf 125906229436549) (lf 95667980976156) (lf 125906229436549) (lf 125906229436549)) (node (lf 8523341871) (lf 891797947497889800) (lf 8523341871) (lf 8523341871)) (node (lf 7852597349) (lf 140754334302278) (lf 7852597349) (lf 7852597349)) (node (lf 3260743) (lf 13288276038) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 1597587) (lf 3473751) (lf 17181802604) (lf 1597587)) (node (lf 31338833174565) (lf 7896125283639350624284) (lf 31338833174565) (lf 31338833174565)) (node (lf 1153027620231151800) (lf 10403020812) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7449944167) (lf 1130534364192292972) (lf 7449944167) (lf 7449944167))) (node (node (lf 1006739467) (lf 900803493190197272) (lf 140748629147686) (lf 1006739467)) (node (lf 61026049777679) (lf 7379508371979579588652) (lf 61026049777679) (lf 61026049777679)) (node (lf 1663051) (lf 137998642118676) (lf 1663051) (lf 1663051)) (node (lf 7449944113) (lf 792708307113869320) (lf 7449944113) (lf 7449944113))) (node (node (lf 86321931657363) (lf 963877534721294388) (lf 1153030369411907652) (lf 86321931657363)) (node (lf 134702591025301) (lf 7084369478396991160372) (lf 134702591025301) (lf 134702591025301)) (node (lf 134704470204565) (lf 747687708499165220) (lf 134704470204565) (lf 134704470204565)) (node (lf 2089211) (lf 8781532962685419290638) (lf 2089211) (lf 2089211))) (node (node (lf 84122707067016) (lf 7527082313574408159256) (lf 84122707067016) (lf 84122707067016)) (node (lf 516139) (lf 112163608428616) (lf 516139) (lf 516139)) (node (lf 6510321693) (lf 1130511270958104632) (lf 6510321693) (lf 6510321693)) (node (lf 3326245) (lf 96768029491236) (lf 3326245) (lf 3326245)))) (node (node (node (lf 13221568645) (lf 3408225) (lf 792723700276658212) (lf 13221568645)) (node (lf 57728186064937) (lf 954857684640038952) (lf 57728186064937) (lf 57728186064937)) (node (lf 97926681079912863791333380) (lf 1071941932861472780) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16040911015) (lf 6051171642093026263048) (lf 16040911015) (lf 16040911015))) (node (node (lf 112710479093899) (lf 864776894858919964) (lf 882802289893998640) (lf 112710479093899)) (node (lf 8781505959783715651726) (lf 8265006130714777223212) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 12249124504285601103884) (lf 747682760361295894) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 13724904574675183108148) (lf 8781541966586139164680) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 6641530511650192507012) (lf 13087801408) (lf 8781695123058330501190) (lf 6641530511650192507012)) (node (lf 65424633258007) (lf 8265060178308352278580) (lf 65424633258007) (lf 65424633258007)) (node (lf 12618104419557713690646) (lf 1130534359360454692) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 17249067201) (lf 129752305074196) (lf 17249067201) (lf 17249067201))) (node (node (lf 990878240020267148) (lf 9371846792941266337816) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 2056371) (lf 123159530176596) (lf 2056371) (lf 2056371)) (node (lf 193520556802136) (lf 1130512371275055172) (lf 193520556802136) (lf 193520556802136)) (node (lf 3391797) (lf 135251071254566) (lf 3391797) (lf 3391797)))) (node (node (node (lf 2617434119) (lf 3285391) (lf 1044925280483475492) (lf 2617434119)) (node (lf 1417261) (lf 963869282075574312) (lf 1417261) (lf 1417261)) (node (lf 5839069255) (lf 1130504671069667342) (lf 5839069255) (lf 5839069255)) (node (lf 16040943819) (lf 108860778528776) (lf 16040943819) (lf 16040943819))) (node (node (lf 3154239499) (lf 107214463729704) (lf 140749300236336) (lf 3154239499)) (node (lf 105564995961004) (lf 9371954890327439704108) (lf 105564995961004) (lf 105564995961004)) (node (lf 183623408467982) (lf 1107970730551590934) (lf 183623408467982) (lf 183623408467982)) (node (lf 13798732086115580952630) (lf 129751768203276) (lf 13798732086115580952630) (lf 13798732086115580952630))) (node (node (lf 100615582834835) (lf 14362001475) (lf 100615582834835) (lf 100615582834835)) (node (lf 7010591510958326464662) (lf 7896107283534492270646) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 48934106505241) (lf 137999850078246) (lf 48934106505241) (lf 48934106505241)) (node (lf 3547567) (lf 108861718052886) (lf 3547567) (lf 3547567))) (node (node (lf 1466531) (lf 900805692213231644) (lf 1466531) (lf 1466531)) (node (lf 12685058205) (lf 10402988040) (lf 12685058205) (lf 12685058205)) (node (lf 1876163) (lf 1044943975603830854) (lf 1876163) (lf 1876163)) (node (lf 3473729) (lf 130854232637496) (lf 3473729) (lf 3473729)))) (node (node (node (lf 40134926082057) (lf 3449251) (lf 8781442903887011250214) (lf 40134926082057)) (node (lf 103915728511117) (lf 1144024264971190312) (lf 103915728511117) (lf 103915728511117)) (node (lf 57729259986953) (lf 698140415546802196) (lf 57729259986953) (lf 57729259986953)) (node (lf 8523735147) (lf 8781388844198808289288) (lf 8523735147) (lf 8523735147))) (node (node (lf 96766553849992) (lf 918841537910636588) (lf 8707755016679445807160) (lf 96766553849992)) (node (lf 33538930286629) (lf 7822320302841473335342) (lf 33538930286629) (lf 33538930286629)) (node (lf 14295916691) (lf 1269848) (lf 14295916691) (lf 14295916691)) (node (lf 17249001705) (lf 6789077437138304417806) (lf 17249001705) (lf 17249001705))) (node (node (lf 48929945346069) (lf 900803493189976088) (lf 48929945346069) (lf 48929945346069)) (node (lf 35737953443865) (lf 8265042170506912530496) (lf 35737953443865) (lf 35737953443865)) (node (lf 1810635) (lf 1130511270421233712) (lf 1810635) (lf 1810635)) (node (lf 3375389) (lf 8707655918795945803798) (lf 3375389) (lf 3375389))) (node (node (lf 1026919682161262724) (lf 7822230220953321111580) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 17114341567) (lf 1044920334828765192) (lf 17114341567) (lf 17114341567)) (node (lf 7315693637) (lf 130852286480472) (lf 7315693637) (lf 7315693637)) (node (lf 3391821) (lf 134153707094086) (lf 3391821) (lf 3391821)))))))
set_option maxRecDepth 524288 in
private def p35469 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1434220454f8a9e16142a851e380ee478a960c4fb0a994afe35686170be14af62878440a31710bc8c552bb86824aaa95cc62d0a6e119a95bd29300ae4ad642c80870ecf20ec3b3436780ce026a1b2c36507660d9a922c1d124894aae0e992aaa5670a4c34b52b1801e002c0b652af801605ba956c1d3045608249328086a557189402f820a88d310c423452a980e211b2198c6e70dd205c2196c33107560cb2953c71907f21ca4952d1730395471e03b91c6a54704bc2d78524a5432ccc94fc3cb079a2aa294ec5810af6100c39b417582ea3cd40c48fd882eb061c0c68f3a82e305d400a8170a42f1ba490b529ba5364a747d382371fb54a7611d82431f414a6e7318e5b0472395294cc1d9008607e294bc3eb24654a5694a8f3b1fb205f47b05295a52a3cd40c28f28a52b062c0bf8f5a8cf7041c09f46798cf6176c33c47b190ca1ec2949c6230c994a4612582a4a51f186c100528d84ce2a8a1a8c5190b2d0d2e1a8834b078d4a2e200835ea513041c0b752878bb2176c3495181854a1c648c0485b8fae216a0f6c1d1005e099c0f65285820e0512941c1070142008210dc643043512fe1fe84be8fab224c1d387e50fa9223644687c390fe1f0a940c35d0e25070e0d481c289fb13f435a527f8fea21ae441886a8e5f1cbc348527d83ba094c010527b8676082a93cc3fd083549de00b85f0a4eb18fc34a5273855e1a52938c42900c6119a937c79b10df217c437526d85d60f1a935c3af07820a1a934c0490281499e0ed863f0be149968c38760a4c718fc0348216a4c302143cbc79724bf220c3b1525da30e214a92dc08524b31fcc4408760a4af36cc1808cac902f21fc40b46b38be21c843598596887f109c21f52558f2a494e44087f2a4a349449298fb9043a3e9a929c23504523e72928cf9f1f96088c7d8524f86762992926c1d103d9491e3909246a4971dbc3cc524984ea0f1a923c6af0b2d491618085fb006607ba921c5f909021932920c3810f4222043e2523f820e050291ec4a10b3a12e2919d2330b7d48ee38f85b70dea1cda91cc3f102a2072a91bc3f501c6073291ac5c124671044918c845108e1f82916c5b5245912fe12882d7057d12ee25d8575097d48be2cd85610b7548b638f874107fe1ce2915c53d02931d6c3c641438286003c0a4442583b200f430c831d03fd108e21283a908451d3602484548e9700243a6874aa453197c256447180ea11c2395c5c10e56489e8b8883ca44b0b5c8d5477b90fe1dea238c4310a8e19042385223880a1cea910c60d08a5487e3078652a43b47b43b249858bf607b24bcc9790d16261290cc1db2431486e0ed8645042d48661a98218a42f100c39a521583b618e410b52138d961c4a908c431091e18dc237520f85d60d82906d1f90f8d20a644088528ea31d44414856ca417041c0b95209879a45aa39dc71f0e751f2642f87c88427076c1095207885e07640258020a40b13ec2cb52038a0e15b2438c48b23e51dd68ff864c800b001400087748eab1d54438520198ea31cc2cb51ffa3f221528fec61b0096115a8fdc83b0fdd1dd608e87750ad947e64418796a3ef14b42b651f5891e47ce31b91ea9377143c4dd51f182120f1a3cfc047064a05123acc7590f3d02a60d680a8a3df0aac15483c6a3db217c414446b886211aa8f5c43108d947a632282baa3b7076c8ed51e38862478a189c3130c321ac4367475f8f2617043af8848a3b7086431c864509391e268ed8788a3cf19f415f44df89be47963ae878ea30720f42e0480fa306203a8f1c64508d947863218218a3bf076c10d51dd820e05b28edc8891079049e09c8127004147660918133004107062d781c0a3af16b429151d5886211c28e9c4310c8a11c28e2c1a9238947460ed86450435473e1ed8420a39b1fac3b7c8770edd472e1cb8984a38706a48e14809911220228ddc7ed0eef217c3bb485d90ee21723bad1bb0ee9472644187e8a38f191410c481991122062410c781107d1d763ae880e8f5f22143d7481d908e20823adc75b103947162d891c387b6070a8e0c7ef10761e728dfc56d237b1fa48ddc883104d45962d891648e6b1c7c39a51b98c9a46de3f4888310a9221e32c86748d4f221c35351b5a01e1a7480851b384a20aea8d8c5e50bd61a428d7c5d90bb61a428d6c6a9110f221c444886090c71d7443147278e321a0c39351ab87b2106a8d4c39122d9469e1b483bb058546960ee81df078d468638c83ed0d06468420751a384a20a328b5c71922d546868b3872aa2d71a0c8b5519f8fb61e064428780a33b0f3456447bf910a1efa8cdc4f10a794666218863d00ea11b28cbc2eb232b09448c9c3dd078d46461ef812d0829463e0e181bf07be05128c6c135034d462e30b8458a3131e548c3c8810f411a668b384128d2f1a5c2f18698a30b224c20687e38ebe1f8a3ddc75f0f75212e38c872a8e931d2442585d6a3034604395518390ca223a8c0c88f0f6f21943db47b391121eca8bfc107004145f627d8524a2eb1c648ba517b839a45e63ec917791121e228bac68307f21cac0e6917391221e464238790a2e32224443516f87560d828b6c3d7083545ae1f6872b22d310448b3c88711121f628b2c1a901aa0f840e141c1835204bc0e0441583520702209c4150736104a8b1c59f079e06ca8b0c3eb0395457e1ba83e70825) (ReplayFast.packedGroup 6 0xea41b45371807e4dbe3068456a0c70f6c20a4f738a6e418a7b8cf710a5e3dca9b6c7f723da15ba93dd27b209640b41149038a6d716c40df536980d2490282dc5310a66416a9b3c45708aa185c292536585a645aa8c5c51f23154d8e035846a910701ac44153618c72194a9afc4a901514d766978d310b2d469e20091a6a6b71d4c3d35355a39210f29a5c6090ca54cbe02d82950c4a0822996d16f08394c5638b86ad0e294c1e3098456a5ef18cc329873d235d4b5e05b8020a57f1d0c21152b98b560f7c0e152b78b5606fa956c5850a4949ee93d9041044a40c293dc22d047e40aa920c2af231f18fc10b49858eee0022444c70508452216322846e910718dc237482d82fe20b2440c055255921fe23f92b690f306a48c748778c4a49ea432c0552481217e031930690a310bc9aa484f88f64cb2423c051265d211602a92d68b9f017c2e7483b885e4afa41cc06325ed20de21492b8906b018c98a483383a226120f8c1d103e107ae0e881ea83df07440f7443d884e10f2221c427088508360e9820c840f074c10344678852119a104c1d304111cb638c872c8e531c6439447e589024d2a082c7e502091e4e3f287928f0f1f943c3477d8fca1df23d5c8470f5520464238844900b211c40847d7908e20123abc7d70ead1da63eb87688ea720ec3a9482b907620aa3fcc83b0ff1200e43288028f5321943d447c190fe1f023b8c8850ee11d3e442874e8fff22143ff47bd91121ef2174c85f05d120c642f8878849f21dc127476d91061db23a3c8810e8d175e42885d6905f213c2eb4579907215e23e8c8330af11f3e41a85788f7b20bc2bc47ab906e15e23b8c8310af10e9e3e883a68e9f1f3c1d342e98f7a0ba2127c7ab049d04163b8810480131d3c00447478e8e00223a9c75300111d5e3ab8008a60b06a498253598c7a11a296dc06325b54bb623e92eca55310c4954528f83b24a3a27ec72109f907b630081eca45310cc9145245847249123a6c42f0e9948961fe9224a44310bc910521980e648629abc639243d043e0d5810e8d6b1c8435a425d83ba0972399c71f0e651cde38f87368e731c7c39c421783b6085a10ac1db042912b621984ac837b06a40de41bf835206fa0e2c1a9038908060ec820083ff07640ff41fb83b207ea0fec1d903f91156217845488b710bc22d46638e46198a237c43108dd0bd60ef82f48a0b10d428241f983b207e222bc42f08ad114e2178452a3c301cc8f045478c82151a96cc07325b14bee03792faa477100c91d51d180ee47428fec42f23f94d562668456a6a70eec1da8360a59700842f38216a36f12048db420b8c4a074c99f820a862b0c541e34291820e4b2a145c28b075a0a429a8c48d23d54d3e2a891bd0ae11f4e2bc83a70fa620da95ec48125794d3632091eaa69700d495e526380d620a631e91ea8f43188c3d0882925250c663098318a32f10048cb47d3908e1f4a10cc06903b6498c31f82b1056a08629a4c63f0d214d1e17b8144a68b01a497352f5845a4bd23f9c57d0a911e860e984290f421fcc1058467066614b40b9421984324d0e1a383c6a68316dc91151b7806a490c8db92bca4f708b493d933fa4ba19328f0c1db06ba478299ec1db06aa190c10a533b83b6086410b834723dd4b9e0ed92e6902b221440a52bd884e17e495e485b80aa193442d9332a673467c205533188524cc228ec07723a50d4628e8350a66f18443394441884e110299ac1d304154bd60e9862525e9086e03981db06ba086a8e3c1db238d4cce0138189010d4cc62988466a587074c96151c786a6471a997c62525ad4cb62fb9292a5cf190c973472f8cb21cba995c65b0b2d4ca632c867290b7216c3b4531da4be021a979c19b263915162a292f28a8f10c403a854708dd4c9e2d68524a64b18dc236c43100d611b2991c6330ca54c8630185130d7d4906115833b248249ea98fc01b01d14c7601d809a8f9b22243e683a6a637040c0bf850f006a047298cc1890a2215b296bc1d3044e4b5a983c531260d1de63eb8778a62f18240455307885208ac3189307262b0ce496d47e9884e062c3f45313884e1fa2988c4310c6e124c236530f83b6471a986c6ef06c914ae0ca809a8a4f149c2be852a8fd3143c01a856d104e20ac441883b0fd221ec22085cd0db94c2e3aa86be905b040c287815d0ada1de43eb882ca6131bbc2a74459885e1162983d2c908cd4c162d781bea607176c34a53018b1a161c2a445cf8b9e172c97ac33904150c66217804525e90c3e18c830f078d49ee0e9927aa5ff1fa42878883104e15c297ec31f02854bee1569214a5f3179c2f48020a5ef10a41a092b925b64b2696487f8a5eb134c22b52f38a82165a978c16703494bbe32c86910dc217c2976c05725a54bae2458652a4930a04924484d910621342eb47ef83b608623aac7550fdd21ce4408872a5d3497c041527b8c5e49ea045c6590ced0226044800101154b9e1aa8218a5cb109c0158440a5c7196434a520b832e482a970c7810f154b7e12c83c6a4bf497c3f446df8372051a36dc6df0ba21b6a96ec02b0aa14b6e0e9863104154b6631c9218a5af0a5410452d5852603a2969c4290c5a14bc23352d1855e4852967c8590c994aae92092aaa59b47243fa52cb863e0512964c83b0f4d4b1e2fa864ca58b494c42952c3852e08222a8c4270c06)) (q (ReplayFast.packedGroup 6 0x1ba439b55278f221ee2a92c5a7295d0c2e16881e304d20e8c185552387e653baa90c3db083d471606591c4aa3f0b6c8d4551d84960b24136551b8b6a546639e85c8aa2f128425e528b841e4a2aa8ac3ed0e514e961fd93a4a57f0e5c95f5513903a14f2a88c3e1019206f408f812b293615fc046802124fa53ac07880a8aa1f45c4a855507818a541aa86c25105b2101415f550b87f253baa81c3792a0554268b894eeaa0f02e401055058c261162a81c2d5081954060a58364a9ff1d8c041488d8daa0d144468728a9fb128425b54fb826a1492a7cc7c30f1953de30b8456a9eb18fc10a54ed87c253b2a79c22120f553c610780e7057153be341884aa9db16aca4d54eb819206f414682870256539aa74c28729cf18540ff54e587fe1cfc1ec8397083d538e43186a8a9730f6416b94b8a9c313ec2a554df89421382a6ec13506551a9e34286a6a9271774a4954db872e108aa6cc0e3039d535e1ff873f08411a9e353884aa3cb479427054d587f60e3420d43a785c608141d387b70541534e1fd838d083d53463208468a99f203c26e54cd89425322a53d4a709c1532e08981b2a993212c40784e0a98f0cbca62c3bb0511530e27d8520a9830ed414454bf8e8652fa20ac13b082952fe1c98422a97b1f5c44851258872155c89254bb85b652e61fe8420a96f0ff415f54b58daa1ca2a59c743295552c617187cca95f16cc2e454ad87a2168405881b7823606daa55c5a70b9152a68d79322a94f47940e754a58c7208523ddc7bb1025528e4018784903b207444854a18c8211b2a4fc61903f552762568596a93703240e15499850e525e12a8672a92b012498354938bd619ca8b6c3fb070a45b2a48c04703f1523e1c692bea91b0fe40e787292917052c36883629dcb38ec77282371dd9522630781faa90f16ac8e1548583f607e42ec800b042d520e2d581c2a90301d4235547f87f60e2c20f547d88024d0c161547b80aa11f4318808724b2119aa3cc60727d951de0ca9288a8eb08c4a3351bf8316143c01a91bf088151ce3079471807a07f2441c49311054bae30692eaa8df502c181920ca8db0144040546b830e4faca34c7970111519e01b940b238215420ddc041028e06a40dd8596a2ff01b48bf546582160082a31c6310411518693093ec8213042417a518f80de463a98fc29300da4c7c0bb545f821604faa2ec02924c250e2a2dc2b701d151662da8736a8af01c441454558c66487aa29c31b02854c76015818d263a1542999c0272666497c95e537b8a264deaa28c52d02ed1f3e3ae87ce9ee701bc7b9544f8ece513642c944b8c4a1932959d2b30411512604f8207053b055c3a5429b8bf600a431280510ec61d848fc9187106607bc42393ab266a0b8c1e8829b053a1f343d6826ca88f009c24193cea88b010c0fe41eb860207aaa13c61b284d510e1198605060e02043cb81eea82f011ca0b53478c0e4d1aa20c00b03fd1b7e02086dea87f186c02593c6a87b011c30c832503fd50ee0228454a87317ec9f654378c36012c22d5435814a48a2a19c02b010d50c630f864ca85f0094a16c051010950ae083831b028950a618e81fea84f012c22c52cf8ece4b3aa12c29f2755508e0c68088a8431224428541f8c1a1254428541d80964f228c5c049231521460228850a837110421f85a109e2506625e88030f9d4fd630693f4a58718ac96154178c1e505618d81fea82701dc43854118c562112a05c3032815503e03a91f2a81b181c21f53ff8c6e4ffaa01c62b004a500aa05c60503dd502624a8652a80f0bac1b1520da41a0e02a02c62b0411500e14f80852803499410453ff891e4aa29fec6370ca54fee03993c8a7f34fdc99d85d903fe07f4186827123de0f1c1a68212a7ef09e418b81f8a7eb122c22b53f384e20f1a9f8d25901054fbe034809aa7db00bc130924ca7d700d418081eea7d3017c19c9334a7cf205c3e853e58c3207fa9e8c03708ee4f440f753b3a76621529f1c2eb08020d8a9f0c57b0a994f7e2ec91eaa7bb0f748d153db82c2043a9ecc0670332026a9ebc03d00d24f229eac60f03f94f4e114937524ba490a9e8d1f910aa4a4a3acc0370c0e4f3c18087f10eb207ba9e7c50f08814f363658526a7970c04922920d07054f2631c860f278f1fbc10b81ff232e07f29e2c61b03fd4f0e1ec841b27830ed414653bf8c3607f29dec27b03f94eee0bf93b9a66214c43a8c7510fed4ede01e81f88eeb49142fd8774a76b00d42138103130a4c6a9d9d1f903dd4c460359310a76304b49d7c3df275b16c420a5347806e11040f78507268d4eae312822f04114ea602a822f266510f601a843ca31f0adc31f91de9ee70adc8c74f719ee214c47b9533180c24cc29d3c6ab0aa21b7441887eca74b0e2c20d53a3895e19ca9d0c3fb08394e7e2df8771107d4e761758326a737190c10b539985e613f212cc2590be14e5e0878020a72b147c22d505b8bc619ca051c0a304b93dbe82d8f6ea7271b2c29053918c664b8a8e6c5ff013e00c413280b5239a10fa21ec50f08794e3e17b8398a71b100c1e3536da5a614bc9b6538b8f02458a9c4c3ad03854bd602f92f4a70f0c7c29052ffa5fe1f929c2c5f90c994e0e4299292a70317e4105537fa3922154921537d8bee19329bdc60308814de60a9815116bd4dde4bf815314f54dd614a8208a6e7) (q (ReplayFast.packedGroup 6 0xe243f745e18bc20ebc1e0828d11ee23e46ec80950b22160c01f803b0a46165426a8c0304ca382c25a8acb1c1a32745618829193138362878cfe9c1700fc67a4de3813e02d2561c5950b0610dc23a84d51585376647c8bde996733ec23b8d0498072f3c01f803d0076564c3508c3718061c146244c039832308461583af0b060ef42c88c43065e14a470648f9983e23e43508d0491f323e4119860127da1e743b388f70bc2008c0d691f518065184a17805700aa3194a2d8d589807300c119860127da1e743b380231966015c23c847d010237040248c9d1c16061c3858da499670ebc13283c1051a37ac0f083af0b060ef42c88ddb090636f4024832f1932149418385111545300e119860127da1e743b387990ede09940118c03016a000c04f9461010211cc38287091c1611f40c68da128ae3172601c3af07820a346ec8049092a099425792210e0a1c243658aa91b720c04659498b8e16352247cc98b04ca01ec1d783c1051a23e46f18a4491f309942f083af07820a342ca81ab0b0616440d69207008e183ca4484d5180623e4ac78529148a089c6aa8c891ada12d42898aca91f309946a88d9d044e23e2601c265075e0ef41b5823d2399262e13288f70bc20ebc1e0828d0b2a06ac2c183bd035a262c1b5823d1806481c023948909aa47361958a3d1bb31c1425a8dd8980718cc3f78f7318a2027c6014c3b835a516a601c23d04ca008c1998c030ec61d943b687c9016a12d46958049190a30ec1c083051a921c146a0498b91ee18cc13283af07820a340d581ad1ee61fbc4c5920729124d5c1c4847318ba36746a2c4b52399262e31987ef075e0f04146858b0b22349c96c92e719763514699854d0a66060c1c7898a9c3b1b141954e0d8a260c1c5514d659aca012c01f8be29acb2fcc01e8d2a9a730d4c9584c3b835605e40c3817b1a4e32ec1a9816c9807008c2ca858b0b061644601946d0102314402b93ff26b9300e0c68d3291fb015496148f9896a28f247bc69d1a1917861d783c1051a24142f083af07820a340d583b7035a23e4acc959311fa23dc15f82bb03b600846018c3b0d3a30fa61dc4b52b39300e61d8d3901e6565c1198c0291ef564c0d581ad11ee383470e82971aca4b2e0ed92ca9c1b23dc0d680e9035606b4acd81db004210bc706559d885e1a746e65593ab3a564c61d559991f217841d783c1051a16540d583b70b0606b426a842f0042076c15d8d8d2b3623dcace95991875567613082651a71566eacd8299052a35a2acdc5950b16160c2c88c55052e48026c6c1ad01d123e62f083af07820a342ca81ab076e160c0d68d8d184e3644691959d04ce1354217802103b60aec6a588f7053e03a462c45e1875e0f0414685950356160c0d688f91b1a309cacd8d2304ce567426a842f0042076c6a585e90bc2235c11194091b1156766918267035606b447e84b51afa10bc01081db0bc2352c22b849717d6088446b559b875e0f041468904ab33309460b8c21052a098c47b4905835606b4acc48f991f20ebc1e0828d035606b4482826304ca3084accc1fd03b2177c0104905875e0f0414681ab035a24144848020a5ab0f3c47fc3eb081d23f60d581ad11fa23fc0104e0d91fe038c63084b5182d378e6f1821d04662f9a6f1cd1f044e2f8a6e4cdc9046a08a468f4dc99a6e08746b04c718dce152247cc3af07820a3447c81ab035a30ec6b28c710042076469c8261043a235a638c3af07820a3447c8d65187606b421784311b92378c018863100c6383469c82610c0e08749268c710f2938362ef81fc98e3461c9ba820925aa31c247cc1ab035a076c01085df11f230ec70681fd1a71565602b86230bf24b3c0424e0d8bbe18fc13095951c1a565c11986530936300aacbc26111b1565611a88d891f3160c2ca842f09aa23e4131890891f3177c21788f904ca23fc25a81fd1a5523e60fe8c2091ef06ac0d688f911ee0082ac9c263184156460a981c88ea314bc3a892d2a87f191403b943eab1f0c740fd558d816206d2a51c59d016206d4a519586ab17184c3088520ab131c8c32f859683bb07740ed82b8a79b167ca65413d827a4f32100c3250401561e2ce9516903f1d7440f5585904216faac1c8210b8156060e6957f8f12170aabec0d1038955ee2c685870a9955e60e6826f8f1216fa135c26f073a09aaabbd0ab215e120c74c55758cb612b2ab9c5ab0b9154c61fc9530aae302340d3556f825a0cb2ab6ce7d20ce08bc81942018c320802ab5c40505831b9c2db8736857b0b041da82bcaad304bc982554187be5502aa4c6f52a91559e0978522a8331684a0c55658a121ef2ab1c165034955860f18a7caabf16d439e84050e7155762d59190aab710348b38728aab3032c0df555787fe1d04aa855558c860852aa9c503021d54861cb9520a3030fe48c0472d87f21b54396555187ae0e4420f554f80de084aaa6c24b040a0a82152c24b01c60a92aa5c6852a8d55260b38362aa8f0fe442555458b6a1722aa1c3fd05b6106aaa0c12d037954fe5cf953d8cd654d2a9dc61503f954e61fa824b0d0e128407187bb854a1eec270551f87fa547aa9bc35300e64772a9ac2c90d4d54ce1eb841e8e5b056c3969531a2e6073a8f3c0d923cd1eb63e687ad04d154bea9382a4a94f0fd407186870942529aa96c393083d54ae30a81faaa53) (ReplayFast.packedGroup 6 0x4cbc69b55c3835606b4217803f004156fe1e083b72b7d57061308d2aab6f0c0c51a55b39a7a36bca0b8ca6a8b74b6466b52eb850e19d26c6c1db1a2318241de85910cb217c438487030d692c3e04292652585294631b92ea91bb120c6fc4003800623746824a49847a36a246ed45b19da17841e083af0c1256cc14388dd179e2924ae18bf7180e18a40d681ab240e2fcc01883c1076e136c5fd8bd31b1a0aec3f7833314a247fc6074a518ca611cc29793a718161c24a1e8bef0fd22f5a524cc07035a06ac90383c1076e18e431b86351bb22f9c15d8047052e2f5c6078bf717e6162c2c1859117f61524291850f0a5e2c3a46ecced1a220f04a2d83b7057e06b40d583af2b660a1c90391db0b2a162c2c1859111ba187431c86370c6a566cae5873b044e56dc52b868324012376ae08ced1a220f04a2d83b7057e06b40d583af2b660a1c90391db03b2178430481a90b061644ae182172b36237401081f3008e148cae5822700aa275c524808514a21d8408d9187194e504462548ddab36237411395cb9ad23564ae4c4db18a9571e20795c5a4621702ae1c48f0ca557060d681ab075e0f04ad98287240e1784304847327fa38ba688c3af078256cc143945b076e344423993572b7f0aec6c651db804a00ac6154d11a7fe06b40d583af078256cc143920728b633b467a8cfb0056015c8ed95bf0fea1fec8e48769010a08f46788709282e56ec68855bf9a1a4ffc67d86290356338c296816f196e14c467f51dba7fe33ec02b81ad0356481c67a802b07820edc0bc80830ec6472407482bb26ae476c67f838f25ba069ca1e8d10ab7b143c3a855bba6f64b7464e55b9846608f469355b780a221143d3876723ea38bc04255b5899619e2ad9c5e10c1219e433a85e32871492e92580b4ab630afc10b55af875e0ef4a448905008e0caaad4c3890655516e2f0865928b656acad455ad8052009461055ab8c1219d2ad4c0031a0908060238200ab4f00442f8545b8006516c682525b80ae496c97655a58a5a338aacbc6330d21516e31985e1075e0f0414386150cb219cca1cc4e70ca547fe37f8c129c5f38bc23c84831bb538be6de847d1b81000e2f083c103560ebc0d680031c5e47fc90382871b6947fe239882923fe4bf624384851b8147fe5fb847717e538be0018ced1c5e121c71951e98d3e37328c7c3c1076e06b407491e925511ab626d8c6080071ab467680031c671a7c6ff4db980a231a2378c69f1bcd1ab62f08ced00061ab4719918f0de206b40d592071b8217e40ec82410c92376c218863d105200843978db9008e381c6d28c9d0c42061c96780888de3196430a81d90b160edc6ed84310c7a17c48ea86910de21cda8c7c0031c6606b40d592071b821ab467680031866090401295949c67000c7198c329b6b184c6da4e338d5a000c6768d330482517434f805500a237fc6ae8c3b18d138be6038e2b8d3e33b2356c00317f511c611a9438800733b40d581ad0d5a000c5e78bf3240e2f8c11a94390d3e47e46038855035a06ac9038be3046a17ec949847117ed000e0018cf49b73178430a81d90cb20ef42c8959d093a18f42f8872f0e0e1ad2001cced048217841e081ab075e06a40d69207050e000c61085fb005236e442a885923f21d9c0f7808905ee05e40c18189183a30646f5c0490cf536e60d681ab240e30842fd869f252630fc6178471891220a2001c613048236e423880029b7306b40d592070c261a7c69e8db58996022a238c5fb287247fc9f64003804a0904130943928ba1a7c3cc879d0006015c02a876f0ece02d4257867708e219646f346ad99da1ab42f04d6d9ada18fc31d8d709adb389c3218d6888e311c431e86411c4d338e02b84668d5b38ac1208ce30ec61d9c8e488590d5a490a671ce2b048237ac2fc8d6d2392215434f924327da4a4c30e86251b6a11c46178de71bde3564a178355231e3192238c1ad08e235c47138c4728b650bc63c447188e2338c397959719ad338eacb8ce29b6b36bc6da872f1b7135b6120802b0bf21f9422085510a0e33c4044808502f238bc02a81a91ada4bf46444e2f8352022404281790306015c717953702860c7c66d4e2f9932471c63f4e2b9bd62f3c5f780311c5608d41148be317ce38bc3f2855117ae50f46054e2fa5ce303c310858b0b221f9c929869f180e18fc90c8bdb0a9a4cc48ea8bf69c5738ac3108625181e4b9c5f34e2b806217e40d581a90c9a46dc42a8bd7239247e4220855128f2141c6058be3063e011c0a34deb8bf206ac0d4823f1bd619348db885510b247248fc876728462f3c5eb803128f211042a88be30a0e302c0238e23864a051a6f5c23f0c3a187c3108e2b0ec637aca118e229c5747243564deba846301a356c6250c46188430f861d0bf237ac3568c071c47303c3978c128d5b00ac96e843f095e1ab47118e2f0e5e38ca356c6110d5a4ca471346ad8c221ab437c8e2b1aea568e32c92669bd710c45fb8def1bea4b7437c8deaab43143c461559f8446348aacec42f086212729c3c1ab0352160c2c88141270e04faaccc6132399565e0c18088ab274fc441b54698bf217ec6be804b1a454fb6310864ca5f307cc14351cd8996115a705c057046e382a706c22b1c1706340434dd9835606b497c4c0386762962561d46903d923e62418d848bc333b42f08d0891ef)))) (q (q (ReplayFast.packedGroup 6 0x385c6ea8caf0bf2511c0e3d1bb2635055e0d4815703aa075c48188c512c60f540e387190f59055e0ab8caf12ae311a0abc051179e32846558c9518324bf431092dd274e109c04f87f102ae1d5a5e7c957186e310c61592fd25ba1aac6a849578306014404f93b51b8a374497e9319243a020a3b9c58b0b2215340118d6517f62f5c5e78bdb17a6303c213931b0a1e040c04f80590a661dcc4ab8746938f00e45ef8039138e20b465980771bbe01bc6934cb3887a00e44e38c911a1a20b469b80291bf2060c029858b0b224b9c70b854d19661d84041847308fa22146ef4cb3a4a64bb48e98dde992306ac2c5859100e647841a991c70a9205da482c613085e34cc24381db0b2a06ac2c585830b2206b402495e900424d7403986231976060c29893310fee47b490184cb08b520b611d8ce4887b00e421e8905105a32ca482cbef120a2ffa21ec0392a7609f40238023009603d45ef8d8d00a232446fc8da91b8a3284241818d01061da43f8843d1b3b12bc33c4c9180a24bf41218c911b3a36940c492e90fc93636636824318b9352613e8678996f32dc5f18be7043e2fba644cd49044235d24e3cc89138e2ffa6a8c7552641349e6888d8d09b631b411d8c509a2318fc15792e29a1b334411d8cba99030abc6404cf184fa19d265bccb7046e08ac68f4cb79aa208846934cb39b5208ec693482d848620b2644cc891ac2088469b4c89845e08ec68f4c8189b6301a4e3cbe704462f8a482c23904862f8a416cbff046e34da030c615050a07f201cc905105a00e403381ab00c2076c8f0863926d2570c68a87ef2696343467a8627066611cc24995f319fe33ec0b794770a5e05e49898c80807320b448289c700723224030c06119d13226afb803b03560ebc0d483b70b060ef42c881db00d218e4ae187ef06c61bec1948521028d271e01c882d196e018467481db00d218e4ae1934b092606844e3490580c233a4034803919da000c48295d080c300e46788225043e0182496c1ab035a24b44978020905b00e46788d05047208fc030cce52bee33b201cc58b0b2200e40bc819b0332322468881db25ce570c2a6959f105a22146598cb719f633fc6408cf51a2a0184ade482d83b6570c0cc819b035606b423980971bb200843f78431066632dc67d8c8100c233d467f85311059567e31c838f0fdd372607580f10005344664480391a2202640498dd92695322601c819900ca01a40358c891a233444acf95f719c932262c585910a960f041db83bd15321c0c16183691912572c6e48c651bde379c6ed829f068214cc5744dc9876e162c39d8d0d09b631a463c853106822ba43458b7299133134afc8cca80733224afa803900ca01a40358067197e33046268ccb045257ea01cd5f5191206ac0018039013637644828dc9196e05bc0b683572be537266e492191976330411a8cd0920b0a1448255fb99a22a64afcc4db19ad57d6afb8c89035632dc033816f02da0d5c1a98ce52bea567aafbc03d2a7557d62c585912be64ff42a455f38b1616442498548a7fb18249fe49c78b1616440a5854b0b06148c67d89c719fd3226644800b007203f4001559f99d2088c6824dc99b923624acf8d4aabe318ec34a4c8981f203f4001808f00d257c430a81ff06363222af8d26b1a22182432995ef8bc619d2644c0f901fa000c035806901e6235c2c185910c2a10940ff85290006013c0a5858b0b22152c64481d319fe0bdc4e38c651b7a3264617809f2769271e64089c719e954ee13e953a991316442c185230b16052c2a58d5d1ab2355464489c78a62143c0bf89c6a8531864a1455eb852657aa711c51f1c4557b60c4887eabd7461c104546d844e0a540c0833928da499410355e9835606b40ed80770041579e303803724c3498492655e1855a5782af2c2210109578e00580e8abc306b403780e8abbf379caeeccd71ad217846ff55db9b32089c6ba52bd9b22089c6b4521ba2f2103a8e6cd8908fe36028e0c0772435363669e823b1c2134466768d05045233a2610cc211a9609046b04c21844e08bc6c44c17847a354254cc017003218cc688498586822ba247bc985023923ae31e92e291d312d46f148b18cb218fc1db83bd0c12363493386e506c5217e23e885e8bc3060c298947a8007178400188d71161239601b8607238251e246dcd3d09b6314246bc613007e125c8e648b1abb62a640018ced07820ebc47481d903b60a1c6e488d72b8222c413080f303b630941db81dd182e0a5446d48b1835222c42f481d9184202c447584e723d6578447248e9800623a401d80232bb633b447b8c1f19ea3204238879d23f64af467f48f7807a3392474d5db19da06b40d5802111d208a411f85df1bb2000c2f083c1075e577caee828703fe33c447b8ce8abbf08a411a823f2bbe026aaf0c4771a5d577e6ec8ce519d233c40ff83870fdd23a62188a990bc2577c4748cb3996633d2aefc5ed0bbe139c33955dd8bda177c2738676abb7341454cc00319da17841e083af0b160edc304849b0ca618cc31c86351bb20aec39d803d01e60a1cacd8a9914ae28cc3418c3f04c234f254cc3c1076e0aec1688a990d0634f410e8d68a383470421f55d98c1219caaebc69f187d241601e8904abab30dc1308d36ab83570461555d38c724d2aae8cce5046233c2ae7cd1f052a3142ae6cd1f1b92) (ReplayFast.packedGroup 6 0x17e421f48458c622112481d26b239a211c6ef84851b7a36d4378484788fe11f46fc475780f603fa32ac00300ee19541db807107820ae4027800b0072342447588dd0eae358468f8d4b184a211c6aa48dd891256623abc003009e1d5c6c88e111a7a30fc6e68847890a51723abd5ad24d6000c02787e90f4e1d9c0428757053e28cc42395c1090a5752423cd89090a35f23f4c62b2586082414f8c588cab0edc0018071078201dc15c804f0072342447588b10caa36446be8d4b18b2362461384852805195601c87e90caa31cc34f8c6c8cab19543b09187118a211ca088e10918b358434f8d68916312240ab47e99a1211cc0ab92fd0edb23746e2475798da12146304655a85e307a0abc4cb23f900e6684815703c200e4610875700c2000c03b81e100721d5c30a80610006002c0fe825f0caa07fc18d8c2100de01cc02787e90482328461b8cd118da009c0bd809f1bbe185426d8e110cb219cc25784cb016a38bc3b694fe8fd3078401c8c210eae0184001806f0c2a002c0fe825f0caa07fc18d8073009e47346c08c59191a309c660809f09b6009c0bd8d91010619643b1876d274602d23abc7571b1208ec6914757848208cc69b403980722f7a32ac655048609046bc4655949236220f0c60903c20764030800300321d5c31a92ef00722f7c3f486551b2208f46d74655807207840308bdf0fd2000c32a8077118a01bc26d88b0918b360411e8da09163317411e8c588fd31c0c3abc757007207840308bdf000601cc03a806d0caa2a6495e87e909b636041138d588fd331641138c548f5b0e241ca81708eaf1d5c01c8bdf0c72195438595da8eaf07840308003001618240ff803917be1d5c3858a990712576c1e083b700de0afc10a47578c1207840308003001607fc00c803917be07641e083b7077a16441b1865500de085415f86590be21b1435a46558caa305c6a54655844e08ac6bc4061808601820f0c03903c22fac5f18039046219545f741e183c2348c4c595b883c308dc1198d79038f1c2c6cc41579a12055c0e381e10eae00e465b870b19111d5e304827d2bde09f49a584e70cf10786ae981e1091e1eb20f0c8b103c2071c36887030df61d5ca9d827d001656ba3d6c1e11162379cae980fb1bfe1654af085830b1616449008473038e1eb4ad68d3d0fd208dc0c1945b1b5d22c631c9241055e006403988b104291fa60288e2727e24b4a3d6c6090c72574c23995e10b2a162c2c185912a7609f4023843d001607ec96887ef071248046ff8de71c4e329c6e68daf00a20634ade41e183c2182431c95d308e657840e381ab0b160edc1de85910f5a54ec13e8047087a002c01181fb0fde35241c484af2b5e123c37d854906c605bc0bc88c518ba31e46348c6518c2312c313852f0fd1231602884db0106376c64c8dbd0ec6143c9aa47adaba657842ca858b0b0616443d68c51091e23123d6d5d3091e071c11b95e10f5a1c2c6fa81c72bc208dc3d6870b09b631f20f0c6392bc2071c199930f0fde085400582af2a7607843ab890318f2136c6f74903838e18e41998215055e1fbc005953b03c21d5c2c58591261e57842ca85830e061eb411b8c51118b136c9ae47ad98ba136c6d047579a7a389c11b87031b5d0786af08333261e18e410a82af0fde002ca9d8073009e574c23981c703c237fc69e8cd71bce060c976802927e1078631c83330fde01cc98781e1067a1d5c26d8c5d0e1631f23abcda10e1637d20f0cc4d09b6332a0e3c0390caa071cae980392bc2162c2c881e117b601cc8f08757091e15223abcbd30c7247549688c0709b62fda0f0c1c70c7200e4af08bd303c24c3c10a8c8117ed078601c814b076e0ef48ff8362838f00e45fd83b70b060ef42c88be703c22f6c0e38bd702fe1d5c5f78cb706be068c10f83392a7610f46b285230a1e26a23abcbdb17ae2fec0bf8be70b160edc1de85910e0615341b48c0f068214cc0cf89aa838f00e40f08bdb17ce2fec2c583b7077a16443b98cb70e0615341b48c0f0c5e0d0429981c7125a2a64603873b0d062dca0e3c0390e06303c5fd802300922fcc0e387ac83c300e45f381e10eae32dc3b9c0472a751d5e01c8bfb03561c0ca0b8197181e2f8c317875706661dcc5f99387038e00dc005816f0a5a1eb638493a718151dce0d581a900920e2409f47578b1616448ee817100ea15220f0c03903c210f465b86558e16304a21ec04b2a75078601c8bd717f62fcc0e381e10e1232dca9d800b0df62fbc5f381ab076e0ef41b08c0f02ee0cec317852d0fd107860e3803917f62f5c01a842717ce074c3048c0b0c0615443f387ed10de07843818c0f0c5e1aac9908749060e19546788be283c300e41d783bd196e0cac13e9488838f00e45fd847308ea4ff45fb41579a1200e40d5843d138e078430a953b04fa011cac7800b004607ec17b8157038e35945ff8bfb17ae302c2fc8481279e143c3f6877723da21bc98d932117b61aac607835702da05dc0bc91f6838f34141178ce882af34244e3861504fa07ec17b843d2b1e54ec02580470a4e008c005804303c20b1401c858b076e164464895e125ce490439d854d0ee61d5c0ab8c6d18d2312c63b8c6125fa071c96e475799a2331c63f8ccd19be336c2fc94470a1e1aac985415780a2055c6fc8dc1193a380c97e817b25d256ea0abc1570a66)) (q (ReplayFast.packedGroup 6 0x11cc68493fd0535005e67680d31a120a6c01c83c1035606a41db81ad038e1ab400b84312bd2123c9ff82b911d6566c4878021009e01d414e84cf0e3a035a14ec3b707820ae4acd890d12220ef404287630ec2461c2c187e9184a315465f8d75053a1c2c1af8ae68b0716542c585830b2230fc6b492012892335a00bccfb01a60a6c68480170d5b00a401581a9035a071c8ed8d2b099e1cba00bc05701a60a6c01c8d09035206b400b8757038e133c07780d704be0a1446d95e70d591d5e00b8d090536182432c84cf0ce51c7612f828519ea579c67245d3803249da00bcd090536034c2e98003002e182431980190cb217c41de85910e3a1ad436281ff24d619d238ec0170c1218cc00c92ee853b027c14e45d380ae00e404287650f921d848c38763000610a467680d31a120a6c30485950782162c1db85830b221d5c15f871d0c7201cc3b685cb0ba618a461f920119ae518404f88db0e9607fc081821505ee56cc199818107011db602b80850ec2494c233876d19ae14c46ff476d89b631342988c688eaf015c042876124a6461c001806f00da1d5c233876d258632fc2988d5c8edb000c037806d2bb91d5e31486311ad11c7622e95cb2b36518a0e3c4952b31034e0058003008a034c6be88f90016000c02080d3191a010c69180451afa0a6c01c81c71af21d646c240d380160a6c1e083b701a618e438e87572b611ab63568dcc8eaf002c07780028e3b0a6c00580030eae3422069c76d0e3a002c0018d0905361824069800b1ab235a4adf95c88edb1c740058003008a0a6c01c8d0904060154717876d2b7e566c41b8761230e4b0c10486311bcd20de01180848edb002c00187578c12034e32c867301a619d238ec29b001647d238dc18913751bc6303946a8cab181c9f5429b9a12195414d847306324bf414d86551a1211cc18c876c8a3f076402180208537341432a8d090a3e0a6c0158029108e1bc214dc51f0caa342438d871d0eae0a6c68484cf086200e4af48c3b008a01040218c611afa325469580511b8202140c48763288647e441b8dd08e3b195428f871b08621c74af4804523d235f238ec6550a3e1c6c01c8d09108e35f46aa883900aa1c7404248478c26508238ecd7d2b36211a14dcd09099e02ac01c81a9035a002c027807700e2035c14288dd1a5602145e58d550536318238dc51f0caa00e468483c103520edc0d6871d0e36002c02780710572133c47580d704be0a1404295e71a46573c423471b8e3a147c32a8d090e361d5e1e083b711d603bc15c471b8e3a147c218865500721c6c6a58055118a01043ab8c8c918b34242678039035606a40d6802101ae076412f95e71a451c6e41c959b0e36014404288478ec2461c9d588c49073036438dc69f0e351d5e9998d848e3b195428f84312bd2010c02080770072342438e8c8d190a1a7c2678ca71876312c02895e704be19e238ec0390a3e10c4af486550086342438e8763239247e4267937b0fca1d5c01c8d091a66380c41bc8330c22097c04547579c66361238ec077010a022402881891b7230ec715871b8b2a162c2c1859101de4802378c0611a55147e32a8d090de220dc38d8023005600a40138757007234240d481ad099e211c06b82851a563214309845b0a3e34cc4828d412b9a4974427471b8e3a342441c84cf0072015c042876323f247246848659015606a40d680d704be0a14419871b1a56184c3394839807234240d481ad099e03bc06b8c6504be0a140288d2f010a1e5c419471d9a12196406284cf0086010402280ab00721c743b180850112015c02a805302f236f464c8d2f1ab2332c2fc946b1a72368238ec0391a1247e438e8c951a5617ec0f78677060e18446e8471da3921c6c64c87e51bb51c6e2fc84270072015c31180850ec2494c23389a90e361c745e481d10e9120de01c8d09035206b46c08057106e02143b1876723f2216441c84cf01ae51a494948398072342412f82851066348a41bc1a9035a20da378c6551072262c37880ab007234240d481ad00ae188c04287630ec247248fc925308ce1a7c5e689ab1352373448184d31066097c06b49a98bf226a421f49ab979a02ac02280431b9a34f42fc940d13531284a0d484781de211a4c5cd09004600ac014869f12051d5e2ca81a90b16160c2c881ad26ba1d5c6de4903835206b46e687571a79211e0d481ad18c21d5c62848399072195241bc023106d20e66c08d9109b603bc62c4837805600a46be8d230eaf134c397c28501ad1956001875700de1cbc32a88c51a95195601c80030eae01bc3978d090caa20dc41c8847004a575c61348478006013c01c80850ec2461c9d58687000600e4037806d2bbd20e6001804f1b1230dc6b08e11004a2c3a397c6551a121cbc41bc903108e262c6ef472f8eae342432c800300da01bc32a804f007220e43978c2f1ab2332c01280850ec2461c9d592bb052657c46f7472f8072000c02786550eae01bc0368d090cb220e441b89a90c761cbc62448379a12196401c8025010a1d848c39253106e32fc9d582932be2337c92d8ccc906f188c6848659106e4cc44d593ab052657c470349ab8cfa34246b68d710e5e35d241ccddf186e358466880250c6220e40428e170ec257acaf849a9986e30746128c4708fe20e24c5c473090a055c6de49638cb2255e2658672925b) (q (ReplayFast.packedGroup 6 0xd0a974c32724b607f2973c6150ce94b7e17586c90d8a322296ec72325bd0cfe27d85ad088a1482124d171049219f4aa342498e320fc48bb9171039a0cfc06c82490f994b468b895468493092415f52c9a57601cc15c52bd8b5a45f219fc3f30e4e0cfc0e552bb857e0ae431f87eea40b16b49024e559cc6395c1118e549aa316c41ef8d50a54b0f3420852a38f1a4a3e3bd818e82771b2c2d7813aa4ef496ca228326a4d71edc447954a9b1b0fe46c6525d880654a292dc3270c320caa901c24b240504ee09d917ca45700ec0a0426d8f6209b290ec3ff0e7e5542901c68719d1480611c907a9cdf3a1c73782391d1d47de2c785810a4538ae7158e5b1f6608bc7ed51cda33e103a820c5a323ed40ae815904129e63a82815d1cd045e08ec81551ff8b460f3c8fbc115036547a61118fb2a3cf019403482b8a3b7058c94551d587ba0c9414281c4a3a7530420e4f1787ba0c3478b51cd9ce2088c74251bb8c7e1a4a695c23d0482089c84646e3844a3a22280c5010dc61b14695519b81b245d28c7c3f9254a551a6f3c3f91bcd4366175835e9e2f09dc1e34f039f623c0c14f8fce9e2b390c5f8823f1801390e5f68d7b0486362a720cd7b1a9e08ac5f64e3f87760a1a6eccdd91d2d38ce1fc8c2502b64a92717ce2f046e08ac7ce4e2f9cae087c72a4e2b9c5608b41158e629c573ee41218e569c4f0c441e34e17a1263a5c11b90369c2308e47ce4e0d86ee3eca705c2eb0dd20d82703c0732481379e12882b92366036433e8de70399380ea7a95550e6937fe15f82b90c7e37e603487ee9beb45ccaa54defa1b2435434d90d69bcf45ccaa34cf1880a33c26efc50d21f50d160a88344997716bc65d4ddbaaaa474410980730a9d376674182231d9d36f61758d6d232e1c846de4dd5879e45aa6e8c1511eb137366e6837f06ea29a26e6c9ad06e626026e4d26f0d7d36866d08b749b8b1bd439d4dc18d2e408a6dec2eb232e10043918c889b731b2c6dac135065936be31d86f69b531a3c9114cf18d1e1a346784da5876a0a3a6d0ca8d040a2c626ccc0450a4532be1f58d650821224e65788929b234c3c2a74d8da2ee45c4393948b039536062be858d09a9077e0ef8d0c9afb551c8f381cc9a37346c68e91969af302ac33293dc9aeb16648c84d718e4609541e34d6d87ba07d4364832899cb03546724d6983ea1b241964d65a2f2072a6b0c4fb254535760d582ed232935663288d558d921c4a6a8c1372af91ec63d887849a9701cc10b4d49a33e10426a0c14b034534f63ec8d39a2ee48da69bc5d92605272e0ad89ca9a670eec1d683289a5f04840104b6f935a054c5b74d2b85de1ad2693c3290656348e02381fc9a3f1b9c9a04d0d85da008267dd4e30fbd33c61ee9195234a0bbc2f84ce9a46e0fd4a974ce58b62071266fc0ab0389336e15d8cd1057d09668d28259078d335e02193d499a301bc3f74ccda33e104a642cc85065d332e90d9238998f45e42054cc180d2084a150c3a3054132fe18683c6997704ec0e24cb786360a2a659c68f0be132be3f1840e99570fac0e64ca78fc61042650c043277910561ef8414993b056c0e54c99826a149a64ac13b192311142934c8d86fe104a644c5f10dca08441b04c8587760a3a640c311051d31fe1f584108dcb1b9437685f098fb0fdca9a4c798466518263bcbcd2a2131ce019944298db18949e9472b8e321caa46dc47711b531a624d93608e3b18c438e471b89061c6a632c05528d9318607a918e98bb0f54a514c5980aa383262ac47d1c15314611a945c989b12049994c4b8c0e4f42624c48125fd1cbe240872e97af1b2c5eb4bcf8b5e2f3a623c4032a91310e27d9566987f0f4ca654c3b890e4ea20f5c03303d530de306940898670154a124c2f806a4f3a615c05b26e90ba60eb82e8849f07541274c2787aa2fba612c3f32969308601b940c983f018ca314c1d89064b7260cc03526f5305e0cb95369827019ca3b4c0f87c2526a20ac5af0829302e114932e83830f6c0e047e98c2e1fa2603c04b277d2ffe24c9370910b01dc4424bfb80964a3a5fbd50b244e17025f9c59d0b812fbe2d2958c97cf169499c958c97c747f418c828697b704e40e24bd785d604ecad44bd38b6a100c39b4bcf82761b2c2924bcd819255025e5c83d0b7d2f26065956895cf05448b04a998dd20d8a524c59f0b7d271e61a8c330b2d26ee91581ca93570dcc20949a987be070247bc09f005a23da4c5c153039524462ae85c2897f1c642e0872b107a19f48bb84bf01b20732487c5bf244e1ca2486c5552335241625085a10af1240e36594fa91f30f74a62832889a316c40e144c5898a13442cb48dd8c22568a46dc02b0bf221fc31185f9252600ac42a88532392494c220855919c5231601485fb10fd211e02a93aa9073185414181fc906f47248fc93468fd301249ca476d89324c923abc0370c0e1102397c22d27011c7699892c927d11ab6720821d1c7d165678a8f170442390a28fc1ab035a147a2c1c63d0d210ef62dc8744853b0ce4105429b80da03a200bc01717be0a6c0328dc88537342414d829d00d6235c67a8cff08ea33ea14dc039053a0f042c583b70b2201ac047806900ce023415c854b149a4ddc14d429d81f2000a14dccc1197e0a5462640d3806e181c92640179a12034c00b829d0536071c717429d802e) (ReplayFast.packedGroup 6 0x1bc90a563787ee243aa20c21504261764a20562d83f207ec00585d90fdd382e1c48e0aaacf16bcab348c58476231264ac6cb19293186a2b8c6098ab00a462a54eb879e58b29bbc3f126ed2f5e1ef8bd6a79b0f4c9e654658782005c33283af05191e8603187a0897f0fe425f430b87a20c2a8e6c3e129d52f9e1ea8be68d830f3c8e6413d8d961b0409e939328ca149ab1acb810ace26dab19d18b064d58c61ea81b4ac5f059c984562d87aa2b02b15c21b0e2558a6b148ba90aaa2e92b14c55b0ac22eea6dcc3951b714f6e009800b01ad47368e681b4a10f04849ed46e38dc6421c1138ea88dc708f437156279d3641d411590aaac4b0fac4c5562380e64a22b10c83f0b8111be03a846eac3f417c2e0561d8c8a17c2b0dcb8d0aaa2e4ab0cd1e10a91096e12d8662990b321422a56178b1a15fc292561587aa06cab09c3b307520ca2742c12d034d1cae1f6872a9c873a1472156118b3a2a0a93cc3d724f1583e2cf8a1899770f7c65d4f159cb23f2c1178fb09d0b3c5411e82411b5534ae6958e84ac1b0f3c0da560ba15e3a7c11b903eac13166c4ae53db8a064f6a55bcab708722aeab03d1fd08a61d3430b832cac0b182c30783289d5f166c5c64e8fa2f24a92743ce87139215745dd4e878ac615544e64c8580963212695cd2b1d1e08a411f8e869d1f34ac74782251d5d580e1ca81a6818f031c01056018b3e279aaffc3f5149557f630a9470a7b70bb49ed41c984de0722afdc59f0b3a28828f4d1e91f4157e62cf859b145157d61d4873aabe72d6c64e8b92a98f40147db822d1fb14e361ee94c6a2f7184c2294d2f807634bc04d5099879e0f344f9505f8f12072a825c26f039540c61f5917a997f0c5c65f502d8e3e0bac9c64e7b833e0c6c0d24e7380be0a72737ce7b205a39cc111823b1cdd40b673d8243045a39ba739ce73045e40b273dce7b2062087c11b8e6ea06342341108eae9cf7412c818822b1cf53b0e761905f044608ec746505f9cf208bc8174ec3a0be3b0c1109098990b0f74022804919090cbe1dd83ad065d3a16af9907320f6090c74255f3abe63a841168e98abe708bc11590b0abd701b403790d8abd3087c7cf55e18b3a2e1a8d2d177247134368d28d0d078d0a6614c82951f79577e14c82952139134606584d0abbb0facaedc5c10f120732aebc3f52af157562ce859b176157461f59578ab9f20442e14d7da2e245dc12882d9080235f2ae6c5af181d572e9da92e11939572600a800b028d4dde0ad81ce8d871b0c9bb519f984e467c95247b1816219ac3d855c387ea262aae0cfa129123f6a1d3c3f305a20f4438c83a6ab7f0a3402394e6854348e43c787b70d0a0b2c10282a10685553616886852a9956f68ec81a6ab77078c168904686870fe40a88343247156e60b1820f06c956ce94c949103792dbe30486110e1d272e4e58b6e868b0fc41a24c438b5e310a3cbc0870f2e4932ad8c5af0385272e0a889caa6f74dec5348a6106da29c2a24d449169956be067812b037956b63819250a60718cc98155a9822a2d0aad3d4290c32569aacfc2f5078d101e20383c6836f0f4c0db559b83c629c20dbc5a3036d56661098cc100e60672a7fc5b1025653faac7c6832999563636594dc911b056c4464ce587c233925edc5af07c2033c5ed557d838a50f414355498f7e0c22a9bc3d929a5289e0898a26aa6b1004153552fa93e54ac94c8bfb292214a2a94c1e31f3d510e1fd9442874f1a1412583a6aa2314cc0e554ff81a206faa7dc7d929f345c49b847c39d3e3a8423d8e9c8d67190435943458f1a1f0c1a254f387e20fe45bb434585c60dc41a254e38f5e1d3c17e8268a99719e480f94c5976a19ac56e54b586da331aa58d1792755528e1438659293718543394fcf9f9a3f3c34d8fcaa9171b9c96054778dd21ceaa36c73f29a551ae1f794b0a8d30f4c08987c1187d518e37a92c0a8c30fe4665545d993a2f0a449c3ed11251b1e29185250d8e115a892c6d52249516e8bb91711af9289e08b8a26a8930db45ba544586f6473461f5443871a1072a12c6830d0e2c6aa0dc2f106c54d6e214935a910311f431888809b8b100c6e254118c6e17c25f7c3ab06c51ec6a8e87b117dd4d6e031935b183d503620186e9265b1cfc39b528f87f61cfc374932c8f074a3c3c1488d87e62232a04c287280718549e853fd841e0ae29f8c25123460a2402193eb8c1e07fa9e9c2a926a54f4601e81fe854f45dc8b88d8d077635f2151c2a7073e0a8a9e7c6ef02ce4c348e0854ea78b183c14553bf8d8e1b0c65953bd8c161b3a668c63919a14ed61e985a3023606ca9d5c3e7081d35f61fc8d7c993b0fc464e53a9aaaa53d439d53a38da254529cac6350ded4e1e3c081b2a703012c9e247c18f061f04184537ba6f62c941bc8b58a6f70dbc1b98b30a6ef1b1c2f8537586de424a8f4d1e91fb51b0621a842f0a411af60218041064d173636085cd0d794dc61f694eea6ab0f341344cb38d1a32ca9a3c00b02814d06195804706514cce1fc81caa65f0fe40e645298b5a13542c68528a643117c7fb531ba5d200f41935277825a49dcaa04dcd9b9a2d644da837714e14c661bb8f5aa62708b474b530b84ae02fc9af52ff90c61e3a97ec60f0c160cb28ebc67d01b20af20fbc44523ad04de09b81f70659224e449884aa5df16dc39d4343a9f2))))) (q (q (q (ReplayFast.packedGroup 6 0x10743cc876f01fa454c83290df006e098c07c80f31dea23a4791441d8dfe1bec381860f0c1218340f29127083a1734830910522a200dca0545cda0ca00dc06982632176502c86d441d81fa07c630686ff03e2449c37f81f11d921bfc381865103ce07c488581e50c1e1bec015847920ca594c8aa946f06663e620f8c1e503ce183430786510be61c0c37d86ff03e2107476b8e831d6a110e01b850d0606592ca05441d8dfe1bec38185f30ca2183c30681e703ca3aec0f8c47d0906415489a90fb031a00a418181ef28de1e543cd8333230e21bc35d85d1223e151c987909727d23e3a0f2c1e7083a183430786510e061bfc0f881e508861d542a38eb500fe06944db444383ca07c40f3841d0c1a183c32887030df61bfcb2a85cd136e58d42b284428b9b39dc74441e581fa07c40f3841d0c1a182430786510e061bec37f81e521760b441658ac115f223e4145825127e20ea407c875501de478c15c41e583e2079c20e860d0c12183c32887030df6079416882cb047a08c45608af911f20a2c9f88b3306de2d6c37791d301f239d473c41e583e2079c20e860d0c12183c38186fb0dfe437c0f28ac111f22ccc1b78b5b0dde2e4c2ab855b08872e34b268b9683cb183c30681e70dfe10740f890df0b9a07942218b3303c60dbc81d8b5b08ea1bbc441903c83cb183430786fb1ce217540f245cd846e120c81d44438e061bec30796131a660cb40f881e7083a183430486510076110c04d8db9171a17342b08b8709d22e5a2e6c66b0872430a221c06500d6019c03482b921b22be45ad820520ee11d483a41f183ce183c38186ff05aa110c33681f121760de41b9837f15522acc4c78db90dde2b4c56c855721bd07c633682d503ce1834304860f0e060a2c0f880f92aed07c6304866d0df6183c38188f908860b540f3860d0be61bfc1bc837306fe2c9c3778b49208e43bc86390df046e143423a81f10ab63a9c2e6879a8cdb1bfc37d87030c1e183435c80fd2cc6217411b866c8d731bfc37d87030c1e18340f384430be603f435c4d6d9f423ecc1108e5a8eab1d546b690f508f23ab26b6d0531d2d1d5687e90f309063aaa0f8c03703e117368f6886f0ad617342968883228d1ae6b30965709063a0c75a8ed7006e0de42e6926f03e1110e16a81e70c1a182430787030dfe1ae46b681e50886099c6ef823701fa03ec71e444381fa444c11b8ed483cb079c30686090c1e17cc38186fb03ca435c86190b32cca11d410f8ea3219a41f4b2c888283cb07940f1866b04ce3b9cabb82371d363a9422187550b993b9e77580f91dcd3bae22187ed10de173407c8eea9adb0b54832904720aa120c07e8e828d73183430786fb0dfe1ae442ed05520de143483246b985aa183430787030df61bfcb3182370cda03f486f90ef0a1a431a336d6611dae143476445d59d36143475241e7883a19445c0865114fa1bfc37d87030ca2183c304860d1ada0de4b3186ff0df61c0c328860f0c1218346b6837920a21bfc37d87030ca2183c304860d1ada0de416a81e703c6183430485f30e061bec37f911521f6444c85d84410fd61fb442e886f0d72175433684b51bbf03ec7774d6d8be62cec6ef965114fa0dcc6b68b609bbf442c88a90fb20a2377c01b85cd0eaa11026b6c6d10dd20bacab78bad1ada0dfc1f6919d2ab555be19682eb137a2eb40888d6d2ade36e484c8a19174a54542d19387111535266a49162acc7377c8855651858a0b4c16a88f91475582e2d494aea13f16a4a8d4f99a276151c9878f990672427a6efcddf222957062d684d4a3a70ea41d58547110a0d7a73bd66b20a5107632486ff0c6a1bec38185db0ca2183c304860d1cee1072744c1a50a8e478473a821f1d113aa674d84751d393a5e75484751d553a2674584751d1139de8e98e7715923a5cb2e842305b62c0cb288b3b03c657044de96690cd62e7c2749663175658a437786e716c20e9c5d655c186fa5702883c1e306fa40e274bd65d23a62b241688e972c1539de73b965d23a6108c74bd65105b61a548328e970d0e441c11b8ec69d2f2a5c0f18ae49cef597421182db1d2d39d673a84751ced59ae2a381a4acc3598475d5053890611f4879823720a556c61ed95b0acd306948f09667acce39f4758821f1d21599eb338237045640cab33d04d0442423ab32c23d046e410ab31c5ad0a42163407d84d49d2f3a5c2419661a0aa08dc87d4e979d763a0c75a8475043e3b048e08e96a3a70b748e9565f80d2085ab2ec0fd0845596e44296598dde4c3a9a7c50d269d595e8859655a0ca08dc7645347802a4d1a8e9c3d923a5594e23c81812276151c7cc565187ae584c20f441d8df61bfc306865114fa107454184ed2c9a2a1421c8ff4a987169ca61564d8b4e5932b27c66b1489592e93785cc883b194437d86090dfe1834307870309d2107454285ad0a42163426a80fb0845107653e8a8d2c9647144f3859b0b7a20fc3c093b514c60f5c1969613083a044416e81b307aa2912b26c5210b0a1722b25c55b0ac22a2454285ad2985417682e847520a959260a883f1209556f62d3917cab17003400580972b794caeac586730e464caa970d2e10395591e61f92e11315591616992a4a9bb0bac1c394dcac870b4c20656418c6e11a2b1fd2270b8558f607191e48fab1c6412587d52a9558ee1e981b2ac73) (ReplayFast.packedGroup 6 0x30b46024c5ba8e602d61e183b1016930b65fa85ff185a4e146068bf50c1e117400387230e4216242c0858f03b21b442908bfd0a9214342978ba312b2193c2f84c1597e21c2c60a4c2d97ea001ca1e8bd917fa1c2437d8bf1182214bc8df405b8e4619ca003c05b000e33f45f08ae988fa340a47bc5930b0243f42e684d490db442c5fc455388fe43ba05ac0f901fa0a3202dc00707860ec407c80fd19fa016c23b8cf9016a301a02dc00700b60194034806701f203f467e83c300320ec42a98cd328e60a3446b8cc908ea333a2a9ccfd0e461c840ec85531ac6315c30785f10c6621a626d8d6a8aa733f41dc83c305721c8c3908589077e163c0ec886918de316c30785f10c6a18cc1b4855318f62ba463a486999fa1c8c39081d91a0e183c2f8863309b6343a02dc00708e6016c21785df0bce41943298dfb1bc211d46e3405b8786164c02d810181f203cc054405b807a11cc04d8179000e1c8c1e185930e420ec42c483b90b020efc2c781d90042040407e80f901e60a1417b8d2f021e06640af931b24b64aec14685f12b32235c832805b1bba37ec6c389c71b8631ac6d38d5f0c66577c018809f044a1ace0e9935a80b71acc6ad8c3118ce36fc64d81d300b6109c28788f68d6711d46168c631aae35fc64b8d9f005a027c0e98295044a4d6a003c007220603f42398007220600f4035809b08620f0c2c981d901f203cc0548021050a421c9b1428587860ec40fc81ff0c2a0a3205ac8d70519001e87a946f08621c8c2c983c50b1216040ec94111b8e186c9c094330d66358c70c8285087a383c00385fd1c2a02d46fd4285a8de0a146034007a82251bc87a8dc7207a18f47098589086207642c087230b260f1430d86b31c3250cc6b1861d180e097c239942723fa4e0445888511c1e30e432b8dfb016a001c70a40b585ee50f418e8ca31b5606244324007804a074c28384af05ee1aac35f886910da1d243b780070169504687a84872ade40f431e8e010c361a6c34f9411087a37f2ab7d1151b9e1a6c34f8dcb27bf43f46bf5103a1ea2fd4239903d0c7a3024603861b28de30041e183b111622144881828ca1eb43d424293df09022ff40ec87210e4610c42f8863d1c0203f434f8d86a7bf43d4240848508e64f7c0358bfca1eb51bc23990f5180201ac9ef946f21ea3004239806b007a10c40ec943303fe358caadc1d305ee026c0bc84270786164c07980f918de30e4054805b004234bc0808ca311ee143c6fd546f83b2183c99654338e461c84218961c9c37386437c8e1aa8571c8c38f9348a8431c8c96394110d3e255c70f54118e46255c6c753f18e421c7c321835d0ded4b96023942aa50717e424292e4a40f1a846f24b0f98ea03bc62047f99ac601546c58e1325861e9c3b3866d1872010c3fc862b03b210bc30d94211bf6378426d933118de334c587806d004a009c61c928319452c3e6b180551b162c3c70950558e02386a142d03d1b1618f4709920718720a1482a520787860ec405588b1051905ce26d8c6f00da041c9038173014205e461c8dfb004a1a1c440538598221bfc60a532d8e461c8421894108f43009423f944b10fe21640bc818d0ece1e84a17806d18d54c7e0c68187193d4b9e2fa887ea56700940138c1aa4e301b43d04e238096388a937d1031811480e714869b2039474e02a871f10a6461c10482930d2e36c426d80f518bd462630e871f21fa36b434d8db1258e214c8c392b2a2ab1a0c5825151909e369a8a3c69b1b6144d625a843ea1fb1c8c87e51158e461c7c2c1510b88f62ff2881c7230d36301487ec27d25cd43ee2429432a1eb120c6fd50ef890e377286dcdfb08fe2ff2574c3410a6e2ba286cd0d917fa377423c8dc2a1b343645fa847d1b7d436623a848317f131b602d8c6c95d30a5c57450d78d3e343a81dd03b1afd425e34f8e00a0df1bac2a4505da0ba33f2832d06508ee11ec6e150659bba12046df505d88f6340a82ac69d1c1d414e0ca91dca0a3368c0318d52a07b1c8c39081d9085e186c2f84f8f88621c8c39081d91f1e17c430e863d270a40ee34f8dce9f331a7c70f4f8f8c2a18647c786250d42359a7c7c6a126fa3882791c69f1bd13bd646b8dfc9ddf461c6058d6b09b6356a775cceb19de302c6274ee79abe361c6058c6a9daf17e42fb8dd289cb509c27294369d4f18c410e8c2b2312034a74bc26324993a2600984ac9d0748a42cb4e77828255440a34e7587b606f2316c52f0c5a1b7271ec41905bd377e72a823b045e3e723c1c1150f064102678c3eb2469335e0719202904f1c7c67841e783ce38f23e3c3ff26591f160a8923906e24a8a3cbc02b0bfe110238ec26304661e5a2e8c21f0e3915b69dc85310ba215b435f886b104d14ae033803b0a55175666b8ddf1d81173e19c83810f8a17548c385ce8bab1f1c3e2886b230e17523d2cc2b1bc61dbc3d24e7188e6079471ec6350ca5385e70b822b043e3a0a6efd11f090644ea66bccd71d9211e48934cd788ea11f475d48e9843e51ba437c333263d19b6012866c90bb00a4af2479984f6301a3aac1830a6215b235cc0550cdb089c04245cd84f6335a221c63124e1107637f87031fc907962e6841d03ca079c306860f0e061bec37f905d1fea11d48818443228d175635f85d127d1173631a81f10ca211b220ec6ff0c1e182430681f1224e)) (q (ReplayFast.packedGroup 6 0x8946fb870b1b45160e00387230e420764218946f0b06371c70780610c2a43f461c94330be2362c0188d630c3a18f470982970c32300401e806b0922556c0ff4619844e0154a0086b88b071c8c38f85830c3243f46e58e1f0c3e03f4602802b0e361f9233fc8530cfe1d223f2cdcb000e37f42a88e21287a46dc6524551a6fe154238dd0fd01fa301401580070e461c840ec8c15045e359c322930f2432569c199835519aa388480e8dfd0a664e9a30cc1d90c321c6ca19861523c612444b2471b99de18b61148cea8c3340ec00381d90c3218b47cc861528663e3a316c5f9000e50c46c94619800e21548e486191b1e01846148031125a12bc142461990aa4724003869f1c3e018462080311c021f942a88d2e877b00c489a42858e46526a09ecca50d42323a002c0070e42340c00283bd0c4604f430c943d23ee1b3c18e8cf90bf246dc649828519621be465a428588ba1c8c39085890e3e163c368852f10ee15244778a8b1916499c3418ca8827b0ef431180051a0604f422e80070b02163c2908ed70c5a374c3268853230e494c9988cc9050a144464b87f7093a29f2142cdd30b1e1604290800707620efc53c849d0fee325c38d82851b3d1c6e1e183b9268a03cc07e8eea8c5b0ef40028d0311b6163c2c085210c46001c316850d0a1e303465687f7248633744299253266118b62c785810a42001454243bd827a341a142c32b060a2972002cd03027a11740038721000a12741428dc71802015c1de8619287a47dc65186cf0e360624287831d03461d446d58e19045647846b143bd827a0a146e38005180200ac68180071c2a143460e87e70fda1fc492991ed0ed24bb43aa8e1919a647846b18c5920aa36aa142c005050a2fd411782411aae35fc71890fd1b9e1a6c6e54285850a04f400287210c5a0ef430c943d063a47dc36743bd827a340c002845d093a0a1431680070e4216042c7852110d2199430a90fd185a0ef46068c6f0a1a08a44a28be92b46256634f8c08877b1c7c1208c8f0e3606241cb8c49077a366a434cd030b1e1604290813d000a117424e800710d2256460682411b29259660282411b1d21a6681858f0b02148409e845d000a1274003871f10d23884602850d045e2e9c6b38e310d06387a434cd030b1e1604290813d000a117424e82850c5a21a45ce896518192e7600389598a1a2e92434ce3124de1a6c7188e2d0e0243ba316ce4317e243f41178c151aa61a6c7188db0850b188c09e8d0308ba001424e80070b2616041b58243045a08fc7218bf517d231bc87e82850c3250f465091f717b213545e8850f096a2e72142cbf506d63034286910317ba478438940059a0604f4003803d050a50f421293e505ee21a43168005192608b411f8c8b191e43f49b48ca50d3632a2316c007027a340c01e8285287a10949f282f710d2367c968822d047e355c6bf93690d36373a002c007027a340c01e8285287a186421293e505ee21a48fb87e50a1e1f9c92980050c5a1be46dd462d88ba1c8c39085890e3e163c2a48db70a5e4b4c4ac8bbd20a2499c3418db0800b001c09e8d03007a0a14a1e842527ca0bdc43486230fca1f9c92993310a1e08fc002862d045a336437c8d7690d3371c6518dab0a1e386c002c18b0a5e00143a84285827a0a1468347f7807a0ec42c08195247e03e40e142859a06001c1e183b90c463b5c1428dd30fee4cc466e8869268a35bc07e82291b2921a614288688fef001c3fa91c9185e32b43fb88699b6608b411f8d6f1b2a43f49b48e210d3638923fbcc2d0636185405a9490850b0a143fb483199d608b467947f787860ee438f80f301fa0ae434b87f710d2315a3fbc22919dd18b607e8d96850b340c311858f0b02148409e80072216338499887f710620a1428685111bae325c355862d06660cf46fc8d9f0bb230b2142c5310b1211742c78549000e2e8c142871299c3162422e8d030b1e1604290910b0a9204f400383c3077246ec9a28ce1199214bc2868ba3050b1c3407e803d0e3e13ac07c874507260a129a2c06906a603cc07e92bb198146ee2c785810a42442c09e8712a217163c22e85891a0647842a59345000e336488592d10a1a46ea968cd9f1b9608fc9ef510b8c461a6c350910b0a1a373c9b48d7ea217440c6794cd9a3c24d14662823f2216330c34d936919b146ee2988bbaa217330c87e8cd4a20706149dc50f5848629f271bc6430456358a71ac3610456493a43bc06310ed38c6391871f055e46ea637cc0521fa2fb2616c047282930566d68243180925961178d6e827b183c60a8c2d09ce016c327813d0e3e1c8c3488e0103b21c8463785f0827b076439087230c1e17c400e85d30b0200449f5813d0e3e1a444b28e311c6a31be3418c6e9c6b373c286895c9c6338c437f86fb1c6938c671887051c6d259622e85890e3e163c368852f0a9243bc3418964a1df001c6e78e011c3e38a401585ff25da1fd48e48551185e34be712943d195131d635492d110c131be38f896e98c729fc3428a4c985b183c9918d0f078630b407a860f26460ee490f8639057630540038cef19d60a5cb1c8a4d044e33aa616c60f264630b2627c297149930563078c1509364c8c0798c2d9a1e136c6274c158c1e30b402d90fd09ce2fb4307800707860ee4991935718122fa415d8297149a089460a4c2d98b6) (q (ReplayFast.packedGroup 6 0x100c70549d9872a260604c8e8492f75454368854f0a17052c8b044d78b7210c449f897b12ba158c2aa88ab12c20e543a8962f11ea24d41b984d7119e04b428587451e95142e2188563115615544b0962f126a23d41b9842f0a1e3f5226bc55512c21d444b783ed0e3210c42b188ab2c5e24d447a83730b3610bc1e793ab0fb21f6c8b887811096458c285850f0f7a135c879497b886210bc21a86cb27262f3c293857b119e044409a916311561dfc2ae917112c21d442a493a312dd25e691385ba90cf2014433496589d625663f6894891fb1b3c38b46bf8d7e432243bc39124f11fb643b895908f623f421787ed1fd5256621788fd08623f9a47ec87708ea120421887ed1ff123de3008e9691db098c069487788623fdc23985e70bbe194c217900508ee3fa2434d0bf08f243223a8c5b70ea121967f48ff708f239823fcc3f12c3d1fde4a7856311451fb623985e70bbe194a3f5c1d503ae1d3a3d0c2db22d91d46218843518e11c761eb84208dc71b8cb1346eb8c021c7235fd0dd0a6e3df235cc34d26851a9e08b811313c518ee52e89d9022a25ea30ec06925e517f602b802924c1174e02995928a3717fc1de44e589ca3d7c299900089cb14c42978f68863b0c7479b850d1e850c76288850f1fe1055e265861108a6146c28b932b0b8a13b205ac2cb0d4d001e01b8440800b001430e80b50912001a05ac0052702055c26586cb286d001e05a85fd000e13942e980052702055c18e943d207a301c30d842f0e460f0c39083b10b12163c3659437099a0a34837863b048608b45f4926724dd18ee5428a890ab215540d389808c3b055c002861d270117f600285fd284e125468345fd800a4e043658156800f174c002938102ae0c74a1e903d000e324c05a8bf10bfa06246d5946f0c6a18e424a876f1b6e4144a1385070ea102d60028c0711ae02d22fec0052702055c18e85fd1b46122430ec6cb284d17f60ab943d000a4e0418e8c9317e2009c2e981890c3610bc00387230e42015c2fe8db725da1d443fd85070ed250dc61d80870996354c60a9267228d17f602b8157000a4e0418e903d000e18ec3218db11aa608bc34f91891af51396002938102ae1b2c27245d3800a4e040ab86cb000a4e040ab831d1b4e50f4a139437092e125424484cd09962ff46fd8ddd1bfa4acc98f824325cd055e002938102ae186c61685810b1e149427283930e3e1d1468e4157800a055ca1384e7286d05ce321871282af001481e861d27020bdc003850702ae125c24a848902e62fc46d58da71b66368c2fb80570d7e36dc31d86431b62354c11791510d3e474c6bd4173800a055c2448495092e0ec49c083bf065604a409a8507207a187400385d30c76190c2fe879902e61ae46068bfd17f230245f485f7220608b426d8bdd24e22f5235cc2430c86260c0c681811c0a37746af8c35199e17dc3d04173800a40f4321863b07624e041df832b0c3a001c6fd8c011bc2384c6b1910319a61bb437581728bfb001481e85d30c8618ec0ab8495092e001c72185fd0ff230022fec00502ae125c24a8e43207a174c321863b09124e041d883bf065604d430e861b000e17f4a108853230e1ae46ad8de911fa360a35cc3c307720aec677800710a6015c42c8767230e3bbc35c8d6b0cda2c3a35cc71f2586357c0c689788bfb25645f645d3800a055c24a86b882af00149c083b1207a186c60380070786055c428828d01fa174c3f585fd24260014603815707860ec430d8851051a03f400390f5000a40f431d8c0702ae0f0c1d8861b10a249bc14645fd81fa1fac6d692130c76451a2e9c00527020ec41df832b026a301c0ab83c30c36214414680fd0a0e40f430e82f7000e51bc31986350c72174c5f88da31b5a369c6d88db71aa610a432b92ed03a61fd46d985fd0d5621322e9c3bf077218d431c83610e3e1fdc2e987ed14ca25fc631837505ae29b23fbc5890b1e15245f48c1117f22ff419d852f16bd1fb631c86350ede08ac02b8d5f1ae606343a847eb87620efc19581351b5637ec600818d12fe38dc90947e58712484a3a4cde91c5214bc700471b9b06365c2978d868d7f1aac969927f0d7d160e21285828d73484c9c045d38c6618d431c8e291c0236c46b5818d10c9160e616932680b71a6c6f44005800a016c33286b90ba61d246f08c010b061a7438d4749a8de316c5fc45d38d7200143a48de10ba61c2c6fb45d3800a1f9432780051b46183c02d87230e421c7c0ec85f10ba61fac6c1869d0d2237a23f5c60f000a36fc47b8ca111da12d461845d383b21c84391860f0be200449ea801f003a174c002823d0456360c6ad82d925951f96003921f0edf368c1dc83bf0c6a18e46f98e351ab51d26a3786b91a0d1c6e24892631a1d1ae635c800519f91ae635c91151a1d1ae634d805a8b0703f46774285852e211a02dc0050b0636fc6f2806121fa30c46c1803100b6378479186b917f257f412f8061186200c402d8de10bf243f46c18007050a12bc49687eb23921dbc42a8de318ce3dcc6ad822928951ae60308c310062016c6f090fd1b06001c391871f0d3e37a41429349095e356c496925f0d71016e87e8d830c2a001c02d871b17f21d246ad84e726ad1d26391871f044e015435c8761230e4b0cacb8de88e37360c00383c307721c7c24d8c692646356c6f482bb18c6) (ReplayFast.packedGroup 6 0x226c3e384bf002222841c5429981b20a621c5c889071512fe21982dd07b217b42ef84bf0192471433993c10bcd12fe45388a312ca25ac3e385c1107a45dc25f9237117112fe451896512d61f1c2e0883f0f0220f48bb843305ba12fc4579239279a24dc8b68926917345c4a858918914f228c4b2896b0f8e170441e91710866234caa584bf1171228e219896512d616642cf8c0f119d179e21982dd0bda177c06491c5112a323c73a8673196d0e2e4b789171bea4cba00fc59f17ed00761fd88a680330e1490740118866226c2f3801107fa0b5c128838b19b5004600f80190022007496548a187fa0b5c8d948999f7e408414f8f109113036444d891705330a6478147ed81920a1a33bc1510ff119d608881b2886725944b586770fda167c2f685df0cea2424ac18c272c62254c05584328fdb2224467467792ca25ac13787ed0cee25723f6c8d9115519de4b2896b1112366c33b88d909ce1fb42de883f0f0220f48b888cf20820e6c1ea94ef12151fde1ea90408fdb1fb44504677911223644b2896b11761fdc008801d01ae17b42ef8677003e0504217889911463cfcad08fec914717b42ef867711323cfc76f88a30162240244cc8990ac619ac48048998cd6226245dc96512d6222445d48a7870a501a444d1c5114e247c2f685df0cea222446c801f0032004400e80fd05b603ec0fe88f5259639d4b3383930289247e4b284ed07b65354453888911b2179c2ef8431003e0064008842f123e127407c8e7503fa1fbc0a2839311c623d248fc5ed0bbe19d42f380190022126c9ea87ef11ea599c385906d1daa08cc87548898b5e470c07c80fb238a10bc21a891f0a4256743848888928b0fe44c5492f9bb2088411d90a492572e747d748e3a4f6238c1188235043a4232471c8e3043e48023eac3f70fa9236646c892b0832006400f8011003a0b6c96580fd0bbe07f42f685e70cea23d473796670ca6139c453492b91b203f400c801f0022007416d92cb072e00442ef81fd11ea385c7f2473587fe1cd246cc95909ce026445385ed0bbe19d44b2896b113609bc1cb892b11b2242c3418ed121ce08f4888492b913625bc47a868305a2439a48fc96509d9246e1ed93a4922319ac63e48ef800a34d4696850d1a8522961e188a491c741cc11190b091bf25944b548a1928a158c450438b87164892464ccc72c49230e1eb8c66917b41a41149036917733a44a988cf1212561461348b387d65912453c9090cd6254a219c433085e5702452c00505111ec61ea87b0913b19ac62e489b8bda179c3e38690912f0f6caa1870b297522561ed841a8f8f2594137896a8f13052c3fc4783813213b23a8c1871e611bf6a588c9c8bdf58948bc88fe85eb0bd4b12426f84de07dc3a8893f12c222ac6b582f58f122442137c3ff0e7e0bd416d871d0e7e0bd416d84230e3e0ffc39f81f7003e0064160816f129236ec008813f05ea0b6c2f3836b0fde17bc3e3857b112e1bf413788a7113a229444d95cb112909be459826f125e24ac48d855d02a60f4c3c148b3919222f445d88c30aba338237ec42f086a148a137c1510b3e1bf448f92390aba09ba37ec11305c651a4796821d1e5517be00885df03fe179c00c87ef003e04fc21786fd0e0636ac2938d9b24a223bc47188df11650bd639f83ff179e1cfc0fb83ff0582007c00c816f12921c7c2f685e70d2a1cd46d587390b16477c6dd85df002217bc17a81ff027e36fc44b8dc72b5a108a6e3c417252936ae00f801902de36aa6dfc5ed003a10841e382dd04b936ee2f6801f0bde00740d483db239e52ec20f82dd072636ce12e959e9b57229c44e8c7182b63daa4a4c3ff0dd20e341b183ab129130d62cf83cf19e1252639f85ed0bce1ba490b838d288649cc1b24935ab0a4ed20fbcdab0ea2258447a81f70aaa24d449f82d518e124d628387ed129224d400f801107fe39dc61a41f791ea24d44678dab0bbe0044217895d193224940ff81f7127e0e5c3f6894911ea10c400c842f0132536c24e82db242a2c3a0fbc7ed129210d416a81f69b5724d43f68751086a1cfc4678961127e252447a82d518e2155426b895d124a07de1bc84130fb61f843c0881122c62fcc08881f712a531c649a88cf079e167c94b493598e2364c008893f12a623d45f982d510921f8c4d58413126a0dac1bc892507be04b45e682eb25d1364e1ff8d929b37167c2cd88c29b271cfca9048439006210a6bbc45f09b935be2ae826f2c4935b62ae8153209535ae455962512c1358e918840e98d3046c6344d2f8cfa137244bd6011166238c44b88ef11bf0fc4b2388de99d316744a94ce1822e1f1266cc5bd10424f32669c403071a1ba45f79442999305543c14cb5a46e1284b1e4ca9800a4f1a64cc6cb1931328e0f182cf2071064e2b2807f0325323e00f801107c2323a64bc24b01c633a2647c0c92b9a05140de4c718bda177c219842f0b62032c26a8c0f0ce931be0658cba98d30c7479d4c67870a4e8262dcf6d04663de2600c3d71801315e2d8955898930bac2018a98988311e47314c39a08a40d41138e80986b0e5c60ac099034d3006175838506552f56175838507f60d7a5e7c3932a65228e4518115016222624a7cc271042170a451c94f022a228a5d3c83f0ffe53f25cece6d04423f025afc1e31f512c3e7178d6c94f30de416a841294bb)))) (q (q (ReplayFast.packedGroup 6 0x36dc6b988bb0dbb0634440462d8c5a08dc679462d8e0a00141df83b10652237c689830314c517a6683862d1a3a04044268705000a0f0c1d885810b1e17a430686090a420a2436e8d871b2a21b45f68d7f0a1a120c59b46dd800a1b7438d88df119e34d4696848314f9237e4738a7c919f233c1318dfd1b9638842419474919f28ec51a83031ba6120c702471b8dba00145f88be5123256dc60646dd800a237c5f8823117c917a636e85e90ca51b7600887210e464c8c37f884d0e0a16242c7932d0be2152431c88cf122e56ac36e886d0e36390452f46dd922e0f0c1dc86390576163c2c485490e3e23d4a0f86dd11be291c5198a410d0a1d2246fc005046608f469448cf87864c8c4268705000a1c8c1d890d9119e242433948cf87860ee415d800507620a2446f886d120223bc46748df94b62a7c16888de91cf369c6cf848317e1213600283b1077e2132316cd070202347400283b1077e18b4426c705065118b668e81011a0e213438283b10b02163c316860d007e2ffc22c8525032a134433d462d80ce1c14316858f0b02148467c8d131a06143459b847523e633f2426cd1d0e0a040431683b90762106c2c485810e3e0efc2c786ff06c615343a288e70a4221344858b35163e2cac5978b2d0daa155c704490b9106247c485484d8b1e16242a683bf07720d8c6bd8cc31b0e21346cb490b800a0f0c1d884e905a6242c1448aa4923f163c38285810a4200141e183b10e3e1c6c274890b05120b4c54d8a9f15562a8c8928aa092171c8caec4909899e4baa473c4e917fd21ce1ba94608c5b0bdc382830500760ec42c0858f0dfe18b40ca81070cf605142688bff0a4118b638283b9077e0d8c34480050c5a21cc673462d8b1e16242a683bf07720d8c66280f30c5921ce1818d1290db00146bd8d2506063652426c33d0a662c8a182c005109a34a46a18305190d213692b8303060e324a36ec0051212349461482671b1d1a2631c8df88cff00146a38301196118b61e183b9057236dc62f8da71af6354c299829513090406080893e8aa7015c23e936c820319fc3448101090e154c88a90968203347438389370e02040433f86890c5a249c42c87670dba445448546dd858a00141e183b90e3e0aec6318ceb10ba34fa344c67f0d12445486b46898cfe1a24436906511ae481c23d86a11dea4192344c67f0202347431687070e0224dc4938853230e1a246088d73181603cc63d46898b1e16242a4862d0d12163c2c48549000a249c42a885323f21b74698847101f230c236ed187058a07440798ee68d13239c5fc8bfd03a314bc53d41018cfe347400287010202239c8f1891f17ca30445fc81d10bf61884214886d0e0e4a4c6068bfd10aa214c355852f24a621cc42686dd0dae119c1f9805d0d12128ca64491fa3c6154c33f8d1d0202239c380890b800a339c68c8cfd1a0617ec97692c527d9239e002823504822f92080c701000a18740808ce71a32340c6418cf9046a18848db467f8cfe33ba080c0110c3a01a40ed83c30b260ee41df858f007e4d1408093968cff34744a489430cfe239c48f80fd1215247e111848708fe00a42428ddd1b864454700891f186603d4635491f8f4647e4926869b04be56d46fe490b8e462ff423d848117f22fd488a8c090d363014309895691cf088c312864d10b21d9c473885d80aa217233fcd1d0e3e1c04383894903a2250c485891f19d634646898e310d56343c33f823b11cf03f45f0467f8c424fb4473867f14fd247e2c4858f12a6357c07e90db123e37724a9c5890b1e11ec243895301fa247c5fc495381fa2fa24a4c00519cd250e3838936927f242c6834937800a17ec2fb8d42924f512c32686211ae5247e8e3891e924b16042c79366923f15344424919800a2f941318c049213001448c89091a75246613182611879245e00283c307620a1c18c88a492171c2c68e490984ca308a47acc090d3a3012477c90111de098c47a8c4f1acd23be2c785810a42001469088ef052e2bfa480c58f0b02148451d8ac511de23d610e823317d1237e0028d4f1a4a08845f648d98d0e1a0c58b48d38d0e4552467c0051a7e098c70f48bb8e3e1a2c53f48af8606296a455c3b9077e1b441b0924e8d7b0dec2f746358022100412882eb232e35740d694650d7a0084af593fc83e318d40f8865284d7078c13540c7802202ec06348178022030c96b48019eb6396c0bd8f348d4f02dc09f463b8d4e18ea2efc0110c2a568a28fc0110a3e000a26bc00f255d10be78a842f1cc6089c7dc442f848208a472b41f786f20b3c209401192ca25ac00881f7085d12feaa59173246d10d61c393e2885f25944b584bf107a10bc2cf85c0885f25944b584d72c12004421784352ace233a26bc4bf107a25942e0896a897f22bca7c896e88630f2ca81438b85d63632137c8171001004646f826f0716004426b426f915609bc457838b08621574492896f12c20f2c1bd83ed081e22843ec438b897e004413789430b8620f48b885df0716212a2efc01104de0fe44a144bf8bbe0fb425f48b9a71620fa457c011127d229e12882d9057d228eae288fe91370f2c44d48a1a2ee45c44bd489b86f6103a444c3891b191f1e4bc954a897f12fc2e145ed8b6a1cca2f3c59d17ed177e137896e897f542441e44338d061caa1c5c0110d06250a008c43305ba) (q (ReplayFast.packedGroup 6 0x17ec11b933e860b47ac2f184ac83a300ac23c85d282e747d400593f482af16dc3738732827b01ac9a841018712483a02fc0472791016e02d8e5f08ea397202dc48308fa3f9a029c43f28321102003c03f08a900060088001000e017c0ed85e90c920404391872100b61c4c321965b0be204f4309815700a636c434d8dac82af1c7c8d7405b8022076c39187210c2e50cc933805b027b00146d182391a61016e00280531a5236c411a823b1af62fc407884db18bd014e0028239047e090c69f8d2517ca03c426d8c528003017c8f18000809f00a402980868003004409e800700b6017c0ed85e90202001439185930e4216242c0858f00024d74311815702e6074432185f1107617cc182929310a6494c9988ce308ce32f45f2804f06ba414a0e8c58f0b2600142c4858126ba055c2a48a7a82e7017c09e80010b1e164c00285890b024d740ab81010bd2001c02d864907620efc0b986d10a922ce4b19871282e7017c00080050202001c02d81db0e460ec41df8d470c8620ec1948a5a82af0014296852f0a62351c9f88cbc80030404003805b000a0ec41df800123160c9c52d80110202017c02d87210e46076c00380010c2e17c48c5858f0b12190c2a4813d02ae07446d183011935055e33f8db6800300442f4810100be001c0ed86490e461c84000861302e617c2000c1010bd217ec02f813d00b619240ab8dad1bca388431192930606215442991f924a61c4c0f7933100023354233852d27e1055e00283bf0762040419485e90bf6017c09e800700b6055c31683050c464a4c024885510a621648fc92530ece07b49988cf30022076c1818c55188a33746068073020e0654353802082af00141df83b102020ca402d8b3a827b001c02d85e9020200141d883bf1a6a369c2fd823902ae3774949885523f2491464f918b065221b452d400780b6017c2f48101027a370c8f180051a6a369c11c85fb0e423774625929305ee21b442a91c923f2001c61080d30a0e1b3c308866b1bf904f602d85e9020234740ab894919f233cc2fd823928ce04f41c088db1bda0d7c01b85fb0e4247248fc80071842034c0f7850705ee1b3c308866b1bc90e062c4858f17f2303437c8549182214bc5d4413d827a33f21afc85527da1be46f9413d84721d64a3385fb0e42188c625929305ee215442991c924a6001c9988507070232b41af86cf01ee184409e4381853a32e21afc721195a306c36783bd0c22329214ec107032a00ec41b4157a3c6017a02dc05f0bd2055c2f4805f00b6478c3248ddd21b63bd434d86a11c0238c46c3405b890e11ec8f18bf911ae379402d8e310d42360a0abd1e320c9017e2f481011a3a00141e183c507620efc418805f053a0e041dc835f0ba22f945fe8c0d09022fd430b918b02ae21441938bd9180a2f44147856a8ba300141e18593078a0ec42c48581077e163c24384851a6a38146e186172316055c4288327193e37f414789c70ad70c041338a348773369c2438bf087032fa42438d5e86bf00141df83b10d6e0ca441883b907022f945fe830308f61dbc5fc854706be2f7419c8a58870300141df83b10d6e0ca4418848708fe34d46ee802910da502c3a487950a8e461c97a8cce853b17a4080800500be20c468e8cf307022ff469a8d5f0e3622ac14e4381800a20c45f08ceb19ce063446288ab0bf633f468c8547117508261b693aa80bf17a40808d1d0e3e08244a485fb1102017c2958d030df20e046b98d5319161884922818b236e1e6c8fc93cb1aae47b442a8409007e185c326874508b211ec2dc85071ab617442b5438199e6017c29589491a06220464186250bf649140c58301236e1e6c8fc87c910aa0e04a25833b08f61be46f98dd711ae4454901429d8df2382202fcd0319d625244408cf3197217ec2c4858f0672017c97a872f053a1e8c23d91f9248a1be42a68cf923164d8c64d45d18a5a5202104c5e9020200142c985890b02163c49b82091a5234d4690822d0ba20c142958cbd0672017c397829d1a5a11ec9ae911511ae34fc34d8d3a8ba300146948d21045a34d42e88cbd030a0ce495545d1800a350c69a83bf07620ca432485930b1216042c7852b0a4a321c2888b3708f61c4c2a3935c841304042f486490ba214ac18287130a8e17a408085d1041200141df83b106522cec00283bf07620ca41e185810b1e419423d803f1bda0d9c46b81951bca14944928c9b099a1444618828f2519082644086490b021c7c2c78da71abe21b431287130a8e37740318c4b1b8600fc1b381950a4a327ca8292451bfa1e548c382090d360a4c34b8e008ba304042f488af0ba122ee6758e73197122be0358649269a1c4a2e8c1010ba217a2440c2390446354a2e8d05d19fa33cc6818ceb0ba232e2436cda706063812316cded0606368a2f4c5e901fa18b23a4c3bf07720d846d38d5f0e923822426cb410cd62aa2316cd071a3a040400283b10b020efc2c7862d17e22f945fe81f10e0a0ca460683030ede18e4329860d0a422fd42868b448edf30440028be517e20ee41df8be906c21d2610f8c028c5b341c68e81010c591c6e00283bf07620ca46d38e05046e22ba316c00519ce07c4014862d0c1a294499186530c721d2438d82370442354a3a4cae919f91c6e1df83b90c720d842c785890a921c7c53f876f14f6299436a87491c12) (ReplayFast.packedGroup 6 0x11f480544b388ea402a258c4b10f4a39aa258c4b10c62018c01484b31dc6306c30c8601115e0a4c80e9391204112ce01484b1043a507c7f9860709661e543f388f7249a308480e825f1b3912ce3189187185632b2258c063202a17ec65284b11cd6306c42244b1a02a329434f821d1a2e32c423887950f3a1a848c3925323f64074605844311ae3fcc4728757096612c4a6f84f10f9d32966529014996340544228ca588f6402a422cee300c608746528e6b194e461c4228cad81de3c42653c0290ec20212652c5fb043a4e0c8c380eb18163c423d2c631043a03e40798ee31e2209840178c2b0f4a3a9c3d184af1fe647e45ff88332029327e26d80f31e21326e2a784e514f522be42e9265115d32661218e6a99273f8c11c8fad2bee4074647d36919171a6c8104c8980da01c42724c878312060c7a280a11ed132163888e710e2d320e241931c98f700f49f7495d86a60d1c087472b83560ef4a3245d3a79a0afe410890a83bb100416c81dd04a20ae4107890918f62574a3283c707b229cc20082d903ba094415c820f121231ec15f88a70ba619f41f58a6313ce320c54883eb0e562a348c78d8d02961dfc3ec889b130606842748111165a2a0a395c4e10e55320e20082d903ba094415c820f12121c6c3748a8d06c6138454cc5c10296417a4aec40105b2077412882b9041e242463d83bd03560f1c1ec83c9019a02ac15f88a70ba629cc5418a6313ce16940da877f0b4a0fac200895d2a6a260c548815f153131ee20082d904a20ae4a1588a6921310041d582f105e60ef448445d387ba174a63cc3cd18d531de04c81a498ab16dc62a4c6b85a633c2633c3cf0fb21f6c8bb878122c205fc0d946a787121a9a631cbcd23991e6e2aa879a850700141414c61800a50fa02fc00500bd317e39f8cd298bb0b2466b466d80aa19b262ac16728c5314e002941c989f00149fd48af80aa22ba4b0c38f12c100661fd801898930e246244c4b832e4b92622c07118c120ee00293d68e371cf441d44c7898e1c6a61ec60f27a130e6248926287df0f44a7142a187de0a822e8c4010ba130ce1f0957c8d4f10043534c31a2f63212614c3ef2a99308e0028f168be30e242f84c1b805e31e2378c2370de1304600293f8981b001465f4c09872a5632602c38d251d300e2b385c28d6b0bcc35a4bfdaa6a1f6235ec3ff0e7e0b02270c59b150a58442cf89e7019647145e48cbb14e6260c53183eb07960dec49386bd02962a24270895915211386b08859f13ce471453983eb0b362a140658cbb14c62f244c194fb11350e761f4857509c21eec409839d194d2fe66dc8c0719312fd66b185be97e30facaff4be99a7220f25f2c405078d1fb61f087ec97c300bc925924c911b0b8c446429785323c0c78782971e011b062d286c0914b076c0ec88a51f823ebc10e8fd2926f087411a90a4914b22940ed81d90e164942452c1db03b224dc452823117bb08947ce4bd987d652d464e4699859a1a64aa54bd387120ca25e8c3cf1a912f3e3c0883f17e52e762da8738966f1414a4e4b35871e4f3a596c3cf0b4a06ca595c685231d2c8e0ed81d9163f29243858b0e962f0fac4934aff82224e1a574c6f50a992b161ba8cca95570f74147493f9f060d048784263927e098c76f42658fc622ca131c2651db2098c76d430186022132552d32f23ae551a45dc563104d0cf6552833d11763de219ec341067a41ca552d0b9067a3e02396c68b01c61cb254fc5672c912a6e17187d494cb0e4c20d48659872219484082211d492196119821d1d29016e02d886494b70fb4a7d95029493377c72a8fb904423e9a4e3c687123126162d3951a92f70f2c35e49798ab2332246fc15311bd25be16a916a8a6f13947fb900b0a6e3d824b5cf711ede415a4b2c14b266525860b3930c92bb0f4ca22448d891a15224acc5b72915255e1f58d651165254e180924503164832452c8a5126d2526818841292870614730493f84ca3ea41308fcc84cb099c1328f9e926f076c0ec8fa11f6608747e148a583b60764af48fb0857f100412882bf03520f841e382f105e6177c05e80cf004113f637a85b709fa19fc9114721857e17a415c45d385d618d43908005114a174c1944927a436072a492c73d119d247e2ae85be9233038c793490b8aba29222efc2510bbd242612888a705b2177e15c91a30bbe0a1a3a0c5b50e820ffc39b49018a4a37ac29048f5887212da477c14b11cf45dc8b048438b82210c25b48df87d6237695181ca91b758f491b48cf8b565512141c27705060f1a19ec33d0672420a45dcf8106763dd2048c09701220082457c227258522ae01884408143028402080109103120ca11486d8bc60e2417585e50bb2174241dc6e917a520de319934a906301c423548278b3616fa3cdc4f10a751dbe2d984fb20dd1d6695694aa8e93057c0b180c68e5f18fc15786b904291c6e32d80a509590046008917e8dcb0044ac541df8022077a361c0111a191ade00886c28d4f004496f467f802232ca316c011277d1846008882684b3004412c45f1802236f22f4c0112b45174e00888dc8ba30044644456b80221b921dfc01123b1049e0088126877b0044a8343b9802231da1c0c01124f90d7e00885f08043004401043278c4a01542fd823700520c9c99a835f010e0dc49d9944a86bf17ec96743278c4a))) (q (ReplayFast.packedGroup 6 0x3da20f6c02908e6009c26684cb20163b8c80e81ed1f5a08ec561817903060c9c7b441ed899213340148447088a02047df807b004e01240278c2d002a01cc0d28879028102060148473004e189411782b501021d8c3b091f924a6160c2228489099a132c80590011dc6407499881ed1ed2312c7d6458381021d9c42c822f005211cc01387e9204a17dca254081805211cc040885d1f590c9e0838049088a13342648879247d020615a8081004d0ad6117802908e63f8c15a83271fa23eb42fa85830f323b8a2fac625005211cc01387610ece461c42c92f526fa3da481281070fd208048b28e228b07009423984c598b2402a15ac02908e63f8c1218027098a3b8c15a8fbf0c4a0c9c3368fad0ece50f42c142b5805211cc2b6900100ae314415a8fac898b15b426245e99f5a01843f344c59fc6090c2fa404f809e3f4415ac2410ada400402b8623005211cc0138d151a32186c6168fe30d3e408430f8ee3004a1a84042901d0ece17a442c937d204a1fa410086b10d5e13141418731056a1a5a30fc2410beb402c8008623005211cc013818d011213343b387e90b0721649be9024809f009c0248d15009e090c11d8fe318223eb2027c56d2002188c0148473004e012468a900b0b063f8c6088fad0bea3da40c1933124b2013a2facc17004d160e013818d118a3eb430d8ca10ee63b8c80e802525cd15b62448028892b0284771420b848249047e8406580ee20a2014c02906d61924013918b0e2500a60138fe3005202047d640299fc600a47df84951cd6082c0328027201615b460b8f68841705e4462838f261e4002014c4951cd600a40328027231640942fb8055041605e48058487256a512a105c4711fa21254735805500520194013918b204a17dc324900b090e512c105885506661c348fc8419271e07ba2b6c487030625fa24ac0270c3a3efc21ec4710279019601380651fc602047d6823b044639ac30e8fbe8103186c6164065804e01241218239045a39ac7d68fbf18f6186ca13813503fd012e3978794804f01947e88081202a3d1468a900b092a39ac2438027200210f47f184d30ada3eb4025942918c240947df85f7045e216a2b6c081202a01947e880272002134c80584951cd6121c7a285fb047615b442d8fbe8adb020480a84951cd608ec0139001087a3f8c7a2900b0312121c8e3819f091225fa269c6250c3e3efc8108077248110f601390010102405480584951cd6121c0328fd11e8a090c21e8fad064e1dd44a98fbf0c3e0ccc81082af23a110f60409015201612547358243004e40042438f451a2a31847df862518761d9c42c92c711624072013cf4520161254735818901024054243802700ca3f4431184d31fc6090c3ba887f1f5a17d421e901c89a7020480a86231e8a402c24a8e6b0312121c01380651fa234542698fad009650a481285f70a2221fc9dd822f1ed23efc0398c1089a7062446244b1a3c63efa24ac065027b03f47e8406589a6125c04084d309623eb430d804b284e47f40328583242607fa032c4b11f5a509c283813d2002020480a900b08f6125478884d300ca186c0258517204a17dc38993d903fe026c7b482f702f215b209ec13d09a712547888081108a400480a87cf09a521167358081202a09044228f45004e020480a95ed20152116040901509623eb434f90210c3617d44b1901c89a7122495444b1892a3c4404084d3108e407473590150962400423f805718a220ce0778ee2896311c47df90150962191415b92e289a7405446b87e6892b211424a84971cd512564228473092a3eb40409015046a3d140198051285a314445787631dc640748fc861309a620cc12f808b096122be04088478d424052422c4951f5a020480a88451cd60144350901d06323b8c62888470d3e11fc005902110524002422c03f108e2114771486fa3c64002423c2350bf6027c1308be10d4212bc983901c908b0c643f3c6a1203904f60409015027a1f3e31e84b0892b020480a84950f9e122480047cf8c361a8426d901d12c6408224ad1fd0d42132c80e408181023c4430684952646294481084db20011e76306849526461e5626d90208edb01ec5288079010f18e461b40819e8a0204036806500e201bc7b48e6b20023efc0bd80272016322423e808724b2110a040c0812015178634e901c810321c480080810f29021e02a8082810302047d681eb1cd634546298fbf044e3d140c4802700aa1784a3d847d1ed214b40438761230e307c43792da83d71db480084990c1a327c991902081033d143ce8fbf25f63f44a0f93ff1dc64004805808101e639aa040c261006608cc0c4805718e60204812876323f207ac3848fe28f4b3dcc810479d88e21e5607a8fd089631a7c8104471896240042388e6b00d630e481091f50d3e4052238c4711fe618643ce901508e23fcc303802900aa12c48008c1b1dc61e543e7479d88e23fcc25890010d421e9434f901d052623ac810447180aa12c4800821d0f3a405423892c318164084788848928ad11c601487a3230e47e4653847111ee11cc771831920391e7625890010f3a1f3e9ff8f108f3b01ec16280d9283e03fa3cac295043a1e5447b80d3203a097c26787a50f3a40523d2c055043a12144239187194d1e7698b90210c3222ba3cac79d0ece50b430cc483201512c625887a51cd6) (q (ReplayFast.packedGroup 6 0x19348008029202a1894258404fa016013c014901500ae400431180251fe6326c29591b71e89013e0278fbf0052405402f8fad046a3f449b4902100ae400426d80f11e21017e02b804f1f7e00a480a8025007a03f47e8823f1fc6402c21293d90c3a1394293831d0a9e2e8a02bc04f0961014e1789552809f00a480a804f045204f2027c43d1f5a00947f98029202a013c80e95f71fa203cc78885f91816461c429944a809f00a480a86a1027900d62fc944a805300a47df80351cd6013c21e8fac809f402c01a8e6b26224004a3981d9009e00a47df80251fe6017c7a29417287a014c812852d0a9e180c286844300ce041c3fa83bd2392015a02fc06d006a39ac9889001009e00947f9850f00523efc31893bb1ed2017c7f18067022251cc61e83dd204a0cac30182ed05d651448df405f806a39ac01e849b27b1015e4558ee280a73f8c0148fbf006a39ac98890010c62013c0128ff3287a4094286910318263da2027c0351cd600947f98473201611d49929000806b013c0148fbf004a3fcc015803500a61e9c3b384c480a700a47df80251fe600ac029805f0fe1014e02b900100a63da403a91f480a7015c80080531f5a00a47df822b00aa00947f9802b06724fa4103862b052640849c8901d0a363b8c2e693ff1fa23194788405780523efc0128ff30056015c3fd805f8ed2131202bc0291f7e08ac96d8335183e0a4c41a80531f5a110c02b901d27221a1c810405780aa00947f9802b03a6345c2ff8797087e13c42d084a100ae1f443b1875b18b214f202bc4a11ed207640128ff3084e345c278843b0b421f443ad853d185e3d1402f80470e96027406f80111e21014e0148fbf045601540128ff30056345c303803500a61d8c3b091c923f2461c9298c210eae034c0f7940b0b420be417f805727fe400460f92db0886092c19b84f109421f4a02bd0250c16097c0128ff3184212bc8c380291f7e11c47e880570116407428d80fb1dc5017e27a81051209015e7df902111325012029c0291f7e00947f980350056131201ac0250c323fca014c05f00a639ac0128ff300523d1401a863900ae4bec788805100c21d8c3b291c923f247b40438fe301023eb490f8473091e402c800850f0eaa136c7b48e072041020611b865480c300940408ff280af017c0298e6b004a3fcc0148f45006a015c788805100c21fc43b480818c32020a030c05700a639ac0148f450c7200947f98081203a4d2c04384731fc61bc47d6806101fd02060298e6b00523d140128ff30bfe511c805405780be014c73580251fe600a47a2803527fe400423c805701061d8c8e48c190101017e0298e6b00523d140c3817b1fc64b647b440538c7203e477180531e22126c9a5901d01fa3f4402f900118721a74810405f804a3fcc2598d4480a718e497d8f731fa2408424d934b0bc1013e0278fe2805300a431c80251fe6071c735805f091e402c80084e500ae4b646a58fe300a6320c040405fa016071c73580251fe600a42968885200211e431c934b203a076c68a84e525b201cc6a58fe300be0224029818d1f5a3c445618494838f00a4296849b1106402c29584e4810f00947f987092016307481240298052013e38590288053021c788804f005239ac7f18639011247046a5821520023da40c081c7046e487c7d641c7804a3fcc23c8a7b166a25fa044cfe300a621bc31c934b203a02247e882af0f2902260128ff308f200aca16876323f223b426d8fad28aa4082043c04f005239ac7f18639004a3fcc68a806f25f63dccb1c805f1fa240840298fad27fe4d2c800901d08f2015c31488ed24aa119a027c0291cd63f8c68a8473009e400403b91c12016017c0298fad004a3fcca338081a04a01b63829028809f00a47358fe30c72117402796391a963c447b48181034a153c0718994809f00a4735805708e600947f98d15009e01bc97d805f1fa23eb43038c1b1065013e0278f1080a7345468c8237047a3eb47e8804727aa4fac15583112329013e0148e6b08e63f8c805818d00ae00947f9802b1a2e136c26c9021055e3f4411e888119061d8c3b09025239247e4929943d19c63eb42e586eb0eae51e42848052805300a424d852a805301a490a86391bf210049f18363093600ec0ed80690c7237e41788021242a345441d8fad201600947f980e5121221bc22e84750a9e29ec59c81e3158d00960128e6b005207ac80a4029804a39ac24b8028804f4a4c8004025809e40540438f69004a400403a8870804b009c027901501023eb4a0b8fe31a2a01240438f69189e3efc1158107201606340ec847d038e3c4403680a11dc60094044947b0ec214b48c392db066605da0e3c04f0f3a4052043c027009e405480580811f5a505c7f18d150296021c800885f1f7e017c037876c810f009c027901501023eb4a0b807b029606948058fe3031a1834024848b10e2504c9fa918b08b200547df90250a0e08ac2e782f717f6459409f4081809e40540408a51200102060279015010208840438fbe8103009c0279015201611f4024941f038e3b8c80e860104ce17f2027c027005211cc0408fbf0ada400431181ed0fd24094805804f1f5a08ec462884f031a060c4298fe31ed2494c03983532b4a482a027c02703da00a480580811f7e15b4800862308e6186c0278c2d286e01cc7f185072206) (ReplayFast.packedGroup 6 0x12bc2b58743201a3fd4a92922108aa405c01f84871cd915ae275894689931d0c2d984eb084e40347fa85c92a4a1324229874d129a185c7a38511204d132e2168429099515462d992c089fb0864010844f0a45124627e84e9092114f60ad8c9d0293052429d44fd8b56546c27e84e9092a255228dc0010b2d1256214842b0929143e234846b0bb2002c22b4509a7ce145227ec3eb09be25b449284af0921111622281492c49139667d84108963038c259449192a2124446685a72a3612c438c896c8923139446685a5079e0fac275842712b6124427e91771012072c0e6814b01b214243ed8781036647fc08888a919ee067c04984548a130f3c1f58429085622cc2088907059a2454697950c89fb0f3c3ec841105aa23ca248c3cf07d610b421587ab0f7a12443f0877f029623fc0d991ff06d604440d088a889cb25b44668719096316941e783eb085a10ac3d587bd092222443f0877f0ffa052c47f841103660dac258811102fa551c0d088ac89bf53bc40784c489a70bac1c38c46899710f440d853a898b10a4215868309b912ce214842b09be0732258c42708561a7425b4495892a4dc224bd50b092b1a0ca674491885a10ac2bc87930395123e0a98683231d122e47f87d922ee0fac493923902962ba449944898132067a238c6f50a9d119e04c81a2888f11144118793087a0e844c54445885a10a40a9853a88830d54157873a887f443c767822b214910f6215842d0ee110ee17c93890151018e031847525a64b343ab4425899645ea1dfc3cd2c850ef61698c348773100c97784d6873b095c054435f86be3ab4110904886bf087c1158e7886b740bc11b908a86b3011c9f5434d9d560894745434791a6408a19bc73f0e690cd6166916a864f1cf42f641ef8d06325a042c3071b9207ba02fc08500bd0c76042872a814302140504317810a13f2048c08501210c460428748861b021443642ff810a18d217cc085102d031e04280c68023021400842ed810a1b9215ac0850d6d0ace04286a6853b021433f4291810a18b2142c0850be109de04285d084cf02142b54219810a0efa093c085024d082e04283bc840f02141dc41f3810a0d7a010c021010b23c404288a483db1ab411382331e2507aeab681db83b642841108eca83b708ec1118e9083b30f7c268408591e203f404241d38d0e038c1ce95dc838f2c7c495413da47245e48af410581fa292206fd04f1d66088484840d387962f62045c3b70b161ce2044c92f1bb240dc1179068810f10145ce408583b60764591892a810734f4208405f8d6e017a040cc07008e149a036c42f0e163f4c73682271f8101861fc83f116f1017e2d7812722f9015e987961880ab53d4aaa8732809f0fb4a7782d52309012e0f981de80530d6c1ac83c6804f040c02c8746804b00a480a80251fe6009c240900a804f009c025802500521274027404b80aa3f44014901509a601547e8804b01ea3c42025d00b0052405402580251fe6009c735802b0aa240942fc80572506141c96780271cd6012c0149015004a3fcc0288c4d1e8a50bc87d8ee302f206340c180411fc60a447b44057809600a480a80251fe617e48dc4055a01600a480a869f20421f9c0148025004e013c24e80551f7e3fcc735802b0096405432c88eb056e3c44a168763239230744969025095e4cda02ac0251fe6012c01490150bf2512c0138e6b004a3fcc0149015201611c47d681d900aa012c4298859230e1d9c60590fb0cda3c446438ee2804f013c0149015004e188c030402781fa3f4402580251fe600a480a85f900ae1a7c8108c39004e00947f98029202a17e442a91c90882141c42992530096013c248900b200215446179331204a3d147b48195053a041c3cf8fac80af00947f98029202a03f47e880311dc600dc2f4404b8096407402f80571cd5017e0368fbf0052405468a8d190482090c11d8fd11fc6017c7d640578052405402b8fad046a04f202bc04b203a01b47df806900ae408401490151a2a3464afb8615007a57f47e881ff195220e413b823f0c8a3f8c8008c230d72136c66082b31e2101b60149015045e088c1148e6b1f5a57dc7e84057805240540368fd100ae3efc11782231cd657dc7d6405780da3f4401490151a2a346402b805f26d23eb411d8e6a80db00a480a8d151a3209041148235047e39ac7df8fad1fc600f441c8218809700a480a80251fe6012c7e88241045239ac7df80f91dc6351434e87a51e2101862489000809700a480a804b1f7e08bc07e8e6a809700a480a804b1f5a08ec6478e6a809700a480a804b2482322a02bc029202a3f8c6498c98809700a480a8d151a32004c005806f00d201dc7888e6b2002090c7f193f700ae09c40254057a7ee07e40fe830d0bb2176c8f7821504ba1ae2027c04f1cd6015c68c8d15005240541208fd104863f8c1178fbf04763eb402f901d0d3640a4810820b055e53d40058e3d068e0d349fb93f280bf185413e953b03f600340058317061a4cec8f785e304ba1ae4109405780ae0184771805f01f63f4202fc8590ece214c8c3805f200200947f9804f1cd600ac0149015285a3c44a2b92a9204219141428fbe80c300947f9804f1cd600ac42c876700be4004a178f11255219147df80550109017e0128ff3009e39ac01580292b2a405202bc0251fe600a480a85f92526)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2156429854c90470ad43864223a10a4394111904686bf069c3f4849c86b7208c1af835a8c4b47a4312822d1c2118967d3821f1f7110fe21f86251d6a08bc8494853a81e15220bac1751c8e396c0c58e60909f176482d48478bca194a422d2191b21210e6c0854890774a1c9914839835647c241ad499051520ce2ce89c2905f4c5447e482386be3a3205ec255004212ac05e481f9d1a0894756481b850e30b430ac28d0c2a0a1a40bd24727792056107816b261902f601080bd0151203e2ce8b0a8ff738aca20929a8feb167c2b089348fe300ec33d47e78ac22eb23cec79d202d1f4e5f485c08dd70bac377840107121baca03832b268248fa3e8d2b1247d1f3e229861718611e9e27d854900ea4b023d2c59f14251e7e2cf859b14191e7623b90028f3315342a4816510511e5e5a88bc1276a28c23cad42705151cce399879508ee31023cacff9090a397a399cfe71fd611fc72e466f807e01240cf46478c8e19ba060c733018200823c5c25505191df638f825117c91dd636787128ee747f43068e6e8edb038cae8465f8cbe1da605384ac8e6f176c39b8767abe21ce23b2c16b02d200823b1cd33050d1d863f0881117e51d7eb1791e312c11d563aa8c428eaf15f49f04755a9ee3582338c3bb190119be338866f03e51cce39980208ea70fb444d46258c4a10fa3a5c6f90e020caa3a4c0051c4d1d1e1c080a88c9f193c32881f28e830dd41bd8b288e670e049af4731a3c6515c8d9472f8036140ca4e46eb82ce10d2104c3cb0411033e0b286ea817b02f4067472b86da26ba393c20526e91bc627d85ad120512de2509565096d1bae0b080208be30fd407185f08123008404895628dcb0a1c1458609292d1b8600a800b02891ade0bd8f4a8d63158c5de46af8d065322127c24f0f99033e06780208d5b1b8414e46a78d0e4a4233fc38927c519b62ce84328cab1a1ca6f464d8e2232140f3c1e70e2d12e621c84b88c8b11fc2438ff68c6b0f84ad74631872e4892316c2d710ed18a630d85d68c4b090c989462382a2255a0c7c3ed07ce2dca013c18f004d00260c780088c3f063c3a3461d831e20ba2ebc18f0bad186e0c787528c33063c3a5460783063daa301d43b0e9a4ada300c37f06f6297a2ffc59f145517f65738b708bbf1cfca5c42f387fe1cfca964283a3460a1c2ef82f30505109e1f684268beb1cfca6d45f18d1653322f4c68719690d161a292388bc30e546b445d1879a4d922e7c3ed079a552c16391688b970b341f4923483a70b340e94583859a020a2b6cbe917e515ae1f582c71d1e48da040c1f9293e02022acd5b31f3d145641e8bf289971b4400e449785ae12461c9927888571e2c445872726661b440a5801c88531b9c012418f831e12442cf85150852257c24b8491031e167c21544298922063c2cf875f099612442ae88a90a5a0e8424b8429039632740a5853312660e3c37483650a3a37c224bc49712d9137e04c91ea8997063c248859f0ab11316365833e89631b2c600449585ba536a245c3cf02b6249a152c68707ea0a9221ec3e1085b03240e2418f831e1242213d4fb077d063e466818f0e32109c4ad859b087a202c262418f884e10b40c740d1817e0344010442d92da256c2cd855512be10ae265856d0cfa347c48a4427831e10b44b6848b1152109c5e48950884f122c454812f0b5e1674213842b092a2fcc335883f120e1ffc1f08cdf0971122e2ae895f096213ec09d85b712460f2c1bd848a892b109c215859d108510b62d7842d23861252216c0ab0e32109c216842b019625442ce84de8ab310b421587bd2305132e26585c0896704b4843954105f20594046819e888b58fca85418f896615640c791c512a1063e0c784910e3211122acc18f092b125449e44458b3a1112284d5cf0fc1137e3de87fd247909be1da80a8831f063c4b6826f0963257c35e893c84df257c1f5826f12d2170c258883d122a202426f8d1e899720f440484ca89bf19f4265c42908561372259c4b307f2137c259c18f118e234425986bd117d12ce46883eb04de232c214842b0ada170c25988b7107a212406c840510121f8c26e88b30cfa229c45a418f919a063c265812f2ad21424499838f0a7b14e407c819c8a73057c0b182f88997132c24885390b3616744a64539892214565e5842d085634043de44cb831e09bc5e48c5712d204444ad8d010995142621684290a79132e213842d0856166c284418f831e22a2264c3db28d91116216842b273d063e0a98429085a14ec411877d0f2611140e583a10996166446681cb07ea0f9449e90630222063c1b5889505b62452248c26f12d1111e1c4940684df132428a8447092e15ac248853911a216aca43906307b602ac088826f09a22552137c427085a10ac13745398a2a160c2b54515888e125c2e5849109d613242ab894b119e2302223c447099313244af4447892e15644b684910b4615ac213842d08521d0436885391036205422388a90a2a555c08d89228ab315ac24884eb0aae15644a5889f2aae1c6c48e95cb1251160e91685830e81172e3a1856a8b0719f436885828923172c24884971282261449c45cb892e256c4b685b52965160e21684290856137440f85388af31d74447950a84df168425c826f0a2915b61fa84b0892f10a42158496899313242b5c4911279132621384eb0992) (ReplayFast.packedGroup 6 0x52c27d88a12af6096c8f1866308964fd44114053826e2d043a987d90fc220440298927abaa170240ac3eb158a2da2190c37b124d04de377840103520f7c1c4830d05d6140433f881525ba07cc0b482b324b604dc010832904ae0c82189c8c512da0c4c68f868d088d0c4e462896d12661564059831290e721cc5b243138b721d141898b67027a0b54541431384a203241f082d9051a111c32c81af000a06a420086ef232e0f1c8d9895f06261ae438849e1879a0f2c55049b387d62b124cad5e12c922d4a4bfd23505a62b324bbd583279925b649980b30b2a57ec4688cf110ff0b544f04595879e167c1f585950b7e2fd443f904a92c703640ee49338ab202cc5c3492786ea2c8245ac83d109245dc3f188b51166239a2acc0b3124e2314059893307fa0b6c44a839312a60f6c2ac4933abf62fda2accacd16822a0c0f182d10ab12456168952891cf48e455648e183c609a23f6c66b05a61fb243ecab3113a28223f6c3cd233e0e7c1364779815624ca0aec2d103c6410a059c0b30fda1af40ae859d0db7170442487e3136e22cc4c7415d81661fb446286bd05b2347c34684470dce00940ae868f04a216742e0883f0f0210144db95dd01b20ae447380ab2c1a25d20aec59d0b8220fc3c0883d22ee1c9429683330db626dc43e95dd22c21de402c815d02062cb44ba47ed8166179c4e9461faa1e20f225dc40124d9111e1f080c905b2468c33983e104a2032430a41af84a21fb20b6c9590f4e1cbc0b6414f81ca039c01040b397e62454223859d118a20f442491770fc648e425d9161116657744728ab3029a053c41e9177247220fc3ff81af07c2032416c91a30cca238405944bb922a12ec45b40b38b3a0374ac394fd0062187c059491597e624541f58447118a20f442491770fc645840e6889b0296036414186ef0cfe59144728a34850710040d483e104a2032416c8283114d245625d88c50bce2fcc41e86ef0b3a2e6c2db8d1f0cfa24524afc3e104a2032416c8bdb0fda539c8d14053880216bc8bb917128b62a941d68257041e049c02981c4919f1174984444789762314223896d17e60fac41e883f109245dc3c087e32472458444d814b119e257c4b188b313d9258e377896327c525b65f98969942620fc3c08c271581258e1b5838911fe0f344f548e79bf203fa17fc38905fd111e25d88c5088e2fcc37388c51a3e19f42db883d0b3a2452223c44717e516561e789630b2a23fc3bf818511cd111e2ce883d107e21248bb87810fc648e44b49161119e111c2198a0a92d320f48bb923922e2111ca858b5c888f1bbc2234963a2c60f3c2ca818b11fd111e200883d107e21248bb8d7d0f021f8c5cd83eb22c2226c0a588cf088e28124afc3eb1136256e45989ea92ab21243f1883f0f0220f48bb859d115e233c8b0494b93de0b444ee44bb918a0ff416d894b07b6473c44a94d507261c1c4a9867909762fcc41e9177247223cc803856316d9254e16d8952897713ec2d795cd2b621484055843717e620f441f91770ffe48e447984ba92a70944494437781920dda4a8c2d1220d253661f8c271551252e46286bd0bce28c42ce889d17e62b8441f84970f0230fc5a848f1907a20fc8bb8781247223c24a3d45b0a29250641e883f22ee1e0491c8c3f16510fde1c283f6927b02ac1bb493990221ee249ac0e3230124cea8594bd2b0d24be164953884db309c058826c925b159c5b1492987b603243f695bf1ce9208645d88210fed248e1ec82dd29a923164078923118a249e35e8bb6901f12fc4078bf6910b22142df49238ada231435e859d123b2fdc58e4915901245dc25084dd08ba15242a784ef02961ef41d081ca9213167448448858ace2212484c9992c922baa483ca0b2c9225da482c63f1a9523f69ed80fe91ef19ac4c748f38cd62aca478ca0b184e2ad242dc85b0a9123b63418687133522e6b248aec91330f34566487f82fa22e206ac3e101a9122e1f8848a8883101422045958b3e319a0f6c1ed0b291d2644c8dda86430c843a4467187ba19c2413c555104d0bce1eb82f287ef0b5c93c430d88020c321bbd22504a20ff416b946507b221fa05ac3f701690a861bb82a08eb3169c3ac48eb87d6412a31dc1790c750bfe1ee82fe91a30f3c51048cbac922d6a462c8c51196234458e880f0865239616a8c8c91a3232c4628af10bce2bea465c1d31195233e1e7916302fa23fa465c8c50fa6167425f8b8880a7014c17c48c5918a0fac465880f0b8220f442491770fc6072c0a5899915ce226c466caeb18922b92465c1d31189231e1298255095923164588af89183072c45fc14b189122deaf085c1107a45dc4db923916b522d64d9923916a502ce3b580b28eef1ddc00448b1abc21f4a457cc27187e2a7215ac3e9058e4a9212dc5af0a42148c15a825b024d22b628086c903e5096e255825a915753ac0da48a98e02153a452c7010a99227e59a8dda9133470499e83530a9d0bc65f485c2817b35c417880bc903747f45f1828881ab339406a881a8d6f1adc7c646938cb218cc3494885a4722d8a440cfb71f9208947ec487f981a0a1a43bd1c11bb611c60b3847090e318249e2410f8776043c1c0478ba5c61e2a437c5b71b8921b612980a890bf00fc01d85228f171e2c34a485d80ce01aca70485b8436152a42cc28d0c2a19ca029c16900a5)) (q (ReplayFast.packedGroup 6 0x2622345c68b126921ee2508d7690e705c47c1483984160a2a358c6b108d120c69da83792671186e2d2866b0c35208e1b6848a902b0b4c06947bd8b4a58323a0d437051d1b661e783348d6320c42fe46818d2e23b481145fd8c7a478c15e4465939e17f423246058c1219cc2f1934a8bfb1d0c30289c3297217f230dcc2701621e1440195168c0b270c33c88f7203d119623289cf0e36270c2fe89af0e7a55ac4e6817118e117f62f489988b5f06a41f0877c8a6b1cf4ab544f98dce0c9a232c9d308ca273c4db94ed0ba2263a264c9cd13a638cc4d7446593a626dc4ba83cf12de260a216c683079e0db4449438588ca0e140b68053091e13241ef8bb30aba26541f58b6706ea592456288df0b322264088842c899313e4afd848f070a05b448f883d22ee1574b128994891f119417983f2810b18140424465870a014c0b883f302da2ecc2ae8b4102a611944bd899488cb1cfc7b54385870a119424783f302da014c5eb8c492baa052c2d78b83175e158c475438587e6119424783df035240b417fc3850e7e1ba42f3921727a6198417f4465891e0fcc0b6805309922ecc232805302da0fcc2478bb3099216ba232d5e112f62d02231c46308ca18a2247d5fb00a605b424785350b5f247c41e91772c4a2e1a29acb830b2a287a247d5fb00a605b45d9848f070a0f5c0b680b32a862c2a247d5fb00a605b45d9891f107e1e042478c3f1681123e0b68a2087e705b42478bb682ab15741f986d502aa15cc487448f82da014c2478bb289f305b40298bb282ab30940aa85ae89ef095c010430187b652ea16bd21714ba241462441c587ae534a0d7c3ff0dd2534c1c68bee82db1d8402982d702da16746b788b315b105b618082d702da014c2ce8d6f17e620f48bb856d162a111c34685fd05b21c7c20186e90506039c39d857b04a20f8406481af01ca0714023883900410fde1e6839b8b3a31aa180c2d70b3a014c6b7859514550bfeaf886950c7e006216bc2ff06020b5c0b6805307ee0f7c5c9855d09ee0bac1c48c490736297227bc59d1195112e4ae82f887ef16745c9855d12d216fa17fc2ff0603112c16b830107ee19e42ce855d0b7e20fc3ff883d101245dc0b68725094235b4ac89649116e2b0449d83a101c20374335939f29fa561c27b84f90062186c43d86e9203a1b6429a868109b9112e02982d706022e4c1fbc3db02da19e41fb83db07fe1cfca6991cf203e380cad9866b01fa24ac52243f78e7e52ea180c2d70b3a014c180844b0aba16fc41f87810f5e22bc6b689fb13de0e7c33583f68897283c4aa8bf286030b5c029816d089616740598d6d0aba16fc41f8781129a27dc16d883d0742592440484a10f7a21f439f86790dd20e3490b8c5f0cfa135c33d81f909ba14d488b9071203a0c047ab444b8b3a2fcc41f8781129a28aa224c2dd06250bfe179816c85af0b5c02982ff089216742ae88ca8893167422542ff85fe177c0b6431387b2535a17fc2d700a611242ce855d0166242216bc16d05ae1d0438f82d905fd0b5e0b6859d0e820c4c16b86b10aba16fc41e917710460a0a358c05317250b5e1f082d68627014c40a83130b3a15742df86b1107d208e06c95908d631e0435843138b3a2f3c18948158e8205b41ec82d785ae179a3a0c0530e8220542ce80b315f120562b68af48ea7038caeb47418cda05b2358cb33279a284a336c3d905ba179e39f94428627283c61f8b2e831f0fac44d416d8cda179c189859d00a61ac40b68d6f16e62b6c1ba83cd031e332c5b9416d8b3a1d041f58d6d019232ec0b6474187d61d042ce8bc50aba2fd41e58b508d6319b42f383130b3a014c3a986b11ade2b6c40a87e110222f5c45d8bbc902b0fac95282cf15151ac602983130bce16746b78b4b07d61ac23a9c59d1ade03241f586b1169632ec5de88bb10921f8c4728a8a8d631d8444d466d80a60c4c2f3859d1ade16545164663859a10422f3c66d06250e8e1e582cf03c64d541d183088323054c0c845af8daa544a2acc01d00320e6e26b807325124ba2189c39b0bce2e6c2ce8053062615642ce855d2c922de22acc67716e50c4e1ed8321178a1674189444b8cee2d5a135c2d104d50dde1bb895287ef27bc1e889dd129623821cdc0530bce112c5cd83f70b3a15742df883f0f0235b4059890711e225041cd88b9127a06d21fbc59d0aba16fc41f8781016628c42ce889d187e2d4458e83f715c1112e2ce8b95145a2fcc44e883d107e2b6c8bb878105ba48e461f8b7322da2d2a224c59d0cee2dc2190c2db29a90c5e6098364862702cc58e425b87f235b20b6c6b12c922dca059c3f51ad9014e02980b3138504e614283c505fd014e499896d0166231418980531a3e2264346813907d605b4aea897e82db1b9c2db871f035216bc0b64139826e04e41f595d511322d041bd95c682731b9c68f85b709f616bc4ac82910a4a15243d38521027220a49fa84490e260d2418b4053862623144b689330ab202cc029825b159e0f3440a425b918a02cc2ac896d12660c4c029825b079a278409d88b511762b2a12dc0b312da24cc46283130ab2014c1f5825b10e622d445d425b82760c8420787d922ee17444734053976e16e43a28679026e278437783eb00a60b1420887d90fc245dc8b8881122c24cbcaa3814b01b219f48d3820f04220aa4493917722c2) (q (ReplayFast.packedGroup 6 0x1a1c07182a3039e080ca8040ed804203949854039951a03b401c82dd15b900e6076803905b22b7201cc03904d603c45e38b970d322c62027c04f178d03b601c825f0cf2531411682db01da2d3416d825f298a19e40f1906d04ba1064139870520d60bec1e88bc70faa2c62139c0fd037103b60fd9287284a03b212ed06d08324132116c25f298a19e4135874502f203c48898399045a41b40f18b4c845b5244a4493b71eaa456476a817b045e3e6c1a990a881db52249db948522ae3b4411790a6812b0eac9b9408f801e002c0bb403980720b7416d808f01fa00e416e80ed2912025433c94c505b6599c31c82151a961cfc0d740ed80721cfc07641db8926076c11682431d21076e850822b1d9506e60dc81db046e08e476541db9d6208ec88640ed812a00e416e94c50cf20b6c04780ed037207ec2ec85db0d2a1cd437487fa8373413483382431cf9025601c82dd298a19e416d80ed012a52247d4409580720b7416d8419011e105ca62867901fa0252076c08f01da078c56e40ed916a2cfa04acd0907fe1c7c04a80ed03d607ec0fc85d90bb6003434a825d06961cd2076c71f267a1ae439a866124e90256684871f1c06076cab681fb03f217742ed800d001e36ca047ca43150224bc529403984d600e407b80f1011e025416c8679298a2a347ee94c50cf205e41cc870b0e121c0c92e921724764a742c286330d1a1ad432781f31756183403f852104ea3b1204ac039011e173413580f102f203dc38f82df151a032413f80c504e6025490a8639002a01cc10a813f10021c2c35c858b24b90256587870b1255023e13580f102f200e407b871f011e0b6433c94c5253234245468a491fba0e6416c80ed0e3e0aa4157820f088251f42c283e30372112a047c26b02f203dc16f827f04e609ec5468a49011e4a6c35c8398811f34144168bde807309ac01c80f1011e025416c94c51fb90256140826a811f09ac078808f04d605e41cc80950e121c0c385925d0b0a1ad490b868d0c9e13b2249d10d1d6208bc84743b988f6397a140c0f1011d02f679d8f290306391a04ac0bd04d603c416c808f812a2d3448483cb011d09d62b2855f177104160248456817b531401c80bd04d63f74078ca2712aa29c205ec26b02f2531401c839901ea03f427684731cca401c0c481831e7e3d94a48835314923c348078fa91cca3b7c7dd942f0bf6513a031c00d2bc500e633c884f00c60b64135817907322264385871f050209d43328a8d00721ae413e8104812b27b45c2408f91d62c62031c6650cf20b64140827d04d6213c0bc8a8d144e18949a586090ce61964031921702ae08544e581711eee3e2c7b682211c9e03c42498a2c80c709ac16c817900c6485400a800b00d205d437095cd027d018e37f826b151a289c0478b0f0a0e2ffc2498fb31faa3e847ec8fd700c60092047c6ff04d62a34513803902f20ee40788493012a023c05e81bd12bd02f60a19285181e02f43ab89cb1f1628b677f84db1f090ee65878a8c817b100c1b283b90179189633c884f0c4a2a32513c37d06fe2cc2312c2d904fa189410b80692535189613e86249417041c93441d783ae2bdc1658a7093f7002c09f4741a2f61d02463c8c70b2d27b659f8b09079623aa4afc1790286257c79a95a9140127860b1815f0415277683f954f1e3926562ec91af19b5262603981a48c530b749d244f389e618a24bfd31b033925a69ed896892db17f48f5496981ae08646cc495f8286289c79a495d859e0b1c529495586f629824a9d299276e03fa4a6d26b1851252e1c792f092830e3c0d2493d96362ddc1028a8e926b34cc16149339f564c8c7d349278ae614ea484c5e915ed13565fd952b09a9241e06c81cd22ee1f64b2248f1867e1e62476c0e30d0e4ddca93929091d734f447f472187760bbc39047c1a95a046c3e048e797fa103a46fc1e314d109ae1358bb4918b0b641288c6284d72e5c13588c50e4a1d1446f82d9151a0b547e948c584d6119446f88c5179a0fb458c8a8d169a552c8b3843091bf1c943a294ca918b28bc1e78335163122de05c820b019e20c604681a48bd70e3c2f5461181b2563a2f5c539034916be1e791a08a7b0f3c41845138d0a0b34876426b84d62e5a1acc359034d0efeab4812f0a7909ae232826b178e0efc2f585130b5d17ae16c871f151a0b546769197071e2d341bc8fc28bc3147424e45af8bc228ba289c3e1179a111c2d780c90bd604240de44bd880651da1dfc5e9163109ae33c94c504d61d1480f42e981f6410a135cadd07d61194a6288b704d60ba425e87db0c220efa25ec7ff145e2d34aa09191094202ac2cc84bc86170234010426b85ee4dec1df87db0f5e1efc3ff8a8d061609ac1d180ab016204445179305037e2efc2cc851329f922de23282e9071e531433c88b7151a0bdc0f18379209a22e6a4893b7034d22de5178b4d2a8214e462448b5954e24bc57148af872a02648c6465581c61952450c14b0349048609081310041226697192168bc322642f0861196ea0dcc54645e185b20fac1e7840f0d821f643ed80ab22ee1e04a3281cd165a03640888b4d2a1a1784308489985ee4dec1f583cf081e2c5c3ec87db029645dc3c093b5177e2dd44ac945c85d3186c56e41d785aa0b3452941d583aa075c3e6400985d2002225cc5a1094212e243ec2cd0592) (ReplayFast.packedGroup 6 0x1b24b0292130dd51fee4b8801f137109961f5859b117635b44248265155d1d463a88b5506122d723a8c151247245dc41e88bb0ea22e3a3f3d62522f222ca3a8c751231d1c861c28053139902ee12b80e5095202ec05440e781ce1c823d8d1e701351e6e5158c9d1411190e321854e8ab30bac1eb855884b30bac16d83fd07ae006400e8211041e05a412c80c70005090672782411f1112ee8568e9d0486432a111c2230f3622f2194c2eb09760014194479b926e088a2fdd387107d061e0c385fa8ec3581469347518d062e3a27bc4f725751bde1ea859f03651b866f786e10d3a1a7c8a446e1a29e1a848a544cf899e03fa33ac2d904a20f7497c43e98bba176437b4083882e020c1f482f30cea16f43e94675a38a274c2f889c284db0f5413645bd8b3e25d2265c7511ca10fa60b6855d0106105c059859b07d20fec2658029096216f21f4c3f50166262c3c888910b36167c1798353082a552c5184353978238cc5b6402987ae1c7c014408382da105c041835303a626da1a9c1d306a61e940594353a2ca0e12041c16d082e0d4c33a887d136e0fa484c80828ceb0d4c059859f0f4a27cc16683f51d1e58921a9c67510fa0fd44db8353082a27221a9c59b0aaa0d4c9194675882a0fd44c59177107a1f6405988271d5e0ad45694573859a04f2265c11107ea14b405981530ae623744dd836b0da2501cb11920e8967412c0a589cd178a592448784cb16e105b620b84b3039a1d840b683d705ba46a41d983ff181219d45d985f1178919d65e685ff05ba46a41ff84e72c521e6a0b6c16d0cea1b823cdc7c717891d8620b81cd0ec212bc0b6867915b21ec433582c91f9a28ac07d954082db12bc0b689cc8ec3105c25981cd176619d68e285ff0fa50b861ea859f0d0a552c3ea918f11160b840a587810cea25fa34ac59f0fa5073625981cd082e1a541c8879b0ec11bc60a58c768d2b1bc434a47a38fce2f0234ac3910f361a521ddc83f0f0220f48bb83d52c6206cc05583ba8f37421c0969541016e030c17c80cf011a06723b0d5fb0fa507360e684b28a7b2f0429e8a30839b073420b4661abf216fc41f87812c922db455987f71411073635e80e300a60fd40e6879111221d84330954b05f51d861fa95808617024c18540a18142069239ac9a9130258a2370c38513811ade8e8885a8d4f166c5dd4681931e16544f94661897e274a2dec4bf178112ce259841703a62e4a259c41703a6105c45884b3082d131656089b7171a208450944b38966131437885bc898b16e43a285bd082a13143e9900d0d02159cb0744b38cc212cc3788695abf21f4a330c5bd0b9b16dc3738959098a13ec1a587a70a9247748f987e48b7b3abc3e9450b9a82072a20bc13b15c90bfe61286d502b6105a09dc13b05fe142a1ddc1110775142e285801f1639142e4fb91910b32247217fc2f30a1500a6624940d14ba0bfc2c580288a730bac1ef812d2a8214e44bf450b8a162be409d8bcd13ee295416a8c348a17142c4fb8af9077a2a5a285c13b27622c2c3b0866087770e441eb81cb039a052c06c819d12fe023404983bb26be077a27ed1712a1627e21c5c4f102a6158c2cd85bd209620f441f83a122ee20643b885cd2b210c262cd8bf682772b9427e899905e604ec58e801f13ed04ee2478393163a0e2c41e88bb06122c4409d8b14871745dc91c8aeb07f60e2a27ec99909fa2be42ca89f689fb0e142858c6f0c561a542b184fd15e51a56637862b0b7e21243f18af911ca2952330caf911662a5a285c38518de18ac33096490b7e20f48bb8af90a162332330c563162119660ad87f88c9f55fc91c462b8b362c42312c2d313d1106620c80fd034d061e35b818703023cca30cc8e3276e34aa2fdce531d6a05f472545cf8aba159c2738b7c8b9b13643cd453d8fee2b8227ec433162513562e789f2892757e42e0448b8ace2ea2225c3cf089504a627f8129264d0bee2b3855d0ac62eb417d8bc48897167c2e544418b3e280a214c5552b09105e40e890c87c70e543658c0929ba1c5c38882ef27290d4e1e6898e86971b2c95e43099806209c4858b03162232544fb42fb898a2f02156c67b0503010401d80fe84ff2dbc443427ba38a091c33c904284eb0fac46440eda9fe315c268811f0756476c07642738b6e347c373829111e109ae1fa94d88403069c100871684bb16b427e424787b656ca116c3eb0a79083694c84d4807300e416e820d00720b6c58c420d98ba2b720e7c111182900e601c8b9681c34c0c991407d82be506a01ccb4d0072013e1bc8a8c80730f2c16283eb081a1f648bb803905b248dc58c403987962a340278add00720fac16283cb081a1f643d9807d01c22c6454681e30fb61efc8bb81cf139e25ec09e81cb17862dd40a586f510de0abc04a84d0839f101401c94ff09a2315c1d58111023e0c241718b750dd20e3cadc836100420ab498540e195ba0b1406ec0e30d4d01f61e58a8d009e0b1451783cb07d610343ed8781276a2efc3ec91770396052c03e89cf12f625645e1407d858a00e40e78add151a01f42738baa80fb252407080dd07960fac20687d922ee072c0f187db0f024ed45df87df10c61ea44b3864b048e0914354807d0c5608b45ba820d18aa1e8c5e181590c3108b60f183cb07d610343ef87a9048a122c1a084291785073e2b58adc81e3)))) (q (q (ReplayFast.packedGroup 6 0x5b413382b30666002405682f7018604ec51884d5142502b617b80c302da156c09d83f500520e5405682c7056a2f443ec811122ee45c40e5814b0a66068ca8a8099175902b617b80c3027612fc5cd40098b7e21243f182b5142616fc42487e3056a20fc3c0824b29d622ac0568b9b07ea412c0ac957901b61c64004963685670bdc061816d0276077c13382b307ea412c2df815b10921f8c15a8b5a84cf077c17b80c302da099c16b855507ae00a41758c09145200a41eb82eb18120bdc0148395018604ec1708bc085af0bdc09d83f500520e54825814b003a2f54418939a84cf0bdc061816d04ce0ace2aa802917f20d4a133c2f7018605b42df883f0f0204ec1fa904b02b6077c0148a09184e0eec3e38bb683bf0bdc061813b07ea00a40b6852d03be099c624814b2096072c8bb87d905660bec84c866285671cfc16b426783be0bdc061813b02da14b413382b300520bec84c8bf9066a0cfa17dcbf905f50ace0ef826705ee030c09d876d1581099e17582f700520e54061816d07ae3024133882715a5099e1fd82eb056620f20efc2f7018604ec0b6802903be2fe413341df87ea077a259c2c904d112c617b80c30ea604ea004c6d3001110ae215843f9726056c5ad442b907a45dc8b081cb07e22d6a061c02917f2030a0efd04b02b62aca0e4d5d518f1030e01481c9072a04b41ef9541016e030c93b957103bd0e861c385388697166c569433f95aa155456d42fb9576155455e41c9839257e4014951f15820bec2198ae085f70724014951f15820fac4f994eb15a657e4014839505f615542b08ad904ca2b2217dc0290b7e412c41e883f029645dc3c08c4903662acc0888c9d067e2b62004c5bf107e20f482595790fd61f3402c800883930becafc85bf10921f8c01481c92a3e22cc50941c985f657e42df88490fc600a4a8f81c911662e320e4c5bf0052547c42487e3039222cc18a41c98b7e20fc3c09615022221243f18029067e22cc014951f0b7e20f440c9177172613c464e8b5b1892052c29d904b03920e8426c939e867f0e54186c5010dce347c347868d053a22b497e871285f70c3417d95f906532fdc518430d85f600a41ca8a290aaa1584515826514310beeafc82fb061a0ef418acbf717350c3617d8029072a0afc2aa8561077a2e4c1328b8085f7547c01442bf877a2e32159cd8d15c1099e2aa8ad284cb14043738d1f1ab20a7212dc59f13e5096602294f684af4c3c32187ee82ab0c8c18a413796da30945e040d59f06437c29990f0805300a417b808305b204e401482f7010604a406a80e71066170441e917700a604dc4e640d58252035402984c881ab16e40aa874500520bdc04182d904a2033412b85b109ce0354619864c84af00a417b808305b216e40aa874502523f4c12481290ff5092616a898282ab00a417b8497010504de64e89ae825300a417b8083070a04a4073c71f080a35741ee82d9019a039ca32877c81cf0f7412882d9019a02ec33a828d0c2a039c010412980520bdc04184970b721d1468d85b905ee020c0148497070a1d1416c81290b2a04dc20a8fd3201a159c27382d513bd04de0948029070a0bdc04182d907ba0944066828d050e16e424b8745026e16c406a84e723aa193209bc5950b721d14afc8fd3026e158c16a89e2826f1654b248a08825300a417b808305b20f741288385019a0a1c2dc84970e8a04dc20a86cb0252173c273834b0636193209bc02905ee020c24b875082531e9446541018b362722014c10100520e1441986da8053040439082f701060ff41c289c300521452080c15502521054080898f136e2724092c2d3079a166c6784101826e04a40aa93af024a10546a883df03523a1c12482f7010616e420082eb07124b74159832904ae0084107928b14ba04040a58c130e8a1b4413381e5087e4a9c5484249849259245ad826516d904de17b80830252055420a8137049219dc5ad8b6d15660b4c1e68563252d09262cd8eaf15a6188c5b64029872645dc64e89af05d600a46c689d282ab4714094c12902aa26dc4ba83bd131d04a612c8155049204a45098a2b0fce27ca094c1550b3e16542628b9317361b2c2ae964916b629746248073025205ba124c3f90492096c50987e71455096e2cf859504b62e4a12cc259057e1a0484c859507d62b144598a3114121f644778c48857f055426285cd173509660aa82f701060fe400f8a1313e6426456288b314121f6420082eb11110556179815513a616f45fb415584b2055457083f904932b644f9859f1ad9055612c8155049228c45e282fb0b3e247cb24883f16f21e0419f84b0849328c45e282bf0a79055612c8393061a055421584b10ab21e0408886d10dee4a9c0a98a2a82ab09242cf85ff02aa2822124c6cb07f20bdc04183fd1ada12cc5158b710ace0b6c1ea824917521dfc648833f82221bda186c2f7010657e416d830d2a6a20f474385be861b3a1c330425984b22b8417b808307fa0e4c1eb830d05d61b246c68d27107a1b2c45d8ad2861b1bac365833f13e62acc564859f153d096628082f701060c3412c864f0d960cfc1a58a310222167c37b877f0f0245dc41f88848c9f0bec330430d8a020bdc041864f04b30c3437786c903e61c8c12c464f8dd61b2c19f8bf70b3e583c50485670c9d1baeafc8bf68d931bbc175839307ae) (ReplayFast.packedGroup 6 0x1341cb827b238a058c0048247166a227c15a83d105d229ac5488a9b14a90ba633c81e320c241241b782e191e62d9a15ac679109a4414830909b043e298a13dc0db07360b8406d804d072e09ec174889f056a007c4f342b580120ad217fca09074e27da174d5f9009a0ff416d9543075a516c5e5427b85c2036c0268397001209ec16d889f15220ad60f194c729123e9213dc2e1009a0e5c0048a9103c62204b168fa481bb0e5c0d240db809a03746c980da81e3078c168827a81b7036c2ce85bb107e1ebc335804d01ba058c07884af0cf2002412382b514aa078c83042b587a2092c63e8a9103c612ca078c0dd009a364c00480db01ba01340b180f1082d058e1ed8137872e550a078c3f52a7a2d4206ec04d01b612bc33c80dd0cd61cfc8a940dd929e16742dd861f1461036e02680db238a2ecc02691c52baa2ec40268d93009a4714078891b05b6037458540f1809a47145b382ff176d036e0268009072e058c09b83fb01e257e406d85bf107e1e0400f879681b70e5cafc8a21146228a427383f907f61f1c06d89f7107a0b6caa1917722e20eac1d6948d1096036433e94b6826f01341cb813707fe1cfca6d82db1c0657e415a85bf107a20fc8bb8781276a2eec64e8b6c826f57e40d785bf107a20fc8b88781276a04dc5dd41af9456282451882ff1451058e026839700120b841ff873f29b6107c1d582e90dd2485c0d7836102c64902174d5f9164e19645a442e18012280c0e4c01f16a103c6374873f242e536c0d7947f02c60eac9208360809b0724560804d05c20724078867905d20d4c33590071a1616745c68bf3107a20fc3ff84b685d30724170866b01e219e40268009074604bc982929905d10e8e078867903920b84335961b200d0ba65998a7303c60b44174411daa4604721cdc9612c5e252c034889f0422137a170c1c901e22e1a0e4c39b05c207242ce8009253e170442487e311fe0de4522439b8012072455442e1839203c456641c985c203c4026835301e207221a9c12f18864c1402280b70eaa033c244434b8b3a0d4a170c3f701e22ecc02682e101e200240928b41102a2d9a170c3cd07360b8217dc55516890b860788bb301e257545d883cd0aaa4a5c1678a8285af0de41d141df96a2077c5bc4125871e0efa078c0f1158203c40268bc9171a315c00484e717025244170856114e6078c7d240f1809a13441d683c918ae047ca7f80cb17920fac078834b024a0ace06c95da81e313441d683c918ae047ca7f80cb17920fac0788103120e04969af8021011a48d416280fe8207074c31540f1801202ec0a7802109ce0234a4880ff058a33c42cd84e1168a2e940f183790c963ebc7d0870b1f4d01663e98af8809b013402c80f113de1a5454940f1809a016462e8af8809b03c402c804d158222745c3404d809a03c402c812502b2040c5c9855b04b7139c5c0404d809a03c402c8ac1129e2e1a026c0591582096c0788059024a01340818b92809b167c2df883f0f021bdc00481112c6202ac296842b01761ba416b8093089e0134159425b80b203c40acc59f062904765fb8b5c81e3284c02cc11d00b20494078815904b50b1e0d682c684b7112c54b4159824a016408e83bd01e303c40e989e881e322cc3ec917722c2052c0ac80f105f6096a19fcc5d13e90bee4ac8a2a84b745dc91b84fc81e322cc3ec917722c21ecc8b88c9d04b628241f5838f0dd203c44fb425b8a665454518411d84b6047408cc3cf0b3e16e42e0883d107e21248bb87810fc645848b188ff0296046208ec00905f627c44f5811d17e50bee45987e110222fcc510425b80b2049412d83bd003e0bec19f810315b10eee0048aa8867f0ef42ad84e715910bee61a82d5148d096e02c812500120bec12d89eb023a170217dc8b30fb245dc8b0814b0fc220442e085d114620afc4ac85fe857f156c139c4e71431040e27d827280b3040c092800900b2167c2ce82bf13f901662df88490fc620fc3c083eb2096052cae8850702f216e4b22805907960cfc5fa916302330dac088846709d9040e09281030b3e046415fc5c3023b0fac42487e308620bea08cc0090a12256a081c4af0a0e16fc42487e3107e1e041f5904b2ba205e44598059067e10c48b1960d0232027c6f1876b11aa009a02cc0590012256c47d91632c1a00b4081811d013e1dda092c1250776283415f8aba877704943cf8a13001258843c093b5166503761fa82c90b7624e406e43538fa6105a0fbc3791945077e1b686fc824b04942cf83cf03be07dc1338cf105aa28fa0fbc3bd0249077e00483bd155104964f98a29024a077c42487e303ee0bea092c00913fe04944f542a585920a9219fc3eb079616fc5fa884906f21f8c17dc3eb2c8a2752170c00916650b5e1c795b9080201f4010404da93e0132163c5ad0b2e12a412e42b5941227dc39389e6856704cc22785268347068c5d94267a76a1e0441f81df8b3617020d1cb1512222b620acc2cd0c49036e2dd922f0aaa285a04bc131012e069a061d53d144102b616488ec801300a40048d7505ee00a400480c3072a05b4296873509610026014800917f257e2004c2f7018600a40b681df001212c42aa80ad17f228a2056c2f7018605b409d8029072a14b45fc83f52c3658a416382b517a202643ec811122ee142a004c029243a077c17b80c30276)) (q (ReplayFast.packedGroup 6 0xf2c05b81630b8221243f188ff06f2260a02cca79130500b6023802705ba0f642fa8137072e106c1da802d019a0a1c1468059280603740d98cc1016a0f942cf95db0d2e0a6202cc0b5008e009c16e83d9072e106c1da802d019a0a341f2859f0566133a016c047004e0b741ec839708360f9405a859f00c2026454c81a4804f02d40138059008e00b408c815901ce2e341338b3282330164023802d05b2009c05a859f0b8220f48bb811d0232011c5c68267166604e41ca82652be5046601381191735047605a802700b2011c01682d90b3e170441f87ff171a2e1c5c087f5087248f40918d791665046605a859f004e170441e9171008e04740164059823200b401380b50b3e011c2e0883d107e45dc3c08bf7039e0164af941cf85b20e3c09c8b33039e58ea08ecd7d02390466023802d05b2018401380b50b3e2e0418a825d0d622e4c2ad932080c316e4276405997362d6c3c48958805b02d42cf8059004f011c1748119095e0c2407380b50b3e011c03095dd0b82036441e883f109245dc3c087e322c258348b192d5005a027c6f1836b0ed6009c490837906da0774498430980c202d408c84af0b3e57742e0883d107e45dc3c091612c1a458c016809f1bc61dac01392371225046608c80b485ff20bc42386ce85d302d42cf8c3505aa2fdc54842c789ea13ca104c7d315f5070607f828b012607fa0d7c6e70f32055a091d22f08722e9a05ac209008e02d416e8bcd072e22541da82e8816b011c10481b31412011c10480b5072e0b742fa8123058e1a5c4f3868705960dbc85a4123858e27da05ac04704120b741ec839708360ecc2fa80b5058e105c0d981af0382048a0d7c5f11409048e60481ae816b0b1c023820903660f6416e83970bea106c09183b5019a0a34332841713ce02d451842c7808e18c41044123882e27f45038a230e5a048a104c0470412303c462859900b2082402380c9181e16648b288c505fe0f2c2dc95dd19e2036416282c6857f15d446d420994260c2410495fb2bf20ca415f825d0bfd0afeafd83eb09c210c43f08811057e170a194c309041228c41e5896f09c1082610483cb19e2172c16a89d68413011c1e595dd19e2170406c82d510921f8c47f820906d607744ed43098612280c1a58bf310921f8c41e88090b3a577406c80470652543433e84a113ce137416a89ab08ba2824b17833e8613280c18482fe867f0fac2e0883d22ee072c45f879a86130fac023830901ce57ec468887f24690c2602382d9027216e43a28309067e1664afc85ff09f6240a19fc43314610c2602383dd0a5a0f8c0d742ff83a6105a163c78301fd097638f85b709f625640b08165058e097217dc5a111e90bb6a1d874085d30b7449440818026020215acbcd07410736062867483930f6caa141c18a5a07320d9c3d90c5105b60bc848e82c720cc232413b882e2b8a030c25f00c104a60bc812881070bdc041412385ee05b206ec2f70275030e0bc83f2816f05e41c2408583561cba040c01b087500ce0198084809b052c06e4047809a011c2cf80610fa62fdc54b816315c1011e0268047038227cc030c123009a1cfc0618397008e02dc00480990bea3f940308e6d05b602041fa8faf046e2952091c0c3009a0e5c05b809900c20fe4273889d176d030e023804d016e02641cb8c150246139c33c82ed0382288433580c314621cfc80f40c3944219ac1fc80c313ee0b6c0a7877901fd02de0e4804d016e011c00486bd0e7e02047d7900d0366558459d41b38ab62d240d98a88839302dc02680470bea0b6c0e0833f009a1cfc35e8047038228ac2ad900c816f02dc0e4801f1521072605b804d008e002404081c90367078c7d783d50b3e24542e0841915fe20fa05bc04d008e07040d980b713cd06ce50d960f17ed02de0238009010200240268047038202dc50141a381e637fa05bc39705a2192c51882ff18ea0e6c3428a2b13ee156c16d80b682c70b6c2fa40b783c60b4481f4047808e2b4c02380b702c601341cb83db2a86471456685f1152d058e02380b7009a364c57040b7808e0eec026839702c61af41ff873f083e0f240d181b3016d068e02389f282c7013402383bb072e27cc1e993b5016e1dfc2b0917715c22b24378933281b74c442a740b78b36046c13d40a1a00a1a8480340918132028460a4047809a011c6c98091072e47141ed9543056a2f02048c047009a0e5c0b18c150256047c04c91c50cf20f6caa18d9300120ba417d83f901b602444a580b7238615f42bd86b7048e0f440d187d52a7a0b8c5b341a394aa2c2c335966681b7036c023804d238a15541ed83972a86068c17dc04d072e47141ed95431b262edc4978b1c85d301341cb8099034a052c004841716562d420b1c04d008e364c06d91c507b60e5caa181630f460ad61fc8bb12a7a2c420b1c5610f460fe4a9f8b0280c3069c0d2811102964b8437b4047808e0ad402686bd1452007c5e0404781b60ad40b1804d00120e5c35e839b05f6305463b814b02c2051c023830900c20ba2184ca3105ff28244f381e305a20bfc1b782db20710bee2b0830917590ba697093b4856b058c1e880db009a06ceafc9629056a0e5c60a81112b0606ca15aca290aaa28aa0b1c0db02c6013400486bd2bf22fdc5a8416380120bec5a440db809a036c35e816284f717ec2df416381b6) (q (ReplayFast.packedGroup 6 0x2f0c517808310462dd2041c00907d62d3401c838f0dd22a341bc82d5086242e43ec91772a2242ba027c00900be00e45a68bc3178e0f2c1f6833501062c641c7804f11cd020e0048b4d012a22345ba405f8106049ca8d85a70e3613ac0ae80d300be2d2454482d50459017e02f8b3b2b962d82069cb4517762db454282d501a5020e093873d2a36169c275815d0b5204dc0418a1e826f049ca8d85a90b4e13ac38d815d145228ac5048a1902b610e422f85571f2244640478454810728540418a1c824f048c093813709d21fb45db41378ba2048a093c5d11461048e0918127178a2b641e78335162a058c21684e9026d058e1e7896f14bd0576a40846b26c657240cf415981f25022093c12715c2048c0938b51079e05640ef82d9071e2a441bc82d51f85056608e8b1c824f048c2748127079e25bc52241279c66049c0948137879e04dc5b3917512de0e3c4b1413787da16bc1b5837914d618440ee4129879e25bc1e7833514a9049e1e7896f14c5048e50183cb1462296c4f3411d87d60f3c2c1410990de30e423840bf825e3584ab48c4304b253fc0cf936b017e033a068ce69202611fc7ff40b38b62034401080b30385040e0048adc82031334a1d40c380122afcacd8b30816f047c0b0819e816b53a49e1409580125122041c45f0aae44ea02fc557264101665c085571719014e560866b170d011e0048b4c805b002446f8ab080530424203402780122e5a00fc36f11190026004802d00510026004801f004d002600480b4804f00240138a028013011c2cf89770b3e00b40048bf713a5011e0238053005a009c4ba856704e5011e22280470b3e336402f404780b2009e04180b70ba2011c04a802702522aa205bc095004e04a405ac00916a10256041802706f60f2c47f87d922e24dc4013808306f60f2c47f87e110222c5c0a589b312f600240618179016a139c04a81230b85025627380cb0b621bbc98491e3012a070a05ac0091789020e0ae8082808f011c01340838106002401380c309ce02d45c04083801205745cd402780be020c1f6802d0052009c05b857513460f2c35785d10d0603644c7889305061caa05bc0830866017a041c15d016d017e016800913a5009e01384170106058c02f802713ed017e013805f0106105c02984e702020f2c0c7837b0fc2224c40880091806234a080c05302ba139c57780b58ace1112041c027005a266202fc02d004e00244cd841700be058c4fc405f804e0024016899b082e014c0ae8afb031e1f8440884e718062c12013c695097e009c02cc0091461009e25f815d03a6002434382bf0411002602c8009004e00a202cc02d00b2017c05a89a30b2a280a02fc05900a600b48b28083016a0bd402c80092542014c5548b4905a6017c678859b168902d602c80091665016602c816300b204041bd83cb016a25ec47f8b1714561f840a5881112b2124a080c0b50012284a02cc101005a02d42de95c500b1040600480b7805a26da05ac053016a0f2c05b837b0206017c08088ff0fc220442e184e70915040e05a80b706f60f2c0808103114615d42cd86a71a3e26cc47f8b170cfa2db43ec814b1012233c26e410387d6226c3f0881102061702080c0b512f602de029802d016a02dc02f89cd07d6260c21887e11022170c2ad84e7137902de01680b5079604041248cf0816b014c05a80b700bf1b9c2db81a90e3e13ec9028549094e12a43d3805f024e18f4afa93ac816f00245c68053005a26dc08b85630b862104539877b06fa064c12d40b580a600b400489b7172615742e188410ef629cc1be813700fe096a059c3ad26bd011e8b280b68013011c2ef802d00a6011c05991c50012020c22086bd0e7e0b6c5018aa916920f5448581530716157441f87f9168a09ec3c08b27022206d42f392170dd20e3405583ab0d1a0a449cc827f0e1e14a43068276816702cc35e873f00a64714016804702c602d451540b3805a014c02386bd139a47142de873f00120b6c4c78975023a27244c1952f2b75020e00489a2808f011c0bc808302b2105c0b691c508821af40598b4882b30564023816d238a058c35e8a2a82c7167c4bb4159808e174c0b691c513ee1574178404782ba011c2de87d31331011ea72804702b2011c4cc415da38a014a0accc5d131d04de2ae8190824724b44d8411d88524ed208cd299292206fa078c3d103c603c205ac2db05ee25d405b838b145216b405a838d24ba19b42c389f313ce08344a840b582a602dc2ae852d14121e6c3e283f1068a1e3408886d10eb60cdc05a829119222862056c3f1015903c6171836f0f8103769b1846b00e301c407f40b588be249c8254059805a0162030d45f0a41014e01680b700a6273405b802d138600b405b816301ba02d403085c1107a45dc64e873f0602046433689ae81bb00b405b856d133102d60168721005a00a405b816300c2037416d83fd016a267c4d2865917e6267441e838d054d02d605b802d13a6018406e82db005a00a407883db039253541bb80b481e3018416d80b7005a03c400f897281e303c408cc975113a263a078c3fd04a2251a06ec0b7005a203c4e940b586d602dc01680b5138a22344d340b580c2091c1b580b7005a02d44c891cb11ee03c205ac679016e223447b897d02ba261a030c0b7005a26dc0168061005202dc4d14061805a) (ReplayFast.packedGroup 6 0x29ba094cb7b294e2bba091c0fd034a0b7407d80f500a6097c16c843d026a04bc01c85a70296546c0998123019e21b424f84d902521a142684129825227da26ccb1d023a28c2268c0e323ca09aa21ec43d09d610f44578038887b136421e800f0016134407e81a7033e0e3c0bb84dfab7a1c1ca9244dd8782231a26cc5a709a110f621e84d089ab0ddc08e838a89a300e407e9602887b13a436380fd2c0613ec21e84cf85ba1322266ca750be2292a265c2dd00a51326027805288570e142f4838a836b077c1248bf1036a10ac91b44c584a602e405484ab10b112e6046809301f203cc3a3830a84ab16d41da825104aa1d9ca2c44b7aaba07641fb43c7878e0b54168825c8967082c43843a1859a0e8220cc419004d0e6e1cd82c9074512c61eb8a64895343b425483a1010e144c12e44a985920b4c0c8449380121d1424944a7a2861a8489f420d85960b24106449980121a5c249c1d721d9123e38296128917122c7548e9e891721a4241847d217912263e184892192121c865448988fa11fc86a4471a2f61e52233c73d295511961f686ae88c3552c44887912b851176a0785d4889f37e44c487ee88970b6c1c544458bb257ba220c441099606340c58e448883393c7c381891e5d10fe52684eb049110ee57084338cd62eda218c0e3027510b6202825122ca03241f0805919b510a60278398878f077c169820c80970f741e386c300960314214442b879e45dc3ec81d7082105660c882050651043e07c850301260234aa9810f075605641464429875638fa177c2ef072a387220fc08d042d106616a81d2882f126401f845880130024a1241d78012075a203c00912b90fe6004893c8073002401c43f7801211921f9c0090aa50fc6004934e87c700244e543cd80124dea1dfc00929e50ef600494c4877700246e643a7801236821d1c00913190e860048a94873700244cb438b80122c621c2c00917690dde0048a2e86a700242b7434b801215a21a2c0090ae10cfe0048b24865300245ac431580122dd2184c00916ed0bee0048bbe85eb002456b42f180122e42174c00917850b1e00489b4857f00245c242b380122dfa153c00913410a660048b42852300245a3427f80122cc213dc009169d09de00489ac84e700244e8426f8012273a133c009156109760048abe84b70024543425980122982124c00914a508360048a428413002453441df801229c20e9c0091519073e0048a10837f002450041b780122a3a0dac00913c906460048af6831f00245d5411b80122e62084c009178d04060048b1a810f002456f405d9cda181c806405984a2528c8d1405380122e5c0298b93036a021c02c85a72a3601745cd40afa90211a4427863d0c6e3e547cb869b1f25021e0048053172606d45c0845f172e01745cd84e9170e02bc080887b101a1d6c043853e820300245cb867d0d0e557c57c40af80122e5c02e8b9b0b6a1b44057867d0d0e488c57c40af80122e5c02e8b9b00a62e4c05784f1130a2e32057c00900a62e4c5cb805d173613a45c381b5170221ec406875b08be14ec043c71b087d017600481b51702014c5c98b970d0615e443d84e9170d014e0048b970b6606d45c084e9039e284c0e98b8d00ba17242be808701fa02bc4db805308a648843a681a7072a06bc5398b33173646bc325811b0d063d4a029c009036a2e5c2d9805d0b9215f405789b7010e03d407d8b8109d22e1c0e98b8d0872073c50981af17361a0c08082d91582014c33c80b11de1040657c869701c63c7a057c009172e01742d985c903a62e340da8b810aca06440c7408780122e5c02e85b30b9206d45c084e9170e074c5c68439010e26dc2b28191224d021e0048b970b6613a45c3805d094217242be81b51702074c5c68439039e284c0df8af9010e0424055810101f212e43fe880710121e1c26e81b708ba2ccc2a5908702ca082c0298679015e11f475b4109801201745cb81b5170216cc2748b8703a62e342e4857d037e2be4043857f0872073c50985a50412202c3ff94fd0cca014c08480f303bd042606993dd04a203fc6ff81c1114e04248d742098942537c26e80d908ba03fc2a58093011a059c0b084f704de033a043c009172e19f434180871735077e0048b970b662e04332805301a60a2c39891fd0a9207c439941bf8caa202c40987ff0f2612e413580ab0296152c2a6864129424aa407f405d83a606d40df8b9b2a16017444841d380122e5c2d984e92a4a1cf45cd8683170e1284a85888f11221d743c884dd08ba2594a7041cf80122e5c2d984e9170e06d45c081a90b5653b4560866b0cf212840e78b9b0d06542c445888f0ffe1d7443182fb09ba1a8c5c6845d08f613ec3b7914f2b121a420e7c009172e16cc2d5951883871bcc6d441bf80121cf45cb41b5801213ac5cb419180122e5c2d485a7286e11cc2298455287648848bd85d9001600fc0da8191051506d60048b970b56284c2d48b871582014c0588ef283230b6410b8ec314e5063e0048b970b8e169c5c685a9170e10e489340af80a619e4890405d80121c645c68b81100a1f5c49d8b9709d22e1c2d084390972128434194fd09ba537c33480530cce0174230809f29da284c05782c70f5505b61e7933923fd04de39e813702c71014a2c41378d5a557a069c3a92781020e0048b97009f002402f804f169a))))) (q (q (q (ReplayFast.packedGroup 6 0x4d4c1b1863f0326352a147c5fd08d906763a1805d85b6536c02e83fd05b610841d680bb09d6067414784e907ee0ab495880bc855b115c22a86170eb10a3e01f87b0833b13a416d805d07fa10841d680bb07ee0a3c4ca86bd02e202f40ce8dfe851f04dca5c82db07fa1c740fd83f709d6017421083ad0176068c05e8171259216cca57857d00ae0aeca5494570e66292453e405d87fa0b6c21083ad0e3a473c05d81432a4a05c427483f70346017213ec66b1441067607980bc81770b6ca4781d30f42011c16d832107b2040c48a832107b21e8402380bb05b65224a4893b7085e0d741aa819d04de0df4400427983c6552205dc38d017509d626b809a81770b6c05d954308020eac1b183ad296e108c0a580d904721d0c19b8108847354c4a8540bb85b6108c16d8401112a1e84aa183ab07b20d841b182b712a608e405d874304ea0ab40e98279008e0df47d08f3503c6044c4f94279854e24541d14275862201f418580fe84731d0c11c423fac9e2a0a11cc1d305b6550c1ec8679077a1e8420083ab06c20adc4a98274846b08d411c9043047e419a11cc2390462438213acfa91f9a08c47ee4235a166443411a904c84e31004a78419385624d4a08bc02706fe0b541f58413027a25243ec87db0fba0c5406c80e322ee45c43d787bf0ef60e2cb1281cb2a160ba40a581090dea19fc4ac804705f6045c116819306ee063c141810305ae139c1de4191a76a0bea09dc24902760de40c842558cf20ef4882422f973e19ac56442218fe6172208ec37506f60cfa02ac74500121a5c2544051806646aa024c2d111c100ce019811d05b20b742159165004e06d416283eb071609bc1bb923706fe0f3c663403385b20bb4028804900aa00cc27484d901fa03ec27588d300fe38e472e8e61096a120473286051cc5015602480510cfa0bb4a76811d05b216d439e84bd09f2119c19384eb00aa05c407e81f1017a38aca298a4880930b6411084e900910886028867d05da53b416e82c50b6a12f427c8254831309d453b416b9a6e13ac9914129a022399c9888ffc80a304a438f803305b201447f78d3701fa03d427484eb264639747828feb031205ac2438fe882d709d40b5418999ea08ec121822f1f463f541388fb480a3062427484eb05b234dc07e80fb01ea0144110827c84e309c413c86b929e909f627584cc84eb17a421f4221890a12047304051a646398c76e8f0b00a2120c8024051a646398c028825f02d612d4807827d1a2224cc52495e683130b6407e80fb01ea13a42758e671dc23c3c0c4848320110626028825f02d612d480c827d1f56579c110823b1f7a574c808416b81c62bf2094c03305da0b6416e869704ea03f42748e6702d613ac09f900901a2052c0c4818d02522bf434c8ba082d70bb40b585b301fa09d42c5858905b21a5c08e80fb1dc204fc06884b502e20d2480c834f249109d616c869700663fba0c4c1890e1611720c4c4d11d8e12148a5416b85b21a5c176816b01fa03420b5c16b00660b6417694ed023a1a5c07e8e67201206247a082750cf6050c26b94ab0e0e530a13ac7ad07120c7ca6187d082d70b6434b82ed01fa04fe8048e6703063d9a068d0091fbe063473340859ece40240c28fde80932a0c54885f114a900ce27484eb23fa03ec07e82ed29da047401980bd00921d34a4a851908ae169c2ed805d0b8a000426e828f075e0f742cb813f003612b2019c4e909d647f407d80fd05da53b408e82d905ba0e94983845508ae169c30b80330b9254942c281710a4a240433883dd17a500ce22b86170c1a34dc2ed85d908aa169c98391fd0b8a00040b580332b7a05c2019c1750002352c2838275010a11bc1ab873b1492009424f80d10d5600cc32283b91cc100ce7d380331e7905ae28c867b09ba2aaa042c5a7010a1d9427d95bd02d60e040d689010ce2464a1d2d1fd0016012426b81750e92137c22987cf244217648f58a490c7629f479c8e4708fe3cf2176c11d056713a41fb42758752369212aca6b00a60dd44f383cf04ea2a220d7c71103e21c5a0bfc73b0e021ce20bdc18d1ec102f605e817f02f606247b0417f9cc205fc726411d835e13ac08e41af85b20e2c16e82d900722f340da80fd058a06bc0718687072a09543c787910f6e2244151954b0406081408d8a5d06510956450826a835f00e45e682d909a9047616c811d00722f3426a811d00720b6416e82c50322077c159864b01c61a1c3548c7510c2046c8bb87b304d60a8c0a5820518920ca2091d1f3281e005400581a5033e0e540a3411d85b203f409184e9099e53b416284cb023a0bb40d783cf0bd245ac52a8b1d0c96095407084e0835f0fac4fb8a290942195407185a10f76202c23283a50ee228c427784f10b6a1cf40d78a2a89c3404473190051a6e120c2298fea85db1a1c33e82d905da1a0c58e42ed85b203f409184e9099e09562da873d064e13e412a81f129a20bb4399411d85b213a408e86871615136634186871619047626582d909d2133ca76811c89a312042418ecc823b0b14468811d01c60fac527864b09c9047608e8a4f0c9632ac97f86a8823b047451044cf85b213362748b9f0bd22c0a24fca6d14fe277c36c8a4c85db0bb422983a90e6d10f61f583f50321048e21e812f026a133c21e8123032e04d401c95250b6613ec4524133899a) (ReplayFast.packedGroup 6 0xaa098c1b903b650dc2f04097806600e40e983bd0cf202640988ec504aa08dc04b9060826300cc01c81d3077a19e404c81311daa444c11b809720d904c63288033077a19e401c809908e605e437f8705203a025c19696670262147422d824307e608bc87f42439cfa3b4c01783f11d6d08be115823707e640cc28e9058812f00cc04b93d480573bf47728e3b1de63bb4a1b82431de23bdc015870507e23bea110c60f1a45086e35f85310a5e3e02100cf7b0d7e14cc86841f58b6608820f6d1fd2c0e36d428b86cd08ae217c8c641e780ce09d20f0c14f057905d60d3817507ed05f6400817d0881042e085810d03bd037e9a380de83bf067c06f41dd8b2216342a2854306d1073e26384ad014e03fa0e6c00f002a026a0e2c15311b103a600d801501d1061616a82cd149e563c52b417d82fa06140c08e48836700f4035936303660f7404d84e9210e131401041b388da17649e84005800a47f4a1384c12409063e3a281d700960f1a0c5cfe5031640320c6c0190f3a3fd20c5c18b031a3d1c6098e6c826f117c00c41138176485c602890518bd04060898115154501fe03f801881a309dc1b682a681230fa46aa40778e66006201ac439003306cc03b8b3b031e00d400c8091143230fc2d284e9173d00d601a89bc80ef03440c780350e860e4c1798077137d03460c784e9031e00d41fb87430e4a0e4c03bc18f00ba597434b88d301a100663bf9177031e1d0c09b818f0efe45dc0e681c50efe45dc080801924722d8200cc18f0e860e3437787150e22182c03b9361003101de37786bd031e1d0c0e2877f22ee2cf4999814b0aa201da080c18f0e8600d459c83d70726534c53d9379020107163bf9177031e07143a181cf039a017491b8b00839b32744a281cc839f063c3a18136839b2d8438d8bac838b063c3a181c516c200d40e683f7234a1dfa0e6d60b031d07160c782f7071a1bbc38a87110c16549417f418990aa1c5209bc18f006a017491b899280ef16cc1c686ef0a9a55ec3ab8591026d00d60e68397006a079c3884035839a536c0198077031e00d40e694db072e13a4a4f860b0ca618e407e805d161e062203bc1cd29b60b6c0c781cd00ee427c4698dc080ef0e5c0e6871529b6597401981a50402062410d8a48806b07341cb864d039a07145b0955107fa063caab86c5006a2eb45d486d5004a36bc1a3403587ae0734aa883b3181207145b083fd031e536c1cb852d0b6652bc2be85a90d6e581c01a82210a9a1c540b291f4806b0bdc0bc86fb03ba00d47ec8fdb1faa3ecc1a985f91056513201ac077039e0e0c3e587c91056215c1a98fb7006a3fa20eec0fd1c55073e8028fb906a60ce44128f6324a6151c2218ff8839b1d0c0c74091836647140c780910e8606ce03b8b80815713ec9954091a9da19e4117901e80ef02445d680770156063a03bcb0300ee0b4c0c781b30b5601dc12f84e90cf22e7c3358fcd01f629f4a4183df167604645af41b3831e13a450c80770c362e7a0d8cbe7073e09b203bc091175a063c03b94ed159101de0d887db14320f3c0c78ac9009623fc59d837b00ee26f20d8ca190f022b240258b3b276a2e944c2818e81231744564809103622d8453e83730b5d06c60d88091079e0fb46be87d9081e10441b582d5233607720d8c091079e0cd45814091831e2864a76919d012245aa0cec93f210904de38888170e2904060e28b6102e24c62073c46b0026005459b40df817a0fda060c5870b9102d605a837f06fa09fa05ac1df06f60962055d09f0bd22e7a048c2d305aa28ea03bc535009d013602680770c5a06cc04682130132024c01991a907fe0ed41d98391092a0f6434b80f901e613b4146935f01820484843832b05de1d2c06e87050c8d013603b8391006646a41ff81b30c5a01340488d2b0c921a5c00480ab07ca212c44788630d520b2c1c5409180664744a52954f01fe033404840ab8202038c02683f90596277203bc07701560e5c02883ff07b2550c0d98033288201341ac8d2a809b09240db80e3009a08e2048c4ed06be58ac0d24077892a0e5c02883ff076a00cc1ec8287019a0a24427954300121a5c05581b302f2074c10a80df00ee34ac23980910e0a0d6c0f68865283e10c418186e31cfe00ac1f840ab872e01441da83d90066024c07c80b480ef181447181d280b353a4069404b87ba1c7c01981cd080a039c1288d5d029e229c15c84c50d1a1a3c025844723ce09c403981cf033a01640298a0913ce0b5403b8dd107ed01de4f3803307ba1314025807300ee13ac50c881b07ba39ec227819f0e660a240f0830e80b3073c0ce81cd0e3e10146ae814f04a200cc15c80e707ba1314025807304e2479c45380590156014c1f583cf026e2a0c5b382d506e6102c3ec87db22ee1e0491c81b107ee04440cf4137839e067402984050066073438f8d5d029e039c1ee88a700b202ac2d287bd0f0a200c0e7840504a200cc0e6871f1aba053c07383dd114e016405595170cca0a240fa8136839f073438f84051aba053c128803301ce0f74262804b04e2229c02c80ab039e125c013831503a60fac1c283730d81073e0e6871f080a35740a780e7114e1a34223837680970c7402541bf839e09fc1e781be839f0f2c1e981ce805b00b419f41f7917207da156c6e71089064e1ef81a905d6100c81686f510de)) (q (ReplayFast.packedGroup 6 0x7a423140b180560b6c01981d9016213a438d898505e6295454b89f716162bac58880f115c902c60ec82db01622c720ecc02b07b603eca4140b183b20b6c05889f683b30b6c0198a9681630b6c01580b109d22c2a058c4af0cd602c407d80330cf20b6c34186971df104562d985a70b9213ecade85230c2e1c1c37c8175091a04520e0c7a723d5060e72d8fd903063d6a0d8ccc11312084a08ac4572316217c0ba40398cd606c2015c039022a00ac0ec840904e60e1406d82b5038107660198103022a0e14029892f089507063f683768057076402981d9022a0e1418a81d301b60dcc08a80330cf20ef40e0850700720e548898745000a00acb03803521ed09ce019810284bb0c540e9894d0211076601981150896040c4978384822b00e401982c5022a112c081824b05e61a2c0844115807204549d883770066040c1ea82c500a631fc0ec83eb0fb20e2c8bb825d062a0bac20083871b1a2304084425d98fe1f648bb8c9d05d200148b5810883b300cc081856b00a5045601c826f022a0764029826f03820b141bb825d06fe074a08ac0330206070422591c506ee168c08a96150efe45dc8b895c32a960ba4002810884bb33348ff41c1807200cc0e0800504ba0f5c1c982fb0d962fe413982eb0dde1d843f2427388960b6c6ed82a1036e09cc18483f91c19070601c8033038200e4179844b007200cc17d8bf905590a860e98315054209ba156c2e902121184137425d807200cc0e0c2fb17f2036a0cdc3b52812034a0ccc3970153043c0cd819901521c2408b870b0eb102a604c8199007e03cc46b81c104ba043c0cd808d055a03e407e800708ae47f41458263056e176430b858d09fe0c2c15780a9042e0cbc928804f1471066616981c104ba06640cd88830e12149c1ca87030a6e013c5c58a0f18d22cba169c1c101324d8c15842cfa4a228ca158c2c11ff240140dc8fea83830e3c0cc810f05624c3c0358395013220a4236931101f20ab42ec884f012603f407981c103fe0af414b925104c628ca163c1371fed0b06160822d04ca3f9a160cff703863fa215fcf091e0e06e478242b18b660ac215bc5a70d8d0ac62a5857d115252ba060c57f01810abe0a7839c855b13a408742a7a182432c0dc90d4853b42fc11690bc84bb043c111c19b01f24ada02cc3b507520162087c38f072e043a105c52709f64c9c5ff410f821e02340cc825d040e014c1ca804f04ae0014019809303a60e04105829d1152153c38182230c2a0ea48d789950925088e0ff8222853b09740cc820700a60e540278099294255ec25c410f833209741038053072a013c019819b021d0a3683c9077037241d212ec1d3072a4edc01c828d04ba030c1688f9e851b0e5402381d3072a00e49db810303c60b3c7cf4287a21243e40dc910084eb11cc1a5427188e60d1200cc483003109b6325801884d7121400c42658902006212fc55f003109662ab801884ab11fc00c424388fa0062116c47b003107de23c8018838711dc00c41b988ea00620c9c487003106461ee876282271cfc089416987861372024c3d10091055e01984b2826350ec238411d8066318a08bc60d082d031606288b681d316ac95b803b10f103865688bbd0ba22e2a068c01513f5025600c848b24421222002c1b90009016e08e80d0800b016c00280390d7a009c02380e1012a074c06d88c5071e07dc081409581c2016c35e8027000a011c1e585b7038600e404a8315136609bc462810305a61b9c58b80251f860d041568fb081c31af40138005008e0f2c1bb80e1012a23fc58b87db02961e044ac819081c3001402386bd004e10640e980db045a315417d405b8d7a009c26a838b00b61b9c60791650eae0e140a594a680b70e2c0028131253e016c0708103008e092c35e8b35087a00141e6840d0fb221dc01c83a7062a3534a3540e18d7a036a02dc407074100160dc86bd000a0e5406d400581c2016c0dc800509aa4ebc21540e1800a0c3206dc26f018f045c0e9405b837204c2002c1b90d7a0014132805b025a1354013405b83721af401381b9000a016c13284d480b706e400286bd032609941c5805b058e0ca40a8826b0f1e1d7432a84e7057d016e137838b0ae60c52002c5b7000a070c68f868d115a140414e86bd0372055c373805b23c60abc38980190c1a036c0c7848a80b700140dc85b70386347c34688ad0a020a7437386bd01c21c9452e85f3003214b4063812d0e26183406d812300b5031e1dd82f7004a3ecc7f0862f0d561b5c43a886b0d7500160dc85b70d7a1b9c002825501c24d1c06391e323e620a41c580e902d203f414b40e980c603a40a041699c5606d2063c6e70b6e0384002825504b2095400286e70b6e03849a3824314ba100ca03886f0c7e05a450592e3018e210a12cc6e704b10386070921284b31f442a7425583b2090e0dc84ec81c34b0427d8852800b16dc373800507520c8c39d80e10e25036e29580da800b04b426981b90d7a1b9c0028713064a376c11788e3036900160dc8157003216dc35e86e70e0a038439d83b3076e584cb028005045e194c0eb86370a9e0654245415785820ea41d981570dce1c5431996050ca508be01982de83b7494411f41b989f21cf437394af03ea13ac8cc875682631af401340978aca0062015c033013211cc0bc8679077a074c098809701f6) (q (ReplayFast.packedGroup 6 0x141c011867900be3f74685901f200e1c04385870703aa0094807901b0d560fbc126807f0c4217dc2eb882b04e901fe0c980fd1cc9017e2e8843280730084017c0650046004c01780330056017c01c8abd1716283c3fb877f22ee01fc38d923916ad01fe011803900ca00bc019801300be2af45c58a0f0fee1dfc8b8950b172900e6009802300ca017c019802b058a01fc38d84e9007228ac032802307d6004c162816d06fe0dd4533403995a228945b58baf06ea00e203fc02300ca00bc01980e100ca008c1f5803300be004c162909908221f6c3c090411455017e150802b09d600ac011802f006601942d5951b01c2004c04b82c500be398403f8a4124122a2a032c02b002600cc16284e909d603ec05792b929060eac1d483c9054203d4426837b22d610ec09e8b1705c2052c43786f506d201942a740f5806600ac274867909d603f407a40af805603f4275803309d219e41628005054203d4057843a81eb401c73281930032090c8078fed02e63fea057d09922d5017e0098179005603dc0e680e8804700ac275852d0026054c011825f015e0b1a011c4e9005500864c2802a802700ac27483f70046017c0098020813b01dc9838220810333fc67a801903b1008601580fd0e36252c09382a0802700ac0178033058a16ac09280fd0026192407a9483256e0a741d583a907920eb4095838f045e19e48ed8293029e0084492894b013a020427592110b1a0304255860325ee07c40aa870505861ad4150884d047e10ec101821103e60de41f587190be60a1c20687d90fbe45c40ea87a910961ca412286570d56189c17e81e3049e187207ac0fd0bd5004e07e802b024a13ac01585ab035200bc301807701f603d48f19483045e0eac1d483ad07620b0c4149359002616cc0ee8e8280bf03f41fb8023070e00ac25b81a50296017a054d123223a090c75c4023804600ac1fb80a9096e13ac07d80f500564adca4183ad07920ea401986792ad21d3408882230b560dac01782c5045e249413c870b295e59040aa82e1054208fc426843b05c60f9c44681eb081909e60198679058a062403b82e1054210ec8f183e7058619f420691672a8d07ae56c82790fb502a605484eb005502a60f5802300560fdc01780a9022a09f40f8870b024607d213ec02b022a001413e41158b660454a9284fb032e229213ec02f015200cc33c836b05560624150827d0b5e10ea155c02f015200cc33c8c070e9a1154229819f0016176490c91eb0442292411f422184420aac11682551d890aae75e8193226d0aa6b2081ae84433b2c8a48243227907ae01183f7005e0e542148052835f39b47fa81f7200506260c48ec51d6e09947654189831244840c99128831309ac00c914882ab1d3402b405f80660b141509099195d015e02b8ebd1d8a06e475b405780ae4484121911a80af00640fb9136804700ac1fb805f09d600ac2d9802f045e03f40d2817502ca008c22782ab261e07ac15480570bca17643b786390e26163c2c881550d9d008e01580fd004652bc0d781890df60ab2011c0fd034a05940ba80f501f600cc017822f055a47d437f822126020e740678023161e03f40198679005e08bc149823f1cca3f747dd90070dba3fea156c0fd006619e4715823f1cca403c0c99006854f47d437f854880bf03ec07e805e853b047c95b4091a76e51cc048947080bf0fdc017802b045e00cc0d28175011e041c0bb814f00ea01cc275829d0e7a0a9c15682af25ee4f54150805f2c2624d2157c71307d2115c15842ad82ea1c143f482b0854f12dc097948307520eb416194a9235e46c46d78774853b00ac2758175035e1fa414e42a584e244a2151c5db089a12b213ec27d13e50a86017805283b3398c0ec8e60853b3fd480680191cd906262bd857d031106fe0138377079e062c002804f1892074c0a582d5195d062e013826f000a062c0df80b50bde0ba20c5c02b000a0e241378c4903a6062c0c78fc306fe009a13fc679077a43aa139c29308961242138c265037244f20a8c151062909a6137804705f60c541bb837107a625e482082e90efe00148b8952302110966159826e84af3a7c0fb90be8497090c0dc8e9a840b0a9c0f6c29d03860994864405b80b60ca41b8827e83d7478412b41e99d9e099475d41d984ca39720b5ce5f037239720a4c423091e46a2058c0a5016103c68d988370515038e39e81628163130c25640ad807e115c2ec846c8113143460e91bd04e1012627581ec805f00ac274802b09d602c416d8033058a00bc07186850d2e03d4056826d18e900be015922d0cfa0b6c38d85b507fe4ea41798005009213ac3a180b100660b140b58d3703f603f433c802f011208fa017c1eb005e2962071c0330cf202c416d843b01c61a5c07a891881c71a1c0584049805613ac3a180b105b600cc1998049000a54946ed84e901fa03d433c869701c610ec4e340e38d0a02b4136820521464274749922100324252056c6850cf208fc48c4049805602c4162868701c6012410282a30f721e4440293770caa13a45d940498162038c01584eb00662a2439680ad009228fc4c28a4680930964278815b026e05249bb402f81c600bc51b8aaf04da04dc352886709c500be07183f504960f4415287bb0f6a1ee42bb84a3094a1ebc3f5874f100a5474024826905ce0b94271802f14ce) (ReplayFast.packedGroup 6 0xda01ec039071e00f405d80130132139c07f85eb13c206fc0db403d805a00e40b3851d02be083c05d86390026194c9ab860d02ae0f1c7cf806525fa00f407684ec80cb065402f4039805a18e401c8397089d00e601c81dd005a1a2431c94a519a24c3c3f783c700e60194002821a80cb05e400980ff0196507c1de8679218643347518f7f21d6074437f901c807b013c061403983ba00b43448639002600e41b5870b2432529498787ef085a012c00593eb000a10740e9804f06520bc40ad80d512d608cc729403983ba00b43448639002600e412888c5080a012c66887ef2592002c9f58005079a004c0e9804f06520bc40ad8c5b1c9d00e601686890c7226248ef402d80da00e461e806705e6019c0368039187a004c25883fd005a013401e8393010e0d9c41d806504b1021e24d806c80cf00b40368039187a004c033808714ba04e40f54087805a004c0ee83bb0096075c00280b480cf01b401c9311187a00b40098099011a081c28f806703ba012c00281d7036a13541788159026e41da033c28514ba07aa01cc02d01fa00e4111802d124600e6016803907b203ac033870b297600246e0406781e203ac0168039009a0f6407e806d0026108c91280510e0a066c03f8067019a1a4c04340f18072004c2588393091e108a075c02d089200e601680fd00da004c0ee80db0132043c002931101d6075c0da80831f3e36e401c40eb8026094420282b901d603c207ec01307c203248b286e4810f0fdc032c009010900de009825b05ea2454148402d80da51cc009803700ca03f420e81171f3e067438587050e7e42e485790b70392052404381e3005a1b5419e81951e920c1c288829104160a620f1c3fb22de4e920e4c06d28e6072405d8365029608020e4c06d0026019c7bc833d02a209da033c06702e24774196820b04d1067603694730026045c7cf80fd083a019401b90bb29b61c241c6839303c209a4016820b0fe2067208bc1d305a2040a07ec0fd022e01b4a398bdd03a5045e11881d281fb01b4a3980131f3e0dac01b81d3043e421438290810606011c1eb96130835019601b806d28e6004c8e283db077a19e4a6a80fd06d6108c0e488950e0a1bfcb09901d00ca3e7c83e833b005901961068065049103f601b91c50cf20ef4036947301fa08340f1870b060242a408b906c83c70724826908f022f087412440fd802643ac38590b2816b07841f181710e163de201bc06d006e0774002888328e6004c1e38f9f03a602d41b583bb079a02645fc8039822e00e205ac3c70026078c3858fc2806f0f1c01b81bf03d100de01b80b50dda0794a1c40b5816a00140ee40b580da51cc05a838907be0c5c9ce40b5878e01b4a3980131f3e011c07e81d2806f0ccc036947300260f1c7cf83bd0cf206dc5ff90eb20fa2974861870b0e0a00dc85990e9016a23a2111c1bf03b9086e0ee8053062a0ba4027815b0096255c081421182a208060848b2b071507ce08182c9071501b603681d283e31c2c37181c703e208f411381f7211107c61a681b9103d071e017824b00323a72036c1c7002601b40f882d50596004c01381f324f20e2a0f9d489244a0e2a0f8cfb11f8608ac72c41678ebe059c63b41eb8e8a004c24c41e98e8a078e0098fd283c3004c1f1887283bb04240ee84bf071507760ee83770212014c063826f118a174408141dd80a604241e7896f03a500e601c821f0519060e0c990ca830339344a1818282f701ec0c1818102f50756a1b828b0c264ca20dbc745078e09fa0d9c193003244b20c7c1e91d9101869b780610a4d062e86981c3218d05ce1288731057105b607c81bc82d7004c0f04163800e4d8c7af8f6103723d720aad0bf0a1e43220a6d3710d0646b209ec21b0401039e07385e508d100d651e8035147d049e74d8e9d03863a82088d0ad1d32095485840fd83c6040a043c087036e078c13d409f848608b40dc8e591f962ffc7e24065844a08c481940318062004c07c849b0c66487c14580fd18723f3404f80f300c9027e344809f078d03f6018849b01f718cc32994a925ee079401140659f9a098c0708064813f126c00980bb022620ea018c03100ce027c04c84eb09ce0fdc07d863f1bf2085c90c80bb00263f3480f8fdd031e02d207dd00f01e63c347f680131f9a3eec6369006813f30e407a4031987200c407a863f00d203cc009809909d637e410b80bb1f9a407c1e387450506062a018c0f901e63fb407a809909ce0fdc7fd8f0d201e004c7e68fbb1dbe3d9411482950062027c0a686b281ef11b42ec8013036651c207ac0f504e20a94116911a81eb44848a481c3226d03867f681b91ff502be86390d30372437a03fc3a9298101968909061226e3c84753909a80bf017c7308fe903ee3fda02fc16b0032090c7f34039a15642b40dc90ae80670024876402f84ae4322015c5b30a820094ab988fc804b171c28d40238bda058c69b4021802616ac607802115b252fc01085ab181e2d245448013048e2452010c0530b56303c4928bc50ba22b62009c02f0042008c03282a1002600942138bc480270a84009837f00ca008c5444025805e0084011803300ca00944f982a1058a375456d402580ca008c0198ad9054200bc20a80650046004c300802f082a01940118b49005613a416282a108261f6c1f580390fb200cc0178415253e)))) (q (q (ReplayFast.packedGroup 6 0x12400e8131010e0274007800b0cde0e3c0bb40798026012400e80930262020c036858523fa1994145807f01de214402280b90c2e46bc06080d1114e065c03c933d0e19024e009807d009219e4110823f00a6004c16a826d1f950086024801d00ee024c04c9569017e04bc09283190042069c110836b109a0b84050888d0875034610c80c0819b0b541668a54819703d43509141229a06e4896403984ca00e2064cf1b04ca3c62063c01300f9002607d8008805700ac0044025804a0022011c0230011008601080088187045400440c1856e002205dc0e3001102d607480088167030400440ad83ea002202ec05d001102864c280088133180c0044093aaba0022048d48300110236a438008811352bc0044087aa4a0022041d4ab001101f695f800880ef53b40044073a56e0022038c5b3001101be2d3800880db16d4004406b89d60022033c4e90011019639e800880b7172400440598b8e002202ac5c5001101362d580088093002427481990132024c02a80491fae01347ec40498012015427480990092004c7e480f300b2235c5ff80a080b300247848ff7056203ec26d90088093002402a84e9013201ec00980491f8e016415882c101f604a4302869d01c101667e388d717fe3fec3508ff88093002407c8093013203cc0cc8013013e08b40dc8059000e235c5ff91fd08ae169c7d382630516185c02482312b6e404a02cc00905620afc07d84db1fdd0156988800909d202640468009002603cc07c8c3923c611b44b6884f01ee0a5c131828b059d013611681b91faa4dbc7ed404b834206640cf4047808e42fc1358e9e808f064c1328e9a807b196c0e74039801213a40098c39015a430c34d90c4806f1d0c0044027aa36002200fc0090b1216042e48593078a163c2758024803b127403b401182f60602004c027006e02ec1fe801d003e00440048013008e042418a8de705c60dc41018342806f0e2c00e84bf021100760028011003a19b400f800900a6011c4bd82e8806718f4016c02d23d500760088013062600240bc800502e20f8c00f8011003a004c02d803304a210141cc8f79034609040e94033800a075c004817902e20f8c0098f58803f007c013402d802601ac038401f80260bcc8b6801f04220022013c0c70011007e139804b0023045c00f8011017600b40048151077e072c3c888912a160422008c011004d00b600481790e7e00140f0401f87163174081401182060044002800912ae054c174401188120772004c26f0012007c0098011276253fc0659165005a00cc07f801d00260f1c0fc8f73006d00b600f801118ae047c06584e722ca53fc9d8800900660f1c00981f9003a03fc016814f071e553c01bd02b03a500ce62b811f29fe023407980b2805b0f1c00981f9003a03fc0a78055000a037401b8111026e04ec34390ce802300b408780110cf20ef40198009003a004c1e390eb21c23a8c38381d30dc243a4136823b01123e7c60390c2805b00740098033002219e41de801f00120f1c0db90b3005a0f3425e857b023208d40e9402d87be1054096954113b205b4a1d802c802300cc00f8009002623145e683e10192303c1038635037a03fc2bd8039034a0044129811c8073004c02c817f03d500ce00f801d002600cc46283e1019257343c5820709da075431e849c806719e41de80131f9a00241e3402d803a004c8708ea304d6430a004c01f238a0fdc1ed83972a86004c2fa804d0cf20ef434b80092031007e00f826f0446004c2fa8109009a02ec08181f303de0e2a00fc02d04b2004c0198039007a17d4026951f00ca019c0848047003e074a033c01d00260824133833f0c3258b448a4065803a004c01b825b2c5a186201ec21b006500e60198397043500ce0198397072a020a019c033009a075c04181b500720e9c032403983ae007498782151982553c10994f52aaa17640058039093a484c273845a8073004c00e84bb04da3c6c26d90e28067007400981d300660ef401c81d701062fe41d38065261e085466082130bb2002c27381fd08b2049c01e811080cb00740098d2b20f60264136403983a6007400985f50362238c0488d2a806700740098033042a084c2ec8445001607f411a4033803a004c01c402d803a004c00281dd04de0e5c026802d0066376c0e9803991c634ac04c95fd04da42848708225221900ce016800503ba01341cb801d0026547c45c81d30c3208d4222844e805b00140ee8397009a0ef427381dd009a040c18a801d0026074c12e82d104da0e2c858951f06de011a00ec039005a18e4009806500da0fec05d8113071a597c10b8d4b112a007406880672a6e061c34b839b0065019e31c8d4b2cbe019c12c401d91861bfc00e406d80ca00b400994a507fa225c258802d0c721fbc039868900720344137806702a23daa033c70b02f9019601c80da8097012c0ee403d846e3e7a01cc039071e00b40b3803d01b201bc03380bb01ca019404c8c15034a0484008812b0296013c0df82390235019601c838f02ce00b401e80670a3a039405d806f0c72004c032865302be18340ab830b078e00ba033c02d2c7200f2017c02f038e092c85e403d805a00e41c7803d0c72107c31c8d4b034900f601c838f007a31dc032c02d00720e3c0b3851d041e100405d86390026194c9ab81e5086a01f40ab83c7027a) (q (ReplayFast.packedGroup 6 0x968ad869d21c9008e0028067002600444388007004610ec34191af2045008e2ec806b0c1218340038023000a46bc0338013004a017403e801b04b202b402b902303ce07140b140258c12001c0358013002221c4307860d00ce41b48988efd21d6098401a82d5156e2ae2003c005235e1764008806700d6004c000801b000e0094324860f10e21c2c01b802b00ae01240e68259016a098c91589f325fa04047a78f4d03723d42015c06700a608fc21d82d50299009601286e0804700148d785d900ce01ac00981e500460004370801b0056009607a82050d3a1a8402781b92255008e03581e5000a46bc033801300460094212803a8057109400340238bb2006a002c00500ca008c0458011002601b439c83b507521854015806b03ca019c33c8024807701ac0c6402b8bb61764033806b00264aa423694d123d63a240154025800e032c0574007a442001c0288094800b00b40028d3700d602ec0f282b0800b01b4008806700d6004c91080070e9a1154006800b2452000c4148005004a008c010833103bd0016035806708aa003c2ee80050a0900ce05091ae805b00440358032805300a4121818280533a741168ea0804f13fc28d401b802201ac016401780e201bc27d851a802301ac07c8043002201c402a82a9002d0046008805900de013402180f900ce01ac00d81af23e6503c09180de8037016402180f900d6063c0d9914d04d6449a008c01b0021007e01d9141223e09ac760401b80ce50d400980f9007a010c035801b005e005602b869d0029006e05980b10bc6019c052806b060a11a403a957b0dfe005e03580f90086006a00ac063015206e40394011802a005c02180f900d6022402f870b281e06940088258802f005402180f900d6590402f4015802a09640138017008603e403580130312006400e801f29024d6434e813e803f01ac02180f9003a478c033810b0312096400984fb0a86077c0208141028a01dc00881df0636076a00ac017008603e4033806b003a005427d8543034a0e54014801e802b010c07c801d00ce01aca408941002900ee01d81c304aa3aea013c06700d6000402d401780d6004c28d80170cca01ac28d804301f2020402d806b0a3600dc01383c5078206ac0d483b7035a010c07c80ef00ce004c385870502ea148402081bb0282048c06b88f9005e4d5c15c81f1019a04ca021d41f00d6019ca1d8013008e21442ed80b10bb2011407c8043013a1a8407c806b00ce507c00980471cc640141218ff8808f21442ed80b10bb20c648fe943b23d6143c038808709f600940d483af07820a249ed404380de010c6c58d891d42435412180472195010e037843700862fb474f8beb045a3a74023d1eb0a1e01d403885452581010e037819304aa36146c38155219201c42a281c08043019c035802080773b3c0fb912c8033011c86090d500323a8200dc1d90036064c1358fe88037401400c8fea80031994000805900fe00ec030804300361c2c01084d70139006ea4986650026005c02a8061007a009401d801b00861414000805900fe05d428c86050039010e3328013002e0184000805900fe010c8bd805e80c3000402c807f11ae1814158401b80aa006c0869575004900ee000805900fe020c02488d707ee00ec158870b252900ee041804911ae03e4000805900fe004c33c8077109e0ac401d80590e161c1490f819100c2050a041c00100b201fc02a86650026005ca49803d004a042c041850503be023428c8609003902360ef810500bd020e000805900fe199400980170086153c8bd86ff003901fe3328013002e19e403b884f08da11a48f5803d0086002c03a854501be06940cf839500fd01ce0fb8ec680c744e405480191d7d013e253869f0d3a44f2025c2650d3e44ba021c07100de02aa014c00b08aa01240b2804b0042478c00995c900ee00a433c81db031100a600581f8803f008402491e30ebe004c0218829003e47ac03b80b7017e190442782f9013203fc04680730122062406c805302560ea4170823f02d64bbc1f381852055007e021802100e201243af801323d6178c427802902c2150c00f804f00de021c031808301fe25a405881ad0049020e622829b014e0092031c01312da039462283050049010e01080490026010a00fc161004201d40248013003e010e8f191eb0bb2213c0ff81fb008603fc069817300c5007e8f191eb0bb2213c2298189003e013e0098838805300a4010930f0092004c025804f0e9a06248f5864100fe0104145801e80530594025804f2b91007e00981da802b013c0248021009606941ca84690bc61794235800b002a004c06e86b1028e1b7c0d4804d00ee007c07380a300da031c014404f8092012c0d28013025e04d4061804f00fa014a03fc15d028e01c4085854c80f3023c0bb845502160302028c2210dc21a8434e913f04863b32010c021009200748fe807902ea06943a68105231652548c685d90442014411f87732502113a028c049034a05d40838013051601fc0628051099101e60108049003a47f40098093026201e402a80c701060274110866f08a20114994884f243219cc07f88350cba0ea415d80628107004c098806f122e47f4332828b10a2011405c86170546020c025851906a205a41d7881a8107004c332828b0172065c067938d099101e604980790026) (ReplayFast.packedGroup 4 0x5c0b781de800f004400980ff000a019c035802d0cbe00240108259000e006408284570016000c00b84d701790066033865f000a01bc0358451235e34dc0a7806d0356009a003c02d00d6002400e400580d6001c004806b00ce006400284530002213c00d801f80d6400c80681b91fe900660038019000e19240358067000a114c00f801500f6008c094869d1ff5008e011869d1fde06e4804402381c2401a00fc06b00ce004c7e3809f00263f2200cc01100264c449ff80fe800f01ac01191e3003e001c033800508a60044009802521c23ba4860801b003241ec86a84b50c7a03cc02480c921c60a3c12c829f012e2c1a012c023003e001c01691b4804701ac033800508a60ac200fc067109e006c0358067000a114c0118001000e007c8ad400780d6019c00284530026001c000884f0046006c0c5869f0055008e0339328800f01ac003802300620622011c6a100d6004c01681ec800f01ac00980070d361a8486282650dc1001e035801301ea0624370804b007100160098005235e001c01180250bb201ac01a915b22b2109400d801f803e450407984db1e4900d60098005235e001c01180250bb201ac01a869f21d6109400d818a806b004c00291af000e008c01285d900d64574212801b005744cc0e19144804b009434d86a121d9))) (q (ReplayFast.packedGroup 3 0xcc002400380d60ac400f806b000e0024001400780020124079800500d6004c034870501360a042934003800a000400f80030e16012412c80f300260af405086ff0e0a149c60980850a6e2362001c05509f6217415340018022019c035801301fe001c001800b005e06bc000801480170014008806700d6004c00d80dd188a178c3b480168007001c03580130006176430686130036003a001c00700260014033806b020a115c006800b00060c14aba80b32c2e1c14007c05100521b82001c011002601ac03384570016000c0828005002e05d40ef800f071e01e2007c06700d6041400280110026115c0058003001e) (q (ReplayFast.packedGroup 1 0x4c000800301ba5284024807109f64b0442f836680070004033800317fe004c46b806b000e1b847e7804f045a46d2003c00300d6019c000803f08ae) (ReplayFast.packedGroup 0 0x14037801100d6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35469 : (runProg 6 (evenMask 217) (s35469,get4 s35469 0) p35469).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1.H4 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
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
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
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
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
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
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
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
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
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
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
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
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1481 := (m.upC 28 0 [20, 60] (by decide))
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
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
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
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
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
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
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
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4165 := (m.poolC true [13, 42] [16] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4253 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4265 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4317 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4413 := (m.poolC true [22, 61] [16] 0 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4461 := (m.poolC true [25, 61] [16] 0 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4505 := (m.poolC true [26, 61] [16] 0 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4545 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4689 := (m.poolC true [42, 62] [16] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5899 := (m.poolC false [17] [12, 60] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [12, 60] 1 0 (by decide))
  have Z5939 := (m.poolC false [54] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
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
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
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
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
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
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [60] 0 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6323 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6331 := (m.poolC false [15, 53] [60] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 58] [60] 0 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6403 := (m.poolC false [18, 23] [60] 0 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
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
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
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
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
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
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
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
  have Z6595 := (m.poolC false [34, 58] [60] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [43, 57] [12] 1 0 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [43, 58] [12] 1 0 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [57, 58] [12] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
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
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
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
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h15 h16 h39 h56 h62 h64 h72 h79 h80 h84 h103 h104 h108 h120 h124 h126
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u29 := Z1466
  have u93 := Z1467
  have u40 := (R u104 Z2030 104)
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u45 (R u39 (R u15 Z2397 15) 39) 45)
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u13 := (R u45 (R u29 (R u15 Z634 15) 29) 45)
  have good : Claims4 f s35469 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3674,(R (R Z7459 u16 16) u80 80),(R u1 Z3 1)⟩,⟨Z934,Z5122,Z934,Z934⟩,⟨(R u93 Z1590 93),Z6008,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2529 49),(R Z6640 u108 108),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R Z162 u8 8),Z3866,Z7575,(R Z162 u8 8)⟩,⟨Z1136,(R Z5385 u84 84),Z1136,Z1136⟩,⟨Z1832,(R (R Z6174 u16 16) u80 80),Z1832,Z1832⟩,⟨(R u56 (R u39 Z2793 39) 56),Z6803,(R u56 (R u39 Z2793 39) 56),(R u56 (R u39 Z2793 39) 56)⟩⟩,⟨⟨Z406,Z4344,Z7702,Z406⟩,⟨Z1321,Z5545,Z1321,Z1321⟩,⟨(R u109 Z2121 109),(R (R (R Z6323 u16 16) u80 80) u108 108),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u124 Z3085 124),(R (R Z7069 u16 16) u80 80),(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩,⟨⟨Z573,(R Z4947 u84 84),Z573,Z573⟩,⟨(R Z1437 u60 60),(R (R Z5715 u62 62) u126 126),(R Z1437 u60 60),(R Z1437 u60 60)⟩,⟨(R u109 Z2316 109),Z6458,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3452,Z7341,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3722,(R (R Z7484 u16 16) u80 80),(R u65 Z34 65)⟩,⟨Z992,(R (R Z5163 u62 62) u126 126),Z992,Z992⟩,⟨(R Z1656 u80 80),Z6046,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u49 Z2577 49),Z6680,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R u65 Z221 65),Z4084,Z7618,(R u65 Z221 65)⟩,⟨Z1170,Z5434,Z1170,Z1170⟩,⟨(R u45 (R u39 Z1873 39) 45),Z6210,(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨(R u56 Z2853 56),Z6823,(R u56 Z2853 56),(R u56 Z2853 56)⟩⟩,⟨⟨Z488,(R (R Z4461 u62 62) u126 126),(R Z7749 u108 108),Z488⟩,⟨Z1350,Z5589,Z1350,Z1350⟩,⟨(R Z2183 u108 108),Z6352,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z7153 u108 108),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R (R Z614 u80 80) u108 108),Z4986,(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨(R u29 Z1476 29),Z5760,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u45 Z2334 45),Z6498,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3498,(R (R Z7400 u16 16) u80 80),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3760,Z7506,(R u65 Z66 65)⟩,⟨Z1008,(R Z5321 u84 84),Z1008,Z1008⟩,⟨Z1736,Z6088,Z1736,Z1736⟩,⟨(R u113 Z2615 113),Z6735,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z283,Z4151,Z7646,Z283⟩,⟨Z1199,(R (R Z5462 u62 62) u126 126),Z1199,Z1199⟩,⟨(R u104 Z1951 104),Z6246,(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R (R Z2972 u60 60) u62 62),(R Z6855 u64 64),(R (R Z2972 u60 60) u62 62),(R (R Z2972 u60 60) u62 62)⟩⟩,⟨⟨Z507,Z4551,(R Z7786 u64 64),Z507⟩,⟨Z1380,(R (R Z5623 u62 62) u126 126),Z1380,Z1380⟩,⟨Z2229,Z6390,Z2229,Z2229⟩,⟨Z3300,(R (R Z7198 u16 16) u80 80),Z3300,Z3300⟩⟩,⟨⟨(R Z720 u80 80),Z5023,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u93 Z1496 93),(R (R Z5852 u62 62) u126 126),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R (R (R (R Z2459 u16 16) u40 40) u47 47) u64 64),(R Z6542 u108 108),(R (R (R (R Z2459 u16 16) u40 40) u47 47) u64 64),(R (R (R (R Z2459 u16 16) u40 40) u47 47) u64 64)⟩,⟨Z3566,(R (R (R Z7422 u16 16) u64 64) u80 80),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3826,(R Z7547 u108 108),(R u1 Z103 1)⟩,⟨Z1107,(R Z5347 u84 84),Z1107,Z1107⟩,⟨(R u39 Z1771 39),Z6130,(R u39 Z1771 39),(R u39 Z1771 39)⟩,⟨(R u113 Z2720 113),(R (R (R Z6786 u16 16) u80 80) u108 108),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u39 (R u15 Z318 15) 39),(R Z4265 u84 84),Z7673,(R u39 (R u15 Z318 15) 39)⟩,⟨Z1254,(R (R Z5508 u62 62) u126 126),Z1254,Z1254⟩,⟨(R (R (R u39 Z2001 39) u40 40) u47 47),Z6288,(R (R (R u39 Z2001 39) u40 40) u47 47),(R (R (R u39 Z2001 39) u40 40) u47 47)⟩,⟨(R u124 Z3026 124),(R (R Z6942 u16 16) u80 80),(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨Z542,(R (R Z4688 u62 62) u126 126),Z542,Z542⟩,⟨Z1408,(R (R Z5670 u62 62) u126 126),Z1408,Z1408⟩,⟨Z2253,Z6426,Z2253,Z2253⟩,⟨Z3351,(R (R (R Z7300 u16 16) u80 80) u108 108),Z3351,Z3351⟩⟩,⟨⟨Z883,(R Z5079 u84 84),Z883,Z883⟩,⟨(R u93 Z1534 93),(R (R Z5972 u16 16) u80 80),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u113 Z2510 113),Z6580,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3618,(R (R Z7441 u16 16) u80 80),Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3680,(R (R (R Z7470 u16 16) u80 80) u108 108),(R u1 Z18 1)⟩,⟨Z959,(R (R Z5136 u62 62) u126 126),Z959,Z959⟩,⟨Z1606,Z6016,Z1606,Z1606⟩,⟨(R u113 Z2549 113),(R Z6648 u108 108),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R Z166 u8 8),Z3881,Z7579,(R Z166 u8 8)⟩,⟨Z1143,(R (R (R Z5406 u62 62) u84 84) u126 126),Z1143,Z1143⟩,⟨(R u104 Z1845 104),Z6182,(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R u39 Z2801 39),Z6808,(R u39 Z2801 39),(R u39 Z2801 39)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4364 u62 62) u126 126),(R Z7715 u108 108),(R u65 Z440 65)⟩,⟨Z1328,Z5554,Z1328,Z1328⟩,⟨Z2138,(R (R Z6330 u16 16) u80 80),Z2138,Z2138⟩,⟨(R u124 Z3093 124),(R (R (R Z7075 u16 16) u80 80) u108 108),(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨Z580,Z4955,Z580,Z580⟩,⟨(R u124 Z1443 124),Z5724,(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u109 Z2320 109),Z6470,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3460,Z7347,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3729,(R (R (R Z7488 u16 16) u64 64) u80 80),(R u1 Z38 1)⟩,⟨Z996,(R (R Z5176 u62 62) u126 126),Z996,Z996⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6056,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2587 49),Z6696,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z244,(R (R Z4115 u62 62) u126 126),(R Z7626 u64 64),Z244⟩,⟨Z1175,(R (R Z5441 u62 62) u126 126),Z1175,Z1175⟩,⟨(R u109 Z1906 109),Z6220,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R (R u56 (R Z2865 u40 40) 56) u64 64),Z6829,(R (R u56 (R Z2865 u40 40) 56) u64 64),(R (R u56 (R Z2865 u40 40) 56) u64 64)⟩⟩,⟨⟨Z495,Z4475,Z7754,Z495⟩,⟨Z1355,Z5597,Z1355,Z1355⟩,⟨Z2187,Z6360,Z2187,Z2187⟩,⟨(R (R Z3234 u47 47) u64 64),(R (R Z7173 u16 16) u80 80),(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4995,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1484 93),(R (R Z5777 u62 62) u126 126),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2357 109),Z6510,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3512,(R (R Z7406 u16 16) u80 80),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3764,(R Z7515 u108 108),(R u65 Z70 65)⟩,⟨Z1042,(R Z5327 u84 84),Z1042,Z1042⟩,⟨Z1752,(R Z6098 u64 64),Z1752,Z1752⟩,⟨Z2628,(R Z6757 u108 108),Z2628,Z2628⟩⟩,⟨⟨(R u72 Z287 72),Z4168,(R Z7653 u108 108),(R u72 Z287 72)⟩,⟨(R u56 Z1205 56),(R (R Z5471 u62 62) u126 126),(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨(R u104 Z1961 104),Z6256,(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨(R u124 Z2987 124),(R (R Z6868 u64 64) u108 108),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨Z511,(R (R Z4584 u62 62) u126 126),(R Z7818 u108 108),Z511⟩,⟨Z1389,(R (R Z5641 u62 62) u126 126),Z1389,Z1389⟩,⟨(R Z2236 u108 108),(R Z6398 u64 64),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3318,Z7227,Z3318,Z3318⟩⟩,⟨⟨(R (R (R u15 (R Z746 u13 13) 15) u16 16) u47 47),(R (R Z5040 u62 62) u126 126),(R (R (R u15 (R Z746 u13 13) 15) u16 16) u47 47),(R (R (R u15 (R Z746 u13 13) 15) u16 16) u47 47)⟩,⟨Z1500,Z5899,Z1500,Z1500⟩,⟨(R (R Z2484 u80 80) u108 108),Z6550,(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩,⟨Z3585,(R (R (R Z7427 u16 16) u80 80) u108 108),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3842,(R Z7556 u64 64),(R u65 Z117 65)⟩,⟨Z1117,(R Z5358 u84 84),Z1117,Z1117⟩,⟨(R Z1812 u103 103),(R Z6142 u108 108),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u56 Z2746 56),(R (R Z6790 u16 16) u80 80),(R u56 Z2746 56),(R u56 Z2746 56)⟩⟩,⟨⟨(R (R Z352 u79 79) u103 103),(R Z4276 u84 84),Z7679,(R (R Z352 u79 79) u103 103)⟩,⟨Z1278,Z5526,Z1278,Z1278⟩,⟨(R u104 (R u72 Z2071 72) 104),(R (R Z6298 u16 16) u80 80),(R u104 (R u72 Z2071 72) 104),(R u104 (R u72 Z2071 72) 104)⟩,⟨(R u124 Z3032 124),Z6976,(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨Z554,(R (R Z4703 u62 62) u126 126),Z554,Z554⟩,⟨Z1412,Z5679,Z1412,Z1412⟩,⟨(R Z2263 u60 60),Z6434,(R Z2263 u60 60),(R Z2263 u60 60)⟩,⟨Z3359,(R (R Z7305 u16 16) u80 80),Z3359,Z3359⟩⟩,⟨⟨Z901,Z5088,Z901,Z901⟩,⟨(R u29 Z1555 29),Z5980,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2514 113),Z6588,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3633,(R (R (R Z7446 u16 16) u80 80) u108 108),Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3686,(R (R Z7475 u16 16) u80 80),(R u65 Z23 65)⟩,⟨Z980,Z5143,Z980,Z980⟩,⟨(R (R Z1630 u16 16) u64 64),Z6024,(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R u113 Z2553 113),Z6658,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z176,Z3885,Z7584,Z176⟩,⟨Z1147,(R (R (R Z5417 u62 62) u84 84) u126 126),Z1147,Z1147⟩,⟨(R u104 Z1851 104),Z6190,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R (R Z2834 u103 103) u120 120),Z6813,(R (R Z2834 u103 103) u120 120),(R (R Z2834 u103 103) u120 120)⟩⟩,⟨⟨Z459,Z4383,Z7723,Z459⟩,⟨Z1341,(R (R Z5570 u62 62) u126 126),Z1341,Z1341⟩,⟨Z2152,(R (R Z6338 u16 16) u80 80),Z2152,Z2152⟩,⟨(R u124 (R Z3101 u108 108) 124),(R (R Z7080 u16 16) u80 80),(R u124 (R Z3101 u108 108) 124),(R u124 (R Z3101 u108 108) 124)⟩⟩,⟨⟨(R Z590 u16 16),Z4965,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1451,Z5738,Z1451,Z1451⟩,⟨(R u109 Z2324 109),Z6478,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3465,(R Z7363 u108 108),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3735,Z7495,(R u1 Z42 1)⟩,⟨Z1000,(R (R Z5192 u62 62) u126 126),Z1000,Z1000⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6068,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2591 49),Z6704,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z267,(R Z4126 u84 84),Z7637,Z267⟩,⟨Z1187,Z5449,Z1187,Z1187⟩,⟨Z1931,Z6228,Z1931,Z1931⟩,⟨(R u113 Z2928 113),Z6834,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z499,(R (R Z4505 u62 62) u126 126),(R Z7762 u64 64),Z499⟩,⟨Z1359,Z5603,Z1359,Z1359⟩,⟨Z2198,Z6368,Z2198,Z2198⟩,⟨Z3257,(R Z7181 u108 108),Z3257,Z3257⟩⟩,⟨⟨(R (R Z692 u13 13) u16 16),Z5001,(R (R Z692 u13 13) u16 16),(R (R Z692 u13 13) u16 16)⟩,⟨(R u93 Z1488 93),(R (R Z5800 u62 62) u126 126),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2364 109),Z6520,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3531,(R (R Z7411 u16 16) u80 80),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3773,(R Z7521 u64 64),(R u1 Z89 1)⟩,⟨(R u93 Z1070 93),(R Z5333 u84 84),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1758,Z6114,Z1758,Z1758⟩,⟨(R u124 Z2668 124),(R Z6772 u108 108),(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨Z291,Z4187,Z7658,Z291⟩,⟨(R u56 Z1214 56),Z5488,(R u56 Z1214 56),(R u56 Z1214 56)⟩,⟨Z1967,Z6270,Z1967,Z1967⟩,⟨Z2999,Z6874,Z2999,Z2999⟩⟩,⟨⟨(R u15 Z518 15),(R (R Z4615 u62 62) u126 126),(R Z7824 u108 108),(R u15 Z518 15)⟩,⟨Z1393,(R (R Z5652 u62 62) u126 126),Z1393,Z1393⟩,⟨(R Z2240 u108 108),Z6406,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3324,(R Z7273 u108 108),Z3324,Z3324⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5050,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1505 29),Z5956,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u49 Z2496 49),Z6558,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3594,(R (R Z7432 u16 16) u80 80),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3848,(R Z7566 u64 64),(R u65 Z127 65)⟩,⟨Z1122,(R Z5368 u84 84),Z1122,Z1122⟩,⟨(R Z1817 u103 103),Z6150,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2779,Z6794,Z2779,Z2779⟩⟩,⟨⟨(R u72 Z385 72),(R (R (R Z4306 u62 62) u84 84) u126 126),(R Z7687 u64 64),(R u72 Z385 72)⟩,⟨(R u93 Z1292 93),Z5533,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u45 Z2084 45),(R (R Z6306 u16 16) u80 80),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z3037,Z6996,Z3037,Z3037⟩⟩,⟨⟨(R Z561 u79 79),Z4910,(R Z561 u79 79),(R Z561 u79 79)⟩,⟨Z1416,(R (R Z5696 u62 62) u126 126),Z1416,Z1416⟩,⟨(R Z2268 u60 60),Z6442,(R Z2268 u60 60),(R Z2268 u60 60)⟩,⟨Z3410,(R Z7313 u108 108),Z3410,Z3410⟩⟩,⟨⟨Z908,Z5093,Z908,Z908⟩,⟨(R u29 (R u15 Z1565 15) 29),Z5988,(R u29 (R u15 Z1565 15) 29),(R u29 (R u15 Z1565 15) 29)⟩,⟨(R u113 Z2521 113),Z6595,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3641,(R (R Z7450 u16 16) u80 80),Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3716,(R (R Z7479 u16 16) u80 80),(R u65 Z27 65)⟩,⟨(R Z986 u84 84),(R (R Z5155 u62 62) u126 126),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1650,Z6034,Z1650,Z1650⟩,⟨(R u113 Z2557 113),Z6668,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u72 Z185 72),Z4064,(R Z7612 u108 108),(R u72 Z185 72)⟩,⟨Z1158,Z5430,Z1158,Z1158⟩,⟨Z1860,Z6198,Z1860,Z1860⟩,⟨(R (R Z2838 u103 103) u120 120),Z6818,(R (R Z2838 u103 103) u120 120),(R (R Z2838 u103 103) u120 120)⟩⟩,⟨⟨Z476,Z4420,(R Z7734 u108 108),Z476⟩,⟨Z1345,(R (R Z5579 u62 62) u126 126),Z1345,Z1345⟩,⟨Z2171,(R (R Z6344 u16 16) u80 80),Z2171,Z2171⟩,⟨(R u45 (R u29 Z3121 29) 45),Z7108,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z599,(R (R Z4977 u62 62) u126 126),Z599,Z599⟩,⟨(R Z1460 u84 84),Z5746,(R Z1460 u84 84),(R Z1460 u84 84)⟩,⟨Z2329,(R Z6490 u64 64),Z2329,Z2329⟩,⟨Z3491,(R (R Z7382 u64 64) u108 108),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3741,Z7501,(R u65 Z62 65)⟩,⟨Z1004,(R Z5316 u84 84),Z1004,Z1004⟩,⟨Z1723,Z6080,Z1723,Z1723⟩,⟨(R u113 Z2605 113),(R (R Z6716 u16 16) u80 80),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u72 Z276 72),Z4136,Z7641,(R u72 Z276 72)⟩,⟨Z1195,Z5455,Z1195,Z1195⟩,⟨(R Z1946 u40 40),(R (R Z6236 u16 16) u80 80),(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨(R (R Z2967 u60 60) u62 62),Z6844,(R (R Z2967 u60 60) u62 62),(R (R Z2967 u60 60) u62 62)⟩⟩,⟨⟨Z503,Z4527,(R Z7778 u108 108),Z503⟩,⟨Z1368,Z5611,Z1368,Z1368⟩,⟨(R Z2210 u47 47),Z6382,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨Z3261,(R (R Z7193 u16 16) u80 80),Z3261,Z3261⟩⟩,⟨⟨Z714,Z5011,Z714,Z714⟩,⟨(R u93 Z1492 93),Z5838,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨Z2435,(R Z6530 u64 64),Z2435,Z2435⟩,⟨Z3542,(R (R Z7417 u16 16) u80 80),Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3799,Z7534,(R u1 Z99 1)⟩,⟨(R u93 Z1083 93),(R Z5340 u84 84),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1762,Z6122,Z1762,Z1762⟩,⟨(R u113 Z2708 113),(R (R Z6781 u16 16) u80 80),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z300,(R Z4256 u84 84),(R Z7669 u108 108),Z300⟩,⟨(R u72 Z1230 72),(R (R Z5497 u62 62) u126 126),(R u72 Z1230 72),(R u72 Z1230 72)⟩,⟨(R u39 Z1990 39),Z6280,(R u39 Z1990 39),(R u39 Z1990 39)⟩,⟨(R Z3021 u60 60),(R (R Z6932 u16 16) u80 80),(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩,⟨⟨(R u15 Z525 15),Z4652,(R Z7836 u64 64),(R u15 Z525 15)⟩,⟨Z1400,Z5658,Z1400,Z1400⟩,⟨Z2246,Z6414,Z2246,Z2246⟩,⟨Z3328,(R (R Z7295 u16 16) u80 80),Z3328,Z3328⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z5075 u84 84),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1528 93),Z5964,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2506 113),(R Z6566 u64 64),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3614,(R (R (R Z7437 u16 16) u80 80) u108 108),Z3614,Z3614⟩⟩⟩,⟨⟨⟨Z139,Z3855,(R Z7571 u108 108),Z139⟩,⟨Z1132,(R Z5375 u84 84),Z1132,Z1132⟩,⟨Z1822,Z6162,Z1822,Z1822⟩,⟨(R (R Z2784 u120 120) u126 126),(R Z6799 u108 108),(R (R Z2784 u120 120) u126 126),(R (R Z2784 u120 120) u126 126)⟩⟩,⟨⟨(R u104 (R u72 Z392 72) 104),Z4316,Z7694,(R u104 (R u72 Z392 72) 104)⟩,⟨Z1309,(R (R Z5540 u62 62) u126 126),Z1309,Z1309⟩,⟨(R u45 Z2096 45),(R (R Z6312 u16 16) u80 80),(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨(R u124 Z3079 124),Z7027,(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨Z565,(R Z4938 u84 84),Z565,Z565⟩,⟨Z1424,(R (R Z5707 u62 62) u126 126),Z1424,Z1424⟩,⟨(R (R u45 (R Z2312 u13 13) 45) u47 47),Z6450,(R (R u45 (R Z2312 u13 13) 45) u47 47),(R (R u45 (R Z2312 u13 13) 45) u47 47)⟩,⟨Z3430,Z7332,Z3430,Z3430⟩⟩,⟨⟨(R Z930 u84 84),Z5114,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R u29 (R u15 Z1569 15) 29),Z5996,(R u29 (R u15 Z1569 15) 29),(R u29 (R u15 Z1569 15) 29)⟩,⟨(R u49 Z2525 49),(R Z6630 u108 108),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3649,(R (R Z7455 u16 16) u80 80),Z3649,Z3649⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3675,(R (R (R Z7460 u16 16) u64 64) u80 80),(R u1 Z8 1)⟩,⟨Z936,(R (R Z5125 u62 62) u126 126),Z936,Z936⟩,⟨(R u93 Z1592 93),Z6010,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2530 49),(R Z6642 u108 108),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R Z163 u8 8),Z3868,Z7576,(R Z163 u8 8)⟩,⟨Z1139,(R (R (R Z5388 u62 62) u84 84) u126 126),Z1139,Z1139⟩,⟨Z1833,(R (R Z6176 u16 16) u80 80),Z1833,Z1833⟩,⟨(R u56 (R u39 Z2795 39) 56),(R Z6805 u64 64),(R u56 (R u39 Z2795 39) 56),(R u56 (R u39 Z2795 39) 56)⟩⟩,⟨⟨(R u1 Z408 1),Z4345,(R Z7704 u64 64),(R u1 Z408 1)⟩,⟨Z1322,(R (R Z5549 u62 62) u126 126),Z1322,Z1322⟩,⟨(R u109 Z2122 109),(R (R (R Z6324 u16 16) u80 80) u108 108),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u124 Z3087 124),(R (R Z7070 u16 16) u80 80),(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨Z574,(R (R (R Z4950 u62 62) u84 84) u126 126),Z574,Z574⟩,⟨(R Z1439 u60 60),Z5719,(R Z1439 u60 60),(R Z1439 u60 60)⟩,⟨(R u109 Z2317 109),Z6460,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3454,(R Z7342 u64 64),Z3454,Z3454⟩⟩⟩,⟨⟨⟨Z35,Z3724,(R (R (R Z7485 u16 16) u64 64) u80 80),Z35⟩,⟨Z993,Z5164,Z993,Z993⟩,⟨(R Z1657 u80 80),Z6048,(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u49 Z2578 49),Z6690,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u65 Z226 65),Z4088,Z7619,(R u65 Z226 65)⟩,⟨Z1171,Z5436,Z1171,Z1171⟩,⟨(R u45 (R u39 Z1885 39) 45),Z6212,(R u45 (R u39 Z1885 39) 45),(R u45 (R u39 Z1885 39) 45)⟩,⟨(R (R u56 (R Z2861 u40 40) 56) u64 64),Z6824,(R (R u56 (R Z2861 u40 40) 56) u64 64),(R (R u56 (R Z2861 u40 40) 56) u64 64)⟩⟩,⟨⟨Z489,(R (R Z4463 u62 62) u126 126),(R Z7750 u108 108),Z489⟩,⟨Z1352,Z5592,Z1352,Z1352⟩,⟨(R Z2184 u108 108),Z6354,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R Z7157 u64 64) u108 108),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R Z615 u108 108),(R (R Z4989 u62 62) u126 126),(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R u29 Z1477 29),Z5768,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2336 45),Z6500,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3500,(R (R Z7401 u16 16) u80 80),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3761,Z7507,(R u65 Z67 65)⟩,⟨Z1009,(R Z5322 u84 84),Z1009,Z1009⟩,⟨Z1737,Z6090,Z1737,Z1737⟩,⟨(R u113 Z2616 113),Z6736,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u72 Z284 72),Z4164,Z7647,(R u72 Z284 72)⟩,⟨Z1200,Z5464,Z1200,Z1200⟩,⟨(R u104 Z1954 104),Z6248,(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R u124 Z2975 124),(R Z6863 u108 108),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨Z508,Z4552,Z7787,Z508⟩,⟨Z1381,Z5633,Z1381,Z1381⟩,⟨Z2230,Z6392,Z2230,Z2230⟩,⟨(R u124 Z3309 124),(R (R Z7199 u16 16) u80 80),(R u124 Z3309 124),(R u124 Z3309 124)⟩⟩,⟨⟨(R Z721 u80 80),(R (R Z5027 u62 62) u126 126),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u93 Z1497 93),(R (R Z5855 u62 62) u126 126),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R (R (R (R Z2460 u16 16) u40 40) u47 47) u64 64),(R Z6544 u108 108),(R (R (R (R Z2460 u16 16) u40 40) u47 47) u64 64),(R (R (R (R Z2460 u16 16) u40 40) u47 47) u64 64)⟩,⟨Z3575,(R (R Z7423 u16 16) u80 80),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3829,(R Z7550 u108 108),(R u1 Z104 1)⟩,⟨Z1108,(R (R (R Z5350 u62 62) u84 84) u126 126),Z1108,Z1108⟩,⟨(R u39 Z1782 39),Z6132,(R u39 Z1782 39),(R u39 Z1782 39)⟩,⟨Z2731,(R (R Z6787 u16 16) u80 80),Z2731,Z2731⟩⟩,⟨⟨(R u39 (R u15 Z320 15) 39),(R Z4268 u84 84),Z7674,(R u39 (R u15 Z320 15) 39)⟩,⟨(R u29 Z1255 29),Z5516,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R (R (R u39 Z2002 39) u40 40) u47 47),(R Z6290 u64 64),(R (R (R u39 Z2002 39) u40 40) u47 47),(R (R (R u39 Z2002 39) u40 40) u47 47)⟩,⟨(R u124 Z3028 124),(R (R Z6944 u16 16) u80 80),(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨Z546,Z4689,Z546,Z546⟩,⟨Z1409,Z5671,Z1409,Z1409⟩,⟨Z2255,Z6428,Z2255,Z2255⟩,⟨Z3352,(R (R Z7301 u16 16) u80 80),Z3352,Z3352⟩⟩,⟨⟨Z894,(R Z5081 u84 84),Z894,Z894⟩,⟨(R Z1552 u126 126),Z5974,(R Z1552 u126 126),(R Z1552 u126 126)⟩,⟨(R u113 Z2511 113),Z6582,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3619,(R (R Z7442 u16 16) u80 80),Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3682,(R (R (R Z7472 u16 16) u80 80) u108 108),(R u65 Z19 65)⟩,⟨Z960,Z5137,Z960,Z960⟩,⟨(R Z1627 u16 16),Z6018,(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u113 Z2550 113),(R (R Z6650 u64 64) u108 108),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R Z167 u8 8),Z3882,(R Z7581 u108 108),(R Z167 u8 8)⟩,⟨Z1144,(R Z5407 u84 84),Z1144,Z1144⟩,⟨Z1847,Z6184,Z1847,Z1847⟩,⟨(R u39 Z2807 39),Z6809,(R u39 Z2807 39),(R u39 Z2807 39)⟩⟩,⟨⟨(R u65 Z441 65),Z4368,(R (R Z7717 u64 64) u108 108),(R u65 Z441 65)⟩,⟨Z1329,(R (R Z5557 u62 62) u126 126),Z1329,Z1329⟩,⟨Z2140,(R (R Z6331 u16 16) u80 80),Z2140,Z2140⟩,⟨(R u124 Z3096 124),(R (R Z7076 u16 16) u80 80),(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩,⟨⟨Z581,Z4960,Z581,Z581⟩,⟨Z1445,Z5732,Z1445,Z1445⟩,⟨(R u109 Z2321 109),Z6472,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3462,Z7349,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3730,Z7489,(R u1 Z39 1)⟩,⟨Z997,(R (R Z5181 u62 62) u126 126),Z997,Z997⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6062,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2588 49),(R Z6698 u64 64),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z247,(R (R Z4116 u62 62) u126 126),Z7633,Z247⟩,⟨Z1179,Z5442,Z1179,Z1179⟩,⟨(R u109 Z1917 109),Z6222,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u49 Z2895 49),Z6830,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z496,Z4488,Z7755,Z496⟩,⟨Z1356,Z5598,Z1356,Z1356⟩,⟨(R Z2188 u108 108),Z6362,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R (R Z3235 u47 47) u64 64),Z7175,(R (R Z3235 u47 47) u64 64),(R (R Z3235 u47 47) u64 64)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4996,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1485 93),(R (R Z5781 u62 62) u126 126),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2359 109),Z6512,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3521,(R (R Z7407 u16 16) u80 80),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3765,Z7516,(R u65 Z71 65)⟩,⟨(R u29 Z1044 29),(R Z5329 u84 84),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1753,Z6102,Z1753,Z1753⟩,⟨(R u56 Z2647 56),(R Z6763 u64 64),(R u56 Z2647 56),(R u56 Z2647 56)⟩⟩,⟨⟨(R u72 Z288 72),Z4171,Z7654,(R u72 Z288 72)⟩,⟨(R u56 Z1208 56),Z5474,(R u56 Z1208 56),(R u56 Z1208 56)⟩,⟨(R u104 Z1962 104),Z6258,(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨(R u124 Z2988 124),Z6869,(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨Z512,Z4587,(R Z7819 u108 108),Z512⟩,⟨Z1390,Z5642,Z1390,Z1390⟩,⟨(R Z2237 u108 108),Z6402,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3319,(R Z7247 u64 64),Z3319,Z3319⟩⟩,⟨⟨(R (R (R u15 (R Z747 u13 13) 15) u16 16) u47 47),Z5042,(R (R (R u15 (R Z747 u13 13) 15) u16 16) u47 47),(R (R (R u15 (R Z747 u13 13) 15) u16 16) u47 47)⟩,⟨(R u29 Z1501 29),Z5915,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u49 Z2490 49),Z6552,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3586,(R (R Z7428 u16 16) u80 80),Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3843,Z7558,(R u65 Z118 65)⟩,⟨Z1118,(R (R (R Z5361 u62 62) u84 84) u126 126),Z1118,Z1118⟩,⟨(R Z1813 u103 103),(R Z6144 u108 108),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u56 Z2750 56),(R (R Z6791 u16 16) u80 80),(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨(R u72 Z380 72),(R Z4278 u84 84),(R Z7681 u64 64),(R u72 Z380 72)⟩,⟨(R u93 Z1281 93),(R (R Z5530 u62 62) u126 126),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u104 (R u72 Z2074 72) 104),(R (R Z6300 u16 16) u80 80),(R u104 (R u72 Z2074 72) 104),(R u104 (R u72 Z2074 72) 104)⟩,⟨(R u124 Z3033 124),Z6979,(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨Z558,(R (R Z4704 u62 62) u126 126),Z558,Z558⟩,⟨Z1413,Z5687,Z1413,Z1413⟩,⟨(R Z2265 u60 60),Z6436,(R Z2265 u60 60),(R Z2265 u60 60)⟩,⟨Z3372,(R (R (R Z7306 u16 16) u64 64) u80 80),Z3372,Z3372⟩⟩,⟨⟨Z904,Z5089,Z904,Z904⟩,⟨(R u29 (R u15 Z1556 15) 29),Z5982,(R u29 (R u15 Z1556 15) 29),(R u29 (R u15 Z1556 15) 29)⟩,⟨(R u113 Z2515 113),Z6590,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3635,(R (R Z7447 u16 16) u80 80),Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3688,(R (R Z7476 u16 16) u80 80),(R u65 Z24 65)⟩,⟨(R Z983 u84 84),(R (R Z5146 u62 62) u126 126),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R (R Z1631 u16 16) u64 64),(R Z6026 u64 64),(R (R Z1631 u16 16) u64 64),(R (R Z1631 u16 16) u64 64)⟩,⟨(R u113 Z2554 113),Z6660,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u72 Z178 72),Z3886,(R Z7587 u64 64),(R u72 Z178 72)⟩,⟨Z1148,Z5420,Z1148,Z1148⟩,⟨Z1854,Z6192,Z1854,Z1854⟩,⟨(R Z2835 u120 120),Z6814,(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨Z471,(R (R Z4413 u62 62) u126 126),(R Z7726 u64 64),Z471⟩,⟨Z1342,Z5571,Z1342,Z1342⟩,⟨Z2156,(R (R Z6340 u16 16) u80 80),Z2156,Z2156⟩,⟨(R u124 (R Z3102 u108 108) 124),Z7082,(R u124 (R Z3102 u108 108) 124),(R u124 (R Z3102 u108 108) 124)⟩⟩,⟨⟨(R Z591 u16 16),Z4969,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u124 Z1452 124),(R (R Z5741 u62 62) u126 126),(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u109 Z2325 109),Z6480,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3467,(R Z7377 u108 108),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3737,Z7496,(R u1 Z43 1)⟩,⟨Z1001,(R Z5313 u84 84),Z1001,Z1001⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6074 u108 108),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2602 113),(R Z6706 u64 64),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R Z268 u8 8),(R Z4128 u84 84),Z7638,(R Z268 u8 8)⟩,⟨Z1191,(R (R Z5452 u62 62) u126 126),Z1191,Z1191⟩,⟨Z1942,(R Z6230 u64 64),Z1942,Z1942⟩,⟨(R u113 Z2933 113),Z6835,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z500,(R (R Z4507 u62 62) u126 126),(R Z7765 u64 64),Z500⟩,⟨Z1360,(R (R Z5606 u62 62) u126 126),Z1360,Z1360⟩,⟨Z2199,(R Z6374 u108 108),Z2199,Z2199⟩,⟨Z3258,(R Z7187 u64 64),Z3258,Z3258⟩⟩,⟨⟨(R (R Z694 u13 13) u16 16),Z5003,(R (R Z694 u13 13) u16 16),(R (R Z694 u13 13) u16 16)⟩,⟨(R u93 Z1489 93),(R (R Z5805 u62 62) u126 126),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2409 109),Z6524,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3536,(R (R Z7412 u16 16) u80 80),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3793,Z7522,(R u1 Z90 1)⟩,⟨(R u93 Z1076 93),(R Z5335 u84 84),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1759,Z6116,Z1759,Z1759⟩,⟨(R (R Z2677 u84 84) u120 120),(R Z6778 u64 64),(R (R Z2677 u84 84) u120 120),(R (R Z2677 u84 84) u120 120)⟩⟩,⟨⟨Z292,Z4188,(R Z7659 u64 64),Z292⟩,⟨(R u56 Z1216 56),(R (R Z5492 u62 62) u126 126),(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨Z1969,Z6272,Z1969,Z1969⟩,⟨Z3011,Z6875,Z3011,Z3011⟩⟩,⟨⟨(R u15 Z519 15),(R (R Z4616 u62 62) u126 126),(R (R Z7826 u64 64) u108 108),(R u15 Z519 15)⟩,⟨Z1394,Z5654,Z1394,Z1394⟩,⟨Z2241,Z6408,Z2241,Z2241⟩,⟨Z3325,Z7279,Z3325,Z3325⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z5056 u62 62) u126 126),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1506 29),Z5958,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u49 Z2498 49),Z6560,(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨Z3595,(R (R (R Z7433 u16 16) u64 64) u80 80),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3850,Z7567,(R u65 Z128 65)⟩,⟨Z1124,(R (R (R Z5371 u62 62) u84 84) u126 126),Z1124,Z1124⟩,⟨Z1818,Z6154,Z1818,Z1818⟩,⟨(R (R Z2781 u120 120) u126 126),Z6795,(R (R Z2781 u120 120) u126 126),(R (R Z2781 u120 120) u126 126)⟩⟩,⟨⟨(R u104 (R u72 Z386 72) 104),(R (R (R Z4307 u62 62) u84 84) u126 126),Z7688,(R u104 (R u72 Z386 72) 104)⟩,⟨(R u93 Z1293 93),Z5535,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u45 Z2089 45),(R (R Z6308 u16 16) u80 80),(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨Z3042,(R Z7017 u108 108),Z3042,Z3042⟩⟩,⟨⟨Z562,Z4912,Z562,Z562⟩,⟨Z1418,Z5697,Z1418,Z1418⟩,⟨(R u45 Z2298 45),Z6444,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3412,Z7318,Z3412,Z3412⟩⟩,⟨⟨Z926,(R (R Z5100 u62 62) u126 126),Z926,Z926⟩,⟨(R u29 Z1566 29),Z5990,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨Z2522,Z6596,Z2522,Z2522⟩,⟨Z3642,(R (R Z7451 u16 16) u80 80),Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3718,(R (R Z7480 u16 16) u80 80),(R u65 Z28 65)⟩,⟨Z988,Z5156,Z988,Z988⟩,⟨(R Z1653 u80 80),Z6036,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u113 Z2558 113),(R Z6672 u64 64),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R Z191 u84 84),Z4072,(R Z7613 u108 108),(R Z191 u84 84)⟩,⟨Z1160,Z5431,Z1160,Z1160⟩,⟨(R u104 Z1863 104),Z6200,(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨(R u56 Z2841 56),Z6819,(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨Z478,Z4424,Z7736,Z478⟩,⟨Z1347,Z5580,Z1347,Z1347⟩,⟨Z2179,(R (R (R Z6346 u16 16) u64 64) u80 80),Z2179,Z2179⟩,⟨(R u45 (R u29 Z3124 29) 45),Z7112,(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩,⟨⟨Z605,Z4978,Z605,Z605⟩,⟨(R u29 Z1468 29),(R (R Z5752 u62 62) u126 126),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2330 45),(R Z6492 u64 64),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3493,(R Z7391 u64 64),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3756,Z7502,(R u65 Z63 65)⟩,⟨Z1005,(R Z5317 u84 84),Z1005,Z1005⟩,⟨Z1729,Z6082,Z1729,Z1729⟩,⟨(R u113 Z2612 113),Z6726,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u72 Z277 72),Z4140,(R Z7642 u64 64),(R u72 Z277 72)⟩,⟨Z1196,Z5457,Z1196,Z1196⟩,⟨(R Z1947 u40 40),Z6238,(R Z1947 u40 40),(R Z1947 u40 40)⟩,⟨(R (R Z2968 u60 60) u62 62),(R Z6847 u64 64),(R (R Z2968 u60 60) u62 62),(R (R Z2968 u60 60) u62 62)⟩⟩,⟨⟨Z504,(R (R Z4545 u62 62) u126 126),(R (R Z7781 u64 64) u108 108),Z504⟩,⟨Z1369,(R (R Z5615 u62 62) u126 126),Z1369,Z1369⟩,⟨(R Z2211 u47 47),Z6384,(R Z2211 u47 47),(R Z2211 u47 47)⟩,⟨Z3263,(R (R (R Z7195 u16 16) u80 80) u108 108),Z3263,Z3263⟩⟩,⟨⟨Z715,Z5014,Z715,Z715⟩,⟨(R u93 Z1493 93),(R (R Z5841 u62 62) u126 126),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R (R (R Z2456 u40 40) u47 47) u64 64),(R Z6532 u64 64),(R (R (R Z2456 u40 40) u47 47) u64 64),(R (R (R Z2456 u40 40) u47 47) u64 64)⟩,⟨Z3543,(R (R Z7418 u16 16) u80 80),Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3800,Z7537,(R u1 Z100 1)⟩,⟨(R u93 Z1088 93),(R Z5342 u84 84),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1763,Z6124,Z1763,Z1763⟩,⟨(R u113 Z2713 113),(R (R Z6782 u16 16) u80 80),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u15 Z314 15),(R Z4258 u84 84),(R Z7670 u108 108),(R u15 Z314 15)⟩,⟨(R u72 Z1235 72),Z5498,(R u72 Z1235 72),(R u72 Z1235 72)⟩,⟨(R u39 Z1996 39),Z6282,(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨(R Z3022 u60 60),(R (R Z6934 u16 16) u80 80),(R Z3022 u60 60),(R Z3022 u60 60)⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z4667 u62 62) u126 126),(R Z7839 u64 64),(R u15 Z531 15)⟩,⟨Z1403,(R (R Z5661 u62 62) u126 126),Z1403,Z1403⟩,⟨Z2247,Z6416,Z2247,Z2247⟩,⟨Z3333,(R (R Z7296 u16 16) u80 80),Z3333,Z3333⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z5076 u84 84),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1529 93),Z5966,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u113 Z2507 113),(R Z6574 u108 108),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3615,(R (R Z7438 u16 16) u80 80),Z3615,Z3615⟩⟩⟩,⟨⟨⟨Z141,Z3856,Z7572,Z141⟩,⟨Z1133,(R Z5376 u84 84),Z1133,Z1133⟩,⟨Z1826,Z6164,Z1826,Z1826⟩,⟨(R (R Z2786 u120 120) u126 126),Z6800,(R (R Z2786 u120 120) u126 126),(R (R Z2786 u120 120) u126 126)⟩⟩,⟨⟨(R u104 (R u72 Z395 72) 104),Z4317,(R Z7696 u64 64),(R u104 (R u72 Z395 72) 104)⟩,⟨Z1311,Z5541,Z1311,Z1311⟩,⟨(R u109 Z2110 109),(R (R Z6314 u16 16) u80 80),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u124 Z3080 124),Z7028,(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨Z567,(R Z4939 u84 84),Z567,Z567⟩,⟨Z1425,Z5708,Z1425,Z1425⟩,⟨(R u109 Z2313 109),Z6452,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3434,Z7334,Z3434,Z3434⟩⟩,⟨⟨(R Z931 u84 84),Z5116,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R u93 Z1580 93),(R Z6002 u108 108),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2526 49),(R Z6632 u108 108),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3651,(R (R Z7456 u16 16) u80 80),Z3651,Z3651⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3677,(R (R (R Z7468 u16 16) u80 80) u108 108),(R u1 Z9 1)⟩,⟨Z941,Z5126,Z941,Z941⟩,⟨(R u93 Z1594 93),Z6012,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2531 49),(R Z6644 u108 108),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R Z164 u8 8),Z3875,(R Z7577 u64 64),(R Z164 u8 8)⟩,⟨Z1140,(R (R (R Z5401 u62 62) u84 84) u126 126),Z1140,Z1140⟩,⟨Z1834,Z6178,Z1834,Z1834⟩,⟨(R u56 Z2796 56),Z6806,(R u56 Z2796 56),(R u56 Z2796 56)⟩⟩,⟨⟨(R Z429 u13 13),(R (R Z4362 u62 62) u126 126),(R Z7713 u108 108),(R Z429 u13 13)⟩,⟨Z1323,Z5550,Z1323,Z1323⟩,⟨Z2133,(R (R Z6326 u16 16) u80 80),Z2133,Z2133⟩,⟨(R u124 Z3089 124),(R (R Z7072 u16 16) u80 80),(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨Z575,(R Z4951 u84 84),Z575,Z575⟩,⟨Z1440,Z5720,Z1440,Z1440⟩,⟨(R u109 Z2318 109),(R Z6466 u108 108),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3455,Z7344,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3725,(R (R Z7486 u16 16) u80 80),(R u1 Z36 1)⟩,⟨Z994,Z5172,Z994,Z994⟩,⟨(R Z1658 u80 80),Z6050,(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u49 Z2579 49),Z6692,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u65 Z227 65),Z4096,(R Z7622 u64 64),(R u65 Z227 65)⟩,⟨Z1172,Z5437,Z1172,Z1172⟩,⟨(R u45 (R u39 Z1886 39) 45),Z6216,(R u45 (R u39 Z1886 39) 45),(R u45 (R u39 Z1886 39) 45)⟩,⟨(R u56 (R Z2863 u40 40) 56),Z6826,(R u56 (R Z2863 u40 40) 56),(R u56 (R Z2863 u40 40) 56)⟩⟩,⟨⟨Z491,(R (R Z4464 u62 62) u126 126),(R Z7752 u108 108),Z491⟩,⟨Z1353,Z5593,Z1353,Z1353⟩,⟨(R Z2185 u108 108),Z6356,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3211,(R Z7162 u64 64),Z3211,Z3211⟩⟩,⟨⟨(R (R Z616 u80 80) u108 108),Z4990,(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨(R u29 Z1481 29),(R (R Z5772 u62 62) u126 126),(R u29 Z1481 29),(R u29 Z1481 29)⟩,⟨(R u45 Z2338 45),(R Z6506 u108 108),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3501,(R (R (R Z7404 u16 16) u80 80) u108 108),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3762,Z7509,(R u65 Z68 65)⟩,⟨Z1011,(R (R (R Z5325 u62 62) u84 84) u126 126),Z1011,Z1011⟩,⟨Z1749,Z6092,Z1749,Z1749⟩,⟨(R u113 Z2617 113),Z6748,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u72 Z285 72),Z4165,Z7648,(R u72 Z285 72)⟩,⟨Z1201,Z5466,Z1201,Z1201⟩,⟨Z1956,Z6252,Z1956,Z1956⟩,⟨(R u124 Z2976 124),(R Z6864 u108 108),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨Z509,Z4564,(R Z7793 u64 64),Z509⟩,⟨Z1383,(R (R Z5636 u62 62) u126 126),Z1383,Z1383⟩,⟨Z2232,Z6394,Z2232,Z2232⟩,⟨(R (R Z3314 u120 120) u126 126),(R (R Z7200 u16 16) u80 80),(R (R Z3314 u120 120) u126 126),(R (R Z3314 u120 120) u126 126)⟩⟩,⟨⟨Z722,Z5028,Z722,Z722⟩,⟨(R u93 Z1498 93),(R (R Z5862 u62 62) u126 126),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u104 Z2469 104),Z6546,(R u104 Z2469 104),(R u104 Z2469 104)⟩,⟨Z3581,(R (R Z7424 u16 16) u80 80),Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3830,(R (R Z7551 u64 64) u108 108),(R u65 Z115 65)⟩,⟨Z1111,(R Z5353 u84 84),Z1111,Z1111⟩,⟨(R u39 Z1783 39),Z6134,(R u39 Z1783 39),(R u39 Z1783 39)⟩,⟨Z2734,(R (R Z6788 u16 16) u80 80),Z2734,Z2734⟩⟩,⟨⟨(R u72 Z329 72),(R Z4274 u84 84),(R Z7677 u64 64),(R u72 Z329 72)⟩,⟨(R u29 Z1260 29),(R (R Z5519 u62 62) u126 126),(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨(R u104 Z2067 104),(R (R Z6294 u16 16) u80 80),(R u104 Z2067 104),(R u104 Z2067 104)⟩,⟨(R u124 Z3029 124),Z6954,(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨Z547,Z4692,Z547,Z547⟩,⟨Z1410,Z5673,Z1410,Z1410⟩,⟨Z2257,Z6430,Z2257,Z2257⟩,⟨Z3355,(R (R Z7302 u16 16) u80 80),Z3355,Z3355⟩⟩,⟨⟨Z895,(R Z5083 u84 84),Z895,Z895⟩,⟨Z1553,Z5976,Z1553,Z1553⟩,⟨(R u113 Z2512 113),Z6584,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3620,(R (R (R Z7443 u16 16) u64 64) u80 80),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3683,(R (R (R (R Z7473 u16 16) u64 64) u80 80) u108 108),(R u65 Z20 65)⟩,⟨Z962,Z5141,Z962,Z962⟩,⟨(R Z1628 u64 64),Z6020,(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u113 Z2551 113),Z6654,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u72 Z172 72),Z3883,Z7582,(R u72 Z172 72)⟩,⟨Z1145,(R (R (R Z5410 u62 62) u84 84) u126 126),Z1145,Z1145⟩,⟨Z1848,Z6186,Z1848,Z1848⟩,⟨Z2828,(R Z6811 u108 108),Z2828,Z2828⟩⟩,⟨⟨(R u65 Z447 65),Z4381,Z7718,(R u65 Z447 65)⟩,⟨Z1335,Z5558,Z1335,Z1335⟩,⟨Z2150,(R (R Z6334 u16 16) u80 80),Z2150,Z2150⟩,⟨(R u124 (R Z3099 u108 108) 124),(R (R Z7077 u16 16) u80 80),(R u124 (R Z3099 u108 108) 124),(R u124 (R Z3099 u108 108) 124)⟩⟩,⟨⟨Z585,Z4961,Z585,Z585⟩,⟨(R u124 Z1446 124),(R (R Z5736 u62 62) u126 126),(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u109 Z2322 109),Z6474,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3463,(R Z7352 u64 64),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3732,Z7490,(R u1 Z40 1)⟩,⟨Z998,Z5182,Z998,Z998⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6064,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2589 49),(R Z6700 u64 64),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z264,Z4119,Z7634,Z264⟩,⟨Z1180,Z5445,Z1180,Z1180⟩,⟨(R Z1920 u103 103),Z6224,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u113 Z2921 113),(R Z6832 u108 108),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z497,Z4490,(R Z7758 u64 64),Z497⟩,⟨Z1357,Z5601,Z1357,Z1357⟩,⟨Z2189,Z6364,Z2189,Z2189⟩,⟨(R Z3237 u47 47),Z7176,(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4997,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1486 93),(R (R Z5788 u62 62) u126 126),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2360 109),Z6516,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3527,(R (R Z7409 u16 16) u80 80),Z3527,Z3527⟩⟩⟩,⟨⟨⟨Z87,Z3767,Z7517,Z87⟩,⟨(R u29 Z1051 29),(R Z5330 u84 84),(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z1755,Z6106,Z1755,Z1755⟩,⟨(R Z2652 u60 60),(R (R Z6764 u16 16) u80 80),(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨(R u72 Z289 72),(R (R Z4183 u62 62) u126 126),Z7655,(R u72 Z289 72)⟩,⟨(R u56 Z1210 56),(R (R Z5479 u62 62) u126 126),(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨(R u104 Z1963 104),(R Z6266 u108 108),(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨Z2992,Z6870,Z2992,Z2992⟩⟩,⟨⟨(R u15 Z513 15),Z4595,(R (R Z7822 u64 64) u108 108),(R u15 Z513 15)⟩,⟨Z1391,(R (R Z5645 u62 62) u126 126),Z1391,Z1391⟩,⟨(R Z2238 u108 108),Z6403,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3320,Z7252,Z3320,Z3320⟩⟩,⟨⟨(R (R (R u15 (R Z748 u13 13) 15) u16 16) u47 47),(R (R Z5045 u62 62) u126 126),(R (R (R u15 (R Z748 u13 13) 15) u16 16) u47 47),(R (R (R u15 (R Z748 u13 13) 15) u16 16) u47 47)⟩,⟨(R u29 Z1502 29),Z5939,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u49 Z2492 49),Z6554,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3589,(R (R Z7429 u16 16) u80 80),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3845,(R Z7560 u64 64),(R u65 Z125 65)⟩,⟨Z1119,(R Z5363 u84 84),Z1119,Z1119⟩,⟨(R Z1814 u103 103),Z6146,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R Z2759 u62 62),(R (R (R Z6792 u16 16) u64 64) u80 80),(R Z2759 u62 62),(R Z2759 u62 62)⟩⟩,⟨⟨(R u72 Z382 72),(R Z4280 u84 84),(R Z7684 u64 64),(R u72 Z382 72)⟩,⟨(R u93 Z1286 93),Z5531,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R (R u104 (R Z2077 u103 103) 104) u120 120),(R (R Z6302 u16 16) u80 80),(R (R u104 (R Z2077 u103 103) 104) u120 120),(R (R u104 (R Z2077 u103 103) 104) u120 120)⟩,⟨(R u124 Z3034 124),Z6987,(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨(R Z559 u79 79),(R (R Z4731 u62 62) u126 126),(R Z559 u79 79),(R Z559 u79 79)⟩,⟨Z1414,(R (R Z5691 u62 62) u126 126),Z1414,Z1414⟩,⟨(R Z2266 u60 60),Z6438,(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨Z3373,Z7309,Z3373,Z3373⟩⟩,⟨⟨Z906,Z5090,Z906,Z906⟩,⟨(R u29 Z1557 29),Z5984,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2516 113),Z6592,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3637,(R (R Z7448 u16 16) u80 80),Z3637,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3708,(R (R Z7477 u16 16) u80 80),(R u65 Z25 65)⟩,⟨(R Z984 u84 84),Z5148,(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R (R Z1632 u16 16) u64 64),(R Z6028 u64 64),(R (R Z1632 u16 16) u64 64),(R (R Z1632 u16 16) u64 64)⟩,⟨(R u113 Z2555 113),Z6664,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u72 Z180 72),Z4052,Z7593,(R u72 Z180 72)⟩,⟨Z1154,Z5426,Z1154,Z1154⟩,⟨(R u104 Z1856 104),Z6194,(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨(R (R Z2836 u103 103) u120 120),Z6815,(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨Z472,(R (R Z4415 u62 62) u126 126),(R Z7731 u64 64),Z472⟩,⟨Z1343,(R (R Z5575 u62 62) u126 126),Z1343,Z1343⟩,⟨Z2158,(R (R Z6342 u16 16) u80 80),Z2158,Z2158⟩,⟨(R u124 (R Z3103 u108 108) 124),Z7083,(R u124 (R Z3103 u108 108) 124),(R u124 (R Z3103 u108 108) 124)⟩⟩,⟨⟨Z593,Z4973,Z593,Z593⟩,⟨(R u124 Z1455 124),Z5742,(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R u109 Z2326 109),Z6484,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3488,(R Z7378 u108 108),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3738,Z7498,(R u1 Z44 1)⟩,⟨Z1002,(R Z5314 u84 84),Z1002,Z1002⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6076 u108 108),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2603 113),(R Z6708 u64 64),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R Z270 u8 8),Z4131,Z7639,(R Z270 u8 8)⟩,⟨Z1192,Z5453,Z1192,Z1192⟩,⟨Z1943,(R Z6232 u64 64),Z1943,Z1943⟩,⟨Z2942,(R Z6838 u64 64),Z2942,Z2942⟩⟩,⟨⟨Z501,(R (R Z4508 u62 62) u126 126),(R Z7767 u64 64),Z501⟩,⟨Z1362,Z5607,Z1362,Z1362⟩,⟨Z2203,(R Z6376 u108 108),Z2203,Z2203⟩,⟨Z3259,(R (R Z7191 u16 16) u80 80),Z3259,Z3259⟩⟩,⟨⟨(R (R Z695 u13 13) u16 16),Z5007,(R (R Z695 u13 13) u16 16),(R (R Z695 u13 13) u16 16)⟩,⟨(R u93 Z1490 93),(R (R Z5809 u62 62) u126 126),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2411 109),Z6526,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3538,(R (R Z7413 u16 16) u80 80),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3794,(R Z7530 u64 64),(R u1 Z91 1)⟩,⟨(R u93 Z1077 93),(R (R (R Z5338 u62 62) u84 84) u126 126),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1760,Z6118,Z1760,Z1760⟩,⟨Z2681,(R (R Z6779 u16 16) u80 80),Z2681,Z2681⟩⟩,⟨⟨Z293,(R Z4253 u84 84),(R Z7667 u108 108),Z293⟩,⟨(R u56 Z1219 56),Z5493,(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨Z1975,Z6276,Z1975,Z1975⟩,⟨Z3018,(R Z6877 u64 64),Z3018,Z3018⟩⟩,⟨⟨Z522,Z4619,(R (R Z7831 u64 64) u108 108),Z522⟩,⟨Z1395,Z5656,Z1395,Z1395⟩,⟨Z2243,Z6410,Z2243,Z2243⟩,⟨Z3326,(R Z7286 u64 64),Z3326,Z3326⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z5073 u84 84),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u29 Z1508 29),Z5960,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u49 Z2499 49),Z6562,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3596,(R (R Z7434 u16 16) u80 80),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3852,Z7568,(R u65 Z129 65)⟩,⟨Z1125,(R Z5372 u84 84),Z1125,Z1125⟩,⟨Z1820,Z6156,Z1820,Z1820⟩,⟨(R (R Z2782 u120 120) u126 126),Z6796,(R (R Z2782 u120 120) u126 126),(R (R Z2782 u120 120) u126 126)⟩⟩,⟨⟨(R u104 (R u72 Z389 72) 104),(R (R (R Z4308 u62 62) u84 84) u126 126),(R Z7690 u108 108),(R u104 (R u72 Z389 72) 104)⟩,⟨Z1304,Z5536,Z1304,Z1304⟩,⟨(R u45 Z2090 45),(R (R Z6310 u16 16) u80 80),(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨Z3044,(R (R Z7021 u64 64) u108 108),Z3044,Z3044⟩⟩,⟨⟨(R Z563 u79 79),(R (R Z4919 u62 62) u126 126),(R Z563 u79 79),(R Z563 u79 79)⟩,⟨Z1419,(R (R Z5700 u62 62) u126 126),Z1419,Z1419⟩,⟨(R u45 Z2299 45),(R Z6446 u64 64),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3413,Z7320,Z3413,Z3413⟩⟩,⟨⟨Z927,Z5105,Z927,Z927⟩,⟨(R u29 (R u15 Z1567 15) 29),Z5992,(R u29 (R u15 Z1567 15) 29),(R u29 (R u15 Z1567 15) 29)⟩,⟨(R u49 Z2523 49),(R Z6598 u64 64),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3644,(R (R (R Z7452 u16 16) u64 64) u80 80),Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3719,(R (R Z7481 u16 16) u80 80),(R u65 Z30 65)⟩,⟨Z990,Z5158,Z990,Z990⟩,⟨Z1654,Z6038,Z1654,Z1654⟩,⟨Z2575,Z6674,Z2575,Z2575⟩⟩,⟨⟨Z194,Z4076,(R Z7614 u108 108),Z194⟩,⟨Z1165,Z5432,Z1165,Z1165⟩,⟨(R Z1868 u108 108),(R Z6206 u108 108),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u56 Z2844 56),Z6820,(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩,⟨⟨Z483,Z4431,Z7737,Z483⟩,⟨Z1348,(R (R Z5586 u62 62) u126 126),Z1348,Z1348⟩,⟨Z2180,(R (R (R Z6348 u16 16) u64 64) u80 80),Z2180,Z2180⟩,⟨(R u45 (R u29 Z3125 29) 45),Z7114,(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨(R Z612 u80 80),Z4979,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u29 Z1470 29),Z5754,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2331 45),Z6494,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3495,(R (R Z7398 u16 16) u80 80),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3758,Z7503,(R u65 Z64 65)⟩,⟨Z1006,(R Z5318 u84 84),Z1006,Z1006⟩,⟨Z1734,Z6084,Z1734,Z1734⟩,⟨(R u113 Z2613 113),(R Z6730 u64 64),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z281,Z4144,Z7643,Z281⟩,⟨Z1197,Z5458,Z1197,Z1197⟩,⟨(R Z1948 u40 40),Z6240,(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R (R Z2969 u60 60) u62 62),Z6851,(R (R Z2969 u60 60) u62 62),(R (R Z2969 u60 60) u62 62)⟩⟩,⟨⟨Z505,(R (R Z4547 u62 62) u126 126),Z7782,Z505⟩,⟨Z1370,Z5616,Z1370,Z1370⟩,⟨(R Z2212 u47 47),Z6386,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u124 Z3296 124),(R (R Z7196 u16 16) u80 80),(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩,⟨⟨(R Z718 u80 80),(R (R Z5019 u62 62) u126 126),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u93 Z1494 93),Z5842,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R (R (R Z2457 u16 16) u40 40) u47 47),Z6534,(R (R (R Z2457 u16 16) u40 40) u47 47),(R (R (R Z2457 u16 16) u40 40) u47 47)⟩,⟨Z3559,(R (R Z7419 u16 16) u80 80),Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3813,(R Z7538 u64 64),(R u1 Z101 1)⟩,⟨Z1091,(R Z5345 u84 84),Z1091,Z1091⟩,⟨Z1765,Z6126,Z1765,Z1765⟩,⟨(R u113 Z2714 113),(R (R Z6783 u16 16) u80 80),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u39 (R u15 Z315 15) 39),(R Z4260 u84 84),(R Z7671 u108 108),(R u39 (R u15 Z315 15) 39)⟩,⟨(R u72 Z1241 72),(R (R Z5501 u62 62) u126 126),(R u72 Z1241 72),(R u72 Z1241 72)⟩,⟨(R (R (R u39 Z1998 39) u40 40) u47 47),Z6284,(R (R (R u39 Z1998 39) u40 40) u47 47),(R (R (R u39 Z1998 39) u40 40) u47 47)⟩,⟨(R Z3023 u60 60),(R (R Z6940 u16 16) u80 80),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨Z536,(R (R Z4668 u62 62) u126 126),(R Z7845 u64 64),Z536⟩,⟨Z1406,Z5662,Z1406,Z1406⟩,⟨Z2249,(R Z6422 u108 108),Z2249,Z2249⟩,⟨Z3335,(R (R Z7297 u16 16) u80 80),Z3335,Z3335⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z5077 u84 84),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1531 93),Z5968,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2508 113),(R Z6576 u108 108),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3616,(R (R Z7439 u16 16) u80 80),Z3616,Z3616⟩⟩⟩,⟨⟨⟨Z157,Z3857,Z7573,Z157⟩,⟨Z1134,(R (R (R Z5380 u62 62) u84 84) u126 126),Z1134,Z1134⟩,⟨Z1827,(R Z6166 u64 64),Z1827,Z1827⟩,⟨Z2787,Z6801,Z2787,Z2787⟩⟩,⟨⟨(R u104 (R u72 Z398 72) 104),Z4334,(R Z7698 u108 108),(R u104 (R u72 Z398 72) 104)⟩,⟨Z1316,Z5542,Z1316,Z1316⟩,⟨(R u109 Z2115 109),(R (R Z6316 u16 16) u80 80),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u124 Z3082 124),(R Z7030 u64 64),(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨Z568,(R Z4940 u84 84),Z568,Z568⟩,⟨Z1427,Z5711,Z1427,Z1427⟩,⟨(R u109 Z2314 109),Z6454,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3439,(R Z7336 u108 108),Z3439,Z3439⟩⟩,⟨⟨(R Z932 u84 84),Z5118,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u93 Z1581 93),(R Z6004 u108 108),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2527 49),(R Z6636 u108 108),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3671,(R (R Z7457 u16 16) u80 80),Z3671,Z3671⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z3679,(R (R (R Z7469 u16 16) u80 80) u108 108),(R u1 Z14 1)⟩,⟨Z957,Z5129,Z957,Z957⟩,⟨(R Z1604 u79 79),Z6014,(R Z1604 u79 79),(R Z1604 u79 79)⟩,⟨(R u49 Z2532 49),(R Z6646 u108 108),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z165,Z3880,Z7578,Z165⟩,⟨Z1142,(R Z5403 u84 84),Z1142,Z1142⟩,⟨Z1838,Z6180,Z1838,Z1838⟩,⟨(R u56 (R u39 Z2797 39) 56),Z6807,(R u56 (R u39 Z2797 39) 56),(R u56 (R u39 Z2797 39) 56)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4363 u62 62) u126 126),(R Z7714 u108 108),(R u65 Z434 65)⟩,⟨Z1327,Z5552,Z1327,Z1327⟩,⟨Z2136,(R (R Z6328 u16 16) u80 80),Z2136,Z2136⟩,⟨(R u124 Z3091 124),(R (R Z7073 u16 16) u80 80),(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩,⟨⟨Z579,Z4954,Z579,Z579⟩,⟨Z1442,(R (R Z5723 u62 62) u126 126),Z1442,Z1442⟩,⟨(R u109 Z2319 109),(R Z6468 u108 108),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3458,(R Z7346 u108 108),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3726,(R (R (R Z7487 u16 16) u64 64) u80 80),(R u1 Z37 1)⟩,⟨Z995,Z5173,Z995,Z995⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6054,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2586 49),Z6694,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R u65 Z233 65),Z4100,Z7623,(R u65 Z233 65)⟩,⟨Z1173,Z5438,Z1173,Z1173⟩,⟨(R u109 Z1905 109),Z6218,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R (R u56 (R Z2864 u40 40) 56) u64 64),(R Z6828 u64 64),(R (R u56 (R Z2864 u40 40) 56) u64 64),(R (R u56 (R Z2864 u40 40) 56) u64 64)⟩⟩,⟨⟨Z492,Z4468,(R (R Z7753 u64 64) u108 108),Z492⟩,⟨Z1354,(R (R Z5596 u62 62) u126 126),Z1354,Z1354⟩,⟨(R Z2186 u108 108),Z6358,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R (R Z3232 u47 47) u64 64),Z7163,(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩,⟨⟨(R (R Z617 u80 80) u108 108),Z4993,(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,⟨(R u29 (R Z1483 u13 13) 29),Z5773,(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨(R u109 Z2356 109),(R Z6508 u108 108),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3505,(R (R Z7405 u16 16) u80 80),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3763,(R Z7511 u64 64),(R u65 Z69 65)⟩,⟨Z1015,(R Z5326 u84 84),Z1015,Z1015⟩,⟨Z1750,Z6094,Z1750,Z1750⟩,⟨Z2626,(R (R Z6749 u16 16) u80 80),Z2626,Z2626⟩⟩,⟨⟨(R u72 Z286 72),Z4167,(R Z7651 u64 64),(R u72 Z286 72)⟩,⟨Z1203,Z5467,Z1203,Z1203⟩,⟨Z1960,Z6254,Z1960,Z1960⟩,⟨(R u124 Z2986 124),(R Z6865 u108 108),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨Z510,(R (R Z4583 u62 62) u126 126),(R Z7795 u64 64),Z510⟩,⟨Z1388,Z5638,Z1388,Z1388⟩,⟨Z2235,Z6396,Z2235,Z2235⟩,⟨Z3317,(R (R (R Z7201 u16 16) u64 64) u80 80),Z3317,Z3317⟩⟩,⟨⟨(R u15 Z741 15),Z5036,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u93 Z1499 93),(R (R Z5868 u62 62) u126 126),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u104 Z2475 104),Z6548,(R u104 Z2475 104),(R u104 Z2475 104)⟩,⟨Z3582,(R (R Z7425 u16 16) u80 80),Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3831,Z7552,(R u65 Z116 65)⟩,⟨Z1114,(R Z5357 u84 84),Z1114,Z1114⟩,⟨Z1789,Z6136,Z1789,Z1789⟩,⟨(R u56 Z2737 56),(R (R Z6789 u16 16) u80 80),(R u56 Z2737 56),(R u56 Z2737 56)⟩⟩,⟨⟨(R u72 Z332 72),(R Z4275 u84 84),Z7678,(R u72 Z332 72)⟩,⟨(R u29 Z1261 29),Z5522,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R u104 (R u72 Z2069 72) 104),(R (R Z6296 u16 16) u80 80),(R u104 (R u72 Z2069 72) 104),(R u104 (R u72 Z2069 72) 104)⟩,⟨(R u124 Z3031 124),Z6972,(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨Z548,(R (R Z4701 u62 62) u126 126),Z548,Z548⟩,⟨Z1411,(R (R Z5678 u62 62) u126 126),Z1411,Z1411⟩,⟨Z2260,Z6432,Z2260,Z2260⟩,⟨Z3357,(R (R Z7303 u16 16) u80 80),Z3357,Z3357⟩⟩,⟨⟨Z897,(R (R (R Z5086 u62 62) u84 84) u126 126),Z897,Z897⟩,⟨(R u29 Z1554 29),Z5978,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2513 113),Z6586,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3632,(R (R Z7444 u16 16) u80 80),Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3684,(R (R Z7474 u16 16) u80 80),(R u65 Z21 65)⟩,⟨Z979,Z5142,Z979,Z979⟩,⟨(R (R Z1629 u16 16) u64 64),Z6022,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u113 Z2552 113),Z6656,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u72 Z174 72),Z3884,Z7583,(R u72 Z174 72)⟩,⟨Z1146,(R Z5411 u84 84),Z1146,Z1146⟩,⟨(R u104 Z1850 104),Z6188,(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨Z2831,Z6812,Z2831,Z2831⟩⟩,⟨⟨Z455,Z4382,(R Z7722 u64 64),Z455⟩,⟨Z1336,Z5566,Z1336,Z1336⟩,⟨Z2151,(R (R Z6336 u16 16) u80 80),Z2151,Z2151⟩,⟨(R u124 Z3100 124),(R (R Z7078 u16 16) u80 80),(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩,⟨⟨(R Z588 u16 16),(R (R Z4964 u62 62) u126 126),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u124 Z1449 124),Z5737,(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R u109 Z2323 109),Z6476,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3464,(R Z7361 u64 64),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3733,(R Z7494 u108 108),(R u1 Z41 1)⟩,⟨Z999,(R (R Z5185 u62 62) u126 126),Z999,Z999⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6066,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2590 49),Z6702,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z265,Z4120,(R Z7636 u108 108),Z265⟩,⟨Z1181,Z5448,Z1181,Z1181⟩,⟨Z1924,Z6226,Z1924,Z1924⟩,⟨(R u113 Z2927 113),Z6833,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z498,Z4492,Z7759,Z498⟩,⟨Z1358,Z5602,Z1358,Z1358⟩,⟨Z2197,Z6366,Z2197,Z2197⟩,⟨Z3242,Z7177,Z3242,Z3242⟩⟩,⟨⟨Z671,(R (R Z5000 u62 62) u126 126),Z671,Z671⟩,⟨(R u93 Z1487 93),Z5796,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2362 109),Z6518,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3528,(R (R (R Z7410 u16 16) u64 64) u80 80),Z3528,Z3528⟩⟩⟩,⟨⟨⟨Z88,Z3769,Z7518,Z88⟩,⟨Z1065,(R Z5331 u84 84),Z1065,Z1065⟩,⟨Z1756,(R (R Z6112 u16 16) u80 80),Z1756,Z1756⟩,⟨(R u124 Z2662 124),Z6768,(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨Z290,(R (R Z4184 u62 62) u126 126),Z7656,Z290⟩,⟨Z1212,Z5480,Z1212,Z1212⟩,⟨(R u104 Z1966 104),(R Z6268 u108 108),(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R Z2997 u126 126),(R Z6873 u64 64),(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨(R u15 Z517 15),Z4596,(R Z7823 u108 108),(R u15 Z517 15)⟩,⟨Z1392,Z5646,Z1392,Z1392⟩,⟨(R Z2239 u108 108),Z6404,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z3323,Z7260,Z3323,Z3323⟩⟩,⟨⟨(R (R u15 (R Z750 u13 13) 15) u47 47),(R (R Z5049 u62 62) u126 126),(R (R u15 (R Z750 u13 13) 15) u47 47),(R (R u15 (R Z750 u13 13) 15) u47 47)⟩,⟨(R u29 Z1503 29),Z5954,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u49 Z2494 49),Z6556,(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3591,(R (R Z7430 u16 16) u80 80),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3847,(R Z7565 u64 64),(R u65 Z126 65)⟩,⟨Z1121,(R Z5364 u84 84),Z1121,Z1121⟩,⟨Z1815,Z6148,Z1815,Z1815⟩,⟨Z2770,Z6793,Z2770,Z2770⟩⟩,⟨⟨(R u104 (R u72 Z383 72) 104),(R Z4292 u84 84),(R Z7686 u64 64),(R u104 (R u72 Z383 72) 104)⟩,⟨(R u93 Z1287 93),Z5532,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2083,(R (R Z6304 u16 16) u80 80),Z2083,Z2083⟩,⟨(R u124 Z3035 124),(R Z6991 u64 64),(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨(R Z560 u79 79),(R (R Z4732 u62 62) u126 126),(R Z560 u79 79),(R Z560 u79 79)⟩,⟨Z1415,Z5693,Z1415,Z1415⟩,⟨(R Z2267 u60 60),Z6440,(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨Z3375,Z7311,Z3375,Z3375⟩⟩,⟨⟨Z907,Z5091,Z907,Z907⟩,⟨(R u29 Z1564 29),Z5986,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2518 113),Z6594,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3639,(R (R Z7449 u16 16) u80 80),Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3710,(R (R (R Z7478 u16 16) u64 64) u80 80),(R u65 Z26 65)⟩,⟨(R Z985 u84 84),Z5151,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1643,Z6030,Z1643,Z1643⟩,⟨(R u113 Z2556 113),Z6666,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z182,(R Z4060 u84 84),(R Z7596 u64 64),Z182⟩,⟨Z1155,(R (R Z5429 u62 62) u126 126),Z1155,Z1155⟩,⟨(R u104 Z1857 104),Z6196,(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R (R Z2837 u103 103) u120 120),(R Z6817 u64 64),(R (R Z2837 u103 103) u120 120),(R (R Z2837 u103 103) u120 120)⟩⟩,⟨⟨Z475,(R (R Z4416 u62 62) u126 126),(R Z7732 u64 64),Z475⟩,⟨Z1344,Z5576,Z1344,Z1344⟩,⟨Z2170,(R (R Z6343 u16 16) u80 80),Z2170,Z2170⟩,⟨(R u124 (R Z3104 u108 108) 124),Z7095,(R u124 (R Z3104 u108 108) 124),(R u124 (R Z3104 u108 108) 124)⟩⟩,⟨⟨Z594,Z4974,Z594,Z594⟩,⟨(R u124 Z1458 124),(R (R Z5745 u62 62) u126 126),(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u109 Z2328 109),Z6488,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3489,(R Z7379 u108 108),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3739,(R Z7500 u64 64),(R u1 Z45 1)⟩,⟨Z1003,(R Z5315 u84 84),Z1003,Z1003⟩,⟨Z1712,Z6078,Z1712,Z1712⟩,⟨(R u113 Z2604 113),(R Z6712 u64 64),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u72 Z275 72),Z4135,Z7640,(R u72 Z275 72)⟩,⟨Z1193,Z5454,Z1193,Z1193⟩,⟨(R Z1945 u40 40),(R (R Z6234 u16 16) u80 80),(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨Z2946,Z6843,Z2946,Z2946⟩⟩,⟨⟨Z502,Z4512,(R Z7777 u108 108),Z502⟩,⟨Z1365,Z5610,Z1365,Z1365⟩,⟨Z2209,Z6378,Z2209,Z2209⟩,⟨Z3260,(R (R Z7192 u16 16) u80 80),Z3260,Z3260⟩⟩,⟨⟨(R Z696 u13 13),(R (R Z5010 u62 62) u126 126),(R Z696 u13 13),(R Z696 u13 13)⟩,⟨(R u93 Z1491 93),(R (R Z5816 u62 62) u126 126),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2420 109),Z6528,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3540,(R (R (R Z7416 u16 16) u80 80) u108 108),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3797,(R Z7532 u108 108),(R u1 Z92 1)⟩,⟨(R u93 Z1082 93),(R Z5339 u84 84),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1761,Z6120,Z1761,Z1761⟩,⟨(R u49 Z2682 49),(R (R Z6780 u16 16) u80 80),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z298,(R Z4254 u84 84),(R Z7668 u108 108),Z298⟩,⟨Z1229,Z5494,Z1229,Z1229⟩,⟨(R u39 Z1989 39),Z6278,(R u39 Z1989 39),(R u39 Z1989 39)⟩,⟨(R Z3020 u60 60),(R Z6882 u64 64),(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨(R u15 Z524 15),Z4649,Z7833,(R u15 Z524 15)⟩,⟨Z1396,Z5657,Z1396,Z1396⟩,⟨Z2244,Z6412,Z2244,Z2244⟩,⟨Z3327,(R Z7292 u64 64),Z3327,Z3327⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z5074 u84 84),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 Z1527 93),Z5962,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u49 Z2505 49),Z6564,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3613,(R (R Z7435 u16 16) u80 80),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3854,Z7569,(R u65 Z130 65)⟩,⟨Z1128,(R Z5373 u84 84),Z1128,Z1128⟩,⟨Z1821,Z6158,Z1821,Z1821⟩,⟨(R Z2783 u120 120),Z6797,(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R u72 Z391 72),Z4314,Z7692,(R u72 Z391 72)⟩,⟨Z1307,Z5537,Z1307,Z1307⟩,⟨(R u45 Z2095 45),(R (R Z6311 u16 16) u80 80),(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨Z3051,Z7022,Z3051,Z3051⟩⟩,⟨⟨(R Z564 u79 79),Z4920,(R Z564 u79 79),(R Z564 u79 79)⟩,⟨Z1421,Z5701,Z1421,Z1421⟩,⟨(R u45 Z2309 45),(R Z6448 u64 64),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3417,Z7321,Z3417,Z3417⟩⟩,⟨⟨Z929,(R (R Z5113 u62 62) u126 126),Z929,Z929⟩,⟨(R u29 Z1568 29),Z5994,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u49 Z2524 49),(R Z6600 u64 64),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3647,(R (R (R Z7454 u16 16) u80 80) u108 108),Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3721,(R (R (R Z7482 u16 16) u64 64) u80 80),(R u65 Z32 65)⟩,⟨Z991,Z5159,Z991,Z991⟩,⟨(R Z1655 u80 80),(R (R Z6042 u16 16) u80 80),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u49 Z2576 49),Z6676,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u1 Z195 1),Z4083,(R (R Z7617 u64 64) u108 108),(R u1 Z195 1)⟩,⟨Z1167,Z5433,Z1167,Z1167⟩,⟨Z1871,(R Z6208 u108 108),Z1871,Z1871⟩,⟨(R u56 Z2847 56),(R Z6822 u108 108),(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩,⟨⟨Z486,Z4448,(R Z7740 u64 64),Z486⟩,⟨Z1349,Z5587,Z1349,Z1349⟩,⟨Z2182,Z6350,Z2182,Z2182⟩,⟨(R u109 (R u93 Z3147 93) 109),Z7133,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R (R Z613 u80 80) u108 108),Z4982,(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨(R u29 Z1474 29),(R (R Z5759 u62 62) u126 126),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2333 45),Z6496,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3496,(R (R Z7399 u16 16) u80 80),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3759,(R Z7505 u108 108),(R u65 Z65 65)⟩,⟨Z1007,(R Z5320 u84 84),Z1007,Z1007⟩,⟨Z1735,Z6086,Z1735,Z1735⟩,⟨(R u113 Z2614 113),Z6734,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z282,Z4147,(R Z7645 u108 108),Z282⟩,⟨Z1198,Z5459,Z1198,Z1198⟩,⟨(R Z1950 u40 40),Z6242,(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R Z2970 u60 60),Z6852,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z506,(R (R Z4548 u62 62) u126 126),Z7783,Z506⟩,⟨Z1376,Z5620,Z1376,Z1376⟩,⟨(R Z2214 u47 47),Z6388,(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨(R u124 Z3297 124),(R (R Z7197 u16 16) u80 80),(R u124 Z3297 124),(R u124 Z3297 124)⟩⟩,⟨⟨(R Z719 u80 80),Z5020,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u93 Z1495 93),(R (R Z5845 u62 62) u126 126),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R (R (R Z2458 u16 16) u47 47) u64 64),Z6536,(R (R (R Z2458 u16 16) u47 47) u64 64),(R (R (R Z2458 u16 16) u47 47) u64 64)⟩,⟨Z3564,(R (R Z7421 u16 16) u80 80),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3823,(R Z7546 u108 108),(R u1 Z102 1)⟩,⟨Z1095,(R Z5346 u84 84),Z1095,Z1095⟩,⟨(R u39 Z1770 39),Z6128,(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u113 Z2719 113),(R (R Z6784 u16 16) u80 80),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u39 Z316 39),(R Z4264 u84 84),(R (R Z7672 u64 64) u108 108),(R u39 Z316 39)⟩,⟨(R (R Z1249 u84 84) u120 120),Z5502,(R (R Z1249 u84 84) u120 120),(R (R Z1249 u84 84) u120 120)⟩,⟨(R (R (R u39 Z1999 39) u40 40) u47 47),Z6286,(R (R (R u39 Z1999 39) u40 40) u47 47),(R (R (R u39 Z1999 39) u40 40) u47 47)⟩,⟨(R Z3024 u60 60),(R (R Z6941 u16 16) u80 80),(R Z3024 u60 60),(R Z3024 u60 60)⟩⟩,⟨⟨Z541,(R (R Z4687 u62 62) u126 126),Z541,Z541⟩,⟨Z1407,Z5666,Z1407,Z1407⟩,⟨Z2251,(R Z6424 u108 108),Z2251,Z2251⟩,⟨Z3339,(R (R Z7298 u16 16) u80 80),Z3339,Z3339⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z5078 u84 84),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1532 93),(R (R Z5970 u16 16) u80 80),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u113 Z2509 113),Z6578,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3617,(R (R Z7440 u16 16) u80 80),Z3617,Z3617⟩⟩⟩,⟨⟨⟨Z161,Z3861,Z7574,Z161⟩,⟨Z1135,(R Z5381 u84 84),Z1135,Z1135⟩,⟨Z1828,Z6170,Z1828,Z1828⟩,⟨(R u56 Z2789 56),Z6802,(R u56 Z2789 56),(R u56 Z2789 56)⟩⟩,⟨⟨(R (R u72 Z400 72) u80 80),Z4336,Z7700,(R (R u72 Z400 72) u80 80)⟩,⟨Z1318,Z5544,Z1318,Z1318⟩,⟨(R u109 Z2116 109),(R (R (R Z6322 u16 16) u80 80) u108 108),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u124 Z3083 124),Z7057,(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨Z569,(R Z4942 u84 84),Z569,Z569⟩,⟨Z1430,Z5712,Z1430,Z1430⟩,⟨(R u109 Z2315 109),Z6456,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3451,Z7338,Z3451,Z3451⟩⟩,⟨⟨(R Z933 u84 84),Z5120,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R u93 Z1583 93),Z6006,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u49 Z2528 49),(R Z6638 u108 108),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3672,(R (R Z7458 u16 16) u80 80),Z3672,Z3672⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35469 ok35469)
