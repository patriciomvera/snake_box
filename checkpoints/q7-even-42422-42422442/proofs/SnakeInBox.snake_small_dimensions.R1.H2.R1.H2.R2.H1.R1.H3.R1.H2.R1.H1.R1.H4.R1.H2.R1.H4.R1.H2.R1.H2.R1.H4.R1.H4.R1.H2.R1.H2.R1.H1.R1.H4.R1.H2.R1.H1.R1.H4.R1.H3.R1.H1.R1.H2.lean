import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1_H4_R1_H3_R1_H1_R1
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
private def s23512 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 107215269134364) (lf 57349) (lf 57349)) (node (lf 59926672416781) (lf 1135002771930857500) (lf 59926672416781) (lf 59926672416781)) (node (lf 114912724033677) (lf 1130531060959739942) (lf 114912724033677) (lf 114912724033677)) (node (lf 65428660084791) (lf 8707908134668730171440) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 1138699) (lf 1144013272338382900) (lf 1138699) (lf 1138699)) (node (lf 12148170899) (lf 819754099502661684) (lf 12148170899) (lf 12148170899)) (node (lf 1540295949585891398) (lf 1071971070926241872) (lf 1540295949585891398) (lf 1540295949585891398)) (lf 17249050849)) (node (node (lf 12013723795) (lf 1008898685172187152) (lf 12013723795) (lf 12013723795)) (node (lf 12953526453) (lf 9371765743541136310324) (lf 12953526453) (lf 12953526453)) (node (lf 1892581) (lf 8781587005880947834894) (lf 1892581) (lf 1892581)) (lf 3522875)) (node (node (lf 6510092317) (lf 7895990173451506008088) (lf 6510092317) (lf 6510092317)) (node (lf 141300197728441) (lf 1130493676355878932) (lf 141300197728441) (lf 141300197728441)) (node (lf 16040943819) (lf 8707800033984021921814) (lf 16040943819) (lf 16040943819)) (lf 3391869))) (node (node (node (lf 1597587) (lf 94569275613228) (lf 1597587) (lf 1597587)) (node (lf 8707709976289488437388) (lf 1008906378532012060) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1504262754050588742) (lf 1071953478740197424) (lf 1504262754050588742) (lf 1504262754050588742)) (node (lf 2105591) (lf 8560226100085774745656) (lf 2105591) (lf 2105591))) (node (node (lf 112709673787531) (lf 117653516124227) (lf 112709673787531) (lf 112709673787531)) (node (lf 93091568025198314593337364) (lf 123156577386568) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1843413) (lf 1099008061853302892) (lf 1843413) (lf 1843413)) (lf 3383707)) (node (node (lf 7822230218758660702340) (lf 7084360451406527102992) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1548443) (lf 1008918473160097864) (lf 1548443) (lf 1548443)) (node (lf 7315726437) (lf 6493992585651732906004) (lf 7315726437) (lf 7315726437)) (lf 3490125)) (node (node (lf 95119098552453) (lf 7822284261949826400280) (lf 95119098552453) (lf 95119098552453)) (node (lf 1613893) (lf 140754333892628) (lf 1613893) (lf 1613893)) (node (lf 1067481769849749676) (lf 9002803831672416895012) (lf 1067481769849749676) (lf 1067481769849749676)) (lf 774708755769425936))) (node (node (node (lf 11074183301) (lf 819749701120606252) (lf 11074183301) (lf 11074183301)) (node (lf 8781505959783715651726) (lf 963882476215304220) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 5436448785) (lf 140749837656120) (lf 5436448785) (lf 5436448785)) (node (lf 2056435) (lf 1153035866970128452) (lf 2056435) (lf 2056435))) (node (node (lf 385039) (lf 1144052852273938499) (lf 385039) (lf 385039)) (node (lf 65424767508519) (lf 7896017206044386557996) (lf 65424767508519) (lf 65424767508519)) (node (lf 1728715) (lf 8707655913298387664908) (lf 1728715) (lf 1728715)) (lf 3277089)) (node (node (lf 963870386017198226) (lf 810731499300290584) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 8389140541) (lf 891797947766325260) (lf 8389140541) (lf 8389140541)) (node (lf 16443547813) (lf 8560226080294565445652) (lf 16443547813) (lf 16443547813)) (lf 3391835)) (node (node (lf 127005338443943) (lf 9371954879332323426328) (lf 127005338443943) (lf 127005338443943)) (node (lf 117661100425350) (lf 1130537656955863062) (lf 117661100425350) (lf 117661100425350)) (node (lf 7449976937) (lf 8781695104366632828964) (lf 7449976937) (lf 7449976937)) (lf 107213659242520))) (node (node (node (lf 11208417415) (lf 864786796906020910) (lf 11208417415) (lf 11208417415)) (node (lf 106114751783085) (lf 864785697729937452) (lf 106114751783085) (lf 106114751783085)) (node (lf 64327135158341) (lf 140754334285892) (lf 64327135158341) (lf 64327135158341)) (node (lf 1720444884832141374) (lf 8781713137456840015942) (lf 1720444884832141374) (lf 1720444884832141374))) (node (node (lf 5435957261) (lf 774698303697944592) (lf 5435957261) (lf 5435957261)) (node (lf 35737953558581) (lf 9371900847131911159852) (lf 35737953558581) (lf 35737953558581)) (node (lf 8389369885) (lf 6493920524759159963662) (lf 8389369885) (lf 8389369885)) (lf 3408175)) (node (node (lf 1946329101) (lf 918826693161484312) (lf 1946329101) (lf 1946329101)) (node (lf 4228309039) (lf 1130504671069667342) (lf 4228309039) (lf 4228309039)) (node (lf 16577847527) (lf 9076590800270807924758) (lf 16577847527) (lf 16577847527)) (lf 3285391)) (node (node (lf 12416589993) (lf 864785690750451740) (lf 12416589993) (lf 12416589993)) (node (lf 15772246155) (lf 1130517866685792292) (lf 15772246155) (lf 15772246155)) (node (lf 2007157) (lf 8707691961886615994416) (lf 2007157) (lf 2007157)) (lf 1134996726496591896)))) (node (node (node (node (lf 1138821) (lf 116553870237724) (lf 1138821) (lf 1138821)) (node (lf 90673421238057828838834188) (lf 98960878764060) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 8117504253868195217548) (lf 1130537658029604902) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 17114783987) (lf 9003083061446384140336) (lf 17114783987) (lf 17114783987))) (node (node (lf 13624500363) (lf 1144014371850010678) (lf 13624500363) (lf 13624500363)) (node (lf 1482805) (lf 963869287578779700) (lf 1482805) (lf 1482805)) (node (lf 14430134423) (lf 140754334384208) (lf 14430134423) (lf 14430134423)) (lf 1157564759124213952)) (node (node (lf 29138736029715) (lf 774698305577123856) (lf 29138736029715) (lf 29138736029715)) (node (lf 106115288604825) (lf 1144013269854912564) (lf 106115288604825) (lf 106115288604825)) (node (lf 1876131) (lf 8781713106670514438158) (lf 1876131) (lf 1876131)) (lf 3547567)) (node (node (lf 352291) (lf 6715425574329711493144) (lf 352291) (lf 352291)) (node (lf 1153027620231151800) (lf 882790749048438804) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 8389500973) (lf 8707908120375079010326) (lf 8389500973) (lf 8389500973)) (lf 3506557))) (node (node (node (lf 2483134469) (lf 98967322124340) (lf 2483134469) (lf 2483134469)) (node (lf 61026184060943) (lf 918839882200645660) (lf 61026184060943) (lf 61026184060943)) (node (lf 1712209) (lf 140754334122032) (lf 1712209) (lf 1712209)) (node (lf 17248985321) (lf 8707908139066776682552) (lf 17248985321) (lf 17248985321))) (node (node (lf 774698310208405636) (lf 1008918477656555596) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 134702591025301) (lf 963886879764824148) (lf 134702591025301) (lf 134702591025301)) (node (lf 123159665344664) (lf 140753461534830) (lf 123159665344664) (lf 123159665344664)) (lf 3293453)) (node (node (lf 3691192343) (lf 8265006115321614434320) (lf 3691192343) (lf 3691192343)) (node (lf 1564827) (lf 9371909876321398472788) (lf 1564827) (lf 1564827)) (node (lf 7315693605) (lf 7305739396888977145876) (lf 7315693605) (lf 7315693605)) (lf 3490127)) (node (node (lf 125906229502117) (lf 9371810764144247308312) (lf 125906229502117) (lf 125906229502117)) (node (lf 97926681115943859833552900) (lf 1130500273559961622) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1040495) (lf 9076626836764408348708) (lf 1040495) (lf 1040495)) (lf 864780748316999696))) (node (node (node (lf 2617368583) (lf 107213927022636) (lf 2617368583) (lf 2617368583)) (node (lf 35737416622125) (lf 963886874261880860) (lf 35737416622125) (lf 35737416622125)) (node (lf 123709085556881) (lf 1130512371275055172) (lf 123709085556881) (lf 123709085556881)) (node (lf 14020088513050675347516) (lf 8781713136357328388164) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 79174434898054) (lf 6420151563962208682000) (lf 79174434898054) (lf 79174434898054)) (node (lf 93694038668630720082395158) (lf 7084369473998944649260) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1663131) (lf 7674737324360576057356) (lf 1663131) (lf 1663131)) (lf 3260709)) (node (node (lf 1677910037) (lf 918817891967795224) (lf 1677910037) (lf 1677910037)) (node (lf 4094009373) (lf 1130531059214909452) (lf 4094009373) (lf 4094009373)) (node (lf 7449944167) (lf 1153035863748902932) (lf 7449944167) (lf 7449944167)) (lf 3539291)) (node (node (lf 8486285992611741450374) (lf 98967321215004) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 44535120453701) (lf 140754333909014) (lf 44535120453701) (lf 44535120453701)) (node (lf 7449944113) (lf 9076590809066900946982) (lf 7449944113) (lf 7449944113)) (lf 810737553325326360))) (node (node (node (lf 11342585991) (lf 918841538044854318) (lf 11342585991) (lf 11342585991)) (node (lf 106114751783057) (lf 963864889532268588) (lf 106114751783057) (lf 106114751783057)) (node (lf 12544308438262509879364) (lf 1130531063107223622) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 141304358887615) (lf 8781695128555888640080) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 97316511015053) (lf 864770297587531792) (lf 97316511015053) (lf 97316511015053)) (node (lf 1405154423445291032) (lf 9372080991117006307372) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 16980353229) (lf 8781388847497343172622) (lf 16980353229) (lf 16980353229)) (lf 3211569)) (node (node (lf 237593) (lf 6420241640352802766872) (lf 237593) (lf 237593)) (node (lf 8523341871) (lf 1130512367651176462) (lf 8523341871) (lf 8523341871)) (node (lf 16577781927) (lf 7674674279463350894614) (lf 16577781927) (lf 16577781927)) (lf 3482023)) (node (node (lf 1400875) (lf 963864884028997660) (lf 1400875) (lf 1400875)) (node (lf 59928820162629) (lf 1071946881670430756) (lf 59928820162629) (lf 59928820162629)) (node (lf 16980549875) (lf 7674728336952530599984) (lf 16980549875) (lf 16980549875)) (lf 11275624476)))) (node (node (node (node (lf 1138823) (lf 123151745310748) (lf 1138823) (lf 1138823)) (node (lf 130304007577741) (lf 1008905279020367900) (lf 130304007577741) (lf 130304007577741)) (node (lf 8707854109071898083468) (lf 1130511270421233712) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 17114783927) (lf 7674728341350577111096) (lf 17114783927) (lf 17114783927))) (node (node (lf 24740957921293) (lf 918841539252813888) (lf 24740957921293) (lf 24740957921293)) (node (lf 64324987412517) (lf 954863187835650102) (lf 64324987412517) (lf 64324987412517)) (node (lf 16577650839) (lf 1130534363923857512) (lf 16577650839) (lf 16577650839)) (lf 3219847)) (node (node (lf 46732801155093) (lf 7084333429808762830864) (lf 46732801155093) (lf 46732801155093)) (node (lf 516157) (lf 8265006136212335362102) (lf 516157) (lf 516157)) (node (lf 1892515) (lf 7231799298206673846292) (lf 1892515) (lf 1892515)) (lf 3260743)) (node (node (lf 1400995) (lf 7896017195049270280216) (lf 1400995) (lf 1400995)) (node (lf 565315) (lf 936833944576983060) (lf 565315) (lf 565315)) (node (lf 139104127639725) (lf 7674593222366639472676) (lf 139104127639725) (lf 139104127639725)) (lf 3408255))) (node (node (node (lf 4630814725) (lf 13087604808) (lf 4630814725) (lf 4630814725)) (node (lf 91277957943850287122169870) (lf 1135012667535654940) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 5436448785) (lf 936849887965347896) (lf 5436448785) (lf 5436448785)) (node (lf 2105577) (lf 1153052358839484472) (lf 2105577) (lf 2105577))) (node (node (lf 918828891447050372) (lf 1008922871206674499) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 9002857885867424759956) (lf 1144031964371599446) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1558312547454173258) (lf 140754334695542) (lf 1558312547454173258) (lf 1558312547454173258)) (lf 3490077)) (node (node (lf 84023517546404981246148614) (lf 8265060158517142978576) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 2056371) (lf 129752774959212) (lf 2056371) (lf 2056371)) (node (lf 15906709733) (lf 7305793440084505690132) (lf 15906709733) (lf 15906709733)) (lf 3424597)) (node (node (lf 8412526037914533249156) (lf 8265060162915189489688) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1026937276495052932) (lf 891797948437413910) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 8523735087) (lf 8707755005684329529380) (lf 8523735087) (lf 8523735087)) (lf 1008895936393117712))) (node (node (node (lf 4765048839) (lf 1008900885470511148) (lf 4765048839) (lf 4765048839)) (node (lf 4362477615) (lf 1008923970718318620) (lf 4362477615) (lf 4362477615)) (node (lf 15034097808) (lf 1130531062973005892) (lf 15034097808) (lf 15034097808)) (node (lf 141304224719085) (lf 8707800060372300988486) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 95667109314694) (lf 684626313029550096) (lf 95667109314694) (lf 95667109314694)) (node (lf 135801968320663) (lf 8265006130714777223212) (lf 135801968320663) (lf 135801968320663)) (node (lf 6510321741) (lf 8707800028486463782924) (lf 6510321741) (lf 6510321741)) (lf 3260711)) (node (node (lf 10268893333) (lf 1134990677302804504) (lf 10268893333) (lf 10268893333)) (node (lf 12953559213) (lf 140747891376140) (lf 12953559213) (lf 12953559213)) (node (lf 7449927719) (lf 1153052356423565332) (lf 7449927719) (lf 7449927719)) (lf 3490145)) (node (node (lf 128104447402149) (lf 116559507521564) (lf 128104447402149) (lf 128104447402149)) (node (lf 1477224663142154308) (lf 1130500274499485732) (lf 1477224663142154308) (lf 1477224663142154308)) (node (lf 7315529777) (lf 7674737338654227218470) (lf 7315529777) (lf 7315529777)) (lf 864774695835664408))) (node (node (node (lf 11342651525) (lf 1135002774548742190) (lf 11342651525) (lf 11342651525)) (node (lf 106114751733905) (lf 864786797241565230) (lf 106114751733905) (lf 106114751733905)) (node (lf 14832803989) (lf 1130534361642156102) (lf 14832803989) (lf 14832803989)) (node (lf 9445881521099197104318) (lf 9003074071839315427408) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 11879456909) (lf 963849490866077712) (lf 11879456909) (lf 11879456909)) (node (lf 12416639157) (lf 1008901980485648430) (lf 12416639157) (lf 12416639157)) (node (lf 1843297) (lf 8781442890692871716878) (lf 1843297) (lf 1843297)) (lf 3424567)) (node (node (lf 204817) (lf 7895981166252251250712) (lf 204817) (lf 204817)) (node (lf 17114341567) (lf 1130531059349127182) (lf 17114341567) (lf 17114341567)) (node (lf 7047274569) (lf 8560172038198548529174) (lf 7047274569) (lf 7047274569)) (lf 3162487)) (node (node (lf 11611234443) (lf 810743593928343580) (lf 11611234443) (lf 11611234443)) (node (lf 100344827939109294114947140) (lf 792724804284579878) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16980549845) (lf 7674737344151785357360) (lf 16980549845) (lf 16980549845)) (lf 107213926793244)))) (node (node (node (node (lf 1204363) (lf 138551552344092) (lf 1204363) (lf 1204363)) (node (lf 8707709976289488486564) (lf 100060390408220) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 7449747471) (lf 1130517867491098672) (lf 7449747471) (lf 7449747471)) (node (lf 9372058511608756486326) (lf 7674737348549831868472) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 80999653353768227677749252) (lf 1135012667535679552) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 64325255864357) (lf 918839888374759488) (lf 64325255864357) (lf 64325255864357)) (node (lf 1761493) (lf 140753058881640) (lf 1761493) (lf 1761493)) (lf 3449251)) (node (node (lf 117110136316053) (lf 8264925050528321617936) (lf 117110136316053) (lf 117110136316053)) (node (lf 11585104751533025017898) (lf 8265096213702441074752) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 1990851) (lf 8707538824106122330132) (lf 1990851) (lf 1990851)) (lf 3457353)) (node (node (lf 10773348923200854310916) (lf 8264961083723387158552) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1614019) (lf 1062934734143586324) (lf 1614019) (lf 1614019)) (node (lf 130307497500845) (lf 7305703376888051138596) (lf 130307497500845) (lf 130307497500845)) (lf 3539327))) (node (node (node (lf 1613957) (lf 139649252352126) (lf 1613957) (lf 1613957)) (node (lf 131403384938639) (lf 123151745351708) (lf 131403384938639) (lf 131403384938639)) (node (lf 794705) (lf 1130533261190987832) (lf 794705) (lf 794705)) (node (lf 1024123) (lf 8560226106682844512324) (lf 1024123) (lf 1024123))) (node (node (lf 139279) (lf 1135030259721961539) (lf 139279) (lf 139279)) (node (lf 1499191) (lf 6715425585324827770924) (lf 1499191) (lf 1499191)) (node (lf 1810587) (lf 6789140486433576091660) (lf 1810587) (lf 1810587)) (lf 3440927)) (node (node (lf 118209782161559) (lf 9371954874934276915216) (lf 118209782161559) (lf 118209782161559)) (node (lf 9224227824150015983770) (lf 738675560435449868) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 16443613413) (lf 7674737328758622568468) (lf 16443613413) (lf 16443613413)) (lf 3424599)) (node (node (lf 10847144907794593103878) (lf 9298113859841822457880) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 6912925767) (lf 1044920335768289302) (lf 6912925767) (lf 6912925767)) (node (lf 1144045712696983726) (lf 9002947946860493013028) (lf 1144045712696983726) (lf 1144045712696983726)) (lf 89620398440472))) (node (node (node (lf 1630343) (lf 1135014320024813612) (lf 1630343) (lf 1630343)) (node (lf 3288702993) (lf 1144037459110920220) (lf 3288702993) (lf 3288702993)) (node (lf 14295916691) (lf 1098986071620747332) (lf 14295916691) (lf 14295916691)) (node (lf 9445872513899808129212) (lf 1153035867104346182) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 3288473615) (lf 8264825971336519286800) (lf 3288473615) (lf 3288473615)) (node (lf 9076626847213796245654) (lf 8265060173910305767468) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 8389369941) (lf 1153049057351761932) (lf 8389369941) (lf 8389369941)) (lf 3391789)) (node (node (lf 1253525) (lf 810740302104395800) (lf 1253525) (lf 1253525)) (node (lf 16980091053) (lf 747682759824424974) (lf 16980091053) (lf 16980091053)) (node (lf 16040927463) (lf 7674584207470803320854) (lf 16040927463) (lf 16040927463)) (lf 3342691)) (node (node (lf 15637749927) (lf 139649252048924) (lf 15637749927) (lf 15637749927)) (node (lf 876619) (lf 891802896575283236) (lf 876619) (lf 876619)) (node (lf 7986913395) (lf 1153035864956862502) (lf 7986913395) (lf 7986913395)) (lf 954846689523949592))) (node (node (node (lf 92368641507460) (lf 1008905283517022260) (lf 92368641507460) (lf 92368641507460)) (node (lf 3691421747) (lf 963865989043896366) (lf 3691421747) (lf 3691421747)) (node (lf 134704470204565) (lf 1044949473161969744) (lf 134704470204565) (lf 134704470204565)) (node (lf 141304359002305) (lf 1153051262549065832) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 1204243) (lf 774711504548495376) (lf 1204243) (lf 1204243)) (node (lf 12416639145) (lf 819754093060210740) (lf 12416639145) (lf 12416639145)) (node (lf 17248821457) (lf 7674737325460087685134) (lf 17248821457) (lf 17248821457)) (lf 3359035)) (node (node (lf 794641) (lf 6641611576436974796824) (lf 794641) (lf 794641)) (node (lf 1581121) (lf 1130538755930636302) (lf 1581121) (lf 1581121)) (node (lf 15638241449) (lf 8560181045397803286550) (lf 15638241449) (lf 15638241449)) (lf 3449251)) (node (node (lf 26941055131685) (lf 918829986595848220) (lf 26941055131685) (lf 26941055131685)) (node (lf 114912724082885) (lf 1130512369261789222) (lf 114912724082885) (lf 114912724082885)) (node (lf 139104664461493) (lf 8560226095687728234544) (lf 139104664461493) (lf 139104664461493)) (lf 100066497314844))))) (node (node (node (node (node (lf 286725) (lf 4832387100) (lf 286725) (lf 286725)) (node (lf 59926403915789) (lf 1144009971319816220) (lf 59926403915789) (lf 59926403915789)) (node (lf 130306155323533) (lf 1062940781927301158) (lf 130306155323533) (lf 130306155323533)) (node (lf 69826975031351) (lf 1153049059767681072) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 1006739467) (lf 1008906383028650038) (lf 1006739467) (lf 1006739467)) (node (lf 16308936883) (lf 864790095776448564) (lf 16308936883) (lf 16308936883)) (node (lf 1540278906820018198) (lf 1130534362313244752) (lf 1540278906820018198) (lf 1540278906820018198)) (lf 17249050817)) (node (node (lf 14161207443) (lf 6420241635954756255760) (lf 14161207443) (lf 14161207443)) (node (lf 101716973658265) (lf 7822284277342989189172) (lf 101716973658265) (lf 101716973658265)) (node (lf 1925349) (lf 1153035863346249742) (lf 1925349) (lf 1925349)) (lf 3350935)) (node (node (lf 10625756967207180632080) (lf 8264925054926368129048) (lf 10625756967207180632080) (lf 10625756967207180632080)) (node (lf 141300197728433) (lf 1130494775867523092) (lf 141300197728433) (lf 141300197728433)) (node (lf 15772246187) (lf 9002947939163911618582) (lf 15772246187) (lf 15772246187)) (lf 3416479))) (node (node (node (lf 7158066364012550996100) (lf 107213927809068) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1433647) (lf 1135007169977434140) (lf 1433647) (lf 1433647)) (node (lf 1504246260973486094) (lf 1130534360165761072) (lf 1504246260973486094) (lf 1504246260973486094)) (node (lf 17249001657) (lf 8707800052675719594040) (lf 17249001657) (lf 17249001657))) (node (node (lf 112711552835723) (lf 138546787188803) (lf 112711552835723) (lf 112711552835723)) (node (lf 101716973740197) (lf 963882481718313036) (lf 101716973740197) (lf 101716973740197)) (node (lf 15101239449) (lf 1130537662727225452) (lf 15101239449) (lf 15101239449)) (lf 3178765)) (node (node (lf 954862087049461892) (lf 7822230214356251344912) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 2056381) (lf 1135030259721961544) (lf 2056381) (lf 2056381)) (node (lf 7852597349) (lf 7674584206371291693076) (lf 7852597349) (lf 7852597349)) (lf 3359055)) (node (node (lf 125905692598437) (lf 7896071238244798824472) (lf 125905692598437) (lf 125905692598437)) (node (lf 46734412161093) (lf 738675561106538518) (lf 46734412161093) (lf 46734412161093)) (node (lf 1135037413930401964) (lf 1153018272636338212) (lf 1135037413930401964) (lf 1135037413930401964)) (lf 878296495001272336))) (node (node (node (lf 13221666949) (lf 864785697394393132) (lf 13221666949) (lf 13221666949)) (node (lf 8781505959783715618958) (lf 1008918473160097820) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 6510223433) (lf 140749837393976) (lf 6510223433) (lf 6510223433)) (node (lf 2056427) (lf 8707908145663846449220) (lf 2056427) (lf 2056427))) (node (node (lf 96216999387275) (lf 684626310076760080) (lf 96216999387275) (lf 96216999387275)) (node (lf 65424767508503) (lf 8264952087519248678956) (lf 65424767508503) (lf 65424767508503)) (node (lf 2056403) (lf 8707691942095406694412) (lf 2056403) (lf 2056403)) (lf 3178789)) (node (node (lf 7896026202252887867526) (lf 819738698689249304) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 4094074925) (lf 1130512367516958732) (lf 4094074925) (lf 4094074925)) (node (lf 15369543845) (lf 8707800032884510294036) (lf 15369543845) (lf 15369543845)) (lf 3440987)) (node (node (lf 100617059360903) (lf 9372080980121890029592) (lf 100617059360903) (lf 100617059360903)) (node (lf 126457193447558) (lf 1107970730551590934) (lf 126457193447558) (lf 126457193447558)) (node (lf 7449976913) (lf 8781713118765142343716) (lf 7449976913) (lf 7449976913)) (lf 774708756306296856))) (node (node (node (lf 13355901063) (lf 878307492130979886) (lf 13355901063) (lf 13355901063)) (node (lf 97318524526737) (lf 94569274867756) (lf 97318524526737) (lf 97318524526737)) (node (lf 46734814781461) (lf 936857584546742342) (lf 46734814781461) (lf 46734814781461)) (node (lf 1720444884832075838) (lf 1153051260267364422) (lf 1720444884832075838) (lf 1720444884832075838))) (node (node (lf 44533509398541) (lf 783705503086903312) (lf 44533509398541) (lf 44533509398541)) (node (lf 31339772813337) (lf 8265105209906579554348) (lf 31339772813337) (lf 31339772813337)) (node (lf 15101305037) (lf 6493929531958414721038) (lf 15101305037) (lf 15101305037)) (lf 3457327)) (node (node (lf 10478164998020038557708) (lf 1008898685709058072) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 516151) (lf 882790748645785614) (lf 516151) (lf 516151)) (node (lf 16040911047) (lf 1153018271696814102) (lf 16040911047) (lf 16040911047)) (lf 3375473)) (node (node (lf 15637815465) (lf 94562832187420) (lf 15637815465) (lf 15637815465)) (node (lf 1053954476615417994) (lf 1044925283906158628) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 68727329415221) (lf 9076626843361478115376) (lf 68727329415221) (lf 68727329415221)) (lf 1134990677303123992)))) (node (node (node (node (lf 1204357) (lf 116561319460892) (lf 1204357) (lf 1204357)) (node (lf 130303739125925) (lf 918833285130780700) (lf 130303739125925) (lf 130303739125925)) (node (lf 8707800064226900869260) (lf 1130538757541249062) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16577880247) (lf 1153052358302613552) (lf 16577880247) (lf 16577880247))) (node (node (lf 7453250302387237781643) (lf 1144014369366499382) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 31339638579237) (lf 1008905283852566580) (lf 31339638579237) (lf 31339638579237)) (node (lf 14967038103) (lf 1062977065811017832) (lf 14967038103) (lf 14967038103)) (lf 3162371)) (node (node (lf 46732801122323) (lf 7527046280379342618640) (lf 46732801122323) (lf 46732801122323)) (node (lf 12953526441) (lf 7822338320538517733428) (lf 12953526441) (lf 12953526441)) (node (lf 1925351) (lf 1153051256509267982) (lf 1925351) (lf 1925351)) (lf 3195205)) (node (node (lf 417827) (lf 7084360455804573614104) (lf 417827) (lf 417827)) (node (lf 1153027620231151792) (lf 1130511268542185492) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 7315497005) (lf 1153049058022850582) (lf 7315497005) (lf 7315497005)) (lf 3539325))) (node (node (node (lf 4630618117) (lf 100066833752118) (lf 4630618117) (lf 4630618117)) (node (lf 25841409253391) (lf 954868679756480540) (lf 25841409253391) (lf 25841409253391)) (node (lf 5436448841) (lf 882806692436803640) (lf 5436448841) (lf 5436448841)) (node (lf 2105589) (lf 1153049060304551992) (lf 2105589) (lf 2105589))) (node (node (lf 918813498284261508) (lf 1135019269370642508) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 134702322458773) (lf 1008922876038611028) (lf 134702322458773) (lf 134702322458773)) (node (lf 761931) (lf 140754334629998) (lf 761931) (lf 761931)) (lf 3277079)) (node (node (lf 5838675991) (lf 918813493921644560) (lf 5838675991) (lf 5838675991)) (node (lf 2056383) (lf 9298167936022699835476) (lf 2056383) (lf 2056383)) (node (lf 7852564549) (lf 7674674278363839266836) (lf 7852564549) (lf 7852564549)) (lf 3539279)) (node (node (lf 6641602578041397330052) (lf 1008889885857742872) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1026937276964839618) (lf 1130504671606538262) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 8523735087) (lf 7674728330355460833316) (lf 8523735087) (lf 8523735087)) (lf 878307490117713936))) (node (node (node (lf 4764852231) (lf 918828892922937388) (lf 4764852231) (lf 4764852231)) (node (lf 26941189365777) (lf 1008922871206674460) (lf 26941189365777) (lf 26941189365777)) (node (lf 15034097868) (lf 936856485035114564) (lf 15034097868) (lf 15034097868)) (node (lf 14020088513050675216444) (lf 1153051260133146692) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 783705509597364358) (lf 6641512492847125954576) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 93696104730988573316399126) (lf 7896026213243641315372) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 9224371956932425629850) (lf 8707754992490189996044) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3309861)) (node (node (lf 31337759301653) (lf 954846689523630104) (lf 31337759301653) (lf 31337759301653)) (node (lf 8389107757) (lf 1062934733606715404) (lf 8389107757) (lf 8389107757)) (node (lf 7986815079) (lf 8707908119275567382548) (lf 7986815079) (lf 7986815079)) (lf 3318163)) (node (node (lf 8486322021408760414342) (lf 100066832859164) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 57729259987013) (lf 747687708499165220) (lf 57729259987013) (lf 57729259987013)) (node (lf 7449747505) (lf 1153018272770555942) (lf 7449747505) (lf 7449747505)) (lf 819744752580083736))) (node (node (node (lf 11342651527) (lf 1008901984982138926) (lf 11342651527) (lf 11342651527)) (node (lf 106114751766697) (lf 1008900885806055468) (lf 106114751766697) (lf 106114751766697)) (node (lf 12544200348022960848916) (lf 1062958374113345606) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 9445881521099734106334) (lf 9003056057440805912656) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 11879456911) (lf 79169669267472) (lf 11879456911) (lf 11879456911)) (node (lf 1405158271937331224) (lf 7084369475098456277038) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 15101321431) (lf 6494001589552452780046) (lf 15101321431) (lf 15101321431)) (lf 3244337)) (node (node (lf 237585) (lf 6715389545532692463640) (lf 237585) (lf 237585)) (node (lf 1040447) (lf 936833944174329870) (lf 1040447) (lf 1040447)) (node (lf 15503777959) (lf 8781478923887937257494) (lf 15503777959) (lf 15503777959)) (lf 3195253)) (node (node (lf 3154485291) (lf 1008900880973791260) (lf 3154485291) (lf 3154485291)) (node (lf 44535388872717) (lf 1130537657895387172) (lf 44535388872717) (lf 44535388872717)) (node (lf 16443662517) (lf 8560172052492199690288) (lf 16443662517) (lf 16443662517)) (lf 13087604764)))) (node (node (node (node (lf 1204359) (lf 123158389325852) (lf 1204359) (lf 1204359)) (node (lf 130304812884133) (lf 1135006070465789980) (lf 130304812884133) (lf 130304812884133)) (node (lf 5436432399) (lf 891809493645049904) (lf 5436432399) (lf 5436432399)) (node (lf 16577781975) (lf 8560172056890246201400) (lf 16577781975) (lf 16577781975))) (node (node (lf 42333143965709) (lf 1008911880586788928) (lf 42333143965709) (lf 42333143965709)) (node (lf 64324987412501) (lf 963870387090407478) (lf 64324987412501) (lf 64324987412501)) (node (lf 135804116066455) (lf 1099005862830047336) (lf 135804116066455) (lf 135804116066455)) (lf 3285391)) (node (node (lf 46732801187861) (lf 783705504831881232) (lf 46732801187861) (lf 46732801187861)) (node (lf 499763) (lf 9298122883533751631926) (lf 499763) (lf 499763)) (node (lf 1990891) (lf 7305586274501646270484) (lf 1990891) (lf 1990891)) (lf 3293511)) (node (node (lf 1466531) (lf 8264952076524132401176) (lf 1466531) (lf 1466531)) (node (lf 581699) (lf 1130517865612050452) (lf 581699) (lf 581699)) (node (lf 130307900154029) (lf 1153012775078117412) (lf 130307900154029) (lf 130307900154029)) (lf 3441023))) (node (node (node (lf 1155205) (lf 123156577935456) (lf 1155205) (lf 1155205)) (node (lf 97318524477583) (lf 1144019866924613660) (lf 97318524477583) (lf 97318524477583)) (node (lf 6510223433) (lf 1130517868027969592) (lf 6510223433) (lf 6510223433)) (node (lf 2105529) (lf 7674737355146901635140) (lf 2105529) (lf 2105529))) (node (node (lf 918828891648401540) (lf 1135024762163740739) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 9002839869819446395028) (lf 1135030262674980960) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1827037) (lf 6493893502061884063756) (lf 1827037) (lf 1827037)) (lf 3522845)) (node (node (lf 100615582834835) (lf 8265096187314162008080) (lf 100615582834835) (lf 100615582834835)) (node (lf 1400987) (lf 698136016963354636) (lf 1400987) (lf 1400987)) (node (lf 16443580645) (lf 7674728321559367811092) (lf 16443580645) (lf 16443580645)) (lf 3473749)) (node (node (lf 8412526040113556504708) (lf 9298077831044803428376) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1630279) (lf 1130512368188047382) (lf 1630279) (lf 1630279)) (node (lf 140203773485231) (lf 8560226089090658467876) (lf 140203773485231) (lf 140203773485231)) (lf 1008885487811190800))) (node (node (node (lf 1171591) (lf 1008900880973979692) (lf 1171591) (lf 1171591)) (node (lf 3288719377) (lf 1135024762163740700) (lf 3288719377) (lf 3288719377)) (node (lf 123159329734800) (lf 1062957274601717828) (lf 123159329734800) (lf 123159329734800)) (node (lf 9445872513900345131228) (lf 8781587036667273412678) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 1187857) (lf 7526956208386795044880) (lf 1187857) (lf 1187857)) (node (lf 7010591510958326464662) (lf 918828887084433452) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 8389402717) (lf 8781587004781436207116) (lf 8389402717) (lf 8389402717)) (lf 3309863)) (node (node (lf 1253527) (lf 1143997876691763224) (lf 1253527) (lf 1253527)) (node (lf 16980123837) (lf 140754333827084) (lf 16980123837) (lf 16980123837)) (node (lf 7986798663) (lf 1153055654958497812) (lf 7986798663) (lf 7986798663)) (lf 3514795)) (node (node (lf 11879653543) (lf 117659019165724) (lf 11879653543) (lf 11879653543)) (node (lf 12101532530700077023300) (lf 1130504672546062372) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 7047094321) (lf 8707755006783841157158) (lf 7047094321) (lf 7047094321)) (lf 878307490654584856))) (node (node (node (lf 11342651537) (lf 1144009973803499566) (lf 11342651537) (lf 11342651537)) (node (lf 797232803100295312) (lf 95668786495534) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 16443416773) (lf 1130537660177088582) (lf 16443416773) (lf 16443416773)) (node (lf 9408965512754617893054) (lf 1153051260938453072) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 14026940557) (lf 1008885487810871312) (lf 14026940557) (lf 14026940557)) (node (lf 106115288719529) (lf 9298167915131978907694) (lf 106115288719529) (lf 106115288719529)) (node (lf 193520556802128) (lf 1153018271159943182) (lf 193520556802128) (lf 193520556802128)) (lf 3178809)) (node (node (lf 532505) (lf 8264916047727113371672) (lf 532505) (lf 532505)) (node (lf 12819292335) (lf 1062934733740933134) (lf 12819292335) (lf 12819292335)) (node (lf 7047258185) (lf 8707745990788493377558) (lf 7047258185) (lf 7047258185)) (lf 3252619)) (node (node (lf 15772000427) (lf 819750793317302300) (lf 15772000427) (lf 15772000427)) (node (lf 100344827885064449117683724) (lf 1130504672680280102) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 16980549813) (lf 8560181059691454447664) (lf 16980549813) (lf 16980549813)) (lf 95668450738204)))) (node (node (node (node (lf 1335435) (lf 139648916504604) (lf 1335435) (lf 1335435)) (node (lf 8707655931444491223180) (lf 918834384642424860) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 5033746447) (lf 1044931880975925296) (lf 5033746447) (lf 5033746447)) (node (lf 17249001717) (lf 8560181064089500958776) (lf 17249001717) (lf 17249001717))) (node (node (lf 81000833945388945089052676) (lf 1144019866924638272) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 64325255864341) (lf 954868685393788992) (lf 64325255864341) (lf 64325255864341)) (node (lf 1843415) (lf 140754334580840) (lf 1843415) (lf 1843415)) (lf 3482023)) (node (node (lf 810731505810817156) (lf 9297942718657935556624) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 1564861) (lf 8265105220901695832128) (lf 1564861) (lf 1564861)) (node (lf 1990819) (lf 8781325800401094754324) (lf 1990819) (lf 1990819)) (lf 3375437)) (node (node (lf 10773348927598900822020) (lf 9297978751853001097240) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1630403) (lf 1098963531162615828) (lf 1630403) (lf 1630403)) (node (lf 139104127393965) (lf 7674638258362913259556) (lf 139104127393965) (lf 139104127393965)) (lf 89619861569552))) (node (node (node (lf 10000375941) (lf 783720904101576748) (lf 10000375941) (lf 10000375941)) (node (lf 7010555477762724118670) (lf 138546787188764) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 663569) (lf 1130534360702631992) (lf 663569) (lf 663569)) (node (lf 1040507) (lf 8707800059272789360708) (lf 1040507) (lf 1040507))) (node (node (lf 3154255887) (lf 1144037461594194016) (lf 3154255887) (lf 3154255887)) (node (lf 65424767508531) (lf 7084360466799689891884) (lf 65424767508531) (lf 65424767508531)) (node (lf 1827019) (lf 7674584201973245181964) (lf 1827019) (lf 1827019)) (lf 3473695)) (node (node (lf 118209782145171) (lf 92369177509912) (lf 118209782145171) (lf 118209782145171)) (node (lf 1548349) (lf 747682759690207244) (lf 1548349) (lf 1548349)) (node (lf 15906676933) (lf 8560181044298291658772) (lf 15906676933) (lf 15906676933)) (lf 3473751)) (node (node (lf 10847144912192639614982) (lf 8265105198911463276568) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 5839052807) (lf 1130531059885998102) (lf 5839052807) (lf 5839052807)) (node (lf 131407344877742) (lf 9076734923155465437220) (lf 131407344877742) (lf 131407344877742)) (lf 83567380234264))) (node (node (node (lf 10134610055) (lf 1144008874291871788) (lf 10134610055) (lf 10134610055)) (node (lf 4362477585) (lf 1144052852273938460) (lf 4362477585) (lf 4362477585)) (node (lf 14430134419) (lf 1130537660042870852) (lf 14430134419) (lf 14430134419)) (node (lf 9335178535360133824700) (lf 8707908146763358076998) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 5435957263) (lf 9297843639466133225488) (lf 5435957263) (lf 5435957263)) (node (lf 9076653869361651826838) (lf 9298077842039919706156) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 6241820701) (lf 8781713105571002810380) (lf 6241820701) (lf 6241820701)) (lf 3457325)) (node (node (lf 1515673) (lf 819747501359153176) (lf 1515673) (lf 1515673)) (node (lf 1564735) (lf 1130494775464869902) (lf 1564735) (lf 1564735)) (node (lf 16577798375) (lf 9076536757075279380502) (lf 16577798375) (lf 16577798375)) (lf 3178857)) (node (node (lf 11879653541) (lf 783720896249823260) (lf 11879653541) (lf 11879653541)) (node (lf 614411) (lf 1130512369127571492) (lf 614411) (lf 614411)) (node (lf 16577896691) (lf 8707908129171172032550) (lf 16577896691) (lf 16577896691)) (lf 963859940656201752))) (node (node (node (lf 92369178378372) (lf 1008905279020490804) (lf 92369178378372) (lf 92369178378372)) (node (lf 3557187603) (lf 1008901985317683246) (lf 3557187603) (lf 3557187603)) (node (lf 9003002017000365523092) (lf 1130531063778312272) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 17249067233) (lf 1153052362060709992) (lf 17249067233) (lf 17249067233))) (node (node (lf 1543675923) (lf 783718703803252752) (lf 1543675923) (lf 1543675923)) (node (lf 12416639129) (lf 7822239241346715402292) (lf 12416639129) (lf 12416639129)) (node (lf 1153045214564942032) (lf 8707754993589701623822) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3391803)) (node (node (lf 794689) (lf 6715398552731947221016) (lf 794689) (lf 794689)) (node (lf 4362543153) (lf 140754333843470) (lf 4362543153) (lf 4362543153)) (node (lf 128108541542568) (lf 8707754997987748134934) (lf 128108541542568) (lf 128108541542568)) (lf 3187075)) (node (node (lf 24741897609229) (lf 954858784151683100) (lf 24741897609229) (lf 24741897609229)) (node (lf 130305886871749) (lf 936839992360697894) (lf 130305886871749) (lf 130305886871749)) (node (lf 9298262528114529304756) (lf 8707800048277673082928) (lf 9298262528114529304756) (lf 9298262528114529304756)) (lf 100060054863900))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 112163272884252) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 90673421238059478307651620) (lf 819754091852234780) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 130305886822541) (lf 1071947981182058534) (lf 130305886822541) (lf 130305886822541)) (node (lf 13798732086116386390070) (lf 8781713125362212110384) (lf 13798732086116386390070) (lf 13798732086116386390070))) (node (node (lf 9597722763) (lf 1008906378532118582) (lf 9597722763) (lf 9597722763)) (node (lf 12282388627) (lf 98967321378868) (lf 12282388627) (lf 12282388627)) (node (lf 1540295949585891350) (lf 1130537660848177232) (lf 1540295949585891350) (lf 1540295949585891350)) (lf 141304224555201)) (node (node (lf 7748434236364146507923) (lf 6641602564839673528336) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12416622761) (lf 8265006135112823734324) (lf 12416622761) (lf 12416622761)) (node (lf 1990885) (lf 8707908115977032499214) (lf 1990885) (lf 1990885)) (lf 3375425)) (node (node (lf 303139) (lf 9297942723055982067736) (lf 303139) (lf 303139)) (node (lf 869299194305118384) (lf 792718756500865044) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1941613) (lf 9076734915458884042774) (lf 1941613) (lf 1941613)) (lf 3441021))) (node (node (node (lf 1089541) (lf 95668787241006) (lf 1089541) (lf 1089541)) (node (lf 26941189316623) (lf 1144014369366392860) (lf 26941189316623) (lf 26941189316623)) (node (lf 1504262754050588686) (lf 1098975076504469552) (lf 1504262754050588686) (lf 1504262754050588686)) (node (lf 2023657) (lf 8781587028970692018232) (lf 2023657) (lf 2023657))) (node (node (lf 95117487743109) (lf 139646433034307) (lf 95117487743109) (lf 95117487743109)) (node (lf 103916265447589) (lf 1008918477992099916) (lf 103916265447589) (lf 103916265447589)) (node (lf 1745049) (lf 140754334613612) (lf 1745049) (lf 1745049)) (lf 3244301)) (node (node (lf 954862087250813060) (lf 8264952072126085890064) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 1564851) (lf 1144037459110920264) (lf 1564851) (lf 1564851)) (node (lf 7047258181) (lf 1153018271562596372) (lf 7047258181) (lf 7047258181)) (lf 3408207)) (node (node (lf 125906229469349) (lf 8265006119719660945432) (lf 125906229469349) (lf 125906229469349)) (node (lf 97926681079912863791333380) (lf 1130494776001740822) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1135037413527748780) (lf 7674674287159932289060) (lf 1135037413527748780) (lf 1135037413527748780)) (lf 783715955024183312))) (node (node (node (lf 13221798021) (lf 878307491996762156) (lf 13221798021) (lf 13221798021)) (node (lf 8781505959233624260750) (lf 1135019264605519900) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 5436416017) (lf 140754334187576) (lf 5436416017) (lf 5436416017)) (node (lf 2072701) (lf 9003056050843736145988) (lf 2072701) (lf 2072701))) (node (node (lf 96216999387271) (lf 756688309945827344) (lf 96216999387271) (lf 96216999387271)) (node (lf 30239992635415) (lf 9297969755648862617644) (lf 30239992635415) (lf 30239992635415)) (node (lf 1728667) (lf 1153022669072302092) (lf 1728667) (lf 1728667)) (lf 3195173)) (node (node (lf 963870386017198214) (lf 864774695634042904) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 4094074909) (lf 936833944040112140) (lf 4094074909) (lf 4094074909)) (node (lf 9003074085041038983332) (lf 8781587009179482718228) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3473755)) (node (node (lf 127005875364007) (lf 94569274638364) (lf 127005875364007) (lf 127005875364007)) (node (lf 1035945575395639430) (lf 1130538756467507222) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7449976881) (lf 1153051257985663012) (lf 7449976881) (lf 7449976881)) (lf 878296495538143256))) (node (node (node (lf 13356032135) (lf 95668450951214) (lf 13356032135) (lf 13356032135)) (node (lf 106114751783081) (lf 918828893258481708) (lf 106114751783081) (lf 106114751783081)) (node (lf 51132995510293) (lf 1130517868967493702) (lf 51132995510293) (lf 51132995510293)) (node (lf 14093884496544902529086) (lf 1153052359779008582) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 5436219409) (lf 810727101253779472) (lf 5436219409) (lf 5436219409)) (node (lf 35737953542169) (lf 9298167914032467279916) (lf 35737953542169) (lf 35737953542169)) (node (lf 16980386013) (lf 6493992582353198022670) (lf 16980386013) (lf 16980386013)) (lf 3506479)) (node (node (lf 188431) (lf 1134999475275661336) (lf 188431) (lf 188431)) (node (lf 8523341879) (lf 1130511268139532302) (lf 8523341879) (lf 8523341879)) (node (lf 16040911015) (lf 7231952421693516349462) (lf 16040911015) (lf 16040911015)) (lf 3408241)) (node (node (lf 15637881001) (lf 918828887084204060) (lf 15637881001) (lf 15637881001)) (node (lf 1679437) (lf 1130531060825522212) (lf 1679437) (lf 1679437)) (node (lf 68727329169461) (lf 1153022671488221232) (lf 68727329169461) (lf 68727329169461)) (lf 1144003925751349272)))) (node (node (node (node (lf 1335429) (lf 117653516083228) (lf 1335429) (lf 1335429)) (node (lf 97318390243469) (lf 954862082686615580) (lf 97318390243469) (lf 97318390243469)) (node (lf 8707854109071898132620) (lf 140754334040102) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 17114783975) (lf 1153055656837546032) (lf 17114783975) (lf 17114783975))) (node (node (lf 1155085) (lf 105557948653632) (lf 1155085) (lf 1155085)) (node (lf 64325255864371) (lf 100066833006646) (lf 64325255864371) (lf 64325255864371)) (node (lf 16577650887) (lf 1130533264412213352) (lf 16577650887) (lf 16577650887)) (lf 3187075)) (node (node (lf 29139004497941) (lf 8264916043329066860560) (lf 29139004497941) (lf 29139004497941)) (node (lf 12953526425) (lf 7896161325630509187124) (lf 12953526425) (lf 12953526425)) (node (lf 1990887) (lf 1153052356020912142) (lf 1990887) (lf 1990887)) (lf 3293509)) (node (node (lf 1351843) (lf 810731500642664472) (lf 1351843) (lf 1351843)) (node (lf 1153027620231119024) (lf 891797948303196180) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 68726792233005) (lf 1153051257046138902) (lf 68726792233005) (lf 68726792233005)) (lf 3359103))) (node (node (node (lf 2483200005) (lf 107215269986368) (lf 2483200005) (lf 2483200005)) (node (lf 61026049777679) (lf 963875879145439260) (lf 61026049777679) (lf 61026049777679)) (node (lf 6510223437) (lf 1130511270958104632) (lf 6510223437) (lf 6510223437)) (node (lf 2007273) (lf 8781713129760258621496) (lf 2007273) (lf 2007273))) (node (node (lf 7527046280383705464964) (lf 963886879429279828) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 6936804533563976614036) (lf 1008923975550238806) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 680011) (lf 1130538762775740532) (lf 680011) (lf 680011)) (lf 3326231)) (node (node (lf 47832447000599) (lf 1008885487811231760) (lf 47832447000599) (lf 47832447000599)) (node (lf 1466539) (lf 9371954912317672259668) (lf 1466539) (lf 1466539)) (node (lf 7852564517) (lf 8707691946493453205524) (lf 7852564517) (lf 7852564517)) (lf 3375445)) (node (node (lf 8412526040113757855906) (lf 7822338305145354944536) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 954875284410613892) (lf 882790749182656534) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 909359) (lf 8707745998485074772004) (lf 909359) (lf 909359)) (lf 107212047974416))) (node (node (node (lf 2617434119) (lf 918841537910636588) (lf 2617434119) (lf 2617434119)) (node (lf 3288719405) (lf 1135023662652096540) (lf 3288719405) (lf 3288719405)) (node (lf 14027423888) (lf 1130517868833275972) (lf 14027423888) (lf 14027423888)) (node (lf 14020088513050138345532) (lf 1153052359644790852) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 95667176464522) (lf 6715299469142098378768) (lf 95667176464522) (lf 95667176464522)) (node (lf 101717107859607) (lf 8264961094718503436332) (lf 101717107859607) (lf 101717107859607)) (node (lf 1810525) (lf 1153030365653811212) (lf 1810525) (lf 1810525)) (lf 3162407)) (node (node (lf 3825410071) (lf 963853888912588824) (lf 3825410071) (lf 3825410071)) (node (lf 8389107741) (lf 1071941932861472780) (lf 8389107741) (lf 8389107741)) (node (lf 7047274567) (lf 1153049057888632852) (lf 7047274567) (lf 7047274567)) (lf 3375457)) (node (node (lf 8486322024707295297670) (lf 105564391079964) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 57729796874311) (lf 1130494776941264932) (lf 57729796874311) (lf 57729796874311)) (node (lf 7315726417) (lf 8707691956389057855526) (lf 7315726417) (lf 7315726417)) (lf 819738699561877528))) (node (node (node (lf 10268844165) (lf 1008901980485607470) (lf 10268844165) (lf 10268844165)) (node (lf 97318390276241) (lf 1135001675372658732) (lf 97318390276241) (lf 97318390276241)) (node (lf 12544308438262509879316) (lf 1130533262130511942) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 9445881521099734106302) (lf 1153049061915164752) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 14026940559) (lf 918813493921284112) (lf 14026940559) (lf 14026940559)) (node (lf 1405158271937314840) (lf 7896026214343152943150) (lf 1405158271937314840) (lf 1405158271937314840)) (node (lf 17114603743) (lf 6789194530728616263694) (lf 17114603743) (lf 17114603743)) (lf 3424565)) (node (node (lf 532509) (lf 7084324427007554584600) (lf 532509) (lf 532509)) (node (lf 12953575607) (lf 1130517865209397262) (lf 12953575607) (lf 12953575607)) (node (lf 9076870068535266164902) (lf 7305793441184017317910) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3277173)) (node (node (lf 7181000715) (lf 1135001672419213340) (lf 7181000715) (lf 7181000715)) (node (lf 59928820162573) (lf 1130538757407031332) (lf 59928820162573) (lf 59928820162573)) (node (lf 139104664576181) (lf 8707746005082144538672) (lf 139104664576181) (lf 139104664576181)) (lf 94568939094044)))) (node (node (node (node (lf 1335431) (lf 138549404860444) (lf 1335431) (lf 1335431)) (node (lf 130303739076749) (lf 1144013269854748700) (lf 130303739076749) (lf 130303739076749)) (node (lf 7449747527) (lf 1130512369932877872) (lf 7449747527) (lf 7449747527)) (node (lf 16577781943) (lf 8707746009480191049784) (lf 16577781943) (lf 16577781943))) (node (node (lf 42334217707533) (lf 1008911876090257472) (lf 42334217707533) (lf 42334217707533)) (node (lf 33538930286613) (lf 1008906383364194358) (lf 33538930286613) (lf 33538930286613)) (node (lf 9076798001593970114710) (lf 1130537662458789992) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3293443)) (node (node (lf 99516071190675) (lf 7527055287578597376016) (lf 99516071190675) (lf 99516071190675)) (node (lf 516139) (lf 1008911876090298432) (lf 516139) (lf 516139)) (node (lf 1925315) (lf 7674521155976508391444) (lf 1925315) (lf 1925315)) (lf 3375433)) (node (node (lf 1351717) (lf 9297969744653746339864) (lf 1351717) (lf 1351717)) (node (lf 614467) (lf 1044920335634071572) (lf 614467) (lf 614467)) (node (lf 139104127590605) (lf 6789194542823244169252) (lf 139104127590605) (lf 139104127590605)) (lf 3473791))) (node (node (node (lf 1220741) (lf 123158389915744) (lf 1220741) (lf 1220741)) (node (lf 131403519221927) (lf 112155286896668) (lf 131403519221927) (lf 131403519221927)) (node (lf 663625) (lf 1130531062167699512) (lf 663625) (lf 663625)) (node (lf 1908921) (lf 8781541999571487998020) (lf 1908921) (lf 1908921))) (node (node (lf 1171471) (lf 1144031961552699459) (lf 1171471) (lf 1171471)) (node (lf 9002857884217955877012) (lf 1144037461929738336) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1810635) (lf 7674485122781442850828) (lf 1810635) (lf 1810635)) (lf 3359007)) (node (node (lf 118207768879251) (lf 8265105194513416765456) (lf 118207768879251) (lf 118207768879251)) (node (lf 2056363) (lf 698139315498287116) (lf 2056363) (lf 2056363)) (node (lf 15638241477) (lf 8560172037099036901396) (lf 15638241477) (lf 15638241477)) (lf 3359063)) (node (node (lf 1368103) (lf 9371864807339775852568) (lf 1368103) (lf 1368103)) (node (lf 5839069255) (lf 936833944711200790) (lf 5839069255) (lf 5839069255)) (node (lf 140203773452463) (lf 8707800041680603316260) (lf 140203773452463) (lf 140203773452463)) (lf 1008913528579162128))) (node (node (node (lf 1237127) (lf 1008913530458210348) (lf 1237127) (lf 1237127)) (node (lf 35737416605713) (lf 1144031961552699420) (lf 35737416605713) (lf 35737416605713)) (node (lf 1728595) (lf 1071964473856475204) (lf 1728595) (lf 1728595)) (node (lf 9445872513900345131196) (lf 9002947965552190685254) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 1140973581) (lf 7822104113566684741648) (lf 1140973581) (lf 1140973581)) (node (lf 9076653869361651925158) (lf 1008900880974020652) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6510321693) (lf 1153035863212032012) (lf 6510321693) (lf 6510321693)) (lf 3326247)) (node (node (lf 12416393367) (lf 774711505085366296) (lf 12416393367) (lf 12416393367)) (node (lf 12685058221) (lf 1130485979371716622) (lf 12685058221) (lf 12685058221)) (node (lf 7986798631) (lf 6493992586751244533782) (lf 7986798631) (lf 7986798631)) (lf 3195235)) (node (node (lf 128104984289447) (lf 123156577386524) (lf 128104984289447) (lf 128104984289447)) (node (lf 1477237857281687620) (lf 882795697320525860) (lf 1477237857281687620) (lf 1477237857281687620)) (node (lf 1657385143260282928) (lf 8707800042780114944038) (lf 1657385143260282928) (lf 1657385143260282928)) (lf 918841536568459288))) (node (node (node (lf 756688309946728580) (lf 819754099167117364) (lf 756688309946728580) (lf 756688309946728580)) (node (lf 864788446912512144) (lf 918829992770109486) (lf 864788446912512144) (lf 864788446912512144)) (node (lf 14295802005) (lf 1130538759688732742) (lf 14295802005) (lf 14295802005)) (node (lf 17249067261) (lf 1153052360450097232) (lf 17249067261) (lf 17249067261))) (node (node (lf 14027202705) (lf 1134986279256293392) (lf 14027202705) (lf 14027202705)) (node (lf 106115288719513) (lf 9371954891426951331886) (lf 106115288719513) (lf 106115288719513)) (node (lf 15101321425) (lf 8707691943194918322190) (lf 15101321425) (lf 15101321425)) (lf 3211577)) (node (node (lf 794649) (lf 9297933715856727310360) (lf 794649) (lf 794649)) (node (lf 17114325175) (lf 1071941932995690510) (lf 17114325175) (lf 17114325175)) (node (lf 1621353597059760200) (lf 1153029266813255702) (lf 1621353597059760200) (lf 1621353597059760200)) (lf 3277175)) (node (node (lf 11745452171) (lf 864786790262095900) (lf 11745452171) (lf 11745452171)) (node (lf 100344827939109294114947084) (lf 882796796832153638) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16443547829) (lf 8707755012281399296048) (lf 16443547829) (lf 16443547829)) (lf 107214061027356)))) (node (node (node (node (lf 1597579) (lf 139646432993308) (lf 1597579) (lf 1597579)) (node (lf 8707709976289488486540) (lf 954863182198259740) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 7449698319) (lf 1130531061630828592) (lf 7449698319) (lf 7449698319)) (node (lf 2023669) (lf 8707755016679445807160) (lf 2023669) (lf 2023669))) (node (node (lf 81000834017446539126980612) (lf 112163272884296) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 64324987297813) (lf 1008911880922333248) (lf 64324987297813) (lf 64324987297813)) (node (lf 15101255833) (lf 1071986464089030764) (lf 15101255833) (lf 15101255833)) (lf 3514795)) (node (node (lf 954846693886673028) (lf 9371729694952907980816) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 1548467) (lf 9298167925027583557696) (lf 1548467) (lf 1548467)) (node (lf 8929278100447367282850) (lf 9002686729286012026900) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3391821)) (node (node (lf 88255274414894044026257412) (lf 864774696171208728) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1663171) (lf 1130537656821645332) (lf 1663171) (lf 1663171)) (node (lf 1135037413930598604) (lf 8560081973902582349860) (lf 1135037413930598604) (lf 1135037413930598604)) (lf 79169333723152))) (node (node (node (lf 11074117765) (lf 878297596391964716) (lf 11074117765) (lf 11074117765)) (node (lf 8781505959783715651750) (lf 139646433034268) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 5436448841) (lf 1130537659237564472) (lf 5436448841) (lf 5436448841)) (node (lf 2072827) (lf 9002947964452679057476) (lf 2072827) (lf 2072827))) (node (node (lf 122891) (lf 1144037459110920259) (lf 122891) (lf 122891)) (node (lf 65425170178103) (lf 7527082324569524437036) (lf 65425170178103) (lf 65425170178103)) (node (lf 2056415) (lf 8707601870102859120652) (lf 2056415) (lf 2056415)) (lf 3490079)) (node (node (lf 819738705199775878) (lf 774702701744455704) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 4362575925) (lf 792718755963994124) (lf 4362575925) (lf 4362575925)) (node (lf 15906676901) (lf 8707754996888236507156) (lf 15906676901) (lf 15906676901)) (lf 3490135)) (node (node (lf 100617059377319) (lf 9298122867041077215256) (lf 100617059377319) (lf 100617059377319)) (node (lf 98531217821732469624815622) (lf 1062934734277804054) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 139654017663150) (lf 1153035864822644772) (lf 139654017663150) (lf 139654017663150)) (lf 107212584484888))) (node (node (node (lf 11208351879) (lf 810743601377476654) (lf 11208351879) (lf 11208351879)) (node (lf 11215908654132681342992) (lf 783720904437121068) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 8929188018558074372242) (lf 1130538759554515012) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 2089087) (lf 9003056051943247773766) (lf 2089087) (lf 2089087))) (node (node (lf 44533509398543) (lf 9371630615761105649680) (lf 44533509398543) (lf 44533509398543)) (node (lf 9076653868811560468630) (lf 9371864818334892130348) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 8389369933) (lf 1153051256375050252) (lf 8389369933) (lf 8389369933)) (lf 3506477)) (node (node (lf 1269907) (lf 864783497632940056) (lf 1269907) (lf 1269907)) (node (lf 532543) (lf 792718756098211854) (lf 532543) (lf 532543)) (node (lf 15638257863) (lf 6494001593950499291158) (lf 15638257863) (lf 15638257863)) (lf 3211625)) (node (node (lf 12416524453) (lf 810742494416699420) (lf 12416524453) (lf 12416524453)) (node (lf 15772262603) (lf 936838892849070116) (lf 15772262603) (lf 15772262603)) (node (lf 16577880275) (lf 8781713119864653971494) (lf 16577880275) (lf 16577880275)) (lf 1008889885857701912))) (node (node (node (lf 92369178460294) (lf 1135006073083625524) (lf 92369178460294) (lf 92369178460294)) (node (lf 7717953587) (lf 1135002774884286510) (lf 7717953587) (lf 7717953587)) (node (lf 1761367) (lf 1062963871671484496) (lf 1761367) (lf 1761367)) (node (lf 17249067201) (lf 1153052362329145452) (lf 17249067201) (lf 17249067201))) (node (node (lf 10134659219) (lf 819747500822282256) (lf 10134659219) (lf 10134659219)) (node (lf 106115288703145) (lf 7896026217641687826484) (lf 106115288703145) (lf 106115288703145)) (node (lf 942181) (lf 1153030365788028942) (lf 942181) (lf 942181)) (lf 3473723)) (node (node (lf 6509797401) (lf 7084333434206809341976) (lf 6509797401) (lf 6509797401)) (node (lf 11806208975238779568176) (lf 1130485979774369812) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1925227) (lf 1153030366324899862) (lf 1925227) (lf 1925227)) (lf 3219847)) (node (node (lf 26941055082509) (lf 963865983540641820) (lf 26941055082509) (lf 26941055082509)) (node (lf 121510062301381) (lf 1130517866820010022) (lf 121510062301381) (lf 121510062301381)) (node (lf 2023543) (lf 8781587024572645507120) (lf 2023543) (lf 2023543)) (lf 105564055535644))))) (node (node (node (node (node (lf 1106053) (lf 116559171977244) (lf 1106053) (lf 1106053)) (node (lf 90673421238059478307651596) (lf 864790088797028380) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 8707854109071898132676) (lf 1130534359494672422) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 13798700558169410289718) (lf 1153051258790969392) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 13624270987) (lf 1135007172595253302) (lf 13624270987) (lf 13624270987)) (node (lf 16308953267) (lf 954862088324022324) (lf 16308953267) (lf 16308953267)) (node (lf 16577650899) (lf 1130538760359821392) (lf 16577650899) (lf 16577650899)) (lf 17248821441)) (node (node (lf 1220629) (lf 7084324422609508073488) (lf 1220629) (lf 1220629)) (node (lf 12416622745) (lf 1135006070465953844) (lf 12416622745) (lf 12416622745)) (node (lf 1876163) (lf 1153049057485979662) (lf 1876163) (lf 1876163)) (lf 3408193)) (node (node (lf 319523) (lf 9371729699350954491928) (lf 319523) (lf 319523)) (node (lf 9445602264933595545776) (lf 1130504671472320532) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 8389501005) (lf 1153035863883120662) (lf 8389501005) (lf 8389501005)) (lf 3473789))) (node (node (node (lf 1409392645) (lf 107214062026798) (lf 1409392645) (lf 1409392645)) (node (lf 61026184060967) (lf 105557948629020) (lf 61026184060967) (lf 61026184060967)) (node (lf 1504262754050555918) (lf 140749300785200) (lf 1504262754050555918) (lf 1504262754050555918)) (node (lf 2023609) (lf 1153035866164822072) (lf 2023609) (lf 2023609))) (node (node (lf 112711552868493) (lf 963882481382768716) (lf 112711552868493) (lf 112711552868493)) (node (lf 101716973625493) (lf 1135019267558703180) (lf 101716973625493) (lf 101716973625493)) (node (lf 1843353) (lf 1130538762373087342) (lf 1843353) (lf 1843353)) (lf 3260685)) (node (node (lf 1237015) (lf 8264961079325340647440) (lf 1237015) (lf 1237015)) (node (lf 1564843) (lf 9372081008709192351820) (lf 1564843) (lf 1564843)) (node (lf 7047258149) (lf 7231952420594004721684) (lf 7047258149) (lf 7047258149)) (lf 3457359)) (node (node (lf 99517413499013) (lf 9298023787849274884120) (lf 99517413499013) (lf 99517413499013)) (node (lf 97926681115941660810297348) (lf 792718756635082774) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1957999) (lf 8707691955289546227748) (lf 1957999) (lf 1957999)) (lf 878297594512916496))) (node (node (node (lf 1105927) (lf 94568939323436) (lf 1105927) (lf 1105927)) (node (lf 1450033) (lf 1144026463994478620) (lf 1450033) (lf 1450033)) (node (lf 6510223377) (lf 891820488761327684) (lf 6510223377) (lf 6510223377)) (node (lf 14020088513050675347548) (lf 1153049061109858372) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 783705509597364358) (lf 6346364587667236257808) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 65424633159703) (lf 9371756731943835041836) (lf 65424633159703) (lf 65424633159703)) (node (lf 2056395) (lf 8707745985290935238668) (lf 2056395) (lf 2056395)) (lf 3227941)) (node (node (lf 1253401) (lf 83567715778584) (lf 1253401) (lf 1253401)) (node (lf 8389107765) (lf 1044920335097200652) (lf 8389107765) (lf 8389107765)) (node (lf 1892455) (lf 9076734914359372414996) (lf 1892455) (lf 1892455)) (lf 3490139)) (node (node (lf 6715398561535624495238) (lf 95668786282524) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1035945575395639430) (lf 140747555692566) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7449944145) (lf 6789194543922755797030) (lf 7449944145) (lf 7449944145)) (lf 783715955561054232))) (node (node (node (lf 10268844167) (lf 107214061240366) (lf 10268844167) (lf 10268844167)) (node (lf 97318524493969) (lf 954857690277511212) (lf 97318524493969) (lf 97318524493969)) (node (lf 64327135043605) (lf 1044943975603830854) (lf 64327135043605) (lf 64327135043605)) (node (lf 141304358953199) (lf 8707908152260916215888) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 9731956877) (lf 819734300642738192) (lf 9731956877) (lf 9731956877)) (node (lf 1405158271937331252) (lf 9371954890327439704108) (lf 1405158271937331252) (lf 1405158271937331252)) (node (lf 16980353237) (lf 7674584203072756809742) (lf 16980353237) (lf 16980353237)) (lf 3522863)) (node (node (lf 157234323701774) (lf 1144006674530418712) (lf 157234323701774) (lf 157234323701774)) (node (lf 516143) (lf 891797947900542990) (lf 516143) (lf 516143)) (node (lf 16577781959) (lf 7305739397988488773654) (lf 16577781959) (lf 16577781959)) (lf 3457393)) (node (node (lf 8560118009301034123428) (lf 954857684640038940) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 42336231399437) (lf 1062939682415673380) (lf 42336231399437) (lf 42336231399437)) (node (lf 13724904574675183108148) (lf 7305793455477668479024) (lf 13724904574675183108148) (lf 13724904574675183108148)) (lf 1143997876692082712)))) (node (node (node (node (lf 1597573) (lf 123156241842204) (lf 1597573) (lf 1597573)) (node (lf 130304007577765) (lf 963869282075574300) (lf 130304007577765) (lf 130304007577765)) (node (lf 8707854107422429315212) (lf 882802294390292528) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 17114783959) (lf 7305793459875714990136) (lf 17114783959) (lf 17114783959))) (node (node (lf 24740152582155) (lf 107215269199936) (lf 24740152582155) (lf 24740152582155)) (node (lf 29140480991253) (lf 918834390816620598) (lf 29140480991253) (lf 29140480991253)) (node (lf 14430036119) (lf 1071984265065775208) (lf 14430036119) (lf 14430036119)) (lf 3195139)) (node (node (lf 46731190542357) (lf 6715398548333900709904) (lf 46731190542357) (lf 46731190542357)) (node (lf 7084382990303170461848) (lf 9298167918430513791028) (lf 7084382990303170461848) (lf 7084382990303170461848)) (node (lf 1892547) (lf 6789077440436839301140) (lf 1892547) (lf 1892547)) (lf 3162439)) (node (node (lf 1368227) (lf 7527082313574408159256) (lf 1368227) (lf 1368227)) (node (lf 1153027620096901296) (lf 1130512368053829652) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 139104127639757) (lf 1153052356557783062) (lf 139104127639757) (lf 139104127639757)) (lf 3383707))) (node (node (node (lf 4630683653) (lf 11275624520) (lf 4630683653) (lf 4630683653)) (node (lf 91276186993368266130636814) (lf 1008911876090232860) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 663629) (lf 1130512370469748792) (lf 663629) (lf 663629)) (node (lf 2007225) (lf 1153051259327840312) (lf 2007225) (lf 2007225))) (node (node (lf 918828891648401546) (lf 1008922875703066708) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 9002857885867424759972) (lf 1135024765116842070) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1007691) (lf 140754334679156) (lf 1007691) (lf 1007691)) (lf 3473693)) (node (node (lf 5838921751) (lf 1143993478645612560) (lf 5838921751) (lf 5838921751)) (node (lf 1466523) (lf 9372081019704308629600) (lf 1466523) (lf 1466523)) (node (lf 6778560549) (lf 8781478922788425629716) (lf 6778560549) (lf 6778560549)) (lf 3391829)) (node (node (lf 8412490009117514285188) (lf 7896125281440327368728) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1026932878448541828) (lf 1130511268676403222) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 8523735147) (lf 7674737337554715590692) (lf 8523735147) (lf 8523735147)) (lf 963877532305375248))) (node (node (node (lf 4764917767) (lf 963864889196724268) (lf 4764917767) (lf 4764917767)) (node (lf 35737416622097) (lf 1144030862041055260) (lf 35737416622097) (lf 35737416622097)) (node (lf 123159329734800) (lf 1044942876092203076) (lf 123159329734800) (lf 123159329734800)) (node (lf 114852565098911132447113276) (lf 8560226107782356140102) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 95667176464518) (lf 7084234350616960499728) (lf 95667176464518) (lf 95667176464518)) (node (lf 105015642742935) (lf 7527136367765052981292) (lf 105015642742935) (lf 105015642742935)) (node (lf 6510321749) (lf 8560226075896518934540) (lf 6510321749) (lf 6510321749)) (lf 3211559)) (node (node (lf 3825410069) (lf 1008889885857382424) (lf 3825410069) (lf 3825410069)) (node (lf 12953559221) (lf 1098963530625744908) (lf 12953559221) (lf 12953559221)) (node (lf 7047274535) (lf 1153051256911921172) (lf 7047274535) (lf 7047274535)) (lf 3408225)) (node (node (lf 11342766245) (lf 11274879004) (lf 11342766245) (lf 11342766245)) (node (lf 57729796874309) (lf 792723704772952100) (lf 57729796874309) (lf 57729796874309)) (node (lf 7315726385) (lf 8707745999584586399782) (lf 7315726385) (lf 7315726385)) (lf 864780748853870616))) (node (node (node (lf 11342585989) (lf 1008913530592428078) (lf 11342585989) (lf 11342585989)) (node (lf 106114751766673) (lf 819750800967778350) (lf 106114751766673) (lf 106114751766673)) (node (lf 102762974726246480931749908) (lf 1071965573368102982) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 9445881521099733975230) (lf 8781713142954398154832) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 114910844559503) (lf 954842291477118992) (lf 114910844559503) (lf 114910844559503)) (node (lf 106115288719541) (lf 8265006131814288850990) (lf 106115288719541) (lf 106115288719541)) (node (lf 17114587351) (lf 7674638246268285353998) (lf 17114587351) (lf 17114587351)) (lf 3359031)) (node (node (lf 794653) (lf 7527046284777389129752) (lf 794653) (lf 794653)) (node (lf 12953575599) (lf 1044920335231418382) (lf 12953575599) (lf 12953575599)) (node (lf 1908841) (lf 7674728322658879438870) (lf 1908841) (lf 1908841)) (lf 3342709)) (node (node (lf 11745468587) (lf 1144008871808172060) (lf 11745468587) (lf 11745468587)) (node (lf 59928551661581) (lf 140754334023716) (lf 59928551661581) (lf 59928551661581)) (node (lf 16980549861) (lf 1153029268558086192) (lf 16980549861) (lf 16980549861)) (lf 94562496643100)))) (node (node (node (node (lf 1597575) (lf 138546787147804) (lf 1597575) (lf 1597575)) (node (lf 6936768500368374268044) (lf 864791188308672540) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 5436399631) (lf 936845489918836784) (lf 5436399631) (lf 5436399631)) (node (lf 16577650871) (lf 9076680890955053170744) (lf 16577650871) (lf 16577650871))) (node (node (lf 42334217805837) (lf 1008913531800387648) (lf 42334217805837) (lf 42334217805837)) (node (lf 31339638464533) (lf 105564391145536) (lf 31339638464533) (lf 31339638464533)) (node (lf 15101255893) (lf 1130538761970434152) (lf 15101255893) (lf 15101255893)) (lf 3416479)) (node (node (lf 99516071190661) (lf 7822203192758487072784) (lf 99516071190661) (lf 99516071190661)) (node (lf 417835) (lf 8265060184905422045248) (lf 417835) (lf 417835)) (node (lf 1925283) (lf 8559964871516177481748) (lf 1925283) (lf 1925283)) (lf 3408201)) (node (node (lf 55528894341157) (lf 7084369463003828371480) (lf 55528894341157) (lf 55528894341157)) (node (lf 680003) (lf 1130531059751780372) (lf 680003) (lf 680003)) (node (lf 139104127590573) (lf 7231916400593078714404) (lf 139104127590573) (lf 139104127590573)) (lf 3506559))) (node (node (node (lf 1351813) (lf 138549740724348) (lf 1351813) (lf 1351813)) (node (lf 131403519221903) (lf 116553870278684) (lf 131403519221903) (lf 131403519221903)) (node (lf 5436416017) (lf 1062950677531951160) (lf 5436416017) (lf 5436416017)) (node (lf 1153056760913526968) (lf 9002902928456405270596) (lf 1153056760913526968) (lf 1153056760913526968))) (node (node (lf 3154255887) (lf 1135030262339436640) (lf 3154255887) (lf 3154255887)) (node (lf 9002857885867424645268) (lf 8264925065921484406828) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 2056413) (lf 6493992581253686394892) (lf 2056413) (lf 2056413)) (lf 3408159)) (node (node (lf 100615582834823) (lf 9298167898639304491024) (lf 100615582834823) (lf 100615582834823)) (node (lf 2056347) (lf 698140415009931276) (lf 2056347) (lf 2056347)) (node (lf 15638241445) (lf 8707745989688981749780) (lf 15638241445) (lf 15638241445)) (lf 3408215)) (node (node (lf 10847144912193109418018) (lf 7896161310237346398232) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 4899528711) (lf 1130517865746268182) (lf 4899528711) (lf 4899528711)) (node (lf 139654017663206) (lf 8781587017975575740452) (lf 139654017663206) (lf 139654017663206)) (lf 1144003925214478352))) (node (node (node (lf 1368199) (lf 1135001675037114412) (lf 1368199) (lf 1368199)) (node (lf 4362477613) (lf 1135030259721961500) (lf 4362477613) (lf 4362477613)) (node (lf 5839167571) (lf 1130534361507938372) (lf 5839167571) (lf 5839167571)) (node (lf 9445872513900345000124) (lf 9076734941847163109446) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 26939175854093) (lf 7895891089861657165840) (lf 26939175854093) (lf 26939175854093)) (node (lf 9076653869361651925142) (lf 7822338316140471222316) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6241820749) (lf 8707908114877520871436) (lf 6241820749) (lf 6241820749)) (lf 3375405)) (node (node (lf 12416393365) (lf 783718704340123672) (lf 12416393365) (lf 12416393365)) (node (lf 16980091061) (lf 738675560569667598) (lf 16980091061) (lf 16980091061)) (node (lf 6912794663) (lf 6789140491931134230550) (lf 6912794663) (lf 6912794663)) (lf 3309923)) (node (node (lf 12416524455) (lf 138549740404764) (lf 12416524455) (lf 12416524455)) (node (lf 630859) (lf 1130511269615927332) (lf 630859) (lf 630859)) (node (lf 1657384043480219696) (lf 8781587019075087368230) (lf 1657384043480219696) (lf 1657384043480219696)) (lf 954852741401444376))) (node (node (node (lf 83572548485252) (lf 954862087988478004) (lf 83572548485252) (lf 83572548485252)) (node (lf 1466419) (lf 954858789789138990) (lf 1466419) (lf 1466419)) (node (lf 16443416725) (lf 140754334302278) (lf 16443416725) (lf 16443416725)) (node (lf 141304359002337) (lf 1153055658985029712) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 936845489248256140) (lf 1143993478645252112) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 12953526455) (lf 7084369478396991160372) (lf 12953526455) (lf 12953526455)) (node (lf 15101305041) (lf 8707745986390446866446) (lf 15101305041) (lf 15101305041)) (lf 3277113)) (node (node (lf 532497) (lf 9371720692151699734552) (lf 532497) (lf 532497)) (node (lf 17114325167) (lf 1130534357884059662) (lf 17114325167) (lf 17114325167)) (node (lf 15638257833) (lf 7674737329858134196246) (lf 15638257833) (lf 15638257833)) (lf 3342711)) (node (node (lf 1417261) (lf 95662343831580) (lf 1417261) (lf 1417261)) (node (lf 100344827939109294114897932) (lf 1130511269750145062) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16443416757) (lf 1153030368069730352) (lf 16443416757) (lf 16443416757)) (lf 98966985670684)))) (node (node (node (node (lf 1335443) (lf 139651063988252) (lf 1335443) (lf 1335443)) (node (lf 8707709974640019669132) (lf 963870381587218460) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 7449665551) (lf 1062946279485440048) (lf 7449665551) (lf 7449665551)) (node (lf 16577896633) (lf 1153030368606601272) (lf 16577896633) (lf 16577896633))) (node (node (lf 95117487743115) (lf 116559171977288) (lf 95117487743115) (lf 95117487743115)) (node (lf 93089501971846011145191444) (lf 117659019165768) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 1761433) (lf 1130534364192292972) (lf 1761433) (lf 1761433)) (lf 3547567)) (node (node (lf 954862087250813074) (lf 6715425569931664982032) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 1548459) (lf 9371954901322555981888) (lf 1548459) (lf 1548459)) (node (lf 1876069) (lf 1153003977911222292) (lf 1876069) (lf 1876069)) (lf 3457357)) (node (node (lf 99517413531813) (lf 7527136356769936703512) (lf 99517413531813) (lf 99517413531813)) (node (lf 1728707) (lf 1130538756333289492) (lf 1728707) (lf 1728707)) (node (lf 1135037413930598572) (lf 8707655926492527198244) (lf 1135037413930598572) (lf 1135037413930598572)) (lf 107212047613968))) (node (node (node (lf 13221601413) (lf 810742501865848876) (lf 13221601413) (lf 13221601413)) (node (lf 8781442908838841073806) (lf 954875276826345500) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 6510223437) (lf 1130538758749208632) (lf 6510223437) (lf 6510223437)) (node (lf 2089211) (lf 9076734940747651481668) (lf 2089211) (lf 2089211))) (node (node (lf 122887) (lf 1144052854756982908) (lf 122887) (lf 122887)) (node (lf 31339772698647) (lf 7822230229749414133804) (lf 31339772698647) (lf 31339772698647)) (node (lf 1826971) (lf 7674638245168773726220) (lf 1826971) (lf 1826971)) (lf 3522847)) (node (node (lf 963853893275631750) (lf 783709901133414424) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 4362575917) (lf 882790748511567884) (lf 4362575917) (lf 4362575917)) (node (lf 16443547845) (lf 1153030366190682132) (lf 16443547845) (lf 16443547845)) (lf 3359067)) (node (node (lf 96218610196615) (lf 9298167903037351002136) (lf 96218610196615) (lf 96218610196615)) (node (lf 126458200121538) (lf 1130534358420930582) (lf 126458200121538) (lf 126458200121538)) (node (lf 139654017630382) (lf 8707908128071660404772) (lf 139654017630382) (lf 139654017630382)) (lf 92369916723224))) (node (node (node (lf 13355835527) (lf 819750800632234030) (lf 13355835527) (lf 13355835527)) (node (lf 97318524526761) (lf 819749701456150572) (lf 97318524526761) (lf 97318524526761)) (node (lf 1744981) (lf 140750642962500) (lf 1744981) (lf 1744981)) (node (lf 1720444884832141422) (lf 1153049061244076102) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 3288473613) (lf 92368640638992) (lf 3288473613) (lf 3288473613)) (node (lf 1515577) (lf 8265096202707324796972) (lf 1515577) (lf 1515577)) (node (lf 6241755165) (lf 1153052355886694412) (lf 6241755165) (lf 6241755165)) (lf 3359023)) (node (node (lf 1269899) (lf 92369177870360) (lf 1269899) (lf 1269899)) (node (lf 8523358271) (lf 1130500273023090702) (lf 8523358271) (lf 8523358271)) (node (lf 15638257831) (lf 6789194535126662774806) (lf 15638257831) (lf 15638257831)) (lf 3260777)) (node (node (lf 15637749925) (lf 819749693805658140) (lf 15637749925) (lf 15637749925)) (node (lf 13758980235) (lf 936838890701586468) (lf 13758980235) (lf 13758980235)) (node (lf 9224480056519836713138) (lf 1153051258119880742) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 1008913529116033048))) (node (node (node (lf 92369178460292) (lf 1135006070465912884) (lf 92369178460292) (lf 92369178460292)) (node (lf 12282405043) (lf 1144009974139043886) (lf 12282405043) (lf 12282405043)) (node (lf 65426780905495) (lf 1130533262801600592) (lf 65426780905495) (lf 65426780905495)) (lf 141304358772929)) (node (node (lf 14161191059) (lf 864783497096069136) (lf 14161191059) (lf 14161191059)) (node (lf 106115288703129) (lf 9297978767246163886132) (lf 106115288703129) (lf 106115288703129)) (node (lf 106994141370981130044981282) (lf 8707800029585975410702) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3506491)) (node (node (lf 6509797393) (lf 7822203197156533583896) (lf 6509797393) (lf 6509797393)) (node (lf 141300197744817) (lf 738675560972320788) (lf 141300197744817) (lf 141300197744817)) (node (lf 16040960235) (lf 8560226081394077073430) (lf 16040960235) (lf 16040960235)) (lf 3375485)) (node (node (lf 59926672416805) (lf 1008901980485435420) (lf 59926672416805) (lf 59926672416805)) (node (lf 130306155323589) (lf 1044926383417786406) (lf 130306155323589) (lf 130306155323589)) (node (lf 69826975260759) (lf 1153035865627951152) (lf 69826975260759) (lf 69826975260759)) (lf 105557613084700))))))
set_option maxRecDepth 524288 in
private def p23512 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1c0c3b74f9180a23e427c0c4751f011be63c786f9063114ae2958f1d1b553dfe0c38f7e9f5f14c47c64fad8a563e0a289c5130b751c4623f82c30e213eae2338a869f530afc7c24fa782b200d403b4ec7831e3b1a7d2c15100f526366918da51b720acc14d898c9f47052469143b187320ec27d0c14f1a453e467c2855505723e446dd4f9f8a0616ea7cecda51b360dec4ce8e83128e16940b08d229f370dbc1c28f99863e08ea7cbc2bf03753e4e1cc8f928a5711d423b852b1b5515560c38554878b15741e24f958a1e14440114f6f87260b1c2a98f851ede1c4a7c9c03f080a0eba7c8c491028514ae2958db89f1f182428e4f2d8e061dda0e5c18f039515562aa8f2c9f1b15fc2d04f8b8afe16ea7c3c37b05d53e061cc8f869b673e046d94f899b6e107c6734f8780860ec27c2c1870aae06ea7c1c45f08ea0e9c6d54f818c6236f27bfc22503713df611180d09ef705946734f7982b6078403e4f77846e03327bac5d90c0d3dce15f829b1e023d727b8c007002e14fc23983b0855311dc15481209edf1d2c3694f6d8976101a245c48b0912132a7b5c6331b793da611381b89e370e6c78d4f6780ca3b6a388c5530e2204c27b2c14d1b493d8e29f84731e391b9e1cc86e69eb30b1c7ae47119eb21c422a9c55308fe0ef27b0c15305b7015403d42d985b20c9416d4f3f8066039c79f4f03830a3c0a7aec1871eb93d7e005800702793d762a7804d03750efe1cd83be9eb7061c07d814b057e06ec09886d11eb31d843554f5783ca01f21e1c05f07850ade307861102810ace15b831d05653b1e0328ec69eab12341df4145896e12cc1ba866e8283051400981408cdb184433645a581fa046a2d1c5a50a06168a7a9c323063619dc33846db8f0e1da436d4f518a9a15d27a7c1eb04613d362d486978876096434b478184621e043c186e09e9702546684f4986e60b4a7a3c51b00453d1607e813e9e87140428185b89e7b1c743c187249d2f08c431d8e96997f025452146d99e7a1b620ccc1850052080c0cc4cb581fa0482072c0e5197e32d406f8cee9e8302140634f3f810a02b26fecdfb1bfa17046fc4f1986323c643bf4f3d8f061e420e6c18f0ad2073279dc30b00fd3cde0bc8f368f331e64380c3190e121c0279cc7930de31de43784f3782e23cd60b5894e8cd319a41b785b89e6705dc0b8816b128932fe06c80d5197d32ce0af80aa81cb036c07080e519653cc633385b69e5f06440f880229e5b0b040dd4f2b86de0e12794c2230b751db636487610ed93c9e13f83389e4b054c77d4f23831e159428e477383ae159402b81c88dd71dcc3754f218b7a1d6a78fcc3d052e2e72398c7790e613a5631c8e949e3b0e6478dc0390761177628e86410bba132a78cc78f0df13c5e1a086489e2b134c3234f1387220e92546c2c115193c460c281989e1f289c0b989468c9318e43244f0d82da233a785c23b0b75191e31c86469e13235c09788cc9e0f0e4429283cf07493c1635286c69e070a5c293802d03353c061748eff8d9a1dec37940b381fa0472057c0af001202ca77ec3710c7e182433e866e8cb30d2c2c6864c87ef13b432c43f387e612ac1fb46b989ba161c74a46598c7e19fc2edc3710ce10e3e34c86b8871b13a432c41258c7a195c32c85db0a72147208fc11f0016049203fc38f06360e3203ec07f000e01f277dc05500f93be602183ac9def006400980c88d230014348868e8d2716041f143c780c60f1a346ce8d0e99124e1308eae878f0e6c2498567078d0f161cd83c48cdb0dd433644fd8de61bdc34686930ee21d7c30384fd0ae90a1e14383389deb1b1437a4ef3803204fa778c77b0eb519ce31f86729ddf1d8437b4eed87363b9a775c399031a01140114b7596ee2dd42654ee98a8601141d7470d8e961c32362c77d0d893b9e24783c09dcb157477043c5891e0f12045c15f01153b8e1cd83c09dc30e6c1e14edf8ad608f276dc39b1db5108e2118e998d361aea393ce990e4d3b762bf85b69db715ac1e14ed9831e073276bc0fd02793b561cd83c69da70e6c768c56b078d1a963b986a49d9f0d4c1c547238f1e1c8a766c4e308113b2e31e86589d931df43854ec78ad6072a39ac78f0e691a6e34d87269d8b1e0c36c473d8ea61cf234cc6990e713b0e386874b0d953b06274840e9d7f0d44753466d8c7e19b275ec15f01913aee2bf859e9d5b0994756478d8f1a175275cc6ed0ef21e1275bc1ef04793ad628685130b6d3ace28085030b6d1e363c6878f0ec51d9e74f85890f0e175434d87669d3f0d2474f4eb19d1a1dfa757c35107093ab618483849d570bfc7404ea98322064c19c4ea783de0872752c63d06b2166c32d4e9b8c723a6a751c19f06aa085a750c39d073e132a749c4570909175e74985d69d3f13842c4864c9d3b09fc743c1ef06aa0ce2350ce910e0d1a5e31c834b0b1217543b187650d421a5c39187811d0d3a6e270864a8dcf14fc1d845bf8d8616f63bd86cc819f16f428585be819b033400880ce8d3f1a7c37346638c76198a74bce970cc53a663b487949d2f1e54371c7690dc51b7e3c786de9d2b17543268e938eca3a463c187808d6b1e3c35a4e8f8f2e1af63a986bc9d1b1e3c3c64e8b863a0b52744c78d0f2a1a8434d877f0e4e3a1e3268e8589561092741c2fd1d030d3c1c2469d8d3a1ac273fc3dd080d) (q (ReplayFast.packedGroup 6 0x2f8415c82d1059e04ec0de8dbb1f3a034427e814f010e0b9c691848b051211c4090410b843636bc154804f1b660f2c6d5810b08ea02ca065c21b1b5e000c0288d9103a6366c154804f00aa36cc03b8039006a00cc6d583cb1f9d0006154804f0282086c6d780030096339c06580e7197601bc0288d9103a6366c0eb8da5009e0aa41bd8001072636cc15c82cf057a0edc7ce8f51029e1d743af8d230efa1d8407e870b0dee3e0c35643b7843636bc1db80028197086c6d7800300a2364402782a90096339c02a80770012002c06581bd0285042e69182a9043636940a7810a8553054c027422183a603ac03c421b8736013c02a8ee6811f01547a2404f811e015c6ac821b009e3b6c6d7421b811e015c76d80028263086c18f8220811f35646c8808f009a000c02c81310552366c6d985c90afa36da154c1e11f623e8a098c04d0006147c6dd82c702b636cc2a78f5d0daa1b4438187610eee1aac1e0813101f203ec691803505523dd46dc43c180b20e6c23e83c08c0303ac7bc408f9ab236446d28db3009a000c28f82d91eca023c0ac8d231ee63efa047cd911b4a0afc6d98f5d0d9e1df4347804d000601640c3856f12b61f340f3860119ce03ac7d38077119a348c0048025006603ec65d8005011e031c12f896a8c03013400180590c02154c6db4601857e36cc026800312b60164116897b1b7a099c3158fa71b723dcc69145af803202a22bec0590aa7158c770451f87363d52232c57f0b3906ee2a681bb1de23d420f6c53b1f25000e7b5800281030dcc74e4003810236bc6d98da500060f2c6d58fa103da3692001c0031b4a02046d784651f41000e04081471b6636bc6c8805700060f2c6d5803900f6075c6d28fa103db051c01c847501661b3203ac6b106321d4c37f40039b2218047b58da51a4600d402b8081028e36bc03a8d230a3e015c04081471b6636bc2a683931ea21d6c3bd870f077a11f400181ed1b75000e6d98daf0a9a0e4c28f8f510eb61dec38783bd08fa1d7c3b086f70ee21d743be870b0eaa02040a385531ab2015c07e81430572147c01a837b05ce0a2409084771f5a36e400185d909fe18142be85af0cba36dc2b285b683db07b4366c14d1ab107b607e81ec8d5b0b9c14481208c033dac040814f1b490af66d985230a4a36e47b18daa8377061c1c986cd0e1e06ec1de82b908fa050a0f6c2d1028502060408daf1f9a36cc2a681ed079636ac23a8f631b723c7429d86011b2205643568d59006a0afc7cb86cd0ef61bcc17482891b7a048431080f9057a36ea356c035016518066da8159006a36cc02b807b03a6173c6cd452b87be10320f6c1ed1b223f34232c51f02b236cc2a685750eb61dec3668f971ab2015407e8f9083db3dac02b8159006a119403acd9b03a601d407581ec88cb36942328d590a3e36cc2a683930aea1d6c3bd870f0aa63ef2232c057006a11946cd81d31ec1119628f8db30a9a11942ba451f9b66147c292852a88cb36cc07e81590a9a0e4c3ad875f0ef61d8438786f7077a11f40a182b91f0d0aee2ec847f058e0aea231c0eb01910e9e01c8f6081033dac04043a58ac215fc28e40819b4a348c6d98daf0a9a02041e58dab1ec636e408581531ab203ec7e182bd8bb20b0c23f82bb8262181c79686ac8217348c6d28db31b5e0f2c6d58f631b720a6c15980390ade042c6c88f7312b235640f3805500ee03c465d81611281042e7e18db31b5e0f2c6d5803900ae01ec0e98d9b1b4a3d8c6dc85230bb20dec17686f50efa173c3b58db50bce14ec22f8f1c810336946918db31b5e15345ef80811ab2054c3888dab0a4a042c6c882951ea200bc1c9875d0eb61df43bd870b0e1e0e941d383bd08ca118c1eb84b10e72121214ac5551e4215d2085cd23010235640a987111b5636946d7810b12bd07b6673818f1f12107c0e485651b6d042e0178db30a4a15341c98bdf03a6366c7bd8dbb0aea1d743ad875f0efa1dec3b087550e161a3c38786f7074a0e9c1de84d707ae118c25887470ea61bfc1bd82eb05da0aec15e8601052a042c18c8189000a07b427f47119ec62632040cda51a4636bc07d87111b763f146c8805701022a5c6d785691f8d1c461c987109f8f063c7e34a979b4a36cc6cd837b1fa62a5c6dd4fd38a9a0b0c23f84fd05d52a5e6d28d9b06f62a5c7e8c62100fd02066d780811a4636947e28d9103a636946cd837b131a2674315807e9f8b36cc7b78f731f8a36ea7bdc02f1b6614942a683930aea1d743be870b074e119c7e240819a4603ec6d28db31b5e0e4c0398f7b03a636440c38f971ee61b3c6dc81650efa3d8c673868f1b5600bc002808101913dee0398db30ade366c0f38fcf1ef601cc7a082391b6e17246d94fcf9a4632ec0b080df11d53f367b58da49eab159c7aa472f8f061cba769c0631da53f2e1c883a69da30e6c7684fc9830e06ea768c0651da13e5e0c3854f1f2d3f1e0e48f89846608d47c44fc58c3a36e27decfbd1b753da60c38f689f8736ec3108dbc8e731ce43bc87429f83153c7bf4fbf9b7218ac6de4fbd8ad236cc2e785c91b6a36f46db8f318afe3cc27ddc5350af53ec60ab8fb08eb31b5427f87030eb10f1603183c49eb701347ad4eff9dfe0baa7dcc5590af53ede0f1857a9f6b00e429a8f1d094a01ea7d9c1591f6300d403d4f818a6a3e023b7c6d50bce) (ReplayFast.packedGroup 6 0x28d603f86831f7a0d441c2832506d616ac33187911d222c840b78b230b56198c3c88e91147628d426985870c9a3c541a385e1139e3edc5044b2382de0d441c2832711d628ec05384d317ba1614326834714123a8c4e74b21925a2c8c7df8b21014e28e45ee834d09c216143264fbf89ba161c326834d14713ef60b5817914713ede0cf82ae9f630c344a34f5586a209847aa4fad964605bc51d4fa987ae109208cc11905613e8e02e80229f4316ac3c64f97894e251a7c8c30d00fd251e7c88f9704de2346468816b128d3e5e7c88f97135726ac0b789469f2f3e447cb47098e12198a7cec05301a13e5e343807f0616257a7c9c7890dea13ca7c8c14702d205d47c28f9113393be60ee8ef89f2328e4137868700fe0c2c4e74f898182059a7c3c67d07153e160b4817111d51e363c686628ed315843b44f0f86da0bdc1c2499d9e1e05b40b4899c962b05bc0b68b149f07162437b86db0409263631d860304f226327bdc36d05ee0e227bac3531ead3c062b383be8e4f1c9c2104423825e0ed421181669d733c0421242a19d720a827afcf5f1ec13dbe331872708493dae1b8867f07153da6758864a9ecb17cc1d743f3812e0fca7aec5f1075d3d5e1348f5586de0e2a7a9c36f04811abe301866087e70e8c79d86af07e51a3e22b868f07e13cee1a184d7012e044c0b14f2d86123ca6138807e9e4309c43438f3a9e0f3acc7dc4f019d32059a77dc69f0e551abe36a86ae9df300dc03d473d8e7a1e5a778c6ef0f113bb62a081ac9d030edc26542ef86da0bbc7404ee986d6059c33081270bfa0b5a773c1bd0475018e0318ee29da70db417a83889d4b14bc6914e9f82a23d1274ec537006e06ba174cd9105320ba2237c72d08dd0c6611886e306313a6e1a1827906c207ac33586e1049a08c2745c4ed07c53a2602f85529b831bec15f8f008473017411c4dbd818223226ddc6f90dae081a289cf290371143628685129b7300f40d74dab8a8636aa6dbc061059a072a6dac737090136ce2938d229b5f132c07f82d09b5701141d84da9891e3b4a2efc4750bbd36962a180ca88f3010c23c40cb807e032a6cdc3f50d1f1b5434745518aa23da26c8c2990a5a066a542c29715090ba677a82e89ab715742bd4d598ad607226abc05700f5348e01481fd1e2133a601782970335339e27c84508ed700c41e5876b033532ee2808ee0826b04d40824be18a6e06ba3b5c6c50ed50bb614b8f031dea0bb25efc54303612f761a88385152f0c9c10e498d8f3219924adc543035d233602c8ee48f1f00e403c478385be0b6415f8a92882311dc090440b881612d4208423984721c4a3bec5e90a391dee17a83848ef309fc15647778ad207223bac10500451dce285859c8ee315647c5476b8eba3d423b4ceb50c311d9e272839e8ec314ec2ce475f809a3e5a3abc5230ae91c8601587208eab00e429a82a8897712ec27d46e78c6201fa348c1d300ae08d2013c0fb004e020c348447988f21b9a3a9c0591dc51d461ef808a8e972f645ed84ca8e93355c1638da88e8f0afc1608d5a8e8b002c3a047438a6215ea3a0c055027d1cfe0248fc08e73174c2e58dc08e533a2c1c3472187d63c1a38fc53b055111c62bc86250c5a11c428e46a781f21a4234ac5590af619ec75941838d0e01fa04dc08302c2009c04d81830d2a1a9a38ec05502a601da38cc417082a33a211ac2350e2715940e447118c62368a387c9a502da253a385c62900fd1c2631c8e888d7318e435c47038c721d9a14ac54f0529032e1cc80ca8443017411046ff8ab23eda37ec0511edd1bee0288fa88cb318e432c464f8c72193a0cec1850339066e0c2819a87530e441d443bd87260ef20dcc187037106de0c381b68ccb18ec33246618c76198232fc63b0cbd1bde31c8e9e8c9718e4325464d8c72193235fc7090d7d1ace38486b28ce31d4c33846f58ea61d42379c7530e511bbe3a987208cb71d2c32d46ed8e961c4a354c74b0d511b563b4871e8d9b1da438c46c18ef21bb2337c7830cdd19ae3c1866a8d631e0c38e468b8f1e1a2a356c78f0ddd1aae3b087748d2b1d8436040058ef6001227fc75709fd12c63a484b08d271d0c258468f8e8a12c2345c73f096119c63a384b08cdf1d0425843198dfa0c62335c6fb0631001634580048cb71a54002465782b63d5a32ac0511f090f0e1cd83c28a53063c3b941998a520662329c4ed1ea518161ce8692871b18f41c645df87323be2249c36f0925176e31f85da89fb018c776410582ba0412238c6410bbd117631f866a87c718fc33743c18c7e19c20e4c18f03910ede1ce83e2836706340d941b1831a06c20d6c18d035906be0c681ae838f063c0e343ad87320eb21d7c63d0cad0eae31e8654873f18f432942d1873e11720d5c18d03550b3e31e865a857b0d3474d42a987320eba10dc399075504ee1cc8ee8821713a475240cb88020eba027c32d064e0b52001c0230a1e0722000c0010552086c6d780030096339c02780551b663bec03d80e7007200d465d8dab1a4605841e589ce8003086c6d7800300a236440eb82a90096339c0278055019601bc073810b00023b5c65d821b1b5e000c0288d9103ae36941548d23029e05844a34001843636bc00180511b22075c065806f0216074c6cd8da50096339c1bd80e71976000423e804f055236cc2a6805517ba))) (q (ReplayFast.packedGroup 6 0xef460f8b3d108a2f3c427840f0732008c0c7851117e23b840cc8c130d86155c02885bd0372088c06880c116b9213e5e7820302ba057c42583ef181e0e6401185090551211659e8c1f06420ccc10e84c902ba12e40af818d1dd60f9c011840f181e0e6c1f78c13113a0f2c0ef8c1a8c1f2fd41128b628ba32cec5998b39044a07fc81543e782ba057c30743bd877a0c84199821d18be05740af83e703fe080459c818d004621142e88b44908b1b4c28a850f06660ca4785460f835e0634283802287cf0c84199821d077a183c25c84c9081e0f9c42548439d0605b442243e782ba0c8425c815f07ce008c28785150fe216dc2c388591d9619e433b8845030221521f3c3210972144428b87ed0b6e161c42b8ecb0cf219dc1f38842909705740af884b109a008a423cebd02ba057c41ec83d00461fc441180730f8b05a43e2483d8fda208403986ed82d21f0a375c84d01822d8c1f78b328c1f0c84199821d02be05741cc80230a2214241de8c5f099212e415483b1108e3b8420686eb0c1e2d041da8499109d1bae0af815d0732008c3f68eeb17961bac75e844902de2142375c15f02ba0e640118eeb065240945ab82252055183e0af815d0732008c28482a903321b1c375860e8da703b475e460f8fda145c2888333065216ec111823b1d7a034c224825d07cf060442843bd86420ccc10e8c5f02ba12fc194815f1696300c1de8023031a144428b8be703fa3b846358847076a0f9c42786cf0d8a36cc6918c8b0a5a32842db860f0c520f8a1f3c15f0aae01441f343bd86420ccc10e8c5f18062d2c2d3815f07320e6c6298c6b0056155c02883bd17ce07f42978f110da61b0a1dec507035e0ef40ef8c8a8da716f41f3cf7f03723df45b943bd98060e6c63580510aae0e64629802b16620ccc19483cb0a4a1b4c38686ed1f963c4c39083bd09ae0f9c22b866f0e4a109405a822504761fd404b883c8da701442ab815f0da61cfc0dc85d316e6088c63e902f81da031a62fc15d02be063c011850718be2d2c8178be7039e06ba817c1fd205b40b464581fd03b2208a816c39b18d60e6462983cb1091317e25c84c90732103c81781ff109a317c81684b909920e6420781ff109a317c190858720622d4262fc1ff07320c8425c83ef0b9e313c2c38c5f2063216431482cea05f141c1cc902f040221341f78bd5035e07442e78c4ea05f2ce40d781d1205b173c5a3502b82ba057c41e883b004540a60ff8b38a04f190c2c084caa04b06440c7823a8bf30e641ce84068bdb17b42fc851c9d2f07ac05d8e96a0471a6c39d4e9784960da474b4fb182de23a24a3c6391f6123464688946a0430934702c5ab1c093a3e1b58e8e89df0ddc121c60f09de0f8a11fc243064e08fa32cc4d11f26196280fc1bd05b13ec67d8864ca03b095c2c58f39885e3ce280dc4ed0cf60ddc1e04ffb89ca13b433b84fa846303042d88230925f0dc433f9004925b13947fd48d1925e2344496501986ce07ac05b8e978b563a5a80bc36f04e5405618690138d060e22756c36f1d59187e33f835309ca187c1d7501186961624807c36b017210ec384500d86a61a14769500b861a1a1c1c4500986a63b2a803c36b1d2d3fce1b586031fe540161a782ff0711400e0f580c1046136266c481651a093f4e7e987849fff16ac550c36b0cc5273e1b88679071124be49788d1139e1a0c33e8b2315423ffc4ce87911d223eb42c4864d0dee134c51c47098b521c22800c36f04d20e127ffc34b069228ea7fac58b1fe92b5629e81ae939f257c4e74aa195aa05bc4f149cf954205bc4e74ff5887e3fd2468c4a711a13ae61b385ad07ae030475c4ffd86ce07ac2d683d701823bee1188efb08493f7e1b78fde9fb70d2479d85e50d661e2c7ed4ffb8d0a3b2a7fcc4dd0c993fde0f58dba9feb09347d04ff3825e1994747ce8f02cd3fc637c86d704093f062c48f2986d63f024d5c3010711257e1858f2891a326ac34388d100fe0c2c4af4fef8a7a06b2468c8d104e2257a4d5c9ab02d205d451c4f858c220f8a468cf8511a1257e4af8169139d3fb635e86e482c70a3c0b14feb8dee3fa63bf8e8d1fcf0d944fb4667863e0c6c18e81bd047a199c16a4fe58dba1a740b14fe384ca0e2a7f0c3530d063d5a7efc2691d553f760f5824d040d3f6e2c684dd0c9d3f6626e86589faf1bd421c84f287eb0f5c1fa4fd58d023d9279cc35f1e713f063268fc10efd3f4e398846c9f9f070c7a4477b86da1dea740c4491d013e1e1378f868e7b0d1c2f2864a890b1cf42424fcd85e60e127e3c68300fd3f16075808a9f871dfc746899c962b13941ac84ed0cee0dd476583e30782164458a4fbf814a3efa4cec36b13ed24be4978947928e129c4ce4fc19d1a27da7dfc09f00453ef629d83b09f6319c43c44f398b521e32592c3590d0213941d746619e721982590c3d707e10a862f283470542192a58ac5610249289e746866293ef16a43314947962a289c0bd8a38925f0d444a3892f04de27dc1b8830d070927de49789f7128e2c84592830d04de060a7cbc2170a7a06c2591cb25164305bc51e461f86e213b41c4861f07c524be4a389f7094e24bc578c3710cfa2bc22ebc5d70c8d2bc61a88a35861a0e22497cb2502f224ba4fbcf971f6227dc137892d946a3ef44964a3582f205bc47549f7892628d4578816f13ed) (q (ReplayFast.packedGroup 6 0x29d638c890992163b8238cc4c9097200e42048719122a10ac489471980de29cc2158a74856b035c15a8c2b06520ccc15a823b09922b14190819d042e035c08484b90e32324c2048edf07d624240fe8ad299270ca4199823b0e3205740af80391216008c28b88650b762152484c41716ad1c660ae815f07923b7c01c890b0046145c2dd8855107607f438c42b5958a0c84199819d042e035c084804b1e0a213c7a382b511a20f34475c3c9189d11ce49588eb012e242215ac15d02be00e401188d106420cbc1e68fbd17c611cc23a81fd19262e5415a829d107d3d1e02583210666067410b8ec8909f0ccc194884e9e0b0ecc2e98b471d9232a2772c5d3168d2b161908333033a085c02584c909720e642838515158921a60fe8bd4833b035c084804b09920ccc0ae83290972057c0c68eeb006e10244858023107a067411d8c2b10d23e2c42a486990d20fac76fc41716c530ae20b8b32833b035c0af815d1dd6132425c8409031a00dc011883d0212012c0ce8b3f0fbf0f2446842a78fbe05a4409419d82be05740c6803700463bac29e8edf1d7a00dc0ce81dd03620a9c5c481610fd506761908329070a30ac1bd882d100201cc0b4819c9dbf0fac1e4889c907b0e6c19083291682311c1f5880502c205a40b68b8d0faa22440ab838481af05740af883d18c60e6c06b87c5831a00dc01140d78f8a2d140848ebd16d6035c76f483d968a042406f8ee500960574194815f0f8a063429e8eeb006e008c6258f0503621fac0b4816d0f823aac41647c5968a0424199815d0642057c10b800103fa3d1c41e46ed80e61bb401187c50fe11bb637687ec904705740af88211046008a7a3c03500de2e44798c16113893c2e10b85a09e0b077c56d8c789dcb3af476fcbfb168a0424199815d06420ca40af823b16d608943d387a5004600dc10b800103fa240a654cca916813b26298857f033306642cf4ca9882a2d3262fc41518a917a62f483ae909f08f44274c598a620c8425c857b0a1618b431883af0b393106568816f13c124461bd8c40920f2444128824d120d2446481825712210276782809c837316fc0dc4199864212e40cc4c278b6e19d47c24c25812e240a60dc3330652057c0688edf0785305e20f8b62981f17246374c0586f605844e64bf18ac23cc25cdc3e30b6d2d462bf8f22833b1ef40b687d28213067460d8109167a2d444684b598a1616825a8c039006a303c5c283cb079e304c0b08b5116ba03545ac807100da237a5accb4f02ca2e9a5a8c6d3182d2d3e0ae848f027d2cc62a585748ca3069c10b41098096194456b8c0f1216067460d88d10796042256dc3cb11a114660ae815f0a323d1a56bc53b0eaf0ffc15446518096067460d815f02ba194401185090a2e0c84199818d042e1d5c60b890b11a20f341d88c1309323b523abc4c909722b12328cc17033a306c59e804b099212e41cc839b0a0e1454607840918261c841e7854d1d921d742ce8c270ca21d5c61241998c5a0662562c4090b4121d61608874912705b4449490b82ba057c7ca484396ba107c61046eb883e2d72351cc13182e105c5ae41998c620eba084cee11825012e0cc804b021200e4607419d8c62309a084c04b167a307c0cc8109040600dc5e74109897213241d0840f00962cf460f83ef03320c84199821d13ca00d40b08b84809706641908333043a132425c8843169600e42078c53006e2cc4375804a8133038c1f5890a809731ac0258b730da631f41f583c915a5012e635803717ce14bc0c2803517320e44012808301ae012c0b088e1013201b435186a9127a0014365810903391bae2a98843193a3b9437548458106035c04e484386420ccc10e8199108a210a425c4f9071521164228201007200d44258b8901be0584470806f1389212e25c84c90072103c01a803704020fbc55f83ef097213242078321065e154c5698b8d07962e5431682b50c6a212a55fc16113c9211601c8037006a2cc42e78b47108a18a45a84845966a2ce459f832109720cbc2628b4f056a11ec4224abd89f2112a425c4b90992103c19084c5059e11ec4258abd13ca2b6c56b85e502262e6a425c3ef185631645c4829b0b0e2b122f5c5eb05612116233829d157d1ba636286e89087173c2e28c8f0c6232a22e8c15f205d0ef624682d683330c84199821d02ba057c0cc83bd031a3bac1f388450046174442182011809210e25c84c9081e0ccc1948b4b193a210c11e8c03044e21a404b87f490870744375c5c9191517461908333043a0ef40af815d031a008c28381b307ce0ca442187f0877b06641908333043a0574194815f077a1744598884b0dd608f40c7802316b22fc4602c5c516992fc61f78bf096b32cc45a5902d17cd1bae598815d02be40ac5ac86eb193a2f9c1138c03031e40b401146eba056057c068815d02be21540c7802307321baa5f8c3990b8a31525acd02b02be2d3411480d116652cc65989029169517461de819906420ccc10e84c902ba0ca425c815f081e0e64011818f047a213c42a902b166217445a54b3183fa08045f3485590aa08a41128c0490ab132425f84b9098a2d641138b74909f057c06843bd83320c84199821d0992057419484b902be307c59e8c21179e213c101840f0732008c0c7823d17e240ac11680d116b906661908333043a13240ae84b902be) (ReplayFast.packedGroup 6 0x3b40378b5712163b8435283cb17c63b2420f8be88ba305740af85d100de1bb22e8c15d02be1e8447087a3004605a403888c6856b042406f83e50096026409c80e317aa1c34369802906660ca45b188450d521b2c6d98c4f03b208ec5fa8225056914a6018852f108e3a921f3c0990212234429485d116661c6406c83e68e33026446885290ba22ccc025813901c601bc4858f8b1dc22d3420f8b408a53012c04c813901c60ccc1948719048208f460d85288e33012c04c813901c60ccc19486d30aa608ec294c1d904710f9e02580990272038c08483210652174459983e7045208945a68b3b0a5211ce1c2890687cf05740af87a711c61e940b4802300e2232211ccb3f168e0f2c5a0419d8096067404c813901c601bc226419d82ba057c0ce85070a12008a0cec04b013204e4071833302ba0c840af819d0046145411c81df1e1508e60af815d033a008c28a804b0b42057c0ae819d00460e6c485804b013204e4071810906660c841948217039e08e42398c4707ce08f462a85d1182d08e6199832904720e6c6338333065208f464785d1083e2dba239c39b06660ca4239823d0ba2215443383cb181d11ce48583e786660ca411cc6d304763e2a0cec04b06660c840c685171e1504e629d80390ead038e071809902120ccc1908139031a085c410870d033a07f4369818f16760ca48128b33044a20920cec511031a3b840ce882e8273038c04c810909920ccc19084bf0972131409c8037006a085c1f3870d04722ce45bf80df02c2237c076806d16ae23440b283cb17462d3c3a5423982720c841998037042e0f9c01a8109047207f459a423986420ccc09c8037042e038c0848239167e11cc03e88d107962d042a98c1b02a62ccc0b28b3688e7038c04c810906660ca4076806d166623441e58b410aa62d3c5a68241166e08a40a4895687cf27140b4816b12aa01b447c423983fa3cc209cc15f02ba04e4011419d87962f6209cc50706521fac09c81b100f63aac0b6882c82730e6c071810906660c8410b88230e1a0f9c35240e38272038c5a3810906660c840c6800d042e2f8c0fe8822827306740718b4701321b4c5b7804b06660574194815f047205845ca80351216008c7c5823b02ca05a40e58bb90f8204e474f423981c62d1c084833302ba0c840af87eb004600dc10b8be303fa27120cec0e3168e04240ce847306660ca4120823888e71b4c04c423981c6323c04c85d11ab22dbc20f8c66833b323c199832917fe08f4113815d02be271c4138023006a05845ca40e3813204240258333064212fc19485310af615642af855b121608f433980370ba2085c42a8a7f14ba16a45a681fd17d1035e341838a8133012c26484b901ae063c6158409033a159404c80e318f2076439081ca81c7035c0c78c2b0132312c0ae815f01c608e401b80230736318c1f3c3cb106108e604c810901ae0674071818f1856312c025857f099212e420483330642131410b87191046299401a8a6307461684533853908f5038e06b818f185602645a2804b033a15fc26484b908120424199815d0642057c0eb81cf042e1c6407180230a0e1682071c00118620c84197803500de2e441568abf052e277404989048133132425c80d7031e30ac204810906660574190832f02be0f9c071823903b2075c0e7821710d20e6c011803500de01c4156847301320f3c3868b8911c2231c08689048133313c5f181fd013121a62e98c4f17c6319c1f5802b03fa14bc78883c9108f3b0c789483d879a0f3c62342398212174c02580d7099212e40c78c2b081206742b281cb0e4208e408483e706660574190815f189e0fac41e839b004600dc01a821717c62e540fe8abe907b2dbc20b8c668e4315942bf84bf065220f21f3c0d7033a1594025857f099212e40c78c2b081212fc19483e703961c845a3883d8a62309c2ce47218ba604221f3c0d702120764772419d821206741f38b470b922d321f3c10901ae06741f381cf107a3b6c42387210d49211e264810901ae12e40c78c2b081206741f383210666073c10b883d1db6211a1f3c19d02120f9c41ecc810b9231e21f3c0d7031e30ac025815d02be0f9c29e80370362242c01181cb07360bbc434883d07d632a241ec39b107921a626484b9081220140b6889087cf042406b819d07ce063c61583330642085c76d84c909721024423cca9107a0fac56983c9079e319a41ecc5f188d1ce628385150b410f9e0fb83e70e721c621f3c03707cd1ce677281fd0e711c860fe841517d11c665a281fd00011c364348b3e8d8f157c3a1460f82de225a0cec0d70abe07643a1804a81af035c0ce884e856b324c815419d81ae3af406b8109033a0c841998217056a183c74486a5899212fc25c84c5168207f43a5460f908e00d4744806f171a3cc45a040d7856a0ccc0ce80d70212012c194823b14ea1c6442a8771107a00a40fe8bcb1b661b1c36586a50e1a3b7c390860e9dbf14ec01c82a907ca21145b3803912112f2e5b7822517fd20f65e5822516ad1c660848a7506520ccc11d82b50642067410b87190a2220ec0fe8ee117b11c6606b810914ea038c194833304760ad4264815d0972057c6158409107a1c640114c93920601bc52e4c2b82ba057c1cc8039004529d6194833304760ad406b810916822cec59980dd044a29d2562c675075d)))) (q (q (ReplayFast.packedGroup 6 0xd347c1409b81aa026a3b5c52f0ed502ae0b880aa8eaf148c59840998a5a026239ec35320291c861aa8fb6809301247bf471982963dca357c3650d5d0f0e1ab83c28d8f016407441d583aa1b1a365c4d90e791a8e1a989ce8ce701144ad465786a624b22edc1df1d390e961b885db074a0f8a289c1bd1e911326276837507c5131630882d6897f0c9c18d826d043111ce1b98ee688c70f5c26b84b0878717cc1d5432f865a0c740cf8218810b08f412080851f450ca62cd838c847318347c741a380ae074c03c404b806e076c02541a18a722d420ccc05703b23ed2071c05501fa05440a140dd8ac616da055c16902ea23ca04cc29d0335019602d80d0804f009c02c832f1211011e053859c804f019401f80e3004e01c40f688d1107a318c1e58c4a804f038c03281a3004e174c631402780ca038c029802703722daa013c06501c6068c19480570666014c11d8055008e0cbc01f815f004e06841e18069013203740f680a9015608e462581f707ca00042928198804f0e4c01f83cb079a312c5fd8bb50a763c740f681870e7e11d45a286cf004e2e421e1c1a100d2030448941a380a61a8a071c32f00ca00fc09c865700e2068c02a80e302ca2ec20d1c05303462342071c05511a20f2c0b28bac80cb038c01f832f00ca195c038805300aa118a032c0e318ce00fc63c806500e207b41e188d080cb014c032432f800e00cc038423982be0854054419980621c82084c55700a216f428940e3807e14c4071855f03b215ea071c03f097e0ca4071857f0ab218943188b9a81c700fc19984bf06520cbc262823d0d960424029805510aa038c0cc847300d21d0c2ad86350ce60b5424a823888e702641998321120623ec0ef821683330264190832903ee066403481e508e50666298819881c700fc2988109000e057c07181f7015201a40ccc7430a160662071c03f0212001c365865700a621541998329047a038c0348c59014e2972071c0e3099212fc25c84c5190231bc20b8b7481c70ccc194823d01c5195e07986568dd700c42978f10821318c408446cb9826308438c8c131842014c375423994fe29e411c8a6e8213213c365884f06660ca411e807102ba0c840af885500660e2c08481e5122221844318022821305740af8825104e008a071c0cd0212038c20f8c628e433c4c7618f108e33213c375470d82de2512376c52f19d11b4e36988cb021e2392369c1130222230a365c84318251a9601e86a48d530114025422d8c5e08b2231c46316dd0f0e1e18c788d4b14f410a81ae8c1f183c0b6817b1025183e30788008caf100c659454982d6203a231c16517710f0e4758c66846f3ccc11b425f8a62356a11bcf0d118508b631983ae83730f344684065882e2dba02fc5610b75012e1078ad4807f00fc029805516e605945de403f86420cbc02f8b4b009600fc0328ebd16e600d401b8f7917322f9c61b82ad02c2035414b88e480cb00fc75e81b918a600fc02f8b4b00ca322c199815d0642057c46883cb18d60e6c2a980230d52087c5b9818f18060ccc1948c9d048a08b43d287f3012220ea0dcc05f009600fc01c807903c230dc03b814702be05741cc8023031e300c0328c8b1ec63e9c38e8ca117323dcc5de403f80be012c01f80f518f9017e01f8c7d01e600cc0328c8b007e31f412f8c6b0aa632742a4839b046e314c292815d02be242c054805f00460f0c0fb8c03031a2dcc5f38049045a00c40dc425f80ca322c468803f18fa0f2c6298237806610046594065807e31f426484b900ca03a402580f50f1e103c22640e981e600cc03c406586660c840af81df03c601c410c80f3006602a201fc03f0d4a2dca02fc15d02be063c0328022807f118c5a58429099212e432b8c1f01d2017c01f8407006632ca0dcc1b91e21017e32b8c1f08c62d2c0748f770d9631aa01fc463169600fc2148657183e03a4369815f00be031c485823704be32747dd85c71915195e32b8463169610a41998321048e086407386d3899212e40af80af015200fc203465791a21b4c2318b4b007a0c84197805918d60f341e48c8b18a6077c29b8be10eaa3e047b881b1014e195c15846d388c62d2c01e818d02ba057c77580230736314c1e48c6a8d97105464e44638d4a2dcc046815f00a6118c02546a982ba057c3e246a58832105c64e857d18d5174654e816d13a914660b488f2856b13841a6864c847304bc3018bc2834704e402c8b6307962d9a0d0c0c114e5042608480e2833b05a43e741098832105c63740e3899212fc25c84c516d62dd420a8b6681b30b4c15f8a6e813301c404c8b3d01aa014c5ae409981be03640298b3280e3012c04c813901c604241998321065206740388217034606842c9818d039e077448585190a3a08e41c282b48473012c04c813901c60c841998071042e068448581a3031a14640ce85930a3a0e6c0ee81df02120ca41c2823904b6223a038c19d0096026409c80e302120574194815f00e2063429e8037039e077c0d980230736174474186a50473037c11c46a5911e095442445d192160ccc1948e83056b0ad4076844904763e2c42a83e790de05bc3fa42b58f3e05b43d54071833a012c04c813901c60424190832907ce234406f82b50ba207f435286a9006a01c45bf8161118605d40b988f3109623a2354c09900ee129c22846a583fa) (q (ReplayFast.packedGroup 6 0x2bea623c2970532354a61bc5bf0df530c610686728d4b077c352492b81e2102a223c443088e24aa615c0011cee0a647134b3380262cca536c58b14d90eae1a983aa984f1a141d74c2186a61a141c54c1f84d60d443bd4c1b8d06402260bc25706f9298612a84d5099e23bc53087598d061d622aec55d077d1e6631d81eb0f323ffa609c6cb0bca3f4a5ffc36b02cd09ce1ac827297c70d8c5f14ac581e22b1204cc02d013129d619980270b0a0c8410e41bb80a206ea042ca750109251e1a08946931b0d944c64783824e1e0a238c57708e10aee02882ba97f705bc0ba87bc97eb05bc0ba893a94bb05ec52e4135893e3b52001c18f000502a608a81348023004400380a88ad715ac28e4be9864a0c6c15740ff81fe047222dc18d08b52f9e1a78f2a94c3134c26a88f48bdb13c42f6445b8322086209ac45b026919862998537055d0b2e1b28661059517b679b80ab02de230a140c3570bda0b3a09ac281026923e60bd88f894bb05bc3fe48ff89a613542678a4c91f705ec0b78a2891f305bc4e6470d82f605d4386486f8a76086a197c3ef15a50a9602c803700f10a8e15282a286070cbc181872080bb016c02e886e84ab05e40bd8fb0849f093c12a47f39d521fcc19c425594e223e4530424f849e095247cc24b11fd095647c88fa849f09541278a5c91f3092447c4be3825e059a36cc6d91ffd2f860b4897296c73ffc59cceb10c1520b64e0816914b11ade758864c88e709e45dc404f85f206f402784728beb016c09f45ef857e358a242c3b519f10b8654a8a8b05c22a72117c3050be90386601822f01c20dc41a88bff071109ce2cb85ef075508be601822f01c20dc439e8f36845f300c79b80e106e240145f18bf517c22fa479b830900fe09945ec81eb01c20dc41c4831d048e0d1c31c824302d620b45288367045e2f9c13c812f17721adc0b3422f86ce184411782d7024e059a070c0e1034b05ac52c40e198063cdc070830d17f503860708f3716720d4c5f48b631da62f9c1b2863b01a62f642d5825303d6305c5f182ff200a01fc192827317d22d8c0698c130be60ebc15784e9034a23442298485015e1684222857f19a5305e0f5827906860c6406a8dba98272fa41c683c3090a304c5f14b6382d62d8a609c34304f236ea607c79108ae19ba070c0e1180705dc0b58a2e81c303845ffc30d1e6d03860708bfb80fe09ac5f041198bee0462070cf37061a03845fac16b14ad03860708be982d627aa5f3c16b144103865f0807f048e09941a580e117b12f8e0b58a1097c305ac4ea4bdf8f223ffa5ecc16b13fd2cd60f58b4c920f21a437b4765966a1d92070c5ab0b12241c36b87631fba03842ea4a6386ca298a5eac14b1b192f2e80b838896970d0c0fd829905162d2a5e1ceed1fde0eaa5c8c36d17212e561a9836d17291d661a984e6836f061c3ac81b68e0b1c147468b36977b0d0432645dd8ace17725dcc1eb068619aa327c3470c9d2ed61b682f307112426748864905233b14335829104091aee0f5834b0c723b14335828b105d08be35b86bb0cd61b8c13b8909045d0ca61ac83288bd30d642f443dd87ba017a32fc5a70cbd2ec61b68fcc975b0c2c7e34b9b868e182a5ccc18d031e079a5cac68317230bdc1c344e789ce3d725bac5a90b5a2bd2142c28505ad10ee21d842096e70be416a439f89d20e7a3bec1b5047516561b78fe2873f16542f7839e8b1f13a41c683af0b1e16543be4b6f8aba14725b5c5ad08492d9e18e82d696c716142c5838d14852d761ba86110cfa0f8a394c36d0cfa18443944b57836a02d411d4b4f85e601fa5a6c3610b5626325a5c7010f1619225a3c1c304752d161428338968314dc0d84b3f8a6e04c2150c4e102260a8259ec04517bd2cc61ab8f64807b17cc2748b30807700f401d82ac96770d5c180901296730dbc39e4b3786be27da3d3c5b30f4d2cd676282069667001c08e4b3186ae24441674ad992220eaa56ac01d001e02a2562c033034529ce539803705592afe31082d494eb06440c7823c8db71b6c3244a73855a15040d742098db60822531c6030cc91e362d4843b0f19142e285859e944f13a44e7c3570be62b12242c48513d6024c56c4485812232fa096c6030d5e115c096848492b715046dc82ac908b17844224541855a1504158492d8696081c36d864e92230abc29e80409217079c02b8ed8921306d416a490786d2289a427c371109d241612983691f4123ae02980570475237e09b8fce912f143c28a85b6912315942dc486f84fe0b4a434c77f10cf3a34357486380aa04f2430c32d042d21560198076909f19f41c4484b80aa050a423c241047615940e5c05703951f161358e82839b079c02b81cc8edb0ddc3e241c584fe20f404086410389179e3b685e6838b09fc04083730c8607123e2c5b50b661f120a2c6750c2205141d745f58bea06941594845832a0aba421c1930fe520f61aa81a90bea0aba162c2c5045d20be2c481eb040920b605b89fe904f05741408e86904737646c382bf1c4d1e8e7ec8ef10f45018603081c88f4713742c687a28feb14047cf4041855e0ac402081ae8fe70a0401147c586aa3a1c75482830a391f0611e824100ba072a151c2a306711e9e2da851c8f470254218c43107e9182e2c38ff8838b147430581c505a9182e30586150a39108e1b184228f1f) (ReplayFast.packedGroup 6 0x11448058274849f04141958053097a015402b818700560cd4261823b049e15042ad8559092a0c1c1148c23083e2d7a114c32b06620b741148bbf083e2d52114c22916b62d842a38b788453155c5f98c0b180e11fc161822915d9155e20f8c3b194e151e23f87828a832dc41dec165177503665dd8c0106560cc406c8c34849f0cac19a810500a6015c11d8067002e00ac3218641031a147429b81a9183a3aac1274105806e061c01581050a0e06c403d832b00f20e641de80f51d5603b4074832306623d847d9815b0ace18ac3168c9b0a820f2c6178c15168630145c74541873214865b28165175d0ef619183310c2a159c31682ab98d20a9662883c918f50416015803700f60c8c198810505562cf2082c02b006e01e4082801900f60c8c198818d1f66056c1528fbf12b606aa152c02b006e01ec263833500f20414152815b1f66190c19184b70c7a0cc4045840901d6089c53985410b3a0872152c0e901da022a082c02b006e0cc4261818d0209061e0158335098e0cc4261818d073600dc1528059030e03c4075808b020b04140114187805600dc02c807b054a0e6c19a84c7031a061c36380ed0116008c11380a90ea5089e0158335064606ac0d8853d043904167b08fb30209061e0c38227005600dc02c807b06560cc42908f6102b60ef43874521830e089c61c856305d61482155cf630acd089e01582a5044e0cd41918c510ce630e409d8563014e32442a38c1d043a04e4155454781ea127601584c7096e1aa4618840c830f01640c38557079e06343208643073614742a3849d00560cd42638331098600dc152807b035e3d847d9815b020a008c7df808b01da1d4c5fe8bb7172630cc23e8f5a8acf3ecc0ad82b08aaf016465d418780b232ec015822700b200dc03d82a50736190c19a84c70c820cdc25e832b096e0cc4261818d093a177428e81af192e158c7b08fb302b62eec16b8105186a0b0c0118fbf1f8a061a113c18d0a6e089a0eec6410c7e07721decec7077a3b422a6c5cf18fd12763218641073615aa246c63f0b6d0bae2e985c71845011602283350646369456b821c8557172c63d42278c8619041cd8b6e81bb190c31f80dc83bb159c246861881f70b1c23f822681c70b041638baa81970afc5e2402b839e076c0ee88d10056032c07d851f01c630e4198832b05a6188430982ab1851038e2ab83cb01c50aae320863f0c3218842b082ea81f7032c01588d103ba076c0e78323065618f431f82ab01f6185424e8c77094713e41c28688893b0f2c387445f98ea0f2c62e40fb897a130c24a8dab1ec6117c23a80fb057730fc6058bc5173e1c6465640fb86460cc4158854d06560b4c24e8bf3175630bc5c38c3d058e11fc07d82bb15fa043450f449d8a9a12745d28bf917063024161847f05362bf224ec2c1093a2f045be8bb30a460a6c2ec876f0ca912763af86d10d56127423f8c730e322e3a24ec2c10c7a3d6c5898afd0c0e178c5ce4227844e2bb2155c059019600ac46881dd03b6073c01b832306560aac1c2849d079e1c3c2a18f1b0d4e01dc25184988d4f0164039870d1dc6125c353449d976e30645fe849d18651c3e5d78bf7185a304424ec75f057e05341bd8efe855701640ee81db006e0aac03b832b06460e1424c849d0ea5126612a8c03125205b447942ab80b20e6c198832b03ba032c0ed81df006e0cd426383230c7a18fc261818d00e603b407983850116008c08287530932126c08f82ab0d1218da375c70d0d4f1c3c30bc17302d228ba065c4fd0195148660c85c91905032e0ed81cf03ba234401580370196185c6d5871d092211d4290461780aa0c8c195833102a6124416a83851dae1a9c1e58c2f182a2fe463a8617171d1a9e191832b070a0cc416a8c5d17ee30b46088b8b0c2f0b0462c40cb86560cc40658c628c2b18541e683cf1891185663283cb189914862a68037066a0c8c19885431b560aa47b1845f056206cc053821d0b0a04e430a83cd190e14843758c5f17fa2e4c64282c10bb23f2414d876e8c2b30542e98c648197032c2abc62118ed032e1e583cd019630e4071c62118c1032e30a85610a0200dc19a83230662038c310861d056206cc1758c11183204e4065821c8a4314842918557190a04e465142eb8b9232aa015c8d103ba076c0e781df186a30046338c6b00560b0462a4187983a300419a832b047a32441138aea8057300463486550d9e01540288393030e30d401b832b06620bac16a86150c2e30e462883c918f6054c38e80ed01e62dc45a4813f010600ac35342eb980231a432a86d11dde30741bd82eb05ce051c0a78289172e038c07e8499024131ae0ef81cf1802319c63481db03ba30d45dd86fb057e1b447778c1d186a0dec0a682ea98cf076c0ef8c1d039e30040ee84fd18ce089c1128c911d122dc2633cc01186a2eec15f833106560b4c19a8c671d1208f45754c67980230d45dd82bf06620cac169833504762bae60e8c3506460cac1c2837b15d5318e16a81530281317e5fe805118c9191e2f085850c8d31661bd814f132d315664b8621193530e63218641031a0e642a1851c8a9b15342a78bf88dd730e409c8c328aaf14942918c5a8093155c02485bf0dd5309e1a98c2682470474802812298a714941e58f508edb18fc3b64c4f86ae13947ea4c4b80aa00d47d24afb88ce))) (q (ReplayFast.packedGroup 6 0x3ada0d7c3511d5902b605681ae87371a0c1e14399979601fa058c3690f3102b605880ad0a821142058c073016106be2a082a6815b02b420585410b7e02c40398bfa8163150437485be815b15042df84150a1e141c056857b015a07640588739073238ec0d780010a5e0324737839b1ca202b46ea805103c637ec2a886cf0d8a348c6688f3f083e33fa0d7c5db015b145428385a1016203241cd83991ca239bc71d8e67079602b4355839b1ca20e6471d83cb04e220c2056c89d1092003c00e80ad1e961eb2058c5410b7e02c40d782710c2506be1d5856b0b0a03242e78dfc816316142a1800f0a0e06bc05843ab8b0a150c34183aa81631a0c05880008ad7032473485c51bf20e6471c800f003a1acc00086a9109a0fbc2b58cce8d67141c00781db035d1aae2e48dfa8d53003c00e820303fe333c6fc856b81e202b2058c00f0732007473980b10ad61aa466a43ab8c5a0eaa354c2031099150634385408bf30cd43544541894e1502246c62f041910ce26c84570222304a216c2f509251056216843311390e7635b8aa0824719e476740c98192225c35984291ff6048c24684a7073a0c84402439d885212340b487d5064310f446842118cf613ea091c5150a0e16142ce84e30422009c20a40c9912e032436885f88193225c2fc80c90e1e1bfc44b83710d5614542838021001e0e6400e8123073a167c19084e309ee02c42a18cd11a8638ec0b0880510161dbe1d188d08643145444b84ed0c7e0c821cec5150a1e3dd42dd40c98e1e1bfc35588970192187c35940c98a2a141c2cf8ad506e218fc010800f073a0e6409184850b7e13b40648ea1081e150c01f40c98a2a141c2cf8ad5002e007427184f70a8633446a180c902c233fc06a879e8e1f19f444b45438a8621642c588aa8dff225c24284a10b7d0c862878ea10b760c847ab46ab912e1aac2fc46e982de1faa355c6ab112e1b1c368c4a70ab51b1e13786c68d57005c00786ab0b7e129c03b46c786a23daa359c5f9112d1aae24288968d5300ac10c46a79c8239641e58e6c8d1b0c4430546739eae18cc80046598d063dea205c5150a0e0e741cc8ad50812102c274859e8c2705bc0bc879e8bf316fc242cbfb0bf21214278860f06e219f47c8873d04de10e40b788190fe2196440245f9890a13c428a85070732183c1b8867d1f221cf4137859f01ea24aa223c43f088d121624f848502f21eba242c17b003a005c06484f108a20e6c21c85f90cfa223c24287aa8c0f02e467c45f98736340c72c80b9076a1eb2242c0b90909178e1da842086eb0dd417b861116ce2e422dfc5bf10250fd621783f48b7f20d42df8073054d17760f5824d0f1d17462f985cb86ae0ac2262c27f06ea13122dfc16b0f69166e1ce83990b36029c760456b9c820fbc66a42118a2a141c1ce8399080e1024108859e8acf1a34279455b8ab61f4c0b488008ab705cc0b687bc8aaf098475f4547883e342a2a1c5870b1221322a0c017001e01dc4af807a8a43077c2bd451985fe2f9a12ec1fd04ba3a92153cbfb054d0b9e6c88ef505cd0976374825c893b16fc6d9448d89c617e20c5c1fd009106260c4818b0cd5118e1a7838a88331acc23144158c7e13b475043a988ce0ea2152c50116b10a56088810d13a109d654389c9021e2562127c28905cd09161a5858909a61932114c02d05d1089e47c85d0841b139461341b18b8232920d5cc69082a32420c3c6430ab2123209dc41716e1041616a8a8c81f7014414a40d982b2012e07a807c805700ac46840459e6e17b428c88d88057061c0158335064600dc0828045168206ac59e81b10a7a012c634861501b201f407980f50439036602b805517662fe40298b6906560cc40338274809700ac0228b3d006e2d04082805300aa015c0c3820d0096089c079807d0a420cac19a823b079630745b88c01044a056c06c404b830e00ac0228b3d006e2d04106810500a6015402b80f500960f2c2a0404b86560cc45fb8b65175e3de41278c2c808b04140298187008a03ec025813b041a14dc37f822907922db420f8c8284532d9420f8c568277127409d420d8c2a0a92025c045030e012c29b85430c2a31a2025c18701f6012c636804518ca00dc01584c7096e06bc106840d0276185463486ff0b8631c207dc187020a0114195833500a6015c11d863f019e03ec6328b69083231c207dc32b066a08ec31f80cf01f62db420a8b7681f718fc067841f082e320a022c10500a601540c3802b066a0c8c122807d01e603d42a380fb07960114114867302720872114c16516c901160158baf008a19ca07dc187020a014c02b8055048a00ac03e80f50a8e0cac19a823b002e190c32084bd0986063407d8bbb175214dc28e855b0ab2125431a822881f7151c3218641031a03ec6008b5b0a6e14742ac841f180d03ee2a3832b066a08ec3218641097a0cc4261818d02ca2dc45af85370a3a156c2ac82dd092a2de407d8b768a8f2da40b28bb2848b09140828055030e2ecc02b8bf900a62da4033802b06560cc413ac24f02b630ba127c2df057e0b4c05c88fc848b04140a3828900aa015c12283cb04ea0b7c2a38dc106460cc41278bae8a8f0c8c1988bf7049f0564127427586460cc40ad8159185a093e7b182b0848b04140298055049e1504082806700ae014c015833506460cac29b86ff048a) (q (ReplayFast.packedGroup 6 0xac5f28079186a075414c8297192a2e5c01a81ed00ee03ac0b28b7083db00d4009841083c3074c6ab41d5827601e40ea80dd83a61a440258f6701b907565dd8c3506560cc41698c01057e05344c4413b82a601e402e81d511a207846288039177631ec0158be5186a0c8c19881591ec60ab45cb8c95005a0a5c0f68c69027600ac5f28221180230dc6c841ed977630d4195863d0c7e0cc41d9851f07aa325c16b87150e2e0b0c7468e9116022bfc5028aa10b860ad20f0cbbb18f600ac5f28c3506460cac19883a10356147c0ac8c9705ae0ab45cb82c3052e05942228b7101d6247a0eac0f519cd07360f68c8c83770eac5f089ea836300ac293852317d506ae30a82aa8347307460c83cd182906665b683cd16d1050e6008bf9079a2ff2084c0e7081903ee12382eb0a9903760d58c7a810300ac19a8323042e07b42fc40798c66017602e80fb1935017602e8627196201740ad80dd00f202040eb82cd1ebd01e602e815b00f231dc3008143043d020603c8c77181a015402e815b00562fbc3218335064630a40cc85c91956068c63085d3191204145a98217010214a475283e50d860a9408441a380aa056c0158bef0a4e3d8c657875703761d7407e86c503462e820ccc07918ee0f2c1e68c61191204e42e78ca481bb32c403c8c7700ba00ac5f78335064612f4195833109862f2424a847f01ba303416e86fd058e0f2c1e68a9318c232240f081391852086465281ff1595037603c8c7700ba075c02b8a9f00f60f2c01c8c6080f30174197807900ba037464480590072056c03d81e10331037603c80dd195606c4321863d0b821d8465241b187fe06c20d1c02b17de02643178cae80f301e446841998ba630a203ccc6100ba03ec64d83cf1912056c2be8cab00f2050e0f0804a820b03cc42a40fb8c6a017203cc5c9185101766228335097a0cac19884c300ba30a407d805300ae016402a8b7b0476303463b8bc905a6089415f80791962125423f8aec81f700ac6228323065612dc19884c301f6050c08286250c5a0b5416b82af033207640a98fb312b22e8423d8274828700ac5f782990c5a32ba082c0fb0056311419184b70662130c3168caf055e04147d98fb51742318423d8faa820b000c3128cb10c860cc426181d908e221d460640fb988a01746148c9b020a147c63b80fb0ba63222082cc9b00562fbc622805d06460cac1c38331196218dc7b18c61020a050c16b81a30ed636a463b41a382a600ac5f78289052e2e8401a84771969050e7b18c6100562fbc61483350c820c8c31e81a3174200d40ac847702860a242fd81210a7203f46528219179207fc1618ac905ca25aa0a1c02b02862fba0d1c02b17de0a5c0a1c76b1ece31da082ccb100562fbc622805d06460cac1988c0d03ce0b541608fb317420ab414b8a8081f703ec362875d18a6173c6308139194903ee0158bef1b663c0c5a98ba101e63e9a03cc02b14de18940e6405d820a01e40f18c9b0346303407d805d01ea31140158bef06560cc47d38ba11e061b0c2de875f1792054c38e800b007231841e58c770a3e123c16a8142820b01e40f18c9b0346303407d8c4500562fbc19183310026001c035805900aa31dc5e483cb0df631843678f710d8a0abc7818ba101d311d4090407980f2014c02a8b7b02ca2f2203cc05d01ea31140158bef06460cc4074810500f1068e02e80f5188a00ac5f7832306622b140e981a3020b2d4c01a8ba1055a0a5c0b089c881f7017407a8c4500562fbc191833101f630340e981a3006a2e841568a8481f7017407a8c45036a03ec64d81e3020903ee622802b17de149c2a785750eba1d6c36285bd1e061d7c5d08bc9006a01540a8807680bb31140158bef04be017464d852703aa32c42a585750eba1d6c36285bd1e062e841e28c0d01f63d6463b84fd17910f1602b81d31f65075664481d5181a1a442e38caa83ab00ac5f785270a9e15d43ae875b0d8a16f4781875f17422f2407e8055078e05440dd8c7680bb097c0f1805d181a3114082c1050c4a32c2082c32b066217f4082405d958a075402e425f99123114263832b096e0cc41f681e3082e31841e48c77078a147c12f8bc905ae32c4652840705860fa4547441799120fb40f18c4500562fbc191832b06623e047b183a70c4a0ab46238bc905ae32c41618a8087db326c1e683cf18ee318428f8f630c6d0cbe31a8c9a843f322420b8b7a81033184652802b17de0cd42638323096e2d4c10f840f04060cba02ecca5191200ac5f78335098e0c8c25b840d16a6087c1f6820315a500ee001837303de09fc040882702be29d401d802300ba2d1a1f3c3e7188205b44f54295806a046a13ac29504e910564ae816d1275102e001853d16a10f9e0b7817b13c10eae0b781751279042e194862b021500867eb87968007000c01084a70c1d0a9e0f782630481032622180ad8ace3ffa010c0030ab5003e276845c800715042df8485001e02b42a080c90756000c153400f87ce15042df8021001e1d347468fff02de207a1f3c5410b7e110c468400f8a8216fc00784f2804315041f3401d8d063e42007c00f015a15042df84d309aa1344402859b1031005e3418328801f150430985be800702b41a880c90a1e000c1b7826103de3ab421687c0800702b42878021002e003c00e8ed9183e000a1d5c36f04c2) (ReplayFast.packedGroup 6 0xdc41f141cd8b0a306a0e5c4ed09ca0f8c02583c0838b082c1098338837f13b406741b185860afc6e441ab9ac20b046ae41a386ae17cc56c41a186b217a41398ecb0b22010a025c5611d9615fc02541998c2213220c0c4570905050e271844909f5035e1a980d68007000c14041358006210a092c0030fe50426001858e820b000c3d340fd80061db207dc00303890216001808481d3000c11c40dd80062d4206cc0030341032e00183a48133000c7df407980062c5202ec0031e5d01360018f228097000c092404380061472011c003004500c602e8079009a15bc02588d10c4218ac07d8031187e117c27e851f00b22f1460582bf028500c602e8079009a012c46880fb0132010c27c83230656032c018815901b20e1437540318bfa0cc419582d500560c8c15780dd00622a2c0c089c8819700ac1988323055e12dc2618c3d185a0f2c61780591f6611ec06e8fab170d02660d8804309f215bc015832b0c7a18fc19881e701ea1884229868905aa0f941bc80fd019600c45e98c3d170e30b401680991d860ea2065c56f0056010c0f380f509f2188431e863f0d120de407e833106560b5419182af039605647d380cb00b204d40df8105079603a2018c02b06620c8c15784b7098611ec06e810917022e0c5ce8b8b00620b0417341098056053c1768bcd17ae2fac1608afa81fb00ac61f8bed08be01647d381e1173d03ee02e8079009a012c468804309f215bc015832b0c7a18fc198803901fa079c07a80fb0c4201140ac806b0286032c15d40fd80560cc41918079055e0174026804b11a2010c27c832b074e0b4c07e8621178a30fc6058109039903f606580e3952a05bc4e540cb81c603f45f94043808613f4315804306560cc416981dd0ade032c5f98c0b174a0b0c02c81428197010c195833105a607742b780590286038c0658c3e828700ac1988323055e0cac169814302b203745028a8102d601cc48f414380560cc419182af06560b4c09a80dd1f663e9c0f382710dd604ee250811e826b2a044c481e702e205cc48f827115ed04260158c3f17da0a6465640db80b2129409a85011e35010e2b7802b065618f431f8331028606ac01c8f630c420b5408480fb0086051c0ac813b079a30bc63a8b8f18e62f6c0718228808718842b781ab1ec600e426384b70c7a18fc0d1804300ee03c4138868909423ef420683ac808700ac19883230ade06ac7b182af0026014c0348199008604ec06e83cd01b630bc63a82c1123d068e015833106460abc2b781ab007201ec009811b027603741e68a8101c631d2084c56f03563d8c01c814300560cd4191832b03ce0e140d1810900f6014c0cc823b044a29c40b98956821300ac1988323055e129c0ac80dd11f22a2a07dc15303a9012e468810900f201347b3856f009603ea0f0c14f05d9012e195833100ae074c0f08153074e012c0d541bf8056131c25e84b709862f5c1e5874a81f7042402e804d1ece15bc321863f037e13e425081a30356224478e853b01f506fe191807906560e1412f410980ba01347b3818f0ade0cd426383230c7a18fc19884c3021208cc02b81d3158a3ecc045822103da06fa110c003074e00e43ba41ed89f21a2433984508383115c26c8c1282130cac03c8323070a042402e804d1ece15bc02b863d0c7e1a2427c84a700f600e40dfc1ab11a1042602e8079037e07040f6833506560904110802b037a0cc4191862b055e0e140848159023e128412f410980060cac03c8323070a02d43208643031e1474015833100ba18ac157804d1ece131c25b80dd04be129c25082950a7600e403b810907590a562b7802b0c7a18fc2a281ab0b0a2c1c5848af914120d941a682eb0e11097e02e863d0c7e1a22110c323065618f431f84a283db000c3208643031e07040f6851c843f00e41d641ed8c7e3aca0f0c77705ae071a0e6c2bf1501072e01a815103a904ee6428c33176e1c645c9410598e60a6461740fd85862e92074cc2d0532316a026c04d0c62017206ec02b01ba2f4c5f5829b1701037678f8299053a2e1a040c55f03b2072a028c14b131204bc4c8404d80f20174026805101d202045cb802b06620c8c1568c1d186a0cac1c2837b029e281c4c5807302d62482040c0e9005601440f38159183a30d41bd832b06460e1401a805700562f9419a8077010203740828b49042e07f44f0816912d903766288c1d186a0dec1958323070a00ac5f28335098e12dc63d80dd01ce2d2410b840903fa0fac56740dd96e223440d58ed1091e0ef2040cc1d186a0dec1958323070a00ac5f28331010211e41578abb01ba07fc0e640e980562f9461a805103ce015c14b8b9706460cac1c2815900562f9414b8b97006a0a2403b80dd01ce2dc414a80fd0779037660e837b00562f9419a83231692085c0fe85a512da05345dd405180562f9461a8c1d06460cac198838506f618ac1578c9505322a0a021c04301d1013603c805d0276013406e802b17ca30d4195863d0c7e0cc460081d5001600d401c8b9718a21bb436185bd03c2212c2488c970aaa014427e8c6883c33004195833105720b5432a83c718d1075602a807b00ee09c4344849b157e0502026c13b00562f9403c8c3500ba0c8c1988bbb03aa0a2415782ad08f200d462881e10a5e00c4600804d03361b0c2de85550c36325a0eacbbb0276))))) (q (q (q (ReplayFast.packedGroup 6 0xde01b8d56850f0d447ab415d82ba026453a423b882a07860b481731399070e1b981ef0476070c31e835903c202640ae8b4483c30d6431e837303de29d414381e0838b0c1c2e8402b80560712151c67d06e907ee12681fa852b0bc426241998cf60662148c02b17a10a061a182908407080c5a54243849a1aea11cc343166907ee1a5882e81f70bc407d41cd80560a8a0e5c17918050466183811883630bdc39441ab8cea139a0cec3710cfa090a0c8c6770395011e1a88046831b0ddc19c40478a2e14240c8818d008d0276014809d1e21064e0bf818e803f064c0b6801e832706743fe418f854e0b320bfc68305a6257c0a8c1510f360a9c0b787b082a30a9c09ec1790a91046e27683c0818f03042d6842f1a0101d60f585ad0f021bda00fc1730f71006e6e585ef1bc900560fd86f8801b064c0c6800d0636006c18082af002a1c2c0bf401580360c0403f8015001a0c6c00d8193031a0c04157836f0c5208e41268824802b00341b6801b0636064c0c68301055e0ab400a8075031e007c30d807e803f007c06381ab1abd031e16381b11b8d007e6f181b11ac1005600a801f02a204f203ac00d0636006c0c9818d06da210441582fd055e0dbc42f83711112145c28885090be6031a00dc01b1042006c00683711072006c006836f104a01d400d811b105101d600d800d06da20aa00dc01b0c8a00341b7836d06e2145c288850900ea2104444885f018f16e4198859f204101d6063801b00ea00341b7836d06e20d6c1538281039a093441f8851068e3ffc2698f68839b00341b7883b10d609643d280730669031e00d8075001a0dbc1b6837106b6145c28882a7061616e45cc856f0502073441d886b10ca134c063428191762204175885a839b145c28486450b3e0a040e682951c09073613c81cc850308e42d58e0b0c5238220e6c6390399046e00d82810019031e22185890bad006e006836f06da0dc40c78015031a006c08d888110b6222443982c110720c2403980c70f6e02dc1258ce519d633b415f8ce3052e054467042c1801a0dc43f281691035046e006836f023621c400e836f0f8e05d4160886a82372f7c31d811a858716c40bec0c11fe5046e006836d06b60a9c0be811b1f221a0c42b8473110d046e08d8473065d05f6153887d10f21a0c195411b82fa220a03ac00d06de0db41b880750236215c45f887d110e21c41a183228237046c006837105860b747c881750fc90b76161811b001a0b747c8836f066b05d43e342dd9ffe0b0c08d82dd06573e440ba87c885bb18e4006836d05ba3e440bec7cb02fa1fe216ec791001a0d6c13c8bb91f2205d43e142c3801a046c269807506de0dc416e885b107e20ec1a38fff0f223a44326816f05850b7628b850900ea167c288800d0cd2046c1b7837105ba220442e829520410b76006836f06da0dc41ad82dd05d50c8e13c80b085d70d2c31c888910e609e412282e583d63c6216ec5170a12167c288800d0cd20dbc1b682dd0662408442f42dd9fd20912140c2790c720d6c0e6cbb917bd046e03a82a7001a0dbc1b6837110a222ec441886b10f222dc13c8347016101d615385e1001a0dbc1b6837106b60c6c3418759075e13a408d88511176220c4358879101e22bc454863b04f207ac1a180751e75046e341816f1f2205d43dc400d801a0c3408d400d801a0c8c1c2417f85fa2e620abc301070900360c88193001a0d4c19c84b9039a009a006c17f001a046e185832a801b05fc00683811f21003608d817f05ca06440c983390602056c0c6800d002a007c17b813d0502055c0ff8b7f02922e8a0abcb8502922e9a08dc17f05d60e2c343830d065d0036006801f02ae046a0bfc335047201fc3f685110a121a1c428832f02fe0b743d04239831e063411c433585ca01fc2c488150d0e05bc45b43318b12221a195c2a706550cbe19887ec85cb009c75482e505d70e04175832e866321440be87c2865f0a9c7c8832b90661efc0be87e885d70c2c17242e79b4e37840fe8cc285cb1b9c5cc82d38fd20a9c16942dd80e615ea169c16f10650b3652e8893101d0a9e25382a7001a005403d8687001a00544af8076808f116c0238216854f0b340b482a6859b129c3e784a702da1ee2161c8150b121fb2160c511002a007c28d84a70942126c1688ed505820b0c46882d30fb61f24006801f0242139431e87b902260ed45c682cd086a34e2169c4a70942126c16082c311a2142400683b10a36007c168812109ca18f4169810f02221fda169c0150a223b54006801f05a62e34698807b059a34e41e7813f1a76344c0f2814d1a510b3628b801b05990b4e00a8517001a006c1698b8900f60b3400a801f1a660f3409f8d351a2207940a68d2685a70054006801f07460f241e582d30892350409f807b03ca34540a68d2a85a70ed445342cd89ea3a02161c4a7001a005403b42c18942126c253889f115a21dc3eb80150a223b54006801f024204ac09f8807021a0ed468942bb857605b40bb879a85771ff40b587a885570f5c6cd42a782e61ff214ac58910f90a062c487e084bf0c6c1694241885e3ea206ec24101ba08ea11cc1e7104108ce31c84d90cdd08a621b8221876a109a108c4ed0421084e0608d088417212c005871c83db0a4432741e183de0a9c131823b1d4e102c10b41dd876a120a0eac4ed0cfe) (q (ReplayFast.packedGroup 6 0x8a051c3d50146007a1f6c6d311de23540868922831b18fc0f7818c87d7161c5de40238b32164c01143d587aa007a1f4c61b0c460ac21eac05d0ea1083e17f8b3b0be60e6c00e820f17d10f460bc80e08243004c003812087530d7c0bb83a906be05c425389a2878f16a47b743c586b2139a074c60901d10f062d68f4e876716b412042a184f20a821c8c3b3094e0e421d4c35f02ee0ea21dec30d09250ece1af838302d629421d4c35f02f22c6a1d3c2610a310e961d283a6836f169c80d4005800a1b0a0aac155036d00160aa8004874f055427f43a582aa196a1c8c39106be05ac4a6413f8b5e04fa1cbc5cf19310e56086810f16190e4e2c384dd08621c6c36a8e8d0f0e1a344fb439182e20d7a1c7c5ad01761a5a140ce910c720a0478b41a38696068a1c3c4d514a50e0e0bc835e86cb0dc433e89aa86bf23c41af816f094e24d21afc8d702d223c20c8c6f70d4206420e1c35f0385048e1b88122866b19f47c8432f86de035a175c6871ea90b76130829d86022f9a0aac15502de0a7215dc26f1f210a7614e8383053a0aec458832f053a0cd445e82eb0c7605541cb839509c20b74338877f0f2e3ffc7f386f710da2214429826906a23c3a175c29d057622c40aa87b305d61384197c75911710bae14e8335117a18ec17542bb82aa0a7415d838685bb0a7419a83a911790aee0aa829d057621ec08984db066a22f431d8397072a0b7433885e50dca22e4341832e85770a74186815509b60cd445e863b072e0e541a7816b0ce21ecc3cb900105750cd614e8365112a0dc40aa833511721cf41c3c1690fb90cd614e8335070722541b2c16d02a90cd60aa84e10c720e5c1ca867d0ce21b94197c155053a05a40b587dd0f663e44123826904de21b442982f58b5a0d9c80142dd87220e5c1d4846e85773ffc43641c38e0a06420aac15506d6055414e881107260e542d486630f2a1a6c21c842082ab0554406881d066a06743ff4155866a1ffc16e82bb02aa207431d83a90706070c186877f024e04bc2fe87fb06da0b5c18e836d053a20440bc873d0ef61e7440b826f048a1fba0aac3350ffe0dc416e82bb02aa049c09787fb05ea1a8c40b8639038617f416b831d0cfa3b4a0aac3350ffe0b7415d832f0c72205c33c86a302aa2f1a19ac29d02f6204216ec29d1022133c40484a505770aec3dd41cf85e2073a15dc29d02ea204214ec49b053a203414e82dd103a0ef41b28334853b0a7424d833505ba22d430f88b307ee169c1de8387072e0e4c1ca82330e4a108214ec2dd05760a741c7812b0fcd0e3e19a82dd05760a74097888b06da049c1c384db07820bd4769900d063a23041d982d6853b0e1c26d833507220e5c1c98483065e1cdc31c872f11820a7423442bb870e136c19a8391072e0e4c30f81d50bfa12040e187370c721cbc15d87e308d624bc089887e86cb0fdc1d281d485bb234416e838709b60ea438a83bd06c90b7616e863b071e129c1d3438f877a0e4c1ca83c50e761a6c1c743c5870e136416e83c1066a0e5c1c984810c06205c1a98f7b0ff50f063438334877b0ef41c384db086a200a1dec3350d0e126c21a88a107820ef445243c1893610d445083350c3e07541d988a2877b18ec25383bd074f0e9c3dd43bd8c760cd41c383bd03860cbc1b682f71ef617f40938b66877b18ec1c88397072a1a4c0e187310c0611ac08787cc876718e42fe81c2866b0cd41d984a70fa10e962d385fd07490ece19a87ff070e136c0878391072e11ac39683950766226431c868a87670cd43ff838709b6043c1c8888d072e11ac39683a911361ccc3668ffb08520d921d4c397072a18ec34543a782560cba1d2c39707260e5421090230901070e1cb839303850e3e2d48420870f0e1c250880885bb126c16e88a0870f129c25081690fb10e0e31d832e86531a1419442dd87260e5421a82dc865f0e5c1c9832e87030e3c241437f8062132a1bac6810651070e0e18db486cb0e441c983d0866b05b40b984a70f7503ee1bb80fa866309441a0842f0b5a1ae2197c1c30e6e120a175c1c30e4a0e4c1ca85a908750546131815085bb26742d4872685a708cc39242cf8b0e0ad215dc1c30c7205a440b429d8bc208320a2c3570be605120e7c27f0b95070e1ca83970cdd068633b84e50c5e189c1d7831b1d15066e27282ce83270ffc4374191867e305a0c7c36d04ca144c80f81bd065a17f432f823c82ff19ec007415d8b5239f2084c29d0bce066a01bc1cf006d0036006810882a300340e1413d801a0572025c00d0095041600681a081f700340c8403b801a00ea001c00d000503a600681048197003407d4099801a03a203cc00d0195011e00680988087003403c4023801a010a00fc023001b064c169800d05760c2c00682bb02a201fc343813d05ba1ec2006c2d3001a01cc00f400d82a2011c0064151865e145c2888151031e09a42dd826f04e2142441088250b5a05fc2cf82eb106d0cbe28b851102a2063c13485bb04de09c4284838306fe05fc2cf8837104220942c485ad007e327c75441a38b1210e42698e94813b0c1c0d1408381060272195c4d31f261b2a191c2790cd5046e1bb811a85d7162473e42dd82de1e6a084c68306a604220d3c6810ecd04d60d381348417054c10542cd81a61142163c50105510b0626d811308d90a9e26e83d70961) (ReplayFast.packedGroup 6 0xa7e46a816b1295010e34280af0126010c21784f519a90946462816b1275092646e81a782d6254a0bec4e50d0a13ea028c02b093601420aec34d073903ee0b28d8081c30d341a5893c80a3006c015805101f609bc1a886871eaa257c0ae80e112c10576343807f09ca08b2070c5a906d62a843c88e9101c21182082c347069a250207dc051003600ac343895f11a2258434380fb0b46257c25881051eae0cec4b284dd1e510416258865d019e057207dc3530a32195c3ac8659189e16142d480fb12e225a40be896a81f710f426d893f12f20fcc4bf4051803600ac02886c70d0e257c4b34051803600ac4688051135e26d44b783b50c3e07541b285a3136612847808949131e047c2c489ad022634f2028c68712be259c468861f07ee07541b285a30b4e1284780811f01f618e426e8051085212c408281a7053e09441248970853f26dc1fa8f3d053d094626e86391fb62644124c4570555069e04b816112e20ed469e4105929a252c14f845707ae0b4a028c4ed0942187c02840fb92a225d44dc8995085e12c41f9405183aa0d945ae82b70c3a189c08f843d0962388c6c08e711a860a6c028409583d6092418a401b8056006c04a404389ca0c4200dc2370036010c4cf858709ba18e421783d709422684468849b07461a3c4d140438036069c1a0860b0efe3a34021816d166e254a021c67b0942161c26e816d12960f5c19880d9128e13bc22b894c8037006c4cf89a7008626a41b5894507ae10bc2d48f6f016a0594060897d02a21a04627849b078a262c08f81411342044c68f4043928a137c1ac84e500863fec33b80fb132e10a4765897d11a2161406083d70b5a108c21289a30e4a125c35882f11341006e17e81a700361a0424d83c502da254c4a6894b0c760f5c59b84d7181d006e1ac80fb01b2094400d40d982da24fa00dc04307c60d6427286771d963fec1d7849b020a17a4116814101b203d400d43e382da250a188c681089a13ea04ac095062106de2d5839c812b00ac04a81b707c625f44b68fd90efe3a34391899d1352406c2d3849b092223420dbc09500560f8c26e83eb0efe3a341a0816d127e24f412b842f166e1ae40db895287c7137432284b1066225b41a585291289025604a8311933e069e0b68948812b08dc01581a7012a269c4ba84b104ae3ce204ac02b034e18ec188896d189e126c4c5894513460254238431182da24f480e81a78622069c2d189c3130a12c433d819909de05044cd89bd025e36320d3c3e312da26a44be858b1ff619dc0d3811b08520d5c2d388d11316251426f809707e60fd44d0871b092e1c8c248c29f13450f8e0b6893d0b16095c0b68953127e13b47fd867706ee10a408d83e311a2169c1eb85d50ec61c8c14f8425129a059449d849104ce358a0d3c0fb034d0c4611184c7062225bc4d981eb034e0c544da4311897e0c42263c251049a25b225fc3690b5603861eb842f01c110660f583158b62141a188c3110a3a25da188c223034e269c17ec16d12a1069e33d84ed05fa0c6c32983e30ac218747c581a685fb139433d8ecb075e0a9430e8f8b02fd0a4e1498dba859f067c17e87c5097e191c5f4429f87ae10ac2f140959e76115c20c402b80563cd446c402b8dd602541a889b104de0c441b781ef09260b7c4a784df062a26fc2c3834d059e009c3c287870d821b541fa808d02c2155c0e682171326065414f802a862b0dbc26343118dd602544d889830b5a10bc1eb826f06a20c441c2830b12c50c461ad8371138203860608f6e812b1bac4d889730b16148c46c80e10882025412c851b138216a43c685d5062a0c443b2451b8cf2146a291c523136225cc2c586eb129e137c1a4809707ea1b543c38fe10c1626fa296c3f50daa1e1c15a4529812e3f7436e86ef07e9148e4d8898312e6147621784da8a371e8c4df45198d0a3dd212dc25704b6231a28bc0591dc114564a289a10226262a06cc0d90ad2003a049c515012a024c49e45159186025c4634471894226821ddc47113390ee6522858913c904262968108821f043c5058111147d043e086810f16150e961dc83bb0749144e3c986991d25143e1a78f7a892b0dc43088f7b05ee2d9a1cdc49507350e561ca8a0f0222292219bc1f50a1d073e2f981ce81970d4c32c403b81960cdc01d45118d062cc20c7c2f3031d143e1b98f268a13030c062801e853f09dc14f42f187462c8201dc2f10075068e2d681a28a0f030480344ff82ea05bc49f44db849a3ff2264c34d16c5131e13780d6898b05bc4a044c382de254225ec35104de3c3a25bc271169d121624283b680c3159403044b18b0e162c4ba44a384e23a0a24ac3251221123e2478093012a276a247cc2511c512162c1833888f716a42d6898688f31d1c3a442a78c720a9a1b2c34f06c9073624981ef06de098453a8351039901d61268074840718e41014275828e09d201dc355007507ce0f881f3076d118649f82cf13090fc678a83f108c208ca239c10f1605068e12681a288e30d3459c446f8b0e2ba202ec05d042d07360e6821688d714c459f445f89663db222dc21d082a167221dc5010ee510c67a18fb8885b37f42168e670b9239ba216c5c50b9e39a2072c45101c9105e26984d11365105610e853d042d104626a84cf1455102e01c871e880f39b42e08e7287ab077c09840238ada))) (q (ReplayFast.packedGroup 6 0x3e4424a8f2d1da604dc18e823505a906160e2830d0d460d4c0a2868306822f0c800865902de061412a84390481095607a801c84830d0c0008e270516271c05889d8830b28545068a0f06fa2812017c589164d00160178185000a1bb20fac36b078d07160e28254839f104c34541c580e623e20d5c24d05e905160d584f10dd60a24107834f028a17b20d5c03d035605e453041ab82f6129401e88ff067a10420a2c301200100f60bd816f028a00f451884f107ce060616588d0828b0d940bd816f028a13c41f3803d14620d2c7e08a32828b0d3c1448301028a083c80085ec828b051401e816f03023f7c1f5828c83033f7c146842313dd051601e816f02f223dc7e18180818727bc1be89de807b00f4061835702f605bc27886eb0be6273c0d58675144e05141e18307096628ac24f88fb142e28b421f812f09e61d3439a8e930bfa18dc7d7845c831b09340e240c385121a8c33c82ff041e3dd42f6403d89e20634375817b02de28cc12a84a514560ecc1be8a17060e09fc06180730079030e0bd816f031a13c43758a33076623ec120843f051a13cc061874d10ce285a0c6c16f02f20cf459d82a706b60dbc47684250519057e2378adc81bb127c4f440c3860e0d5c31e80c3039d031620d8482818709fc46f802b02be0cda00fc63f06ee209c1aa8263014e007c53a818c803f0d540f78263014e0284122821d082a031400f40a183ea030c1ef80a10115031606280dc88e323ac03d44619cfe16da220cef70be90f0e33a83c2885f18b415943f58cc20102122c26303de0d54328420f86ba1c342f683f502de0d940ba89531ffe1e44748820f12a2091449e82cf12750fd6180868307ea0cf2215c5050a0218621c3c0b91b79083e26984d512a1068e10483b306ba05d40b7817906be068c137894d1d560dc452a8fff0f223a44107838714a60b3c4e941a382de10ac4f481a314a510ae0bc833d06bd10964708ff511ed108e0d18a5a8413127c1d9835d02de05d40ce89531ffe1e5c2d580c1087208221fac26f00fd0fce4ef82cb14310456036811487d7032446843c19f3a03da1d9c3b302f60f021c3c4d3070d0f060b78a2c876713c410c41b78b120d2c0db439b814e04c21aec28d02de27c2146c4ff051a0d3c1b2816f053e0d7425e826f140627cc7558325023227ec24f89fd06fb1abc301812f0a250d76146836502de0d7426989db14060d2c7e0435d86ba05bc500435d851a083c14f833d86820e6a197c91b0eb2245a165c4d3048a110c7c9429f82de05e4471428d82f605bc4fa4285849a0f02140c93d03462542120c36913c23fd451442098dea1bcc74284f2830323d412288e082031cd40c0404f837a0dcc17c8611009e407c5b980c3018a0404101c06f003d064609786030595058e27086390686025c0c88fd90efe1e2437c869d02c507b61b38f888323163404b82091fb101960c8806504e209a4137805113aa2acc53583b306ce01d20c8c06504e209a453d41178b5a045a099cf8b0a023aea08bc58903d63d3c08b86e080cb0194099826d153904ce032813304ce2a72099c065048e2bbc1b38ad100a22c74582858903d6027604e83470c722422091c13305090276370809c822f0d1c31c8e9103d9042e26c8f2880cb01940b68a1080cb01440328116813b03041e04065848e089c136826706ba18e419e83e7013a16240b689ff03d601941458203062102761ae833d06fa1c1c2c48191053e0a02032c6391fe20a3436d820480b7016c779806480a30274085809d07e609bc197809d07e609bc0288b95028e048c41683eb02d2288452185ab025203041208e9917fd07ce0f984ca87e701440a386ea810b04dc099804680a30274085809d00a202141c9c26f00390c66137877a84bf0c7412f42f1948610ac51c429f83d627fa118c3690461027614f83f305e20fcc14f8393013a0fcc14f830d07e60a7c00e829f0d460e4c1f9835307ea196439e835b14d629ec5ba863b048e07ac545842301820d0c18c4423951609e454a43f5853e1a8c1c98ab487370c041a98b3b0be60e6a1f9c29f06820f8e1f1896287d705a44ff43e382d227521d9c0c114f50e4e14f83418d06257a14fc249053d0cc60608318853f0a7c30b89a4862309347fb409d8d062cec192809c85e309a400e42ab8b02103a153c4e90a21088621a8220853f0de4375824980e6089a10cc49f0dd5071606085ad17c63fb47a741a980d607c401540fd864a0376196828301b9024e2c38f28810b024c54e80730035000e1ac81ef04323a9c1bb863f104e06a404285b50b6603f425c800282fb3a645f1411782da295a08ac067003d041e08381c481bf03041d940938036010e0b6807313a900ae08a8117003d006e015801b00a20aac021809302fa0b4c2c384dd0492161c1b5878d01be0e4a124c8c3069a3ca20bec4eb089a05f2049c043033a0922021c2ab0942010c14f868705a6161c0498f55054e1104482816b127d0a9e46184c911910a7e02186870722092414f82d309da07545ae8efd06ca115c2c382b705e205ac4a1831101720a9c1b186bf02cd0bc608f8f0907da0bc403c8d18862304bc4a142f1823e3c2446583ed1a32179429c8d1c8127168c057809319b90b4e46d816b12a1010e02182ab91a605ac4a440438d0a010c155807f06160942155c26b04a1) (q (ReplayFast.packedGroup 6 0x544c94383802a2c121bec015161d0da600a89ba86bb00544cc435b802a27021abc015129d0d0600a89be867b00544864337802a2b92195c01515bd0c8e00a89628633005455642f5802a29ea179c01514d50bb600a89ea85cf005451742cd802a2962165c01514710b0600a8a42853f0054508428f802a292a146c01511e50a2e00a8ab4851300545554281802a275213fc0151549098e00a893684ab00544ff4245802a2bba120c015163d088600a8b2e83bb005449c41af802a2bd20d4c01515cd06966998d41079634e20c8c1730303005458e84a7134e05a451841098cca1e4c3ca86990d36042424040e98cf603a40bec3771d1503a6074901a82f7067c1aa8ea303521de20bcc31b152d02ee22b81dc80d706bc069826b00d6033405d40e5802a069205dc0d301c901ae06988d1088a01ac0d7817504a609ac7a082cd017633ba0bac01517b105be12382e703fe080465c41458a6e1482056c12f0d6a1ab40564043802a129c02141059ece079a080c0151539031e06680c681fb3e5c5ee403d802a249401e8936818f033c22780151232031c4984093802a0d1c5668adf15ce179426c809281bb005455940c9802a2402056cbe316ae0b22049c8690c9500f63658932804316242c38ace802b05ec0b78021002a02b404985ed0192088401e80fd028903260ba810112a60d1c26980c90202254c1a380930bda00f426980df046903267e0893c812705d406e893f012617b4082803d0202254c1b484d30c723ffc2d581b70f220e741d58585014e09bc1a88bdd043a0bdc0f48323128502b63868015804205f400a83bd02f2032414f84390192040447b84d3015905f606484f1039623a2010c179004223d40648180804309040c8817d14c2032c47380211fcd0646278819111d109060bc8241019204040ba89528483040447b4235814e155a0c8c0c90dd5040608084f10dd6032424c41018cfa04040c8422182ea13120c8c1910cfa3d5400a85ec841f09941798667176106460c883710d461cf41858bf4832305d4107819106a20dc47c385ec841f2bc40c8420986e219f451a4191802a05bc0c841cd88ea12a20e2c01110a90646140893e831b0d8c0c6418182ea130a088c51508e60436086811114550426256842081fb029c0e6409381ba131201ec0c901fa00f433e895f17e900f60b780c902ea060408480fd12a2254c4a481910126250416e803c8323037449f810516c5060607e817d8d0604064af80c917e903f638680c982de0404064817d038a08d400a80fd04de0cd40be84bf14b505f600a80fd04de0cd426880c9048a08d45008093140504060648235002a03f409b826f061a0cd4080817d144a286c51185ab014e134c1a38bdd0b0a0e720bec01501fa0324186826f02020644269834702fa16ac0c0839d0b0a2f74053820882fb09bc19a85ad018228f40be849f14a9064600a80fd046a0c341a8826f066a04041c2835b14b610e42d680c11ede12ac05641818b5609e45a6819104563fca080c01501fa09bc18683350192091411a8a01140627e42698347014e2f7406fc5851e51032600a80fd04de0d441868385064a0cd408084d1048a0d7411a8137041e060408c80c9143a037c120420f897e2852064c073002a03f41a8824504de0cd41868385064a08d40644101848a0d7400a823501fa04dc1378335041e28940808a22841f09141ae8015046a03f409b835104de0c3419a8385041e0c9419380a7042e03240cf8a13142a040626983ea81930d744eb84d31392032408c812f11a210e41f584f3149e1d341da810082fb05f41104245802a0ef407e4235802a0e4c07e420f86ba282c50d8a4705860322104c49f1481037e2c3843f07ae037c39286b11d220fc20e2cb9b0efe1c8c06f40fd82f601cc4e640038c7e098c1bb8185104e000c28485850b2e03f40138e8683472fd41f1404f84ce013a0c2c0a50489060623e8208826f0d4418c4109882e006a06ec289041d032614481a2805b00b40844015894a0052061c0ed108d005600a80c302de279a049c3470125030e0b78015018603244f6832b0886278a061c015038a0c3435183530cb205bc06180dc819305140b789dc802b05e400a80c902de23ba00ac015019205e40b7818111e900560e2801d038a0614064823503b60c3412a8247093e1a0c1a984cf09e223441c1865908ae05640e98153088613cc3a7872f0516178430e846905820e8c00a838d08a6208c50d4015899e13cc3a7872f09e20c341a98683051617841608ec50e7a0d6c32c834306f2051c2c2813704fe0054229428b875e30ac274845284ff39b46a482ed1c4d00562c28343099e10a420184f30e9a1d3c762872f08da0b0409b8297051e310c00a8cc4826f364c102847903d604da12ac68309e215dc316800d08a6111c6154235838a1a0c1a9830d01920e620c2c0c9028a05e40b788e4826f272c75689f28193127c0c281c5061a08d412a836d026e06040b7830d11fe296c1b5836d1476110c06484f314021d3413490010d6a3a3418e831f1dd2198c05a85a71ea509560e282550cfa3e44796826904fe05bc1f9836305160b2c51b428b84f218e41a186cb0efe1be40f589c684ff05bc4eb4255830205bc120ca531446296c1be8a4c846b051411a816f0596282211ac16f142504de308867d0cda) (ReplayFast.packedGroup 6 0x3a5c0724097835e2f9c0ba408d8cea0f42045c4ed0cfe050a035c06b11a1021e70b8d271c1e359423f839480d701ac0a48067834a019c69d83c91a69019e1e6806680d7057c035406d82d228b2035cd7f1ade0f2c6bb4067879e34c2015c4970759008e0698447008a005600a803d00d60b2a00ac073011a0e9c09b8067038e01b41368eab06e20c9c19282ff01160d44067801501e603b4225821d0ea2028c01580a905620a0c1f487530c52008a00ac06d04da0234755832505fe022c1b88051107a0d4408c83b1074e10940678073026e019c0e38327012e087407b8585016a0344043801502f6375c14580e3057e048a00ac0150812133421a815c802b10d400a8fad09c2057204bc26d013e00ac15682b1042a18a4057408d861a1254193835100a209b4036807301fa02340538096815f10b4052c43511a1025e14080dd08d209fa045c3d1057600f61468045007a031424c8117015e045c0ee80c707e6137c19e80970b16022c1c98349061a0dac111836f035e02941c282630b460c7c0b18cc1073a07e42d385c9197a032411e81d119ad022e186808b06920dac31d81eb036e0934188820704c609dc0834117861a124c06340c5818a0d9c146803d07e6137c022849906ca0824186867d07260cec1a9835100fe098c19e82470c72025c2c681eb040e0a4c49640c5808a1264186867d035e01fa01ec03d018a19f424c40c5893200f4022828d061a0dc47c88389200a1a8c12381af06a20e4c131836701820cf42708116807b0774022828d09320c34062826309c20d3401e84931f820cf201ec28d008a12640628263069a13840ee841b030a3ffc2d5839d0f22161474882bd0bc200f4064826b060500f6252803c830b106c27081b7067903160ee836b0c760a9c00e873d0196005c0528393048e0dbc210833d084a0d1413c81eb066102960d7801c8117106c0d78be6803f115c4ce81230f221e4c11986990189000e1bb81ef04da18fc001801f06aa06144138509011623ac052413d82da0602052c13d01490b560ec823e8113022419c42038d0e0a1a050c0a100d2080a143c2691f2204ea13ac16905d904ee1b7826907160c7c03f830b027600e4238415f88e60f3c1e68d6c827709a403f830b06de0e2c18f82871842044409d84e30892050c22f8211088a057c3e0413b850e0dbc1348c21003601fc185813b07160c7c23181110c6a128446880c30b4609d422d8d371a860f3c6a5413b86de09a4231813a837b162c1dc411182220bdc1348fd083471394028411185ee0442091ce8f13390446134811100fd04562c4837c82230dcc800831d05aa06f408880a10d0e068c091811482231a1c088445b88b629b4553445b8b12161c532411186e6400418e82d5037a0d441a980dd05e60a04254827e821b04440868a06880f116c20385c30b8e39e2255cd33029635ba234c4dd08d112a6270809708d112561368eae892319f44af448f82d216b40b989f487c305cc0b48a2d13ea04ac75c426f89361d4a136c3e104da09bc11d4481934605b44a6447989423c7223ac7451ec111ce6bf8d79079235c2237c169142d11b60b98169145111a62c3852c833714fc0cd43e1894e0f8222dce7d1cf6173473a43e184da09bc11343bf89c20e720f9c33303e507c625a84ba811707c404f808b07c2116a0bfc3bf1e02158c0bf44618d02139a084c6030211055e1a7815688bb139434084fa88ab0cdc028833c85db0bb422a84a712791156176817313c21a1c0b888e112be2712229c67d089f403c166435f894a0d5a130c67d07a106be0d7805f089e0d7c1e882610cfa0a2a130c0dd04c24044179444f81760d7a223c16b05d90d7e02f835f035d081e1a48fe5040d0d7e13480c8865f0d9403241cf884a0e720d7c2f500bf0994135827100be073c20d83d10cfa06bc20b90110821073e02f827104ca106c05dc68307a1017e02f827104ca02ec48d816b140104ce253801a81770994138868506a6017c5da861f017605c409984a7130d04ce24d84a70b520e1c4bd8ff3130102ee24d861f123a243c197835f0b52298c09787930d3202ec489405f80be09ac13289db04e205ac481405f8d0e09c41358265048e128406685890c8a113c271844707ee0dc474584ed0b4e04cc02f803f1a16409c22a80b90b1218e448b88e309b20ad438181cf0efd111e223891d02d6280a223c34b0b12114c253844688a7042c48b444f8b1219142d180af19ba123c2278914888f05c4223444f82d627e2223c987070e3d32222c5010a15110e6bf8e210296350221fcd4d1b16052c71544399a9e2f5471743079aa2363c0a58e3082bf3b74230402f82be162c01742cb82d60a020bdc493019e1094712413581821052042c08502f50496080825705e502961aa8339024a04d405282ca85e30eac0b6840285970c74430415d9f5a0b2c0ae8b2285070a0c18385ea802b00541784425802a2dd2032c01500c9014600a80508037005400d42e1802a0b8204dc0150135108e00a897288430054493441b802a246220bc015156d105600a8982882300545794403802a295a1f9c01512610fc600a8a2087d7005458843e3802a2c621efc01516550f5e00a8b2c878f005457143c3802a29421dec01516350ece00a89a48757005458e43a3802a2c5a1ccc01515850e4e00a8924871b)))) (q (q (ReplayFast.packedGroup 6 0x1fc4ae82570082379414c82971c1a34942f8811e8123096c467825912d901ee054842680af19ec0be40418e223674020807b1b2e015c00081b901b6366202bc041094e01ec6cb805707fe367c2008131196e01040ad81591ec636546908da10566024414d829e80f7010424f87111b3a2b6c3a98d9880af1c446ce80571b2e2b6c6cc8041093e1d4a02bc041094a087a020c0411b2a18cc6d140418e22367416f804100f60002020c0f105be1c446ce80411b2e2b6c6cc81051ece041a020c0ef01e20b7c3888039027210046cf8131008235540a68423020e015c03b80510195041e0f3832280830ff41fc840100720a445e7871d0916073402040ef8e22367400d81051b322b6c6cb85df01dd04160a684fd1aa903c616f87111b3a03c40008105003605340a78d551a42177c6258d9703ce2b6c7b38d98820b3674224807d03ce015c7b380771b3200e456d8d9681e31c446ce807b830a06e46cb8d9900720164082807a81df053c69040cb8b120d02048cd951a423684159829b0732024401e8051022901060288cb71a4205841ff8d9f0262100c2c482ec805f041c0d5402980ca1a1c014844903e203c427184491d9a103429d84788053032c020827104d209b4014802f019e04240778162821300a413480cf019609b42d180650d0e042431a84068213019424d84a704da09c40658029005e1a1c02085a304d2033c08481890c4a06340a084a1003616ac08f8306831b129c343836d1ef60c7423a82d6831309b403286870196168c0148269019e101a084c34f06020e2419281a3080d00a603283f70b4e09c40cc8365022e0424065804104da091c22d8028805f032c13685a3008209a40178189019e029473780ef042506262d680408213019424d810882c716ac2d1845b0425042602080c100ca02941b080cb04e209b4084818d032e1284533410980820304138826d00ca2abc534834b0b121c2428e8ab101162a8a065c26d04e20104032861f0936054432b85850942032c084824702c606242d680a50182065c0d48b6b095e3a6c53441a981820d84395869f050a29a20cbc457025e02a41c08be28313062456382c3158106260c68a8882c716b4014c02915fa2ae406080a50152058c0d54029814a297c060836703d60d0c0d58efb0dc21b9425783d907b63b140c4866b0de63f74102827d04f6109c0148a93032e0e92084c26d04e2019430f8041152206a408482c3161906a6594818d15c10426533823915510106020827100ca09a4084861f14f90426138826914fe010403282690352280424d80cb06d627f44f980a5015216a408441a980ca09c413484a702d2255a020c041025b126c032404184e209a453c8065094e0194134826d048e01044b4801b01c21624045893f130e13842d480a51d290106032827104d2010409684a114ed04b6134843302d227c2020c0650d0e09c4134826d069e143c180836503520e2419280410bee29dc53f812d14dd010631b842b008106a6032834f04da1a1c1808389064a068e31683f4827f07ac0f68fed046100463a28011027d058e37286f3084d02c60b180a919f90196032826d048e02c40d181af00a20cdc0f58365062a08820d1c05105e202c613680b10b12068c620827105e502c60d181cb04da03fc05884d90c9a1dfc74681b118823ffc19781a88363072c13680ff016213640d8864c834709b40ca858903960de413680ff01621364326877f03460f9a0e5c1d1035e05b40e5825483a306bc12281cb84ce089a0e3c41d08261c0a0d8c77f03471b7c0d540b1816209c40d281a307c506560b682ec81ff0d341a582ec816302c4252828881631bac0328365035e0194180834f00a209b41b381cb0bee12940d88195055e09dc0588221035203fc16640b18162071c20140b183760d2c05841cb80a20f7c19583d7021a06da0d8c1b105da100c16686d903f506c60d881c782d20d020d8c5dd0375069625286ea834705b4147419d83722b6c71e404784da011a0cdc3d311a106161e788d082ff15cc468417b8ae22342030c67d00c105d6051851482771a1c09d40238046072a0b1c11702fd057e136839a82bb14d478e4151989e025a09bc149029e35a208cc7450b49045e24d819d0431043e1c183eb07c60a84173410d89b2138414741079fda07b207fc34d0c720b9437b40d1894213dc27a8dae8193121426540c7886e2342043c22911a1019e799817302d223a202ec5a90b5a2472025c05104de014425383590346019c02884f9075e13d4079844904da18f4025847716660342025c35900a211840288c4f06b2068c0288067089203cc27c83af0c5a006c06380ed11a209b4064805d03de054410b8037047e012c24d8141087e041c04383cb1c3d017602880670892006c02e8429093603fa083c14f029a344c1e58d1081ff0f8423640fd829e053468b40d1806a034403d40c78072031a072c68100a103260d18359045901760d1826d06b208b40644047808e0172068c11f01fe07cc75140c980a21a1403f406780a2313c34083c5094e0dd400d849b164a09cc316821b0ea6051c08f88d100ce043c21e86a6818f1c7c0cd82a8812f014404b40c58a763c72054c3b511a10186088866d0362018415140a3828e043204fc1fd040236c2046c08d0079025e022803d0932008c17f80970d46) (q (ReplayFast.packedGroup 6 0x14c0a0811f01460684687408580c60104014808880eb018c03a804100520214044c1691465021602082e3005201940cc846e80eb01040148169140d018e0b9804080a71284032404180ca129c031806500a6112401484a100ae01d4020815104ce05d408f897d0b5611740df80a51a8901d60148063030200a4031894500ae09b44b682470b520294381406384da01d4133895500c6019425082fd067e015c0b685890216252a03ac0d904da065404a805680c70194029844900ea0214136816d00c502167fd804680eb099c020406385da025449f405382660192028c08909950086014826d0b46008407580f508da0c8407d8cfe804305cc010404f837a0bb2010c02904da00840c0402b80563b52017c16902e628aa00ec6eb008a126400e804f048a0a5417d8101024e0194042802f1881013e0278100803b045c02283bd003a0eac00b8383034a0f8c08981c0808b05b400b402380a200f200ec0510119005e00b801d0079005e00b82e7008605cc1ab401d802e05dc1734017803a00a401e83d10cfa0b3400e8029007a091c00b82552032008a00ec04500c60072022c03d04c2007600e82df00fe0b3400b82550d06100c7ff87911d1a3a44029829f02ae0c9404e8015008a0a0439082cf0bee0432029c05307e2005c12a836105c6090c1ab801505d90076166805307e2005c12a801d062609e414f809708060c040ab8fff16c60c9c74680750582027401e80a71d460a0203ac7970d7a1e54371831706c202dc011824b058a059a00ec075053e005c12a808b002a007406d408b80ea0a7c166805307e2005c12a8357008a022c0288403068e3ffc31d83610f221e4c3cb866b0de21af4164822b17fd01d603a8325059a014c1f8801704aa0d8404b8403060201fc7ff87931d1a1bc404e801506ae022c1648281036a067c390862903cd027618d832505da03fc05d407580ea055c14f4075813a0114028840306ae014c03a83f0813b005c12a80151d560bb414f828106120e141a9809c802f005c06b82cc802f032c02983f1019a0a7c13c80b9002e1e2c31c83630e0207a43bf8223035e0dbc33e811700fe0f0c16f80ac81af032c05c8fc3002d033611181af0539032e05c834701fe0b7414f40b9844606bc1b780d70805005e02983f10c7202e417680151eaa0d5c16e867d053e0b3400b804481731624326810d044606bc14e8639044606bc02983f1053e02e401e80cb059a0cd403a8356819700f402983f1002e0d7a05cc58908a60f42055ce211c222b6c70c405380a6032c05c8255022202aa05cc0cb02e200f403280b9019a036e04e82ec819b0d4401e80651e1d02760f5824d080616241b3809c81970d5c14080730502100c00a82ed0b1203fc01e83d101960954107844e819700f400a838f05d902ee2c486d70efe07ec422864881730bbc14f409b95b637d2045c12907e101d63758639068e05a400b82cd00c71244140401786c604a4171827900ca27dc09187910f2602d4060866b0de209540f482c906de1df2008c011002e018c02b858903ee03842d4900f077e230a008c01100c6036c1694063802e004400d808b008e16a455087910f2a3a4437181ab00c604ec49f86f71309018e06d8010802f004400d80170116011c2d484490052138c55087911d22018c4a689710652080c05389bd07820ad42c2852a80c7004400d80170116011c2d48203019e11243a980a9014a394a00bc011002e1a1c0584017918e05ac176401180220d740298341002e108c1ab8feb00ad004602b80170846014c1a080110f223a4437b835680230c8c7ff84150022063a029c051017600f200bc01b00a6005c1a0405386a20da403a80450052014c787835c80a7006c1ab834d014e00a41ad83510d5e1e4474882b50b0a08d410e8179082a07a42d8898d02ae0e32008c05300220da2029c01b0022018c1c880290892080c029406380360e44014808b0282011c1b68111184225c44de8981129a016e27081b680a7029c02d80f6802300440548063014a049c0a0809b0222016c029801b089219fc067847b1ca5014e0528053026a33e204dc0110152018c05284410d0e1144303803c802302a40a08063014a049c1bc801b07ca39640298449088202c42878cfd00220464666809b1a7d014e2288053022204d409140b180ea011c11b8f55019e0e1c06685a91a1901d632e8057808e015c029405f82ee265c4d080b9032d015e03a80570036088c276867b0286189c11b807f00be094203ac4ed0cf6006c0a18117072219ec06683870161014e023805300ea19f44af832280eb00f4130803d02ee0eca029c3b302da0d5a023c047019626a2023c35b008e25dc029898700ea270c34280cf08f609340d38e0b0052237203ac053130e03041b3804712ee01d44a9405386b6069c09d88dc808f254c023802902d62372023c01b01e2033c1a8835b020a112405383c101ee014c00c81070012011a083c01b01e2033c082835b0892029c07b8053020e3be403f41078d0e0d6a082c987018211ec46e80cd04a633c2078c2eb06b503be18d8f9881b71a0402083530c3e3c842ca8bad019e017c06683870b5a3432020c23b008200a412840cb82da254a020c323008212340a8801b06ea255416f895d061e06640e189668083006c340839f02a20dd40d6895912aa) (ReplayFast.packedGroup 6 0x53c6b780b31a650286190846c813f110c09b809d9a722b6c699406780ce08da04dc37b15361dbc54c402b8ede38d2001c02b000501b60368002805300a4001400f801e000a04bc76700050256068800281273c84001408d8406000a045c287000502261088002810b046c001408383aa000a040c20d000501ee0c1800280eb0fdc001407389ea000a034c4ed00050176224800280b71a04001404d8cf6000a023c4f90005011627b80028087138c001403d894e000a018c743004f0a94025843a800b000c01080a50036112400f8753000a00c40bf817b0b9e172400180a500361124271801f0086009c7288e531cb2084402b80e50afe2fc40678eb31d6a3b742228e570446013405386030bfe374407b8155016a0f640fa4005800600843a98011014a006c22480050b0a00f42e280271c9e394c72c869503ca077c70c800102be0dec0ff896c807b000c052801b0892007c018cdf1004f02a402140058006007c01380210ea60044052801b0892010c0548e4f1ca2001401e87710b5a394a002c00300421d4c00d8449014a010c0548e4f0062138c00f8005074200e4202815d07f6066c07b8715016a14243918459084e132c2d484ed008d00160018021008602a43a980a5003611242718e33000a039c204863103e100160018011014a006c224801f01ee33e43528001047601a405081e5017a02fc0b280f91c3200146bb8f451a71010e0088480807b03644be403b8d0e000a011c17100b9008624d8002802f35bc6bb8adb1afd00562508003802e05a403a803d000600ec124801700ea00f400f849f066a0054039828a802b01d401e80150222008c010845501061064208402189c201d401e801f0ef60cec00a83350222008420b8589039d00860db85ab1ffe0f1c3ca869b0182008201dc003002e01d4011803d0682015c27086eb06da044417b8415036e125421140038076000c02b80110cba0202001c075007a01cc00b8075007a007c011805b00060cd400a8fdf0632038c06e84a50516241c04983988007016c00b807b0c7213840218003094a049402283e307d60ef4620845706c604bc37b877f0d6a1a2c0e38166808701ec03a803d00860b84252810e80b7016c00a822680b7005c03a803d003e089c19a805a8077127c01d405b80ea008c06e82f305ea016c145403b802e015c1ae80850076108a042c07500463fac1a0403b80ea008c1a084e1069a015c06f801b00ea00f4053811701020d4400f8179071618cc24a400380ea00f400f803b00060202041c07500461154126841081030114375807b00ea00f400f83eb0482005c1a684e104320ef409782c3048a16a47f583bb02460e741f383a3016a16140f780a701ee01cc0bc80c280f7005c03a8023027901d60b5801680df3acc057406196663e9a028cdf715b637ba024c01f00fd00fe02880c8806f29943b78a66803b00dc00e801f01e615640a281310afa03b431a803f03b202040308631024a381a01fc01f01a6012200ec01d006e1124036807303ca006c31885590936061c01f80750b6e3ad42c0806e80eb01b42ac8579030e03a428685bb0b02045c01f806f81a210e2036c5590af63c1c34a8625001d007601b801d003e03cc2ac81450afa03b4069806f03ca0126024863100da381a030c01f02220184218406f806e15642bd8eb3022e054c23a401d80aa15640ec8081039215ec0888eb30332007201bc07b0afa03b401b806f00ea341456d8cfa80eb007c2be8083010a054c02a80f300ea3be40448cd71cb6062c6df408995b61cfc665849d1b61020e04d8e0080eb03b40a980830afa021402a80f301a608940448cd71c520dec0a7825d1a9636fc01a8fb31e8a01d424d844a811308940768153010601542be80f301a62b6c6658e1d06f6053c12e8d3d1b62398c01a8fb309f201d422540859bb62b6c6e94075803e112403a87f5019e1bac5ee8371094606ca03ac01f00e9020e00f801b089204d403ac0ef20021baa037c15300aa03cc076801f1bda33dc6638dcf1c86089439f86cf0d8a36cc6d68ef91c2a0dec72584f900de10547cd83b280df05a400b403780f6054c07980ed003e034c01b807500de37b467b8cc71b5a149c0fe808307ca2af4725406f803e00dc2b2808500aa15f407980ed01a6149456d8cfb1bea332c6d8809f1c3a36cc041837b0d920f9412e8eef0036088c0a78713121634f403782b9049e169203ac07509f239e2042c1d71b6d01ee2be80ed00f6362456d8cfb02ca35ea03dccf702ca35ca03acdbf003e38040798cd7026207f40dd406d9bbe342c66e8dc5044a0dec12e8e4a8093373470e8e151b4e378467a816f009101063a2871c805313e4007c00f02fa1fd200fc12d003e0104014806382e601b2029c46d0b1609d2010c0a500f5007e029806300420544020812b005206440b98169005e007c51940658c6a10ba010c06509da19ec0a1806308fa01040a38065033205040a8802080c7010423e806302e601d40448041005209b41238084811301040a3806509da19ec0cc814302820082042c16905da27d420c8a3280eb010403281730942099c0148a8304ce00a4020806303222a6c219804080c701d40318041025600a41368247010a099c0b482ed027e27d2042c02903c2010203ac06308fa0194020812b028e00a403a80850332))) (q (ReplayFast.packedGroup 6 0xc0108019007a002c000855d0c621894011801f00fa006c0ec800d05b202c47848091018e37fa005c0010c62002c008801b804200f40204011804200042ae8023007a005400c801b004a00440148149004d00460118001007a006403e8625002a006c01281df000600841d4855d0c5a00440a580a51a7211fc6a3402582423e9a00dc001007a006403e81df002a01840324019800218c4005c003001d000601e802100461d4c00d802b002e00040478018800300f401080230ea6015c0018001134600544d084570056005c02a80a909061cec34d8005014a16a442a88cf1992035404340018006008401e8481015202940158023002e002402a801b004200f41bd8e59001637c431580770416076c04f802505720ba4000402b807a00ac0018005046d00ae01180210ea6053400d401f803e078c03e40299ad2359c3ef8d64802f029400b4019829e0062013cd2b1a4e1f7c6944023800600f400e803d0006019c00f8015043e010c04480391f7a3c740ae806e803b001c0334003807601240014011802200746c18d151ade00046c285d908ce00b200ec02b0fbe3442008cd770056344a006c0b31af9000e03d8023007a01f400680030042004400a826503c600740148753004d0076010803d00fa078c00a80610ea60034001803d0042004400a822f1e3a006400d814b003a005c0c287df1af1008e01e803b001a008c03e402b818e0fb2013c11f0032006c1f6814b018e005a011c07f03a6009a006c03b007a00843a2814108ea12dc38e4003807a000c01080070081000e01d803d000601fc003826500f9000e003844d008a00f400a800d000601d4306884f1f161fd41ee83511e3a07142074003801a18740408021007601fc003803d002201f40e980270005003601d807f000e00f403e81d3004e020c0678007089a00ec03f803d0042004403e81e303a61d4c2b6800d0007008c01d807f000e00f403e826b03c6005403080028047033c0a78149004635aa001c021007a071402280730022000c014802b0106033c018402b805600bc3b48031804634bc0a68d1a805f00ec77e8075013201e4155402b8fea01d421540298076008400a8f1d1ec6141428087f50c6e01d430c40038b46000c0278d2c804f097c5da401d803212ac0a580a28013054c16d8f25006608ec004801f011a0f0200cc0190139006e00d80aa8017001c00f800b014e1f7c0c28df28037006c3ef81851c35006e70981b91c1d000e00d814d0006344c013801c8007006c0a68003003b34540238d1e8007006c001801d030a233407e400380b200e4001402783721f7c07e87551a2100760a68d10803300640dc81851a61006669d87df1a69004e00f8f78801f00f400280210ea6001c057400b800e007c0508df8800f005401e80050016003c03680930ab2001c014805d043603cc00f801d028a04c4029400f801e01740138007001600c4049821b0a2e00f401080b50055003e0238013001e007c7058df701da107c6794013803e0174003821b001603cc00985c519be393431a820107de01fc718837b01360f545674013801e004c73180ed0a8d004e007801f00ba001c10d800b01e639847248cdb01da18d4684807f1c5a026c0ec81df1bba062c6e1400f919a002e009800f003e011c00580ed006a011c039804500ba001c10d8013001e03cc00f801d072e33647238d0707de00bc1bf90270c0a02dc00c8036805f011c0768d07005e00de0b28d8a806b011c007801f1c05006600c804700ba054c16d8863000a12dc236402f82a61224056401380ba009c28b805d000e00a401a800f005e39ea007c05d000e086c00f800f006a009c014851700a21724009402980ba11940258f8c801f003c00e801f0b9e011c2be8050801f007c0148047001d00a600f80471cfa1724703400b801e39e2003c0071d66011c0058501005239ec28b802f9cbe03b420f8d068053007c0038eb3008e002c00785010052172470381930a2e0142014c01f000e3acc023800b001e140473e81930a2e004e7268adb1cc9003e00785c10b9e382a007ce7b0b8a380a005c04701e6007c298853308d615e404b800b0a62011c2bc801f01e611ac29b853500ba37147258cdd1c0e07f401b400b80ba116a003c007009a003c28f808500ea017408b803d043e00aa003c047008a007c3fa800700ba003c009837700d218fc28288eb065a0c7c199803f090e0b42003c55301e6007c00387f50a06017402380290116008401e82b7005e13041db80b700320474005402f8a0a18fc079801f00e2154c01487f5007a0adc01080470116001c04a800b800a0174017846d00c61dbc02d400780d218fc079805d003e0eb400480070c0a01c400580450995002e02e83ad0016141408b82d0816f01cc0228009000e0edc038837e816b007c07682d48057001402e802f00c611b4247802a816735d43ef8d86815f029472c80638152018a001c2c70005013e0b4804e815b040c3a0409f813e02b40c287df1cb902b671b81b91c89029e6f48deb0372379a04ec09d1a81028e6b681b91ae102866f88adb1bd1027e735819d1ca9016e6b681491a6100d6023805b0876145c205803b004200f431986310036028c00580350e82028404f40a3881618843198015007a008401d801b08da018c01780a10ede38fc7198e1108fe) (q (ReplayFast.packedGroup 2 0x87c021808900dd000e00380010c6a008401e8015000a000c03e801b05f20c2c00583a90ea6005c02f8f08800b00f40028009000218cc0074009800e000431a8021007a0054180830b0012047c005c75300d5001e0038001007a01f418580668007000401e801500fa0c1401240018002000c01e801c8003) (ReplayFast.packedGroup 0 0xc00380010c6a005400980c51e3a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23512 : (runProg 6 (evenMask 217) (s23512,get4 s23512 0) p23512).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1_H4_R1_H3_R1_H1_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1062 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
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
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1367 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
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
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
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
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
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
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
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
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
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
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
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
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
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
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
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
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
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
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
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
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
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
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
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
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6291 := (m.poolC false [10, 63] [60] 0 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6531 := (m.poolC false [27, 63] [60] 0 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h15 h16 h20 h39 h56 h64 h68 h78 h79 h80 h100 h103 h108 h120 h124
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u29 := Z1466
  have u93 := Z1467
  have u44 := (R u108 Z2242 108)
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u45 (R u39 (R u15 Z2397 15) 39) 45)
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u13 := (R u45 (R u29 (R u15 Z634 15) 29) 45)
  have good : Claims4 f s23512 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4148 u78 78),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1111,(R Z5113 u78 78),Z1111,Z1111⟩,⟨Z1963,Z6428,Z1963,Z1963⟩,⟨Z3015,Z7673,Z3015,Z3015⟩⟩,⟨⟨Z194,Z4466,Z194,Z194⟩,⟨(R u93 Z1286 93),(R Z5340 u20 20),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R (R Z2210 u44 44) u47 47),Z6614,(R (R Z2210 u44 44) u47 47),(R (R Z2210 u44 44) u47 47)⟩,(R u124 Z3302 124)⟩,⟨⟨(R u65 Z446 65),(R Z4794 u20 20),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u124 Z1452 124),Z5597,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u113 Z2506 113),Z7148,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3596⟩,⟨⟨(R u16 Z793 16),Z4973,(R u16 Z793 16),(R u16 Z793 16)⟩,⟨Z1645,Z6180,Z1645,Z1645⟩,⟨(R u113 Z2719 113),Z7372,(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3874⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4254 u20 20),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1147,(R Z5133 u78 78),Z1147,Z1147⟩,⟨(R (R u39 Z1998 39) u47 47),Z6478,(R (R u39 Z1998 39) u47 47),(R (R u39 Z1998 39) u47 47)⟩,⟨(R u124 (R u108 Z3084 108) 124),Z7706,(R u124 (R u108 Z3084 108) 124),(R u124 (R u108 Z3084 108) 124)⟩⟩,⟨⟨Z277,(R Z4567 u100 100),Z277,Z277⟩,⟨Z1330,(R (R Z5377 u20 20) u100 100),Z1330,Z1330⟩,⟨(R u124 (R u108 Z2280 108) 124),Z6678,(R u124 (R u108 Z2280 108) 124),(R u124 (R u108 Z2280 108) 124)⟩,Z3341⟩,⟨⟨Z509,Z4827,Z509,Z509⟩,⟨(R u93 Z1487 93),(R Z5756 u100 100),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u49 Z2523 49),Z7203,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3677⟩,⟨⟨Z921,Z5005,Z921,Z921⟩,⟨Z1712,(R Z6232 u64 64),Z1712,Z1712⟩,⟨(R Z2783 u120 120),Z7509,(R Z2783 u120 120),(R Z2783 u120 120)⟩,Z3990⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4322,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1198,(R Z5159 u78 78),Z1198,Z1198⟩,⟨(R u56 Z2046 56),(R Z6530 u64 64),(R u56 Z2046 56),(R u56 Z2046 56)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z7747 u64 64),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u39 (R u15 Z320 15) 39),Z4731,(R u39 (R u15 Z320 15) 39),(R u39 (R u15 Z320 15) 39)⟩,⟨Z1369,Z5437,Z1369,Z1369⟩,⟨(R u109 Z2322 109),Z6977,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3472⟩,⟨⟨(R Z561 u79 79),(R Z4908 u78 78),(R Z561 u79 79),(R Z561 u79 79)⟩,⟨(R u29 Z1504 29),Z6066,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u113 Z2557 113),Z7266,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3735⟩,⟨⟨Z969,Z5050,Z969,Z969⟩,⟨(R (R Z1813 u100 100) u103 103),Z6284,(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨(R u56 Z2841 56),Z7553,(R u56 Z2841 56),(R u56 Z2841 56)⟩,(R Z4060 u20 20)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4378,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1229,(R Z5316 u20 20),Z1229,Z1229⟩,⟨Z2144,(R Z6568 u64 64),Z2144,Z2144⟩,⟨(R (R Z3234 u47 47) u64 64),Z7787,(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩⟩,⟨⟨(R u16 Z368 16),(R Z4753 u78 78),(R u16 Z368 16),(R u16 Z368 16)⟩,⟨Z1414,Z5493,Z1414,Z1414⟩,⟨(R u45 Z2339 45),Z7041,(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3538⟩,⟨⟨(R u16 Z682 16),(R Z4943 u20 20),(R u16 Z682 16),(R u16 Z682 16)⟩,⟨(R u29 Z1564 29),Z6128,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2612 113),Z7341,(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3823⟩,⟨⟨(R u68 Z1032 68),(R Z5091 u78 78),(R u68 Z1032 68),(R u68 Z1032 68)⟩,⟨(R u109 Z1917 109),Z6372,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2946,Z7638,Z2946,Z2946⟩,Z4114⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4163 u78 78),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1120,(R (R Z5117 u78 78) u100 100),Z1120,Z1120⟩,⟨Z1972,Z6440,Z1972,Z1972⟩,⟨(R u124 Z3026 124),Z7682,(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨(R u65 Z239 65),Z4510,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1307,(R Z5346 u20 20),Z1307,Z1307⟩,⟨(R u108 Z2219 108),(R Z6628 u64 64),(R u108 Z2219 108),(R u108 Z2219 108)⟩,(R Z3314 u120 120)⟩,⟨⟨Z462,(R Z4803 u100 100),Z462,Z462⟩,⟨Z1456,(R Z5616 u100 100),Z1456,Z1456⟩,⟨(R u113 Z2510 113),Z7163,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3620⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4979,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R Z1655 u80 80),Z6194,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u56 Z2749 56),Z7383,(R u56 Z2749 56),(R u56 Z2749 56)⟩,Z3878⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4262 u20 20),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1158,(R Z5139 u78 78),Z1158,Z1158⟩,⟨Z2030,(R Z6492 u64 64),Z2030,Z2030⟩,⟨(R u124 Z3089 124),Z7718,(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨(R Z294 u78 78),Z4602,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1349,(R Z5397 u20 20),Z1349,Z1349⟩,⟨(R u108 (R Z2290 u100 100) 108),(R Z6698 u64 64),(R u108 (R Z2290 u100 100) 108),(R u108 (R Z2290 u100 100) 108)⟩,Z3378⟩,⟨⟨(R u15 Z518 15),Z4854,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u93 Z1491 93),Z5842,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u49 Z2529 49),Z7239,(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3686⟩,⟨⟨Z927,Z5011,Z927,Z927⟩,⟨Z1737,Z6248,Z1737,Z1737⟩,⟨(R u56 (R u39 Z2795 39) 56),Z7520,(R u56 (R u39 Z2795 39) 56),(R u56 (R u39 Z2795 39) 56)⟩,Z4006⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4332 u100 100),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1203,(R Z5172 u78 78),Z1203,Z1203⟩,⟨Z2071,Z6536,Z2071,Z2071⟩,⟨(R Z3180 u64 64),Z7759,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R (R Z348 u79 79) u103 103),Z4737,(R (R Z348 u79 79) u103 103),(R (R Z348 u79 79) u103 103)⟩,⟨Z1381,Z5443,Z1381,Z1381⟩,⟨(R u109 Z2326 109),Z7001,(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3493⟩,⟨⟨(R u16 Z566 16),(R Z4912 u78 78),(R u16 Z566 16),(R u16 Z566 16)⟩,⟨(R u29 Z1508 29),Z6080,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u49 Z2576 49),(R Z7271 u64 64),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3741⟩,⟨⟨Z985,(R (R Z5075 u20 20) u78 78),Z985,Z985⟩,⟨Z1819,(R Z6292 u64 64),Z1819,Z1819⟩,⟨(R u56 Z2847 56),Z7576,(R u56 Z2847 56),(R u56 Z2847 56)⟩,Z4070⟩⟩,⟨⟨⟨(R u68 Z173 68),Z4388,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1235,(R Z5321 u20 20),Z1235,Z1235⟩,⟨(R Z2157 u44 44),Z6580,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨Z3246,Z7804,Z3246,Z3246⟩⟩,⟨⟨Z382,(R Z4757 u78 78),Z382,Z382⟩,⟨(R (R Z1437 u20 20) u60 60),Z5508,(R (R Z1437 u20 20) u60 60),(R (R Z1437 u20 20) u60 60)⟩,⟨(R u109 Z2363 109),Z7091,(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3546⟩,⟨⟨(R u16 (R u15 Z778 15) 16),Z4952,(R u16 (R u15 Z778 15) 16),(R u16 (R u15 Z778 15) 16)⟩,⟨(R u29 Z1568 29),Z6136,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2616 113),Z7345,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3830⟩,⟨⟨Z1042,(R Z5096 u78 78),Z1042,Z1042⟩,⟨Z1936,Z6386,Z1936,Z1936⟩,⟨(R u124 Z2973 124),Z7644,(R u124 Z2973 124),(R u124 Z2973 124)⟩,(R (R Z4126 u20 20) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4171 u78 78),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1137,(R Z5122 u78 78),Z1137,Z1137⟩,⟨Z1976,Z6456,Z1976,Z1976⟩,⟨(R u124 Z3032 124),Z7689,(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨Z261,Z4520,Z261,Z261⟩,⟨Z1316,(R Z5356 u20 20),Z1316,Z1316⟩,⟨(R u108 Z2225 108),Z6660,(R u108 Z2225 108),(R u108 Z2225 108)⟩,Z3320⟩,⟨⟨Z475,Z4815,Z475,Z475⟩,⟨(R u29 Z1468 29),Z5658,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u113 Z2514 113),Z7178,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3647⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4985,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6202,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2769,Z7493,Z2769,Z2769⟩,Z3882⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4276 u20 20) u100 100),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1172,(R Z5146 u78 78),Z1172,Z1172⟩,⟨(R u39 Z2034 39),Z6502,(R u39 Z2034 39),(R u39 Z2034 39)⟩,⟨(R u124 (R u108 Z3095 108) 124),(R Z7729 u64 64),(R u124 (R u108 Z3095 108) 124),(R u124 (R u108 Z3095 108) 124)⟩⟩,⟨⟨(R Z298 u78 78),Z4655,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1356,(R Z5407 u20 20),Z1356,Z1356⟩,⟨(R (R u45 (R Z2312 u13 13) 45) u47 47),(R Z6712 u64 64),(R (R u45 (R Z2312 u13 13) 45) u47 47),(R (R u45 (R Z2312 u13 13) 45) u47 47)⟩,Z3456⟩,⟨⟨Z536,Z4871,Z536,Z536⟩,⟨(R u93 Z1495 93),Z5935,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u113 Z2549 113),Z7248,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3710⟩,⟨⟨Z933,Z5024,Z933,Z933⟩,⟨(R Z1762 u100 100),Z6258,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u39 Z2807 39),Z7534,(R u39 Z2807 39),(R u39 Z2807 39)⟩,Z4030⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4350,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u56 Z1210 56),(R Z5178 u78 78),(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨(R (R (R Z2081 u100 100) u103 103) u120 120),Z6548,(R (R (R Z2081 u100 100) u103 103) u120 120),(R (R (R Z2081 u100 100) u103 103) u120 120)⟩,⟨Z3195,Z7771,Z3195,Z3195⟩⟩,⟨⟨(R (R Z352 u79 79) u103 103),(R Z4741 u100 100),(R (R Z352 u79 79) u103 103),(R (R Z352 u79 79) u103 103)⟩,⟨Z1406,Z5459,Z1406,Z1406⟩,⟨(R u45 Z2331 45),Z7011,(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3503⟩,⟨⟨(R u68 Z593 68),(R Z4919 u78 78),(R u68 Z593 68),(R u68 Z593 68)⟩,⟨(R u93 Z1528 93),(R Z6098 u64 64),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u49 Z2588 49),(R Z7289 u64 64),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3762⟩,⟨⟨Z1019,(R (R Z5081 u20 20) u78 78),Z1019,Z1019⟩,⟨(R (R Z1840 u4 4) u44 44),Z6356,(R (R Z1840 u4 4) u44 44),(R (R Z1840 u4 4) u44 44)⟩,⟨(R u56 Z2856 56),Z7597,(R u56 Z2856 56),(R u56 Z2856 56)⟩,Z4079⟩⟩,⟨⟨⟨(R u68 Z181 68),Z4414,(R u68 Z181 68),(R u68 Z181 68)⟩,⟨Z1244,(R Z5329 u20 20),Z1244,Z1244⟩,⟨(R u108 Z2175 108),Z6588,(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨Z3261,Z7809,Z3261,Z3261⟩⟩,⟨⟨(R u68 Z391 68),(R Z4762 u78 78),(R u68 Z391 68),(R u68 Z391 68)⟩,⟨(R u124 Z1443 124),(R Z5546 u100 100),(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨Z2435,Z7114,Z2435,Z2435⟩,Z3575⟩,⟨⟨(R u16 (R u15 Z782 15) 16),Z4960,(R u16 (R u15 Z782 15) 16),(R u16 (R u15 Z782 15) 16)⟩,⟨(R u93 Z1583 93),Z6148,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u56 Z2634 56),Z7356,(R u56 Z2634 56),(R u56 Z2634 56)⟩,Z3850⟩,⟨⟨(R u93 Z1076 93),(R Z5102 u78 78),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1945,Z6402,Z1945,Z1945⟩,⟨(R u124 Z2984 124),Z7652,(R u124 Z2984 124),(R u124 Z2984 124)⟩,(R Z4132 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4184 u78 78),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1143,(R (R Z5128 u78 78) u100 100),Z1143,Z1143⟩,⟨(R u39 Z1987 39),Z6464,(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨Z3051,Z7697,Z3051,Z3051⟩⟩,⟨⟨Z268,Z4547,Z268,Z268⟩,⟨Z1322,(R Z5364 u20 20),Z1322,Z1322⟩,⟨(R u124 (R u108 Z2271 108) 124),(R Z6670 u64 64),(R u124 (R u108 Z2271 108) 124),(R u124 (R u108 Z2271 108) 124)⟩,Z3333⟩,⟨⟨Z501,Z4821,Z501,Z501⟩,⟨(R u29 (R Z1483 u13 13) 29),Z5733,(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨(R u113 Z2518 113),Z7183,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3656⟩,⟨⟨(R Z906 u20 20),Z4997,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6214,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2779,Z7503,Z2779,Z2779⟩,Z3886⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z4310 u20 20),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1193,(R (R Z5152 u78 78) u100 100),Z1193,Z1193⟩,⟨(R u56 (R u39 Z2038 39) 56),Z6516,(R u56 (R u39 Z2038 39) 56),(R u56 (R u39 Z2038 39) 56)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z7742,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u39 (R u15 Z309 15) 39),Z4703,(R u39 (R u15 Z309 15) 39),(R u39 (R u15 Z309 15) 39)⟩,⟨Z1360,Z5431,Z1360,Z1360⟩,⟨(R u109 Z2317 109),Z6948,(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3463⟩,⟨⟨Z548,Z4897,Z548,Z548⟩,⟨(R u93 Z1499 93),Z6046,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u113 Z2553 113),Z7257,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3719⟩,⟨⟨(R Z959 u20 20),Z5040,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R u39 Z1782 39),Z6270,(R u39 Z1782 39),(R u39 Z1782 39)⟩,⟨(R Z2835 u120 120),Z7543,(R Z2835 u120 120),(R Z2835 u120 120)⟩,(R Z4050 u78 78)⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z4364,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u56 Z1217 56),(R Z5186 u78 78),(R u56 Z1217 56),(R u56 Z1217 56)⟩,⟨(R u109 Z2116 109),Z6558,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z3208,(R Z7775 u64 64),Z3208,Z3208⟩⟩,⟨⟨(R u16 Z361 16),Z4746,(R u16 Z361 16),(R u16 Z361 16)⟩,⟨Z1410,Z5476,Z1410,Z1410⟩,⟨(R u45 Z2335 45),(R Z7026 u64 64),(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3528⟩,⟨⟨(R u108 (R u68 Z606 68) 108),(R Z4939 u20 20),(R u108 (R u68 Z606 68) 108),(R u108 (R u68 Z606 68) 108)⟩,⟨(R u93 Z1535 93),Z6118,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2602 113),Z7312,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3774⟩,⟨⟨(R u68 Z1025 68),(R (R Z5087 u20 20) u78 78),(R u68 Z1025 68),(R u68 Z1025 68)⟩,⟨(R u45 (R u39 Z1885 39) 45),Z6366,(R u45 (R u39 Z1885 39) 45),(R u45 (R u39 Z1885 39) 45)⟩,⟨(R u49 Z2895 49),(R Z7611 u64 64),(R u49 Z2895 49),(R u49 Z2895 49)⟩,Z4095⟩⟩,⟨⟨⟨(R (R u68 Z190 68) u100 100),Z4450,(R (R u68 Z190 68) u100 100),(R (R u68 Z190 68) u100 100)⟩,⟨(R u29 Z1255 29),(R Z5334 u20 20),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2182,Z6606,Z2182,Z2182⟩,⟨Z3294,(R Z7836 u64 64),Z3294,Z3294⟩⟩,⟨⟨Z406,(R Z4784 u20 20),Z406,Z406⟩,⟨(R u124 Z1448 124),(R Z5588 u100 100),(R u124 Z1448 124),(R u124 Z1448 124)⟩,⟨(R u108 Z2478 108),Z7137,(R u108 Z2478 108),(R u108 Z2478 108)⟩,Z3589⟩,⟨⟨(R u16 (R u15 Z786 15) 16),Z4966,(R u16 (R u15 Z786 15) 16),(R u16 (R u15 Z786 15) 16)⟩,⟨Z1606,Z6164,Z1606,Z1606⟩,⟨(R u124 Z2669 124),Z7364,(R u124 Z2669 124),(R u124 Z2669 124)⟩,Z3861⟩,⟨⟨Z1096,(R Z5106 u78 78),Z1096,Z1096⟩,⟨Z1951,Z6416,Z1951,Z1951⟩,⟨Z2990,Z7661,Z2990,Z2990⟩,(R Z4142 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4151 u78 78) u100 100),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1114,(R Z5114 u78 78),Z1114,Z1114⟩,⟨Z1966,Z6430,Z1966,Z1966⟩,⟨Z3018,(R Z7677 u64 64),Z3018,Z3018⟩⟩,⟨⟨(R u1 Z195 1),Z4494,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u93 Z1287 93),(R Z5341 u20 20),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R (R Z2211 u44 44) u47 47),Z6616,(R (R Z2211 u44 44) u47 47),(R (R Z2211 u44 44) u47 47)⟩,(R u124 Z3303 124)⟩,⟨⟨(R u65 Z447 65),Z4799,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1453,Z5601,Z1453,Z1453⟩,⟨(R u113 Z2507 113),(R Z7151 u64 64),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3613⟩,⟨⟨(R u16 Z803 16),Z4974,(R u16 Z803 16),(R u16 Z803 16)⟩,⟨Z1647,Z6184,Z1647,Z1647⟩,⟨(R u113 Z2726 113),Z7374,(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z3875⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4256 u20 20),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1148,(R Z5136 u78 78),Z1148,Z1148⟩,⟨(R (R u39 Z1999 39) u47 47),Z6480,(R (R u39 Z1999 39) u47 47),(R (R u39 Z1999 39) u47 47)⟩,⟨(R u124 Z3085 124),Z7707,(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩,⟨⟨Z283,(R Z4583 u100 100),Z283,Z283⟩,⟨Z1335,(R Z5384 u20 20),Z1335,Z1335⟩,⟨(R u108 Z2281 108),Z6680,(R u108 Z2281 108),(R u108 Z2281 108)⟩,Z3372⟩,⟨⟨(R Z510 u78 78),Z4831,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u93 Z1488 93),(R Z5781 u100 100),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u49 Z2524 49),Z7207,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3680⟩,⟨⟨Z922,Z5006,Z922,Z922⟩,⟨Z1723,Z6238,Z1723,Z1723⟩,⟨(R Z2784 u120 120),(R Z7511 u64 64),(R Z2784 u120 120),(R Z2784 u120 120)⟩,Z3992⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4326,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1199,(R Z5160 u78 78),Z1199,Z1199⟩,⟨(R u56 Z2047 56),(R Z6531 u64 64),(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7754,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z329,(R Z4733 u78 78),Z329,Z329⟩,⟨Z1370,Z5438,Z1370,Z1370⟩,⟨(R u109 Z2323 109),Z6987,(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3488⟩,⟨⟨Z562,(R Z4909 u78 78),Z562,Z562⟩,⟨(R u29 Z1505 29),Z6068,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2558 113),Z7267,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3737⟩,⟨⟨Z979,Z5056,Z979,Z979⟩,⟨(R (R Z1814 u100 100) u103 103),Z6286,(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨(R u56 Z2843 56),Z7557,(R u56 Z2843 56),(R u56 Z2843 56)⟩,Z4062⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4380,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1230,(R (R Z5317 u20 20) u100 100),Z1230,Z1230⟩,⟨Z2145,Z6570,Z2145,Z2145⟩,⟨(R (R Z3235 u47 47) u64 64),(R Z7790 u64 64),(R (R Z3235 u47 47) u64 64),(R (R Z3235 u47 47) u64 64)⟩⟩,⟨⟨Z369,(R Z4754 u78 78),Z369,Z369⟩,⟨Z1416,Z5494,Z1416,Z1416⟩,⟨(R u109 Z2357 109),Z7056,(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3540⟩,⟨⟨(R Z696 u13 13),(R Z4947 u20 20),(R Z696 u13 13),(R Z696 u13 13)⟩,⟨(R u29 (R u15 Z1565 15) 29),Z6130,(R u29 (R u15 Z1565 15) 29),(R u29 (R u15 Z1565 15) 29)⟩,⟨(R u113 Z2613 113),(R Z7342 u64 64),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3826⟩,⟨⟨(R u68 Z1034 68),(R (R Z5092 u78 78) u100 100),(R u68 Z1034 68),(R u68 Z1034 68)⟩,⟨(R Z1920 u103 103),Z6378,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2953,Z7641,Z2953,Z2953⟩,Z4115⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4164 u78 78),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1128,(R Z5118 u78 78),Z1128,Z1128⟩,⟨Z1973,Z6444,Z1973,Z1973⟩,⟨(R u124 Z3029 124),(R Z7684 u64 64),(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨Z244,Z4511,Z244,Z244⟩,⟨Z1309,(R Z5347 u20 20),Z1309,Z1309⟩,⟨(R u108 Z2222 108),Z6654,(R u108 Z2222 108),(R u108 Z2222 108)⟩,Z3317⟩,⟨⟨Z469,Z4804,Z469,Z469⟩,⟨(R u124 Z1457 124),Z5618,(R u124 Z1457 124),(R u124 Z1457 124)⟩,⟨(R u113 Z2511 113),(R Z7166 u64 64),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3633⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4980,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R Z1656 u80 80),Z6196,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u56 Z2750 56),(R Z7387 u64 64),(R u56 Z2750 56),(R u56 Z2750 56)⟩,Z3879⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4266 u20 20),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1160,(R Z5141 u78 78),Z1160,Z1160⟩,⟨(R u39 Z2031 39),Z6494,(R u39 Z2031 39),(R u39 Z2031 39)⟩,⟨(R u124 (R u108 Z3090 108) 124),(R Z7722 u64 64),(R u124 (R u108 Z3090 108) 124),(R u124 (R u108 Z3090 108) 124)⟩⟩,⟨⟨(R Z295 u78 78),Z4616,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1353,(R Z5398 u20 20),Z1353,Z1353⟩,⟨(R u45 Z2299 45),(R Z6700 u64 64),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3427⟩,⟨⟨(R u15 Z519 15),(R Z4859 u100 100),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u93 Z1492 93),Z5845,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u49 Z2530 49),Z7240,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3688⟩,⟨⟨Z930,(R Z5016 u100 100),Z930,Z930⟩,⟨(R Z1759 u100 100),Z6252,(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R u56 Z2796 56),Z7523,(R u56 Z2796 56),(R u56 Z2796 56)⟩,Z4008⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4334,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1204,(R Z5173 u78 78),Z1204,Z1204⟩,⟨(R (R (R Z2077 u100 100) u103 103) u120 120),Z6538,(R (R (R Z2077 u100 100) u103 103) u120 120),(R (R (R Z2077 u100 100) u103 103) u120 120)⟩,⟨(R Z3181 u64 64),(R Z7762 u64 64),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R Z349 u103 103),Z4738,(R Z349 u103 103),(R Z349 u103 103)⟩,⟨Z1386,Z5448,Z1386,Z1386⟩,⟨(R u109 Z2328 109),Z7004,(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3495⟩,⟨⟨Z568,(R Z4914 u78 78),Z568,Z568⟩,⟨(R u29 Z1509 29),Z6082,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u49 Z2577 49),Z7278,(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3756⟩,⟨⟨Z986,(R (R Z5076 u20 20) u78 78),Z986,Z986⟩,⟨Z1821,Z6350,Z1821,Z1821⟩,⟨(R u56 Z2850 56),(R Z7577 u64 64),(R u56 Z2850 56),(R u56 Z2850 56)⟩,Z4074⟩⟩,⟨⟨⟨(R u68 Z175 68),Z4402,(R u68 Z175 68),(R u68 Z175 68)⟩,⟨Z1238,(R Z5322 u20 20),Z1238,Z1238⟩,⟨(R Z2158 u44 44),Z6582,(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨Z3258,Z7805,Z3258,Z3258⟩⟩,⟨⟨(R u68 Z385 68),(R (R Z4758 u78 78) u100 100),(R u68 Z385 68),(R u68 Z385 68)⟩,⟨(R (R Z1438 u20 20) u60 60),Z5521,(R (R Z1438 u20 20) u60 60),(R (R Z1438 u20 20) u60 60)⟩,⟨(R u109 Z2409 109),Z7095,(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3547⟩,⟨⟨(R u16 (R u15 Z779 15) 16),Z4954,(R u16 (R u15 Z779 15) 16),(R u16 (R u15 Z779 15) 16)⟩,⟨(R u29 (R u15 Z1569 15) 29),Z6138,(R u29 (R u15 Z1569 15) 29),(R u29 (R u15 Z1569 15) 29)⟩,⟨(R u113 Z2617 113),Z7349,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3843⟩,⟨⟨(R u29 Z1044 29),(R Z5097 u78 78),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1937,Z6392,Z1937,Z1937⟩,⟨(R u124 Z2976 124),Z7646,(R u124 Z2976 124),(R u124 Z2976 124)⟩,(R (R Z4128 u20 20) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4172 u78 78),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1139,(R Z5125 u78 78),Z1139,Z1139⟩,⟨(R u39 Z1981 39),Z6458,(R u39 Z1981 39),(R u39 Z1981 39)⟩,⟨(R u124 Z3033 124),Z7691,(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨Z262,Z4534,Z262,Z262⟩,⟨Z1317,(R Z5357 u20 20),Z1317,Z1317⟩,⟨Z2235,Z6662,Z2235,Z2235⟩,Z3324⟩,⟨⟨Z478,(R Z4816 u100 100),Z478,Z478⟩,⟨(R u29 Z1469 29),Z5696,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u113 Z2515 113),Z7179,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3649⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4986,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6204,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2770,(R Z7500 u64 64),Z2770,Z2770⟩,Z3883⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z4294 u20 20),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1180,(R Z5147 u78 78),Z1180,Z1180⟩,⟨(R u39 Z2035 39),Z6504,(R u39 Z2035 39),(R u39 Z2035 39)⟩,⟨(R u124 (R u108 Z3097 108) 124),Z7733,(R u124 (R u108 Z3097 108) 124),(R u124 (R u108 Z3097 108) 124)⟩⟩,⟨⟨(R Z299 u78 78),Z4687,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1357,(R Z5410 u20 20),Z1357,Z1357⟩,⟨(R u109 Z2313 109),Z6889,(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3458⟩,⟨⟨Z541,Z4884,Z541,Z541⟩,⟨(R u93 Z1496 93),Z6030,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u113 Z2550 113),Z7249,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3712⟩,⟨⟨Z934,Z5027,Z934,Z934⟩,⟨Z1765,Z6260,Z1765,Z1765⟩,⟨Z2828,Z7540,Z2828,Z2828⟩,Z4031⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z4351,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u56 Z1211 56),(R Z5181 u78 78),(R u56 Z1211 56),(R u56 Z1211 56)⟩,⟨(R (R Z2082 u100 100) u120 120),Z6550,(R (R Z2082 u100 100) u120 120),(R (R Z2082 u100 100) u120 120)⟩,⟨Z3205,Z7772,Z3205,Z3205⟩⟩,⟨⟨Z353,Z4742,Z353,Z353⟩,⟨Z1407,(R Z5464 u100 100),Z1407,Z1407⟩,⟨(R u45 Z2332 45),Z7012,(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3505⟩,⟨⟨(R u108 (R u68 Z600 68) 108),(R Z4920 u78 78),(R u108 (R u68 Z600 68) 108),(R u108 (R u68 Z600 68) 108)⟩,⟨(R u93 Z1530 93),(R Z6100 u64 64),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u49 Z2589 49),(R Z7291 u64 64),(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3763⟩,⟨⟨(R u68 Z1021 68),(R (R Z5082 u20 20) u78 78),(R u68 Z1021 68),(R u68 Z1021 68)⟩,⟨(R Z1841 u4 4),Z6360,(R Z1841 u4 4),(R Z1841 u4 4)⟩,⟨(R u56 Z2859 56),Z7600,(R u56 Z2859 56),(R u56 Z2859 56)⟩,Z4080⟩⟩,⟨⟨⟨(R u68 Z184 68),Z4418,(R u68 Z184 68),(R u68 Z184 68)⟩,⟨(R Z1250 u120 120),(R (R Z5330 u20 20) u100 100),(R Z1250 u120 120),(R Z1250 u120 120)⟩,⟨(R u108 Z2176 108),Z6592,(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨Z3263,(R Z7811 u64 64),Z3263,Z3263⟩⟩,⟨⟨(R u68 Z392 68),(R Z4763 u78 78),(R u68 Z392 68),(R u68 Z392 68)⟩,⟨Z1444,Z5579,Z1444,Z1444⟩,⟨(R (R (R Z2456 u44 44) u47 47) u64 64),(R Z7117 u64 64),(R (R (R Z2456 u44 44) u47 47) u64 64),(R (R (R Z2456 u44 44) u47 47) u64 64)⟩,Z3581⟩,⟨⟨(R u16 (R u15 Z783 15) 16),Z4961,(R u16 (R u15 Z783 15) 16),(R u16 (R u15 Z783 15) 16)⟩,⟨(R u93 Z1590 93),Z6150,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u56 Z2640 56),Z7357,(R u56 Z2640 56),(R u56 Z2640 56)⟩,Z3854⟩,⟨⟨(R u93 Z1077 93),(R Z5103 u78 78),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1947,Z6408,Z1947,Z1947⟩,⟨(R u124 Z2985 124),Z7654,(R u124 Z2985 124),(R u124 Z2985 124)⟩,(R Z4134 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4186 u78 78),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1144,(R Z5129 u78 78),Z1144,Z1144⟩,⟨(R u39 Z1990 39),Z6470,(R u39 Z1990 39),(R u39 Z1990 39)⟩,⟨(R u124 Z3079 124),Z7699,(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨Z269,Z4551,Z269,Z269⟩,⟨Z1323,(R Z5366 u20 20),Z1323,Z1323⟩,⟨(R u124 (R u108 Z2274 108) 124),(R Z6672 u64 64),(R u124 (R u108 Z2274 108) 124),(R u124 (R u108 Z2274 108) 124)⟩,Z3335⟩,⟨⟨(R Z506 u78 78),Z4824,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R u93 Z1484 93),Z5738,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u113 Z2519 113),Z7184,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3671⟩,⟨⟨(R Z907 u20 20),Z5000,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6222,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2780,Z7504,Z2780,Z2780⟩,(R Z3978 u78 78)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4314,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1195,(R (R Z5155 u78 78) u100 100),Z1195,Z1195⟩,⟨(R u56 (R u39 Z2040 39) 56),Z6520,(R u56 (R u39 Z2040 39) 56),(R u56 (R u39 Z2040 39) 56)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z7743,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R u39 Z310 39),Z4706,(R u39 Z310 39),(R u39 Z310 39)⟩,⟨Z1364,Z5432,Z1364,Z1364⟩,⟨(R u109 Z2319 109),Z6951,(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3464⟩,⟨⟨Z554,(R (R Z4905 u20 20) u78 78),Z554,Z554⟩,⟨Z1500,Z6050,Z1500,Z1500⟩,⟨(R u113 Z2554 113),Z7259,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3721⟩,⟨⟨(R Z960 u20 20),Z5042,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R u39 Z1783 39),Z6272,(R u39 Z1783 39),(R u39 Z1783 39)⟩,⟨(R (R Z2836 u103 103) u120 120),Z7544,(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩,(R Z4051 u78 78)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4366,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u56 Z1221 56),(R Z5192 u78 78),(R u56 Z1221 56),(R u56 Z1221 56)⟩,⟨(R u109 Z2122 109),Z6560,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z3209,Z7782,Z3209,Z3209⟩⟩,⟨⟨(R u16 Z362 16),Z4749,(R u16 Z362 16),(R u16 Z362 16)⟩,⟨Z1411,Z5479,Z1411,Z1411⟩,⟨(R u45 Z2336 45),Z7027,(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3531⟩,⟨⟨(R u108 (R u68 Z611 68) 108),(R Z4940 u20 20),(R u108 (R u68 Z611 68) 108),(R u108 (R u68 Z611 68) 108)⟩,⟨Z1553,Z6120,Z1553,Z1553⟩,⟨(R u113 Z2603 113),Z7318,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3793⟩,⟨⟨(R u68 Z1027 68),(R Z5088 u78 78),(R u68 Z1027 68),(R u68 Z1027 68)⟩,⟨(R u45 (R u39 Z1886 39) 45),Z6368,(R u45 (R u39 Z1886 39) 45),(R u45 (R u39 Z1886 39) 45)⟩,⟨(R u113 Z2921 113),Z7618,(R u113 Z2921 113),(R u113 Z2921 113)⟩,Z4098⟩⟩,⟨⟨⟨(R (R u68 Z191 68) u100 100),Z4451,(R (R u68 Z191 68) u100 100),(R (R u68 Z191 68) u100 100)⟩,⟨(R u29 Z1260 29),(R Z5335 u20 20),(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z2187,Z6608,Z2187,Z2187⟩,⟨(R u124 Z3296 124),(R Z7839 u64 64),(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4785 u20 20),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u124 Z1449 124),Z5591,(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R Z2485 u80 80),Z7140,(R Z2485 u80 80),(R Z2485 u80 80)⟩,Z3591⟩,⟨⟨(R u16 (R u15 Z787 15) 16),Z4967,(R u16 (R u15 Z787 15) 16),(R u16 (R u15 Z787 15) 16)⟩,⟨(R u16 Z1623 16),(R Z6168 u64 64),(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨(R (R Z2677 u100 100) u120 120),Z7365,(R (R Z2677 u100 100) u120 120),(R (R Z2677 u100 100) u120 120)⟩,Z3866⟩,⟨⟨Z1101,(R Z5108 u78 78),Z1101,Z1101⟩,⟨Z1956,Z6418,Z1956,Z1956⟩,⟨Z2997,Z7662,Z2997,Z2997⟩,(R Z4143 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z4156 u78 78),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1117,(R Z5115 u78 78),Z1117,Z1117⟩,⟨Z1969,Z6434,Z1969,Z1969⟩,⟨(R Z3021 u60 60),Z7678,(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩,⟨⟨(R u65 Z221 65),Z4495,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u93 Z1292 93),(R (R Z5342 u20 20) u100 100),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R (R Z2212 u44 44) u47 47),Z6620,(R (R Z2212 u44 44) u47 47),(R (R Z2212 u44 44) u47 47)⟩,Z3306⟩,⟨⟨Z455,Z4800,Z455,Z455⟩,⟨(R u124 Z1454 124),Z5603,(R u124 Z1454 124),(R u124 Z1454 124)⟩,⟨(R u113 Z2508 113),Z7158,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3614⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4977,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1653 u80 80),Z6186,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨Z2734,Z7375,Z2734,Z2734⟩,Z3876⟩⟩,⟨⟨⟨Z35,(R Z4258 u20 20),Z35,Z35⟩,⟨Z1154,(R Z5137 u78 78),Z1154,Z1154⟩,⟨(R (R u39 Z2001 39) u47 47),Z6482,(R (R u39 Z2001 39) u47 47),(R (R u39 Z2001 39) u47 47)⟩,⟨(R u124 (R u108 Z3086 108) 124),Z7708,(R u124 (R u108 Z3086 108) 124),(R u124 (R u108 Z3086 108) 124)⟩⟩,⟨⟨Z285,(R Z4587 u100 100),Z285,Z285⟩,⟨Z1344,(R Z5385 u20 20),Z1344,Z1344⟩,⟨(R u124 (R u108 Z2284 108) 124),(R Z6688 u64 64),(R u124 (R u108 Z2284 108) 124),(R u124 (R u108 Z2284 108) 124)⟩,Z3375⟩,⟨⟨(R Z511 u78 78),Z4833,(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R u93 Z1489 93),(R Z5782 u100 100),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u49 Z2525 49),(R Z7237 u64 64),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3682⟩,⟨⟨Z924,Z5007,Z924,Z924⟩,⟨Z1735,Z6244,Z1735,Z1735⟩,⟨(R Z2786 u120 120),Z7514,(R Z2786 u120 120),(R Z2786 u120 120)⟩,Z3994⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4328,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1200,(R Z5163 u78 78),Z1200,Z1200⟩,⟨(R u56 Z2049 56),(R Z6532 u64 64),(R u56 Z2049 56),(R u56 Z2049 56)⟩,⟨Z3158,Z7756,Z3158,Z3158⟩⟩,⟨⟨Z332,(R Z4735 u20 20),Z332,Z332⟩,⟨Z1374,Z5441,Z1374,Z1374⟩,⟨(R u109 Z2324 109),(R Z6991 u64 64),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3489⟩,⟨⟨(R Z563 u79 79),(R Z4910 u78 78),(R Z563 u79 79),(R Z563 u79 79)⟩,⟨(R u29 Z1506 29),Z6070,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨Z2574,Z7268,Z2574,Z2574⟩,Z3738⟩,⟨⟨Z980,(R (R Z5073 u20 20) u78 78),Z980,Z980⟩,⟨(R Z1815 u100 100),Z6288,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u56 Z2844 56),(R Z7560 u64 64),(R u56 Z2844 56),(R u56 Z2844 56)⟩,Z4064⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4382 u100 100),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1232,(R Z5318 u20 20),Z1232,Z1232⟩,⟨Z2154,Z6572,Z2154,Z2154⟩,⟨(R Z3237 u47 47),(R Z7793 u64 64),(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩,⟨⟨(R u16 Z373 16),(R Z4755 u78 78),(R u16 Z373 16),(R u16 Z373 16)⟩,⟨Z1425,Z5501,Z1425,Z1425⟩,⟨(R u109 Z2358 109),Z7083,(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3542⟩,⟨⟨(R u16 (R u15 Z729 15) 16),(R Z4950 u20 20),(R u16 (R u15 Z729 15) 16),(R u16 (R u15 Z729 15) 16)⟩,⟨(R u29 Z1566 29),Z6132,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2614 113),Z7343,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3827⟩,⟨⟨(R u68 Z1035 68),(R Z5093 u78 78),(R u68 Z1035 68),(R u68 Z1035 68)⟩,⟨Z1924,Z6380,Z1924,Z1924⟩,⟨Z2965,(R Z7642 u64 64),Z2965,Z2965⟩,Z4118⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4167 u78 78),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1133,(R Z5120 u78 78),Z1133,Z1133⟩,⟨Z1974,(R Z6448 u64 64),Z1974,Z1974⟩,⟨(R u124 Z3030 124),(R Z7686 u64 64),(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨Z247,(R Z4515 u100 100),Z247,Z247⟩,⟨Z1311,(R (R Z5353 u20 20) u100 100),Z1311,Z1311⟩,⟨(R u108 Z2223 108),Z6656,(R u108 Z2223 108),(R u108 Z2223 108)⟩,Z3318⟩,⟨⟨Z471,Z4808,Z471,Z471⟩,⟨(R u124 Z1458 124),Z5632,(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u113 Z2512 113),(R Z7169 u64 64),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3639⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4981 u100 100),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1657 u80 80),Z6198,(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨Z2754,(R Z7391 u64 64),Z2754,Z2754⟩,Z3880⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4272 u20 20),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1167,(R Z5142 u78 78),Z1167,Z1167⟩,⟨(R u39 Z2032 39),Z6496,(R u39 Z2032 39),(R u39 Z2032 39)⟩,⟨(R u124 (R u108 Z3092 108) 124),Z7723,(R u124 (R u108 Z3092 108) 124),(R u124 (R u108 Z3092 108) 124)⟩⟩,⟨⟨Z296,Z4650,Z296,Z296⟩,⟨Z1354,(R Z5403 u20 20),Z1354,Z1354⟩,⟨(R u45 Z2306 45),Z6704,(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3430⟩,⟨⟨Z522,(R Z4863 u100 100),Z522,Z522⟩,⟨(R u93 Z1493 93),Z5846,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u49 Z2531 49),Z7243,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3707⟩,⟨⟨Z931,Z5022,Z931,Z931⟩,⟨(R Z1760 u100 100),Z6254,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u56 (R u39 Z2797 39) 56),Z7526,(R u56 (R u39 Z2797 39) 56),(R u56 (R u39 Z2797 39) 56)⟩,(R Z4012 u100 100)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4336,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u56 Z1205 56),(R Z5176 u78 78),(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨(R (R (R Z2079 u100 100) u103 103) u120 120),Z6540,(R (R (R Z2079 u100 100) u103 103) u120 120),(R (R (R Z2079 u100 100) u103 103) u120 120)⟩,⟨(R Z3182 u64 64),(R Z7765 u64 64),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R (R Z350 u79 79) u103 103),Z4739,(R (R Z350 u79 79) u103 103),(R (R Z350 u79 79) u103 103)⟩,⟨Z1394,Z5449,Z1394,Z1394⟩,⟨Z2329,(R Z7008 u64 64),Z2329,Z2329⟩,Z3498⟩,⟨⟨(R u16 Z571 16),(R Z4915 u78 78),(R u16 Z571 16),(R u16 Z571 16)⟩,⟨(R u29 Z1510 29),Z6086,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u49 Z2578 49),(R Z7282 u64 64),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3758⟩,⟨⟨Z988,(R (R Z5077 u20 20) u78 78),Z988,Z988⟩,⟨Z1824,Z6352,Z1824,Z1824⟩,⟨(R u56 Z2852 56),Z7583,(R u56 Z2852 56),(R u56 Z2852 56)⟩,Z4075⟩⟩,⟨⟨⟨(R u68 Z178 68),Z4403,(R u68 Z178 68),(R u68 Z178 68)⟩,⟨Z1239,(R Z5325 u20 20),Z1239,Z1239⟩,⟨(R Z2159 u44 44),Z6584,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨Z3259,(R Z7807 u64 64),Z3259,Z3259⟩⟩,⟨⟨(R u68 Z386 68),(R Z4759 u78 78),(R u68 Z386 68),(R u68 Z386 68)⟩,⟨(R (R Z1439 u20 20) u60 60),Z5526,(R (R Z1439 u20 20) u60 60),(R (R Z1439 u20 20) u60 60)⟩,⟨(R u109 Z2411 109),Z7107,(R u109 Z2411 109),(R u109 Z2411 109)⟩,Z3566⟩,⟨⟨(R u16 (R u15 Z780 15) 16),Z4955,(R u16 (R u15 Z780 15) 16),(R u16 (R u15 Z780 15) 16)⟩,⟨(R u93 Z1580 93),Z6140,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2626,Z7353,Z2626,Z2626⟩,Z3847⟩,⟨⟨(R u29 Z1062 29),(R Z5100 u78 78),(R u29 Z1062 29),(R u29 Z1062 29)⟩,⟨Z1940,Z6396,Z1940,Z1940⟩,⟨Z2979,Z7647,Z2979,Z2979⟩,(R Z4130 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4182 u78 78),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1140,(R Z5126 u78 78),Z1140,Z1140⟩,⟨(R u39 Z1983 39),Z6460,(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨(R u124 Z3034 124),Z7692,(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨Z263,Z4535,Z263,Z263⟩,⟨Z1319,(R Z5358 u20 20),Z1319,Z1319⟩,⟨Z2241,Z6664,Z2241,Z2241⟩,Z3325⟩,⟨⟨Z488,Z4817,Z488,Z488⟩,⟨(R u29 Z1474 29),(R Z5712 u100 100),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u113 Z2516 113),Z7180,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3652⟩,⟨⟨Z883,Z4989,Z883,Z883⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6210,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2777,Z7501,Z2777,Z2777⟩,Z3884⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z4296 u20 20),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1181,(R (R Z5148 u78 78) u100 100),Z1181,Z1181⟩,⟨(R u56 (R u39 Z2036 39) 56),Z6512,(R u56 (R u39 Z2036 39) 56),(R u56 (R u39 Z2036 39) 56)⟩,⟨(R u124 (R u108 Z3098 108) 124),Z7737,(R u124 (R u108 Z3098 108) 124),(R u124 (R u108 Z3098 108) 124)⟩⟩,⟨⟨Z300,Z4691,Z300,Z300⟩,⟨Z1358,(R Z5411 u20 20),Z1358,Z1358⟩,⟨(R u109 Z2315 109),Z6893,(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3460⟩,⟨⟨Z542,Z4889,Z542,Z542⟩,⟨(R u93 Z1497 93),Z6034,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u113 Z2551 113),Z7251,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3716⟩,⟨⟨Z936,Z5028,Z936,Z936⟩,⟨(R u39 Z1770 39),Z6262,(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨Z2831,Z7541,Z2831,Z2831⟩,Z4032⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z4352,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1215,(R Z5182 u78 78),Z1215,Z1215⟩,⟨Z2083,Z6554,Z2083,Z2083⟩,⟨Z3206,Z7773,Z3206,Z3206⟩⟩,⟨⟨(R u16 Z355 16),Z4744,(R u16 Z355 16),(R u16 Z355 16)⟩,⟨Z1408,(R Z5468 u100 100),Z1408,Z1408⟩,⟨(R u45 Z2333 45),(R Z7015 u64 64),(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3506⟩,⟨⟨(R u108 Z601 108),(R Z4937 u20 20),(R u108 Z601 108),(R u108 Z601 108)⟩,⟨(R u93 Z1531 93),Z6108,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2590 49),Z7308,(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3767⟩,⟨⟨Z1022,(R (R Z5083 u20 20) u78 78),Z1022,Z1022⟩,⟨(R (R Z1842 u4 4) u44 44),Z6362,(R (R Z1842 u4 4) u44 44),(R (R Z1842 u4 4) u44 44)⟩,⟨(R (R u56 Z2864 56) u64 64),Z7607,(R (R u56 Z2864 56) u64 64),(R (R u56 Z2864 56) u64 64)⟩,Z4088⟩⟩,⟨⟨⟨(R u68 Z188 68),Z4422,(R u68 Z188 68),(R u68 Z188 68)⟩,⟨(R Z1252 u120 120),(R Z5331 u20 20),(R Z1252 u120 120),(R Z1252 u120 120)⟩,⟨(R u108 Z2177 108),Z6596,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R u124 Z3291 124),(R Z7814 u64 64),(R u124 Z3291 124),(R u124 Z3291 124)⟩⟩,⟨⟨(R u68 Z398 68),(R Z4766 u78 78),(R u68 Z398 68),(R u68 Z398 68)⟩,⟨Z1445,Z5580,Z1445,Z1445⟩,⟨(R u108 Z2466 108),Z7123,(R u108 Z2466 108),(R u108 Z2466 108)⟩,Z3582⟩,⟨⟨(R u16 (R u15 Z784 15) 16),Z4964,(R u16 (R u15 Z784 15) 16),(R u16 (R u15 Z784 15) 16)⟩,⟨(R u93 Z1592 93),Z6154,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R (R Z2652 u20 20) u60 60),(R Z7361 u64 64),(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩,Z3855⟩,⟨⟨(R u93 Z1082 93),(R Z5104 u78 78),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1948,Z6410,Z1948,Z1948⟩,⟨(R u124 Z2987 124),Z7655,(R u124 Z2987 124),(R u124 Z2987 124)⟩,(R Z4136 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4187 u78 78),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1145,(R Z5131 u78 78),Z1145,Z1145⟩,⟨(R u39 Z1993 39),Z6472,(R u39 Z1993 39),(R u39 Z1993 39)⟩,⟨(R u124 (R u108 Z3081 108) 124),Z7700,(R u124 (R u108 Z3081 108) 124),(R u124 (R u108 Z3081 108) 124)⟩⟩,⟨⟨Z270,(R Z4556 u100 100),Z270,Z270⟩,⟨Z1327,(R Z5368 u20 20),Z1327,Z1327⟩,⟨(R u108 Z2275 108),Z6674,(R u108 Z2275 108),(R u108 Z2275 108)⟩,Z3337⟩,⟨⟨(R Z507 u78 78),Z4825,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R u93 Z1485 93),Z5745,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u113 Z2521 113),Z7185,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3672⟩,⟨⟨Z908,(R Z5002 u100 100),Z908,Z908⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6224,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R Z2781 u120 120),Z7506,(R Z2781 u120 120),(R Z2781 u120 120)⟩,(R Z3979 u78 78)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4316,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1196,(R (R Z5156 u78 78) u100 100),Z1196,Z1196⟩,⟨(R u56 Z2042 56),Z6524,(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z7745,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u39 (R u15 Z315 15) 39),Z4707,(R u39 (R u15 Z315 15) 39),(R u39 (R u15 Z315 15) 39)⟩,⟨Z1367,Z5434,Z1367,Z1367⟩,⟨(R u109 Z2320 109),Z6954,(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3465⟩,⟨⟨(R Z559 u79 79),(R Z4906 u78 78),(R Z559 u79 79),(R Z559 u79 79)⟩,⟨(R u29 Z1501 29),Z6054,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u113 Z2555 113),Z7260,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3722⟩,⟨⟨Z967,Z5045,Z967,Z967⟩,⟨Z1789,Z6274,Z1789,Z1789⟩,⟨(R (R Z2837 u103 103) u120 120),(R Z7545 u64 64),(R (R Z2837 u103 103) u120 120),(R (R Z2837 u103 103) u120 120)⟩,(R Z4052 u78 78)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4370,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1222 u20 20),(R Z5313 u20 20),(R Z1222 u20 20),(R Z1222 u20 20)⟩,⟨Z2133,Z6564,Z2133,Z2133⟩,⟨Z3211,Z7784,Z3211,Z3211⟩⟩,⟨⟨Z363,Z4750,Z363,Z363⟩,⟨Z1412,Z5480,Z1412,Z1412⟩,⟨(R u45 Z2337 45),(R Z7030 u64 64),(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3533⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4941 u20 20),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 (R u15 Z1556 15) 29),Z6122,(R u29 (R u15 Z1556 15) 29),(R u29 (R u15 Z1556 15) 29)⟩,⟨(R u113 Z2604 113),Z7320,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3794⟩,⟨⟨(R u68 Z1029 68),(R Z5089 u78 78),(R u68 Z1029 68),(R u68 Z1029 68)⟩,⟨(R u109 Z1905 109),Z6370,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2933 113),Z7623,(R u113 Z2933 113),(R u113 Z2933 113)⟩,Z4103⟩⟩,⟨⟨⟨(R (R u68 Z192 68) u100 100),Z4462,(R (R u68 Z192 68) u100 100),(R (R u68 Z192 68) u100 100)⟩,⟨(R u29 Z1261 29),(R Z5338 u20 20),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z2189,Z6610,Z2189,Z2189⟩,⟨(R u124 Z3297 124),(R Z7845 u64 64),(R u124 Z3297 124),(R u124 Z3297 124)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4787 u20 20),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1450,Z5592,Z1450,Z1450⟩,⟨(R u49 Z2492 49),(R Z7144 u64 64),(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3594⟩,⟨⟨(R u16 Z790 16),Z4968,(R u16 Z790 16),(R u16 Z790 16)⟩,⟨(R Z1628 u64 64),Z6172,(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨Z2681,(R Z7369 u64 64),Z2681,Z2681⟩,Z3868⟩,⟨⟨Z1107,(R Z5109 u78 78),Z1107,Z1107⟩,⟨Z1961,Z6420,Z1961,Z1961⟩,⟨Z2999,Z7663,Z2999,Z2999⟩,(R Z4146 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z4162 u78 78),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1119,(R Z5116 u78 78),Z1119,Z1119⟩,⟨Z1971,Z6436,Z1971,Z1971⟩,⟨(R Z3023 u60 60),(R Z7681 u64 64),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨(R u65 Z233 65),Z4506,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u93 Z1293 93),(R Z5345 u20 20),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u108 Z2218 108),Z6624,(R u108 Z2218 108),(R u108 Z2218 108)⟩,(R u124 Z3309 124)⟩,⟨⟨Z459,Z4802,Z459,Z459⟩,⟨(R u124 Z1455 124),(R Z5615 u100 100),(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R u113 Z2509 113),(R Z7162 u64 64),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3615⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4978,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1654,Z6192,Z1654,Z1654⟩,⟨(R u56 Z2748 56),(R Z7376 u64 64),(R u56 Z2748 56),(R u56 Z2748 56)⟩,Z3877⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4260 u20 20),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1155,(R (R Z5138 u78 78) u100 100),Z1155,Z1155⟩,⟨(R (R u39 Z2002 39) u47 47),(R Z6490 u64 64),(R (R u39 Z2002 39) u47 47),(R (R u39 Z2002 39) u47 47)⟩,⟨(R u124 (R u108 Z3088 108) 124),(R Z7711 u64 64),(R u124 (R u108 Z3088 108) 124),(R u124 (R u108 Z3088 108) 124)⟩⟩,⟨⟨Z289,Z4598,Z289,Z289⟩,⟨Z1347,(R Z5388 u20 20),Z1347,Z1347⟩,⟨(R u124 (R u108 Z2287 108) 124),Z6696,(R u124 (R u108 Z2287 108) 124),(R u124 (R u108 Z2287 108) 124)⟩,Z3376⟩,⟨⟨Z512,Z4844,Z512,Z512⟩,⟨(R u93 Z1490 93),Z5816,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u49 Z2526 49),Z7238,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3684⟩,⟨⟨Z926,Z5010,Z926,Z926⟩,⟨Z1736,Z6246,Z1736,Z1736⟩,⟨Z2787,Z7517,Z2787,Z2787⟩,Z3996⟩⟩,⟨⟨⟨Z88,(R Z4330 u100 100),Z88,Z88⟩,⟨Z1201,(R Z5164 u78 78),Z1201,Z1201⟩,⟨(R u56 Z2050 56),Z6534,(R u56 Z2050 56),(R u56 Z2050 56)⟩,⟨(R Z3179 u64 64),(R Z7758 u64 64),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R Z347 u79 79),Z4736,(R Z347 u79 79),(R Z347 u79 79)⟩,⟨Z1380,Z5442,Z1380,Z1380⟩,⟨(R u109 Z2325 109),Z6996,(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3491⟩,⟨⟨Z565,(R (R Z4911 u78 78) u100 100),Z565,Z565⟩,⟨(R u29 Z1507 29),Z6078,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨Z2575,Z7270,Z2575,Z2575⟩,Z3739⟩,⟨⟨Z983,(R (R Z5074 u20 20) u78 78),Z983,Z983⟩,⟨(R Z1817 u103 103),(R Z6291 u64 64),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u56 Z2846 56),Z7567,(R u56 Z2846 56),(R u56 Z2846 56)⟩,Z4066⟩⟩,⟨⟨⟨(R u68 Z172 68),(R Z4384 u100 100),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1233,(R Z5320 u20 20),Z1233,Z1233⟩,⟨Z2156,Z6578,Z2156,Z2156⟩,⟨Z3242,Z7803,Z3242,Z3242⟩⟩,⟨⟨(R u68 Z380 68),(R Z4756 u78 78),(R u68 Z380 68),(R u68 Z380 68)⟩,⟨(R (R Z1435 u20 20) u60 60),Z5502,(R (R Z1435 u20 20) u60 60),(R (R Z1435 u20 20) u60 60)⟩,⟨(R u109 Z2361 109),Z7087,(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3543⟩,⟨⟨(R (R u15 (R Z750 u13 13) 15) u47 47),(R Z4951 u20 20),(R (R u15 (R Z750 u13 13) 15) u47 47),(R (R u15 (R Z750 u13 13) 15) u47 47)⟩,⟨(R u29 (R u15 Z1567 15) 29),Z6134,(R u29 (R u15 Z1567 15) 29),(R u29 (R u15 Z1567 15) 29)⟩,⟨(R u113 Z2615 113),Z7344,(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3829⟩,⟨⟨Z1037,(R Z5095 u78 78),Z1037,Z1037⟩,⟨Z1931,Z6382,Z1931,Z1931⟩,⟨(R Z2970 u60 60),Z7643,(R Z2970 u60 60),(R Z2970 u60 60)⟩,Z4119⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4170 u78 78),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1134,(R Z5121 u78 78),Z1134,Z1134⟩,⟨Z1975,Z6454,Z1975,Z1975⟩,⟨(R u124 Z3031 124),Z7688,(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨Z250,(R Z4516 u100 100),Z250,Z250⟩,⟨Z1315,(R Z5354 u20 20),Z1315,Z1315⟩,⟨(R u108 Z2224 108),Z6658,(R u108 Z2224 108),(R u108 Z2224 108)⟩,Z3319⟩,⟨⟨Z472,Z4814,Z472,Z472⟩,⟨Z1460,Z5645,Z1460,Z1460⟩,⟨(R u113 Z2513 113),Z7177,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3642⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4982,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1658 u80 80),Z6200,(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨Z2768,(R Z7394 u64 64),Z2768,Z2768⟩,Z3881⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4274 u20 20) u100 100),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1169,(R Z5143 u78 78),Z1169,Z1169⟩,⟨(R u56 (R u39 Z2033 39) 56),Z6500,(R u56 (R u39 Z2033 39) 56),(R u56 (R u39 Z2033 39) 56)⟩,⟨(R u124 (R u108 Z3094 108) 124),(R Z7726 u64 64),(R u124 (R u108 Z3094 108) 124),(R u124 (R u108 Z3094 108) 124)⟩⟩,⟨⟨(R Z297 u78 78),Z4654,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1355,(R Z5406 u20 20),Z1355,Z1355⟩,⟨(R u45 Z2309 45),(R Z6708 u64 64),(R u45 Z2309 45),(R u45 Z2309 45)⟩,Z3455⟩,⟨⟨(R u15 Z531 15),(R Z4867 u100 100),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u93 Z1494 93),Z5868,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u49 Z2532 49),Z7244,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3708⟩,⟨⟨Z932,Z5023,Z932,Z932⟩,⟨(R Z1761 u100 100),Z6256,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u39 Z2801 39),Z7531,(R u39 Z2801 39),(R u39 Z2801 39)⟩,Z4028⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4346,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1209,(R Z5177 u78 78),Z1209,Z1209⟩,⟨(R (R Z2080 u103 103) u120 120),Z6546,(R (R Z2080 u103 103) u120 120),(R (R Z2080 u103 103) u120 120)⟩,⟨Z3183,Z7770,Z3183,Z3183⟩⟩,⟨⟨(R (R Z351 u79 79) u103 103),Z4740,(R (R Z351 u79 79) u103 103),(R (R Z351 u79 79) u103 103)⟩,⟨Z1403,Z5455,Z1403,Z1403⟩,⟨(R u45 Z2330 45),Z7010,(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3500⟩,⟨⟨(R u16 Z577 16),(R Z4916 u78 78),(R u16 Z577 16),(R u16 Z577 16)⟩,⟨(R u93 Z1527 93),Z6090,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u49 Z2579 49),(R Z7286 u64 64),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3759⟩,⟨⟨(R u68 Z1018 68),(R (R (R Z5078 u20 20) u78 78) u100 100),(R u68 Z1018 68),(R u68 Z1018 68)⟩,⟨Z1830,Z6354,Z1830,Z1830⟩,⟨(R u56 Z2853 56),Z7592,(R u56 Z2853 56),(R u56 Z2853 56)⟩,Z4078⟩⟩,⟨⟨⟨(R u68 Z179 68),Z4404,(R u68 Z179 68),(R u68 Z179 68)⟩,⟨Z1241,(R Z5328 u20 20),Z1241,Z1241⟩,⟨Z2161,Z6586,Z2161,Z2161⟩,⟨Z3260,Z7808,Z3260,Z3260⟩⟩,⟨⟨Z389,(R Z4761 u78 78),Z389,Z389⟩,⟨Z1440,Z5537,Z1440,Z1440⟩,⟨(R u109 Z2420 109),Z7110,(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3572⟩,⟨⟨(R u16 (R u15 Z781 15) 16),Z4957,(R u16 (R u15 Z781 15) 16),(R u16 (R u15 Z781 15) 16)⟩,⟨(R u93 Z1581 93),Z6146,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2628,Z7354,Z2628,Z2628⟩,Z3849⟩,⟨⟨(R u93 Z1070 93),(R Z5101 u78 78),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1943,(R Z6400 u64 64),Z1943,Z1943⟩,⟨(R u124 Z2983 124),(R Z7651 u64 64),(R u124 Z2983 124),(R u124 Z2983 124)⟩,(R Z4131 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4183 u78 78),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1142,(R Z5127 u78 78),Z1142,Z1142⟩,⟨(R u39 Z1984 39),Z6462,(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨(R u124 Z3035 124),Z7695,(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨Z267,Z4536,Z267,Z267⟩,⟨Z1321,(R (R Z5363 u20 20) u100 100),Z1321,Z1321⟩,⟨(R u108 Z2269 108),Z6668,(R u108 Z2269 108),(R u108 Z2269 108)⟩,Z3331⟩,⟨⟨Z499,Z4819,Z499,Z499⟩,⟨(R u29 Z1477 29),Z5720,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u113 Z2517 113),Z7182,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3653⟩,⟨⟨Z901,Z4991,Z901,Z901⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6212,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2778,Z7502,Z2778,Z2778⟩,Z3885⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z4306 u20 20),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1184,(R (R Z5150 u78 78) u100 100),Z1184,Z1184⟩,⟨(R u39 Z2037 39),Z6514,(R u39 Z2037 39),(R u39 Z2037 39)⟩,⟨(R u124 Z3100 124),Z7738,(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩,⟨⟨(R u15 Z308 15),Z4702,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1359,Z5426,Z1359,Z1359⟩,⟨(R u109 Z2316 109),Z6947,(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3462⟩,⟨⟨Z546,Z4896,Z546,Z546⟩,⟨(R u93 Z1498 93),Z6038,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u113 Z2552 113),Z7252,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3718⟩,⟨⟨(R Z958 u20 20),Z5036,(R Z958 u20 20),(R Z958 u20 20)⟩,⟨(R u39 Z1772 39),Z6264,(R u39 Z1772 39),(R u39 Z1772 39)⟩,⟨(R (R Z2834 u103 103) u120 120),Z7542,(R (R Z2834 u103 103) u120 120),(R (R Z2834 u103 103) u120 120)⟩,Z4046⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z4362,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u56 Z1216 56),(R Z5185 u78 78),(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨(R u45 Z2084 45),Z6556,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z3207,Z7774,Z3207,Z3207⟩⟩,⟨⟨Z356,Z4745,Z356,Z356⟩,⟨Z1409,Z5474,Z1409,Z1409⟩,⟨(R u45 Z2334 45),Z7022,(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3527⟩,⟨⟨(R u68 Z605 68),(R Z4938 u20 20),(R u68 Z605 68),(R u68 Z605 68)⟩,⟨(R u93 Z1533 93),Z6114,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u49 Z2591 49),Z7309,(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3773⟩,⟨⟨(R u68 Z1023 68),(R (R Z5086 u20 20) u78 78),(R u68 Z1023 68),(R u68 Z1023 68)⟩,⟨(R u45 (R u39 Z1873 39) 45),Z6364,(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨(R (R u56 Z2866 56) u64 64),Z7608,(R (R u56 Z2866 56) u64 64),(R (R u56 Z2866 56) u64 64)⟩,Z4094⟩⟩,⟨⟨⟨(R (R u68 Z189 68) u100 100),Z4442,(R (R u68 Z189 68) u100 100),(R (R u68 Z189 68) u100 100)⟩,⟨Z1254,(R Z5333 u20 20),Z1254,Z1254⟩,⟨(R u108 Z2178 108),(R Z6600 u64 64),(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨Z3293,(R Z7816 u64 64),Z3293,Z3293⟩⟩,⟨⟨(R Z403 u80 80),(R Z4767 u78 78),(R Z403 u80 80),(R Z403 u80 80)⟩,⟨(R u124 Z1446 124),Z5587,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u108 Z2472 108),Z7132,(R u108 Z2472 108),(R u108 Z2472 108)⟩,Z3585⟩,⟨⟨(R u16 (R u15 Z785 15) 16),Z4965,(R u16 (R u15 Z785 15) 16),(R u16 (R u15 Z785 15) 16)⟩,⟨(R u93 Z1594 93),Z6156,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u124 Z2663 124),Z7362,(R u124 Z2663 124),(R u124 Z2663 124)⟩,Z3857⟩,⟨⟨Z1095,(R (R Z5105 u78 78) u100 100),Z1095,Z1095⟩,⟨Z1950,Z6412,Z1950,Z1950⟩,⟨(R u124 Z2988 124),(R Z7659 u64 64),(R u124 Z2988 124),(R u124 Z2988 124)⟩,(R Z4138 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4188 u78 78),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1146,(R Z5132 u78 78),Z1146,Z1146⟩,⟨(R u39 Z1996 39),Z6474,(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨(R u124 Z3082 124),(R Z7704 u64 64),(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨Z276,(R Z4562 u100 100),Z276,Z276⟩,⟨Z1328,(R (R Z5376 u20 20) u100 100),Z1328,Z1328⟩,⟨(R u124 (R u108 Z2278 108) 124),Z6676,(R u124 (R u108 Z2278 108) 124),(R u124 (R u108 Z2278 108) 124)⟩,Z3339⟩,⟨⟨(R Z508 u78 78),Z4826,(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R u93 Z1486 93),Z5746,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2522,(R Z7187 u64 64),Z2522,Z2522⟩,Z3675⟩,⟨⟨Z920,Z5003,Z920,Z920⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6228,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2782 u120 120),Z7507,(R Z2782 u120 120),(R Z2782 u120 120)⟩,(R Z3980 u78 78)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4318,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1197,(R Z5158 u78 78),Z1197,Z1197⟩,⟨(R u56 Z2044 56),Z6528,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z7746,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u39 (R u15 Z318 15) 39),Z4730,(R u39 (R u15 Z318 15) 39),(R u39 (R u15 Z318 15) 39)⟩,⟨Z1368,Z5436,Z1368,Z1368⟩,⟨(R u109 Z2321 109),Z6974,(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3467⟩,⟨⟨(R Z560 u79 79),(R Z4907 u78 78),(R Z560 u79 79),(R Z560 u79 79)⟩,⟨(R u29 Z1502 29),Z6062,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u113 Z2556 113),(R Z7264 u64 64),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3733⟩,⟨⟨Z968,Z5049,Z968,Z968⟩,⟨(R (R Z1812 u100 100) u103 103),Z6280,(R (R Z1812 u100 100) u103 103),(R (R Z1812 u100 100) u103 103)⟩,⟨(R (R Z2838 u103 103) u120 120),Z7552,(R (R Z2838 u103 103) u120 120),(R (R Z2838 u103 103) u120 120)⟩,(R Z4058 u20 20)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4374,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1228,(R Z5315 u20 20),Z1228,Z1228⟩,⟨Z2136,(R Z6566 u64 64),Z2136,Z2136⟩,⟨(R (R Z3232 u47 47) u64 64),(R Z7786 u64 64),(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩,⟨⟨(R u16 Z367 16),(R (R Z4752 u20 20) u78 78),(R u16 Z367 16),(R u16 Z367 16)⟩,⟨Z1413,Z5489,Z1413,Z1413⟩,⟨(R u45 Z2338 45),(R Z7033 u64 64),(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3536⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z4942 u20 20) u100 100),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1557 29),Z6124,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2605 113),Z7332,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3797⟩,⟨⟨(R u68 Z1031 68),(R Z5090 u78 78),(R u68 Z1031 68),(R u68 Z1031 68)⟩,⟨(R u109 Z1906 109),Z6371,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2942,(R Z7626 u64 64),Z2942,Z2942⟩,Z4104⟩⟩,⟨⟨⟨(R (R u68 Z193 68) u100 100),Z4463,(R (R u68 Z193 68) u100 100),(R (R u68 Z193 68) u100 100)⟩,⟨(R u93 Z1281 93),(R Z5339 u20 20),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2209,Z6612,Z2209,Z2209⟩,Z3300⟩,⟨⟨(R u65 Z441 65),(R Z4788 u20 20),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1451,Z5596,Z1451,Z1451⟩,⟨(R u49 Z2505 49),Z7147,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3595⟩,⟨⟨(R u16 Z792 16),Z4972,(R u16 Z792 16),(R u16 Z792 16)⟩,⟨Z1641,Z6178,Z1641,Z1641⟩,⟨(R u113 Z2708 113),Z7371,(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3873⟩,⟨⟨Z1108,(R Z5110 u78 78),Z1108,Z1108⟩,⟨Z1962,Z6426,Z1962,Z1962⟩,⟨Z3011,(R Z7666 u64 64),Z3011,Z3011⟩,(R Z4147 u78 78)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23512 ok23512)
