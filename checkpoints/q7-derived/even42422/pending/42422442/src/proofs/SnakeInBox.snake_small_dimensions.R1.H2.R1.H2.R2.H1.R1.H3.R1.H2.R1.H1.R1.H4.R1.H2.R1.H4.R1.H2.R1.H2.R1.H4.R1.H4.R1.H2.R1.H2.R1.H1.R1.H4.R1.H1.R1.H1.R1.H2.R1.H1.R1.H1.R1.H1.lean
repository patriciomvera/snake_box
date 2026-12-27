import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s19111 : Store4 := (node (node (node (node (node (node (lf 77978150488493595035746308) (lf 6715398563727063498796) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 792726454291169416) (lf 5839167571) (lf 3424599)) (node (node (lf 13624254603) (lf 117659958689846) (lf 13624254603) (lf 13624254603)) (lf 106114751766697) (lf 17114587295) (lf 98967322124340)) (node (node (lf 945853788350218387) (lf 96766553096206) (lf 945853788350218387) (lf 945853788350218387)) (lf 104466222563498) (lf 1049465172316979368) (lf 95667175669776)) (node (node (lf 1279072875734867988) (lf 7674638259462424887334) (lf 1279072875734867988) (lf 1279072875734867988)) (lf 56630687899719) (lf 2089087) (lf 8264961085922410414108))) (node (node (node (lf 4630585349) (lf 9371900847131911159852) (lf 4630585349) (lf 4630585349)) (lf 59926672416781) (lf 1098995421161226388) (lf 3211625)) (node (node (lf 702640716170477700) (lf 139650862661696) (lf 702640716170477700) (lf 702640716170477700)) (lf 12282388627) (lf 1990885) (lf 12080930868)) (node (node (lf 99516339626117) (lf 114359142055956) (lf 99516339626117) (lf 99516339626117)) (lf 1548445) (lf 140203773452463) (lf 139647641436176)) (node (node (lf 122056462221454) (lf 130855843250256) (lf 122056462221454) (lf 122056462221454)) (lf 110514274869385) (lf 3457297) (lf 123155772080156))) (node (node (node (lf 4765048839) (lf 109962840309806) (lf 4765048839) (lf 4765048839)) (lf 8707709976289488437388) (lf 1108007568553951382) (lf 3539327)) (node (node (lf 96217938927759) (lf 139652339056726) (lf 96217938927759) (lf 96217938927759)) (lf 9002857884217955877012) (lf 15638241477) (lf 1008916280780783688)) (node (node (lf 118207768879251) (lf 96767089967126) (lf 118207768879251) (lf 118207768879251)) (lf 12819292335) (lf 2007221) (lf 7084360455804573614104)) (node (lf 99517145063557) (lf 42336231399437) (lf 3211559) (lf 7822284265248361283614))) (node (node (node (lf 110511187370119) (lf 9371810779537410097204) (lf 110511187370119) (lf 110511187370119)) (lf 8781442908838841073806) (lf 6510321741) (lf 10201096216)) (node (node (lf 114908697059469) (lf 81373255860236) (lf 114908697059469) (lf 114908697059469)) (lf 4362526773) (lf 15638257831) (lf 17046986878)) (node (node (lf 7896026205551422750854) (lf 134152230699056) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 581699) (lf 16577781943) (lf 9371657643955939688476)) (node (lf 127005875364007) (lf 1712209) (lf 3522875) (lf 11678318638)))) (node (node (node (node (lf 1335429) (lf 7084360466799689891884) (lf 1335429) (lf 1335429)) (lf 1044931881915957384) (lf 14430134419) (lf 3440987)) (node (node (lf 24740957921293) (lf 7896107289032050409536) (lf 24740957921293) (lf 24740957921293)) (lf 864788446912544936) (lf 123709958095056) (lf 783720904101576748)) (node (node (lf 46732801155093) (lf 134149948997646) (lf 46732801155093) (lf 46732801155093)) (lf 4094074925) (lf 16040943787) (lf 8264961079325340647440)) (node (node (lf 121506572181645) (lf 107763951239216) (lf 121506572181645) (lf 121506572181645)) (lf 963880284776317062) (lf 140204243271870) (lf 7822284264148849655836))) (node (node (node (lf 10000343173) (lf 8264952088618760306734) (lf 10000343173) (lf 10000343173)) (lf 90673421238059478307651596) (lf 65426781003799) (lf 3195253)) (node (node (lf 774704907479523460) (lf 123158724870216) (lf 774704907479523460) (lf 774704907479523460)) (lf 3557187621) (lf 1892547) (lf 12215148598)) (node (node (lf 7822230220957885309074) (lf 107762072190996) (lf 7822230220957885309074) (lf 7822230220957885309074)) (lf 4362592287) (lf 139654017630382) (lf 85772107743256)) (node (lf 303139) (lf 128107132035269) (lf 3440925) (lf 11275583518))) (node (node (node (lf 13355786375) (lf 8265096203806836424750) (lf 13355786375) (lf 13355786375)) (lf 61026184060943) (lf 761931) (lf 774708755769425936)) (node (node (lf 711647915559436422) (lf 7674521149379438624776) (lf 711647915559436422) (lf 711647915559436422)) (lf 3691307031) (lf 15906676901) (lf 1335372)) (node (node (lf 100615582834823) (lf 96768029491236) (lf 100615582834823) (lf 100615582834823)) (lf 17114325167) (lf 16443547829) (lf 9371765728147973521432)) (node (lf 125905692565637) (lf 100344237589254090412032012) (lf 3457325) (lf 954849988058906654))) (node (node (node (lf 92919001391241) (lf 116560312827956) (lf 92919001391241) (lf 92919001391241)) (lf 1450033) (lf 6241755165) (lf 954852741669879836)) (node (node (lf 114908697043081) (lf 108861046964236) (lf 114908697043081) (lf 114908697043081)) (lf 171527438237720) (lf 16577781959) (lf 7084252365015470014480)) (node (node (lf 1677910025) (lf 127556503011396) (lf 1677910025) (lf 1677910025)) (lf 1630403) (lf 16577896681) (lf 11275567132)) (node (lf 8486285992611741450374) (lf 6510223433) (lf 3457357) (lf 12080971828)))) (node (node (node (node (lf 1335431) (lf 7822284272944942678060) (lf 1335431) (lf 1335431)) (lf 11611234443) (lf 12544308438262509879364) (lf 3318163)) (node (node (lf 86321394720907) (lf 1008911876090331200) (lf 86321394720907) (lf 86321394720907)) (lf 864788446778294416) (lf 15101296848) (lf 1008900885470511148)) (node (node (lf 117108257235091) (lf 8781442890692871716878) (lf 117108257235091) (lf 117108257235091)) (lf 12953559213) (lf 15906726061) (lf 105562780467216)) (node (node (lf 120958896808076) (lf 108864805060676) (lf 120958896808076) (lf 120958896808076)) (lf 1646665) (lf 25770590272) (lf 109961632350236))) (node (node (node (lf 11074117765) (lf 7822239238048180518958) (lf 11074117765) (lf 11074117765)) (lf 130304007577765) (lf 1540295949585891350) (lf 3187075)) (node (node (lf 3154255887) (lf 1144030862041055308) (lf 3154255887) (lf 3154255887)) (lf 7852171285) (lf 1925283) (lf 954868685058244672)) (node (node (lf 1237015) (lf 130851816718356) (lf 1237015) (lf 1237015)) (lf 8523341879) (lf 1108019665060905138) (lf 711652309108768792)) (node (lf 1400995) (lf 1044949476249747652) (lf 3359007) (lf 8264925058224903012382))) (node (node (node (lf 11208417415) (lf 123156980039726) (lf 11208417415) (lf 11208417415)) (lf 91277957943850287122169870) (lf 1810643) (lf 954852740864573456)) (node (node (lf 783713206178758790) (lf 1114120) (lf 783713206178758790) (lf 783713206178758790)) (lf 135802505322647) (lf 7047274567) (lf 14228414548)) (node (node (lf 118208171532435) (lf 1359910) (lf 118208171532435) (lf 118208171532435)) (lf 532529) (lf 69826975031351) (lf 9371810764144247308312)) (node (lf 10847144907794593103878) (lf 100344827939109294114897932) (lf 3522863) (lf 9371900839435329765406))) (node (node (node (lf 7379382255801213173892) (lf 864791189114060854) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 35737416605713) (lf 1810645) (lf 13087506460)) (node (node (lf 936845489248256136) (lf 134149814779916) (lf 936845489248256136) (lf 936845489248256136)) (lf 417835) (lf 1621353597059760200) (lf 86871082516496)) (node (node (lf 84122707067016) (lf 1704016) (lf 84122707067016) (lf 84122707067016)) (lf 46734412161093) (lf 2015464) (lf 9371720694350722990108)) (node (lf 128104447402149) (lf 44535388905489) (lf 3539279) (lf 12886278208)))) (node (node (node (node (lf 1597579) (lf 1008900880974053420) (lf 1597579) (lf 1597579)) (lf 8633859947400709554314) (lf 134704470204565) (lf 3514795)) (node (node (lf 95117487743109) (lf 116561118134336) (lf 95117487743109) (lf 95117487743109)) (lf 7717953587) (lf 942147) (lf 864786796906020910)) (node (node (lf 117108525703317) (lf 9076734911060837531662) (lf 117108525703317) (lf 117108525703317)) (lf 12685058205) (lf 69826438324271) (lf 116557896908816)) (node (node (lf 157234323775510) (lf 130855037943876) (lf 157234323775510) (lf 157234323775510)) (lf 57729259986953) (lf 3547567) (lf 1144000075715411996))) (node (node (node (lf 13221798021) (lf 864786791067549742) (lf 13221798021) (lf 13221798021)) (lf 8707709976289488486564) (lf 122609976533143) (lf 3383707)) (node (node (lf 87420906365067) (lf 117661971955796) (lf 87420906365067) (lf 87420906365067)) (lf 846776247694688404) (lf 7047258181) (lf 12885450816)) (node (node (lf 47830836371463) (lf 1228822) (lf 47830836371463) (lf 47830836371463)) (lf 12953575607) (lf 16443662549) (lf 11275534360)) (node (lf 10773348923200854310916) (lf 630859) (lf 3490079) (lf 8264961087021922041886))) (node (node (node (lf 40133852274697) (lf 864790089602433076) (lf 40133852274697) (lf 40133852274697)) (lf 131403384971407) (lf 1728715) (lf 10939924496)) (node (node (lf 10035389090457605750796) (lf 127552476479496) (lf 10035389090457605750796) (lf 10035389090457605750796)) (lf 1107989974220161174) (lf 6912794663) (lf 14362894422)) (node (node (lf 7895918115861830975622) (lf 114361021104176) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 106115624304816) (lf 17114783975) (lf 117657945423896)) (node (lf 127005338443943) (lf 1504262754050588742) (lf 3359035) (lf 9371954882630858309662))) (node (node (node (lf 7379454317793767399556) (lf 109963377180726) (lf 7379454317793767399556) (lf 7379454317793767399556)) (lf 97318524526737) (lf 17114603743) (lf 10603749406)) (node (node (lf 12013707411) (lf 8781532961585907662860) (lf 12013707411) (lf 12013707411)) (lf 1548459) (lf 128108608430249) (lf 94567664025616)) (node (node (lf 10268868744) (lf 1998964) (lf 10268868744) (lf 10268868744)) (lf 8412670170696942895236) (lf 16376496316) (lf 95667980976156)) (node (lf 97318121808009) (lf 14027391120) (lf 3473749) (lf 1144030864859971668))))) (node (node (node (node (node (lf 1106053) (lf 7084333445201925619756) (lf 1106053) (lf 1106053)) (lf 1044931881915957412) (lf 14430150867) (lf 3490135)) (node (node (lf 11476787339) (lf 123157516910646) (lf 11476787339) (lf 11476787339)) (lf 97318390276241) (lf 1144037465621446814) (lf 1376419)) (node (node (lf 1220629) (lf 114358739402766) (lf 1220629) (lf 1220629)) (lf 4362575925) (lf 16040960235) (lf 810727102864588816)) (node (node (lf 1279072875734867980) (lf 107763280150566) (lf 1279072875734867980) (lf 1279072875734867980)) (lf 127008023060679) (lf 8523800687) (lf 100066027552796))) (node (node (node (lf 2483134469) (lf 117659287601196) (lf 2483134469) (lf 2483134469)) (lf 59926403915789) (lf 1098999269653250196) (lf 3309929)) (node (node (lf 774698310208405636) (lf 13422395464) (lf 774698310208405636) (lf 774698310208405636)) (lf 16308953267) (lf 1876163) (lf 12080144436)) (node (node (lf 117110136348821) (lf 1212436) (lf 117110136348821) (lf 117110136348821)) (lf 1564735) (lf 139654017663206) (lf 5829873772398985314328)) (node (node (lf 122058542669974) (lf 135253889826896) (lf 122058542669974) (lf 122058542669974)) (lf 128107132035271) (lf 3522833) (lf 139648446742556))) (node (node (node (lf 9597689991) (lf 954858784151928878) (lf 9597689991) (lf 9597689991)) (lf 1433647) (lf 1108003719927611542) (lf 3178881)) (node (node (lf 96217938911371) (lf 139653010145376) (lf 96217938911371) (lf 96217938911371)) (lf 1098981675319459988) (lf 15638241445) (lf 13423370312)) (node (node (lf 87421443301511) (lf 107762206408726) (lf 87421443301511) (lf 87421443301511)) (lf 12819292319) (lf 16443547861) (lf 98966247473176)) (node (lf 125906229469349) (lf 44535388872717) (lf 3309863) (lf 8265006123018195828766))) (node (node (node (lf 84122371432581) (lf 109963242962996) (lf 84122371432581) (lf 84122371432581)) (lf 8781505959783715651726) (lf 6510321693) (lf 13087473688)) (node (node (lf 114908697059465) (lf 82472767504396) (lf 114908697059465) (lf 114908697059465)) (lf 3691421721) (lf 16577847527) (lf 17046683715)) (node (node (lf 1253401) (lf 108864805060676) (lf 1253401) (lf 1253401)) (lf 614467) (lf 16577650871) (lf 810740302372831260)) (node (lf 127005875298439) (lf 5436448841) (lf 3547567) (lf 864790095776448564)))) (node (node (node (node (lf 1597573) (lf 98967589650476) (lf 1597573) (lf 1597573)) (lf 1400875) (lf 8929188018558074372242) (lf 3473755)) (node (node (lf 42333143965709) (lf 109964048269376) (lf 42333143965709) (lf 42333143965709)) (lf 797232803100295312) (lf 123709958095056) (lf 810742501865848876)) (node (node (lf 46732801187861) (lf 135249460641806) (lf 46732801187861) (lf 46732801187861)) (lf 4094074909) (lf 1941613) (lf 100065222246416)) (node (node (lf 103364630315148) (lf 8781532981377116962864) (lf 103364630315148) (lf 103364630315148)) (lf 1035937878814244998) (lf 140204243140798) (lf 8265006121918684200988))) (node (node (node (lf 11074084997) (lf 98967723868206) (lf 11074084997) (lf 11074084997)) (lf 90673421238059478307602444) (lf 65426780905495) (lf 3228021)) (node (node (lf 1171471) (lf 139651399532616) (lf 1171471) (lf 1171471)) (lf 3557187605) (lf 1892515) (lf 12214362166)) (node (node (lf 7822230218758660702340) (lf 8781532965983954173972) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 8523358271) (lf 16577896691) (lf 9371648634557661675544)) (node (lf 319523) (lf 114912455598217) (lf 3473693) (lf 94568603549726))) (node (node (node (lf 10134610055) (lf 116559910174766) (lf 10134610055) (lf 10134610055)) (lf 61026049810471) (lf 680011) (lf 783715955024183312)) (node (node (lf 783705509597364358) (lf 107761266884616) (lf 783705509597364358) (lf 783705509597364358)) (lf 7986405415) (lf 16443547845) (lf 622659)) (node (node (lf 118207768879239) (lf 129753378816036) (lf 118207768879239) (lf 118207768879239)) (lf 17114325151) (lf 16443416757) (lf 864774696439644184)) (node (lf 8412490009117514285188) (lf 100344827885064449117683724) (lf 3359023) (lf 10603823134))) (node (node (node (lf 110511187435657) (lf 117659824472116) (lf 110511187435657) (lf 110511187435657)) (lf 35737416622125) (lf 15101305045) (lf 1008892084880957468)) (node (node (lf 114910844559501) (lf 114358605185036) (lf 114910844559501) (lf 114910844559501)) (lf 516157) (lf 16577781927) (lf 85771570872336)) (node (node (lf 1677893641) (lf 114362497499206) (lf 1677893641) (lf 1677893641)) (lf 1663171) (lf 16510779624) (lf 7084324429206577840156)) (node (lf 8486322021408760414342) (lf 5436416017) (lf 3359055) (lf 1144013272673927220)))) (node (node (node (node (lf 1597575) (lf 105564659515436) (lf 1597575) (lf 1597575)) (lf 15772000427) (lf 12544200348022960848916) (lf 3375457)) (node (node (lf 95117487743115) (lf 12885524544) (lf 95117487743115) (lf 95117487743115)) (lf 1466419) (lf 827459) (lf 11544059948)) (node (node (lf 99516339626131) (lf 107761669537806) (lf 99516339626131) (lf 99516339626131)) (lf 12953559197) (lf 15906676909) (lf 109960827043856)) (node (node (lf 990895282651824268) (lf 8781541999571487998020) (lf 990895282651824268) (lf 990895282651824268)) (lf 44535120453701) (lf 3293443) (lf 954848888547278876))) (node (node (node (lf 13221601413) (lf 8264961095818015064110) (lf 13221601413) (lf 13221601413)) (lf 130304007577741) (lf 1540295949585793046) (lf 3219847)) (node (node (lf 25840603750411) (lf 14362001484) (lf 25840603750411) (lf 25840603750411)) (lf 99517816152213) (lf 1990851) (lf 963875884313002048)) (node (node (lf 30238650343447) (lf 91269531746326) (lf 30238650343447) (lf 30238650343447)) (lf 4228243487) (lf 2007157) (lf 8264852997332330070040)) (node (lf 1466531) (lf 936859236700815496) (lf 3408159) (lf 95668115193886))) (node (node (node (lf 13355901063) (lf 139649654702126) (lf 13355901063) (lf 13355901063)) (lf 97318524510375) (lf 1810635) (lf 963859940119330832)) (node (node (lf 1187857) (lf 127552476479496) (lf 1187857) (lf 1187857)) (lf 135801968320663) (lf 7047274535) (lf 14227767363)) (node (node (lf 100615985488007) (lf 130853024677926) (lf 100615985488007) (lf 100615985488007)) (lf 106115624304816) (lf 17114783987) (lf 10201169944)) (node (lf 10847144912192639614982) (lf 7449747527) (lf 3178801) (lf 8265105202209998159902))) (node (node (node (lf 7379454313395251101828) (lf 7822284278442500816950) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 1369121227842879504) (lf 14832803997) (lf 810737553727979550)) (node (node (lf 936845489248239752) (lf 9002749775282748817420) (lf 936845489248239752) (lf 936845489248239752)) (lf 1414164371881738282) (lf 1621353597059760200) (lf 810740301567524880)) (node (node (lf 10268885140) (lf 130855843250256) (lf 10268885140) (lf 10268885140)) (lf 1026937276696404162) (lf 1999080) (lf 6715398554930970476572)) (node (lf 97318121824393) (lf 53331750395921) (lf 3375445) (lf 13423149128)))) (node (node (node (node (lf 1335443) (lf 11543347244) (lf 1335443) (lf 1335443)) (lf 1417261) (lf 1098999269653364932) (lf 3539297)) (node (node (lf 95118293082253) (lf 9371900858127027437632) (lf 95118293082253) (lf 95118293082253)) (lf 12282405043) (lf 106994141370981130044981282) (lf 11678277678)) (node (node (lf 99516071190661) (lf 7674521155976508391444) (lf 99516071190661) (lf 99516071190661)) (lf 1548469) (lf 69826438291503) (lf 117657408552976)) (node (node (lf 157234323775502) (lf 127556637229126) (lf 157234323775502) (lf 157234323775502)) (lf 57729259970569) (lf 3293449) (lf 8265096193911231774748))) (node (node (node (lf 2617319431) (lf 7822284274044454305838) (lf 2617319431) (lf 2617319431)) (lf 8707655931444491223180) (lf 135804116066455) (lf 3408255)) (node (node (lf 96216999387275) (lf 123159530176596) (lf 96216999387275) (lf 96216999387275)) (lf 1098981675319574692) (lf 6778560549) (lf 13087801408)) (node (node (lf 47832447049751) (lf 127553416003606) (lf 47832447049751) (lf 47832447049751)) (lf 12953575599) (lf 16443662517) (lf 94568200896536)) (node (lf 99517413531813) (lf 128656485138570) (lf 3522847) (lf 100066161770526))) (node (node (node (lf 9740205143286557491204) (lf 7822284277342989189172) (lf 9740205143286557491204) (lf 9740205143286557491204)) (lf 131403384938639) (lf 122060556353738) (lf 9664225296)) (node (node (lf 10035389090457605750792) (lf 129751499767816) (lf 10035389090457605750792) (lf 10035389090457605750792)) (lf 1107986125593821334) (lf 16040927463) (lf 15033720928)) (node (node (lf 7896026205551489900690) (lf 1441840) (lf 7896026205551489900690) (lf 7896026205551489900690)) (lf 12953567408) (lf 17114783959) (lf 123155503644696)) (node (lf 100616656707719) (lf 1504246260973486094) (lf 3391803) (lf 139648580960286))) (node (node (node (lf 1006739467) (lf 1008906378532192310) (lf 1006739467) (lf 1006739467)) (lf 106114751783081) (lf 15101321375) (lf 13087522846)) (node (node (lf 14161191059) (lf 108861046964236) (lf 14161191059) (lf 14161191059)) (lf 1564851) (lf 15638241481) (lf 9371720687753653223440)) (node (node (lf 1286173) (lf 2015350) (lf 1286173) (lf 1286173)) (lf 1026937276495052932) (lf 16376365244) (lf 7084360458003596869660)) (node (lf 128104984289445) (lf 15034097808) (lf 3539285) (lf 14362673238))))) (node (node (node (node (node (lf 1138821) (lf 8264925065921484406828) (lf 1138821) (lf 1138821)) (lf 8560081976655523119240) (lf 14295916691) (lf 3359067)) (node (node (lf 909820592747806859) (lf 139650191573046) (lf 909820592747806859) (lf 909820592747806859)) (lf 106114751766673) (lf 1843297) (lf 1597608)) (node (node (lf 29139004497941) (lf 1163278) (lf 29139004497941) (lf 29139004497941)) (lf 4362575917) (lf 15906726091) (lf 7822230214356251344912)) (node (node (lf 10478164998020038557708) (lf 8781532975879558823974) (lf 10478164998020038557708) (lf 10478164998020038557708)) (lf 127007083520135) (lf 1720444884563640382) (lf 9371765730346996776988))) (node (node (node (lf 4630814725) (lf 123156845821996) (lf 4630814725) (lf 4630814725)) (lf 90671650296583557193433100) (lf 1761367) (lf 3244397)) (node (node (lf 774704907479523466) (lf 116561655005256) (lf 774704907479523466) (lf 774704907479523466)) (lf 8929043885775664726162) (lf 1876131) (lf 13087703092)) (node (node (lf 6641530511650192507012) (lf 130851816718356) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 4362592311) (lf 131407344877742) (lf 6420169582758764707864)) (node (node (lf 122058542669966) (lf 129757942218856) (lf 122058542669966) (lf 122058542669966)) (lf 114912455614601) (lf 3375389) (lf 783718704742776862))) (node (node (node (lf 10134560903) (lf 1008901980485681198) (lf 10134560903) (lf 10134560903)) (lf 26941189316623) (lf 1108007568553853078) (lf 734172510832263184)) (node (node (lf 96217938911367) (lf 7674512142180183867400) (lf 96217938911367) (lf 96217938911367)) (lf 1499191) (lf 16443613413) (lf 116553870311491)) (node (node (lf 100615985504407) (lf 108861718052886) (lf 100615985504407) (lf 100615985504407)) (lf 17114325175) (lf 16443547829) (lf 9371756720948718764056)) (node (lf 99517413499013) (lf 59928551661581) (lf 3375405) (lf 105563719991326))) (node (node (node (lf 92919001325701) (lf 1008905279020564532) (lf 92919001325701) (lf 92919001325701)) (lf 8781505959783715618958) (lf 6241820749) (lf 774708756574732316)) (node (node (lf 114910844559503) (lf 90169349013516) (lf 114910844559503) (lf 114910844559503)) (lf 4362526745) (lf 16040911047) (lf 17047249022)) (node (node (lf 13745439023113) (lf 114362363281476) (lf 13745439023113) (lf 13745439023113)) (lf 680003) (lf 140204310192311) (lf 864783497901375516)) (node (lf 6715398561535624495238) (lf 6510223437) (lf 3375437) (lf 98967321411636)))) (node (node (node (node (lf 1138823) (lf 100067101294636) (lf 1138823) (lf 1138823)) (lf 3154485291) (lf 1744981) (lf 3490139)) (node (node (lf 42334217707533) (lf 954868679756578880) (lf 42334217707533) (lf 42334217707533)) (lf 864788446912544912) (lf 15101313244) (lf 864785697394393132)) (node (node (lf 86321931657363) (lf 7674593210272011567118) (lf 86321931657363) (lf 86321931657363)) (lf 4094009373) (lf 59930162339885) (lf 864770298393133072)) (node (node (lf 120956816359564) (lf 108863462883376) (lf 120956816359564) (lf 120956816359564)) (lf 8486466154191170060422) (lf 140203706269886) (lf 105563585773596))) (node (node (node (lf 13221568645) (lf 9371756733043346669614) (lf 13221568645) (lf 13221568645)) (lf 130303739125925) (lf 1540295949585891398) (lf 3252619)) (node (node (lf 25840603766799) (lf 1008922871206674508) (lf 25840603766799) (lf 25840603766799)) (lf 3557072917) (lf 1990891) (lf 13087719478)) (node (node (lf 7822230220957683957892) (lf 108861583835156) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 4228309039) (lf 16443662515) (lf 6346391613663047041048)) (node (lf 1351843) (lf 128106595131529) (lf 3490077) (lf 9371720695450234617886))) (node (node (node (lf 11208351879) (lf 9371900848231422787630) (lf 11208351879) (lf 11208351879)) (lf 61026049777679) (lf 190221686292554) (lf 864780748316999696)) (node (node (lf 783713206245908618) (lf 108860778528776) (lf 783713206245908618) (lf 783713206245908618)) (lf 93696104730988573316399126) (lf 16443547813) (lf 1597516)) (node (node (lf 118209782161559) (lf 134151425392676) (lf 118209782161559) (lf 118209782161559)) (lf 9371810785588483047582) (lf 134705544077493) (lf 7822284261949826400280)) (node (lf 8412526037914533249156) (lf 100344827939109294114947084) (lf 3457327) (lf 1144001175227039774))) (node (node (node (lf 110512261243017) (lf 123157382692916) (lf 110512261243017) (lf 110512261243017)) (lf 26941189365777) (lf 1843421) (lf 10940022812)) (node (node (lf 114910844559497) (lf 1146892) (lf 114910844559497) (lf 114910844559497)) (lf 499763) (lf 15503777959) (lf 9371648630159615164432)) (node (node (lf 84122774184073) (lf 1622086) (lf 84122774184073) (lf 84122774184073)) (lf 1728707) (lf 2015476) (lf 8264916049926136627228)) (node (lf 8486322024707295297670) (lf 6510223377) (lf 3408207) (lf 12215189558)))) (node (node (node (node (lf 1204363) (lf 9371810775139363586092) (lf 1204363) (lf 1204363)) (lf 11745452171) (lf 12544308438262509879316) (lf 3408225)) (node (node (lf 95118293049483) (lf 1144019866924712000) (lf 95118293049483) (lf 95118293049483)) (lf 3691421747) (lf 843843) (lf 11543273516)) (node (node (lf 86321931657349) (lf 8781532962685419290638) (lf 86321931657349) (lf 86321931657349)) (lf 1581245) (lf 130307833233580) (lf 9664299024)) (node (node (lf 1302559) (lf 127556503011396) (lf 1302559) (lf 1302559)) (lf 57729259987013) (lf 3449251) (lf 1008892084881031196))) (node (node (node (lf 11074183301) (lf 100067235512366) (lf 11074183301) (lf 11074183301)) (lf 130303739076749) (lf 12618104419007622332438) (lf 3416479)) (node (node (lf 25840603750407) (lf 15033172044) (lf 25840603750407) (lf 25840603750407)) (lf 134702322573461) (lf 1990819) (lf 1008913531800387648)) (node (node (lf 47830836387863) (lf 96767089967126) (lf 47830836387863) (lf 47830836387863)) (lf 8523341871) (lf 1675403390463279156) (lf 86871619387416)) (node (lf 1351717) (lf 1044945627757707400) (lf 3440927) (lf 98966650126366))) (node (node (node (lf 13356032135) (lf 100067638165556) (lf 13356032135) (lf 13356032135)) (lf 131403519221927) (lf 1827027) (lf 1008895936393117712)) (node (node (lf 10035244958226898321416) (lf 107761266884616) (lf 10035244958226898321416) (lf 10035244958226898321416)) (lf 855784546461073558) (lf 7449927719) (lf 14228676692)) (node (node (lf 118208171532423) (lf 134151559610406) (lf 118208171532423) (lf 118208171532423)) (lf 106115624304816) (lf 16577880279) (lf 116558433779736)) (node (lf 100617059377319) (lf 5436399631) (lf 3424567) (lf 117658348077086))) (node (node (node (lf 7379454317793297612932) (lf 105565330604086) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 97318524526761) (lf 1810589) (lf 86866519416862)) (node (node (lf 1204243) (lf 9002803818478277361676) (lf 1204243) (lf 1204243)) (lf 1564861) (lf 15638257865) (lf 11275468816)) (node (node (lf 84122707067016) (lf 1900648) (lf 84122707067016) (lf 84122707067016)) (lf 954873085387358340) (lf 16443613405) (lf 7084333436405832597532)) (node (lf 128104984289447) (lf 53331750363153) (lf 3391829) (lf 1376332)))) (node (node (node (node (lf 1597587) (lf 1144008871808434220) (lf 1597587) (lf 1597587)) (lf 26941055082509) (lf 990909030104334484) (lf 3309923)) (node (node (lf 95118293049477) (lf 117660629778496) (lf 95118293049477) (lf 95118293049477)) (lf 12148170899) (lf 1892581) (lf 864790095440904244)) (node (node (lf 117108257235077) (lf 91269397528596) (lf 117108257235077) (lf 117108257235077)) (lf 12684992669) (lf 8523735087) (lf 123154966773776)) (node (node (lf 1288063580368977934) (lf 129755660517446) (lf 1288063580368977934) (lf 1288063580368977934)) (lf 114912455614661) (lf 3375377) (lf 116558702215196))) (node (node (node (lf 2617368583) (lf 8265006131814288850990) (lf 2617368583) (lf 2617368583)) (lf 8707709976289488486540) (lf 1108007568553951430) (lf 3473791)) (node (node (lf 87420906365063) (lf 139652204838996) (lf 87420906365063) (lf 87420906365063)) (lf 1098981675319574676) (lf 15906709733) (lf 1144019869408149568)) (node (node (lf 87421443301523) (lf 90170020102166) (lf 87421443301523) (lf 87421443301523)) (lf 12953575583) (lf 2007269) (lf 9371720692151699734552)) (node (lf 95119098552453) (lf 44535388921925) (lf 3195173) (lf 7379562407478526738462))) (node (node (node (lf 84122371432583) (lf 8265006135112823734324) (lf 84122371432583) (lf 84122371432583)) (lf 7010555477762724118670) (lf 1810525) (lf 13087408144)) (node (node (lf 10035389090457605734408) (lf 130851011411976) (lf 10035389090457605734408) (lf 10035389090457605734408)) (lf 1107989974220062870) (lf 16577798375) (lf 15033172035)) (node (node (lf 7896026202252887867526) (lf 129754184122416) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 12953551024) (lf 17114783927) (lf 139648178307096)) (node (lf 127005875314855) (lf 1504262754050588686) (lf 3473723) (lf 783720904437121068))) (node (node (node (lf 9597722763) (lf 12214435894) (lf 9597722763) (lf 9597722763)) (lf 97318524493969) (lf 17114587351) (lf 94569275613228)) (node (node (lf 12013723795) (lf 82472901722126) (lf 12013723795) (lf 12013723795)) (lf 1564843) (lf 15638241449) (lf 783705505100316688)) (node (node (lf 1279055281468375052) (lf 8781532974780047196196) (lf 1279055281468375052) (lf 1279055281468375052)) (lf 1630279) (lf 15839494332) (lf 8264952078723155656732)) (node (lf 128104447385737) (lf 123159329702032) (lf 3359063) (lf 15033761888))))) (node (node (node (node (node (lf 1204357) (lf 95669054717996) (lf 1204357) (lf 1204357)) (lf 1044928033423917192) (lf 16309215443) (lf 3391835)) (node (node (lf 1155085) (lf 900825483691229248) (lf 1155085) (lf 1155085)) (lf 106114751733905) (lf 193520556802128) (lf 139649252352126)) (node (node (lf 46731190542357) (lf 130851414065166) (lf 46731190542357) (lf 46731190542357)) (lf 4362575901) (lf 15906726059) (lf 98965710602256)) (node (node (lf 103914386137229) (lf 108862791794726) (lf 103914386137229) (lf 103914386137229)) (lf 1035945575462789314) (lf 140204243271902) (lf 864776895462899740))) (node (node (node (lf 9463472261) (lf 139649520484396) (lf 9463472261) (lf 9463472261)) (lf 90673421184014633310388236) (lf 65426781003847) (lf 3482023)) (node (node (lf 774704907278172292) (lf 117661166649416) (lf 774704907278172292) (lf 774704907278172292)) (lf 1482805) (lf 1925351) (lf 1008913531129298998)) (node (node (lf 7822122132367603810436) (lf 134150351650836) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 4362592303) (lf 139654017663150) (lf 7084252369413516525592)) (node (node (lf 999903581552427150) (lf 135255903092846) (lf 999903581552427150) (lf 999903581552427150)) (lf 128106595147913) (lf 3391773) (lf 810740302507048990))) (node (node (node (lf 11208302727) (lf 11677564974) (lf 11208302727) (lf 11208302727)) (lf 61026184060967) (lf 9076798001593970114710) (lf 92369916657680)) (node (node (lf 6420178585566483398790) (lf 82472499068936) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 3691405351) (lf 15906676933) (lf 123151745384515)) (node (node (lf 118208171548823) (lf 91270471270436) (lf 118208171548823) (lf 118208171548823)) (lf 12819226783) (lf 16443416757) (lf 100065759117336)) (node (lf 125906229502117) (lf 100344827939109294114947140) (lf 3391789) (lf 109961766567966))) (node (node (node (lf 110511187370117) (lf 12080218164) (lf 110511187370117) (lf 110511187370117)) (lf 8781505959233624260750) (lf 6241820701) (lf 89620667269148)) (node (node (lf 97316510998665) (lf 96766418878476) (lf 97316510998665) (lf 97316510998665)) (lf 4362510361) (lf 16040911015) (lf 83572547584016)) (node (node (lf 1677910037) (lf 1605700) (lf 1677910037) (lf 1677910037)) (lf 1614019) (lf 9372058511608756486326) (lf 954855490448949276)) (node (lf 8486322024707362447522) (lf 5436448785) (lf 3391821) (lf 954862088324022324)))) (node (node (node (node (lf 1204359) (lf 9371765739143089799212) (lf 1204359) (lf 1204359)) (lf 11745468587) (lf 64327135043605) (lf 3539291)) (node (node (lf 42334217805837) (lf 963875879145537600) (lf 42334217805837) (lf 42334217805837)) (lf 864788446912512144) (lf 15101313232) (lf 94568939356204)) (node (node (lf 99516071190675) (lf 7674638246268285353998) (lf 99516071190675) (lf 99516071190675)) (lf 12953559221) (lf 1639370194860933196) (lf 7822284257551779889168)) (node (node (lf 120958896808084) (lf 9076734929752535203888) (lf 120958896808084) (lf 120958896808084)) (lf 1035945575395639430) (lf 8523620417) (lf 9371810766343270563868))) (node (node (node (lf 10000375941) (lf 819750794793762862) (lf 10000375941) (lf 10000375941)) (lf 130303739125901) (lf 1540278906820018198) (lf 3449251)) (node (node (lf 2080514063) (lf 14227767372) (lf 2080514063) (lf 2080514063)) (lf 7852171301) (lf 1925315) (lf 105564055633984)) (node (node (lf 7822230220957885309060) (lf 127553281785876) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 4228309023) (lf 16577880243) (lf 7084261376612771282968)) (node (lf 1368227) (lf 128107132035209) (lf 3522845) (lf 7084333437505344225310))) (node (node (node (lf 13355835527) (lf 117659421818926) (lf 13355835527) (lf 13355835527)) (lf 91276186993368266130636814) (lf 1827037) (lf 900809545336029200)) (node (node (lf 783713206245908614) (lf 114358336749576) (lf 783713206245908614) (lf 783713206245908614)) (lf 135801968418967) (lf 15369543845) (lf 1008922871206674499)) (node (node (lf 100615985488019) (lf 96768163708966) (lf 100615985488019) (lf 100615985488019)) (lf 1581121) (lf 2023543) (lf 105563317338136)) (node (lf 8412526040113556504708) (lf 100344827939107644646129676) (lf 3506479) (lf 116558836432926))) (node (node (node (lf 6198790635083801870468) (lf 139650057355316) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 35737416622097) (lf 15101304989) (lf 10469531676)) (node (node (lf 792713258540826760) (lf 129751768203276) (lf 792713258540826760) (lf 792713258540826760)) (lf 499755) (lf 9076870068535266164902) (lf 8264852992934283558928)) (node (node (lf 84122707067016) (lf 127556637229126) (lf 84122707067016) (lf 84122707067016)) (lf 1613893) (lf 16510779624) (lf 94568469331996)) (node (lf 97318121824421) (lf 53331750395977) (lf 3457359) (lf 954868685393788992)))) (node (node (node (node (lf 1335435) (lf 109962706092076) (lf 1335435) (lf 1335435)) (lf 15772016811) (lf 134704470319301) (lf 3473761)) (node (node (lf 86321394720901) (lf 7896161332227578953792) (lf 86321394720901) (lf 86321394720901)) (lf 3557187603) (lf 876611) (lf 810743601377476654)) (node (node (lf 99516339658901) (lf 108861181181966) (lf 99516339658901) (lf 99516339658901)) (lf 12685058221) (lf 1957999) (lf 1143993478645645328)) (node (node (lf 157232243326990) (lf 129755526299716) (lf 157232243326990) (lf 157232243326990)) (lf 40136939708425) (lf 3482023) (lf 10469605404))) (node (node (node (lf 13221666949) (lf 9371765740242601426990) (lf 13221666949) (lf 13221666949)) (lf 6936768500368374268044) (lf 135804653068487) (lf 3359103)) (node (node (lf 3154370575) (lf 17046683724) (lf 3154370575) (lf 3154370575)) (lf 134702322458773) (lf 8929278100447367282850) (lf 12886237248)) (node (node (lf 47832447000599) (lf 107762206408726) (lf 47832447000599) (lf 47832447000599)) (lf 8523341855) (lf 2007283) (lf 810740302104395800)) (node (lf 29140078338053) (lf 1044949476249731208) (lf 3473695) (lf 9371756724247253647390))) (node (node (node (lf 1122313) (lf 9371765743541136310324) (lf 1122313) (lf 1122313)) (lf 131403519221903) (lf 1827019) (lf 9663963152)) (node (node (lf 10035389073414974177288) (lf 108860778528776) (lf 10035389073414974177288) (lf 10035389073414974177288)) (lf 1107989974220161190) (lf 7986798631) (lf 14362001475)) (node (node (lf 118209782210711) (lf 108863462883376) (lf 118209782210711) (lf 118209782210711)) (lf 12953567420) (lf 16577880247) (lf 8265105198911463276568)) (node (lf 96218610196615) (lf 7449665551) (lf 3178809) (lf 123155906297886))) (node (node (node (lf 7379454317793767399558) (lf 9371810780636921724982) (lf 7379454317793767399558) (lf 7379454317793767399558)) (lf 106114751783085) (lf 15101321431) (lf 10940039198)) (node (node (lf 10134659219) (lf 107761535320076) (lf 10134659219) (lf 10134659219)) (lf 1548467) (lf 15638257833) (lf 7084324422609508073488)) (node (node (lf 10268885128) (lf 1949806) (lf 10268885128) (lf 10268885128)) (lf 1026930679425286276) (lf 16376496348) (lf 8264925057125391384604)) (node (lf 128104447402121) (lf 123709085524113) (lf 3424597) (lf 14228455508)))) (node (node (node (node (lf 7158066364012550996100) (lf 116559775957036) (lf 7158066364012550996100) (lf 7158066364012550996100)) (lf 59926672416805) (lf 1098999269653364884) (lf 3178857)) (node (node (lf 6346382602072256233604) (lf 123158187999296) (lf 6346382602072256233604) (lf 6346382602072256233604)) (lf 16308936883) (lf 1925349) (lf 1008913530995081268)) (node (node (lf 117110136316053) (lf 108861583835156) (lf 117110136316053) (lf 117110136316053)) (lf 1548461) (lf 140203773485231) (lf 9371954874934276915216)) (node (node (lf 104464276177038) (lf 130855172161606) (lf 104464276177038) (lf 104464276177038)) (lf 128106595147973) (lf 3408145) (lf 117658213859356))) (node (node (node (lf 4764852231) (lf 105564793733166) (lf 4764852231) (lf 4764852231)) (lf 8707709974640019669132) (lf 999917328870719638) (lf 3506559)) (node (node (lf 96216999387271) (lf 123159664394326) (lf 96216999387271) (lf 96216999387271)) (lf 1098977826827436180) (lf 16443580645) (lf 1144019866924638272)) (node (node (lf 100615582834835) (lf 91269531746326) (lf 100615582834835) (lf 100615582834835)) (lf 17114341567) (lf 2007253) (lf 95667712540696)) (node (lf 125905692598437) (lf 44535388921869) (lf 3162407) (lf 864777994974527518))) (node (node (node (lf 92919001325703) (lf 105565196386356) (lf 92919001325703) (lf 92919001325703)) (lf 8781505959783715651750) (lf 6510321749) (lf 734172511369134104)) (node (node (lf 79724190736521) (lf 78074720927756) (lf 79724190736521) (lf 79724190736521)) (lf 9076653868811560468630) (lf 15638257863) (lf 15033983072)) (node (node (lf 7896026205551489900678) (lf 130853695766576) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 565315) (lf 16577781975) (lf 86871887822876)) (node (lf 100617059360903) (lf 1504262754050555918) (lf 3506491) (lf 11544100908))) (node (node (node (lf 11476770955) (lf 116560447045686) (lf 11476770955) (lf 11476770955)) (lf 106114751783057) (lf 14967038111) (lf 95668787241006)) (node (node (lf 14161207443) (lf 91268994875406) (lf 14161207443) (lf 14161207443)) (lf 1466539) (lf 15638012073) (lf 8264925050528321617936)) (node (node (lf 1279072873654419468) (lf 108862657576996) (lf 1279072873654419468) (lf 1279072873654419468)) (lf 5839069255) (lf 134156258083004) (lf 98966515908636)) (node (lf 128104984289417) (lf 123159329702032) (lf 3408215) (lf 17047027838))))))
set_option maxRecDepth 524288 in
private def p19111 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x16e28482188043008402d4ab789820ea45304529806e14a2552c3cd0c0f17a430344d583e22a92222c4d508892ad60298a089563137c5584ab385360b62558c3a305852abe011821d03512ab62fb86089557113c2204aa9823e26fa553c14102012a9627084c303d607a40e689cf03952a8e01683ab00e529ae26781ca8a570124535422f81ee14ac51c407f845e141c03f4aa186720d5254fc5c90bb52a7627581e89537085c25b4a9988320dea03fc07f04312a5e2a3841a952b136c52d4a9388da15da548c2f903212a3e27289ee951b0d2c24081a495170c4c0c74a89867a067a294c4190a512a1e02483888c1b012430642df86820b7a2e1c0010b852a1625e8500943713941c649b3898e0dda31cc34105ad18d6048801e8c4f0d0c30ec47b03491866237818c8c23115420f460f89da0e32306c4df0719182e18689b28bc7286c1e841d1835607422ddc5e30b7516be2f185ae8b47178c2d145df8c32177a000c611000117a631385e88b43189c2d045dd8c6a17722c9c6350b25179e31a85e68c0b18e4302449b8c3a126a226c60f08991826304844c8c0f182c22646058c0a11322efc60d08991776303844c85e7177c17945db8bba0bca2c9c5db05e500062c98000950713941c34a538082294a161c3690585285e1b38a1688770cec21d4a1386ce284a10cc1b1043107a60d781e883cf06bc0f343bb86d60eea0e7c1ad039d07360d681cc839706b40e541e5835e07921bac36706e90dee1b3837a871b0da41c642a583660a92205c36d08150dde1b3837686e70d9c1b94565868a15920f6c05503d9282e1b38a0a95030bfc17e82d694ff100c21e4a7d827a007a295c0b9003d09062958566847708ec17c824094f701244f74a79809229de27289fa939f0d044e745ad8b5a0bcc30c85de94eb18542434a7382ba00540654a718c2a17d631a85f483a706ac0e94445835611121c5c36900920e2a2dfc4db0a01135e16582e909ad09ce2df82728bb318e42ec82f294a306ac5284a6f897a2972536c02900e129ae1b484df074e0e2a534c56305b5299e0b68074884700a40374421884211442114a658ac6110a1bcc36706f1174e239818c893f127c29245bf8ba616fa531c2f904b929861b3803306ed135e0d584d694bf05340bb4a2f8aa612da0f5c1af03d5029e00a80a689af135c5174a5d8a06145252dc5030a4929662d385b294af085c1804a55830e04b2529c1ab09b2074a528c24503a1293e1a58481034516c611980a2888b091c0e841b986d20e840dc444388861154222459b80aa16c2294c3670a510b76308859a85b70b6c17d82dc949b000c0ac438786d20e1a161c04f07150afe16182f7057d122e23b848a9497051c23f844094930464239841e948f113c522c3450b15057e0b5892282b7057c007815a942315745084a439246059c49c4a4181ee049251fc46b0915172631385c889a313442794a3d841a094251dc34105a928e607b81588f2b02343ca4a3787ce22d2320c0f7025518be03e80a281ff03fc22d4491850201e2247c491089e123a2f0c64105e6178c2f045d58c5e175251ac47b091518ce03e80a08c5318cc3144a3380fa0322518c1b10422007a517c2cb03a528b619d83529457004425b4a2985360c02318c1af09ce12da2e9c6310ba5289e0078015019117de31785f6837300b41bc41a9835206e22ebc04500e10ba617485bf0c62175a512c54b0af5288e07b8126815312041a5858c814b029400280a894430fcc06c45d1868617422b2c47d0aca162a50fc32f0266066250ec333016e066a50dc33f08f2162c271831508da15f4281812e87a311e450c43cb879611241e84a19867e16321aec43106b716542da412f8af615f429584c5096d04a60948007025d01e61ae82f506b501de03c800300ed285e01b8374871f014c1c74a158aa6162c22a8530887709dc4ef438f86d210ec274838e942713041b94a11868a1622507c2a30601283610782369417133c01c83768b7b18cc2de4a0989be27ea503c0f906012816045808d0edd0e261b4838893f70da41c545b186d227ea08ec11d0b61280e1ed8a018b2e16da4ffc4c90a2927f6281852293f713b41c549f988de26d24fbc31d135d047631c86128223044408e801e93eb083c13149af88e626ba4f9c115003d27c627489ef86d20e3a0f6c1af09da07b2316c31306b1189618883568bd718e42f546038c5a18922fec6390bf917be2d386148b2f165c2f745c78c6a171a300c6190c0516562ca860093db0c4c0c849eb84f60d524f4c4ff076d279623a89e493cf13fc2b849e5864206424f1c20f04bd278624e849f0a45277e188835285bf0b7c4eec2ff04cd276e0d881b306012766107823c93af165c2d080d88b4f18d42d349d583760c5c11b40ff81fe068a4e9c36b06da116a4e8c4010861273e14d89cd841e0c5c18049cb8632045c0c749c98322063418c812a938f047c0bc45d1828a068a294c4cb06f1149e31885be819f149c2538528819b033400680ce8b3316642e849c580be270e0a481768b9b189c2e645cb8c72172a4e0c0f7003d26fe201841e937b18e42d849bb8c7e16e630c85b88c6f18e431b49b9861e0d4a4dbc317047126d618e8190936702240c189b181b2169c31a859e935f04640c749ad88c60c1c0c049ab865206624d4c06d02f1) (ReplayFast.packedGroup 6 0x2a6e4ed8a9b0601036e05780da8f7302bc3dc4be98322063c017862e93eb0d244fa48ad815a066a3cdc79b179622b2160cbe9058130160668901180702c405787b0980300cc1bd4a7389020d2c5ec81a3034a156c0258a7294f700540ae43b7876e29ec1d84bff808e07925fec0af03352fee138882497f32f645df80a897ef148425b4b3787ce2cda5fac08d01b12fce1a1830082470c640914bf1827606625f7c11f08412fb6043819097d712dc5bc81e105ad2fa617f823e85670acc11f4b798aae158425b4a03865e280a510c333144111262248b78973b0c345ce4bd389960dca5d4c26f17512e461f28b9096270c7c5894afd86162bf2588c3171621294601e8a50973f0c345cf4bb386362f4a0fac1f51765074602081d08873139421c49c1808a270256cc31d15b1048e239812297cf11b45904be5867a18725e3c313135d29562648a54856b0ad45e34a9989962a62535c03914d52d8618a8b60970f11d45c3460f80aa183a5cfc469173d2f8e23d848c97c306445cb80a297bf047c2a582bc9477075451d4a4588f229125eec46717152f2e2348bca963f0c7458f4a7781362d5a1aec35d0331036e0cd8a7701b52f6e09a819895a70d045694bd989020d2c2c54bd7877211942264b23889e11542a38b2297ab05141a182d497a715042bc4bd1862a2f3e19e8356960f097c131807d160d2bee18b8afb05752f362ad856c9797022c0c14bc98b16161c19185171402066a517c559145d0b1e192826b041a0bcc163824e83f300ac0fc8b5494ab00c411a81ce814f00bc0c380a714a92f1e07c852c953300dc54c4bc5808a03dc0b6815c8353140c2728522804b009425d81a89457004c5154bc3875226ca1cec39d13652f062918266977f138c2924b5584622d525dec02f013d2eee12b80cc888b000c0684273848e09cc2224bb9878218125dbc55b08792ed6263802d07560dda5d9c4e115092ec625184af0a292ebe29b8530975b14dc2bd4bab8e021c445d4c26b0df10ade01a82b6974f131c52e4ba5806e2902318c5030c612e8e25385149743071411b44d1872a13420cbc135032d2896238831b14492e7e0478182973b0f94230808f03062b6c5c84b9b836206bc12e4b9988c62bf25cbc9e5005e2d9a0aac15102aa007a5cac4630bb90ade15b8b7e972708541314b9188c22cda5c7c34308fe055c0d143b3876e0ecc26f89ee971b118c5c5461b868605140cf45a388fe051c0d042ef88fe051c0d141538686054c0cf422b8b46186a113c22b05de089a5c5c30d0112060a5c4c4730a7e2e1e190857a970b100420a4b3d88ea2cf25b3c47516cd2e0e13e8b7a9703045c15f4b73860a09ac5b94b7f899a073a5bec47513952dee0eb820096f3112c1de841296ef14cc20a4b75869209962ad847d0b15098613282fd04c1174e08c85d296af0c645ab4b73841a08a25b8c4010c092dbe0ea82da96db052c0bb4b6b869216325b4c46f13952d9e190818e96cb17a42db4b63867e2d325b0c46d0af9079e27581e696bf0cec1454b17862a2c5a5aec33b16812d6e18a857c93770cdc2a889ba96b311bc5904b57822e062a5aac4c903952d4e2b385708b3309442cc83dc96a303ac2474b4f8a5e176a5a6c30f06ad26ee09d8585137606725a4cb4904a12d2e2ae858a969316e42e74b4786262b125a2c30f15892d0e2358aea96830c4c1ab4b3f899a13242bf4b3d864215f259dc321135d27ce034817701de05e407b804b017627ca59cc10308252cde1dc83cc966b131452e4b3383be28ea598c311162601e2597c3b90c09024e04c8093003d2cb61de84109657131c1bc4b29863e2c9e236857a964b0ee41e34b23823e107a58fc46f163d2c8623c848c963f27e40c7802f012a043400f45d58baa16d258ec46f031d2c6e18e8b1a8bf716bc2fd4b1b88de2b6258cc09b031608f411b81150992073258bc33f06ad2c5619f86249627279423a82330af92c460dd82ba887f100c21f4b0f81362792586caf3091d2c2e2368aea9613047c15e4b07809a007a582c3f9091d2c0e05b819c96030cfc1ac4a0194020f7257fc47b0ba117862a882950bc12b8e18a8aee8c7b0d1c57145ed89d20e1a214c0b70a3a0f742f685f10b2e17742dd863d033a10a42c24a0382760dfc501819c95fb04140c04afb85fe08e257cc40308352bce5798af7850a01e2091c123031d2bd62a0857a8bbf177c31f4af380f211b418a857b0afa131428a84af0962178c56784ad094e2bac2b383f7050e14042b84af18a7e15ea2f0c5e10b092bbe13f8a2c95db11ac570845508352bae23b848c95d32b6c1e44ae7861211940478ae582160612571c0c10c392b86235848c95bf0a1c03c4add93c216fa2ccc5990be12b6e2f485aa95b3026c0c84ad7883e106c56ac03713652b4e0ea825c95a311bc4f64acf86722b3618a8356959711bc0c84ac980a60e22563c07901da05da562c33906ad288604680ad04da066c5108a778b4216da4e0c16d1471188e01581ca8c1b0e9c3064189805e04b40c4845a89b3012c4e041d189b207422edc0f90549173612885cd0bb513ce23c858a89a7013c53b42dd85ba188c26984f2958700c40e54ac188fe0692296c52d054929560178a54957f00d426682b703992af61f2875a957717fc2164ab980660dd221cc43913dd0866267803906f5)) (q (ReplayFast.packedGroup 6 0x34c061808310da1e6c2d585e913bd0766259801d054906a60de85130a220cc41a38275041e07644f1825d0a2e06a429180c51032138c07e8443117d07660ec81f1096e14dc3d849df868e083c18080d3010e277c2858c3f054a31ae00a8007014130fe29b857b08ba2cdc45a49df98ea15e40de852d002a02823d8c52f0ad5030e1a38275041e075456989e301860c044ed82a10f6206f463580c48f6308dc653820086a71ddc627833b062209d41a9477791861e840e18c4f13be32c43d88337187e0c2c3bb4cb1863e1f643eb88ad0b66169c578879a99572f2c448479b86162fc43cd49df8ffa076e4ef81db1823020c5eac25910d928262a78c1093bf277c44f41db989e0c7c57889df113e2f540a28cb10ac629a4655844303b613fc5044cb1810621b418187a1116a22ec45f8bcb195f16bc6114bd593be020c5ea886c995b06b40d782029957158c2b84ca99836227a578c47115e1277e4ef87fc87bb0ee41f383dc994f009c05049df989e0a0419e89de989f313c412404186c20102627c7a101a6029404480d3189d32961fd88ea85e3080c17882088f8702bc3e14ca38a7e15b25eacbd5113d32860548257151931fe2348b3693d70cec4f54a9f8a7e15ca419c53f0aed1e061708c550f0117261708c5510650aae1a18c7e844b0ab41558a9f0449170e18485c8808301042e181d0993f327c56947958fae1e544414c9f85fe28ea64ec2a114750966170888280b7096402d4bd585ce1d6a2e4c5a50b5617642e482a885e300ac5bf42a985e20aa4112404d8c3605140268bd499370cdc5fe4c95846e132464a4c9985420c02129c2531501325e2ae8a1104b60b5a64ac02b0399324e52c8c86991b130c11d4c118a6615b229cc5430a722fda5f8c30b08ce042c0c04beb80520492402c32f17e1133626e8566847f001c007806e8387020c43641c1802e002405040838636201460883410536295c04181d505ae150415d81c30aae2faa041c23f010611d4608829b0a823232041c31b100a30441a080d3047e0a6c04181c10999020e11f80d30105323e52c8b9e8107020c627c3fb146e23aa608cc4f1822323c44f4c9186762d32627cc4f191f201461cc33b1599133661c84cc97ef147c5fb4c8d8636301c2bf4bbd857a00d415d44cd977a1332645c00d0006028a0e0c1c10601322619b8198990f0cdc0cd4c8586fe25b25f5c3410dbe1b6c5f541938146064a5fdcbfb113d1f4e09b81330fa5320e0d881af04bd2e6e0648b9a9903010c51948198aa21612273c4e700a209723cac32f17f91db60178031057d070617f8215013e00bc0e044e784c6097427381ea81071e543b6808b1031016e041805a98a711d459e89d30a0602a23cac0890f292b0e1a18c52899b133456182b8900b31dc4024c0581a630125a5c3451695133615c84cd0579166619a80b10a3a0f9c1dc859897e70a6c5f94bf587ce2fd263ec10316cd0bce2dc82f2980f0aec26481ca97bb18fc2c2484986e2104422583c6908b00a409348058f4208fc402831b0a8228942bc850b18fa2092402c23f100a022418d8541144a15e42bd88490a1611745ee8c07108931f6186808904da083463e8c29985208a2218c5eb0bfa0f7422584309153081c27f88a898ff11fc0ab81a698fb0c345ee879a98f730a4112404d809a0b623ecc333066a1f62485c569121508fe11f8c778a822e1a637c3e718ed08fe512823f0a22144c2a08c6f0ffa06ec58882bf03660a7c14e8c69024e12dc01484f7040e13ac2b5423f8a8231bc3fe83170afe11c40dd831716220afc60c829d047e00bc0934c798896105263bc0b101b131d61078275047131c62338c7098e7119c1838c71820e0602637c231189f313c44f4b3382922cca4e9cbd90152120427189d298db02b46174c6b895212bc2914c69801600740934549862e15242898578846301e418b835705f60c5c2a08bb304620aea633c08b02fd304e20385550a76304a632c40106b9253e27585709203068c02581a4849b253c480824d12bd318e0138070809b13ac02681e898c300140634c5f80ae05d262ec29b0aba0b5a62dc4ff040d3166022815c98af071c57d45d5808e2a72166c5d5059930261a48c0898ab15745ec4c538ac6055c16c41e783ce07b40f280510885313e5be8c4e98a30c6c57a4c4f863615045d9857b0f4222d4285845d189b0c1c625c08b180e2f2a624c547023f047c15f4c07980e16aa604c5210a3e3022623c55d148e15ea622ca6f0ae5310e42887d7116a30b4620ca591795274e4e9812e987f29645fe41c183820ae261ec307179530ee27f8572987308541804c3786522ff261ac1b3181530ce10983008a8b0c5c0e38545057529f60a18a7c80e7010c0394c3187d622a24ebc9d70b6d30be0668900982f0a744e640c5818a305a0e2c1c502360afa616c0ad0666066a615cb73185317242d547778eee2f2c4224c2789021742089c1130242007a612c5bb184710045eb4c218032032260fc15d034530764de8a1c983709bc428449f893a127a3abc2ff05f22a6a399c75702761cca60cc2ff05f20aea60bc0c3003d3056087801e98270a7c29841cb85760af401a81ca98231d6c607c2e51105303636f86db096d285614f853b1429302e14e801e98130c5c4e689db053e12da5a4ca1d06662d22603c5e9166d) (q (ReplayFast.packedGroup 6 0xcdc0ce49658642314a4a9c46918cd217618f885c92330c2c5cc42c78b9e0b1a2f0cc83160d0cc619885e088530cdc214422f863a2c62025c04b045d243e25f8c56921b0534532477d821e1df2467c4cb06f522461948bda90f70d34180486580a60e3201cc03906e9210e24e838c907b0c6c2bf483785f60bd415d4833802a001c051476d88ea15fa319c76d0c6520661878a2c8fa708d45c047c388c2117c44647b988c2117c421477d88121df23caca0b06e6285c26582be8f2711d45f4437989820de2160c46308c2117c3c9403980720b02360c333106d044e18c8c35057a0aec0d681128c9706b436046498f2a192c13586488f2b09c413786888efb0a745534733805e3052360c1af0401131e26383728d4f131c600469f823a0662160c317006600dc160462d8632276c60583008b93092412289528a5f003453d443997e20b2e52c880484b7003c001812c84af11c44194255919e069a0e1cb87166a2cf20c9c4c50a29030e06187fc81ab12f4262856a8187020c06a8193103232a41a480c313a61f5c0e182550b12145c3ca85b7015e165c1ee88b484ab32a41a48bfb063a083c18080d30fae14bc51380af0fa5070e0c9826913a6030c06a80d3068a18b465485c917f5010e0218c6100e1064e34f80d50d4e030c0c9825504ae096c4f389d308721ee43e182e10385096e0ea8a8115a5095e04180d50d3e0d2435385890326274c069825b04ae1b042b884ff07fa30c44c789810596220a360c3490b12096c3be85c9192e0b6c1518149107a032427e801917ed095e34f80d506921a9c2c4825b04ca064c4e98257192e0b6c15086b580960562353c0d50aba030c0c9825510c9095e4e9825711051a7e0c989d3180910e606983fd1862243a12bc15b0e6624d212ac3131601064e36080d50692064c2c4825704aa10e44e9888310f6279c06983fd186222420c9c08301aa1b041a482750872206406180d30aa6156434f832108ea2e1c29e8a9b0a5e0ad400a800703251a7e35a86a705c21a7a448c8911231233e2e6830091230b2c48646c193a6034c0668c030fa510e606a855d11222dbc5088b4b01a6030c4e98565148e0d1412a8c5d05ae03f40d982f70546277c0a48439031e26bc4e085710ada13fc27e8bd307fa30c45fb896512d6233c1cb86c093bf148428f8159031e004c0018a2b025613f429c856a9123034c4e980d5180628445dd87d381a62242399c7d30e65274e06a88a9018522b6239841c91530d2c19089db18a5027604e81150315032e065852e8b9b0b3c2e6489187f628dc481487b815e1f5a432cc11113d2176289853d0af120f6178857290332c5c06a45cd81fa14be29782a4865b0a54185820d065a17320f1c1490f162de425b81e305b5170e18585c28eaf2d9c086883d0c35170e2338ae48b3307945ff805102dd0fc6238841a844b04fc64e41858b8608940c2425f86622062113c3351159085e1888ac481ab03543fe41f196be0d5a0eec08713c9076e18a8aa0836b0c5457840d5918607c4608859901862e1c29b853d06820c844ed8b3d01061b7c06a81dd068207540ed82f10eae29bc12f40d5916a1b7c28583410642276c0ea826904ea209428a808d0a06085c52b8267054202ac41e87d7190e16cc2db85c70b42089c06c80d5036a0fc402b88a8907b2e5c062459983e2020c2cc8bd48db708cc146459983e2030c5c385370a7a2cf460d86df0db621442cc81dd8a2230345bc81dc8b3320941068599116918be4f28b9717c218bc5c948299916318a3ecc3f101b91e060848b848b270834136859889230834184859283e307c444f80c309220c844f58b470f02230a3d8c005002a04aa3c0c08310da220c14a87808f37120c22d4781810620944288c0310da1f5c184820d0fb20bcc643420996ce2e5c09541f1818606fc44f41dd89ee15c20edc4f703ba0824101802b039d06fe1898bce81871ff40f88c4f0186076c0df41d798822ff20dfc34901a609d43be81d70f02162c22786df037e1e2e18f8bac8f031b7c2a981be83af0d242c4855303ad1df600b8011173506fe5fb81bf063e144c63a41d781a617241a48275041e020c4fa89e303ae032400a82a504b1172613a8349041e075456987b10aba0b5c16d81b30096308413a8349041e075456982d705b60bdc151804b17ee28cc0df823684b30c7c18041f1989e0c7c3d08b1503e2096460d8c0483e32c5418380c3189e020c2e4882903e22194137883c8b931724137889108e21e6c2d585a105c2315461f887a84b31e84041886d04b20c2c62140c7802e0044063425993be030c04182590efa1e043c5425984d2277c04182591052217418381f110ca20f63bb8bca84b3030c41e8c5504b122461a589db13a615f2065c015001e032a41ec9df061632ac4ef8269107a16ac2d08891187f022c6374b1593be227a4e9c51113a5277e0618b15189d1dde2d585a118dd030e06188c286a726f464d40c38ffa1ddc6278353018609d4107808310da0c7c57889df01562b4c44182e10f85277e3eb87a119261e6a3d8c27503aa0d044f142418ae209042b941f18efa022c43241d9883a107c2a183768187313c18f87770186313a0d4c4ab0962148a061c7a101a6030c1a38275041e020c578830113b607640f889d9046e21b4441879b0b4a18dc0d441f195e2) (ReplayFast.packedGroup 6 0x2f6a264c0b710690da6107836904f209744ec84c9046d23f620f8ba5083510fe47e8746832711d459e8b8713e6064a1cec46d08ee122412b853f14662be421f80370739293623b8c0491fb163c4418af505ce2152021c04311f917ee23385fa948b0fdc24745fb821617ea518c13518c919562fb85b4897311e406742dd81861952033c06700c2007a01dc57b089e162c4ed86de804312e401d82dd0041002e03e802f001528be0d282f5032127ce18f878b10ba15f428884b6825f138c2be8503025d268e2ae8a449343013c1c449738a06139425b469f8aba15c2308c401085d136623b8a7e87771844570437b8d3e121a019c0330d4e0dec265857e8103141404083ba8017002c26c41138016044a316c00b0c591cce005873283c7002c0f1496b801629f23abc00b0ead242e0058bf68a73002c29c40c5801603123b3c00b18111cde0058a9a8bc3002c2f046df801628ba318c00b0c611b660058b1e8d9b002c5bc415580160552088c00b0221024e00580928d87002c4f9404b8016012a35dc00b1461178e00585e2825f002c09744b7801612da00fc00b003d1ab623e855b0b0d01ce07180728d4b00b41ba41e5953a0b640f240ff909e147446040fb81f603fc17a818e8cf7041c0bf467185fe0be415c46358016025c31a46638ece1cda264c00b099218c22e4c00714990dae59c8b6686a7030430d401386a6184a005c01306d61b7c0058c008947041c4914369841e09e413143458ac62dba03dc4790b0d006605584a2802701ec57b8bd1068a006400980c906d61b7c33d836907f6240c4b983d712d5128e2e4824c839708ac243407b86d61b7c251867108c6072c03d83e10d5a198c48c86a48d5b2ec45d944af861a31c2251c4af094611d46104367866e2f6a0e5c36703960c540f8c1f100f10ff618a835886cf2eec0e5807b06d60ff20e5c1cb177630d20e5c07b00f203ac07684a3062a279456682fb02f2306c2a081ca80f730d41b3836907620dac36f86ad001612bc2518515068a29ec2b489a100f6268a356c36b175a1b7a342c401020e16262248604895303045ee436d93ae066a1a2c4af0952148c1b5800b0dbd00760608a8c80172edc0058c5500160d2c240836d003a004c60f400b86da0d1400586630d5a0b8c352434586da12bc254801d00260d142ae82650b1205642928b6f0d09197623189188017002c1b6865d068a198c35d82e50d5919761b6801d002609940ac8c77144a31a4521866280170cfc5a6836d067e099400e801302b2198c5a0800b024a290a1b6cbff06da1b0c3388463162e1aec18386cd175a121c30a85a7135a2f2c081890b0cb91b565508bf086db0db45db86d90daa1b3422f8401175a121c1dc85dd0c29324e09d8c6499070cfc5a04c758bd2185a633c37f07b1224608e889098c70c7c2be4c61860e121c2f78c7098bb0d2c1324c57823a2872305c4630c15246624385ef1231047608e848698a728741dc80b707ca2802627c28b00f12ace1a1814515652fbe2a38bee86db04641b643f1951a0fc405445fb97e217ec20a4c4384d631061068b49816e2d22612cb0f0a29308628a8b5a983700740058c20915b0a6c553436d86ce0db445642ef86960bba553c54106360af2469c39711a5242e03581788dcb11c420e42bf83760afa1eec3dd0bd6169233dc3ed0cb912ce0838aa687e30304292436b891e309432e83f108da0dac1b68c1a87e31b340098019019219ec05784b3095e12a45f385230dca0fc448386bb0b06242c5cd4c3f87720f9c2144c2587ee30d2259cc3f09661aec32e86cd07e32f9c372832b08da123423b847b07e21b6433d86d5184a2ff261fc36906ce30d41fb83b096a711b424644b388da123423c8477095212cc18a835706722d4a61acbff0d852b0619e8ac0986307f42804c2187e204b24abc35112ad302e23d8c0588de12325ffcc2117fe3014605835103fe01e435d4c21980a2ffc60581ff12b5302e1b38c031815306e23d845a982b0d1c1774c11889e063a605c36912d930161b4896d072212a4251850106ce300e4ba839512cd300635d858f0dc90fc629f836706da0fc25dbc47d176d2ffe1b4836717f7259c4b6839711a12f761a381a497a70d1c0d14bb786d20db45db4ae981162ba25ddc36906ce13fc03683b4975b0f943664ba38b5e2f5a3f3c49d17451d9e08481050ecd1cde3f38763020e1cda1eac90507aa25c25cdc46d17252e661d08a8684e714743ff41ab847e04aa03dc5830dc9010603d81ab048a010201ec03d04e500861cd8020887b157c21e4b93862a15ea268c4b909a12e060fd8b5496bf0cd450e851d0b722f7257ac31b08da2bd2533c47b067a068a529c4210806294c20d844f087d294e022802914cd10de21b85ec85d30ba45294b35814e13742804b198a4e294a27dc59b04b9029e27e84c1097a13ec2b48b3d1766095c42e85790fe61da43f487f70fbe1fd4085808f06e224a405388f6962b163c4374b0988aa1222583cb070e260fbc38a4b0787ea0fcc4514355861e20dc1aa4b018ea61cec047872883d3011c0f44ae581da01e2553c17f154317bc2434a7b862a15e2538c45f146f2e145388486946711ac4df4a2d94b20662515cafd14b22f6a4fac29b161120f62a0883c93bf0d242c449d389be0e1a4c7c4630dd526061858180833b)))) (q (q (ReplayFast.packedGroup 6 0x12c425584a5096a005c00d8c0c802f0d3c1dd8009013e19dc0d78011002e031c50886a901421a6c0688a1d016e16e447f8907048e1a0c12682830d260c1416340a186920282063c4b1095614941a480a10aba0802050c1b103661aa4180831b05c21a8204fc4b109560fc2004c659003610ac0048187013e0d2c324409f81a6006c00489e505ba021c0c3842b0cca0d243288652801319b40698009002e06c406381a9068e06cc180831f013e10ac00d80a10c92328433388e6835306a433b866d06520c1c0eb86c8835310ac35b40c781a606b406381c1035219a433641ad8cda0e34069842b0036028432886650c722a3418f80ab0c1606b2332c38d08560eea1c6c01b071906b60d686910d121994347868d07e609bc4d88c3c885719cc0c3833b0d3610ac339818701a60cec0638677015a2412339c673062a0cec4ed4673885619dc215869b01a6031c056866d038219a646f866781161b2232fc08b0c9d194e35b86770d3609bc32746498776030a322c26d0162182a1ddc6450d6d06a60d4867685d30c2c5e541ad8c920eea050c009002e02840d6401b95ea006a0d6c1b1035a09a403c82e9063e08da328c3f30d91193e61680ad13ad193618384690301192e2368a348c930224045868e8c8f10042fd46438a2e2d2210ec21d11de087e32188e5043e239a322c58f0dc118e61a589da8c6311d40c642e98d6e0ba432c45cb8a3a02dc4dd45238b5a2b9a215c33d062a276a1c6c4b10956129425a8c0c85d309c43494201835e06cc31c41a98cb202b434d407189fe15ba00dc46d0022005c00d832117122f8c59081a901922f8458980790cee01c432882010d6106a659e84b1094a3092038c32108da2bac0d78011002e03245f081a91626098403c80710cb208060d781a904c21a6c137824c80e3193435986bd0d5e0ba434c401b8d42002400d8071024a0804215838d0da110ae0858922840301c432f801b0012049435082010cd2042449143bb8cca0234333438d896212945788257063e1452038c46d17c601c216bc96d12f610ac49c407180e219da089c131191101c61c682d70d4211b425581af001206c400881b3002e2bac5908acd060203244f7831f0776148c03685cb05aa01c40b686450ca6193c089837f0ca2042c48f45cb89560024008801b096a05842b38173194604b2291c4b1095606bc0d8864b17820a321ddc009002e027c2e586470c6219f216bc46d096212ac0d780090362004400d81b315d62c84247852307ee0f7c096817302f2058403480e305ae099c2a7867f16be1a1a1c6c46d09560024008801b05ea2bc42be812d1616123c0b9817902c20b442b883af150a01a458242e988ca30fa15cc14d14d10abe232824587722a92100c46d0012006c29f8b89024a0eea0dec53f137d044e23682570a7e10842b9841f17862c22038c1b3035a01c4299811306360aea089c6a100e221240698009035a005c05182af11c901c634180d3035e06b40de8339068208043418113037a0ce41a080d3035e01c416d85690c9101c633980d3001200440388163058a21240de834306820bd425581b3035a05b40a682b9071a091434088e111d2239415682e8848b034c06381af035a251c47f8245123919ce06981bd06720d0434184ff0c930a346564201851a0802122c2ad0c9106f642480d30012005c0c3809f11d9061e0d981b106420c02089c84901a600240d88011036606b400b88f1129a027c0de81130ce625841228301030e249c156868b04e21a72122c1af12aa0d0c1a080c7048a2422339c01700120044069884911e2027c08981bd051a06b44a681b103660d041808187124e0ab435046498ce602b434b42458c92091434c46818012005c05145cb835a2394004801b0d020abc15688f10b962382462c06d18b521263188692843b190c4a5821d12b9190e1118221129118c604481dd0cd9178e2b482d68b9714fc09645c585ea0b520dec3390626276a032c065037a08022a5c54b15511646046808b0ee1149e1f686e68883121455e875282cf059c464816b1235059e0b381691189098e131863104b910fe006800301410f7e235853f0aee0eec56a8aec87bb0d1c30e425187ba2f2a127c3eb06fe0f7a0cfcc1d0b49004e00989e4833b0d1c060819e8027093c3dd819d1106004c43a86a90b1e2594442424f810e0674441801310ea093c128870b04de02b461685b70b4203641f9887c84a3093c0098875010e026c4068b3d0a162dcc60e85c4849f11d41908835033a220c0098875031e040c43e84610b1e22141a4826515e22e1c440887f0a660f9451b42298ab214844ef41d388ca21220cec46f033a2c84442419d833a004c21f8874833b067459d887e833b11bc0ce8aeb110106765b3887d08ca040c20081390be62ddc5c3413988022cba009c01311062bd4189835700f20cec41a8b3d0026220c5688855010e142c1348b13101a0c2410682290b8a26f42e588350026220c589880d041a09a40df87bb0d52178c442833708ea0d3c57585911102190c29384410e1602b40ce8251049e04e428d81d288831104009c0130e162b7c3f6401380262c5c4424013837e1eec1898af110fe117c1f68013090d1106586888288130c4c2378acb14f6063a0a8c40902a2110253dca6700162f92519c08918522e3232acb850caa) (ReplayFast.packedGroup 6 0xeec2ac89de8aa7154c1dd457f96ce27945cb8833064231dc578812a8a931e7c3ea8669116514d6289851105b9149615082088a1f163c46043c9909e1e7c45983c90fa913c62788822845f04f4086822e89e309c444e44e9909e09bc44e43c987e6197a04ec371079100e618e809c8003000401c449b987a022c3bb40398072126a000c0390001126602c87d8876f0ec427483b6889b2ae450b8618885f0fcc459441181ba092406b43c782660dea1cfc50b05510b1e13582c6870b0f941dc8a1d016e147450043658a921d9c1b1c4e314b62eca1b0c38507690d562a0835486bf09dc40c435b863e0dcc26384cb0af100e61ad85af007219f4231836506c611321adc35b036a1b4c01c8bf106b619f4231835f06ca0d8c30285e50d462ecc28586cb173e0f1c1f9869515ee196a1adc35b082219f421786be86b7126420886b900361b5c1cf854f06b62f4433c435b86ca0d841ad439f88221ae400d86d709322f641cf867889331044355855d148e00e41b286510d721a8c5c981b50a6617ec36942a385462eba208c67d0b1e1044371442d8abe15b2208c42d0ab6104435184978a8215b2208c42d0cfa163c2088496885b126433e858f00720d941b086d70da61b8c20886a31766194435586cb073e19e45ec80a90a9e140c21683690bfe21742d38b9f0d29104633e803917e2042c2d485f70821126633e803915e2095c18f850b0d2a2e7436544978dc6099417a8af10da512563f38a5a834b0e840d244938a2615fa1adc13b100a0d6c21a440d93ca2d9c29d805d16d90e4625289e482ab11fc1d081a102aa28ba01cc40d0cfa19bc01c81b50cc21b4c63b839102121a8a01cc0390cfa10be2c786b888230d7c1b2845f082510363378b670cfa040c1c8866c837311fc560833d13ca2d9c00581a282ab02440aa40398cde00e437186d7170e2cf41908af103721a9c4f241b98a6e13141af83610d5a12c44c840398cde06e459d8038875b04fc0a484a4807300e41d6845f08c21b121d6c6750bca17cc1d643cf87ca121a1d6c35f06ca0d8c4f28b67010e040c20986c50a4a0f3a01cc03906be0d941b186cf0d8e2d9c23281030be10e8605e83a0874f186c0a983a18172007a1cfc36506c210ba1c8c35f06ca0d8c22f85f0837306e43304153817a054a0dcc66f03722e2436941b9807206e4335839f072100ce190847500650e7e1908475081a00ce01989e487230d7c4b341b98c12199422f840d084a12641af8365092a124c24b83610cea191433985f30826104408481650b0614d431586290c06188428783a703720e4427883ad07420e7c46c43ad91ae0eb44cd41b986c206e44ce88d7005a2caa0dcc1b911ba236c50d8003165506e6024884303710e9e1af8361074e26644c888d50092286a1d3c35f092a124c1b0839109e2264446a83a7132919961f2845f06be0d8c33280870792179c53a466593ca19ba304c6090cca19ba33ec0390db9199637188a90cf1182601c836506c619942ca860908be1194363467586ca0d8c302464586ca0d84322467386ca0d8433a442f827620141ad842e8c9714fc47e403980721b2a204c3870712127400183768073123c1f0803906ca0d8c5788b8904ae0c7c337850b0d2a11a40478aa486d711ec5a9403988120d7c1b283630da6119430285a50be61044299836b0cde2fc45cf86a30d2a00e44b3436b86be11941b283630c0a17cc1b54223844625fa322c645157517c655684128813102432583e10be219cc365867d181619ba325c64b0be119ee14d8ac28be317c433c4409881219cc24746758c8a17fc2174409891e17c41f086b916c2142c5e886750cf617c433784090cf119f61af8363187a11a4574400984f200222f8c5f117ce1b8a2f8c48f0be219ce1fb865a8be3034c1b083630ce602bc1ed85f10b76321a303c607079119ee1b2836308d2022c55246778b4e31ca339c6cb07ce196a336c6d3023219ba334c3290ccf0c1c0eb466586ca0d8409a842e8cb30f842474653861e28a2328c31b0a82311a324c0b1015e1eca0d3c0c5034d19161b183650bb918be19084750c5d18e6236857e8c6b129454880848a770434252445b84ea2b4a04fc4f7037626dc04f8afb042614ec16e40fb81f6116a29cc3210f2514962858b3c8a0b085404244d585f6277225bc34904f2278a25acb0f0fce2cf20e0c4c50a0a0b72004c0090381002e004800a80cf002403344b1801225ca097c009025d12ae00489f2832700240c9440980121022252c0090c6910ae0048732880b00244b543f180121d5a1ddc00912150e360048538818b0024062436980121b7a19fc0090d99055600481548223002408840938012024a063c009018d0bb600486d88097002402542dd801212da00fc009003d0b1e28e8c408553023c6158b9e849b0d1c12c424790660822117cc1103450806256851483c7015426a41df86421db20aec007000605720e0c341041e09740ef831f0382326404941c1863e0d041078a0f06d106f617d8aa6836729dc11741b187da19120d7c4670cf506b61878bce835311c40de415188fe05420c3c0130f0506161d28a78802300440f140d1861a0612063c27d0d8500e6263803881430bb4154409f897a243a00dc33f04c90066202841c802f00641268907048e23fa004c009002e1adc56f8682802f)) (q (ReplayFast.packedGroup 6 0x1aee17d8c06847b28143594213830e2e7c40641c9812614d411e823b04261aec0e482dc8d731e145cf880e8d6f1eb45cf87608d671bac5cf86f88d370fcc0a846698f562e7c3af45918b221bb404786fa8ca7006c0e9435986b20394560463187da18c2312c69b01a61892278c3ed0cd100c601884f085670c5c15945578672194a1e4c07d07910a8e2ab82a288b7083c22d401190ba0042331c30d1465126e0b1866288fb118c2434441864e0ca43d941d388fa074c24d858f088222dc2b286b185ca21f2357c3ed02a11a8e2c788b689370f940e9447d83a609d61f2889283a7126c2c781d310a6126c0e982750aca099417a832315e21ee439f847d0f65126e41f81d384ea1a8c2c781d30eba22dc24d853f0bf6095c5c388270a1619de15487a289371184291847518a20b9c43741d38936074c13282f515e2159419384a108fb0dec24381330c2a061c33b887e83a7156c23e81d30ea5126e39a826505ea2bc424d826505ea2bc42b287bb0f9e29d42d38c730ebe31dc354c2e10f691a8e44986a90d460e1445046ab973e2052351c6a9066609d4351856504ca0bd457887c30d560f1c43846ab8ab611f40e946a984ea1f12351c72f0e961a8c1c287508d4711f4397855b03a510f6230843c86fb2e7c57e880884eb0df42c78c5d116e0df462e80810b1e1a8c13a422b890e08ac259427584ea11843d188270a462e74285825684eb1cac39e8b9d0a162ecc5c782748d47163c350c4610bf61d74291c7a318c222f2259c08d04da31ba1bec08111260df441f443d811e12ca1bec78d0e9e11841be8813173a023c28584b304ae22621bec74f18ba10f423084871232184c42f8c1318a21a04228837c887b1474450437d8bd60ee423f83d906fa10f218cc10710b5055604989d481032794190847501023144578807d048d048618682950a4503ee18c81210315020623f8b3d08ea27945cb808101f6055234ec46103951a6e41f826d102518c61f2870c883714fc20d4625975209c440341cf839e00d4018863080430e6c010407d80fa10ec03e801b0c4a0c445e786f10e021c841c287148d33118c259469788061b9234ac4bd1919084610880848d2700b4014841c8c4b01f421d86250d1b0334346414b8af2052c2b6469182f21a3e54c83b48d1b1924482462580fa0cf4312415f82be2342345c3fb13d1103e4918979081e259a344cc0312d905060a081768ce706ec60c89d4823b0474616466d87e6211a322c9bd185a1f3a217c19f17e10e0e23186d480fb01f4388858f0e2a1c8423e8c5d16ea156c37887010cd2074e1dc80b7179101f62fd807d01b3304c2a0842d0d0101f603e80d90f860fb442f878d154219b206cc07d090a0fec23a8b87167a12ac299850b00661f0c1f688991126121c30a85e70bea074c44583830fe101f62c78673085e22dc03e854117662e1c2858c4d0f4501f62c78673063e22dc217886f060601f43ed832917fa075c2d987a30bce11d459e850b17da2cda03ec58f0ce621bc45b88bd085e0fb403e80d90f46022c2598c150eb901f6322807d05ce1d72339c48507f60fb462e8b750ce5036643788bd116e1e8c4298bf107e6022c13785ab0b42036405582e1055622122a5c4710a951a1e06689030d0702bc05887ae857b150415e8bbd14451a0629a8bb28cff09bc3f0467d87e61e5a33cc5a7187a219a33ac46308be1e22339c0cd0cc119be44d886117e21e3a0bac25b02e90936107824c8cdb0ba44c0810b111919ae335866d072a234a336c96f07362332335c96312d20e64465417f82fe1e42249c31f0a7a124a334c3e50e29199618e818e8cc31924481465f840e08641da465b87e6224a322c4750abe12aa315c4f50add13e6486859b05710ec62288aaa85670bfc1594383870613e41d846298d76021213ac2750e920b843a241a7868e069a13ac2e505ce215a0a5c5550a69017e13a81bb00be2dea0a0c14b028110be22f842e8c430a8412c44a188be1184457449b88be11843e4442f88c222c20a0c141003d05461f2871680fb00e42d1814708860544525804f08a2007c03e89b48793077421d871b03ba0ad4217879f0faa06d41e488b9109e09a43fd8c2d0b66169c5f8886b03760d52217cbd103b90ad60ee8b870a6e01e45898c8308ea2d6c18a8ac503e21f9c2b382b5091e279c1fc42b58e36126c0ee8acd06761f5403c826908ea27b4043842f0c41080618081df856a176c0ef84a104011886327884e8c1308cc03c460381021e6a2ffc00f000604aa0d5c02903550a9623a82a4885f10bc45f44f196fe29540ef449b837e07721b0c4f506c1077644e849b08da1c6c45983e703ba1e7c0458c3d08d216ac2d085e9166e142c2be831f09e203640578be30fa907764598b8918162cf445c87d50a1611941948bfd0b66179c0ee8b368bf70c7c578454990ba0da2128c0b104a10f2e2308371090e31d41e5450f86d2277a24dc8bf093613a6287889c822f11d408b8541107a1f4c318449b8e3617ec24d83ed113a1e7c27484f11046182c05580af151a1f52274c5530a91126e274889d109e1e7c24d88b28aa72174054855317b117ee38d83ed08ea1c6c2fd82a58be60a922fdc8a90faa13a442781dd0c9d0a961a4832118ee2e1c59e85370a7a1f9c1dd873714220ad415288330c6117ce42e84ab0f16) (q (ReplayFast.packedGroup 6 0x21343c0882c847b2e1c29982eb18ee17ec115c7b5087a1f3a10bcad9056905fe00d8461042e05fc115823d11421e8c4138b9f0b4a16a42fb868506bf06d445e423d88c208f41fe875f0cd206d42d285a90c821f3a11ec461026a0d9c2d985b50b4e165411e81b5144a0df211ec5f508c208f43ce840113a217742a88449030e040c08488ad0efd08f62d38b9f0782207a115c4610456121c30a85a7078e1adc18a8ac5047908ae230822b05d704d419b837a82ff13a4411831515e222e40bf879e842f006c1f284610bd6085c115c3fd036a11843af87cf078229d210bc461026a121c1bd86130c2a0bac19b832f137a169c10b887704560d7c3124217863e2bc410b889b18e21e3a2f5c4e9042e121c30989bd1102287c3ea422b86f60cdc11542ab88c20ee41f284870c2617ac15541f383e617e234cc551146119062fb86848c7f1aec5d945b98b7218fc12f422b890e0dec115832f0f09189650f86c117b5182e2a385728aff18945d5404b863a026c025447f8ebe11fc3e7452585d62f2a273c461027222621bec37d0f19012e5278a8d02ba012c0c544af85061fc201dc3170a822ecc42e8511007511fe20081af020e11fa1e6c215079912465f9850713fe3062050c0a1092111fe5dc8412887b042453843c18bea169c2308401020e06bc5ca83c108250f660da8868845718542d38afd04561eda155c2ab07b1109e0d08bc501dd0f3e06084e703390d165cb864116cd0aae21386048037020400d8b750d460204257889283731c545c5881a81030204155847f003612a42784081855602040dc8c5d03971d742c7874e8373020400d82ab08fe12a403e81b90e52072c1ac4081890a0aac1a283cf00fa006c1fd8b750cf6020405288eb011a14921a2c01b055611fc254807d090a0fec0dc81b5014a10f41a2857e887b1be438c843d0dd50d1604688ea82af055c1a244978a9e125a2bfc76f140a1a6440f43cf855611fc254801a85570f3c155875d0556006c2c7874f062a27ac39c435986b21cea203c407175d0d665cf87288557006c5ba82ab07fa0aac00d831513d61ea2155c01b16ea0d6403e84850c160fcc155867b011a15fc340c0a5194919ee413866f8b1e204a155c60b06b201f456783f308c20aac243465394b22e2a305c359095e179e38885918b1e1c82292c5250b22023c2c786e88a4b1bdc2c786fa895f30e400d43cf96ea006a1e6c34114510d6600d8b75079e0f341ac8613137a0ff450f8013167a2e1c29b853d06422bc423a8c5100360d0458787e70a4a1cda24dcc770f69126605d80bf003d111e1b88b24879b0d6400d8b75079a0ff63e2858f0fb50f3600d8b75079a0ff42c788270f462e7c2d289bd143e26ac44281310ac62dbc3ff43fd96ea2284409878d173e16944de8a1f191221d4098856316de1fc21e6cb75079a163c1f286a0879b2dd41e683cf88c20f3a1e6c5fb0c2618544de85a7143e0f3433789cf10ed0f366438875015600221e3c6ab0f1d0d66571801a86ab0f9453a42ab8c2618544de85a7143e084a11ec6130c2a26f42d38a1f0d7108ae3098615137a169c50f8afd10ad07ce2f48b9083a70fcc38041cb8bde11f200dc01b108e006c0e981b508c21cfc42581f300fa1c0440383f30396121c04687790c2a2cf45c38c770bce17d4285853310560f340848c7883e71cfc18a81f318ee20ac562822a83e71de439f81b5109607cc0bf880683e71cfc14281f303b620ac115c2e31069006e00d845f08c2074c06ec1b5115d006e0e9801b01b9072e1f9808b0d31037606e81cb00fa08ac40e871703a61abc08e87cd03721e645508b8a8457074c06e81cb047a08ac0da807d0d361cf4410811d0f5a06e43b885910d3108f606e81cb0e4108ae1f9822a8397194c0e580dd116d072e0e9801b01ba074c0dd83e503961e8c0dc87da83971d740e581ad0fb507ce628844f08a2304c2a081b5062a0a1434089b90abe0bec2b582bd09be111a0e5c17b036a04a40bd81b5062a072c19e835915be126c49041cb8cba1eda0ddc3e518ad05fe1f2843c82d72e7c0478c2882cf0f94550412187ca197206ec1d301ba048403e87530e2a206c0b387cb037206c43cb416780fa206c38a8167023a21f4583856303b6279c145412181ba16040e98753062a06d4457812110362b1443e81670f9606e43cb81ad0a3a033c08381291249059e0da88af143e0b8c2d988670b4e31dc257879682430a140ed887d05c6219c1aa81bb0fe9037619a81d3093201f436483c7067a06e40da83fd09e209a406e86e70eaa1cec394820d0c16198c055850b05562ecc3a381210e8503760e9833d07fa09a40da84f100fa06e4242816701ba30ec2a0816b0efe0b8c0c3416b82d6281434c887f05c621a20b5c6f9087a1c6206ec4870c2a185c2d385a10d6608f406e81cb02d605fa0b3c5630cf6055c4f3812914d20ffc0f98166878f126403e84f10d8e1b2c19a86c518ee004c1e386ce8d8b1b2c0e986c9093201f40da86cd1876150409486c50f761b3e17187b48d9b029424283ff11d6121c2f7823c8d972b3c0e946c9893201f462781d28d8f1b9c39a8a210e751b1636284a3023a1baa362c7191442207a24cc1d315be1262361c5a517e112660e9831509320cf41ac83e512e112661c287a88397072c24c46bf836a0b0235ec51d0fb5) (ReplayFast.packedGroup 6 0x3440b5422596fa2f540e3c9e500d205561d6817682970c7c0a5405f8a82017c0aa82bf002a043a0dec32b104a1e84428820d04d60aa4068c0d10a16170a004c009113d064e18f820f047227641a48c17038e1d9c2f040bf833a0d4c1a380c1027a050c1e780930a59019613c81d5044a019422d40bb80ba007a004c193161e0c7c46187a1017600741a480090fae220c5ba8af1007622fc45d843910d902ee58787a111860c7c4288af102fe22ec3eb8a1d0b66169c3268bf1020621b40de803a80cb02fc05d8065003d052e216814a83930d241dd415584f2083c0aa4009869209e4107831f001202fc1e38a0f0392078429084b6865b110c1d884b10af905fe18f817e8327055c41288c3065a00741a487d706522dd406a8193117e220c3d0813b191e0662196c82510a209ac10685350f4216ec441819f0fae2a345ec80a90156156428b8a5b065a170e5d9886c8b77315450886430fad14d623a89cb0a6a2f52296c06904fa03ba0c9c47516ce272c19084b5170e064c086852c8aeb01745c1452d8a5a295a2a4c13102ed043e087811b003d14d625a8b3d0a3f296c508438d942215741c6856c877717cc2278b6b0b16147c2a4415580be0552151c3bb16d503565a5855d1422115422785210a3e0a8c16e853d01aa15da298c4510a2214d42ba85490a6116e61658b9e87c72e8c2e1409d88ca0ee41f1809c8b270ee41f18c668aa732bc573452f8b722012291c2f9042a2f82224c449070d0646252819089cf18042e74365811e31ec5cf40d188d2023c068419f833e2e7a105c0a906ca2f620abc75b02ae082c39481b50eaa2bd43a1831508da2b1457587470eb22f4421c873484172d84105860915a1082e58b875d18721cfc39d87530b262c34373415789ce1d3c0ab8af513461d0c104c2e10e8d055e39d874f0ea61d741958af50e8608243948359160211a42d285ab0bd2055c39f820d04d603420abc9bd08d22bd43a1832b08da148c373827101a20b8410587470e7214bc39a81570eb20ee459b86050a16100412b87548a5f07541a08c89190e04c40558b6f1476099c17b812e8a472bd43a1832b0c7a1cd46448c87026202ac29182690e7214bc64f87468a5f2bd417087428a4711a406882e104161d1c39c827d15a5082639d875318162e1c59e87350a7a14542838209058e1cfa104cc0b0e6a2e243aa832115ea11b45b38aeb04121d64503840106822f5c00985bb1009139e39c831f08da1d3c57a84930e8615f4255851109ee0b843a3847f867e15c2224c9a104e90f1e10783410c410df627b894e85571c9c3a6810b0e8109d6272859b04c1057608383c70036084c3cb815d0d620aaa0aecc55116619443e5886708c628ac32e832904e9016e1be848680970d2c240804b149e2404546852f02ba18b402d80a8887b2d8c10940fb949e054c546814f094a03ec1d044318cda1bf21e3cb1704250b964198c8b02b1084e08388b7020e084c11542ab820e224a115c58f1125084e0838213159e21f417181ad10cd084e083801b159e22cc0da87cb10fa22bc0a8c3370d3104863e581078036041c0a881211152048400d810702a211841098321170e31dc578853307ca224411542138faa2cf45c38c77098a14dc43582e31102284428b83bb18a6213a090c01b020e0544090834b0556315401d83c705ca084a1e3c46102cd0aae62a82ab07871dfc1e0c2e1030d0aae62a83e505550efe41a82a910190aae32e823d85ca2152090c1070036054409083e508c2224411e412182421944172888082431e7c090886a82a3163c1a784e902a211d41908b8718a22bc4299886f117a04241f28a7082a3163c23087a3024221bc51283e50a45041e00d81510556041c4548321167a2e1c2748af10a1614cc5b389e50206021c1b1c461113207ce20081af83e61052083c107055611843c683c7102505fe2a9834b01522f645278363177e17346194107863e0aac00d878d113a118457888990802041c1e08615090e05fc0d783c3077e17c21e3cb9f0b4e18541af437d8862184a1b3c5a50bfa2742155cbd102a105fe2d286410b5105460a882ab162e006c44e8c7702fe217c171887486bf09d424342eb86262bba0bfc55d142205fc4bd42ab82a22c5c00d878d113a09d423084870cba184c42f8a2509cd09de0b38b9e847b1d7c23084870cba184c30a87b50b4e17d4512847e832f059c334417f8a2e0aaa0a8c17f032e228400d823d170e14cc23a846104ee0fcc0a887db15162b8c0818853066619541af4277803608f45c385330642118424386130c2a26f42fa8c77036a09dc2308bdb06660df44f587f90f021faa0cbc01b02fe08f40cb8b870a660c8423a846105d60ff41b38af1078d0bae00d823d170e14cc190846105d631dc0da843d06ce16cc2fa844908022cb42ee44498b66169c43482e3158a084a175c32105d631dc21ec7b5158a0b8c3dd423d89d20ad410bcadf0ff5065e0bf84750036118410b819707e608f456c8150878f31442d9889910be17d43c0423d970e14cc23a8ad90de231dc2fd83370e0e1c640848654832f2e1c2998475047a065c2fd8c51113610f44304197847a2e1c29984870c2618544de85f5032e31dc2fd82778f6e1e043e84197967a2e1c262853317b6065c1918333015631dc2fd853706fa09dc107826286fb))))) (q (q (q (ReplayFast.packedGroup 6 0x8640fc8183127607bc4638933004224da0a5c43d012f025c14b81a30395025e04b8c7702ba072a04bc31b022e012c0188c770a8219440ae85790a16052c1998183033216cc2d38096830704ec3a3414b8e621cbc39682a90e45051e09d8012822f051c08b8af70791045e0258031028e02043ea811710462884105871a822f22cc040c1470306012c08b808115ee01f2040c14b0102152c5be81ad176615042858b9d0df2207c045818b102e30ec3ef41ad8dd628843b741178306051c025803101022df40a58bb301b21bc4285875f022e1eaa0c1c01b0306051c02581ad037301e4142820a835b01f438a8b7d0d7e1e5c61685b30b4e06e20c1c0310f95052e2a0814b041502ee03180ba8017002c0bb4147809600c40a384e9113a2ecc63b88b30a161e7c15481a31045051e00d81ad0666304c18d854118a22ecc06c8147179a2e1c2b9845d0a161f9c1a6867b097a0b74106850706020a4c0c1858f0cee22da0c1c8930f1a023c18685ad030506b61fe85411799012e4158031009606b411881e284a30fd424341d383a610c20f1c1e304172b7c1d641e38f66078c380864908c6214c4038653190d078e63b8778835b2d8c025c04b03460c2441f41a38a82314401d8bb310ba113c17d85110a620da42b584db0b0d012e018804b0f662ecc2858541107e0c244038779108e19445e68b9f077e0b2c427418b87de0f2a0a3c54106360a6c486856305722ef415d81e30add012e5be882b052e1cfa018c04b00622f4441f41018bde2e3207dc743020e219a018c04b00622f4442f40bd87e6219a05cc26d101500c607d8030812f0d643a940318096051c05c81ad1142062c08080bd012e1e3423184e911321474115803110e902e65e88147009622840d18463017201f415f81dd144a1c4443a88990456196c2a8808b090e1a7430986150c6e17f42d3825f13a2254c20881310206317a05cc1a30afe19bc5d980b90e21068e5e88b7d0f19051e0d682fe822f09b416c40b9841a142c331404b809620ac02580b9022e293c0988a8d01560bbc19380a917b221ac28b84e30a9e05fc52d880b04ae09ac51e825110d1045e0258b148173012c14c87428097051c08b804b01720c22025c1a304160adc025815d0e490ade109873e841705ec0ae873e8347040400d40b98696120405c40bd817a0c5c15b418b86860a6c30d8145009a054c0c54147828e03ee105831b0a8215e424a80a881732a3452789010172043c0d18404809703ec0254147869e051c2c78a25117a128445b80d909d20f9424383b916e2184a17fc2990395051e1a7814716fa163c33d8bb30f4605ae182826b041a142c0b588b6828f0d3c08dc213039502f65f78c49138e01a4535409793962d5c04b809101790406080811b0202051c031817085330574454821284a3139c4e8411785fe045c383820b0b21045e17f8299022e20ac1058308822f045c128877f11522c52128c3070b1e21bc054851704a2219a08bc11704160e7c2c787a2873f163c23188b707e62a8461e42ff85fe1c0417f82990e0e2df437586f917660e7c38a42ff85320bfc4158b7d0ef2118c4038b8d0b4e185433684868613163c42942ff85320bfc2c783090efe22a4437430985320bfc0d8880a85ff09bc1a78b7d014a0bfc146876f0f2e023447342ff96fa02945d9850b04de0d3c16c828d1036281447342d9841a198a15fc31706860a6c559854518660cfa15bc54717be27d42b9856d053e133214cc34f05321d0c39f854103962ecc5c3834b0076142c394875305521cea14cc29918aa084a14cc2970b1e29cc43742978a822e1c0ae402f805e00a4077424982862a22000c333041a0c245cf85a5137a18dc2ec8c89190e0a4c14c829702620b642a785850a361464124800082df01a40a2816f021a04541d3429d86662c0a0dec179056e15ca093c0070006058204dc03706ed0016002844480131ff417f800902c606f41418541057e2c44339829d01360264512812685ff06f457b82fe824b000c09242ff913e0bfc43640938292024a1b2c13f0661024e09f809284eb2afc0e681a380c605e2004c1bd15ee0022080c5a30efa0e8205ec40508a2113c0d181a105f602f41d0842b020106de09d855118c906ce184820d036502d613a89fa81670bdc2e24001841a0c240b58365190e14340db80b5016600020dec1bd113e2b7c3fe43ad862a2d342a0863e866301a40bb42cd82760b3440241bd837a22d2195ca950ad508e625385210a1d06f61a78009181e08e41a78009037a0bfc436831b0a8212445d942ff869e0b9c00441bd904a1e845cf85a5137a1f5c1948bdb117e0bfc46181bd143e322444181310ac62dbc3fe42ff8aca303a11cc34f001211d462882e710d9073e1908475167e073a112c2fb05fe0a7c13141b38a3a0cc20c5c0b900d2043c0b7406584f2083c03281b28013002445a40d184fa327a05fc279041e02fa032c31d0072026c0c5852d021a126202fc11503190026004889e80630ee4018400980121ff2018c4010bbe097a004c00902ae0344018806500be2f52018c0310fae12a41a9844f11063144170886c806301a401888250f422e7c2d289bd0a923222018c9e516ce2df401885750a7503460ab80090656160442880d10506033c28e835112bd03464288825060a083413582250f42) (ReplayFast.packedGroup 6 0x4c02d81430b1e2e7445b4143803a03442fd82570a1619ec009805b173a224a068c013003a016c01080bf07fa050c2c78329117a083409d8bf1026222142d289bd033602ac06887fe817f004c00e805b004202fc33d812d825a163c02f88b6825b017c449405b8f46163c3c6401d80422b8c02d8021028e05ac00e815d071a06443da81c9025906461a48bef1892285459184cf054505ae01d80fa82bb051c02d8021002600740e480d5032e07ac096414780b600841a480130efe1e346288a250ca2113c3ce81870b160c942a7801d19261d7a02fc46304ed016e0108ae30042007402d8463054e03540e4815d028e017c5f884390b4e0d5443e415d8392035412b850b02ba05ac4068b9d10f905ae40282e1032105763d58b9d0f95017e231887f028e207c2dc88ae80b70a9c010801315c61e3406a83c280430084567805b00422b7c009805f00622b340dc83d9064621bc3da81b710a9017e5e88769036a1ea43fb84390fd9016e58b802180b6004c02f816b023600840c98c551422145c07d844108c6057439f8a2b0f6505760ae812118a61d4a0c9c021032608f43a1419382ba08220b5c15d0e51017e02d801302ba1d3a02dc05b0b1e017c429816b032504ee200843902762c5424b835c82d7004c2c787a30bf6095c0b5867a8327017c02d858f0026214c0dd83fd032622da0ddc8bd08021e8c231842500620a9c5f8810b0b52169c2fb86150826121c1b783e107d222ac03583b304b6248a096c86710aa16e4405405f80b6004c02f8c2714222d2c2ae86510a2e113c651812d0a6606cc0dd81df0382012c323884a83bf2d2c2278a110956136c34f41c18382191c621880a8383310c40f41bb8f9e191c3da41b38ef21d7c629879680bf016c009805f08e228942fd853f04ae2bc40a287e705ea110452d858d08aa2b5c20f8c3b02060f0c4d685a5137a1ea440284c90335017e02d8013058206cc0e081df00be068c0a381bb0326219a0ddc1bb0872064c43e41478f9e1f2c0a387b483bf1ecc41a804b0872212a060c6a90f75017e2208197143a16d42ca81df0326030443e881b027609ac02f8c4083bf207c0cf88ae832f0b040cb87ca83831de43af81930f2d06ce0188bd9149e153c09883c1036606ee170887e82872284231889908022fc408585a50b52169c30285f70c2a104c24383bd0455016e0dd88a1107e016c3e283850455016e02d814310e906ee02d8875107e004c3c68c270f8a064450e405b80261e3402d87c5100a06464de861308c60d7a02dc0130f1a118c41f803100b606420d9c36717e10646450851d0366097c33d863b0bf6169c0c8405b97b202a45468a4f0a9e145c055813100b6224a096c32b0aed049e093812c83130aac18c8167820a04243c4414782ce2fc202dc3e500b50306160848706f6184c30a813b137a169c50e882f00961dcc4188ae71001027656d809c80bf0f4c308404f950e0e24026c04f01dd004e0098b170426013456f8738809b2cf45c384c500262c3c28a84ad08ea2a2c4f68b17084a121459d80c1021a102c3014013809a046c5c4805f009a008425a8012809b017c59d8b7d096a004c5c38b3d0a6e07045b3810d13ca109420581890206021c2858533090a120c018804d028e163c1708884828f0d8c449401396ce040c59e89e5010e142c5c385331152147c0a380130d5204ec17088670416012a0a3c7c30f8a224c0dd8147041506ee0f9883a8243048439a419388c206ea05bc0b70325017e02f8b3d170e1314190834918ee08a40e485370e6e070c4ef8a11169e2d9a032c06516fa077a0e5c3b916e21794223416f82de174a02fcb3d170e0c8423a821300be0bac2128485039626bc29b84b516ce0704086820080bf0bac02f801d0235092635e87b2847322641c1885e845f147441f4193911a21cc44b83b91405025e13c8349012e305c0c984990a2608944e6401588be0942006c00d002908662938156812f026404b4081884a020210ac555080d00861538020822f0a9c08b421382c6084a0aec16302b907c60698686802b005431a406780ce270c00f4153862a073c4f28b41167a2b140f8833b0d4e054a005c00b02f108365168bf084172e445b2829c840f070c35641df88ea0c842bd853d0a6e03541a482390e6e077c5b3420188161e6a0fccc7d082907b60bb812d81ee04b20cec29505e620120a5c14b10222fc4404414b973e052c446810b10b106465f8889882df04642398a49083a150c530415380da13fc10381ed076905160548bf90a06095a0a1c353028904f65cf886681470d1c5b38b9713ca0fc419080a3042a0802060c33d062608bc5cb839107420922026c05f0ba2054c1a1844f02de013417b82a10321017e254819d0182113c22b8143027a129431a805f003d05161a1861b028a0cc40bb804d00c60a841d041ef98a2113c5d985410ada15cc0538a6f14321f9c28a84ad0a0e155c2b341e38636078c45641eb869215046288bb3089e31142c641e385362ccc1e6810e835b07ac130403b852e06b415380210876072c1a4803a835b0c6c2a08579170e142c0ae87530e762e743944183944e1ad2080c10108f9060613887de82970c342318180812f09e410783171741008608b8031012e052c39a81b5176631dc2a0830f169a01e417d8339106e2ef415e8b8116aa)) (q (ReplayFast.packedGroup 6 0x12c42e824d041e305c0e2829f034e0314131840504660212025c01d01aa006e01d8015003622a424d401b80362ecc2a081a300963114054404b8036068c512803b032d006e01d80150026121400d87b5006207241f6808c8077007400a807d0146012c2c78b15144a31dc5d9803b116e22f402d850b187a022c2d2818b137a05043ff404b802a028c03e801d10be12140408c5108ba012c4498c770f1a022c0098bb30a820c6c1fd805f11d619ec319823310ba08d411282ba8097047402540a380fa00740834081803a196a03ec07d07da020203ec013090a020403e8c770346023605280c1194901f60408195002a004c03e877f054a036203ec01500fa219c1948667010101f600e80150102065400980d110b207241528809011a01f2040c01b18ee068c05f407d8026121410d8680803b0074648801d002a020411881ee803b00745e880150f69007600a801b003a01f405e80a308be04745ae804a8147005435f811d0876012a03ec01507b1007600e833b1682006c00a83ed0efe0404405401d803a005407d401d803a006c00a804b017206d4009815313ca021c583864e803b006c00a804b185a16cc2d380150efe2e34405401b802a004c3834015803a006c00980150cf601f427485fb0212128409084010146163c45b83f30706121c02d8615170e17d429981f88147007400d8013002a19ec03e84e90bf6048420084a10212224c32d838300b62e1c59e85330a162d9c4f28103010e06ba00ac01b003a046c00d801d002a0ff410d8485054e004c084812d00b6028c146857f07f60fb44ac412d80360074096411789c20b6a00ac485003a004c084801506422cf4578850b0242045c0a2858f112600cc046818b0276222a0a2c01b090a045c00a832115e2048459e850b0212004c01988b7011a062c455813b80da1a2a090c01d003622642c788bc802b042400d801d00b62e342d285a7137a18540908015022e05042c78c890276222a0a0c8a1115626ac09dc06d0a910486084801b003a016c5c685a5137a30b408b81210b1e321c644883f113202ac0988af1153e0bd417c817703fe07dc12e4121985a228442988bd13562bc4170813105ee28ec4424117803600743ff858f0fe1042600e801b020f004c2f34065959e203200ec01b042601940848315003a041c08b81bf13d61cfc22f8013043204740904117803a1ce2084c01b04260074009872908c6041c5f885a70c2a08642434107836a00743aa40e782121e72032c01d0036084c00986e6803b0a9c0098485062a00740328bc708ea2f44566807906762c4c0a98b0707fe2fa433040659872007403281b517a21e7422f867d0ef204743af4065803a004c0da8bd101ce2fc42d3861508c6041c0328486820f2fc42d289bd08c630b40e986d481cf212c45782e90c8a169200ec013036a041c153801d00f22cf44f28b130a16021c0a9871503161c4a00ec0130dd606d40838bf10b4e18542d485f70b4a042c4c7801d0e2a045c07383c8822f004c37c401d80260072083c0130e310086125802081cf10042c484868037004c242801b03920a9405284f107f602fc47580c1940a1e5c044881a817f004c37c86eb003b017c38a401b8026039c0548bd918aa0d2c24080c100360a9c5fc8509003a0b8405f40e781820366009868c8183006c00980c118aa032e170870a8183004c378801300361c0458b8a1d137a184c06085fb094213c424340c18e0215fc37c8c4105c2145c508870a80372c5c15380c10026034462a88a9069602a45ec848117f20514284801b003b0c7c12c80cb04a9006e00d801c81a30fb4009848507f607c2060cb1700261c4205fc80d030e06c441a4097808a0562032c3f30f95008614a832f0599006e318801a803b1dd4401805f1071006e33a84870c2a185c2d385a102961dac25987868027007456f801b003a004c03c827f022e1fa200dc02100360074010807900ca2b8c18a8ac503ce1da45e887a90d7e2b3419181b5012e26042d289bd0332254416487ec812f042c3fb4065972e279404880e70281008600e8013042d007600e80970b1e00840328b1518ee2ecc06c805b116e142c5ce867a80cb025c010801d0b1e0194238853f04ae100c56b8c3b0ffd019604b858f004222dc08d801d081a016c1f284610daa22f2010c01d00262dd43568c5d022e145c010804b0f6a314c4334021803a099417a8af1012e2dd462e84410d5a145c00981170aca008403281310366030410688af18a6212a04bc0bf012e217c63b878d003a036406840bf812e00740098b75022e217a04bc0970236224c1f281070bf602fc3c682a70471041e04b80bf01ab1e34068c89300be19ea05fc40d0039025e00e80650262099417a8af106463174010878d0f8a083444c406584ca0bec10a82f50ab61ab419683b10a7a15ea010c47515b2081a00ec01309d20074435811718ee2ecc04b879f0a1622cc5ce8822803b004c274801d1166008408387588043019442780d500410196032879f017e208c0bf85fb0faa10bc45c40bf85c22204613819f0fa901960328b3d096a147c010c2e11101007644e801380422b8c00e811b003a0084068814303c62894009801d00b602fc1fe81470b1e0ca445e813b1109051e450889910ea0cdc0db4143962a217a068c01d01a217ec12b850b0cf6) (q (ReplayFast.packedGroup 6 0x25637c8195100e15fc6364067938a019401088131046019c40b838901290196010881300360194018828d015a004c170880d00ce2c12056caf5003500c60108813007600c400d40658042204c01d801b052200c657a807c80430194411803b0ede006c58686f90062209c03c80c100360c2c01080ad0fbd00c600d847916c6268c5708031101a10e440f40bd817a030657a80128077208c06288130626030c562873b101a030440f82e3024600ea062c823018a005439d801b05ce2bd401d40c58036208c24780c307ee1cec40b813506fe24e4564896c8187006c411801508de123c24683f708aa206c0b78817103e11341bf8371132212d41c340c180360c4c5ac8ac5104e054440640bf8c960e7205ec76f017a006c3d580bf08d62c8441383371686208c5158469103502fe3b78105054e058c0948922817b1dbc08282a702c6248c094801b08f62b82005c0df001502e6575871a815b0a0413d80ad07a22d845cd831510a62b1441a8b0b109e154429b897b0fce159a056c27b015a2c5c42940ad84f616040674081826a04dc3dd4013810211b40098be30f69004e05687070026217c61b80ad0e0e004c42f803b0efe19e42d940ad8026217c194803b0efe02040568743017221ac09a8bdb0b6616dc2da85a70b2e1654639886908d6123c24683f708f2218c433886f06fe164c2c1843281731d0c3bf8081168621a409484a2815b004c42f803b01022c2c03e4013810200c458687068013004c00440a98026055a051c013116900c60188b1710dd00c601d877f066e028c4358bfd0b66169c09e880b062210ec01840a380262c2c436403b802621b42378aeb00761d0c435813506422bc41a289388077004c43680a310d62cec4f28b3d10ce21a4043850b0075028e0098a4d10d900c6562803110550276575807c812711b4244408f88da12aa041c34909e501fe2618c3080431544199819d004214ba03ec01300122f9c030c01108da0dac247848d07c20fdc22a807f00fa018404188c110de22dc2a988bc8107123c1fb80830faa1f2c3e785530f69020e04188b3114e22e4047809d173d020e0418c851145020e2348b9f0b4a26f464481310662020c2a987f6810704e443440618f3e1e5c3c8879d07720dc41bf840108ca264430381cb1416088a008c01108da123c246845507ee01fc41188b3114e018445c407d95920e24543817480a301a40748c9480230144236848f091a0fdc22a807f002222f441388b700c222aa008c46d091e0fdc246845500fe01f4008881b08d20ee440f8b710d8501fe29f8ad704ad004624783f707c211b41b585fb063e15f4285801100fe09e4224808d08d2020c049809586fe255a049c8a5087221e203fc07f011b0b8443e407f88d20ee403f8429010501fe42081cb10950046236831f0afa142c25584a7091e0fdc2fd835b165221741f0836b067e004423f838909ee138413a82db1502024c11b827901da01fc5fd88a280ff11a41dc807f01071f1c0e587ce80ff10a45fd884080fb219c40588630bf621a4030c35b06e2259a028c79f08da123c1f083f70ede1e5c3c8831f0bf615f43ce850b08ca072a025c039002a0ad423a8aeb00bd00e600a82b5149a007200ac01516ba012c01c805b160a00542128b3b13ca2cf40e1853900a2322c3f382910359016e0258b0505da27dc030846f095600cc1b04051935201b427f8115021a05dc0288161018a0f72028c05100a6197a01cc04b08de30142478455007204644fb85d3083a05bc0bc89a919162a8a01cc04b002a11bc58280390a46016a033c1d500da231427f81bc80b700541a0842513ca070c29c8c8b0c5e016c148403985da27e401c8095001e019a02dc34103aa01b427f8267151e197a00dc013104900560418b69002a006c41540318b96215200dc08300622da400d403181060dac0418b5908de2da402d831d13f202340c7831d08de1e2c59e807f0061016e02d807d0106005419a8b6913ca123c04383e10afe1ed4324836c811b11bc176814902ee011c16d85610955016e03e808316b22da400a87b700b6218203ec08316d2005459d89e50e0a2cf424780870802142c03e87028107004c00a80810106017a040c01310d9005600a836b003a00541b5805f80261c7200ac01500be0c84565808716762cf4285884b0802123c423807d87c20aba02fc01310a100561908015069e012c565805f00fa1604040826f167a1b6c60284b9019a1af432489108103017c378407d802a012c02f8b590fb5017e1908acb010e2cec02d8b3d0a16123c1f087190e2a1004157405b86422b2c1a780ad04de2cf436d8c2e8097004c38e801d8026030a00ac01d002a0a9c00dcbc70035005600e801500260c4c06180130dfe1bbc56285cb0e11007600a801d13ca2cec5b3810d167a01fc36d850b170e021c5cb83210b020a9c0258c050a6e2c1425c8031019a1a0c03380950afe08bc488404b8e1e1c3401dc40108ca123c1f082448063176c43d4015802a00c200dcb31003500565988014806300745f388a0803b004c44f4015978e0a9c64180150037054c58240158026030c38f4013802a007400d801318ee050a009c015003a006c00980310b1e164458a805b1766118c18388b70a16312a018c0150076007400d83fd00620d1c42f8c510a822ecc08d844f08a6) (ReplayFast.packedGroup 6 0x465058795023e105c2a683770d26271a004c01d09da015423b89ee800b002404983f7000a00445858a868023024c00280e301d20024055803f008a004423d861d0686109a008c31f15e200fc0028045138200240498be7063e0fdc05f80e301d2041401c83e116360364055821b0242115c108857d0af60234034805d00ca043c55f80f501f2014400882fd041e02f40f284b905aa019c05b837111f2262c48a8985132625f40118040811b002401f8b1b15ea04a2022c00901b22baa01fc0091616048c0048093000a2f9c18f83f7017e038c082803907c22c6c06c821b0afa15ec246845708f601140b1806900ca05cc09f808d041e08b433884b90b32004405e8067018615a44d380b706e224544c2899312fa24ac156803f09ad02de41d80b70f81030e06187ef0eca042c3f1408d808a0014049800901b20c7c2be80ab15ea0142022c045148602a2022c009012602a400280d9091a11ec18f857b07ee02fc0718039006a056c02280fd011a0bf434481f70bc50236049800501b20c7c2be8513015603a411b81fd0119011602280d4824700240498005063e0fdc05f80e301b2107400c869708b201940548035148502fe01680a4806b011462c862702b1001618f8af100122c6c18f812108f600bc0028af503da02fa017c17902be02a2002c0ab006a0014017412180120364246410382e2040a08ec007001e01d204cc249026a03fa002c0ab0132283400240a5936602941bb411b88da007208cc37f007103460b180d0822f19ac01c410786e200e608380388227022c63f4109960a0072083c01d091e2bcc1fc40398072222a082cb0d003900e600e8be7115600e400e40c187be0072044c36b0039016e247801c807311b404480a915d6160401c8b3d170e016c3f3853713ca123c58280e902aa21e42b3897b0aa2229a01cc46d17c6030404e80390f8d03062c0810508da2f8c06087bc820b01e45b08b9b159e2c1414380ab0fce14f4280824081830f7c4528b05091e1e440828bf1018104162d285af137a32240988ac7110e308c44440398072000207dc373098e03ea081c0b90151040622b848c811b15c4521833f059e0b44619403995ea0234009810100720b9c054410195ea004c181832903ae1e4201cc0d30071016e58d805a81f714f454940f188ee0072073c63d0039002e1fb800a81bf07dc130401d803a002400040bf817e02a206ecae1025102fe094815e801702fc035800b01e10366236800881ab172403a40d18312059c3bd40318026041401840cb91f626741e28990818724b44978395125102fe03583f701e502ae0048279050602ac05f80ab0a2e01ec2ac808e817f09cc3f040ab8156259c247897707ee09e424f80ed050602fc06182830fe5030e1cd88d0817f16fc4ba40bd845e2282055c48f07ee03b405e80ab01722a6401b8377098215ca055c3f7141603ac07680bd163602ac05f89b306ea0ddc23584cb091a115420f88fd05660c5c15d40bf806e057a05ec0ab015102e649188d102ca24e2055c285095e002458d809c814b132c31c409d88da2bd404e40a38f8a017c1dc878d08d2227441f88a10cb210a2049c48f0011019e3df88951072223c2e5887080cb017403180e901c618a405d405f811a224c03288b700be0c3c03388b3014a1f2c562835710fa0cec2e5884680cf2c2c051405f811a224c02f80a9014602ac0988a670f9604d409988b310fa11b45ad84770ac6076c534809300ce2992055c01300ca22dc046889300be02a405287cb01561e5c1858c890b66169c63880dc81570234449801300be02a45a382e310f902960468bd11125028657a846d080602fa04ac2e70025023602f80a90146022617380c080cb2f9c051405f81460304153805f01462c2c4498065159e21f2032c8b300ca2f443e5406581462c3400a87970872037202fc01300ca017c3cb82e1012a21f2032c0a3000200e43cb808d15fe1f2c19487f5011222bc5f885a5137a30b40cd88470156116c03240898146268c45b80a1108e09bc04440a18bf60192044c329044e16cc2fd85c710360224050405f802605ec03e82e100be21f2032c81b060e028c0bd80d3011209c405282e701522bfc3e587f5014611b44d188b700ca16cc2d38bf102fa22bc15882ad153e14fc47a81fb11e501960ea834119120194643409580be22cc00a81c70fe9017e051814d0ac624341d88a5f09160e9427c403b96d202a2018c0e70025000602f846d00022f8c378400180be2c2c38d8001036a017c04a86e700621bac01d871917e210042d78bd70e2900c623780150171000601d80010e160b84388400181861bac05e87210076195c018871915e217ec17b82f50df21c5435980010b4a1bd438089bd022628ea018c05f08da030c37580bd0e4200ec5f885a5137a322464381310156031437c86f501961c045b781d5006228ea065c0bd0e420b1c38840c58956124c2538561022e11fa061c09500961b9a05ec71100be00ec4d180ca812b00ec04a82e70e2102b629f8c3a812b00ec18a82e3158a1c2a033c571074607d201dc01315ea017a010caf5171204aa00dc01b00420dac3d54021803600ec01080bd0e750196055813116de0b54018c2f7025e1352010c7df00ca00ec3b7802110260c1c41180310df20254033880d100a16cc2d38bcb1035)))) (q (q (ReplayFast.packedGroup 6 0xc01e80e300c6282c10280b4807b000c0308011007e00f4050804e807b000c13080eb093a017c030801101a60dcc42581071226265c4c1899911ee2624110803c807f00a4277800304c203ac02f80610022034c2af884f0232032c4ce8917133e261c4c68a0b043e00f2014c02909c2000c01f80e304c213dc034c0170fc100fe014849d0022011c00884df007500a6034800300c2004428084c1005203bc558803a805300440348501097e000c03086950986130401481e90a56038c00880ed00c2000c005811d007e294c085403f811e211400b803e80d300a403a80e300d207dc05481050006005c05e883e80eb018400180ef156213f4008803b008f026c017402980c2000c00880870052011c07080e700ea02a4063809c80eb13f40b1803b06e6026c1bb810303521722023c00301c6037a014c0030022038428084c1014e000c13080110a0212fc03086950986130407680ef008e01840088003001601d4014821d0842103c40f40a78022038c01d4087820a021c3c6810500be0044002805901260304409889d0026154c44c4061814e0184074801100762ad40bb80c30151029e03080e900c7004401c4061802201840748063156e25d2030cab900c21022051c00514ba046c2be408593822f140148343029e0692039c5c90bad01ae2e48102807323444ba803912cd018e46880d512d901762948178807f103c425402b807e000200ec00b001b03ec068400b80b60174035802b01e20e2422b844f08aa01a4031807301d20214006800b0a0a03d405f400d81d2018c035806900e60074006400b810a00ac572805d00d603c41c480f301fa113c00180a300fa002c05f408580d200ac031806b00e603c407e84570066029c28084e109ba02140018261002e25ec3ff884f0aa220d2053c4bf014e15b2042c0e900c601ac034807315020b6c042813f01750076093801c806700cc00e40f581ea007200fc01f003903ee07d801c8017002c00e4045808a0072047c08f003900d601a801c82432c9c00e40dd81ba0072050c0a10039027604e801c8147028c00e40838106007208fcc050039045e26c801c822b12e400e411197360072086cb6100390416579801c81ff11ac00e40fd88f20072079c47b003902de246801c80570074015806900d6018c001896d01fa28fc4b880f3016e259a07ec00300e603a407e8bb5141602d610e80b481fb0074482896d017e00cc1eb897681db03ac54240b584761f7a015c01d00d6018c034805d091e0074001807301d206142cd838b016a03ac0158017043a08ec3ee40eb800a1f9a070c4df0b360b0c1304087810e03844f24087810e03a44f24087803a000c077808700be0ee41fb83e100be03ac5c4889881d700742378465020e181c2008aeb003d039658e801c81b3012454740d1876a045a061c09111a102964fc801c812b1394026c9fb00060124026409182d224e2010c01d01a603f45988b67172e27944198020801b003405d407b89fe0482032c43f18d60562019c4db0a022b74053803280570e2c24e8a87009200ac31181cd00ea1df406c8064807723444b380c312d900ce03d8083093d007e049801f161a025444e401f8eb200ec5ac846f15b227945b38b971676073c019809100be043429d88b90176291459e84b50386041c28583871332029407f85751509000e00f8003017b0b9c08f401f803e041402c889c80c32d0c00e403780a628e40af401f8126007400f80e5006e041400180d100c203ac19b8581017a09f43f7876508ce28c45048654817b041400180d102c604a405e80cf126103ae00e846d164200dc08288a081cb00745a889e480c3024c04481050f8a00de00982e70005007e52280c08007007405480eb003e018402d83f701da039452f8003006d029608b89b3025500de0828055003a2f9c01b860f01f6045a01bc341006e045c1bb8111014900de2f68a8315920b7a001c0030712045c01b802e80c3016c00e810507ee039459a80550682268c56e825304ce07840fa8501097e2a4a00fc093003a03ac4d180a901d604b4034801d138a0d9452f802f00c2129408a8acb003e0be424780e501b20212096c06914be0d944e2827d003a02240828391014504ae4d2899d01aa236a07dc3df01f503ae00e8b0b01d602a2093c10d0c31044617c89e104cd03ae00e80890126123c52280ed01d60f7c0bb802f13ca049a07ac6a5022203d2092c04111a103ce55c86a501e5048e17a8a62824301b461d857102ee0e3c348411f8126004a089c50b0225005600a82b4821f19fc3f8410b843a006a080c1810fe100461fb801c8017002c00840fd88de005457582b481af1e9c37987e501ae1d8a07cca87017f02fc4ba40f7823225b205fc96d017e259a06bc08b015e0f9c06b859d0b3e26f42d3852517f903d6016837508d6076206cc453020100e61cd803881ab0e6401c40c3872e00e205fc395007102de1c9803881630e0401c4045948a0112055c0eb0b6102865c480a081272bd400e408f88de186401489c8801f003c092408d8b922902033c1b503b90166585801c80ab0a24055828e808b03dc022805902da01545f5860b108901662b9868f071e15c202ac1bf149a2d1c0ad404598720112028c0af01621e92022c4f509fe01e4047828a8083016401c403f87d600e2011c24f0071) (ReplayFast.packedGroup 5 0x3416b85690152290c007801d0d1e024c4f28033048d003e00680a9012223440498005015200345218b89001e108c0568a6c801b00d4006805b000a03cc05480f1089e115400b808d1382151c54b857300020ea40924017800a03c407984550dca057c1d58072801b003400280f301e2060c1ea896c801b00d407880f30b92288c054815f01e203cc2e4815b001a00bc16283af12da15c4169896712a225d400b84d0805f00bc46785728073001407880f305c9003600280f101e61724039803b06f2003201ac09317120d12019c005014a113c0498b89167a12ac58981ab14aa0df4101403181e210dc4e98570805f0ea4509402d800a08fc04b4027821e00140004025801602a2003c007004e023a00cc019017e000c03c4019815200140398077017e07dc00c82db016615a40904019800a077403b80bf03ee07f4001815b003225144a18941127a24fc05884bb005a17042de8aaf004a238c10d8828805b00140e88a510486010a00ec00501ee0772008c177002200740798bd2803b001402b802d00da012c00587f10236024c06b82e1003a0a4406287ec803b0d444ad4011800a046c05b811500b2007404480cd001601540ee80110baa01a2008c0110ae1007603681088017016c017807904d20074005805707c22c5c18a8bd106ae0c8c19d80cd0062033c06d80510492241a018c01d00f201640868bb503fe01b407c402f803a002c000401d805e00c402c801c806300c4019856d02f205dc0228529007500ce2b48110806300c41d1805a8063137c02c886502ed00be0bc804502ed007e00f82b4805b001408440298062238200ec5710ae617b402e80d08033020444081330fa9000e00181ff00ed005e58c861e8023183416b400580b6004407d8019000a00d40088017006613f4001803b01c607dc09180a2800b006401a801d0022005c00c803500b2006c26d800500c2000c01d807f0439007600b81150022047c02c8033000a021c03080030476027c0fe807d01ba00ba00cc019002d001600b8011000603ac52d89fd0692020c0028a6f174e046c09782f9006a134c27d401980c2004404a4017802e004407d4017802e0064014803480330184008804c802f005c27580110b361274014801d003200d41b9809b06ee045c016806a806b004405f40198022005c2cd802909d6127400c8373017d0066008859b003a045c01f80ff01e6004407181a1010a00d400383770031005e001803d0072038c00b4039805212740088039007f011c068403980c2000c24e8011009e00a4008803906e6026c0d4403d805200f403080030022007402c804e807b03ac01480610022)) (q (ReplayFast.packedGroup 4 0x20449c400780be001400380f30012024c00980f1002a1d7c3e2800103ba022c61e800d0b561f3c2f4811304ad003620083e2801300140788007002a03f4004800111421e8c194830703ae017a004c00500020024057833717fa16dc2d0800d020203c400d8bf500bd003600280af066e2ff42d985a70b6e165c00680f1000e005422780930956217463185110026017c27a82e908fe0f0c3c6400d800a03c40ee811900560f6c1dc805e801302bc19b8bfd0b6e165c2da8595000a001c02d83e101e2077403d811900460f6c2c1844b086a04c40084007800e0034078844f08aa00245cc841a8013003405480f101e600dc0614007812602a40038129148600340788053071e2b244f784f50ae1001e054801702be001400b80e505f20bd4227818d0cca003c006800901e203cc29580d90092001c0378c8104ce0a341784017800a003400480a901e203cc07e85ff0f6228e44f78a8f0712032427a8b3d172e279402d80ab14aa0e94102826112ee02640138934801f0034078800f002e17fc4f789f10c560e2200bc00d015203c42278665031a00e405c8a870a562e641d283b70add003e00680a901e203cc0948a43071e2b24038802d02bd0036054800d001e024c00b8b87003b04a452140178126003400780a9148604a400280f103ba) (q (ReplayFast.packedGroup 2 0x2c078815b0002007c012806701260072000c005000200140788007004a002c079800d008200c4468807900e600640018a43001210642b9400d800e06d40028007004203c4012800b01e600240ad804500ca2b145a2805f062228140144009800e0084012800b148604a45a280f3000e002c078815b004a) (ReplayFast.packedGroup 0 0x1023602da000c007062a2b1400280f3000e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19111 : (runProg 6 (evenMask 217) (s19111,get4 s19111 0) p19111).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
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
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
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
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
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
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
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
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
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
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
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
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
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
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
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
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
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
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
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
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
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
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6323 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  intro h16 h20 h39 h44 h47 h56 h80 h92 h102 h103 h108 h120 h124 h126 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u125 := (R u126 (R u109 (R u93 Z3141 93) 109) 126)
  have u62 := (R u126 Z3158 126)
  have u13 := (R (R (R (R Z6321 u16 16) u44 44) u80 80) u108 108)
  have u77 := (R (R (R (R Z6322 u16 16) u44 44) u80 80) u108 108)
  have u61 := (R (R (R (R Z6323 u16 16) u44 44) u80 80) u108 108)
  have u28 := (R (R (R (R (R Z7437 u16 16) u44 44) u80 80) u92 92) u108 108)
  have u64 := (R (R (R (R (R Z7473 u16 16) u44 44) u80 80) u108 108) u128 128)
  have good : Claims4 f s19111 := ⟨⟨⟨⟨⟨⟨(R u1 Z18 1),Z5419,(R u1 Z18 1),(R u1 Z18 1)⟩,(R Z1036 u92 92),(R u45 Z2084 45),Z3719⟩,⟨⟨(R u65 Z227 65),(R (R Z5694 u56 56) u120 120),(R u65 Z227 65),(R u65 Z227 65)⟩,Z1238,(R u109 Z2424 109),(R Z4262 u20 20)⟩,⟨⟨(R Z455 u77 77),(R (R Z7070 u16 16) u80 80),(R Z455 u77 77),(R Z455 u77 77)⟩,(R (R u93 (R Z1499 u77 77) 93) u125 125),(R Z2677 u120 120),(R (R Z4822 u56 56) u120 120)⟩,⟨⟨(R (R Z694 u13 13) u16 16),Z7570,(R (R Z694 u13 13) u16 16),(R (R Z694 u13 13) u16 16)⟩,Z1773,Z3211,Z5133⟩⟩,⟨⟨⟨(R u1 Z39 1),Z5493,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1111,(R Z2186 u108 108),Z3794⟩,⟨⟨(R Z295 u102 102),(R (R Z5749 u56 56) u120 120),(R Z295 u102 102),(R Z295 u102 102)⟩,(R u93 Z1292 93),(R u113 Z2508 113),(R (R Z4454 u56 56) u120 120)⟩,⟨⟨Z502,(R (R Z7194 u16 16) u80 80),Z502,Z502⟩,(R u126 (R u93 Z1536 93) 126),Z2831,(R (R Z4900 u56 56) u120 120)⟩,⟨⟨(R (R Z772 u77 77) u80 80),(R (R Z7799 u44 44) u108 108),(R (R Z772 u77 77) u80 80),(R (R Z772 u77 77) u80 80)⟩,Z1848,Z3395,(R (R Z5183 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z5547 u56 56) u120 120),(R u1 Z104 1),(R u1 Z104 1)⟩,Z1147,(R Z2238 u108 108),Z3886⟩,⟨⟨Z334,(R (R Z5859 u56 56) u120 120),Z334,Z334⟩,Z1358,(R u113 Z2551 113),Z4572⟩,⟨⟨Z542,(R (R Z7336 u44 44) u108 108),Z542,Z542⟩,(R u93 Z1590 93),(R u126 (R u124 Z2985 124) 126),Z4980⟩,⟨Z923,Z1931,Z3500,Z5261⟩⟩,⟨⟨⟨Z176,Z5607,Z176,Z176⟩,Z1197,(R u45 Z2331 45),(R (R Z4107 u56 56) u120 120)⟩,⟨⟨Z383,(R (R Z6902 u16 16) u80 80),Z383,Z383⟩,(R u28 Z1414 28),(R u113 Z2605 113),(R (R Z4718 u56 56) u120 120)⟩,⟨⟨Z564,(R (R Z7431 u16 16) u80 80),Z564,Z564⟩,(R u49 (R u1 Z1675 1) 49),(R u124 Z3034 124),Z5072⟩,⟨Z980,Z2030,Z3596,(R (R (R Z5336 u20 20) u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5432,(R u65 Z22 65),(R u65 Z22 65)⟩,(R Z1040 u92 92),(R u109 Z2122 109),Z3737⟩,⟨⟨Z261,Z5711,Z261,Z261⟩,(R Z1249 u120 120),(R (R Z2482 u108 108) u128 128),Z4314⟩,⟨⟨Z475,(R (R Z7079 u16 16) u80 80),Z475,Z475⟩,(R u29 Z1505 29),(R u113 Z2720 113),Z4844⟩,⟨⟨Z715,(R (R Z7645 u44 44) u108 108),Z715,Z715⟩,(R Z1813 u103 103),(R (R Z3259 u125 125) u128 128),Z5141⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5516,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1119,Z2205,Z3843⟩,⟨⟨(R Z299 u102 102),(R (R Z5779 u56 56) u120 120),(R Z299 u102 102),(R Z299 u102 102)⟩,(R u28 Z1309 28),(R u113 Z2513 113),(R (R Z4498 u56 56) u120 120)⟩,⟨⟨Z508,(R (R Z7250 u44 44) u108 108),Z508,Z508⟩,(R u29 Z1556 29),(R (R Z2838 u103 103) u120 120),(R (R Z4917 u56 56) u120 120)⟩,⟨(R u49 (R u1 Z840 1) 49),Z1856,Z3454,(R (R (R Z5204 u20 20) u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z5567,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1158,(R u45 Z2299 45),Z3990⟩,⟨⟨(R Z348 u103 103),Z6771,(R Z348 u103 103),(R Z348 u103 103)⟩,(R u28 Z1368 28),(R u113 Z2555 113),(R (R (R Z4606 u56 56) u102 102) u120 120)⟩,⟨⟨Z546,(R (R Z7399 u16 16) u80 80),Z546,Z546⟩,(R u93 Z1594 93),(R u126 Z2990 126),Z5001⟩,⟨Z928,Z1946,Z3531,(R Z5278 u102 102)⟩⟩,⟨⟨⟨Z184,(R (R Z5634 u56 56) u120 120),Z184,Z184⟩,Z1201,(R u45 Z2338 45),Z4162⟩,⟨⟨Z392,(R (R Z6937 u16 16) u80 80),Z392,Z392⟩,(R (R u28 (R Z1437 u20 20) 28) u60 60),(R u113 Z2615 113),Z4757⟩,⟨⟨(R u28 Z573 28),(R (R Z7447 u16 16) u80 80),(R u28 Z573 28),(R u28 Z573 28)⟩,(R u113 (R u65 Z1701 65) 113),(R u124 Z3080 124),(R (R (R Z5084 u20 20) u56 56) u120 120)⟩,⟨Z985,(R u39 Z2035 39),Z3675,(R (R (R Z5348 u20 20) u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z5457,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u93 Z1076 93),(R Z2157 u44 44),Z3756⟩,⟨⟨Z275,(R Z5720 u102 102),Z275,Z275⟩,(R Z1253 u120 120),(R (R (R Z2487 u80 80) u108 108) u128 128),Z4350⟩,⟨⟨Z489,Z7114,Z489,Z489⟩,(R u93 Z1528 93),(R u126 Z2769 126),(R (R Z4855 u56 56) u120 120)⟩,⟨⟨(R (R Z721 u77 77) u80 80),(R (R Z7734 u44 44) u108 108),(R (R Z721 u77 77) u80 80),(R (R Z721 u77 77) u80 80)⟩,Z1818,(R u64 (R (R (R Z3290 u56 56) u60 60) u62 62) 64),(R (R Z5153 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5525,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1134,(R (R Z2212 u44 44) u47 47),Z3866⟩,⟨⟨(R u39 Z310 39),(R Z5801 u102 102),(R u39 Z310 39),(R u39 Z310 39)⟩,(R u28 Z1323 28),(R u113 Z2517 113),Z4526⟩,⟨⟨Z512,(R (R Z7274 u44 44) u108 108),Z512,Z512⟩,(R u29 Z1566 29),(R Z2942 u125 125),(R Z4928 u102 102)⟩,⟨(R u113 (R u65 Z875 65) 113),(R Z1865 u108 108),Z3460,Z5230⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z5577 u56 56) u120 120),(R u65 Z128 65),(R u65 Z128 65)⟩,Z1172,(R u109 Z2314 109),Z4022⟩,⟨⟨(R Z352 u103 103),(R (R (R (R Z6786 u16 16) u44 44) u80 80) u108 108),(R Z352 u103 103),(R Z352 u103 103)⟩,Z1405,(R u49 Z2578 49),(R (R Z4658 u56 56) u120 120)⟩,⟨⟨Z551,(R (R (R (R Z7416 u16 16) u44 44) u80 80) u108 108),Z551,Z551⟩,(R u64 (R u28 Z1624 28) 64),Z3018,Z5011⟩,⟨(R Z959 u20 20),Z1950,Z3543,Z5297⟩⟩,⟨⟨⟨Z189,(R Z5654 u102 102),Z189,Z189⟩,Z1215,(R u126 (R u109 Z2361 109) 126),(R (R Z4176 u56 56) u120 120)⟩,⟨⟨(R Z404 u80 80),(R (R Z6943 u16 16) u80 80),(R Z404 u80 80),(R Z404 u80 80)⟩,(R u29 Z1477 29),(R (R Z2649 u56 56) u60 60),(R (R Z4780 u56 56) u120 120)⟩,⟨⟨(R (R Z613 u80 80) u108 108),(R (R (R (R Z7461 u16 16) u44 44) u80 80) u108 108),(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,Z1723,(R (R u124 (R (R Z3103 u92 92) u108 108) 124) u128 128),Z5101⟩,⟨Z1019,Z2043,Z3688,(R (R (R Z5369 u20 20) u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z5476 u102 102),(R u65 Z30 65),(R u65 Z30 65)⟩,Z1091,Z2182,Z3763⟩,⟨⟨Z285,(R (R Z5734 u56 56) u120 120),Z285,Z285⟩,(R u29 Z1261 29),(R u49 Z2502 49),Z4378⟩,⟨⟨Z498,Z7150,Z498,Z498⟩,(R u93 Z1532 93),Z2802,(R (R Z4885 u56 56) u120 120)⟩,⟨⟨(R (R (R Z747 u13 13) u16 16) u47 47),(R (R Z7750 u44 44) u108 108),(R (R (R Z747 u13 13) u16 16) u47 47),(R (R (R Z747 u13 13) u16 16) u47 47)⟩,Z1828,Z3339,(R Z5164 u102 102)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5533 u102 102),(R u65 Z71 65),(R u65 Z71 65)⟩,Z1143,Z2233,Z3881⟩,⟨⟨Z328,(R (R Z5839 u56 56) u120 120),Z328,Z328⟩,(R Z1354 u92 92),(R u49 Z2525 49),(R (R Z4539 u56 56) u120 120)⟩,⟨⟨Z530,(R (R (R (R Z7300 u16 16) u44 44) u80 80) u108 108),Z530,Z530⟩,(R u93 Z1580 93),(R u124 Z2975 124),(R (R (R Z4948 u20 20) u56 56) u120 120)⟩,⟨(R Z906 u20 20),(R u45 (R u39 Z1873 39) 45),Z3465,Z5253⟩⟩,⟨⟨⟨Z159,(R Z5599 u102 102),Z159,Z159⟩,Z1190,(R u109 Z2322 109),(R (R Z4034 u56 56) u120 120)⟩,⟨⟨(R Z377 u16 16),(R (R Z6863 u44 44) u108 108),(R Z377 u16 16),(R Z377 u16 16)⟩,(R Z1409 u92 92),(R u49 Z2591 49),(R (R Z4680 u56 56) u120 120)⟩,⟨⟨Z560,(R (R Z7426 u16 16) u80 80),Z560,Z560⟩,(R (R Z1656 u80 80) u128 128),(R u124 Z3030 124),(R (R Z5043 u56 56) u120 120)⟩,⟨Z969,(R (R u39 Z1998 39) u47 47),Z3589,Z5306⟩⟩,⟨⟨⟨Z193,(R (R Z5668 u56 56) u120 120),Z193,Z193⟩,Z1230,(R u109 Z2411 109),(R (R Z4239 u56 56) u120 120)⟩,⟨⟨(R u65 Z440 65),Z6997,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u93 Z1486 93),Z2664,(R (R Z4809 u56 56) u120 120)⟩,⟨⟨(R (R (R Z617 u80 80) u92 92) u108 108),(R (R (R (R Z7471 u16 16) u44 44) u80 80) u108 108),(R (R (R Z617 u80 80) u92 92) u108 108),(R (R (R Z617 u80 80) u92 92) u108 108)⟩,Z1762,(R (R u126 (R Z3206 u125 125) 126) u128 128),(R (R Z5111 u56 56) u120 120)⟩,⟨Z1027,(R (R (R Z2079 u102 102) u103 103) u120 120),Z3712,(R Z5402 u20 20)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z5420,(R u65 Z19 65),(R u65 Z19 65)⟩,(R Z1037 u92 92),(R u109 Z2110 109),Z3722⟩,⟨⟨(R u65 Z232 65),(R (R Z5698 u56 56) u120 120),(R u65 Z232 65),(R u65 Z232 65)⟩,Z1239,(R Z2433 u103 103),(R (R (R Z4298 u20 20) u56 56) u120 120)⟩,⟨⟨Z459,(R (R Z7074 u16 16) u80 80),Z459,Z459⟩,(R u29 Z1501 29),(R u113 Z2708 113),(R Z4829 u102 102)⟩,⟨⟨(R (R Z695 u13 13) u16 16),(R (R Z7590 u44 44) u108 108),(R (R Z695 u13 13) u16 16),(R (R Z695 u13 13) u16 16)⟩,Z1799,(R u64 Z3216 64),(R (R Z5134 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z5495 u56 56) u120 120),(R u1 Z41 1),(R u1 Z41 1)⟩,Z1114,(R Z2188 u108 108),Z3799⟩,⟨⟨(R Z296 u102 102),(R (R (R Z5757 u56 56) u102 102) u120 120),(R Z296 u102 102),(R Z296 u102 102)⟩,(R u93 Z1293 93),(R u113 Z2509 113),(R (R Z4455 u56 56) u120 120)⟩,⟨⟨Z504,(R (R (R (R Z7195 u16 16) u44 44) u80 80) u108 108),Z504,Z504⟩,Z1553,(R (R Z2834 u103 103) u120 120),Z4904⟩,⟨⟨(R (R Z773 u77 77) u80 80),(R (R Z7801 u44 44) u108 108),(R (R Z773 u77 77) u80 80),(R (R Z773 u77 77) u80 80)⟩,Z1850,Z3399,(R (R Z5189 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z5552 u102 102),(R u65 Z115 65),(R u65 Z115 65)⟩,Z1148,(R Z2239 u108 108),Z3887⟩,⟨⟨Z340,(R (R Z5865 u56 56) u120 120),Z340,Z340⟩,(R Z1359 u92 92),(R u113 Z2552 113),(R (R Z4576 u56 56) u120 120)⟩,⟨⟨Z543,(R (R Z7355 u44 44) u108 108),Z543,Z543⟩,(R u93 Z1591 93),(R u124 Z2986 124),(R (R Z4987 u56 56) u120 120)⟩,⟨Z924,Z1937,Z3505,Z5263⟩⟩,⟨⟨⟨Z178,(R (R Z5613 u56 56) u120 120),Z178,Z178⟩,Z1198,(R u45 Z2333 45),(R (R Z4108 u56 56) u120 120)⟩,⟨⟨Z386,(R (R Z6925 u44 44) u108 108),Z386,Z386⟩,(R u28 Z1416 28),(R u113 Z2612 113),(R (R Z4719 u56 56) u120 120)⟩,⟨⟨Z565,(R (R Z7444 u16 16) u80 80),Z565,Z565⟩,(R u49 (R u1 Z1678 1) 49),(R u124 Z3035 124),(R Z5075 u20 20)⟩,⟨Z982,(R u39 Z2031 39),Z3620,(R Z5341 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z5439 u56 56) u120 120),(R u65 Z23 65),(R u65 Z23 65)⟩,Z1042,Z2133,Z3738⟩,⟨⟨Z262,(R (R Z5713 u56 56) u120 120),Z262,Z262⟩,(R Z1250 u120 120),(R (R Z2483 u80 80) u108 108),Z4318⟩,⟨⟨Z478,(R (R Z7080 u16 16) u80 80),Z478,Z478⟩,(R u29 Z1506 29),Z2734,(R (R Z4845 u56 56) u120 120)⟩,⟨⟨(R (R Z718 u77 77) u80 80),Z7648,(R (R Z718 u77 77) u80 80),(R (R Z718 u77 77) u80 80)⟩,(R Z1814 u103 103),(R (R Z3260 u125 125) u128 128),Z5143⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z5517 u56 56) u120 120),(R u65 Z64 65),(R u65 Z64 65)⟩,Z1121,Z2209,Z3845⟩,⟨⟨Z300,(R (R Z5785 u56 56) u120 120),Z300,Z300⟩,(R u28 Z1310 28),(R u113 Z2514 113),(R (R Z4499 u56 56) u120 120)⟩,⟨⟨Z509,Z7253,Z509,Z509⟩,(R u29 Z1557 29),(R u113 Z2921 113),Z4920⟩,⟨(R u49 (R u1 Z846 1) 49),Z1857,Z3455,(R (R Z5218 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z5568 u56 56) u120 120),(R u65 Z125 65),(R u65 Z125 65)⟩,Z1161,(R u45 Z2306 45),Z3994⟩,⟨⟨(R Z349 u103 103),(R (R Z6783 u16 16) u80 80),(R Z349 u103 103),(R Z349 u103 103)⟩,(R u28 Z1369 28),(R u113 Z2556 113),(R (R (R Z4607 u56 56) u102 102) u120 120)⟩,⟨⟨Z547,(R (R Z7406 u16 16) u80 80),Z547,Z547⟩,(R u93 Z1595 93),(R u126 Z2991 126),(R Z5003 u102 102)⟩,⟨Z932,Z1947,Z3536,(R (R (R Z5281 u56 56) u102 102) u120 120)⟩⟩,⟨⟨⟨Z185,(R (R Z5639 u56 56) u120 120),Z185,Z185⟩,Z1203,(R u109 Z2356 109),Z4171⟩,⟨⟨Z395,(R (R Z6938 u16 16) u80 80),Z395,Z395⟩,(R u29 Z1468 29),(R u113 Z2616 113),(R (R Z4764 u56 56) u120 120)⟩,⟨⟨(R u28 Z579 28),(R (R Z7453 u16 16) u80 80),(R u28 Z579 28),(R u28 Z579 28)⟩,(R u113 (R u65 Z1704 65) 113),(R (R u124 (R Z3100 u92 92) 124) u128 128),Z5091⟩,⟨Z986,(R u39 Z2037 39),Z3680,(R Z5351 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z5460 u56 56) u120 120),(R u65 Z27 65),(R u65 Z27 65)⟩,(R u93 Z1077 93),(R Z2158 u44 44),Z3758⟩,⟨⟨Z276,(R (R (R Z5721 u56 56) u102 102) u120 120),Z276,Z276⟩,Z1254,(R u49 Z2493 49),(R (R Z4354 u56 56) u120 120)⟩,⟨⟨Z491,(R (R Z7130 u44 44) u108 108),Z491,Z491⟩,(R u93 Z1529 93),(R u126 Z2778 126),(R (R Z4864 u56 56) u120 120)⟩,⟨⟨(R Z722 u77 77),Z7737,(R Z722 u77 77),(R Z722 u77 77)⟩,Z1819,Z3325,(R Z5158 u102 102)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5527,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1137,(R (R Z2214 u44 44) u47 47),Z3868⟩,⟨⟨Z314,(R (R (R Z5803 u56 56) u102 102) u120 120),Z314,Z314⟩,Z1341,(R u113 Z2518 113),Z4530⟩,⟨⟨Z518,(R (R Z7294 u16 16) u80 80),Z518,Z518⟩,(R u29 Z1567 29),Z2946,Z4932⟩,⟨(R u113 (R u65 Z876 65) 113),(R Z1866 u108 108),Z3462,(R (R Z5231 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z5583 u56 56) u120 120),(R u65 Z129 65),(R u65 Z129 65)⟩,Z1175,(R u109 Z2315 109),Z4026⟩,⟨⟨Z353,(R (R Z6787 u16 16) u80 80),Z353,Z353⟩,Z1406,(R u49 Z2579 49),(R (R Z4659 u56 56) u120 120)⟩,⟨⟨Z555,(R (R Z7419 u16 16) u80 80),Z555,Z555⟩,(R (R Z1653 u80 80) u92 92),(R u124 Z3026 124),(R (R (R Z5025 u56 56) u102 102) u120 120)⟩,⟨(R Z960 u20 20),(R u39 Z1983 39),Z3545,Z5298⟩⟩,⟨⟨⟨Z190,Z5656,Z190,Z190⟩,(R (R Z1224 u20 20) u56 56),(R u109 Z2362 109),Z4202⟩,⟨⟨(R Z405 u80 80),Z6956,(R Z405 u80 80),(R Z405 u80 80)⟩,(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R Z2652 u20 20) u60 60),(R Z4786 u20 20)⟩,⟨⟨(R (R (R Z614 u80 80) u92 92) u108 108),(R (R Z7464 u16 16) u80 80),(R (R (R Z614 u80 80) u92 92) u108 108),(R (R (R Z614 u80 80) u92 92) u108 108)⟩,(R Z1759 u102 102),(R (R u124 (R (R Z3104 u92 92) u108 108) 124) u128 128),Z5103⟩,⟨Z1021,Z2045,Z3707,(R (R (R Z5378 u20 20) u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R (R Z5477 u56 56) u102 102) u120 120),(R u65 Z31 65),(R u65 Z31 65)⟩,Z1095,(R Z2183 u108 108),Z3764⟩,⟨⟨Z287,Z5737,Z287,Z287⟩,(R u93 Z1281 93),(R u49 Z2505 49),(R (R Z4406 u56 56) u120 120)⟩,⟨⟨Z499,Z7180,Z499,Z499⟩,(R u126 (R u93 Z1533 93) 126),Z2805,(R (R Z4890 u56 56) u120 120)⟩,⟨⟨(R (R (R Z748 u13 13) u16 16) u47 47),(R (R Z7776 u44 44) u108 108),(R (R (R Z748 u13 13) u16 16) u47 47),(R (R (R Z748 u13 13) u16 16) u47 47)⟩,Z1834,Z3357,Z5173⟩⟩,⟨⟨⟨(R u1 Z91 1),Z5535,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1144,Z2235,Z3882⟩,⟨⟨Z329,(R (R Z5843 u56 56) u120 120),Z329,Z329⟩,(R Z1355 u92 92),(R u49 Z2532 49),(R (R Z4540 u56 56) u120 120)⟩,⟨⟨Z531,(R (R Z7301 u16 16) u80 80),Z531,Z531⟩,(R u93 Z1581 93),(R u124 Z2976 124),(R (R Z4962 u56 56) u120 120)⟩,⟨Z920,(R (R Z1920 u102 102) u103 103),Z3467,(R (R Z5254 u56 56) u120 120)⟩⟩,⟨⟨⟨(R Z165 u20 20),Z5601,(R Z165 u20 20),(R Z165 u20 20)⟩,Z1193,(R (R u109 (R Z2328 u77 77) 109) u125 125),(R (R Z4035 u56 56) u120 120)⟩,⟨⟨(R Z378 u16 16),(R (R Z6864 u44 44) u108 108),(R Z378 u16 16),(R Z378 u16 16)⟩,(R Z1410 u92 92),(R u113 Z2602 113),(R (R Z4694 u56 56) u120 120)⟩,⟨⟨Z561,(R (R (R (R Z7427 u16 16) u44 44) u80 80) u108 108),Z561,Z561⟩,(R (R (R Z1657 u80 80) u92 92) u128 128),(R u124 Z3031 124),(R (R Z5047 u56 56) u120 120)⟩,⟨Z970,(R (R u39 Z1999 39) u47 47),Z3591,(R (R Z5309 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z195 1),(R Z5675 u102 102),(R u1 Z195 1),(R u1 Z195 1)⟩,Z1232,(R u109 Z2412 109),(R (R Z4240 u56 56) u120 120)⟩,⟨⟨(R u65 Z441 65),(R (R Z7002 u44 44) u108 108),(R u65 Z441 65),(R u65 Z441 65)⟩,(R u93 Z1489 93),(R u124 Z2668 124),Z4812⟩,⟨⟨Z671,(R (R (R (R Z7472 u16 16) u44 44) u80 80) u108 108),Z671,Z671⟩,(R Z1763 u102 102),(R (R u126 (R Z3207 u125 125) 126) u128 128),Z5116⟩,⟨Z1028,(R (R (R Z2080 u102 102) u103 103) u120 120),Z3715,(R (R (R Z5404 u20 20) u56 56) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z5426,(R u65 Z20 65),(R u65 Z20 65)⟩,Z1038,(R u109 Z2116 109),Z3733⟩,⟨⟨(R Z244 u77 77),(R (R Z5704 u56 56) u120 120),(R Z244 u77 77),(R Z244 u77 77)⟩,Z1241,Z2435,(R (R (R Z4300 u20 20) u56 56) u120 120)⟩,⟨⟨Z471,(R (R (R (R Z7075 u16 16) u44 44) u80 80) u108 108),Z471,Z471⟩,(R u29 Z1502 29),(R u113 Z2713 113),Z4831⟩,⟨⟨(R Z696 u13 13),Z7593,(R Z696 u13 13),(R Z696 u13 13)⟩,Z1801,(R (R Z3237 u47 47) u61 61),Z5137⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z5499 u56 56) u120 120),(R u1 Z45 1),(R u1 Z45 1)⟩,Z1116,Z2189,Z3813⟩,⟨⟨(R Z297 u102 102),(R (R Z5770 u56 56) u120 120),(R Z297 u102 102),(R Z297 u102 102)⟩,Z1304,(R u113 Z2510 113),(R (R Z4456 u56 56) u120 120)⟩,⟨⟨Z506,(R (R Z7198 u16 16) u80 80),Z506,Z506⟩,(R u29 Z1554 29),(R (R Z2836 u103 103) u120 120),Z4907⟩,⟨⟨(R (R Z774 u77 77) u80 80),(R (R Z7818 u44 44) u108 108),(R (R Z774 u77 77) u80 80),(R (R Z774 u77 77) u80 80)⟩,Z1851,Z3451,(R Z5194 u20 20)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z5554 u102 102),(R u65 Z116 65),(R u65 Z116 65)⟩,Z1154,(R Z2240 u108 108),Z3978⟩,⟨⟨Z343,Z6756,Z343,Z343⟩,Z1360,(R u113 Z2553 113),(R Z4595 u102 102)⟩,⟨⟨Z544,(R (R Z7363 u44 44) u108 108),Z544,Z544⟩,(R u93 Z1592 93),(R u124 Z2987 124),Z4990⟩,⟨Z926,Z1943,Z3527,(R (R Z5264 u56 56) u120 120)⟩⟩,⟨⟨⟨Z181,(R Z5620 u102 102),Z181,Z181⟩,Z1199,(R u45 Z2334 45),Z4130⟩,⟨⟨Z389,(R (R Z6932 u16 16) u80 80),Z389,Z389⟩,(R u28 Z1419 28),(R u113 Z2613 113),(R (R Z4720 u56 56) u120 120)⟩,⟨⟨Z567,(R (R Z7445 u16 16) u80 80),Z567,Z567⟩,(R u49 (R u1 Z1679 1) 49),Z3044,(R Z5077 u20 20)⟩,⟨Z983,(R u39 Z2032 39),Z3671,(R (R Z5343 u20 20) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z5450 u56 56) u120 120),(R u65 Z24 65),(R u65 Z24 65)⟩,(R u29 Z1044 29),Z2136,Z3739⟩,⟨⟨Z263,(R Z5718 u102 102),Z263,Z263⟩,(R Z1251 u120 120),(R (R (R Z2484 u80 80) u108 108) u128 128),Z4326⟩,⟨⟨Z486,Z7099,Z486,Z486⟩,(R u29 Z1508 29),Z2753,(R Z4850 u102 102)⟩,⟨⟨(R (R Z719 u77 77) u80 80),(R (R Z7653 u44 44) u108 108),(R (R Z719 u77 77) u80 80),(R (R Z719 u77 77) u80 80)⟩,Z1815,(R (R Z3261 u125 125) u128 128),(R (R Z5144 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z5520,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1128,(R (R Z2210 u44 44) u47 47),Z3854⟩,⟨⟨Z308,(R Z5797 u102 102),Z308,Z308⟩,(R u28 Z1321 28),(R u113 Z2515 113),(R (R Z4500 u56 56) u120 120)⟩,⟨⟨Z510,(R (R Z7258 u44 44) u108 108),Z510,Z510⟩,(R u29 Z1564 29),(R u113 Z2928 113),Z4922⟩,⟨(R u113 (R u65 Z866 65) 113),Z1860,Z3456,Z5221⟩⟩,⟨⟨⟨(R u65 Z126 65),Z5571,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1167,(R (R (R u45 (R Z2312 u13 13) 45) u47 47) u61 61),Z4006⟩,⟨⟨(R Z350 u103 103),(R (R Z6784 u16 16) u80 80),(R Z350 u103 103),(R Z350 u103 103)⟩,Z1386,(R u113 Z2557 113),(R (R (R Z4608 u56 56) u102 102) u120 120)⟩,⟨⟨Z548,(R (R Z7408 u16 16) u80 80),Z548,Z548⟩,Z1604,Z2992,Z5005⟩,⟨Z933,Z1948,Z3540,(R Z5284 u102 102)⟩⟩,⟨⟨⟨Z187,(R (R Z5643 u56 56) u120 120),Z187,Z187⟩,Z1204,(R u126 (R u109 Z2358 109) 126),(R (R Z4174 u56 56) u120 120)⟩,⟨⟨Z398,(R (R (R (R Z6939 u16 16) u44 44) u80 80) u108 108),Z398,Z398⟩,(R u29 Z1469 29),(R u113 Z2617 113),Z4767⟩,⟨⟨Z593,(R (R (R (R Z7454 u16 16) u44 44) u80 80) u108 108),Z593,Z593⟩,(R u113 (R u65 Z1705 65) 113),(R (R u124 (R (R Z3101 u92 92) u108 108) 124) u128 128),Z5097⟩,⟨Z988,(R u39 Z2039 39),Z3682,(R (R (R Z5359 u20 20) u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z5463,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u93 Z1082 93),(R Z2159 u44 44),Z3759⟩,⟨⟨Z281,(R Z5724 u102 102),Z281,Z281⟩,(R u29 Z1255 29),(R u49 Z2497 49),(R (R Z4355 u56 56) u120 120)⟩,⟨⟨Z496,Z7133,Z496,Z496⟩,(R u126 (R u93 Z1530 93) 126),(R (R Z2783 u102 102) u120 120),(R (R (R Z4872 u56 56) u102 102) u120 120)⟩,⟨⟨Z724,(R (R Z7748 u44 44) u108 108),Z724,Z724⟩,Z1821,Z3333,(R Z5160 u102 102)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5528 u56 56) u120 120),(R u65 Z69 65),(R u65 Z69 65)⟩,Z1140,(R Z2215 u47 47),Z3875⟩,⟨⟨Z317,(R (R (R Z5807 u56 56) u102 102) u120 120),Z317,Z317⟩,Z1343,(R u113 Z2519 113),Z4536⟩,⟨⟨Z519,(R (R Z7295 u16 16) u80 80),Z519,Z519⟩,(R u29 Z1568 29),(R (R Z2968 u60 60) u62 62),(R (R Z4933 u56 56) u120 120)⟩,⟨Z883,(R Z1868 u108 108),Z3463,(R (R Z5243 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z5594 u56 56) u120 120),(R u65 Z130 65),(R u65 Z130 65)⟩,Z1181,(R u109 Z2318 109),Z4030⟩,⟨⟨(R Z374 u16 16),(R (R Z6841 u44 44) u108 108),(R Z374 u16 16),(R Z374 u16 16)⟩,(R Z1407 u92 92),(R u49 Z2588 49),(R (R Z4660 u56 56) u120 120)⟩,⟨⟨Z556,(R (R Z7420 u16 16) u80 80),Z556,Z556⟩,(R (R Z1654 u92 92) u128 128),(R u124 Z3028 124),(R (R Z5038 u56 56) u120 120)⟩,⟨Z967,(R u39 Z1984 39),Z3575,(R (R Z5299 u56 56) u120 120)⟩⟩,⟨⟨⟨Z191,(R (R Z5659 u56 56) u120 120),Z191,Z191⟩,Z1228,(R u126 (R u109 Z2365 109) 126),(R Z4219 u102 102)⟩,⟨⟨Z406,Z6979,Z406,Z406⟩,(R u93 Z1484 93),(R u124 Z2662 124),(R (R (R Z4795 u20 20) u56 56) u120 120)⟩,⟨⟨(R (R Z615 u92 92) u108 108),(R (R (R (R Z7468 u16 16) u44 44) u80 80) u108 108),(R (R Z615 u92 92) u108 108),(R (R Z615 u92 92) u108 108)⟩,(R Z1760 u102 102),(R u126 Z3201 126),Z5104⟩,⟨Z1022,Z2048,Z3708,(R (R (R (R Z5386 u20 20) u56 56) u102 102) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z5480 u102 102),(R u65 Z32 65),(R u65 Z32 65)⟩,Z1107,(R Z2184 u108 108),Z3773⟩,⟨⟨Z290,(R (R Z5739 u56 56) u120 120),Z290,Z290⟩,(R u93 Z1286 93),(R u113 Z2506 113),Z4426⟩,⟨⟨Z500,(R (R Z7189 u16 16) u80 80),Z500,Z500⟩,(R u93 Z1534 93),(R u39 Z2807 39),(R (R Z4894 u56 56) u120 120)⟩,⟨⟨(R (R Z750 u13 13) u47 47),(R (R Z7777 u44 44) u108 108),(R (R Z750 u13 13) u47 47),(R (R Z750 u13 13) u47 47)⟩,Z1845,Z3392,(R (R Z5174 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z5537,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1145,(R Z2236 u108 108),Z3884⟩,⟨⟨Z331,(R (R Z5849 u56 56) u120 120),Z331,Z331⟩,(R Z1356 u92 92),(R u113 Z2549 113),Z4550⟩,⟨⟨Z539,(R (R Z7313 u44 44) u108 108),Z539,Z539⟩,(R u93 Z1582 93),(R u126 (R u124 Z2983 124) 126),Z4965⟩,⟨Z921,Z1925,Z3489,Z5258⟩⟩,⟨⟨⟨Z172,Z5603,Z172,Z172⟩,Z1195,Z2329,(R (R Z4036 u56 56) u120 120)⟩,⟨⟨(R Z379 u16 16),(R (R Z6865 u44 44) u108 108),(R Z379 u16 16),(R Z379 u16 16)⟩,(R Z1411 u92 92),(R u113 Z2603 113),(R (R Z4695 u56 56) u120 120)⟩,⟨⟨Z562,(R (R Z7429 u16 16) u80 80),Z562,Z562⟩,(R (R (R Z1658 u80 80) u92 92) u128 128),(R u124 Z3032 124),(R (R Z5053 u56 56) u120 120)⟩,⟨Z971,(R (R u39 Z2001 39) u47 47),Z3594,(R Z5313 u20 20)⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R (R Z5676 u56 56) u102 102) u120 120),(R u65 Z221 65),(R u65 Z221 65)⟩,Z1233,(R u109 Z2420 109),(R Z4254 u20 20)⟩,⟨⟨(R u65 Z446 65),(R (R Z7061 u44 44) u108 108),(R u65 Z446 65),(R u65 Z446 65)⟩,(R u93 Z1490 93),(R u124 Z2669 124),(R Z4817 u102 102)⟩,⟨⟨(R (R Z692 u13 13) u16 16),Z7527,(R (R Z692 u13 13) u16 16),(R (R Z692 u13 13) u16 16)⟩,Z1765,(R (R u126 (R Z3208 u125 125) 126) u128 128),Z5122⟩,⟨Z1031,(R (R Z2081 u103 103) u120 120),Z3716,(R (R (R Z5408 u20 20) u56 56) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5427 u56 56) u120 120),(R u65 Z21 65),(R u65 Z21 65)⟩,(R Z1039 u92 92),(R u109 Z2121 109),Z3735⟩,⟨⟨Z247,(R Z5708 u102 102),Z247,Z247⟩,Z1244,(R (R (R Z2457 u16 16) u44 44) u47 47),(R Z4310 u20 20)⟩,⟨⟨Z472,(R (R Z7078 u16 16) u80 80),Z472,Z472⟩,(R u29 Z1503 29),(R u113 Z2714 113),(R (R Z4834 u56 56) u120 120)⟩,⟨⟨Z714,(R (R Z7598 u44 44) u108 108),Z714,Z714⟩,(R Z1812 u103 103),(R (R Z3258 u125 125) u128 128),(R Z5139 u102 102)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5505 u56 56) u120 120),(R u65 Z62 65),(R u65 Z62 65)⟩,Z1118,Z2203,Z3830⟩,⟨⟨(R Z298 u102 102),(R (R Z5775 u56 56) u120 120),(R Z298 u102 102),(R Z298 u102 102)⟩,Z1307,(R u113 Z2511 113),Z4496⟩,⟨⟨Z507,(R (R Z7199 u16 16) u80 80),Z507,Z507⟩,(R u29 Z1555 29),(R (R Z2837 u103 103) u120 120),Z4910⟩,⟨⟨(R Z776 u77 77),(R (R Z7828 u44 44) u108 108),(R Z776 u77 77),(R Z776 u77 77)⟩,Z1854,Z3452,(R Z5195 u20 20)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R (R Z5555 u56 56) u102 102) u120 120),(R u65 Z117 65),(R u65 Z117 65)⟩,Z1155,Z2241,(R Z3986 u20 20)⟩,⟨⟨Z347,(R (R Z6764 u16 16) u80 80),Z347,Z347⟩,(R u28 Z1362 28),(R u113 Z2554 113),(R Z4603 u102 102)⟩,⟨⟨Z545,(R (R Z7398 u16 16) u80 80),Z545,Z545⟩,(R u93 Z1593 93),(R u124 Z2988 124),(R (R Z4998 u56 56) u120 120)⟩,⟨Z927,Z1945,Z3528,(R (R Z5273 u56 56) u120 120)⟩⟩,⟨⟨⟨Z182,(R (R (R Z5621 u56 56) u102 102) u120 120),Z182,Z182⟩,Z1200,(R u45 Z2336 45),(R Z4154 u102 102)⟩,⟨⟨Z391,(R (R Z6934 u16 16) u80 80),Z391,Z391⟩,(R u28 Z1425 28),(R u113 Z2614 113),(R (R Z4747 u56 56) u120 120)⟩,⟨⟨(R u28 Z568 28),(R (R (R (R Z7446 u16 16) u44 44) u80 80) u108 108),(R u28 Z568 28),(R u28 Z568 28)⟩,(R u113 (R u65 Z1695 65) 113),Z3051,(R Z5081 u20 20)⟩,⟨Z984,(R u39 Z2034 39),Z3672,(R Z5345 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5453,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u93 Z1070 93),Z2156,Z3741⟩,⟨⟨Z267,(R Z5719 u102 102),Z267,Z267⟩,(R Z1252 u120 120),(R (R (R Z2486 u80 80) u108 108) u128 128),(R Z4334 u102 102)⟩,⟨⟨Z488,Z7110,Z488,Z488⟩,(R u93 Z1527 93),(R (R Z2755 u56 56) u62 62),Z4852⟩,⟨⟨(R (R Z720 u77 77) u80 80),Z7665,(R (R Z720 u77 77) u80 80),(R (R Z720 u77 77) u80 80)⟩,(R Z1817 u103 103),(R u64 Z3274 64),Z5147⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5523 u102 102),(R u65 Z66 65),(R u65 Z66 65)⟩,Z1131,(R (R Z2211 u44 44) u47 47),Z3861⟩,⟨⟨(R u39 Z309 39),(R (R (R Z5798 u56 56) u102 102) u120 120),(R u39 Z309 39),(R u39 Z309 39)⟩,(R u28 Z1322 28),(R u113 Z2516 113),(R Z4518 u102 102)⟩,⟨⟨Z511,(R (R Z7272 u44 44) u108 108),Z511,Z511⟩,(R u29 Z1565 29),(R u113 Z2934 113),Z4926⟩,⟨(R u113 (R u65 Z872 65) 113),Z1863,Z3458,Z5224⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z5573 u56 56) u120 120),(R u65 Z127 65),(R u65 Z127 65)⟩,Z1169,(R u109 Z2313 109),Z4010⟩,⟨⟨(R Z351 u103 103),(R (R Z6785 u16 16) u80 80),(R Z351 u103 103),(R Z351 u103 103)⟩,Z1402,(R u113 Z2558 113),Z4655⟩,⟨⟨Z550,(R (R Z7411 u16 16) u80 80),Z550,Z550⟩,Z1606,Z2999,(R (R Z5008 u56 56) u120 120)⟩,⟨Z934,Z1949,Z3542,(R (R Z5294 u56 56) u120 120)⟩⟩,⟨⟨⟨Z188,(R (R Z5649 u56 56) u120 120),Z188,Z188⟩,Z1209,(R u109 Z2359 109),(R (R Z4175 u56 56) u120 120)⟩,⟨⟨(R Z400 u80 80),(R (R Z6941 u16 16) u80 80),(R Z400 u80 80),(R Z400 u80 80)⟩,(R u29 Z1470 29),Z2626,Z4779⟩,⟨⟨(R (R Z612 u80 80) u92 92),(R (R Z7455 u16 16) u80 80),(R (R Z612 u80 80) u92 92),(R (R Z612 u80 80) u92 92)⟩,Z1712,(R u124 (R (R Z3102 u92 92) u108 108) 124),(R (R Z5098 u56 56) u120 120)⟩,⟨Z1016,Z2041,Z3684,(R Z5366 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z5469 u56 56) u120 120),(R u65 Z29 65),(R u65 Z29 65)⟩,(R u93 Z1083 93),Z2170,Z3761⟩,⟨⟨Z284,Z5732,Z284,Z284⟩,(R u29 Z1260 29),(R u49 Z2500 49),Z4370⟩,⟨⟨Z497,(R (R Z7138 u44 44) u108 108),Z497,Z497⟩,(R u93 Z1531 93),Z2787,(R Z4875 u102 102)⟩,⟨⟨(R (R (R Z746 u13 13) u16 16) u47 47),(R (R Z7749 u44 44) u108 108),(R (R (R Z746 u13 13) u16 16) u47 47),(R (R (R Z746 u13 13) u16 16) u47 47)⟩,Z1822,Z3335,(R (R (R Z5161 u56 56) u102 102) u120 120)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5531,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1142,Z2232,Z3880⟩,⟨⟨(R u39 Z320 39),(R (R (R Z5813 u56 56) u102 102) u120 120),(R u39 Z320 39),(R u39 Z320 39)⟩,Z1353,(R u113 Z2521 113),(R (R Z4538 u56 56) u120 120)⟩,⟨⟨Z522,(R (R Z7297 u16 16) u80 80),Z522,Z522⟩,(R u29 Z1569 29),(R u126 (R u124 Z2973 124) 126),(R Z4939 u20 20)⟩,⟨Z900,(R Z1870 u108 108),Z3464,Z5246⟩⟩,⟨⟨⟨Z141,Z5597,Z141,Z141⟩,Z1184,(R u109 Z2319 109),(R (R Z4033 u56 56) u120 120)⟩,⟨⟨(R Z375 u16 16),(R (R Z6849 u44 44) u108 108),(R Z375 u16 16),(R Z375 u16 16)⟩,(R Z1408 u92 92),(R u49 Z2590 49),(R (R Z4679 u56 56) u120 120)⟩,⟨⟨Z557,(R (R Z7425 u16 16) u80 80),Z557,Z557⟩,(R (R (R Z1655 u80 80) u92 92) u128 128),(R u124 Z3029 124),Z5042⟩,⟨Z968,(R u39 Z1996 39),Z3581,(R (R Z5303 u56 56) u120 120)⟩⟩,⟨⟨⟨Z192,Z5662,Z192,Z192⟩,Z1229,(R u109 Z2409 109),(R (R Z4238 u56 56) u120 120)⟩,⟨⟨(R u65 Z434 65),(R (R Z6994 u44 44) u108 108),(R u65 Z434 65),(R u65 Z434 65)⟩,(R u93 Z1485 93),(R u124 Z2663 124),Z4802⟩,⟨⟨(R (R (R Z616 u80 80) u92 92) u108 108),(R (R (R (R Z7470 u16 16) u44 44) u80 80) u108 108),(R (R (R Z616 u80 80) u92 92) u108 108),(R (R (R Z616 u80 80) u92 92) u108 108)⟩,(R Z1761 u102 102),(R (R u126 (R Z3205 u125 125) 126) u128 128),Z5110⟩,⟨Z1025,Z2074,Z3710,(R (R (R Z5399 u20 20) u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R (R Z5490 u56 56) u120 120),(R u65 Z34 65),(R u65 Z34 65)⟩,Z1108,(R Z2185 u108 108),Z3793⟩,⟨⟨Z294,(R (R Z5743 u56 56) u120 120),Z294,Z294⟩,(R u93 Z1287 93),(R u113 Z2507 113),Z4452⟩,⟨⟨Z501,(R (R Z7193 u16 16) u80 80),Z501,Z501⟩,(R u126 (R u93 Z1535 93) 126),Z2828,Z4897⟩,⟨⟨(R (R Z771 u77 77) u80 80),(R (R Z7778 u44 44) u108 108),(R (R Z771 u77 77) u80 80),(R (R Z771 u77 77) u80 80)⟩,Z1847,Z3393,(R (R Z5179 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z5538 u56 56) u120 120),(R u1 Z101 1),(R u1 Z101 1)⟩,Z1146,(R Z2237 u108 108),Z3885⟩,⟨⟨Z332,(R (R Z5853 u56 56) u120 120),Z332,Z332⟩,(R Z1357 u92 92),(R u113 Z2550 113),Z4551⟩,⟨⟨Z541,(R (R Z7325 u44 44) u108 108),Z541,Z541⟩,(R u93 Z1583 93),(R u126 (R u124 Z2984 124) 126),(R (R Z4975 u56 56) u120 120)⟩,⟨Z922,Z1928,Z3498,(R Z5259 u102 102)⟩⟩,⟨⟨⟨Z175,(R (R Z5604 u56 56) u120 120),Z175,Z175⟩,Z1196,(R u45 Z2330 45),Z4050⟩,⟨⟨Z380,(R (R Z6886 u16 16) u80 80),Z380,Z380⟩,Z1412,(R u113 Z2604 113),(R (R Z4696 u56 56) u120 120)⟩,⟨⟨Z563,(R (R Z7430 u16 16) u80 80),Z563,Z563⟩,(R u49 (R u1 Z1669 1) 49),(R u124 Z3033 124),(R (R Z5069 u56 56) u120 120)⟩,⟨Z979,(R (R u39 Z2002 39) u47 47),Z3595,(R (R (R Z5323 u20 20) u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z226 65),(R (R Z5689 u56 56) u120 120),(R u65 Z226 65),(R u65 Z226 65)⟩,Z1235,(R u109 Z2421 109),(R Z4258 u20 20)⟩,⟨⟨(R u65 Z447 65),(R (R Z7069 u16 16) u80 80),(R u65 Z447 65),(R u65 Z447 65)⟩,(R u93 Z1493 93),(R u124 Z2674 124),Z4821⟩,⟨⟨(R (R Z693 u13 13) u16 16),(R (R Z7532 u44 44) u108 108),(R (R Z693 u13 13) u16 16),(R (R Z693 u13 13) u16 16)⟩,(R u39 Z1770 39),(R u126 (R Z3209 u125 125) 126),(R (R Z5123 u56 56) u120 120)⟩,⟨Z1034,(R (R Z2082 u102 102) u120 120),Z3718,(R (R (R Z5414 u20 20) u56 56) u120 120)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19111 ok19111)
