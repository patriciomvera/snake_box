import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1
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
private def s22813 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 86871619387416) (lf 57349) (lf 57349)) (node (lf 221203) (lf 1130538760896692312) (lf 221203) (lf 221203)) (lf 1646665) (lf 1648378493627318318)) (node (node (lf 7379382255801213173892) (lf 7896125284738862252062) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 15772016811) (lf 11812372500) (lf 15772016811) (lf 15772016811)) (lf 8117504253868195217548) (lf 16443449529)) (node (node (lf 1187857) (lf 1130480481410842632) (lf 1187857) (lf 1187857)) (node (lf 64325255864341) (lf 135256305746036) (lf 64325255864341) (lf 64325255864341)) (lf 8191327264458147414166) (lf 3359031)) (node (node (lf 1237015) (lf 16845930564) (lf 1237015) (lf 1237015)) (lf 1564851) (lf 7852564549) (lf 3178869))) (node (node (node (lf 4630683653) (lf 116558433779736) (lf 4630683653) (lf 4630683653)) (node (lf 1288063580369010702) (lf 108860778528776) (lf 1288063580369010702) (lf 1288063580369010702)) (lf 57729259970569) (lf 1908913)) (node (node (lf 24740957921293) (lf 112161729380396) (lf 24740957921293) (lf 24740957921293)) (node (lf 130303739076749) (lf 108862657576996) (lf 130303739076749) (lf 130303739076749)) (lf 5839167571) (lf 3187075)) (node (node (lf 792713258540826760) (lf 1130538755527983112) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 103915996881045) (lf 8560262118987189125158) (lf 103915996881045) (lf 103915996881045)) (lf 119311441764505) (lf 3293511)) (node (node (lf 87421443301511) (lf 1130512369261789222) (lf 87421443301511) (lf 87421443301511)) (lf 12685058221) (lf 7986864231) (lf 3506557))) (node (node (node (lf 2617319431) (lf 98966515908636) (lf 2617319431) (lf 2617319431)) (node (lf 125356406513796) (lf 972874285662797832) (lf 125356406513796) (lf 125356406513796)) (lf 128107668906181) (lf 16443662517)) (node (node (lf 95118293082253) (lf 117659824472116) (lf 95118293082253) (lf 95118293082253)) (node (lf 131403519221927) (lf 14496956504) (lf 131403519221927) (lf 131403519221927)) (lf 12544308436063486623812) (lf 3195149)) (node (node (lf 15944596496403) (lf 1130517865209397262) (lf 15944596496403) (lf 15944596496403)) (lf 93694038668630720082395158) (lf 2056415) (lf 3359067)) (node (node (lf 7896026205551422750854) (lf 138005085290612) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 55531042086981) (lf 1621353597059760200) (lf 85771570872336))) (node (node (node (lf 13356032135) (lf 7896161312436369653788) (lf 13356032135) (lf 13356032135)) (node (lf 7046750245) (lf 972874285931233292) (lf 7046750245) (lf 7046750245)) (lf 13758980235) (lf 16577781975)) (node (node (lf 25839664226311) (lf 112163608428616) (lf 25839664226311) (lf 25839664226311)) (node (lf 3691421747) (lf 130855172161606) (lf 3691421747) (lf 3691421747)) (lf 1761367) (lf 3490077)) (node (node (lf 86321931657349) (lf 16845553686) (lf 86321931657349) (lf 86321931657349)) (lf 1515577) (lf 843877) (lf 3342691)) (node (node (lf 84122774184073) (lf 1130534361507938372) (lf 84122774184073) (lf 84122774184073)) (lf 1026937276696404100) (lf 7315742765) (lf 109960827043856)))) (node (node (node (node (lf 1204357) (lf 94568200896536) (lf 1204357) (lf 1204357)) (node (lf 1269899) (lf 1130538761970434152) (lf 1269899) (lf 1269899)) (lf 40136939708425) (lf 1958121)) (node (node (lf 900803498022609028) (lf 98967589650476) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 59926403915789) (lf 90170020102166) (lf 59926403915789) (lf 59926403915789)) (lf 8707854109071898083468) (lf 15638143161)) (node (node (lf 44531361882121) (lf 16845438984) (lf 44531361882121) (lf 44531361882121)) (node (lf 93091568025198314593337364) (lf 1044931881579905060) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 9076798001593970114710) (lf 3522875)) (node (node (lf 17044108140551) (lf 16846225512) (lf 17044108140551) (lf 17044108140551)) (lf 1466539) (lf 15638241445) (lf 3162487))) (node (node (node (lf 11074084997) (lf 7822320290746845429784) (lf 11074084997) (lf 11074084997)) (node (lf 999903581552459926) (lf 129751499767816) (lf 999903581552459926) (lf 999903581552459926)) (lf 57730333745161) (lf 7986913395)) (node (node (lf 42334217805837) (lf 100067235512366) (lf 42334217805837) (lf 42334217805837)) (node (lf 8707709976289488486540) (lf 129753378816036) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 14430150867) (lf 3285391)) (node (node (lf 936845489248256136) (lf 1130504670935449612) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 6936804533563976614036) (lf 1044942877501489220) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 119311307448473) (lf 3293515)) (node (node (lf 118207768879239) (lf 1130533259983028262) (lf 118207768879239) (lf 118207768879239)) (lf 4228309039) (lf 6912794663) (lf 3408255))) (node (node (node (lf 4764852231) (lf 100066027552796) (lf 4764852231) (lf 4764852231)) (node (lf 56628540203047) (lf 7969930263337716285448) (lf 56628540203047) (lf 56628540203047)) (lf 119311039013001) (lf 16443416757)) (node (node (lf 112710479093893) (lf 112162266251316) (lf 112710479093893) (lf 112710479093893)) (node (lf 131403384938639) (lf 108863999754296) (lf 131403384938639) (lf 131403384938639)) (lf 117112149942421) (lf 3522833)) (node (node (lf 29139004497941) (lf 1130485979774369812) (lf 29139004497941) (lf 29139004497941)) (lf 105015777091751) (lf 2056395) (lf 3375457)) (node (node (lf 48929945346069) (lf 1130517868027969592) (lf 48929945346069) (lf 48929945346069)) (lf 11953940561512800755716) (lf 1908965) (lf 86871082516496))) (node (node (node (lf 40133852274697) (lf 7822194193255813709854) (lf 40133852274697) (lf 40133852274697)) (node (lf 3825508361) (lf 108861181181966) (lf 3825508361) (lf 3825508361)) (lf 44535388872717) (lf 2023669)) (node (node (lf 9961448974183116652550) (lf 1671244) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 11289920813158069854226) (lf 127557308317776) (lf 11289920813158069854226) (lf 11289920813158069854226)) (lf 48934106488855) (lf 3440927)) (node (node (lf 117108257235077) (lf 1130517865746268182) (lf 117108257235077) (lf 117108257235077)) (lf 3825639449) (lf 1892581) (lf 3309929)) (node (node (lf 119309428007063) (lf 1130522267014070342) (lf 119309428007063) (lf 119309428007063)) (lf 1468220762355195910) (lf 13429720636300764741676) (lf 116557896908816)))) (node (node (node (node (lf 80273610948740) (lf 95667712540696) (lf 80273610948740) (lf 80273610948740)) (node (lf 103914386137229) (lf 76974940848136) (lf 103914386137229) (lf 103914386137229)) (lf 57730333745223) (lf 1958065)) (node (node (lf 9597722763) (lf 7896026213243641315372) (lf 9597722763) (lf 9597722763)) (node (lf 97318390292645) (lf 7305649325995941199894) (lf 97318390292645) (lf 97318390292645)) (lf 5436416017) (lf 25502318700)) (node (node (lf 79724190736521) (lf 1130511267736879112) (lf 79724190736521) (lf 79724190736521)) (node (lf 101716973740181) (lf 7969885242734605287460) (lf 101716973740181) (lf 101716973740181)) (lf 5973401673) (lf 3195205)) (node (node (lf 30238650327059) (lf 16510050422) (lf 30238650327059) (lf 30238650327059)) (lf 9224227824150015983770) (lf 16443547813) (lf 3449251))) (node (node (node (lf 13221601413) (lf 117657945423896) (lf 13221601413) (lf 13221601413)) (node (lf 3557138469) (lf 792723703497785352) (lf 3557138469) (lf 3557138469)) (lf 110514274869385) (lf 2007157)) (node (node (lf 95117487743115) (lf 117659421818926) (lf 95117487743115) (lf 95117487743115)) (node (lf 61026049810471) (lf 11812519974) (lf 61026049810471) (lf 61026049810471)) (lf 14430134419) (lf 3416479)) (node (node (lf 3422724115) (lf 1130522263121756172) (lf 3422724115) (lf 3422724115)) (node (lf 9002857884217955877012) (lf 1062968271127281752) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 190221015138330) (lf 3391829)) (node (node (lf 118209782145171) (lf 138001058758712) (lf 118209782145171) (lf 118209782145171)) (lf 516143) (lf 15638257831) (lf 6346364587667236257808))) (node (node (node (lf 10134560903) (lf 1277980) (lf 10134560903) (lf 10134560903)) (node (lf 127005338427527) (lf 78074720927756) (lf 127005338427527) (lf 127005338427527)) (lf 7969930299079227113608) (lf 7986896983)) (node (node (lf 7526974222789667537028) (lf 1490998) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 8781505959783715651726) (lf 108864805060676) (lf 8781505959783715651726) (lf 8781505959783715651726)) (lf 121510330671253) (lf 3277077)) (node (node (lf 83418980732527781374738436) (lf 1130504671472320532) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 105015642742935) (lf 14832803997) (lf 3490145)) (node (node (lf 31337759285257) (lf 1130534360702631992) (lf 31337759285257) (lf 31337759285257)) (lf 125907840344261) (lf 7315742795) (lf 98965710602256))) (node (node (node (lf 84122371432583) (lf 100066161770526) (lf 84122371432583) (lf 84122371432583)) (node (lf 1333096278577676296) (lf 135249460641806) (lf 1333096278577676296) (lf 1333096278577676296)) (lf 114912724082829) (lf 2023609)) (node (node (lf 96217938927759) (lf 1753174) (lf 96217938927759) (lf 96217938927759)) (node (lf 12282388627) (lf 130856380121176) (lf 12282388627) (lf 12282388627)) (lf 12617969311018801217558) (lf 3326247)) (node (node (lf 117110136348821) (lf 1130537656955863062) (lf 117110136348821) (lf 117110136348821)) (lf 12416622745) (lf 1990887) (lf 3260781)) (node (node (lf 828746454143238280) (lf 1130522267685158992) (lf 828746454143238280) (lf 828746454143238280)) (lf 127008023060679) (lf 15906676941) (lf 85772107743256)))) (node (node (node (node (lf 4630585349) (lf 7822239225953552613400) (lf 4630585349) (lf 4630585349)) (node (lf 990895282651873420) (lf 91268592222216) (lf 990895282651873420) (lf 990895282651873420)) (lf 57729796874309) (lf 1941713)) (node (node (lf 1155085) (lf 117659287601196) (lf 1155085) (lf 1155085)) (node (lf 97318390243469) (lf 91270471270436) (lf 97318390243469) (lf 97318390243469)) (lf 14027432081) (lf 210014640652350)) (node (node (lf 97316510998665) (lf 1130531058946473992) (lf 97316510998665) (lf 97316510998665)) (node (lf 103916265447589) (lf 9076770951952484466724) (lf 103916265447589) (lf 103916265447589)) (lf 5973286937) (lf 3162439)) (node (node (lf 84023517546404981246148614) (lf 1130537657895387172) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (lf 499765) (lf 7449944167) (lf 3391869))) (node (node (node (lf 7231862348606289805445) (lf 6715389547731715719196) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 125906229436549) (lf 7969741112153366380552) (lf 125906229436549) (lf 125906229436549)) (lf 128106595147913) (lf 7852564533)) (node (node (lf 112711552835723) (lf 100067638165556) (lf 112711552835723) (lf 112711552835723)) (node (lf 97318524510375) (lf 127554489745446) (lf 97318524510375) (lf 97318524510375)) (lf 64327403610181) (lf 3178761)) (node (node (lf 12013723795) (lf 1130485979371716622) (lf 12013723795) (lf 12013723795)) (node (lf 65424767508519) (lf 7969885260326791331908) (lf 65424767508519) (lf 65424767508519)) (lf 2056413) (lf 3490135)) (node (node (lf 118209782145159) (lf 138003206242392) (lf 118209782145159) (lf 118209782145159)) (lf 12819226783) (lf 16577781959) (lf 7526956208386795044880))) (node (node (node (lf 11208351879) (lf 7822320292945868685340) (lf 11208351879) (lf 11208351879)) (node (lf 126456052375686) (lf 114358605185036) (lf 126456052375686) (lf 126456052375686)) (lf 8560262142083443753096) (lf 7986667575)) (node (node (lf 7527046286980976582788) (lf 112162400469046) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 11879702701) (lf 114362497499206) (lf 11879702701) (lf 11879702701)) (lf 9003002018649834406036) (lf 3375389)) (node (node (lf 117108257235091) (lf 1130531059751780372) (lf 117108257235091) (lf 117108257235091)) (lf 9076653869361651925142) (lf 23623041104) (lf 3195235)) (node (node (lf 10330573011789929414664) (lf 1130517868833275972) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 125908377247941) (lf 16040943787) (lf 109960827043856))) (node (node (node (lf 110510650499205) (lf 1294366) (lf 110510650499205) (lf 110510650499205)) (node (lf 11745468587) (lf 8560027918612425900046) (lf 11745468587) (lf 11745468587)) (lf 114912724033677) (lf 2007257)) (node (node (lf 783705509597364358) (lf 117661166649416) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 64324987412517) (lf 134155988795496) (lf 64324987412517) (lf 64324987412517)) (lf 135804250415303) (lf 3457325)) (node (node (lf 7822230220957885309074) (lf 16845684774) (lf 7822230220957885309074) (lf 7822230220957885309074)) (lf 1564861) (lf 7047258181) (lf 3244399)) (node (node (lf 972878684850667656) (lf 1130531064315183192) (lf 972878684850667656) (lf 972878684850667656)) (lf 117661167575174) (lf 1067481769849749676) (lf 7822122132363240767512))))) (node (node (node (node (node (lf 1161938600137375748) (lf 7526983234382605828120) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 1286299) (lf 1130533264412213352) (lf 1286299) (lf 1286299)) (lf 44535120453701) (lf 16040943791)) (node (node (lf 900799099506311300) (lf 116558836432926) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 1053937981860438154) (lf 108861583835156) (lf 1053937981860438154) (lf 1053937981860438154)) (lf 8707800064226900869260) (lf 1908953)) (node (node (lf 9346855575561) (lf 1130481580922486792) (lf 9346855575561) (lf 9346855575561)) (node (lf 64324987297813) (lf 792724804888477732) (lf 64324987297813) (lf 64324987297813)) (lf 9076798002144061571222) (lf 3424567)) (node (node (lf 17044108140563) (lf 16845946950) (lf 17044108140563) (lf 17044108140563)) (lf 1564843) (lf 6778560549) (lf 3195253))) (node (node (node (lf 4630814725) (lf 117657945423896) (lf 4630814725) (lf 4630814725)) (node (lf 105014031999119) (lf 114358336749576) (lf 105014031999119) (lf 105014031999119)) (lf 57730333810761) (lf 15638077617)) (node (node (lf 42333143965709) (lf 116559775957036) (lf 42333143965709) (lf 42333143965709)) (node (lf 6936768500368374268044) (lf 114360215797796) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 5704933395) (lf 3195139)) (node (node (lf 936828446616682632) (lf 1130481581190922252) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 134702859460773) (lf 972878686393663544) (lf 134702859460773) (lf 134702859460773)) (lf 14564384969) (lf 3342663)) (node (node (lf 100615985504407) (lf 1130517866820010022) (lf 100615985504407) (lf 100615985504407)) (lf 12685058205) (lf 7449927751) (lf 3539325))) (node (node (node (lf 4764803079) (lf 100066027552796) (lf 4764803079) (lf 4764803079)) (node (lf 1026919682631049348) (lf 1044931879700856840) (lf 1026919682631049348) (lf 1026919682631049348)) (lf 119310502109321) (lf 134706483601589)) (node (node (lf 112710479126669) (lf 109963242962996) (lf 112710479126669) (lf 112710479126669)) (node (lf 131403519221903) (lf 15570698344) (lf 131403519221903) (lf 131403519221903)) (lf 12544182333624451366932) (lf 3293453)) (node (node (lf 29138736029715) (lf 1130522263255973902) (lf 29138736029715) (lf 29138736029715)) (lf 93696104730989123407855654) (lf 1826971) (lf 3391835)) (node (node (lf 1253401) (lf 138005219508342) (lf 1253401) (lf 1253401)) (lf 46734412128261) (lf 1908967) (lf 85771570872336))) (node (node (node (lf 1122313) (lf 6715389548831227346974) (lf 1122313) (lf 1122313)) (node (lf 3825524745) (lf 6051198666989325418510) (lf 3825524745) (lf 3825524745)) (lf 1679437) (lf 16577781943)) (node (node (lf 25840603766799) (lf 1638472) (lf 25840603766799) (lf 25840603766799)) (node (lf 3557187603) (lf 134153707094086) (lf 3557187603) (lf 3557187603)) (lf 65426915254355) (lf 3522845)) (node (node (lf 99516339658901) (lf 138000521674774) (lf 99516339658901) (lf 99516339658901)) (lf 3825655861) (lf 942183) (lf 3178857)) (node (node (lf 119307280507029) (lf 1130537660042870852) (lf 119307280507029) (lf 119307280507029)) (lf 1026937276964839556) (lf 7315693645) (lf 7822320286348798918672)))) (node (node (node (node (lf 1138823) (lf 7379472332187444281368) (lf 1138823) (lf 1138823)) (node (lf 1286173) (lf 1130534364192292972) (lf 1286173) (lf 1286173)) (lf 48933703852103) (lf 16040927441)) (node (node (lf 1138699) (lf 100067101294636) (lf 1138699) (lf 1138699)) (node (lf 11068316684945203691532) (lf 108861718052886) (lf 11068316684945203691532) (lf 11068316684945203691532)) (lf 1712209) (lf 1108019664322756792)) (node (node (lf 10035389073414974177288) (lf 1130494775062216712) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 93091568025196665124454420) (lf 7305793448880598712356) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (lf 1777753) (lf 3350935)) (node (node (lf 30238650343447) (lf 16846258284) (lf 30238650343447) (lf 30238650343447)) (lf 2056371) (lf 15906676933) (lf 3211639))) (node (node (node (lf 13221568645) (lf 112160387203096) (lf 13221568645) (lf 13221568645)) (node (lf 999903581552459918) (lf 130851011411976) (lf 999903581552459918) (lf 999903581552459918)) (lf 114912455614661) (lf 16443662547)) (node (node (lf 81000833945388945089052676) (lf 112161863598126) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 8707709974640019669132) (lf 130852890460196) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 16309199059) (lf 3293443)) (node (node (lf 936845489248239752) (lf 1130511268005314572) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 9002857885867424759972) (lf 1044943977013116998) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 14564368537) (lf 3178833)) (node (node (lf 118209782161559) (lf 1130534359494672422) (lf 118209782161559) (lf 118209782161559)) (lf 4228309023) (lf 16040927463) (lf 3441023))) (node (node (node (lf 4764917767) (lf 7896026204447548293148) (lf 4764917767) (lf 4764917767)) (node (lf 10847144912193109417990) (lf 8560262102494514708488) (lf 10847144912193109417990) (lf 10847144912193109417990)) (lf 128107132035209) (lf 134705544077493)) (node (node (lf 112711552835717) (lf 117659824472116) (lf 112711552835717) (lf 112711552835717)) (node (lf 7010555477762724118670) (lf 118759604551736) (lf 7010555477762724118670) (lf 7010555477762724118670)) (lf 134704738771141) (lf 3358995)) (node (node (lf 46731190542357) (lf 1130493676355878932) (lf 46731190542357) (lf 46731190542357)) (lf 101717107859607) (lf 1663131) (lf 3408225)) (node (node (lf 31337759301641) (lf 1130522266074546232) (lf 31337759301641) (lf 31337759301641)) (lf 11953940565910847266820) (lf 15638241481) (lf 94567664025616))) (node (node (node (lf 4899086345) (lf 7895981169550786134046) (lf 4899086345) (lf 4899086345)) (node (lf 7046897701) (lf 114358739402766) (lf 7046897701) (lf 7046897701)) (lf 59928820162573) (lf 16577896665)) (node (node (lf 87420906365067) (lf 116561923440716) (lf 87420906365067) (lf 87420906365067)) (node (lf 12282405043) (lf 135253889826896) (lf 12282405043) (lf 12282405043)) (lf 65426915254295) (lf 3490079)) (node (node (lf 117110136316053) (lf 1130522263792844822) (lf 117110136316053) (lf 117110136316053)) (lf 101717107974297) (lf 1925349) (lf 3178861)) (node (node (lf 101715094446217) (lf 1130531063107223622) (lf 101715094446217) (lf 101715094446217)) (lf 1468229558448218118) (lf 15906726093) (lf 5829873772398985314328)))) (node (node (node (node (lf 872488965) (lf 95667712540696) (lf 872488965) (lf 872488965)) (node (lf 846763051944411276) (lf 78074452492296) (lf 846763051944411276) (lf 846763051944411276)) (lf 48933166964745) (lf 16040730801)) (node (node (lf 13624254603) (lf 112161729380396) (lf 13624254603) (lf 13624254603)) (node (lf 95119232770189) (lf 7969732112650693017622) (lf 95119232770189) (lf 95119232770189)) (lf 1513254010118275088) (lf 25502318652)) (node (node (lf 97316511015053) (lf 1130512367248523272) (lf 97316511015053) (lf 97316511015053)) (node (lf 99517816152213) (lf 8560181053094384680996) (lf 99517816152213) (lf 99517816152213)) (lf 5973401625) (lf 3227973)) (node (node (lf 47830836371475) (lf 16846340214) (lf 47830836371475) (lf 47830836371475)) (lf 1548349) (lf 15369543845) (lf 3187075))) (node (node (node (lf 11074183301) (lf 6346391615862070296604) (lf 11074183301) (lf 11074183301)) (node (lf 55528894275589) (lf 6789140484234552836104) (lf 55528894275589) (lf 55528894275589)) (lf 128107132035271) (lf 7852679253)) (node (node (lf 112709673787531) (lf 109962840309806) (lf 112709673787531) (lf 112709673787531)) (node (lf 61026049810447) (lf 101166210285606) (lf 61026049810447) (lf 61026049810447)) (lf 16309182611) (lf 3449251)) (node (node (lf 82814444134824463330082835) (lf 1130531059214909452) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 9002857885867424645268) (lf 1071975470382039128) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 1827037) (lf 3424597)) (node (node (lf 100615985488007) (lf 138001864065092) (lf 100615985488007) (lf 100615985488007)) (lf 516127) (lf 16577847527) (lf 6641512492847125954576))) (node (node (node (lf 11208302727) (lf 116558702215196) (lf 11208302727) (lf 11208302727)) (node (lf 100067236438150) (lf 6051171644292049518604) (lf 100067236438150) (lf 100067236438150)) (lf 8560226109437932765320) (lf 7986896951)) (node (node (lf 7527046280383705464964) (lf 116560447045686) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 8781505959783715618958) (lf 114362363281476) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 134704470204565) (lf 3162391)) (node (node (lf 83418980840614172431630340) (lf 1130511268542185492) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (lf 135801968320663) (lf 14832738461) (lf 3514795)) (node (node (lf 48929945329673) (lf 1130537659237564472) (lf 48929945329673) (lf 48929945329673)) (lf 112713432342661) (lf 7449960523) (lf 100065222246416))) (node (node (node (lf 110510650499207) (lf 7527091324072197799966) (lf 110510650499207) (lf 110510650499207)) (node (lf 3154485291) (lf 6789140487533087719438) (lf 3154485291) (lf 3154485291)) (lf 130305886871749) (lf 16577798361)) (node (node (lf 96217938911371) (lf 117661971955796) (lf 96217938911371) (lf 96217938911371)) (node (lf 16308953267) (lf 135254426697816) (lf 16308953267) (lf 16308953267)) (lf 12618104419557713788950) (lf 3457321)) (node (node (lf 117110136283269) (lf 1130538756467507222) (lf 117110136283269) (lf 117110136283269)) (lf 516147) (lf 133056612319460) (lf 3309933)) (node (node (lf 972861642219094152) (lf 1130531063778312272) (lf 972861642219094152) (lf 972861642219094152)) (lf 118210990497927) (lf 15906676909) (lf 7379400274593406222360)))) (node (node (node (node (lf 1409392645) (lf 109961363914776) (lf 1409392645) (lf 1409392645)) (node (lf 8117414155484147122316) (lf 11812274184) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 44535120437257) (lf 1941681)) (node (node (lf 15944059559947) (lf 109962706092076) (lf 15944059559947) (lf 15944059559947)) (node (lf 130304007577765) (lf 11812503588) (lf 130304007577765) (lf 130304007577765)) (lf 14027399313) (lf 25636552766)) (node (node (lf 114908697043081) (lf 1130533257969762312) (lf 114908697043081) (lf 114908697043081)) (node (lf 103916265447573) (lf 828759099599945766) (lf 103916265447573) (lf 103916265447573)) (lf 12691760790363645214744) (lf 3211591)) (node (node (lf 87421443301523) (lf 138000521805862) (lf 87421443301523) (lf 87421443301523)) (lf 4094009373) (lf 7986815079) (lf 3416479))) (node (node (node (lf 1105927) (lf 94568469331996) (lf 1105927) (lf 1105927)) (node (lf 98967590576260) (lf 828759097586679816) (lf 98967590576260) (lf 98967590576260)) (lf 119311039013061) (lf 7852433461)) (node (node (lf 86321394720901) (lf 109963242962996) (lf 86321394720901) (lf 86321394720901)) (node (lf 97318524510351) (lf 135251071254566) (lf 97318524510351) (lf 97318524510351)) (lf 48933972254741) (lf 3211529)) (node (node (lf 14161207443) (lf 138000521609230) (lf 14161207443) (lf 14161207443)) (node (lf 65424767508503) (lf 8560262135479863541828) (lf 65424767508503) (lf 65424767508503)) (lf 1810587) (lf 3178841)) (node (node (lf 6715326495144419672198) (lf 138004279984232) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 105015575691422) (lf 16577781927) (lf 83572547584016))) (node (node (node (lf 13355835527) (lf 112160655638556) (lf 13355835527) (lf 13355835527)) (node (lf 1035927981531652230) (lf 127552744914956) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 1663051) (lf 13798700558169410289718)) (node (node (lf 1171471) (lf 7896125297933001785398) (lf 1171471) (lf 1171471)) (node (lf 11879702673) (lf 118760544075846) (lf 11879702673) (lf 11879702673)) (lf 9002984002601856041108) (lf 3391773)) (node (node (lf 99516339626131) (lf 1130533258775068692) (lf 99516339626131) (lf 99516339626131)) (lf 9076626847213796245654) (lf 2883672) (lf 3228003)) (node (node (lf 10330573028832560988180) (lf 1130522266879852612) (lf 10330573028832560988180) (lf 10330573028832560988180)) (lf 117111747289221) (lf 9224444023324234301610) (lf 112159850332176))) (node (node (node (lf 110511187370117) (lf 116558836432926) (lf 110511187370117) (lf 110511187370117)) (node (lf 11611234443) (lf 9002749776382260445198) (lf 11611234443) (lf 11611234443)) (lf 121510062301325) (lf 2007225)) (node (node (lf 783713206245908618) (lf 7896161336625625464904) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 64324987412501) (lf 135255500439656) (lf 64324987412501) (lf 64324987412501)) (lf 119311441649815) (lf 3359023)) (node (node (lf 7822230218758660702340) (lf 1441947) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 1548467) (lf 7047258149) (lf 3285391)) (node (node (lf 972878684850651272) (lf 1130533263338471512) (lf 972878684850651272) (lf 972878684850651272)) (lf 126457260597382) (lf 1957999) (lf 7895909108658213191704))))) (node (node (node (node (node (lf 1106053) (lf 86871619387416) (lf 1106053) (lf 1106053)) (node (lf 1302683) (lf 1130534363923857512) (lf 1302683) (lf 1302683)) (lf 48933166964805) (lf 16040911023)) (node (node (lf 900803497552822404) (lf 95669054717996) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 1417261) (lf 127553281785876) (lf 1417261) (lf 1417261)) (lf 8707854109071898132620) (lf 1908921)) (node (node (lf 44531361898509) (lf 1130484879457419272) (lf 44531361898509) (lf 44531361898509)) (node (lf 93089501971846011145191444) (lf 7969741127546529169444) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (lf 9076770979996205891734) (lf 3359035)) (node (node (lf 30238247673875) (lf 16846028880) (lf 30238247673875) (lf 30238247673875)) (lf 1564827) (lf 16443580645) (lf 3277173))) (node (node (node (lf 9463472261) (lf 7527172385566955733016) (lf 9463472261) (lf 9463472261)) (node (lf 855771350710796430) (lf 118756383326216) (lf 855771350710796430) (lf 855771350710796430)) (lf 48933703852041) (lf 1712305)) (node (node (lf 42334217707533) (lf 98967723868206) (lf 42334217707533) (lf 42334217707533)) (node (lf 8707709976289488486564) (lf 118758262374436) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 7718232147) (lf 3219847)) (node (node (lf 7674638247921714299016) (lf 1130484879725854732) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 134702859460757) (lf 1044936280431722552) (lf 134702859460757) (lf 134702859460757)) (lf 14564384921) (lf 3162443)) (node (node (lf 118208171548823) (lf 1130522264866586662) (lf 118208171548823) (lf 118208171548823)) (lf 12684992669) (lf 7449927719) (lf 3359103))) (node (node (node (lf 1543626759) (lf 7379517370382741323804) (lf 1543626759) (lf 1543626759)) (node (lf 1368103) (lf 7969876220142187741192) (lf 1368103) (lf 1368103)) (lf 128106595131529) (lf 16443547861)) (node (node (lf 112711552868493) (lf 7822320306140008218676) (lf 112711552868493) (lf 112711552868493)) (node (lf 96218744414351) (lf 16376004724) (lf 96218744414351) (lf 96218744414351)) (lf 12544308436063486623764) (lf 3244303)) (node (node (lf 46730922074131) (lf 1130531059349127182) (lf 46730922074131) (lf 46730922074131)) (lf 93696104730989123407855638) (lf 1728715) (lf 3490139)) (node (node (lf 13745439023113) (lf 1130511270958104632) (lf 13745439023113) (lf 13745439023113)) (lf 11953940565911115726917) (lf 15638257865) (lf 6641539514444890226704))) (node (node (node (lf 13745036271623) (lf 94568603549726) (lf 13745036271623) (lf 13745036271623)) (node (lf 7046897703) (lf 6051207674188580175886) (lf 7046897703) (lf 7046897703)) (lf 59928820162635) (lf 16577650871)) (node (node (lf 25840603750411) (lf 116561655005256) (lf 25840603750411) (lf 25840603750411)) (node (lf 7717953587) (lf 135253218738246) (lf 7717953587) (lf 7717953587)) (lf 48934106587159) (lf 3359007)) (node (node (lf 117108525703317) (lf 1130504671606538262) (lf 117108525703317) (lf 117108525703317)) (lf 31339772813337) (lf 942187) (lf 3211625)) (node (node (lf 101715094462601) (lf 1130538759554515012) (lf 101715094462601) (lf 101715094462601)) (lf 1630279) (lf 7315693613) (lf 7896107262643771342864)))) (node (node (node (node (lf 1204359) (lf 94568200896536) (lf 1204359) (lf 1204359)) (node (lf 1279055281468424212) (lf 1130537662727225452) (lf 1279055281468424212) (lf 1279055281468424212)) (lf 57729796874311) (lf 16040927409)) (node (node (lf 1006739467) (lf 7379517379178834346028) (lf 1006739467) (lf 1006739467)) (node (lf 11068532865973856059404) (lf 127553416003606) (lf 11068532865973856059404) (lf 11068532865973856059404)) (lf 5436448841) (lf 2056435)) (node (node (lf 1225023080250851336) (lf 138000521560072) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 93091568025198314593222676) (lf 7969876235535350530084) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (lf 5973401685) (lf 3547567)) (node (node (lf 47830836387863) (lf 16846274670) (lf 47830836387863) (lf 47830836387863)) (lf 2056363) (lf 15906676901) (lf 3252619))) (node (node (node (lf 10000375941) (lf 7896125281440327368728) (lf 10000375941) (lf 10000375941)) (node (lf 8191210140077751713934) (lf 134149546344456) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 119310502125765) (lf 16577880275)) (node (node (lf 81000834017446539126980612) (lf 1425454) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 8707709976289488437388) (lf 134151425392676) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 14295916691) (lf 3318163)) (node (node (lf 1204243) (lf 1130512367516958732) (lf 1204243) (lf 1204243)) (node (lf 9002857885867424759956) (lf 972891880533196880) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 14564270233) (lf 3211601)) (node (node (lf 100615985488019) (lf 1130537658029604902) (lf 100615985488019) (lf 100615985488019)) (lf 516151) (lf 16577798375) (lf 3473791))) (node (node (node (lf 4765048839) (lf 109961632350236) (lf 4765048839) (lf 4765048839)) (node (lf 100617059360903) (lf 9002983960264349253640) (lf 100617059360903) (lf 100617059360903)) (lf 128107668906121) (lf 1103514964915290292)) (node (node (lf 112711552966797) (lf 109963377180726) (lf 112711552966797) (lf 112711552966797)) (node (lf 8781505959783715651750) (lf 127555697705016) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 119311307415701) (lf 3391763)) (node (node (lf 46732801155093) (lf 1130494775867523092) (lf 46732801155093) (lf 46732801155093)) (lf 135802102669479) (lf 9224371956932425629850) (lf 3440993)) (node (node (lf 48929945346057) (lf 1130531062167699512) (lf 48929945346057) (lf 48929945346057)) (lf 11953940565911115702276) (lf 1908937) (lf 94567664025616))) (node (node (node (lf 4899151881) (lf 95668115193886) (lf 4899151881) (lf 4899151881)) (node (lf 7046733833) (lf 118756785979406) (lf 7046733833) (lf 7046733833)) (lf 59928551661581) (lf 2023657)) (node (node (lf 96216999387275) (lf 117661435084876) (lf 96216999387275) (lf 96216999387275)) (node (lf 12148170899) (lf 127557845188696) (lf 12148170899) (lf 12148170899)) (lf 65426781003799) (lf 3522847)) (node (node (lf 99516339626117) (lf 1130531059885998102) (lf 99516339626117) (lf 99516339626117)) (lf 12416639157) (lf 1990885) (lf 3195245)) (node (node (lf 119307280490633) (lf 1130533262130511942) (lf 119307280490633) (lf 119307280490633)) (lf 12027736550504451858438) (lf 15906726061) (lf 6346382606463792283672)))) (node (node (node (node (lf 1409359877) (lf 98966247473176) (lf 1409359877) (lf 1409359877)) (node (lf 990878240020267148) (lf 7969669054559328321544) (lf 990878240020267148) (lf 990878240020267148)) (lf 57729259986953) (lf 1941737)) (node (node (lf 13624270987) (lf 1409068) (lf 13624270987) (lf 13624270987)) (node (lf 130303739125925) (lf 9076536757075279380502) (lf 130303739125925) (lf 130303739125925)) (lf 14027432137) (lf 25502253116)) (node (node (lf 97316511015049) (lf 1130517864806744072) (lf 97316511015049) (lf 97316511015049)) (node (lf 134702322573477) (lf 9076689887159191650340) (lf 134702322573477) (lf 134702322573477)) (lf 5973385289) (lf 3260741)) (node (node (lf 47830836371463) (lf 138000521789476) (lf 47830836371463) (lf 47830836371463)) (lf 4094074925) (lf 9003074085041038983332) (lf 3219847))) (node (node (node (lf 13221666949) (lf 86871887822876) (lf 13221666949) (lf 13221666949)) (node (lf 99517413499013) (lf 7969732104954111623176) (lf 99517413499013) (lf 99517413499013)) (lf 114912455614601) (lf 7852679221)) (node (node (lf 95118293049483) (lf 112161863598126) (lf 95118293049483) (lf 95118293049483)) (node (lf 61026049777679) (lf 108862791794726) (lf 61026049777679) (lf 61026049777679)) (lf 1744981) (lf 3514795)) (node (node (lf 10134659219) (lf 1130533258238197772) (lf 10134659219) (lf 10134659219)) (node (lf 1499191) (lf 7674728341350577111096) (lf 1499191) (lf 1499191)) (lf 1810643) (lf 3359063)) (node (node (lf 118208171532423) (lf 138001998282822) (lf 118208171532423) (lf 118208171532423)) (lf 12819292335) (lf 16040911047) (lf 83572547584016))) (node (node (node (lf 13355786375) (lf 117658213859356) (lf 13355786375) (lf 13355786375)) (node (lf 126456052433063) (lf 90169349013516) (lf 126456052433063) (lf 126456052433063)) (lf 8560262138234951729288) (lf 7986798679)) (node (node (lf 7527046286980976582794) (lf 117659958689846) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 8781505959233624260750) (lf 127556503011396) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 9003002018649834406084) (lf 3277079)) (node (node (lf 86321931657363) (lf 1130512368053829652) (lf 86321931657363) (lf 86321931657363)) (lf 7010591510958326464662) (lf 14967038111) (lf 3539297)) (node (node (lf 48932092846101) (lf 1130538758749208632) (lf 48932092846101) (lf 48932092846101)) (lf 125908377215173) (lf 16040960235) (lf 7379517363785671557136))) (node (node (node (lf 110511187370119) (lf 109961766567966) (lf 110511187370119) (lf 110511187370119)) (node (lf 7181033515) (lf 7231862345302922264590) (lf 7181033515) (lf 7181033515)) (lf 112713566560397) (lf 16577667257)) (node (node (lf 96217938911367) (lf 112163608428616) (lf 96217938911367) (lf 96217938911367)) (node (lf 16308920467) (lf 129757942218856) (lf 16308920467) (lf 16308920467)) (lf 119311441748167) (lf 3244331)) (node (node (lf 6641530511650192507012) (lf 11006148635) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 417835) (lf 7315726437) (lf 3162479)) (node (node (lf 972878684850667668) (lf 1130534362313244752) (lf 972878684850667668) (lf 972878684850667668)) (lf 127008023044231) (lf 15906480301) (lf 7526974227183351070744)))) (node (node (node (node (lf 2483134469) (lf 112160387203096) (lf 2483134469) (lf 2483134469)) (node (lf 1302559) (lf 101164197019656) (lf 1302559) (lf 1302559)) (lf 57730333745221) (lf 15906513073)) (node (node (lf 24740152582155) (lf 7822320301741961707564) (lf 24740152582155) (lf 24740152582155)) (node (lf 103915460010125) (lf 101166076067876) (lf 103915460010125) (lf 103915460010125)) (lf 114912656949392) (lf 25636487230)) (node (node (lf 114910844559501) (lf 1130534357481406472) (lf 114910844559501) (lf 114910844559501)) (node (lf 101716973625493) (lf 972874287676063782) (lf 101716973625493) (lf 101716973625493)) (lf 119311441764553) (lf 3227975)) (node (node (lf 100615582834835) (lf 1130504672680280102) (lf 100615582834835) (lf 100615582834835)) (lf 499757) (lf 7047274567) (lf 3441021))) (node (node (node (lf 1006706695) (lf 94568469331996) (lf 1006706695) (lf 1006706695)) (node (lf 125356406571173) (lf 882802293115224072) (lf 125356406571173) (lf 125356406571173)) (lf 128107132035269) (lf 13724904574675183108148)) (node (node (lf 95117487743109) (lf 112162266251316) (lf 95117487743109) (lf 95117487743109)) (node (lf 105015240155303) (lf 13154779204) (lf 105015240155303) (lf 105015240155303)) (lf 64327403610133) (lf 3326217)) (node (node (lf 7748434236364146507923) (lf 1130511268139532302) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 65424633258007) (lf 8560262136579375169606) (lf 65424633258007) (lf 65424633258007)) (lf 1827027) (lf 3211609)) (node (node (lf 7895918115861830975622) (lf 138004548419692) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 1613893) (lf 15503777959) (lf 7822104113566684741648))) (node (node (node (lf 11208417415) (lf 116558702215196) (lf 11208417415) (lf 11208417415)) (node (lf 3825524773) (lf 135249326424076) (lf 3825524773) (lf 3825524773)) (lf 1486246156249423882) (lf 16577880279)) (node (node (lf 17043571204107) (lf 116560447045686) (lf 17043571204107) (lf 17043571204107)) (node (lf 11879686289) (lf 127556637229126) (lf 11879686289) (lf 11879686289)) (lf 9003002017000365523092) (lf 3440925)) (node (node (lf 117108525670547) (lf 1130534358286712852) (lf 117108525670547) (lf 117108525670547)) (lf 9076653869361651826838) (lf 2883664) (lf 3260771)) (node (node (lf 10330573028832560988168) (lf 1130531062973005892) (lf 10330573028832560988168) (lf 10330573028832560988168)) (lf 954875284611965060) (lf 1941613) (lf 1179664))) (node (node (node (lf 110511187435657) (lf 117658348077086) (lf 110511187435657) (lf 110511187435657)) (node (lf 15772000427) (lf 972874286065451022) (lf 15772000427) (lf 15772000427)) (lf 130305886822541) (lf 16443580633)) (node (node (lf 783713206245908614) (lf 116561923440716) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 31339638464533) (lf 135255768875116) (lf 31339638464533) (lf 31339638464533)) (lf 135804116066455) (lf 3277107)) (node (node (lf 7822230220957683957892) (lf 2056368) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 1548459) (lf 7852630117) (lf 3309935)) (node (node (lf 237595) (lf 1130534362850115672) (lf 237595) (lf 237595)) (lf 1035945575462789254) (lf 7449960495) (lf 6346391613663047041048))))) (node (node (node (node (node (lf 1138821) (lf 7822131139562495524888) (lf 1138821) (lf 1138821)) (node (lf 1269907) (lf 1130537662458789992) (lf 1269907) (lf 1269907)) (lf 57729259987013) (lf 131407344877742)) (node (node (lf 900803498022609030) (lf 95669054717996) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 59926403964941) (lf 135249863294996) (lf 59926403964941) (lf 59926403964941)) (lf 8707854107422429315212) (lf 1777849)) (node (node (lf 44531361898505) (lf 1130485978969063432) (lf 44531361898505) (lf 44531361898505)) (node (lf 93091568025198314593337380) (lf 972874287541846052) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 9076798002144061472918) (lf 3391803)) (node (node (lf 47830433718291) (lf 16846094424) (lf 47830433718291) (lf 47830433718291)) (lf 2056383) (lf 15638241477) (lf 3309941))) (node (node (node (lf 10000343173) (lf 109961363914776) (lf 10000343173) (lf 10000343173)) (node (lf 999886538786652302) (lf 127552476479496) (lf 999886538786652302) (lf 999886538786652302)) (lf 57729796874249) (lf 1071986469257216176)) (node (node (lf 24740957888517) (lf 100067235512366) (lf 24740957888517) (lf 24740957888517)) (node (lf 8707655931444491223180) (lf 127554355527716) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 5839151123) (lf 3260675)) (node (node (lf 936845489248256140) (lf 138000521592844) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 134702322458773) (lf 891820490170613828) (lf 134702322458773) (lf 134702322458773)) (lf 14564368585) (lf 3244363)) (node (node (lf 100615582834823) (lf 1130531060959739942) (lf 100615582834823) (lf 100615582834823)) (lf 1564735) (lf 7986798663) (lf 3383707))) (node (node (node (lf 2617368583) (lf 7527091322972686172188) (lf 2617368583) (lf 2617368583)) (node (lf 3691372583) (lf 7969885227341442498568) (lf 3691372583) (lf 3691372583)) (lf 128107668971721) (lf 16443547829)) (node (node (lf 95118293049477) (lf 7896107282434980642868) (lf 95118293049477) (lf 95118293049477)) (node (lf 131403384971407) (lf 16510222454) (lf 131403384971407) (lf 131403384971407)) (lf 134704470319301) (lf 3457297)) (node (node (lf 46731190509587) (lf 1130533258372415502) (lf 46731190509587) (lf 46731190509587)) (lf 101717107957927) (lf 2056403) (lf 3318163)) (node (node (lf 31337759301653) (lf 1130512370469748792) (lf 31337759301653) (lf 31337759301653)) (lf 11953868503918762827780) (lf 15638257865) (lf 86871082516496))) (node (node (node (lf 1677860873) (lf 94568603549726) (lf 1677860873) (lf 1677860873)) (node (lf 7046750217) (lf 90169483231246) (lf 7046750217) (lf 7046750217)) (lf 59928820162629) (lf 1112522164304265398)) (node (node (lf 9961376916589078724614) (lf 117661166649416) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 3691405331) (lf 118761215164496) (lf 3691405331) (lf 3691405331)) (lf 65426915254343) (lf 3408159)) (node (node (lf 99516071190661) (lf 1130511268676403222) (lf 99516071190661) (lf 99516071190661)) (lf 3825655833) (lf 1594336947366314084) (lf 3228009)) (node (node (lf 119307280507017) (lf 1130517868967493702) (lf 119307280507017) (lf 119307280507017)) (lf 1468229559387750471) (lf 7315497005) (lf 112159850332176)))) (node (node (node (node (lf 1204363) (lf 7895981166252251250712) (lf 1204363) (lf 1204363)) (node (lf 1279055281468424204) (lf 1130537662861443182) (lf 1279055281468424204) (lf 1279055281468424204)) (lf 44535120453641) (lf 1958097)) (node (node (lf 5033287691) (lf 100067101294636) (lf 5033287691) (lf 5033287691)) (node (lf 90673421238057828838834188) (lf 135249997512726) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (lf 5436448785) (lf 2056427)) (node (node (lf 1225023080250834952) (lf 1130504670667014152) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 101716973740197) (lf 8560172045895129923620) (lf 101716973740197) (lf 101716973740197)) (lf 48934106603545) (lf 3178821)) (node (node (lf 47832447000599) (lf 16846323828) (lf 47832447000599) (lf 47832447000599)) (lf 2056347) (lf 16443547845) (lf 3277175))) (node (node (node (lf 11074117765) (lf 116558433779736) (lf 11074117765) (lf 11074117765)) (node (lf 1351717) (lf 135249057988616) (lf 1351717) (lf 1351717)) (lf 128106595147973) (lf 9224480056519836713138)) (node (node (lf 86321394720907) (lf 116559910174766) (lf 86321394720907) (lf 86321394720907)) (node (lf 1433647) (lf 135250937036836) (lf 1433647) (lf 1433647)) (lf 16309215443) (lf 3326211)) (node (node (lf 1543675923) (lf 972862741059141644) (lf 1543675923) (lf 1543675923)) (node (lf 9002839869819446395028) (lf 1044953872617767000) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 977398781112287384) (lf 3244369)) (node (node (lf 118208171532435) (lf 1130538757541249062) (lf 118208171532435) (lf 118208171532435)) (lf 4228243487) (lf 15638257863) (lf 3506559))) (node (node (node (lf 9597689991) (lf 112160655638556) (lf 9597689991) (lf 9597689991)) (node (lf 127005875364007) (lf 9076770936559321677832) (lf 127005875364007) (lf 127005875364007)) (lf 8560262142083443769540) (lf 2023543)) (node (node (lf 6346382602072256233604) (lf 112162400469046) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 8781442908838841073806) (lf 135252279214136) (lf 8781442908838841073806) (lf 8781442908838841073806)) (lf 134705007206597) (lf 3195157)) (node (node (lf 46732801187861) (lf 138000521658388) (lf 46732801187861) (lf 46732801187861)) (lf 100617327796375) (lf 14832804045) (lf 3473761)) (node (node (lf 48932092846103) (lf 1130533261190987832) (lf 48932092846103) (lf 48932092846103)) (lf 117111747322053) (lf 7449976939) (lf 98965710602256))) (node (node (node (lf 79791760533807327459983364) (lf 98966650126366) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 7046897673) (lf 127552879132686) (lf 7046897673) (lf 7046897673)) (lf 114912724082885) (lf 2023641)) (node (node (lf 87420906365063) (lf 1736788) (lf 87420906365063) (lf 87420906365063)) (node (lf 16308936883) (lf 129756868477016) (lf 16308936883) (lf 16308936883)) (lf 65426780905495) (lf 3227943)) (node (node (lf 117108525670533) (lf 1130534358420930582) (lf 117108525670533) (lf 117108525670533)) (lf 12416639129) (lf 1925351) (lf 3244397)) (node (node (lf 119309428007049) (lf 1130537660177088582) (lf 119309428007049) (lf 119309428007049)) (lf 1468229559387742214) (lf 130307900154029) (lf 6641530511643681980440)))) (node (node (node (node (lf 2483101701) (lf 100065759117336) (lf 2483101701) (lf 2483101701)) (node (lf 990895282651873428) (lf 90169080578056) (lf 990895282651873428) (lf 990895282651873428)) (lf 48933703852101) (lf 15906709681)) (node (node (lf 7453250302387237781643) (lf 116559775957036) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 103915728511141) (lf 8560262110191096102934) (lf 103915728511141) (lf 103915728511141)) (lf 114912724066449) (lf 208914994790460)) (node (node (lf 114908697059465) (lf 1130522262853320712) (lf 114908697059465) (lf 114908697059465)) (node (lf 134702322573461) (lf 8560262117887677497380) (lf 134702322573461) (lf 134702322573461)) (lf 5973385241) (lf 3293509)) (node (node (lf 47832447049751) (lf 1130504672546062372) (lf 47832447049751) (lf 47832447049751)) (lf 4094074909) (lf 1892455) (lf 3375485))) (node (node (node (lf 13221798021) (lf 86871887822876) (lf 13221798021) (lf 13221798021)) (node (lf 125906229502117) (lf 792724803009429512) (lf 125906229502117) (lf 125906229502117)) (lf 119310502125705) (lf 7852564565)) (node (node (lf 112710479093899) (lf 117659421818926) (lf 112710479093899) (lf 112710479093899)) (node (lf 11142112669538808283150) (lf 114360350015526) (lf 11142112669538808283150) (lf 11142112669538808283150)) (lf 48933972369429) (lf 3547567)) (node (node (lf 14161191059) (lf 1130537656284774412) (lf 14161191059) (lf 14161191059)) (node (lf 31339772698647) (lf 8707800052675719594040) (lf 31339772698647) (lf 31339772698647)) (lf 1810635) (lf 3424599)) (node (node (lf 118209782210711) (lf 138002669371472) (lf 118209782210711) (lf 118209782210711)) (lf 12819292319) (lf 16040911015) (lf 7379382255796850196496))) (node (node (node (lf 10134610055) (lf 109961632350236) (lf 10134610055) (lf 10134610055)) (node (lf 126455515504774) (lf 108861046964236) (lf 126455515504774) (lf 126455515504774)) (lf 8560262142083443769480) (lf 7986798647)) (node (node (lf 7527046286980775231620) (lf 109963377180726) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 97318524526737) (lf 135253084520516) (lf 97318524526737) (lf 97318524526737)) (lf 8117540287063797563540) (lf 3424537)) (node (node (lf 99516071190675) (lf 1130522263658627092) (lf 99516071190675) (lf 99516071190675)) (lf 9076653869361651925158) (lf 23623041104) (lf 3162467)) (node (node (lf 48932092846089) (lf 1130512371275055172) (lf 48932092846089) (lf 48932092846089)) (lf 117111478853765) (lf 16040943819) (lf 100065222246416))) (node (node (node (lf 84122371432581) (lf 112160789856286) (lf 84122371432581) (lf 84122371432581)) (node (lf 10994736874783114616842) (lf 7305649321597894688782) (lf 10994736874783114616842) (lf 10994736874783114616842)) (lf 130306155323589) (lf 2007273)) (node (node (lf 711647915559436422) (lf 7822338331533634011208) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 1482805) (lf 130857453863016) (lf 1482805) (lf 1482805)) (lf 122610110881991) (lf 3391789)) (node (node (lf 7822122132367603810436) (lf 16845668388) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 11584834534455200006170) (lf 7852597349) (lf 3211631)) (node (node (lf 7969822186296669536392) (lf 1130537660848177232) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 126458200129735) (lf 130307497500845) (lf 85772107743256)))) (node (node (node (node (lf 4630618117) (lf 1245208) (lf 4630618117) (lf 4630618117)) (node (lf 1288063580369010710) (lf 107761266884616) (lf 1288063580369010710) (lf 1288063580369010710)) (lf 48933166948361) (lf 1908945)) (node (node (lf 24740152582149) (lf 7896107278036934131756) (lf 24740152582149) (lf 24740152582149)) (node (lf 130304812884133) (lf 107763145932836) (lf 130304812884133) (lf 130304812884133)) (lf 1728595) (lf 3162371)) (node (node (lf 114910844559497) (lf 1130537656016338952) (lf 114910844559497) (lf 114910844559497)) (node (lf 134702591025317) (lf 1044931881714122790) (lf 134702591025317) (lf 134702591025317)) (lf 14564384981) (lf 3260743)) (node (node (lf 118207768879251) (lf 1130511269750145062) (lf 118207768879251) (lf 118207768879251)) (lf 499741) (lf 7047274535) (lf 3473789))) (node (node (node (lf 1543577607) (lf 95667980976156) (lf 1543577607) (lf 1543577607)) (node (lf 125355869642884) (lf 891809492369981448) (lf 125355869642884) (lf 125355869642884)) (lf 114912455598217) (lf 16443662549)) (node (node (lf 112709673787525) (lf 1474612) (lf 112709673787525) (lf 112709673787525)) (node (lf 97318524477583) (lf 13288996934) (lf 97318524477583) (lf 97318524477583)) (lf 64327135043605) (lf 3178765)) (node (node (lf 1220629) (lf 1130512367651176462) (lf 1220629) (lf 1220629)) (node (lf 65424633159703) (lf 9076843038133824847960) (lf 65424633159703) (lf 65424633159703)) (lf 1827019) (lf 3277145)) (node (node (lf 7896026202252887867526) (lf 138004682637422) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 46734412161093) (lf 1908841) (lf 7895891089861657165840))) (node (node (node (lf 13355901063) (lf 117658213859356) (lf 13355901063) (lf 13355901063)) (node (lf 2617548809) (lf 792724803277864972) (lf 2617548809) (lf 2617548809)) (lf 15772262603) (lf 16577880247)) (node (node (lf 17043571204103) (lf 117659958689846) (lf 17043571204103) (lf 17043571204103)) (node (lf 97318457409680) (lf 129755660517446) (lf 97318457409680) (lf 97318457409680)) (lf 9003002018649834291348) (lf 3473693)) (node (node (lf 117110136283283) (lf 1130537656821645332) (lf 117110136283283) (lf 117110136283283)) (lf 9076653868811560468630) (lf 23623041104) (lf 3309923)) (node (node (lf 10330573028832560971784) (lf 1130533261996294212) (lf 10330573028832560971784) (lf 10330573028832560971784)) (lf 1026932878649892996) (lf 7315742797) (lf 116557896908816))) (node (node (node (lf 684626317392527492) (lf 109961766567966) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 11745452171) (lf 90169885884436) (lf 11745452171) (lf 11745452171)) (lf 8707854109071898132676) (lf 16443580601)) (node (node (lf 783713206178758790) (lf 117661971955796) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 64325255864357) (lf 135255903092846) (lf 64325255864357) (lf 64325255864357)) (lf 9076798002144061571270) (lf 3424565)) (node (node (lf 7822230220957885309060) (lf 16845832248) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 2056381) (lf 7315693637) (lf 3482023)) (node (node (lf 253979) (lf 1130537661385048152) (lf 253979) (lf 253979)) (lf 126458200121478) (lf 7449927727) (lf 6715326495137909162008))))))
set_option maxRecDepth 524288 in
private def p22813 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x30d2615c049185530a62098c2897ab1a345ea4bd1809a2f4206cc20501b1133e02e84ce827b081c09e462f8d1a18ba109c2030425085610182148437080c10d45db8d1e176a113c205044d08b6102822c844b08141124c83873e1a4a5cac05d1729307602e8c1c985f0164617425b80c2096a640c47907bd31fe1c4838306ad03f607e81a304a531f60cd801098f704540414c79823201fa63bc0eb00211a960f286a48d9f1d943678152855b014c15f8256854f0a9c1be82ac98eb19943454c73886e0fea638c11500fd31be02a83fe98db045460a4c5980423162635c5b507f50d7621b84f906b931a660883ea985b162c6164b61876a2d82378c70b0de1319e0f6802718c50d1e1a3839098cb00ac2218c0098c7014c0424b9586a62e52630c6a30e350d361a68c5f8b76095262ec25904ae0d1c15c4bf78b722fda62dc4c10e961cc63cd873098b315e460344d180c22e2209bc1370a99132626884c898af16741f54c5589d20fb2629c34b170530f6049854c984b16ec6124199825e07240cc477783d630f23acc6010ace1ddc3ca875898a3153c26c4c4f8b5e313602a83fa8edb1e543b64c4b8056161c5e4852b010931262c084bf0c791de63c68778988f07b461e4c1b8b0e133460d47058f4e1c141bb4c45825e072425d802102a5310e61b8c2a8d7b01bc35e870b0e460fa2620c5af08720fea377c6ef01d130fe332835a89bf078404244db89b614d426f4c3d804e021261dc6650a0930e61f58c3781d21b1438e4c358aa20852619c38905951b4e01084bb025e0f2c0cc870f0f261b4a616c03118590c6e18d8311072130c62e785e8985f0afc5d54c2d88fa0f7a615c5a307d530a60218c188e2f1e543ac85668d5b1ab438b47898f261e22613c091022603e2612c34d04b1308e00c83ca98430a041c84c1f80321e6260dc035183530762d884ce983711041f04c198b4e139c1f64c1785822eaa60ac1ef010d304e314865a98231c4438d4c0d8e4230342e04c0f8a7e11fa606c7470ed11e662c084b90795141e21887988a0b141429e8506972f01845cb4c0b8a4230262548502980f12ec1e54c058b1e132c5e44c038b4e13bc1f64c0183ce0144042435d8b7201541fe435b86b60e041ae4bff804a04445ef46ef8dde1b163c686c48dab1dec36a433380b60fea197c33306f60cba5fec1ff07661a6c5a4821e970701845c14bfb834a15542814bf982ca154426c4bf789f20fda5fac39d11112fce012807f0016034a5f8cbf117e62a9c1348acc97e709b41378a9c97e3289c50e826b142d2fbe017823a8f3f04d40ba40a5814a2eec2f3828d0f3e1be63bf86f88487164c12144c9899215325f6c091019d2fae303862697d30ed41aa4be7826a06f25f2c13502f52f8e0b8832c97c3024407c4bdf8122034a5eec54107212f5e0ae8bd68e130ddc386870897b70d145ecc7ab0e071e443814bd78aa22d0a10cc2030431034604880d097ab12ac31747838f2a1e0a07bc09101ed2f4e13d801097a316a41f54bcf809a0fb23c2c77b0f092f361758390979716dc2b947198e321e4c35c4913884e103448942fd93a60bf44af47338f221cca5e4c4430f3300ac1f0462d8ae61a34316854c8d631e64358874b0ab52f1e3c98718978b2a6c5618261156118ae346862a978715e420c83c88c5718ac2a64bc1826a05da06cc1a50aaa08b206ac0d5000e03625aac3b716a92efe2a783cf09012ef60ff83ab0316087a5ddc39d0bce1a52114c2050451083628a855682ff07f42ad84bd041905e60bc800902fd2ee60148bb78b22022618f8240810f022400280868d4b014404346a380061a943514bb58aba2ece34e8bb18f4a1d2236bc7910dad2ebe0008b7c975b16f412b44cf86960962263c4c7099e15325d5c5b104ad2ea61798390974f153c2424ba58c921a2a39fc2eb06ad1aa6354873f0a352e8e01b8010864712a42a64315862a0c8c1c84787885e2e7a367c7950d9d1dd63c987748d5b1ab43c34ba18b2600dc1ef4b9f8b5e0fea5cec4bb10512e4600880978412025a15cc2bd05720e425bec51b16fa0f2a376c77b0e7d1ade376855d0d6e1d52372cb910dc92e6e2fd82d097331d242ae4b978b7a0fea5cac5bb04b106ee09a81ba97270e9410b4b918f4e1d225c7c16f02ba00425c6c15902d2004210bc551042d2e2e2a784d6971316f41ff425b8b7a096a5c3c4a909b92e160a987150da31dec368476f8f1a1dba388c7950e212e0e2de825897031dbc3c687128e6b1e9c39a4b7f8db61d2a37bc79b0ded1ce65a6874a8e6f1d4c39c46b38d661cda5bec7110f2a1cf2370c5530dc12dee38887950ec92de637f87910f392dde13c82cc96eb1ad43d04b73813217745b54b7182e60f6c26f4b6f8f4a1e5a5b6c35f07120b525b5c27905512da61308aae8db71e6c36d422b81ea08aa5b3c4a109e52d96065823505552d8e09f863109b12d861758b5f84f20e841c84b5d83fa08325adc13f03b52d661d1816316852d5e0b581fa96ab08140d182288eaf163c1f040fb81f6002c07e46a18d421d5c2b346fb8f4e1bea5a9c13500212d46102822a969f12a426c4b4d8f361e625a5c7a70dc92d263d786eb8ea61baa3d2c7a70f492d1e04c82a8968b0e8415246e1840603341d282188d6b1ad437042178406059410b4b438406085a5a0c45f08fd) (q (ReplayFast.packedGroup 6 0x6c5854b0d80a2079403f4b0b98c22952554c02904752a8e357872307dd1bbe2d286ee954310dc0424a9f80a601fa54ac0550872020a549c055188103f615f80fc952300ac22280829513013c03f4a7f82c612261d185531685120e2418537091129de2fa86268ef704d463b8be685930b243bd4a7594ea13a453b4a7b876e0d62533c57903321e3252ac04b18a9039e0738a668ac3007c23485608e57156c37a874a8ac3124c396872b0e222f1c2b0497585d60ca23cac2f317a90a0614085728eaf1d942e04751982230aa073c75701ce01243a88401154a11342218aa7153e16743b0c579181a0faa3aec52d00fd1d5e07383e50ea2142c3ab83bd0b9a113a3abc7570ea22a7c2228aa68eaf039c3a884010ead1d6e33d8aac8eaf167402483eb178e1d8c3688aa90c362a6a10ec7611521039e0738aa0837b1c340cccb7b0b81039e07380531711039e0738a9a82a3119c5e140e78c42039c0a887510332113c54c8687152506662218aa481cf299c54c81510eb62a4c551875108020664073850b0ea21004550875715122f4438f872f0ce219ec557875d1559039e028874516162a845e8871b0e3a1b140238a55011a039c10e81bd17ce04b43ca8a7e8e270df410c41998ea207940f581988dab15dc2e04199808e142c2008aa114fe1d5c5448bd10e3e1b540cc833f0ce22aba368c5750b81054654c8a670ea210dc5498aa50ea201542008aa3152a05443a28b0b154e29543c684690e261ca424941518ea207940f58aa7008e070c2008a7b01322a244ba8a7f00421c3425d812f0e1e1c5434f86d10dda023c0a84a7b88022a8c5448a5514f629fa54ac75108622a7a549ca93154d29ee010808d08d229ea0a8cc4502a2146c1cb820f09ca14c436c4a9384ca2a7253dc12f09761a7c38783c694f316d41ff4a738e1e2f1c5e8479182be04f23c6c01f16e11d7619f8c128ea31d443ae878d0f222a223c9c58107951e4641388f9031e063446b8a7310fd1e363c987910d121e32529c02b0b0e0f7a3c6ca9d0f2631c43c887510eba2a245518c69180a306c556832f14fe071c3c6475b8b3e16a458947518eb607bc0f6875114a629e433e8c8494f3009453c8a6302322a6a53cc1ef153a2a9c1328a9894ef13bc58c4a759526139c54a4a73876e0892532c2ed02791d46551875118f122de45b81971151298e02980828ea3294c01287508f2331c43c84a538eba2a8c625875b03da07bc63c8c711722294c53a8a6514c629cc53b8b0d14f219f453d832f060212fc29588c498f7154c10a4b0d80962c325c8ca5515461d74625875b03da31e45858c71153e2a24046801f08d2011447c87e100ee01c45c8887f03262a8434f86af0e1e1c8c2b04c7998e231a65508403153d2c5626b854509012c3600f8b710b3a31a2555c0530efd1d6e6388aa318961d6c63c476189d213ac58a475b8ec201543ad8aab161a106458b4c4b989631ec0f681ef180a321619788c3190a2a725c8c2270a7a2e42642ca7f06022ab263dcc71189631e63ae88f90eaf2a8455284e91511134e269875698e301541fc4c5980aa1d6a625c02b0ea31e4c2c383e10a561d4402a8790972308941138381070614fc09e8b908ea31e4c3a887930eb61e463c88aa28f272a8c62580550f25312e55183f90f252db62308096961f0ed45b647a788d20f222b0c3c90ac20faa3aecb0f00a21d7400481bf037a0edc3d3802500563162587c7a70eba00945878aa28f4f01443d3875b0eba009c015800915461d840f381bd037e0edc5a8853d0a6614bc33e84dc8f4f312c028875d001206fc0de83b7154600ac01287a718b32a8c5a885330a7e120447a8a9f08d22952625caa30eba00ac01287a7161f01dc3f08b0b94ce041452a47a780a20fe43d38b1308322c2a555c423082e2c3a3aec0510eba02140f28a9c8ebb3004551875d00a20fe45528a670f222a8402488f909ce2abc0418b9502022a645e8871d15361b1408c8a55011a03a415a860d15551d7602883f918021d745528aa1154e23e42738265155e2e5454c4b7188d22f0a3d3c40d08062c3a3cdc32509a91e5600d86a28f272a9c2068aa08f232a942058aa08f1f02bc008478d860220523aec75d1622103458b477f85821dee2db82568ec31d84588840316191d8620b840b16151bbe15a86ef04951d7e36880028ebb108c2058b1287fb16f41fe475b8b5e0ff2369c1c90da503f602b80fc8ea7168c30047518882312a052c39d01491d1e02c8c7a8e8b009463c4743809e31c23a0c54f16e108860ff8220841f07f4107421f83fe087a115c3b904551c3620e8c588dc71c3437146c98e1a1b2237ec7530df91c2e3a987508d5f1c2c35746cb8e8e1b2a355c7470d551c863a387208d871d1c36146f38efe1bca363c77f0d8d1bfe3c886fe8deb1e6c37a43778f360dda353c79b0d4d14c63d3853082671e9c09947018f4e1c02174c77b05d11cbe3bd878e88bb1e3422e42778f1a09da394c78d0e5d1b063ca86c08d9b1e4c366469f8f261a7a2b3c7610acd1c9e3af85668e4b1d742b347078eb6159a298c7410a611bf63a285308deb1d0c298445d8e4e1172366c72508b91b2e394845c86ef1c1c1bb42e98dfa0ba213bc6f504ed04ce36581328d4f1b3409940038d4e000a34fc69f00051aae35580028d5f1abc0014c358406) (ReplayFast.packedGroup 6 0xf3c6bb84d49b3b0b346cc82d09b3700bc6254d9980b209626cbc219168600b45ef459585de0e421eac3d50c9616526cac39104fa15ca6c9c237054d36461148b5100ae03e26c7c763178e30aa649c3a1061e324a6c6c03107c5362e00781be98df1164637844e9b13014c1294d87879e11fa6c2c235054d360e18783909b0305c410d40cd8742154c066821b063a0a9a6b6c5511ad935fe13e85da9a0314a46804d7d874a03341544d7b876e0e425b8c02f16e133161d18cc49af3065c10f4d778a8a11fa6bac16b09b50d5e2b9865f049e0d5a6b9c6330e2d197e32f86630ae529ee1758a7a9ae30e8c5a14d6b87420b6411b82790549357e30186050ae533766af8cdc8ac3100c2b04d518aa235aa6a6c4291aa134f62258d4c973b107c5ce40958406025264ec5bd1939310e0248c429a6b192469a4d058b321b4266cc0431a7933262548d0499230e8c66c4b79872e2de2603c2dd19911e9e2078c90803b00743d342018042301a099c20102651a9e10086a69a530e6c69442f9875a0be2650c39f041d309e02c8c268047008c6504c1f883e307a3c9c0210f252df60288b7c99830e946604cc58aa2331214ec02f0539300e0258c02845708141154b89806e2e22529c44514a50ff603083fc848700dc1214d6f87662d2c3d28d67043e193c0c085029adb2d0c10c8091171d35ae46f858d048235a60b7821a9a6b0bac0b88d349acf0ecc34d4cd5873e1b6c5a68b5d19aa320a6b2c14b1ac70e7c5ae4d6196961e9410f833b0d35357e0608cf89263030c681492f926224bc2a64d5d8746085a0a9c08d0036054a6adc18d043d35662ad8d5797621a6a5b3c50d16cd13ce279869a99cb19246724d5583460edc1aa4ccf859a0b440488cce9aa7154c10c40a38146083a6a8c5790332307a6a7c445189d353624c8a629a97014409a81e1037d22a615a833f11512e760e98b9c9a9315e41e44d478856351623b8ba091bf00bc46f4d43806e33da3c2c7850c79312601681228d5b1ab462448df8b1a0a8411f48b789d20cfc46f486d856a22dc4364d41805233de14d8cf69a7f1a241964d3d88120faa69dc11b004a020a104c207041201840084d398a4e115a044c089048234de18e84d89a5b0e7c34a4bad80c22eb23afcc250a05054e3af8152878f162c015843f1a59051e38886a3028e0f1a69ac36d065934ce5e384e107d930e60248c389a6300d43cf43ed80860fb22eac5d5179534be11a82a29a5b11dc1ef48b5856a22d2695c4f906b11aa627386a9183130462de8061182134a6054820e8bd717ac2f885729a4f155433281b70a05175e34785d70a9902562a88095012215341bf82189a4b12541e984589a4706bc0da80109a4307f437a4d1f84fe0b4268ec3b70aaa06dc1144d1b876e068c1124d198aaa06941134d178aaa06941144d15876e06cc1124d13898a2dfc2ad4d11898a2dfc2ae46c98d921d52687c5c507e2113a686c0c90435342e2a2853f0a0534261108d078dca156a682c5211a0113161cd80a1041d0b4e250850f09890b3e1698383059d340e0b28c3499f30e8c67c4d0182ca135a67fc0c30429029613980a499fb12c409e47338e661e7267dc3b30d3933e60b1821299ef163411f4cd5827e33525cdc0db173533d62c6823c8e671ccc2624be9849a2fa22f6c5f30bda15ca679c631190533c61cc863b0d2513ce39b84f299bb0e94060821302aa0584660853700e200445e98cdd022a025a677c0bd01620042676c2eb065933ae29f848499d3193c0c0835a99cf15142424bd9868a2f6434d4ce582d61362671c2e106130e6418486928b1f163c1ef4ce1895a04f266fc25f163d3376060821305520a8c0b0858d0481336e1cf85dd0d2933660b1832c99af12a42804cd58c620cb2669c0c1042533460b5832c999f01640084ccd8f421c2c2ab4ccb863a00cc1204cc98bea03141544cc787661a6c5a4822096f305245ae430996f20c22662c17116850be632c869a851f0be41474cc381e20b4239bc7370f5d33060608218997f00cc11d4cbd8302193c1ac4be780be0fe25bec1e117cd07560ea84bb00422df265dc589197300a411f4cb798b210e40d5808498b310e462c4b5380ae2d4a635c05b18d51e4e25f8792859301641644cb5805e08fa659c59104792dee2c98b7a994b00cc6524c118b2600dc6084cb180660c8411d83a50f3d32be0198591064e0902656c593006e0f8a655c135063a05ea5bdc03707c113de5bd83c889eb13dc27a854c984f0afc6134ca98b0e10f46404ca7806e304a269c03509a532060188c80992b161c64a4ca58b120c741204ca380c21e1a650c58307911e9e2c187a68bb7117c2ed4c9f85d60d6264ec06118b9326e02e8c129933325c62e8569048208fc187829105720e441a48252992f0a5c18c823a992b10bc1ef4c9385220e42009c0130206323a648c5a30086004c0848c8d07d5323e01e8c2b191b1c64037429d86320a72550c1ef1541322e226802918011d763ae808299130bac1da8358990f14cc2814c858ad20fea63cc569047d31c61d08b6a98d3067c09e4c6180a207940424c558052014c6094c4b8b1208fa622c1e100fd0a7614e823a982716c42c48c1184b2095c1208b61047d2e462c982409713164c11f4b71853208fa58cc1c91627295427486a98d521c7a585c12f011a))) (q (ReplayFast.packedGroup 6 0x284e5358a510212284a58fcd07043d2c6e0148dce962f0c646c14b0583e60c740fc4a39962e2c14130826d14712c1651a826716092c5e58b8a4b04be2c8251dc38906fa0cc251bca3b16362c7c1378a3694772c94521826514752c96133826316493b361d182031d97367c1c84b33856a2cca6a9c057009e07da598c0c31aa529865988a6105122c1a764c55d0dca0882763c3af1a113b1629a813c9b17002c6c54b9b8f4a2d2c13c82d7076a2e6a761c551198139e631f8e789d832e2467a8bef09053a661cf86db169a328434a80991d313afe1708e9e9d7b069c126835a9d77059410d4cc98aa2332275cc55104313ade063816104253ad673d8e049d6700a403f4eb184a6362402e81f09d4b154c0b08ea49d5f19246684ead8352013c0fc4d698aa20e940638d689d5715546044e89876a3a22659ccb319ea2fbc1218cbf1cd13aa61188a9a9d4f00cc1514ea581920852751c1a303e93a8632e86610bd918b62dc862c9d3f09cc1ca83769afb17d46be4e819d022d7274ec00f001a03e274dc3db00713a662ee82a6860f0b8418344b3896618ba74bc66f0cf218ba74acb4b0f4a2e6a184c63b029a0c22741cb5d190604fc7414e939cfe2dd46784e9185e20d62747c5af0ae53a0e3188b4e9aab0e7c7414bdb875a19645ed82f89613346c0d18b091aa93a362c4824097ab18fc5ea4e8b80520902744cb4b0f4a32f41c48b9a9d0f19940d58c3f175a389a6d9c4951b653a167258545177d3a0e36d8b4d16ba0c046414e818606320a73fc397029e2d725b9c39f0db62d345b94b9b87662e6a6bcc3ab1af12dce6508b730d292e4636d8b5c8dbb00dc5c843058dba1bfc1824e7d809e03e273dc009001a01fa73cc6450ae51a5e1cf8697194139de29f8b509ceb09442b94177800a05da739cbc11c7139c6196803306550b3616882cd00b203da069c00b000a034a737c3b3043d35861d98d609cdb00945314e6b876608825c5c3db02e62e2a711c3b91c4539a62a784870a8a1372733ce3b00fe399601584829cc714b422c4e239c4603d402882249cc32f7c0fd86791c79397e71c8029065139760b18cb519f1396e33b8bf09cb314f41164e5784fe02dc5b64e558c9e3682729cb890905394609f821a9c9f17ec06d82ce9c9b14742548e4b879e2e2a5f4c1b317d108e611c832e9c930e8c6c08171196938e61948e39047d37b62968dec9c8f0bac323864106ad30863478c209c8b12a428e854f079e1352721c48b0c4d39060d981ad002138fe50c805d05950cf61d68d67067a087a2cac68d0b2938f6016802f065d286616882cb0b6e0962191c54f0645285e5138a1904c2285a71dce1b004a002c0674d0d8aa60e8c68641b7876e06da5f1c64917c5372632485511b9132d671c8cb5065132f61d98b4b0f4a32f271cc3290b220cb271bc64f0a1138d602f81be9af70bac6bd4dc982e22d3a6dfcdc90dcd1c06195858d1b490a366df828c86eb0ea43d2870106ea1c125a7c51f169d383e2aa822c9baf153c23f4dc18d6a1eba66fcdc109891a5e37186969613375c1ac4b038a8e14e426b44f788da13da566ce0f143a2acc1338acc946328c45848cdf148528c6518826704da2c0a3b3c76f0ecd38ce0278053059538c60d38be8946328c41308a369c5f0f8c6568031054538b629f80b5012d38ae1cf80a29c5312bc32e86411b4d378e1d98de319f5389e292850496930ecc5a44ddb873e376a704c0991c111a5e3d186969c4b0e840b680c70425388e03f8e1b004e084a710c7971c3f1e9417c4e1d8a7a08a25f0cbe10449386e012807e9c3324344d8826f1375385e4d8899b04c624326ebc5bb1bad38563d482f89c270ecc17c81971bc53846708826904c62a62708ca1904ba285a707ce0f04ca098c5134e0f957209bc50c4e0d86260e42705c13f03ed382635a8ca09c0f0e8411a816d0651381602881be969309e41658b7701b617ec5a482209c07093c1664e0185a20b2c2db8dff80a609626feca611482040c53e4dfb804e0cba5a4cb4919f535ae25e86928d4f142c34541858be635aa0a2c185028a1a9a0dbc665036e0d626c0c5511b0137e6235869498bf317c12d825300ba14126fac2eb1ba62d843468df49bef0bb409a83288d33060410f437586ea1a626fac2eb16c20ed434783569be714940d281f49be32e241974def8c9205ac1974ded8b9a115a6f5c5f5054d37a601884d69bcf013c02b81f29bcb06a41f985049bc72d2410f4cbd9ace32f410f4de18a6a15142434b9b99f62e6c1104ddf92fa376259ac46d166937765ba8ca09bb72d3436d8ca10d2a02642ee8c7099d714cc6754dd992f62d826ebc05904ad3756347827d0721374e1d082370c8e0caa6e8c5fb0c4d36862e68da098fb068463e4dcf809e020a6e6c19b19c1372e29084a917f10dd61ba82b1068537265a686949b8f081c1768b5e9b8b0e7c6e08b5c9b5703d46d54d0d82da34326e1c0e3075e08826e0cb75190536fe37c86de9b7336e467c4dbd892a29da6ddc6290d5936e65a880911b2136de155861b05452e065c085e89b6b056c0b680109b670f3c2414be387462f8a6d8c099194136be02e825698df0f446374dad87120df41954dab81e600426d4c1570021369e177862e8d5b1ab43c94da586560cb46d1c033047d3686296868a9b3f0bb40084d778a9e) (q (ReplayFast.packedGroup 6 0x10040148085077a14e42a384170dba27a66728b7a91530ef420085490a72350408f8119090a2e8420bc8a9082e27a420189f0882f105c20289e69153275c4ec840b13b51dc61c6837f047609042c682a8883b3004623813c877b0ef44c084010ee21074535838d06fe2e246038ba08c0f30143034771877a3a3c200877113ba164c36e8ba11672269c6a38d431a56280c454857d190a281a6a3ce8f137534ae2a485391a86366c24248a98ee23a3c1de89dd0b262ce44d3840116f62e8436e88a9190a34ac5034c85863e3212695c5470c62314418e8c8584c62732454c7711d1e0ef44ee859308023c9c2da8a051a8e280c2e785410a721a3c2a4838f0c5a28245bd84b50b2e1b7417b84cb140e1e1631487818c7a1a843c04771877a10042138429115209bc1338771172e267a3b8c3e50d1e15241c785410a7200dc5c485930dba3c9c5d08b7b050a2ce431682f70b6a118c25a8f3d133a26bc4d58bb7186226b43b886290f0927be30e89b291530ef41f284011152276c33c8f2291531b745bd864913dd10761de8e8f0802246448886dd16f610742bb8649123d10761de89110b262ce44858f270b6a24742a085390d1e15241c7862d1242165c20080371d1e246445489151a8e107448d876f0b9e1c1c314891f176e2726132890e915310045bd84b51e4e165c36e82f70846245c265891f0c5218f43c086a10b9e1bc648d8d431219107679385b5123a2e842318b89050a351c618891a877b1a3c1c685490d1a0e3c2a083870a720e2c7a78421077a2ce431685730b6a107402f805b00aa241c1af82d51206242c49088a9123910767a78421077a100420e84190de22454312890c8de30e342a4838b0a8e00a4535823f0de23004623813d002233bc04b8115022e26da378c9f1023e26e2303cc4703de0cb21decf4f0832107421083bd08020e1c1c58607122a3cdc0148055010a30040f78d2b139209944d146078b2216342b48579070e0e2c1998c850076017c0308055120e242c48b891b123e240c2cf8607123a173c15a86f1124219d41aa8f3a8de318a419f856704971bc41254f4f93123a3e2c48e8e8c0f184c3034f3b8d1a16e479d4d2b970634ac1fe482588b20fea405c8250bce202a7a6c01902a12ce6347868d16713d2e2ef87169dcb2dec2668ee4995700cc6554f49880e1e4a7a3c5790842308a4f7c5750aee28344fb8d4713dd3cae3478f2a8c0f1a3c1c683870b6a31ac16586069d1f1a3c3468e8e97bf00bc14c811382262f7a7a2c5790aea186c4ef4f4384ca26a27a0cee516f53cfe23683c89e7b268c4cf89a11a8e26a279dc4f90ccd3cde79b89db083227c279cc9cb0822271a79bc41d0846276279ac4fb17cd3cce799840d0832275a799c9e7080e2762798cf31080e10444ed4f3193d210744eb4f2f8a4613fa796c9c7009a2672795c5b50c0d2f960f08be49e5316cc3034f278d1e1a342c985729e4b15f425c846707893c8e2bc857713c53c860248c5694a3014c5284f1f89ce169c32d4f1d8806119c2bf83eb00020f2278dc5cf051217a254cca1704da099c54c4c49804e312278cc6db169a1c2c0bfc17f1905052e0a58d6316fe3c5226fc051004e137a708c0c30905366e14c8b88979f0734274851a95670a646cd4a9d8b522f3a50ece11153a2acc12f8a1c9e2f358c4264f158a1a156a789c6db1ac53c4608f80829e1f04fc26d4f0d8a8a14dc26a4f0b8a9e13520bbc00d02ed15665bf85589e13062c1d58b1e99a30bac1b58cd08e6733c431d87329e0f0e5c5ae4f0580b22eaa594c3b11ab12c9e5948421082a2c9a736c78b0cb534062a88d009b9b04647364d3582b23732259c3a31a690bd617a84b296170124585477b80ae1dea198c3a31b6a367c1984f039e06239428b881a9e07146428a88209e030eb44534bb39766156a6c1c64907ae360c26c4b3394fa2ccc58e4eff873a1a4a77ec39b041d3bee5dd883a9df30be44384def86e237ba77bc00b000a035a634c15718d13bd62668dd69dcb132c1964ec781c63b1a76fcb7517752d1e66a8ca107122d1a6c7cbbb0f951b96372855c967316f42b94b2b9116384c44c4b2188fa2c823f2cedf0f6e144c3f24b29965210245954b239b1e3412521cb2f148209bc5914a3f967229147728a4a947b290c51e8407147d3bce2a2853709b13bc61cd8b5c9ddf355c2ae4eed87020de41954eeb8a52115a774c52d08ad28c65188b1713762434133899a9dcf38f40684edf8a323b7a6c0c38905d63672561c00905da057c71c4a9b8746360250dca1b158609b454d4791895a1e426bdc06903b92ac650d8ac304ce2ac259dc2051af52ce659c8b3b08122cf2772c407148d2ce620a842116713b8e5bd84829dc306042824edf8a221efa634c4b118d13b6e5bd832e8b0b16142c4832a87bb3b6c1ee4edd9dba208428988f29dbb145c28688229db70e8c0b6803104253b665838b1d04be290276bc67b06613b561d18d9f1b6a0cb2769c181163d3b464328d2910693b3e05f80108f230bb43c84c6985da31a26d4c38906fa397a6cacb8909b936365c484d7064e13526c1c15f0021341e24788e0966f0e846ca4b35966a2cda592c02d1b512c862c58d8c94b3009c6d480849427009c1984a119426284452c8103144528460828107142129ae02a8a518052020a372c6e5043d) (ReplayFast.packedGroup 6 0xcec0f48f230a16151c29c84d50a3625e4132897e8a37167401481e9008e146c2d38963023e0fb40de89488b4f00a402881e5161a126c042451b92ce2c3408f89b280030cec0f4850b0a8e14e426a85a7000212e425e896712a61dc40f28caa8003169c2a083e503d2142c2a384ff0a721354014861f008e1a9c48484e711f600044b3849b1619000627380470a361cf439d8711178e1e640008c188a3715041f2850b0a8e13fc38f851a921325cc586811f1385146e014804711f624e428d471f80a218944b145a783d23c8c2ce8047181a295219dc1e91e46167428585470a72135402380530b4e242452a871f0e5e245425c84bd13ca254c3148f1f066a0cec6ff89c50ad2332a48ac4e90a820f94285854709fe00a40238b13127223ea484c54107ca07a428585470a72135479185a709fe014c0148047071a0e1c484891512e6259c27384b911f6248c49cc1c3093601fa491c4e7175e1aa248ac053161a0d2c08b811f14323622484c1e90a163c8c2d3861f0d1519be7918029008e0dfc1c58d051856173c3b2876d0cde07841968241047615a41428299055a17a4491846d127919be1c3838b06b224e415f8d888b4f16740f480470b762e542d38a5512c62aac156896f185624e22d3c59d008e3032267c9ef13bd10760e78b1283d3011c0f4841d1212133c4e58a0104de099448b89a5137216ec30e8aab055a27ec4fe8b231285133e484841d03d219bc4ea826f04ca24844d7844914a2047c4be441d83d2264c33a81e90ce228021f6c029063a07ac73d817a83d3187c1f2895503d20fb44fc894108a90fb6343895483d3255420e89810d02169c30f804712c224540f483ed0af2133c25a8cab12d6247c4f38763178e276a4f3c0470b81276e2d38cd892d715e42d384bf0b821d8c5e38cd91209133e1f685790c3e25840f489150d02169c02385390a8e133c66584dd12d6268e48f890503321e4a4b5cc230a5e34cc38744cf808e15a42c684cf12d2247c13389ac92d315e431485c10eca1c447a383c51e96246a1f6c61f12c207a448a86810b4e011c29c8547140e24642c0862912d21c3c5e383ed09c214bc26e8ccb0b1a280c35085cf0c1e28124b4c581008e1e4c6118959096a32aa4b0c989008e169c2bc85c10ec62f1c6018960883b169c30f804713f2276c2bc841d12d63034601441d93b6187c4fc89551282245c00c8579008e10744dc83c90c3a184c38889fb13fa255e3b28d04883b15242a085390a8e099c4d289b9099e18742b489fb16e210724aac9871212255430f85790b4e011c2e08763178e300c4ab86251c31255e48a896092ab18944d947718ee2267a4a0c02913b615e42d380470a72151c5dc84d513fe17043b287630e222f1c7a48c0312ae25ac18e8be48ec3251c4ef80490ec124be48d861d1219245601484491801244e4e7826f1235242630f89888b8f047c043441d88da24ba08dc38d06fe046a1dec5c70ae5011e20e89130dba10045bd8047077a21b460d89831212104c4c34913808e0ef44c1890908122602454c5490a72120446f847e90db0dfc29c838b0a8e192469f84d8883b26241de80471306105448444179226245420a89e6808f0ef4200838d06fe00a402384171d1a08ec36e82410b1a10744f58f331e6221b4043811b8236047c154486d80a626840f78265138d107620b86dd00523a3420e8981080e26ea20ec3bd082e1b740148e8d083a011c029811f10da101c4c4486d880227744cf8f31182a1dc613289c4882f0e1c023804f0a8201441168053077a10041c6838b0a8e1dc4454895513e2105c20e86730c1a0d7c28482d5188e100c4a089a312d221b44fa4c47871a0e1c16a8541045a267c49e896710da27824f8cd2b17411076799841c92ab1dc41de89550b12164c79989ea92ab0ef44548d410ee200a420085490a7208fc14c84851742105c799868313d522a61de89b5077a1dc44548f330d1e1a3420e893f8b1224b62e1857291531dc4200837f07162e245d08b7b1152021c0b5893f136e102c4dc81ef125924fe1de89b491530e341bf8c068ee30ef4200838d06fe1dc4043811b023e260c454840713022e241e382a891530ef4023804f00a601443b88401010e047c4b1897912760e1c1c682cb070e1504116868f0d1a0e2c2a389890b1215cc2d685ab06be1424436898c8ee30ef43b888a913d6188c4da48a9808e0ef402989a104ca271c0f788a88ee3011c02987710822101c49f836104ca0dfc1c589a5133e07b4496493f86fe0e2c45481ef03da2714496cc05065922a61de84010a72151c7988f3916f62ee469b47718ee2188c4c44771808e0e1c027854100a208b402983bd071a0e2c2a382cb0ee226242d685ab06be14244df893b133621b44b147718d1e1a342b985891375181e4f5841d93ba100c4f94047880200a40418085071a15241bf838b008e10743b889f10c0e1b723b8c549071a10040148083008e10740078085077a0dfc1c58417188e07bc3b88cef196a08ea3b8c02908020ef42a4838d0106011c20e8097022a26dc4c084031305107669d8117012d011e0148401010a070c04183bd071a0dfc1c3838b0a8e0044096841d115227c469d81170ee20bdc52c813d03ca067472f8a1905523ac41e389b9190a2684496893f13ae255402384bb02a5321620289b293e3)))) (q (q (ReplayFast.packedGroup 6 0x167c13289c113620fb455089b889e707bc04243ed8d4e3c921e2c611131905e606a851b008e1a3c3468919123a24442ba85b508ce15cc2c8891f02f224041f686d10eca1d8c38887891e4a1e4c1e28917120a35cc2b284f31216243414c8bef063a2722279c5b51706018419a83ff09c213e432d892087db24642cf859b12162484030877f184a38620bcc5750f1a1c443b285c10b3e242c030877f1219035628d804701aa24644888599121a05e448086a70f1905e628d891108ce17ec24588a9008e0e341c38b7117be15a42c88903123e13cc47a89170a460ffc030890b02270b5445a40d58bf215a46268981008e146c2fc85910cde044c2cc84370b4e011c28d868109e6151c29c84d508ce15d4014848b11520e2c3b6871118621e343868285126e257c11d83ed023205e464880d489e713cc79246818a36119c2cc8575008e27fc34083c50d4f1c442d346818b3215d42e780471a0a35cc3b2466f8bf6177472145f9822600a428d85fb0bba122c11f85f90532189a2fcc029047e0a142ba851b008e17e4495846b0c2734143b38c308bf300a411f82850b3215d428d804708ce30c43b685a78eca1b42089c0290a36173c02389dd0afe119c4dd85a7047e2dc414281131265169e02a85690b2231cc503851b13ba119c24588a90a72151c4fc84d5097223aa2b1c9c70b62098c4d0456180a2311228dc9850c4a25f21f5c68d0b2232bc1f544f38e22255a267c5bf1c3111b6000898288ab10d408f8a6a87d71a0423643558af21e4c35687110ac61d5a089cb81067500061aa868f0d1a044c00085890b5615ca000c1130c2226ec089861107d6133c023859d0af20004279893a80030b24493899b005e00041f2826704ca24344d8804f0222115475944f3981a3c821f5c113099e011c30883eb1375129602481050ac10fae2ce8a668227044c4c642ad8222386a089c51b0226133c46f8001115213dc15683e788d2249a156c4cf000222a427b89bb0af20f9402388f5089e114c1f383c90e220ab21f3c4f711be007c49342ad8052168c023871b0e5a0fac249803b02021d72089c001099e146c2d180470c4e044c2b48b71055a280c5338934855b133c00088a907ca011c2bf846711ea113c229850b00520f9c11f871b050a1db461841138b46133c00088a907ca011c347868d022615fc23385cf11ea113c22985730a16164415683e70e361c743b687110e5217a41e483c509260a140108d730202257c49b80d303da3aca1f3c5cf0afe168c78e83eb07ce1c3c02587750d42180432884a5076213ca156c5cf0afe168c19d870f178e1dd435083e70c0219445944113899e000445483e5008e280c089893508d21e3447a870f08a62f1c7908bd1128e0ab44d441138b4600044548047005e0a6408987608a371a3c346893e899f133c4ee851b0c2a277a28dc4cf13ba162400089d91152011c347868d077a11ac28d43bd877a23d228dc9b316e224aa267c0011152011c2ce84cf127a3c843908769136613dc36889de89ef1a3c2c6829b0bf1133e4d98541099e271413782651222267c0278115057e3acc6c48b5501f5133e2ce85bf00020f9402384cf1222010c62b87210ed23d142e044cf8052013c08a874308ab020c0f7844e87db0a6408c8bf282f30dfc29c831d03d60fb40bc811904310d5600089848677007c79f41e98eca1d8c3888bc71e3906f6233846912b6237c492400183d2142c30f83e5008e1a340008455037a277448c8043067616446578b0312b219345ce81d309760c7c0fb86a9139a28241318b95134d0cee30f81bd13ba000448c81e9008e281c25c8c1f0e1e1c545e386ed18522f3c504896d172a269c1318671139906f62ce800103d2011c0de891104ce267c4d986130c3a27844ef8d050ec62f1c6148a5513ca2e544b341bd837a167430f81e90a160f9400084550d1a0cec1aa8591195e11b618f8b030c990d5630f81e90002142c1f284550b3a06f419d8579008e0d542c6861d1996268c6a689c086ab07a4285861f00020f9422a859d037a0cec0238625138212e46a6867112d2248219dce19121e1874489833b1a9a274a19dc50b008e152429c8591195e2dc45818951090e0cec49441bd8b3a187c0f4850b07ca000422a80470a9214e41b0826f04ca3864488890b125e18740de8591195e2dc45818905090e240419dc4bb08da23da0dec91106c2142c48f84b9083a241c07ecb950d15000630f8047005200042c88caf177208fc4c480fd0af206f44a88265129a253c30e8aab0532256c4ae89251a0a007c27b40fd808e187c0f48029000216445dc89890b3a08fc4e284cf04ca17744cf89b302362aac54f89e11a0a1d8c5e38a551856259c07e893c837b011c30f81e9131215e42ce81bc8003187c4c481e90a16151c29c84d50052011c2ce8f230002278c19d8a5512e20d54586811f13810d5600081e9008e167428585470a72135479189e3067629544b8802913a609944d689c1172a187408f8aab141a2a7c3378a0e8677011c38d87210e221da4100895f0676274c13289ad138218745558a0d1a0a283a19dcccb063a0fb42c6811b197d000619d80010a3619c40f480470b3a295439087690a8e0f942a0850b03021404346838707160d5433385b30b4e09944e889b11a0a18744e745a7933a267c25c841c8a37) (q (ReplayFast.packedGroup 6 0x275461486a90e4212d43b48cad04ce11dc4ce8913179634144e8411381aa000436e831f1e4e16ec133899c81ef000436e80d50c9202c400086dd01aa0c7c4e58b7b087e10f448b826f13f1035600080b101aa164c66585390a8e13645bd849519590356312800101aa10f421f8e1881ab00045c48d45071a0dfc2c98c810c4a0aa2058c0010dba0dfc1c58687016210ec77240b181aa022405889f281ab1a1c00086dd06fe0e2c2208c1b1e8102c6044867913ee16fc34380010dba164c1bf838b0c620cb42668cad179234ac70c408980021b745c4803706fe0e2c245808901ee02c42218c05099a2e844f8832d03de0214043804f018a049a058c0d501620004793835d078a16ec1de8d4302250f161ae80f701aa16fc2368000877b26a413289ce86bb03dc04480010b2614e42a38bb9078906f61b68ba481ef03542df848b00022e242c9868f0d1a2dec6568d2b01ee2f2c6de4179936a270c27389b881ef122c0008cad1a562dec06a85bf171236f40008cad0b2602245e480b1171203dc2fa89fa81ef00042c980890a0e3c9c2d9848b195a34ac06a80b10b2e2e2402380f71772044e4d88265133503de07b85f5141903de2bb85c10bea1d8c4f689a915fa2f1c0268c1881ab022400080d5088a2622044c0b1000203dc04481131d1e351c6a18a028227044c0004089800203dc0588089022727b46a189b48113044c245800102f227c4695842d011232b20bcc0010dba05e42c98b390b7e0d720bcc00101621bc2089c11301ee05e46a389b482f3133c089c0f7016200042c98d4313da273c7478b391e86280a07bc0b100023c9c07b8d431236044c4e7891304c6280c2d889a8822700042458d2b195a27c4293808881ef0f9424580011e4e164c347868d01ee16c45e5811308ae00045c4848b14ee2e82089c0011e4e03dc2d886871c3103de05880011e4e011c07b890d022626f44dd899b11be16ac49389bf0f4e385c5e88ca50e3a253c39481d3092626e423184411741044e0588109137a237c49340f78b7e00040de86dc81630ef4089890d00022e242ee838d06fe0ef415484fb136a0004793851b0b6616dc5c485dd071a0dfc1de82a909f613dc36e8037008e14e42a380f702f203140588ba1195a110c0398d8282f30f9c586817887cf0e1c2a0838b0a8e08b4284835f07ce110c1c3838b06be26e44cd89c3116e258a28dc5dd077a13dc72140f780021b7401b838b0a8e03da27dc001171210c453580c5174103de0278111012203dc03f8ba318fa13e6592813c89ef00045c485dd071a0dfc1de82a902261b74486844514a62dec062808702d621b21f3c8f911ae384c43f43bd8226122c0008593008e1a3c34689f11b3634ac1f38445120211ac1de43e78002122c6958cad1b3627c436e838d0a9214e42a383e709ee149c22b811500e6025c6c144f787ce000436e848b1a5632b44f8803706fe0e2c293808908ae3abc54f817888db2e9436e43e78002122c6958cad13e21b742c9868f0a920e3c2a085390c5a10b41f341138bba122c0008f270dba164c3478549071e150429c8063022611b44f88d2b0b8a32b422b80890c5a2e92236c0011e4e170c000848b1e4e1b7431385b706b90fae6658c5087cf2e94044c0010b2600dc29c854701110f1666584d886bb018c0dec38d071e0e1c5188e188227000479381130b6e0354220868702f325fc4bc82651311044e00080d5085a1104031848b022634ac69c8cac8227000406a848b0882177431340d58002122c4f8897c8003146c245800100c611b474780d50b7a01845cb83ff0a46116206ac00108da3a3c06a89bb04ce25e206ac0d508da3a3c00080630a36122c454804702f227744d380190afe119c1e4870f04c627341f58a070c22281408985a50379044e4a289a7071a0e1c0898a04837b27742bf848b00b606f450285cf0d4218a450485b90cea20920dec2c31e5505e6000817904ce267a0bcc51b01aa00040238f4d0e221d9413386d10b3218444d540d588da3a3c000835d1406035413389a881ab0d742368179141601843bf80d482f30d742368e8f0a36122c2fd862706ba277c28d846d1d1e280c2cc8001078a26a459c8591141a35344fd8061170616f45d6817908d224d40178047053208ec1ff82f709f613e4644831d03790f161ae846d1d1e280c133800086bb05e428d848b1152237c27b83e70a36122c45485a682f3146c24588a90bf211b4747851b091622a40bc80010032018c2368e8f0a36122c1ae84590af22f0c38887650002146c24588a9008e035413784f7139e19d457e859b0b810d762368e8f0002146c24588a901aa13dc5018267172e26a206ac46d1d1e00044dd89bd04ce163459c899a8003146c24588a90002011c347868d01aa162474789d70c2a27b423383bc81ab11b406a835d078a19bc4c541bd86aa06f2337c51b091622a4347868d0b1a13dc2b985b5137d0f1628d848b11520f142fcc9df0b4f13dc4d943c5808e166428d85790b821d94388878d091622a44c588df09ee249a1aec0d50a36122c4548179940613dc4dd40d581aa05e44c4898100520e1c1c583c51706169c02a843706ba021460081ef06b1169e1e28055167216445c185bd07fe31d42a0854718a61d7a1e2c51b0052177424580470d1e1a341e286270b6a15cc2c8899b00aa) (ReplayFast.packedGroup 6 0x132e26c8d3109a9131e36d8b4d1ac62d8c349429f8696362214ac295053e0e4203ac07b00ea004223ac6650356389a1e5c59d0af2101c2e0401f803e0f2a016c091005a2d4a239cb5108df0de410c44278ade0db417585710ad20d5a1fcc05b07f1107e31584c70c99105e5758a71020e28ba1f5c7a90f5e1b6c375822102a7358c0a98ca087a70f4c064848087bf1284278438b87160dfc00083290c990c7e0ce81a70d4d0b062db82c1068e09520f2c2db059d04b61f5854517422dec36e812d03ca2d5c0b5831f18a107962c983df083e2b6c0968a21082e2e8423a8a5708de2b6408484250f6e07940958123185e2ad220bc1d303ae2a0c6658ac887bf04b45d0846f08ea152c01b859307be332c2c3854b0002304456643df96f62e842a286dd0c923142096cba108be1184237847308ea15145bd84b50dba0bdc01b8593082e0f7c042801114b2070c096879118d231445f3864314ae2b7c0448add150615cc00d85970d9e1b421efc05307be015455a826515b9105e2a580011a9e31540f28ab487d72e84230846f08ea118c5bd8b89050a1b7426683eb18ca1e445d1803b00aa013c56c8a5715062a2c534801b025e023408280ad0d3e1afa1f5cb7b099a132c5d0845f08c211bc23984750a96151423184b517120a1436e82f7006e164c00084170b0e2fdc6088f351b4e1e442b98ba30b2e16d401d805b024628442138a27145228b45178a2b0aea18a41f54427884e099c57c8af715ea29bc5428a5b151a15f4618808d003604bc34f876a884f2ae455b84270fc1161e0008ad914ae288456e826f0212099c2138abf15922ad464c805902461f8220bcb7b09962e8422f84730a8a12d436e82f70b26107c3398adf15c62b946d3857d0c5215cc2cb85ab15c20fae2e7878083cb09145d0846f08ea151401b8b7b0dba164c0f2841707d6107c5108263159232945db8c50883f2e8422f86dd0b2616bc2b98e2907ed105e2a78417007601441ef8055009e2b6452b8a8b15ba29a455f8105066e023430686ef15c1105e672808483cb091423085450b7e09941f583df010a00443c88c6903ca2f9c56443eb959a2edc1f543df80aa2b245dc83ea822f045c6e743018066304a0ddc05d04460d440dd417982f20f7c372826b12fd0bf616b808282f32624310898902f21a0c1ef82fd0cee14e42a384170b0e13544dc89c1060224344d984b9083e231220bc68d0d1e24b217ec00106fe0e2c17e417993120f7c000837f071605e417ec677065505e61ef898902f21a0c028867706fe14e42a382fd0b0e00ac52983e109b207840408b310f3d0bf6028867705fa151c29c84d51302263c4c384b9118a10145cf898282f31a0c336817885fb1a0c17b867705fa009c1bf85390a8e19b40bc805103c204d43cf808102f62cc452984d4860300044d8899505fe27020bcc5470a82140c62c861f02f226d217ec00105fa265c4cc830112950bf617e82ff060625421efc97d0c4a105c1ef800112f209844bb4549822a1a9220bc6851311103e08c8c1487bf1a1447183df172e3ccc30343df8b161bb45cb86f1081e37340158a6305b60f7a207c41713e6246420789ea87bf152429c848502460f7c029856904ad1bc62a48541070e14e461382bf00b2121412b82530ad20d2c1ef8229000e03fa376cb970dd9162e2c58b390c361bb64dd89b7081a26d2372c00112ed05e62a3854109fe26e40bc89b7081623e2356c38906fa0ca2354c08d18851a9e0598ece8d0302ec3c7466f9892004405781748c7b16342ea462d86d63222309c3b703460dac64f45f984f216ca2dec0f11a3516e613c82d705a116ce1dc8cc28b5b155421e45a795762bfc15a8a708b4b0304151459b8766356a2c8ce95173115de3588694871b0e342bb414d89420534399457f8ab22de221ec0f1087915de00082a48acb156473f418d8a26063458f456385b604a228dc53309b914261db81a3193d141e324852b1ae913ee243861d090113de2a980c3043513a62a98cfe8813102451344cf8e962d3467844bf891e1572249c3b91a2d11de2998b4288db14945fd444187561b920ccc19901ed10f61dc8b50885b3b7c694442b85b231c21f3c39f0db62d346fc8ca0879b18c409f8dc4878f02646ee8d2c878b15146eb43bd897e0f321a4c78d083206621a3c349068d0d763b2876d0f0617a42b2863c86770b6c5d5420980a61dda08dc4bf0f260c045c24113964e28f207bc57f067502260448aed15ce103456d40d581aa2a2c2758ae481ab13a42738a8e816314ac26d408981122ba42088ad88113108c2058adc808f173c3a94043806e00041048c10800302244c2804300021b7406a84770c9232b2021c0b101ee010c00086dd01aa0c7c5c482850b26011c347868d0c9232b4231891304de09942ba890b1796184c48e40b180021b740588b890a72151c21f83c7023627a404340f7800203dc5bd843d131103de00086dd0c920352021c0f700021b7406a831f195e3c9c02389510226243c02181d3139a3a3c2d685b1087a158c4ea8f2d16f612d4354411381ee000436e80d5063e3c9c2cb8b89006e011c21f83c70236021c535808316f6070c4e38051096a2c4c4b2404380021b7406a831f0086271c215864916f5010e06a8caf00021b7418f8951121e03dc0e98593008e1a3c34680430226))) (q (ReplayFast.packedGroup 6 0x2bec5638083002a2b3c01b826f04d609945178aaf157600ac60287890b262dec11f824100a60a5c17e8cd11b1100de00a8acf0106004c57d84430ee9006e2ce835d15c900560418ac700262bec54389911326045c55d8411145e108c00a8aaf006e164c64b87710de22dc411f8ae500b2017452e8291082a29c454782c10206071400d4423822e2aec0418411145e004c1368afa882300ac22181ef18c5045e0098afb16d200dc5638593047e020c0098afb04ce28bc22182dd1829020e0098afb1322020c517811715ca1044557877104ce2aea208c01315f6020c1368a2e86bb167c2cc8abb15fe01843bf4117810628bc0098afb022e0b0e1378ace822f004c57d859d150e2bcc0418a2f08522b1c4c8826d155e00dc5db8b01097a2c641338a8f15760174378408395e6020c55782c315ca004c57d859d022e15ec1358acf181a004c57d859d00562b1c52a8a8f18c22c3421f811506772bac2068a708587020c557801315f610c413081d3972e2aea08bc02b158e004c57d84010822108c5728aeb00aa3c42041caf3158e004c57d80830822108c572845515d5020e5798ac701062b9422a8431022d020e5638d4115fa164c5b88a5d03a600ac12082f7047e0a140098afb0aea2a1c2ce808315d60b0c5678bb9160212f41ae86d4858716742ba85c10eca1d8c3b68bc71862103457f8a710592099455d4117958e3504015859304822dc45bd8ba10a9e12143248ef28107004c57d859d0b262b1c5b88a5d00562a1c21f811f022e020c538805116162a3a0e9c46308d62e8421f8aea80832e5c5724013958e1a0c009401b991e2bfa009c04114e22a1c5798013145e353c01584450c1a2b9457f80490b46011c654811f14ba020c00d808d00a22a3c06a812f1545011e5388d4f15ca11143068aff15d6102c615871d0ef2011c52e81050d521f842d380530675011e57f8c2d1b9a2bf42d3804680272bcc0208a87002a074c009862314e2018c5758417084a21b4111c03d00de1ae45e38bd1191e2aec60b8afe80272a1c57981d3002a0104538803d00c6088c547805f00ba2b9455d84130026105c6468bd0802732a43058a5d00262bfa111ca8715e6074c00a804100c606040f98af300ae2abc07f812d84be2aea07fca71007a018c030862315ca035420b84130d79015e002806315e629c45598a5d0206015c28280d50f7e188c0914057956633dc1f2842f192a188c5bd812d174d010654380ff00ae013c02d8059151e28bc5728abb038a005443f8aaf158e1a0c57987990826010438c8a9c81ff03fc084c68315e503fe4c98991116e2abc3c38ae50ec22aec01b8a87118a28bc00a81d308262b1c67b8ab318963a3457e8a5d050a0a5c14880410d761ae43608bc7153a03543118aeb02121e9c2358aff015a0b0c04580ff04463b2a020cab314ba01040378109115123164128ac6916f21fc55d88b5985e2b1a30bc61715f922a63118aea90ff2b1c412825f145d21b63c38ae4904b013c08a8a908cfb19f4580477584de28ba0f4caab15fe1664567826b155e350457e8775088610dc2248ad715ca2bac0f483ca8eeb09ac5578d4115fa10045558aff097610fc6cd8b891a0a2bac52e82850eca11ac3b6876689772bcc2df840115ae1dd4572844f0b3a047c3cf8abb15562bfc25d8acf04d62abc6a08afd1a0a1d943b18711178e1c3452a8a870ac22a3a25dcaab15fe167425d8027150e1c343878bc714aa30ac5478a71057e0a7a25dca9f161a070c0f58a8f162612ec543479f8b3a09841328aaf159e00a46a08bb9161a2bf45808a8f09722954589871b03921c4454380f7063a297414c8aa88eeb100421a8aeb0eea2aec2cf826104ca2abc5678d4117722bf41f68b008eeb01542bc8aab175a2bfc15785990692170452e87650ec61d1438887750e1a180454385cf03d62bf456788df04d62aba3ccc05700b603523c7c2d916d511be11382250a6611ba3c6c009000a06fa3c4c02918c519d633a8b788f071b742414587876a0dec17882f319de161a3bbc4991c211cb61b6872c8d1f153c347438b8d1a0e2a1efc50d07bd0a56000829487a7154c1e9477180023042180c00106010ef601083bc8ecf15d461847618002329a3afc00119351b4616e86d08c9b0dbc3264561804e1582007c555001d0036004800c8ebb1134633440d881a3c823abc00118a916262c48e8a871b0dfc1c647538bde35fa39ec39f1d050d5e1da8356828f00840a3473b872e3a02396c3b51c8d1ca61c08d808e3f0004649471586da37d2378c00119311bbe2958ce487bb33141ee46ed80022c5a317c2f30c5d1b9613c8d7c8a0f37bc5c485068da303146f545a5874a1692367cb691575028e1cb80a28d7f0dbc74346758db61d2c2cb461d8a22156a155c2ab0c3a0a8a335c6750cd60cba184c2e106111a967358e4f19f51a7e28b855a8d1f12546c346739532285c55c825f154d087653a821d162119360d58c3e8c8713fc280864f03022f622eac2d10baa0b2a086c10d0d92157231ecdab05a118ae2838ba11bdd181e175836b065916de28885af8922157a2d5c3b901e20892281c6c90219003e25881af0a050036007800d1da9165e289855a851b028414684c48b171ac4678458784f216e416b82cb16d618f4151457186e207d22a5c6db169a3a0a278c13f1e25) (q (ReplayFast.packedGroup 6 0xde53884a515d5008e00b81d2803f0bc467e4017802a2bec0098ad70b3e005c557802904ca2b3c5638bb91a822c0457e801f15ca015422a808515d607bc1f68af2803f004c56b8017155e005457d8ac71a822bf400f8a5d01ee1c3c5e3802904ca2b3c6308a8f0b3e29545798c1518da047c19d401f802e2abc00a8afb04ca2b3c563801315ae007c207811915ca1e7c579401f94d604645634017802a098457d4015802a2aec00b8aaf0d0a09745674017803e2bcc344801680431d4457f4017802e28bc00f8af319162a3c01b8a87025e004c56b802100462b3c0e3811b0cf900de00b8a2f003e2bcc6458a8f089a008c00a8abb194a2b3c1ad83371199007e00b8a2f15262b9465d8023002a2aec0098ad70a1600f45438ca5195e00dc58084e10a0a160425c8a9d00a204d42b0871b19de1c4400f403d8cee008c0098ad7007a2b3c580858103aa138401f403d802e28bc5498ae50046005455d801315ae2ee401e401f803e297201fc017145e005455d8a9315ca008c0098ad7006e2a1c33b803d960229cc3c94037959e005455d8017145e2a4c57285a9197616241d0802300262b5c4c98caf160212e420e8a8f1a962df463f8b3a8047005c517801315ae10043418af3080a313c5724017808e03fc00ac041158e0054543801315ae005c5178aeb083600fc01b8acf04d22abc0118021185e2acc5388a5d007a0234234806f0d761b040a380aa807f22d420b4037802e28bc60e8a8f007e004c56b841b00460054543802100de1aec3888793006d008e00b8a2f002a2a1c0e881c5159e3074547401780262b5c00a8a87004226443ab8aaf002e297445a8a71011a01045758469020a2b1c5558aff004602b41448616804711a42c186c30ee63c6c30b401780262b5c4c88757155e160c0298bab0b6237fc1da8335002a2a1c0128023002e30bc16482c50222333c54a8a6300fe2b94200844d033a2bcc547804b0091008e2258d3a802f29c4012805315d6005c0118c4115c9008e547804500262b5c4c88757155e160c2d88dff066a014c00a8a8707ca100c0248af3089a13cc0118084809303543694023802a2a1c0fa80230cf9005e012801315ae26443ab8aaf0b0616c46ff8053002a2a1c65b8ae5080601240f38af3002e0802024c745158d008e0098ad708061e4c00bc70f178e2b1c6158aab15fd00562d880131322264c00a84e10046005c517875d00a637fc0138c5915e62eac1da80d5026a07842b08b7d069e00443bd8b5104fe14f4299853f0722025c108866f0f362f0200bc02315d6004c56b899100c6006420d8017151e00fc0248aaf194a0c046578acf00b22c040e584170b0201bc35d87110792119c2348afd11be2972024c269008f1a145674017983a2b3c2d880171b5d008e00a85b1008e28bc02484470866008c57940498212011c517801509c20ff42d8802381aa30740118dae808f0054270875d0896316457984df01a900de33f8b00802b1a142d88acf002a28bc01b8a7100822bac20b801700262b5c20d803d00322eb46d78ae5151e072c35e40418c462b1a01bc015145e2b3c00b8f0480472b3c00bc991132609a45578ac70066312c74682bd06262d7a00ac053004e2eac157801509be04d42b084010872004408080ed15ca022c5388049186e0fa200ac05317560abc2d88dff076a26443ab8aaf004e2a3c644835905e2004404580150802112c21c8aeb15ca012c00b88b514e1005e0098ad707d21c6c38e87110d8a008c24780e8802b009c02985b11bfe0bc40088bab13221d5c557875d15e6004c56b8a6301da161c02083e5080a14144638231113d004e4c88013006a005c517805715ca005457d8c1b088a294c57984d3160200dc55d85b10eae34f4104805304ae37fc5578aeb159e021426f862d08ea0bfc20580d5118d00de009801515f6306c5798017145e111402b8ae5048a01342d484df151e035456388250c1a011c2d385c703d60fbc5678723066e092a00ac01500ae2b9401b8aaf01061c843b4857b080216742e04083802e28bc00a843f15d6110c579840100ae2b942ce801314aa10345478a710ac204545634037802600dc6578b00806f0054200805715ca167400b8a2f08862bcc01b8a8f14aa1c843b486d4806f164c00b8a2f002a100402b8ae50b3a004c01a8991132604d402881e11746022c01b8abb00fe08fc1208cb102022f4c189839106a206ec6c48a71055e30e201bc01304ca00dc5674057802e28bc6a78431002a2bea00bc01301062bec00b8aaf194a2b3c4c8803500ae2a3c3af80fe80af004c0418afb18362bcc00b8aaf194a2b3c0eb8063132206040fc826315760c0402c8057158d03fe1318aba802f020c57d801715ca328c0964017802e004c0418afb18362bcc031841304be09a45638abb159e30bc60e8a710c462a3c20b81cd01fe088a041c08300260a5c00a82c308762bcc1338abb02062b942ce84010b26045c6658cad00ba2b3c25a841d151d0b0e14b82671576040c00a85bf00c6004c22b826d099a32b45574297802a004c1e8826d155e332c1614117958e004c01a899104de09b456786f1155d040e4c88771010709b45574015802600545678037155e09b41308a2f04122aea01bc59319950056009803504de09ac1328a2f155e2aec3c4859316f605ac12040138026) (ReplayFast.packedGroup 6 0xbf4327829d1a3234740e9852501b6345c1d38383034a1b841d285550ce237cc0fc8ead0592055403180110122012c29a8ea11b6e140436e8435117e1a6c47487ad091e1b1c0858b3506c6234217ec525053a34640d28e27001e2fec02d85350022024402542c983f207d40138dce827304e416542c3818e004211dc4ad04750b061b68c88857b1adc6e142b99c562dfc25f42a5877209e41d2829d002e06646d58c7d1c5a2d4200bc19b02aa005a14fc5dd1bc105a60b481f4853b0e9475b426f84de30c214dcb6f19e10a663658726852f1aac39342958aba1ce45dd42938a5202aa148c6db168d09de12082770e0d0a263468ba88507196c397872484df1dbc383426984f63902133c3b9040a17d41d0827905b206142158595071a032c6af8dc70c7909960438a24811b0f3c293808c84c70b6437241458c5218dc39287270e5e1aac32d84a30289097e68683a305d60db46768be9001a36d412ecdab1cad095e28c8d7a822f045c3494255873a0ecc2ae8bb50e921d2c3d28b4d1ace3bfc34a86290b4215f42f0875884a72dcc3a5424b85d63352123c2eb161109162f6802e827304e412240478aee011c5d9424580ba06fa120c3b303fe2d2c3d2833d0e0908f613c83b516c22d242ca838d049e17b211dc15d1c95088e1bc8cbc8423153c35383db1629082636c87490f2e32846fc855c820b14a408242018c9239120f7c6610cba15ca0b7c13f020718c4303402d842205bc0eb802d1ada016c08141eb8aaa348c11641e9879e0232064c0b7019200420e5c2171a060dec1bc80bb015e072a056c4950159051e27480c30aa63a940aa8146804b02440f98de7004a004204ac16318d233e434081a900e207ca01fc03f1a3205840aa81c48127155466284a90aa2080c04a8b4f1686135c10a864506f20dfc1eb841f0452024c69140958aaa12a40ae816f03ae0254691801107e6040a0ebc55509521544101822716a211cc6918387187907561d28cd2807f069468b8d19007e0e041bc80ef16863b1434041d3834a14940b1857083a312c40d7815b14c907360ce81a70d01072e69a81c518fa08920e3c1c508dd051e10c8379038a089423981a1028e31f20e2c0ef18ed06ee68d817518ed06de0b282171d4a340c1bd80b71a6a31f400883790a56379c1124199877236ac112417b82ea0edc2a8822516a206b429f868100de05420bac0ef1a2905465c78c34828f14fc037413581de03ac5c784e8825b2e3400883db09ad047e2758d66823b2fec28086610665046e36d8db082330bac0db40ab879e02ac3188d771e1a17741e38bbe822f18c434a85dd1aed042603e81f2820b01f40fb41038aaa335a07fc06706d2077a07bcdab045903a654d8171074639241498328805f09e41bd82f1054a1e3c0178010814712fc5bf80a281a70ea412382b6815b0f3c294854f02ca34040208b15095a12ac2f580b700ea171422c40ab8a9e3714641813f0f42382458a408d8b9a125422c408b99e21e84385869e81070e94060878e80df1a04389809680b3359428b855880af046413f8096809b00440ba817b016a3ae2025c3a50431012614a823e808f17746e840418d1e1514725403f842608541bc8533045100f61d18b30806f188433940238c220b5200dc7a51696006c10f4021999a33c200ecb4b0f4a39bc00dcce91acd00663428ab0802b15445c78b4e8027004413f8bd318f2095a005c01315ae005457d800b0802101c20c842115ca2bac5178ac7172e1154367401788ee08a2005c00b15fa006400b8a2e8033006c55d801515f626444c9826f04da2b1c5678037155d005e0058afd00362aec00b801515f6004c56b805300322abc1358ac7159e12ec21b844903de2b94575874514ba0074252870f14e22f1c15f8c57053e012c54740198016006457e401b802a2bec1338261145e2abc00ccd41158d002e563801700262b5c00a8afb0af2002c55d826704c209945178aaf159e12ec0148bb903de10dc224874316022b945758a7108ce1034252871b14ba1c4414c8bef077a0c74543400b802e004c56b801515f615e400c800b00362abc1368a2f0976014c0f78745089229741a48aea8017005c00c801315ae005457d85791322002c3bf8aff0b321bc4017819914b9006600a8afb159e07a43ba400b802a2bec0098ad71322264c005800500b2014c0308a71145e2b941378acf192e006414c829114ba0b0401080f68033325c11d823f061e15a42b582b904aa0a0c1a3401780262b5c00a8afb0af226444c98017145e0064137826704da2b1c5678abb155e006c0118aeb006e2bf42e087650e22352407b846314ba00bc14c811d01a61bc201bc58d053633dc11e8007000a0c641878c5d057215bc141834704a5008e01b8ae5002a2bec563801b00262b5c00c857906920f2c52e876500461c440a88afc806f005457d826f159e2b1c00d826d155e099c55d801315ae15e44c88993193a0a741a48a5c8047005457d826d11be2aba00dc01500362bea00bc02315ca005c55d801515f6004c56b803d155e09ac5638acf1b9a297401f8af303de31b42e38036807f005c55d801515f600f4557826b159e08245438ac715562bfc0118ae50b3a004c56b870d0e1e2f1c52a8c2b151e1524538403d80462b9400b8abb158e2944014801315ae37343a3811f14ba))))) (q (q (q (ReplayFast.packedGroup 6 0x1592019c39f058500b602182d90066061401684a91c52192428f8d5f069e095a016c7dd0066010c07c8267005a0b642fa838d04f20c4c2158185074238a46af8753059a15cc1c083850b8636f431383fd07c211ec238855d0e961b6c03581b909ea0cb41f6813f1e2d01ae07c804305b200cc0c28e291abe1d4c2b985c31b7a0ff40f785f5085602e413c8b450626118c142806b033e2c14535850480d73c0c03540438fba010c01980cb02d60e84180864906e218ac19d86071b42193c20140cb8fba00cc0218257019600b415580d90c9e0d1a06cc52518d203646f280fb06310d1e4778851115a0e7c1d8869b05871ea478c87ae8557095c01980430a4a238c1eb82c3068e036415543478922157c3a487a50c9e0fa2161c2c311c5095e3ee80f9805a0cec474855d0e961b6c715885080871f74019835101f212a41d086490a3e095c1008c511e161d0419b80fb008503e61a8833b0a3e207c07c849d11c6146457340f980660d44016881f067617341a3851f1a3a03e462f80671562189451142ab81f60aac5364351805a23bc428881f04cb1a7c5bf8d6480d72b9c577860f0c3e2bc457687670eda1d94682806b04c90aae15588788667113c015845686270e845b241b98a4a148c043404382be05e4043831906260bac332836d03720cac2828043187d0c4e25483bb18be0ccc50e831306a219b456643519c52017c2a18ba50b862cda199c6490d0a0cca11bc2370b960f52199c67315620c7438f853b09b103e62aa80f9036a0d4207cc3a100fe386c759802706b503660d285051a160f245fd85f518d2032c06c84951bca1214205831881b312bc2fa8c6901b215a41fa83e1063203e405c8de081b30dc419983fb01b20e046e940cb874208d4065816706b50fee2fa857307f61d4c002860f080d102e05c80f8866f192c19b405f895213fc02f8c08869f17d47858753085615cc23c85c30c4d095e2aa82050a3e19242548e4518a2153c785874102f213241a782568813123c42d40338fba102445f8033005a21441e680a311d1102601688bf11de3a4c42843cd9c8a0f3472644019caa1a6a019c7dd00660ff624888e2806710040168033068f147c254855d0e921d2c36d8b4d068e35bc42885330e790d1e5a686db106a0ae439e854f10ed0bf673f88be8587145447742ab81c622b212bc4611a46022628f83471d5500ce20084a90aaa081428f8d27006604745fd80d90c9e0ee412b82fc8067100428f802d09521554102803307720b645a882c309fe095c24e83fd0cda022212bc54f069e0d1a019c02d0a3e12a42aa820502f2095c2a785f5069e15342308d9106f20e0c1a38eab1a460f6c065840909ae00cc15543478a3e19841a3440987b6032c2414401805a10242488400881315743a58277969a09da08ec1a50aaa0472203c3e11681101624782bc85fb0bf4201425784ae1f3c3ec87b50fb61f0428c848d0afd095e254851f1a4e0bf41fe835d0aba1d243a5874d0f4a1b6c36b869b0c9e3aac0c082571c56358c40e81491179095e42088430fe20d9412b44038aba0d746ab440191ca213474988ba87fb238415c884c87df21bc43d808b10010fb61f683ef080e10221f7cadd084228821f6cad115aa105450f43e986ba1a6a18cc319017200421f2c3a5002201340b0821a87bb0aa4153803317a50f5e23a8b970c9904661b68118805b00b43ee43cb8fbe33c43e743c7878e33221e4c535190d0f1e2c78dca877b1eec3e8808b0fd10d7e175835e875317dc2f7857286330c6400843a788c22e3a1c3c5030abd0cb633c868706590dfe0008e0c86bb0ec4780435b9b6e0e2476b86ac81ef0ee407b43598abe1b24087434f8bae1d4a1a3c4a91cf207bc19bc3d91e150c665e98b6c8613151c797817885fb124468342c98a6e025a161cb9718d62dda13bc319117d074e0d5862c833f06a40cf404d816a0b0a016c1d3005a1b841d282770aa233145eb8d691686013417e851f05920cec73781811cd6036c1d98bb50aba17ec3a487a51ace207c456864f031614144688061161d0bf66e182c996961d2425f88e884ef074c01686e1068e1d245a58dc31cde09dc19d82c884ef0d1c3a487a519f6359c2d08b4b1cde1d2c5a684e104ee22fa164c1d3005a080c164852302f2207c0c588d116c222b2164c81f069e145c4774277873233c43498695104223ac2be86350bbe062c14141d3805a0b24292829d074a085c3708285066e370c73580db061209e40e982770cca0dbc75e82fd002109de19b8e6b01ba370c47483b3091e12fc5da87490e961e945a68d670b4222fc1cc8cf10d261a5446986390c6a177c13b4309914a22bc18488aa866f1b9c5a58b4d0e9212fc048c8eb19e222f2016c09110f20cdc0164351809e089a016c02d117e207c47786e111d20cec28b835106760f7424e8ad3077e238a1a8c523069f2b9c3128ac0869315541dc8b51045206bc6d543378dc200b419b4347897e156c475851710390cde19b833b891e23a219bc55d0e962d3418cccf111dd024604882c910de0e9410b86e110f621dc184ccf10e7212fa180c4a90a9e1bba106c48d0419067e0cf801085ff0fcc22842fd833e05540fa42c99c4a058c6348cf9016a00440d485250ae100b61d285510a3e012c0168b4283a702d404b85370095042e1b283088123) (q (ReplayFast.packedGroup 6 0x144c43783ef0aa22d0c09f80fe805f0b6413c83b7074a080c3c7838d016a09141c882cb01ea00ba009c00f004e23c413885130ab61d2c3a487a505f20ad43a686d70592004c15c884280270edc1b682eb1ba60e841028dd50cbe327c0d681b303021cfc03381d9027e33b41948649071608d40098b3a85930b24051885085930ae442042b58db61f043e98b790f9e0e84125c36d049509c6478818d065a0ae43e3410d8ab61d2c5a683990d26155c3a686d70e9e1bcc03380ff06d2043418182b504e10a3e3d2814a842703c471f85aa82970be442440278296003c16488f10a26156c3a58b4d051e144c2ad87490f4a0e940608cc1042614cc19082dd076e05d45a8822901d62d4c0d6802707ba186409542c991e207760c688788297003c0a5885103ba23c42cb874b0db6044a0eec1dd01e20ee410282790b7223c42cb874b0db62de41a388be83bb077416485970e921d2c5a586db0b363b42164c42d1131077616d834b0b2e1d243a581dd17360b221a5c87d04122d2c5cd8bbd11a90d1e0c283a1068316546af414b82962142196c855106a06361d9818c8297003c0a582610b2e1d243d2832185f22342130c00f11e1052e47885970a261d2c36d8b4d16f234a4130839f110a052c2bb86931652177c2f186510caa1e02130c2dd04c222fa164c6db1a52219416482dd04c30db413042b1875e0632156c38f1bb1024e31480931cd9003e00788e883bb0ab4158408380ce0d9c0ee400f801e08dc0078295005a2252007c0830aaa10f400740838106207a18cc48f0529020e0418319046e157218cc083005a0c4e3a5830d969a0a3e5dd889484a30ed45e6423d84a20b3a041c879051e003c186869f047a23bc18985dd0bce020c44a43139b92234445f8bbd073236fa11ec2db047a23bc00f88950f2e2eea11ec23d11dd0c363a48b4b177a23443a482db061a0db4744430d8e920b6c00f8309917e0b9e04588ee847b0b6c10183a504f2020c11e8d510b49007e1da855116961e9474a86a506fa09fc1268b8f003e086a147c28f05cb22542168850859b2eec41c428f801e0a3c43c42b18e961b6c41a8ddb05910a3e147885104122d2c5de88d0855b1d243a58b4b177a09e44218e9506f22dca147c851173608261cf820881530e742f38d2901521b6436f86970e0a1be4147428d891a123c3f0428587623afa0a2c14505ce1aba141cb971dc1096e2f98d928473192c0b98238846f0cec3ee406b97a601aa024c58d009108ce1428c5e839f0c841bf41c98a820c22074c38901d10536287814c831300b4478416d809e0ab208dc3b5084d042e1cf854a812715f46b94081877218f202cc39b0519003e02c800f008f23a424688e280372eec404400f80b2207c00788e9008e0cec3ee8879115a0ebc0ff852309c2006c47784a91b9222fc1cc80810126042c3cb879d16961e9437f821f1cd633ec6b381890306073c0e480e5056617f42ff870505ca196c3c587170d4618e4119830c821722fc1cc855117761a5434988950bba18c406082dd054e1b7426a4093875e07fc5de818b05c20d9437386e91bc60ddc38182cc81030ebc2ad8f0916522ecc3a585fd0bfe2d34141401b915a0ebc28b808b0d3e3c2458f88bf0e9223440c0836d18762eb400d40478a461734474833b0fba122c2708879115a21441d7839f085a225416e80470a2e23bc1f387a90dce33ec6b3821f177a17f42ff864f039223446b181bd16ea0a0a007c059103e0cec3ee800f02da347429180930215003e02c881f06761f7447485cd0a46155424588ad10a207f41cf842d0762225416e80470a2e23bc2548d2711a2020445f8b7905c20d9436c86e30e0a0dd432187a50f46193c1f9825b0d3a37e400782b119de297a040c2dd0b9a148c71483a101020fc42f682370c4e15cc2fd85d90d3a0aa408d87a8810312a416e855519ae13fc0d781b51d4233bc04041139a52225202cc8ad103e13842ae87490e962d2c5a683b1176a3bbc2fe85ff00b22ef4089828391d222fc1cc86950d26178c31a8282822738a42ae8749169601647378181103e2ef415e83b11dde193c3a588d111d21f741b682eb052a30fc64f889506f20e0c16e8dd319aa21446e480c10b4a38bc5d682a9187617b429185c311c61e24089429787860f0414b405980b221e200fc01f0d010bce5dd888a859320d45bc886e84c30e841304059903e01644748295112a00b4761816d0591016640f88ad10a20ec45da8eef0aba01642fe85ff0e961b6c5a68b79190634b42be878483af15442aa81d7017611ca085c8ef11a2042c45f42c991de22fc28b802082db15540e8816d017602bc0e28d23044d05b62aa81d102da071c69181c505910b36158834082db0e8c0b68212814b23a4052889485932d441c182c908e50b0e1cc8bf4855719c43438504848b09e412242918f76022c3e84261969a098212bc25715610a165d6834d06961412130ccdb0521041e53e810714810916126824512f60e42122c2f3049e091212bceb3178906e62998c0e836328dc5d6845682ff0e2409e8bd281030aa4313827d1e510146254817f00a202020bfc02b004e135a028c05100aa335a07dc48f1191007e0d8801e81f32c1c58e8261165d03660d481f681971b9c5a586db169a1d240bf40b99026038c402406b8022013404b40438a2a) (ReplayFast.packedGroup 6 0x3364568dc91a1a154c1d188ef019a31a41b88525012a058c14e821b0a2a02dc0cf81f700ea238a066cdc911de207c28b829d019a0ebc0ff855b163e1d243a5881f112a1e945a6869d1e12060c139839d1dfe17fc2fe87050c6e18cc017429d9d8e1f7214bc3f503110a2e0138878819b030c1d184f7093217d460382dd04b60fd4153827d019a148c2e6832703de1a2a123cedb0905087e3cb87a116961ad410f82e91ac509163188233852e1302113c5251a160f24713848507e20ea20e6c2eb0746058c67c81cd06a107662bb855b0e921d2c12086db050e32820bfc319076607fc28684a10aee3564684872b0bca1784328865501ba0a620aec5cd07090256292809482a301141228b5c812717840494027804e22b209ac151026a05741128e05024505162918332804f009c45f41179b3e38e2088c8510db6359447740598b9631ba020cca11a5a026414f4027804e016402040a58a1a23ba02cc0a500b2091c088817f0626045a088c3710a0e23444778895022e196417c84990f521eac5a686b31dfe34b45b386310bba06040888227044a06e45c48eec822f234447788e905f2128428687a90f5e34845a6870b1a5a11942ab40a586ca23c202cc35b10a1010601380a5028a23c402083bb0fba0ec4468865905f20e7c15c8b291dde1ea401988e90a22122c5a688ef022e238a020c7dd112a09cc6898d1100b2142c2868511046e177447788e302d601020a2c7dd005a0ec41b8803b112a0c046898cdf11de145431880330802238a052c0a510a1031e729832e814b058c6b8853307460dc40638db907023972041c7490e961e945a682f905e6233a01dc0a50fb9009e01380830075006e00d882a8107020c40f40d384022132041c1cf007a214201dc027103e073c42881d90fba372408c802d0762234447788950a2e1a7c139839d16522ecc3a4874b0e9a15dc32b86530bf617f437d8b4d0dae179477f85670076020c06d80d2807709cc0e885531a1a00ec06d82b71ae20ce419f8b5a80770e0c31886f7073a09cc270803b051608bc776868705be08cc599403b8132027c04e8b6d002200ec0a24083823223442aa822d0302020a0ecc8f10426144c0e785531a1a0e8c2cb8b290e96193c3988cc511a223bc1db836d14f639040ec80b71ca20b4a0ecc3b10a262ecc2fe8b290ca218c431b8ced027e0762132c54f0156042c4734027804e08460e7881e83670be440b4027903e06cc324826511e2084c10888d1004e2252132c54f021608043a583f911c50846289813083670994477410f80d212440874131876209cc1cd81fd0ab62ecc59485770e921d2c3aa85fd0cb2179438286db036604c45ae41d589223442035c1d519820a740aa853700d5071607780eb1a6a2e3410881c487f314642ad43f5818a17d477186d082771e440af813b18a10fbe1ec8dd687d3125c05543df835a1e420bfc0c5074217d416e817e87bb12c40e243d58a9e1cf2088c0eb01de0c0c19783d50d4e04440cd81f0822f149c08b43c38a16143428887f9022e1fca1b2c52506c90d6e5ac8cf9017602bc1ad436586ca059c1e143d58932394a1e1c365034a01dc0f943c18cb20be439b8b6687770e841b88205076e0bac2848dd31baa197a063c16319f235c406380b50a6631f41138e7d03e10e4628c85ae871f126406285f50f061b4206bc1290242126406b438d8932030c093438b8936398a1c2c49b1dd104b62a7812c863f0c7c1a586a686ff1264760437597de0bba1b3c19d1d21075e09a81d685530dec09e4009801200140e0427b80f201cc0084235817a36120bfc2a7055208d41c1827b18fa08a4112853d01de0c0c0bf43659a3231a40e2435b98fa14d42998229044e0e0407784f903890d4672f81f0869f3bdc06b8b8d1bd10d3616d862686970bc40ac8ce0868f12641db8175044a0d1c09341ab86de06aa1a3c1ad0d4d0cae11f8bf085df090c67a8486849f093c2b9424786d60edc123411d823a346210ac38905de17520e3cb8d03e503fe16b827901fd01ae06081c5038e0684035416182c208520d5c1ab06550cb60d2832b8a4a07e2194c52b1a0605940e681f481ff16f407f407180e20042189c62b0a560dc403e8b568607055c0b3801085d3060470542c9873e0e743f642b587320e7c3f7400385d2000a156c27301510a261cf84c684d309a41fb42718d020862134c3f90b6a2e5c1674245825e054a109c513075a19646ac41d98a2612842cb874b0e62130c3a686d70e921cd4594864f0caa327c39381810e420f7c66c81d8839f004c47441b387622ca438486510caa00ba0bdc27f0021044e089885082a305d40bd80eb1ada05445c7837b01761a047208ce0804f0e8410283b706da0bac6768e71065637546e981cf0cbe009a086c6870d0a28e207fc3b90425012e38a82d9055900be1748724804f09a453d4013804e004c18984be804f009c00788f10026144c2ad874b169a363a009c013004e003c47887dd097e1d243d282f911a200bc00788f1074a080c0c6836d05d6381c6e98879076e375432f8a7b036606b45e9804d167614e4025402f801e23c43ee84bf0e921e9417c88d1001e1f7425f874d0dae03fc1d28203076e043413c82d9005e0a242f985ed1abe380a086c8ad001e23c43ee851307622ecc247810d117d03fe1d288f1031a))) (q (ReplayFast.packedGroup 6 0xb6c07882670772019c006802b06da19ec700838906fa06d463085aa80570b6c015808502ee36a4719402b89320b6c05f8126801b019c002849905ee09f416d80f10772173403c8073035e00341b68e0102f61a1c01581e50c4e1344227847d024d00ae17b827d0cf61a1c3028059050219c417a400d85ee09f4002806700f206bc2e6803d09320b6c0788267077201b4006802b0d1616cc70086630c06016432f400d85ee09f4002806700f206bc2e6803d09320b6c13386310c8e190411f8d5f0b66189c35685dd027e01fc006850d0a2637143fc407f801a3714088406d807a126416d80f104ce0ee433c802b068e3802033c2f704fa001407884990ac500ae1c4837d1b5a0d6c3808b89067900363588690800b0bdc13e8267000a0e8c0e8802b0c4a188430d800d1dba388c34382f704fa097c68681d10772019c0bc807f00da03cc07a82bb1d9901fe1fb8b830ad208fc51c406d85ee09f472b86710cf61a1c0e888f11a1a0ee409c8b89021a0cc402e821d00da09b459f8b3d09de2a5a036ca4f142a13bc52340678d0e116422b8b8917060432006c2f704fa00141d18e2305ee09f40028d0d04ce00ac30d86110c42189412f81d1001a019c34582d30655019e68686470655003668681171cae097c0e883a30cf214bc0068ed500ce114c0dc8e3501ed019e1dc820517120f446d682d50b2a176c73a402b800a0e8c17b827d04ce00ac2e485c30d0a182433b87291b4900ae17b827d000a097c0e888f11a1a00ac1b086870cf619c403f806700da1434289882e80db0bdc13e825f03a223c413380d502f203e40838145148201b43dd40f99a1a0e8c133833f058e17c431340d588ae11645c18b891db1019e17b827d03a223c424a80d505ee09f40e8849504d2122c12f88f11a1a154c1d182670abe1d243a687a50dae019c0a28a3f171211e41f080f9023215a46cc41458faa084c3db41198436076c09f818e80cf34342a982f7023206cc23c806703be28fc5258a4d06aa291203fc3b9010e3ad403f8a89092a08b411e8053059e14f402c8da71abd041e0838b2c82330e8c10d8dfd02b636aa015c2f704fa001412f81d111e234341338117005628dc5c18145092a14bc06a832680570e8c711400585ee09f4133800505d60db401585c90cda182430a861f0c4219dc16083c3035a176c04083571c7a18bc29a8ce680570bdc13e800502320bac1b68be902360ffc13383b90056189430d8e67159a2fc415f8b89027306e45a8402b91e204e4015814597e22e24229852f01aa290a09cc8f1092a05b406ac513068100ae043807f066619e41b2400585ee09f413383b9000a170c34286090c4219dc1e18d9c800b0bdc13e8267028a00ac47883b9000a189430d81c90456362c067848319d62e245a882bf0ce5001617b827d000a0354343867100162b0428685130cb2206206acab102722fc463c8d98800b2ac45c183b9040a00143c68259044a08a42b485bb058a150400580d5062a1a1c560422b844a08a45f68cea83931e341148ceb006206e2015c3b9010e39ec71d8eb5092a08a40cc85330a7e00aa0b6c4950a5e0c4a0a2c2f704fa0ee4102855506922d440a286250c42186c15f82bb02da2b34376867282db05b4732414585ee09f42aa822b077208a41a48e2907f6095c5c18259172a07242b483a9010e12540a243a985ee09f41dc8555045208ac12b8b9500162d441628267040a0c543768a1a862b0bdc5f88b891b460fb418a83a887f717242e1860905023672163c3b9040a03cc07a82c71d95097e17583b9040a0e8c12f83f998421cb20f5c3b91c7e089209cc3b916a208942aa8e3f06fa04e20dac029142506be07883b91c1e06d40d781eb05d31a9c1744117874603cc07a8db5022d0f0e1c4837d07850fc61c4837d1ce10f0e2c28da487532b1455e8dbb15010d967598dfa86b739c473943418a1a144441441db9bfa1ed20c7c74d0dae076c0ef818f00da1f5219fc0f301ea08fc198433d837208b20c2c3b9040a09e40c283a1068217e20bdc17b143108f6302823c86730e2465a43278c3e183c5218a9f059d0c4e24a861f010e290a180c3fd0fb104e63c68e73071204e2179c46103d500ae015848085d309fc5b642df89522e2a0e8c3b903a234346d58e5703d50b4e2b685690ccd0ade65e8748817302e43dd4227844e201a14fcd95065d0a7629e817307b6137213ec27d103d0a5e6e081508517384c40b427d807622b401382b110f1096e1e187f4846b20046bc8816844f384c40c41a9842621c2066c0cd039e10b4407416b8bb615ca01dc03b11e103360e7882c807703344568027001e23a443c8405007606a40b582e505ba14941b8829d11de145447185cd00fa06c624d81b08077003c04a802d007505ae1b886490c5605ac2e6807d093604146d084fd1dd506a601687c1085a1f2a066c0cd11e1044643085170ff5032e1cf80ca819b22b414580cd1c52044463483710a4a0c04477829d0a2a0a7c1d081890bea301c06282dd046a096c5e9849904fa06a414b81ef044d0a7e1d7885111c62254019869b0c9e36843188eff19be087c03e87dc853b0ebc0ff8d090ab61afc3a4874b10a223445a587a50d3a0e7c19e82b306ed044640f8111040212a428f854f053a1464471429d8ab61d2c1448850822323bc34f81110e95) (q (ReplayFast.packedGroup 6 0x189416a80e7170601ec2738add04d62b2203dcacb04d62bb2033c07b00ce2b2c576826b1549019e288806680ff01cc00283b903ce089400281ed0a5a0dc458d8679065d01ce00283b91a2e23c41b8808500e607ec0fc815702ce06846d5801102f609fc03f40738a1614b42ad87490e961e9436d80730d062fc45668b8917060fb2039c7d900e632844264085800a0ee41b882050cf207ec0fc815702ce0c9418b81a11b5600445a8827f17b9019e286806680ff184431080fd05a901e61978029047e312c169868a80e70be444680a11089019e3f1885919be2272025c2f9119d012678a84a118b500661668846800b006417b827d00920b5c6ef8049007a00641d082f704fa09e40028c07001e019c400404980320bdc13e804b000a00640c4803d009233141138f150e922d2c11a404980320bdc13e82d9031200f41d08005046a1fc45b986e6807b073c00c83a105ee09f413c82d9180e098c6ef81890a2600f400c82f704fa09e40e783a1180e062416c8ddf000a06a201ecf090ab6094c4214019803201e402484b3007a01cc288850b000a073c03f81ff06da0bac17b827d076a12d465e82b70db21e5c2ae82c90d2a202c2e681bd0c9e2ff46b38cc7032a13940c987af0dfa11940a987f480ff200c3fe842d0fd5012600c81cf000a01fc0248019039e0a2a024c0491c421ffa03fc00f104501e600c800f1dba01ce17b827d0032003c00281cf0ab61d243a587a5169a01241d98b1f1ace193c0c082c100cd01660ff855b0e922d2c1d98bb31ab239ac73785cf0b42194427687070e56023c22e4019903e01cc28b8019198a23ba00cc0730a26145c28c800500fe142c17b827d010a00642a7864900b20ed4175836d023632f436c87490f2e15742458079079e213439e88e680b3210c02c83cd119900662858edd1e06234c2e6836d003231d2042c0730a26145c28c800500fe142c17b827d03162ef42208de30dce122c2fd86db169a021413280d310a9021642988971e0634b426285cd0bba0d343ef407f90f621d4100887c80e701cc2ad874b169a1d245a58f0903fe0bdc13e83b3031a2ecc6ac8e6f1cd6193c2d081810306036c0428cc50912395c6da807f1116234c1ce8eff012615da042c64f05ee0b045a686db1116210c0368ca1050e34b203fc3b5049a0d7a039c00510f101b62d08b4d190618a4017cb4d073e34b464187050afa173c01740678516208a02cc18d11a901264018bbb0ff900de13f80ed08c202cc04b402b892e2efa011c5bb0a09006608d86470c821cb4006c2810bd6357c2ed400585ee09f4002800d00460b640c2800f040a1c541d082790c920ee401580f301ea006437682a3006e35a4198403781a205cc3c68031045214f428d401981ea03cc00c8d691da900661d082791dce34bc00c402b840a1c54015402385ee09f4133800c80330e8413c83b9040a00ac07980f51b563b2c3c880011bed0036108800505ee09f432483b9040a0034011836d003201243a182bf05761bb401b404985ee09f41dc822505ee09f400283b90c92003416d802306da00640338b0d1b16016409d81bf00ba01245c480368093153c26d81710091016600282f704fa003434380238c920ee4039806d05d6046c5f48059002236ac1128b5104fe189430d80f70c4206f45ca802280db192403983b90032019c6d5806c80e7153c256815f0276035426e406d877208941dc86490032362c0368b8901aa36b409d801100ba008a036cd8b07720b6c00c854f198a01260678b510a7e13ea006c2f704fa00142a7864907720814036836d001a03c403980bf00921e44116817b0a7a150411e868709b20cdc188831b050219c45ea4049840a0ee4324836d01e201cc05f84990092331471f8d8b1476352c06b40798a9e3c2c786808508fd0036036836d000a0bdc13e86490772003400c8dab0d0e04ea00cc54f07b605cc5c384dd0f1a3872006c2f704fa0ee411282f704fa0014324806d06da00341dc8b0d00f204ec0bd805d003101e6343806c801b153c1ed8173170e0032036c2f704fa00142a78649077201b4078807300f201fc074822d0a7a03e47858d8d079e36b41688e010c12041c521881b0a2220c2083ca430a26146447340f985ee09f4002806d01e20ee4324807900fe03a43c8817b047a08b429e849901ee17c42f582151d2d03de29f81b91dea37c2074c2f704fa001403683b90c9203c403c807f00e638fc1be83c3158605ec702805d146d01b632483b900da0bac08d83df00b236ac5a8853d03320ee4720827f08c2347c165860306a618bc2f583570c1e0fba02cc54f07b605cc02c84dd010b12ac2f5406d8a9e19241dc806d02e234340748117065e38fc5c4808480db153c32483b901ee01b43c88229053a0662036c54f07721e346c5806d019e0e241be8dad1c721c045c48b531cee121a07bc51f05be0d2206acb89099a0cba066cb910e9501262a7830f063a01245c483c509b902fe2a783db02e61e34042ce5909b901fe07882eb07be2fa4174801080f3153c1ed817304720fc402c84dd09561752039c51f05be06ba036c1eb1b5612b40af829e80cf19241dc82050aaa147c100813b02f236ac179832280b30f6c0b98e3d1cd100160028210807b073c00780cd0ff500ae13c81ea801b0ee43c68224800b001401e82f704fa) (ReplayFast.packedGroup 6 0x1ccc3cb813f0f4a0be43f387d7051a14b403cc36f1d45013e286802100e5005e01f80950aa6005c04b8d191a2e3a741bc82190192013c02d81a500f1025e04a803f11e212842868017004e025c09f8732812f005c752855318f62d0c05b837918fa08945f0804f1bce1a1c0f8407985560cb200bcea5002e066c12e8c7c802f0ee40cc822902aa005c29e82a8807f025401f80a1114623fc04a80a1012e051c05380790f2d029e5dd88ea8143025401f88f1012a025c05088d10a1a196459440a1812a01bc456409780de2d540ba83b706de14cc584837b05e209c2037c43d0b5603c4299853f0342066c340806f02c2004204ac8ef10a23a4c049c003117d018e1db806281070b841b18bda8103009c03fc4cf1e2901e63d282f911b901ce00187d080c7068c0fc8b0900ee0bc40dd405991a223c41428e1480671e9419088f08013065c1e040038066000c17b8005001200ec01388ad00b2141c286887a80b30bdc002855b0e962d345dd813110ee29fc41a403380060bdc004802710c9000e01982f7000a000c0b183a3001200ec27088ad00c6141c039850d000a1f7c6e186e7169a0164040406380660bdc002800302c60e8c00488ad075e00ec2708ec7163e156c0cb874b169a018c6ae807389d201e403940638fa601660818efe80670bdc004803b00b2000c270803309662caa02cc0050006058c1d18009115a0ebc1b88ec7163e06043e58cf906a202bc05d808305da01c2001c06305ee0024456803b000a070c03f833500060bdc004803b0a1a001428388ee8007156c3a58b4d00063bec1ce800b8aee179402c40038ab61d2c5a686db0e920ebc58f81931a120394139839f1942002c0538c830c66000a03fc2f7001200ec456806300fe14340028507004501fe1d78b1f032e04c4421406385ee002401d8063000a1384283803280c7018c00283710ab61d2c3a482eb1076088c125406385ee002401d84e11655008e70988d280170e7c5a581510441002600285070016001401183a302c6018c1b8807f012613a404a809705b602842ad850b001207d2050c7490e961e945a68bbb10e60be4440409790d2218c4358f151c3e1d22049c00b00c6001401188650f8e0c6453f887680c70014011816300c613a403c809500e5020e0fd81f10a163b4a039c07311e1018e011800500fe018c47888950103384c46987d3073a05fa039ce1301063c544694063912a008c03187dd000a008c292837118d2058c1d1807311de154c28a821b11c6032405b807501b101ce18c88e880c700140b185251c5201fc1b88c690746156c3a58b4d00c61f4c6c78eff075635643ed86310c9e01cc34540638ab61d245a5852507663564737864f0302389c1e481f70436018c02a8099019208dc1ac407f82c60e8c10182eb076a0fe4303407986d60732019c8970a1a2262011c0230066002c4334033804620f40118079000a1f2c16d8897076600cc0658d670d4a39bc327818106e232244458d79113214947138085172d01761cf86db169a35ac5ae4023801601fc41b8081000a10b41cd807f0046002c43b849906e215dc2ad85dd0e961b6c5a68efd1de2017404c813f0c62031a040c07f00f2002c3e4407f804600142ad874b169a01fc1ce8eff0d2a2eec318857d01020dc416d855b0e921e945a583b31ab239bc02c86a50c9e060442a8e271b422e5a040c0790f8201fe011855b0e962d3436d8749169607fc17b839b1dfa3bc434a828700fe0ecc6ac8bb31cde04bc03640038ab61d240ff8b1f1a121c14022800280ff0e6c0ec40238016008c41b802300f2002c03f888280e7185433b807280ff10b4285850d0a2a1f1c43a887d000a01f424d85cd1bda31a41f9807f10ed008e011885080e717242e183c31abe05aa011c07900461f7c16d842d05ee00141b8839b0a16070c47583b309320204327808511ca1444479807311a6024c37386db169a3bf47788c831a5a026409f86310bba091a049c0810c9e0ecc7378e6b030201140c8850507d62e5c352408580fa368410f8cf281032ff466382971acd008e21680050a16143428a803301961f7416d802311ce01866b38e6f0d4a193c141402385b60dc42e6807d070a008c4768e6f0d4a00dc0c08061060607da011c07d0b9a0e1416d807307e639bc3528181004501fe01b8d25002101ee29885d10bd21b343b54079912a214403c84c50dc61e8c36c8d110f4a1244002837119e6359c3278da111c501e6005887880e719940e940678532348202ecc831dfe20ca014cb8304b216c422b40239706008c12c4009801238e41c082ed0012070471c8d5300ba30ca005c0050016015c1b885ab0342066c2de83b901e200a40fd816705b605ea014c0050016015c1b885ab0b7a0ee407881e305b638fc1be802880af16ac0d0819b087a14fc2de80f1077201dc63e805702f500a671f83390241002e1dc8005001629fc67c816316b214cc5a88bff06e23982005c00500160bac0d1861306d638c45aa8d1b0a7a03cc18181f503e204f40cc80290cd5002e002807300ce01fc1dc8d1706e2002c03c406782ae059c03d400b800a0ee468b88f10a0e01fc03983710c62191c33b8cb900ce002c0ab807b83c20662005c0050772345c478837100e601fc28386310cee191c65c80670cd2002c3208d5f03ea1ab40cd80811b56)))) (q (q (ReplayFast.packedGroup 6 0x3fc43c4057827e18c405840338aae009605288f08043008400882f700e221e2010c011071e008443c8011004a01f404a852d0b9a126c0958057017a029a012c02500ee00cc29280ac804b05e4008806b04160094019c0470066155c027c8e30a2223c2019c0330e910096292811d1a2e34642aa804f015214d42a284b106f20e0c077802519de3a9a056c11d07ba346202bc129025603ac07780bd18fa071a010c36f015a0044023887900ae142c29588ef004201c2056c07d0a5a17340d840a9834a07ca035c01105ba214466e80c10256048424580db00d60ecc764406b802221440358878814f0f8c59085690ad62faa04bc5f50da2025c062842a8093143402440a189320fd204bc38f06fd00f60e1803c81230bdc13e403b85ee00ea009c463002502060e181ce80e303fc0134041891615743a586db169a01041444031872e053c00bc0cd0ab5004644a80110122005c11b8294802f004400b8071006223bc038809100062eec3ce87a10dfe1c2c10688e300fa06ac0404071802e02440038003012e2eec14a8797091a2d2c050807d0b9a0e141c5824311de01c45c186728143239c43a88e51af201c446640978122000c5dd82950f4212343858f151182239c31d807d0b9a0e2c12182310eb62fc204ac5cd0715020645f863b11a20e54118808081230044474403182ca14846648c35006202bc1e3819f0211020e78a88fc80f301e45dd407186de0ca202cc61d0fb1004644a800700e2005c00187dd00b202540488003000e005c03887dd00b221e42ae855b0916124428581ff08c60ecc47188bf11de33c431d879716961e946e182211cde359c67d88ad01b603740c0864f0b42395c685808307a614c400884b711a2358467140918006001c00b80710fba016404a809111e1025605683fd0ab9024600b8003000e01c402c8f1511dd01663ee84630e921d2c5a587a5169a21e46e18e6b1ace33ec06e85a1010609dc04880591b9502463d28b4b1cde359c0ff88f109da1bd2041c5d30c021b2c3be408186c60c1a038c895002e24c40038b3106fa0e4c2748155027e3a940618003093201c41bf80db117e0204477863b19e21e5c3ce8b4b0dfe08841b982310615020643d863b1d5208c455681150cf6396a038cb6d00e2048a03dc6db05fa23ba031c19d069500e63d486e70e9600e42ad401780f6018c11b855d0e961b6c00b407b80c6000c42887dd117e2254688848b07fa3a4c14988ee80f3179c3cb803f0aed018e03182e511d1018e4288007012a018c43c80030586025c2a78463115a2254471827300f223c41eb88d104821b643cb873c80c702540318851112a0e6c16d854f08c6025c471807911e2042c3d486e70d4a359c5cb864f1c4e0ecc34c40798a22002a039c36f034e07da031c00710f100fe5a587a50073047c737402582fa081c09b401186de3af41da83670021005e08988e8800f005c00388f10aaa06946058039007e0cec32786651dde0eb4468400780c6001c0398017042e0dec69a837902ca340c2958079004a0604041888a80e7000c4444063800e00e40018017117e0594295807911a2340c0b2821706f20dec69a852b004a060417c82e10f522f6c5a6836103f62ffc5a8853d17f201663188efe804b00941124039802e06dc003c0730072001c02c848f1141001e01c80730676018c039842d000e1f9a031c0730072102403d40398102018c039800700721f2a040c063107501ee00387c280e7005c01f8073010201ec24584910526226a03dc081007e15743a58b4d0db61d240fe8073002e153c23180030a560b0c650809b1a5a1a4c144857d093e01ea040c83d00e700fc03188510916005c037c29307f9018e01f8d1110a1016600387cc807f001c3ee40398006224c0518888803306640ac81f4800f006401f8039002e013c0e5852b00ae236c448884b000e016200cc019000e00fc01c80170a56015c46c888b00b3009c0fe835d055a229a00cc03f0072005c0e5852b00ae00641478796800f005c01c8006807f005c027803900b200fc0e5885f11320eb40fe802711da02a413988b080b3016401382f90f520b841d6830d004e005c0e58039169a018c0fe88931d3e22aa031cefb109d013e68c80ef01d62e340d285210212013a003c52b000e015e2de805680b3016417082f90f561c0c32c83ad0b5606041b1834480b30cd401c8017000e009a02bc36f00c500fe19a8039002e001e1dc843d0b5603c403780570a7a14cc0d0819b0a560b6c090834f000e05ea01cc017007214ac478804f092e01ca01cc003002e00fc01c8027028e02040488059111d025e295807d03d1016642481fd09c20162048c3b10732118c170865905f21ea43d58b4d0e061a5434986390c6a024441e81fd06ee09d42f4876b0d4209241b1834281230be43d4828503fa2142040c017000600e4456403f8a9e2d5468d8175034614fc075831f06960dd40088b8d00ee3a6a01cc54f087a16ac02b8037007e14fc0d0819b18fa078c35383db05de00e2039cd171a320e040e2404f8952047201fc43d0b5600dc29e81a1033604b200bc8ef007e005c027808111e2025468c8d1706f2365c29a8d1d06ba009c236864f05361a6a027c017007e124c478850d009e01fc00180fb0aae1d2c5a6800301222eec444404f89421434039804f19e2) (q (ReplayFast.packedGroup 6 0x15447140138062005c0038009004e004c47885550202004c47880810aa6070c02a851f11c60ff402880691482189452440138386004c04083b1073215dc2ad8bb316521d243a780250bfe17f432880550d8e179447183fd0ace043c032809f013a1abc17184a70286061c0994017800e002401380170fba0114021808100e2156c28c804991e221441e688e2808b010c34f88ee80871d2c36d8b7910a1005e00380810386002401880170fb900ee02a87e08063001c00482e7004d001e003803b103e002401381010022062442880a3006223a4477854f0a56019c245806e8077207c01087dc804b0e641d887490e961e945a6869d01321a6a007c8eb0146214a003c0070126207a003c007042204040078009004e025c012802f8b1623ba015c4bf0105001e0238009004e001c03f87e9012e1eea003c189000e1eea00bc1d7093201aa004c879115a07fc0048021012200a41d7802b073e011c0c6802f0076232c1e688c30a32005c5d9855b1e122ca468481410e921d2c159806c807700240158047005e0e7c0148149002e142c28c83e911c500be0108091005d00ae01588508067146442b402b8012008404888bf001200a406180210122011c1848499073200cc01583af11c6147c28c8b29163e15dc32781810bba342c5d34033831a23c2017c8ef00921a7a015c0c3092e00aa005c86f00fe21ea004c8790012002c01d8043005e00cc0c488f1001e20fc44383cd03aa22ca019c18d102500be021800b1b861b9c36d8033031200ba019c00b0076010c6e186eb0f5e0ebc34e85fd01c6331c2d086e7169a101404881ff0ca23b1c15e818d09c6122c15a86f50066096a021c00b0076002402188f1001e153c3e183cd02161b9c3a58e6b0ab602e428c87e0808706343dd403b915a1f740088189001600240ff83af1b86101407186e716961bac3a487af0b6e331c34e86550ca217f476384e30dea116c019803b0bea1a3c426403b83fe0ebc2028dc30dce00440c480e3198e195432886eb0f5e1a742fe8ec709c61bd44278033969a1b6c6508c83007634b2005c00b1159006e1cc87490e961e9401f8b4d0d3a1a6c2bb86930caa19442e786390eb1002e004800b11e2003c3ee8055057a1244180400b801200cc005801b00aa0ac46e18b4b0e9216dc008881a8037370c3738b4d0022020400d400b8066004400184e1001201f4021846300aa1f9415880110f620e640054043802202043dc80430f6100ce00486e1012a00746e184051696384c3a485b7074a01ec05a852b02ca233c01988e0803b384c1d2807b016a14ac0b287d306de018c026807300ea014c02c801d0e9100ce031804d00ea01ca017c851098a2252004c8ad001200cc6e18ec70dce00bc477403b813615f414c402f969a143428b803b0312004402e8cf10fdd002645687e9006600240018011052100261d981ff03123c54004850d0e921d2c6848b1f16522ecc0c986550ca20acc03f802f0f8100ce45680450066024c04888ef0126370c5a587490dce2d3434f8cf1102900ce4568dc316961d240194045808a024c04883bc808b22b4022800f11e2020404887bd00fe1eca022c7df00220e9400788f11c260ecc0ff8f15094214343a5872b1a122c7c5948bb30e622d3404785d3008a064c32a86510796058c3ed87d3048a181a033c39f076215745da8eef0e9617fc2fe86510db62d34144820f1906127c04d863900cd026632886550bfa1a4c34a863904dd01f603e87b28063143401840979726004204ac081103a20043da84051021024e3708010810b01fc3ef4033801e00ca015c02b08c20212007c00f005a0042046c0111012344c3f840859c9a14741e7823b04f60bfc5c7406580ca03841c3407d85621f1202ac5cd092a02341e785270476113c02a80c9177e0e9c7424033846e00ca03dc5511d7501e61cb82f7045e1b7478783051e0d01de28987f680e3011c0388077007a144c2ad87491696166c4374077805201c40138097012501c62708047029a01dc03881dc80ef011c33a885080e300a424c802111de01ae598837909d2030c09a405b85b603c41c640478042207a021c39900f100a610880218022010c04b805b0022010c16b802100d6011c03e852d093602540ae8cad1d321ea4373874b0ab6009447483f30d4a08245cd8028808f010c008827905ae008403580470aba1d2c5b983790b21016e02d807d02ba0254008804305ae01ac010807b06e20dbc36e8b831d321ea437386a480b7004402180970131010e0388043002201dc24b805a80ef01c403b804280e30044021849900e101ee01083b30a5a01ac042864f17fa359c0c087a909e20412024c07b0e95010e021852d00fa008403583b3093617341cf8049014223a46b38cfb07ce082432788ad0dce0214735836f0566090446840a18f520f9c474404980220b741d9806b0aba2ed4764874b0bf6036c74c862705420492021c02100d60044023855d0e921d2c5a58731013223a447188ef0a2a0efc02188bf074200ec2508d790092130c0b788d0813301ac023855d0e962d3436d80110a560e7c64186951ac6328431885dd027e026426d8ba105ba0a9a02dc0a100fa031416e85f50b9a0574092862700b629e4270803b071d01de050801080e3153c06285f5071e2e9c2a286ee8043004416e80110042) (ReplayFast.packedGroup 5 0x343c322863f001a39e2011c00110b9007e00080768023003c008801f0146020440e401f801e02043da40118102006a007c013001e004401680150a16008c00f804e80470294004400f8022001c00a80130fba0b641cb80090a1a0004007833b0aba1d2c36d8b4d1d323c1c34986dd00ad007e2a783cf00820a4a00ec0010f8500660108830802b0054009855b0e961b6c73f8b79169a00a4010807110420f544114017800220da00ac02f002a005c00c855b0e961b6c5bc87490f4a00043da808d0366062200cc02f002a006200dc0010fed006600b8001000e0e642ad87490e961e945a686930c62210c0a587f11e1223c413088350952147c1a483db1e15005e00b855b0e961b6c7838b4d1aaa1cec641863105f614ac03c8aa4802f0024000855b051e1d2200ac0150026156c3a586db16f2207a00ac02f002a00bc295836f000e0044000855b0e920b647448835034605a400c40158ab61d2c1b7852b1aaa2b2a009c8510003000401e88bf000202040098519004a0b9a009c0130002001c040826305ce015401e8895010232cc08081c3010e238c0348369002d004e1cc80010116020400380130a16144c28c801b006e0b6c02d88ef00aa239c43a80150bba1a543cb8b4b003e2ef446640158952126406185530eee121467583d908be35bc0f7879700be0054349401b80761f7a009c007000202041318399007a156c2bb87490e9617745a587a5169a1a4c31880130fba030c16d80710932016c3bb8db3174e33ac1ec82430a8a117c00d801d10fa219428f8a60803b00040038bbd1cde1a946b388d503022e5c71b401b80020204003805b05b6197c43c8795049e1a9200bc23114661a1c51a401385ce0002005c007055e09544064001903e005c00d80110dc2001c00882a50012002c00982a504f20e94101886f02c60dac4ba800104a1002e0038011054a0024005801390ee3be45d884be80170bdc008800705b20a9413c83a500120ed4005816500f6018c29580130099006e0498017003a004400382d9001200e439883b31c2607fc13c82af119e123c25f8ec91dde2ed43a4801b01be037432a8651169600fc74a88b91cde0e041b8819309da2f8c6488531004618c42e98232803b004400382d9001209e41da8e950e9200740154017808e1eec10180070022002415280170f9e1f1c38a8e130fa5007600883a500f602d429581650aa2001c13c83b500c60f9403982d91c65005e0038011054a0024042801d0f8d004e7198072801300440108188800f22b400b8007010200240138013008601141c8855b0a260122009c007010200c40098519004900563188014804b))) (q (ReplayFast.packedGroup 3 0x18426c84d5006a06bc43a401180e223e2007c0290a160fa42a7800705b6003c25482890f521b9c0308021000e16b4402400f80e20062006c0131d2623ba005c0150002003c008800b00360034478801d0a9e042c3a5855d0922012200ece9305ce20ba006ce930a16144c288882f001a209a00dc00b002a003c0088e93003623c43dd85190fc20f343ef401b8a16138428987e50f7a0036055854f079e0102005c011001e00540008399003a007c0c488f1001a00cc0bc850b00021fcc28a84910ff21574005854f09521d2c3f58b4d040a155434983230c62117c2658088801b142c00384950036145c01183cf1c8a) (q (ReplayFast.packedGroup 2 0x1e9417c804b02960ae43e9400d801600140048003000e0e8416c800d001e00445b987a91df1004600b800f8016000c002800700020b6400680090742384c01c8b731085003600580031bbe001a005c8bf000e0054285800b0052004c16d800d0a9e0fa4007851916f2052436c8dc516961e9431880110952) (ReplayFast.packedGroup 0 0x2002c00680070006099c00280210776002411b855d0e92))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22813 : (runProg 6 (evenMask 217) (s22813,get4 s22813 0) p22813).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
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
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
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
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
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
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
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
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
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
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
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
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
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
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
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
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z4521 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6293 := (m.poolC false [15, 17] [12] 0 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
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
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  intro h16 h20 h24 h32 h39 h46 h56 h62 h63 h80 h84 h103 h120 h124 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u126 := (R u62 Z3158 62)
  have u127 := (R u63 Z3211 63)
  have u64 := (R u128 Z3264 128)
  have u112 := (R u128 (R u124 (R u120 Z3307 120) 124) 128)
  have u96 := (R u128 (R u124 (R u120 Z3308 120) 124) 128)
  have u17 := (R (R (R (R Z4521 u32 32) u39 39) u96 96) u103 103)
  have u81 := (R (R (R (R Z4522 u32 32) u39 39) u96 96) u103 103)
  have u33 := (R (R (R (R Z4523 u32 32) u39 39) u96 96) u103 103)
  have u97 := (R (R (R (R Z4524 u32 32) u39 39) u96 96) u103 103)
  have u48 := (R (R (R (R (R Z5727 u32 32) u39 39) u96 96) u103 103) u112 112)
  have u47 := (R u63 (R u48 (R u45 Z2385 45) 48) 63)
  have good : Claims4 f s22813 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4926 u32 32) u96 96),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u45 (R u29 Z637 29) 45),Z6648,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,Z1818,(R (R Z2810 u39 39) u56 56)⟩,⟨⟨Z189,Z5279,Z189,Z189⟩,⟨(R u93 Z1083 93),(R (R (R Z7190 u16 16) u24 24) u80 80),(R u93 Z1083 93),(R u93 Z1083 93)⟩,Z1972,(R u124 Z3094 124)⟩,⟨⟨Z353,Z5956,Z353,Z353⟩,⟨Z1323,(R (R Z7486 u16 16) u80 80),Z1323,Z1323⟩,Z2237,Z3572⟩,⟨⟨Z512,(R (R Z6312 u16 16) u80 80),Z512,Z512⟩,(R u93 Z1489 93),(R u49 Z2530 49),Z3842⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5005 u32 32) u96 96),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R Z748 u16 16) u47 47),(R (R Z6784 u16 16) u80 80),(R (R Z748 u16 16) u47 47),(R (R Z748 u16 16) u47 47)⟩,Z1834,(R u128 (R u120 Z2884 120) 128)⟩,⟨⟨Z261,(R (R Z5473 u39 39) u103 103),Z261,Z261⟩,⟨Z1140,(R (R Z7402 u16 16) u80 80),Z1140,Z1140⟩,(R u45 Z2084 45),Z3318⟩,⟨⟨(R Z400 u80 80),Z6024,(R Z400 u80 80),(R Z400 u80 80)⟩,⟨Z1350,Z7612,Z1350,Z1350⟩,Z2272,Z3649⟩,⟨⟨Z543,Z6416,Z543,Z543⟩,(R u93 Z1531 93),(R u49 Z2586 49),Z3878⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z5116 u32 32) u96 96),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R (R Z933 u81 81) u84 84),(R Z6822 u24 24),(R (R Z933 u81 81) u84 84),(R (R Z933 u81 81) u84 84)⟩,Z1858,(R u124 Z2976 124)⟩,⟨⟨Z287,(R (R Z5602 u32 32) u96 96),Z287,Z287⟩,⟨Z1181,(R (R (R Z7427 u16 16) u24 24) u80 80),Z1181,Z1181⟩,(R Z2157 u46 46),Z3373⟩,⟨⟨Z460,Z6140,Z460,Z460⟩,Z1381,(R u109 Z2320 109),Z3733⟩,⟨⟨Z564,(R Z6484 u24 24),Z564,Z564⟩,Z1729,(R (R Z2649 u56 56) u60 60),(R (R Z4757 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5172,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u20 Z993 20),(R Z6975 u24 24),(R u20 Z993 20),(R u20 Z993 20)⟩,(R u109 Z1906 109),(R u124 Z3033 124)⟩,⟨⟨Z306,(R (R Z5708 u32 32) u96 96),Z306,Z306⟩,⟨(R u29 Z1255 29),(R (R Z7457 u16 16) u80 80),(R u29 Z1255 29),(R u29 Z1255 29)⟩,Z2189,Z3456⟩,⟨⟨Z496,(R (R Z6236 u16 16) u80 80),Z496,Z496⟩,Z1413,(R u49 Z2490 49),Z3774⟩,⟨⟨Z593,Z6556,Z593,Z593⟩,(R Z1762 u97 97),(R u62 Z2743 62),(R (R Z4860 u39 39) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4955 u32 32) u96 96),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u109 (R u93 Z664 93) 109),Z6668,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,Z1822,(R u128 (R u120 Z2871 120) 128)⟩,⟨⟨(R Z193 u84 84),(R (R Z5432 u32 32) u96 96),(R Z193 u84 84),(R Z193 u84 84)⟩,⟨Z1114,(R (R Z7293 u16 16) u80 80),Z1114,Z1114⟩,Z1976,(R u124 Z3098 124)⟩,⟨⟨Z366,(R (R Z5972 u16 16) u80 80),Z366,Z366⟩,⟨Z1330,(R Z7506 u24 24),Z1330,Z1330⟩,Z2241,Z3596⟩,⟨⟨Z517,(R (R Z6328 u16 16) u80 80),Z517,Z517⟩,(R u93 Z1493 93),(R u113 Z2552 113),Z3850⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5014,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z773 u80 80),(R (R Z6788 u16 16) u80 80),(R Z773 u80 80),(R Z773 u80 80)⟩,Z1838,(R u49 Z2895 49)⟩,⟨⟨Z267,(R (R Z5524 u39 39) u103 103),Z267,Z267⟩,⟨Z1145,(R (R Z7406 u16 16) u80 80),Z1145,Z1145⟩,(R u109 Z2110 109),Z3324⟩,⟨⟨(R Z404 u80 80),Z6060,(R Z404 u80 80),(R Z404 u80 80)⟩,⟨Z1354,(R Z7646 u24 24),Z1354,Z1354⟩,Z2283,Z3668⟩,⟨⟨Z547,Z6432,Z547,Z547⟩,(R u29 Z1564 29),(R u49 Z2591 49),Z3882⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z5130 u39 39) u103 103),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z954,Z6856,Z954,Z954⟩,Z1862,(R u124 Z2988 124)⟩,⟨⟨Z291,(R (R Z5617 u39 39) u103 103),Z291,Z291⟩,⟨Z1193,(R (R Z7435 u16 16) u80 80),Z1193,Z1193⟩,Z2171,Z3399⟩,⟨⟨Z471,Z6172,Z471,Z471⟩,Z1391,(R u109 Z2325 109),Z3758⟩,⟨⟨Z569,Z6504,Z569,Z569⟩,(R Z1735 u33 33),(R u124 (R u120 Z2665 120) 124),(R (R Z4776 u39 39) u103 103)⟩⟩,⟨⟨⟨Z159,Z5215,Z159,Z159⟩,⟨(R u20 Z1003 20),(R (R Z7073 u16 16) u80 80),(R u20 Z1003 20),(R u20 Z1003 20)⟩,Z1937,(R u128 (R u124 Z3079 124) 128)⟩,⟨⟨(R Z323 u39 39),(R (R (R (R Z5717 u32 32) u39 39) u96 96) u103 103),(R Z323 u39 39),(R Z323 u39 39)⟩,⟨(R Z1278 u17 17),(R (R Z7462 u16 16) u80 80),(R Z1278 u17 17),(R Z1278 u17 17)⟩,Z2198,Z3463⟩,⟨⟨Z500,Z6264,Z500,Z500⟩,(R u20 Z1427 20),(R u113 Z2506 113),Z3799⟩,⟨⟨Z601,Z6576,Z601,Z601⟩,(R (R Z1787 u33 33) u39 39),(R Z2757 u56 56),(R (R Z4876 u39 39) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),(R (R Z4968 u32 32) u96 96),(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨Z714,(R (R Z6716 u16 16) u80 80),Z714,Z714⟩,Z1826,(R u128 (R u120 Z2875 120) 128)⟩,⟨⟨(R u65 Z221 65),Z5448,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1122,Z7311,Z1122,Z1122⟩,(R u48 Z2048 48),(R (R u62 (R (R Z3179 u46 46) u61 61) 62) u64 64)⟩,⟨⟨Z380,Z5992,Z380,Z380⟩,⟨Z1336,Z7532,Z1336,Z1336⟩,(R u48 Z2247 48),Z3633⟩,⟨⟨Z524,(R (R Z6342 u16 16) u80 80),Z524,Z524⟩,(R u93 Z1499 93),(R u113 Z2557 113),Z3861⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5030 u39 39) u103 103),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u20 Z894 20),(R Z6794 u24 24),(R u20 Z894 20),(R u20 Z894 20)⟩,Z1848,Z2946⟩,⟨⟨Z276,(R (R Z5536 u32 32) u96 96),Z276,Z276⟩,⟨Z1161,(R (R (R Z7411 u16 16) u24 24) u80 80),Z1161,Z1161⟩,(R u109 Z2122 109),Z3331⟩,⟨⟨(R u1 Z414 1),Z6076,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1358,(R Z7668 u24 24),Z1358,Z1358⟩,(R (R (R (R u45 Z2312 45) u46 46) u47 47) u61 61),Z3708⟩,⟨⟨Z554,(R Z6452 u24 24),Z554,Z554⟩,(R u63 (R u29 Z1568 29) 63),(R u113 Z2605 113),Z4736⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R (R (R Z5140 u32 32) u39 39) u96 96) u103 103),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z981,(R (R Z6886 u16 16) u80 80),Z981,Z981⟩,Z1866,(R u63 Z3011 63)⟩,⟨⟨Z295,(R (R (R (R Z5655 u32 32) u39 39) u96 96) u103 103),Z295,Z295⟩,⟨Z1198,(R (R Z7444 u16 16) u80 80),Z1198,Z1198⟩,Z2180,Z3417⟩,⟨⟨Z481,Z6192,Z481,Z481⟩,Z1403,(R u109 Z2362 109),Z3762⟩,⟨⟨Z579,Z6520,Z579,Z579⟩,Z1750,(R u49 Z2687 49),(R (R Z4830 u39 39) u103 103)⟩⟩,⟨⟨⟨Z172,(R (R Z5247 u32 32) u96 96),Z172,Z172⟩,⟨(R (R u20 Z1010 20) u24 24),(R (R Z7080 u16 16) u80 80),(R (R u20 Z1010 20) u24 24),(R (R u20 Z1010 20) u24 24)⟩,Z1954,(R u128 (R u124 Z3085 124) 128)⟩,⟨⟨Z334,(R (R (R (R Z5726 u32 32) u39 39) u96 96) u103 103),Z334,Z334⟩,⟨(R u93 Z1292 93),(R (R Z7470 u16 16) u80 80),(R u93 Z1292 93),(R u93 Z1292 93)⟩,(R Z2211 u47 47),Z3506⟩,⟨⟨Z504,Z6284,Z504,Z504⟩,(R u124 Z1455 124),(R u113 Z2512 113),Z3814⟩,⟨⟨(R Z612 u80 80),Z6604,(R Z612 u80 80),(R Z612 u80 80)⟩,Z1799,(R u120 Z2772 120),(R (R Z4910 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4995,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z721 u80 80),(R (R Z6780 u16 16) u80 80),(R Z721 u80 80),(R Z721 u80 80)⟩,Z1830,(R u128 (R u120 Z2880 120) 128)⟩,⟨⟨Z247,(R (R Z5458 u32 32) u96 96),Z247,Z247⟩,⟨Z1133,(R (R Z7398 u16 16) u80 80),Z1133,Z1133⟩,(R u120 Z2072 120),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩,⟨⟨Z391,Z6008,Z391,Z391⟩,⟨Z1344,Z7550,Z1344,Z1344⟩,(R u48 Z2260 48),Z3642⟩,⟨⟨Z536,Z6392,Z536,Z536⟩,(R u62 (R u29 Z1507 29) 62),(R u49 Z2576 49),Z3874⟩⟩,⟨⟨⟨Z87,Z5090,Z87,Z87⟩,⟨Z929,Z6811,Z929,Z929⟩,Z1854,(R u62 Z2964 62)⟩,⟨⟨Z283,(R (R Z5587 u32 32) u96 96),Z283,Z283⟩,⟨Z1175,(R (R Z7417 u16 16) u80 80),Z1175,Z1175⟩,Z2150,Z3351⟩,⟨⟨(R u65 Z446 65),Z6108,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1369,Z7734,Z1369,Z1369⟩,(R u109 Z2316 109),Z3722⟩,⟨⟨Z558,(R Z6468 u24 24),Z558,Z558⟩,(R u93 Z1593 93),(R u113 Z2615 113),Z4742⟩⟩,⟨⟨⟨(R u65 Z126 65),Z5150,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R Z986 u81 81) u84 84),(R (R Z6938 u16 16) u80 80),(R (R Z986 u81 81) u84 84),(R (R Z986 u81 81) u84 84)⟩,Z1870,(R u63 Z3018 63)⟩,⟨⟨Z299,(R (R Z5672 u39 39) u103 103),Z299,Z299⟩,⟨(R u120 Z1231 120),(R (R Z7453 u16 16) u80 80),(R u120 Z1231 120),(R u120 Z1231 120)⟩,Z2185,Z3451⟩,⟨⟨Z489,Z6212,Z489,Z489⟩,Z1409,(R u48 (R (R (R Z2457 u16 16) u46 46) u47 47) 48),Z3767⟩,⟨⟨(R Z587 u16 16),Z6540,(R Z587 u16 16),(R Z587 u16 16)⟩,Z1755,(R u113 Z2720 113),(R (R Z4849 u32 32) u96 96)⟩⟩,⟨⟨⟨Z180,(R (R (R (R Z5260 u32 32) u39 39) u96 96) u103 103),Z180,Z180⟩,⟨(R u93 Z1070 93),Z7089,(R u93 Z1070 93),(R u93 Z1070 93)⟩,Z1963,(R u128 (R u124 Z3090 124) 128)⟩,⟨⟨(R Z349 u103 103),(R (R Z5762 u39 39) u103 103),(R Z349 u103 103),(R Z349 u103 103)⟩,⟨Z1316,(R (R Z7476 u16 16) u80 80),Z1316,Z1316⟩,Z2223,Z3531⟩,⟨⟨Z508,(R (R Z6300 u16 16) u80 80),Z508,Z508⟩,(R u93 Z1484 93),(R u49 Z2525 49),Z3821⟩,⟨⟨(R Z616 u80 80),Z6632,(R Z616 u80 80),(R Z616 u80 80)⟩,(R (R Z1813 u97 97) u103 103),(R Z2785 u126 126),Z4914⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z4928,(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨(R u109 (R u93 Z654 93) 109),Z6656,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,Z1819,(R u120 Z2817 120)⟩,⟨⟨(R Z190 u84 84),(R (R Z5285 u39 39) u103 103),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R Z1091 u81 81),(R (R Z7193 u16 16) u80 80),(R Z1091 u81 81),(R Z1091 u81 81)⟩,Z1973,(R u128 (R u124 Z3095 124) 128)⟩,⟨⟨Z354,Z5960,Z354,Z354⟩,⟨Z1327,(R Z7489 u24 24),Z1327,Z1327⟩,Z2238,Z3575⟩,⟨⟨Z513,(R (R Z6316 u16 16) u80 80),Z513,Z513⟩,(R u93 Z1490 93),(R u49 Z2532 49),Z3843⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z5006 u32 32) u96 96),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z767,(R (R Z6785 u16 16) u80 80),Z767,Z767⟩,Z1835,(R u120 Z2885 120)⟩,⟨⟨Z262,(R (R Z5481 u39 39) u103 103),Z262,Z262⟩,⟨Z1142,(R (R Z7403 u16 16) u80 80),Z1142,Z1142⟩,(R u45 Z2090 45),Z3319⟩,⟨⟨(R Z401 u80 80),Z6032,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1351,(R Z7636 u24 24),Z1351,Z1351⟩,(R u124 Z2276 124),Z3651⟩,⟨⟨Z544,Z6420,Z544,Z544⟩,(R u93 Z1532 93),(R u49 Z2587 49),Z3879⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z5127 u32 32) u96 96),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z934 u81 81),(R Z6823 u24 24),(R Z934 u81 81),(R Z934 u81 81)⟩,Z1859,Z2982⟩,⟨⟨Z288,(R (R Z5609 u39 39) u103 103),Z288,Z288⟩,⟨Z1184,(R (R (R Z7428 u16 16) u24 24) u80 80),Z1184,Z1184⟩,(R Z2158 u46 46),Z3378⟩,⟨⟨Z462,Z6144,Z462,Z462⟩,Z1382,(R u109 Z2321 109),Z3735⟩,⟨⟨Z565,(R Z6488 u24 24),Z565,Z565⟩,Z1730,(R u124 (R u120 Z2659 120) 124),(R (R Z4760 u39 39) u103 103)⟩⟩,⟨⟨⟨Z141,Z5210,Z141,Z141⟩,⟨(R u20 Z997 20),Z7039,(R u20 Z997 20),(R u20 Z997 20)⟩,Z1924,(R u124 Z3034 124)⟩,⟨⟨Z308,(R (R (R (R Z5709 u32 32) u39 39) u96 96) u103 103),Z308,Z308⟩,⟨(R u29 Z1260 29),(R (R Z7458 u16 16) u80 80),(R u29 Z1260 29),(R u29 Z1260 29)⟩,Z2192,Z3458⟩,⟨⟨Z497,(R Z6248 u24 24),Z497,Z497⟩,(R u20 Z1415 20),(R u49 Z2496 49),Z3793⟩,⟨⟨Z595,Z6560,Z595,Z595⟩,(R Z1763 u97 97),(R u62 Z2751 62),Z4861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4956,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z671,Z6676,Z671,Z671⟩,Z1823,(R u120 Z2872 120)⟩,⟨⟨Z194,(R (R Z5443 u32 32) u96 96),Z194,Z194⟩,⟨(R Z1116 u24 24),(R (R Z7298 u16 16) u80 80),(R Z1116 u24 24),(R Z1116 u24 24)⟩,Z2030,(R u124 Z3102 124)⟩,⟨⟨(R Z376 u24 24),Z5980,(R Z376 u24 24),(R Z376 u24 24)⟩,⟨Z1332,Z7522,Z1332,Z1332⟩,Z2242,Z3613⟩,⟨⟨Z518,(R (R Z6332 u16 16) u80 80),Z518,Z518⟩,(R u93 Z1495 93),(R u113 Z2554 113),Z3852⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5021 u39 39) u103 103),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z774 u80 80),(R (R Z6789 u16 16) u80 80),(R Z774 u80 80),(R Z774 u80 80)⟩,Z1845,(R u113 Z2927 113)⟩,⟨⟨Z269,(R (R Z5533 u32 32) u96 96),Z269,Z269⟩,⟨Z1146,(R (R Z7407 u16 16) u80 80),Z1146,Z1146⟩,(R u109 Z2115 109),Z3325⟩,⟨⟨(R Z405 u80 80),Z6064,(R Z405 u80 80),(R Z405 u80 80)⟩,⟨Z1355,(R Z7654 u24 24),Z1355,Z1355⟩,(R u124 Z2284 124),Z3689⟩,⟨⟨Z548,Z6436,Z548,Z548⟩,(R u29 Z1565 29),(R u113 Z2602 113),Z3883⟩⟩,⟨⟨⟨(R u1 Z103 1),Z5132,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R Z962 u17 17),Z6863,(R Z962 u17 17),(R Z962 u17 17)⟩,Z1863,Z2992⟩,⟨⟨Z292,(R (R Z5626 u39 39) u103 103),Z292,Z292⟩,⟨Z1195,(R (R Z7437 u16 16) u80 80),Z1195,Z1195⟩,Z2176,Z3401⟩,⟨⟨Z472,Z6180,Z472,Z472⟩,Z1394,(R u109 Z2326 109),Z3759⟩,⟨⟨Z573,Z6508,Z573,Z573⟩,(R Z1736 u33 33),(R u120 Z2666 120),(R (R Z4802 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u20 Z160 20),Z5216,(R u20 Z160 20),(R u20 Z160 20)⟩,⟨(R u20 Z1004 20),(R (R Z7074 u16 16) u80 80),(R u20 Z1004 20),(R u20 Z1004 20)⟩,Z1940,(R u124 Z3081 124)⟩,⟨⟨Z328,(R (R Z5718 u32 32) u96 96),Z328,Z328⟩,⟨(R u93 Z1281 93),(R (R Z7466 u16 16) u80 80),(R u93 Z1281 93),(R u93 Z1281 93)⟩,Z2199,Z3465⟩,⟨⟨Z501,Z6268,Z501,Z501⟩,Z1442,(R u113 Z2507 113),Z3810⟩,⟨⟨Z605,Z6580,Z605,Z605⟩,(R (R Z1788 u33 33) u39 39),(R u120 Z2763 120),Z4904⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R Z4971 u39 39) u103 103),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z718 u80 80),(R (R Z6733 u16 16) u80 80),(R Z718 u80 80),(R Z718 u80 80)⟩,Z1827,(R u120 Z2876 120)⟩,⟨⟨(R u65 Z227 65),(R (R Z5455 u32 32) u96 96),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1127,Z7313,Z1127,Z1127⟩,(R (R Z2053 u39 39) u56 56),(R (R u62 (R (R Z3181 u46 46) u61 61) 62) u64 64)⟩,⟨⟨Z382,Z5996,Z382,Z382⟩,⟨Z1341,Z7533,Z1341,Z1341⟩,(R u48 Z2249 48),Z3635⟩,⟨⟨Z525,(R (R Z6344 u16 16) u80 80),Z525,Z525⟩,Z1500,(R u113 Z2558 113),Z3866⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5058,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z903,Z6795,Z903,Z903⟩,Z1850,(R u62 Z2952 62)⟩,⟨⟨Z277,(R (R Z5543 u39 39) u103 103),Z277,Z277⟩,⟨Z1164,(R (R Z7412 u16 16) u80 80),Z1164,Z1164⟩,(R u109 Z2128 109),Z3333⟩,⟨⟨Z429,Z6080,Z429,Z429⟩,⟨Z1359,(R Z7669 u24 24),Z1359,Z1359⟩,(R u109 Z2313 109),Z3710⟩,⟨⟨Z555,(R Z6456 u24 24),Z555,Z555⟩,(R u63 (R u29 Z1569 29) 63),(R u113 Z2612 113),Z4738⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z5141 u32 32) u96 96),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R (R Z983 u81 81) u84 84),Z6887,(R (R Z983 u81 81) u84 84),(R (R Z983 u81 81) u84 84)⟩,Z1867,(R u63 Z3012 63)⟩,⟨⟨Z296,(R (R Z5656 u32 32) u96 96),Z296,Z296⟩,⟨Z1199,(R (R Z7445 u16 16) u80 80),Z1199,Z1199⟩,Z2182,Z3422⟩,⟨⟨Z483,Z6196,Z483,Z483⟩,Z1406,(R u109 Z2364 109),Z3763⟩,⟨⟨Z580,Z6524,Z580,Z580⟩,Z1751,(R u49 Z2693 49),(R (R Z4838 u32 32) u96 96)⟩⟩,⟨⟨⟨Z174,Z5249,Z174,Z174⟩,⟨(R u29 Z1044 29),Z7084,(R u29 Z1044 29),(R u29 Z1044 29)⟩,Z1956,(R u124 Z3086 124)⟩,⟨⟨Z340,(R (R Z5732 u32 32) u96 96),Z340,Z340⟩,⟨(R u93 Z1293 93),(R (R Z7472 u16 16) u80 80),(R u93 Z1293 93),(R u93 Z1293 93)⟩,(R Z2212 u47 47),Z3512⟩,⟨⟨Z505,Z6288,Z505,Z505⟩,(R u29 Z1473 29),(R u113 (R (R Z2521 u81 81) u97 97) 113),Z3816⟩,⟨⟨(R Z613 u80 80),Z6608,(R Z613 u80 80),(R Z613 u80 80)⟩,Z1800,(R u120 Z2773 120),Z4911⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R (R Z5002 u32 32) u96 96),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z722,(R (R (R Z6781 u16 16) u24 24) u80 80),Z722,Z722⟩,Z1831,(R u128 (R u120 Z2881 120) 128)⟩,⟨⟨Z249,(R (R Z5465 u39 39) u103 103),Z249,Z249⟩,⟨Z1134,(R (R (R Z7399 u16 16) u24 24) u80 80),Z1134,Z1134⟩,(R u120 Z2075 120),(R (R u63 (R (R Z3234 u47 47) u61 61) 63) u64 64)⟩,⟨⟨Z392,Z6012,Z392,Z392⟩,⟨Z1345,(R Z7567 u24 24),Z1345,Z1345⟩,(R Z2266 u60 60),Z3644⟩,⟨⟨Z539,(R Z6404 u24 24),Z539,Z539⟩,(R u29 Z1508 29),(R u49 Z2577 49),Z3875⟩⟩,⟨⟨⟨Z88,(R (R Z5091 u32 32) u96 96),Z88,Z88⟩,⟨(R (R Z930 u81 81) u84 84),(R Z6818 u24 24),(R (R Z930 u81 81) u84 84),(R (R Z930 u81 81) u84 84)⟩,Z1855,(R u62 Z2965 62)⟩,⟨⟨Z284,(R (R Z5598 u32 32) u96 96),Z284,Z284⟩,⟨Z1177,(R (R Z7421 u16 16) u80 80),Z1177,Z1177⟩,Z2151,Z3352⟩,⟨⟨(R u65 Z447 65),(R Z6124 u24 24),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1370,Z7748,Z1370,Z1370⟩,(R u109 Z2317 109),Z3725⟩,⟨⟨Z559,(R Z6472 u24 24),Z559,Z559⟩,(R (R Z1604 u96 96) u127 127),(R u113 Z2616 113),(R (R Z4743 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z5157 u39 39) u103 103),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z988 u81 81),(R (R Z6940 u16 16) u80 80),(R Z988 u81 81),(R Z988 u81 81)⟩,Z1871,(R Z3023 u60 60)⟩,⟨⟨Z300,Z5674,Z300,Z300⟩,⟨(R u120 Z1237 120),(R (R Z7454 u16 16) u80 80),(R u120 Z1237 120),(R u120 Z1237 120)⟩,Z2186,Z3452⟩,⟨⟨Z491,Z6216,Z491,Z491⟩,Z1410,(R (R u48 (R (R (R Z2458 u16 16) u46 46) u47 47) 48) u64 64),Z3769⟩,⟨⟨(R Z588 u16 16),Z6544,(R Z588 u16 16),(R Z588 u16 16)⟩,Z1756,Z2731,(R (R Z4850 u32 32) u96 96)⟩⟩,⟨⟨⟨Z182,(R (R Z5261 u32 32) u96 96),Z182,Z182⟩,⟨(R u93 Z1076 93),Z7092,(R u93 Z1076 93),(R u93 Z1076 93)⟩,Z1965,(R u128 (R u124 Z3091 124) 128)⟩,⟨⟨(R Z350 u103 103),Z5768,(R Z350 u103 103),(R Z350 u103 103)⟩,⟨Z1317,(R (R Z7477 u16 16) u80 80),Z1317,Z1317⟩,Z2224,Z3536⟩,⟨⟨Z509,(R (R (R Z6302 u16 16) u24 24) u80 80),Z509,Z509⟩,(R u93 Z1485 93),(R u49 Z2526 49),Z3823⟩,⟨⟨(R Z617 u80 80),Z6636,(R Z617 u80 80),(R Z617 u80 80)⟩,(R (R Z1814 u97 97) u103 103),Z2787,Z4915⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4929 u39 39) u103 103),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u109 (R u93 Z660 93) 109),Z6660,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,Z1820,(R u120 Z2820 120)⟩,⟨⟨(R Z191 u84 84),(R (R Z5420 u32 32) u96 96),(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z1095,(R (R Z7196 u16 16) u80 80),Z1095,Z1095⟩,Z1974,(R u128 (R u124 Z3096 124) 128)⟩,⟨⟨Z357,Z5964,Z357,Z357⟩,⟨Z1328,Z7494,Z1328,Z1328⟩,Z2239,Z3589⟩,⟨⟨Z515,(R (R Z6320 u16 16) u80 80),Z515,Z515⟩,(R u93 Z1491 93),(R u113 Z2550 113),Z3847⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5012,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z771 u80 80),(R (R Z6786 u16 16) u80 80),(R Z771 u80 80),(R Z771 u80 80)⟩,Z1836,(R u128 (R u120 Z2886 120) 128)⟩,⟨⟨Z263,(R (R Z5510 u32 32) u96 96),Z263,Z263⟩,⟨Z1143,(R (R Z7404 u16 16) u80 80),Z1143,Z1143⟩,(R u45 Z2095 45),Z3320⟩,⟨⟨Z402,Z6036,Z402,Z402⟩,⟨Z1352,(R Z7637 u24 24),Z1352,Z1352⟩,(R u124 Z2278 124),Z3661⟩,⟨⟨Z545,Z6424,Z545,Z545⟩,(R u93 Z1534 93),(R u49 Z2588 49),Z3880⟩⟩,⟨⟨⟨(R u1 Z99 1),Z5128,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z936,Z6841,Z936,Z936⟩,Z1860,(R u124 Z2986 124)⟩,⟨⟨Z289,Z5610,Z289,Z289⟩,⟨Z1186,(R (R (R Z7431 u16 16) u24 24) u80 80),Z1186,Z1186⟩,(R Z2159 u46 46),Z3385⟩,⟨⟨Z463,Z6148,Z463,Z463⟩,Z1383,(R u109 Z2322 109),Z3739⟩,⟨⟨Z567,Z6496,Z567,Z567⟩,(R Z1733 u33 33),(R u120 Z2660 120),Z4771⟩⟩,⟨⟨⟨Z146,(R (R Z5211 u32 32) u96 96),Z146,Z146⟩,⟨(R u20 Z998 20),Z7054,(R u20 Z998 20),(R u20 Z998 20)⟩,Z1927,(R u124 Z3035 124)⟩,⟨⟨Z314,(R (R Z5710 u32 32) u96 96),Z314,Z314⟩,⟨(R u29 Z1261 29),(R (R Z7459 u16 16) u80 80),(R u29 Z1261 29),(R u29 Z1261 29)⟩,Z2193,Z3460⟩,⟨⟨Z498,Z6252,Z498,Z498⟩,Z1416,(R u49 Z2499 49),Z3794⟩,⟨⟨Z599,Z6564,Z599,Z599⟩,Z1765,(R u62 Z2752 62),Z4862⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4958 u39 39) u103 103),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z694 u16 16) u46 46),Z6680,(R (R Z694 u16 16) u46 46),(R (R Z694 u16 16) u46 46)⟩,Z1824,(R u120 Z2873 120)⟩,⟨⟨(R u1 Z195 1),Z5444,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1119 u24 24),(R (R Z7301 u16 16) u80 80),(R Z1119 u24 24),(R Z1119 u24 24)⟩,(R u48 Z2041 48),(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨(R (R Z378 u16 16) u24 24),(R Z5984 u24 24),(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨Z1333,Z7524,Z1333,Z1333⟩,(R u48 Z2243 48),Z3620⟩,⟨⟨Z519,(R (R Z6336 u16 16) u80 80),Z519,Z519⟩,(R u93 Z1497 93),(R u113 Z2555 113),Z3854⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5023,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z776,(R (R Z6790 u16 16) u80 80),Z776,Z776⟩,Z1846,(R u113 Z2933 113)⟩,⟨⟨Z270,(R (R (R (R Z5534 u32 32) u39 39) u96 96) u103 103),Z270,Z270⟩,⟨Z1147,(R (R Z7408 u16 16) u80 80),Z1147,Z1147⟩,(R u109 Z2116 109),Z3326⟩,⟨⟨Z406,Z6068,Z406,Z406⟩,⟨Z1356,(R Z7660 u24 24),Z1356,Z1356⟩,(R u124 Z2288 124),Z3690⟩,⟨⟨Z550,Z6440,Z550,Z550⟩,(R u63 (R u29 Z1566 29) 63),(R u113 Z2603 113),Z3884⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z5138 u32 32) u96 96),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z979,Z6866,Z979,Z979⟩,Z1864,(R Z2997 u126 126)⟩,⟨⟨Z293,(R (R Z5653 u32 32) u96 96),Z293,Z293⟩,⟨Z1196,(R (R Z7438 u16 16) u80 80),Z1196,Z1196⟩,Z2177,Z3403⟩,⟨⟨Z475,Z6184,Z475,Z475⟩,Z1395,(R u109 Z2328 109),Z3760⟩,⟨⟨Z574,Z6512,Z574,Z574⟩,(R Z1737 u33 33),(R u124 (R u120 Z2671 120) 124),(R (R Z4805 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u20 Z161 20),(R (R Z5227 u39 39) u103 103),(R u20 Z161 20),(R u20 Z161 20)⟩,⟨(R u20 Z1005 20),(R (R Z7075 u16 16) u80 80),(R u20 Z1005 20),(R u20 Z1005 20)⟩,Z1943,(R u128 (R u124 Z3083 124) 128)⟩,⟨⟨Z329,(R (R Z5719 u32 32) u96 96),Z329,Z329⟩,⟨(R u93 Z1286 93),(R (R Z7468 u16 16) u80 80),(R u93 Z1286 93),(R u93 Z1286 93)⟩,Z2205,Z3467⟩,⟨⟨Z502,Z6272,Z502,Z502⟩,(R u124 Z1443 124),(R u113 Z2508 113),Z3811⟩,⟨⟨Z606,Z6584,Z606,Z606⟩,(R Z1789 u33 33),(R u120 Z2764 120),Z4906⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R (R Z4983 u39 39) u103 103),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z719 u80 80),Z6772,(R Z719 u80 80),(R Z719 u80 80)⟩,Z1828,(R u128 (R u120 Z2877 120) 128)⟩,⟨⟨(R u65 Z233 65),(R (R (R (R Z5456 u32 32) u39 39) u96 96) u103 103),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1128,Z7318,Z1128,Z1128⟩,(R u120 Z2068 120),(R (R u62 (R (R Z3182 u46 46) u61 61) 62) u64 64)⟩,⟨⟨Z385,Z6000,Z385,Z385⟩,⟨Z1342,Z7537,Z1342,Z1342⟩,(R u48 Z2253 48),Z3637⟩,⟨⟨Z530,(R Z6356 u24 24),Z530,Z530⟩,(R u29 Z1505 29),Z2574,Z3868⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5062 u32 32) u96 96),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z926,Z6799,Z926,Z926⟩,Z1851,(R u62 Z2953 62)⟩,⟨⟨Z281,(R (R Z5551 u39 39) u103 103),Z281,Z281⟩,⟨Z1167,(R (R Z7414 u16 16) u80 80),Z1167,Z1167⟩,Z2136,Z3337⟩,⟨⟨(R u65 Z434 65),Z6084,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1360,Z7689,Z1360,Z1360⟩,(R u109 Z2314 109),Z3716⟩,⟨⟨Z556,(R Z6460 u24 24),Z556,Z556⟩,(R u93 Z1590 93),(R u113 Z2613 113),(R (R Z4740 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z5142 u32 32) u96 96),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R (R Z984 u81 81) u84 84),(R (R Z6932 u16 16) u80 80),(R (R Z984 u81 81) u84 84),(R (R Z984 u81 81) u84 84)⟩,Z1868,(R u63 Z3016 63)⟩,⟨⟨Z297,(R (R Z5657 u32 32) u96 96),Z297,Z297⟩,⟨Z1200,(R (R Z7447 u16 16) u80 80),Z1200,Z1200⟩,Z2183,Z3427⟩,⟨⟨Z486,Z6200,Z486,Z486⟩,Z1407,(R u109 Z2421 109),Z3764⟩,⟨⟨Z581,Z6528,Z581,Z581⟩,Z1752,(R u113 Z2708 113),Z4839⟩⟩,⟨⟨⟨Z176,(R (R Z5258 u32 32) u96 96),Z176,Z176⟩,⟨(R u29 Z1057 29),Z7085,(R u29 Z1057 29),(R u29 Z1057 29)⟩,Z1957,(R u124 Z3088 124)⟩,⟨⟨Z343,(R (R Z5753 u39 39) u103 103),Z343,Z343⟩,⟨(R u93 Z1299 93),(R (R Z7474 u16 16) u80 80),(R u93 Z1299 93),(R u93 Z1299 93)⟩,Z2217,Z3521⟩,⟨⟨Z506,(R (R Z6293 u16 16) u80 80),Z506,Z506⟩,(R u29 Z1477 29),(R u49 Z2523 49),Z3818⟩,⟨⟨(R Z614 u80 80),Z6616,(R Z614 u80 80),(R Z614 u80 80)⟩,Z1811,(R u120 Z2776 120),Z4912⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),(R (R Z5003 u32 32) u96 96),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z724,(R (R Z6782 u16 16) u80 80),Z724,Z724⟩,Z1832,(R u120 Z2882 120)⟩,⟨⟨Z250,Z5466,Z250,Z250⟩,⟨Z1138,(R (R Z7400 u16 16) u80 80),Z1138,Z1138⟩,(R (R Z2078 u103 103) u112 112),(R (R u63 (R (R Z3235 u47 47) u61 61) 63) u64 64)⟩,⟨⟨Z395,Z6016,Z395,Z395⟩,⟨Z1347,(R Z7571 u24 24),Z1347,Z1347⟩,Z2270,Z3645⟩,⟨⟨Z541,Z6408,Z541,Z541⟩,(R u62 (R u29 Z1509 29) 62),(R u49 Z2578 49),Z3876⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z5094 u39 39) u103 103),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R (R Z931 u81 81) u84 84),(R Z6819 u24 24),(R (R Z931 u81 81) u84 84),(R (R Z931 u81 81) u84 84)⟩,Z1856,(R Z2970 u60 60)⟩,⟨⟨Z285,(R (R Z5599 u32 32) u96 96),Z285,Z285⟩,⟨Z1179,(R (R (R Z7424 u16 16) u24 24) u80 80),Z1179,Z1179⟩,Z2152,Z3359⟩,⟨⟨Z455,Z6132,Z455,Z455⟩,⟨Z1376,Z7776,Z1376,Z1376⟩,(R u109 Z2318 109),Z3726⟩,⟨⟨Z560,(R Z6476 u24 24),Z560,Z560⟩,Z1712,(R u113 Z2617 113),Z4744⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z5165 u39 39) u103 103),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u20 Z991 20),(R (R Z6944 u16 16) u80 80),(R u20 Z991 20),(R u20 Z991 20)⟩,(R (R Z1894 u33 33) u39 39),(R u124 Z3028 124)⟩,⟨⟨Z302,(R (R Z5680 u39 39) u103 103),Z302,Z302⟩,⟨(R u120 Z1243 120),(R (R Z7455 u16 16) u80 80),(R u120 Z1243 120),(R u120 Z1243 120)⟩,Z2187,Z3454⟩,⟨⟨Z492,Z6220,Z492,Z492⟩,Z1411,(R (R u48 (R (R (R Z2459 u16 16) u46 46) u47 47) 48) u64 64),Z3771⟩,⟨⟨(R Z590 u16 16),Z6548,(R Z590 u16 16),(R Z590 u16 16)⟩,(R Z1760 u97 97),Z2734,(R (R (R (R Z4851 u32 32) u39 39) u96 96) u103 103)⟩⟩,⟨⟨⟨Z185,(R (R Z5262 u32 32) u96 96),Z185,Z185⟩,⟨(R u93 Z1077 93),(R Z7111 u24 24),(R u93 Z1077 93),(R u93 Z1077 93)⟩,Z1969,(R u124 Z3092 124)⟩,⟨⟨(R Z351 u103 103),(R (R Z5789 u39 39) u103 103),(R Z351 u103 103),(R Z351 u103 103)⟩,⟨Z1321,(R (R Z7481 u16 16) u80 80),Z1321,Z1321⟩,Z2235,Z3559⟩,⟨⟨Z510,(R (R (R Z6304 u16 16) u24 24) u80 80),Z510,Z510⟩,(R u93 Z1486 93),(R u49 Z2527 49),Z3824⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z6640,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,(R Z1815 u97 97),(R u63 Z2802 63),Z4922⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z4930,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u109 (R u93 Z663 93) 109),Z6664,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,Z1821,(R (R Z2839 u103 103) u127 127)⟩,⟨⟨(R Z192 u84 84),(R (R Z5423 u39 39) u103 103),(R Z192 u84 84),(R Z192 u84 84)⟩,⟨Z1105,(R (R Z7200 u16 16) u80 80),Z1105,Z1105⟩,Z1975,(R u128 (R u124 Z3097 124) 128)⟩,⟨⟨Z360,Z5968,Z360,Z360⟩,⟨Z1329,(R Z7505 u24 24),Z1329,Z1329⟩,Z2240,Z3591⟩,⟨⟨Z516,(R (R Z6324 u16 16) u80 80),Z516,Z516⟩,(R u93 Z1492 93),(R u113 Z2551 113),Z3848⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5013 u39 39) u103 103),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z772 u80 80),(R (R Z6787 u16 16) u80 80),(R Z772 u80 80),(R Z772 u80 80)⟩,Z1837,(R u120 Z2889 120)⟩,⟨⟨Z264,(R (R Z5521 u32 32) u96 96),Z264,Z264⟩,⟨Z1144,(R (R Z7405 u16 16) u80 80),Z1144,Z1144⟩,(R u45 Z2096 45),Z3323⟩,⟨⟨(R Z403 u80 80),(R Z6056 u24 24),(R Z403 u80 80),(R Z403 u80 80)⟩,⟨Z1353,(R Z7643 u24 24),Z1353,Z1353⟩,(R u124 Z2282 124),Z3665⟩,⟨⟨Z546,Z6428,Z546,Z546⟩,Z1553,(R u49 Z2589 49),Z3881⟩⟩,⟨⟨⟨(R u1 Z100 1),Z5129,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u20 Z941 20),Z6849,(R u20 Z941 20),(R u20 Z941 20)⟩,Z1861,(R u124 Z2987 124)⟩,⟨⟨Z290,Z5611,Z290,Z290⟩,⟨Z1190,(R (R (R Z7432 u16 16) u24 24) u80 80),Z1190,Z1190⟩,Z2170,Z3395⟩,⟨⟨Z466,Z6152,Z466,Z466⟩,Z1388,(R u109 Z2323 109),Z3756⟩,⟨⟨Z568,Z6500,Z568,Z568⟩,(R Z1734 u33 33),(R u124 Z2662 124),(R (R Z4773 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u20 Z158 20),(R (R Z5214 u39 39) u103 103),(R u20 Z158 20),(R u20 Z158 20)⟩,⟨(R u20 Z999 20),(R (R Z7068 u16 16) u80 80),(R u20 Z999 20),(R u20 Z999 20)⟩,Z1936,(R Z3051 u127 127)⟩,⟨⟨(R Z322 u39 39),(R (R Z5711 u32 32) u96 96),(R Z322 u39 39),(R Z322 u39 39)⟩,⟨(R u29 Z1266 29),(R (R Z7461 u16 16) u80 80),(R u29 Z1266 29),(R u29 Z1266 29)⟩,Z2197,Z3462⟩,⟨⟨Z499,Z6256,Z499,Z499⟩,(R u20 Z1421 20),(R u49 (R (R Z2505 u17 17) u33 33) 49),Z3795⟩,⟨⟨Z600,Z6572,Z600,Z600⟩,(R (R Z1786 u33 33) u39 39),(R u62 Z2754 62),(R (R Z4868 u39 39) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4960,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z695 u16 16) u46 46),Z6692,(R (R Z695 u16 16) u46 46),(R (R Z695 u16 16) u46 46)⟩,Z1825,(R u128 (R u120 Z2874 120) 128)⟩,⟨⟨(R u1 Z207 1),(R (R Z5446 u39 39) u103 103),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1120,(R (R Z7305 u16 16) u80 80),Z1120,Z1120⟩,(R u48 Z2045 48),(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z5988,(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨Z1335,Z7525,Z1335,Z1335⟩,Z2246,Z3632⟩,⟨⟨Z522,(R (R Z6340 u16 16) u80 80),Z522,Z522⟩,(R u93 Z1498 93),(R u113 Z2556 113),Z3855⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5029 u39 39) u103 103),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z883,(R (R Z6791 u16 16) u80 80),Z883,Z883⟩,Z1847,Z2942⟩,⟨⟨Z275,(R (R Z5535 u32 32) u96 96),Z275,Z275⟩,⟨Z1148,(R (R Z7409 u16 16) u80 80),Z1148,Z1148⟩,(R u109 Z2121 109),Z3327⟩,⟨⟨(R u1 Z408 1),Z6074,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1357,(R Z7667 u24 24),Z1357,Z1357⟩,(R Z2290 u112 112),Z3691⟩,⟨⟨Z551,Z6444,Z551,Z551⟩,(R u29 Z1567 29),(R u113 Z2604 113),Z3885⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z5139 u32 32) u96 96),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z980,Z6867,Z980,Z980⟩,Z1865,Z2999⟩,⟨⟨Z294,(R (R Z5654 u32 32) u96 96),Z294,Z294⟩,⟨Z1197,(R (R Z7442 u16 16) u80 80),Z1197,Z1197⟩,Z2179,Z3413⟩,⟨⟨Z478,(R Z6188 u24 24),Z478,Z478⟩,Z1400,(R u109 Z2360 109),Z3761⟩,⟨⟨Z575,Z6516,Z575,Z575⟩,Z1749,(R u49 Z2682 49),(R (R Z4827 u32 32) u96 96)⟩⟩,⟨⟨⟨Z163,(R (R Z5236 u32 32) u96 96),Z163,Z163⟩,⟨(R u20 Z1009 20),(R (R Z7076 u16 16) u80 80),(R u20 Z1009 20),(R u20 Z1009 20)⟩,Z1951,(R u128 (R u124 Z3084 124) 128)⟩,⟨⟨Z331,(R (R (R (R Z5725 u32 32) u39 39) u96 96) u103 103),Z331,Z331⟩,⟨(R u93 Z1287 93),(R (R Z7469 u16 16) u80 80),(R u93 Z1287 93),(R u93 Z1287 93)⟩,Z2209,Z3501⟩,⟨⟨Z503,Z6280,Z503,Z503⟩,(R u124 Z1449 124),(R u113 Z2511 113),Z3813⟩,⟨⟨Z611,Z6592,Z611,Z611⟩,(R (R Z1791 u33 33) u39 39),Z2770,Z4908⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R (R Z4991 u32 32) u96 96),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z720 u80 80),(R (R Z6779 u16 16) u80 80),(R Z720 u80 80),(R Z720 u80 80)⟩,Z1829,(R u120 Z2879 120)⟩,⟨⟨Z244,(R (R Z5457 u32 32) u96 96),Z244,Z244⟩,⟨Z1132,Z7377,Z1132,Z1132⟩,Z2069,(R u62 (R (R Z3183 u46 46) u61 61) 62)⟩,⟨⟨Z386,Z6004,Z386,Z386⟩,⟨Z1343,Z7546,Z1343,Z1343⟩,(R u48 Z2255 48),Z3639⟩,⟨⟨Z531,Z6360,Z531,Z531⟩,(R u29 Z1506 29),Z2575,Z3873⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5065 u39 39) u103 103),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z927,(R Z6806 u24 24),Z927,Z927⟩,Z1853,(R u62 Z2963 62)⟩,⟨⟨Z282,(R (R Z5560 u39 39) u103 103),Z282,Z282⟩,⟨(R Z1169 u24 24),(R (R Z7415 u16 16) u80 80),(R Z1169 u24 24),(R Z1169 u24 24)⟩,Z2140,Z3339⟩,⟨⟨(R u65 Z441 65),Z6092,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1368,Z7707,Z1368,Z1368⟩,(R u109 Z2315 109),Z3719⟩,⟨⟨Z557,(R Z6464 u24 24),Z557,Z557⟩,(R u93 Z1591 93),(R u113 Z2614 113),Z4741⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z5149 u39 39) u103 103),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R (R Z985 u81 81) u84 84),(R (R Z6937 u16 16) u80 80),(R (R Z985 u81 81) u84 84),(R (R Z985 u81 81) u84 84)⟩,Z1869,(R u63 Z3017 63)⟩,⟨⟨Z298,(R (R Z5664 u39 39) u103 103),Z298,Z298⟩,⟨Z1230,(R (R Z7451 u16 16) u80 80),Z1230,Z1230⟩,Z2184,Z3434⟩,⟨⟨Z488,Z6208,Z488,Z488⟩,Z1408,(R (R u48 (R (R Z2456 u46 46) u47 47) 48) u64 64),Z3765⟩,⟨⟨Z585,Z6536,Z585,Z585⟩,Z1753,(R u113 Z2719 113),(R (R Z4841 u39 39) u103 103)⟩⟩,⟨⟨⟨Z178,(R (R Z5259 u32 32) u96 96),Z178,Z178⟩,⟨(R Z1065 u17 17),Z7086,(R Z1065 u17 17),(R Z1065 u17 17)⟩,Z1962,(R u128 (R u124 Z3089 124) 128)⟩,⟨⟨(R Z348 u103 103),Z5754,(R Z348 u103 103),(R Z348 u103 103)⟩,⟨Z1307,(R (R Z7475 u16 16) u80 80),Z1307,Z1307⟩,Z2220,Z3528⟩,⟨⟨Z507,(R (R Z6296 u16 16) u80 80),Z507,Z507⟩,(R (R u29 Z1483 29) u61 61),(R u49 Z2524 49),Z3820⟩,⟨⟨Z615,Z6620,Z615,Z615⟩,(R (R Z1812 u97 97) u103 103),Z2779,(R (R Z4913 u39 39) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),(R (R (R (R Z5004 u32 32) u39 39) u96 96) u103 103),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z747 u16 16) u47 47),(R (R Z6783 u16 16) u80 80),(R (R Z747 u16 16) u47 47),(R (R Z747 u16 16) u47 47)⟩,Z1833,(R u128 (R u120 Z2883 120) 128)⟩,⟨⟨Z259,Z5467,Z259,Z259⟩,⟨Z1139,(R (R Z7401 u16 16) u80 80),Z1139,Z1139⟩,Z2083,Z3317⟩,⟨⟨Z398,Z6020,Z398,Z398⟩,⟨Z1348,(R Z7572 u24 24),Z1348,Z1348⟩,(R u124 Z2271 124),Z3647⟩,⟨⟨Z542,Z6412,Z542,Z542⟩,(R u62 (R u29 Z1510 29) 62),(R u49 Z2579 49),Z3877⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z5107 u39 39) u103 103),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R (R Z932 u81 81) u84 84),(R Z6820 u24 24),(R (R Z932 u81 81) u84 84),(R (R Z932 u81 81) u84 84)⟩,Z1857,(R u124 Z2975 124)⟩,⟨⟨Z286,(R (R (R (R Z5600 u32 32) u39 39) u96 96) u103 103),Z286,Z286⟩,⟨Z1180,(R (R (R Z7425 u16 16) u24 24) u80 80),Z1180,Z1180⟩,Z2156,Z3372⟩,⟨⟨Z459,Z6136,Z459,Z459⟩,⟨Z1380,Z7821,Z1380,Z1380⟩,(R u109 Z2319 109),Z3729⟩,⟨⟨Z562,(R Z6480 u24 24),Z562,Z562⟩,Z1723,Z2628,Z4745⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z5166 u39 39) u103 103),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u20 Z992 20),(R Z6959 u24 24),(R u20 Z992 20),(R u20 Z992 20)⟩,(R u109 Z1905 109),(R u124 Z3029 124)⟩,⟨⟨Z305,(R (R Z5681 u39 39) u103 103),Z305,Z305⟩,⟨(R (R Z1248 u84 84) u96 96),(R (R Z7456 u16 16) u80 80),(R (R Z1248 u84 84) u96 96),(R (R Z1248 u84 84) u96 96)⟩,Z2188,Z3455⟩,⟨⟨Z495,Z6224,Z495,Z495⟩,Z1412,(R (R u48 (R (R Z2461 u16 16) u46 46) 48) u64 64),Z3773⟩,⟨⟨(R Z591 u16 16),Z6552,(R Z591 u16 16),(R Z591 u16 16)⟩,(R Z1761 u97 97),(R u62 Z2742 62),(R (R Z4852 u32 32) u96 96)⟩⟩,⟨⟨⟨(R Z188 u84 84),(R (R Z5269 u39 39) u103 103),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R u93 Z1082 93),(R (R Z7188 u16 16) u80 80),(R u93 Z1082 93),(R u93 Z1082 93)⟩,Z1971,(R u124 Z3093 124)⟩,⟨⟨(R Z352 u103 103),(R (R Z5817 u39 39) u103 103),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1322,(R (R Z7484 u16 16) u80 80),Z1322,Z1322⟩,Z2236,Z3566⟩,⟨⟨Z511,(R (R Z6308 u16 16) u80 80),Z511,Z511⟩,(R u93 Z1488 93),(R u49 Z2528 49),Z3830⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z6644,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,(R (R Z1817 u97 97) u103 103),(R u63 Z2805 63),Z4925⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22813 ok22813)
