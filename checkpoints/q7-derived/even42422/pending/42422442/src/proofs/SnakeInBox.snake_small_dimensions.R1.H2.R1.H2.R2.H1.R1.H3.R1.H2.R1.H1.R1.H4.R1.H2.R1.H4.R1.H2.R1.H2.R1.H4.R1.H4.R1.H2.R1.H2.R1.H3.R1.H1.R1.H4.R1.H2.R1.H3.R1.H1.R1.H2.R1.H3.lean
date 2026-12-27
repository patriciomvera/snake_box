import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1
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
private def s23895 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 9371657643955939688476) (lf 57349) (lf 57349)) (node (lf 130303739076749) (lf 7896125297933001785398) (lf 130303739076749) (lf 130303739076749)) (node (lf 1728667) (lf 1071965573368102982) (lf 1728667) (lf 1728667)) (lf 3408153)) (node (node (lf 11342520455) (lf 1080962877219045406) (lf 11342520455) (lf 11342520455)) (node (lf 450613) (lf 1144037459110920270) (lf 450613) (lf 450613)) (node (lf 15369543845) (lf 140746615816200) (lf 15369543845) (lf 15369543845)) (lf 3449251)) (node (node (lf 99516339626117) (lf 8264952085320225423400) (lf 99516339626117) (lf 99516339626117)) (node (lf 140750441922748) (lf 140754333827084) (lf 140750441922748) (lf 140750441922748)) (node (lf 140203907735787) (lf 882786895388868628) (lf 140203907735787) (lf 140203907735787)) (lf 107213658636328)) (node (node (lf 88255274414894044227608610) (lf 1080981569856520236) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 990904631520952460) (lf 1130512369127571492) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 2007257) (lf 140751985213476) (lf 2007257) (lf 2007257)) (lf 954868685058244672))) (node (node (node (lf 1335443) (lf 8264961085922410414108) (lf 1335443) (lf 1335443)) (node (lf 855780147877691534) (lf 9371846814931498893376) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1040481) (lf 17181925456) (lf 1040481) (lf 1040481)) (lf 3309863)) (node (node (lf 9887797121270128132100) (lf 1080969474288910366) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 1564827) (lf 1130484879457419272) (lf 1564827) (lf 1564827)) (node (lf 16577781927) (lf 1153011673955860492) (lf 16577781927) (lf 16577781927)) (lf 810737553593761820)) (node (node (lf 118208171532435) (lf 7822320299542938452008) (lf 118208171532435) (lf 118208171532435)) (node (lf 125908377247941) (lf 1071941932995690510) (lf 125908377247941) (lf 125908377247941)) (node (lf 17248952557) (lf 140747421122580) (lf 17248952557) (lf 17248952557)) (lf 918841537910636588)) (node (node (lf 1368103) (lf 918829986730311726) (lf 1368103) (lf 1368103)) (node (lf 16309199059) (lf 91269867634726) (lf 16309199059) (lf 16309199059)) (node (lf 9335178535360133824700) (lf 108857020432432) (lf 9335178535360133824700) (lf 9335178535360133824700)) (lf 131954818703432))) (node (node (node (lf 10000375941) (lf 6346436652957855711262) (lf 10000375941) (lf 10000375941)) (node (lf 16308953267) (lf 9298122889031309770816) (lf 16308953267) (lf 16308953267)) (node (lf 827427) (lf 140754334629998) (lf 827427) (lf 827427)) (lf 3195205)) (node (node (lf 9961593105864873598986) (lf 1144001175227056158) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 8389107741) (lf 1062934733338279944) (lf 8389107741) (lf 8389107741)) (node (lf 7449976939) (lf 6051198666989325418510) (lf 7449976939) (lf 7449976939)) (lf 1144003926019784732)) (node (node (lf 1286299) (lf 9298167911833444024360) (lf 1286299) (lf 1286299)) (node (lf 8486466154191170060422) (lf 138003206012948) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16980549813) (lf 972886381230080022) (lf 16980549813) (lf 16980549813)) (lf 107214061289518)) (node (node (lf 8486322021408760414342) (lf 9371765743541136310324) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 8117540287063797563540) (lf 10402529328) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 17249050849) (lf 1071975471724216388) (lf 17249050849) (lf 17249050849)) (lf 123151745400867))) (node (node (node (lf 9597689991) (lf 774706002561171486) (lf 9597689991) (lf 9597689991)) (node (lf 1098981675319459988) (lf 9371954905720602493000) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 1990819) (lf 738665108900970504) (lf 1990819) (lf 1990819)) (lf 3408225)) (node (node (lf 12013707411) (lf 7822194198753371848744) (lf 12013707411) (lf 12013707411)) (node (lf 4228309039) (lf 85221546786828) (lf 4228309039) (lf 4228309039)) (node (lf 139104396091597) (lf 972886380693209102) (lf 139104396091597) (lf 139104396091597)) (lf 131954482855966)) (node (node (lf 1581215) (lf 7527136367765052981292) (lf 1581215) (lf 1581215)) (node (lf 15772262603) (lf 891797948437413910) (lf 15772262603) (lf 15772262603)) (node (lf 17114783927) (lf 1062939679261065252) (lf 17114783927) (lf 17114783927)) (lf 900827140072210486)) (node (node (lf 11342749833) (lf 9371909858729212428340) (lf 11342749833) (lf 11342749833)) (node (lf 119311441764553) (lf 138001863278660) (lf 119311441764553) (lf 119311441764553)) (node (lf 3514795) (lf 1108015265201700972) (lf 3514795) (lf 3514795)) (lf 131956429054048)))) (node (node (node (node (lf 77978150488493595035746308) (lf 7527028272577902870556) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1062952877763674252) (lf 1144014369366589494) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 15101305045) (lf 1130538759688732742) (lf 15101305045) (lf 15101305045)) (lf 3473693)) (node (node (lf 13490266249) (lf 7527091324072197799966) (lf 13490266249) (lf 13490266249)) (node (lf 4362510377) (lf 9371954912317672259668) (lf 4362510377) (lf 4362510377)) (node (lf 7449927719) (lf 140751984984072) (lf 7449927719) (lf 7449927719)) (lf 3391869)) (node (node (lf 954848892909928580) (lf 7379517376979811090472) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1630403) (lf 747682759824424974) (lf 1630403) (lf 1630403)) (node (lf 140203907735727) (lf 140747420860436) (lf 140203907735727) (lf 140203907735727)) (lf 131952670957608)) (node (node (lf 99517413531813) (lf 8264952088618760306734) (lf 99517413531813) (lf 99517413531813)) (node (lf 1062970472097415308) (lf 1130533259848810532) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 2089211) (lf 140748628820006) (lf 2089211) (lf 2089211)) (lf 1008911876090257472))) (node (node (node (lf 872488965) (lf 9298023790048298139676) (lf 872488965) (lf 872488965)) (node (lf 1071961176664227982) (lf 1080976073640476736) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 712735) (lf 138004682965102) (lf 712735) (lf 712735)) (lf 3178801)) (node (node (lf 11610988677) (lf 8265042151815214858270) (lf 11610988677) (lf 11610988677)) (node (lf 2056371) (lf 747682759421771784) (lf 2056371) (lf 2056371)) (node (lf 16175128745) (lf 1098955282677366796) (lf 16175128745) (lf 16175128745)) (lf 900827138327379996)) (node (node (lf 118209782210711) (lf 9371846801737359360040) (lf 118209782210711) (lf 118209782210711)) (node (lf 7822338331541218279556) (lf 698140415546802196) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7852679219) (lf 1153055654958497812) (lf 7852679219) (lf 7852679219)) (lf 1008900885470511148)) (node (node (lf 88859811120682653817520134) (lf 131953072914478) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1744981) (lf 1062940781927301158) (lf 1744981) (lf 1744981)) (node (lf 1153061709118619838) (lf 14496170032) (lf 1153061709118619838) (lf 1153061709118619838)) (lf 112161125417036))) (node (node (node (lf 13221666949) (lf 7084306415907579953182) (lf 13221666949) (lf 13221666949)) (node (lf 3557072917) (lf 1135039060378615872) (lf 3557072917) (lf 3557072917)) (node (lf 1925349) (lf 630578719991365640) (lf 1925349) (lf 1925349)) (lf 3162439)) (node (node (lf 11745353871) (lf 1080981568916996126) (lf 11745353871) (lf 11745353871)) (node (lf 16980123837) (lf 1107970729612066824) (lf 16980123837) (lf 16980123837)) (node (lf 9224444023324234301610) (lf 738668407435853838) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 819741998096760862)) (node (node (lf 1286173) (lf 6641611587432091074604) (lf 1286173) (lf 1286173)) (node (lf 40136939708425) (lf 1130534358286712852) (lf 40136939708425) (lf 40136939708425)) (node (lf 139104664461525) (lf 140751985098774) (lf 139104664461525) (lf 139104664461525)) (lf 864790095440904244)) (node (node (lf 2751782949) (lf 9371810779537410097204) (lf 2751782949) (lf 2751782949)) (node (lf 9003002018649834291348) (lf 129752774836272) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 17248952545) (lf 1153051260133146692) (lf 17248952545) (lf 17248952545)) (lf 138549404860494))) (node (node (node (lf 10134610055) (lf 6641611579735509680158) (lf 10134610055) (lf 10134610055)) (node (lf 7986405399) (lf 1144026463994495052) (lf 7986405399) (lf 7986405399)) (node (lf 7852564549) (lf 972868788104249352) (lf 7852564549) (lf 7852564549)) (lf 3244397)) (node (node (lf 7748434236364146507923) (lf 7379481348182792060968) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12953575583) (lf 891797947766325260) (lf 12953575583) (lf 12953575583)) (node (lf 139104127590573) (lf 140751985033230) (lf 139104127590573) (lf 139104127590573)) (lf 1144001175226966046)) (node (node (lf 1843393) (lf 900814488709169196) (lf 1843393) (lf 1843393)) (node (lf 59928820162629) (lf 118757658902550) (lf 59928820162629) (lf 59928820162629)) (node (lf 140204310421719) (lf 7305793448880598712356) (lf 140204310421719) (lf 140204310421719)) (lf 1008913531129298998)) (node (node (lf 11611234443) (lf 9372080995515052818484) (lf 11611234443) (lf 11611234443)) (node (lf 14564384969) (lf 1130533261996294212) (lf 14564384969) (lf 14564384969)) (node (lf 3227913) (lf 140753998905462) (lf 3227913) (lf 3227913)) (lf 1135030264486920288)))) (node (node (node (node (lf 1597573) (lf 7379472334386467536924) (lf 1597573) (lf 1597573)) (node (lf 61026184060971) (lf 9298167919530025418806) (lf 61026184060971) (lf 61026184060971)) (node (lf 14832804045) (lf 16846094416) (lf 14832804045) (lf 14832804045)) (lf 3195173)) (node (node (lf 7453250302387237781643) (lf 1080963976730689566) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1414164371881738282) (lf 1144046261109768278) (lf 1414164371881738282) (lf 1414164371881738282)) (node (lf 1958119) (lf 972858892767887372) (lf 1958119) (lf 1958119)) (lf 3539325)) (node (node (lf 1237015) (lf 1080963977401778216) (lf 1237015) (lf 1237015)) (node (lf 46734412161093) (lf 882790748645785614) (lf 46734412161093) (lf 46734412161093)) (node (lf 9372026984762366017710) (lf 8707745989688981749780) (lf 9372026984762366017710) (lf 9372026984762366017710)) (lf 783720904101576748)) (node (node (lf 99517413499013) (lf 8264961095818015064110) (lf 99517413499013) (lf 99517413499013)) (node (lf 61028197523471) (lf 140748495478820) (lf 61028197523471) (lf 61028197523471)) (node (lf 1711436585663037500) (lf 1153030367398641702) (lf 1711436585663037500) (lf 1711436585663037500)) (lf 131954483134528))) (node (node (node (lf 1409392645) (lf 131951864954908) (lf 1409392645) (lf 1409392645)) (node (lf 35737416605737) (lf 1135012667535769664) (lf 35737416605737) (lf 35737416605737)) (node (lf 1843297) (lf 1130534364192292972) (lf 1843297) (lf 1843297)) (lf 3277107)) (node (node (lf 13758734477) (lf 7896125284738862252062) (lf 13758734477) (lf 13758734477)) (node (lf 1548349) (lf 882790748243132424) (lf 1548349) (lf 1548349)) (node (lf 16175112361) (lf 891789697402585100) (lf 16175112361) (lf 16175112361)) (lf 954852741669879836)) (node (node (lf 963870386419851410) (lf 9298077839840896450600) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 1630279) (lf 747682760227078164) (lf 1630279) (lf 1630279)) (node (lf 68727329169461) (lf 972867689532129302) (lf 68727329169461) (lf 68727329169461)) (lf 1144008874291871788)) (node (node (lf 127005338443943) (lf 9298167915131978907694) (lf 127005338443943) (lf 127005338443943)) (node (lf 1531287650685190164) (lf 1098969578946330662) (lf 1531287650685190164) (lf 1531287650685190164)) (node (lf 141304359002337) (lf 130856380121136) (lf 141304359002337) (lf 141304359002337)) (lf 131955086876748))) (node (node (node (lf 1543577607) (lf 7895963155152276619294) (lf 1543577607) (lf 1543577607)) (node (lf 99517816152213) (lf 963880277192065096) (lf 99517816152213) (lf 99517816152213)) (node (lf 1925351) (lf 666607517010395144) (lf 1925351) (lf 1925351)) (lf 3342663)) (node (node (lf 9597722761) (lf 1144046257351671838) (lf 9597722761) (lf 9597722761)) (node (lf 12684992669) (lf 698136016963354636) (lf 12684992669) (lf 12684992669)) (node (lf 13429720636300764741676) (lf 8781388847497343172622) (lf 13429720636300764741676) (lf 13429720636300764741676)) (lf 86866653634590)) (node (node (lf 10537312397) (lf 8264925065921484406828) (lf 10537312397) (lf 10537312397)) (node (lf 110514274869385) (lf 140754333892628) (lf 110514274869385) (lf 110514274869385)) (node (lf 2023543) (lf 972868789983297572) (lf 2023543) (lf 2023543)) (lf 954862087988478004)) (node (node (lf 2751782921) (lf 1080976072835170356) (lf 2751782921) (lf 2751782921)) (node (lf 119311441649815) (lf 138005084799024) (lf 119311441649815) (lf 119311441649815)) (node (lf 3162371) (lf 1071975471858434118) (lf 3162371) (lf 3162371)) (lf 963886874261880899))) (node (node (node (lf 13355901063) (lf 8264925058224903012382) (lf 13355901063) (lf 13355901063)) (node (lf 855784546461073558) (lf 1144046260438679628) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 2007269) (lf 118756382998536) (lf 2007269) (lf 2007269)) (lf 3244399)) (node (node (lf 1946329093) (lf 8264925063722461151272) (lf 1946329093) (lf 1946329093)) (node (lf 17114325175) (lf 1062934733606715404) (lf 17114325175) (lf 17114325175)) (node (lf 8855504637150434525356) (lf 972859992816402452) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 783718705078321192)) (node (node (lf 417827) (lf 1080976072298299436) (lf 417827) (lf 417827)) (node (lf 1495239061920055308) (lf 1107970730551590934) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 9372058511608756486326) (lf 972886382169604132) (lf 9372058511608756486326) (lf 9372058511608756486326)) (lf 1135007172595253302)) (node (node (lf 15771984011) (lf 7822284278442500816950) (lf 15771984011) (lf 15771984011)) (node (lf 15101272265) (lf 140750642962500) (lf 15101272265) (lf 15101272265)) (lf 3195149) (lf 138554572824700)))) (node (node (node (node (lf 1597575) (lf 783712102304301084) (lf 1597575) (lf 1597575)) (node (lf 61026049777679) (lf 7896107289032050409536) (lf 61026049777679) (lf 61026049777679)) (node (lf 14832738461) (lf 138004682096720) (lf 14832738461) (lf 14832738461)) (lf 3326245)) (node (node (lf 42333143932933) (lf 864777995108745246) (lf 42333143932933) (lf 42333143932933)) (node (lf 1548443) (lf 698134917183275016) (lf 1548443) (lf 1548443)) (node (lf 16577847527) (lf 7305649320498383061004) (lf 16577847527) (lf 16577847527)) (lf 878288799225069596)) (node (node (lf 5838725143) (lf 1080969474959999016) (lf 5838725143) (lf 5838725143)) (node (lf 97926681115943859833552900) (lf 85221681266702) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1144045712696983726) (lf 118757188567060) (lf 1144045712696983726) (lf 1144045712696983726)) (lf 819749701120606252)) (node (node (lf 8412526040113757855906) (lf 8265006131814288850990) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 53331750395977) (lf 882796796832153638) (lf 53331750395977) (lf 53331750395977)) (node (lf 9445872513900345131228) (lf 1153052357631524902) (lf 9445872513900345131228) (lf 9445872513900345131228)) (lf 109964249645128))) (node (node (node (lf 9463472261) (lf 1080980469271134236) (lf 9463472261) (lf 9463472261)) (node (lf 12282405043) (lf 1080980471687053376) (lf 12282405043) (lf 12282405043)) (node (lf 17248821465) (lf 140753327317100) (lf 17248821465) (lf 17248821465)) (lf 3408193)) (node (node (lf 25840603750411) (lf 954849988058923038) (lf 25840603750411) (lf 25840603750411)) (node (lf 4094074909) (lf 85221278613512) (lf 4094074909) (lf 4094074909)) (node (lf 1974441) (lf 118756651696140) (lf 1974441) (lf 1974441)) (lf 131952335355932)) (node (node (lf 188437) (lf 1144006672785195048) (lf 188437) (lf 188437)) (node (lf 98531217821735768159698950) (lf 891797948303196180) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16443662517) (lf 1062931982679670806) (lf 16443662517) (lf 16443662517)) (lf 900827139535339566)) (node (node (lf 127005875364007) (lf 819754093462863924) (lf 127005875364007) (lf 127005875364007)) (node (lf 119311307415701) (lf 107762541953072) (lf 119311307415701) (lf 119311307415701)) (node (lf 17249067201) (lf 1153030369411907652) (lf 17249067201) (lf 17249067201)) (lf 1144026466477916236))) (node (node (node (lf 2617368583) (lf 6420241643651337650206) (lf 2617368583) (lf 2617368583)) (node (lf 1098981675319574692) (lf 8265096218100487585864) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 1990891) (lf 675614716265152520) (lf 1990891) (lf 1990891)) (lf 3244369)) (node (node (lf 9530605704) (lf 7084324435803647606824) (lf 9530605704) (lf 9530605704)) (node (lf 4362592311) (lf 738675560435449868) (lf 4362592311) (lf 4362592311)) (node (lf 139104127639725) (lf 118756785651726) (lf 139104127639725) (lf 139104127639725)) (lf 1008895937332641822)) (node (node (lf 855771350710796430) (lf 8264952087519248678956) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 119310502109321) (lf 85222217875478) (lf 119310502109321) (lf 119310502109321)) (node (lf 16577880279) (lf 1153012775078117412) (lf 16577880279) (lf 16577880279)) (lf 131953476263988)) (node (node (lf 3288670217) (lf 1144013269854961716) (lf 3288670217) (lf 3288670217)) (node (lf 972895731106496662) (lf 17181925424) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 3227907) (lf 130856380121168) (lf 3227907) (lf 3227907)) (lf 131955624009812))) (node (node (node (lf 4899020807) (lf 7084360459103108497438) (lf 4899020807) (lf 4899020807)) (node (lf 1107989974220062870) (lf 131955757334606) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 15906676933) (lf 972886380290555912) (lf 15906676933) (lf 15906676933)) (lf 3482023)) (node (node (lf 46732801187861) (lf 7084360464600666636328) (lf 46732801187861) (lf 46732801187861)) (node (lf 1581121) (lf 1098963530625744908) (lf 1581121) (lf 1581121)) (node (lf 1957999) (lf 738671705970737172) (lf 1957999) (lf 1957999)) (lf 900827139132686376)) (node (node (lf 1466531) (lf 1008900880974069804) (lf 1466531) (lf 1466531)) (node (lf 130306960629957) (lf 90170355744804) (lf 130306960629957) (lf 130306960629957)) (node (lf 2105591) (lf 118758262308900) (lf 2105591) (lf 2105591)) (lf 900827140743299136)) (node (node (lf 59926672416781) (lf 7896107283534492270646) (lf 59926672416781) (lf 59926672416781)) (node (lf 2056413) (lf 118760544624710) (lf 2056413) (lf 2056413)) (lf 3162383) (lf 1144052856904466556))))) (node (node (node (node (node (lf 90117) (lf 6641584557038233780252) (lf 90117) (lf 90117)) (node (lf 846771849111306380) (lf 1080976072969388086) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 2056395) (lf 1130534361642156102) (lf 2056395) (lf 2056395)) (lf 3375389)) (node (node (lf 13490004103) (lf 9371756724247253647390) (lf 13490004103) (lf 13490004103)) (node (lf 4362526761) (lf 139654083887182) (lf 4362526761) (lf 4362526761)) (node (lf 1892455) (lf 1062968268442927112) (lf 1892455) (lf 1892455)) (lf 3187075)) (node (node (lf 117108525670533) (lf 1080962877890134056) (lf 117108525670533) (lf 117108525670533)) (node (lf 565315) (lf 698139315632504846) (lf 565315) (lf 565315)) (node (lf 132507192090799) (lf 891794094777827348) (lf 132507192090799) (lf 132507192090799)) (lf 954870334661230632)) (node (node (lf 88255274378863047984037892) (lf 1080987067414741036) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1062962225558880396) (lf 118758262923300) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 2105561) (lf 118758396264486) (lf 2105561) (lf 2105561)) (lf 963875884313002048))) (node (node (node (lf 1597587) (lf 7896071240443822080028) (lf 1597587) (lf 1597587)) (node (lf 1071961176664260774) (lf 918839882334961728) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 794655) (lf 129756868862060) (lf 794655) (lf 794655)) (lf 3326247)) (node (node (lf 9887797121271134789636) (lf 9298023791147809767454) (lf 9887797121271134789636) (lf 9887797121271134789636)) (node (lf 2056383) (lf 698140414741495816) (lf 2056383) (lf 2056383)) (node (lf 15503777959) (lf 891789696731316236) (lf 15503777959) (lf 15503777959)) (lf 819744752848519196)) (node (node (lf 118209782145171) (lf 7896107275837910876200) (lf 118209782145171) (lf 118209782145171)) (node (lf 117111747289221) (lf 1130534357884059662) (lf 117111747289221) (lf 117111747289221)) (node (lf 140753663541484) (lf 140751985082388) (lf 140753663541484) (lf 140753663541484)) (lf 94568939372588)) (node (node (lf 30239724216359) (lf 1080976072432517166) (lf 30239724216359) (lf 30239724216359)) (node (lf 14295916691) (lf 137999850012710) (lf 14295916691) (lf 14295916691)) (node (lf 141304358953199) (lf 118760543928368) (lf 141304358953199) (lf 141304358953199)) (lf 1135017070347386952))) (node (node (node (lf 11074117765) (lf 6420223629252828135454) (lf 11074117765) (lf 11074117765)) (node (lf 16308920467) (lf 1080987068756918336) (lf 16308920467) (lf 16308920467)) (node (lf 876647) (lf 1130538762775740532) (lf 876647) (lf 876647)) (lf 3227973)) (node (node (lf 9961593105864873598982) (lf 8265096195010743402526) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 12953559221) (lf 1130533257969762312) (lf 12953559221) (lf 12953559221)) (node (lf 16040960235) (lf 666610815545278478) (lf 16040960235) (lf 16040960235)) (lf 1144021518205829148)) (node (node (lf 1302683) (lf 9371954888128416448552) (lf 1302683) (lf 1302683)) (node (lf 1035945575395639430) (lf 1062934734143586324) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16443547861) (lf 1153030366324899862) (lf 16443547861) (lf 16443547861)) (lf 131953073610798)) (node (node (lf 8486322024707295297670) (lf 7896071253637961613364) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 9003002018649834406036) (lf 16844980272) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 17249050817) (lf 1098997069488488516) (lf 17249050817) (lf 17249050817)) (lf 123151745400899))) (node (node (node (lf 10134560903) (lf 8264916051025648255006) (lf 10134560903) (lf 10134560903)) (node (lf 1499191) (lf 1144046260170244168) (lf 1499191) (lf 1499191)) (node (lf 8929278100447367282850) (lf 972867688592605192) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3539297)) (node (node (lf 14161191059) (lf 8264916056523206393896) (lf 14161191059) (lf 14161191059)) (node (lf 8523341871) (lf 137998104920076) (lf 8523341871) (lf 8523341871)) (node (lf 139104396091565) (lf 1153030365788028942) (lf 139104396091565) (lf 139104396091565)) (lf 1134996726899245086)) (node (node (lf 1843359) (lf 8265006130714777223212) (lf 1843359) (lf 1843359)) (node (lf 13758980235) (lf 1130512368188047382) (lf 13758980235) (lf 13758980235)) (node (lf 16577781975) (lf 1098968476816900132) (lf 16577781975) (lf 16577781975)) (lf 100060793167926)) (node (node (lf 92919873962120) (lf 1080987067951611956) (lf 92919873962120) (lf 92919873962120)) (node (lf 14564384981) (lf 118760410406980) (lf 14564384981) (lf 14564384981)) (node (lf 3547567) (lf 140753327816812) (lf 3547567) (lf 3547567)) (lf 131956428505155)))) (node (node (node (node (lf 1106053) (lf 7822176177757792567324) (lf 1106053) (lf 1106053)) (node (lf 1062952877763625100) (lf 7896161326730020814902) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 15101305037) (lf 140750777180230) (lf 15101305037) (lf 15101305037)) (lf 3490077)) (node (node (lf 900812293645844612) (lf 819741998834958366) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 532533) (lf 9372081013107238862932) (lf 532533) (lf 532533)) (node (lf 7986798663) (lf 1153051256106614792) (lf 7986798663) (lf 7986798663)) (lf 3416479)) (node (node (lf 954862087519248530) (lf 7527091329569755938856) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 1663171) (lf 1130494775464869902) (lf 1663171) (lf 1663171)) (node (lf 140203773485231) (lf 7305793440084505690132) (lf 140203773485231) (lf 140203773485231)) (lf 131954482937896)) (node (node (lf 95119098552453) (lf 7379517380278345973806) (lf 95119098552453) (lf 95119098552453)) (node (lf 61028331806791) (lf 1071946881670430756) (lf 61028331806791) (lf 61028331806791)) (node (lf 2056435) (lf 972885282792177702) (lf 2056435) (lf 2056435)) (lf 1008913531800387648))) (node (node (node (lf 1409359877) (lf 8265042150715703230492) (lf 1409359877) (lf 1409359877)) (node (lf 26941189365801) (lf 9298077853035035983936) (lf 26941189365801) (lf 26941189365801)) (node (lf 1040463) (lf 138005085618292) (lf 1040463) (lf 1040463)) (lf 3211569)) (node (node (lf 13758472325) (lf 1080973872335487006) (lf 13758472325) (lf 13758472325)) (node (lf 1400987) (lf 1130494775062216712) (lf 1400987) (lf 1400987)) (node (lf 1892553) (lf 140746883989516) (lf 1892553) (lf 1892553)) (lf 918841536836894748)) (node (node (lf 118209782145159) (lf 7822338313941447966760) (lf 118209782145159) (lf 118209782145159)) (node (lf 8412634141899923931268) (lf 1130485979774369812) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16577896691) (lf 738672805482364950) (lf 16577896691) (lf 16577896691)) (lf 1008913530458210348)) (node (node (lf 88859811120685952352403462) (lf 1144009971320078382) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 64327135043605) (lf 1130533259983028262) (lf 64327135043605) (lf 64327135043605)) (node (lf 1153061709118554302) (lf 129749620490288) (lf 1153061709118554302) (lf 1153061709118554302)) (lf 112163272900684))) (node (node (node (lf 13221798021) (lf 7379454321087469649950) (lf 13221798021) (lf 13221798021)) (node (lf 7852171301) (lf 9372081002112122585152) (lf 7852171301) (lf 7852171301)) (node (lf 1990885) (lf 972855593964519432) (lf 1990885) (lf 1990885)) (lf 3211591)) (node (node (lf 96217938911371) (lf 1080987066475216926) (lf 96217938911371) (lf 96217938911371)) (node (lf 12685058221) (lf 1130538755527983112) (lf 12685058221) (lf 12685058221)) (node (lf 1941613) (lf 7231862345302922264590) (lf 1941613) (lf 1941613)) (lf 864780749256523806)) (node (node (lf 156132597465100) (lf 7379481350381815316524) (lf 156132597465100) (lf 156132597465100)) (node (lf 44535120453641) (lf 1098963531162615828) (lf 44535120453641) (lf 44535120453641)) (node (lf 139104664330421) (lf 747687701318516772) (lf 139104664330421) (lf 139104664330421)) (lf 900818892459933748)) (node (node (lf 22542605918217) (lf 900818886755680308) (lf 22542605918217) (lf 22542605918217)) (node (lf 1761367) (lf 138004547862576) (lf 1761367) (lf 1761367)) (node (lf 17248952513) (lf 118760544010310) (lf 17248952513) (lf 17248952513)) (lf 138551552344142))) (node (node (node (lf 11208351879) (lf 6715398556030482104350) (lf 11208351879) (lf 11208351879)) (node (lf 65424633159703) (lf 7896161338824648720460) (lf 65424633159703) (lf 65424633159703)) (node (lf 7852564517) (lf 8707610875103090622472) (lf 7852564517) (lf 7852564517)) (lf 3309933)) (node (node (lf 1220629) (lf 7527055300772736909352) (lf 1220629) (lf 1220629)) (node (lf 17114341567) (lf 85221547048972) (lf 17114341567) (lf 17114341567)) (node (lf 139104127393965) (lf 1153052356020912142) (lf 139104127393965) (lf 139104127393965)) (lf 1144021518340046878)) (node (node (lf 123158188507292) (lf 7822320301741961707564) (lf 123158188507292) (lf 123158188507292)) (node (lf 44535388872717) (lf 138003206029334) (lf 44535388872717) (lf 44535388872717)) (node (lf 140204310421687) (lf 972885282657959972) (lf 140204310421687) (lf 140204310421687)) (lf 131953610481718)) (node (node (lf 15772000427) (lf 7379562420672666271798) (lf 15772000427) (lf 15772000427)) (node (lf 123709622493385) (lf 1071964473856475204) (lf 123709622493385) (lf 123709622493385)) (node (lf 3293449) (lf 1153056760375722092) (lf 3293449) (lf 3293449)) (lf 1144037461594194016)))) (node (node (node (node (lf 1138823) (lf 7527046286976412385308) (lf 1138823) (lf 1138823)) (node (lf 26941189316623) (lf 9371954895824997842998) (lf 26941189316623) (lf 26941189316623)) (node (lf 16980353237) (lf 129752774836304) (lf 16980353237) (lf 16980353237)) (lf 3227941)) (node (node (lf 1155085) (lf 9297978755151535980574) (lf 1155085) (lf 1155085)) (node (lf 1564861) (lf 1135039062526099552) (lf 1564861) (lf 1564861)) (node (lf 2023655) (lf 6051207673089068548108) (lf 2023655) (lf 2023655)) (lf 3383707)) (node (node (lf 2080563219) (lf 7527136365566029725736) (lf 2080563219) (lf 2080563219)) (node (lf 97926090784102505085681668) (lf 1130511268139532302) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1080995317913796782) (lf 1153029266679037972) (lf 1080995317913796782) (lf 1080995317913796782)) (lf 878297596391964716)) (node (node (lf 125906229502117) (lf 1080963977804431406) (lf 125906229502117) (lf 125906229502117)) (node (lf 44535523156041) (lf 140754334023716) (lf 44535523156041) (lf 44535523156041)) (node (lf 208915598835772) (lf 118758396526630) (lf 208915598835772) (lf 208915598835772)) (lf 1135012670153392192))) (node (node (node (lf 2483134469) (lf 1144000075715428380) (lf 2483134469) (lf 2483134469)) (node (lf 1369121227842879528) (lf 1144019866924728384) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 23623114832) (lf 1099008061853302892) (lf 23623114832) (lf 23623114832)) (lf 3359035)) (node (node (lf 112711552835717) (lf 8265060166213724373022) (lf 112711552835717) (lf 112711552835717)) (node (lf 4362575917) (lf 1130511267736879112) (lf 4362575917) (lf 4362575917)) (node (lf 1876169) (lf 972886380558991372) (lf 1876169) (lf 1876169)) (lf 1008895937198424092)) (node (node (lf 963870385950048390) (lf 963862685006020648) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 47834058006599) (lf 1130494775867523092) (lf 47834058006599) (lf 47834058006599)) (node (lf 13724904574675183108148) (lf 1153011674626949142) (lf 13724904574675183108148) (lf 13724904574675183108148)) (lf 819750800632234030)) (node (node (lf 100616656707719) (lf 9371954891426951331886) (lf 100616656707719) (lf 100616656707719)) (node (lf 134704470319301) (lf 1130538757541249062) (lf 134704470319301) (lf 134704470319301)) (node (lf 141304359002305) (lf 17181638704) (lf 141304359002305) (lf 141304359002305)) (lf 131955087138892))) (node (node (node (lf 2617319431) (lf 8264898036627138740254) (lf 2617319431) (lf 2617319431)) (node (lf 103915996881045) (lf 1008916274136858696) (lf 103915996881045) (lf 103915996881045)) (node (lf 1990887) (lf 972858892499451912) (lf 1990887) (lf 1990887)) (lf 3457357)) (node (node (lf 1171597) (lf 9372080983420424912926) (lf 1171597) (lf 1171597)) (node (lf 16980091053) (lf 698139315498287116) (lf 16980091053) (lf 16980091053)) (node (lf 139104396091627) (lf 1153011674090078222) (lf 139104396091627) (lf 139104396091627)) (lf 107212987547678)) (node (node (lf 8117414155484147122316) (lf 7379508371979579588652) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 14564270279) (lf 738675561106538518) (lf 14564270279) (lf 14564270279)) (node (lf 69826975031351) (lf 8707610890496253411364) (lf 69826975031351) (lf 69826975031351)) (lf 963869287243235380)) (node (node (lf 3288670245) (lf 963869282075787316) (lf 3288670245) (lf 3288670245)) (node (lf 135804250415255) (lf 135250333057072) (lf 135804250415255) (lf 135804250415255)) (node (lf 3187075) (lf 140751985492038) (lf 3187075) (lf 3187075)) (lf 1008922875703066708))) (node (node (node (lf 13356032135) (lf 1080959578684112926) (lf 13356032135) (lf 13356032135)) (node (lf 1107989974220161190) (lf 1008922871206674510) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1876165) (lf 1098953083654111240) (lf 1876165) (lf 1876165)) (lf 3285391)) (node (node (lf 3557007381) (lf 9297942731852075089960) (lf 3557007381) (lf 3557007381)) (node (lf 12819226783) (lf 1130533258238197772) (lf 12819226783) (lf 12819226783)) (node (lf 9298240007368015970476) (lf 8707538824106122330132) (lf 9298240007368015970476) (lf 9298240007368015970476)) (lf 810740302842593320)) (node (node (lf 1351843) (lf 9298077842039919706156) (lf 1351843) (lf 1351843)) (node (lf 1495254455284244492) (lf 1130538756467507222) (lf 1495254455284244492) (lf 1495254455284244492)) (node (lf 17249001717) (lf 8707755005684329529380) (lf 17249001717) (lf 17249001717)) (lf 1144014371850010678)) (node (node (lf 1417261) (lf 7896071254737473241142) (lf 1417261) (lf 1417261)) (node (lf 1008925627905638600) (lf 140754334285892) (lf 1008925627905638600) (lf 1008925627905638600)) (lf 3244301) (lf 139654084190334)))) (node (node (node (node (lf 1204363) (lf 1080959578549895196) (lf 1204363) (lf 1204363)) (node (lf 91277957943850287122169894) (lf 8265042170506912530496) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 16980353181) (lf 134150821412944) (lf 16980353181) (lf 16980353181)) (lf 3162407)) (node (node (lf 42334217805837) (lf 7822284265248361283614) (lf 42334217805837) (lf 42334217805837)) (node (lf 2056381) (lf 1130480481410842632) (lf 2056381) (lf 2056381)) (node (lf 16040911047) (lf 972867688861040652) (lf 16040911047) (lf 16040911047)) (lf 756694358065217564)) (node (node (lf 5838921751) (lf 9371810772940340330536) (lf 5838921751) (lf 5838921751)) (node (lf 117111747322053) (lf 137998239399950) (lf 117111747322053) (lf 117111747322053)) (node (lf 16175194349) (lf 1062930883168305172) (lf 16175194349) (lf 16175194349)) (lf 864785697394393132)) (node (node (lf 8412490009117514285188) (lf 7527172397661583638574) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1513254010252525640) (lf 1130511269750145062) (lf 1513254010252525640) (lf 1513254010252525640)) (node (lf 9445872513900345131196) (lf 107757508788272) (lf 9445872513900345131196) (lf 9445872513900345131196)) (lf 963880282359513160))) (node (node (node (lf 10000343173) (lf 1080987066340999196) (lf 10000343173) (lf 10000343173)) (node (lf 12148170899) (lf 9298113881832055013440) (lf 12148170899) (lf 12148170899)) (node (lf 140752589652184) (lf 140754334613612) (lf 140752589652184) (lf 140752589652184)) (lf 3522881)) (node (node (lf 9961448981879698046982) (lf 963857187447881758) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 8389107765) (lf 137997836746760) (lf 8389107765) (lf 8389107765)) (node (lf 16174882985) (lf 1062926485121794060) (lf 16174882985) (lf 16174882985)) (lf 131951864864796)) (node (node (lf 188425) (lf 8265105207707556298792) (lf 188425) (lf 188425)) (node (lf 1035945575462789314) (lf 85222083919892) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 139104664576181) (lf 1107967979624464406) (lf 139104664576181) (lf 139104664576181)) (lf 918829992434565166)) (node (node (lf 127005875298439) (lf 7896026217641687826484) (lf 127005875298439) (lf 127005875298439)) (node (lf 121510330671253) (lf 138001863180336) (lf 121510330671253) (lf 121510330671253)) (node (lf 141304358904033) (lf 118760409792580) (lf 141304358904033) (lf 141304358904033)) (lf 116561319460942))) (node (node (node (lf 4764852231) (lf 6715389548831227346974) (lf 4764852231) (lf 4764852231)) (node (lf 1098981675319574676) (lf 9371909869724328706120) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 1925315) (lf 972859992011096072) (lf 1925315) (lf 1925315)) (lf 3342673)) (node (node (lf 1204243) (lf 7379472340983537303592) (lf 1204243) (lf 1204243)) (node (lf 4362592303) (lf 1130493675819008012) (lf 4362592303) (lf 4362592303)) (node (lf 139104396091621) (lf 140747018207246) (lf 139104396091621) (lf 139104396091621)) (lf 1008893184392585246)) (node (node (lf 1302685) (lf 1080962878158569516) (lf 1302685) (lf 1302685)) (node (lf 13490495625) (lf 137998776008726) (lf 13490495625) (lf 13490495625)) (node (lf 16577880247) (lf 882795691481890852) (lf 16577880247) (lf 16577880247)) (lf 1135006073083625524)) (node (node (lf 92919941079177) (lf 8265096207105371308084) (lf 92919941079177) (lf 92919941079177)) (node (lf 1108004270019068054) (lf 891820488761327684) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 3260675) (lf 134154915053648) (lf 3260675) (lf 3260675)) (lf 1008923970718318659))) (node (node (node (lf 4899020805) (lf 7379508364282998194206) (lf 4899020805) (lf 4899020805)) (node (lf 9076653868811560468630) (lf 1144031961552699470) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15906676901) (lf 1153030365385375752) (lf 15906676901) (lf 15906676901)) (lf 3277173)) (node (node (lf 99516339626131) (lf 7379508369780556333096) (lf 99516339626131) (lf 99516339626131)) (node (lf 1441187619047702576) (lf 1130537656284774412) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 69826438291503) (lf 7305649324896429572116) (lf 69826438291503) (lf 69826438291503)) (lf 918826693899681832)) (node (node (lf 1351717) (lf 131952938696748) (lf 1351717) (lf 1351717)) (node (lf 121509793800333) (lf 137999715532836) (lf 121509793800333) (lf 121509793800333)) (node (lf 2023641) (lf 140748494864420) (lf 2023641) (lf 2023641)) (lf 918839888039215168)) (node (node (lf 59926403915789) (lf 8265042165009354391606) (lf 59926403915789) (lf 59926403915789)) (node (lf 1810587) (lf 138003206422598) (lf 1810587) (lf 1810587)) (lf 3211535) (lf 7084261378811794538524))))) (node (node (node (node (node (lf 90119) (lf 6715371533333206204444) (lf 90119) (lf 90119)) (node (lf 1062952877763674276) (lf 1008906378532208694) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 1663131) (lf 1098987171132375110) (lf 1663131) (lf 1663131)) (lf 3391773)) (node (node (lf 11342520453) (lf 7084369466302363254814) (lf 11342520453) (lf 11342520453)) (node (lf 532535) (lf 9298122900026426048596) (lf 532535) (lf 532535)) (node (lf 7986864231) (lf 1071975467697684488) (lf 7986864231) (lf 7986864231)) (lf 3219847)) (node (node (lf 117110136283269) (lf 9371756729744811786280) (lf 117110136283269) (lf 117110136283269)) (node (lf 581699) (lf 1130485979371716622) (lf 581699) (lf 581699)) (node (lf 140203907735783) (lf 118757188304916) (lf 140203907735783) (lf 140203907735783)) (lf 1008898686447255592)) (node (node (lf 88255274414891845003001860) (lf 9298167914032467279916) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1062970472097464460) (lf 138003206144036) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 140753999134936) (lf 1098969576328527910) (lf 140753999134936) (lf 140753999134936)) (lf 963875879145463872))) (node (node (node (lf 7158066364012550996100) (lf 8265006121918684200988) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1071952929991475342) (lf 7896125303430559924288) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 712783) (lf 138004548747372) (lf 712783) (lf 712783)) (lf 3457325)) (node (node (lf 11610988683) (lf 9371810767442782191646) (lf 11610988683) (lf 11610988683)) (node (lf 1466539) (lf 738675560167014408) (lf 1466539) (lf 1466539)) (node (lf 1974503) (lf 76971183046668) (lf 1974503) (lf 1974503)) (lf 819740898585133084)) (node (node (lf 100615985488007) (lf 8265042157312772997160) (lf 100615985488007) (lf 100615985488007)) (node (lf 125907840311429) (lf 1130538755930636302) (lf 125907840311429) (lf 125907840311429)) (node (lf 1990771) (lf 9003074038853966594068) (lf 1990771) (lf 1990771)) (lf 107213927071788)) (node (node (lf 88858040197222780681601030) (lf 963865983540903982) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 16309215443) (lf 118758397141030) (lf 16309215443) (lf 16309215443)) (node (lf 1153061709118619886) (lf 1062958370958917680) (lf 1153061709118619886) (lf 1153061709118619886)) (lf 1144024267454660680))) (node (node (node (lf 13221601413) (lf 6641584558137745408030) (lf 13221601413) (lf 13221601413)) (node (lf 1482805) (lf 9298167925027583557696) (lf 1482805) (lf 1482805)) (node (lf 106994141370981130044981282) (lf 140754334679156) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3293509)) (node (node (lf 11745222795) (lf 9371900839435329765406) (lf 11745222795) (lf 11745222795)) (node (lf 12953559213) (lf 1071941932593037320) (lf 12953559213) (lf 12953559213)) (node (lf 15906726059) (lf 6051207674188580175886) (lf 15906726059) (lf 15906726059)) (lf 756694358199435294)) (node (node (lf 1269907) (lf 1135039058768003112) (lf 1269907) (lf 1269907)) (node (lf 1646665) (lf 1130533258775068692) (lf 1646665) (lf 1646665)) (node (lf 16443547829) (lf 118757322784790) (lf 16443547829) (lf 16443547829)) (lf 1135002774548742190)) (node (node (lf 1384489) (lf 8265006135112823734324) (lf 1384489) (lf 1384489)) (node (lf 9002984002601856041108) (lf 14496784432) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 141304224686305) (lf 1108004268743245892) (lf 141304224686305) (lf 141304224686305)) (lf 16107462734))) (node (node (node (lf 11208302727) (lf 1080958479172468766) (lf 11208302727) (lf 11208302727)) (node (lf 3691307031) (lf 1008918473160114252) (lf 3691307031) (lf 3691307031)) (node (lf 7315693637) (lf 8707601867903835865096) (lf 7315693637) (lf 7315693637)) (lf 3162467)) (node (node (lf 12013723795) (lf 1080958479843557416) (lf 12013723795) (lf 12013723795)) (node (lf 12953575607) (lf 882790748511567884) (lf 12953575607) (lf 12953575607)) (node (lf 132507057627309) (lf 118756785913870) (lf 132507057627309) (lf 132507057627309)) (lf 1135014319085289502)) (node (node (lf 1581213) (lf 9298023798844391161900) (lf 1581213) (lf 1581213)) (node (lf 15772246155) (lf 85222218137622) (lf 15772246155) (lf 15772246155)) (node (lf 16577781943) (lf 1107975676205858852) (lf 16577781943) (lf 16577781943)) (lf 954863182198366262)) (node (node (lf 3154485291) (lf 9298167918430513791028) (lf 3154485291) (lf 3154485291)) (node (lf 123709622509769) (lf 138003206406212) (lf 123709622509769) (lf 123709622509769)) (node (lf 3178761) (lf 140753462034542) (lf 3178761) (lf 3178761)) (lf 131956429316192)))) (node (node (node (node (lf 1204357) (lf 8264898035527627112476) (lf 1204357) (lf 1204357)) (node (lf 1433647) (lf 8265105215404137693238) (lf 1433647) (lf 1433647)) (node (lf 16980386013) (lf 140754334302278) (lf 16980386013) (lf 16980386013)) (lf 3522845)) (node (node (lf 1006739467) (lf 7822239229252087496734) (lf 1006739467) (lf 1006739467)) (node (lf 434217) (lf 1080987070233313366) (lf 434217) (lf 434217)) (node (lf 7986798631) (lf 5534689831825006821388) (lf 7986798631) (lf 7986798631)) (lf 3441021)) (node (node (lf 954862087049461892) (lf 7896026211044618059816) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1728707) (lf 85221681004558) (lf 1728707) (lf 1728707)) (node (lf 140203773452463) (lf 882786896194338836) (lf 140203773452463) (lf 140203773452463)) (lf 1134999476013858856)) (node (node (lf 99517145063557) (lf 819750794927980590) (lf 99517145063557) (lf 99517145063557)) (node (lf 44535523106831) (lf 1130537657895387172) (lf 44535523106831) (lf 44535523106831)) (node (lf 2056427) (lf 1153029267886997542) (lf 2056427) (lf 2056427)) (lf 131954281570368))) (node (node (node (lf 2483101701) (lf 8265060165114212745244) (lf 2483101701) (lf 2483101701)) (node (lf 35737416622125) (lf 1008911876090347584) (lf 35737416622125) (lf 35737416622125)) (node (lf 647199) (lf 17181638811) (lf 647199) (lf 647199)) (lf 3244337)) (node (node (lf 11611119757) (lf 9371846796239801221150) (lf 11611119757) (lf 11611119757)) (node (lf 2056363) (lf 85221278351368) (lf 2056363) (lf 2056363)) (node (lf 1892521) (lf 972885281047347212) (lf 1892521) (lf 1892521)) (lf 85767142006812)) (node (node (lf 819742003734659206) (lf 8265060171711282511912) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 8412670170696942895236) (lf 738675560972320788) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 9224480056519836713138) (lf 7231862349700968775702) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 131952939393068)) (node (node (lf 100617059377319) (lf 1080981569990737966) (lf 100617059377319) (lf 100617059377319)) (node (lf 186922681532436) (lf 1071947981182058534) (lf 186922681532436) (lf 186922681532436)) (node (lf 1148555360443678910) (lf 17180524592) (lf 1148555360443678910) (lf 1148555360443678910)) (lf 1008918477656555596))) (node (node (node (lf 1105927) (lf 7527028273677414498334) (lf 1105927) (lf 1105927)) (node (lf 7852171285) (lf 918844280381472840) (lf 7852171285) (lf 7852171285)) (node (lf 1876163) (lf 7231790284410349322248) (lf 1876163) (lf 1876163)) (lf 3227975)) (node (node (lf 96217938911367) (lf 9298167906335885885470) (lf 96217938911367) (lf 96217938911367)) (node (lf 12685058205) (lf 140747891343368) (lf 12685058205) (lf 12685058205)) (node (lf 68726792478797) (lf 7305649321597894688782) (lf 68726792478797) (lf 68726792478797)) (lf 864777994370547742)) (node (node (lf 156134677913620) (lf 7527055302971760164908) (lf 156134677913620) (lf 156134677913620)) (node (lf 44535120437257) (lf 1130537656821645332) (lf 44535120437257) (lf 44535120437257)) (node (lf 134705544077493) (lf 7231871364596804927524) (lf 134705544077493) (lf 134705544077493)) (lf 918841538447507508)) (node (node (lf 3288670247) (lf 8265042163909842763828) (lf 3288670247) (lf 3288670247)) (node (lf 65426780905495) (lf 130852286480432) (lf 65426780905495) (lf 65426780905495)) (node (lf 17248821441) (lf 140750776565830) (lf 17248821441) (lf 17248821441)) (lf 139646433083459))) (node (node (node (lf 13355835527) (lf 7084333437505344225310) (lf 13355835527) (lf 13355835527)) (node (lf 100617327796375) (lf 9371909871923351961676) (lf 100617327796375) (lf 100617327796375)) (node (lf 6778560549) (lf 9002758780282980319240) (lf 6778560549) (lf 6778560549)) (lf 3342701)) (node (node (lf 1946329107) (lf 783718699374067752) (lf 1946329107) (lf 1946329107)) (node (lf 12819292335) (lf 137998105182220) (lf 12819292335) (lf 12819292335)) (node (lf 9298240007368016167116) (lf 7231799298206673846292) (lf 9298240007368016167116) (lf 9298240007368016167116)) (lf 774711505823563816)) (node (node (lf 303139) (lf 918828887218683948) (lf 303139) (lf 303139)) (node (lf 59928820162573) (lf 1062934734277804054) (lf 59928820162573) (lf 59928820162573)) (node (lf 140204310323415) (lf 9076680879959936892964) (lf 140204310323415) (lf 140204310323415)) (lf 131953609695286)) (node (node (lf 11745452171) (lf 7527136373262611120182) (lf 11745452171) (lf 11745452171)) (node (lf 15101272277) (lf 1130534361507938372) (lf 15101272277) (lf 15101272277)) (lf 3326217) (lf 1144037459110920259)))) (node (node (node (node (lf 1204359) (lf 1080958479038251036) (lf 1204359) (lf 1204359)) (node (lf 61026184060967) (lf 7527172407557188288576) (lf 61026184060967) (lf 61026184060967)) (node (lf 14832803997) (lf 138004547862608) (lf 14832803997) (lf 14832803997)) (lf 3260709)) (node (node (lf 24740957888523) (lf 7379562407478526738462) (lf 24740957888523) (lf 24740957888523)) (node (lf 1548467) (lf 1144046261780856928) (lf 1548467) (lf 1548467)) (node (lf 1892551) (lf 6125057699778824273932) (lf 1892551) (lf 1892551)) (lf 734173611149213724)) (node (node (lf 3691175955) (lf 7896071247040891846696) (lf 3691175955) (lf 3691175955)) (node (lf 97926681079912863791333380) (lf 891797947900542990) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1144046262788374702) (lf 891794095449096212) (lf 1144046262788374702) (lf 1144046262788374702)) (lf 810742501865848876)) (node (node (lf 125906229436549) (lf 864786791201767470) (lf 125906229436549) (lf 125906229436549)) (node (lf 53331750412365) (lf 91269867372582) (lf 53331750412365) (lf 53331750412365)) (node (lf 208915598770236) (lf 1071975469710950438) (lf 208915598770236) (lf 208915598770236)) (lf 1144019869408149568))) (node (node (node (lf 4630618117) (lf 7896161312436369653788) (lf 4630618117) (lf 4630618117)) (node (lf 1369129474381414440) (lf 7896161332227578953792) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 15101305049) (lf 1130537662727225452) (lf 15101305049) (lf 15101305049)) (lf 3350935)) (node (node (lf 7527046286980775231620) (lf 1080976071358775326) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 4362575901) (lf 891797947497889800) (lf 4362575901) (lf 4362575901)) (node (lf 1876137) (lf 8707754992490189996044) (lf 1876137) (lf 1876137)) (lf 1008892084880957468)) (node (node (lf 963870386419851398) (lf 1008898681950814248) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 98531217785703672605851654) (lf 85222083657748) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16980549875) (lf 747680004737122326) (lf 16980549875) (lf 16980549875)) (lf 864786796906020910)) (node (node (lf 127004935774343) (lf 7084369478396991160372) (lf 127004935774343) (lf 127004935774343)) (node (lf 117112149942421) (lf 140748629696550) (lf 117112149942421) (lf 117112149942421)) (node (lf 17249067249) (lf 140753461166128) (lf 17249067249) (lf 17249067249)) (lf 1135019267223158860))) (node (node (node (lf 4764803079) (lf 1080956280149180446) (lf 4764803079) (lf 4764803079)) (node (lf 134702322458773) (lf 131954817744968) (lf 134702322458773) (lf 134702322458773)) (node (lf 1892547) (lf 8707529810309797806088) (lf 1892547) (lf 1892547)) (lf 3178833)) (node (node (lf 1171593) (lf 6420241649148895789096) (lf 1171593) (lf 1171593)) (node (lf 16980091037) (lf 1130484879725854732) (lf 16980091037) (lf 16980091037)) (node (lf 132507057873101) (lf 972868788506902542) (lf 132507057873101) (lf 132507057873101)) (lf 954849988058832926)) (node (node (lf 1302559) (lf 7527082324569524437036) (lf 1302559) (lf 1302559)) (node (lf 13490512009) (lf 747682760361295894) (lf 13490512009) (lf 13490512009)) (node (lf 13798700558169410289718) (lf 8781397866791225835556) (lf 13798700558169410289718) (lf 13798700558169410289718)) (lf 1008905283517022260)) (node (node (lf 26940786647049) (lf 1008905279020580916) (lf 26940786647049) (lf 26940786647049)) (node (lf 135804116066455) (lf 138005219033136) (lf 135804116066455) (lf 135804116066455)) (node (lf 3195139) (lf 1153055658313941062) (lf 3195139) (lf 3195139)) (lf 1008922877850550356))) (node (node (node (lf 7305658333200028598407) (lf 9371729702649489375262) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1107989974220161174) (lf 131955623100494) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1876133) (lf 972885280778911752) (lf 1876133) (lf 1876133)) (lf 3309935)) (node (node (lf 5704491029) (lf 9371729708147047514152) (lf 5704491029) (lf 5704491029)) (node (lf 17114325167) (lf 1071941932861472780) (lf 17114325167) (lf 17114325167)) (node (lf 9298226494919463764140) (lf 1153003977911222292) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 819747502097350696)) (node (node (lf 1368227) (lf 9371864818334892130348) (lf 1368227) (lf 1368227)) (node (lf 130305886871749) (lf 140754333909014) (lf 130305886871749) (lf 130305886871749)) (node (lf 2023669) (lf 8781541981979301953572) (lf 2023669) (lf 2023669)) (lf 1144021519950659638)) (node (node (lf 26941055082509) (lf 8265006136212335362102) (lf 26941055082509) (lf 26941055082509)) (node (lf 1810643) (lf 108862053679174) (lf 1810643) (lf 1810643)) (lf 3293453) (lf 139654084452478)))) (node (node (node (node (lf 1335435) (lf 8264952078723155656732) (lf 1335435) (lf 1335435)) (node (lf 131403384971431) (lf 1080973874617188416) (lf 131403384971431) (lf 131403384971431)) (node (lf 794711) (lf 138005084799056) (lf 794711) (lf 794711)) (lf 3211559)) (node (node (lf 9887652997285959254020) (lf 7896071241543333707806) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 1564851) (lf 698136016694919176) (lf 1564851) (lf 1564851)) (node (lf 16040911015) (lf 9002749775282748817420) (lf 16040911015) (lf 16040911015)) (lf 774708756574732316)) (node (node (lf 47832447049751) (lf 7527172394363048755240) (lf 47832447049751) (lf 47832447049751)) (node (lf 112713432342661) (lf 118757658837006) (lf 112713432342661) (lf 112713432342661)) (node (lf 141303419363565) (lf 1071938082557263892) (lf 141303419363565) (lf 141303419363565)) (lf 900814494413422636)) (node (node (lf 8412526037914533249156) (lf 900815588220796974) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1513262256791076940) (lf 891803996086911014) (lf 1513262256791076940) (lf 1513262256791076940)) (node (lf 9445872513900345000124) (lf 118760409694256) (lf 9445872513900345000124) (lf 9445872513900345000124)) (lf 963880284506996808))) (node (node (node (lf 11074084997) (lf 9371954881531346681884) (lf 11074084997) (lf 11074084997)) (node (lf 16308936883) (lf 8265105220901695832128) (lf 16308936883) (lf 16308936883)) (node (lf 843877) (lf 1099009161364930670) (lf 843877) (lf 843877)) (lf 3547567)) (node (node (lf 9961593097067773902854) (lf 131951999172638) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 4094009373) (lf 118757658787848) (lf 4094009373) (lf 4094009373)) (node (lf 1646761) (lf 1062968268711362572) (lf 1646761) (lf 1646761)) (lf 131954482839580)) (node (node (lf 172041) (lf 9371909852132142661672) (lf 172041) (lf 172041)) (node (lf 963880284776317062) (lf 137998642053140) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 16980549861) (lf 972885281718435862) (lf 16980549861) (lf 16980549861)) (lf 918841538044854318)) (node (node (lf 6715398561535624495238) (lf 8264961099116549947444) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 134704470204565) (lf 108862053597232) (lf 134704470204565) (lf 134704470204565)) (node (lf 141304358904001) (lf 140750642348100) (lf 141304358904001) (lf 141304358904001)) (lf 117653516173379))) (node (node (node (lf 2617434119) (lf 7084324430306089467934) (lf 2617434119) (lf 2617434119)) (node (lf 1098977826827436180) (lf 1080987069293789256) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1925283) (lf 8707538817509052563464) (lf 1925283) (lf 1925283)) (lf 3424597)) (node (node (lf 1543675923) (lf 7527046293573482151976) (lf 1543675923) (lf 1543675923)) (node (lf 4362592287) (lf 747682759690207244) (lf 4362592287) (lf 4362592287)) (node (lf 132507057823949) (lf 972885281181564942) (lf 132507057823949) (lf 132507057823949)) (lf 131952335372318)) (node (node (lf 12953313437) (lf 9371756731943835041836) (lf 12953313437) (lf 12953313437)) (node (lf 14564270217) (lf 882790749182656534) (lf 14564270217) (lf 14564270217)) (node (lf 17114783975) (lf 891802890870849572) (lf 17114783975) (lf 17114783975)) (lf 1144013272338382900)) (node (node (lf 11342766245) (lf 8265105214304626065460) (lf 11342766245) (lf 11342766245)) (node (lf 1108003719927611542) (lf 1130512371275055172) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3293443) (lf 135254426697808) (lf 3293443) (lf 3293443)) (lf 131955758227542))) (node (node (node (lf 4899282953) (lf 810734799580200990) (lf 4899282953) (lf 4899282953)) (node (lf 4362526773) (lf 131956428505166) (lf 4362526773) (lf 4362526773)) (node (lf 16443547845) (lf 118756383260680) (lf 16443547845) (lf 16443547845)) (lf 3252619)) (node (node (lf 117108525670547) (lf 7527082322370501181480) (lf 117108525670547) (lf 117108525670547)) (node (lf 17248559295) (lf 1107970729880502284) (lf 17248559295) (lf 17248559295)) (node (lf 69826438094895) (lf 972867689397911572) (lf 69826438094895) (lf 69826438094895)) (lf 918841537642201128)) (node (node (lf 29140078370853) (lf 1144008871808450604) (lf 29140078370853) (lf 29140078370853)) (node (lf 130305886822541) (lf 882795697320525860) (lf 130305886822541) (lf 130305886822541)) (node (lf 2105589) (lf 1062968270321975332) (lf 2105589) (lf 2105589)) (lf 105564055650368)) (node (node (lf 90673421238059478307651596) (lf 1080973873946099766) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1728715) (lf 1062958374113345606) (lf 1728715) (lf 1728715)) (lf 3244303) (lf 711654508266242076))))) (node (node (node (node (node (lf 548871) (lf 7084306414808068325404) (lf 548871) (lf 548871)) (node (lf 1062944631225090188) (lf 131953609785398) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1126020867216195738) (lf 1107994370387132486) (lf 1126020867216195738) (lf 1126020867216195738)) (lf 3440925)) (node (node (lf 13490004101) (lf 7379517371482252951582) (lf 13490004101) (lf 13490004101)) (node (lf 450601) (lf 9298167936022699835476) (lf 450601) (lf 450601)) (node (lf 7449927751) (lf 1098997065461956616) (lf 7449927751) (lf 7449927751)) (lf 3375485)) (node (node (lf 810733704834072708) (lf 7084369471799921393704) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 1614019) (lf 738675560569667598) (lf 1614019) (lf 1614019)) (node (lf 132507192058031) (lf 1098959680723877908) (lf 132507192058031) (lf 132507192058031)) (lf 1008913530189774888)) (node (node (lf 88255274414894044026257412) (lf 9371954890327439704108) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 8707854107422429315212) (lf 1062939682415673380) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 2072827) (lf 1107976775717486630) (lf 2072827) (lf 2072827)) (lf 1008911880586788928))) (node (node (node (lf 1089541) (lf 1080969474154692636) (lf 1089541) (lf 1089541)) (node (lf 1071961176664260750) (lf 8265060184905422045248) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1040471) (lf 130856380489838) (lf 1040471) (lf 1040471)) (lf 3359023)) (node (node (lf 13758472331) (lf 900806792127774750) (lf 13758472331) (lf 13758472331)) (node (lf 1466523) (lf 1130493675550572552) (lf 1466523) (lf 1466523)) (node (lf 16175128777) (lf 118756651433996) (lf 16175128777) (lf 16175128777)) (lf 864780749122306076)) (node (node (lf 118208171532423) (lf 1080973873006575656) (lf 118208171532423) (lf 118208171532423)) (node (lf 8412670172896167502018) (lf 140754333843470) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7986913395) (lf 1153052356423565332) (lf 7986913395) (lf 7986913395)) (lf 954857689941966892)) (node (node (lf 88859811084653856798556166) (lf 1008901980485697582) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 16309182611) (lf 138003206160422) (lf 16309182611) (lf 16309182611)) (node (lf 9445881521099734106302) (lf 140750776483888) (lf 9445881521099734106302) (lf 9445881521099734106302)) (lf 1144024269602144328))) (node (node (node (lf 11074183301) (lf 6715371534432717832222) (lf 11074183301) (lf 11074183301)) (node (lf 3557187605) (lf 9371954901322555981888) (lf 3557187605) (lf 3557187605)) (node (lf 1892581) (lf 140754334695542) (lf 1892581) (lf 1892581)) (lf 3342661)) (node (node (lf 11745222791) (lf 8265105202209998159902) (lf 11745222791) (lf 11745222791)) (node (lf 12953559197) (lf 1130534357481406472) (lf 12953559197) (lf 12953559197)) (node (lf 16040943787) (lf 6125057700878335901710) (lf 16040943787) (lf 16040943787)) (lf 810737553727979550)) (node (node (lf 1269899) (lf 1144046258022760488) (lf 1269899) (lf 1269899)) (node (lf 44535120453701) (lf 1071941933398343700) (lf 44535120453701) (lf 44535120453701)) (node (lf 16443416757) (lf 140747555340310) (lf 16443416757) (lf 16443416757)) (lf 819754099167117364)) (node (node (lf 26940786663461) (lf 1080969475765305396) (lf 26940786663461) (lf 26940786663461)) (node (lf 9003002017000365523092) (lf 16846094384) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 141304224686273) (lf 140751985475652) (lf 141304224686273) (lf 141304224686273)) (lf 16107724878))) (node (node (node (lf 13355786375) (lf 9371720695450234617886) (lf 13355786375) (lf 13355786375)) (node (lf 7986405415) (lf 131955086180428) (lf 7986405415) (lf 7986405415)) (node (lf 7315693605) (lf 9002749773083725561864) (lf 7315693605) (lf 7315693605)) (lf 3195245)) (node (node (lf 14161207443) (lf 6715398561528040243240) (lf 14161207443) (lf 14161207443)) (node (lf 12953575599) (lf 1130511268005314572) (lf 12953575599) (lf 12953575599)) (node (lf 139104127590605) (lf 1071975468100337678) (lf 139104127590605) (lf 139104127590605)) (lf 1144003926154002462)) (node (node (lf 1843357) (lf 7527172396562072010796) (lf 1843357) (lf 1843357)) (node (lf 1679437) (lf 137998776270870) (lf 1679437) (lf 1679437)) (node (lf 16577650871) (lf 140748494602276) (lf 16577650871) (lf 16577650871)) (lf 963870386754863158)) (node (node (lf 11745468587) (lf 9371954894725486215220) (lf 11745468587) (lf 11745468587)) (node (lf 15101272279) (lf 1062957274601717828) (lf 15101272279) (lf 15101272279)) (node (lf 3211529) (lf 140753864687732) (lf 3211529) (lf 3211529)) (lf 1135030262339436640)))) (node (node (node (node (lf 1335429) (lf 6641602571436743295004) (lf 1335429) (lf 1335429)) (node (lf 26941189349415) (lf 1080987068085829686) (lf 26941189349415) (lf 26941189349415)) (node (lf 15101304989) (lf 14496784464) (lf 15101304989) (lf 15101304989)) (lf 3178789)) (node (node (lf 9597722763) (lf 8264961087021922041886) (lf 9597722763) (lf 9597722763)) (node (lf 532521) (lf 9371954913417183887446) (lf 532521) (lf 532521)) (node (lf 6912794663) (lf 7231790286609372577804) (lf 6912794663) (lf 6912794663)) (lf 3506557)) (node (node (lf 954862087519248516) (lf 8264961092519480180776) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 1613893) (lf 137998239137806) (lf 1613893) (lf 1613893)) (node (lf 1144046262788374758) (lf 972885281584218132) (lf 1144046262788374758) (lf 1144046262788374758)) (lf 1144021519011135528)) (node (node (lf 125906229469349) (lf 7896026214343152943150) (lf 125906229469349) (lf 125906229469349)) (node (lf 61028331806735) (lf 1130538757407031332) (lf 61028331806735) (lf 61028331806735)) (node (lf 2072701) (lf 972886382303821862) (lf 2072701) (lf 2072701)) (lf 131954280783936))) (node (node (node (lf 4630585349) (lf 1008892084881047580) (lf 4630585349) (lf 4630585349)) (node (lf 35737416622121) (lf 131954280874048) (lf 35737416622121) (lf 35737416622121)) (node (lf 1040415) (lf 17181925592) (lf 1040415) (lf 1040415)) (lf 3309873)) (node (node (lf 13758603405) (lf 918821190637289502) (lf 13758603405) (lf 13758603405)) (node (lf 9224227824150015983770) (lf 137997836484616) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1974501) (lf 1153029266142167052) (lf 1974501) (lf 1974501)) (lf 107212853329948)) (node (node (lf 963857191810515078) (lf 1080976072029863976) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 8412670172895966150788) (lf 1130493676355878932) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 2007157) (lf 7305649325995941199894) (lf 2007157) (lf 2007157)) (lf 1135001675037114412)) (node (node (lf 96218610196615) (lf 1080987067548958766) (lf 96218610196615) (lf 96218610196615)) (node (lf 186924762046484) (lf 1130534359494672422) (lf 186924762046484) (lf 186924762046484)) (node (lf 17249067261) (lf 129756868476976) (lf 17249067261) (lf 17249067261)) (lf 1008918479804039244))) (node (node (node (lf 1006706695) (lf 756691604051656734) (lf 1006706695) (lf 1006706695)) (node (lf 64324987297813) (lf 1080976074177347656) (lf 64324987297813) (lf 64324987297813)) (node (lf 1876131) (lf 7305577260705321746440) (lf 1876131) (lf 1876131)) (lf 3293511)) (node (node (lf 783713206178758790) (lf 9371954882630858309662) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 16980091061) (lf 140754333794312) (lf 16980091061) (lf 16980091061)) (node (lf 68726792233005) (lf 972867688995258382) (lf 68726792233005) (lf 68726792233005)) (lf 900827138461597726)) (node (node (lf 156134677913612) (lf 783720898397323308) (lf 156134677913612) (lf 156134677913612)) (node (lf 13490512069) (lf 140747891441684) (lf 13490512069) (lf 13490512069)) (node (lf 9298262528114529304756) (lf 7305658340891777351716) (lf 9298262528114529304756) (lf 9298262528114529304756)) (lf 98966985883700)) (node (node (lf 26940786663433) (lf 8265060178308352278580) (lf 26940786663433) (lf 26940786663433)) (node (lf 135804250415303) (lf 138004682096688) (lf 135804250415303) (lf 135804250415303)) (node (lf 9482770506746634698944) (lf 1062968272603676742) (lf 9482770506746634698944) (lf 9482770506746634698944)) (lf 139651063988302))) (node (node (node (lf 11208417415) (lf 783713201815928862) (lf 11208417415) (lf 11208417415)) (node (lf 135801968320663) (lf 1080987069562224716) (lf 135801968320663) (lf 135801968320663)) (node (lf 1941733) (lf 74772159791112) (lf 1941733) (lf 1941733)) (lf 3162479)) (node (node (lf 46731190509587) (lf 7895990182247599030312) (lf 46731190509587) (lf 46731190509587)) (node (lf 12819292319) (lf 118757658820620) (lf 12819292319) (lf 12819292319)) (node (lf 9298240007368016167084) (lf 675621313334919188) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 878296496611885096)) (node (node (lf 319523) (lf 7822338316140471222316) (lf 319523) (lf 319523)) (node (lf 59928551661581) (lf 1071941933532561430) (lf 59928551661581) (lf 59928551661581)) (node (lf 140204310192311) (lf 1153029267752779812) (lf 140204310192311) (lf 140204310192311)) (lf 131954483052598)) (node (node (lf 15772016811) (lf 864791189248278582) (lf 15772016811) (lf 15772016811)) (node (lf 14564368585) (lf 1107993270875504708) (lf 14564368585) (lf 14564368585)) (lf 3178765) (lf 138554572562556)))) (node (node (node (node (lf 1335431) (lf 9297933718055750565916) (lf 1335431) (lf 1335431)) (node (lf 61026184060943) (lf 900825483825446976) (lf 61026184060943) (lf 61026184060943)) (node (lf 16980353229) (lf 130852286480464) (lf 16980353229) (lf 16980353229)) (lf 3309861)) (node (node (lf 42333143932939) (lf 7527136360068471586846) (lf 42333143932939) (lf 42333143932939)) (node (lf 1548459) (lf 9372081019704308629600) (lf 1548459) (lf 1548459)) (node (lf 1892519) (lf 738667307924226060) (lf 1892519) (lf 1892519)) (lf 711654507528044572)) (node (node (lf 3691241495) (lf 8265006128515753967656) (lf 3691241495) (lf 3691241495)) (node (lf 97926681115941660810297348) (lf 1130512367651176462) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1144046262788341934) (lf 972886381095862292) (lf 1144046262788341934) (lf 1144046262788341934)) (lf 810742495423397932)) (node (node (lf 6641602578041397330052) (lf 7896071250339426730030) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 53331750412361) (lf 137999849750566) (lf 53331750412361) (lf 53331750412361)) (node (lf 141304224719085) (lf 140751985229862) (lf 141304224719085) (lf 141304224719085)) (lf 918844288233209928))) (node (node (node (lf 4630814725) (lf 8265096193911231774748) (lf 4630814725) (lf 4630814725)) (node (lf 92487031301390908245950482) (lf 8265096213702441074752) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 17248821469) (lf 1108015261108060268) (lf 17248821469) (lf 17248821469)) (lf 3375425)) (node (node (lf 1171471) (lf 9371864810638310735902) (lf 1171471) (lf 1171471)) (node (lf 8389140541) (lf 1130512367248523272) (lf 8389140541) (lf 8389140541)) (node (lf 1974473) (lf 1153030365653811212) (lf 1974473) (lf 1974473)) (lf 1008913529384468508)) (node (node (lf 1543675913) (lf 131952670261288) (lf 1543675913) (lf 1543675913)) (node (lf 98531217821732469624815622) (lf 882790749048438804) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16443662549) (lf 118757322522646) (lf 16443662549) (lf 16443662549)) (lf 900815593925050414)) (node (node (lf 100617059360903) (lf 7379517383576880857140) (lf 100617059360903) (lf 100617059360903)) (node (lf 134704738771141) (lf 140754334040102) (lf 134704738771141) (lf 134704738771141)) (node (lf 17249067233) (lf 972886384317087812) (lf 17249067233) (lf 17249067233)) (lf 1135019269370642508))) (node (node (node (lf 1543626759) (lf 9371702681051725103134) (lf 1543626759) (lf 1543626759)) (node (lf 846776247694688404) (lf 1144024264971239496) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 1892515) (lf 1153002877594271752) (lf 1892515) (lf 1892515)) (lf 3211601)) (node (node (lf 1155209) (lf 6641602578033813061672) (lf 1155209) (lf 1155209)) (node (lf 9298023808193998979228) (lf 698140415009931276) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 139104127639757) (lf 1153012773601722382) (lf 139104127639757) (lf 139104127639757)) (lf 963857187447791646)) (node (node (lf 10671546511) (lf 7822230229749414133804) (lf 10671546511) (lf 10671546511)) (node (lf 14564270277) (lf 1130494776001740822) (lf 14564270277) (lf 14564270277)) (node (lf 17114783987) (lf 9002758795676143108132) (lf 17114783987) (lf 17114783987)) (lf 1008913530995081268)) (node (node (lf 2751766537) (lf 131953475567668) (lf 2751766537) (lf 2751766537)) (node (lf 1108004270019068102) (lf 17181138992) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 3219847) (lf 129756868477008) (lf 3219847) (lf 3219847)) (lf 131955623100483))) (node (node (node (lf 1122313) (lf 6715425577628246376478) (lf 1122313) (lf 1122313)) (node (lf 1107986125593821334) (lf 1144030862041055310) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 16443613413) (lf 1153029265873731592) (lf 16443613413) (lf 16443613413)) (lf 3342703)) (node (node (lf 5704687637) (lf 6715425583125804515368) (lf 5704687637) (lf 5704687637)) (node (lf 17114325151) (lf 1130534357749841932) (lf 17114325151) (lf 17114325151)) (node (lf 9298240007367613317292) (lf 6125057704176870785044) (lf 9298240007367613317292) (lf 9298240007367613317292)) (lf 864783498371137576)) (node (node (lf 1400995) (lf 963864884029276204) (lf 1400995) (lf 1400995)) (node (lf 112713566560397) (lf 747687708499165220) (lf 112713566560397) (lf 112713566560397)) (node (lf 16577896665) (lf 1153030367264423972) (lf 16577896665) (lf 16577896665)) (lf 900825489529700416)) (node (node (lf 59926672416805) (lf 900819986267308086) (lf 59926672416805) (lf 59926672416805)) (node (lf 1810635) (lf 138001997496390) (lf 1810635) (lf 1810635)) (lf 3326221) (lf 1144052854756982908)))) (node (node (node (node (lf 1597579) (lf 7084369465202851627036) (lf 1597579) (lf 1597579)) (node (lf 131403384938639) (lf 9298059838636526469184) (lf 131403384938639) (lf 131403384938639)) (node (lf 794703) (lf 17181139024) (lf 794703) (lf 794703)) (lf 3227943)) (node (node (lf 9887797112474035109892) (lf 8265006123018195828766) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 1564843) (lf 698139315229851656) (lf 1564843) (lf 1564843)) (node (lf 16577781959) (lf 9076536751577721241612) (lf 16577781959) (lf 16577781959)) (lf 783715955829489692)) (node (node (lf 100615985488019) (lf 900812289685913640) (lf 100615985488019) (lf 100615985488019)) (node (lf 117111478853765) (lf 1062934733740933134) (lf 117111478853765) (lf 117111478853765)) (node (lf 17248952559) (lf 1098959680724140052) (lf 17248952559) (lf 17248952559)) (lf 918828892922937388)) (node (node (lf 8412526040113556504708) (lf 1080973873409228846) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 14430150867) (lf 1130512369261789222) (lf 14430150867) (lf 14430150867)) (node (lf 9445872513899808129212) (lf 140750642249776) (lf 9445872513899808129212) (lf 9445872513899808129212)) (lf 1008916280780783688))) (node (node (node (lf 13221568645) (lf 9372080982320913285148) (lf 13221568645) (lf 13221568645)) (node (lf 12282388627) (lf 1080981571198697536) (lf 12282388627) (lf 12282388627)) (node (lf 876645) (lf 1130538762373087342) (lf 876645) (lf 876645)) (lf 3178821)) (node (node (lf 9961593105863866925062) (lf 1134993975838097438) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 8389107757) (lf 138003205914632) (lf 8389107757) (lf 8389107757)) (node (lf 1080990369708572840) (lf 140751985016844) (lf 1080990369708572840) (lf 1080990369708572840)) (lf 1134996726765027356)) (node (node (lf 153933104447496) (lf 1080987067146305576) (lf 153933104447496) (lf 153933104447496)) (node (lf 1035937878814244998) (lf 118757658886164) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 16980549845) (lf 1153029266813255702) (lf 16980549845) (lf 16980549845)) (lf 95668451000366)) (node (node (lf 8486285992611741450374) (lf 1080963978207084596) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 9003002018649834406084) (lf 138001997414448) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 17249050865) (lf 1062968272469459012) (lf 17249050865) (lf 17249050865)) (lf 117660831105102))) (node (node (node (lf 4765048839) (lf 7527046288075924013086) (lf 4765048839) (lf 4765048839)) (node (lf 9002857884217955877012) (lf 9298167929425630068808) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1990851) (lf 1153003977105915912) (lf 1990851) (lf 1990851)) (lf 3318163)) (node (node (lf 10134659219) (lf 774711500119310376) (lf 10134659219) (lf 10134659219)) (node (lf 8523358271) (lf 1130494775330652172) (lf 8523358271) (lf 8523358271)) (node (lf 132507057823917) (lf 1153029266276384782) (lf 132507057823917) (lf 132507057823917)) (lf 131951999082526)) (node (node (lf 15100797085) (lf 1080963977670213676) (lf 15100797085) (lf 15100797085)) (node (lf 972888033719779464) (lf 1130511268676403222) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 17114783959) (lf 118758262046756) (lf 17114783959) (lf 17114783959)) (lf 864791194952532022)) (node (node (lf 11342766217) (lf 1080981570393391156) (lf 11342766217) (lf 11342766217)) (node (lf 123709622509781) (lf 107762542051396) (lf 123709622509781) (lf 123709622509781)) (node (lf 3350935) (lf 17181638736) (lf 3350935) (lf 3350935)) (lf 1144031961552699459))) (node (node (node (lf 9740205152082650513412) (lf 8264952079822667284510) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 3691421737) (lf 1135030259721961550) (lf 3691421737) (lf 3691421737)) (node (lf 16443547813) (lf 1062924286098538504) (lf 16443547813) (lf 16443547813)) (lf 3342711)) (node (node (lf 117110136283283) (lf 7822230227550390878248) (lf 117110136283283) (lf 117110136283283)) (node (lf 17248559293) (lf 140747891376140) (lf 17248559293) (lf 17248559293)) (node (lf 13503516619794991923246) (lf 8707601874500905631764) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 92369916117032)) (node (node (lf 88253503491431971867082756) (lf 8265096202707324796972) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1062970472097464516) (lf 891802896575283236) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 17248985305) (lf 1071975469576732708) (lf 17248985305) (lf 17248985305)) (lf 105558351306816)) (node (node (lf 130304812884133) (lf 9371846809433940754486) (lf 130304812884133) (lf 130304812884133)) (node (lf 2056403) (lf 1130533262130511942) (lf 2056403) (lf 2056403)) (lf 3326223) (lf 8264852999531353325596))))))
set_option maxRecDepth 524288 in
private def p23895 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x18322ffc6350bfd17de31a85f68bdb18d42f645dd8cbe1772327c65f0c9d17d632f85f48c6319e432942378ce608da2f8c67d0cb1176e34285f08ba31a0c2e842378c6208da004c5db001117662ec80088ba3174400445dd8bba002277ac48f00be0e3419a4ecd80b63b32752c05f1d49098618482609cff05cc73f4e738b1639ca0c1c467030539b602f8e6c8b3f161c2cf4e49860e3922723c4971c8d03a60a280e88a5b162c29645a58b1216922d4c5890b5116ae2c485aa837f05d40df41538282054a0cfc173033d06760b9819c833305cc0cc419b82e6066a0dec17503790ca61838328865f0c1c19744c98b1a13222cec5870b39166e2c3859a8b33161c2cc434186120d020acc14302b116862c385a09de70b042c9432b860e0caa193c307064d38960378e249db7127c76d4e4f85e2393a729c5891ca538be1838e2e9c03105c7004cc780b6017c6634ef1854a0a7c139443f873e0f5a105c43f09fd081e103829704153bbe1a88e2a9ddb127c7154eeb80ce38aa774c49b1c553b9e26184ec9d7311e475c4dfb85da37ea311c6350c4539f61b183849c4b05d41378e24826b127c09a43bb877639f2772c16f0432069a18bc303062d06a60b781a89d3f05bc76682191d3d3b8e02480249dc305440834e9582de3a5276fc4c30b46143a2f5c65f0bd601fa70fc0731c3d3b762f582330cbe18ba743c0711d0d0cfe24a8309067d3b6e184807107aa0d0276cc41107850cfe1a2833e8a4f0744029848d0a4d199e34286669daf077c0454ed5807e022a2fcc6830bf119c633e86709da707e4232836f1d7d3a8e30d82328d2700ec045467789fe188c31a8676877311cc1dc463382ae04ba1dcc3b91d450a46349863305213b4625a84629d9f11bc261851b09e13b36243839106693b2e1d588fe9d930994752467f861212541aa833e8aab3a2405f45279ce2149c2aa867f0c4539062b38276879305d472043c5878a0fd41e44ec7858a080a196c30706593b1619a8ec3817e17f43264ec18892144a314c3fd07ad186e314861a9d730c1c0228eb89ce305bc7384ebf89821342743c49506120d4c7434ebd88aa115c0124e979d2e193a75dc30908de01141a78eb986fa0caa1bdc37b06ee101a721c30909260d4c7214eb78aae118a757c51b1d5d19fe31a867e838305d40e04eb58c9e13fc32f86749d6705bc0298e71891a39c2758c21509fd3abe26185129d5b146c755c4910a253a8e1838ea29d53146c2894ea783de0aba6bdc49506120d4c19f4d799af635e2751c0491d453a960b7848f035135ee2c18d7a9d470d5c1964ea1841a033a74fc64f1d2e069a74ec1510082395274dc00b003211f41db832c9d330ee40844e978cbe188274ac215034d389e0398e269d270e7c1ed4e918a5611f42314e8f88fa0edc1ac463b860e18ea746c65f0bd509e6031808a84ef09dc14e82789d1702ec744c61f0bfb19f42fe4e8787a20d02742c00d001604b2741c00b025d0cee184833a84c301b419f425d84c20a5412e4135879e0cea098c135002a04c2722c5611c89065e0b98043032d13de06f810689e713dc22484f29d030a6c14985b10b55189633c86249cff12040cf4e7d876a101a73dc2ed04e139e606f812e830705b401981fb030539de1738e229ceb0c1c204840b065d39ce1d0852c8c9301543244e7184ce06a2737c01708c539b62478335860a0cd233dc6730cf539ae11c82ae9cd301240844e6782ea12742314e658a2e1792308c07f0c221a142f3462d8cfa18b2314c6830c511926182833500fe192434185e49cc7079c110468184922d3232ec6810cb90d661838359007e0cb218ac3030629398634186489cbf0fec20283809cbb05b40c14e5b8442144a72cc5f30c25395e2a5859c9cab037c0844e5385ee16aa728c41106360e02727c5890ade16a22ebc2bf099e16522cfc4170b3d043e2c3859d0b3e14ac23b84628217042c006810e8bab00242eb85d4868701c41a14e4d8b12155c2d4434386120f5424f83429c970bd42d64e4988e60c9a723c47503ba12fa722c2f10b4d390e1e783409c83125c0e04e3f84820aba71ec411070938ee11c82729c73037c09945ad8b1216b271bc30702e6012c0124e35873e101a719c34f0c3119be341866e9c632c8c59084069c5f1204025832a8c8b197c3224e2d8d0a184230cc4951c55177e2ef86188123051c048433d86120cf2715c309067d389e1848e269c53130c2874e2789460cfa712c4a10381070e0ba81c28207037c09640fd820603f40124e2383ce089a710c4110781387e18484a3068517ce33e85f28cd319f43344e1d88160e0270dc5870b3d19063428640800f001c000846509a20c54334867d0c85386630286609c2f191432f86169c2b0b1470245a78b12169a709c4c309dd384624c850e9c1f079c1114e0d88a611642874e0b888e11242874e098bc21a3a703c17702f20aba702c1e70411380e1b184069c03161c16984eb0b411a2e31c86058d1618126ffc1890596080a6fec30b061a101a6fdc2391bf3079c16582ae8ccb1a2431c463b88fa0cb22f1c60f0a2f1a0c30d45158a2a114428b45d38bc618ea222c5d30cca1112313c6930c4d37de1cf83c28d131a2c3444df5812608226f9c29504e5182e16582048bc317843054df1856a05326f7c36106fd37b626482ab080d) (q (ReplayFast.packedGroup 6 0x18b41194f258052013c03f4f2380960cb26adc04b1ab50ef602483bc9ab707746ad4e9589123a52790c0731c65061612581849e3f01c430c4f1d86ce3c6e2368314830b11ac0c24c9588da3252787c48700523c3a264c36109913c6611c8274862f0c5c78bc6470bda01fa78ac06d0c313c4e03f8e65034d3c462438f0f8716192267dc05919f53c3601981f51cb93c161ae803d03c209e2781c05d04ca06a26f5c47f033937866f085831bd53bfe11c82ed04e93be601e808a9daf0b2c7024ed580ca022a761c1e1007a01946ad4e9188ea066a6adc49708ea07040df819d1bf6066a6a7c48103393536240819a8cff019c33f4d2f80ce18621c4c27704ca24321c1c38307ee0e22696c48f00be08541c58e909a57087c24e81c29997087c72b462385de09d2061c15502d5027e31180c303be019406b8497037e083404f835b06ba0d146bc8ccb071a016c6b58c9b011a0dac01a8d4e99f30b941804cd3806a0dac666c39b0cae19543208e611999325e02d8ecd042e3b0a342c23904ad194625081be8c9707bc23140c38186188e04f835d199d030e04f80c306ba3542061cccb00b6027c1a28d791dea1944311848f0c96084c0d5838d0c9a17f406181171996016c04f83451af23bd43288623091e192c109838d0c9a17f405f808d0d0a3b5a325cccb1af2027c1a28cd31a560d6c6ad80d71dea192c0b7805b071a0c147818c97011a00d408985d499a73bd4325816f00b60e34182806301ae3c0c64b8155011a39e40978cf901b63be2342c6850185332e04f835506ba35c2662c43102d51a160aa86850355330617882ae992738342b849f7881a16624e5c0631cf11a0e02c8ed4813f027c4fb80650d0633140ef808b00763302341c9f700ca1a0c6bc89cb071a35324e5cd79013e332c4fb80650d06077c0458027007e00e424b81bf041a324c01d891f19a6160412e828d1395324e6978d2d19260e3402d808d06d6353e6a780be993f03fc07449f793ee327a6b7c301052a09c24fbc9f71e0a35424fbcd79013e332c6b7838d1ad23bfc06b8f031dea1944311848f00b6045c0d5821313ee357a785c469062d3bfe77a864d0bfa016c1c68d2b042602fc0468ed781ae324a6bac113017535be6b48d4d9aee160c6b84887823604644434d3382360cda67dc08d1a6133de10981a699a704e467e4ccb813e33dc6628d7919a635a466583b9198304e46604cf799a6027c6bc8cf700ca1a0c0ef808b0d2600fc6ba85831ade04e467d4555891e084c2aa4cf79af2334c6b4809f0b0634cc78083471dae35341dc813919ed3b5e6698d691e0227de6bc838d0b0627dc6b345d98bb202fa4fbc1cd13ed17fe2ff80be9d3f00fc6b6c473065527de2c1809f1a66015c6bb848f0ca6188432783391ace04644fb4d3184263a7a669cd791a62334c6674d319ada00fc32dc0651dad17fe1ce85ff0cb5334e6bc809f1ad2357c6698d3100ae35c41c68d51091e194c4fb86211dfb193c08c83389d13269408e898c9aeb34bc1a38d2c8bb317f42ec4d6d9ad237b21dec3bd0c7535a6033833c99a7357c0e68d5097030d8c04840c196fe2e0420340bd8bba188204fcd7900c6027c0068027007e00e4785812f02aa3bfc06080bd193f333c2c18cd2817b0e3402d8f03017a389424b81bf041a030c2fd85fd0c82193419a843d091635b464f8c9586d60c5205ec05b071a32546a68e89011a02f46a7c5fb0bfa19043268ccd862a10f419a40c19dfe027c0068063025e05540998f0b067a00e401f80271af2333464c8d69011a0dac6ae81631a9e125c0df820d1dfa0c4c31f86430bf217cc06080a1071e07e46ba8d731e1311bc28d84be9dfb0ea41f98d709a9f098c7848ccd1932357477e8d4e9e17018c19e809f007e35e46f685831af235dc6b7c3471add3c266a781cd1ab93c1e2c083c69dfb023402c82131df9332e666834719953c0e02d8ef50c9a17f405e80c3011a084c64b4eff810a027a744cc9506d635324fbc0590426069c74480c2813f018c6bc833d1dfe09e40ef8583013e3c047818583038a27dc1318d591cda3a5c752409f8b06018c19e8f01013e3c0e1c68cd2813f018c19e8279038a077c06b8f01068e331c182809f00c60cf40ef8f01198e160c66980d703be07147814df39be60c0204fcd5b0772027a781cf031e0b160c6ac4f03891e084c0d3861f0bfa02fc04685831941027e6ad84730af6027a780c5831aed3bfe031833d0116035c0e281df1af235c46638ccf1abe326c6a8838d042602342478e9e9dfb02ec74481a493ef04c44fb8161050a285a748ce911cd93bee23c832a9df300c42ea4d65896a15ec2c0852d08c533261768272813f33e46648d4b192e35946ad803102de0234738832b0c3a0d9c2ed85d501da027a77bc4910a3e12fc2db8e0a9dab3bd424782131d213b262488e2899a30e341c58cd09d3f02fc74481a69d23194431181a69caf12740df4ded9ae20d1c6b545558aaa06aa342c263026119de26086768d07128c1a0467d80c238aa33cc4871d3d19ce1ab8ed48cbf16346f6452784ce149a32cc3071d21194e02f8ec88c7b161c72b4635872a0dc20c0c16d0301061e0b6818682ff05b40bf418582da0612189c30306250c661818318835705bc0d541a582de069219bc305066d069e0b781a686730c1419c460d8c7a) (ReplayFast.packedGroup 6 0x8242f6866b017213047cf84670306184c33484d106da18b47ce81470286033c58c41c3830e0a6415582090bda19ac05c8f9f07f61014200865f004e2b6454c846703aa3974307851712ea070c56e80531d29070e2608ad908ce009c0ea8e5d0c1e05b4007801105320a9c24b81c309f62b941818485088a1494231847109622be412c824b12b51216242848715fa2ba47218aee89f72b640b6800f00220a64153804908e62b4c12b84630492149438b8949088a121427d8afd0ad625727d4cad3026e2b5a4bac299055608240a381431f5223520c3c299055608242f6866b01723e7c0c38ad912ea07140e38fb515b925d6233803f0982009c7d98e5c830f0fec20285ed007e0e1c14c82ab041219ac05c84c11f3e061c4ba846703063ece30986691f4e13427cec217046525d601f8b7d129b0dbc04288dc830f00fc0e2818716fa0dbc4a6821512ea2dda0c3c1c5007e071c0c3836f1f6d061e0e38467038a00ec26080270282204c268866d0bbe25d40c380f3166102e67cf840507f62bd45c58fb301722b1401f838717d60dbc46e81c71f3902e657a802703aa060c30985f315ea10141fd80b89f67119c57a81c50306185c3228fb3007e01245628fbd827a2d1a05cc385182e0db420283fb0802051c0a1894d10be028405c8fbb819e38c27d9caf5004e10140a083fb070e2fac1b78813062a0c647d98ac5007603d45a34fb3869a305a335c5ed05320aac1048405028a05041fd81471c6e00f402383870cd62fac57a8ac5168e0dbc0fc88131f6606347dcc0f312a93ece46e81cf1f3b3ed45d6466b87f610140a381451c6e0e1c2f6803d05320aac104866b1f3a051c0a181f91f660dbc4a68975019e3e924bac94d054206fc25085ad12ea13f44b64fb383f22ac47d98fb797323ed624b81be9f6708540e788d48cd7011c01e8147028a38dc013818d1f3a19ac5588fb1827a2cda30dc2150912014c119861b034d19ae0fc814106de1194769894d1026255433582150c8a0c6407c81dd16613ea610b80cf15a13e7e7d48f9f15e13ea60fa81f9170d3e967d2821704262eb27d2c40507f6100458482151c613e860a38143019d17b614c82ab041210141fd8fa117922b842f6838516f207ec38f836d178117b65708bc905320aac1048405028a0fec0a381731c6e3e8c012838717720714184836f08ca00d45de8fa90f2e0c540448647155a17b47d24fa9869207845564fa3828a051c7d44fa19f460a641558209080a05141fd81471f4207dc0fc8ad902e638dc012838715ca0c242268ae903363e9c57583471f5f1ecc25d87969e27051c0a180cf041a3c4a7d4c19b02e611340124fa185320aac1048fa31f420fec20283871f4e1c7e0a281470e3e1c840124fa79f4e0db41b48ae49f4f2bac1b78bde9f430a6415582091f4205140a383071c6e00947d38fad1f521bb27d6c35b1f573eac0e381d515513eae5bb81cf15493e9e0a38145060e0094227840507f63eb27d1c299055608247d08405028a0fec0a38af117523e8c0128173089e2e1c0fa81c70dda3e9c5f38fab1f5b0e141954fab85320aac1048fa989761cb27d3c299055608240b98b8715e207d420283fb061e0e1c7d3871e9f470a6415582091f422ea4578814702860c1c1848be717fa00d4247805f1f522e1c0fa846d038e39747d1860e9f532ea41848bfd00be123c1838be7006a11340a38143033607140f08ac1069201fc2f28fa38a2e33dc0d38ea1163d3e86202814507f6051c0ba8025060e11341c38fa315e23ea47d08b869f530c1c5f381f50e423e9e1b58c129f4b015403f4fa387f6101418383871f460fec2028307070e07dc3908fa515ca0da45754fa5860e3e927d1c44d060e3e8c0fc87211f4b0dbc1b68bde9f472b647d0c1dd03351c4e0a281470e261c440124f9f83ee2b627cec03d008e2a6409e8ad28c7b104c167863c9f37026c0a74f998a0e38aa26ac4d509ba118a7bdc5bf1ef53e5e0bb817504413e5609081270049067e12a819e9f2707b41134f91860e0c2c1bf4f8f89b6134c2314f8d8842108c4524f8b835a08927c4c2d50b393d8614b8293035e3d820cfc47f033d08a62af85a8844b08a414f82249f0f13841bf4f8585da06b477882229f0716dc17a85aa9c370b2470d4f8187ea0f6a346cf730d193d5e0758f569eff11ec0cc4f7d8ac216a27bdc2d51c353de62da85091c893dde2e08f758a8216727b9c65d075d3dc60db8e7a85770aec29885929eab0b4c7aa40a5815202940124f6f8312078a7b6c23904b53dae23c832c9ed319942ca4f6787fa0e127b2c40d0b393d562068f549ec706dc7b0c0c704413d562e28f549ebf080c23d819c9ebb0b0426585949eb7062412c4f59873e0f627abc52f04b5116603580248897112c22c4f5589c6386a7a9c4e5016208227a8c0710205324e24c8c929e9f127c19d4f4d81e605327a5c2a504093d2614f82049e8f03241134f459c16124425f445988b213b27a1c1ad04413d0623a81989e7f25ec533809b10613cf6038833c9e7711b47864f3988ea3cde01e819a9e6b074c7864d6986aa35a2799c48f034d3cc63088f0c8c6701a43194f2f80da3ba2785c3ab1e1517ae2f58620999701ac6654f2d849205fa791c4811e453cae02180d89e53011c23f825503390ca60228328865f1204025832e9e4f))) (q (ReplayFast.packedGroup 6 0x256e4d1861892972a7c14c82a704ae09244ad866b8a422b3219fc33f0cd612541848405028a0fec0a3894b133638dc1c08fb913470d4c55e499b800e252c28d84c308de1014155829907f6080c7d9838109e1252e57c866b15522a6432282ab028a0a64150814704462b1410a899b1c6e0d3c1018aa503ea252a4cdcab9153210141fd838115620dac475899b0976268a57cc66b15520734322466b8c8a07643228495061210141fd8c2715ba014c7d48af907023e7c03f85e50a2e3a5457a866b1f712be67d48c2715ba014c3228145028e38dc1a78af91da62bd403f8e651d293ea66138aeb069a2b9457783b91d0e3ea2613c33f184d3f0e0248b3a9f8304f459d4fbf97420d345cc4fbd982e0d345f54fb9800e11bc15581450532051c261851b09e212fc101818b02e60092613c645092a001c2378309080a0aac14c83fb054e10047198381184e130c28d84f109da080c0b984631e7714d429685790b39309e0148f3b00a601fc2f285171d2a35ec6134f3b9e76051c0a2830902e600940238b31026e2d547438ba49e7700a47dc8ba117322ddc79d8c959c2e32527dcc02900a601fc2f385e51c5a145c74a8b8b1e762faa7dbcba117322ddc1b581f512cd3ece1a78af89f632b745d68b9d15ae2c227d3c4bd0e713e861118fa09f3f00a40178ae49f3311b47984f259cb20282785c299054e07747a08fa30a82011c12d467d85320fec33e4ed3805a00a456c4ebd8a1e16bc7be4c1b83aa3cea0cfc047033d301e248850e966b15e45664aff825e09d257ec58315990f462f4862d07a2191257ccf2f01b12b5e0468391192d25d618e802492e7012427b433780aa0cda4aec4c31ccd255e6038c0b0ae6301233ec5810cf925561338746929b05140a38ebc9293088c067485f8a36130c6b284be8cfb160c2ce4007800e19165e2858317ad17b609e8b34800f17b414c82ab041210141fd800715e2217c1c38be712922b0401e8f9f0c8a021c5fe8c1306d60d1c4b34645800e17b44a48ac10c8a021c7744645800e17b44a48ac1007a2e1c42f8be715e219f401386448cfb0aac15081c5038e2ea424b81bf06aa19f41134949800e17b442f8be7004e2bc44a48b87008e1c5a4a4c1d51e76185c746894917fa01541a4807e92930754322cf3b0c2e191419f8c951825217e01f804915821c5e09e8b42830f05044b780f51025025e04680a0800f0a6415582090bda001c04b818703f210141fd8717070a2ae41b68971101f147c5664717830e10141fd803f070e203c01f803b166e07e47d38716901f0fec202803f070e00ec01e81f906de1c5c5968b3b12e2021404388dd12ce071c1a38b31167212747cc81be8e2f0504409803b007a0a6415382571f71061e54c803f007a00ec7cf81870afa2bfa0c3cad315b22b9414c83fb054e100457c825f078e061a335c35315dd025e04b8aef0b062bfa32fc055028e050c067821f15ba13ee0e784a3891e3c4a1e8c233041a3e8406c424f81ea2ce204bc1f9000e17b4013829905560824202814107f60a9c1e8817b02da119c0ea8f0d0c1e128c1c284fb060a0154798834906962f7c60d804904be2cec127880f12aa025c07685d089f701dc013865f068a036479784fa8cbf07542338f0d0c2e3a3430985f303f23cc4792800501420db47d38b1917ea0d3c79744fb97f2160c60544a38afa1604616448597f20d2c60743d183f217b414c82ab041210140a283fb028e0f4424284a31c6e011c0c6838709f6197c1b78fb08cbf0504409895501e6160459f44fb87f610141c38299028210042d083c71f4e2554409897312de14c407c8b4a894701dc0f1448587a207e403b800705320aac10484851f562e4428f88e4890b17b414c82ab041210140a283fb028e38dc0238f41070e07e414c82a703b2096c46e857d06de2fc21e8c0070172051c0a1821f019d02e603b80d8800f001c0ec80070bda02e418781d307a102e605c8a9903f20a641558209080a0fec0a1838715620dbc42f842d12d902e615582a10172070e06a8226830f0eac1278956800f0aac05c820d0bda0a641048007004e061c2428a99007e00f45728f9f15b211940e1448583f208cc31586671c5a3b4c0c183d187a2012c01f8aa487a32ac401e8b7c830f10141fd8af5158a07e401f8387129a2faa003c0b9041a17b401380071f3e061c23381c39cba01467938612800f0aac15080b90446089c2f68299041210140a283fb028e38dc1c38047028e051471b820d004e001c02881c307a207e4119862b0cce3b4c7d843d195ca0d2424241c3828e051471b807f0bce17a4320862d046607e45728ad31e162bbc2c08af880a32bd45f581f906de077446e4007828e051471b81c300a201540a381451c6e050c7de8007025e0f44222c13d16710f46028800707a204f459f400789822b5c5ae81f906de001a0e1c055068a121422281c3180112161a281c315d111160fc82330c56199c7698bdb0387128c13041879f3e2b645c582330c56199c7698b7d009204f459640b98cd6061c0e18445154a0a6415582090bda02e47cf8147028613ec2f4862d1f3a121227dc027080a0fec20084fb00fe015402880c116a63a1c5c144fb827a04ec5968b8316a601247438b7d06922dfa242c0cf160d070e0c3866b038611160e28fb51f55070e0e182990556) (q (ReplayFast.packedGroup 6 0x34c41c88c1709863aac28e8c1e81470aac15080d50441001615582a1028e050c05183d1000a2ae419f8bf500aa082c3228aeb028a051c0ba81d9031635e47e0819f004a0c1c5ef83491f31067e02a819f00920d245ef419f83ea01fc79885e708da38b45ef8f2d1f85062e322833f000a2ae45fa820b03b2125c0518c17090e01540a281471c6e07745ef81c1069201fc2f28e61066e0f2c0c5857b181d062e0a282a1054e050c57f4187967604dc5b240a3800a2ae432281d90146001c261833f0a361244289800515722fd402a820b05560a840c3822109462e820c3c0070986146c2488513043e0362051c33f000a2fd455c80070556051414c8147090a0d240778bdf1c6e080a002c18b0416028c322833f000e067c1c98005013a0dac574824f062502765ed805507160e345f58b110986146c2488513043e13ec5cc40058146062c105819f072619141b3833f000e1014155814505320a841fd8401028e050c1838e3704063b3c1898441018230040ea81f5030e0e3c315862f162a176c7168e8d019e05fc03f8223000a05d404e802501e6012459c4441880a0fec2008147028601541c5838d171638c40ea81f5019e01fc1068edc86270c4c574420b828a051c7698e371f3d067e0c5833f033e2ba41a586450416121c57a865f01b1082e0ec8648833f062c05183670c8a0cfc003836b033e2f6c1a5820b1d9e1102105c645067e028c1b5819f03162f6c1a580070416146c220cbeb03b23c3a105c2990556080c0b981450282051c41887c7004a011c0c88b3701e6275a0cfc18b0c8a028c1b3833f000e0aac0a282990282051c71b82031e7e0d9c7678147028a38dc237840507f6100410580c1180207540fa818711be067c31584bb090a38b41938f0d076e2042105c521028e051471b834b033e07d45c8419f896e25a20c5c0a306ce191419f80070556051414c814715322ad41b58ab11c6e080c5528ecf03ea2b141c5866b12f5028e0038645067e10140a283fb028e028c54c819f154a38dc1c08ab104163b3c248851b098605cc55a8145028e144c220838d153a087c55487b3004a062c0e6892e88832ad40a381451c6e2ac41a38a4d15fa0d7a105cab5068e00d40a38143158a0e2c2438ad708822a7432b8655019e1904337820d04160c520cfc299055605ec10180a3153219140fa8007067e11bc2028145028219f454f869d0986146c2488ecf09de397c0cf8049063e3944084469d956a05140a38ac5071625b439187251dc6397a33ec299055605ec1018a990c8a07d400380eb12950f464a480d8863f078c25f40ef88de0c7a051c0070c8a0cfc23784050556051414c83fb0802051c077834b069a12145748bdb077238dc59c8203018207540fa80a3030e300418fc4c30a3619f42774187828e050c7ce82331d422c52051c0290c56176c71680a301e605fa077c645067e03bc57481d9030d0c4e1c58af4830f01543228145028e061c56c8e371f3e2b9403f85e70bd219042f88315088210f457a8649049f0e3432f8ad0830f0154003846f05560a640bd802d040601fc2f385e50bd2190473085f11e362b942208af50986146c277819f15ba3bd42478f1315a103be322833f000e1014155829907f600a4189817b03aa268c10180ef07022f6c7678f0f17d503be07786450626075414c82ab02f6080c1e8833f0282093c409871f12ce0364024831f12de061c3778b38849f0c1c14c82ab02f6080c3228007067e11bc20281450282051c127802502ea117434e871d01b2394425d872709de236c08486ee91b707540148b9d1816014c2cb8f31102311ac602424f85320aac0bd82030c8a0cfc0a08049063a0c8c408896b01b2093c377c1d50052051c0a180551e1e3cc403f843d0bce38b40bf80cf1e2603e45988b47035a34aa1e8c145028e1bb446e86ef11b625d472f43138c8a0cfc003840505560a641fd840107a2080c06081d900aa00a42378f0f00fe2e2c2f284c30a363b3c73084ef1cbe067c18943d181de00a43228007067e10140a283fb028e38dc1c083d1170607140ee8b9d00a601fc2f385e50bb6145c04b8e9516c12e0e0a3814502e605040ec88dd10121bf4012804703222ce407988fc87a3015407780290c8a07641e8807e96c307740b98145028e2d84767818b1f5e00925b0c40505560a841fd8401028e050c1118fba88830e2c1cd431380aa3eac22040ef8626179473085170bce19140fa81f30052001c19f846f03b22d845c18f0f01de2e2c261851b1d9e13bc72f819f08832ddc77a848f1e262c1a0cfc30705320fec15384011e76399a077cf0f060a19040f98029080a05140a083fb0802051c71b83811d9e2fac18a843d088211a43248c3d071a067c7188b471e262eb40ee80ee970719040fa81f3080a05140a083fb028e2dfc71b838117b63b3c1818315180211042348e95180a2e740cf81dd167203be404809501dd2d8619f8b60862719140fa81f3067e0c4c5b0c05500a62e745bf81dd1f46011c22243138c8a00a41894af996c204dc59c431383b201fa077c6410baa03bc18949a3869a325460d499b97c60d34607433f800e18641a9833f0a4230b24adc141028605aa19fc61906a62bbc30c8353181e256c30c8353080a0fec7198381067e2f8c32282ab05320dac0ec892f03ba080c5c181f512e1) (ReplayFast.packedGroup 6 0x1c7e2b7827a8c5f11ec100819a86b30d6438f803b038a1c941ae824f0d260184033833701ae1c8a1acc46f038a0a64153862f0e4a0d74045806100ca019c19b80d70e463a3c1ac825b033a0f8c2c1809f03a62f5a391c19f0e4607345d08b99068e3ec2392c0d7000a01945e281cd17491c8e5ce81cd17791c7e032848a8e2f0344002471384320e44388ce8910dd18be0058039000918460a2814708b61174012448b81ae00121a7c11108020f7415082ab04422f045868bbd172a2f345e9862f04320f344d2419f880a0fec1c0800500c2019c5e08b0d15c22ee45de838d0e45001e0038c12817300ec08440758bc63972003c075000e035c578407581722c7c560804f00ea2e1c0168bc903aa1c4403f85e71c5a0614619819f17fa0e34324848b186e15cc61c419f80ea2e1c5608bc903aa02e458f8711000e2bc4155819f008a0c1c150820b175208840f18213069e23a2105c145028e05d40398024833f01d45c38be707f610141bf80b9163e001c5788141028e082c560834d009e067c04181f3016a010438b420b85560a640a081470072081405a419f80ea075c5c3408388da00dc3088e5c80eb001c5788145028e05cc021819f17521c4c03a8e37004a2f9c1848bfd00be123c5e4808301a22b0401781cf1e25020e0038af1028e010c0a28075179205cc012830917fa067c5d482ab05422c7c110820a80eb01d45b68083179101d638f8bfd0e26067c5d4811101722c7c03a8bc881071c7c5fe8713033e2ea40348063163e2b040e7868280eb0aac15080b7071a084c03a82210106267238fc07100ce1c7a389c72515821c461a6871317ce308c5b683b90e211c963928345000e2bc4021806717fa0d1c5f381e11d2202c474f4725800e2bc40218173028a051c71b802506122f9c1a38bfc833f067c032806f0e3f2db409d8ac08e2304dc5a1419f817207740a3814502e6001c5788043004a0c245fe8b1f071a2f2438080d703b22b0205cc00701a62bc2003c711158202e458f8093000e01a40cf471181722c7c04987108173024c05c8ac10e3e0e345fe8067000d1c7e38f8ba9016e10141fd8093070a0aac14c8141054208245e48221042620644d0809b129d1c8e1b583470106293238fc0b91582024c0328006817302dc04980b88e270d2c5fe8e8718451c4603080068ddf011c7d1469d80d6033a33ecbc1182e3a545d0466b8582165208ec11d0aa62dc232fc62b0c5f0e3c1c68c008c5710141fd8401163238c41c58b1489f70e34476424f828a050474c41c386963c3a0cfc13b16d9062e002800b155a062c54e806b05320aac0e18209009a2b0454c81f9033e203c54c8ac103f210141fd8ab9070a0db44b8419f95522ab415582a1158a088c10a819f038a0cfa0e1c00503162a74036806b155201a455682ab0542093c5628223042a2cd40e1424f800a062c1278a9c89473b7c08743d195522ab415582a1158a088c10a866b1325093e248824e867f08547518e94866f11bc00b8019054e1004248885e849f146c26180c70a25070e5518aa9156a0a841538401159209ec1ee83cd04d6263a0cfce911f5623520c5c0b701b1028e23784be810f157c1eb4005810e028c24e8007098610141fd800502ea0d541c082a103160704237851b1d7a13b20c5c00503be021a051c005010e0aac15081df092e070c0df4087833e0aac3228007054208840438fa509863ab2043c64507a20a841558221049e0a6419b8203000a050404384570e221a7c0fa809b16fe1cec7778e5e810f028c32282a1055608841278337000a10140a283fb028e0d541c0808703160d14012840507f6100419f861909450d560a28147060e00fc0124087814619141e882a1055608841278299066e080c0028405028a0fec20081470702062c012808709f60d54251c4a3173913ee20283fb080218647db84a3838e0302043c087010a23a21e8c2a1055608841278337014600143228ae915ba2b4456c81c704260f42220c5af0b390f461848145028e0cfc4a680251c560224378433f880a0fec01f8381010e021447688e9072623aa127c3370146001432282ab028a0a840a3824f033e088419f8add15a22b640e3838d042623b439f808500490cfe15082ab033e0884202824f05320cdc10180a3000a191400383fb07a211041c0833f06d6128c27d81f5010e259a27dcb77198e2c1c247838d011a084c76244a3828a051c012871f09461ea2220c2a1055608841e88145028e00fc4a6802508ba11047548fa4894707d41c68b0688831cdc0448fad0de10f460a28147068e0cfc01f894d004a11747548fa50e221cfc0fa8cd0867f2df45888b9903ea0e34109894e86270aac1508fa0849f067c14c82ab066e080c003840507f60c1c1c080a30c8a0a84110824f06263b3c7d24337814600143228007080a0aac0a282a107f6051c0b98e37007a0e044a680250316067c110824f06263abc7d243138e7a1d041b5838d1621093e56e8ad104170e341098740833f0354002418b861200143228ae917b60dac06a8309173a0aac1508221162a084c39e40a3800a05140a380a317ea0c240c58173007a00920c5cba115d6001432282ab05320a841018d7903ea071c06a82211632084c46a80850e25028e5d080050c8a028c0e68aeb0c8a001c247805f028e050c0678b19011a)))) (q (q (ReplayFast.packedGroup 6 0x61c002818b00c2018c1ee827b023a3e941a78b58823b050c42188f511de0474473418780fe125c003851b00560d6475c818680ff001c28d852100560d6403f80051d72067c0bdc31302f62ef45e08bcd172a2ee4586805f068e19e20bdc17b0009067e566800505560a8406881df044e06fa03fc0070a3600ac1ac82ab054201fc75c818700ca01ac5568ab515722b145588a9d044e197c1a382171339061e0bd80d7155905ee06b80c1956a2ae45628ab115520d1c696407f800e146c15085210b5600ac1ac818b00c2019403f819f1f4a0a8403282ab00c20884031808111ea15ec0a182a1055608844218299054e09c4180895b11ce0f9c08e88ee80ff005c0058019054e10047478efb09aa15ec296402b805601fc2428007005601fc1a2807711d23ae41dc800501b201a40c3834b15f102761c88bf480ff01dc03f87250009020e09d8b6880ff034c0038309088a082c15582a10442192401583451e3e0c24222820b0c8a3e9415082ab044200ac1a280071d720a9c7df899b1f7a04d413d8233069a2c445ae8bef071e013e135898c805700ac322844506b2001c04e804f0182128c5bf802d02f6300403f808317b501fe0ba8359000e05140a08147060e0df401280b5009a01ac0f9807f162a17a410b8f2682f7013c0158007013a03042518b7f092e05d4222846f06b2130c28d808317b60c1c1be84048107204c04140c18056013c04e8445000e0d640a08147173a014c0d3817b0402030405a802f06ce01fc2f385e50c82145c18a8e7108d2255a0d3c04f00562e740298645013a001c1ac8b7f005a01fc2f285171d2a3004261851b0922034c15582a11cb5020e016807f0bce19040a08147010617b478d404f813a034c18484450416069c029804f1611069e1508309088a082c15582210c8a051c0a281a7004a05cc308809d000e3aec24a83591d5217c20d3c09d000e3aec1848445041619141ac82ab02820a840a3804d00e201b411086491f4a17c410080b506ce1a0c017807f0bce17943208517062a19f421e857d034e2ed2341c13b16b919f60178315087a11a40d38bb08c93125475745f18c9217c45ef867d005e17aa324c141028e2e2c5f5802d010601fc0f985e7016a190478e45f18282051c32481f3016a0d9c3418e950c3e18842f88e8d073601fc1c7802f16211a0e5bb8b99005a3c5c78d4649867e2ddc0418b98813b01dc002872506b2191401580050c92027402680170032001c237807715d200a403f85e50a2e03640358b9d1d2a3004261851b09221012324cbf500e208ce09d8b64813b0d9c00280770e4a0014026802b0c8a0d640038ae9101e00a403f85e50bd2145c2f8804d18023a541cd8b9d00d6197a015c09d005200ac1198f9f15a60ee45774233800e111404e802d005e000c322846f06b208cc6bc8b7d060e0df406988110d060e3464b8b77171605d424b84c30a36101628784ed0e7a118a119c007088a0274017864506b205040a38201094602d41be840517321a0c0698b10813b02743d48055066219142228359000e08cc25180d300fe1794730873b0c9218ac32f8ecd182d192602a835900fe179c32080070282051c3248969090e07cc05a836706fa3c6c5f544a383ba18ba119c0d311aa0cc4324862b0cbe25245d0409d8f52001c23784c30a36027427680b109dd027624880070a36130c3d480550c8a111423783590556050415081470946236c03f85e70c82144c10680d30442399c11980b51e160d9c04e8f1b062a2c1c6bc843d103102761838359000e11bc261849111b60cc45ef809d0f3212f4380423380aa0d6403f85e90c5a19140f9823291b7006473744a38922146c261845f08c2128a39ec4c305320fec39e85a3021d2356243848f17591ea602a835900fe179428b800500ee001c40780d900d601a433e8f111cc2145c02a8bad16de123c3d4480f802e006423784c30a361244231850f05420a9c20085570b5215f42964737862a385c72e45ed86ce203a222c00b000a01042f6800b000a01041ac88d511b623ac4a78445027a002c0028041004e2d1c58184870e6d25a62f385e51c5a398419a843d090e39745c5494f8016252e069800491b7252c24b800b000a0044003846f0986146c46d8e669297252c46a800b000a003c008800708de0d644a7800b000a01145cc8b9d0692009c5d68313090e1cdc5844967854216c42d5494b91aa002c002800f0022001c237835911d6252c4a7c4c30a36124423188db91b6130c007801109470a641fd850f09461cf24a5c1a1004e002c1898949162a2c646968b209293014c0d0807f0bca145c7308e950cfa3bd460048eb8016001402288e991d20d241a68bf491d32f6c1a58bde91b713b405984ee91ab04f4005800500822cfc0058d7a90bf05cc021802490330e343244813809e034c58a480f83e602d2202c37d17bd0306202814107f610040a380c1101e2f6a408c141028e2c44583880f86fa080405a47a99a663a9239ec2a1054e100429685970b511cee5838ecd17151cde1c886488e4f122474a81a704322c32392c06d01b10d6600381c50e4a18bc1ac818b0e4e076409d8b588e4f0d640e287250c5e062c002806f03a207645ca462f808618ba392c3590e4a2ab40e98aa48e4b075c0ec8b788e473eac5ca8b7903962ab2127c049049d) (q (ReplayFast.packedGroup 6 0x10442038377078d309e17585b90601308e1208272874f0e9c2964c1b88ae1174287483781ee20da609c0f91c120aea015c413005530162e183008b330f8c749430589c2166205ec305017914f620b853c980310a4547453d89ce14f42cc4aad85e22ab25fec49508c52fd629f859897df16bc2424b1585de2c521f0c2a507c102f602f80bd0e012f9e5f384a297d70b942dc85611be52f9e15285e497c716d42424bdf836e0882136c26d04412f6e102804317af11d40ce4bd384822f3629b8e72829b11d410340f9857203e40a6455d8aba12fa5e4c04b1a9d2f16173830097831a3c2f087368a87150c2314bbd841208140218dea9773010c020825690df142c4374bb5801604225bfce5516fd2ec612d804704b12eb601d81e297530b3c2a584130b412e9619181051c410e1e208838707fa0f1a5d0c03f07052e765bf803d04ad2ad655a89f5050e245a5ccc4cf14dd2e561c68da69723046c08b88c6971704947b84b8788ee13ba080c101032b065412e43e18b460f825c1c17702ea088a5bfc257166a066a0d8c1b104492df611c85450a72203a5bcc58d1d4d0f8610e827286370e7c1f0841106360efa5b7c125023e00925b6cb5d00de08825b2c411163923be2c588ee96c30104021825c96bb089c110849d03811106167854108812d662088e34968f0acc17d4ac185de2b023d6c7ad0f5e00925a1c2f11ef92cd612b847f04b52c861778272903308e440c462584b211ec39541fd8c4a07f258fc2df05f52c761f18df69633158413a46658cca0bea58ac12902b12c4617585bd06012c361ff83f907812c2615a8b0781ea053257fc06100ca088257ecf4906010ebe07a83ae95f3115422d850e95a30b2c0c88ad095eb0044011810895e30e942ac853912d12bbe11c827095330b0454c4aeb972e07445574ae984a20aba572c68f0bc217a2570c13b19112b7611c856104e52b66031813295a300e41014acd80ca0702564c03b04b9253617a894c890b1584242473f89be1cfa562c28f0e0d2b062b3812904e92ae61b68594954708e44d18dfb0b162a8a55ac28f050a243a558c2b70b252ab62b785ac9553076c1104aa589c616fc22c4aa3847237ec176858d101d2536286850b12992a7e2a2818f04b92a7627282068627394c2808312929f05e44a74a998b2a382438b4a0d8b1a07ac15749a38596064c2a282589343051411d8df8819b0b044d0814c8197033406549a19c123bca312c6250c11266e03781be81f703ec080802492f71a2c17d497585960a94128820292df111c760464b854a0a5c155864a92db0a9414b82588197032c012496b941a04644474969847a14b2395c25904b6011c0cd47298e521cac231495b8fc21f9423149578abe392a4a7c23b004925361658df91c0e08f423141af835e033411248f5844623d4113464b9c0e192c157494980863a4247ac06b038123be11e82ae91d70abc70381eb08c523a60c9820691cf006c09948d585ee16b2437c50d08c520461f7881090bf142c264481985de0aba409c3fd06fd204618d83c4901f118c3a081b904e51ea611c87268e83156c2b284628c4708e4311473f8596064c0f382048e7b140c28384628e770d1c669455580be15521b9c39506e51cde15c8f4c8e4f0b2c7ad423780b233da0b8c171046d1c9615e8f9a88b30b3c22c47178582053a380c05f1e651a0e20d8f7a8cfb0e442438217098213fa33cc04b1a99192620d8f888c8b078479c461186b63a7a2f8c04b1cfd17b616086050d1205347ab8ef28bd303d42f3c2c1029917960d68e7a8b3f156c2b284d489f7102c21d44eb8a8e0f0a251c2ed1e85121617b85a888b315042cd4445854a0a540c48204811f088c113808f08b110161658f4b04b10f4616581891e963d6a1bec29f05261394104435980920eec7b5435389d6167a1a7c2f50a12169a19bc55d1d6d0c4e17b8e530b52141475b423385ee0562105c37506f2101a0d3c47712b9062e1ad8d2e830f01940ef867282f7018c71c40ef828a051c42f402b8a7e1672003c02b000e2af4077813580c21c5a077c2a10556001c245806504420204033835917f22f1458e8ba5042613ec60740c197f22f8c1a38c0e80ff11b40604007800e01fc033848a809f02c42764007800e0d4c03f40078056062c03f800705420a9c7438aa3009e2a942518201155203bc138826507a1013e015818b01a600ac003807f15723a1c5518aad03160c2415582a1054e2a740bd80ef158a089c1c782170c3204d40398ac904f6013c554417b9d0e2a8c02b80071d722ac401b846d06120d640f980a91cba082c3078aa90a2e33dc74a848d158a2b2419b8e42818300dc39b407f805601fc1ae8afc80ff001c237802b00fe030424b84bf03be2bf2060c07f000e11bc0608491101e03bc25f80050402047606b81e2818301fc003846f00560d6415582a1054e1004111818702f6030403080631f4a020405184930b5a09cc1ee811c818300ac1ac800703163ae4060419f806e11b472e417b800e001475c802b06b205ea0c3c2ab0542088c1538401155a2ef45e68b9511aa061c002831300722c34308894d0722086425f873f0e8235920c3cbbd00be2f340a1806100c62c343938b59072208643108efd10dd01fe0158359000e0aac15082a70802148428d85ab00fe125c24984a90446) (ReplayFast.packedGroup 6 0x12b411b8ab317fa16342c5846309762b2c2bc8ace89772abc555858d05461624154855104ce09cc616876115b212ec50e4c2d861e24bc2c18ace97fb16342c5830917f92b862c48af895b30ab415184f9042a088c7d343b7876e3c8a50ec50f158d0f3e1e7857093f330344a6cbf306922b3a497cabf17f60d245f2467b871e2632329cba300be2fda11bc58d0b1605cc183848108c5067e24781c7046e178c0cf461f83ee397230ac1f7193515662e58bc480030d1c1b48465066a000418a45338922147c25f426d854a09b2292c4e50a450eee2c4894c876b101424984be86ef0b3c2068f76834b0b2c6fc8a0d0a25062e0318692830314cc6e9405d8af215ec2ba8525030207141a2867b0b3e07840ef8edb1b2e371c6f38d811b66352401b826500ba061430785171d2a06946f282131e5e33a20c0c5250af615e40c08d9703be3c8430a41818af215ec0c58c2d0c2a18442028345007e0cb4208852503c2185c0e285751bce374c6c08db3049611ac0c0860f0a2e3a9432982631a920ddc1e18b1d07462b621bbc37702f506060c08f3503ee32fc75c8de286ef15e42bd81e1097210142498559076a184418383bb04160ddc1b08de3197e081c23189f90e59062e2bc857b068a3b6c6a4818b15c1185e2bd8579185d17d601981f5012e17cc2fa843d0c2e3cd22f9c237012e17cc30f45258af215ec292892f009200fc4ff4615991218546e949ff991204f4691492f8a4a002c24983450af615e4715859f8b3e374a33dcc891b8e0d346ef45258af215ec292867b068a24bc644467b991218561a58dde8a6732241a48dc68a4b15ec2bc85250a66167e6e383471bbd14ce2bd85791ba6124c1a28eea8a4b10142498345097e0c1c196832b0b3e035c2998e890a4914ce2088405092615e427283850a46081c1b0817313fd14962bc85751baa101424984bf06560cb41838645143a3a64125846b196e00cc20883a9030a185433d85330a4a022c00b88db09aa0d841c2427d8dea1bdc13e86f294b707246c44a1d831635da2cfc0d70b3d27e60f981fb0c8a36022cfc5790af6124c2028345097e0cac65f83071b6628742cf8d9700be27e428d84e51bca191419f81f51b0127e62bc857b1b66377c65f8345080a0cac1968411060e124c25f83851bc6148c1b081f909f627e22cfc17500ca2b34328855b0b3e1cf42914a1d985a30bc0e681d31b2e3b0c6c049f9880a124c4fc88df0dfe081c4ffc33717ae3b5c28c49f9872e0ccc49d87050ab2118a4bdc97b1be125164a285670ac2296a4a2c9f90abe27fa202c405096a12bc2598945124e0a3c50e49458af215ec2398dc7128a15e42bd84b31aa637dc6444d53896a12bc20289190aea11d46a98e4b04ba12cc01d82851d1a3a3a74cc1d31b4d3a3e14789109d1b022c031806515dd3a26033808a9aa712bc25a84051aa6271c743c28f120539fe30285e69aa70a3425a84af080a0a2c48c4c6b88120efa202c94508090fde1fe83f7077d2e465c889e298cb354c63281c918d5354e0eb81d11aa539be20883be9ca301940df494588ea15ec2bc89449c3736040eb8c88928b3604472c1d31b65101625a846f095e11d42ba857b0af2251420284fb11c92ed600a8bb495fb0b1457e4df7869224be09d8dd31db63522472c4af096a24fc211816110a910164978de31b02379c267824b11ca10144814945896a15d423785791bee12bc4a24e138586392c1804df78592166a6d0c5c10c91360e20483df1bed35962e18e1a99b315047284cd18b8633425fac2f50b4d0cee24a833a8b4316fc5fa44c989ae13222a4c4e70a921682346c2bb0a621a3242fc06b1f690e9e0f7885e8557090c1d342998556001c26582990411023e5c1808e999b0d1c666438982220e2266ac4ad1ac9318e6318e12994f09641de825695632ac466a8ce7042a3362558cca71562360a6cdc29304e9004e009800b016931be6cd8c6f069236821dbc3b704b5399670485d69cbf01bc73c4df58bda1c5c1528df49cb70ff41fb83c29ca30b3c2d04e4b853a0a4c12c40e381c6042271bc1731c6d106e20d85a0993f0e8c64f481982862062721c57f04b538de0bb8204963f0adc58f4e358996001a65dc1f703ea32ea719c47108ea0962710c4730659385e16f86649c27357c6c181cb18e103ee166894f04b609640b980fa98c7384c63481c718c5384e0ea81cf1aa121060b988409be710a43c14deb8156009264fc23b193d36c623d8f36973b0a9414b8b9c9847153412c48eb859623aa378c6f1045a1bb242ec2930b5921060ba81e288f311e41934817908221722b5c2f10ad6308a159c2b505660adc40b4cc18b1208e46604d9580d201ac5774ca7842e084c6ca4ab1843236c2332c2b70cca2ac242ec84910da08ac42e4859994e07ec6af484190b2210c116884090b308bc118885891cf31c409e8d048a87004c47345378a6e150a6bdc7250d171a2c5a34bf588262fd26a6c22b03ca086a0cbc6791efe065c1c14b91851a24fa4b5cb9112d534ce2378e129a6306b477884a29a5f04e46904d2b849609246834cf78492359a41bc0f3106d334e2b3812e980b0b241728c0499a30b240154cc7843236222cac2b70b29325e2b383e30b092e665498b9913050d4e1698352992b0b4c1574c3d88f613b261cc55f0b3130de2b085ac9867))) (q (q (ReplayFast.packedGroup 6 0x163415682a30b12143c28a849d04410006232805b071a0e6c66686570caa000c33386411cc217e400080bf088608ac268465380b60e3439d447f88fe194c3388c310a423102338c47f062e19c456381d9179d19c619a8369099611fc3b083890b1a0ab42c5829b02e611d43228553071a19c4591465388fe0cd43b083890b1a162c0b984cd18620da423a87b30ca6293a338c0d1041111fe3b0847f066913362c68587187911fe1c583890b1a162c0b9847508fe118c3cc84b70f8d11fe23a838b0b1a161c24b847f09da19c415682a304461332338c36914cd13365d58bcb042a26a223fc49708ea0e242c682ad0b160a8c0b984a70aa60da41b5847f17562f2c1118215133911fe25d862f157d0cd63b0858d0b0e11d419a8be909da14845f9433597c219f45f6838b0cfa2fb4243847f08ea2f843b083890b1a162c0b98553099a0db433a8ae70c9e0cd402a86708cfb11fc265847509761634156858b053605cc24884630022066c10484bb19962e6c18b8bbb039e19c60688ab2899b11d43b08389097616342c581730aa62eec26684830922125c5f68b9b09823ac2266c58d0b16161c23188db0f961f1c2668bf30a3e2fb424384ff041a08547da8b9a8aa7299c52687ab094e118a23fc47517c20e24589838d0aa6193423f8bba8aa7016c2c6858b0b1239b419a8ecd1736120c5f68e670a1e12dc3cc447f8b1a1624338867d17da1244287851f17e50c5e18b8389097605cc23a847f17c216342c586f908c612445f6838b123d11fe23a84bb0b1a162c0b98331896e1c2c32943178ec20e2425d858d0b1605cc18b847515aa0da456b891c862f1d842c68587062e305423d8a9a862f1d841c484bb02e60c5c198847f0b1a162c2c38c2509da129425b86f908c50cc62a980eb062e2c343b08331071212ec404888707562484381835f12462a8218bc5530ec20e2425d88fd0b022024443846907562484381892315420c5a491c58d0b16161c0b9847b08c6129c276480981d612ec14d83f901260dac0a9892b01ea202247ec761071212ec57084bb0712248c1ca88fc92470fbc1f6892491fb0fbc48f45538ec20e2425d83f907fe23f47948931077e2b2c2a9836b15c1154e56584bb11fa3ca41ff83f912620efc3b08552910f12ec61a862f15f5154e1d484bb1e520cc45768553143a0c5c31784691869154e1c484bb0546162415483ff06ba3c1449486930af60f7403082751246056448488870aa62dca18bc38909762874317831715852bb61c484bb06d22b861f7891c959712ec47e8f2912620ea43b08389183a11a45658abb062f01540178316926324c456a4ad98b1a161c54dca9b09d92b5e37e865295ab30442c18c2095972b2c25d8047055a0a6c74880d704112b2e25d858d0b0e18bc23d84ed15da2f0c5658c190a3a3082565c38915ae035458d4a9b8a423082498c4bb11fa1d842c6858712620da41b5847515362a8431784ed157f14845804aa188ea0e2425d858d0b1605cc5e58aa108c6125c2488bab1a5a30c2550c6f906ba309254dc04709763a4423a83890b1a162c0b98a1d0c5e2b0c0178f11186212442318023015a042250ec475071216342c38a9b15e600bc276851b1e222bda498c4bb0ec21bf41c4891d0b1a162c0b984750ca523f63b08b3d11fa2d04498857f16a124c659e84bb0b1a162c14d82a902e6096c0ce8011007a010c2318aa115aa070c2488b4891fb12ec14d83f90b0e0aa41ff847b08fe2cd45a28b4d078e0da449589310a6223f24fcc1d11d6524be5db81cf17b11c4e52a84fd14c5194e255846287130e242a883450ca63c8c38947618976100c1fc83810c5e0dfa329c3890aa2194c389c92f0b0627e2329c653071215441dc867b97f62afc1a58c108ca70e242a884bb07f20ffc30b8bc91e0e24ba30bc29b0552151c12d43898c2e01842a8806300ca00642c682ad0b160a8c154817304421c4c39c838917ee2c5c5cf8b63177e084c23a857b08c609ec604849104d619ec60143898c2e1544389806300ca018400c84bb0b1a162c0b9864508ea07cc231873905460ab4110815905520ffc1388653068e2d7c5dd857b09220f741c447138c2e15441a284bb0cf208dc71782a3055a0184032822100c60a6c2c48f530a2a1d845fb8b17173e2efc601838f0e251d8615182ad04421c445ab8b5b16ce2c141c68713842626a2388c2a3055a08842c4851502b20aa41ff8711161e2e5c5e7849304f60f7438947118b1214543888ba316162ebc1c6821713511c462c48515054605643888b1b164608541c589a88e23162428a82a305520ffc10987611832124c1c6827b07ba1c423b0c2130722073447643898ec22c2c1c48b248ec31d845d98baf079a09a410b898e8ec31c4c61f8389839a0f341c44617868a185a329cbc31746194c24881cd067e306205ec16f01791ce65f28bfb068e30422f5c4bb0bd5185e25d8ef88bd7019c77c455182e611d45fe43cf8b16162424f83ce89770774256817308ea2ff425d81e10b1a162c11b84630aa22f7401785eb125e160c60645eb838a17ac2bc8c0c8bd72e7c0298c090bd63aca2a8c2a30b120aa41ff85510692185c1398739097a1e9c3b082670aa62edc3ce858307ad1ce65d98bd5055a0a8c25c84bd15c2088c61f82150e7115465f2858317e512ee0f0817308ea) (ReplayFast.packedGroup 6 0xc2418386170b3d0eae184830b060e0c341d5859f086e1ce4060840687570c1c21c843517e62fc46fe43198bc60612018c551010e0c243208031069a13341a383190cce07840ef834707d2117c1d5845488bf0c242c18da688ab0c242c18d9087d30c2478043ab868e035406b81c50612160c67185f5196d0c66320808700620d1c266834d0aa20714184830718f207840ef8ded1b1e368c0c1c0d701aa32cc2fa8ce0806319042a88087061200c40c18dcb069231f40f081df1af2364c6d480d5076e067c6724183810e060c06b8319069219a218cc3090b0637320c1c087004600640088307003e060c18887ad0706132c1f441838aa2021c22d8455089a0c2422f83ab03061834348866b0bae132c1b7872919620d2410381e11891060e1d5855108b61154226845f0bce1c9407587290e6e15643ab4031838a021c18483070866198430286890aa6179c38b8ef30cd600c4049846909960e0c18c86470bbe060c6bc87370e9a062439081f903c231ba320c3070c8219d418383090cad19d62a881c5010e0c1c1a5867518ee035c0ef80d5195e36346cf8cdf091e0e3467d4675810e15442c1834b038a0c24183859f18ea07840ef8ded1b163674338c05f060e15f402e8dc31b8a11ac738861d1c5a3c34321c0d71959154604383450032004404580870aa2190c63e86698b063202321c3090c860d1c63c86678b0631ea321c30718ee160c63a4551810e0c2418386430aa21984219834d0696195e6dc85831b6d154604383070c0a1a242a887170cd6024c265838300fa1bf2321c08700fa1c1a2a8c3070aa2154c320cdbd0b0636ea2acc2cb031237fc1528256898b13142f343c19cca1c921afc2c30ab1021e1af80870782119431f87d50292008c008810901ea346231fc3c1010e11943ea80f507820d7c0a48023002204242c18d2088cb0d7c232862f887210d460f8c211bf911961af84651822303c6fe446586be10dc6ef43e995ca19aa1e0c46507d20fac1e045eb8a5e03322a9c6050d121c5c1b7866a87d3119422d8455089a117c317808788ca0c24186841d083e10843df87cf07d2021a1d6c6070cba0eb21d5c7d50f5e10441d5435f88ca0d7c22d8455089a117c2f583e90aa618be25b895a8bd70fc41afc4b70bd60c1c184835f0c5e18fc20583aa8c7f05240118011078204242c7845b089a0c1c27687b30fb2133407a8d1101ae0db4647462f88b61154226845f12b5185e21b8dfc8bd70c34184855307ae1084183835f0112157c2b3870f050e1dd22a9c41f083a1efa2a8c2c10c0a1a2455c871688ff1f1c1ca87b288cb11fc23244cd86d60da454c44c59c1219aa23fc47f094f0c24186816902c61de436784290f3a0a14217894507ad0f06183830d0812129c1e084bb8a5e03ac06644a7860e0c346354483886a12062c48dfc88ff11fc3ce83e708c911fe212879888cb1e7c20f879887570c2c1838f910702132c0498a9886330eac18c43b781ae0e2665c8d7903ea36a21a8c4c3098a089a19fc0f701e6202a198c8ff01ea200a18bc8410ded025e0fa803306da060c72c8096846f07e419f402f87320e5c5334001805e304425d800117920a6c154835707720eda0e1c913050a242a017c1c300020d6c0e18317005e000411b84bb179219e4025838905460aa47178f2306622ffc2728493092e30241398b9f04ce27f2198c2ad0536185c0c5808b00c201947a9871100060fbc5ab8b5b039a247a18bc00106a217aa0e1c1c3062e154455b4317800208dc24b81c30976000433c81f3046e15445df8b9f09220764029833f1805070e0008237092e00bc0008237071212ec2328317179618bc2488ae3179e2bac0e143178712000411b846509220cc40ec8316866300bc0008481097619e41c4858d0b1605cc0e78d2d18620cc471784e5124d119615682a3155e2aac2488223158e0e2c10a899d094e26a218bc02f09762eac5d7862f03862b7a017c4bb000219e426582ad05360824017823709060e242a88491092e0c5c058861087df0e341c58b228737294421488a6862f2adc5578ac7155613041c582151d6a39b2017c02f0976000433c81f3046e124424b8c29174e2f1c18ac053039e0cfa017c001062a132c25d867908060fe41f7802f065d0c562658001097619e420183f91c5e00be05883848003154423f800117ba00bc03b83170ec20e242c6858b02e611d41cd8bff08ca0da418a86430cd213340f98ebf180612442318797181a160c1af44cd80022f7418b839b17fe0da423f802f0712119418a863f0a2e11d425d858d0b1605cc748801108c6124c24b8c0913f22e7a23fc3170ec200041c4858d055a162c14d817308ea15445ee8ab70c8a0e6c5ff820906d211fc601855301a20cd223fc58d0b16124423187b30a3e30321cdc0010aa21d84266852118190cd61c78b16862f00042a88bf6800300043b0847515b211d400083170b1a162c0b9833508c6125c5d181cd17850cd625d80111d22000419a8317055a0a6c1048bc30976006415682a303b2073455d8ba301a2089c7da433580020cd428f8c20866b163424885890a1d000619a83170ec20e2425d858d0b1616240b9847f08ea124423180111d220e6c28782ad0536147c104864106d22f640008b27199624bc0688ace8c83147c61d439b8b1a161c28d84ec8007)) (q (ReplayFast.packedGroup 6 0x2e4c5ec81d305360a8c1fc82a907fe30bc22d844d0af61604139827504b2061c0ef82790d2600e45a883c702a60c2a22dc0011726092c2c08c44889b30bc0008b9317b2074c14d83f905520ffc2c08c4504b21134349867316a22fcc1e38eca889b00442bd8c470b1a0aa41ff81df19aa25545db44359c4e30321d5c05d13150dbe1cf83df077d052e07a814a86d3079c25182ed055e179400380690996060c102433f80220bb40f382391bf626840a38299177200946ca8bde866b0a9414b82568663012c33c8ed71a9d0c3600880a71bd50c2e19f8330861308c44b84307802211ec4ae4183802203bc0024149801a3a0a017c02f149d0276008856b10dd021e1cc839514a900c663f813d1a35008e011803119720da4656403186da0dbc6dd40239bae32f41b58dbe803f03241798e22802300440b1830d02920eaa008c01f0ede007c008833502d6119434c85de803f007c00883e308ca1a0c1d5401f803e1bac21586d2803f10a421687be802300441d58183090100661c88cc280231204018845b089a0c2c183846502ce10e421a80111bfa161c385801901a6148c241838109e90066018809c8023008c0088167021212041848019060e007c4a580870d5e1c2c3dd80f50bae3d545818b39166e2cec05a865315a51206018862f0d56119421c843509020a842d546ab861a18ba34cc03112ce1da2317c023002218bc2328167087210d408486990d7a03d43ec469996a22d3c6fe465f85e63d1a317c3ab08421fd219ac33502c21b840b48423075518ae1728f188bc7336c6638db48ab30b9c70743ef815a080a19ac1690756060e0c18148857b0af4583414988421562060c1fb03ea36aa057c2ad0e99027604e83ef18320e4458d409d80620c24601833517ed021e01883090cbe18ac04e8c168063178c1d58167015e00c42f183ab010e175c317840b0996001c24080c1029118be01885e30756021c20584cb000e120406086c3085e1a62241c465086a034c24140c18bc6058c1d5403180620302241c019000a37f414d82ad0002080a060c5e30756058c23280c107e21e9c21786ce80631c4405785e307563d5431785bb00621c842328369000e120a018c6ab00621eda390c465060e2fc424147118bc60eac008801f016a1cec232462f8bc60eac31784648e1f032458a45e38842178a372cc8d06d633b22f1c0af0306156620f87ce88ff0b0c67c43eb83ee32821f2c5e30e6d01fe0fb807e82930524372842f0e4102be57c83e507560fac05784170e1e1a0a057c77507d602bc35e43eb87ca0eac23f876087cb2be42ac83eb07ca1af21f5c40b010e38d424043e58e222be43ab87b307ca1e841f68559060e1f6457a80f506222cdc24143e58dc21564011801907d60f9457a87d9025e1f7407a81191652120a3abcaf90eae1c423bac0310fe11dbe2ac830c8ec32be43b0830c8ed3103424047618c5e1c4239dc5890032001439d4757886a1c3a3a6c00104091cee21a8dfc8e530b3c7ba46fd857a07e40a745b38b660b2437e47218ff200c4361430d861a0eaa388c46507562be4186c68302c20c32333c13d19e10c36341818306120c343c887110abe0f7409486668e23060c20e87dc8ccf0a143b7453f85d61be220cc2eb0ac209d414a84138b7233e20c1c4190826060c25b87208827104c20c8431096e0fca209c7110b6a104c20f870a8827008c0088307061a104c29f86668e4310743ce44198b6a1062388c15b0d051aa617a86a88e1f050c240470b8d5e00c43e5470785ee08a2372c6e50d311c0e17586a9052e2c42341c41f0d051bf617583008dcb00c437246f985860c0235bc2eb0b7a0b14180468388461b4a33ac4e30d05199e31e8107078d187e16984e30b35175e20b85d687570eac3c58ac509721f9220cc22905ee0c240118019061a16d4727855f025a0f72057c30b060e106405783808757199c1d587e9059219d43ab861f06020b9414087688757163c1d546a98a12089a33ec2c9060119d633a82c30292008c00881090c3e0eac323829d060119d60188cd10fd119c620c80af02a519a60cd825c8ccf059435b4657882e1102323c541059e096a320c23905e22c6231fcd631aae073c633461f8b860eaa30bc2e504e117d60c4825c8bc7386421945df81820fac3d1863f0d51129e1788adc88cb119425b84a68baf0c2c1838f86833b07840ce446588ca16c620685c10875167e20685b1087515660a0840f090111960c187f108ca059c35e44a78306129a2a8c5c50875117e6d28d5d03f6328a22ac2e71cc50eae01887e88633119c30f4183860e0eac2a8818303be0c646c581e108aa117c0e286711b8d0c6618381830aa20eac0f0845503be07141848347006e364c02f859f00ba15f46ee8ddb063239c20c1c309075615440c181df1b1d154e06b8cb283070c241838db70aa635c42a881c50756372c6d180d703060dac65945538aa207841d5455187560d1400c8011011511a60e68d9288bf36a41a38d9c88ab0c241838ded1af110de0fa8cbc880f0b0c58843e99d2e0ce21d5c309060e0eac63a8c79068e31f21d5c309060e0eac1a5834d1b6d0eae18483071b760d246e5408788163e42018c087006203061d5830906160c34060862f087210d41a38c0b181a101a060c309060e10dc06083e8886f0c24183873887d3) (ReplayFast.packedGroup 6 0x95c2a3810884a31e94213879a849f108c217842d15010806138819399a609ca077c75b05161e4a047c5090b59020e0d68e3a808705140a3802512963e5a020c2e705860c040208043054e15f412d4043810602c419f82e70586381c0f382010c16064c47780831342010c047845b077603bc0b0824f04a20e5445a842f14e10946541842f1179093e0f3833f01060b9c1618e071342010406b80d3014a0884037824f18b204f4677424f827204ec628420181060b9c0f382c311de0104100825d08ee034c0c8c22708ca0882077c2e705860c042e180ef01060b9c19f8df91bf60b0c4d081e70602064430584450326010c04783bb0b9a058454a842f111e0a1c4294191810602c402080830402097423b80ef05ce13b4069835081df020c17381e7058623bc19f8e070e7e116c0698e7681070cfc6fd82e71bf2079c1618dff040606440418537018a2d72041c2c303ce0b9c4778083018e06a2041ce7700d61562020c1e7067e0b0c173804112ea0a64157404185ce079c328860b05860cfc12882af01de2bfc12a83fb080201044d0815101a60884084806f01060efc17382c30b060c02041c24f01062af2328c46f05ce0cfc265800703ce0b0c47780411342023c26183cf01a61152065c2271706032a19fc2e705860c0415480010755069e11c833f0b16000405781a704b113260f784c88c9f18bc507464b82ce283c0ad8423112118be20f8a068c1f0adc7b482fa8353079c0d443c383ce388c0d4c2211c0a0c1c101407581d639fa029c3c312e60efa016c02d0396014c03a81a8863f124c18f426984d209946c344639a76099c69a44538b3a0fec2d48e07066d02860fc80a0888f114411c8453088e118a2efc6791b620e0a2ebc4911e1101b6036833c81f737a41338d968023004407d45ab802223aa29bc011129d145e008853689eb00445b744d580222df224cc01110dd032e00880ca877700441dd44838022192a189c011062512060088aa2811f0044047433780220cda077c01101dd1196008895c834f00440d344638022203a22dc0110e7911360088740886b00447ca440380223e3a1ffc01109a903f600880fc814b004405243f9802233521e7c0111ccd043e008810e862f0044231402580220092151c55f0b4909f613e8ce7071a374213ec38b071e33820ebc0671ddd067601e819c80c3099c03041bd80022e3c1258c428367194413a81bc80e7037c770406184d22d5a001c0610006160c2c58061079e15f4000858d055a0a6c0eb807308de08145e3800103b22e140d988d7049630aa0ecc00103b101ce2c5858d03ae15e41e78001055a0a6c15182a90a6601cc0ba8457170609cc25f85210b96081413e831703b3074c0ec8aa6862f1bc418b427d82ea2bac13e40738022162c2c681d70a662ff4231867b094a125c15682a3044616240398c2883af004442081d6879f000414d82a9075715f412c439b80022dec1258bd0849b00041cd8b8d049a2cba1cdc24b0d01061e23783aa830b00040c38b7b15c607ec5e5400380c20ab415181850736125c0ef899b01aa089c28f8002873701840c2858305460aa41cd857904e50e6e00880630b1a162c1e783f9011612b425a81630736118a1fcc1631d090f3e2bc80630b1a162c2c3858907fe0f3c006800f1d0a04cc1eb8bfd095e05842e743cf8022018c04584ad097212d42e7846302c20e6e010812c830b01842c18184839301940ef8692830b01842bc82a3055209d40c281bb892e077c566418581aa0ffc1ed8001030a027c0e981c9172d0616151815907fe0f6c0dd82ad0536000406b820300760614045809f1ad20e6c239846f09621ce41e7439b802235a420182ad0536000410180610b1a162c1fc85870b120eac1c286110e720e6c1e784a908c610ac3d243cf88060ab4151822107f216241ff800300e62f3c6ec8e3115ee025c61841859ad201842c6840307f2161c2c48081030a1ce42398611070a0eae29084ee83af12b476841bb96d604e45a041b383ee30920c3c0010366061c5c441b383ee07d4579418783f22b6a0c2c9290856247a0a9ca79135a13f454840738e26267a030cc2f00c215ec62340618022054c03980011726018456781d7005a163415483ff0b0231140c2860f0a2e27e45db8175092e33540e0415382a610d4008815302ea01840008b930b1a0ab42c5829b0552125c231847108e611bc7198c45129a30ec5ec8205049607dc4a9415384c600045c98061159e075c01682a305522edc13982711db606ca039c0011726018456781d7005a0a8c154815304c6061c0398bb704e201c40d9cc0d1d4a187471681850aea3112039c1530b1a162c0d980730376303446d80011726018456781d705360aa423884731c6631144a6824b11f5061e15182a904e601bc13a415380c22b3c0a9806f030d054e0a98c47075630341e78c2e87572edc2478153188e00045c98061159e075c016858b0b1230bc2bb8c45030a183c28b87011e062dd403483d3164e15c410c84991881054e5db804d00022e4c0308acf03ae00b4738861d0c4238b43278185188a0eac0348071164e30340a98ef518410eae0308acf030f04ec5ba4153929a3a6c6174061855a0a8c15483ff17b2054c030806500ce018c5938221176e30345ba8271042609941d58c4707ba0f344c741538002))))) (q (q (q (ReplayFast.packedGroup 6 0x3bc007802102e60eec14985a9079a0fb408482d6879b16dc007802102e610ec20481090aea09721ddc25501dd0b5e2bb825c8447004438641fb85ae03bc12a82cb00220a3c0b181fa80e705d40bb80731836088a03ace17163e14bc31c807504b90b5e0778255052605d400b802102f20a1416b8772875705e40b9839b84b212ec12b42d784e2058c09740c38d720e6c35980c308421b02061c5b501861a5424282d681870be4061439b81de058c34a839b085e1b021cdc175094e0b5e14286a285630b2c12a427f8b9213ea134c2ef02ea05e4094871e84a31424111420187be10ea0c9c17502ee0bcc16341858e6e1a7a00ec55908c21d42008c4b900c209a40088579097205d40bc827305e21fcc21587c4802312f425c884100c205d40bb817301aa061400880730442128c72582668023210425c84bd030a0354030845d089e05d4007802102f205cc00884ef09e2192420b859d0e520a4c133810704e6159c04f8d2b0eb1004642084b9097a061406b806102ea003c00b802102e60074100857b04a209fc133801104ba116408483b907c60e0c2008d6908ca064c69c845f1bc20f343b3426784ce0ac213fc57b097205d4007802102f205cc139827705260bbc72584010b3603bc64b816b021a19c43ac84651a563582128c17502f205cc38d82d7051609cc72587148403210425c84bd030a035406b80610b0a080402e871c8403161425e844f001e080419684b904a209a63b582850f19094625e8b43192e01741284201897221040bc8173070636bc100846508b216c4324827f02d62b0404f824b0eb1061606a80d700c211742278175001e05dc0bc85810aea09a40c282550a82151c14984ef065a0884139838300e60b5c2328dae85af1c6c1428718830b005c002806102ea05e4077816b030a161c16b829304e609fe1dd826704fd0b5e0bb8179055e0bbc132876a830b1174030844f09de0b5c3968017000a05dc0bc818504ce0abc17782b084d3059c0ad826885631d1c13fc28b0ebd09a63f084230db901ce3a1872d045a1e32030c06105ca0a4c039816504c9064e134846280e7018403982e50e3209fc0c986f484ff0b941738733052605e40b9822b04b215f410bc17502e6296c6b341fb885e1b120c9c4b90ed501ce0398423032506f627c85e3042e085466b419380e6018417582e908421b9a039c0ef00c20bac17487eb085e1b62030c1fb03260a6c18085cb08ba113c2c384ef000605d400781790afa15e425e827304fe06141cd82b10de61bd412681bd00e601821cdc39b0eb10ac606b81d884ff1c54376827f0e3107ee0c9829b02f205cc1d58300832705dc0bc819305920abc1fd8007099635920c9c19303f61cb425c84b707d507ee0c981fb056111963f784cf0f610fae007801701150ac60bb801702f2122c15741fb85fe064c15880d702e607ec1f58cab03f705cc0fd81f91acd080610081fb03f2358a100cc9d03ee32a20c9c201058621040c9857e84030c040bb817905fe080415742b1800e0ac470341cb8c7e11946c281cb18e50b1e064822085630b0c1588193851a064a0e8cc6103a2352a0c9c16103260a1c3a342b18afe0b1c16182b10b5a14bc25c87590d7212e43f78bc10b2117365e0866a8b5b16b422e844f097213bc3ac800f004205cc08380f31a4a092c67f45ad89721ae22bfc16102d2153e362853788461c12232c1d5038e31b2230c0f30d6110060ba8017004205e40978b2102650cfe0ba81791991064e0ba8017004205e4172819302ea05e430b42a78b6e1c1a13dc17502f20bbc094856704f503be0b380ef0ab203bc0b38169054e100407984610ea10a9e077816902ce172420080f30eb103be0b381690802059c0b4816301de00840078107067e0a9c14587930f021b2c20480cd0a5e2c746f9446187da0d06204843a854f0cfc3a886c70eb6102421487530bd62c72077c33f068216dc20082a7182603ba1a0c021001e041c1a086c7085a1d3a1a0c33f068214c40774341889e118419f83a90a9e34a219fc5b107da0f9c1f884650a6e005c22b8341089e003c1968021021a05cc0b3816902c6156423b80d5013e10042bf833f0ea515fe07c860704963dca200c4010d41156607a80f70d4114de3a5816905161dda23bc4770a6e34541a68d0a8a6f0d241a58d0c88ef313c626834718a111962d883ed0ea205a41458780888b103421d440185161a9a1dfc27f05121d7a1ddc74704ca0b24133433f88521b1a132c02104aa005c132812d02c2099e14082850e910996010800f04aa041c100817502ee05e41338265055e0a04142874905d20bac153c6c7085e1d72132cb3304ca2caa133c2810402095415383bb04ce099422b84610d420a1407a87490ea20ba419f8e0707c616242b88b72877705d40bb817905020a1409c874916ae0ba415742a782720a0412a82010d8e1a8414280f50e921d44153833f82ee05e45b582af05fa3522153c3ed08461d52100c175001e005c0108143028209540838201025a0a9c19f86c7022e2d541338b710af62da219fc021002e050c100812d02ea05cc19f824916a609945bb433f9662099459442a780420804007814104aa041c15081730d461d1c0798b2d0516092c3af8b4b167e15fc18042018542050c0ba8017004205e41004255801e00840bc817304b2) (q (ReplayFast.packedGroup 6 0x392c07781cb00e60bbc1788277025e05ac08684b7011601d41478748821b05dc0b982dd01de004400e857d038a117422b844f001e008425f85cf05ae13c4338831b0219072e17e801c811315e400e4075802205d40b9872303b2072c703827b04960bb40e8808900e9047620b8304803b00440ba8173003a07340e98d5881130044118808880eb004439a822b011101ce008828f050e1d7a00ec21700230f0c13481f300e6004422e844f02ea003c0bb8017004205e40b9811d02d608146ff82070406041c14982d303f6078c25c84bd01aa13b403a857d0af2173c00e827304660cb41bc8b1d026501d60b98cf71a1100760398177002208146ff83c3023a05cc10182d303f6003c010810703e6160c2be83c5003a01d468387930a621e02102c20500e50476039817502e604741df43c380e600440bb817305b909a6077807302ee00446ff820582ea05cc08e41f380e600440f9808882bf157c46a40738afe1bdc039820502be1c1420f86fe840b15fc37b807302ee161c14586f3059e206414286f480e701cc36282690a6d01ce03981670a9d01ce10286f700e605aa102c70d02ee05cc03083bf058a024c10284cb02ca2a6434d43bf82ee05cc7638060875717dc3364033811a00ca0afc15f00e50dce28b841501fa2c721b7c5c908750c662e089f685f3015c04685d880a30c640fb805085b3156c120827485af0b5420d42d1801a002c09942b9807a3b5214cc145014a0a620d3c2ed1f2e079c11081b705a2388c0d382b909460b6414c82af058a0be40b18b1505ae0dbc1b9842112010dce1458917083a24521b7c943083a24f216bc2ed1f2e079c11081b705720b4416c8299055e388c0d384a30d520b1416b4369883e107449942f985da3e5c0f38221036e0ae416882d905320abc16284a305f221241b486a912310da6217891a85f30da40f384a305f2108c107842d12690be621782ed1f2e079c1108e23034e128c17c436985da3e5c0f382211c46069c0f384a30516211219fcbc907050b660f384a305b21aa419f842b085e1084427816312690cfe49c842d083e215c0b189428627246c17cc28b12090b661768f9703ce08840db82b905a202940a282af058a388c0d384a305af2464145890285a30bb42c585891c4616340f38221079e02bc26f8e0a85730bb414a823f048202941e141a78596069a158c2f50b5103060608ca4810f0bc41f0402f810e00ba136c29d04d907660ec8aea84cf00046ad420188120802132c51b1a6509561ef843e811f0bd4047425185ca38ea123c40906dd07261ae81c88447105c2a44193853e064a108c0011d85083e2db8b42833b11d40ce40af853602ba0dec2ed09a9064e1568482829f16d41894135848214b2015c5af0055034617585b90451030e0588a9c81130b6422e845702ea05dc0bc81730112030c1628e370406132c003814f01a2138c107851105ca0bf409a80d3030b06f467582131b3104d6162817702e61ccc16e826481a30b140bb8173040602b409a80d0829f05dc0bc858905d60aba09ac2c504a9034606886bf0eb60ae40bb8173058a080c049814f0c1218c40bb8173058a080c05887b5012638dc265813502d21f9a09ac3730f9103460bb8173058a080c0498e3709962a6407781610d66108c34a40c385b205dc0b980c31c6e182c16982d1044605cc10380931c6e0b4435382d30f261c5c306869102ee182c05881fb1de614bc304863118261e043bd80ef0f0e003c0108107083a1e0c1f183c5061e18d43be40c381120b640bb817301a204d414982030186035c3a1822f10821c22061c17702e6080c04984cb09c605dc0b982dd01862a643a2822f032504d6265800702ee05e410781350309083e2c38c94830b05cc0bb82dd009e0b2c14581fa826b132c0bb817309c60b7406181350e8a2a6433580930d1e080c2f082cb030a07ea09ac4e302e605dc16e822f026a064e25c870c826b0b6c27180c3056a132c0ba81730cd61a1c34785e105ae179c0fd824704920a4410782111ab214746aa40d189960b640688093026a1e4c54c80ad0d4d04d6271878c81a3132c16c817702e6080c16982d105961e4c35385cd0e91022604482d902ea05dc0b980d1058a0eac22a40d183261b2c217879504a21e32044c2d902e605dc16e8089051e0efa044c17302ee0b740c982f902ea003c00b802102f2210404480030562099c08384a306d20cfc73d82d300ea034409a8575025e0f4c1e2839f040e082c30843bf85160ac437943ab81a6080a16ec2d107dd0b6600886ed00c20a3c38d404f88ba113c0bb81730406013c71b403380663c9472e425182ea05dc128427f856a25ea13dc3bf0e920a0c3a3426986ee03ba0fdc1fb0e91094617a825084470a2c0fdc07303f61d5203ac075051607ee20e8753050a1d1c211827b0d8d01d603980c30fce1d5460987d280e707ec1f381fb018603bc12a82cb00e61cbc13480751af61ed413f87ee80eb1cbc118822280e7030c077825505960914039828f00220eaa039c0c303f603bc12a8293059601d417c80ef0b9216dc03983cc80eb0f04077817304520b6403a8231002213ec37d42d989f60faa134c2dd05be0b6437187f704d21dc21fdcf8108750fae3dc83c10e610f360b980750fe50eee2db822887571bcc37682d785960eaa0fdc1fb0b6e) (ReplayFast.packedGroup 6 0x10e1508042805f0e5c20f802f084622ba017c41f072e0adc2a4802f08a614d21cbc397056e0e642a48395005e0a3c25c891e8a93152420f854e8a930adc1ca8549096e108c45e45498a920e5c25b828b13a20c342b9c2851405153e25b8a668a930adc1cb8395096e15221cbc5730a9e0adc5118397096e28522b9c2b70a9e0e641ca84b7142d156614089ee8a9f0adc5148395145d13b614788f287a3108443a42b788420f4415b84ed0a9e108c25c828f10ad153e21188d087a313b47c682b78846153c27682b710e616d4727828510d50ade2a784ed0ab215dc2da8e4f0866198c2e9828f0ae615fc15b86610d1216542c9828b050a132c297887707a2211a2bfc285112515de20f88bc8ab3153c2768455083e15622b9c52d050a216a2acc2851115153e276854e8aaf10b4517454f883e108c44c44ed89da153c20f828b0842276418682851411153e20f854e8aa30a144c6454f88a615261458285140e0c344eb4537850a26fa296c2db0a5914d62108a688a23107c288452d845a2d1a28bc42113b1144621089aa8a0b108454144ed883e13b427ac453145d13c620f84ed884228ca181caf1060513a65788545002d0fae34483ea89b300f401d833515a10fae7ae83ea84d712341354185830a178a26ac29f060112ce25880168673123c19c414d88de0532234c4691b5112ae09d8d4480cf018c0338f58893f12641ed420997b6082224ccf1f07ad122e0f382c51ebe3852241c18912da37fa240cd05027234da09bcd1918fa04dc6a2447d87ea3e047a883d688f7082423d820288cb06dc0958e4088c727c44f6831113d511862a086471762395222ec3f51025116e1fc845888af0e7c1eb80711d2511562d78b4281f327a454580f9107d114e2da8706889f16bc383444d89c61682223ce271b251116095812300210e061c08359070911062b9825a887f268c2d5443580022ba220dc4ab0966005a20ac28505162702207c0f70d190e961d2852c880714244ab4401831237fc103859712d90cf619e8220821b04345fa43ff8aae05ca1fcc4e909b2005a1f7c5410f510ed61da858486e30c441b843c3878625da1f0c42307c10fae3028df487c3107c45d42f98b1638fa094c12905f10026094800887bf04a42e843d3825217721e7c1290ba907a60f48176879b10b453c40cb894a23d2059c2c502b902be179814309ca0b2c0f3873f1dae23bc05780b301fa268406543c3926605f44e9439b8b961be21bcc62b1cbe09421b9c2cb031208e41cd433d81ca01bc09942dd896e0cf2114c6030d0e1bf4335415d8b9633e2094c379045204a420f87cc82530b7409483730e0e16d43eb815d05ba0dcc38385b5079a1e3a1b9c3c302530b7409485b50e0e0dca094c2dd06e630e409483cd0f1e0a143b6437386e608a21e1c3cd045210743e8815d0f090dce20e837285bb0f0c16e8228866f0cdc00b43cd8452107c1e181610da10f0e2118228877f0b4c1a9832708f211f42cd4379884208a218dc54706350d062df85850a4614d4181c4a500e90bf62578bd3002d0ae62c3844108b20b3c2a083f509b6134c229810d053a14b42d2850500e90576181815c84530ae411482fd0fd90cde1d28968865f15bc047422985721f0c19b82f7065e16d411484250fb50cde15c8378811302240ac42dd883e1b420aec15d0842057416e8340865f0ae43f142dd857210bc16e42fd88561f0a0aec34105fa0ae4197833702ba1f6c068878882bb0efc3c2842302b90efe068841f0efd0cde15c833702b60de636d82b9085a1f0a19bc42306f2056c1df82f1066d0efe11485b50dbd0de60ad86d686e7107c3de432f86820cbc15c84230fd90d5628282a286831ab415c841f0d690bf621482b905fa107435a42fd883a0bf2197c15b0dd10bf615c82dd82b61b6a0aec15d0dad0ae615c816902c61b34216877e85af0d8400b42b982ce0ae42db834106e60ae42dd82dd06aa0b5c21d83f50546157c28283db07ae01c471542dd86f2058c16e82fd065d0b7615c83550b760b721bcc2b90b760d061aa834086df10242a843058b8a111215cc163057210bc18242b985721ba21aac3e706aa0dbc3ef842902c61ba21b7c3ed08722d0c0b3836f06060a143b2432f865e1a5a1b9c3730d750d561f6842f02c61b54181835486e70c0c3eb436f850a1a921aac1670d2d0cde14286c885af058c16b84b70dbd0cbe36a830386060c5e07a83ad16110c3611c8ac0860b10ac36842d785ae0bf6214842d0f790b76207843a85af0ae416b8e4f01a210b43bf82850ec50b5e2db82b9885a10bc3e642998b6e10ea0ebc49f03ad09ae135802c84f7125c00b426995122a5c41e8c1313cd085e1f3836e840b12e45de40c1997603020fdc0c9044907ce2db85a483b314b473983f507fa0e1419741d183b60ae2007c00f06e5073600782988397003c22341bd801e0c3204ec00f013905e6007851682ef003c27a4175801e06f20b9c00f0931053e007814e821f003c240410d801e0cda07ec00f08b503be007844c814b003c1aa4089801e10d203ac00f080501ce00783fe80c3003c07e404f801e0292012c00f07f100860078658803b003c0874017801e0c5a008c025001f022400e817502f2003c139807300c2172c2e182c5009d003e0ba801102e600742be8089038a003c00b80210526))) (q (ReplayFast.packedGroup 6 0x201a1a9c161029e107c517431b831e308a174c41f034a10840b08a328453151c0f441d985d20e6a0d2c1d9034a0c6c0a78228863706940ec8453083e275a0afc58902860e7c5ac836108a6157c0af83e30a26126c1eb4229883a277a0ecc1a5083e145a0d2c1a503b2107420f89a483b306940ec830d050a264a0ecc4530a2206960ec8229029e069422d4229829e00bc114815b083e20c213fc22d102908a6114841d0a9108a62c48143061a157c0af8229083e29d416d80f504fe0a14116895e84532d6418d83e308ae3ba431441eb823e327a0ecc02f084208a429a80b105963d4c26f82a503d60764248851885af151c1d180ff1c863b620ecc0b109ca0e0c0618525094a15e42be81d9002d08a60ad82290842107c4194229805e0d4c210841d05b608b413f80f501d608a416b841f14ed0d4e2108398867f156c5e942d78a8e2d92169c4170e510ae605884e5067e030a15bc1ad0ac215ac7c284b502e509c61c18e3d06420b5a102c049065506d6431850d10fd02b615b80ad1c0215f41a9418981be39a2056c18902c202b20d9c1b304e1062615b80ad02ca0ae410283bf03122a941ca8a0f050e214c214893a83130b4c0c483011c262bf414f853b1bfe06d41fc43bf8b8602b20dac0d7092e3dba056c2b9156a081415b85410bea1c9c241823b015a02a4084863d1752152c2008727009e08f404083f9036a3dba15ccc05056e08141f78aa50b5e290a102c2b70572170c10285ba8607002c08342b9856e0ae42df844d0cea12dc08583bf060627145138a37143620dc1888d1286070ae415b85bf0c3e14bc25b8675089a0a2c40e89cf13b6273458480f5062216b430342b98b82290a15bc3eb0a7a0ae415b8563084e14f42df83eb08b20c0c1428a3c8ac714f41f585630856281215bc53d07d60adc2b18a130ba605841428a468ba70adc12788ce8ba3174c52345b3818a3e4a1f5c5d102c216cc1f5887f085e279a1f5c2810ba20fac0b0888f085a28121f5c53d07d617422eac82d105e0e4c41545d18bb227142ea85d0846308c411688f08bb31754147828b120113260de84c88bab12e429e45d3885628b22ddc9e30b860b2467c8281141d14f629e85bb0b66290a2e8c28d122d171e706865e8b8b12b400b45af851e24fa29eca7d08562a520f7c0c9035a128c69881fb03de3842286c17d10a513261c1838506460d8c0084451885e3002086c2f50b5e14f4086845102e6132400b44518b5e3932086c4510a1a04322ddc5bb0b8a171c54a828b13c60c342138a8c8b8f2fbc2dd45c59196171422a85ba8b8b10bc54a45c18516278a2ddc285141d16b632e83b08b530a742d0c2a50b3708f40c845638b7e158a2cbc5970c4916561788c3686e30e4c1b844bb831237fc24184bb0669164e2af81f28aff12bc00b44cf82360464444434f8b6a0d3a0d2c56111aa129c24e823902860bc42c481a4857f3914253854d0c8107f626782bf03f915b64f7833313d515a608d811911090d3e11c82f10ac20d3a2b1c2cf0a82116411c84b90c4907a6165814305de08e47b68bb104b228344d1825301de07a2209c0c90a12023c11982251f163892197c2f7067a08ca017c32f005e10742098549883e29e2209c3e1029f12bc0a74403883a0f82175c5bd05d6104c2b08295069f0d3c20144b1883a12c2282c5b5168513d62118878865f00bc210832e89c70a9414b825a83d307a431144b188462272232c4231141118647780fc880709d413984b9094a266a1f5c2e50b8e19f2197c41d0453107c53d41238c6e08a45a341018ace0bb40a082cd039608e45788eff08ca2de400b812302ea2cd4080801104b207b4129402f88060cbc01783eb01922c5422dc2850c5d0fae197816107d6107c27a44358502271a201c3eb065e00bc047856d0ad2142406482250cbe08cc71284b103250fae017832f01922c540b084f108420a1420f8a088363141c0d843dd85da39aa197c3dd065e0fac20182850c95100e211802f08060f921eec3dd084600bc45084031f190cbe211802f0aee0cbc1f24433818a031c00843eb998a0f7606882e188460f920d1c2e1034635321ccc41f12f90e5639483f515e23344164845b0df2158c14e8461092a0f720fec725013607f215cc4b90a910816164861f09c62a9433e829f040900be01782b9084203442118161116d0ae615c8395005e0e64068850487330ae40178421072a0e6406884b714ad0f9620f842111810ae621182b9005e03440b0857e857310cc330802f01a20ae42e5843507ca0b0c37c8161053a05941f588d30bda20021f5c43307d619821f2c16501a20f940b08592886b10b40aa802f01a210bc21a457f91a210ac45e44df89be23a21f5c42b0c0a0faa1f2c161085621f41f287fc87d7166c45f83eb0ff9153624e899a832b153408281948a9f021406c45498b8e0b242a08459154a1be414e8624857300bc2a482b90a9e0e640b08421084622b22a7c02f0b2a0ae421986610c0a05840b284210afe0f9421a842d0a9e2a94441459b90c21c943fe4595805e0ae40b0839788420e5a2c9c80107ca220a2bfc833085a20022a7c8670e4a20022a4c2b9096e108429ac41f150510d621188c0872f23442168a8286ab108c43942b981a200ba129c25308690ade2d782b8854316d41aa408385da020a0e5c2ed0395) (q (ReplayFast.packedGroup 6 0xadc7434061801e076c4e340538736003e007814f00c1003e145819101e61074017800f048a076c0af810d14920334297817b082228fc1f1839f00a630e20afc191083a00bc0ed819b047607b40af8a3e83db09140bd419b883a076c0308a3f089e29220c8c28b001e076c413406183da003e145802f0446003c0ad8190801f157c0a08589073e2d641f183d706c20d8c22b800f00c2126c42e86708323076c0c88505033506460ed8191081e28e20c8c1db149209140ed84550321088e0ad82228477076c232422383b612c20f6c1db198907761e688c883b705840688402839712e415f41af80c604ba0d4c0d5013d066e0cd842d0ab1066e1408884832f0a546cd4195858a02c41be8300832310d4325418d87c221ca0bdca391826271a0b9c4110991056601c8ba082670ae40cb410f88461142084c355131104161f6836e81ff03fc42c81f90c2903fe6be84371b5d03161cc8872815f09fc40d40ab8a1216d4291402b805e108c05780ab005609141518421018a03fc1a784b9050a0a3c42340ff80560f92062c8a505ea14242da8e4d07a102be055824506be0a8a055c423015e00ac05588a1080600ac12282a302020a1444840af805610c4055816a8107158404140ab848a0a8c01580ab072d029e0f680c506c6029c048407f84720f740008258805700bc12282a3035200ac0174073882239bc1fb807306fd00ae01584b9048a0a8c17980c902b20914151807f05e6151c064810502f60422039c3a100e500ae0178245054601fc0c680c90a8e0bcc218810502f600ac119832f0a86043c0578e531c9a05cc18d8a9f1ec238e2057c58905e6151c0648105031a050c099801105ae0e8c07f8297186602bc06c41339ec206bc18d81730b462f32087c245054604261a88b6c80570bcc2a380c9020a05ec015818d082205842e7810f02120cf40ac410985e6151c0648105021203fc408825d04b60a5c7238220821303240848f6102650426179814316f2096c12c825303da0424008417b819208e40f58b8b02670d4c008410f82660d4432f402b85e6151c06481050286161c167863d175200ac111817b0b42066c15781ed002206bc2568e28820b10441918105032a08f408783c7074206420c6c3e307de0d5a0bdc23b05ad043e191810516c20e1a084c1af095a143a057c2f30442128c11981db02f60972055c5b908a501fe017807f0972056c03f82450546032405782f30212043c055808b176a2e7457f40ab815600f401d8ba104ba0cd426e85390321043e25b807e82130914151807f01920364055815b015e0bcc08784af02120562087c245054601fc2a2853901fa15f41e8408787ea3d9a03fc08700fe091415180c904660bcc7268e5302e6121438382d102b6395454f81a9065e2db414b8b7e80ff0914151807f0472043c2f281570319043e0438431048a0a8c03f81cb061a0da408783f3097e15141da410f81920c340a1810f03ba0b4c1ae88e5013d0b4e06480d91c3602ac053857b02ee3bfa0eec9490c8a0362093cb7902e903ee2c0825c80ff091415181a9048a0a8c04380fb086212f4256812707e601fc2c2857105a607744b685c685a738340fd407f886212f41f984b5048a0a8c0648087038a0b4c1b382f30a72101c174844d037607741d3863b030236cc6c08de300fe371a1d3c0ab0a9d049e12282a3019204861798159024e04841ab81bd0a9d0d5e06482f302b2049c090808906a706f41fc40fb82b603ea174c225044212440c942cb86a60ba207dc245054606a412282a305e6032407d82cb02b10d461528297030d0b2e16582d11caa07ba165c0c905e6049c09081bd07f202245ae823d854a0a5c5d840fb848a0a8c064808705e608342ba858102aa056407d806f079103ee07d80d71d3a27fa0f7ce9104b9061e719872a826712441328f451926143c2c283571bdd042672a8668810f09141518431019205840d4810904722e2c0998641094e165408f81ad0a16021c0de8175170205dc06c85df159104ce11c81a90b9e0b3c20b8cd903de165a084c133048a0a8c06481090cae06a41798351030d04ce12282a302120e9c064823302b612342bc857d095a12d41658017047a2bc44b482d10266038c7b0825a891b091415180c9021208cc0d4815b05e62db414b82a50afa2ec45bf446194ea03d44184109848a0a8c21881610b9e105c1798cd909ce03242d084d70a820b3c0d4815b0b2e191c5d88109059715e425682ab002d066e0cd859712da166a00fc2f30286079c39f82cb08c2007a241cdad172a336a0c6c18d17cd116e01e8f2a88b334bc6a3418d835a128c092811f03da0634008432f854a08e4197418d831a2eb419a433d854a0cf2229c2c31789113606482f31c3e07ec1108e0d1c16126c0c941a981920bcc0a181e70596007c05888ef0351101e1a88b8681f733a465f8de91b2e03ec0468059091a100674581aa87f307b45c043ef873e2e921f5c66718b50a8e20e82a287c322f427e88d087a3148c1dfc4a500e50a8e21181a507c20e6c0d283e505432bc42da82a1054614042bf439b834a108c2bb4399914208b4432435586aa0694211886886ab06941cc842306aa101c1e84399834a0e64211886d051e12e44214399834a0d521a9c13d027633d2174cc5f0272315a0d2c2e9034a0d4a1cac81f050e) (ReplayFast.packedGroup 6 0x3cc23b80c2836f049c0ac851f1e82115c632415986a20d7418d83c10619041e10e8ef0813b010c00681bd013a128c0b4800501b2056428e8464813b010c00681bd011e05a4056800501aa087c04e81e304ca0e0c18e83250a6502762f882650705023e0b480ad02c20bb40b2800503ce073402782f91c0a080c23d84cb0a3a0c1c04e8ee7011e10bc11d84df03b5010e0b2800500860a94120823f020e004421980a704da128c0db804f091506de0b480ad036e035c045809106ca106a0dbc1270552147c22b41278a3a13ca03fc39b078e0cbc1e083b48087010c0b4816105da0594002827304ea087427b82af0b1201042be824c80830f942178398800b0104161847f024e096c1288005043a15f403f400584b609440db8161024e0de4315823905860bb42d984451772011c002833680ff06b40db823904b21bbc03f425b8af211fa0c1c5671cf1049e161847f04721104161823904b61a141768251036e060c09344f588560b5a259c4891dc903de04d80f301ed12a625484b289e3350409d8c7889cf0e9c20ec2810839094e273825305c6088a273c2df05b6072a1d7c0f5075d104e1d383450826304c1ee44e585160a1421044df8b9a0e6226ec28b0841135e147831a89930a341d344b187ce16c2253c429143107ce0cd855d03e5126e0a48278891b133c08b88b08387070c147828713d908f611e848d02d228a2246ca67091a10ac538448d847a083c2b940f7813603dc41c4437815a10da242c5471b050f6614782a2872f02b41cb437d93020df4214886486fb058c1b8433785ce0b0c11c812704b10aa61548cf3027a3172154c13b02723152119c11902362242000c2a90002095a047c0ad02ca023c11983f7099601042e683e4844f2c441618169044e058419b8281085a0fba19bcb11058605a4210828709720da2113c2b9050208d20c7c3d906fa0f041a2415f831e0cda061c22702be030a23cc42d05a50e7605884e507050d6e1ad803f0659026e1ce809b02c62202007c00f106d11d600785d48463003c11840ad801e02b2134c00f04d111960078b9088c7003c4b54457801e2e6222ac00f1569114e00785fe88a3003c4a8444f801e21c2226c00f136110de0078a92886b003c5324431801e2642211c00f1041108600789bc883f003c4fd441d801e27d220bc00f1421105600788c28827003c51b4411801e2a1a207c00f118d101e0078a3c8807003c54643ff801e2a3a1fcc00f11510fde00787fe87e7003c45943ef801e223a1f2c00f10fd0f8e007889e87c3003c46543dd801e29121ecc00f144d0f360078a1a8793003c52143c7801e25621dac00f139d0ebe00789da8753003c4ee43a7801e27121cec00f13c50e6e00789e48733003c4f34397801e26121c0c00f10c50dfe007897886fb003c4b14371801e260a1b7c00f12750da6007890086bb003c4714357801e214a1aac00f121d0d4e007891686a3003c4a04345801e209219ac00f10790cbe007881c8647003c4a1431b801e2032186c00f12590bde007893e85eb003c49242e1801e0e7216bc00f14fd0b4e0078a7c859f003c3e042bf801e20ba15dc00f14e50ae60078a04856f003c51642a3801e24d2141c00f135d09fe00789a684a7003c4cc423d801e29ba11dc00f107508d600789d48467003c4664227801e297a111c00f148d085e00788ce83db003c54a41db801e2a5a0e5c00f136506d6007898682ff003c52e414b801e2982071c00f14a5030e00789cc813710b44eb4099801e291404c809b07ce290204dc425146102660e588a3013210a45204099801e29140ed8a1f02ce20a406181ed147603d40a581b514560c446568d0f013602640858bb502fe395407183d91dda0f6a0bfc24503b6287c51d8a2b062200ec0238c751ad601f40bf86130c5a08d46ce41b5801e29142058163036a228a0a5c00f148a059c0f681db143e058c451814b081606d600781b51489052e51d88290126052c304863114560dc451841ed801e07b452240c3801e29140618a3b03db102410b8a48836b10bc0f640c3801e076c5228167075220a407a80c3008a3882061c1db143e06d40018f230446132c23c8375000e0e046488cfd1a0a07d452480c312c9088e07f820712c907b614c8a4a83b712dc52440fd81fa064c11341cb801e058c52241b5801e29142058409068a39220d2c58b0b1a005a0cdc163096e083c0b4819b034a10b45178283140d069644882831141066e25e84b7033610b442a419b896e12f449b41918b6e0ac41ff8f8282f711d40f084be82bf003c4158c1314b104d60078959130a0aec4bf4121801e06d2066c51b0411022600785d080c3118c2b68db680a7156c09a402b9502003e015800f02c210840668088801f10840298061083a033400789e113921c3c20a410d8a5e0eba066c00f051603340b082e0819b003c278408f81623852030c0611989022600784231105014e0298161001e014c0d2828b09e101860ad805385c2003e015800e805f16d40e5400f80a6003c03081a5011e1424044802f083a104c06481fb04663894090828513750226029800f00c20694284808f05ee076c017841d0192029c0fd89c3046602241d38e2480c3003c030841f10f901860308053001e0a14282842d1371018600781db09e9014e015800f00c214dc007805300c2)))) (q (q (ReplayFast.packedGroup 6 0xe4c00e417f869a007203cc079003905e61a5801c82ef0d2400e4175868e0072039c5b900e50506247814082bf01642594001853600020acc47306b505561bb80ac829706942d5414180be0fa40d5413b851e0a2c14288f6824f11cc1024015802a0c0a042c14909ed01c604283e70b6e10ec042859307ce157c1fa8f8107ae01c4774819b0109047e1cd80ad05160f72068c28b07c9021604280d1023e0e9c02785050839047e042811f04c6139208fc08500ea137208ec42d04fd041621682a303460dfa07ec23108a208bc1ae4085810a0a8402740df9d260e7c24c40858abe16dc10783e7054e021423e843a810b0f9c2db84fb05420eec14e82930b2602140cd8491166a12fa042c5b707ce0eec14e8293090a095c0cd8e4903c2007404e8f1f0301020606f81830259004604280810021022e2198224801b003400a808a81c712ac63e40c9831a04640a9409d813a0faa053c8a1023228fa04ec1390276314a03ec333003901ce0028e4517d6153420c406f88be01bc64c81f7196901be0fa81f91ae5017633c8ca6803f03240b1804f003e2c540b0805c80c301f400e405d8972115200fc163009e12e400f816102c6115200fc01f05e6017416382a51cf501760b1804f05e6032400f81b9095e0b6407e401f803e01840538163009e1294064801d05e601bc163805d1de101be136826f179a0bf422480fc80c301840b1804f097201bc25281c080c30b441798163009e032419e8543003e056c0a181fb058e140c28382ad03ce029c0bc84b904f2036405a84af05d20e845e6837b0af601ca00fc061023e04940b1804f014e3cf400e815b02c202b406484b9013a036474e81bd003e0ca4071409d82c6013c25c80a702c202b40c5801f031d01860538163009e056c0b080c905e60b4472a810500c6022c030809c820b0b44053815b1caa058c0278f3d003a058405684b9095e007c19680e3801e11da053c163096e013a04ec4e509cd01860d88a9f01fa14e412e84e31551007e17980c9009e038c00f8061052e0b3432f8b6d0a0605d412e845b02ee029c04e80ef851e0562071c23906790186179814316f211540ba8f6c808f0c4400ec01d008e0f340778a2100c228642db8707112a10b450b4061808e007403080e3112903be023801d00c210bc44a40e38796007402384a680c3007402381630799011e0b4816100c20fe200ec04701c60072023c127008d038e217804701c6058c14784b91095038e071842f1155038e0b1804680eb14140274061885a038a023c17f051e12e417a401d829600740b48a20803b298c25c828f1251006627d83268027011c2c7808306ee16fc00981690972059c20684b102c604c47aa815f0a4612dc1a084db09c2134c25281051e9e0c9c00e810b05260a5c24088f5102e070c00c828f050e01844f9401980ea03bc06b83ea8027163c0238083081a16fc00985810b39004e2c7804701060ddc1f682d502160b241f884b102c604c47aa85bf095e12e42c0811d064e006400981c3028203be18580ef00ea211c08d885080eb046408b890c8033163c02380830b0212e40af83ed095e0fc42df811d064e0ddc7aa8f411d020b2416a84b102c60b740e1810b00ea00641858141851e01fe14682871369006609884770352035c06a80ef00fe0e4c68a80191a3903be3728cee80eb05540a0828703c5011e2df81b709b6134c07780ad081a06fc0e684a50b0201d42ce8241052609cc13a806f008d078e2178312839b0c1405641bf82c602b20dbc15f0b7e148a0afc15f0159063e0c7828f0991063e1a9828b06d1003e00783af065d057e182851b0b020c620a0c84b10f60a2444a4127850a083c0a0812713d5055620f814113d60ddc14589b6828305a420f4127851e242425c89fc820f10b415c40c3854608d40be837e813b063c1ee4083809e02b420b84b9050e0d42027c083009e0a0432740838136020c1618c2703da058421783e08107013c32782850791013e04e804f0476041c0ad83e0809f013c08383e0809f030c1e482391582100c0278283024e020c0a0412784722b04093840282830a3c17b404f809e1584093c42703d9013e10682ef0c4638ec0928fb505de38ec0d08623024a047c06183c905b610dc0278371024608b40f28627043613e42ca8126809f013c25d4107818605540b581070852100a083c107024f07b421582d2820f0b340a0823905e233042b78aad1de209d424e8107098e01bc0df84e902be096204ec09d0136058414583c88187058404ec47907c1023e15b84250856101c383822280ff0f0c021c1190236222a018c48d099e2802002c169000a0584021807f0062159c04784290751023e146842906dd01fe1f2828d06ad010e0b08031008601fc10b8567084e103a03fc043006210bc2b3842907fd010e0d68bea8063010c0b48031000a3e1423240438b9605a40b080311f0a0bb400285a700820a34127835680630bb40028031060205840b4829504e606b410f807f00861424146804080ff0d5c21783230e060bda023c3a5055604ba021c28d013500c6083804305fe00c2021c2ed1ec500c60b480ad020e05940028043001a023c04e807f006206b41468158806305a40568127000a0bb40b2807f020e088406a81b703c6147c2be84910be2011c22b8031097a160c1308475078a) (q (ReplayFast.packedGroup 6 0x32e079857d0195056e023888882af34fc0ba8d4680670dac019414f8c6604da03ec27d00fa372a0a5c04d070614840274147802a126a0a1c177028631d40ba8c78828705dc0bc817f1b6d04ee12581a8826b19fc6c74133809a051c701412b9eb2075c2cc41258a4203cc0558e488243376c643817f1b85047e6d18da902ea367208ecd7902ea35c2000c1f70001043e0f18000821b0734000407b80f60002084cf650001006600c8000820f0fec000410583e60002080c191000103f614c800081e7080400040ef841e0002066c2550001032e12380008187167c00040b39b420002055c4fb0001025670e800081270fb4000408987ce0002042c4090001020e1f8800080e71724000405d8b6e0002027c43b000101362058000808308f40c08a2e805f069c46f402b800208042bc80de803f05a4000401582c60002007c1670001002621c8000800b160c04e4001809e000425c818f0002003c002802f000212e40498088800312e40008073044d00062e584b90002002429184cb002a05940c582c30df211fc077829d010604740c34015802a007c059828d023d007e002801f005610bc0e5402b895e12e40cc8015003e00ac00f842f036900ae11581a3085a030a00fc00107ca00142278015095e12e40cc817d003d005625c80948013000401580150262118c2e584b90012062c16186f9053a12dc0cd805d067635046a281751a7900262e584b900120b14180829f0199002600480158056172c00284b900020b94059815d08fe05940778041002a35bc0a4808517ae02ac25b857b09360132055c10f003d013647384b9000201340798cfd021e0482026c00509720134084401585ca0574020856502ca172c23f8e571ca209bc00a857b0139010614a81970a9a09ca015c005097200ac172815d0ace0a540cb82730256395a015c51b09f2172c25c802b0082002416284d50411002625c8f41001101060418005097205940c580ef020a041a015c5cb094a12bc25b84b900822bc40c582c30df2005c14e8187033601742ba802b1bdd01062e584b902660654004c00509720254004828d078d0026020817d0011001600080fd000a0d7c007810102d5001625c818f019612e40558005012a043408fc2870841043625c8005036103f606580ab0972043407e800e821b032c055810d000a00041f18429080d03f61af81b10081032e07e84b9001e172c1738bc5052e146c06540fd9ef203f40028f79011104762978547030501060008040820b049408e800103ca047c39281fd0c0608ac313810506ad0496143835c800f132c003846f0b52089406c821104bd041e000810707dd0476000811d089d047e00083f3085a10d2054c4d901520362086c04f01fb12e4049c28f0129023e63881791b4500060b08001001f003c22a407581ae09c2038c171036d01361158368803f05841c04009850210c2000c07502c2007c000804f002602240ad800909720132000c04f011200040ad8071038a03f4049818e80e30004114818f001f12e40274001809e0584000815b021a163c2098071003e056c000800f021a03bc2c7828b0bce09a408486050c1a10ac31c8691038214b409a4001803e12e41778001024a3ed471d857902860bbc11c810d0b1e058425c801f02b6000409281571f6a38ec2b2855b00160d0c047800901fa120a005c9a30295000625c801f0472056c177814315de3c640d982d90942002c5da8001087e15d40f7410d837e05841ee84110276056c0778b090c0e197408f810d03d1047e0df8161023d04ee1cb816102b603bc0df8411003e113403881db05c60f74116868b1611034626883ab014101c6038834f00e216d425c853f08a901c60388165029e04ec068828b085a08d209dc3e3085a0ada038c14f02d60bac03885bd0216003c0a78463026233d203fc13b00fd07ee46e804711c107de2058e7c83db19fc0f5cdd71b7e05d46e741e3892212fc7a28ef7080a078a0dbc1b71b79079e2608215091213fa02fc05f067105de6dd8c7d02ee372a0f1c5a5056225ba0ecce2718d107360bf8c8b0872320a0e1ca35013214c44e141bd913a045c4f9417382e6320a0dccd411a8a05e462d417382f2373a0b8c17102ea05e463b417198f605fc6dc4123872a0a3c142880481e311b40fa81d3006503b66ce8da902fe31c204ac2a3009b10ac191402b87ea127a004c1c1037203bc15a8263059e0b5c015837f05be06f4122816b003e09fc11681e505f6199430783c1024618e426584350522181429482bd0bce1c5c15d80f101da02540f5817302e2013400441c181de0b5c0de837307b106f614582348373013c5f1816a81df03bc19a842b057d03be0778075084503be0778285068903be0b080ee836f32040bb8dcc82fb08ac0be81a283630a0414683548353092468f41a5822e02b203fc07f120e0a0447c415f871e12240af82190ced068e0d18d5e82a305445da41a38b06359a0cdc581030d0636275809a831702cc0ec81690972062c0b486b7049d062e1f7828706ad060e16085910d1e17842f4824f015903be1fb842d057d02b605688c5085622e2056c41502d2226c20a820f050a2232049c4d7015a00bc129809309ea076a049c2b305f618e430285470c1e179c38b84cb01d6024c12e8679070e03ba03dce750531007603d801c8303) (ReplayFast.packedGroup 6 0x4015833b0042007406c80451ada0c840588015003e01f40148225092e12fc0d68131008606e2014c4290189009e01580150676077400cc073003100860478da88033377c64481791ba5001624980208003034c0078015003a006463e8f1518f211cc00280271c920cb40148049190a314c1c58001024a1182013c02b000b009c00e8127002a11cc1958149000a006464440279e2a0064069800f002a007c00e802918f231f4642838b009a0c3c0008027145e29e441888bd062e046453a8c5b00d239e4097828b07460632013c521191100061b38001004d00a6014802d8a3e02aa014c491009a0074239803301fa0e141b0850e80333c540078015003a00640bc80291b2601ac071813d006a3462014c0d3003205e401783891af200746d4802d005211cc007801503420c7c6ee803700d200e409e8d18807306240668e78806f06e409b826b077a11ac6ed402f803a00640bc8da9005a00a40698cb900aa00547178e47009a364c01b8dd7070a00bc11b8361018e3aac6ec4037803205e400e8f231c5e303c608837516b2082c1ac83a3029d00be7238d93003a38bc0268cb91b5211cc6eb8385000208dc1b080cf1bb20404603402d981e07540e78d791b2601ac1334029803205e4069802f003e12e40bc8dd7197236a402a801d005238bc198885f0156364c28f82371bb100a60bc8da91972375c0fc8029040e35e446c846700a2083442f8d93091e0a14016402f8a42377a00ccdcb003205cc01785211ba500be6e5801902e6034c6598da3003a11cc007801500c200bc6b881f50066374430d8d8f00d613c409e8d17006b062473c8081019900ce24884c31d92005c02e80c30156112a017cdcb003205cc5fd8bf9002a00747178f2306ea2d64278813d00d239e468b401981a632cc6d18dcb003a11cc265836d03f2006411e804d070a0d84017804b1c8e363c18a8dd1092201ec287402f8996368c6e58cb306da08f4043804d009e15e41eb81f9040e0df200cc01d08e600bc28f8019010a013a017c4cb00e6148a013cc7d18e2320c6428c790982121c1c582e10caa19bc0f384ff18d2083434e4023810a0134194401d803a008c06a867f0079008e00e802319ba33940bf8c4a80473c540a1401d804e19fc013801d006a05ec0198023023e00bc6b58db7038e0e342478cfb0c8500be08f8027003a00d40bd8033004605d408e81c7005e154a01ac0330046068405b801d092a12441128ab104fa26a2019c023034202dc6d48213006612542488dcb044a37641c88034806736a46dd801d004e008c0bd8d79006e00cc6e540378cfe009a01ac4ad08d223b2019c3b7033d009e05b80270286036408680cb02a21862013c09d1e3e050a011c023088e008c013817f0cfe0762017c46d03ea00ca013c0231c4e362a011c01d0286047c01780271b16391c24b81df0cb635ac25f80a3003e00e40a6838303d6008c07f805712c20c2404b4027805e050c08f801d02ea363c723849703be196c25f80a3003e00e401d8471029a0e0c011806f004d00be0a1811f003a36ec6c98e47092e077c32d811d097e028c00f803900760304238814d0706008c013c3c503f60c244b0401d803a01b401b80d7020e047c01a8063007a009c0178dbb1b2607440ef81bb1f6a389408e83b7028e03340e981a703f500be036803701ae041c01e802700ae047c0178db7026a0dac0e880f11ae100be036803701ae041c01e802700ae00d4031811f02ea0e346c581d103be06ec7da8d6b03ea074c017403d99ba33840ba8ce4804f00dc06b810700ae009c046803c80af32e465681751965009e01b8035004e12e413c403d806e035c083811f007a110c21e848f0912372c6db8cb31ba20dac28d81ed03f2034201ec03701ae041c08f821300b200d4036801500ae016c6db8cb306d6114c13e851b03da07e42f981c5038e09e401e8d7080b7018c0ba838d195a155467d8263038a00340964057806e035c083811f0426372c02b80db001a071405e4057806e035c0838dcb1972047c1098059006a018c00a81af025a0f2c131814103560e4430e8dd90bb6146c0f68023014100d601b80d7020e047c03680571b7632e46728d451b9600d4046805b00be364c109848f00ca044c08a840080cb05bc1e983cf0c4217ec0d581170175017e32d803b0272346202bc03701ae041c08f806d00ae33746568d3d1b6e02341c6805f1b1601940e881df1f6a196c6b5820d004e00ec0b6812901ba343a02fc38d00b6084c2aa80bf023617f4326805e80af00dc06b8107023e01b40ba8ce119663504046803506d6015c09c8d170076196c6c7816f0426114c13e851b03da02842f785f91aea0f7a01bc143006e0cea00ec04d0296057c06b814301561254290851f08ba37bc0798e271e3e0f6c00e81c5095214ac03c8120803b052c06980ab0a3e035c0a185211c4e2ac407980ed073a2524631801d02b9057e06b810d8676050a083c06d01b200dc6b4406d81aa050c01b806c80f303b408681071b1631d46e0807902be08dc66e80d3195904361e58c7d1b26038c29383d51bb9041e0bf8c69190a057c1308c4a803b007402840f39b7e04346eb403780e600dc07984950b0a3b6c33f800f013a2ed471540378aea15f478f8106803b007401b8c7482bb35e46678d7f1aa2057c6be40f38676))) (q (q (ReplayFast.packedGroup 5 0x1244054800d020a022c05c833b002604e40648d26800b001c002807e803309dc029827a8017035c004c08901060cec2c1801100e1000e04180890676004404180030b06004c2c1857b0b02004404180890126003c00c8071003a042c0048bb50d2600ec05c81e1097212b400d814501c20aac725800b09e602d41be8dc9195e07e46cf401d8272344a00cc0150112008400780190b0615ec2c080030022020c049802301de09dc0cb8109003a009c023842f14d9009e5358835150a133403881c908b1008e0188047034a282a010c0830126046408d8021002a056c0564021823200642bd8003002209dc00a801d8b06020c04980ad008e0a3c03881df1099006600780150b0615ec2c08003003e020c049801d023215a405687fb032e03d40848019114500762c1857b0b02000c00f80830112024c0de8823144a28d413b8197008e03d40848a410bd2181c053865d09720ec40e18f6d1dfe2ed47da4019823202b43fd88970bd2011c1d6400981260554059810a80070044041800900e2022400a81310222020c06a8147035e272c072800303c203ea001c0d7001e002400c81e100ee03bc008801f0106024c2c0857b03be12e469882731de203dc1498203027e000c08480c50c02010430280af085e179c07c401983c2022404f8581097204ec04d4011802a024c1dc815900120044165401382ae350a008c0890292020c0498e20800f003c0854005896a02541fe836306c2004407482430b89000e68081751a050006000800309220074308802d009a03f471481591c1a01d2001c01d0002184400a8003000a272c0268d69007e196c07e800700260064112802102a6007c0118de48043000400e803f0cb6000c0038013003208946b48020804715e413b802300fa15444ca4023931e0a144cb401981aa0002009c00101aa0062003c01d000200fc32d80d500e6061400e800102b2184403983d1000a003c25c833f0a46132c01f865b01aa0894009801f01d6048c26284ed013100160038001003a184405580d7000a11cc2bc8003002a05641d181af07420ecc1fe803f01aa007c32d827704ba01fc008809103e21712003c001003a184405580d7000a021c290800302b20ecc06a8d690c8a07840ce81ff0bae001c00c89ad004301f44d440198002007401f865b1561001600e800102b2184476c857d0155000e000801d0c22056400a8067073e02940018b590032037c72d836100090066033803f026604ac22281028003007400080d9008a3884015833b003200ac19d801d000203640228d6d0642009c01180fd002a0084248810f1c1a14540c984a3026208cc0dc4021804e) (ReplayFast.packedGroup 2 0x2002c003096e0002001c08901060cec2c18011000a0054001849b00e1000e2c180050112020c19d801100e2000c00a8011011206bc06b80e701ca02541b08024800b020c00480890b0615ec2c080030022007c049800f002a002c04a838307fa0d8423780d5003206ec002815512d20efc00b84ef095a)) (q (ReplayFast.packedGroup 1 0x7c2ab4001800a0a141478001128e03bc4884005885e000e0028009051e000a004c015003e001c25b88a08007005442a8001800612f400040078006) (ReplayFast.packedGroup 0 0x1c25b80010006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23895 : (runProg 6 (evenMask 217) (s23895,get4 s23895 0) p23895).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1.H3 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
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
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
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
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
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
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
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
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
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
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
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
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4629 := (m.poolC true [38, 47] [16] 0 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6686 := (m.poolC false [53, 63] [12] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h12 h28 h44 h46 h47 h56 h64 h72 h76 h80 h88 h103 h104 h116 h124
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u16 := (R u80 Z777 80)
  have u92 := (R u28 Z1413 28)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u41 := (R u47 (R u45 Z2302 45) 47)
  have u37 := (R u47 (R u45 Z2303 45) 47)
  have u61 := (R u47 (R u45 Z2304 45) 47)
  have u13 := (R u47 (R u45 Z2305 45) 47)
  have u111 := (R u47 Z2382 47)
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s23895 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z5072,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1140,Z5674,Z1140,Z1140⟩,⟨(R u109 Z2324 109),Z6586,(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3433⟩,⟨⟨(R u72 Z173 72),(R Z5243 u56 56),(R u72 Z173 72),(R u72 Z173 72)⟩,⟨(R u28 (R u12 Z1416 12) 28),(R Z5831 u103 103),(R u28 (R u12 Z1416 12) 28),(R u28 (R u12 Z1416 12) 28)⟩,⟨(R u113 Z2558 113),(R (R Z6862 u64 64) u104 104),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3861⟩,⟨⟨Z502,Z5347,Z502,Z502⟩,⟨(R (R Z1654 u88 88) u92 92),(R Z6100 u64 64),(R (R Z1654 u88 88) u92 92),(R (R Z1654 u88 88) u92 92)⟩,⟨Z2815,(R Z7228 u88 88),Z2815,Z2815⟩,(R Z4284 u103 103)⟩,⟨⟨Z905,(R Z5495 u56 56),Z905,Z905⟩,⟨(R Z1972 u104 104),Z6368,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u124 (R u116 Z3092 116) 124),(R (R Z7551 u44 44) u64 64),(R u124 (R u116 Z3092 116) 124),(R u124 (R u116 Z3092 116) 124)⟩,Z4526⟩⟩,⟨⟨⟨(R u65 Z31 65),Z5133,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1195 u88 88),Z5716,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u47 (R u45 Z2385 45) 47),(R (R Z6628 u64 64) u104 104),(R u47 (R u45 Z2385 45) 47),(R u47 (R u45 Z2385 45) 47)⟩,Z3505⟩,⟨⟨(R Z270 u8 8),(R Z5264 u56 56),(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R u93 Z1491 93),Z5964,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u113 Z2616 113),(R Z6958 u64 64),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z4138⟩,⟨⟨Z551,Z5375,Z551,Z551⟩,⟨Z1755,Z6154,Z1755,Z1755⟩,⟨(R u116 Z2877 116),(R (R Z7271 u64 64) u104 104),(R u116 Z2877 116),(R u116 Z2877 116)⟩,Z4336⟩,⟨⟨Z936,(R Z5551 u103 103),Z936,Z936⟩,⟨(R u109 Z2115 109),(R Z6418 u104 104),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z3209,(R (R Z7652 u88 88) u104 104),Z3209,Z3209⟩,(R Z4576 u56 56)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5193,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u93 Z1293 93),Z5741,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u49 Z2494 49),(R Z6700 u64 64),(R u49 Z2494 49),(R u49 Z2494 49)⟩,Z3633⟩,⟨⟨(R Z324 u8 8),(R Z5291 u103 103),(R Z324 u8 8),(R Z324 u8 8)⟩,⟨(R u29 Z1510 29),Z6010,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u49 Z2682 49),Z7039,(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z4186⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z5410,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1815,(R Z6208 u44 44),Z1815,Z1815⟩,⟨(R u124 Z2985 124),(R Z7363 u44 44),(R u124 Z2985 124),(R u124 Z2985 124)⟩,(R Z4392 u103 103)⟩,⟨⟨Z986,Z5597,Z986,Z986⟩,⟨Z2184,(R (R Z6462 u88 88) u104 104),Z2184,Z2184⟩,⟨(R u124 Z3302 124),(R Z7750 u44 44),(R u124 Z3302 124),(R u124 Z3302 124)⟩,(R Z4629 u103 103)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z5214 u103 103),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1359 u92 92),Z5782,(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R u113 Z2519 113),(R Z6794 u88 88),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3759⟩,⟨⟨(R u65 Z440 65),Z5320,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u29 Z1564 29),(R Z6054 u88 88),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨Z2774,(R Z7138 u44 44),Z2774,Z2774⟩,(R Z4240 u56 56)⟩,⟨⟨(R u80 (R u72 Z811 72) 80),Z5455,(R u80 (R u72 Z811 72) 80),(R u80 (R u72 Z811 72) 80)⟩,⟨(R u109 Z1905 109),Z6258,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u124 Z3032 124),(R Z7507 u88 88),(R u124 Z3032 124),(R u124 Z3032 124)⟩,Z4476⟩,⟨⟨(R u116 Z1031 116),Z5642,(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨Z2270,(R Z6540 u104 104),Z2270,Z2270⟩,⟨Z3337,(R Z7825 u44 44),Z3337,Z3337⟩,(R Z4694 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z5079,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1145 u88 88),(R Z5686 u103 103),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u109 Z2356 109),Z6596,(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3455⟩,⟨⟨(R u72 Z186 72),Z5249,(R u72 Z186 72),(R u72 Z186 72)⟩,⟨(R u28 Z1424 28),Z5846,(R u28 Z1424 28),(R u28 Z1424 28)⟩,⟨(R u49 Z2588 49),(R (R Z6868 u44 44) u64 64),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3874⟩,⟨⟨(R Z507 u76 76),Z5353,(R Z507 u76 76),(R Z507 u76 76)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6118,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2822,(R (R Z7237 u64 64) u88 88),Z2822,Z2822⟩,(R Z4298 u56 56)⟩,⟨⟨Z920,Z5516,Z920,Z920⟩,⟨(R Z1976 u104 104),Z6384,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R (R Z7577 u64 64) u88 88),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩,Z4535⟩⟩,⟨⟨⟨(R u1 Z36 1),Z5146,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1199 u88 88),(R Z5721 u56 56),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u47 (R u45 Z2395 45) 47),(R Z6640 u44 44),(R u47 (R u45 Z2395 45) 47),(R u47 (R u45 Z2395 45) 47)⟩,Z3545⟩,⟨⟨(R u72 Z285 72),Z5272,(R u72 Z285 72),(R u72 Z285 72)⟩,⟨(R u93 Z1495 93),Z5978,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u116 Z2661 116),(R Z6979 u88 88),(R u116 Z2661 116),(R u116 Z2661 116)⟩,Z4152⟩,⟨⟨Z557,Z5381,Z557,Z557⟩,⟨Z1760,Z6170,Z1760,Z1760⟩,⟨(R u49 Z2902 49),(R Z7291 u64 64),(R u49 Z2902 49),(R u49 Z2902 49)⟩,Z4350⟩,⟨⟨Z960,(R (R Z5562 u56 56) u103 103),Z960,Z960⟩,⟨Z2136,Z6430,Z2136,Z2136⟩,⟨(R Z3260 u111 111),(R (R (R Z7660 u44 44) u88 88) u104 104),(R Z3260 u111 111),(R Z3260 u111 111)⟩,(R Z4590 u103 103)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5197,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u28 Z1321 28),(R Z5748 u56 56),(R u28 Z1321 28),(R u28 Z1321 28)⟩,⟨(R u113 Z2507 113),(R Z6723 u104 104),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3642⟩,⟨⟨(R u72 Z334 72),(R Z5299 u56 56),(R u72 Z334 72),(R u72 Z334 72)⟩,⟨(R u93 Z1530 93),Z6022,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨Z2731,(R Z7083 u88 88),Z2731,Z2731⟩,Z4207⟩,⟨⟨Z671,Z5418,Z671,Z671⟩,⟨Z1822,Z6220,Z1822,Z1822⟩,⟨Z2989,(R (R Z7382 u44 44) u64 64),Z2989,Z2989⟩,Z4426⟩,⟨⟨(R u28 Z991 28),Z5607,(R u28 Z991 28),(R u28 Z991 28)⟩,⟨Z2188,(R Z6474 u88 88),Z2188,Z2188⟩,⟨(R u124 Z3307 124),(R Z7762 u64 64),(R u124 Z3307 124),(R u124 Z3307 124)⟩,(R Z4642 u103 103)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z5222,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u28 Z1370 28),(R Z5795 u103 103),(R u28 Z1370 28),(R u28 Z1370 28)⟩,⟨(R u49 Z2530 49),(R Z6811 u44 44),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3813⟩,⟨⟨Z455,Z5330,Z455,Z455⟩,⟨(R u93 Z1582 93),Z6066,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨Z2778,(R (R Z7157 u44 44) u64 64),Z2778,Z2778⟩,Z4251⟩,⟨⟨(R u80 (R u72 Z823 72) 80),(R Z5465 u103 103),(R u80 (R u72 Z823 72) 80),(R u80 (R u72 Z823 72) 80)⟩,⟨Z1936,(R Z6266 u44 44),Z1936,Z1936⟩,⟨Z3037,Z7522,Z3037,Z3037⟩,Z4496⟩,⟨⟨(R u93 Z1076 93),Z5652,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u124 Z2276 124),Z6552,(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨Z3353,(R (R Z7832 u44 44) u64 64),Z3353,Z3353⟩,Z4704⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z5092,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1152,Z5700,Z1152,Z1152⟩,⟨(R u109 Z2360 109),(R (R Z6604 u44 44) u104 104),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3489⟩,⟨⟨Z244,(R Z5254 u56 56),Z244,Z244⟩,⟨(R (R u29 (R Z1483 u13 13) 29) u61 61),(R Z5859 u56 56),(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R u29 (R Z1483 u13 13) 29) u61 61)⟩,⟨(R u116 (R u113 Z2602 113) 116),(R Z6910 u44 44),(R u116 (R u113 Z2602 113) 116),(R u116 (R u113 Z2602 113) 116)⟩,Z3879⟩,⟨⟨Z512,(R Z5359 u56 56),Z512,Z512⟩,⟨Z1723,Z6130,Z1723,Z1723⟩,⟨Z2835,Z7252,Z2835,Z2835⟩,Z4314⟩,⟨⟨Z926,Z5527,Z926,Z926⟩,⟨Z1996,(R Z6398 u64 64),Z1996,Z1996⟩,⟨(R (R Z3180 u61 61) u64 64),(R Z7604 u64 64),(R (R Z3180 u61 61) u64 64),(R (R Z3180 u61 61) u64 64)⟩,(R Z4540 u56 56)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z5168 u56 56) u103 103),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1212,(R Z5730 u103 103),Z1212,Z1212⟩,⟨Z2435,Z6676,Z2435,Z2435⟩,Z3559⟩,⟨⟨(R u72 Z289 72),Z5279,(R u72 Z289 72),(R u72 Z289 72)⟩,⟨Z1500,Z5990,Z1500,Z1500⟩,⟨(R u116 Z2667 116),(R Z7001 u104 104),(R u116 Z2667 116),(R u116 Z2667 116)⟩,Z4162⟩,⟨⟨(R Z561 u76 76),Z5388,(R Z561 u76 76),(R Z561 u76 76)⟩,⟨Z1765,Z6182,Z1765,Z1765⟩,⟨Z2965,(R Z7313 u44 44),Z2965,Z2965⟩,Z4366⟩,⟨⟨Z969,Z5579,Z969,Z969⟩,⟨(R (R Z2162 u44 44) u46 46),Z6438,(R (R Z2162 u44 44) u46 46),(R (R Z2162 u44 44) u46 46)⟩,⟨Z3293,(R (R Z7669 u44 44) u88 88),Z3293,Z3293⟩,(R Z4606 u56 56)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z5202,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1341,(R Z5762 u103 103),Z1341,Z1341⟩,⟨(R u113 Z2511 113),(R Z6756 u104 104),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3651⟩,⟨⟨(R u72 Z380 72),(R Z5309 u56 56),(R u72 Z380 72),(R u72 Z380 72)⟩,⟨(R u93 Z1534 93),Z6030,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R Z2757 u56 56),Z7091,(R Z2757 u56 56),(R Z2757 u56 56)⟩,(R Z4223 u103 103)⟩,⟨⟨(R u80 Z708 80),Z5426,(R u80 Z708 80),(R u80 Z708 80)⟩,⟨Z1848,(R Z6232 u64 64),Z1848,Z1848⟩,⟨Z2999,(R Z7494 u44 44),Z2999,Z2999⟩,Z4442⟩,⟨⟨(R u28 Z997 28),(R Z5621 u56 56),(R u28 Z997 28),(R u28 Z997 28)⟩,⟨Z2224,(R Z6484 u88 88),Z2224,Z2224⟩,⟨Z3317,(R Z7778 u44 44),Z3317,Z3317⟩,Z4651⟩⟩,⟨⟨⟨(R u65 Z129 65),Z5230,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1407 u92 92),(R Z5813 u56 56),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u116 (R u113 Z2550 113) 116),(R (R Z6822 u44 44) u88 88),(R u116 (R u113 Z2550 113) 116),(R u116 (R u113 Z2550 113) 116)⟩,Z3821⟩,⟨⟨(R u12 Z470 12),Z5335,(R u12 Z470 12),(R u12 Z470 12)⟩,⟨(R u93 Z1592 93),Z6082,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨Z2783,(R Z7181 u44 44),Z2783,Z2783⟩,Z4258⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z5477 u56 56),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R (R Z1946 u37 37) u46 46),Z6286,(R (R Z1946 u37 37) u46 46),(R (R Z1946 u37 37) u46 46)⟩,⟨Z3051,(R Z7532 u44 44),Z3051,Z3051⟩,Z4506⟩,⟨⟨(R u93 Z1088 93),Z5656,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R u124 Z2285 124),(R Z6566 u64 64),(R u124 Z2285 124),(R u124 Z2285 124)⟩,Z3373,(R Z4716 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z5107 u103 103),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1167,Z5711,Z1167,Z1167⟩,⟨(R u109 Z2364 109),(R Z6616 u104 104),(R u109 Z2364 109),(R u109 Z2364 109)⟩,Z3496⟩,⟨⟨Z265,(R Z5260 u103 103),Z265,Z265⟩,⟨(R u93 Z1487 93),Z5954,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u113 Z2612 113),Z6950,(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z4124⟩,⟨⟨(R u12 Z519 12),(R Z5369 u56 56),(R u12 Z519 12),(R u12 Z519 12)⟩,⟨Z1737,(R Z6138 u104 104),Z1737,Z1737⟩,⟨(R Z2839 u103 103),(R (R Z7265 u44 44) u104 104),(R Z2839 u103 103),(R Z2839 u103 103)⟩,Z4322⟩,⟨⟨Z931,Z5537,Z931,Z931⟩,⟨Z2041,Z6410,Z2041,Z2041⟩,⟨Z3205,(R Z7629 u64 64),Z3205,Z3205⟩,(R Z4560 u103 103)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5174 u56 56),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u93 Z1281 93),(R Z5734 u56 56),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u80 Z2480 80),(R Z6686 u64 64),(R u80 Z2480 80),(R u80 Z2480 80)⟩,Z3615⟩,⟨⟨Z314,(R Z5285 u103 103),Z314,Z314⟩,⟨(R u29 Z1506 29),(R Z5998 u104 104),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u124 (R u116 Z2672 116) 124),(R (R Z7009 u44 44) u104 104),(R u124 (R u116 Z2672 116) 124),(R u124 (R u116 Z2672 116) 124)⟩,(R Z4174 u56 56)⟩,⟨⟨(R u28 (R u12 Z568 12) 28),(R Z5396 u103 103),(R u28 (R u12 Z568 12) 28),(R u28 (R u12 Z568 12) 28)⟩,⟨Z1791,Z6198,Z1791,Z1791⟩,⟨(R u124 Z2976 124),(R Z7338 u88 88),(R u124 Z2976 124),(R u124 Z2976 124)⟩,Z4384⟩,⟨⟨Z980,(R Z5590 u103 103),Z980,Z980⟩,⟨Z2177,(R Z6454 u88 88),Z2177,Z2177⟩,⟨(R u124 Z3297 124),(R Z7740 u64 64),(R u124 Z3297 124),(R u124 Z3297 124)⟩,Z4618⟩⟩,⟨⟨⟨(R u1 Z100 1),Z5208,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z1355 u92 92),Z5769,(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u113 Z2515 113),(R Z6771 u104 104),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3691⟩,⟨⟨(R (R (R u72 Z402 72) u88 88) u104 104),Z5316,(R (R (R u72 Z402 72) u88 88) u104 104),(R (R (R u72 Z402 72) u88 88) u104 104)⟩,⟨(R u29 Z1554 29),Z6046,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨Z2769,(R (R Z7111 u44 44) u88 88),Z2769,Z2769⟩,Z4234⟩,⟨⟨(R Z776 u111 111),Z5438,(R Z776 u111 111),(R Z776 u111 111)⟩,⟨Z1859,(R Z6246 u88 88),Z1859,Z1859⟩,⟨(R u124 Z3028 124),(R Z7500 u64 64),(R u124 Z3028 124),(R u124 Z3028 124)⟩,(R Z4454 u56 56)⟩,⟨⟨(R u28 Z1006 28),(R Z5631 u103 103),(R u28 Z1006 28),(R u28 Z1006 28)⟩,⟨(R Z2237 u111 111),(R (R Z6492 u64 64) u88 88),(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨Z3321,(R (R Z7799 u44 44) u104 104),Z3321,Z3321⟩,(R Z4660 u56 56)⟩⟩,⟨⟨⟨(R u12 Z150 12),Z5236,(R u12 Z150 12),(R u12 Z150 12)⟩,⟨(R Z1411 u92 92),(R (R Z5824 u56 56) u103 103),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u113 Z2554 113),(R Z6849 u44 44),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3830⟩,⟨⟨Z478,Z5341,Z478,Z478⟩,⟨Z1606,Z6090,Z1606,Z1606⟩,⟨Z2787,(R Z7203 u88 88),Z2787,Z2787⟩,Z4276⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z5483 u103 103),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1967,(R Z6354 u88 88),Z1967,Z1967⟩,⟨(R u124 (R u116 Z3083 116) 124),(R (R Z7539 u44 44) u104 104),(R u124 (R u116 Z3083 116) 124),(R u124 (R u116 Z3083 116) 124)⟩,Z4516⟩,⟨⟨Z1111,Z5666,Z1111,Z1111⟩,⟨(R u109 Z2316 109),(R Z6574 u44 44),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3382,Z4732⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z5075,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z1142 u88 88),(R Z5676 u56 56),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u109 Z2325 109),Z6588,(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3451⟩,⟨⟨(R u72 Z174 72),Z5246,(R u72 Z174 72),(R u72 Z174 72)⟩,⟨(R u28 Z1418 28),(R (R Z5834 u56 56) u103 103),(R u28 Z1418 28),(R u28 Z1418 28)⟩,⟨Z2575,(R Z6864 u44 44),Z2575,Z2575⟩,Z3866⟩,⟨⟨Z503,(R Z5348 u56 56),Z503,Z503⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6102,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2817,(R Z7229 u88 88),Z2817,Z2817⟩,Z4288⟩,⟨⟨Z906,(R Z5499 u56 56),Z906,Z906⟩,⟨(R Z1973 u104 104),(R Z6374 u44 44),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u124 (R u116 Z3095 116) 124),(R (R Z7571 u44 44) u88 88),(R u124 (R u116 Z3095 116) 124),(R u124 (R u116 Z3095 116) 124)⟩,Z4530⟩⟩,⟨⟨⟨(R u65 Z32 65),Z5142,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1196 u88 88),(R Z5717 u103 103),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u47 (R u45 Z2386 45) 47),(R Z6634 u44 44),(R u47 (R u45 Z2386 45) 47),(R u47 (R u45 Z2386 45) 47)⟩,Z3506⟩,⟨⟨(R Z273 u8 8),Z5266,(R Z273 u8 8),(R Z273 u8 8)⟩,⟨(R u93 Z1492 93),Z5966,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u113 Z2617 113),(R Z6973 u88 88),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z4142⟩,⟨⟨Z554,Z5376,Z554,Z554⟩,⟨Z1756,Z6156,Z1756,Z1756⟩,⟨(R (R Z2890 u88 88) u104 104),(R (R Z7277 u44 44) u64 64),(R (R Z2890 u88 88) u104 104),(R (R Z2890 u88 88) u104 104)⟩,(R Z4338 u103 103)⟩,⟨⟨Z941,(R Z5555 u56 56),Z941,Z941⟩,⟨(R u109 Z2116 109),(R Z6420 u104 104),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z3242,(R (R Z7653 u44 44) u88 88),Z3242,Z3242⟩,Z4584⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5194,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u93 Z1299 93),(R Z5743 u56 56),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u49 Z2495 49),Z6704,(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3635⟩,⟨⟨(R Z325 u8 8),Z5293,(R Z325 u8 8),(R Z325 u8 8)⟩,⟨(R u93 Z1527 93),Z6012,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2708 113),(R Z7045 u104 104),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z4188⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z5411,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R Z1817 u103 103),Z6214,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u124 Z2986 124),(R Z7369 u64 64),(R u124 Z2986 124),(R u124 Z2986 124)⟩,(R Z4406 u56 56)⟩,⟨⟨Z988,Z5602,Z988,Z988⟩,⟨Z2185,(R (R Z6464 u88 88) u104 104),Z2185,Z2185⟩,⟨(R u124 Z3303 124),(R Z7751 u44 44),(R u124 Z3303 124),(R u124 Z3303 124)⟩,(R Z4631 u103 103)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z5217,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1360,(R Z5785 u56 56),Z1360,Z1360⟩,⟨(R u113 Z2521 113),(R Z6799 u44 44),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3764⟩,⟨⟨(R u65 Z441 65),Z5322,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u29 Z1568 29),(R Z6056 u88 88),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨Z2775,(R Z7144 u64 64),Z2775,Z2775⟩,Z4246⟩,⟨⟨(R u80 (R u72 Z812 72) 80),Z5459,(R u80 (R u72 Z812 72) 80),(R u80 (R u72 Z812 72) 80)⟩,⟨(R u109 Z1906 109),Z6260,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u124 Z3033 124),(R Z7509 u88 88),(R u124 Z3033 124),(R u124 Z3033 124)⟩,(R Z4483 u103 103)⟩,⟨⟨(R (R Z1036 u88 88) u92 92),(R Z5643 u56 56),(R (R Z1036 u88 88) u92 92),(R (R Z1036 u88 88) u92 92)⟩,⟨(R u124 Z2271 124),(R Z6542 u44 44),(R u124 Z2271 124),(R u124 Z2271 124)⟩,⟨Z3339,(R (R Z7826 u44 44) u64 64),Z3339,Z3339⟩,(R Z4695 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z5081,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1147 u88 88),Z5687,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u109 Z2357 109),(R Z6598 u64 64),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3456⟩,⟨⟨(R Z191 u76 76),(R Z5250 u103 103),(R Z191 u76 76),(R Z191 u76 76)⟩,⟨(R u28 (R u12 Z1425 12) 28),Z5852,(R u28 (R u12 Z1425 12) 28),(R u28 (R u12 Z1425 12) 28)⟩,⟨(R u49 Z2589 49),(R Z6877 u64 64),(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3875⟩,⟨⟨(R Z508 u76 76),Z5354,(R Z508 u76 76),(R Z508 u76 76)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6120,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2828,Z7248,Z2828,Z2828⟩,(R Z4300 u56 56)⟩,⟨⟨Z921,Z5522,Z921,Z921⟩,⟨Z1983,Z6386,Z1983,Z1983⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z7590 u44 44),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩,Z4536⟩⟩,⟨⟨⟨(R u1 Z37 1),Z5152,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1202,Z5723,Z1202,Z1202⟩,⟨(R u47 (R u45 Z2396 45) 47),(R Z6644 u44 44),(R u47 (R u45 Z2396 45) 47),(R u47 (R u45 Z2396 45) 47)⟩,Z3546⟩,⟨⟨(R u72 Z286 72),(R Z5273 u56 56),(R u72 Z286 72),(R u72 Z286 72)⟩,⟨(R u93 Z1496 93),Z5980,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u124 (R u116 Z2662 116) 124),(R (R Z6981 u64 64) u88 88),(R u124 (R u116 Z2662 116) 124),(R u124 (R u116 Z2662 116) 124)⟩,Z4156⟩,⟨⟨Z558,Z5383,Z558,Z558⟩,⟨Z1761,Z6172,Z1761,Z1761⟩,⟨(R u113 Z2921 113),(R Z7308 u88 88),(R u113 Z2921 113),(R u113 Z2921 113)⟩,Z4352⟩,⟨⟨Z962,(R Z5565 u103 103),Z962,Z962⟩,⟨Z2156,Z6432,Z2156,Z2156⟩,⟨(R Z3261 u111 111),(R (R Z7662 u88 88) u104 104),(R Z3261 u111 111),(R Z3261 u111 111)⟩,(R Z4592 u103 103)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5198,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u28 Z1322 28),Z5752,(R u28 Z1322 28),(R u28 Z1322 28)⟩,⟨(R u113 Z2508 113),(R Z6741 u44 44),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3644⟩,⟨⟨Z340,(R Z5303 u56 56),Z340,Z340⟩,⟨(R u93 Z1531 93),Z6024,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨Z2734,Z7085,Z2734,Z2734⟩,Z4210⟩,⟨⟨(R (R (R Z693 u13 13) u16 16) u46 46),Z5421,(R (R (R Z693 u13 13) u16 16) u46 46),(R (R (R Z693 u13 13) u16 16) u46 46)⟩,⟨Z1825,Z6222,Z1825,Z1825⟩,⟨Z2991,(R Z7489 u88 88),Z2991,Z2991⟩,Z4430⟩,⟨⟨Z992,(R Z5609 u103 103),Z992,Z992⟩,⟨Z2189,(R Z6476 u88 88),Z2189,Z2189⟩,⟨(R u124 Z3308 124),(R (R Z7769 u44 44) u104 104),(R u124 Z3308 124),(R u124 Z3308 124)⟩,(R Z4644 u103 103)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z5223,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1380,Z5796,Z1380,Z1380⟩,⟨(R u49 Z2531 49),Z6813,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3816⟩,⟨⟨Z459,Z5331,Z459,Z459⟩,⟨(R u93 Z1583 93),(R Z6070 u104 104),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨Z2780,(R Z7169 u64 64),Z2780,Z2780⟩,Z4252⟩,⟨⟨(R u80 (R Z826 u76 76) 80),Z5466,(R u80 (R Z826 u76 76) 80),(R u80 (R Z826 u76 76) 80)⟩,⟨Z1937,(R Z6268 u44 44),Z1937,Z1937⟩,⟨Z3038,(R Z7524 u44 44),Z3038,Z3038⟩,(R Z4498 u56 56)⟩,⟨⟨(R u93 Z1077 93),Z5653,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z2279,Z6554,Z2279,Z2279⟩,⟨Z3357,(R Z7848 u64 64),Z3357,Z3357⟩,Z4706⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z5093,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1154,Z5701,Z1154,Z1154⟩,⟨(R u109 Z2361 109),(R Z6610 u104 104),(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3491⟩,⟨⟨Z247,Z5256,Z247,Z247⟩,⟨(R u93 Z1484 93),(R Z5864 u56 56),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u116 (R u113 Z2603 113) 116),Z6918,(R u116 (R u113 Z2603 113) 116),(R u116 (R u113 Z2603 113) 116)⟩,Z3881⟩,⟨⟨(R u12 Z513 12),Z5364,(R u12 Z513 12),(R u12 Z513 12)⟩,⟨Z1734,Z6132,Z1734,Z1734⟩,⟨(R Z2836 u103 103),(R Z7256 u64 64),(R Z2836 u103 103),(R Z2836 u103 103)⟩,Z4316⟩,⟨⟨Z927,(R Z5528 u56 56),Z927,Z927⟩,⟨Z2031,(R Z6400 u64 64),Z2031,Z2031⟩,⟨(R (R (R Z3181 u46 46) u61 61) u64 64),(R (R Z7605 u44 44) u104 104),(R (R (R Z3181 u46 46) u61 61) u64 64),(R (R (R Z3181 u46 46) u61 61) u64 64)⟩,Z4546⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z5171 u103 103),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z1224 u8 8) u56 56),(R Z5731 u103 103),(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨(R (R (R (R Z2461 u16 16) u44 44) u46 46) u64 64),Z6678,(R (R (R (R Z2461 u16 16) u44 44) u46 46) u64 64),(R (R (R (R Z2461 u16 16) u44 44) u46 46) u64 64)⟩,Z3589⟩,⟨⟨Z292,Z5280,Z292,Z292⟩,⟨(R u29 Z1502 29),Z5992,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u124 (R u116 Z2668 116) 124),(R Z7002 u44 44),(R u124 (R u116 Z2668 116) 124),(R u124 (R u116 Z2668 116) 124)⟩,Z4170⟩,⟨⟨(R Z562 u76 76),(R Z5391 u103 103),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1770,Z6184,Z1770,Z1770⟩,⟨(R Z2970 u60 60),(R Z7319 u64 64),(R Z2970 u60 60),(R Z2970 u60 60)⟩,Z4374⟩,⟨⟨Z970,Z5580,Z970,Z970⟩,⟨Z2170,Z6444,Z2170,Z2170⟩,⟨Z3294,(R (R (R Z7672 u44 44) u64 64) u88 88),Z3294,Z3294⟩,(R Z4608 u56 56)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z5203,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1350,(R Z5763 u103 103),Z1350,Z1350⟩,⟨(R u113 Z2512 113),(R Z6757 u44 44),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3675⟩,⟨⟨(R u80 (R u72 Z381 72) 80),Z5312,(R u80 (R u72 Z381 72) 80),(R u80 (R u72 Z381 72) 80)⟩,⟨(R u93 Z1535 93),Z6034,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨Z2762,(R Z7094 u64 64),Z2762,Z2762⟩,(R Z4224 u103 103)⟩,⟨⟨Z722,Z5433,Z722,Z722⟩,⟨(R u116 Z1852 116),Z6238,(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨Z3018,Z7496,Z3018,Z3018⟩,Z4446⟩,⟨⟨(R u28 Z1000 28),(R Z5626 u103 103),(R u28 Z1000 28),(R u28 Z1000 28)⟩,⟨Z2225,(R Z6486 u88 88),Z2225,Z2225⟩,⟨Z3318,(R (R Z7781 u44 44) u64 64),Z3318,Z3318⟩,Z4654⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z5231 u56 56),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1408 u92 92),(R Z5818 u103 103),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u116 (R u113 Z2551 113) 116),(R Z6826 u88 88),(R u116 (R u113 Z2551 113) 116),(R u116 (R u113 Z2551 113) 116)⟩,Z3823⟩,⟨⟨(R u12 Z471 12),Z5338,(R u12 Z471 12),(R u12 Z471 12)⟩,⟨(R u93 Z1593 93),Z6084,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨Z2784,Z7183,Z2784,Z2784⟩,Z4262⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5479,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R (R Z1948 u37 37) u46 46),Z6288,(R (R Z1948 u37 37) u46 46),(R (R Z1948 u37 37) u46 46)⟩,⟨(R u124 Z3079 124),Z7534,(R u124 Z3079 124),(R u124 Z3079 124)⟩,Z4510⟩,⟨⟨Z1095,Z5657,Z1095,Z1095⟩,⟨(R Z2290 u76 76),(R Z6568 u64 64),(R Z2290 u76 76),(R Z2290 u76 76)⟩,Z3375,(R Z4718 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z5111 u56 56),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1170,Z5712,Z1170,Z1170⟩,⟨(R u109 Z2365 109),(R Z6618 u104 104),(R u109 Z2365 109),(R u109 Z2365 109)⟩,Z3498⟩,⟨⟨Z267,Z5261,Z267,Z267⟩,⟨(R u93 Z1488 93),Z5956,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u113 Z2613 113),(R Z6952 u44 44),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z4126⟩,⟨⟨(R u12 Z522 12),Z5372,(R u12 Z522 12),(R u12 Z522 12)⟩,⟨Z1749,(R Z6140 u104 104),Z1749,Z1749⟩,⟨(R u116 Z2867 116),(R Z7267 u104 104),(R u116 Z2867 116),(R u116 Z2867 116)⟩,Z4326⟩,⟨⟨Z932,Z5542,Z932,Z932⟩,⟨(R (R Z2053 u8 8) u56 56),Z6412,(R (R Z2053 u8 8) u56 56),(R (R Z2053 u8 8) u56 56)⟩,⟨Z3206,(R (R Z7644 u88 88) u104 104),Z3206,Z3206⟩,Z4566⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z5183 u56 56),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u93 Z1286 93),Z5736,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R (R Z2482 u104 104) u111 111),(R Z6688 u64 64),(R (R Z2482 u104 104) u111 111),(R (R Z2482 u104 104) u111 111)⟩,Z3619⟩,⟨⟨(R Z321 u8 8),(R Z5286 u103 103),(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R u29 Z1507 29),(R Z6000 u104 104),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u116 Z2673 116),(R Z7011 u104 104),(R u116 Z2673 116),(R u116 Z2673 116)⟩,(R Z4175 u56 56)⟩,⟨⟨(R u28 (R u12 Z573 12) 28),Z5403,(R u28 (R u12 Z573 12) 28),(R u28 (R u12 Z573 12) 28)⟩,⟨(R Z1812 u103 103),(R Z6202 u104 104),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨Z2979,(R Z7341 u88 88),Z2979,Z2979⟩,Z4386⟩,⟨⟨Z982,Z5592,Z982,Z982⟩,⟨Z2180,(R Z6456 u88 88),Z2180,Z2180⟩,⟨Z3298,(R (R Z7741 u44 44) u104 104),Z3298,Z3298⟩,(R Z4624 u103 103)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z5210,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z1356 u92 92),Z5778,(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R u113 Z2516 113),(R Z6772 u44 44),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3696⟩,⟨⟨Z406,Z5317,Z406,Z406⟩,⟨(R u29 Z1555 29),Z6048,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨Z2771,(R (R Z7117 u64 64) u88 88),Z2771,Z2771⟩,Z4235⟩,⟨⟨(R u80 (R u72 Z805 72) 80),(R Z5439 u56 56),(R u80 (R u72 Z805 72) 80),(R u80 (R u72 Z805 72) 80)⟩,⟨(R u116 Z1860 116),(R Z6248 u88 88),(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u124 Z3029 124),(R Z7502 u88 88),(R u124 Z3029 124),(R u124 Z3029 124)⟩,Z4462⟩,⟨⟨Z1018,Z5633,Z1018,Z1018⟩,⟨(R Z2238 u111 111),Z6534,(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨Z3323,(R (R Z7800 u44 44) u104 104),Z3323,Z3323⟩,Z4675⟩⟩,⟨⟨⟨(R u12 Z156 12),Z5237,(R u12 Z156 12),(R u12 Z156 12)⟩,⟨Z1412,(R Z5827 u103 103),Z1412,Z1412⟩,⟨(R u113 Z2555 113),(R Z6855 u64 64),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3847⟩,⟨⟨Z491,Z5342,Z491,Z491⟩,⟨(R (R Z1630 u16 16) u64 64),Z6092,(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨Z2805,Z7206,Z2805,Z2805⟩,Z4278⟩,⟨⟨Z883,(R (R Z5484 u56 56) u103 103),Z883,Z883⟩,⟨Z1968,(R Z6356 u88 88),Z1968,Z1968⟩,⟨(R u124 (R u116 Z3086 116) 124),(R (R Z7545 u64 64) u104 104),(R u124 (R u116 Z3086 116) 124),(R u124 (R u116 Z3086 116) 124)⟩,Z4518⟩,⟨⟨Z1114,Z5667,Z1114,Z1114⟩,⟨(R u109 Z2317 109),(R Z6576 u44 44),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3384,Z5062⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z5076,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z1143 u88 88),(R Z5682 u103 103),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u109 Z2326 109),Z6590,(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3452⟩,⟨⟨(R u72 Z179 72),Z5247,(R u72 Z179 72),(R u72 Z179 72)⟩,⟨(R u28 (R u12 Z1419 12) 28),Z5841,(R u28 (R u12 Z1419 12) 28),(R u28 (R u12 Z1419 12) 28)⟩,⟨(R u49 Z2586 49),(R Z6865 u44 44),(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3868⟩,⟨⟨Z505,Z5351,Z505,Z505⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6108,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2818,(R (R Z7231 u44 44) u88 88),Z2818,Z2818⟩,Z4294⟩,⟨⟨Z907,Z5501,Z907,Z907⟩,⟨(R Z1974 u104 104),(R Z6376 u44 44),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u124 (R Z3101 u92 92) 124),(R Z7575 u88 88),(R u124 (R Z3101 u92 92) 124),(R u124 (R Z3101 u92 92) 124)⟩,Z4531⟩⟩,⟨⟨⟨(R u65 Z34 65),Z5143,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1197 u88 88),Z5719,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u47 (R u45 Z2393 45) 47),(R Z6636 u44 44),(R u47 (R u45 Z2393 45) 47),(R u47 (R u45 Z2393 45) 47)⟩,Z3531⟩,⟨⟨(R u72 Z276 72),Z5267,(R u72 Z276 72),(R u72 Z276 72)⟩,⟨(R u93 Z1493 93),Z5974,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u124 (R u116 Z2659 116) 124),(R (R Z6974 u88 88) u104 104),(R u124 (R u116 Z2659 116) 124),(R u124 (R u116 Z2659 116) 124)⟩,Z4143⟩,⟨⟨Z555,Z5377,Z555,Z555⟩,⟨Z1757,Z6164,Z1757,Z1757⟩,⟨Z2893,Z7284,Z2893,Z2893⟩,(R Z4340 u103 103)⟩,⟨⟨Z957,(R Z5560 u103 103),Z957,Z957⟩,⟨(R u109 Z2121 109),(R Z6422 u44 44),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R Z3258 u111 111),(R Z7655 u88 88),(R Z3258 u111 111),(R Z3258 u111 111)⟩,Z4586⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5195,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1307,Z5745,Z1307,Z1307⟩,⟨(R u49 Z2505 49),(R Z6708 u64 64),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3639⟩,⟨⟨(R u72 Z329 72),Z5297,(R u72 Z329 72),(R u72 Z329 72)⟩,⟨(R u93 Z1528 93),Z6014,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2714 113),Z7054,(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z4190⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z5413 u56 56),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1818,Z6216,Z1818,Z1818⟩,⟨(R u124 Z2987 124),(R (R Z7370 u44 44) u104 104),(R u124 Z2987 124),(R u124 Z2987 124)⟩,Z4414⟩,⟨⟨Z989,Z5603,Z989,Z989⟩,⟨Z2186,(R (R Z6466 u44 44) u88 88),Z2186,Z2186⟩,⟨Z3304,(R Z7752 u44 44),Z3304,Z3304⟩,(R (R Z4634 u56 56) u103 103)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z5218 u56 56),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u28 Z1368 28),(R Z5791 u103 103),(R u28 Z1368 28),(R u28 Z1368 28)⟩,⟨(R u49 Z2528 49),Z6801,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3765⟩,⟨⟨(R u65 Z446 65),(R Z5323 u56 56),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u93 Z1580 93),Z6062,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2776,(R (R Z7145 u44 44) u104 104),Z2776,Z2776⟩,Z4248⟩,⟨⟨(R u80 (R u72 Z817 72) 80),Z5462,(R u80 (R u72 Z817 72) 80),(R u80 (R u72 Z817 72) 80)⟩,⟨(R u109 Z1917 109),(R Z6262 u104 104),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u124 Z3034 124),(R Z7510 u88 88),(R u124 Z3034 124),(R u124 Z3034 124)⟩,Z4487⟩,⟨⟨(R u29 Z1044 29),Z5645,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z2273,(R Z6544 u44 44),Z2273,Z2273⟩,⟨Z3351,(R (R Z7829 u44 44) u64 64),Z3351,Z3351⟩,(R Z4696 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5083,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1148,Z5693,Z1148,Z1148⟩,⟨(R u109 Z2358 109),(R Z6600 u64 64),(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3458⟩,⟨⟨(R u1 Z195 1),Z5251,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u28 (R u12 Z1427 12) 28),(R Z5853 u56 56),(R u28 (R u12 Z1427 12) 28),(R u28 (R u12 Z1427 12) 28)⟩,⟨(R u49 Z2590 49),Z6901,(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3876⟩,⟨⟨(R Z509 u76 76),Z5357,(R Z509 u76 76),(R Z509 u76 76)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6122 u88 88),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2831,(R Z7249 u104 104),Z2831,Z2831⟩,Z4306⟩,⟨⟨Z923,(R Z5524 u103 103),Z923,Z923⟩,⟨Z1984,Z6392,Z1984,Z1984⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7596 u64 64),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩,(R Z4538 u56 56)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z5160,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1203,(R Z5727 u103 103),Z1203,Z1203⟩,⟨(R u47 (R u45 Z2397 45) 47),(R (R Z6650 u44 44) u64 64),(R u47 (R u45 Z2397 45) 47),(R u47 (R u45 Z2397 45) 47)⟩,Z3547⟩,⟨⟨(R u72 Z287 72),Z5276,(R u72 Z287 72),(R u72 Z287 72)⟩,⟨(R u93 Z1497 93),(R Z5982 u88 88),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u124 (R u116 Z2663 116) 124),(R Z6994 u44 44),(R u124 (R u116 Z2663 116) 124),(R u124 (R u116 Z2663 116) 124)⟩,(R Z4159 u103 103)⟩,⟨⟨(R Z559 u76 76),Z5385,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨Z1762,Z6178,Z1762,Z1762⟩,⟨Z2942,Z7310,Z2942,Z2942⟩,(R Z4354 u56 56)⟩,⟨⟨Z967,(R Z5573 u56 56),Z967,Z967⟩,⟨(R (R (R Z2158 u41 41) u44 44) u46 46),Z6434,(R (R (R Z2158 u41 41) u44 44) u46 46),(R (R (R Z2158 u41 41) u44 44) u46 46)⟩,⟨(R Z3263 u111 111),(R (R (R Z7666 u64 64) u88 88) u104 104),(R Z3263 u111 111),(R Z3263 u111 111)⟩,Z4602⟩⟩,⟨⟨⟨Z88,Z5199,Z88,Z88⟩,⟨(R u28 Z1323 28),(R Z5753 u103 103),(R u28 Z1323 28),(R u28 Z1323 28)⟩,⟨(R u113 Z2509 113),Z6754,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3645⟩,⟨⟨Z343,Z5305,Z343,Z343⟩,⟨(R u93 Z1532 93),(R Z6026 u64 64),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨Z2742,Z7086,Z2742,Z2742⟩,Z4211⟩,⟨⟨(R (R (R Z694 u13 13) u16 16) u46 46),Z5422,(R (R (R Z694 u13 13) u16 16) u46 46),(R (R (R Z694 u13 13) u16 16) u46 46)⟩,⟨Z1831,Z6224,Z1831,Z1831⟩,⟨Z2992,Z7491,Z2992,Z2992⟩,Z4436⟩,⟨⟨(R u28 Z994 28),Z5612,(R u28 Z994 28),(R u28 Z994 28)⟩,⟨Z2209,(R Z6478 u88 88),Z2209,Z2209⟩,⟨(R u124 Z3309 124),(R (R Z7775 u64 64) u104 104),(R u124 Z3309 124),(R u124 Z3309 124)⟩,(R Z4647 u103 103)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z5224,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1400,Z5806,Z1400,Z1400⟩,⟨(R u49 Z2532 49),Z6815,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3817⟩,⟨⟨(R u12 Z460 12),(R Z5332 u103 103),(R u12 Z460 12),(R u12 Z460 12)⟩,⟨(R u93 Z1590 93),(R Z6072 u104 104),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2781,Z7178,Z2781,Z2781⟩,Z4254⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5473 u103 103),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1940,Z6274,Z1940,Z1940⟩,⟨Z3042,Z7529,Z3042,Z3042⟩,(R Z4499 u56 56)⟩,⟨⟨(R u93 Z1082 93),Z5654,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u124 Z2280 124),Z6556,(R u124 Z2280 124),(R u124 Z2280 124)⟩,Z3359,Z4707⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z5098 u56 56),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1155,Z5708,Z1155,Z1155⟩,⟨(R u109 Z2362 109),(R Z6612 u104 104),(R u109 Z2362 109),(R u109 Z2362 109)⟩,Z3493⟩,⟨⟨Z255,Z5258,Z255,Z255⟩,⟨(R u93 Z1485 93),(R Z5865 u56 56),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u116 (R u113 Z2604 113) 116),Z6946,(R u116 (R u113 Z2604 113) 116),(R u116 (R u113 Z2604 113) 116)⟩,Z4122⟩,⟨⟨(R u12 Z515 12),Z5367,(R u12 Z515 12),(R u12 Z515 12)⟩,⟨Z1735,Z6134,Z1735,Z1735⟩,⟨(R Z2837 u103 103),(R Z7257 u104 104),(R Z2837 u103 103),(R Z2837 u103 103)⟩,Z4318⟩,⟨⟨Z929,(R Z5534 u103 103),Z929,Z929⟩,⟨Z2032,(R Z6402 u88 88),Z2032,Z2032⟩,⟨(R (R (R Z3182 u46 46) u61 61) u64 64),(R Z7614 u44 44),(R (R (R Z3182 u46 46) u61 61) u64 64),(R (R (R Z3182 u46 46) u61 61) u64 64)⟩,Z4550⟩⟩,⟨⟨⟨(R u1 Z42 1),Z5172,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z1227 u8 8) u56 56),Z5732,(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨(R u80 Z2474 80),Z6680,(R u80 Z2474 80),(R u80 Z2474 80)⟩,Z3613⟩,⟨⟨Z298,(R Z5281 u56 56),Z298,Z298⟩,⟨(R u29 Z1503 29),Z5994,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u124 (R u116 Z2669 116) 124),Z7004,(R u124 (R u116 Z2669 116) 124),(R u124 (R u116 Z2669 116) 124)⟩,Z4171⟩,⟨⟨(R Z563 u76 76),(R Z5392 u103 103),(R Z563 u76 76),(R Z563 u76 76)⟩,⟨Z1788,(R Z6186 u88 88),Z1788,Z1788⟩,⟨(R u124 Z2973 124),(R Z7320 u88 88),(R u124 Z2973 124),(R u124 Z2973 124)⟩,Z4378⟩,⟨⟨Z972,Z5587,Z972,Z972⟩,⟨Z2171,(R Z6446 u64 64),Z2171,Z2171⟩,⟨(R u124 Z3295 124),(R (R Z7684 u64 64) u88 88),(R u124 Z3295 124),(R u124 Z3295 124)⟩,Z4614⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z5204 u56 56),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1353,(R (R Z5764 u56 56) u103 103),Z1353,Z1353⟩,⟨(R u113 Z2513 113),Z6759,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3689⟩,⟨⟨(R u80 (R u72 Z384 72) 80),Z5313,(R u80 (R u72 Z384 72) 80),(R u80 (R u72 Z384 72) 80)⟩,⟨(R u93 Z1536 93),Z6036,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨Z2763,(R Z7100 u44 44),Z2763,Z2763⟩,Z4227⟩,⟨⟨Z724,Z5434,Z724,Z724⟩,⟨(R u116 Z1854 116),Z6242,(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R Z3023 u60 60),Z7497,(R Z3023 u60 60),(R Z3023 u60 60)⟩,Z4450⟩,⟨⟨Z1001,(R Z5627 u103 103),Z1001,Z1001⟩,⟨Z2235,(R Z6488 u88 88),Z2235,Z2235⟩,⟨Z3319,(R Z7795 u64 64),Z3319,Z3319⟩,Z4656⟩⟩,⟨⟨⟨Z139,Z5234,Z139,Z139⟩,⟨(R Z1409 u92 92),(R (R Z5819 u56 56) u103 103),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u116 (R u113 Z2552 113) 116),(R Z6841 u44 44),(R u116 (R u113 Z2552 113) 116),(R u116 (R u113 Z2552 113) 116)⟩,Z3824⟩,⟨⟨(R u12 Z472 12),Z5339,(R u12 Z472 12),(R u12 Z472 12)⟩,⟨(R u93 Z1594 93),Z6086,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨Z2785,(R Z7187 u64 64),Z2785,Z2785⟩,Z4266⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5480,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1956,(R Z6292 u64 64),Z1956,Z1956⟩,⟨(R u124 (R u116 Z3080 116) 124),Z7535,(R u124 (R u116 Z3080 116) 124),(R u124 (R u116 Z3080 116) 124)⟩,Z4512⟩,⟨⟨Z1107,Z5658,Z1107,Z1107⟩,⟨(R u109 Z2314 109),(R Z6570 u104 104),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3378,(R Z4720 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z5122,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1187,(R Z5713 u56 56),Z1187,Z1187⟩,⟨(R u47 (R u45 Z2383 45) 47),(R Z6620 u104 104),(R u47 (R u45 Z2383 45) 47),(R u47 (R u45 Z2383 45) 47)⟩,Z3500⟩,⟨⟨(R Z268 u8 8),Z5262,(R Z268 u8 8),(R Z268 u8 8)⟩,⟨(R u93 Z1489 93),Z5958,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u113 Z2614 113),Z6956,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z4130⟩,⟨⟨Z531,Z5373,Z531,Z531⟩,⟨Z1751,(R Z6142 u44 44),Z1751,Z1751⟩,⟨Z2868,(R Z7268 u104 104),Z2868,Z2868⟩,Z4330⟩,⟨⟨Z933,(R Z5543 u103 103),Z933,Z933⟩,⟨(R (R Z2054 u8 8) u56 56),Z6414,(R (R Z2054 u8 8) u56 56),(R (R Z2054 u8 8) u56 56)⟩,⟨Z3207,(R (R Z7645 u44 44) u88 88),Z3207,Z3207⟩,Z4568⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5186,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u93 Z1287 93),Z5738,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u49 Z2490 49),Z6690,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3620⟩,⟨⟨(R Z322 u8 8),(R (R Z5288 u56 56) u103 103),(R Z322 u8 8),(R Z322 u8 8)⟩,⟨(R u29 Z1508 29),(R Z6002 u44 44),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u124 (R u116 Z2674 116) 124),(R Z7017 u44 44),(R u124 (R u116 Z2674 116) 124),(R u124 (R u116 Z2674 116) 124)⟩,(R Z4176 u56 56)⟩,⟨⟨(R u28 (R u12 Z579 12) 28),Z5407,(R u28 (R u12 Z579 12) 28),(R u28 (R u12 Z579 12) 28)⟩,⟨(R Z1813 u103 103),(R Z6204 u104 104),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u124 Z2983 124),(R Z7355 u44 44),(R u124 Z2983 124),(R u124 Z2983 124)⟩,Z4388⟩,⟨⟨Z983,Z5593,Z983,Z983⟩,⟨Z2182,(R Z6458 u88 88),Z2182,Z2182⟩,⟨Z3299,(R (R Z7747 u64 64) u104 104),Z3299,Z3299⟩,(R Z4627 u103 103)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z5211,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R Z1357 u92 92),(R Z5779 u56 56),(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R u113 Z2517 113),Z6774,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3710⟩,⟨⟨(R u1 Z408 1),Z5318,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u29 Z1556 29),Z6050,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨Z2772,(R Z7130 u44 44),Z2772,Z2772⟩,(R Z4238 u56 56)⟩,⟨⟨(R u80 Z806 80),Z5442,(R u80 Z806 80),(R u80 Z806 80)⟩,⟨(R u116 Z1864 116),Z6254,(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨(R u124 Z3030 124),(R Z7503 u88 88),(R u124 Z3030 124),(R u124 Z3030 124)⟩,Z4466⟩,⟨⟨(R u116 Z1019 116),Z5638,(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨(R Z2241 u111 111),Z6536,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨Z3325,(R (R Z7801 u44 44) u104 104),Z3325,Z3325⟩,(R Z4680 u56 56)⟩⟩,⟨⟨⟨(R u12 Z161 12),(R Z5239 u103 103),(R u12 Z161 12),(R u12 Z161 12)⟩,⟨(R u28 Z1414 28),(R (R Z5828 u56 56) u103 103),(R u28 Z1414 28),(R u28 Z1414 28)⟩,⟨(R u113 Z2556 113),(R (R Z6856 u44 44) u104 104),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3854⟩,⟨⟨Z492,Z5343,Z492,Z492⟩,⟨(R u80 Z1642 80),Z6094,(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨Z2807,(R Z7208 u44 44),Z2807,Z2807⟩,Z4280⟩,⟨⟨Z894,(R Z5487 u103 103),Z894,Z894⟩,⟨Z1969,Z6362,Z1969,Z1969⟩,⟨(R u124 (R u116 Z3089 116) 124),(R Z7547 u44 44),(R u124 (R u116 Z3089 116) 124),(R u124 (R u116 Z3089 116) 124)⟩,(R Z4522 u103 103)⟩,⟨⟨Z1119,(R Z5668 u56 56),Z1119,Z1119⟩,⟨(R u109 Z2322 109),Z6582,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3385,(R Z5065 u103 103)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z5077,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R Z1144 u88 88),(R (R Z5683 u56 56) u103 103),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R (R u109 Z2328 109) u111 111),Z6594,(R (R u109 Z2328 109) u111 111),(R (R u109 Z2328 109) u111 111)⟩,Z3454⟩,⟨⟨(R u72 Z180 72),Z5248,(R u72 Z180 72),(R u72 Z180 72)⟩,⟨(R u28 (R u12 Z1421 12) 28),Z5845,(R u28 (R u12 Z1421 12) 28),(R u28 (R u12 Z1421 12) 28)⟩,⟨(R u49 Z2587 49),(R Z6866 u44 44),(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3873⟩,⟨⟨(R Z506 u76 76),Z5352,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6114,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2820,(R Z7235 u88 88),Z2820,Z2820⟩,Z4296⟩,⟨⟨Z908,Z5502,Z908,Z908⟩,⟨Z1975,Z6382,Z1975,Z1975⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z7576 u88 88),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩,Z4534⟩⟩,⟨⟨⟨Z35,(R Z5144 u56 56),Z35,Z35⟩,⟨(R Z1198 u88 88),Z5720,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u47 (R u45 Z2394 45) 47),(R Z6638 u44 44),(R u47 (R u45 Z2394 45) 47),(R u47 (R u45 Z2394 45) 47)⟩,Z3536⟩,⟨⟨(R u72 Z277 72),(R Z5269 u103 103),(R u72 Z277 72),(R u72 Z277 72)⟩,⟨(R u93 Z1494 93),Z5976,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u116 Z2660 116),(R (R Z6975 u44 44) u88 88),(R u116 Z2660 116),(R u116 Z2660 116)⟩,Z4146⟩,⟨⟨Z556,(R Z5378 u56 56),Z556,Z556⟩,⟨Z1759,(R Z6168 u64 64),Z1759,Z1759⟩,⟨(R u49 Z2895 49),(R Z7289 u64 64),(R u49 Z2895 49),(R u49 Z2895 49)⟩,Z4342⟩,⟨⟨Z959,(R Z5561 u103 103),Z959,Z959⟩,⟨(R u109 Z2128 109),(R Z6424 u44 44),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z3259,(R (R Z7659 u64 64) u88 88),Z3259,Z3259⟩,Z4588⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5196,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u28 Z1310 28),Z5746,(R u28 Z1310 28),(R u28 Z1310 28)⟩,⟨(R u113 Z2506 113),(R Z6712 u64 64),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3641⟩,⟨⟨(R u72 Z332 72),Z5298,(R u72 Z332 72),(R u72 Z332 72)⟩,⟨(R u93 Z1529 93),Z6016,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u113 Z2720 113),Z7082,(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z4202⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z5414 u56 56),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1819,Z6218,Z1819,Z1819⟩,⟨(R u124 Z2988 124),(R (R Z7376 u64 64) u104 104),(R u124 Z2988 124),(R u124 Z2988 124)⟩,Z4422⟩,⟨⟨Z990,(R Z5604 u56 56),Z990,Z990⟩,⟨Z2187,(R (R Z6468 u44 44) u88 88),Z2187,Z2187⟩,⟨Z3305,(R (R Z7753 u44 44) u64 64),Z3305,Z3305⟩,(R (R Z4636 u56 56) u103 103)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z5221,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u28 Z1369 28),(R (R Z5792 u56 56) u103 103),(R u28 Z1369 28),(R u28 Z1369 28)⟩,⟨(R u49 Z2529 49),Z6803,(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3811⟩,⟨⟨(R u65 Z447 65),Z5328,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u93 Z1581 93),Z6064,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2777,(R Z7154 u44 44),Z2777,Z2777⟩,Z4250⟩,⟨⟨(R u80 (R u72 Z818 72) 80),Z5464,(R u80 (R u72 Z818 72) 80),(R u80 (R u72 Z818 72) 80)⟩,⟨Z1924,(R Z6264 u104 104),Z1924,Z1924⟩,⟨(R u124 Z3035 124),(R (R Z7511 u64 64) u88 88),(R u124 Z3035 124),(R u124 Z3035 124)⟩,Z4490⟩,⟨⟨(R u93 Z1070 93),Z5646,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u124 Z2274 124),Z6550,(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨Z3352,(R (R Z7831 u44 44) u64 64),Z3352,Z3352⟩,Z4702⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5089,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1149,(R Z5698 u56 56),Z1149,Z1149⟩,⟨(R u109 Z2359 109),(R (R Z6602 u44 44) u104 104),(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3488⟩,⟨⟨(R u65 Z221 65),Z5253,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u28 (R u12 Z1430 12) 28),Z5856,(R u28 (R u12 Z1430 12) 28),(R u28 (R u12 Z1430 12) 28)⟩,⟨(R u49 Z2591 49),Z6907,(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3878⟩,⟨⟨(R Z511 u76 76),Z5358,(R Z511 u76 76),(R Z511 u76 76)⟩,⟨Z1712,(R Z6124 u88 88),Z1712,Z1712⟩,⟨(R Z2834 u103 103),(R Z7250 u44 44),(R Z2834 u103 103),(R Z2834 u103 103)⟩,Z4312⟩,⟨⟨Z924,Z5526,Z924,Z924⟩,⟨Z1987,Z6396,Z1987,Z1987⟩,⟨Z3158,(R Z7598 u44 44),Z3158,Z3158⟩,(R Z4539 u56 56)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5167 u103 103),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1206,(R (R Z5728 u56 56) u103 103),Z1206,Z1206⟩,⟨(R u47 (R u45 Z2398 45) 47),(R (R Z6652 u44 44) u64 64),(R u47 (R u45 Z2398 45) 47),(R u47 (R u45 Z2398 45) 47)⟩,Z3550⟩,⟨⟨(R u72 Z288 72),(R Z5277 u103 103),(R u72 Z288 72),(R u72 Z288 72)⟩,⟨(R u93 Z1499 93),(R Z5984 u88 88),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u124 (R u116 Z2665 116) 124),(R Z7000 u64 64),(R u124 (R u116 Z2665 116) 124),(R u124 (R u116 Z2665 116) 124)⟩,(R Z4160 u103 103)⟩,⟨⟨(R Z560 u76 76),(R Z5386 u56 56),(R Z560 u76 76),(R Z560 u76 76)⟩,⟨Z1763,Z6180,Z1763,Z1763⟩,⟨Z2946,Z7311,Z2946,Z2946⟩,Z4362⟩,⟨⟨Z968,(R Z5577 u56 56),Z968,Z968⟩,⟨(R (R (R Z2159 u41 41) u44 44) u46 46),Z6436,(R (R (R Z2159 u41 41) u44 44) u46 46),(R (R (R Z2159 u41 41) u44 44) u46 46)⟩,⟨(R u124 Z3291 124),(R (R Z7668 u44 44) u88 88),(R u124 Z3291 124),(R u124 Z3291 124)⟩,Z4604⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z5200 u103 103),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1327,(R Z5757 u56 56),Z1327,Z1327⟩,⟨(R u113 Z2510 113),Z6755,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3649⟩,⟨⟨(R Z352 u103 103),Z5306,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R u93 Z1533 93),(R Z6028 u64 64),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨Z2754,(R Z7088 u44 44),Z2754,Z2754⟩,Z4216⟩,⟨⟨(R (R (R Z695 u13 13) u16 16) u46 46),(R Z5423 u103 103),(R (R (R Z695 u13 13) u16 16) u46 46),(R (R (R Z695 u13 13) u16 16) u46 46)⟩,⟨(R u116 Z1847 116),(R Z6230 u64 64),(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨Z2997,Z7492,Z2997,Z2997⟩,(R Z4438 u103 103)⟩,⟨⟨Z995,Z5620,Z995,Z995⟩,⟨Z2223,(R Z6480 u88 88),Z2223,Z2223⟩,⟨Z3314,(R Z7777 u44 44),Z3314,Z3314⟩,(R Z4648 u103 103)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z5227 u103 103),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1406,(R Z5807 u56 56),Z1406,Z1406⟩,⟨(R u116 (R u113 Z2549 113) 116),(R (R Z6821 u88 88) u104 104),(R u116 (R u113 Z2549 113) 116),(R u116 (R u113 Z2549 113) 116)⟩,Z3818⟩,⟨⟨Z466,Z5334,Z466,Z466⟩,⟨(R u93 Z1591 93),(R Z6074 u44 44),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨Z2782,(R Z7180 u104 104),Z2782,Z2782⟩,Z4256⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5474,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1943,Z6278,Z1943,Z1943⟩,⟨Z3044,(R Z7530 u64 64),Z3044,Z3044⟩,(R Z4500 u56 56)⟩,⟨⟨(R u93 Z1083 93),(R Z5655 u103 103),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u124 Z2282 124),Z6562,(R u124 Z2282 124),(R u124 Z2282 124)⟩,Z3372,(R Z4714 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z5100,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1158,(R Z5709 u103 103),Z1158,Z1158⟩,⟨(R u109 Z2363 109),(R Z6614 u104 104),(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3495⟩,⟨⟨Z256,Z5259,Z256,Z256⟩,⟨(R u93 Z1486 93),Z5868,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u116 (R u113 Z2605 113) 116),(R Z6947 u88 88),(R u116 (R u113 Z2605 113) 116),(R u116 (R u113 Z2605 113) 116)⟩,Z4123⟩,⟨⟨(R u12 Z518 12),Z5368,(R u12 Z518 12),(R u12 Z518 12)⟩,⟨Z1736,Z6136,Z1736,Z1736⟩,⟨(R Z2838 u103 103),(R Z7258 u44 44),(R Z2838 u103 103),(R Z2838 u103 103)⟩,Z4319⟩,⟨⟨Z930,Z5536,Z930,Z930⟩,⟨Z2035,(R Z6404 u88 88),Z2035,Z2035⟩,⟨Z3195,(R (R Z7617 u44 44) u64 64),Z3195,Z3195⟩,Z4556⟩⟩,⟨⟨⟨(R u1 Z45 1),Z5173,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1278,Z5733,Z1278,Z1278⟩,⟨(R u80 Z2477 80),Z6682,(R u80 Z2477 80),(R u80 Z2477 80)⟩,Z3614⟩,⟨⟨Z300,Z5284,Z300,Z300⟩,⟨(R u29 Z1504 29),Z5996,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u124 (R u116 Z2671 116) 124),(R Z7008 u64 64),(R u124 (R u116 Z2671 116) 124),(R u124 (R u116 Z2671 116) 124)⟩,Z4172⟩,⟨⟨(R u12 Z567 12),(R (R Z5393 u56 56) u103 103),(R u12 Z567 12),(R u12 Z567 12)⟩,⟨Z1789,Z6194,Z1789,Z1789⟩,⟨(R u124 Z2975 124),(R (R Z7336 u44 44) u88 88),(R u124 Z2975 124),(R u124 Z2975 124)⟩,Z4382⟩,⟨⟨Z979,Z5588,Z979,Z979⟩,⟨Z2176,(R Z6448 u64 64),Z2176,Z2176⟩,⟨(R u124 Z3296 124),(R Z7734 u44 44),(R u124 Z3296 124),(R u124 Z3296 124)⟩,Z4616⟩⟩,⟨⟨⟨(R u1 Z99 1),Z5207,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R Z1354 u92 92),(R Z5767 u103 103),(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R u113 Z2514 113),(R Z6763 u64 64),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3690⟩,⟨⟨(R u80 (R u72 Z390 72) 80),Z5314,(R u80 (R u72 Z390 72) 80),(R u80 (R u72 Z390 72) 80)⟩,⟨Z1552,Z6038,Z1552,Z1552⟩,⟨Z2768,(R Z7106 u64 64),Z2768,Z2768⟩,Z4231⟩,⟨⟨(R u80 Z755 80),Z5436,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u116 Z1858 116),Z6244,(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨(R u124 Z3026 124),Z7498,(R u124 Z3026 124),(R u124 Z3026 124)⟩,Z4452⟩,⟨⟨(R u28 Z1003 28),(R (R Z5628 u56 56) u103 103),(R u28 Z1003 28),(R u28 Z1003 28)⟩,⟨(R Z2236 u111 111),(R (R Z6490 u64 64) u88 88),(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨Z3320,(R (R Z7798 u44 44) u104 104),Z3320,Z3320⟩,(R Z4659 u56 56)⟩⟩,⟨⟨⟨Z141,Z5235,Z141,Z141⟩,⟨(R Z1410 u92 92),(R Z5822 u103 103),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u113 Z2553 113),(R Z6847 u64 64),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3825⟩,⟨⟨(R u12 Z475 12),Z5340,(R u12 Z475 12),(R u12 Z475 12)⟩,⟨(R u93 Z1595 93),Z6088,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨Z2786,Z7202,Z2786,Z2786⟩,Z4270⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z5482 u103 103),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1957,Z6350,Z1957,Z1957⟩,⟨(R u124 Z3081 124),(R Z7538 u64 64),(R u124 Z3081 124),(R u124 Z3081 124)⟩,Z4514⟩,⟨⟨Z1108,(R Z5664 u103 103),Z1108,Z1108⟩,⟨(R u109 Z2315 109),(R Z6572 u104 104),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3380,Z4730⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z5127,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1193,Z5715,Z1193,Z1193⟩,⟨(R u47 (R u45 Z2384 45) 47),(R (R Z6626 u64 64) u104 104),(R u47 (R u45 Z2384 45) 47),(R u47 (R u45 Z2384 45) 47)⟩,Z3501⟩,⟨⟨(R Z269 u8 8),Z5263,(R Z269 u8 8),(R Z269 u8 8)⟩,⟨(R u93 Z1490 93),Z5962,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u113 Z2615 113),Z6957,(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z4134⟩,⟨⟨Z550,(R Z5374 u103 103),Z550,Z550⟩,⟨Z1753,Z6150,Z1753,Z1753⟩,⟨(R u116 Z2871 116),(R Z7269 u104 104),(R u116 Z2871 116),(R u116 Z2871 116)⟩,Z4334⟩,⟨⟨Z934,(R Z5547 u56 56),Z934,Z934⟩,⟨(R u109 Z2110 109),Z6416,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z3208,(R (R Z7651 u64 64) u88 88),Z3208,Z3208⟩,Z4572⟩⟩,⟨⟨⟨(R u65 Z65 65),Z5192,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u93 Z1292 93),(R Z5739 u56 56),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u49 Z2491 49),Z6696,(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3632⟩,⟨⟨(R Z323 u8 8),(R Z5290 u103 103),(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R u29 Z1509 29),(R Z6004 u44 44),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u116 Z2677 116),(R (R Z7021 u44 44) u64 64),(R u116 Z2677 116),(R u116 Z2677 116)⟩,Z4182⟩,⟨⟨(R (R (R u12 Z587 12) u16 16) u44 44),(R Z5408 u56 56),(R (R (R u12 Z587 12) u16 16) u44 44),(R (R (R u12 Z587 12) u16 16) u44 44)⟩,⟨(R Z1814 u103 103),(R Z6206 u44 44),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u124 Z2984 124),(R Z7361 u64 64),(R u124 Z2984 124),(R u124 Z2984 124)⟩,(R Z4390 u103 103)⟩,⟨⟨Z985,(R Z5594 u56 56),Z985,Z985⟩,⟨Z2183,(R Z6460 u88 88),Z2183,Z2183⟩,⟨(R u124 Z3301 124),(R Z7749 u44 44),(R u124 Z3301 124),(R u124 Z3301 124)⟩,(R Z4628 u103 103)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z5213,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1358,Z5781,Z1358,Z1358⟩,⟨(R u113 Z2518 113),(R Z6778 u64 64),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3756⟩,⟨⟨(R u65 Z434 65),(R Z5319 u103 103),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u29 Z1557 29),Z6052,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨Z2773,(R Z7136 u64 64),Z2773,Z2773⟩,(R Z4239 u56 56)⟩,⟨⟨(R u80 Z807 80),(R Z5450 u56 56),(R u80 Z807 80),(R u80 Z807 80)⟩,⟨(R Z1866 u104 104),Z6256,(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R u124 Z3031 124),(R (R Z7505 u44 44) u88 88),(R u124 Z3031 124),(R u124 Z3031 124)⟩,Z4470⟩,⟨⟨(R u116 Z1025 116),(R Z5639 u56 56),(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨Z2269,(R Z6538 u104 104),Z2269,Z2269⟩,⟨Z3328,(R (R (R Z7802 u44 44) u64 64) u104 104),Z3328,Z3328⟩,Z4691⟩⟩,⟨⟨⟨(R Z164 u8 8),Z5242,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R u28 Z1415 28),(R Z5830 u103 103),(R u28 Z1415 28),(R u28 Z1415 28)⟩,⟨(R u113 Z2557 113),(R Z6858 u104 104),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3857⟩,⟨⟨Z495,Z5345,Z495,Z495⟩,⟨(R u80 Z1648 80),(R Z6098 u64 64),(R u80 Z1648 80),(R u80 Z1648 80)⟩,⟨(R Z2810 u56 56),Z7210,(R Z2810 u56 56),(R Z2810 u56 56)⟩,(R Z4282 u103 103)⟩,⟨⟨Z904,Z5489,Z904,Z904⟩,⟨(R Z1971 u104 104),Z6366,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u124 Z3090 124),(R Z7548 u44 44),(R u124 Z3090 124),(R u124 Z3090 124)⟩,(R Z4523 u103 103)⟩,⟨⟨Z1139,Z5671,Z1139,Z1139⟩,⟨(R u109 Z2323 109),Z6584,(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3390,Z5068⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23895 ok23895)
