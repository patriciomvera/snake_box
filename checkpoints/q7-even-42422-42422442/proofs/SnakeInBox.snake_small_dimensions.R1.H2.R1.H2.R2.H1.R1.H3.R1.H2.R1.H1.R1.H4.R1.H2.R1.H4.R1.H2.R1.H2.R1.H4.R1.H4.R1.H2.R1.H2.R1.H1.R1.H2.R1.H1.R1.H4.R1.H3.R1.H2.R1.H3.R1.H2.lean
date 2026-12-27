import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H3_R1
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
private def s29637 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3342675) (lf 57349) (lf 57349)) (node (lf 1351717) (lf 123157516910646) (lf 1351717) (lf 1351717)) (node (lf 1153027620231151800) (lf 138001057775648) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7047274567) (lf 1153056754604359702) (lf 7047274567) (lf 7047274567))) (node (node (lf 40134925950981) (lf 1597480) (lf 40134925950981) (lf 40134925950981)) (node (lf 1433647) (lf 6346391615862070296604) (lf 1433647) (lf 1433647)) (node (lf 15638012041) (lf 140754334187576) (lf 15638012041) (lf 15638012041)) (node (lf 1958097) (lf 9076734923155465437220) (lf 1958097) (lf 1958097))) (node (node (lf 15944596496403) (lf 1134992876326379548) (lf 15944596496403) (lf 15944596496403)) (node (lf 65425170161703) (lf 963882476215304232) (lf 65425170161703) (lf 65425170161703)) (node (lf 2007237) (lf 7305586267904576503816) (lf 2007237) (lf 2007237)) (node (lf 14020088509751603462204) (lf 8781713156148537688168) (lf 14020088509751603462204) (lf 14020088509751603462204))) (node (node (lf 18143619751945) (lf 117657945423896) (lf 18143619751945) (lf 18143619751945)) (node (lf 1548459) (lf 137998104789004) (lf 1548459) (lf 1548459)) (node (lf 1810637) (lf 1107962482066194444) (lf 1810637) (lf 1810637)) (lf 3178789))) (node (node (node (lf 1335435) (lf 3539297) (lf 1335435) (lf 1335435)) (node (lf 100617059360903) (lf 138553498501216) (lf 100617059360903) (lf 100617059360903)) (node (lf 11953940561512599404548) (lf 17181138976) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 16577781927) (lf 891813885987192864) (lf 16577781927) (lf 16577781927))) (node (node (lf 5033271307) (lf 13423108168) (lf 5033271307) (lf 5033271307)) (node (lf 12953444525) (lf 7527082315773431414812) (lf 12953444525) (lf 12953444525)) (node (lf 130306155323595) (lf 1130534361642156102) (lf 130306155323595) (lf 130306155323595)) (node (lf 16577896691) (lf 7674728341350577111096) (lf 16577896691) (lf 16577896691))) (node (node (lf 86321931657349) (lf 107213926793256) (lf 86321931657349) (lf 86321931657349)) (node (lf 105015642742935) (lf 7896125296833490157620) (lf 105015642742935) (lf 105015642742935)) (node (lf 14967038103) (lf 7674584199774221926408) (lf 14967038103) (lf 14967038103)) (lf 141304224555201)) (node (node (lf 828746454143238280) (lf 94568603549726) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 4362575917) (lf 1130494775464869902) (lf 4362575917) (lf 4362575917)) (node (lf 15101321425) (lf 1153051256375050252) (lf 15101321425) (lf 15101321425)) (lf 3506477))) (node (node (node (lf 9463472261) (lf 3252619) (lf 9463472261) (lf 9463472261)) (node (lf 57727112224777) (lf 8264852997332330070040) (lf 57727112224777) (lf 57727112224777)) (node (lf 8486466154191170060422) (lf 1130538757407031332) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1941613) (lf 1107994367903711264) (lf 1941613) (lf 1941613))) (node (node (lf 95118293049477) (lf 16912449603) (lf 95118293049477) (lf 95118293049477)) (node (lf 64325255864357) (lf 918821190502776862) (lf 64325255864357) (lf 64325255864357)) (node (lf 8707854109071898083468) (lf 1130534363923857512) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1135041812513980596) (lf 8560181070686570725444) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 47830433718279) (lf 963869282075697204) (lf 47830433718279) (lf 47830433718279)) (node (lf 31339772715033) (lf 698136016694919176) (lf 31339772715033) (lf 31339772715033)) (node (lf 15101141145) (lf 1153022668803866632) (lf 15101141145) (lf 15101141145)) (lf 3547567)) (node (node (lf 990878240020267148) (lf 13690830888) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 16980091053) (lf 137998641659924) (lf 16980091053) (lf 16980091053)) (node (lf 1892547) (lf 1153035863346249742) (lf 1892547) (lf 1892547)) (lf 3522875))) (node (node (node (lf 2617368583) (lf 3383707) (lf 2617368583) (lf 2617368583)) (node (lf 11068532857727317475340) (lf 7084360455804573614104) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 128106595147973) (lf 1130538757541249062) (lf 128106595147973) (lf 128106595147973)) (node (lf 9298226494919463764140) (lf 140753863868448) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 783713206178758790) (lf 963853888912908312) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 134702591025301) (lf 7896125284738862252062) (lf 134702591025301) (lf 134702591025301)) (node (lf 123159329734856) (lf 140753864188020) (lf 123159329734856) (lf 123159329734856)) (node (lf 135805122822326) (lf 1153035867104346182) (lf 135805122822326) (lf 135805122822326))) (node (node (lf 100615985488007) (lf 1135017070347386952) (lf 100615985488007) (lf 100615985488007)) (node (lf 106115288703129) (lf 1130512367248523272) (lf 106115288703129) (lf 106115288703129)) (node (lf 2056403) (lf 8707908112678497615880) (lf 2056403) (lf 2056403)) (lf 3293461)) (node (node (lf 53328528793629) (lf 109962840309806) (lf 53328528793629) (lf 53328528793629)) (node (lf 12819292335) (lf 1130511268676403222) (lf 12819292335) (lf 12819292335)) (node (lf 7315693605) (lf 9076861015148939018260) (lf 7315693605) (lf 7315693605)) (lf 3211591)))) (node (node (node (node (lf 286739) (lf 3490135) (lf 286739) (lf 286739)) (node (lf 88255274414891845003001860) (lf 117660629778496) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 614467) (lf 138001997414432) (lf 614467) (lf 614467)) (node (lf 7449927719) (lf 1044925280483049504) (lf 7449927719) (lf 7449927719))) (node (node (lf 9740205152082650513412) (lf 11677319203) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 61026049777679) (lf 7526983236581629083676) (lf 61026049777679) (lf 61026049777679)) (node (lf 13758980235) (lf 1062957274601717828) (lf 13758980235) (lf 13758980235)) (node (lf 17248919761) (lf 9076861023945032040484) (lf 17248919761) (lf 17248919761))) (node (node (lf 29138736029701) (lf 878300893987373086) (lf 29138736029701) (lf 29138736029701)) (node (lf 93696104703966975552176150) (lf 9297942734051098345516) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1098999269451923604) (lf 747672307484590088) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 9445872513900345131196) (lf 1153056760107286632) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 10330428900450345598996) (lf 10469310492) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 1564843) (lf 1130512367516958732) (lf 1564843) (lf 1564843)) (node (lf 14832738461) (lf 1153011673955860492) (lf 14832738461) (lf 14832738461)) (lf 3309861))) (node (node (node (lf 7158066364012550996100) (lf 3260771) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1035927981531652258) (lf 6715317487938654404632) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 13758931077) (lf 828752501791981604) (lf 13758931077) (lf 13758931077)) (node (lf 7047028777) (lf 140749836845088) (lf 7047028777) (lf 7047028777))) (node (node (lf 13624254603) (lf 13690830915) (lf 13624254603) (lf 13624254603)) (node (lf 12886327468) (lf 7379562406379015110684) (lf 12886327468) (lf 12886327468)) (node (lf 130305886871693) (lf 140754334302278) (lf 130305886871693) (lf 130305886871693)) (node (lf 8389566579) (lf 8560181064089500958776) (lf 8389566579) (lf 8389566579))) (node (node (lf 10268876933) (lf 112163272884264) (lf 10268876933) (lf 10268876933)) (node (lf 9076653869361651925142) (lf 9298023804341949300790) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 135804116164759) (lf 1153011673687425032) (lf 135804116164759) (lf 135804116164759)) (lf 3187075)) (node (node (lf 221195) (lf 105563719991326) (lf 221195) (lf 221195)) (node (lf 4094074909) (lf 1130512367651176462) (lf 4094074909) (lf 4094074909)) (node (lf 17248821457) (lf 747675606019473422) (lf 17248821457) (lf 17248821457)) (lf 3457327))) (node (node (node (lf 10000375941) (lf 3449251) (lf 10000375941) (lf 10000375941)) (node (lf 3154485291) (lf 864774695634141208) (lf 3154485291) (lf 3154485291)) (node (lf 57729259987013) (lf 1130504672680280102) (lf 57729259987013) (lf 57729259987013)) (node (lf 13429788191944845590604) (lf 1098992666072973344) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 774704907278172292) (lf 711652308504789016) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 93091568025198314593337380) (lf 6715398556030482104350) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 7449698319) (lf 1071986464089030764) (lf 7449698319) (lf 7449698319)) (node (lf 974951) (lf 8560226106682844512324) (lf 974951) (lf 974951))) (node (node (lf 84022336846697872777953286) (lf 963870386754863158) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 35737953542169) (lf 698140414741495816) (lf 35737953542169) (lf 35737953542169)) (node (lf 761883) (lf 8707745983091911983112) (lf 761883) (lf 761883)) (lf 3227913)) (node (node (lf 1302559) (lf 95669054717996) (lf 1302559) (lf 1302559)) (node (lf 4362592303) (lf 1130512368053829652) (lf 4362592303) (lf 4362592303)) (node (lf 1925283) (lf 8707538824106122330132) (lf 1925283) (lf 1925283)) (lf 3440961))) (node (node (node (lf 4765048839) (lf 3506559) (lf 4765048839) (lf 4765048839)) (node (lf 11611234469) (lf 7527091320773662916632) (lf 11611234469) (lf 11611234469)) (node (lf 114912455614601) (lf 891813891691561016) (lf 114912455614601) (lf 114912455614601)) (node (lf 7449960495) (lf 8560036937906308562980) (lf 7449960495) (lf 7449960495))) (node (node (lf 95668115988614) (lf 1134996726496591896) (lf 95668115988614) (lf 95668115988614)) (node (lf 6936804533563976614036) (lf 819754091852234792) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1761491) (lf 630578716770140168) (lf 1761491) (lf 1761491)) (node (lf 7986815033) (lf 9076861042636729712710) (lf 7986815033) (lf 7986815033))) (node (node (lf 6715326495144419672198) (lf 1135024764781297750) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 105565532897432) (lf 1130531058946473992) (lf 105565532897432) (lf 105565532897432)) (node (lf 9224371956932425629850) (lf 8781713103371979554824) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3375385)) (node (node (lf 35736342732825) (lf 138550143057966) (lf 35736342732825) (lf 35736342732825)) (node (lf 11806208975238779568160) (lf 1044920335768289302) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 16443580645) (lf 936831191234117654) (lf 16443580645) (lf 16443580645)) (lf 3490121)))) (node (node (node (node (lf 1204357) (lf 3473755) (lf 1204357) (lf 1204357)) (node (lf 1026919682161262724) (lf 117661166649416) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1663171) (lf 138004279394336) (lf 1663171) (lf 1663171)) (node (lf 16040927463) (lf 828753594659684384) (lf 16040927463) (lf 16040927463))) (node (node (lf 83572078723204) (lf 12080144436) (lf 83572078723204) (lf 83572078723204)) (node (lf 11745452199) (lf 918820090991149084) (lf 11745452199) (lf 11745452199)) (node (lf 59928820162629) (lf 1130538759554515012) (lf 59928820162629) (lf 59928820162629)) (node (lf 2105577) (lf 8707691956389057855526) (lf 2105577) (lf 2105577))) (node (node (lf 10182836929063844724740) (lf 918821190502998046) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 135802102669491) (lf 7084360467899201519662) (lf 135802102669491) (lf 135802102669491)) (node (lf 1540295949585891398) (lf 936823494652723208) (lf 1540295949585891398) (lf 1540295949585891398)) (node (lf 7986864191) (lf 1153056760509939822) (lf 7986864191) (lf 7986864191))) (node (node (lf 10268893333) (lf 100066027552796) (lf 10268893333) (lf 10268893333)) (node (lf 1466523) (lf 1130533258238197772) (lf 1466523) (lf 1466523)) (node (lf 14967038111) (lf 9076626823570268815372) (lf 14967038111) (lf 14967038111)) (lf 3260711))) (node (node (node (lf 2483101701) (lf 3211625) (lf 2483101701) (lf 2483101701)) (node (lf 31338833174565) (lf 8264843990133075312664) (lf 31338833174565) (lf 31338833174565)) (node (lf 6912925767) (lf 936838892849070116) (lf 6912925767) (lf 6912925767)) (node (lf 128108541542600) (lf 1062957271447273504) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 1155085) (lf 14362001475) (lf 1155085) (lf 1155085)) (node (lf 12282405043) (lf 9298023790048298139676) (lf 12282405043) (lf 12282405043)) (node (lf 121509793800333) (lf 1130533262801600592) (lf 121509793800333) (lf 121509793800333)) (node (lf 68727329300533) (lf 8707908139066776682552) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 12147990677) (lf 900827139401121836) (lf 12147990677) (lf 12147990677)) (node (lf 1515577) (lf 8265105215404137693238) (lf 1515577) (lf 1515577)) (node (lf 1761481) (lf 8781397851398063046664) (lf 1761481) (lf 1761481)) (lf 3293443)) (node (node (lf 1269899) (lf 123155906297886) (lf 1269899) (lf 1269899)) (node (lf 8389107741) (lf 1062934733740933134) (lf 8389107741) (lf 8389107741)) (node (lf 106994141370981130044981282) (lf 1071934784021987342) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3326259))) (node (node (node (lf 13221666949) (lf 3375485) (lf 13221666949) (lf 13221666949)) (node (lf 15772016811) (lf 6715389545532692463640) (lf 15772016811) (lf 15772016811)) (node (lf 57729259986953) (lf 936839992360697894) (lf 57729259986953) (lf 57729259986953)) (node (lf 139104127639757) (lf 1071984262045827104) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 918828892453707908) (lf 819744752580083736) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 134702591025331) (lf 6715425577628246376478) (lf 134702591025331) (lf 134702591025331)) (node (lf 1712209) (lf 1108015261108060268) (lf 1712209) (lf 1712209)) (node (lf 7986667575) (lf 8707908145663846449220) (lf 7986667575) (lf 7986667575))) (node (node (lf 87421443301511) (lf 963875879145463872) (lf 87421443301511) (lf 87421443301511)) (node (lf 3825639449) (lf 738675560167014408) (lf 3825639449) (lf 3825639449)) (node (lf 1810635) (lf 8560181037701221892104) (lf 1810635) (lf 1810635)) (lf 3358987)) (node (node (lf 10551816850382935736334) (lf 109962706092076) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 4228309023) (lf 1130533258775068692) (lf 4228309023) (lf 4228309023)) (node (lf 8929278100447367282850) (lf 1107966880112705556) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3547567))) (node (node (node (lf 13355786375) (lf 13087473688) (lf 13355786375) (lf 13355786375)) (node (lf 12684992677) (lf 8265006119719660945432) (lf 12684992677) (lf 12684992677)) (node (lf 14027399365) (lf 1044936279022436408) (lf 14027399365) (lf 14027399365)) (node (lf 16040911023) (lf 8560118002699601379364) (lf 16040911023) (lf 16040911023))) (node (node (lf 5570207763) (lf 878300893853155356) (lf 5570207763) (lf 5570207763)) (node (lf 9002857884217955877012) (lf 900819985864507432) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14430134419) (lf 8559919828922833928200) (lf 14430134419) (lf 14430134419)) (node (lf 206716105719864) (lf 8707908152260916215888) (lf 206716105719864) (lf 206716105719864))) (node (node (lf 7896026205551489900678) (lf 10200875032) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 499755) (lf 1130534357481406472) (lf 499755) (lf 499755)) (node (lf 6510321693) (lf 1153056753664835592) (lf 6510321693) (lf 6510321693)) (lf 3391773)) (node (node (lf 303139) (lf 112162266251316) (lf 303139) (lf 303139)) (node (lf 1441187619047669792) (lf 1130534358420930582) (lf 1441187619047669792) (lf 1441187619047669792)) (node (lf 15906676933) (lf 7674584207470803320854) (lf 15906676933) (lf 15906676933)) (lf 3490125)))) (node (node (node (node (lf 1204359) (lf 3408225) (lf 1204359) (lf 1204359)) (node (lf 88859811120685952419553314) (lf 123158993305676) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 11953940561512800755778) (lf 138004682096672) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 16577847527) (lf 1071947978161569824) (lf 16577847527) (lf 16577847527))) (node (node (lf 109961364447366) (lf 12885426211) (lf 109961364447366) (lf 109961364447366)) (node (lf 16040452263) (lf 9297933718055750565916) (lf 16040452263) (lf 16040452263)) (node (lf 100344237589254090412032012) (lf 1044943975603830854) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 7986913395) (lf 8707908129171172032550) (lf 7986913395) (lf 7986913395))) (node (node (lf 10268876947) (lf 1008913529518686238) (lf 10268876947) (lf 10268876947)) (node (lf 101717107859607) (lf 9298023799943902789678) (lf 101717107859607) (lf 101717107859607)) (node (lf 14430134471) (lf 1107960283042938888) (lf 14430134471) (lf 14430134471)) (lf 25636487230)) (node (node (lf 101715094446217) (lf 117658213859356) (lf 101715094446217) (lf 101715094446217)) (node (lf 2056347) (lf 85221680873486) (lf 2056347) (lf 2056347)) (node (lf 1585320401323032608) (lf 8707800028486463782924) (lf 1585320401323032608) (lf 1585320401323032608)) (lf 3375405))) (node (node (node (lf 4630618117) (lf 3244397) (lf 4630618117) (lf 4630618117)) (node (lf 57728185999399) (lf 6641539518842936737816) (lf 57728185999399) (lf 57728185999399)) (node (lf 127008023044231) (lf 1062939682415673380) (lf 127008023044231) (lf 127008023044231)) (node (lf 15906726091) (lf 1044943972181000224) (lf 15906726091) (lf 15906726091))) (node (node (lf 9887797121270128132100) (lf 15033172035) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 16308953267) (lf 9298122869240100470812) (lf 16308953267) (lf 16308953267)) (node (lf 8117504253868195217548) (lf 140754334384208) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16980549861) (lf 9076870042139403075640) (lf 16980549861) (lf 16980549861))) (node (node (lf 17044108140563) (lf 1008901980485607470) (lf 17044108140563) (lf 17044108140563)) (node (lf 3825655861) (lf 9298122893429356281928) (lf 3825655861) (lf 3825655861)) (node (lf 14430052505) (lf 7674674271766769500168) (lf 14430052505) (lf 14430052505)) (lf 3416479)) (node (node (lf 85837127663781805736280076) (lf 12080021544) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 12685058221) (lf 1130537656418992142) (lf 12685058221) (lf 12685058221)) (node (lf 1876163) (lf 1153012773601722382) (lf 1876163) (lf 1876163)) (lf 3359031))) (node (node (node (lf 1543577607) (lf 3473789) (lf 1543577607) (lf 1543577607)) (node (lf 59926403964941) (lf 6641611576436974796824) (lf 59926403964941) (lf 59926403964941)) (node (lf 57729796874249) (lf 1062940781927301158) (lf 57729796874249) (lf 57729796874249)) (node (lf 16980484269) (lf 140753326932000) (lf 16980484269) (lf 16980484269))) (node (node (lf 3154370575) (lf 900827138058944536) (lf 3154370575) (lf 3154370575)) (node (lf 103916265447573) (lf 7527136360068471586846) (lf 103916265447573) (lf 103916265447573)) (node (lf 53331750395977) (lf 1130538762373087342) (lf 53331750395977) (lf 53331750395977)) (node (lf 135805928259798) (lf 1153051260133146692) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 118209782161559) (lf 918844288233209928) (lf 118209782161559) (lf 118209782161559)) (node (lf 3825541145) (lf 828747552714588168) (lf 3825541145) (lf 3825541145)) (node (lf 1827019) (lf 8560226073697495678984) (lf 1827019) (lf 1827019)) (lf 3260685)) (node (node (lf 999903581552459918) (lf 138550008840236) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 516127) (lf 140754333892628) (lf 516127) (lf 516127)) (node (lf 7047258181) (lf 8707754996888236507156) (lf 7047258181) (lf 7047258181)) (lf 3260741))) (node (node (node (lf 11208417415) (lf 10940039198) (lf 11208417415) (lf 11208417415)) (node (lf 15906218125) (lf 7896125281440327368728) (lf 15906218125) (lf 15906218125)) (node (lf 13490495625) (lf 1071957876786708536) (lf 13490495625) (lf 13490495625)) (node (lf 17248936169) (lf 8560226089090658467876) (lf 17248936169) (lf 17248936169))) (node (node (lf 12013723795) (lf 918841536836894748) (lf 12013723795) (lf 12013723795)) (node (lf 31339772698647) (lf 918844280247222312) (lf 31339772698647) (lf 31339772698647)) (node (lf 14161584277) (lf 8781289765007005958152) (lf 14161584277) (lf 14161584277)) (node (lf 2056427) (lf 9076861048134287851600) (lf 2056427) (lf 2056427))) (node (node (lf 13745439023113) (lf 100065759117336) (lf 13745439023113) (lf 13745439023113)) (node (lf 417835) (lf 140754333794312) (lf 417835) (lf 417835)) (node (lf 1843421) (lf 666609712812425228) (lf 1843421) (lf 1843421)) (lf 3359007)) (node (node (lf 1351843) (lf 105565330604086) (lf 1351843) (lf 1351843)) (node (lf 12953559225) (lf 137999715434528) (lf 12953559225) (lf 12953559225)) (node (lf 15369543845) (lf 8707800033984021921814) (lf 15369543845) (lf 15369543845)) (lf 3457359))))) (node (node (node (node (node (lf 155653) (lf 3359063) (lf 155653) (lf 155653)) (node (lf 29140078370853) (lf 138550679928886) (lf 29140078370853) (lf 29140078370853)) (node (lf 1597507) (lf 107762541953056) (lf 1597507) (lf 1597507)) (node (lf 7047274535) (lf 747687700647411744) (lf 7047274535) (lf 7047274535))) (node (node (lf 40134926082057) (lf 11543085091) (lf 40134926082057) (lf 40134926082057)) (node (lf 25841409253391) (lf 6420178592157042720796) (lf 25841409253391) (lf 25841409253391)) (node (lf 8560226109437932765320) (lf 1130512371275055172) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 17248919785) (lf 1153035864822644772) (lf 17248919785) (lf 17248919785))) (node (node (lf 29139004465171) (lf 1135014318951071772) (lf 29139004465171) (lf 29139004465171)) (node (lf 65424633159703) (lf 1135019264605519912) (lf 65424633159703) (lf 65424633159703)) (node (lf 1613973) (lf 8707538817509052563464) (lf 1613973) (lf 1613973)) (node (lf 141304224719085) (lf 9076861061328427384936) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 31338296188949) (lf 123155503644696) (lf 31338296188949) (lf 31338296188949)) (node (lf 1548443) (lf 747682759690207244) (lf 1548443) (lf 1548443)) (node (lf 2072797) (lf 140746883858444) (lf 2072797) (lf 2072797)) (lf 3195173))) (node (node (node (lf 1597579) (lf 3162467) (lf 1597579) (lf 1597579)) (node (lf 127005875364007) (lf 5829873772398985314328) (lf 127005875364007) (lf 127005875364007)) (node (lf 13758963909) (lf 17181925408) (lf 13758963909) (lf 13758963909)) (node (lf 15503777959) (lf 936849882931986464) (lf 15503777959) (lf 15503777959))) (node (node (lf 80396297311661228071944203) (lf 13422362691) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 1433773) (lf 7084369465202851627036) (lf 1433773) (lf 1433773)) (node (lf 114912724082829) (lf 1130537660177088582) (lf 114912724082829) (lf 114912724082829)) (node (lf 16577880275) (lf 8560172056890246201400) (lf 16577880275) (lf 16577880275))) (node (node (lf 99516339658901) (lf 107214463729704) (lf 99516339658901) (lf 99516339658901)) (node (lf 135801968320663) (lf 9298077846437966217268) (lf 135801968320663) (lf 135801968320663)) (node (lf 16577650887) (lf 8560027915313891016712) (lf 16577650887) (lf 16577650887)) (lf 17248821441)) (node (node (lf 1269787) (lf 95668115193886) (lf 1269787) (lf 1269787)) (node (lf 4362575901) (lf 828747553117241358) (lf 4362575901) (lf 4362575901)) (node (lf 17248821471) (lf 1153056753933271052) (lf 17248821471) (lf 17248821471)) (lf 3522861))) (node (node (node (lf 10000343173) (lf 3375481) (lf 10000343173) (lf 10000343173)) (node (lf 57728185999369) (lf 9297870665461944008728) (lf 57728185999369) (lf 57728185999369)) (node (lf 1035945575395639430) (lf 140748495478820) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 68726792478765) (lf 140750776483872) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 112710479093893) (lf 16913031292) (lf 112710479093893) (lf 112710479093893)) (node (lf 64325255864341) (lf 1134993975837786142) (lf 64325255864341) (lf 64325255864341)) (node (lf 7449747527) (lf 1130537662458789992) (lf 7449747527) (lf 7449747527)) (node (lf 2023543) (lf 8707755023276515573828) (lf 2023543) (lf 2023543))) (node (node (lf 47832447000599) (lf 963877534721294388) (lf 47832447000599) (lf 47832447000599)) (node (lf 3825655849) (lf 1130481580922486792) (lf 3825655849) (lf 3825655849)) (node (lf 123159665246360) (lf 7305793433487435923464) (lf 123159665246360) (lf 123159665246360)) (lf 3383707)) (node (node (lf 990895282651873428) (lf 14362001448) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 16980091037) (lf 1130493676355878932) (lf 16980091037) (lf 16980091037)) (node (lf 1892515) (lf 8707908115977032499214) (lf 1892515) (lf 1892515)) (lf 3350935))) (node (node (node (lf 4764852231) (lf 3408255) (lf 4764852231) (lf 4764852231)) (node (lf 11068532865973856059404) (lf 7379508360984463310872) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 110514274869385) (lf 140754334040102) (lf 110514274869385) (lf 110514274869385)) (node (lf 1957999) (lf 140753998102560) (lf 1957999) (lf 1957999))) (node (node (lf 86871016292486) (lf 963877532842246168) (lf 86871016292486) (lf 86871016292486)) (node (lf 103915996881045) (lf 9298077834343338311710) (lf 103915996881045) (lf 103915996881045)) (node (lf 1728595) (lf 140754334679156) (lf 1728595) (lf 1728595)) (node (lf 1112522164304265398) (lf 8707908146763358076998) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 118208171532423) (lf 963882483530252364) (lf 118208171532423) (lf 118208171532423)) (node (lf 864792845495992472) (lf 936833943771676680) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 1728667) (lf 8781695088973470040072) (lf 1728667) (lf 1728667)) (lf 3162391)) (node (node (lf 35736342749209) (lf 112161863598126) (lf 35736342749209) (lf 35736342749209)) (node (lf 12819292319) (lf 891797948437413910) (lf 12819292319) (lf 12819292319)) (node (lf 7852564549) (lf 1153051256911921172) (lf 7852564549) (lf 7852564549)) (lf 3260743)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3539287) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 810742502000967812) (lf 123158187999296) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 680003) (lf 114359611818016) (lf 680003) (lf 680003)) (node (lf 7986798663) (lf 1098968476816801824) (lf 7986798663) (lf 7986798663))) (node (node (lf 79791760605869319544422404) (lf 11678277678) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 11142112669538808283150) (lf 8264852999531353325596) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 15772246155) (lf 1130533261996294212) (lf 15772246155) (lf 15772246155)) (node (lf 2105581) (lf 1153055656032239652) (lf 2105581) (lf 2105581))) (node (node (lf 29139004465157) (lf 864777994370547742) (lf 29139004465157) (lf 29139004465157)) (node (lf 93696104730989123407757334) (lf 7527082324569524437036) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1761367) (lf 828737101985218568) (lf 1761367) (lf 1761367)) (node (lf 9445872513900345000124) (lf 9076870070726705397868) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 10330428900450345582600) (lf 94568469331996) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 1564827) (lf 1130517865075179532) (lf 1564827) (lf 1564827)) (node (lf 16980353181) (lf 6789149493632830849036) (lf 16980353181) (lf 16980353181)) (lf 3326245))) (node (node (node (lf 1089541) (lf 3309923) (lf 1089541) (lf 1089541)) (node (lf 1035923583015338118) (lf 7084252369413516525592) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 8412634141899923931268) (lf 1130504672546062372) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 13282128667113555558440) (lf 891820483057057824) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 11476787339) (lf 13691805772) (lf 11476787339) (lf 11476787339)) (node (lf 1466419) (lf 7527136358968959959068) (lf 1466419) (lf 1466419)) (node (lf 121510062301381) (lf 1044949473161969744) (lf 121510062301381) (lf 121510062301381)) (node (lf 68727329415221) (lf 1153030368606601272) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 12147957909) (lf 117658683621416) (lf 12147957909) (lf 12147957909)) (node (lf 9076626847213796245654) (lf 7527172402059630149686) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 135804116066455) (lf 6789149491433807593480) (lf 135804116066455) (lf 135804116066455)) (lf 3195139)) (node (node (lf 1286299) (lf 109961766567966) (lf 1286299) (lf 1286299)) (node (lf 8389107765) (lf 1130517865209397262) (lf 8389107765) (lf 8389107765)) (node (lf 1153045214564942032) (lf 891790796242812942) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3506479))) (node (node (node (lf 11074117765) (lf 3506553) (lf 11074117765) (lf 11074117765)) (node (lf 7181017131) (lf 963853888912687128) (lf 7181017131) (lf 7181017131)) (node (lf 40136939708425) (lf 1130511269750145062) (lf 40136939708425) (lf 40136939708425)) (node (lf 13429720636300764741676) (lf 1107999865461932064) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 918820095354028164) (lf 878288798956634136) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 93091568025198314593337364) (lf 7084333437505344225310) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 7449665551) (lf 1130534364192292972) (lf 7449665551) (lf 7449665551)) (node (lf 974935) (lf 8707800059272789360708) (lf 974935) (lf 974935))) (node (node (lf 84023517438318590189256710) (lf 963877534855512118) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 4362543157) (lf 1130485978969063432) (lf 4362543157) (lf 4362543157)) (node (lf 680011) (lf 9076680864566774104072) (lf 680011) (lf 680011)) (lf 3260681)) (node (node (lf 18144022421519) (lf 98967589650476) (lf 18144022421519) (lf 18144022421519)) (node (lf 4362592287) (lf 1130517865612050452) (lf 4362592287) (lf 4362592287)) (node (lf 1990851) (lf 891794094777696276) (lf 1990851) (lf 1990851)) (lf 3473729))) (node (node (node (lf 9597689991) (lf 3539327) (lf 9597689991) (lf 9597689991)) (node (lf 11611234445) (lf 9297978751853001097240) (lf 11611234445) (lf 11611234445)) (node (lf 15638012103) (lf 1130512370469748792) (lf 15638012103) (lf 15638012103)) (node (lf 909415) (lf 8707610890496253411364) (lf 909415) (lf 909415))) (node (node (lf 783713206178758790) (lf 1134990677303123992) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 9002857885867424759972) (lf 864790088797028392) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1990867) (lf 6789032397843495747592) (lf 1990867) (lf 1990867)) (node (lf 7852597305) (lf 1153051260267364422) (lf 7852597305) (lf 7852597305))) (node (node (lf 7895918115861830975622) (lf 1135024762163740739) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 105565532881048) (lf 1062934733338279944) (lf 105565532881048) (lf 105565532881048)) (node (lf 1810525) (lf 9003074032256896827400) (lf 1810525) (lf 1810525)) (lf 3424537)) (node (node (lf 53328528777241) (lf 100067638165556) (lf 53328528777241) (lf 53328528777241)) (node (lf 1441187619047702584) (lf 1130531059885998102) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 15638241477) (lf 1044917583901622294) (lf 15638241477) (lf 15638241477)) (lf 3375437)))) (node (node (node (node (lf 1335429) (lf 3539291) (lf 1335429) (lf 1335429)) (node (lf 8412526040113556504708) (lf 123158724870216) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1728707) (lf 129752774836256) (lf 1728707) (lf 1728707)) (node (lf 16577798375) (lf 891803990382395424) (lf 16577798375) (lf 16577798375))) (node (node (lf 900803497552822404) (lf 13087703092) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 11745452175) (lf 6641602571436743295004) (lf 11745452175) (lf 11745452175)) (node (lf 44535388872717) (lf 140750642962500) (lf 44535388872717) (lf 44535388872717)) (node (lf 1908945) (lf 9076626837863919976486) (lf 1908945) (lf 1908945))) (node (node (lf 10182836931263069331460) (lf 963859941058854942) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 105015777091751) (lf 7084369475098456277038) (lf 105015777091751) (lf 105015777091751)) (node (lf 1540278906820018198) (lf 1044909887320227848) (lf 1540278906820018198) (lf 1540278906820018198)) (node (lf 25636552814) (lf 1153056760912593012) (lf 25636552814) (lf 25636552814))) (node (node (lf 101715094462601) (lf 105563585773596) (lf 101715094462601) (lf 101715094462601)) (node (lf 2056371) (lf 1130537656284774412) (lf 2056371) (lf 2056371)) (node (lf 1843297) (lf 1153022669072302092) (lf 1843297) (lf 1843297)) (lf 3309863))) (node (node (node (lf 4630585349) (lf 3309929) (lf 4630585349) (lf 4630585349)) (node (lf 22542605918217) (lf 9297861658262689251352) (lf 22542605918217) (lf 22542605918217)) (node (lf 5839052807) (lf 1130517866685792292) (lf 5839052807) (lf 5839052807)) (node (lf 7449976939) (lf 1107993268392067104) (lf 7449976939) (lf 7449976939))) (node (node (lf 24740957888523) (lf 14362894422) (lf 24740957888523) (lf 24740957888523)) (node (lf 12148170899) (lf 9298059818845317169180) (lf 12148170899) (lf 12148170899)) (node (lf 130305886822541) (lf 1130534362313244752) (lf 130305886822541) (lf 130305886822541)) (node (lf 16980549875) (lf 9076843020541638803512) (lf 16980549875) (lf 16980549875))) (node (node (lf 12147925125) (lf 963864884029186092) (lf 12147925125) (lf 12147925125)) (node (lf 35737953558581) (lf 7896125303430559924288) (lf 35737953558581) (lf 35737953558581)) (node (lf 1761433) (lf 1153012773199069192) (lf 1761433) (lf 1761433)) (lf 3318163)) (node (node (lf 1286173) (lf 138549069316126) (lf 1286173) (lf 1286173)) (node (lf 12953559221) (lf 1130533258372415502) (lf 12953559221) (lf 12953559221)) (node (lf 1892581) (lf 1107963581577822222) (lf 1892581) (lf 1892581)) (lf 3391797))) (node (node (node (lf 13221798021) (lf 3391869) (lf 13221798021) (lf 13221798021)) (node (lf 15771984011) (lf 7084324427007554584600) (lf 15771984011) (lf 15771984011)) (node (lf 57729796874309) (lf 1130517866820010022) (lf 57729796874309) (lf 57729796874309)) (node (lf 16980484325) (lf 1108013059601661984) (lf 16980484325) (lf 16980484325))) (node (node (lf 1171471) (lf 819738699561877528) (lf 1171471) (lf 1171471)) (node (lf 99517816152213) (lf 7527082316872943042590) (lf 99517816152213) (lf 99517816152213)) (node (lf 5436448841) (lf 1130538762238869612) (lf 5436448841) (lf 5436448841)) (node (lf 7986896951) (lf 9076843027138708570180) (lf 7986896951) (lf 7986896951))) (node (node (lf 100615985504407) (lf 963877535526600768) (lf 100615985504407) (lf 100615985504407)) (node (lf 35737953443865) (lf 1130493675550572552) (lf 35737953443865) (lf 35737953443865)) (node (lf 2056413) (lf 8707754990291166740488) (lf 2056413) (lf 2056413)) (lf 3178765)) (node (node (lf 855771350710796430) (lf 112161729380396) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 516151) (lf 1130537656821645332) (lf 516151) (lf 516151)) (node (lf 1876069) (lf 7674584206371291693076) (lf 1876069) (lf 1876069)) (lf 3178821))) (node (node (node (lf 10134610055) (lf 10940022812) (lf 10134610055) (lf 10134610055)) (node (lf 11611185293) (lf 9298023787849274884120) (lf 11611185293) (lf 11611185293)) (node (lf 128107132035269) (lf 1130531062167699512) (lf 128107132035269) (lf 128107132035269)) (node (lf 131407344877742) (lf 9002839860469435924516) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 3422740499) (lf 864776894858919964) (lf 3422740499) (lf 3422740499)) (node (lf 9002857885867424645268) (lf 918834384642424872) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1728709) (lf 1152998479547695112) (lf 1728709) (lf 1728709)) (node (lf 206715971502136) (lf 8781695128555888640080) (lf 206715971502136) (lf 206715971502136))) (node (node (lf 7896026205551422750854) (lf 94568200896536) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 516147) (lf 1130537656016338952) (lf 516147) (lf 516147)) (node (lf 8389369933) (lf 8781289767206029213708) (lf 8389369933) (lf 8389369933)) (lf 3440925)) (node (node (lf 319523) (lf 117659824472116) (lf 319523) (lf 319523)) (node (lf 1441187618913452064) (lf 1107970730551590934) (lf 1441187618913452064) (lf 1441187618913452064)) (node (lf 15906676901) (lf 1153012774138593302) (lf 15906676901) (lf 15906676901)) (lf 3539277)))) (node (node (node (node (lf 1335431) (lf 3440993) (lf 1335431) (lf 1335431)) (node (lf 88859811084653856798556166) (lf 138552156323916) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 11953832472922519257092) (lf 138005084799008) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 16040911047) (lf 1107976775717404704) (lf 16040911047) (lf 16040911047))) (node (node (lf 109961364447364) (lf 12886237248) (lf 109961364447364) (lf 109961364447364)) (node (lf 16040452239) (lf 7084333436405832597532) (lf 16040452239) (lf 16040452239)) (node (lf 100344827939109294114947084) (lf 1130531063107223622) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7852679251) (lf 1153049059096592422) (lf 7852679251) (lf 7852679251))) (node (node (lf 99516339626131) (lf 1134996726899245086) (lf 99516339626131) (lf 99516339626131)) (node (lf 135802102669479) (lf 7896125293534955274286) (lf 135802102669479) (lf 135802102669479)) (node (lf 14430134423) (lf 140746615422984) (lf 14430134423) (lf 14430134423)) (lf 210014640652350)) (node (node (lf 10268876937) (lf 123155772080156) (lf 10268876937) (lf 10268876937)) (node (lf 9224227824150015983770) (lf 137998239006734) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 193520556802080) (lf 1153035863212032012) (lf 193520556802080) (lf 193520556802080)) (lf 3391789))) (node (node (node (lf 2483200005) (lf 3309933) (lf 2483200005) (lf 2483200005)) (node (lf 57727112241161) (lf 6715326495137909162008) (lf 57727112241161) (lf 57727112241161)) (node (lf 1035945575462789314) (lf 1071946881670430756) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 15906726059) (lf 1062958370958917664) (lf 15906726059) (lf 15906726059))) (node (node (lf 9887797121271134789636) (lf 15033983072) (lf 9887797121271134789636) (lf 9887797121271134789636)) (node (lf 1482805) (lf 819741997224230942) (lf 1482805) (lf 1482805)) (node (lf 8707800064226900869260) (lf 1062977065811017832) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 139104664461493) (lf 1153055657374416952) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 17044108140551) (lf 864790088998453300) (lf 17044108140551) (lf 17044108140551)) (node (lf 35737953558569) (lf 9298122895628379537484) (lf 35737953558569) (lf 35737953558569)) (node (lf 1843401) (lf 8560117987306438590472) (lf 1843401) (lf 1843401)) (lf 3449251)) (node (node (lf 85837127663780156267462668) (lf 12214255656) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 12685058205) (lf 1130538755930636302) (lf 12685058205) (lf 12685058205)) (node (lf 1876131) (lf 8707745986390446866446) (lf 1876131) (lf 1876131)) (lf 3424567))) (node (node (node (lf 2617319431) (lf 3506557) (lf 2617319431) (lf 2617319431)) (node (lf 59926403915789) (lf 7084333434206809341976) (lf 59926403915789) (lf 59926403915789)) (node (lf 12101532526851584983048) (lf 1130533259983028262) (lf 12101532526851584983048) (lf 12101532526851584983048)) (node (lf 15906480301) (lf 1108016358136594464) (lf 15906480301) (lf 15906480301))) (node (node (lf 9961448981879698046982) (lf 918817891968114712) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 134702859493557) (lf 8265006123018195828766) (lf 134702859493557) (lf 134702859493557)) (node (lf 14027432137) (lf 140753461534830) (lf 14027432137) (lf 14027432137)) (node (lf 135805928259766) (lf 8560226107782356140102) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 100615985488019) (lf 963880277192015939) (lf 100615985488019) (lf 100615985488019)) (node (lf 106115288719541) (lf 1130504670667014152) (lf 106115288719541) (lf 106115288719541)) (node (lf 2056415) (lf 8707800026287440527368) (lf 2056415) (lf 2056415)) (lf 3293453)) (node (node (lf 8191210140077751713934) (lf 98967723868206) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12953575607) (lf 137998775877654) (lf 12953575607) (lf 12953575607)) (node (lf 7047258149) (lf 8707800032884510294036) (lf 7047258149) (lf 7047258149)) (lf 3293509))) (node (node (node (lf 13355901063) (lf 10603749406) (lf 13355901063) (lf 13355901063)) (node (lf 103915460010125) (lf 9298077831044803428376) (lf 103915460010125) (lf 103915460010125)) (node (lf 15638077641) (lf 1130534360702631992) (lf 15638077641) (lf 15638077641)) (node (lf 1958121) (lf 8707800041680603316260) (lf 1958121) (lf 1958121))) (node (node (lf 14161207443) (lf 963856087936163868) (lf 14161207443) (lf 14161207443)) (node (lf 65424767508519) (lf 963880277192015912) (lf 65424767508519) (lf 65424767508519)) (node (lf 1810629) (lf 7674512142180183867400) (lf 1810629) (lf 1810629)) (node (lf 2072701) (lf 1153051260938453072) (lf 2072701) (lf 2072701))) (node (node (lf 31337759301653) (lf 105563317338136) (lf 31337759301653) (lf 31337759301653)) (node (lf 11584834534455200006170) (lf 1130481581190922252) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 15101305037) (lf 891789696731185164) (lf 15101305037) (lf 15101305037)) (lf 3408159)) (node (node (lf 1368227) (lf 109963377180726) (lf 1368227) (lf 1368227)) (node (lf 141300197728441) (lf 91269867290656) (lf 141300197728441) (lf 141300197728441)) (node (lf 1892455) (lf 8781587010278994346006) (lf 1892455) (lf 1892455)) (lf 3539279))))) (node (node (node (node (node (lf 548871) (lf 3408215) (lf 548871) (lf 548871)) (node (lf 55528357437477) (lf 109964048269376) (lf 55528357437477) (lf 55528357437477)) (node (lf 565315) (lf 138001863180320) (lf 565315) (lf 565315)) (node (lf 7986864231) (lf 828752495148040224) (lf 7986864231) (lf 7986864231))) (node (node (lf 9740061028098481635332) (lf 11544059948) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 61026049810471) (lf 6641539521041959993372) (lf 61026049810471) (lf 61026049810471)) (node (lf 630859) (lf 1130517868833275972) (lf 630859) (lf 630859)) (node (lf 15906709713) (lf 8707908128071660404772) (lf 15906709713) (lf 15906709713))) (node (node (lf 15944596496389) (lf 810737553727979550) (lf 15944596496389) (lf 15944596496389)) (node (lf 93696104730989123407855654) (lf 1008923970718318632) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 2007189) (lf 9076473698983914684424) (lf 2007189) (lf 2007189)) (node (lf 141304224719037) (lf 1153051262549065832) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 31337759285257) (lf 138548666662936) (lf 31337759285257) (lf 31337759285257)) (node (lf 2056381) (lf 1130494775330652172) (lf 2056381) (lf 2056381)) (node (lf 1810589) (lf 6789140486433576091660) (lf 1810589) (lf 1810589)) (lf 3227941))) (node (node (node (lf 1335443) (lf 3195235) (lf 1335443) (lf 1335443)) (node (lf 127005875298439) (lf 6420169582758764707864) (lf 127005875298439) (lf 127005875298439)) (node (lf 125907840344261) (lf 747687708499165220) (lf 125907840344261) (lf 125907840344261)) (node (lf 9076870068535266164902) (lf 1044936275599491104) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 9597722763) (lf 13423370312) (lf 9597722763) (lf 9597722763)) (node (lf 1581231) (lf 7527091322972686172188) (lf 1581231) (lf 1581231)) (node (lf 130305886871749) (lf 1130538759688732742) (lf 130305886871749) (lf 130305886871749)) (node (lf 9224480056519836713138) (lf 1153029269094957112) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10537345173) (lf 109962102112296) (lf 10537345173) (lf 10537345173)) (node (lf 7010591510958326464662) (lf 7379562420672666271798) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 14430036119) (lf 8707601867903835865096) (lf 14430036119) (lf 14430036119)) (lf 141304157438144)) (node (node (lf 237595) (lf 98966650126366) (lf 237595) (lf 237595)) (node (lf 8389140541) (lf 1130504671069667342) (lf 8389140541) (lf 8389140541)) (node (lf 15101305041) (lf 7674521152677973508110) (lf 15101305041) (lf 15101305041)) (lf 3359023))) (node (node (node (lf 11074084997) (lf 3408249) (lf 11074084997) (lf 11074084997)) (node (lf 10920940896786378440740) (lf 774702701744554008) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 1646665) (lf 140754334023716) (lf 1646665) (lf 1646665)) (node (lf 68726792429613) (lf 1044949469739221024) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 112711552835717) (lf 878287699444989976) (lf 112711552835717) (lf 112711552835717)) (node (lf 64324987297813) (lf 6420241643651337650206) (lf 64324987297813) (lf 64324987297813)) (node (lf 5436399631) (lf 1130538761970434152) (lf 5436399631) (lf 5436399631)) (node (lf 974963) (lf 9076689904751377694788) (lf 974963) (lf 974963))) (node (node (lf 47832446984211) (lf 1135014320561684532) (lf 47832446984211) (lf 47832446984211)) (node (lf 3825655833) (lf 698139315229851656) (lf 3825655833) (lf 3825655833)) (node (lf 761939) (lf 7674728314962298044424) (lf 761939) (lf 761939)) (lf 3178761)) (node (node (lf 990895282651873420) (lf 15033172008) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 1564735) (lf 1130504671472320532) (lf 1564735) (lf 1564735)) (node (lf 1990891) (lf 8781695092272004923406) (lf 1990891) (lf 1990891)) (lf 3375425))) (node (node (node (lf 2617434119) (lf 3441023) (lf 2617434119) (lf 2617434119)) (node (lf 90673421238057828838834188) (lf 9297969744653746339864) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 14027399367) (lf 882806692436803640) (lf 14027399367) (lf 14027399367)) (node (lf 909419) (lf 6789149506826970382372) (lf 909419) (lf 909419))) (node (node (lf 95667109314694) (lf 1008889885857701912) (lf 95667109314694) (lf 95667109314694)) (node (lf 134702859460773) (lf 900814488306286632) (lf 134702859460773) (lf 134702859460773)) (node (lf 7718232147) (lf 140754334695542) (lf 7718232147) (lf 7718232147)) (node (lf 7986913385) (lf 9076843028238220197958) (lf 7986913385) (lf 7986913385))) (node (node (lf 118209782210711) (lf 1008918479804039244) (lf 118209782210711) (lf 118209782210711)) (node (lf 864792845495992472) (lf 1130517864806744072) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 2056395) (lf 9076842994153359736840) (lf 2056395) (lf 2056395)) (lf 3211543)) (node (node (lf 53328528793625) (lf 117659421818926) (lf 53328528793625) (lf 53328528793625)) (node (lf 12819226783) (lf 1130512368188047382) (lf 12819226783) (lf 12819226783)) (node (lf 7852564517) (lf 1153055654958497812) (lf 7852564517) (lf 7852564517)) (lf 3293511)))) (node (node (node (node (lf 1106053) (lf 3359067) (lf 1106053) (lf 1106053)) (node (lf 1026919682631049378) (lf 138551351017536) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 1614019) (lf 138002668584992) (lf 1614019) (lf 1614019)) (node (lf 7986798631) (lf 1107975676205760544) (lf 7986798631) (lf 7986798631))) (node (node (lf 9740205152083657170950) (lf 13087653934) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 11142328850567594852390) (lf 9297870667660967264284) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 1053954476615417994) (lf 1130534361507938372) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 1941713) (lf 1153056755543883812) (lf 1941713) (lf 1941713))) (node (node (lf 83417800140907063963435012) (lf 878307491057238046) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 101717107957927) (lf 7084369473998944649260) (lf 101717107957927) (lf 101717107957927)) (node (lf 65426781003799) (lf 882780298318970888) (lf 65426781003799) (lf 65426781003799)) (node (lf 9445872513899808129212) (lf 9076897092324469669996) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 84122774184073) (lf 95667980976156) (lf 84122774184073) (lf 84122774184073)) (node (lf 2056383) (lf 1130531059214909452) (lf 2056383) (lf 2056383)) (node (lf 15101321431) (lf 7674593209172499939340) (lf 15101321431) (lf 15101321431)) (lf 3162407))) (node (node (node (lf 872488965) (lf 3342691) (lf 872488965) (lf 872488965)) (node (lf 1035927981061849222) (lf 7526974227183351070744) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1630279) (lf 891802896575283236) (lf 1630279) (lf 1630279)) (node (lf 15638257865) (lf 936856480001851424) (lf 15638257865) (lf 15638257865))) (node (node (lf 13624270987) (lf 14362001443) (lf 13624270987) (lf 13624270987)) (node (lf 3691421747) (lf 7896071240443822080028) (lf 3691421747) (lf 3691421747)) (node (lf 130306155323589) (lf 1130531063778312272) (lf 130306155323589) (lf 130306155323589)) (node (lf 8389566565) (lf 8560226100085774745656) (lf 8389566565) (lf 8389566565))) (node (node (lf 99516339626117) (lf 117653516083240) (lf 99516339626117) (lf 99516339626117)) (node (lf 9076653869361651826838) (lf 7896107283534492270646) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9076798001593970114710) (lf 8560036922513145774088) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3219847)) (node (node (lf 1302683) (lf 112160789856286) (lf 1302683) (lf 1302683)) (node (lf 4094009373) (lf 1044920335231418382) (lf 4094009373) (lf 4094009373)) (node (lf 843811) (lf 936826793187606542) (lf 843811) (lf 843811)) (lf 3522863))) (node (node (node (lf 13221601413) (lf 3187075) (lf 13221601413) (lf 13221601413)) (node (lf 11745468587) (lf 6420241640352802766872) (lf 11745468587) (lf 11745468587)) (node (lf 57729796874311) (lf 891803996086911014) (lf 57729796874311) (lf 57729796874311)) (node (lf 16980484331) (lf 140751447654432) (lf 16980484331) (lf 16980484331))) (node (node (lf 918828891447050372) (lf 783709901133471768) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 93091568025198314593222676) (lf 7527055295275178770462) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 1504246260973486094) (lf 1099008061853302892) (lf 1504246260973486094) (lf 1504246260973486094)) (node (lf 974903) (lf 9076734940747651481668) (lf 974903) (lf 974903))) (node (node (lf 84023517546404981246148614) (lf 1135014320695902262) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 31339638497305) (lf 85221278220296) (lf 31339638497305) (lf 31339638497305)) (node (lf 1558296054108602394) (lf 1153029265873731592) (lf 1558296054108602394) (lf 1558296054108602394)) (lf 3293449)) (node (node (lf 10551816850933027127318) (lf 100067101294636) (lf 10551816850933027127318) (lf 10551816850933027127318)) (node (lf 532543) (lf 1130531059751780372) (lf 532543) (lf 532543)) (node (lf 1990819) (lf 1044916484389994516) (lf 1990819) (lf 1990819)) (lf 3506497))) (node (node (node (lf 10134560903) (lf 112163272884259) (lf 10134560903) (lf 10134560903)) (node (lf 15906218155) (lf 7527136356769936703512) (lf 15906218155) (lf 15906218155)) (node (lf 13490512009) (lf 936849887965347896) (lf 13490512009) (lf 13490512009)) (node (lf 909359) (lf 1153012775078117412) (lf 909359) (lf 909359))) (node (node (lf 1204243) (lf 711654507528044572) (lf 1204243) (lf 1204243)) (node (lf 9002857885867424759956) (lf 900818886352863272) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1728659) (lf 7305541231908302716936) (lf 1728659) (lf 1728659)) (node (lf 206716105818216) (lf 9076870049835984470086) (lf 206716105818216) (lf 206716105818216))) (node (node (lf 7896026205551489900690) (lf 85772107743256) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 516157) (lf 1130533257969762312) (lf 516157) (lf 516157)) (node (lf 6510321741) (lf 9076861008551869251592) (lf 6510321741) (lf 6510321741)) (lf 3522841)) (node (node (lf 53330676293661) (lf 105565196386356) (lf 53330676293661) (lf 53330676293661)) (node (lf 11806208975238779568160) (lf 1062934734277804054) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 15638241445) (lf 1062931982679539734) (lf 15638241445) (lf 15638241445)) (lf 3391821)))) (node (node (node (node (lf 1597573) (lf 3318163) (lf 1597573) (lf 1597573)) (node (lf 1368103) (lf 138551887888456) (lf 1368103) (lf 1368103)) (node (lf 1613893) (lf 138004547862560) (lf 1613893) (lf 1613893)) (node (lf 15638257863) (lf 936839987327189024) (lf 15638257863) (lf 15638257863))) (node (node (lf 109960357789828) (lf 12215148598) (lf 109960357789828) (lf 109960357789828)) (node (lf 12819226791) (lf 7084324429206577840156) (lf 12819226791) (lf 12819226791)) (node (lf 59928820162573) (lf 140754334285892) (lf 59928820162573) (lf 59928820162573)) (node (lf 2105553) (lf 1153022670817132582) (lf 2105553) (lf 2105553))) (node (node (lf 86321931657363) (lf 963857187447791646) (lf 86321931657363) (lf 86321931657363)) (node (lf 105015777091735) (lf 7896026214343152943150) (lf 105015777091735) (lf 105015777091735)) (node (lf 1540295949585891350) (lf 1062924286098145288) (lf 1540295949585891350) (lf 1540295949585891350)) (lf 210014640652350)) (node (node (lf 10268893321) (lf 109961632350236) (lf 10268893321) (lf 10268893321)) (node (lf 1400987) (lf 140754333827084) (lf 1400987) (lf 1400987)) (node (lf 53332555735073) (lf 1153030365653811212) (lf 53332555735073) (lf 53332555735073)) (lf 3326247))) (node (node (node (lf 1409392645) (lf 3342697) (lf 1409392645) (lf 1409392645)) (node (lf 57727112241189) (lf 6346391613663047041048) (lf 57727112241189) (lf 57727112241189)) (node (lf 98531217821732469624815622) (lf 1044925283906158628) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7449960491) (lf 140750642249760) (lf 7449960491) (lf 7449960491))) (node (node (lf 42333143932939) (lf 15033172003) (lf 42333143932939) (lf 42333143932939)) (node (lf 16308936883) (lf 7896125283639350624284) (lf 16308936883) (lf 16308936883)) (node (lf 130306960629901) (lf 1130537660848177232) (lf 130306960629901) (lf 130306960629901)) (node (lf 139104664576181) (lf 1153049060304551992) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 6641530511650192507012) (lf 864786790262095907) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 31339772813353) (lf 9298077853035035983936) (lf 31339772813353) (lf 31339772813353)) (node (lf 15101255881) (lf 7231952413996934955016) (lf 15101255881) (lf 15101255881)) (lf 3326211)) (node (node (lf 18143888187405) (lf 11543085096) (lf 18143888187405) (lf 18143888187405)) (node (lf 12953559197) (lf 1071941932995690510) (lf 12953559197) (lf 12953559197)) (node (lf 1925349) (lf 140747018076174) (lf 1925349) (lf 1925349)) (lf 3424565))) (node (node (node (lf 1105927) (lf 3416479) (lf 1105927) (lf 1105927)) (node (lf 8633859947400709554314) (lf 7895981166252251250712) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 44535120437257) (lf 1044926383417786406) (lf 44535120437257) (lf 44535120437257)) (node (lf 15906676941) (lf 140753058463776) (lf 15906676941) (lf 15906676941))) (node (node (lf 2080497675) (lf 864774695835664408) (lf 2080497675) (lf 2080497675)) (node (lf 134702322573477) (lf 7527091324072197799966) (lf 134702322573477) (lf 134702322573477)) (node (lf 6510223437) (lf 140754334613612) (lf 6510223437) (lf 6510223437)) (node (lf 7986667575) (lf 1153049061109858372) (lf 7986667575) (lf 7986667575))) (node (node (lf 118208171548823) (lf 1008911876090257472) (lf 118208171548823) (lf 118208171548823)) (node (lf 4362543145) (lf 747682759421771784) (lf 4362543145) (lf 4362543145)) (node (lf 1810587) (lf 9076689871766028861448) (lf 1810587) (lf 1810587)) (lf 3195149)) (node (node (lf 999886538786652302) (lf 117659287601196) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 4228243487) (lf 1130538756333289492) (lf 4228243487) (lf 4228243487)) (node (lf 7315726437) (lf 7231952420594004721684) (lf 7315726437) (lf 7315726437)) (lf 3195205))) (node (node (node (lf 11208351879) (lf 10469531676) (lf 11208351879) (lf 11208351879)) (node (lf 15906218149) (lf 7896107267041817853976) (lf 15906218149) (lf 15906218149)) (node (lf 114912455598217) (lf 1062950677531951160) (lf 114912455598217) (lf 114912455598217)) (node (lf 16040960233) (lf 7674728330355460833316) (lf 16040960233) (lf 16040960233))) (node (node (lf 10134659219) (lf 900827138327379996) (lf 10134659219) (lf 10134659219)) (node (lf 1499191) (lf 963870381587218472) (lf 1499191) (lf 1499191)) (node (lf 2007251) (lf 5534662808028219293704) (lf 2007251) (lf 2007251)) (node (lf 2072827) (lf 1153049061915164752) (lf 2072827) (lf 2072827))) (node (node (lf 1253401) (lf 95667712540696) (lf 1253401) (lf 1253401)) (node (lf 516139) (lf 1130538755527983112) (lf 516139) (lf 516139)) (node (lf 6241755165) (lf 9076437672385918910476) (lf 6241755165) (lf 6241755165)) (lf 3490077)) (node (node (lf 352291) (lf 123157382692916) (lf 352291) (lf 352291)) (node (lf 12953575609) (lf 140754333909014) (lf 12953575609) (lf 12953575609)) (node (lf 16443547845) (lf 9076626829067826954262) (lf 16443547845) (lf 16443547845)) (lf 3359055)))) (node (node (node (node (lf 1597575) (lf 3490145) (lf 1597575) (lf 1597575)) (node (lf 88859811120682653817520134) (lf 123159664394326) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 97926681079912863791333380) (lf 135250333057056) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16040911015) (lf 140748628738080) (lf 16040911015) (lf 16040911015))) (node (node (lf 1138699) (lf 12885450816) (lf 1138699) (lf 1138699)) (node (lf 96218744414351) (lf 7527055294175667142684) (lf 96218744414351) (lf 96218744414351)) (node (lf 100344827939107644646129676) (lf 1062958374113345606) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 7852679219) (lf 9076861025044543668262) (lf 7852679219) (lf 7852679219))) (node (node (lf 10537312403) (lf 1134993975838007326) (lf 10537312403) (lf 10537312403)) (node (lf 135802102669463) (lf 9298077843139431333934) (lf 135802102669463) (lf 135802102669463)) (node (lf 14967038151) (lf 6125057697579801018376) (lf 14967038151) (lf 14967038151)) (lf 17249050849)) (node (node (lf 12416393365) (lf 138548935098396) (lf 12416393365) (lf 12416393365)) (node (lf 1548349) (lf 738675560569667598) (lf 1548349) (lf 1548349)) (node (lf 1585320401323032608) (lf 8707908114877520871436) (lf 1585320401323032608) (lf 1585320401323032608)) (lf 3440941))) (node (node (node (lf 4630683653) (lf 3285391) (lf 4630683653) (lf 4630683653)) (node (lf 31338833158153) (lf 7084261376612771282968) (lf 31338833158153) (lf 31338833158153)) (node (lf 963880284776317062) (lf 1130534359360454692) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 16040943787) (lf 1071965570347876384) (lf 16040943787) (lf 16040943787))) (node (node (lf 95118293049483) (lf 16912449571) (lf 95118293049483) (lf 95118293049483)) (node (lf 64324987412517) (lf 864777994169024542) (lf 64324987412517) (lf 64324987412517)) (node (lf 8707854109071898132620) (lf 1130533264412213352) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16980549813) (lf 1153056756886061112) (lf 16980549813) (lf 16980549813))) (node (node (lf 30238650343447) (lf 900827139937992756) (lf 30238650343447) (lf 30238650343447)) (node (lf 35737953558553) (lf 137997836312584) (lf 35737953558553) (lf 35737953558553)) (node (lf 1843353) (lf 8707691939896383438856) (lf 1843353) (lf 1843353)) (lf 3482023)) (node (node (lf 103914386137229) (lf 12885426216) (lf 103914386137229) (lf 103914386137229)) (node (lf 16980091061) (lf 140754333843470) (lf 16980091061) (lf 16980091061)) (node (lf 1925351) (lf 8781532962685419290638) (lf 1925351) (lf 1925351)) (lf 3359035))) (node (node (node (lf 4764803079) (lf 3539325) (lf 4764803079) (lf 4764803079)) (node (lf 11068316684945203691532) (lf 7527055291976643887128) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 114912455614661) (lf 1130534359494672422) (lf 114912455614661) (lf 114912455614661)) (node (lf 139104127590605) (lf 140753461166112) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 96217938911371) (lf 918841536568459288) (lf 96217938911371) (lf 96217938911371)) (node (lf 101716973625493) (lf 9298023791147809767454) (lf 101716973625493) (lf 101716973625493)) (node (lf 15101206733) (lf 140754334629998) (lf 15101206733) (lf 15101206733)) (node (lf 135805928128694) (lf 8707800060372300988486) (lf 135805928128694) (lf 135805928128694))) (node (node (lf 118208171532435) (lf 963880284506996808) (lf 118208171532435) (lf 118208171532435)) (node (lf 101717107974297) (lf 1130511267736879112) (lf 101717107974297) (lf 101717107974297)) (node (lf 1826971) (lf 9076734907762302648328) (lf 1826971) (lf 1826971)) (lf 3162383)) (node (node (lf 18144022470681) (lf 100067235512366) (lf 18144022470681) (lf 18144022470681)) (node (lf 12953575599) (lf 747682760361295894) (lf 12953575599) (lf 12953575599)) (node (lf 7852630117) (lf 8707908119275567382548) (lf 7852630117) (lf 7852630117)) (lf 3342661))) (node (node (node (lf 13356032135) (lf 13087522846) (lf 13356032135) (lf 13356032135)) (node (lf 130303739076749) (lf 9298122867041077215256) (lf 130303739076749) (lf 130303739076749)) (node (lf 14027399305) (lf 1130537659237564472) (lf 14027399305) (lf 14027399305)) (node (lf 17248936145) (lf 8781587017975575740452) (lf 17248936145) (lf 17248936145))) (node (node (lf 7748434236364146507923) (lf 963877533110681628) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 65424767508503) (lf 1008916274136809512) (lf 65424767508503) (lf 65424767508503)) (node (lf 2007261) (lf 8707529810309797806088) (lf 2007261) (lf 2007261)) (node (lf 1711436585662906428) (lf 1153052360450097232) (lf 1711436585662906428) (lf 1711436585662906428))) (node (node (lf 18143619768329) (lf 109961363914776) (lf 18143619768329) (lf 18143619768329)) (node (lf 1564861) (lf 1130484879725854732) (lf 1564861) (lf 1564861)) (node (lf 16980386013) (lf 936825693675978764) (lf 16980386013) (lf 16980386013)) (lf 3490079)) (node (node (lf 1400995) (lf 112162400469046) (lf 1400995) (lf 1400995)) (node (lf 17248559293) (lf 137999849668640) (lf 17248559293) (lf 17248559293)) (node (lf 7449944167) (lf 8707908120375079010326) (lf 7449944167) (lf 7449944167)) (lf 3277139))))) (node (node (node (node (node (lf 155659) (lf 3424599) (lf 155659) (lf 155659)) (node (lf 88255274378863047984037892) (lf 112163071557696) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 581699) (lf 108862053597216) (lf 581699) (lf 581699)) (node (lf 7449927751) (lf 936838887815544864) (lf 7449927751) (lf 7449927751))) (node (node (lf 9740205143286557491204) (lf 13087637548) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 34637770711055) (lf 7084261378811794538524) (lf 34637770711055) (lf 34637770711055)) (node (lf 15772262603) (lf 1130531062973005892) (lf 15772262603) (lf 15772262603)) (node (lf 1941737) (lf 1153049058962374692) (lf 1941737) (lf 1941737))) (node (node (lf 29139004497941) (lf 810734798842003486) (lf 29139004497941) (lf 29139004497941)) (node (lf 93696104730989123407855638) (lf 7084333445201925619756) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 16443285653) (lf 738665108095631368) (lf 16443285653) (lf 16443285653)) (node (lf 9445872513900345131228) (lf 1153055660595642472) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 31338296188937) (lf 86871887822876) (lf 31338296188937) (lf 31338296188937)) (node (lf 1564851) (lf 1130504670935449612) (lf 1564851) (lf 1564851)) (node (lf 16980353229) (lf 7674584201973245181964) (lf 16980353229) (lf 16980353229)) (lf 3260709))) (node (node (node (lf 1597587) (lf 3228003) (lf 1597587) (lf 1597587)) (node (lf 819750800901554310) (lf 6641530511643681980440) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 112713432342661) (lf 1130494776941264932) (lf 112713432342661) (lf 112713432342661)) (node (lf 1908841) (lf 1107986671322202144) (lf 1908841) (lf 1908841))) (node (node (lf 11476770955) (lf 13691543628) (lf 11476770955) (lf 11476770955)) (node (lf 1581229) (lf 9297978754052024352796) (lf 1581229) (lf 1581229)) (node (lf 112713566560397) (lf 140750777180230) (lf 112713566560397) (lf 112713566560397)) (node (lf 2007157) (lf 7674737348549831868472) (lf 2007157) (lf 2007157))) (node (node (lf 99516071190661) (lf 109964249595944) (lf 99516071190661) (lf 99516071190661)) (node (lf 9076653869361651925158) (lf 7527136373262611120182) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 16577650839) (lf 8781388844198808289288) (lf 16577650839) (lf 16577650839)) (lf 3162371)) (node (node (lf 253979) (lf 100066161770526) (lf 253979) (lf 253979)) (node (lf 4094074925) (lf 1130511268139532302) (lf 4094074925) (lf 4094074925)) (node (lf 17248821469) (lf 8781325797102559870990) (lf 17248821469) (lf 17248821469)) (lf 3408175))) (node (node (node (lf 13221568645) (lf 3424633) (lf 13221568645) (lf 13221568645)) (node (lf 1400875) (lf 810731499300388888) (lf 1400875) (lf 1400875)) (node (lf 44535120453701) (lf 828753601303609382) (lf 44535120453701) (lf 44535120453701)) (node (lf 68726792233005) (lf 1071971067906097184) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 112711552966797) (lf 734173610880778264) (lf 112711552966797) (lf 112711552966797)) (node (lf 93089501971846011145191444) (lf 6715389548831227346974) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 7449747471) (lf 140754334580840) (lf 7449747471) (lf 7449747471)) (node (lf 7986896983) (lf 1153030369411907652) (lf 7986896983) (lf 7986896983))) (node (node (lf 47832447049751) (lf 864791188510081078) (lf 47832447049751) (lf 47832447049751)) (node (lf 35737953542185) (lf 1130484879457419272) (lf 35737953542185) (lf 35737953542185)) (node (lf 761931) (lf 8560172030501967134728) (lf 761931) (lf 761931)) (lf 3211529)) (node (node (lf 8117414155484147122316) (lf 16912449576) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 4362592311) (lf 1130511268542185492) (lf 4362592311) (lf 4362592311)) (node (lf 1925315) (lf 9076861011850404134926) (lf 1925315) (lf 1925315)) (lf 3408193))) (node (node (node (lf 4764917767) (lf 3473791) (lf 4764917767) (lf 4764917767)) (node (lf 11068532865973856010252) (lf 7084369463003828371480) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 128107132035271) (lf 1130511270958104632) (lf 128107132035271) (lf 128107132035271)) (node (lf 7449960495) (lf 7674593222366639472676) (lf 7449960495) (lf 7449960495))) (node (node (lf 95668115988618) (lf 1008913529116033048) (lf 95668115988618) (lf 95668115988618)) (node (lf 134702322458773) (lf 900815587817930792) (lf 134702322458773) (lf 134702322458773)) (node (lf 12470512451469747699730) (lf 5460866824533992112136) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 7986913337) (lf 1153049061244076102) (lf 7986913337) (lf 7986913337))) (node (node (lf 118209782145159) (lf 1008923977362178134) (lf 118209782145159) (lf 118209782145159)) (node (lf 101717040857240) (lf 1044920334828765192) (lf 101717040857240) (lf 101717040857240)) (node (lf 1663131) (lf 1153049057083326472) (lf 1663131) (lf 1663131)) (lf 3277079)) (node (node (lf 53330676293663) (lf 123156980039726) (lf 53330676293663) (lf 53330676293663)) (node (lf 1581121) (lf 1130517865746268182) (lf 1581121) (lf 1581121)) (node (lf 6778560549) (lf 891795194289324054) (lf 6778560549) (lf 6778560549)) (lf 3342663)))) (node (node (node (node (lf 1138821) (lf 3391835) (lf 1138821) (lf 1138821)) (node (lf 1026915284114751620) (lf 112163608428616) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1630403) (lf 127553751547936) (lf 1630403) (lf 1630403)) (node (lf 6912794663) (lf 140748494503968) (lf 6912794663) (lf 6912794663))) (node (node (lf 9740205152083657170948) (lf 12080930868) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 11142328850567594852366) (lf 810733698323644444) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 1679437) (lf 1130537660042870852) (lf 1679437) (lf 1679437)) (node (lf 17248886993) (lf 8560118003799113007142) (lf 17248886993) (lf 17248886993))) (node (node (lf 10182836931263069331474) (lf 900827138461597726) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 101717107957911) (lf 7527172396562072010796) (lf 101717107957911) (lf 101717107957911)) (node (lf 65426780905495) (lf 891787497707929608) (lf 65426780905495) (lf 65426780905495)) (node (lf 9335178535360133824700) (lf 1153056760375722092) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 101715094462613) (lf 98966515908636) (lf 101715094462613) (lf 101715094462613)) (node (lf 1466539) (lf 1062934733606715404) (lf 1466539) (lf 1466539)) (node (lf 15101321375) (lf 1153012773467504652) (lf 15101321375) (lf 15101321375)) (lf 3211559))) (node (node (node (lf 1409359877) (lf 3178857) (lf 1409359877) (lf 1409359877)) (node (lf 8486322024707295297670) (lf 7895909108658213191704) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 5839069255) (lf 1130512369127571492) (lf 5839069255) (lf 5839069255)) (node (lf 15638241481) (lf 1044942872669356064) (lf 15638241481) (lf 15638241481))) (node (node (lf 7453250302387237781643) (lf 14362632278) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 92487031301390908245950482) (lf 8265006121918684200988) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 114912724033677) (lf 1062963871671484496) (lf 114912724033677) (lf 114912724033677)) (node (lf 8389566517) (lf 1153035866164822072) (lf 8389566517) (lf 8389566517))) (node (node (lf 10537312389) (lf 138551552344104) (lf 10537312389) (lf 10537312389)) (node (lf 9076653868811560468630) (lf 7896125297933001785398) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1843415) (lf 8707610875103090622472) (lf 1843415) (lf 1843415)) (lf 3260675)) (node (node (lf 1269907) (lf 117658348077086) (lf 1269907) (lf 1269907)) (node (lf 8389107757) (lf 1130531059349127182) (lf 8389107757) (lf 8389107757)) (node (lf 876611) (lf 1044913185855111182) (lf 876611) (lf 876611)) (lf 3277107))) (node (node (node (lf 11074183301) (lf 3219847) (lf 11074183301) (lf 11074183301)) (node (lf 11745452171) (lf 6641602569237720039448) (lf 11745452171) (lf 11745452171)) (node (lf 44535120453641) (lf 1130512369261789222) (lf 44535120453641) (lf 44535120453641)) (node (lf 15906726093) (lf 1062977062656868384) (lf 15906726093) (lf 15906726093))) (node (node (lf 918828892453707914) (lf 819738698689306648) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 101716973740197) (lf 9297942726354516951070) (lf 101716973740197) (lf 101716973740197)) (node (lf 1504262754050588686) (lf 1130537662727225452) (lf 1504262754050588686) (lf 1504262754050588686)) (node (lf 7986798679) (lf 1153035866970128452) (lf 7986798679) (lf 7986798679))) (node (node (lf 87421443301523) (lf 918839882200670272) (lf 87421443301523) (lf 87421443301523)) (node (lf 3825639465) (lf 137997836353544) (lf 3825639465) (lf 3825639465)) (node (lf 1827037) (lf 7674737322161552801800) (lf 1827037) (lf 1827037)) (lf 3326217)) (node (node (lf 10551816850933027127310) (lf 105564659515436) (lf 10551816850933027127310) (lf 10551816850933027127310)) (node (lf 4228309039) (lf 1062934734143586324) (lf 4228309039) (lf 4228309039)) (node (lf 1597603) (lf 1062930883167911956) (lf 1597603) (lf 1597603)) (lf 3522881))) (node (node (node (lf 11208302727) (lf 10201096216) (lf 11208302727) (lf 11208302727)) (node (lf 130303739125901) (lf 7896071238244798824472) (lf 130303739125901) (lf 130303739125901)) (node (lf 128106595147913) (lf 1130517868027969592) (lf 128106595147913) (lf 128106595147913)) (node (lf 16040943791) (lf 7674674287159932289060) (lf 16040943791) (lf 16040943791))) (node (node (lf 1543675923) (lf 878288799225069596) (lf 1543675923) (lf 1543675923)) (node (lf 9002839869819446395028) (lf 864791188308672552) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 16309215443) (lf 7674476113383164837896) (lf 16309215443) (lf 16309215443)) (node (lf 206716105818168) (lf 1153056757825585222) (lf 206716105818168) (lf 206716105818168))) (node (node (lf 7896026202252887867526) (lf 86871619387416) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 499763) (lf 1071941932593037320) (lf 499763) (lf 499763)) (node (lf 8389402717) (lf 1153051256106614792) (lf 8389402717) (lf 8389402717)) (lf 3375389)) (node (node (lf 53330676293657) (lf 109963242962996) (lf 53330676293657) (lf 53330676293657)) (node (lf 1441187619047702560) (lf 1071941933532561430) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 16443613413) (lf 1107967979624333334) (lf 16443613413) (lf 16443613413)) (lf 3457357)))) (node (node (node (node (lf 1138823) (lf 3375457) (lf 1138823) (lf 1138823)) (node (lf 30239724216359) (lf 117661435084876) (lf 30239724216359) (lf 30239724216359)) (node (lf 55530505150469) (lf 130852286480416) (lf 55530505150469) (lf 55530505150469)) (node (lf 15638257831) (lf 1044926379994693664) (lf 15638257831) (lf 15638257831))) (node (node (lf 900803497552822404) (lf 13087719478) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 11745419407) (lf 7527046286976412385308) (lf 11745419407) (lf 11745419407)) (node (lf 59928551661581) (lf 1130517868967493702) (lf 59928551661581) (lf 59928551661581)) (node (lf 1153052362330144976) (lf 1153035864956862502) (lf 1153052362330144976) (lf 1153052362330144976))) (node (node (lf 99516071190675) (lf 963877533244899358) (lf 99516071190675) (lf 99516071190675)) (node (lf 135802505339063) (lf 7527136368864564609070) (lf 135802505339063) (lf 135802505339063)) (node (lf 1540295949585793046) (lf 1098953083653980168) (lf 1540295949585793046) (lf 1540295949585793046)) (lf 25636552766)) (node (node (lf 12416393367) (lf 112160655638556) (lf 12416393367) (lf 12416393367)) (node (lf 2056363) (lf 698140415144149006) (lf 2056363) (lf 2056363)) (node (lf 193520556802128) (lf 8560226075896518934540) (lf 193520556802128) (lf 193520556802128)) (lf 3457321))) (node (node (node (lf 2483134469) (lf 3178861) (lf 2483134469) (lf 2483134469)) (node (lf 31338833174537) (lf 6420178589958019465240) (lf 31338833174537) (lf 31338833174537)) (node (lf 127008023060679) (lf 1130531060825522212) (lf 127008023060679) (lf 127008023060679)) (node (lf 16040960235) (lf 936857579513495584) (lf 16040960235) (lf 16040960235))) (node (node (lf 42334217805837) (lf 15033720928) (lf 42334217805837) (lf 42334217805837)) (node (lf 12282388627) (lf 9298077833243826683932) (lf 12282388627) (lf 12282388627)) (node (lf 8707854109071898132676) (lf 1130538760359821392) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16443662517) (lf 9076861034940148318264) (lf 16443662517) (lf 16443662517))) (node (node (lf 1237015) (lf 963865983540813870) (lf 1237015) (lf 1237015)) (node (lf 31339772813337) (lf 9298077857433082495048) (lf 31339772813337) (lf 31339772813337)) (node (lf 15101255833) (lf 7305739390291907379208) (lf 15101255833) (lf 15101255833)) (lf 3350935)) (node (node (lf 85837127663781805736280084) (lf 11677319208) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 16980123837) (lf 1130534357884059662) (lf 16980123837) (lf 16980123837)) (node (lf 1990885) (lf 7674584203072756809742) (lf 1990885) (lf 1990885)) (lf 3473717))) (node (node (node (lf 1006706695) (lf 3441021) (lf 1006706695) (lf 1006706695)) (node (lf 1417261) (lf 9297933715856727310360) (lf 1417261) (lf 1417261)) (node (lf 57729259970569) (lf 1130531060959739942) (lf 57729259970569) (lf 57729259970569)) (node (lf 16980484301) (lf 1108015258624950304) (lf 16980484301) (lf 16980484301))) (node (node (lf 3154239499) (lf 878307490654584856) (lf 3154239499) (lf 3154239499)) (node (lf 103916265447589) (lf 9297978755151535980574) (lf 103916265447589) (lf 103916265447589)) (node (lf 6510223433) (lf 1130537662861443182) (lf 6510223433) (lf 6510223433)) (node (lf 135805189939383) (lf 9076861041537218084932) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 100615582834823) (lf 918844280247222307) (lf 100615582834823) (lf 100615582834823)) (node (lf 4362543129) (lf 1130494775062216712) (lf 4362543129) (lf 4362543129)) (node (lf 1827027) (lf 1153030365385375752) (lf 1827027) (lf 1827027)) (lf 3244301)) (node (node (lf 999903581552459926) (lf 123156845821996) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 516143) (lf 140747891441684) (lf 516143) (lf 516143)) (node (lf 7852597349) (lf 1153022669609173012) (lf 7852597349) (lf 7852597349)) (lf 3227973))) (node (node (node (lf 13355835527) (lf 13087506460) (lf 13355835527) (lf 13355835527)) (node (lf 12684992653) (lf 9298059816646293913624) (lf 12684992653) (lf 12684992653)) (node (lf 15638012101) (lf 1130533261190987832) (lf 15638012101) (lf 15638012101)) (node (lf 1958125) (lf 7674737337554715590692) (lf 1958125) (lf 1958125))) (node (node (lf 12013707411) (lf 918820090991370268) (lf 12013707411) (lf 12013707411)) (node (lf 31339772796967) (lf 900825483422728232) (lf 31339772796967) (lf 31339772796967)) (node (lf 1728661) (lf 7305550239107557474312) (lf 1728661) (lf 1728661)) (node (lf 2056435) (lf 9003074071839315427408) (lf 2056435) (lf 2056435))) (node (node (lf 18143619768341) (lf 98966247473176) (lf 18143619768341) (lf 18143619768341)) (node (lf 516123) (lf 140747891343368) (lf 516123) (lf 516123)) (node (lf 8389369885) (lf 5534689831825006821388) (lf 8389369885) (lf 8389369885)) (lf 3522845)) (node (node (lf 417827) (lf 138550545711156) (lf 417827) (lf 417827)) (node (lf 17248559295) (lf 90170355646496) (lf 17248559295) (lf 17248559295)) (node (lf 16443547813) (lf 8707745990788493377558) (lf 16443547813) (lf 16443547813)) (lf 3408207)))) (node (node (node (node (lf 1204363) (lf 3514795) (lf 1204363) (lf 1204363)) (node (lf 88859811120685952352403462) (lf 138552827412566) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 11953940559313576148996) (lf 138005219033120) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 16577781959) (lf 882806686598234144) (lf 16577781959) (lf 16577781959))) (node (node (lf 1006739467) (lf 13087801408) (lf 1006739467) (lf 1006739467)) (node (lf 8781505959233624260750) (lf 7895990175650529263644) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 114912724082885) (lf 1130533262130511942) (lf 114912724082885) (lf 114912724082885)) (node (lf 7986896947) (lf 9076870032243798425638) (lf 7986896947) (lf 7986896947))) (node (node (lf 12147925139) (lf 1135014319085289502) (lf 12147925139) (lf 12147925139)) (node (lf 100617327796375) (lf 7527136372163099492404) (lf 100617327796375) (lf 100617327796375)) (node (lf 16577716439) (lf 6789140484234552836104) (lf 16577716439) (lf 16577716439)) (lf 17249050817)) (node (node (lf 12416393353) (lf 10603528222) (lf 12416393353) (lf 12416393353)) (node (lf 4362575925) (lf 747682759824424974) (lf 4362575925) (lf 4362575925)) (node (lf 193520556703776) (lf 9076861010750892507148) (lf 193520556703776) (lf 193520556703776)) (lf 3457325))) (node (node (node (lf 4630814725) (lf 3482023) (lf 4630814725) (lf 4630814725)) (node (lf 57728185999397) (lf 7526983234382605828120) (lf 57728185999397) (lf 57728185999397)) (node (lf 1035937878814244998) (lf 1130537657895387172) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 9224444023324234301610) (lf 1098987168514752544) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 112710479093899) (lf 16912769148) (lf 112710479093899) (lf 112710479093899)) (node (lf 31339638464533) (lf 900806791724859422) (lf 31339638464533) (lf 31339638464533)) (node (lf 8707854107422429315212) (lf 1071984265065775208) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16443547829) (lf 7674737355146901635140) (lf 16443547829) (lf 16443547829))) (node (node (lf 47830836387863) (lf 963869287243235380) (lf 47830836387863) (lf 47830836387863)) (node (lf 4362543159) (lf 1130480481410842632) (lf 4362543159) (lf 4362543159)) (node (lf 1646745) (lf 9076626821371245559816) (lf 1646745) (lf 1646745)) (lf 3514795)) (node (node (lf 846763051944411276) (lf 13422362664) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 12684992669) (lf 698140415546802196) (lf 12684992669) (lf 12684992669)) (node (lf 1990887) (lf 8781587005880947834894) (lf 1990887) (lf 1990887)) (lf 3391803))) (node (node (node (lf 1543626759) (lf 3359103) (lf 1543626759) (lf 1543626759)) (node (lf 11068532865973856059428) (lf 9297942723055982067736) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 13490512069) (lf 1130537658029604902) (lf 13490512069) (lf 13490512069)) (node (lf 139104127393965) (lf 1108019656671526944) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 96217938911367) (lf 963859940656201752) (lf 96217938911367) (lf 96217938911367)) (node (lf 134702591025317) (lf 9298059819944828796958) (lf 134702591025317) (lf 134702591025317)) (node (lf 15101206729) (lf 1130538762775740532) (lf 15101206729) (lf 15101206729)) (node (lf 1112522164304265398) (lf 9076734941847163109446) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 118209782145171) (lf 1008916280780783688) (lf 118209782145171) (lf 118209782145171)) (node (lf 106115288719513) (lf 891797947497889800) (lf 106115288719513) (lf 106115288719513)) (node (lf 1728715) (lf 1153035862943596552) (lf 1728715) (lf 1728715)) (lf 3277077)) (node (node (lf 35736342749213) (lf 105564793733166) (lf 35736342749213) (lf 35736342749213)) (node (lf 12953575583) (lf 1130504671606538262) (lf 12953575583) (lf 12953575583)) (node (lf 7315693637) (lf 9076843000750429503508) (lf 7315693637) (lf 7315693637)) (lf 3162439))) (node (node (node (lf 1122313) (lf 1335336) (lf 1122313) (lf 1122313)) (node (lf 8707709974640019669132) (lf 711654505716105244) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 128107132035209) (lf 1130538758749208632) (lf 128107132035209) (lf 128107132035209)) (node (lf 2105583) (lf 9002947946860493013028) (lf 2105583) (lf 2105583))) (node (node (lf 1220629) (lf 1008913529384468508) (lf 1220629) (lf 1220629)) (node (lf 65424633258007) (lf 1135017065582231592) (lf 65424633258007) (lf 65424633258007)) (node (lf 1810581) (lf 675614713043927048) (lf 1810581) (lf 1810581)) (node (lf 1711436585126035516) (lf 1153056758496673872) (lf 1711436585126035516) (lf 1711436585126035516))) (node (node (lf 31337759301641) (lf 112160387203096) (lf 31337759301641) (lf 31337759301641)) (node (lf 1548467) (lf 85221546655756) (lf 1548467) (lf 1548467)) (node (lf 15101304989) (lf 1044912086343483404) (lf 15101304989) (lf 15101304989)) (lf 3522847)) (node (node (lf 1466531) (lf 117659958689846) (lf 1466531) (lf 1466531)) (node (lf 17248559289) (lf 101165472088096) (lf 17248559289) (lf 17248559289)) (node (lf 7986815079) (lf 9076861016248450646038) (lf 7986815079) (lf 7986815079)) (lf 3293523))))))
set_option maxRecDepth 524288 in
private def p29637 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1dee3b8877aa0ff09441cd4ff99ff21f5283ec1f30c1a0c0c10e507b8c2a10fe207846b087d41e614b90779cfa41d62658db6a0e739fc838c6a10db141be0f9860f04393e9630b8fa4a0db052400581c9013a03540758db6a0d7149c2df5069830e381a7facff50869419e0cf8098a0cb142c2df426b84ee09ac1cd5063902a1e4a290c559096d146e290851b0ad1418613b81bd2051417e03e8f34a0bb101403384490a1e414682790510299416e02c814d0006022a82cc17d1c0d415e181903ea0ab176473a5053880e10d40a59051a07a1f8a827c60b0a1e10d2826c8150e993f7e0ca8fde865b187c038844086570cac1c3832ca0970104370504980be072c0a550478bd218c27edc1f11fb540fe0f9903ea08b14942205043802200340b45041801a05aa81fc60300ca087221dc40f087540f641e8766a077120404c42f380ee10fa177c2f306fe0bba7c5c07d1f1540e6291843a82e301040488017019905b60b8801902d940de81b90391c1208f471250398482090c70250379a26342c11f8d06a06b07e4025820aa0670f2c7e54a6186b20d54530503188fa16aa817c57d09be40b638e85aa8f3f20fc3cf47a38fa21e8a815c249051d40a605280c8a04f1a8436041d987060df42c781d8845f0f8c1f2822ea04b0f8419242078f8620d201bc1f1006e096c103502382620bb2810c0a501c9407e05280e08dc3029406646dd8dea1c922dfc6dd0b7e1b8207dc1ad01f615a208ec11d20314076310822e8f8321ac1bd87d10f81406e43287bb90921eea80cc58507e507160d581c4a02f02940655015836206ac06544eb89d61a92809c0a501c540464b7896d03c2260a7facff50119403e17d821ca01b006c2e8500b881a10ac007848ca013101c0348434a00f0ac41cd5005832a3f12801c1f302fa0c0c042821d200303a43a24fff870615a27fec18112d93fee04487838f063fe642787469fef03a44174ff58fbe21343a24ff3931207844cf4ff18032007c0714fef996a1b9465b4fed88b211345b04d179a2e1b9468c4bd398fa0afc5e946a38ba21bdc35185689fd7101c0f9878d0fbe0874368843490a70f241f5473990a61ce47f4c8190b35211e42b86ef0e771cec4234fe7880a10727f2c84d0fbd3f8e17d8af09fc307c41034fdf80da024a5dfc97106ae26f25a4c96f03be25ea5a2cbbf169205dc5a24bbf830205f45df4fdd880a1764229841c9fb70afc2ed803b0411126635e870a81a312142b68498819f033c00780d09e6f0f8c79b4fcb9f96166a7ecc581084612e27ebc1a707a204f40e64fd5834e0f5406c81ce9fa71ae435985d09fa31b2c3894fcf875e191c37f4fcd8b3a3f2e1f78fc9903a207c3e641d7835a075a386c5870e193f1e37a870b0e1a1a842f785d0813707e402285f705be084204cc09b001a02627e2c06d01311cb6005872d0e553f0e05484a3019914a629485689f8316747dfc7191f7b217c40b476b90921daa7d2c1fb063208b23b0c5db040d1cce2078fa4821b1e2408687330ec13eee29184409f7307ec30b822a9f6f0c8c7d542b985720e6a7dac0f502dd3ea62078fa89f6710340fc805300513ec62748568976b2edc5da85689f5f17e4029842a8fb720543ed4fad909e1e0a7d5c6a10dbd3ea629284650879119e2338fa78c2a3e6a7d2c52508ca11023c5c5230dbd1cde39b878a815f06c40574fa3852a0a441cd4fa1881e10f27cdc40f087d3cd62078fa08ef33e6c3bc47f99e6a1fe27d0c623087d3e7e310822c8eeb15fc3ba4f9d877e070a7cdc861102d3e66097811d0051070e2c281c28887103c2214f97881e188c2214f8383563e0a420c4e90a111d5e42087569f0306ac7c047f590c21fd27cac1111f271f643afc83d0ebd20e642088389f2315ec25c4f8f8dea1c327c6c84f0fa93e2e311822c9f1320e442087d6900721844014f878ee2206239ec73d0ff11e6e42a879a9f0b3cac40c4809903e2022403c73b100d3dee0d58f7a9f0716247c0c3b503893c7e2c48f1e9ef7162c7bd4f7f8faa213c4184f7d835a06c40714f7b878607127bcc6af07561bf27bbc85f0e2d3dd62d986da9ee71cfc42d4f718e2e3dbe42f88509edb218c7b5cf2b1eaf0ea47ab4f6987d60dbc1834f67865e0e3c14f4f65818607127b1c1fd03fe0e6a7b0c3ed1e421c627afc74501113d7624485689eb71bd41e0865f0e1d3d6611a8e0c9eaf15dc35786fc9e770f1c79d4f559e8a0fb27a9c7c70ee321543b84f519e8a0faa7a7c0df03b103ee07d81d68f6721543d94f4d8822104c2b44f4b914a22840144f49856209341dc839a9e8f06942bb81b69e8b3cac3e34f4386ae0d2c5314f418776048c1f94f3f81b226aa3a1c7431006145279ec97d03d2265279dc2ad060d3ce62bb86fc9e6f06b40a981d690471e04074c84d0f19039e073801701d11f3e43583eb0e831d043e747ad8e821eb2394c729104616c279ac83f10cd3cce38c8f31851e219c3d4c83f0f511e9643087a49e5f03d40144f2d835a0762795c85510a53ca603580e29e4f1f14792c8610ef13c8e434877d903e1df242fc86110bd3c8642f88610f893c7e0d580c70eeb0efc0e2473f8e7e1dd278ec3c30b16070e0d5812503850fce0d581c287e30fcc1b683f09e3706942b883a303da06da78cc1a70796073278bc487096d3c5631f83950ad1) (ReplayFast.packedGroup 6 0x1f7e20390508dbf07ec83b822a8b5b39e42038ff50dd61e3c73f884f0a021f5473a85d9007a107a0c7ce791a42063c1218e6f0b5a017486d8e768b5b348473c818f048639bc11d8e670b5a43646f890591cf234840c7823b1cce16b403e8623048639bc6188c33208a0fe436f82d9033a0daa36fce791a42063c11d8e670b5a01f43118dd32196348473c818f048639bc11d8e670b5a43646f881fb00fa188c11582971b6e3e2c17a8e0701de00bc0e58149218e021a2d6ce791cee34840c7823b1cce07ec1218e6f0b5a1b7c6f845ad9a42416473c8e770c02101c69084510b5a142c21a87e3107a1d9c3ef884d0e8a063c11d8e67207e01d46db8087000640e281fce791cee18042038d2108a216b428584350fc620f43b3818f0476399c0fd9049000640fa824cd211cf239dc300840708a216b428584350fbe21343a28086a073412470345ad9cf2348473b818f0476399c0fd82431cde16b436fc31900f240e22d6cd211be241646f885ad1ba6140c36f4a7583f60c6c31082288dbf348473c818f048639bc6f885ad1ba6067473b84510c4e120c53a86df0a1e3a02822c1fb045a08ac1868fa28b5b39dc82285ad0dbe3a022d6ce791a42063c11d8e6700ea36dc0bc84510a1e16b236fce791a42063c11d8e6703f6090c36f8e6ea08b34840bc80ef1cf239dc2288407031e08ec73381fb048639bc1b28e81209e143c3f1883d0ece40fe0a682f5207308b4113861d20f10d960fd9084831f348473c818f088a115c2288e751cee10341b2805500b601647338df10c4641121b2cd211cf2063c22b8e750a06348473c818f08ae39d42288e77088a0d94292840d21b90d966908dd3005e39e40c784511cee11146f880ef02f240e428585231d020d940a68767107a1e4481f905f1ccd40e673c8d21031e114473b84571cea111481c8e8120b601f473390c920ad416e73c8d21031e114473b844508ae39d4206843ca07310347d5c61f2071292e375908e906b3d4c1f4478d80f63e5a3a6c29720410d9617a8303217e399a0c7ce791a42063c28583650a463a042928df10dd239bc6198c310dca3a0c73f874d1cce415c181878d0f22213441e87450ece416482d474d87fe07ec03e86231f1608ac1868fa305b614cc1b5418f86ca348452590db031e348473c874d1d021b9473f8505210d1d360c7836520e637c403d8a4b1a420c7484490de831f0d948398df100f6292c6908e790e8e1d3c3a69069109e1f0c40a8e670faa20d43c981f30c06087417a818f1ba600bc7d58e811cf21b9473f90971cf2422e2ec862a9f5739e430f852b1f56117c73f8e750bae4206202841ea0e73484839905921bd41ce73c874d102a1e4c8348e6720ae434c81f50698e8e213c3ea8365081e348473c807d0c46110422f8e75080a17648404a4b949639ba82ac1f30439292e52583649feb07cc30190ae949739e43748e810c3e41ca1b2cd211cee017482a8e790c02101c525850b086a1f7c426874520d21f9440a87931fea149c86f8e810dca39fc74183ff21c2399c0f9821d05ea422c1b24ff59be2348473b8a4b0a1641647fa426d8c7609b27face790c02101c690805d1fe941a60ba819d21351b7e18d8621045a08a403a86de9fd70ef41cd4a4b9cee41545258df1032e41a47408d2100ba39e430086e51d0639fc1ff90e11cce3fac426874521be381c0c0908ca1c30c641b44a4ba0d23a0473b90551a420174203904f0a1e1f7c426874520b2022c525802f033a374a834ce7720aa41a4868c31d0b7d42260c79088a18b0a0481050699cee41548628e671be2348482c8df121be39e43a688150f26434481f50559cde41547378d2120d2437e0468d20a0ab39e4300874f0f8620d473c86eb1cfe18ac28090548d430c8c350501d80f207ec191901ca0ef0a5c36fc29920ed1a8673c86eb0dbe1a8473f50739cf21bac83950d983f6436286ec07b0879436e02d90db03f6399a86dc05b00b2399c6f890d986323e2a86bc0a90ad1435618e906aa1a73a04868c2f50b7d42163109084a19f1ba474050cd8c421b62843cdd3005e421c04542078e9e081c31550cb888a3e6a852c07b214913de27b85688a57103c03d852b08811d76426875ca1931e3442687450109001e00381488f7b21843de837aa18f1d9c41e874aa077067c81d45ad805e03bc2d68086a18b0c6c2df45ad8e8a21343b1874f0f861f9c3a3884f0e56101c21a814b0b5a035400550518a1e0bf482850c385f241ba860c19b0086024a85fc1fb1f1542f60e58db6a177374c7378e7f05de0b0c53150b9863a1b2c74050b79ba605dc70350b58b0a0702859c6310b6e1b62858c84d0ec542be17c821c8967103402684b2a15b0a4c1cd408f83e6023a855c6330c953e4e7c9841ea15303bc0a650a785760b646e980ef0221429630a840f08d64112851c2971f7142862e085c30051427e187839aa13b0a040725063a0c61f92259c4b3085512c625884a70ad1426e045802f1ba53eee207861308d63eea136c29304da02ac12a50999cfe425e2808e74a11b14146e94e79a11a39e2412c84f104a16c284ac1fb0459424e30a8461212317ac318508f8a0239fa846c6911d05422e17090899ba6421e0c08e06a01f07cc02d808f8c1a403a046c08d0002023a842c31b0459420e20290818066107a0c7c18f1f69)) (q (ReplayFast.packedGroup 6 0x2a73cc3e11ecd2b461a1834f15a139de2498fe69ceb3dfc8454e6fa116176401e88311ccf3e348404a71a0c61782520c4931fb928c62f8842a90c31a942e848558b1e3cb2427c57f0381213614c861d045521263af800a907f29c452081df146120f63118440905b0164801482b83ce40ca414c6f91e29063e206818e904f01d404a481f8082024240ec06b01212056203904e902701a4861476183e21d8224cc6f50931034626a80d0836f06940db41cf834e073a408c5891ec908260f88208837306940dc41bb834a06ea20cc4050831106e202841a88431014210480f86663cea0e8c1a703a107360d381cc843f07cc10f4435880e10d210dc1f3043508660f982188fa30f947a7477f8fa21dfa3bbc7d10eed1db63e8876c8fe3207c40e47e9903e1fc23e1c81f0fd10abe3e182ae8e6b1f0c39a474f8f861d3a3d7c8150f5d1cc640a87308fcb20543f2475b902a1d6a3f7c83f0fdd1e5e41f87968f6b21243da47b190aa1ec21bdc85506f51fb642a87ec8f7f21843df40a390c2028a3dcc8610f711d4641e87508e5f20f43974755909e1d52393c84d0e4d16c641685b0901b20ac2d84801905216c23ffc8270b611536409854c8ffb20442a647bf901a15323d8c80f0a99139e40084e68f5f1ffc27347518ffa139a1bdc7bf06f50abe3d882ae8e5f1ebc15740a38ea2028a005c72f00151c9e393800a8e631cc400547358e6a002a703c1ab216937c630d843a8bc301a483742f3881e0bca117c1fb045d13ae37b84ea806f178401b470d8dea1c326e9c23f1fb536de03d8fa88e6701ec399477583561dd207ec1af01f91a9637b86a484ab07f412a422b83f608aa114c1fb04511236208848c9b0f079c78c41bf835606fa0e0c1ab0381071e0d581c6842707e4109421183f20842106c1f90419083e0fc820e844f07ec113463f8df218fa385c6f50e151c2637a87088e0f1bd43834441881e1102105c1f9041507560d681d483b706b40ed41d3835a074a387c6f50e1d30ce1d88f3888571034215452b8c3e14aa618c0791f4909b60fe826c8b5b01d4851443d881a3eba168c5871eb5063e257842a81af00a42e0822a80c710f473b80d700d2399c0c785ad00da0b440318db70122292e00787d5852e0392168c43d1cee035c0348e670b5a063c0c982d11cdd1e560a78028887b063c2d6806d081e11b4292843c8f23064c7e2476780de07ec14b822a8b5b1d9c0c785ad00de37c403387631ced1d9e0c785ad00de035c3b1c6230d4311b47cd45ad9be2399c2d68065031e035c23690668b5b37c47338e6f1cf2019406b818f0622433a20fc61b1f350cb623680711e690c46236840f0a460cb206bce791cee16b406b84491cea140473f86eb0dca292c73740d7862239bc73c80d702ea16b486a8e810dca39fc74183ff06d60b6c1b4830f062a39dc3b1841e862316b406b8e791cee1bac1ac83451cfe1a842808e7505a2399c188906f0faa374a168c2d11cf116b606b8df10b5a42da3b1c18f00d630cc618839b05263e7a2d6c18f0086035c0ba8e831cee16b40c7472b80de0242259c5f109651b7e1f08f488d4339e42eb85d92131035e06b818f0336010c73b8e830b5b0244035841f9b6e132c33f8e7c883b1f0c3ca431787fe0daa188ce790dd6141473f42d18dd23a0431085270d4109ae11c8ff4843b0c341cd40ab81c20aa480f80ab0d1609fa06bc21d031e035c116c44520cd035e10e822d1cce374c73c8e77080e107c6f880d71cfe1b947408e831cfe063c0cf8dd307fe0da41b5831105e209ac73a8479013109ae73c85d7007a3e4c85340d781de063c0cf8e790c0230cc6188ff701ae0bd4181821706ce0da474082db05a20fd41cd8e070b5a414c0e58db7052625d206bc18f0a0239d401e80ef033e07cc73c8601080e4174740897906220c5c06b821f0f1e1e44427883d0e561d9c0058149013a072406a8f291b6d035e0c7819f03e60a0406b8e7d051236dc0358d2081af063c2808e7501de00f40cf8407050239e42ec818f0cee39ec135841d0fa621343938763001641b406b86de84d7063c6198c31091e125c1358d86a073186436c4ff7831e067c4b845ad85ea419220fcdd3031e0f7473a803d1cf2180420385ad086a1f84427818f07ba39d473c85d9080e107a2d6c50b031e067c85c85ac9f3f02ac07245ad831e01b42d64a4ba1aa3a023efcff70c551b7e0358db687bb011c23c8fde853b05bc00f80e4845b063c10e806f1cee39e40cf822d088a112404b80471ce908b60c7821d033e01bc1b28e8103f6374c73c8e770c0230cc61886e51cfe140473a822d1be203bc287905320ba0bd4113836706d20ecc16883dd0736381c14e90bc845b39e40c7806f06ca3a043728e7f033e07ec73b8c3318620c64113822d06ce0da430e83b305a20f7473e839b053a41d22d6c16f0022024210ece6f1cf239dc10e8449149639d210ece6f1ba639e473b8601031e16b46f881950dbe39d42ec87df1cce07cc11c86e91d021f5410e82f520d51f5601e84070faa1e3a7c5c03d080e20c43eac84f083f1f5420f47df831e16b46f88e7900da39bc3ef90ce9a4302443f1c00f01c909ae13581708fbf07ec1918f9e8dbf063c2808479217516b67378dd31cee063c07787df1d0216b4733806f0dbd16b673c82390b591b7e73b86210dbd) (ReplayFast.packedGroup 6 0x84410782cf04d23e8c1cd8313044d118604e8d6d005a334c668862f1dd211ac6e38057010e1d1c3aa84611e0608ec12182411d3a3adc744909780fa188c822846784e20b5c1054461813a35b404f84611d1208cc74e807d098e119a230c09d1ada00b42f6820f04ae02e424784611dae124c847c6931df11186230842a88d702746b6908d1e0616b474e82331d1217b430a846b0c61423603b809d1ada08ec74e829720cb188c115462f813a35b46698cd109863be42658dc70d263c0c11d824304823a7475b8e8900ea0a5c113822b061a0c4c2d98211041e0b5c13bc2690735001e785809d1ada334c668908d1d120904119823d1e063a7475b85ad0c2e371c003827720ca4112003c09d1ada423474482331d3a090478185ad1b8e08f475b8c311bfe00c478580071cae05f40e5908f052a074c04e8d6d04823c0c2f58ed7047a3adc1198e9d12de268410189a506ba42fc3178ee9089626aa003c09d1ada16b46e38057186237fc30b8f0b1cae05f40e5908f0502425c84a82f5000e1d1404384450c61423e2d6908f1f714276774909b8996371a84cc17d1cad425e78585ad211f371c832c07d20c9423604e8d6d212e3adc8468e9d0476423a84bc09d1ada090c847cf0304e6036a846ccd319a209ee13d8273041e40d42d985b5059e41147d1801704520954189839a84f70b5c13d508980de025a843cfe71efe18aa842c03d057e082283cc06505f2415283bc5f7042141d615883e1065141be2d98f9a8ebb01b40c9809681b717b4107400780be1d74858800701b5119e2338ef884f709ec1054e7b8c2e17b4690d0950456084436f820e8f8317e41084715942225f409f89aa88ff1f0438a410d839626b204ec10d1d3a3ca4785809d1b8e11fc8324475808e11d404a447f821a3a747948f0b00de02746e3847f1b3e010404a8469098e3be223fc10d1d3a42fc17a806f1a42378404e8dc7013e00d423f8469107a025404c850b008e01140ba81591dae3a246ff840503e2017c0778e7b029911fe04e8dc71df2043423f506984e6083a82dc06d032602423c3c67f1e1d043604e8dc7021a11b423e87871dd10526022820a821b043410a90671d6e02640ca9074821b111404c905b1d12043476b85e7088a419c75b82311a42378401e82bf04121e04858809d1b8e01840ca8e571bfe072c17c8148a0b734846f0810d1dae00f4202844520ce3adc04e8dc700c207cc02280951fbe01c46ff8e571dd203bc17c81cb0892052478187650bda1cb4107809f04e6367a086c44520b63be48338eb7042a34846f0810d1d1210f425783dd1b3e37fc1958e071cae0be40da8990821b34846f0844520b63be48338eb70a023c34023803b0bca08c48378f030bd604340c78d9ea0cb132c774505ba0b63c0c831c6911e1d416e222844d08a63ba476b8071008e140404b8f0d033e1bac75b4d219a423ba4038905988da4302690c19b1a42026278cc5031dad348623e8ef9013a13146e34787898a3be223fce9d1e52131c785409d80d63c6475b809d033e024204ecd211d3a1e1c04e806b001e011474482351e0611bc23f8ee91df2130c072829b1e15348678c8eb700d60a5c0cf8d209e3302740358cd319a23c64744804520b23c0c11c8e9d0ece0a5c2d98227041e0844158827104d20e6c1f180e6a0b312043c34f19847e08c478185ad1d391e1e035809d012a011474480991e323c0c2d68e9d04621e1a78cc23f0f0f067c75b409d80d6027476b804708f2025204ec09d0056011402180411d1237846cf85e7021a1114236848108fa3ba47818ef90c02416a086c09920ce05d40ca8eb71cae37fc15f81b501de0434104426b8ebe1e1a04ec06b012a1114035809d1e06120404a409d903a10148328d9f0072066c0cf81951bc23adc6ff80ef20c63a7419581f300ca09ac3c7872d013a416478c5063a0ca209c8319068a0b301ac23e846d1df23ba452090590fa541d66ff832b1e3141be280906b8dd63c32832c04100d6025483284791dad419683a8e8900d6010404a844520d641bc77c906520da3a742fd8766a0eb01ac0208095088a41ac8378ef9014a09cc066820f0b6610943b38ed720ca3a72835c0a5008201ac83580911d1209cc81a80cd019241ce09183bb0b120fca835c06b046a41aa837c06b008211f404a506d807e176c31588311f1a3eb47f38fe1091e095c825506b8e9a3a72834c47d1df14196301905b20c6029404a908b105e41642368ee8a0c7134420a8d9f0976124c4e0505b80823edc6cf4551807e4202260c6030476086a25dc4bb0aa2130282cc60f00d203a484e821aa09300a40ad80e09f6f39d452044ff87c60ca227bc4ff09ed0526077817b029118ee3108fb684df09bc31d9048a0af166c3d88818a0a70ac417450518c4208aa827c2510ba10fee07e802885b70b6c1fd836aa093029c12a503f89223f72819c57d0e0d400e3b88f1a861f0c3c0b74ff780ca09aa7fac57b096d3f6e24784189f8b047c07e4a41807229027d7c5e321013ea61be832e9f4b17ac2154f9f8c2618c27c9c3b507e53d9e1ef81d29ecb02a40654f5b856603f27a7c61321653cee03780949e73184c8384f358b120702794c06f10993c6617c89fa9e2b163c0ea4e83813e1cb2740c4d7138939fe26b88b69cfb12240574c2f985a30bc2b44e7ba07a))) (q (q (ReplayFast.packedGroup 6 0x2652872cf7b0b1609e47c750e38d4e0bb2182c21706092cb636586cd1659437e24284cea1bb04ac17650db8cb23e3a86ac85b0fe2165a869c6cd210a3e2a867c9ab03c625f2865c58f1e6d432636a82ad08fd431e1ec871721873c8c0e750bd8c3e10ea85dc4850ff142e633687189ee31b2c7b850b5820e06da3fcc7190ff2133a856c0b10375429e242849aa13704c41f950999ede1bf2842c6ef20d71cec43250639ede3e2a830c66d0e3513d627a8568a02f03fc809c57f1f25402e36a87169fd7217c7c5c3d31e5f1b3438b4f1987a61b347b88f788ff7185c11447ad8f5a1fea787c73b10ad202640488689e1b17dc10647ef90b21fbc24d4f0b809e082a781c1370d860ca277cc5ed04193ba62bf8f809daf15fc0e24eb780f63e8274ec3db06be1002744c3e1043a0a7a72bc97501b225ba6ffc5ed008a083a6f0c185210a1e0c0464dc780e63cba6cfc60f043535b61588fea8f4f176c01887470e8a3eb40748761041213041d382490f4d34862c881d68f4f180c02d84c120aa0ab41e7837b0f4e0a3a669c077083d0a1e2ed80310c06015c3a387451f5a03a43b082090982415415683a705060a1c3ccc7bd0f32098a668c04b041d1f562fc8053041d0fde1fb839a8f1b013c85a47878bce154231ec5911e5918be2fc80531a410b9e02785f705ce084228cc60108a200c4135c5db04d5052e134863d04a903b6019808a800f1e1c003409d805a015c04440078c5e14646ff814b01da367c78590631e0617f4003809d1ada1e3402a805b00ba3a7477487d51df23edc76b852508be20f23eac6230e651e360a5809d1ada03b46cf802d000e022228cc14b013a35b40768d9f005a001c02c862f0a311d3616f82108c5f4134419814b1e16418c78185fd000e18ac84585d7214e3b5a28cd09901150c5e01685fd04d7081c044414b84d6052c6ff426ba0c63c0c04e8d6d08b23be42288db71dd1052e0768d9f013a35b4016800700b2052c84c8084829702746b690631e06115c76b84511dd2116477c844519a633443a280e9029609ac27d80f7093e3e6c2d985bd201509ee007848c8297418c7818f0b013a35b403e8077029509ae04e8d6d20c63c0c2288ee9088a3e820a5ce9d202e371a07bc51d0a3215a2076d0631e06001c04e8d6d01da111422c845108ae3be47748ed7095e3c6421e85d30b6617d474485030e663c340188de11bfe0b140bc80ef04d60822076c09d1ada03b402b8dc700b63a7402a874c81db03dc8318f0301da3a242ed8f8b1e1617f4003809d1ada081c04540f7a0c63c0c0768e890bb63e2c0038175029603dc3a38fad04120aec1a88f0f062e3ada0a5c62f1dd202746b6805900b637fc74e85250f1903de7c58007013a02246b640ed9f16001c04e8d6d01da371c02b808901da09ec6e340ed81ee378402581f91f1618bc774840f20c63c0c003809d1ada029403b802901da404c0e487d520c2022c3a280e92162395c285815d029637fa830c09d1ada016402d8dff1d3a05747cb47d5813a1f546b6474b8ebe1d2a07bc62f1dd241ac07b8dc69caf01dc04e8d6d01ca110c14086231cad03de025840f03f201dc052802901ee334c668901301ca0f9483090aca0d702746b680571f16001c044827b813a35b402b804b20c63c0c785874501d209ec74e9017851213027c5c62f1dd202746b680331dae00c474485f91e323be400090631e063c2c2638dc7014a01dc07282811f1620bc07484c121753e2e04e8d6d005e37840198ed71e16418c78185fd000e18ac2eb85071e193c6622e818e8c5f3c2c8318f030bfa001c317804d00923b5c6f085d91f1618aa72bc4c11d3918be785862f213509ee8318f0319a63344139820f04f617dc8358eb68c5f02746b6862f1df242e404e8d6d00ba418c7818e570c5e3be40038f191bc2060404587471f1a42f476b84af202e1b841df90189e33141478c50bd8bb2420285dc2971d393c668318f031e1a175c85d88311f1a420478c50bba0c63c0c78685d71e1617f4003862aa17300c40198e891dae42de2fc8471031d11ce2f58473031f01340c747fd89361fbc3fe50b58bda42ce16e8210a12f0b0484b50af80f63e9a853c5011e19428e2f38fe6a13b19b410d50978bca082273bc5e71ced423e243863ea11b0ac4194426b84d6044283dc5eb08ee18c2800c2f915e139ee304805b05120224800821a8c5f130c78540079e16001c3178f03001a41ec774869309863be23eac1811cad18be015800d001e02746b6823b04823a747448053009e3b5c6f0862f1dd2132c3ea8dc68c5f176404e8d6d08ae090c75b823b1d3a423486c8dc71bfe015c0bc808708c3399c3a340079e1602746b68cd319a2001c6cf84610c5e3a2473d8f030476090c2288e9d1d6e425c7744e7b813a35b473d86931dd2113c77c462f813a35b4222824104663c0c74e862f1dd201f47d34e7b813a35b484986931dae115477c462f813a35b4227908e88c302746b684610c5e3c0c73d8e89046608f474e8eb7186242646ff4e7b813a35b46698cd10bda084410783b9213a37fc73d8e9d046e3adc13490a29cf701e473d50a3a13a37fc0ba8cd319a20b3c1cd83f5062a0da284ec09d1ada05fc0bc8eb705ba3782317c09d1ada334c668823b0486090474e8eb71d1211ac03e8075213911ae23390450b66) (ReplayFast.packedGroup 6 0x2ec42378c39028a2e3c3aa901504ae01045b5845500ae1e9c21fc2330482316421f8cba8f4f179c01f8ffb1fc11e363c687a69047208c7f047a7835a1e9c14d80e68f4f32742618cc88f1b05145c784d10eaa06c40d68077054603823aac567035615540d880cf0192013425b446f828a2e3c0258317835606c413980c884d746fc5d8414584d62ec418b814501d6316218bc31708de2dac26885670aaa02c425e844508aa10f4644414588de2dac02d821504d62ec40a28237236a31d43aa8077193a130c8de4755862e1e345e785ed08de2dac01681af03623ecc6448493182606d40c080870e8e3e343aa8faf0176333412b9180828b0c5c0fc846f16d609ac5d884d10ace155405884bd035e06ac0d881451f6632242498929152200a402791c518250516016805b01121d147f280e90e8e07cc2b38555016212f40d581ad00ee01cc64e8bed080e183c2f08435028e05145608a7f016a1cb218bc46f16d600b413581a3187220a465d84590482176c47f8c5900b60c5c3d3808891ff09ac430cbb101d70a5c0754829987223fc6448e770bd610342378b6b09a2159c2aa80b1097a15741c88563088a113c8e0842b193a20a400680130c2a3eec28088609cef06b423b918c91ff11bc5b5802d04d62ec422a8e770fba16b43a78c5900b608cc044446f84d646bc5d8426b89a2159c2aa80b1097a06bc0d8809f04d62dac8e18c59098e13146648c9d081e186c03891c71f3632242378039092632ec52087d70eae02e412b88ff114e00a247fc1ab008a46dc47f51c780e2011c8d084630b7610aa8e1c26b16d63ca48e151c5836a2f3a21fc61700fa10fa135c26b23860a6483291bf898a3272135d1bf04d5470e2638cc884d7131c664826b2383116422f426b80ae31642638cc9013a1d1c7c684c504d6327222fc67b197509ae01684d10ace155405884bd0cf632ec5208c8908be09ac61c445f88be10f28dfd1b5098e46f633d8cc8a377150429b843a84d708cc22c860304d546e68508f9aa36f08d461c51b598b208ec65d51b38baa08ec31540eb836206b403a80eaa34f1a3434585550aba16ac61091a3835606b48d381ab035a468a8d8c9b103ba266a8d7c06b1ef946b62bb83b10dfd2fce0a386d517e546ae7ea8c179e4e0fb25cccb99098e305a832c07d20c93d562bb8f5499b7131c66d51a99876090465f51a7a34e261c0f3899aa34f07b40ef89b0a34b3e2c7918fd69093212408851a39d92282a8c3d187180546860d781b1081a011c0144919941e265405b89d091ff26244e080b71369239e47388ff03ba24628cfc185057e298a8cec1af0356013c16e819d0269466e601844b180d208e411821aa33302dc4e4451980ba14628cbc05d086946462f89190a32b0c6c36d51938be211c48c8c4ad085542860d781b121411e0e3c18084a31f06b48c6c1d11825462e232841ea31301640bc8084a30f301c2248c0ea0870c6482150a98a160bd402c8179215146162918328a3070f2c1f644998b060ef424c462f8c4601f4317518185be08328bfc0b70371193e32786550ba13d567aa86fea2fb161405680a50ad20e140e2517b8ae242d28bccf7b00923a128bbc1ed03de25b20b1c15d02c600a28bac1a50ae21ec28b9c40d082212da853c56d214d1936329864d0ba11aee35a86bb0ba145c67c58fbd0b3545be1f1859102ca075a8b6c3e302a6074a8b5c59102aa07528b4c59102aa075a8b3c3d70cda3cca8b2c3e302c2074a8b1c657097d45867c3859aa2bf3e1c2ce51578186071a1b8c1cf04cf1de42cd426184ce0dc41304ec9932607844d44d599d9235642258edaa2ab11542298d66a19f3b3c6a684591da907468aa81d1219d43ce31c848c8fdf0f0c38547018ae61fbc38041d183a226ac29e90f3140944462c591109d0b162c8ab4e6b8b160f0c385868b0e1d34966928e85047639aa8acc58b22b145760928e06a25f0eec8974fcf8ada43547e7515b8afe3d028acc12322af0f0c1f9515583a228128a9c3eb22a33c8438b50e78aee3c620e8c9ab03a214f4873514f8d4e4372896c57d22593cc63368f310e3545363438503096d452e3108228a29315bc7bc514789e203f28a2c2ab0735439e8739143876a070a8a0c3b70e423a7289fc3b71f1d44f61d98361080144ee03a8226a27302dc13151378d5e1bba89ac52b107a0c9a899c3d90e3144c61d38203069e0b32897c123037d1eb62f9820e851f0a3c3d684cea1c703fc871512d8e423e3a893c6cb108e30ca38ac6ef20d61c5a0e8c9ab224e0a944f080d907aa19b438c88690efa07442978714a2570ed4391857f22530fcc282870aa24f284c0f2897c8f571eac147512580f2089a891c5f304191eae3be87aaa2430ed480c511f86f20b2288ec2ad06720b2288dc3b50801446610691178bee17cc387511584ce1e7416651138492098a380c6470ae61c02888c3c31f1d443e2b98fce8f3b1ed43ce510d86e60b22165c3730595442e1f591098f8a441e42f90e8a20b088481251038d9644061e68716a1ff202428a50fd8b2e1fc442550fb90be43e61ec90e8a1d70f0487550f785620bb287ac5590979203e368880ea1e7079c5094f51874a3d4437e50f19e8a1bfa80dc6d5060e406c38b50eb8afa43aa877c61d045143b627680fca1d71c7486d50e98d961c5a873ca1303c2)) (q (ReplayFast.packedGroup 6 0x399a2b1c7df043511ee0d6887d11662fcc44b44619e7e278221fc52d0b56150a1c8c01d20190d960f681e714450c5e0f08a2a84fb179c6f0426b8bb23f9a0b4c45d23210516025827c81d7014c04e408780a2021c0b4868704d603ac0a2426b86ca2d9c5aa823916b105163468145013a00340b48087109a1a1c23d831704d631b41218caa862f31e41218cbe84d7131c5d68243174505160b48087028a2d64135868716cd05160b481450d0e158a0a2c0870d0e05120d7c60d16a22d541188b5882d31a3404381690d0e0e420b4c087035e15742aa81b1035a17cc04e8275009e0034106868b0b5619dc8d382a506b60d840b48461168a0c5a1c8c39101d610fc426847b235219d42638748887f0e4403e843f16c62d7c2628b40887f19d421f84c50e93018c1208caa88f72d8c5a084c716dd0e4623d839116cd19d65d68241173910fe64c824118590d961b2843e8c1b183411e82371849183662382331851158e638824118510516121814488f711ec62a8233186911ee11d8241184910fe638823b188d0e465aa823516a10d96121823718a909ae11f824316a105165b3823d1869021e1c1838b072206b4043814508de10fc23d81d104d601bc34390c105d20d9431080990c1a06541948ad10c522eb40e58be886cb021c135806f08f605140d681d10d0e3ca43b3909506ca18a42b1436580de0e2c1c8867484d710fc237808704d61a1c1b2447b887e11bc043847b04d612041b2447b88da11bc21f8f2900de1834343847a8c1b06c40d6829701c111ee23d823f0ac72eb464c84cb197d11ee2b3855d0aaa158c6178b9d099630ea21fc145010e11ec0d68687087e18340e8443f80de07ec8d0838b072210fc85f86759f2e14948c2460d88da3ca463c8c690cea0a5c306467580de3ca463c81b1035a0384306c4cb174506360c6809088f7021c237826b0d0e31c221fcc7118d21124632427d8be609f410741458d0e05121b2cc3504623152135c26b047e08e4612426b985208d46234145810e2ffc607823f0289021e0cf8086828b11bc5fb408788de021c3458c42810f05140d881ad0c1a1a3434586770d0e469c23d82a506ca021c070826b19b610fa306c14500d601bc038806d172e2f745f1823517d219d42658bee86cb15742b18be9046a2f741b287630a5911ee0d781ad02d62fa411a8bdd1e522fbc7cb8be30c1a089c14b847a8c1b3ca45f78be30c1a1d9c23d460d97c62fbc0d881ad0446038423dc4cb172d11be022809c88c3302c0708b9888bf2d244b64145828a010c8d380990aaa15741ff903118420c5c0bb8bd6862f06b40d59010828b024440e819300e201bc04e903b062e09ac21f84c5028a313221fcbad046a2e7a18bc55d0ace15542b18063185e13145ce426b98a208d4655419388fa02620a2cc99046a30b204ec2750f59021e0c9904320b501460288145195e10fc04e8c9d00ba09ac6448087187200fc0288445028a32bc23d8cbb048202240438c3900a209ac64485e7007e1114230409d80a205142328cae810f01440a28caf062e0274015826b191201442228145195e11ec65d85d9210201440a28caf08f632ec300809d008a2dac02e804f179e00ac0068445035e06b43e987dd1fca1d3c8cb850b010e05d40bc816b17d902760a28caf00a2027423d8cba813b05146578051013a10fe23e8b6a813b01440a28caf013a0c5e2328c9c813b189c04e91b5048631d48ce8bcf062e33242658860872b17dc3a6431784d63224426861d053201e41148a7517da0bd400380ef02f2417204ec26b191200cc2ec8051088a0c5c1ca846101390e563008bb100ba09ac644803300a211147af805d035a03a47be80e700ea0a0410d8c58862f0c5c5c7426b828a32bc2388051828a32bc028918f072a2ec403b806b04d50e568c78051028a32bc1ca8bed00da01ec135cb6b193a114413543959826072c0a28caf072a322421f8b8f035606b44c381b50a062f3a1cac1ad231a0514657839516d6115c135441f8c1a20b21cac051028a32bc0388c9d089209ae3498cba80a30e0c0d5839104d632ec22f8b8f00a232241ca918f08ae2dac021804520ce2f3c61c8c1318ea0ba40da82bf131d0e567be8051191209ac65d81af0362463c2248c9d081e107c0148bb103f631641ca838b08dd01463a48b6b00a202523a4c7491efa2ec23a4c1b1035e1034028802903f631641358cbb072a0e2c0698f4b08a2327420f846f99920a7c144888a88c71d5c3a44051836206bc7d98c3900a22f3c22f8b8f070606ac1c88501199a0bc41628c13036a263a22fc26b1976051465781ad087e322422f804116d6115c8c6445f84d632ec0a28caf08be327420f8cc90bfa103c21f8c890bb206bc0d581b1214203243d3802905e6095c62c81f9176230e40308289007e08d4411445f84d632ec0d6845f231910fe026843e88bf0514657845108922dac6448041087f12bc80a428780920322135c1450d2632ba0d1c041012905163c68bb1237e1d540a28b8f009a068c23180712371068e1358b6b0eaa068c22c90931975068e3aa840d028a2e3c026826b0f4e31645b5843f0f1a2ec402b846f187200c40d180891cf60a1c22f8cc884d71e3413547a7835e06c40fd807d00511d563c68bb10eaa46fa21fc46f087e30e23aac4d10aaa159c25b8c890f1a) (ReplayFast.packedGroup 6 0x1f128f5c3cd23d5474e792885f239644cc06991f09763103420891d3176147c6331829ea3df190489f51ed8c2a17428b1c3e322c546d68da87729ed73dac3e391eb86960fb27a3c3b11e8d152e2a58510a0370f4c80d4d2b8206042c39a4763a2da054c6958762a3d317b410851e79e4a472a664c4db199121763bb885d1ead478e8f18f569e8f1dc47958f47058630ca607c3d1181d1f0602987c0a3cb17a436051e390b61cfc28c51e1809641da88fd11f1c49477e0678d82a25b0ef4896840096631b34598519da33a1f128eec3a104bd30a68eb8c290199476e2ed8208a3b30bb402782eaa3af005c00680cca3ab16fc75e51d38046005406451d187b207328e7c3bd0d7a160c38751cd80823cea8e5c3d9039d47262c084bf0abe14227bbc3cd1eed471e8b682970ec546ce1dd91b2a35f46bc02282e8a367048c8d9912e8a2b151428a4e7d849e02fc73e43e9878e0fa28e1c0b1238547162f685e905dd470e07f81c6a20b058488251c1877630d409891b2a18744cc1ec90c2a35f0ba48d7820ea0ff1be483f4fb182c2056c01442ff87a62b4417f81cc9a1316047d84d079a26342411a8d06a37f0034072512da25a1fba8dec81f0082005c06451b98d521ca27d5c58907763eaa404c8090a2146de1d083eea36b1dac0c451b3a35e33441744f0387b23c9442f8f02a35f0ba42fb82eca3530f8c19351a78f7a0abe15785b0984b0ac461251a38b0e195c38751a190d21df4411519d90be2b428c8c3cd07dd463e42f90b987ae42e28c6c24904b946262c881daa3033d14619517f87661c7c2004b9f89222e7a8bec3df1e5945ee2c084b6a2c716440b281daa143187c36d4d2d8c421b6a695d0a1065134766958d1d047e34b28a6c137031144b61708e84a23f08d4708415782ae441287fc3df080143d600b8226a1cb156405e80aea1c70ec47a34d05842e387236ac6d50286341285ac5530ce12cc63658b309a9f11246a74c2d876215dc61650a783ae01cc79650218122207c02181bea023214442f8bac85ef40840e9428385ee0a0a699d0111a652fde2c28bf6a1473204663823f1889428631080750455426e30986da9ff70f645d681471ff541a6834823d046e380a834cd090462341a23fc3d721d10b4e169839a85f70acc1cd4283879e0bec141847ea0c31df44349060a0bb3a54699823d1cd9416e3dd8308985300440b743079852217209ec13d060d30d62c28c34a09f0e941e6904387de40c63e2885f2171408e2b984950dfd40560068226a02334a411a8d66a01b050c36a8308a0170e9437e46dd8dba308a797c7c510be0f347974113879a0cfc0894fffa2a20fb27f5c5f305e10a2e069828a8e1b195c386411387da3fac3e2410f832e075a001c1130006043a7fdcf2303993c0e5688f0303993f861aa83f08f2b0f343ca4c2d8dfe3dcc3a648ff8a9e43d23cac85110ba23fc616415182a21e527dbc06b012932260638c889f5f1f1c1f747b9829e43b23d2c4511d590cee3dc87a5042e0cec7a54f7d8aee0ec47be81b69933037c64c4fab825a455a7cbc20105d13df67b98c329ebf3cfc8974f4b860a0de41454f3f9e5a02946284e7780f208aa6f0cf890c95367e08d812d005134867a983ee99b7160461d4ccd87960d5c60b88229993108c25d4cbf8d4e0eec8114cbb8046038a657c16303ad32ae19f8e28993b12246284c9981ba00a207dc1d701f605ba352c2b50d491eae7ea83d50f5532262c481c698f305141784c6987e631a40e24c759ec6413c1cd4c718096036a636c04b205131a602480cc98cb07141f980490dc131661c885d10046039262acc171fad31460eb8f2d00e6039213bc3b9059e09da626c01f02dd311e0378226851b0de41464c3b884612da61cc2cf073530d609881c6968b16145a24c2d8e820fb2614c74107dd30961f1839a9827012c8344b8f87762e3a607c14703992ffe3a0884897ef0ee409880c7038d2fce1f28d2097df0d4c1f847e984c6126c3d0c7e90f4113fe15884fe8ce30eec1f9466f8cde19c42e84bed8d264532256c58709592fa630191b297c706ac8be467588a63eda2f2c5e50ce92f7626a90a697af07ac8bd4bcf805e46225d8c58722c51ebe1e090e48a330ea485a430f8482146207cc0f9061d1d4620587ae89cf102c3a841a98816139a051c1a901450abe0fb82ae8e5f07dc3974b59875a2d625d6c3d320151d361d8874c9747164c8d14b9f807e428a5cec0691b3d2e662fb9180972f00f47d74b8f8b0a426a31dc5270c752dbe2078faa902b019c40a4b6b87be2152408c1ab10211f460d687d096cf0edc89647ef8b161fba41ec07d107912b637a84ad093e3ffc7c74b6387be45a25afd11f04b92d662ba917e96ab15d41f68f5322fd2d462b883a903d6166c7c3917a969307148bc80cc968b0fcc0e280a51f312d0609781c695a30f6438b4ac1876215dc3b88f2b036e438c6194a7f877a04ac35e82ec94eb0f343659151109123fe792885f039a0bf438b48618ae2166a424c35707e120b61dd81c29053027c01a8848904704fc0e647df8b1e1c8c2d547ad8b361e9e7de87168f1b15141e686cb21fe1c5a3b1c15307c60c923aacf2d03a11d362bb81b88cbf197c386430b8dba32e2184c30b06e60c22117c22f03ad130602d84c08e9307740f2899a8ceb0b14104460d807e)))) (q (q (q (ReplayFast.packedGroup 6 0x325c2248c84a51749dc5fe528998d601a462452878eaa2ff2942c61b0ce54a0e30c8672a5031be437b81f9081a17e42e8527f8dd2336293ec6e518f949ee64d8c8708962da2921c3b7248539a60378e688ac7180c2b14e039a0e090411d8e02a0c30f5c8308fd4a4f30f34382c56f0e093f361e58fcca4ef075c0e843e9867e0fa293ac58f07be075a939c0330bbe42028f0c2df23c13f6e7ed84e0a4e30bd42f0505da0ba08dc1188d289bcb0afc1608de4a4d749ac41d526f84e61f52638c27318e1402630790089c23381470882331a1545468a89190a45348a48804b0b892e096c585526b8fb6108292ac0431e7532be1ef8caea4871c8438551f38aee165c7c28c328ef7438c3bd81cca3e314643bd8822a1bb0ab48f94c35a3e20fc2382c3a50b361eb440c88211e561d0480586e707d9151e158835d21b90a1e61a92430cae15c49358993079a151c1438c35248615142b591cf131e0e7c1a584db132a1fe476491770e0a2194403873b24aa1bbc353870f06fa45a44cc842f0a2149b61f68fc90b3d49ae61a924324630edc38f870c8cbf185421d4547850e15c461a92430cae473c4c7854713160e9c32f871f13260f341a587f91d921f3c382cf8b21d21c123fcc59f1f9247aa32fc571186a490c32b898b239e263c143856b0e0e140491884bb091203240258063040626222a3c571186a490c32f871f13260f3432b91cf131e0d2c16886a7050e151c151898d217219b443287f90e760364377898724ab1b2c36687049e2f45bc4c84705932245bc4cc42878ae221cc43b8c35248615ac268870509ae265432b8423246212ec78b855f09123f4c28482d1050d1c1661a92430cae1c142ca84d10ae230d492191cf131e135c4ca8531084618b44cc9231090612ec24480410192197c38f908f93263dde365839f1eee47aa382c4d10ae221cc43b8c35248615ac26b89950cae14c421184bb1e2e1c1430d8fd308860b4492a47058cae48c42af84bb0152266484783c124aa032422180490c2a14243828696a11f195c8e7898f0e1a1c7c4c986b9873e0d2c88546518ca2423a32ec65d0d721c3a934c3d70f59496e0f1925aa4cf0ed487f47b982321ee22f2c03b0bc92f5e1d48bd696bf0e9c5af50c987a64322824c073209144d603d9134a16b06ac16e90b5187149961e98b12906b0e8c41a48cba4ca23bc0f588caa4cb07840f288c49f7f3efc2cd52578a4a495a931c3af0df949861d681b881af07ec06b525f96b22c3241ac8350371497628082ec9ee73dcc887525b8796208a92cd10f139d495e03d8440a4ab005c00680c8a4a7188c2e8525188b226fa129c2530c7d48be9178508a45348a443447a78f4e16726ccc6471b31493e1e68fcca49b167c925cfc907e1492643881ef113d491e2c5870e884b120c20684250ba149161e68fc0986b15bc2b8899c956715bc2b88ab28e930eec61a44ed8b261d22159c4ed0565490e2b8856d132d13ae0f58876856b0ad42754c25835a3092920c659239d48fe45584d9114948f66cf83f2a4770e8c0dc5191874a464291cd13b20a2423290fd21f13412d262c58f7b014a2d2291bc5e90bda0baa91acf850df91d263a4896f03d6261a3a4c74903c225b25aac3ad16a948ce1de86bb0e1d48c62c384b6a03b162425b4fc59f8a2682117c621203a08ba917c43d05dd3f164c38b5913590ace1598fc4a45b15bc2b8856d156d13ae35b84eaa23f15bc2b68a1a89fb447c70244f589fa13d2747ca0503da26521b2c9bd03da262218bc365062e0d9451e81eb150d0d960f78364862f079418b4387870e0df41784a9987460e841d28a989ce301c4734c0450129099e13381cc9a4726b405b89869a3f01147db4c3985ae30e268ecd231cd2347c11a82411a3939a669182430472347268fcd1f04763992691cd231cd208c411e8d1c9cd33a3c1198d3a9a4739c473482371a4545de8bb899303d625ea1c7c38f07020bc2764cec903da079c4c3522b981e27e259ac56f0ada2cd2914c7f10b390c1e1d283072015489e31486f2a44b3cac887522387961de62ce8779039d488660b81cea43f443c4d94305879e0c1290ed21d03ca07bc4d4521d92de079c4bd521b86a60cf44dd5219867e25e28f7c3a1074a27621a2c34513f1313600b8c4c8e03191c1d787009ea72d647a991b6a2170f348854c5583c6315228ac5151ef1448e3ea9123206a12ea271c4e30a5915562aa91ef010d1e7681a8f0b037d0b1e3ce82c6a42f17dc36051fb8b0a0712070d1fb01c2174290ac07302d504860608121037d46fe00791bea427011404840e18722008c070428d842e0d0c1468304988f089c62380790341445610183a722294846069916ca06340c41f541c18b1204840e0520f8f9e2eb2835d06b0de148360a3901a995f16446574c89877e32225a0c585077e03045a0520b8406383a904ce0f0e133c348918708a40f0a5c8b652058f8a46da0e0c0c30381480e1cf83eea4030e9437f51ff809a1b828fec4ef0ad11a8e30f86a2993b156464e51a184920e9c1bd413d855a0cdc09e42bd87b24684874425f8f360dec15e825e8cbf0f0432f4f6b87523daa8fdc0210036038200cc01f0032039262ac3d918a93d861e68f60a3f30e7c8f551f787460fba7bbcf770f8947d61a488350a3147ce0a1901aa3c715dc8f151f1a3ce) (ReplayFast.packedGroup 6 0x2c0c54886ed1e1e30ca0c9c689198d00be01785d90baa322c3448c94805f02ec2ad838d18be20c441788331f1a41340178c8f21062dcc23e92ab24ee306a017d2db252e02ec0fc85f705ce18ec0c98c9118ce2f1c5a3847d16ba01740178c4b830a022a5a3c0e90df21bdc49385d10c4218646258c8d0cda2e720c9c2e701764204958803d168e11f47ed853d0325317e30092db0176317c31d862a97bf49dc611463b85ce180496d929701764a2c63f8c67178a00f484087d31fca4a2431d90cd17be142c0338434a513180421680bb071a0e4c9448c49086a08ec2858b5b259716fc9558324a51702ec2ad838d048608e463e8b5708fa4aac9454c7d85ce17dc05d86f90dee07e49658b75168e18ec31090cd16961744298853302f6236262fc0bb18fa18ac121823916e64b2c62f52dba52e4b6c96b51958dee18848ca52db8d2a485c2a985610a121a4c05d86f721660b740ce8f0b0ba616cc2f983670db20c6c285819325b6321c5b48cbd18ae00cc80487e11f1a09cc7f3849717194b6e5bc8c63047629c294cd2990c554a5e94b8693258d1b4e3698824a5a311f495592c0a52f1a4c34a9296a59711f473452ab808a11f47ef529996f208ec63152978d86403c90b9290a167013c85951e988fa066c04c500f998e2e6e3728ce28d0b08dc807410d9832132c5cd40bb888a043405d8685087a47a492e868f2529497692e844f0896321292ecb65088e2d728f4c10d088a1a1421e92cb01762d846418455192e31b63478ca88d0b02ec63687d504e61a12636cc6d017542de6048b4f08963012636c7590aca154c3468c71097d1d662b285530972051425b46858aca154c3ac87d509721a1425f47598aca154c32d8693097902ee636810d2596111493d8b6919361f543e0843d089e095c15d848f195a42dc2818b8d179a4a64001cc11036a060405d80030ebe1d62636c10d25960e147f687c118da47a422885010a66328c2a385bf255547a67f683850a0214cc5b985470b7e1b945ba4c6da59604347f68445087a2e9c63691e90b522de28f4c4510b5232a27f6d29716c211245ae4c6da59604346368c0908a22d3a636cfed054e4b2c0868ba70aca156c1c685530faa47a434684bf18da3cb48d8c4ed2362260a8f4c3850aa60fcc098879c9fdb0e142ad838d0aa607e45f083f31e3e071440880bf0f3a083c08d85b90052429c5f2d21d1306282c0f189b097c345dc4c18a0b03d2266a5d3cfed16ca114464b410da596111402292db174e47a40868c9b013201bc03692e117c904365d387c1008a47a410885f304160e3496d806b0ab601b40ed806f0aca154c13984bf17c2112465e8baf17d62e3424b810d18212f86222838d0726321c6258be120ce4b7c6334ba7a5b601ac965844524ba4b8c96e92d10cf62e9c2238bab099632ca5d3cba70996323296ed2dd08794b4694692d0a5c7497496592e30bda17e49468c9aa5c74b2c237925d008a11142b28553041e09cc25e843d251a326c3488ca8a4bb111404c92cb24ba4b8c3498c9aa5c74b6c03692cb17ca01bc970cc4f071a0e4c96f819f18d54b7e198823905f20c944dd525da5b60e34036806f07264b7c22492e106620c9497292e3070a0e4c92e8be0a5cb0e141c98c4b24bb066c92e52e385f208e44dd52e1870a0e4c0cf819b24ba319a96fd2db00d61a4c3408baf0996330296dc045088a025296ccc9b25a3321c2238caca59711149658e7125a14b2e96591ed088a4b64643843d25b64b762b2855301d649bc25e52dba5b247b496352d9a596116493ed2b325b21ba4372927d242e32d434a8ce2a5b3156c20781f90aa61be42b283990bf21a8c65b92d78d2a3392959c6f725aa4acc64852d58dd21b946339217191d4b460fc92cb16ba17e42ad840f0aa61be42b283990d462dd48f692d116d14b4e3748b5aa5a314043728b72a5974b2c22b844508a639c45b2869516f14b363758c6ea0df17dc2f985b30bb21014179906f00aa01ec03e807116962d5c5b68b731686180c3408b710c660a2496692cfa5722dd2966c1f30d320c0c2d8841d043d4b2e8f692cb16d2111473851ed83f217b48f652cb88aa4b2665692c78d2a331a8c2d0bf230a20f2962c67d19514b0e60d86eb18014b0693b8c10a57f00cc81f52538df21bdc2079252a57b140c92e52bb8a4e433637b90cc98c3485c62f92b90dca318295cc6f725654ade2928fa0a1431bdc85052b5a42e2dca959c61f0a461b62958c5d908ae420a957c6e5000d4ab622b8c84a5571b9465252a98dca3362942c6f92509485e37b86f5242d3ed60398fb4a54f1bdc37a8ca50dca328c90bc2df242d4a960458187182129c637b86d90db6142c17a8a70a5471b2c67252a18d9629c65389008a3db1be437b840f23d94a7e02582730dc14a7637c85650732156c2a98c911906103c351529b8eaa301294cc02d005e2df293ec50124f9337e24b8fe681db115c076478b881e1be437b81f90ba217dc94c878b19bd4a6637b878b19894a5e228845719052c563658b14a52b32542258b7892971b2c4a5509b8dee426a949d29318fe337e3758cdea5271ba493e4adb996e2abe3748c6e95171ba4633483f9d9226c450581df13350c5e18b883f1516078c0ee8aae95172b6c0f48a8aa52332043748ce4a51f149475b528da51a11342298c82a51b)) (q (ReplayFast.packedGroup 6 0x2bf61cc85d50176156c1c68c6700662f2c1358b87091e4a7c3aa8c008d4717f42ea80bb106218ac5f482430d463122234c3990baa02ec5ad8469106218ac37586e925162dca234cb5d0732175405d8f8d17962cfc2348c1295b703b440992b925ad204e90b86270d2a403a076c6c70732175401780bb19062d8407688131f1a20c45f48c4f232a4a9a409c0bb17962e2413991e1206a328c16e8b97179103b601985fd0baa02ec6358243211620c44198f8d209a2f2c1358b89091e4a7c5d480571812061c07646c7805e0c2c23e80450cc602ec1cb838d1cd23edc6278ba9053e0a244f046a38c4601f42328f9a88d311948374419999e1b9495c800687331a3434a8cd4861711a47384195991617cc0c2d2d5253905c60178c9723da32b404d802f192e47b4656840f0df215941cc855b0aa607e42fb86a3242e2b6a04dccb50dca4ae465b402f805e1d640b8830b032a1b1c656809b196a1d1420c81851e160b74966441984ae0c2c01781950d8e32b42ec80bb19621064659863304e62c1220cc195005e10641398b8a883306540178cb104ae0c2c3638cad0bb205c405d86f90072125c5e587d716021d5c629823b04722d94637841910262eaa04dc5d901761be42fb8745182632c45c5849717961f5c41c8afd04ae42ac6598b0118a608ec11c809a95fb17dc1078b99008a31bc1218b6481372d9404d8c6e8d8f00bc0ca8b470bda0654185802f01761be437b81f919622bf465986070c662dec2e886130c2e32dc62986c718e22e2a363c1f30bbe101c5e587d31fca1ca4363900896f706540178cb115fa32cc319830b0bbe17b405d801501b6095c6098b059716125c581cde117952bf60ca802f0cf232e20cac1950cf6065433f8afd032a05c401787590df22c0466384c516064a7c5c2823b04722cfc20c8b8696070e5c1c68ba116f608e41398ba5206a42d40674afd832a19fc66386f9032a2c0418584c514821f4c7c68fe510622bf2580c2990c3a19ca57ec0bb0dee318c804850b15fa40e49484afd8616176430080bb177a106494c47678eb21d120cac02f0eb2130c0ca874519950656261830b02e202ec2ef8491032a2dc40198fe70fa63f943b3869119b91d9e5b88cc10c02090c11d919718f63174365919519b1065626185650ab6154c2b08afd032a13145da4195998201140b8838d08321d9c0358c7b0b66484c11c820f04223174151819524712bf637c86f703f217b46ff84c5176e0a8c62c862d1a3d204e04f80b88ecf05c420c876718f608e462e47458df21bd42f98744883301140cf881c82e305c4185c02f190a325433f84c3191905c6017875901761be437b81f908320c2c2f68bd5061617b420c85df02e200f401780bb1026420490b87d30fba31bc7f2874f15fa2d9402284811fbe3e7c5f38815196d2bf602e8c4a902703fc0c2430b82e203fc2a98561061617dc284442da07e3dfc5c9430b82e202ec18584190bbe05c401e802f0eb210b405d8cad198e124457c8fe709061f5c0228839041e095c855867f198110660b8802f017610646588b47061632b220cc17101fe00bc3ac80bb0aa61584284830b083214c42978af909aa2bf220cc0bb0832204c3658afb0a76135458248138d962c0220cc5f70df21bd420c874584ea198220cccbd1e72001a185c6011cdd05c6017875901760c2c0b8803909262be4494841b0a621f4c58080e90d961d1420c86010ce91d1637c86f703f217b45e34419998a43342df927118ad05c6185874505ce00bc3ac842d01762c0c60d881309222be420c84830a7e3e344188b9302e22e325c9c6012115204e40990b305ba17cc78582731721204e1738b931606317c0a2881298bf31dc3758cbc9727333c0a28b92983717642f18cc29607013c58185ed01761be437b81f917ab12445ea430b805e1d6405d81f9061632b42f68b471962306c24b8c131715306e37c86f717ab2be44948bc78c5a1742185c74505ce00bc65a875901762f1c658830b17162f540cd81708617125c57c853b061632e437583ff18dd05c6139817097ab00bc3ac842d01761bd460982730bda120c57f8af90c8e2b925e5c03919bd2f1e1738cb50be642cc6378b470dd632b25a3c68319712c0e2f68c13013a2e42409cb8717261bac5c64745805e2f2c58187590176154c2b085090bee204c3a28bcc960712442498bd1028a2df2409caf90a622c0479c86cb17a91d163008c130cea2df20c9c61314e100be0c9802f25b61a543758c808ddb02ec2ad838d18462de495592768c7702ec2ad838d25a1064e94b8693198a321c01780bb0dee156c1c681930b661b64285852717d618ec5b4847d258118ee31d8681198118ee01980670bc602ec30384351cce1f820c9d2970d26331496d8c87005e1be437b8193009e083c31d862107220a8c115463b98e602ec62b863b23d22da231dc069006608dc53886191982132c5d7863b0e8a4a9231dc0e91fca204c2f0900917d60bd428581911f69064e35381858aa61584284402fa5b64a5c34980bb071a0e4c0178c8718e6330c66282e7179a00f40c98cbd0bbe42043e98fe50c76061462b823720122da428592ca830b17dc37b80bb0df207e431090cd18fa17442998531030a236231dc02f0d26330c37a85f7252e064c65e82e7190e15941c2855318262e3425f81c7092e) (ReplayFast.packedGroup 6 0x5062bb859b0d8e2062059c0b30c861c9c394814108661b3c28b46c789a210343b8874d01623cac8d68641097622aa312c9650b021892351c3cd07d91a861d887711e56408c3a6468589aa22aa33ec493092230b233dcb811e9918ee2d48c210b5216842d28c231e991896208840d22e612e432080b1185917de2068e3488ef0e44072431388b217640198fe71ff2015a10ec3130439015e02b84590111106602c841888e3176c3154419806205fc11e808a85bf1af42a34195876a2d1205dc5df179500be2be9242800700bc3e0838507264af40ca802f25021f0416f80bb0c42000c7f7802f0d2a4a0405d862119ca204c001c02f250202ec30b800281d7419c5bc40bb805e02ec0758003032a4a0420a841924fa189220cc02f0f820b7c05d80eb00061a040ca8fee81d700bc23b869325b9000e01787c10faa49bc2fc90b3032a0aec12b8cad179a2e34238863b006a10f45b4848f000502ee01781952502184c964802f01d64a0430c861f08321a546318cdd03e600bc238843d0f820b7c94085fb0faa095c2fb802f08e202ec37a8aff04761bb22fbc48f1952338c66a84070bae18cc85591b9106d1066017926f0f821f5496e853f0a7610622f6c3b11ea911a626284c3176d06560ca853b005e06543ea87c10a7e49bc20cc749054e2f8436e426b99ba130c654419589a24b7401740ed98a2074204bc56f24d100be0fc80ed005e47b404b90650c4601f492985f7109a0a5c22185230832065466b84c7177106560ca84c7255106563728bba81b7131c5d7409781b600bc8f6809701da02ec0ca8c8718ae00cc2ef849103e6016c7f387d30fba1d3c044823718e6485c661846919821064304826a88d319fc6634419975e131c660426b990e177c202826b198218cc394869925723312135c29b250906560ca92b3005d065607680db005e025c05d92bf1f1a20c45f481950486318462441958176025c06d80ed257e3e344188be9211617f4631867f18b9036e01791ed081e025c07680bb0df21bdc0fc80db032a322c65e803309262e44025826b1996186c2e885f7199e106462d823b00b609cc10580890e8e3e345cb86eb17a20b7463b4419832a00bc1358ccb063701f4426426b832a00bc8f68cbd03f209ac18d8c5a84d7065407680db1916124c5c8802f23da32f404b803309a21d6405d823b1cf64a7c5d940db81da13443ac80db0e8a322a06dc02f23da03b4268875904d6025c01980ed1fba1f4c074819501b600bc04b841918b6180c02d905505ea1b348508006883300bc0fc831ba4a617dc20c40db805e025c07684d10eb2090c3a28c77242e1062017c0ed09a21d6401780db0e8a327a06dc02f1906036c64d85d901da134404b807f090610143ac80bb0df21bd424892bf166e255c57c87d3048608ec6358c4f242e2c046518ca10c6617f48dc40db812e00bc641803301da02ec33d8c9f0bbe12447f387d71072036c12b831a81b700bc64180ed0cf6327c2488097006602ec2ef8fe70fa603a42f684050df21bdc0fc8ef901b600542e886130c2e11a46528c4f19461a1416f8c6a8cf700bc8f686831951025e04b802f23da2d846ff8257190617b407684d10eb202ec3a28c13193e2e242ef849117961f5c41c831ba15619ec6504097805e025c5b080450cfa00bc035831b175119f6048853f01290c6e076802f098e328433f8ca882e3131c5d4409781da13443ac81710636025c3a28b6c832b03b42688766812f00bc0fc8195008a03b426887590176156c1c6839308da0c4404b867d1fbe49dc85f849317b62cac5fe8303183d19f602280bb0ab60e342368fdf24ee30540a28b80863705c407684d10eb209ae3a28cbc82e302ec0b8826b063633042ad838d08da334c3aa8c10863702ec2ad838d063632342368cd325350c6e022838d07260c6c85f809780e211b418880971fbe067c194431b81da124402284d10eb202ec18d8c5d00e211b457c80970472067c63d431b81da124405d855b071a0c6c2368cd3250d0c6e07684d10eb202ec18d823908da2be218dc071008a02ec2ad838d08da334c04b8755033e3002135c171081e1be437b81f916d22dc430d85d10bee06165b986e5259d05c6076863302e22da45ae85d50bfa12440c28b3f0cea29043e987d7107219242638b4304d62d5c14b906484d72d7420281f304721ca45ad86a92569061607684d10eb24a7c2638b4282e305c41358045041e09cc01781f9030a011410782570baa01c40768491215620ec3ed8a41207e00f482c8b7c84d7011407686330176321c2ef849102e2083c609825716062e320b8c0710b661a82076c0ed02e200bc135831b193511a62fd86110c26185c6508ca5189e18cc34c81f30e510c6e0178c6c84d703b48f692c702e103b60b880ed04d6323433e8c9484d703b40b8826b06350636036818c86370c6c1858b710cfa2de21ccc75518310c6e0178b610176156c1c692ab08fa49dc604426b81da05c4135802f258a3282135c0ed02e20e6405d826b242e1a0466b831b18ba2fa44188f8d24e50c6e85f831b255109ae07681710d02119431380bb071a0e4c63d824304d61ccc8c2832517e22bc417e878a84d7187c93f40ed82e22b6c07686c70bfa0e642ea80bb0dea11a43518f8d08ca2bf41218aff0d2a49f40198bcb04d6191c57282731729))) (q (q (ReplayFast.packedGroup 6 0x642350cf6f221d06465d088bb0e6e15fc3508bb50df619fc4b181908d432e1c4388ba111762e1c2d1858f0b1a009c00e816b0d422ed42e085cb0db2235c5dd842091af243446b813f0d9638025ddcba11176163c0f1887c8d432e8445d858f0b1a2ed45c386a108412ed65d088bb0e6e15fc46183c30e3a44a25c3cba1106f14f445d4191832220da5bfcb8703a11cde39b8b7f113d24a66c682351b2d2486494892f0c8e24825bfcba1117619ec43b8733874600e405088c3114a1ccc2a0853510fa21c466688b28cf721dc0f4853d10e116966be85a50b422dfc33d4ba18cc62e845da87371156227c2b683cd17731d6438c4bb790ee008c00a80cb118622ac2e385b9110e198405b8d98976b2e843424bb38a0a0ba25d7cecf1dc2112c6af47378b8e17043394413881a104c09287368ce70a943394ba58b0212e25d0c67708221034340917a972f0f2c8db4b9397262e5c78486e71d692e5e37286eb1d792e4e75d8f130dd23c1a5c8c92112523f3c4974b8b96061fba5c4c1ed113d252e366894a970f2c148aa90ce95cb103c2068ae4970b3fb493d4b81a2be2d625bec87703c221f25bdd25b1e4e460a5bbc57107463f325b9c56f16b70e947e64b4790fa07944384b378072230a582c40f081a2c146ac8449165711446a24b05881e103475f86cf1db52c0e2828e8496033f241f64aff816e360a57ec4d50b392b968cd8b4c95b7195c8884a41a1aa3de24b3c1ab0b123d324b2c35b080123e62b8856d11f11ebe3d78f7a92c716e42e58b8f0d81257e1f181532119255e1e090da92a706dc3b887c70d45253631386f2927b04ac34447ab849203643d548f58b0623be38f88e78cb244fa471cf7911bb463c42848d98d9a3a4a465c71f093123167a29182902b0f0c36047af802a008c918871f0f5e03323eec3c3038d1cde2c2850885db0ecc1764689881a104c35e85830a1119a61a182171d25182e3658f6d15a1178e37a81ab0b163d32176c2b106b60bb22a8cf8b129914e6158835b07b60c921c5c4d51f9d07c647a8959016e24c20c8c1f11e9a06441c58c208807231447e813f11dd0e2e2068c93081e329c0d581ad003a0054344853b03a2112c0498b76832307c47a6840d082614242068c93081e329c1c5819b03222ddc610853f089649da0f8c393070a000c0f885510806103420985088807000c622840f19520e34206819b0322067494a8c8118460b0493b853908051546178819d05d5120636c92a283e3103464a8003188a00fc2f1840f19520e141c985c1004e00742e584130a1207c415d82eb0262182c22285310aa21b643e987dd19ca3f9439b881504122fd4807816f06321204631823316f1182e37a85c10b9621b4305852f0db24a8c4ae460b91b2258447a895f03d600e20f8c1f1080614c4436893c880717042e586d92546250a0f8c003188a07c42068c950bc6103c65485c70b82100c013801d0b960b0464088cb088a14c42a886d90fa61f6c67280e91fca182c34c8815101a2fd40b7831905ea318c034821f050219a43398cdc91971bd443686af12c121b62078ca9081a007400a8093252920de208841319c2338c2b448139a3608cc70e478ba0d238423b3c7170eb33ef42cb475786aa442a399c57d0dea104420981ad0e651d3e04a8d1c8e8b0ab4906463d87be18f2399c58f0ad11ca61f291688ddb153c1f946a191c6254c0f189168d13232c473463b803a32ea28fc4c31cb910862bc863b0a3e39342078e430a2e00e405084210822104c2b4858f0a76189648784c50986430a28fc039014210842d385178c76103c6118c09181a19fc2618c18884306ac29d88f48143103c2104039881e028401c84218842147c28b8c07088e17da28fc40f1812112422387331821145e2d386ed0bed108620686a080730284222840f081a1ca439980391c5638bc2288d0d1176167c40c8f2b186610840cf86eb1c3d108600e8015012500e639480390162189201cc0a10a2e11243948733088a39142258d130a3e389472a801d002a35fc01c868921823f7c0498dcd1bd605d407784211032167c45d44219e8e3e547958c330bc61082344c4970d12393a28fc01d002a147a28bc0a10e521ccc222840f003a005471c84571a1e145c710851f833e024a28bc0a1081e1ca43998e39181210348c384110e8a13d43748e410a3e145a3a2c40f0e521ccc71c86eb1c7d1cce34886931c991ca605087290d221bb2394c40f081a1ca4715844d1c5d1ca622384531c711bb6207840d1c6a111c72146cf88ae353a363c34b230519f67b98b58828307d40fb837a8143028445d81410bef18ec6058c0d0b4e3932059c3e503ad02860a085770b3a02cc050840d10321dc479590e30e9a30cc8d680ff01621a9c32091c8816717dc05988190ee23cac3a68497235902ce0a085770b3902860a085770b3a21b42fb8141114a100c40b88190fea200c3b88f2b21c61d3461991ad007a02ec2f187d30fae14fc29888390eae1aa446e8963020202cc05c809f014242ac26745f7828210342fb8e2c8c4b22ec2bb915f0e9917de34a85f68a2f17042e586d88283229428b853b028219f426886248d43301471a8c030b4f169c2d18f4c8cfb0504298853b0d42218c4b385c1081e172c20686d90d963f442618ec4828313540a04517914a19f4268853b0c4a) (ReplayFast.packedGroup 6 0xe636588b2804717042e580150a6e1b64011801d004e064420780a10bee243c4ae86cb218e18942638eec803b005441b87af004e007401c83a30ae200542cd88171042217c3a084210aa21a1488091eb07c6054c19886c3211a2512210c7af003a15c4013859b10321dc478d80ff07460054344853f0a6610844ae89430a2f135c3fc44218f5e00742b880270827166c40b885f2205007600e81ad004e1ebc00a927912061bd42c18f4d0b2223f47bb893d11e10fa61d183e8881b0f8c0a9835d2119024e2cd88210e8247da013c01d004e024c45d8b8910ed024e33d87ae8047150400a401d971e00542dc85cb038620542094015804622ec2f181ab002a145c2d38420802b008c45d85e30afe06ac013801d002a227c43881e310fa163c7a6853b0126229420685a910d9178e01188bb004e227c438887703d21cca011c0270046227a212cbff1041008e409874f003a008c43b92791186178c44088b30b22038c3398893073e1fe42688424910349e44618f770ce6224a409c02724911ebe013889e8e9f009c5c4889f10e21a3e1ab86858ae2166c7e485a48d07400c40c467382621a2231dc39f06920fb22e7c3d70b8f19b47df45a587461a8a206c40f081a173a28fc5050fdd108621085f689d70f345aa44039c82396c2618e4a83e3130c72641bf821e43fa0cec3db0805035e70d8e5b051236ca013c2a7004d032e3ac8f8a804f035c06588bb03e248c447c802709d606fc268819c83e3035c01380cb117607c4275c4eb10e107c606b81f088070d6c846417387b2208a06bc0d70b0a0ed40118c6881af06ac0b985851e9a0ed401381bf09a2032c45d85b9003a00542e583f3171e03fc109809108061ebc26d868f0d82150c2c88b4701ae167c40d876b0a3e40dc19888710316020c452451f92461abc497447b9a6608cc1208e9a88ef204c70744038b0a3e040d581731e9a009c06588bb0b8e007401182a504aa11dc5a3840288ef0ed40d583df0b22499c17b841181f20e6a115c5050e1d067643b888717622e0445540278b820074013819d082208aa0cec5c1002a16e4107801d033a220429f86310e9d0676013819d032e3d9a208c5c1003a481c84a4027a286009a06bc6951cc1009e06588bb16fa07c406588bb16fa2204013801d002a008c1db82a50e3e035c74e888d1a0a225a201c5c10b8e172c2dc80e10322103c72e8e43099636d20f8cb3710ed06fe0f8853f110e06fc0b9840310e2032c45d9231168e104420684eb118616241da901d12ce0fcc2b783af0c82164407f86ff1166214442b8b8f0d96217c3da88930e2e0d4435782ca880707c40df84111fb2032c45d81bf2462104420680150046032480e8641080510960c888d7098613146d844218322103c28f8e4283e307c40df80150822103401180c9174907c60df81f11149100e44388c3075e0e662b787390dfd07c6208840d203a0ed42c480cb117600741f990c109ae103c2068b050d062eba0dfc0cb117606fc91f81bf0b8216e431881bf0b8e16e4013801d002a008c1cc8661054a1ebc04e80cd012a035c0318b05124e07c44944399873206fc207840d1dba3b2c778844911490e6620181910c820e6438f86968733100c0df801d002a0e6404a8b04880706fc2e085b90c6106fe15281bf0e3e100c011801d01ca06442078ee11dfa132c6e041bf837e100c5db41bf819622ec20185b9081e007400a840d0f5e06fc241820f00c62e4415286911f72357c1198e96837f005401180cd076a0074048819b037d100e0658685117504360868c0882e706740b9439992b224c4323896082e705cc34a85c70dea16e41cc866119aa0e642ad817300060e342a986f5019622ec2e0801d002a008c1528693124208ac06684e108fa3e047968b7d1c0630421ccc40f02e60e6434a8ca8873305cc1cc869517790e660b9840d0322132c64684db073211243498cc08733156c1c68191073105ce0c8840f02e632cc64b8737033b171c2dc85c10b96008c0ce41738b8e16e42e085cb004605cc0cec2a508ed05ce0c884690ce5032e3918579019503b622684591a85032e0ce80150046100c26884df0b42137406582a70b4a05cc210853701d905ce00e8015012903b620185c10b961b642d289630b42137c013801d01da3d340d6817308f503b6011838d084a0a9407645a5880616840ce8023002a137406582a709be134400e8093084218ec43b44218b4a10840f8463b921a06b445284251e99100e2d5858d0b82172c20186d912c6252c31d49638b8200741ed8e9d06be0dfc19382a5045518ee0c8840f1dfe3c442618eee880716ac2c687df033a18ec20188d7121a21da46bc191081e38dc6d584c71c7918ee3ef863a8807009c00e816b0322235c26284c31b4e100c6d848d7804e00740b588d71b4a36b4201c403121b21c40ee887c91af009c00e816b0322132c6fd8e47039621f239bc4cb175519ce0c8840f194205c464b45cfa4ba325c5b0845519051096207840d0d262e12210c40f081a42dc5728f4c833b0a9c0d586731e9a16847748015004603342c7858d0f5e0ed41f985c10822172c5f6819d07ea0f6c37189631725067600a8ee9004603342e785c70b82103c00e85cb081a446c0ce881f084a230c5bf84208ce73ba400a80230ab60a9c2d584dd019906462e385c10ce6)) (q (ReplayFast.packedGroup 6 0x3ac6638085195201ec2ad856102ce14b411283dd16f2113c0c9416780f6021465480eb198e019c0b38ce503320e341c986cd15ea0cbc30b8231a0f608920ccc0eb198e0214654807b1862318c36685e10f1e3eb403380eb198e0214654807b0332089681d92948333000c0cc8c4482cf03ac663850b02ce4a8a0ccc5010a06338c2f28bd882cf1bdc30986d880cf03ac663806702ce3374308850b0dee12020b3c0eb198e0214331826b0325019e0758cc7010a32a403d8afb0332337430380670fce10740b38c6300d242720b3c55b0ac2059a033d009086a318c0338c3117e9066600a8afb01d6331c0428ca900f6000c62286f90dee156c2b08611124a17442e985eb192a18343f0900918c6059e61891950a5903ae07581a316f103ae03d816701d6021465486010ab60e342288199232e142c2df831d17bd066600181991889059e07580851952156c2b08ce503462de4228816717ea14b42878afa82cf068c5bc8ce501d6059c63180851952114495084510006311430086d1232e06663f2883308e1059e0428ca900f60c6422886cd15e103ae03d8003188a09040754085800631140b38199198e08d4042419982ce06642a985610c2a411c83d850882cf059c1129093198d08960b392b919ca14045cd416782ce08941188db717e908c62ad838d026e2f7a112ccb902ce325495c8ce50df21bd41128b9505f22be42488cd504f21984343823085f3059c0018c45192a179c01f92b919ca15942a9848f096e1a1c66385ff210d08c62f7900e844b32e464a85650aa602c424984b9141d068e833807a82cf325403d8167198e115c0754167992a059c5bc845503271a4c65c41678c2a154c2b080712182411c2844085a0be318a03dc07b1902021484d8ce50dce0be467140859902000c37b83850dea0e4c66386eb2522338c36d85b3046101ee0428167195220f403d8cc70a464a4203dc08502ce32a4311807b071a0e4c7dd92570651059e00a808503f61be437b8167198e185c23a85d082cf32040018c4503262de411e803108a2176c0b38bf508321d1c7d681a30411059e04283232521021617a8c81000631140c98b79047a00c41c6839318c60c9c192852b195217843c78fad212e338c0d1852704123ce42ed8cc680f732040018c4503262de411e8031071a0e4c04282f506220894631832502ce01ec65485e10f1e3eb484b8ce31e72068c8ed8cc6844b02146408003188a064c5bc823d0df21bdc2ad838d00ea01f403c82250442076c654839108ea331c2288755097b2b9c0508abe88eb32040018c4503262de411e8385072617a42f5923719c64a541608aec86230e341c9832700f20ca2042cc81000631140c98b79047a156c2b0808500fa01e46548bf50622339429682fd0a1e2bd2188c6f71a5902160428ce5062242846544311810a33946318c81000631140c98b79047a1be430783110f262e7483c828117ea01cc5de828925063372188cc630c1e02146728c81000631140c98b79047a00c437b87db0622338c84b878101d22e7483c8bf500e6149c5de86e30512186466e43118a02426c64a92b1198d021663180551902000c622819316f208f4018808f0f1e3eb484b8ce3010a01ec65483110b9502166408003188a064c5bc823d0062318c02a808f0f2641345fa817f01090c46280929485f3000c37b83850dea0e4c5d991e484632ecc81341a38006311416082bf19c614145ec41938622318c0c98c810ab60e341c981a300d601b45de8bf5064a076c17c8abb0396308a0d1c1931902000c62283850aa60e4c0d1823101290c460c98c81000631141c285530726473479d8231972a010c5ec82e9038e0afc54781b51845064e0c98c81000631141cb8565070a154c1c98199214608c45ec82e918c60afc8e6806f0d0e2e5423a8cd504fe12fc5858c948327000c2d681932146331c948801519721be437b831118c607ec8e68f290c4217445ca84bd19ba17c42fe867519290c461888ca90986337430c8a70832716b46408003188a1704631823118c632042dc8ca90b96064c67245cb871a0e4c36183271fc517068e68687097916e6640838d072642941888bf50652339417e8af08b5b32e46408003188a15941c68553072616b463182310b72170464a844719524294188868717ea0ca46728cd5096e0bf42488af28b8332e42d685b91902000c6228c63046217ac6408003188a0e141c683930a0614041ee8f9f05d237945fa832919ca0bf457445b9998e11346548311252116b665c838d07263ca42d68cc7089a114c6548c9507ba46122d6ccdd197216b42638bbc8333000c6228199190208f41188b7924aa318a0ccc0150006311437c86f703322de41208233198e318c0fd8c310c2e17442f585a78d2632542ad838d197211545ef41998332026225eccd51972000c62283970aca0e142a984bd172a09fc24a825b161d155669081b88aa30d245bd45178dea1c7c2aa839a884334dc69d844d1a71103e2078a490696291a207c35106ae2baa0c8c011208100762ce88210e820e9c3634015803a14cc00a40a1a1723c8c7ea4039873e145a013c39f0ff1008e1ae9074803b008c45d801d004e1ebc00a8039122e3ddc93c8909127a247a01cc7af079a008c45d802700724404863886510d2201c3f888b30f5a167c2a284c50a21) (ReplayFast.packedGroup 6 0x36e00a8162815f005432640ab802a193a04dc0150d75023e00a8f9880cf00547e94055802a3f1a01bc0150ba100a600a802880633e6c2de848c800b10f424484a5094e123c3ea82570f8214042818037006210f424f800500aa019c71b8d0f24a238e2033c0150a0210f42438489093e15642af87c10bf207e45b7928f0d4a0acc2e88fb3087201dc0ea8971137e267c4e1813f1bd233fc22c8dea80ab00142808055251e065c71c8e3f0dd6388202ac7c10a021f541dc85470a6614f40ba80310a0610f4244849f094e156415d82b31f66015403b81d5137e267c4e189bb1d02051c6f440559af6343c6e58de7005a03bc088874b179d00c621e8489094a129c24787d504ae1f042808503006200de1ee82b31f660154037807100d6384c6bd8e3b1c7e372c6f38dab03e6177401a80ef013e02e43a9875b0e4e20ec2d7864a80630054280843d090e122424f85670ab2157c3ea87c100a617e400181f9000a00c45b7862f251e1a9415985d11f66186c03b80371a2e344a01bc037047639446d784c71c8900de70c8e15098e36a2018c0031c6e343c71c8243047611647108e1308d609dc03a8079052a07542308daa800b424c3488e428003019c0008005006200dc34a808f251e023c1c68393064a428404d8501015632dc2298c90815702ac2298aae81571404545409b811e0e341c9832521424a4a047c393174e189c0c98501008e0e347ef8325252616fc2998098811715bc3d6859b06da48d203dcf3d140900de0008005006201844df4031811600041c6839300f6000404d808f0116019c0028031006e02ac95d92928157000c1c9838505d2156c1c681a124ee2f6c5318b4f02f22f02018c00307260e14174905f0c4e1bdc2ad838d0dea1a5436085010b6617bc01890371cee49da018c0030ab60e3401881d1214e08bc0558c2b0dd23102055c0ab18d6320c5b0827d179102ae18792d316e900c60018c0917f22d3c6028c0d182a00c4216409b80020014045808f0a0a156c1c692c303a2429c1179292811f022c0338001000a417c0478695174d023e1c6839300f701bc802807a8117019c002905f03f6189c1cb85650726158414c82970d2a026c03791cd2182022c057808f0325026e5d3808a811f00541ee804707f5022e2ad838d0eaa043203dd0510652089a039c03100b2022a030c00300e601846154073800608fc11c8c2680c308fc11a8c48800b01ec002405d867a315201bc003006e30ac61f82c3178500de5e982c1058a2f12002c003186e00046398067000a2da411e8031006e315c02d805d00e6026c662808f0f1e3eb484b8cc300c211542808c8681371bdc1c683930a56187c19286da80bb019c0008005006e315c0018c73186e2da411e838d0726172c662805d0a562fac192900080bb019c34a867f02e100de2ad838d006e4b045b4803700e60174643845500c31a54656405d83f6494c6398beb02fe01640018c37006208f42fa8cc30f06425a01bc0370a4a20f201bc003186e2da40188c73047a326c02e8073006e05d404587471f1a3eb484b8cc300c2321c2f3908280c3000c37b83850dea0e4c28385f505d21b0201bcc7300e62da4030803680e71a5407540618a06000c61b8c73070a0e4c174919f179900de5b48b851822061c4be40059822019c0008695195a000c61b8c730aca0e142a983930d1619fc65e80051f6e010c023804105d22f341f98c87096e2e3415f81b509222a82002ccc101b632b2000c0670d2a059c0398001000a000c11d8241184d001604d89be8003005405580730136019c0b3867f0662000c5b28b5716e22d4c59e83ff03e6180c2ed823508e2130c418882f16c23e347d680e900c22d0c03b8037016202940c2800500020194104876116960e9c2958b750346086414282250502407c0b2868b08822db42e18b9f209201345ae4225964a1c4433383eb104a1f1434f87bc83470e9c00281f306020ab436986350c661e620c2c00316a608d4301847110623eb401b80770bb643142b1403780062d4c59f80370d162db2055c0730136019c0b3867f00060e5c2ad838d01560a7c3aa8bfd17f23cb411a84bc80c30a2403085628157000c1c2855b071a01ac3c8927707fe2f6c0eb8bfd17f2019405585db046a0a042b1407380f632b4033867f1982026c2ad838d18221d5493b807309864adc64d409b80f6059c00183850726026c61b8cad18ae419c60880eb16d24ae422a823300623314643841f0a022fac66181970a062f341788181058a25da04dd067013614040c2845908a62d720c2d2ad16c9026e5d3818508b2026a0b3c0670cfe01ec82f816702e332b466084c31935059e03d905f02ce000c0b88063192e32cc112824116ca068c39b42258cda132c5738297175505c603d905f02ce05c41128003098630f41878b70844b000c2b2855b0aa615845b08c2f1942090433684c715ce0a5c5d44171834611a40b88ca0834701bc5258826833348943e3416782ce417c0c9d28d25b1059e82f80eb008e3cea075cba7195a2da42278c9a810b15dc41a407b8d22019e042806701d6331c03d8003188a068c5bc823318c630c42d3408580ce03ac663808500f6000c622855b0aa615842f58f9f20f6185c631823316f20f740cf8693087d019e03380eb198e0214654807b02ce184c118416780ce))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3dc68c82e51ca6307460f878f02d2090c11d82411c4e386c706905f1c82082472d884d040e005c00690ef08ce052c10e4209983a132c6d9829700ea1f8c235416982d2398a103c2e51ca60a0414c84c11c3505a641880051c660b9472985d90c5617f433f8e5a81ef05a470d8e691c1a01bc07b418f856e451a0b4c2e51ca626fc11c816881ef43046e880f702d3419c71340f785ca394c0028e331ba61e243ed878681733ca472d408d9c96188472040058a060012029c5f9216500ee9478dee800b001471382e505aa394a002c2e51ca60014300831b1c81001660e8c1f000a386c01d8e0d00a617e4233860d08d6083c720807504d236cc039c209065900ee0028e1b00e634641728e53048200ea039c04708f2067c844403b8172001470d82e51ca637442f28781216200ec06b844508a2390486c90bf107a42a46f7403b9ba217943c4904d000a386c18a8d1900e602347318def02ea0ffc8704005800a38341728e53046a00ec2ed8dd10a02397c2f28fad106218aa01dc0051c1a00ec06bc22d1a3100ee22282e51ca608d410a805b08a211647208e4b0076003c006918b01ee1e04074821b0502039406b40f79ba2179405cc5011cbd00ee60e8c1f02d2001c01d825704b636040c784af0b66475c7e184fb01ee110201dc169000e0b9472982351ba200ec10a87610f021e14074883904361a0472d80d70baa117424785b3085500161728e531ba2307460f80530bf2304c1078d8104ae00d41038445087a13ec247822d1a3208ec2288e41000a03dc1178db3251e027c6f78bcf08c602e2103c2e51ca6081c11d85d6840f014c2fc820f183a084413b83f5072a397c1728e531ba2081c2ebcd19062b11e483342078bae0c54103808c862b05d40bc8369062a37ba18dc6030bfa386c18d8e5a8c4313146d9461fa0be386a22ec45d05e50cb62658e5a85cb1a4473142d58a021bac72f40098c3e37440048e5f17323c3417282d51c4e46bc088c2431a31002601e85fd0bb2101435486af0dd6203471381f30012386c08890d91bde05e41968d188c3f0b9c7858e5f05ba1bac713423f9e52396c713823f1c1a0114237800708f211f47198e4b09221bac72f82e720ee0b9416a8dd1235e00f412b903f1f12175230ec56f0d5e211c7bc461b8786491a30cc35f0b7d12ae255849f09e615a2309c011001a05ba17ec0ef05fa05ec0a6460f81fe06ea19dc3cf067512962c084a484330e7c10c460d800618ba2eac5d52155118622986ce831b0cdc86e404380860632118c46104610b7e1de82de8c0f161c32e41a38952068a2ffc003186d17de0018c4484bf0e9c12f45f186724212141c289050503ee85380fa851b0f3c14645ef989a30a20c3c3bb030d17a60f3922284ef000c13b45e787ae3cc2235c00308d5178e0018c38827b0f4409e45e189ae167a2e9d0fb102d17460928c888b9715bc4e345c19602166a012c89b10e600940f688b68b733d6470d427f83fa07e41e0865904fd16c638f9231076e162c4738c688b5f15f432b84dd097616b628087068b4f131c38c44718e3a11c22b2c879116e079c44d43f783f607f40ff8bfb1c3a2ff41fb452786c2149a2b0c6b10d5616c2012c52f0049154e0f4856122de154a2b0c1e903be231a193c1df10f100964398561079a17342e186d903f607fc2b2833106960cac1938137004a0df41f18527120a24fc0ef90e91e464742293c1ff03f2149a2b2c3cd0aca25a418c90e911d221ac86587411236159e0ef85a48acb0f342e685c30db20e8c2dd81fb002607fc0fc85770ac6159428382f90d4e1abc07f893f05de0bc41be892b065e14ec3ae8631090115960f481df11be432c48945638746442a2b0c561067e22522b0c3cd0ac243a47c589488ac30f3443983a30f9d154e36688d08aa3078c666452782560ba2291c3a5069623147bc450f8ade402a283d18107d913f67959148897b162c3ee44b78ade498a253c4f30961129626d8c3a8927114c843416b917e1abc447402583f6006c01281ff02d646a40b74487870a0fca240ce031a0e385c1198e0888eb07ec0fc8e0f1c3a08d43498e5488e3004c01090eb0e1a0332234c3a903d247d2230c1ab0dea0f0c7b1443f8dce38a218ec31d07e110e62b7859a885b06ac216443589fa1a44714442d87b60ed47b1441f8d9a280220ec4d5135910461ef858f214e49d45b581ad0dea0edc5b38721080209b42084419982e07321fdc3e510a90f761288650872f04fc133439389aa493a1c8c3e505290ca61618852864b03641b84323a31e205a188c3b50afe3b5c18883f2821b3cb4853810c863b3f242cd4319879a07a41ab90e91e421692188d27504f22daa187c3a521e20fba180c3c30b1604bc8ab42f98746254a162c66d1f810b0e8c787c485830f340f4839f0aee47d214ac58f10aa00540eb428586ae0e940f18b7a84fb0f343d64279814a012400a426b9e5a0df40e2423d85de1f548e442318afa163c1e183f31dae45e442a81d7014a005202ac6191f1e18dc02a407382f201ca117c0771f41089687188290e9908660f185508413187414c821d0451068e31c80a90919005600a8dc6832b00540ca4193802a32ba0c3c0152479061600a923282ff00546cf4171802a3ec20a8c01502a1059e00a8c9882c7005463a410d802a2d12075c0150cdd) (ReplayFast.packedGroup 6 0x7fe20584070d9614440fec80710ca43e20fdc805032907e68e786bd18f1072e1588cd105e106be204840b0f61066e2a281958d9614420c9c57d0e1d061e2c780db03ad06161d083ea82ff15bc78c417186ea09642aa416b87862d220b4c3a1249d04d60148135017a47ea009c01304f10156009805482cf004c1c8415180260a52086c0130219052e0098310802b004c00a414980260652088c013032503de009818681d7004c0c240e1802605fa06dc01302e1035e00981508177004c0b340b9802603aa057c01301b502ae00980ae813b004c055409b8026026a047c013011d019e0098066806f004c01b4029802600a2032c06520f90256503899703be26b2048c20316bd023633687aa8113072c4b74087873e493a03ec56f09ae2902039c3d71e6501be692806f1d3208cc6b0406f848208d4697406181a6459a02cccf304b635ba01ec47b1a6639b411d8e868067080c74640258d960012010d09921f1006e19c90d2802700f401282a710fe22140108013111e080c44785bb0b9a07e4360816b069e39ca009c021004a21fc0fd8013003607e41d980330d22149c0488d1c806700941d9802103fe07e4174887f054a222c2e485c30b7607ec2e6840107b60f7c44a887901c2085c1fb8db91d2a072c82e80431be5008601282a70026008401980c9110a21fc152888b03f60fd41fc83ff00b2080c447835b112a085c0308c631ec50186043825b170501660fc85f718863d8a019c025054e221443f81ab076a2e3c447820300660fd41ff85f71ec500ce01282a7110a21fc152888b171e223c10183b503f600cc44a842d07b6018420086910bfd00ce0fd81f9042e0cd47324025807a016444582a310fe0094442889b117e07ec009801b03f200841aa83f10f8e1dc4795910f114e01bc5c7887301921d348d6825b0c82383c6648691006501be2dd85cd03f2223c360816b0406382a012c8bf1136009403988b70ade0f34037407391360d5445f83a5221614bc457407186963d4202cc03d00b2009444d83c9050222fc43f82a91e3e229c2b9806f917e0d547a88b8f02d5016644d803d209e22fa02bc3a1067e0ca201ec05710fe004c0fc802100b2226c01e83c1077a0f0c44280c9111e21cc1a382031c0a36140f680b7116e229c38e85ae807b00f437a806f1ec500f602b887f03f6004c00d81f9035a15740d7803d205e0252037c0591136015c43f806f007a0f941f1888b112a085c44a85c303f617341aa86db11b100f602c805710fe07ec009801b03f200f42b280910f1501be1e28059113621fc38e90eb08e21c3415488851dae0d5445383e510e60c9c5aa405980ae21fc0fd801300420a9415383b70e3e48c42d8888b110a032420088a710e60f6c05b8895042e0d0c6c5405790fe07f40ff8057076e0fd428b405780b221cc198887f11360e8c02b871d0afa0f3488583eb115e1f142c6885f0b561c5c23a85370aa5015e44d805910e621fc0fd8013003607e445b805703da0244240869108ed016601085b11ef63a141e18e6b08e20b841b58057916e226c02b81ed1e3a21ca02bc331116e3c74439828707460fc43e387cd0ee21fc40dc80b104fe22145ac88a70cae167473f8cc9114100f644d856510fe07e40fd81ff14fe223c1a3843480770e942b7882a8067025424040178d9641ac874400986420c7c1cd4005800a38cc1728e5300121114224845308ae39047258d19002e417c18585b8802f0b9472980051c66002422b8d1908a6392c2248e41002e0c2c7064017802e389c0048445000a38cc1728e53089239040b484571a3201c482f8e1b218237446e9878101d241e401d401785ca394c0028e330012115c06b4009800a38cc1728e53002e346402c8e4b00121d1c7c692bf000e1a2c731400985ca001400b80f700b2120c7258e331a3200cc0048e5300ae36cc03b806f00b6386c311803c80df001400b8e331a3200cc004808880b30014719800905ca394c02c8e410c0239d41728e53002e346400292b11c65016623280f6807f1bb40eb403d80b2110c2928dee802f00240028e3305ca394c2ec806f000e005c725849100e618ac2498675105e00ac01e803f1b0203a46e88e0d04e6052402182dd1bde389c7fb819b0e56386a039c2e51ca6180c2fe80b91c3501be03786771cb501be0028e3308de383400482e51ca617f400b8e4b0cea360483684c71b65005e23e80f680130024003806f002e3462037c0731c360b947298c1d183e090c1208e27013a383200bc009000e03dc037801680e70b940398e5280df0b94729806f1c3601ce11d82351a3211bc706406f85ca394c60e8c1f00de02747948e0d04823462004c0f705ca394c0048e1b047608d411c8d191c1a389c022819f08da11f440e808c801303dc1728e53001238341208d191e52005e236847d0805002607b806f000a38cc1728e530bb2307400b884d1cb618cc235804b1b0202ec24b87d70fb21f6c41c875f2156192412b800904123902037c2e51ca6389c11f8110802f0b947298c1d183e005c006807500de01f46d98d191c82090c7138467029609a4039414b88ce082c10782cf0b6616d47d1822904aa087204ec5f304ea0274106800f001a0b5c16790451f4616f412a821d044d03de07b8d19000a38cc1728e5302963e34958416985ca394c301861e8297)) (q (ReplayFast.packedGroup 6 0x3c9442f91d123961c5c38c805f0c0a091c50f83d910be1c6433190eb0e3a27547a98a170cae1c341ee84dd0d2e0df41c083150c2e474a123c19507520fbc3e387710aee0c1c187874d21c618cc04f8d2b0ac10806384920a81e70f6407981ab07760d1c50e857f22b626041c88a1f0dea46944ff83e105621b7c83f839b13aa091c12783f5141221241ab83a10f8a1f1c61a8f610832217c3cd80d30cc604dc38b86c31cf2088c11080eb0136038432082f1040247721fac72122590e468ad898107b20e445049191074a01743e287c713fe3c9442f8f2b07c20ac48e88717026e1b0c19782210e920acc16b8a17221e0e5615189d4872304c48094347868e03ca1bbc2b123810d1e1a38a1f0dea06ac1ec82a514120ddc1f891b7067e275436f89fe86ef0eec3e2885f1f1627fc1588749026207e21a3c3d9054a28245b991910f8a0abe792885f0b4e472a079c999066a28740798a1f077a0a8c4ea83d9054a1c74386834681e70a8c4ea82bb115a03cc1528a0881e706542bb83ad07b2069c8db830f060e1f14322864302e23c9442f87bd23a21c5c38c80f305fe1a7430282ae868f285c7a98a08866b26642b882a313aa0eb4152882b14110cb67928fd5064f0a8c4f240919e3e27541a5832701fe3cd4058809113850c9e89889c2829b0654357805f23c63d5c7be885b01de042c39f814d0e9a3a0c3b243218d8604dc0ce42338aee166a0fdc2ed13e5065611981950ae207ec2058409034a415a0fdc195046607b444e832107be0c840fd832722d222c2194c6a70a8d0c9e0fd8233081610240ca917510c63e2c19081eb11a645bc47041fb832a08cc2b881fa8643065411981e110f50c562c180670e0d0c4627786a4851f077c7ea41db87be1644147863c815f164405781da85af02fc061802884ab1644274858503560754796826b015e0e3486b41af849201ca0cac19510ea08cc16b88b104aa21bc0d7831084ab22c418a856f04aa21ec18dc59104fd0c562b7825511620c540f78b8f121624ec8b7817f128d0c5693c889c85af06544588315046621d418d88c105aa0b5c43d431f8d4e0bb216bd23105aa0c7c454856d05ad0c7e43d81e510dd0c6e4608315046621d444e831b09ae14c4451431b86360ba42cf88210e8247e4448431b83de21ba18ac875032a14cc78e896a862321ec185d16906fa070a134c3a5065104f609e87bb04d10ba627485850a621af48e781310e9212cc28441a38346186a16bc40b0812069c82b42d58b2218f41ef8f7b1d0a0a3e00981d6835f06bc2b7889d076a09540e1886e84f33cfc7c14255881610240d381e520ad08ae278815d02363d6a107c51d0a4a075a0d7c56f0455065643a8195041e23040d7856f03f506be0d79143051d08fe1f280bb03a5083e0ca9143032a05d411f820e832b06540d788e503f615b446d856f11d6142c12a923111a908ae2058409034e079c82b4195832a08ac13c82d711e509e6115850b04f108ae11582d5047e2272172c56f05c31ce47bc42d5876a406409b813f05aa3d9c43d42d5829201dc0358405080e0b840be82d485c3101420385031a850b562818e2a8457065417084070816144c403881b05aa07bc172889d246222a47bd80b11d0a0f0c2c584070816144c40287ed080a10242b6849d0c8208aa172c2e905ca165a174c56f11810b962ca81fa85ab065417082d5080e102c28988071036166c2b782e5118221ec1e184070816144c403881b0b3615b4401884310161db4174894f171e24ec8d183098d4e0a56365829485d33a1407f818906621c7c93342e5832a101c2058513100e206c3c6859a85c3142c16b827911e50b5e0fd856d0ade23dc918890085ab101c205851310161dfc0f291d08533023c70341958816101c14c8865100e065214cc6cb035e1c5c1e683d712aa0a9449c428f847e255213fc3b507be0432119c1af117108a610b830883ff092414741fb83f60ddc11941af8a5e14ec14c81af03fe256c8a18b8f11c225041a8912b12d61abc4968405080e020c314845b04fe1bca0ffc299035e08a48a18b8f03fe102c20386cb046614441ec88031192241c4218351226d07fe89581ff123906be11481af0a5e23ec0ff88ec845306bc1148298852b0d44377426990ca2b420d7c299035e0a5413481a5080e07ec16a81fd12210b5614a81af05ae48c416a42d7834a15dc0fd42d5852a0694203891d03fa07ea0d7c295034a14bc93a8137035e15dc29e841111810a5629788b084d306942ba8269052a0b5c0fd82e1034a15d416a826885c314bc29d895b0aea06942058407081224543d887f709a6133406c82a1126d0b5e29781fb126509a6297826903f6254214ac575034a14bc205840905aa07ec48a853d11c215340ee829485ab15d40d2852f24ea04dc0d788b0859f44cc26391ca853309a444e42958eee2d6213fc7c3109506be2058407035d09e611f88fa84ef00042b4400d88763e842d9800d085509d61df8775017a0fcc060816684d314bc11f88b084af16fc002425591c208fe1e682338816101c365880921d108b61ab910907d906be0d788050a2508a60a58874843b163c2bf85aa8437190430d421186ae1692107c8d51e3a23ca106c3a52305082e3208cda841321a487c4207874a402c373918283fb07f40cd41fb8816101c20487b103f5) (ReplayFast.packedGroup 6 0x65439a4403832a1ffa1fec19510190fe60ca8800872b0654398435f832a1cb21a9c3bb0659031e32d80c719910cae15b80ba862b02ec73e42cd81860a62113cf831022047405f80db047d06fe1a8861c80c3217c56886c31e4a474409b832b04423c0c15b82d68067018401990eb072a0184019810114120f344ea83a1037e432c4ff86cd067e454a0dfc39500c204045048091130207a41a389988067018450e8033037e2822019c2a7143a01840488227006628240f6899922b227cc1a58061012200cc50481ed13323a1407f915913e627541d083cd07d61f1c3d982cd05f31a9c73542cd87420b3410189c28067018438f803284c70ac48e34033872a01841ef83b713aa100474e913d0c3227fc4f989c30e121b34019422780c22874048898103de28240f5899913aa1c7c0308f7b01623a1407f839507be0f0c3f79111080244b44e186a70c820cc488a89f280c3098c50e831500c20a8c4f289c3044e28241e68a1f074a0d4c8184263844e282417c8060844f0a9c030ca1f00c228244ea8227143a098c18ac53d1301098e1e683af012207a41ab899907d62e3c3e489f30e761abc379853b142218a44e142279412275404881ef0ade07b44c08999079a0c544f980718d5e01c2030ca1f072a27541d782a513ca0924030814b048a266450b8647016e098c3cf88592359018650f89d5054a27941248395044e0ff41ff835f00c2270c15289e5072a27fc2df86cd0686085c03c8e9287ef0ac43b1435f943a270c4ea8091130207ac1ac8999171e16144f9879d1f261abc10185051ce5089e50e82a5143e0e541ef8227227a27cc0bf89ff06be3a741bf8762844f287c50e89c313aa02444c081eb13320ed45c789f30f3a1abc1018e8b0a0a448203cd13b044e01e47b343f5816e368a1f7c0d90bcd0e561ca89af01220fd450481e707dd0fd61fa914307290fd61ca89af012226640f083ef8a7a28721cac9af130202440f18a09054a0a9c4f289d5072703641c8c66d035d0d1e38e8b8a866b0f941fd81d7029e02ea196c57f1dae0fcc024832787c6061c0528854862b41cc1c58a16860f443438b406180c245b217cc09103de26040f68f9d13310b9e06982478cda135485d41bf812207bc4c081ed1e3a26620a6d0b909aa1d6207bc58b11dd024604889af029a287407b81bf133208c41f289e50202282487582e113a906fe04889af029a287407b81011412163c38e81bf13ca0f9412389812196043c65589fe848f03dc0a68a1d21d6275438e8091135e040450483a3079a15f410883570f922d547b0873b142e198c26e86570e0e1a5c353894c837f03dc0a68a1d21d6275404889af02020b8450441018b1e0f7c1db8721037e104207bca1f012226bc0a68a1d020226640a58a09074a15fc123898101ee27541df877507e6030405e816702a227941f189ff067a0c1a07bc247130202444d7814d143a04044cc814b1412163c17089e507ca0fec3e880dd01ed091e04889af029a287408089990296282417c8a1e81ef02444d7814d143a04044cc857f01ee27cc0a58a09079a287c31d87c71e560a648878a170186061c1734101943e091c504810113aa053450e8091135e044c4ff90cb13020c9c08089d5058227cc1dc83b1217219b44318f6106620cf456082b113fd04060a68a1d012226bc080898105f3432c173c11313fd04060ca8577079a0ec40d288ad0582044c10883570f8a141c2f682f91ec21ab4354864302e2040433591a6848f0a9c50f89d5012226bc0a68a1d0cfa285c122c57b09ba1f7a0fdc357249905360a681fb048e282417382450ada285c2e88bf7130227cc1518357073e2794183c66d1ec109160fd814d05ce091c1228a0885cf05340fd8247141227541d083c3012226bc1e682e113ca0b9c2b68a170602070c3038657234626048e786b306ae27cc05c83ed0ff20f743e284d109ae019c42f8a1122023e2c66d86c313fe122406d822306d60caa173c14d03f6091c50489d505c227941e683a105ce0e4c50b42e7829a07ec1238a09012226bc1738e85022a3dec8bc823f017e035a173c98106ae1702170c3cd0742410a123c58b012226bc1ef871f11de3e4c3f7912d13860b9c4ea920b13e507ee0fd8a1e848b0c9c1878246846715bc12241fb8ade05345c782e113e505360fd814d050e266438f8a090b360f341d18091135e205c410885f0e823e2c88083ed042247e44ff86c3066226044af89f283f7287c4cc814d0b261c9411988171032217c3b88f2b1f16438c6198f5713fe03fc35381fa829b0c1c50f814d0b06255a187c4d50cda4912183c307054e05360a68a09079a27544cc83ad050e3f2a0a6c14d061e48c450f414d93aa05344cc430f85fe27941528307a4f2282217fc2870b9d091e78f8a16848b443c7c28afc8123024405089e4842b0f640d38f2510be0bfc3de4113874a044a0a6ca17019e2bfa079d1d1029a472a048c0f3048e0a945048091143e0f644f9839f07de1f1442f87190cc63c948e580d323a204dc38b87cb0f2e1f1c3d9879b0786162c361834b1f1627fc73c89c3042a0e5410182450dca44c48e18b5e81230f644f98a09073e0fbc3e28091065a2752048c9f314120f641cf83ef0f8e3cac3d9879b221e285c3578090848f03cc4f983d9115a26641d48335143a0a9450483ef0f8a))) (q (q (ReplayFast.packedGroup 6 0x10e2169c1ef05a50b9e2898032858b01ac40f401d83ce007212fc3a30a0d08ce1e58418843707941cb41a983da1a1209dc1dd23e104d61e086590e1d04263478a8881ab1a9c10d825e816b15bc24e401586ae0c72005c015001602d40f7897e816b0054289800b0aa6278a043c5710746170201ad063221d00b65068233139d002e129800a802b1354005c40b058a00b4005813505ce00d404383cb002a49e42ae8b08810f2b345678403002a2b1201aca5f16b628da005c00b0aaa00b2005c00b005a0b142058a5d0ada021c1748a588017142c20582c5005a03540fd83cb14ba2334512856d245216742f488171032208479287710e82073478d923b0ace03bc02f82fd006a02d400540d5805a0b1409a840b03f628da016c2c508162c5c0168b1908060c3a016c2c514b604d456583d908162c5c2b6859d102e3c940e681390276206c3b588190f4e3f043028779126a142c362854716220d443f681a70ada121406a86650f6206a4273840507f2042420b818b005a03422a3c2c508162c5c2a382e91535151e2b6859d10321dc45ac830f802a2c1a162c30f081607ec09a840b058a15b40508ad8858b102c162430f8a8e04d420580a1061e28fa2cacb29221e2c322c3ca6d14e6100c52945658b3e205c40c885f0ee215948b88b268acb3e2c2b0d25f154515761d0854d86ae49b209ac135081600542a6855d03f629722aec40b0aa70b844e9454d881604d400a854d0ada154c09a8555881607ea2a9c1691499153609a840b061f15b418743fd8ea20ff209aca070ada102c2cc881710be45bc09a454794b629b420585278ada0b161eb82c48a3b0e84429440ba43a102c0f7916f0b2225d44bc897f067e0f2436682472172034c432886b03aa1eec3a081371ed1102e28e916f081607945658ad90ada14861eb866d1771102e5368a5b088628f209ac135081514764fc8a070ada032a28dc6cd14cd145e3669228897b2d644e4448b891607bc5038a0d1f9e273a245c98512e63f3c4bf425389aa281a109c48b04a5013e07084bc8097084c027804b0979144e15380148a2327a406c89b289f745244d944f18cda26da0afd13b02bd13be1ed896482bf458c87a815e884f109c24144c18a9e14820c7c5b71ee9057e8b19015015d007e31f80668033057c0c74011803e004400c80ae822346fc1ef8591035a075c08880ad0a350fa62b7856d14f50b9e2b7856d16390056173801507d214c45028533137a0264277897a802b005414382e70b3620843a08533098113be0418d1a87d3164c392924107d113061f88355177d12ce2cd8355249512761d285c0892f132c72144938b0e03aa248c48509aa13321f4c53107d1118e1a583cd0b810fa600a82e7050e0fa450289ed1326135c2ce88190ee22f5c299897a87d30fa400a82e70922135c2314491891212043e3877117ae135c299897c891b135c4d5448989ae2652240c4d713dd0fa600a828705ce0fa41e5859d10421d049018b77131d0fa6173802707d111f68b7897887d30b9c00a847d134a167c410874107d245bc4f5447d850e263c4c3839f069617041e38f1688f715bc2b88ab088f33f544ef446f89aa286a1a2d21912f504761ab834480ef0efc1f94015823a0ba403b8f1f05ce0054237856d13e226b48fc839f004e0d2c3e28f61098e479a237c3cd0b363efc41087410cda0a8c2374015877e070c00a40778a660b9c08e82e913da164c4bd835106d601da21fc4d512fd047629985850b261c9478f911f077e0b9c5c783f3023a1414730836b087d047613e8a0d023a27b223bc3d904fa26a223ac2b1065d11c613e926913bd11be8fc89da88c728148fc89ee85a70f3431d400380060b4a205c7190cda3e2c58941599ab211845958ebe826b0f5c932411d8d5e022a011c1590045043605e840a80ef0efc2c283f31c521c94282846a802b45bc2c88f1f077e06ac2748585171e04745a08463021a2f8c1f98135002a0e3403b85690a5a12342e285bd0db511ae32c861a82bb16441f28f2d03ae057405d428d8d9a0a321e7c17f13210b9e1738593079e1176153883e879f0b9c1e78f9d054248721e7cb8f05ce11741e78465934607944ba43cf85ce117478f846709aa0b9c1e780f708ba119478f84670ada110c52089b288cf25fc0f289ac88cb25dc0f289a488bb450c1e7444387aa036412343cf877e0b9c19dc1c324390b9e15182a708860cec1e781ef12ea118c1e48f1f05ce25fa1e7c46301a6277c8b789f9079e3c7c22e44639682095222ec9df048e281a22dc0770051110e185833b86760f948b4859305422f821e2c4d71d1d0dbe26b8596867745bc153917722d6034c1b283c503da26344c883550d9a3e2c19d88650f8a1eec429836f06090f168b580d322d20f148b789f913be1b347c58343042e219443387bb0f523d2a204c98913221b347c582170811110638e8d8282c739e41118162886b088473c442d87ca08c2208c3a11f95102e0608028801740f4005424d8ae215b455a42258bba0892090c3e5049a0efc090803f047e02ec06b90e51e5900fe0a78115007d102682d8864880f137447f4121877e0482112c22521550e561ca83fc880715bc2ce8f85221d05be3668b1481eb05bc2f780f5109d0ae637b82b884eb15fc13a42259072100a0cac1950449002e0ca800a880b) (ReplayFast.packedGroup 6 0xc2b58571049a48b455583b7119623d438f870b15422a5c35386cb06a20e9c3778843108a2a4442f87b304060c1a00fc0591a51000e0a6801f00ce00d41098003005b126434591ce800700b401a8a070b36205c42f81ad07be0ecc0488ab7175a1b2c23f808b154a2a7435382b106b60bb4175910523b2047c001824f005102462cd8819102e217c79587710d9643a41b681b701fe286c61986a705da095a01ac02d0b3620643b8803480cf084c0a68ab503d6024200fc321029a057c00f8571057a2a2200fc067064205340af801f11960422033c321029a057c9168109097a086c03344bd829a057c916801f076612f427384ee8213086c08444e78562166c40c85930e4a0ecc1ad8ac104362b8a25ec21b1511007e2cd88171e4a05cc00f4321842605340af824d156a2ccc109814d15c20f648b88b510f5a099c5978321164111c608391b486cf0f0c2c581ab0dea0f7c933912d02d631a47bd83671ece029c84f441786b6414a0fcc2b1026207e43a443f986a227b21e0c24f083906fe39783f8829b053410980330ada07bc209414d897a0f0423883c1042600cc20b84bd0ada086c4d4818d13f20f8c0d586cb037e283437a858b07863dec0b58c6903a6094c0538419029a0024331829f13bd12f620b856d0782164c5f0859b10321dc4235c9cf16b2264a20bc4170ada084c1e0803308d611c65c789ec88d71b2c1a881bf141a11ac35386ef04a643f220bc213078200cc2b6859317c2166c40b885f175a20643b886dd082e06b44c989f90a320f8c36589ed1e9211c220bc56d0066086c4d443c1882e0f0224ec71f0a3d105e20b871f1715105e15382a5042600cc26a84168917205c40c885f1e562eb44e6910f1405105e2b684170b2d1096365861c882f2064795881710be105c887847f13910f0620883c109aa15b42cb881710be11fc152824687831044153856d0b3620643b8827f054a0f0220bc47f13d11046109803288071b2c0df42d5975a0b5216dc5bf0049086e1ec821a85ab11fc564427f8d9649a210ac3d50435084e005821312fd05c61e69205074a1e5410a81712359084e109827f00160b5474285051cd50b560f7927914350ae60f7854c84ff002c4cb800b042600b434742138396002c503417b874615c41e5859b0b8205ec13341fb87420e8c54b410982122b62079cf5710a23c94079416989fa2062033d17115a900d64cb851913e100b60f58996803f100c569400b80ce10fc00f8591001600b48b7851300ce0f9479680ab02d600d2055c593054a2f82016c56d015605a4055802d0a26019c2b6851714a1019e26a81fb00cd081e1d0839f1395019e26a801f0016081c0ae916f0b22144c033917904fe122a033c1eb0ada019a103c4d5015715b4016801f0156002c10382d5019627e2103c5130ada167440c8f2b054a032c2ca40ab8a2600b4005856d054a1592033c0cb132100b68b7801f805a007c4b7402d80ce00b40054067803e072c1038513001610fc1ec856d0b3a3f043d38779102e198c36180d31e4a474409b82db00ce20843a08411172e146a033c3c30b1631a412781ab07c239e415c82231cd602ac10980668823294c17ecfe114890b6e410874110321dc44b98b59172e28aa103c5130ada10fc1ec859d0f4e161c40c88211e561d041038b9714ad0a461e691b6809f4964506401f8016007c016c2a52439007e17e85130ada007c0e589a913420f34208401f90421d0440b885f1e4a0b6c289856d00163f5c0e583d923a2472c8998ad1082e04dc06986630d8639e4111802d0b160f0c7bd804f18d239ac148834d01521c0c00f402d8b261c94016834d23de41d419886a2883b0f848034417939a10444fc42db8b2646c417e85930a2646c440c87711f8a164c8d884250b2646c40e586dd102e3c947eb88190ee2217c289800b0ac244cc56891d123960f8433186c3026e034c73c84170522107412982da883b30846b6834c85b71a543488c0b1c8a1ba43728e231c920b6c74444178a2600b20e5c2a50015013e37a81ab07860f84158839b049e41fc2c58223044203ac04d804f01c2194c0e5440987422a021a6c36b1c520c76207834d14c10b8e06982e282bf057c51f81e11459057e0f581e51511002e0af831d0016119c4bf859103d609fc4cb440581b201ca0afc15f063a002c202897503ca0c6c4d1440592ea091e0f5898c82bf0c740058247076e1c7c20b83df0b220b540eb916f054e100406781370662057c204897312da25e44b880b7080910260f58408882f002c123831d0e3e2e2c27642478a26091c20b916f006b00d44c24417848e110c4b742478016091c20e831d0a2607942b6849d082e2b5a24ec1e5093a2374887449d8ada105c563441d863a0794289916f1366268420e8fce806b25e401a8972829b15b40a644198eb21c4a20bc4d50195102e26c8a1484530d04114431d863a278c005831d0b9e15c488f899705aa02844d6440396a22a2218ec4d50816149c18e840313d1102e29385131391091e31e80d3048d101610b8d8e863b135418e840522221a3418e8e4c880b144c2b6859d10321dc429383c1897a26321cbd19913190c7638f800a861f0f5c51b417b82f61a0a123c3d7048d07e61de81f885fb15b457e42e389aa437a001c2e3000507ee0f781fa830f0f8c0c342e983ca)) (q (ReplayFast.packedGroup 6 0x3ae481583b105050c2e09185710616144c208430b824615c41858411806611fc43487f106de14fc502430b939e0f5c33690b910ce1ea48b5821b81a640aa091c12306160f7c5b1803306c20fdc23f898904362642185c3df1e82153c7af4123932645648398b3507ae048c289803304a60be636587668247048c338854f1e6e4564839912f166a094c233916b0066165c40b881910be3cac5d68595164d076e17c805703b60c2a207d2310005076e0ed839989ce000a0edc1db171e264a0edc1db06172e3c4b641cb838a072a0edcb8f054e000c1ef90b910c621a479587f103b61344244899d050e262c1d786ff0c820c2a0edc2870b2d07162c48f9303b607121b3c581094a108c664855f06ce142211ecf2b0ee20ec43a690e30dfe02c407f864104790be602b857107320be42b881b307ae19b47df923122ed0be62b882f90733000c21f852085f315c433690b910c621a479587f105f226144bd83b10dfe0f7c320859709a2135c4be830b9992108c2608f3e85f30f5c2b881eb1f7d08962b8859b10323cac7df81a507620e6437e814104490b4617680fa82df16fc0b7800485672d6452a427da4f20be4934415583da1042039c15b0565015e02b89db00ae01cc0499159050e26340f68155082600ca0aad159131a07b414383cd02aa09f404391710d860cc427f89dc81270ef44ba84bd000501ce02b89e924f207b45c7898c80af015c03980931e3a42e443487f1050e263c0f6859a812725dc1ab8003081e0b844e582e70a2e0b4202bc073012607b4207898f061600cc02b8f9d1395015e039824900ae1b2c4f592110bcd024e039927913ed01ce049850722b201cc28d83e70a2600cc0f682870d9619b420c84d5132e0d9416883550a2f1a9c18740738a0e456428b81ed00e6262a28bc3c90a2d141e1f3851d0a0e2e3c28985190065141e1f385070a3b2e3c8bb4507877a141c2b686bd2346000c4bf45078792141a28dc5130066456428cc2870825145e14384111f9614561d0898a8a0f3f2c00a83a112e5139e1de84bd8d7a468a249c59b220e205a049cb8f0125119e8df86e08127024c0f684671316144c01981ed07ce45dc143866d0d961064238c53f0911119e0f683e722ee01ce124866d00ae01cc9088990812749e414383c9133a07b404944338e4a4752218c5930a8510462b88092881f07bc4bb42bf874e06ec15f8264880b1abc3778843108a200c795851487bb0dfc7d4423b86fe03f211cc23b07ba08e41218d2e87bb3a6411b8d6084773ac469e823b1d210e061ee8492856f0cfc15b4307874e092418342b78d9a084208cc2b7023243b2108d19d0acd047e79782108117041c0c4808b023d086e336821a851b0f4c366866d05190d1e2f887168117022c3b440238d86008a188c6b50621012e1e1858b222e012a187c6cb210a11fa183c66d21910b0e161851c83ef0f8c3b141f587461d5a093c3cd241d045e15891b28053045c093802880e307d40fb87bc80ab260c02a807082232dac37a82a50afa044202ac52f12fe1c8c187803300aa49d4153853b1d6e033c0ca830712f90156153896f07b20154019808d12e5015602a81011309015618787230af2261415283b721d6039c06781950066395c4ba86cb0cda35d402a8d72861f0a940a58033171e0e04153830f068d0e068958984861f0f64187436d8d963bfa1b3c0ff21590d1e7b8836680e301c44bd4307885e3652046c6a121d101c64c1808d12fe0c1c038858f068e261438e90eb205e14bc067819500f600cc21786cb1b2a42f46d14347971e14bc01983470d722992038c45f171e0f341a389850ae601c44bb43678ae6443c7bc8a4e86430d541f542eb8cda1012146c71b0437219c3d488650f760a32046c2eb054e0bac4c182a512fe1c8c046821a86130444080408d829625bc04680a114990236046897485f31b2c53e42eb92f6260c17582f9060f0e944b8835522160bf6297803285f343ac4c242eb85d6260a127c381049e31a2175c97b0a5e00cc17583cd21d221ac3a082fc85d700cc1e69109236d095e15882f0849b06546c1422d8aea48ea10dc19523bd07ee207834f14c106564b680b712e5057e0778194829b3fec535411f88e21462045c5450e85019e368861c80b310c421983948007000c033815f0006019c02c8213006629d45c78109029a2c7c3658351023e212c3f882530b3d0166001806700b2084c0a680330ad607ec045821b03f20af43c6814315a9086e15e8f7715a507ee1e1871f2251022e15e8ad880cf01642b7814d0006084c59d8b8f00ce2c8a02cc0590006022c0afc14d03de057c0848a0682bf0534233408b8006016404584130821022e0a68213011600cc2cd881710be2eb40af810903f22c9a0afc59b102e217c10d8ad908fe0a94566408b829a084c045859b10361cec0a682130066042458f86cb06a2047e17c86ee82131c7c07b836681170f0c2c580330436166c56c8ad310361c7c39d83090e15016602c814d0426022a048c74105a5022e0f7841324f22cea02cc059171e000a02cc14d00b227c40a680678806286a02cc21316662cec59082a52292237458d4003829a084c00181ef00b215c4126922d079a019c92081fb0459019e0f78f771541016600181ef029a084c02c841315690166001803583de1a3a001c14d0426) (ReplayFast.packedGroup 6 0x6fc00a82e9102e0f642b787ad0d8a1b243618267027204dc40c8fbf0266164c37d872524f246940d3848f057600ec36e8581056a02e41f0908d08ea0acc111809d1cb218cc0a082251529050661082e910323cac1ec856f0f5a0af425b86a70dca411472a803305b241ec42040b99e561dc45868aa302821d3412c91ac802b0a6c5c781bf02f60af41ec8133002a139c05c8a990a9a14c426b8ab285670f841108474853704cc2738a0c849b088c23a41bf837e04cc120c02b24f226a20dfcb8f026600ac2738add08220f347e5868f081105063028f2b18661a6479583b1235a30cc0a087bd0bba18cc0df422b804a00ca10ac0030352166c00188171032217c3b8821521f2084c23282b3145d085651f8a2316b228d2105cff1242907e60fc803283e3128c2548696835315c42b68a2c81d31f5428182ee815f074c0eb902911fd01ce47f804d098101a651781a914dd00ae057850b035a0aec01d81f10862308c5c7802b000607e436f80cf049a25fa015c1f905ea01cc2118e3509b60a8c2478b8f088a0f941408215052e0a6c05d8e1d1cba00ac304841b0fa603a410f806900b6082c7214215884638d4726848f1e5a36d42ac84c11fb21a1c0a291bd1caa383c68d8241062507c615d803b03e2000c1518695087e2e3c067897f032a35f20fcc50b05b507c615d803b0b260a94273872482670aec152803a815f0aec01d82a5015d02e62338aac815f00cc2c982bb0076084c05781f90dba0574015859107ca075c28981ad0e4a14947218d090b0204cc21488411c6a1a9c35f86b7017239740f8856f0b3620647958c3324c6143c54a41f1891e085472c84a103e108562ef863324d619220fcc4e7042502be1f2822b1f5602ec73e80ae812f015c04b803a829b0dbc0e84097971e13b201dc2150076002c0b78057029a0d6c15883db06ee025c7818817064a07e4185859a812f025c521437786b60f6c8bf430b8ade15c451942d594862b04511414d80ae002c01d821505aa205c465830b08720532185c43914850b56792885f06160b52192c3e90b350c2e607897884fb10a42844265876613ba10ac00b007605bc02b821483f32fdc0fc4215857a000c9188b8f082209fa0fcc35b06ed067640b885f05a900ee0b7800b042a099402b830b0a1600ec0ce832504f906761cc84e70ae215b40ce81f914590e661e48492864b15c45c78a3286170f242498571171e288a132c16f042a015c51e800b07aa0994539856f06490996273824714d90856005816f00ae0e6413283c9061608544118f250f8a2fbc2e5430b873209941e48b8f0822166c410874117de1c145614265935208545c7847a833b3fec534400b806606740b784bd0616110c247800b06c215b41d9816f00ae144c26c84ff13660f5c4c381a50762268490f8249016e099442d44ff891e450c00544d98a26123c00583610766456438f80cf1d3a3fcc4c389a1134e02dc1a18d9284cb1cfc307910f075e191c13244bd833a05bc25e84d90616078427f9143132d13fe83981e10a260e4c4c544d989b212f2185c30b0979136626c816e89e3135c50a44d98a2602840f2839312e512f6299819d00ae164c25e8b8f236112f60b78057042648c44d9856f0b9d11b626b852084cb214442c87bd0f3e0aac7cb826488cf49e455c419d833a00ca232c00314f10dc61d8837104ce166c7c3815e833b06741fbc5330425067602b83f7061605bc02b83f7033910462b78571151906764d484e7171e0f240aa819c87ef48748398ec8861702840b741b787aa0c920cec705151905be4ed80938126015c0db819d02dd06e626c80ca833b450c0ce416f80ae05bc4d1856f03720b9c176c5d30b3506e602b809302de06dc4e489a306c20ecc17683af034e15bc2cd88190ee23cac56081b90dfe0aac158825913ba0f441bd42eda28626320dbc09300ae06dc4ef81e703da20b454141b782de49e44ef415f80be057c0db416f8126015c0b789e8833b268c0f0898c82df05bc4d181e122b226320b7c9e90a660b7c0b7409393b6015c049846513462e3c4ba819d050e166a0cec3d9102e3c9442f8fd70e2e47443618137033a2772123c56d0925024e02b8092841711b468d40938126277c4d1803b13d1048e3ac8bac80af048c02b820b13b6277c1ef913d16c600cc1b0869107ee16fc4ee89b70d960d0c759853f0c522782105c1230416276c123800312e9091e91889e912ea2e3c2b782470b3620647958771131a438c61980ff0d4e0bb48b889dc8417048c02b89de8247048c02b89ed054e082c091805713da2d8c01989cb07ae450c143898f0d9611fc43188690ee23cac3f88597061627dc918871f076e27c406790ff016e18646d1430b9396263c1d6828716c600cc04691ad061627c432086a706ce1202105c1230416104414182e7050e09fa209c571092510464bb8f1f0005082e091820b05060bfa105c12300ae082c4f68109a4620422105c12300ae27b41ef83b5039600cc4bb89cb13ee0f5c00190e9075e15bc7c188631e7e3cac2ac85210dfe13441058480812f1b2c04b430ba4c630cc549428392ee07ac4c741db89ae2aa2091c1db00ae048c18583df227a2d8c0198361054e19fc38f83f70b7e01e42b886cb08fe219c43487a90fe20a0c1b7853f13f50a0e1eb81a50cd213c44e389b51d3e)))) (q (q (q (ReplayFast.packedGroup 6 0x450c2c9872522ba475c0e1837f0f720df4092850b0a7e13847d0802902a645b417b823f209601340d08331009e1094237404fa23e03445d78fcf142900a688f8115009e0f340148070809f281c027901113f100fe0159143007e0aa202cc42513b100ae015811909aa135c29f8a0e80570164015857100d202d452080cb13b2273438f80fc80d300ac09480598232033c0158571075a01a405a80a301a202dc3658a410b2e106445e88171032016424540d19482286a051c1a50b060a9438f83b7227e3a74346814d016e366a034c02b075a15c408c800b0266049c05b8b810ae207b444c86cb0b2e10640348817103201668b6885f0fea1dc43f680d321d206ec1ba810b02061214332849101a22f748ba80a30bbe139402c4127824e281a015c119028202d4015922d028d00ae28585830e3e0edc89f8e9d0d1a00aa0a0c141132505364fe830713c504ce2b889f113da02dc0f6915f0459046600581191396262c094923113b21b2c30e834f136904a600589cb024e273a08cc2870b0204cc1ef923102521344238814d02aa1b2c0148f790c3a214442c885b10be1e7c39f90e908fe0dd40a781531e6e046403985590c820afc05884b91fb210a411f815789ae27820a7c53f029d0556005853f0901053626b853f142904a60058287026648c40a68129148248c42cb881710be11fc15289e88253160402b80cb13ee27ac8f981531e6e1a9c08c823f0aae04a413e414d850e263c0a3ca41133904ce0058133028e05340a38518829f135c4fd414d93da0b9450641478266051c26b853f1d1d051e143800b028227b45208a0c8267002c14385810a16195c0a3813310c220643b8926101620b6c0a983e31e6e01cc2ac84bf0d2a16b20a3c53f078a195c14386cb0b2e01a440b815307c645b43fa880300e6034c26d8e8f085e152c2664141850e0f3417c4133a11e263a095c4d51481045e08b847e824f07b47bb4087873e021a091d0b9022f13f443141159436280c20580ca81af002c4e589f1071627da01fc1c1007e053c18a80d6807f0f9411f81d7022a00fc2ab823a81fb0edc74e40af879a0552043c333024d019e4c783cf1339006e353801a80530ce40334021a1720e841e683330f9d002e0058b8f050d002e00580210a3a00a2034c12300d100865c780290576002c76480570046002c01483651d920aec02b83e522d200cc36585bf0b2602bc3928ba300d20f4c5d6886910d61fc43a0859709a2021c01083e5032e067c0e980730d0e09b414b85e3007902be16f800b00520d9415d8ec900ae0f948b480330052002c03483d3175a21a443587f10e82165c273808680e7075c03980ae810f094c0f6898b07420c82034c9f903da2642011c35d04c5002e03482bb016a002a010c3431d79002e5c7802100460d841d982bb054a024c00580fd08fe218c7958329010d03f60148ff30576002c28580930b7e269c36886690256311a011c2bb016a008c01091591365008e15d80b500460ecc01082bb13660a9438f923100163a74067850b0b7e261c4d686cb07e9008e15d8023016b0a9402b4023934200865c780210052079c0f0859303920c5c15d80230126002c23f88690fe2165c29f81da8047164c0e4802903ce078418b802310d21fc429f814c80473e2c87c8ad11546008c5564021971e0082038c9cd140602344fe40218052072427683b300e200a40f082bb06c20a94049800b07aa069c4ce898b21d20ebc124886306f60084155914e80e32e3c465802903923b22034c2bb054a025a014c0b5057600a402b80fd00e2104403440fd802a20b407e856d0ae201c415d802900ae139c54440fd857600a402b8071002a0b7c005819d0b3502d6416801480e300544168287057600a40db809280d30aec014800b04fe024a022c7711e4a069c0e7807102bd00ee1e582ae805b057c8e84029802a00b401d86f5077a03f4158835d005100ee5c78069008a02d415282870b3620647958771057600540ba8993141a226401d8c3306e21a9c1e8823d06ba27e205ac015050e26cc4c389a1135219f41b089ad1fd23cac11e86a7010d00a601491ae810f30cc9318a8080d32e3c54c828710560114259899e805b00b42998014805b00b400a806906c20d7419880450066045c5c78133010e11ec2cd88171e4a48aa043ca99079608cc05a8087028e2a9a099c4110b3620843a08fe11351045e2e580330b36205c4108f250e820fc45778c0f157900a6158815701d200a2034c01500d203f629981f880d30a9400a82df00d103a60d883c080d3005408b82b107c201142c987251a3638a409585330a7e02e40d091351c6a04dc721844b1566166c40b8f2500d208dc1218e1d1caa088c8e28630817314040744069957e361c57b404587ca005403482b102a610341ae8157204a088c8b48f3722da155c06e8029034203f411f804520e20bba034c3e5002a45a40fc403b88d6281a015c5bf06d9005600a82bb054600ea00ac01500562e3c10a40158172164c273801502661c9415d8b8f0616166c40b885f007605041f082b121f23c0c19880690a62166c40b8f2507b23efc3d691d12396198c361813701a639e482f849682830f648b888cf14d60dc451440b989ce00ac00a8a3514860ebc2b791710482166c51d83b310320ac41ad8f2b05aa32fc37e4015971e) (ReplayFast.packedGroup 6 0x3cc4e786a713da1b2c1a883a7006b0a54421884510be1ecc16587168053048400e401b8786009c02b802900660fdc8b791a3003627e2014c02700ae00a44fc818d029a25ea014c9df004e015c027866d217225ec433814722da1cf41718a06804f00541e1833a802b0054013800a802b00a400a8069007e049401a89ec802b00fc00a898e807f00a40348027007e15c42cd88190ee22f5c410874112e60a444bd403f802a0a1c01f8992804f0a8c0134015802a0244049802913da49e400a80030122024c03889f6815f0f9406d82231cf20cac197409781ba39f2048c015000602441f380710126164c39281750699024601482e5141a0054001807187862c0c8d14039876a089a014c2a5004d00560148039002a04a201cc029004e00741508141004e00740908147223e1b2c23b8492805300a40348124805300e48a18029006648c41094029a28648c40848028807301c40a0803312f614c401c897c80e305340384069804e0166151801c805325bc1ec814e804f009c02c80d100d1009e0138057005204aa034c09100b200a40138057006601a41cf83cd057214c40ab405980b200a4048812712e9024601380571eee01a601489de80b300a40a089748033006416b402985fe00a402c80d1004e0f7c00183d700ae06b42c480971e3e0ed47c0803304f232742ad847f10c621a43f8859b0b3e15242b784d109e2276466d91a104de451202cc0590052009c02b90b910c621ac3b8874117ae0b4c4c94059804e015c014805900660c8c298859f2172135c43580911409016619180030b36167c2b7804f141a13c41a480c705c20162027c0030786468c353811480530bfc014802705ca015a014c027009e00a4019803b96c602d2014c04f0052051c91889848053009c02783d7007600a40a7403b81ee00ea027c027009e0b9c034404f804e015c027814700e33ddc4bd4069805225cc170897a809f0f5c0a6814e804f009c4d18027009e01a403e8071130e15bc4b789a522c22f5a038c027009e01a403e83d7050e261c4d9896f134a034423489a880d30074173804f004e09fc2b8841111ea49040858a84809f009c034807d12de269402782e7134242e4170886313523cac06884fa809f009c1eb804f136615bc2e3404f804e01a44b7807d134a0f5c02780d5134101a601383d7003a013e17384930ada3c7c4d64027804e01a414380a102de26344ba804f17ad009e0138071025605ba038c069050e01c2034c0270142054c0b789e9026625d201dd11f0925009e01380a100760b9c00e816f131a2d444ba403b807623d4918801d015d00ee1ec850b082600ea013c0a102a601a40b78975057a03441a882e713be009c10380fd098e3d820a9c16f003a450c1738f7713bd053e001824712fd01c61ea807081ab09241eb847f06a2124c431830f0a9203520a6cf9d0039051e78f801c82830b9c00e413382d20ba2094c12912ed04ae17289e882530b944c24127854e0072092c01512ed046624281fe822b0d44187410b9eee2a1a01dc03b1535040e03e810303c2289a057c0af05d9040e03e8057147103f61e580fc808b01143e340fd8696079c91040f38a3a0052068c175081d02d61da81ca815f000c0d44097876a0712049c175002901f615d809680d30aec049400382ea000a00ec0af00fa007403480a1054a2722057c02900d22682051d0e701e501f6034802900fa07844d0407d80d200748a1898a80d314fc05a806903c202ba034c01d22862654051856f003a450c014800b00d2034440c8f2b01f901a68a1807d00d103f67bc898e81a312242ce40a3803a450c4ca8029003a028c8a180d11339035e1018d8881a300740059143131e03444c440a3a286028c14383b70e3e48c474e899703722642068c203076e1c7c90440cb840618a470440b581a202d407e83a7003a450c014841101961abc7bc885110ae217c3da899f069e080c164837321d214c401940cb819602d600e9143005248c469180cf0e3e02d42c183b70016446408140d1805226ac0058029003a450c4d2810b082226cc3578f7910ae216c39d80d701a23fca085c01d228600a400583b70e3e48c438480cf1a46040e6c48203133d03f601480b481af00748a1802908221fc4246859c81a30d3c91340cb805226ca05ac00b1349028e4d981e1133901a64d281e1131d018619c8744803b01a44e78069016a283400e838b140d007603489cf005201a4065801d001626a44f68061141a15bc051406180c214fc2f08a0480c30f0c8d186a713520f6440b88191e4a217c3d991cb23a22b4489990e91f16034c09b86c30cc600cc4fc84791cf20f8411089bd1ef644c403082d701fe0c348a340698a66032c03480330ba603443be820881a30f2c0e7859b0b3e13140fe4069819600a400580691349032e06580b5141a002c4f680290a7e01f40e840cb83ce00a400e800b134a3c744d9856f0a7e123452040b59e3a00760148ec9003a264c01489a9015f15c4051c3d900e3124c015401d815e0072034c53f091a009a00ec98b00523b24034800b131e0a1c00e40698052261a01dc06902dd00768fc801d00761f12034cf77153d013e3b787711e4a217c40c82cf0b3900fe1cf8462805300a4015c533006500a601f802b1e3a002c88f802913a6272c09589d8805300ac78e803f01ae)) (q (ReplayFast.packedGroup 6 0x5c0908023024a0e4c08b402388ba005e011810b002e002c1d1813322de052a011c185002f042c00b803b0752042415381170206080c85c88630f363cac8c68f5702de48c401f4017854a0f7c09283d72172219443387bb0f52005c198836106b603f4093812b0206085c1148305201a04dc1bc80330516462200bc1252172218c795801707660f7c08584010e3e00fc0cf857707620c7c37e401787660f7c03c840100f21c7c01f83df054a0494153868b07ae045c081819f22de008c01980fd011a0d640918017193a18a42528092833f040c092828d024d01e607f810b06b60b74093812b01b60f4c38b85770762218c3b88f2b037646b41ff8103024e0a94153812500f2045c10b825b1cd906761d98416833320fc08b810b001613ac09140db807e029e06d8199054e48c407e8117014e0a948ac8361019e05bc09381250206085c09583431b16452c6c840a7822e48c41db871f024e00ec05383a702de040c1018583227e1c2c32086a7223a1edc3cf91130211066606d80fd00560616005810b074604cc09383c70256454a06dc0db007e002c0c2810b074605d45f08127067a065e005812b029906160058127078e0cf42c5812b0e2a4404353886b026a1d040c2811681b700fc91882a5054e232c0938125022e029c01d816f02160ab419b810701b6040a0cac143101d064e05684f682ff0a04084417b82fa33f20b7c123016e042a0b4c591035a09da0b1c3a103320fb20b0cd31046a349a0adc3b904ad056617882b106d1055e18e834d1bae06046a0414f889e1e92076c14f02b2118407641559bda34540bc8dce82a717d40c9414f82b2053c22a84471aa1053e6a3844f1d8100260049124829b0f347ff414ba21600ca08ac351022905261f08162828f0af417e413d803a3af208ac6cb0809043622784551d56424c7524109854a049205dc1ad05260bec05d40f9934615f437a830916d5036e1d3824904060b1c12e40a7814e450c07e40a78076049c0248121025604f2024c31b009101d62df8d3e809301240a58033004e2e3c07e8127031a00ea024c2a5029600cc013804902123d9c1ef81d70a9e3e0405280e500ea14e407e803b024a00fc3578114809300cc01383b502c240841da83df0066009c0b081ab028e45f42ad854f1f023e4c02480db014e0e6c07c8401184a00240ad810d02961a4481a8d1d0205051e0b0814882833c7c8d8413380160d5408140238562008c0fb402d90c621a486387710efa00b202ac3e10dae0932001c00300a904ae001841e8253000c45a412780062802092c00313cd048e0018a188243000c4d841178006275a085c0031335040e00189c481fb000c4c140f381ba036a042c3cd0109035e2c7885517c6054201bc6f70df200da06ad21b068227e2068c57f0ce1031e0ef83cd034a15dc9028f2510be47448e58ad12266143426487be808b077c1e585770746159c11980450f8902d60ef8f768053009c019916b005245a2055c0a9019900ae013802a8127000c5094091854e019a03ec00313ce41844d84071804e01a629b803280cf009c01985370546000c4fa89e714160e7c1e4834b2061009e5c7802680b3163c19a40278a7a000c01389f480af1b2c1ec8714809f404437e403f8006288201dc00313e900e678a81d700530df463240278d72000c8a18a0a803b000c59840158e3a2b6a005ca0b0007002c00a800303de079c1f3917712de007401983f70b22009c4ba815d012e013a013c015000607bc00583e7003a00cc079897703ce25bc8b789790666144c1618972803b002c00a800303de009c00e8976804f002c00a800307ce147200ec6b90005002e02c800b00ae000c00e851300371ae4019400b802a000c00e83e70b263e7441f40038016006c00a8003036602aa005c01b002a000c0f589750366040c276800b022e05fc23e803280370074151801d054e0054001801d00160ec42b881b313be42e400d88630cb61dc47958c330d4e0d9c2368e8e8037000c2b882530a41002e001800b002a07ac0d9898522ee0a9400a81b322ee0edc0f5807d02061c7c91882a7019e25fc4b9870912e2065406b400b8006002c02c8015003a06cc2c9805708b9002e02c801d054e283400e80150006277c0d985130066160c09a86a7061e0d3c1b240038036009c00180290072005401d82830542002a01dc01509da0aec01d896c8073005401c807d050613b401dc6fb00ce45bc0484039802a289409181028053000c01391770029000e01d82a5007600a401c8003012e00fc019859102ba013e3e882cc807f00e40018f1f0016013c4f6403b804e006c01f806900e200ec02b8091880600ca038c01500d2079403e856f134601c4019853108da0742038c01503ca100c4d240698ade01a4471897480d301f44bb403f8052015c013801b12f600fc027c403003500fe019916f02fe27e201cc02712f500a6013921d0029009e093814d1325006e00d899d0036009c9188003024e25b2013c9930037006c013803f007600cc0278029130a000c78f800b13ee063401c8a02809f00fc01d803313d20f5c02b9143130a000c0c68f1f1f06162405f8a0308fe27647c9808f10ce19b48b287a9043500fe00a89b303ca049c4c24027941a006e742849d1d0a03fc1e191790036009c0ae8033005225ec0018f1f2346) (ReplayFast.packedGroup 6 0x8c00b800b005600ec0908be51e3e148c2b9812280231bd437d80170b0a0064011800b007600ac07e8349026a029c35383cd003600cc01887150d860042018c01900e20a8c092401189d22d042c281ab0b220a8c1f1816522c614b42b48011015a116a00dc6cb0e290066011800b0076006c011800b00f600ec00b802b01fa0d241cf81ab00fa1bec37a858b00fe13a400c85911ec205342b486630d86029c0b291630a5a14c406f80dd05e600c418080ae8033008c005803b002e00ac07e8349073e0f3403d807d00fe0fb43e2885f1e4a012c1e1858b0dea045c0d58121226601748e591d10cc6049c06981370032040c12782031d12381203fcbe522f2057203ec03f0046002c1e6803b002e00ac07e8349073e01f409b807f07da1f1479291d1024205940cb407f802e008c005802b00762f948b780cb024d01f603d8023002e00ac03e8bf317c901f627480170b0a00fc011800b079a01ec08b803b005603f41a4839f07da058c3e2812310be3d8488086630d8600641f285912312025c298852d01be023c0b48fa720be1c9409583dd03e2071a00cc023001600ec00b802b01fa0d241cf83cd07da1f1442f91010d863d843318f2500f6048402e91cb024e034c21a8e7d0532023c00c407b822e0494011800b0076005c01580fd06920b0a038c02300160f2401d8017005603f41a4839f02422f948d5402382fe049401181170492005c02482eb0241008e0bf8125002e0124090803b004603dc01f80711ef215cc0918141014101c60bf88dd024900d622c844f1d5100b61a886cb0069005600a8093005a01ec0e880a300be285493a8137006604041ef858f214e2dac93a8723054a099414e402d812614bc049857900fe2dac93a858f07be00b403d8071132a021404890e301fe02a41d98001018e01f464e40c787be06b427a82d0815327bc0388995005a0244871807b020e25f2048c09300fe017c50a4085812601fc02f8a15005a01c44ca874d054e246203fc093010a051c4d5402d81261c8c049807f0a5e00b2042c07b12f901fe038899510ba01c44ca87730ed601ec048923100060d44083807b2462000c04990eb005e14140c4818b026e01fc03d9231000601c448c80cf010902460498071132a1dcc3b5876f1e4a01ec53b810706a202448a6927481232b7c03d8a77012605cc2978b3880f714f4049402d93de09940164071812601c44be807b002a024c02481d1028d01ee00a8049135501e609b8114802b281403c8015079a01ec8a8407981221b0c00a8079079a01ec04989d113560e4c0d389e1015226542bb9205018e05c4792885f006627ec8e591d10e32163406984c9026e198c73c87bf20be138a054c9ab01522e3c4f740a9812600ac054897c812301ec03c89d105c227841f280930b1e075c36686cb13f605940194015802a285203cc015079a01ec0498a1500f202444be82c10c7626543e2885f015226ac13a810a8153086417e409180f20aec00a8a15079a01ec0488f6b132901e605489fb067e024c4f7807922b6265403d85a50f8a217c151810ba1722782054c09313de01e48ad89950772005450a83a5079a01ec158835d15823eba03cc97d00f2028e297809280f3005450a83a500f601e40194015802a0f9c05189aa802b01ec049810b1ef645e419389fb005a1b34002801521d645e47bd858f035a15f437a816b019a3c540548528821701ec049810b0222033c48c8440822343ac049410b81261374049858f0afa40b2084c6cb006501ee04981090a6e024c0e88109219627ec03d8995067e0e8c0a541099e7a01ee04981d10b1e06b403d86f51d0a3dec27b8505034504160f4811280f7074403d89fb22de0f345c78033005643a47a1809310d60cb43a0839d07d504064be811513dd01ee04983e7020214f403d4101971e0402065c6cd079a032a080c9ef0d9a0f1c50a80cb8d5e0d1a05dc53d0005028e04981c903a202343e28a051fc226fa046c85f21f20bf2042cd7919ce05f46bb407d81760a4c612861280f31b2c1ab814c80cf456c033405f82220402022c1e303d2261a016c5bf165a0012011d143002f04a408580170242008c022812700be0aec03c8577076204ac7c591a5005901e602f8079093200fa02fc0450216049c01d805f21ce00fa02fc6fb014d011603e850b008a01e401180170242042c094805f0076028c01f8085022e0edc01d820102050216153804480fb0114011801700661b2c084828100f9017e022807904c90116085800b0746005c09083cb0266008c09485a504223d8411987c50f8e1b143648f250ee2472c02f808d007e3dac2f6825f010a011487186330d5a027c09c81050729023600b8121004604cc005810b0b4a1f1479291cb01a6217c1d18233026e3d8433182110d860adc09380790b060a3c16784cb024a39347218e7912ae417c26d819880f3008c00b8121021601e4005813307960e8c065808d007601e409980170242002c1e5810b0746008c1f687c510be3c9439282b721f23d848e881270066198c09b80550546066432b8380811b042c01180790266005c090800b07960e8c04680cba3560492046c10b004601e409980170242002c1e583a307da0aec3e2885f21f20a8c34886950066040c08b81990a62448c065809280f3042400b81210142008e00b883f02fe))) (q (q (ReplayFast.packedGroup 6 0x124004800b00ce15fc014400980720eec024800b1dae03441a9811b025a0da402180a5055200240504047943609a44f14039817a023c00180490016010c05880c1009a00e41b5800b008e342c29d809301c502c60058043017a023c024832706c602848eb80390dc2095407a40a1801603e413a82730141024e34980b11b6e024a039c07301d5023e05780d5011e002c349869104390356004800b00920fec154408f8012002c021857f0006012463280bd037a47fc06a808f06d634d40c08dd481ab000c023c049008d00e62bf858f0071023e0058043082a0354024836b011d03560058043009216a41b58d41002a3ad205ec00b109e04bc76b838506fa163c2bf826b109e06b40c9815080db16a4005405989f20162035c68b0975010e035806d0086207c427406b8b1e3c540eb806b06fa4082004c00b077e0cb407c80491e3e019c00180d50eea02f4060857f07e605441c683890b1e03b413a836904e6002400c85031a821a54348808e80130cb4024836901f603540d680b10a6a03dc10e810902fa1a446fa80091a3903ee2df914b031e14d47cf8d1c81f33c7c024806700060efc19689bb137a0cf413a89b704d243ac4e340f7809214d41b480f18b7e042469f40ed858a010c0ea40eb9d963b7403e8d5a80e703ac03980831a9103ae76180911aa5039e0ac836a81bf037c6a08eaf010601c475590931d690396673849519f9023e07380e50122023c69d40e79d4234e400a8eac81c7342c0718e2281cb34d40388ea281c7024470f40df9a823a940488eae81bb3bc40488d6081b7023c00a8d5a818f031c88540d79aaa005476240cb9ade3bac03e8ed881930554064818102ee340a064c17b1b91031e1d18514818b01ec69b40b189be002a052c2a3047e05742f7407980f2075a009c0a501ca004c07140ad9a9601cc6aa40a39d9a3b7c03e8d5c813b024c6868d1300f6343a049c0931c5e01f471c4093810a0054715408d932e00ac00181e31359017604687c4806b027405680af054e00d406c866d018a19b406c83d9012642ea01ac0af015a0a944f18093006a0a9415389c9015a278c32389b7015e002c39180a30d1a1a4c02e8f04814700d415282a7139202b44f1864700161c8c05186871df5028e15289b7015e002c39180a2806b0a9405680af00161c8c01a89b713c627a40498b670d0e1a34051c05d1de900d604e83d9039202b405782a7054a00d450d89d90a2202c201ac2a5013a072407380ad015e002c1db8b670cee1a1c34680d90cda37146df808f00e236f401a8cf8813b02b4057800b054e0a9404e80a3018e267c4d689b3012619b45b386770d0e1a3402e8ef2818f0f5c0058b6b00be034c50d89d9016319b404981188147002c07c89e8813b002c0518889136e278c4e489a30ae6191c0498485075e01245b58397131a034c380849b034a02743f587f30ffa092c3fa87770f461a6c26784cd03760984335801d01e208141fe40a3801619b40518b6b01a602c404980c5835e274a058c00b16d6034c33683d7072242ec4e940a3801626b44d085730c8e024c24283af049202744c38ee901621fa204ec6470ae6028c3d0809c815b02bc0058723054e0a94918857b048a13742d5800b0a7a002c2c680330ab202b404c80c512de268c4cf8019003a19b46ab90650cbe37c40b08d62818b0264005858d0066156405680e7018e03144b989b5027e007406c801919ea3adc67b40c7813200cc4db897513d2006409f801d018e05b44ee8d0116de1b52063c13f07b2002c063898d202604c408a89da818f04fc2bb81dd02761dec4ed80ff0339031601982490d960fba057c53b001502b63ea8ff5028a3e42054d0171315029e02e86f081470eb489c40a18f161fec81b409d816e191c24d40978d96053200ac4570029020604080148127134c00a409188aa0052047c4530029021622880148107113c00a407f889a005203ec44b002901ee224801480e7111c00a407188b2005202ec6290029016609780d6806300c4075404b8762057a023c35707f101161ab8a06808306ac0d68037808a26a40ee8992806b011c5188153085500c62be800a803b10bc00a40138026005e2c7800a802700dc152801d095212d432d8657006200541f280170a823cb40eb80fb006a004c24340178e4a04cc1f28017021e0da201bc01d095212d40188015035a164401b862d086e010201bc655006e027200ec04b0062005426d805900e2017429d801c80bb0f9402e401d81b61bec00e407180b2012c018801509b60f941b4805d80920a8c01a807280b3017402c800a80bb012c018801509b60f9406180c500e6184c2a0800a803b04cc00e404b8062005429a800a808300c400a804109b6109c0ae40418082057201bc03723f900d66268613019100c601a803107ca083a01ac2a500760da40118445013200d401fc4dd001500c6152803b06d2008c2df803109ba1a5409e4031854a00ec22280990062037c7d0802306d200d601a86911a820434757403b8a7a002a01ac421029e00d4753403187ca2154005401d803a10ca011c11d068900660418014802f00748ea4011890603b400a400b80162e3c00b400b8032004401f8017001615cc78f812280170064008803f006200ec35780171682008c005900b10a2217c85c83cd21d204940ae80328063) (ReplayFast.packedGroup 6 0x140401d80af087a00541b5836901ce12640ad83bb0066000c01f80cf01320084021803d1ace357c41e804580fe0292021c04319e500fe00c89bd138e008400d898903d219f200ac03b015e026400a401d8056140c280803b015e02642f586311f3e185c00e843d1f4a00fc00ac013002900fe025836901ce0f740c880170089007605785eb0c6218447cf86170056140c280803b08521a1c00e836b06d2009c0738387071e056c1ee82a9053e03cc1054027809649bc0358044803b02bc01d85010a06026400e802701be09c43e090f70045009e04c82ef00290076057803b013202e400ac1fb01bd003669c808f1a21001e003802b0039001e00a8007001a01cc281802b007637640198e3b030200d44bd86cb2202009c431886500923cac40389850336480200ac007001a00546a98d5b1ade19e42618d68802b003400380151aa6356c03f8d60802b005403880831dc5005677880851db90036003800d002a01ec028803f00d1014602981810a060142029ce3b010a393a028cddd010a376200ac007014200ec23985031c0e01b400680151cb2378c0da8ffc802b11cc0368da0801b01b46b74007800e0144006806d1ade00540368f04801b014400380db01b9001e006809720be01740288e9903e6016c02f808100de08e4029926f005637746ce843b1d6e08bc6f890bd0bf637f46e18087000e0c0c077809f00f1017e5b7800720be3a649478dfd00ca1e4c8268503179e377202ec00d1da218541798dbb215e37dc02f805d1c6201f40444097801a3584028c02b0cbd00360068d490a02029c6b5400d80e2025c05480ad001a014404d85031bb605e49478df8815b02a42928503019102a6038805100d2026c2808ef7014f2dbc957409b893e026a04bc0711d9601b476c407b80f63b446a480851d8501ee04b801500f6354a03ecdf71c6205f46a44031809606ac03b8e0709620332002c00500fa00c2051c0d700f602146a54031806235540388ede811b02348c9407d80da3bbc03680851ae1001677280a31aca01f476980050302140c6ef40a382ea0262048c0a3015a02440418ec4814b3b9c0388d56814301b4065409b8096013c2798094812f3b8c03e8d60812701b40498ee71d8e00546ab4093812601ec0428d4c812b00b42b440939ace01f476a408f830633ea046c00f21e5022e4c48319137900de01b845e810f3a646e182891e0101e61af878f043d00e601c81b11eb9002e819800a8027004c005406b880e002a034c0bb0015019e0c3800a80c349d4005402f805e002a02fd1bb0015017678a800a80af076400540558b46002a027c5a10015012e2bc800a80931c7400540478e46002a022c5ab001500e62bd800a806301fc0428d5c805b002c29d8000804f35bc77d80831dd5007600e80328043009c01089ad0062265c1f3802d13e200e450d82b713fa011c02282df0005011e0188997004226b41d18047001601748c1403980920d544e04031805a27c4005915b0006011c01089ad06ae012450d80310f8a460c1d0804e806300b44f8800b22b6000c1ab804914361bd401089ad008e46944fe82b1057a00cc1dd81ab1e4a217c8e891cb220244cc09b80d30d86198c188803901d21074159825100aa0524070809b1fd600c201cc021135a011c7928039239501260238021135a0124005404787ce00b44f88021135a002c04a81e322b6000a016c021135a00d4503802d03be0232016c035140e00844d6802d001500860108027806a281a010c00b0b1e017c4f880470066015c50d804b0006432c4fe8333055a008480d802713c5012e02f89f100c20f8c02589fc80c3015c50d80470066002c1188319132d015e023803300be27c4005858f00ae000c02589fd07c601e202bc0470066017c4f8800b2196021c4fe404780be27c48b789fd0666015c02580470005015e8b789fd00be27c4005802113c61ca42168003132e07a402b405f8016017c00180690016017c00190cb13fa0cfc8ad8563132d011e394804680bf017c5c7899680bf07a41f380450746002c29780970065015e08f80028043002c010804fa1d6274a025c00b031a0bf2024c05d041900b602e91f8805714bc005401b809200b44ec801b1396002c01589a1009e2e3c4e6898b020a14f44b9402ba20621a43be88630ee200b44ec83cd0d96006c441828512e600ac4c5857703be073402590c6805b006c4e5802d139a440c434877d009e268492d82df12e5013e00590cb06a625cc18c898a805b0cfc063801b171e272a00dc01b007625ca00dc01b13b20e7c005802d009e06544e683c3065a15444d0404f8f762194881402d8696262c03381e9139a1b440a1808a804f04dc059401b8d5e009c4e7834b079a006a013c00b00d600b44b9802713160ea402b89d90aee182c02789a12196273202bc02d12e6002c8a0805f139a01844d0402d86a201ac005802d13b2017c02b89a0805b01ac00583ab06a200b489380a880d7002c35386af005e2762033c98b00ce0c644b940678016432c05a89a080b3262c18c8049806a273a021c9b5016e262201cc0d913c500a6432873b014d004e2bc853b0a0613cc280922e8013002c0048f1f0092162400983f310223b5c05f81670551004e004858f06fa0764853802901860c9c0094029801213740048f3506fa0164035821c8013)) (q (ReplayFast.packedGroup 4 0xdc0338369004603c2003c00d12e225b40fa897a8007002c02380af000200ac01980550a0613cc01d8003002a001c006c0190115001e01d80030016011c0578099000e01045a6400789e6140c0058055015e000400a801309e6012c057800b000201542b480210a06005401d809900561a2c003843d0006011c280800d01ca125400d8ce919da00dc0c1822f19d6015c073400d89e6140c0058055015e000400a803b013200ac3458007087a000c023803300da1404031800d19de0dac1b4825b02b6016200dc021001602bc01d80990d16001c24a807f19e242447d285bd04f5005602581ab1c0e01dc2b4804d0155004e02684f3009615a42538f64801f344c03f8d0e801700d428184f30a0200ec05780990056012c0198015009e002c0098003087a003c1b5836901ce2e3c0ad8383007e025404680cf003e006a009c015005a013c281803b095e12ac79a81ad006e3082007c503007602bc04c80030026055a005c04f09e6140402584ad00161c2c8c98383001e43cc04a4015807602bc00a836b03f6026406f4015807602bc04c801506d2008c06f4015802a00742818501056200f417887d50cb6009a01ec03b015e02641be803d0086029402280831acd010e77a8ee1010a357a01ec02b015e20f45b78eb708e9005600e802b0a06) (q (ReplayFast.packedGroup 3 0x32002c02b000e00ec0578099000a003c01a803b015e026401580111e9e002c1ac8bbe8023000401d80af01323594852809100da35c2007c01700c20042002c017000e000401d80af013200ac313800f03ae07541f1822f0b7e0012008c1d707c60da40118074801f189c057800f0a56024c0084013818a34d2007d28f0145002e6b290d11a75001e0158108800700ac1158001007602bc04c802b1e9e2dbc04e4001807602bc04c802b09e6140c0058055006600040238003085200e4018800700260094057800b000213cc001803b013200ac019804700aa140c21480390062001c009806d1a223d3c85e800e8027) (ReplayFast.packedGroup 2 0xe00ec01580af0066000401a897112f60d5401491028003001c0018001007602bc04c802b000a002401a8037171e0dac0fd8d3f1e9e34ec5b78012801300ac01980af02fa00644cf81e303ba26f44c49121171e14144dc802f022a271a002c02b006602bc0048005006a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29637 : (runProg 6 (evenMask 217) (s29637,get4 s29637 0) p29637).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H3_R1.H2 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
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
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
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
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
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
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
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
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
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
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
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
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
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
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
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
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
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
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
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
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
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
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3938 := (m.poolC true [37] [16, 32] 0 1 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3989 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3993 := (m.poolC true [7, 22] [16] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4041 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4073 := (m.poolC true [11, 26] [16] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4291 := (m.poolC true [19, 42] [32] 0 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4377 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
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
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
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
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [12, 60] 0 1 (by decide))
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
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 63] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 54, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h8 h39 h60 h63 h64 h72 h80 h84 h88 h103 h106 h108 h120 h124 h127
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u24 := (R u88 Z1201 88)
  have u29 := Z1466
  have u93 := Z1467
  have u42 := (R u106 Z2136 106)
  have u44 := (R u108 Z2242 108)
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u63 (R u45 (R u39 Z2396 39) 45) 63)
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have good : Claims4 f s29637 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3706,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z883,(R (R Z4844 u8 8) u72 72),Z883,Z883⟩,⟨(R Z1655 u80 80),(R Z6308 u80 80),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u49 Z2578 49),(R Z7397 u64 64),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z157,(R (R (R Z3988 u8 8) u72 72) u84 84),Z157,Z157⟩,⟨Z1148,Z5058,Z1148,Z1148⟩,⟨(R u108 Z1864 108),(R Z6532 u64 64),(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨(R u120 (R u88 Z2876 88) 120),Z7544,(R u120 (R u88 Z2876 88) 120),(R u120 (R u88 Z2876 88) 120)⟩⟩,⟨⟨Z460,Z4183,Z460,Z460⟩,⟨Z1378,(R Z5384 u84 84),Z1378,Z1378⟩,⟨(R u108 (R u106 Z2176 106) 108),Z6770,(R u108 (R u106 Z2176 106) 108),(R u108 (R u106 Z2176 106) 108)⟩,⟨(R Z3183 u61 61),Z7833,(R Z3183 u61 61),(R Z3183 u61 61)⟩⟩,⟨⟨Z576,(R (R Z4745 u8 8) u72 72),Z576,Z576⟩,⟨(R u93 Z1486 93),(R Z6044 u80 80),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 (R u106 Z2360 106) 109),(R Z6944 u80 80),(R u109 (R u106 Z2360 106) 109),(R u109 (R u106 Z2360 106) 109)⟩,Z3488⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3764,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z979,(R (R Z4896 u8 8) u72 72),Z979,Z979⟩,⟨(R Z1737 u42 42),(R (R Z6346 u64 64) u80 80),(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u113 Z2616 113),(R Z7435 u80 80),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u1 Z201 1),(R (R Z4010 u8 8) u72 72),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u88 Z1229 88),Z5118,(R u88 Z1229 88),(R u88 Z1229 88)⟩,⟨Z1953,Z6588,Z1953,Z1953⟩,⟨(R u113 Z2921 113),Z7689,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z496,(R Z4256 u84 84),Z496,Z496⟩,⟨Z1403,Z5619,Z1403,Z1403⟩,⟨(R u108 Z2222 108),Z6798,(R u108 Z2222 108),(R u108 Z2222 108)⟩,Z3306⟩,⟨⟨(R Z612 u80 80),(R (R Z4769 u8 8) u72 72),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u29 Z1502 29),Z6120,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u108 Z2466 108),(R Z7030 u64 64),(R u108 Z2466 108),(R u108 Z2466 108)⟩,Z3533⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3854,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1005,Z4932,Z1005,Z1005⟩,⟨Z1815,Z6396,Z1815,Z1815⟩,⟨Z2734,(R Z7459 u80 80),Z2734,Z2734⟩⟩,⟨⟨Z290,(R (R Z4043 u8 8) u72 72),Z290,Z290⟩,⟨Z1322,(R Z5199 u84 84),Z1322,Z1322⟩,⟨Z1976,Z6660,Z1976,Z1976⟩,⟨(R Z2994 u124 124),Z7735,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨Z521,Z4447,Z521,Z521⟩,⟨Z1421,Z5958,Z1421,Z1421⟩,⟨(R u108 Z2286 108),(R Z6838 u64 64),(R u108 Z2286 108),(R u108 Z2286 108)⟩,Z3339⟩,⟨⟨(R Z719 u80 80),(R (R (R Z4790 u8 8) u72 72) u84 84),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u93 Z1535 93),(R Z6176 u80 80),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2513 113),(R Z7151 u64 64),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3596⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3881,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z1118 u24 24),Z4980,(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z1847,Z6444,Z1847,Z1847⟩,⟨Z2785,(R (R Z7487 u64 64) u80 80),Z2785,Z2785⟩⟩,⟨⟨(R Z347 u72 72),Z4099,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1349,Z5279,Z1349,Z1349⟩,⟨(R (R Z2078 u72 72) u103 103),(R Z6706 u64 64),(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨(R (R Z3050 u124 124) u127 127),(R Z7775 u64 64),(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩,⟨⟨Z555,Z4584,Z555,Z555⟩,⟨Z1451,Z5996,Z1451,Z1451⟩,⟨(R u109 Z2323 109),Z6869,(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3418⟩,⟨⟨Z781,(R (R Z4816 u8 8) u72 72),Z781,Z781⟩,⟨(R u93 Z1590 93),Z6256,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2529 49),Z7285,(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3644⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3722,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z907,(R (R Z4853 u8 8) u72 72),Z907,Z907⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6316 u80 80),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2588 49),(R Z7405 u80 80),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R Z164 u8 8),(R (R Z3993 u8 8) u72 72),(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1167,Z5064,Z1167,Z1167⟩,⟨(R u109 Z1906 109),Z6550,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u120 Z2880 120),Z7559,(R u120 Z2880 120),(R u120 Z2880 120)⟩⟩,⟨⟨Z473,Z4204,Z473,Z473⟩,⟨Z1384,Z5429,Z1384,Z1384⟩,⟨(R u106 Z2187 106),(R Z6780 u80 80),(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨Z3206,(R Z7842 u64 64),Z3206,Z3206⟩⟩,⟨⟨(R Z588 u44 44),(R (R (R Z4752 u8 8) u72 72) u84 84),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u93 Z1490 93),Z6068,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2364 109),(R Z6958 u64 64),(R u109 Z2364 109),(R u109 Z2364 109)⟩,Z3495⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3771,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z984 u84 84),Z4909,(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R u106 Z1756 106),Z6358,(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨(R u60 Z2648 60),(R (R Z7443 u64 64) u80 80),(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z4015 u8 8) u72 72),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u88 (R (R Z1248 u72 72) u84 84) 88),Z5138,(R u88 (R (R Z1248 u72 72) u84 84) 88),(R u88 (R (R Z1248 u72 72) u84 84) 88)⟩,⟨Z1960,(R Z6600 u64 64),Z1960,Z1960⟩,⟨(R u60 Z2947 60),Z7699,(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩,⟨⟨(R u106 Z500 106),(R Z4280 u84 84),(R u106 Z500 106),(R u106 Z500 106)⟩,⟨Z1409,Z5661,Z1409,Z1409⟩,⟨Z2231,(R Z6805 u64 64),Z2231,Z2231⟩,Z3318⟩,⟨⟨(R u45 (R u29 Z638 29) 45),(R (R Z4773 u8 8) u72 72),(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u29 Z1506 29),Z6136,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u108 Z2478 108),(R Z7069 u80 80),(R u108 Z2478 108),(R u108 Z2478 108)⟩,Z3540⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3861,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u29 Z1044 29),(R Z4941 u84 84),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1821,Z6408,Z1821,Z1821⟩,⟨(R Z2755 u56 56),(R Z7465 u80 80),(R Z2755 u56 56),(R Z2755 u56 56)⟩⟩,⟨⟨(R Z294 u72 72),Z4055,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1329,Z5223,Z1329,Z1329⟩,⟨(R u39 Z1993 39),Z6674,(R u39 Z1993 39),(R u39 Z1993 39)⟩,⟨(R u63 (R u60 Z3004 60) 63),Z7742,(R u63 (R u60 Z3004 60) 63),(R u63 (R u60 Z3004 60) 63)⟩⟩,⟨⟨Z533,Z4490,Z533,Z533⟩,⟨Z1425,Z5966,Z1425,Z1425⟩,⟨(R u45 Z2301 45),Z6843,(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3353⟩,⟨⟨Z724,(R (R Z4799 u8 8) u72 72),Z724,Z724⟩,⟨(R u29 Z1555 29),Z6200,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2517 113),Z7183,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3616⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3885,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u88 Z1122 88),Z4993,(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨Z1851,Z6498,Z1851,Z1851⟩,⟨(R u39 Z2803 39),Z7495,(R u39 Z2803 39),(R u39 Z2803 39)⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),Z4114,(R (R Z351 u72 72) u103 103),(R (R Z351 u72 72) u103 103)⟩,⟨Z1354,(R Z5340 u84 84),Z1354,Z1354⟩,⟨(R u109 (R u106 Z2110 106) 109),(R Z6716 u80 80),(R u109 (R u106 Z2110 106) 109),(R u109 (R u106 Z2110 106) 109)⟩,⟨(R u60 Z3061 60),Z7789,(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨Z559,Z4686,Z559,Z559⟩,⟨(R (R Z1464 u84 84) u124 124),Z6008,(R (R Z1464 u84 84) u124 124),(R (R Z1464 u84 84) u124 124)⟩,⟨(R u109 Z2328 109),Z6874,(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3432⟩,⟨⟨Z789,(R (R Z4824 u8 8) u72 72),Z789,Z789⟩,⟨(R Z1627 u24 24),Z6270,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u113 Z2550 113),(R Z7299 u80 80),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3658⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3738,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z933 u84 84),(R (R Z4862 u8 8) u72 72),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6328 u80 80),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2602 113),(R Z7412 u80 80),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R (R Z188 u72 72) u84 84),(R (R Z3999 u8 8) u72 72),(R (R Z188 u72 72) u84 84),(R (R Z188 u72 72) u84 84)⟩,⟨(R u88 Z1175 88),(R Z5079 u84 84),(R u88 Z1175 88),(R u88 Z1175 88)⟩,⟨Z1936,Z6564,Z1936,Z1936⟩,⟨(R u120 (R u88 Z2884 88) 120),Z7583,(R u120 (R u88 Z2884 88) 120),(R u120 (R u88 Z2884 88) 120)⟩⟩,⟨⟨(R Z483 u42 42),Z4219,(R Z483 u42 42),(R Z483 u42 42)⟩,⟨Z1390,Z5510,Z1390,Z1390⟩,⟨(R (R Z2210 u44 44) u47 47),(R Z6785 u80 80),(R (R Z2210 u44 44) u47 47),(R (R Z2210 u44 44) u47 47)⟩,⟨(R u63 Z3229 63),(R Z7851 u64 64),(R u63 Z3229 63),(R u63 Z3229 63)⟩⟩,⟨⟨(R u108 Z595 108),(R (R Z4756 u8 8) u72 72),(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R u93 Z1494 93),Z6084,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2421 109),Z6990,(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3503⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3794,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z991,Z4916,Z991,Z991⟩,⟨(R u39 Z1782 39),Z6370,(R u39 Z1782 39),(R u39 Z1782 39)⟩,⟨(R (R Z2678 u84 84) u124 124),(R Z7448 u80 80),(R (R Z2678 u84 84) u124 124),(R (R Z2678 u84 84) u124 124)⟩⟩,⟨⟨Z247,(R (R Z4027 u8 8) u72 72),Z247,Z247⟩,⟨(R u93 Z1281 93),Z5146,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1968,Z6612,Z1968,Z1968⟩,⟨Z2964,Z7718,Z2964,Z2964⟩⟩,⟨⟨(R u106 Z504 106),Z4332,(R u106 Z504 106),(R u106 Z504 106)⟩,⟨Z1413,Z5693,Z1413,Z1413⟩,⟨(R u108 (R u106 Z2270 106) 108),Z6814,(R u108 (R u106 Z2270 106) 108),(R u108 (R u106 Z2270 106) 108)⟩,Z3325⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z4779 u8 8) u72 72),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1510 29),Z6150,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u49 Z2505 49),(R Z7078 u80 80),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3561⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3873,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u93 Z1083 93),Z4954,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1828,Z6418,Z1828,Z1828⟩,⟨Z2768,(R Z7475 u80 80),Z2768,Z2768⟩⟩,⟨⟨(R Z299 u72 72),Z4074,(R Z299 u72 72),(R Z299 u72 72)⟩,⟨Z1337,Z5235,Z1337,Z1337⟩,⟨Z2030,Z6682,Z2030,Z2030⟩,⟨(R u60 Z3009 60),Z7754,(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨Z543,Z4531,Z543,Z543⟩,⟨(R u60 Z1429 60),Z5974,(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u109 Z2315 109),Z6850,(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3361⟩,⟨⟨(R Z750 u47 47),(R (R Z4803 u8 8) u72 72),(R Z750 u47 47),(R Z750 u47 47)⟩,⟨(R u29 Z1565 29),Z6216,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2521 113),(R Z7200 u80 80),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z3976 u8 8) u72 72),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u88 Z1132 88),Z5007,(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨(R u108 Z1855 108),Z6510,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R u120 Z2820 120),Z7516,(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨(R u1 Z415 1),Z4140,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1358,(R Z5353 u84 84),Z1358,Z1358⟩,⟨(R u109 Z2122 109),Z6725,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R (R u60 (R Z3077 u44 44) 60) u64 64),Z7803,(R (R u60 (R Z3077 u44 44) 60) u64 64),(R (R u60 (R Z3077 u44 44) 60) u64 64)⟩⟩,⟨⟨Z563,(R (R (R Z4735 u8 8) u72 72) u84 84),Z563,Z563⟩,⟨(R u29 Z1470 29),Z6016,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2333 45),(R Z6883 u64 64),(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3452⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4829 u8 8) u72 72),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R (R Z1631 u24 24) u64 64),Z6280,(R (R Z1631 u24 24) u64 64),(R (R Z1631 u24 24) u64 64)⟩,⟨(R u113 Z2554 113),Z7312,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3677⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3759,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z958,(R (R Z4871 u8 8) u72 72),Z958,Z958⟩,⟨(R Z1733 u42 42),(R Z6336 u80 80),(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨(R u113 Z2612 113),(R Z7419 u80 80),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R (R Z192 u72 72) u84 84),(R (R Z4005 u8 8) u72 72),(R (R Z192 u72 72) u84 84),(R (R Z192 u72 72) u84 84)⟩,⟨(R u88 Z1181 88),Z5100,(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨Z1946,Z6578,Z1946,Z1946⟩,⟨(R u49 Z2895 49),Z7618,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u106 Z489 106),Z4236,(R u106 Z489 106),(R u106 Z489 106)⟩,⟨Z1394,Z5540,Z1394,Z1394⟩,⟨(R u108 Z2217 108),(R Z6791 u80 80),(R u108 Z2217 108),(R u108 Z2217 108)⟩,(R (R u63 (R (R Z3235 u47 47) u61 61) 63) u64 64)⟩,⟨⟨Z605,(R (R Z4762 u8 8) u72 72),Z605,Z605⟩,⟨(R u93 Z1498 93),(R Z6110 u80 80),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R (R Z2457 u44 44) u47 47),Z7011,(R (R Z2457 u44 44) u47 47),(R (R Z2457 u44 44) u47 47)⟩,Z3527⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3813,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z998,Z4924,Z998,Z998⟩,⟨Z1811,Z6382,Z1811,Z1811⟩,⟨(R u113 Z2713 113),(R Z7455 u80 80),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R Z270 u8 8),(R (R Z4031 u8 8) u72 72),(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R u93 Z1293 93),Z5181,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z1972,(R Z6628 u64 64),Z1972,Z1972⟩,⟨(R u106 Z2989 106),Z7728,(R u106 Z2989 106),(R u106 Z2989 106)⟩⟩,⟨⟨Z513,Z4403,Z513,Z513⟩,⟨(R u60 Z1417 60),Z5777,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u108 Z2277 108),Z6831,(R u108 Z2277 108),(R u108 Z2277 108)⟩,Z3331⟩,⟨⟨Z695,(R (R (R Z4786 u8 8) u72 72) u84 84),Z695,Z695⟩,⟨(R u93 Z1531 93),Z6160,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2509 113),(R Z7106 u64 64),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3572⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3877,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1105,Z4966,Z1105,Z1105⟩,⟨Z1837,Z6430,Z1837,Z1837⟩,⟨(R u120 Z2775 120),(R (R Z7482 u64 64) u80 80),(R u120 Z2775 120),(R u120 Z2775 120)⟩⟩,⟨⟨(R u39 Z320 39),Z4084,(R u39 Z320 39),(R u39 Z320 39)⟩,⟨Z1345,Z5259,Z1345,Z1345⟩,⟨Z2041,Z6696,Z2041,Z2041⟩,⟨(R (R Z3046 u124 124) u127 127),(R Z7762 u64 64),(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨Z548,Z4556,Z548,Z548⟩,⟨(R u60 Z1433 60),Z5986,(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨(R u109 Z2319 109),Z6857,(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3376⟩,⟨⟨(R Z774 u80 80),(R (R Z4811 u8 8) u72 72),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u63 (R u29 Z1569 29) 63),(R Z6232 u64 64),(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R u49 Z2525 49),Z7260,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3637⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z3982 u8 8) u72 72),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u88 Z1137 88),Z5023,(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨(R u108 Z1859 108),Z6518,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u120 Z2871 120),Z7540,(R u120 Z2871 120),(R u120 Z2871 120)⟩⟩,⟨⟨(R u65 Z446 65),Z4156,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1368,(R Z5373 u84 84),Z1368,Z1368⟩,⟨(R u106 Z2171 106),Z6744,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7810,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z567,(R (R Z4739 u8 8) u72 72),Z567,Z567⟩,⟨(R u29 Z1477 29),(R Z6028 u64 64),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 (R u106 Z2356 106) 109),(R Z6902 u80 80),(R u109 (R u106 Z2356 106) 109),(R u109 (R u106 Z2356 106) 109)⟩,Z3460⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4838 u8 8) u72 72),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u88 Z1643 88),(R Z6296 u80 80),(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨(R u113 Z2558 113),Z7372,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3684⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3716,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z894,(R (R Z4847 u8 8) u72 72),Z894,Z894⟩,⟨Z1659,(R Z6310 u80 80),Z1659,Z1659⟩,⟨(R u49 Z2579 49),(R Z7398 u80 80),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z161,(R (R Z3989 u8 8) u72 72),Z161,Z161⟩,⟨Z1160,Z5059,Z1160,Z1160⟩,⟨Z1867,Z6536,Z1867,Z1867⟩,⟨(R u120 Z2877 120),(R Z7545 u64 64),(R u120 Z2877 120),(R u120 Z2877 120)⟩⟩,⟨⟨Z465,Z4184,Z465,Z465⟩,⟨Z1380,(R Z5388 u84 84),Z1380,Z1380⟩,⟨(R u108 (R u106 Z2177 106) 108),Z6774,(R u108 (R u106 Z2177 106) 108),(R u108 (R u106 Z2177 106) 108)⟩,⟨Z3195,Z7835,Z3195,Z3195⟩⟩,⟨⟨Z577,(R (R Z4746 u8 8) u72 72),Z577,Z577⟩,⟨(R u93 Z1487 93),Z6050,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 (R u106 Z2361 106) 109),(R (R Z6945 u64 64) u80 80),(R u109 (R u106 Z2361 106) 109),(R u109 (R u106 Z2361 106) 109)⟩,Z3489⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3765,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z980,Z4904,Z980,Z980⟩,⟨(R u106 Z1749 106),(R (R Z6348 u64 64) u80 80),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u113 Z2617 113),(R Z7436 u80 80),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z218,(R (R Z4011 u8 8) u72 72),Z218,Z218⟩,⟨(R u120 (R u88 Z1231 88) 120),Z5127,(R u120 (R u88 Z1231 88) 120),(R u120 (R u88 Z1231 88) 120)⟩,⟨Z1954,Z6592,Z1954,Z1954⟩,⟨(R u113 Z2933 113),Z7691,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z497,(R Z4264 u84 84),Z497,Z497⟩,⟨Z1406,Z5623,Z1406,Z1406⟩,⟨(R u108 Z2223 108),Z6800,(R u108 Z2223 108),(R u108 Z2223 108)⟩,(R u120 Z3310 120)⟩,⟨⟨Z618,(R (R Z4770 u8 8) u72 72),Z618,Z618⟩,⟨(R u29 Z1503 29),Z6126,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u108 Z2467 108),(R Z7036 u64 64),(R u108 Z2467 108),(R u108 Z2467 108)⟩,Z3534⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3858,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1009,Z4935,Z1009,Z1009⟩,⟨(R Z1817 u103 103),(R Z6398 u64 64),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2743,(R (R Z7460 u64 64) u80 80),Z2743,Z2743⟩⟩,⟨⟨Z291,(R (R Z4044 u8 8) u72 72),Z291,Z291⟩,⟨Z1323,(R Z5206 u84 84),Z1323,Z1323⟩,⟨(R u39 Z1983 39),Z6664,(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨Z2999,Z7736,Z2999,Z2999⟩⟩,⟨⟨Z522,Z4448,Z522,Z522⟩,⟨(R u60 Z1422 60),Z5960,(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨(R (R u108 Z2293 108) u124 124),Z6839,(R (R u108 Z2293 108) u124 124),(R (R u108 Z2293 108) u124 124)⟩,Z3341⟩,⟨⟨(R Z720 u80 80),(R (R (R Z4793 u8 8) u72 72) u84 84),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u93 Z1536 93),Z6180,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u113 Z2514 113),Z7158,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3613⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3882,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z1119 u24 24),Z4981,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1848,(R Z6448 u64 64),Z1848,Z1848⟩,⟨Z2787,(R (R Z7488 u64 64) u80 80),Z2787,Z2787⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z4100,(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨Z1350,Z5283,Z1350,Z1350⟩,⟨Z2083,(R Z6708 u64 64),Z2083,Z2083⟩,⟨(R Z3051 u127 127),Z7782,(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩,⟨⟨Z556,Z4600,Z556,Z556⟩,⟨(R Z1460 u84 84),Z5998,(R Z1460 u84 84),(R Z1460 u84 84)⟩,⟨(R u109 Z2324 109),Z6870,(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3422⟩,⟨⟨Z783,(R (R Z4817 u8 8) u72 72),Z783,Z783⟩,⟨(R u93 Z1591 93),Z6258,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2530 49),(R Z7286 u64 64),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3647⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3724,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z930 u84 84),(R (R Z4854 u8 8) u72 72),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6318 u80 80),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2589 49),(R Z7408 u80 80),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z165,(R (R Z3994 u8 8) u72 72),Z165,Z165⟩,⟨(R Z1169 u24 24),Z5068,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨(R u109 Z1917 109),Z6552,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u120 (R u88 Z2881 88) 120),(R Z7565 u64 64),(R u120 (R u88 Z2881 88) 120),(R u120 (R u88 Z2881 88) 120)⟩⟩,⟨⟨Z476,Z4211,Z476,Z476⟩,⟨Z1385,Z5434,Z1385,Z1385⟩,⟨Z2189,(R Z6782 u80 80),Z2189,Z2189⟩,⟨Z3207,Z7844,Z3207,Z3207⟩⟩,⟨⟨(R Z591 u44 44),(R (R Z4753 u8 8) u72 72),(R Z591 u44 44),(R Z591 u44 44)⟩,⟨(R u93 Z1491 93),Z6072,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2365 109),Z6960,(R u109 Z2365 109),(R u109 Z2365 109)⟩,Z3496⟩⟩,⟨⟨⟨Z35,Z3773,Z35,Z35⟩,⟨(R Z985 u84 84),Z4910,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1761,Z6360,Z1761,Z1761⟩,⟨(R Z2651 u56 56),(R Z7444 u80 80),(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z4016 u8 8) u72 72),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1254,Z5139,Z1254,Z1254⟩,⟨Z1961,Z6606,Z1961,Z1961⟩,⟨Z2953,(R Z7704 u64 64),Z2953,Z2953⟩⟩,⟨⟨(R u106 Z501 106),(R Z4290 u84 84),(R u106 Z501 106),(R u106 Z501 106)⟩,⟨Z1410,Z5663,Z1410,Z1410⟩,⟨Z2235,Z6807,Z2235,Z2235⟩,Z3319⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z4774 u8 8) u72 72),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1507 29),Z6140,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R Z2485 u80 80),(R Z7073 u80 80),(R Z2485 u80 80),(R Z2485 u80 80)⟩,Z3542⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3863,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u29 Z1051 29),(R Z4946 u84 84),(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z1822,Z6412,Z1822,Z1822⟩,⟨(R Z2757 u56 56),(R Z7466 u80 80),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨(R Z295 u72 72),Z4056,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1330,Z5224,Z1330,Z1330⟩,⟨(R u39 Z1996 39),Z6676,(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨(R u63 (R u60 Z3005 60) 63),Z7743,(R u63 (R u60 Z3005 60) 63),(R u63 (R u60 Z3005 60) 63)⟩⟩,⟨⟨Z534,Z4492,Z534,Z534⟩,⟨(R u60 Z1426 60),Z5968,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u45 Z2306 45),Z6846,(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3355⟩,⟨⟨Z729,(R (R Z4800 u8 8) u72 72),Z729,Z729⟩,⟨(R u29 Z1556 29),Z6204,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2518 113),(R Z7193 u80 80),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3617⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3886,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u88 Z1124 88),Z5000,(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨(R u108 Z1852 108),Z6500,(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨(R u63 (R u39 Z2804 39) 63),Z7496,(R u63 (R u39 Z2804 39) 63),(R u63 (R u39 Z2804 39) 63)⟩⟩,⟨⟨(R Z352 u103 103),Z4115,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1355,(R Z5341 u84 84),Z1355,Z1355⟩,⟨(R u109 (R u106 Z2115 106) 109),Z6720,(R u109 (R u106 Z2115 106) 109),(R u109 (R u106 Z2115 106) 109)⟩,⟨(R u60 Z3067 60),(R Z7790 u64 64),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨Z560,Z4687,Z560,Z560⟩,⟨(R (R Z1465 u84 84) u124 124),Z6010,(R (R Z1465 u84 84) u124 124),(R (R Z1465 u84 84) u124 124)⟩,⟨Z2329,Z6875,Z2329,Z2329⟩,Z3434⟩,⟨⟨Z790,(R (R Z4826 u8 8) u72 72),Z790,Z790⟩,⟨(R (R Z1628 u24 24) u64 64),Z6272,(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u113 Z2551 113),(R Z7301 u80 80),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3671⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3741,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z934,(R (R Z4863 u8 8) u72 72),Z934,Z934⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6330 u80 80),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2603 113),(R Z7414 u80 80),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R Z189 u72 72),(R (R Z4000 u8 8) u72 72),(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R u88 Z1177 88),Z5089,(R u88 Z1177 88),(R u88 Z1177 88)⟩,⟨Z1937,(R Z6566 u64 64),Z1937,Z1937⟩,⟨(R u120 (R u88 Z2885 88) 120),Z7586,(R u120 (R u88 Z2885 88) 120),(R u120 (R u88 Z2885 88) 120)⟩⟩,⟨⟨(R Z485 u42 42),Z4230,(R Z485 u42 42),(R Z485 u42 42)⟩,⟨Z1391,Z5521,Z1391,Z1391⟩,⟨(R (R Z2211 u44 44) u47 47),(R Z6787 u80 80),(R (R Z2211 u44 44) u47 47),(R (R Z2211 u44 44) u47 47)⟩,⟨(R (R u63 (R (R Z3232 u47 47) u61 61) 63) u64 64),(R Z7852 u64 64),(R (R u63 (R (R Z3232 u47 47) u61 61) 63) u64 64),(R (R u63 (R (R Z3232 u47 47) u61 61) 63) u64 64)⟩⟩,⟨⟨Z599,(R (R Z4757 u8 8) u72 72),Z599,Z599⟩,⟨(R u93 Z1495 93),Z6092,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨Z2435,(R Z6991 u64 64),Z2435,Z2435⟩,Z3505⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3799,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z992,Z4919,Z992,Z992⟩,⟨(R u39 Z1783 39),Z6372,(R u39 Z1783 39),(R u39 Z1783 39)⟩,⟨(R u49 Z2682 49),(R Z7451 u80 80),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z255,(R (R Z4028 u8 8) u72 72),Z255,Z255⟩,⟨(R u93 Z1286 93),Z5155,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1969,Z6616,Z1969,Z1969⟩,⟨(R u106 Z2978 106),Z7721,(R u106 Z2978 106),(R u106 Z2978 106)⟩⟩,⟨⟨(R u106 Z505 106),Z4347,(R u106 Z505 106),(R u106 Z505 106)⟩,⟨Z1414,Z5719,Z1414,Z1414⟩,⟨(R u108 (R u106 Z2272 106) 108),(R Z6817 u64 64),(R u108 (R u106 Z2272 106) 108),(R u108 (R u106 Z2272 106) 108)⟩,Z3326⟩,⟨⟨Z671,(R (R Z4782 u8 8) u72 72),Z671,Z671⟩,⟨(R u93 Z1527 93),Z6152,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2506 113),(R Z7080 u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3564⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3874,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u93 Z1088 93),Z4955,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1830,Z6420,Z1830,Z1830⟩,⟨(R u120 Z2771 120),(R Z7477 u80 80),(R u120 Z2771 120),(R u120 Z2771 120)⟩⟩,⟨⟨Z300,Z4075,Z300,Z300⟩,⟨Z1341,Z5238,Z1341,Z1341⟩,⟨(R u39 Z2031 39),Z6684,(R u39 Z2031 39),(R u39 Z2031 39)⟩,⟨(R u63 Z3012 63),Z7757,(R u63 Z3012 63),(R u63 Z3012 63)⟩⟩,⟨⟨Z544,Z4532,Z544,Z544⟩,⟨Z1430,Z5976,Z1430,Z1430⟩,⟨(R u109 Z2316 109),Z6851,(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3372⟩,⟨⟨(R Z771 u80 80),(R (R Z4804 u8 8) u72 72),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u63 (R u29 Z1566 29) 63),Z6224,(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨Z2522,Z7207,Z2522,Z2522⟩,Z3632⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z3978 u8 8) u72 72),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u88 Z1133 88),Z5010,(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨Z1856,Z6512,Z1856,Z1856⟩,⟨(R (R Z2839 u103 103) u127 127),Z7519,(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨(R u1 Z420 1),Z4147,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1359,(R Z5354 u84 84),Z1359,Z1359⟩,⟨(R u108 (R u106 Z2164 106) 108),(R Z6730 u64 64),(R u108 (R u106 Z2164 106) 108),(R u108 (R u106 Z2164 106) 108)⟩,⟨(R (R u60 (R Z3078 u44 44) 60) u64 64),Z7804,(R (R u60 (R Z3078 u44 44) 60) u64 64),(R (R u60 (R Z3078 u44 44) 60) u64 64)⟩⟩,⟨⟨Z564,(R (R Z4736 u8 8) u72 72),Z564,Z564⟩,⟨(R u29 Z1473 29),Z6020,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2337 45),Z6897,(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3454⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4832 u8 8) u72 72),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R (R Z1632 u24 24) u64 64),Z6286,(R (R Z1632 u24 24) u64 64),(R (R Z1632 u24 24) u64 64)⟩,⟨(R u113 Z2555 113),(R Z7331 u64 64),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3679⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3760,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z959,(R (R Z4874 u8 8) u72 72),Z959,Z959⟩,⟨(R Z1734 u42 42),(R Z6340 u80 80),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u113 Z2613 113),(R Z7421 u80 80),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R (R Z193 u72 72) u84 84),(R (R Z4006 u8 8) u72 72),(R (R Z193 u72 72) u84 84),(R (R Z193 u72 72) u84 84)⟩,⟨(R u88 Z1184 88),Z5104,(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨Z1948,Z6580,Z1948,Z1948⟩,⟨(R u49 Z2901 49),(R Z7622 u64 64),(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩,⟨⟨Z491,Z4246,Z491,Z491⟩,⟨Z1395,Z5553,Z1395,Z1395⟩,⟨(R u108 Z2219 108),(R (R Z6792 u64 64) u80 80),(R u108 Z2219 108),(R u108 Z2219 108)⟩,(R u63 (R (R Z3237 u47 47) u61 61) 63)⟩,⟨⟨(R u108 Z606 108),(R (R Z4763 u8 8) u72 72),(R u108 Z606 108),(R u108 Z606 108)⟩,⟨(R u93 Z1499 93),(R Z6112 u80 80),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R (R (R Z2458 u44 44) u47 47) u64 64),(R Z7015 u64 64),(R (R (R Z2458 u44 44) u47 47) u64 64),(R (R (R Z2458 u44 44) u47 47) u64 64)⟩,Z3528⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3816,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z999,Z4925,Z999,Z999⟩,⟨(R Z1812 u103 103),Z6386,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2714 113),(R Z7456 u80 80),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R Z273 u8 8),(R (R Z4032 u8 8) u72 72),(R Z273 u8 8),(R Z273 u8 8)⟩,⟨Z1307,(R Z5196 u84 84),Z1307,Z1307⟩,⟨Z1973,Z6654,Z1973,Z1973⟩,⟨Z2990,(R Z7731 u64 64),Z2990,Z2990⟩⟩,⟨⟨Z517,Z4427,Z517,Z517⟩,⟨Z1418,Z5805,Z1418,Z1418⟩,⟨(R u108 (R u106 Z2279 106) 108),Z6833,(R u108 (R u106 Z2279 106) 108),(R u108 (R u106 Z2279 106) 108)⟩,Z3333⟩,⟨⟨Z696,(R (R (R Z4787 u8 8) u72 72) u84 84),Z696,Z696⟩,⟨(R u93 Z1532 93),Z6164,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u113 Z2510 113),Z7132,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3575⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3878,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1114,Z4968,Z1114,Z1114⟩,⟨(R Z1842 u44 44),Z6432,(R Z1842 u44 44),(R Z1842 u44 44)⟩,⟨(R u120 Z2776 120),(R Z7484 u80 80),(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨(R Z321 u8 8),Z4087,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1346,Z5263,Z1346,Z1346⟩,⟨(R u120 Z2068 120),(R Z6698 u64 64),(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R (R Z3047 u124 124) u127 127),Z7770,(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨Z550,Z4567,Z550,Z550⟩,⟨Z1440,Z5988,Z1440,Z1440⟩,⟨(R u109 Z2320 109),Z6858,(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3378⟩,⟨⟨Z776,(R (R Z4813 u8 8) u72 72),Z776,Z776⟩,⟨(R u93 Z1580 93),(R Z6236 u80 80),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2526 49),Z7267,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3639⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z3983 u8 8) u72 72),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1138,Z5027,Z1138,Z1138⟩,⟨(R u108 Z1861 108),Z6520,(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨(R u120 (R u88 Z2873 88) 120),Z7541,(R u120 (R u88 Z2873 88) 120),(R u120 (R u88 Z2873 88) 120)⟩⟩,⟨⟨(R u65 Z447 65),Z4167,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1369,(R Z5376 u84 84),Z1369,Z1369⟩,⟨(R u108 (R u106 Z2173 106) 108),Z6756,(R u108 (R u106 Z2173 106) 108),(R u108 (R u106 Z2173 106) 108)⟩,⟨Z3158,(R Z7811 u64 64),Z3158,Z3158⟩⟩,⟨⟨Z568,(R (R Z4740 u8 8) u72 72),Z568,Z568⟩,⟨(R (R u29 Z1483 29) u61 61),Z6032,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u109 Z2357 109),(R Z6937 u80 80),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3462⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z4839 u8 8) u72 72),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1645,(R Z6298 u80 80),Z1645,Z1645⟩,⟨Z2575,Z7373,Z2575,Z2575⟩,Z3688⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3718,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z896,(R (R Z4849 u8 8) u72 72),Z896,Z896⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z6312 u80 80),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2586 49),(R Z7400 u80 80),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R Z162 u8 8),(R (R Z3990 u8 8) u72 72),(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1161,Z5060,Z1161,Z1161⟩,⟨(R u45 (R u39 Z1873 39) 45),Z6540,(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨(R u120 Z2878 120),Z7552,(R u120 Z2878 120),(R u120 Z2878 120)⟩⟩,⟨⟨Z470,Z4202,Z470,Z470⟩,⟨Z1382,(R Z5403 u84 84),Z1382,Z1382⟩,⟨(R u108 (R u106 Z2178 106) 108),Z6777,(R u108 (R u106 Z2178 106) 108),(R u108 (R u106 Z2178 106) 108)⟩,⟨Z3197,(R Z7836 u64 64),Z3197,Z3197⟩⟩,⟨⟨Z579,(R (R Z4749 u8 8) u72 72),Z579,Z579⟩,⟨(R u93 Z1488 93),Z6052,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 (R u106 Z2362 106) 109),Z6948,(R u109 (R u106 Z2362 106) 109),(R u109 (R u106 Z2362 106) 109)⟩,Z3491⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3767,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z982,Z4907,Z982,Z982⟩,⟨Z1750,Z6350,Z1750,Z1750⟩,⟨Z2626,(R Z7438 u80 80),Z2626,Z2626⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z4012 u8 8) u72 72),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u120 (R u88 Z1236 88) 120),Z5129,(R u120 (R u88 Z1236 88) 120),(R u120 (R u88 Z1236 88) 120)⟩,⟨Z1956,Z6596,Z1956,Z1956⟩,⟨Z2942,(R Z7696 u64 64),Z2942,Z2942⟩⟩,⟨⟨(R u106 Z498 106),(R Z4274 u84 84),(R u106 Z498 106),(R u106 Z498 106)⟩,⟨Z1407,Z5653,Z1407,Z1407⟩,⟨(R u108 Z2224 108),Z6801,(R u108 Z2224 108),(R u108 Z2224 108)⟩,(R (R Z3313 u124 124) u127 127)⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z4771 u8 8) u72 72),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1504 29),Z6128,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u108 Z2472 108),Z7060,(R u108 Z2472 108),(R u108 Z2472 108)⟩,Z3536⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3859,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1011 u24 24),(R Z4937 u84 84),(R Z1011 u24 24),(R Z1011 u24 24)⟩,⟨Z1818,(R Z6400 u64 64),Z1818,Z1818⟩,⟨Z2752,(R Z7462 u80 80),Z2752,Z2752⟩⟩,⟨⟨Z292,Z4052,Z292,Z292⟩,⟨Z1327,Z5208,Z1327,Z1327⟩,⟨(R u39 Z1984 39),Z6668,(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨(R u63 (R u60 Z3000 60) 63),Z7739,(R u63 (R u60 Z3000 60) 63),(R u63 (R u60 Z3000 60) 63)⟩⟩,⟨⟨Z528,Z4464,Z528,Z528⟩,⟨(R u60 Z1423 60),Z5962,(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R u45 Z2298 45),Z6840,(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3351⟩,⟨⟨(R Z721 u80 80),(R (R (R Z4794 u8 8) u72 72) u84 84),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨Z1553,Z6192,Z1553,Z1553⟩,⟨(R u113 Z2515 113),Z7159,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3614⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3883,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1120,Z4989,Z1120,Z1120⟩,⟨(R u108 Z1849 108),Z6494,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R u63 (R u39 Z2801 39) 63),Z7490,(R u63 (R u39 Z2801 39) 63),(R u63 (R u39 Z2801 39) 63)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z4103,(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1351,(R Z5317 u84 84),Z1351,Z1351⟩,⟨(R u45 Z2095 45),(R Z6712 u64 64),(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨(R u60 Z3054 60),Z7785,(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨Z557,Z4604,Z557,Z557⟩,⟨(R Z1462 u124 124),Z6000,(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u109 Z2325 109),Z6872,(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3424⟩,⟨⟨Z784,(R (R Z4820 u8 8) u72 72),Z784,Z784⟩,⟨(R u93 Z1593 93),Z6260,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2531 49),(R Z7291 u64 64),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3649⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3733,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z931 u84 84),(R (R Z4857 u8 8) u72 72),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6320 u80 80),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2590 49),(R Z7409 u80 80),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R Z166 u8 8),(R (R Z3996 u8 8) u72 72),(R Z166 u8 8),(R Z166 u8 8)⟩,⟨(R Z1170 u24 24),Z5071,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨(R Z1920 u103 103),Z6556,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u120 (R u88 Z2882 88) 120),(R Z7566 u64 64),(R u120 (R u88 Z2882 88) 120),(R u120 (R u88 Z2882 88) 120)⟩⟩,⟨⟨Z480,Z4212,Z480,Z480⟩,⟨Z1388,Z5443,Z1388,Z1388⟩,⟨Z2205,(R Z6783 u80 80),Z2205,Z2205⟩,⟨Z3208,Z7846,Z3208,Z3208⟩⟩,⟨⟨Z593,(R (R Z4754 u8 8) u72 72),Z593,Z593⟩,⟨(R u93 Z1492 93),Z6080,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2409 109),Z6963,(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3498⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3774,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z986 u84 84),Z4912,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1765,Z6366,Z1765,Z1765⟩,⟨(R u120 Z2660 120),(R Z7445 u80 80),(R u120 Z2660 120),(R u120 Z2660 120)⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z4025 u8 8) u72 72),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u29 Z1255 29),Z5142,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1962,Z6608,Z1962,Z1962⟩,⟨(R u60 Z2957 60),Z7706,(R u60 Z2957 60),(R u60 Z2957 60)⟩⟩,⟨⟨Z502,(R Z4291 u84 84),Z502,Z502⟩,⟨Z1411,Z5666,Z1411,Z1411⟩,⟨Z2241,Z6812,Z2241,Z2241⟩,Z3320⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z4775 u8 8) u72 72),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1508 29),Z6146,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u49 Z2498 49),(R Z7074 u80 80),(R u49 Z2498 49),(R u49 Z2498 49)⟩,Z3543⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3866,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u93 Z1070 93),Z4952,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1824,Z6414,Z1824,Z1824⟩,⟨(R u120 Z2762 120),(R (R Z7467 u64 64) u80 80),(R u120 Z2762 120),(R u120 Z2762 120)⟩⟩,⟨⟨(R Z296 u72 72),Z4065,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1333,Z5226,Z1333,Z1333⟩,⟨(R (R u39 Z1999 39) u47 47),Z6678,(R (R u39 Z1999 39) u47 47),(R (R u39 Z1999 39) u47 47)⟩,⟨(R u63 (R u60 Z3006 60) 63),Z7746,(R u63 (R u60 Z3006 60) 63),(R u63 (R u60 Z3006 60) 63)⟩⟩,⟨⟨Z536,Z4508,Z536,Z536⟩,⟨Z1427,(R Z5970 u80 80),Z1427,Z1427⟩,⟨(R (R (R u45 Z2312 45) u47 47) u61 61),(R Z6847 u64 64),(R (R (R u45 Z2312 45) u47 47) u61 61),(R (R (R u45 Z2312 45) u47 47) u61 61)⟩,Z3357⟩,⟨⟨(R Z747 u47 47),(R (R Z4801 u8 8) u72 72),(R Z747 u47 47),(R Z747 u47 47)⟩,⟨(R u63 (R u29 Z1557 29) 63),Z6212,(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R u113 Z2519 113),(R Z7196 u80 80),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3618⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3938,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u88 Z1125 88),Z5003,(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨(R u108 Z1853 108),Z6502,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R u63 (R u39 Z2807 39) 63),(R Z7500 u64 64),(R u63 (R u39 Z2807 39) 63),(R u63 (R u39 Z2807 39) 63)⟩⟩,⟨⟨Z406,Z4123,Z406,Z406⟩,⟨Z1356,(R Z5342 u84 84),Z1356,Z1356⟩,⟨(R u109 (R u106 Z2116 106) 109),Z6722,(R u109 (R u106 Z2116 106) 109),(R u109 (R u106 Z2116 106) 109)⟩,⟨(R (R u60 (R Z3073 u44 44) 60) u64 64),Z7792,(R (R u60 (R Z3073 u44 44) 60) u64 64),(R (R u60 (R Z3073 u44 44) 60) u64 64)⟩⟩,⟨⟨Z561,(R (R Z4733 u8 8) u72 72),Z561,Z561⟩,⟨(R u29 Z1468 29),Z6012,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2331 45),Z6876,(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3439⟩,⟨⟨Z793,(R (R Z4827 u8 8) u72 72),Z793,Z793⟩,⟨(R Z1629 u64 64),Z6274,(R Z1629 u64 64),(R Z1629 u64 64)⟩,⟨(R u113 Z2552 113),(R Z7302 u80 80),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3672⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3756,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z936,(R (R Z4866 u8 8) u72 72),Z936,Z936⟩,⟨Z1712,(R Z6332 u80 80),Z1712,Z1712⟩,⟨(R u113 Z2604 113),(R Z7415 u80 80),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R (R Z190 u72 72) u84 84),(R (R Z4002 u8 8) u72 72),(R (R Z190 u72 72) u84 84),(R (R Z190 u72 72) u84 84)⟩,⟨(R u88 Z1179 88),Z5091,(R u88 Z1179 88),(R u88 Z1179 88)⟩,⟨Z1940,(R Z6568 u64 64),Z1940,Z1940⟩,⟨(R u120 (R u88 Z2886 88) 120),(R Z7587 u64 64),(R u120 (R u88 Z2886 88) 120),(R u120 (R u88 Z2886 88) 120)⟩⟩,⟨⟨Z486,Z4231,Z486,Z486⟩,⟨Z1392,Z5526,Z1392,Z1392⟩,⟨(R (R Z2212 u44 44) u47 47),(R Z6788 u80 80),(R (R Z2212 u44 44) u47 47),(R (R Z2212 u44 44) u47 47)⟩,(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩,⟨⟨(R u108 Z600 108),(R (R Z4758 u8 8) u72 72),(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R u93 Z1496 93),(R Z6100 u64 64),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨Z2450,(R Z7008 u64 64),Z2450,Z2450⟩,Z3506⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3800,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z993,Z4922,Z993,Z993⟩,⟨Z1789,Z6378,Z1789,Z1789⟩,⟨(R u49 Z2694 49),(R (R Z7452 u64 64) u80 80),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z256,(R (R Z4029 u8 8) u72 72),Z256,Z256⟩,⟨(R u93 Z1287 93),Z5159,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z1970,Z6620,Z1970,Z1970⟩,⟨Z2979,(R Z7722 u64 64),Z2979,Z2979⟩⟩,⟨⟨Z506,Z4377,Z506,Z506⟩,⟨Z1415,Z5723,Z1415,Z1415⟩,⟨(R u108 Z2273 108),Z6829,(R u108 Z2273 108),(R u108 Z2273 108)⟩,Z3327⟩,⟨⟨Z682,(R (R (R Z4784 u8 8) u72 72) u84 84),Z682,Z682⟩,⟨(R u93 Z1529 93),Z6154,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u113 Z2507 113),(R (R Z7081 u64 64) u80 80),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3566⟩⟩,⟨⟨⟨Z88,Z3875,Z88,Z88⟩,⟨Z1091,Z4960,Z1091,Z1091⟩,⟨Z1831,Z6426,Z1831,Z1831⟩,⟨(R u120 Z2772 120),(R (R Z7478 u64 64) u80 80),(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨(R u39 Z315 39),Z4079,(R u39 Z315 39),(R u39 Z315 39)⟩,⟨Z1342,Z5249,Z1342,Z1342⟩,⟨(R u39 Z2032 39),(R Z6688 u64 64),(R u39 Z2032 39),(R u39 Z2032 39)⟩,⟨(R u63 Z3018 63),(R Z7758 u64 64),(R u63 Z3018 63),(R u63 Z3018 63)⟩⟩,⟨⟨Z545,Z4535,Z545,Z545⟩,⟨(R u60 Z1431 60),Z5978,(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨(R u109 Z2317 109),Z6854,(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3373⟩,⟨⟨(R Z772 u80 80),(R (R Z4807 u8 8) u72 72),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u29 Z1567 29),Z6228,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2523 49),Z7238,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3633⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z3979 u8 8) u72 72),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u88 Z1134 88),Z5015,(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨Z1857,Z6514,Z1857,Z1857⟩,⟨(R u120 Z2867 120),Z7523,(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨(R u65 Z434 65),Z4152,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1360,(R Z5357 u84 84),Z1360,Z1360⟩,⟨(R u108 (R u106 Z2165 106) 108),Z6732,(R u108 (R u106 Z2165 106) 108),(R u108 (R u106 Z2165 106) 108)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z7807 u64 64),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z565,(R (R Z4737 u8 8) u72 72),Z565,Z565⟩,⟨(R u29 Z1474 29),Z6024,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2338 45),Z6899,(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3456⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z4833 u8 8) u72 72),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u88 Z1637 88),(R Z6292 u64 64),(R u88 Z1637 88),(R u88 Z1637 88)⟩,⟨(R u113 Z2556 113),Z7351,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3680⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3762,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z960,(R (R Z4889 u8 8) u72 72),Z960,Z960⟩,⟨Z1735,(R Z6342 u80 80),Z1735,Z1735⟩,⟨(R u113 Z2614 113),(R (R Z7422 u64 64) u80 80),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z194,(R (R Z4007 u8 8) u72 72),Z194,Z194⟩,⟨Z1186,Z5106,Z1186,Z1186⟩,⟨Z1949,Z6582,Z1949,Z1949⟩,⟨(R u49 Z2902 49),Z7625,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u106 Z492 106),Z4247,(R u106 Z492 106),(R u106 Z492 106)⟩,⟨Z1396,Z5557,Z1396,Z1396⟩,⟨(R u108 Z2220 108),Z6793,(R u108 Z2220 108),(R u108 Z2220 108)⟩,(R u120 Z3304 120)⟩,⟨⟨(R u108 Z607 108),(R (R Z4766 u8 8) u72 72),(R u108 Z607 108),(R u108 Z607 108)⟩,⟨Z1500,Z6114,Z1500,Z1500⟩,⟨(R (R Z2459 u47 47) u64 64),Z7022,(R (R Z2459 u47 47) u64 64),(R (R Z2459 u47 47) u64 64)⟩,Z3530⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3823,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1003,Z4926,Z1003,Z1003⟩,⟨(R Z1813 u103 103),Z6388,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2720 113),(R Z7457 u80 80),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z281,(R (R Z4041 u8 8) u72 72),Z281,Z281⟩,⟨Z1316,(R Z5197 u84 84),Z1316,Z1316⟩,⟨Z1974,Z6656,Z1974,Z1974⟩,⟨(R u106 Z2991 106),(R Z7732 u64 64),(R u106 Z2991 106),(R u106 Z2991 106)⟩⟩,⟨⟨Z518,Z4432,Z518,Z518⟩,⟨Z1419,Z5874,Z1419,Z1419⟩,⟨(R u108 (R u106 Z2281 106) 108),Z6834,(R u108 (R u106 Z2281 106) 108),(R u108 (R u106 Z2281 106) 108)⟩,Z3335⟩,⟨⟨Z714,(R (R (R Z4788 u8 8) u72 72) u84 84),Z714,Z714⟩,⟨(R u93 Z1533 93),(R Z6168 u64 64),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2511 113),Z7133,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3589⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3879,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1116 u24 24),Z4970,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1845,Z6436,Z1845,Z1845⟩,⟨Z2777,(R (R Z7485 u64 64) u80 80),Z2777,Z2777⟩⟩,⟨⟨Z340,Z4088,Z340,Z340⟩,⟨Z1347,Z5266,Z1347,Z1347⟩,⟨(R u120 Z2070 120),(R Z6700 u64 64),(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨(R (R Z3048 u124 124) u127 127),Z7771,(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩,⟨⟨Z551,Z4568,Z551,Z551⟩,⟨Z1442,Z5992,Z1442,Z1442⟩,⟨(R u109 Z2321 109),Z6861,(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3382⟩,⟨⟨Z778,(R (R Z4814 u8 8) u72 72),Z778,Z778⟩,⟨(R u93 Z1581 93),Z6242,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2527 49),Z7278,(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3641⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z3984 u8 8) u72 72),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1140,Z5045,Z1140,Z1140⟩,⟨(R u108 Z1862 108),Z6524,(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨(R u120 Z2874 120),Z7542,(R u120 Z2874 120),(R u120 Z2874 120)⟩⟩,⟨⟨Z455,Z4168,Z455,Z455⟩,⟨Z1370,(R Z5377 u84 84),Z1370,Z1370⟩,⟨(R u108 (R u106 Z2174 106) 108),Z6759,(R u108 (R u106 Z2174 106) 108),(R u108 (R u106 Z2174 106) 108)⟩,⟨(R (R Z3181 u61 61) u64 64),(R Z7814 u64 64),(R (R Z3181 u61 61) u64 64),(R (R Z3181 u61 61) u64 64)⟩⟩,⟨⟨Z570,(R (R Z4741 u8 8) u72 72),Z570,Z570⟩,⟨(R u93 Z1484 93),Z6036,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2358 109),(R Z6938 u80 80),(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3465⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4840 u8 8) u72 72),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u88 Z1647 88),(R Z6300 u80 80),(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R u49 Z2576 49),Z7383,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3703⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3719,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z906,(R (R Z4850 u8 8) u72 72),Z906,Z906⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z6314 u80 80),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2587 49),(R Z7403 u80 80),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R Z163 u8 8),(R (R Z3992 u8 8) u72 72),(R Z163 u8 8),(R Z163 u8 8)⟩,⟨Z1165,Z5062,Z1165,Z1165⟩,⟨(R u109 Z1905 109),Z6548,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u120 (R u88 Z2879 88) 120),(R Z7556 u64 64),(R u120 (R u88 Z2879 88) 120),(R u120 (R u88 Z2879 88) 120)⟩⟩,⟨⟨Z471,Z4203,Z471,Z471⟩,⟨Z1383,Z5420,Z1383,Z1383⟩,⟨(R u106 Z2182 106),(R Z6779 u80 80),(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨Z3205,(R Z7841 u64 64),Z3205,Z3205⟩⟩,⟨⟨Z582,(R (R Z4751 u8 8) u72 72),Z582,Z582⟩,⟨(R u93 Z1489 93),Z6060,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2363 109),Z6951,(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3493⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3769,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z983 u84 84),Z4908,(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1751,Z6352,Z1751,Z1751⟩,⟨Z2628,(R Z7442 u80 80),Z2628,Z2628⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z4014 u8 8) u72 72),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u120 (R u88 Z1242 88) 120),Z5136,(R u120 (R u88 Z1242 88) 120),(R u120 (R u88 Z1242 88) 120)⟩,⟨Z1957,(R Z6598 u64 64),Z1957,Z1957⟩,⟨Z2946,Z7697,Z2946,Z2946⟩⟩,⟨⟨Z499,(R Z4276 u84 84),Z499,Z499⟩,⟨Z1408,Z5654,Z1408,Z1408⟩,⟨(R u108 Z2225 108),Z6802,(R u108 Z2225 108),(R u108 Z2225 108)⟩,Z3317⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z4772 u8 8) u72 72),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1505 29),Z6132,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u108 Z2473 108),Z7064,(R u108 Z2473 108),(R u108 Z2473 108)⟩,Z3538⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3860,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1042,(R Z4939 u84 84),Z1042,Z1042⟩,⟨Z1819,Z6406,Z1819,Z1819⟩,⟨Z2754,(R Z7464 u80 80),Z2754,Z2754⟩⟩,⟨⟨Z293,Z4054,Z293,Z293⟩,⟨Z1328,Z5210,Z1328,Z1328⟩,⟨(R u39 Z1987 39),(R Z6672 u64 64),(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨(R u60 Z3002 60),(R Z7740 u64 64),(R u60 Z3002 60),(R u60 Z3002 60)⟩⟩,⟨⟨Z531,Z4471,Z531,Z531⟩,⟨Z1424,Z5964,Z1424,Z1424⟩,⟨(R u45 Z2299 45),Z6842,(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3352⟩,⟨⟨Z722,(R (R (R Z4797 u8 8) u72 72) u84 84),Z722,Z722⟩,⟨(R u29 Z1554 29),Z6196,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2516 113),Z7165,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3615⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3884,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R Z1121 u24 24),Z4991,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1850,Z6496,Z1850,Z1850⟩,⟨(R u63 Z2802 63),Z7493,(R u63 Z2802 63),(R u63 Z2802 63)⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z4104,(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨Z1353,(R Z5330 u84 84),Z1353,Z1353⟩,⟨(R Z2107 u42 42),Z6714,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u60 Z3056 60),(R Z7786 u64 64),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨Z558,Z4676,Z558,Z558⟩,⟨(R (R Z1463 u84 84) u124 124),Z6006,(R (R Z1463 u84 84) u124 124),(R (R Z1463 u84 84) u124 124)⟩,⟨(R u109 Z2326 109),(R Z6873 u64 64),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3427⟩,⟨⟨Z787,(R (R Z4821 u8 8) u72 72),Z787,Z787⟩,⟨Z1606,Z6264,Z1606,Z1606⟩,⟨(R u49 Z2532 49),(R Z7298 u80 80),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3651⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3735,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z932 u84 84),(R (R Z4859 u8 8) u72 72),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6326 u80 80),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2591 49),(R (R Z7410 u64 64) u80 80),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R Z167 u8 8),(R (R Z3998 u8 8) u72 72),(R Z167 u8 8),(R Z167 u8 8)⟩,⟨(R Z1172 u24 24),(R Z5075 u84 84),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1924,Z6560,Z1924,Z1924⟩,⟨(R u120 Z2883 120),Z7582,(R u120 Z2883 120),(R u120 Z2883 120)⟩⟩,⟨⟨(R Z482 u42 42),Z4216,(R Z482 u42 42),(R Z482 u42 42)⟩,⟨Z1389,Z5464,Z1389,Z1389⟩,⟨Z2209,(R Z6784 u80 80),Z2209,Z2209⟩,⟨Z3209,(R Z7848 u64 64),Z3209,Z3209⟩⟩,⟨⟨Z594,(R (R Z4755 u8 8) u72 72),Z594,Z594⟩,⟨(R u93 Z1493 93),Z6082,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2412 109),(R Z6970 u64 64),(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3500⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3793,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z988,Z4915,Z988,Z988⟩,⟨(R u39 Z1770 39),Z6368,(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u120 Z2666 120),(R Z7447 u80 80),(R u120 Z2666 120),(R u120 Z2666 120)⟩⟩,⟨⟨Z244,(R (R Z4026 u8 8) u72 72),Z244,Z244⟩,⟨Z1278,Z5143,Z1278,Z1278⟩,⟨Z1963,Z6610,Z1963,Z1963⟩,⟨(R u60 Z2959 60),(R Z7711 u64 64),(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨(R u106 Z503 106),(R Z4308 u84 84),(R u106 Z503 106),(R u106 Z503 106)⟩,⟨Z1412,Z5674,Z1412,Z1412⟩,⟨(R u108 (R u106 Z2269 106) 108),Z6813,(R u108 (R u106 Z2269 106) 108),(R u108 (R u106 Z2269 106) 108)⟩,Z3323⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z4778 u8 8) u72 72),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1509 29),Z6148,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u49 Z2500 49),(R Z7076 u80 80),(R u49 Z2500 49),(R u49 Z2500 49)⟩,Z3559⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3868,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u93 Z1082 93),Z4953,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1825,Z6416,Z1825,Z1825⟩,⟨(R u120 Z2763 120),(R Z7474 u80 80),(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨(R Z297 u72 72),Z4073,(R Z297 u72 72),(R Z297 u72 72)⟩,⟨Z1335,Z5233,Z1335,Z1335⟩,⟨(R (R u39 Z2001 39) u47 47),Z6680,(R (R u39 Z2001 39) u47 47),(R (R u39 Z2001 39) u47 47)⟩,⟨(R u60 Z3007 60),(R Z7747 u64 64),(R u60 Z3007 60),(R u60 Z3007 60)⟩⟩,⟨⟨Z539,Z4519,Z539,Z539⟩,⟨(R u60 Z1428 60),(R Z5972 u80 80),(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R u109 Z2313 109),Z6848,(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3359⟩,⟨⟨(R Z748 u47 47),(R (R Z4802 u8 8) u72 72),(R Z748 u47 47),(R Z748 u47 47)⟩,⟨(R u29 Z1564 29),Z6214,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2520 113),(R Z7197 u80 80),(R u113 Z2520 113),(R u113 Z2520 113)⟩,Z3619⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z3975 u8 8) u72 72),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1131,Z5006,Z1131,Z1131⟩,⟨Z1854,Z6504,Z1854,Z1854⟩,⟨(R u120 Z2817 120),Z7514,(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨(R u1 Z408 1),Z4124,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1357,(R Z5352 u84 84),Z1357,Z1357⟩,⟨(R u109 Z2121 109),Z6723,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R (R u60 (R Z3075 u44 44) 60) u64 64),(R Z7796 u64 64),(R (R u60 (R Z3075 u44 44) 60) u64 64),(R (R u60 (R Z3075 u44 44) 60) u64 64)⟩⟩,⟨⟨Z562,(R (R Z4734 u8 8) u72 72),Z562,Z562⟩,⟨(R u29 Z1469 29),Z6014,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u45 Z2332 45),(R Z6877 u64 64),(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3451⟩,⟨⟨Z796,(R (R Z4828 u8 8) u72 72),Z796,Z796⟩,⟨(R (R Z1630 u24 24) u64 64),Z6278,(R (R Z1630 u24 24) u64 64),(R (R Z1630 u24 24) u64 64)⟩,⟨(R u113 Z2553 113),(R Z7305 u80 80),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3675⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3758,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z941,(R (R Z4870 u8 8) u72 72),Z941,Z941⟩,⟨Z1731,(R Z6334 u80 80),Z1731,Z1731⟩,⟨(R u113 Z2605 113),(R Z7417 u80 80),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R Z191 u84 84),(R (R Z4004 u8 8) u72 72),(R Z191 u84 84),(R Z191 u84 84)⟩,⟨(R u88 Z1180 88),Z5093,(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨Z1943,Z6572,Z1943,Z1943⟩,⟨(R u120 Z2887 120),(R Z7611 u64 64),(R u120 Z2887 120),(R u120 Z2887 120)⟩⟩,⟨⟨Z488,Z4232,Z488,Z488⟩,⟨Z1393,Z5533,Z1393,Z1393⟩,⟨(R (R Z2214 u44 44) u47 47),(R Z6790 u80 80),(R (R Z2214 u44 44) u47 47),(R (R Z2214 u44 44) u47 47)⟩,(R (R u63 (R (R Z3234 u47 47) u61 61) 63) u64 64)⟩,⟨⟨(R u108 Z601 108),(R (R Z4759 u8 8) u72 72),(R u108 Z601 108),(R u108 Z601 108)⟩,⟨(R u93 Z1497 93),Z6106,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R (R (R Z2456 u44 44) u47 47) u64 64),Z7010,(R (R (R Z2456 u44 44) u47 47) u64 64),(R (R (R Z2456 u44 44) u47 47) u64 64)⟩,Z3512⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3810,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z997,Z4923,Z997,Z997⟩,⟨Z1799,Z6380,Z1799,Z1799⟩,⟨(R u113 Z2708 113),(R Z7453 u80 80),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z267,(R (R Z4030 u8 8) u72 72),Z267,Z267⟩,⟨(R u93 Z1292 93),Z5163,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z1971,Z6624,Z1971,Z1971⟩,⟨(R u106 Z2982 106),Z7725,(R u106 Z2982 106),(R u106 Z2982 106)⟩⟩,⟨⟨Z512,Z4399,Z512,Z512⟩,⟨Z1416,Z5759,Z1416,Z1416⟩,⟨(R u108 Z2275 108),Z6830,(R u108 Z2275 108),(R u108 Z2275 108)⟩,Z3328⟩,⟨⟨Z694,(R (R (R Z4785 u8 8) u72 72) u84 84),Z694,Z694⟩,⟨(R u93 Z1530 93),Z6156,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u113 Z2508 113),Z7087,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3568⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3876,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1095,Z4964,Z1095,Z1095⟩,⟨Z1834,Z6428,Z1834,Z1834⟩,⟨(R u120 Z2774 120),(R Z7481 u80 80),(R u120 Z2774 120),(R u120 Z2774 120)⟩⟩,⟨⟨(R u39 Z316 39),Z4080,(R u39 Z316 39),(R u39 Z316 39)⟩,⟨Z1344,Z5256,Z1344,Z1344⟩,⟨(R u39 Z2035 39),Z6692,(R u39 Z2035 39),(R u39 Z2035 39)⟩,⟨Z3045,Z7761,Z3045,Z3045⟩⟩,⟨⟨Z546,Z4553,Z546,Z546⟩,⟨(R u60 Z1432 60),Z5980,(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u109 Z2318 109),(R Z6855 u64 64),(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3375⟩,⟨⟨(R Z773 u80 80),(R (R Z4808 u8 8) u72 72),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u63 (R u29 Z1568 29) 63),(R Z6230 u64 64),(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u49 Z2524 49),(R Z7247 u64 64),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3635⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z3980 u8 8) u72 72),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u88 Z1135 88),Z5019,(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨(R u108 Z1858 108),Z6516,(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨(R u120 (R u88 Z2870 88) 120),Z7531,(R u120 (R u88 Z2870 88) 120),(R u120 (R u88 Z2870 88) 120)⟩⟩,⟨⟨(R u65 Z440 65),Z4155,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1362,(R Z5363 u84 84),Z1362,Z1362⟩,⟨(R u108 (R u106 Z2166 106) 108),Z6739,(R u108 (R u106 Z2166 106) 108),(R u108 (R u106 Z2166 106) 108)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7809,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z566,(R (R Z4738 u8 8) u72 72),Z566,Z566⟩,⟨(R u29 Z1475 29),(R Z6026 u64 64),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u45 Z2339 45),Z6901,(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3458⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z4836 u8 8) u72 72),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u88 Z1641 88),(R Z6294 u80 80),(R u88 Z1641 88),(R u88 Z1641 88)⟩,⟨(R u113 Z2557 113),Z7357,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3682⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3763,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z962,(R (R Z4892 u8 8) u72 72),Z962,Z962⟩,⟨(R Z1736 u42 42),(R Z6344 u80 80),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u113 Z2615 113),(R Z7434 u80 80),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u1 Z195 1),(R (R Z4008 u8 8) u72 72),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1200,Z5109,Z1200,Z1200⟩,⟨Z1951,Z6584,Z1951,Z1951⟩,⟨(R u49 Z2908 49),Z7628,(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨(R u106 Z495 106),Z4248,(R u106 Z495 106),(R u106 Z495 106)⟩,⟨Z1400,Z5599,Z1400,Z1400⟩,⟨(R u108 Z2221 108),Z6795,(R u108 Z2221 108),(R u108 Z2221 108)⟩,(R u120 Z3305 120)⟩,⟨⟨(R u108 Z611 108),(R (R (R Z4768 u8 8) u72 72) u84 84),(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R u29 Z1501 29),Z6118,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R (R (R Z2460 u44 44) u47 47) u64 64),Z7029,(R (R (R Z2460 u44 44) u47 47) u64 64),(R (R (R Z2460 u44 44) u47 47) u64 64)⟩,Z3531⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3830,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1004,Z4928,Z1004,Z1004⟩,⟨(R Z1814 u103 103),Z6392,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2731,(R Z7458 u80 80),Z2731,Z2731⟩⟩,⟨⟨Z282,(R (R Z4042 u8 8) u72 72),Z282,Z282⟩,⟨Z1321,(R Z5198 u84 84),Z1321,Z1321⟩,⟨Z1975,Z6658,Z1975,Z1975⟩,⟨(R u106 Z2992 106),Z7733,(R u106 Z2992 106),(R u106 Z2992 106)⟩⟩,⟨⟨Z519,Z4446,Z519,Z519⟩,⟨(R u60 Z1420 60),Z5956,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u108 (R u106 Z2283 106) 108),Z6837,(R u108 (R u106 Z2283 106) 108),(R u108 (R u106 Z2283 106) 108)⟩,Z3337⟩,⟨⟨(R Z718 u80 80),(R (R (R Z4789 u8 8) u72 72) u84 84),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u93 Z1534 93),Z6170,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u113 Z2512 113),Z7148,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3591⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3880,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R Z1117 u24 24),Z4977,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨(R u108 Z1846 108),Z6440,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨Z2780,(R Z7486 u80 80),Z2780,Z2780⟩⟩,⟨⟨Z343,Z4098,Z343,Z343⟩,⟨Z1348,Z5275,Z1348,Z1348⟩,⟨(R u120 Z2073 120),Z6704,(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R Z3049 u124 124),Z7774,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨Z554,Z4572,Z554,Z554⟩,⟨Z1445,Z5994,Z1445,Z1445⟩,⟨(R u109 Z2322 109),(R Z6862 u64 64),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3417⟩,⟨⟨Z780,(R (R Z4815 u8 8) u72 72),Z780,Z780⟩,⟨(R u93 Z1582 93),Z6252,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2528 49),Z7281,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3642⟩⟩,⟨⟨⟨Z141,(R (R (R Z3986 u8 8) u72 72) u84 84),Z141,Z141⟩,⟨Z1146,(R Z5057 u84 84),Z1146,Z1146⟩,⟨Z1863,Z6528,Z1863,Z1863⟩,⟨(R u120 (R u88 Z2875 88) 120),Z7543,(R u120 (R u88 Z2875 88) 120),(R u120 (R u88 Z2875 88) 120)⟩⟩,⟨⟨Z459,Z4172,Z459,Z459⟩,⟨Z1376,(R Z5380 u84 84),Z1376,Z1376⟩,⟨(R u108 (R u106 Z2175 106) 108),(R Z6764 u80 80),(R u108 (R u106 Z2175 106) 108),(R u108 (R u106 Z2175 106) 108)⟩,⟨(R (R Z3182 u61 61) u64 64),(R Z7817 u64 64),(R (R Z3182 u61 61) u64 64),(R (R Z3182 u61 61) u64 64)⟩⟩,⟨⟨Z573,(R (R Z4742 u8 8) u72 72),Z573,Z573⟩,⟨(R u93 Z1485 93),(R Z6042 u80 80),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2359 109),(R Z6940 u80 80),(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3467⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z4843 u8 8) u72 72),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u88 Z1650 88),(R Z6306 u80 80),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u49 Z2577 49),Z7390,(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3704⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29637 ok29637)
