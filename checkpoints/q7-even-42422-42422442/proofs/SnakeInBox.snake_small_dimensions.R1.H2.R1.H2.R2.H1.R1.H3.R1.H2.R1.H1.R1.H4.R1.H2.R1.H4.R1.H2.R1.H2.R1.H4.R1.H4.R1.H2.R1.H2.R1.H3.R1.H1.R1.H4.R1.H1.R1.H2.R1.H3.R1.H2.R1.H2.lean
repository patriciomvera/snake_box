import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H2_R1_H3_R1_H2_R1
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
private def s36024 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3424567) (lf 1062968268442927112) (lf 57349)) (node (lf 103915460010125) (lf 138551552344148) (lf 103915460010125) (lf 103915460010125)) (node (lf 42336231399437) (lf 7896125293534955274286) (lf 42336231399437) (lf 42336231399437)) (node (lf 7315742795) (lf 1130481581190922252) (lf 7315742795) (lf 7315742795))) (node (node (lf 13490266249) (lf 3309923) (lf 882806691967041556) (lf 13490266249)) (node (lf 9002857884217955877012) (lf 8264961087021922041886) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 7718232147) (lf 9371909858729212428340) (lf 7718232147) (lf 7718232147)) (node (lf 16443662515) (lf 891797948303196180) (lf 16443662515) (lf 16443662515))) (node (node (lf 5704687637) (lf 774711499381112872) (lf 8560226089090658467876) (lf 5704687637)) (node (lf 8389107757) (lf 7527091329569755938856) (lf 8389107757) (lf 8389107757)) (node (lf 1728715) (lf 1144019866924728384) (lf 1728715) (lf 1728715)) (node (lf 136905775554745) (lf 127553751547952) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 125905692598437) (lf 1135014320695902262) (lf 972891882009526342) (lf 125905692598437)) (node (lf 1630279) (lf 9298023798844391161900) (lf 1630279) (lf 1630279)) (node (lf 1892547) (lf 1135024762163740750) (lf 1892547) (lf 1892547)) (node (lf 3219847) (lf 1130538760359821392) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1089541) (lf 3293509) (lf 9076536751577721241612) (lf 1089541)) (node (lf 16040452267) (lf 1135043458626453624) (lf 16040452267) (lf 16040452267)) (node (lf 130305886871693) (lf 9298122879135705120814) (lf 130305886871693) (lf 130305886871693)) (node (lf 15906726093) (lf 1130517865075179532) (lf 15906726093) (lf 15906726093))) (node (node (lf 13758472331) (lf 3309935) (lf 9076861015148939018260) (lf 13758472331)) (node (lf 9076653869361651925142) (lf 918821190637289502) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 47834326425623) (lf 900819986669961270) (lf 47834326425623) (lf 47834326425623)) (node (lf 136905641205941) (lf 1130493676490096662) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 118208171532435) (lf 878297596391964716) (lf 127555697705008) (lf 118208171532435)) (node (lf 8523341871) (lf 7896125290236420390952) (lf 8523341871) (lf 8523341871)) (node (lf 1024093) (lf 918844280381472840) (lf 1024093) (lf 1024093)) (node (lf 136904835801273) (lf 16846094520) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 15503646889) (lf 1135014321366990912) (lf 1062977069904658536) (lf 15503646889)) (node (lf 1646665) (lf 94563637772332) (lf 1646665) (lf 1646665)) (node (lf 15906709733) (lf 1144050653250650196) (lf 15906709733) (lf 15906709733)) (node (lf 3326217) (lf 1071986464089030764) (lf 3326217) (lf 3326217)))) (node (node (node (lf 11074117765) (lf 3244369) (lf 6051207674188580175886) (lf 11074117765)) (node (lf 12282405043) (lf 7527046288075924013086) (lf 12282405043) (lf 12282405043)) (node (lf 44535523106831) (lf 7527136372163099492404) (lf 44535523106831) (lf 44535523106831)) (node (lf 69826438324271) (lf 738675560569667598) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 11745222795) (lf 3391869) (lf 1098997066401480726) (lf 11745222795)) (node (lf 499763) (lf 1134993975838146590) (lf 499763) (lf 499763)) (node (lf 118211661586583) (lf 1116992771199762486) (lf 118211661586583) (lf 118211661586583)) (node (lf 69826975260727) (lf 90170355744804) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 18790645768) (lf 1116999921515298860) (lf 891820490707484740) (lf 18790645768)) (node (lf 175926223028272) (lf 783720898397323308) (lf 175926223028272) (lf 175926223028272)) (node (lf 17114587351) (lf 9298167929425630068808) (lf 17114587351) (lf 17114587351)) (node (lf 16980549869) (lf 1044942876092203076) (lf 16980549869) (lf 16980549869))) (node (node (lf 11342749833) (lf 1144024269602144328) (lf 11342749833) (lf 11342749833)) (node (lf 110514274869385) (lf 9372062976718496792620) (lf 110514274869385) (lf 110514274869385)) (node (lf 7449927751) (lf 1130480481410842632) (lf 7449927751) (lf 7449927751)) (node (lf 3490077) (lf 972858892499451912) (lf 3490077) (lf 3490077)))) (node (node (node (lf 13355786375) (lf 3391835) (lf 7674728318260832927758) (lf 13355786375)) (node (lf 134702322573477) (lf 9371729702649489375262) (lf 134702322573477) (lf 134702322573477)) (node (lf 1513254010252525640) (lf 9150503893848021368884) (lf 1513254010252525640) (lf 1513254010252525640)) (node (lf 16040960209) (lf 1071941932995690510) (lf 16040960209) (lf 16040960209))) (node (node (lf 114358739894408) (lf 810734797835231262) (lf 1044936279626416164) (lf 114358739894408)) (node (lf 1466539) (lf 7527046293573482151976) (lf 1466539) (lf 1466539)) (node (lf 1117015867454570696) (lf 8265042170506912530496) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 140204310323415) (lf 1071946881670430756) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 8191210140077751713934) (lf 918841538447507508) (lf 1108015263054217324) (lf 8191210140077751713934)) (node (lf 1613893) (lf 7084369473998944649260) (lf 1613893) (lf 1613893)) (node (lf 843877) (lf 9150548943038434689100) (lf 843877) (lf 843877)) (node (lf 17114800353) (lf 1062958374113345606) (lf 17114800353) (lf 17114800353))) (node (node (lf 11745452171) (lf 123158389325902) (lf 11745452171) (lf 11745452171)) (node (lf 7969930299079227113608) (lf 8264961095818015064110) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 13282128667113555558440) (lf 1130512367248523272) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3391789) (lf 118759604944904) (lf 3391789) (lf 3391789))))) (node (node (node (node (lf 548871) (lf 3506491) (lf 6051171644292049518604) (lf 548871)) (node (lf 1062944631225090188) (lf 1008923977362178134) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 59928820162573) (lf 9371864819434403758126) (lf 59928820162573) (lf 59928820162573)) (node (lf 16040943819) (lf 1130485979237498892) (lf 16040943819) (lf 16040943819))) (node (node (lf 5033271307) (lf 3228009) (lf 1044936278552674324) (lf 5033271307)) (node (lf 1396149973036711958) (lf 7379562407478526738462) (lf 1396149973036711958) (lf 1396149973036711958)) (node (lf 16309182611) (lf 9372062981116543303732) (lf 16309182611) (lf 16309182611)) (node (lf 2007157) (lf 118757658886164) (lf 2007157) (lf 2007157))) (node (node (lf 12080816274) (lf 900827139132686376) (lf 9076734923155465437220) (lf 12080816274)) (node (lf 12685058221) (lf 864783493069537320) (lf 12685058221) (lf 12685058221)) (node (lf 1663131) (lf 1135012667535818816) (lf 1663131) (lf 1663131)) (node (lf 136905775456473) (lf 130852286480432) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 125906229502117) (lf 105558351306816) (lf 1062968272603676742) (lf 125906229502117)) (node (lf 56630151012359) (lf 7896107278036934131756) (lf 56630151012359) (lf 56630151012359)) (node (lf 1089999768121016514) (lf 1144037459110920270) (lf 1089999768121016514) (lf 1089999768121016514)) (node (lf 3326211) (lf 138004548747372) (lf 3326211) (lf 3326211)))) (node (node (node (lf 4630585349) (lf 3227975) (lf 7305793435686459179020) (lf 4630585349)) (node (lf 1071961176664260750) (lf 1144052856904466556) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 130306155323533) (lf 9371954891426951331886) (lf 130306155323533) (lf 130306155323533)) (node (lf 130307900154029) (lf 1130531059214909452) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 112711552835717) (lf 3277173) (lf 7305649325995941199894) (lf 112711552835717)) (node (lf 106115288719529) (lf 9150503881753393463326) (lf 106115288719529) (lf 106115288719529)) (node (lf 12617996332616565440534) (lf 918834385179476022) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 1135043461982863540) (lf 882790749182656534) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 118209782210711) (lf 864785690750451747) (lf 118760409694256) (lf 118209782210711)) (node (lf 17114341567) (lf 9371864816135868874792) (lf 17114341567) (lf 17114341567)) (node (lf 1826911) (lf 9371864833728054919240) (lf 1826911) (lf 1826911)) (node (lf 1040507) (lf 138004548485228) (lf 1040507) (lf 1040507))) (node (node (lf 100067236446342) (lf 918844280247222307) (lf 9076870070726705397868) (lf 100067236446342)) (node (lf 57729796874311) (lf 1135001672419491884) (lf 57729796874311) (lf 57729796874311)) (node (lf 16443613413) (lf 9298276023513268551766) (lf 16443613413) (lf 16443613413)) (node (lf 3293453) (lf 1108015261108060268) (lf 3293453) (lf 3293453)))) (node (node (node (lf 13221798021) (lf 3293523) (lf 7231862345302922264590) (lf 13221798021)) (node (lf 16308953267) (lf 8264916051025648255006) (lf 16308953267) (lf 16308953267)) (node (lf 52232104501263) (lf 8265006135112823734324) (lf 52232104501263) (lf 52232104501263)) (node (lf 13503584176538450182222) (lf 138001058480142) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 96217938911367) (lf 3506557) (lf 891802890870849572) (lf 96217938911367)) (node (lf 1007679) (lf 9298122870339612098590) (lf 1007679) (lf 1007679)) (node (lf 9076798002144061571270) (lf 9150548930943806783542) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 65427854778423) (lf 882795697320525860) (lf 65427854778423) (lf 65427854778423))) (node (node (lf 6241296397) (lf 819750793317302307) (lf 936857586492899398) (lf 6241296397)) (node (lf 12953559225) (lf 9150368781461153497132) (lf 12953559225) (lf 12953559225)) (node (lf 1585320401457348688) (lf 112155823816780) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 69826975227999) (lf 1071964473856475204) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 15637749897) (lf 963882483530252364) (lf 15637749897) (lf 15637749897)) (node (lf 128107668906183) (lf 810743595673223214) (lf 128107668906183) (lf 128107668906183)) (node (lf 1908967) (lf 1130484879457419272) (lf 1908967) (lf 1908967)) (node (lf 3440927) (lf 7305649318299359805448) (lf 3440927) (lf 3440927)))) (node (node (node (lf 1237127) (lf 3318163) (lf 8560181040999756775438) (lf 1237127)) (node (lf 134702859493557) (lf 810734799580200990) (lf 134702859493557) (lf 134702859493557)) (node (lf 123709085556937) (lf 963869282075787316) (lf 123709085556937) (lf 123709085556937)) (node (lf 1941737) (lf 1107970730014720014) (lf 1941737) (lf 1941737))) (node (node (lf 5570224147) (lf 918841536971112478) (lf 7674728330355460833316) (lf 5570224147)) (node (lf 2056363) (lf 6641611585233067819048) (lf 2056363) (lf 2056363)) (node (lf 761931) (lf 918839882334961728) (lf 761931) (lf 761931)) (node (lf 9372063017957968363734) (lf 1107975678689460260) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 15033958558) (lf 963869282075574307) (lf 8707755023276515573828) (lf 15033958558)) (node (lf 97926681079912863791333380) (lf 7896026213243641315372) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 876647) (lf 9298167931624653324364) (lf 876647) (lf 876647)) (node (lf 17114603713) (lf 1130537660177088582) (lf 17114603713) (lf 17114603713))) (node (node (lf 1417261) (lf 138551552344142) (lf 1417261) (lf 1417261)) (node (lf 8560262142083443753096) (lf 7527136368864564609070) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16712016103) (lf 138003205914632) (lf 16712016103) (lf 16712016103)) (node (lf 3506479) (lf 972885280778911752) (lf 3506479) (lf 3506479))))) (node (node (node (node (lf 1597573) (lf 3440961) (lf 972859992279531532) (lf 1597573)) (node (lf 1433647) (lf 1144031961552699459) (lf 1433647) (lf 1433647)) (node (lf 100344827939109294114947140) (lf 1116988373153202222) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 68726792478797) (lf 137998104920076) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 7453250302387237781643) (lf 3195245) (lf 8560172037099036901396) (lf 7453250302387237781643)) (node (lf 1396180759832092694) (lf 8265006123018195828766) (lf 1396180759832092694) (lf 1396180759832092694)) (node (lf 64327135158293) (lf 864791189248278582) (lf 64327135158293) (lf 64327135158293)) (node (lf 68727597867093) (lf 1062934734143586324) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 2080563219) (lf 92364614426664) (lf 1098997067341004836) (lf 2080563219)) (node (lf 1564735) (lf 900812289685913640) (lf 1564735) (lf 1564735)) (node (lf 6510321741) (lf 9298122889031309770816) (lf 6510321741) (lf 6510321741)) (node (lf 16712114393) (lf 135250333057072) (lf 16712114393) (lf 16712114393))) (node (node (lf 1026919682631073957) (lf 963875879145439267) (lf 8781695123058330501190) (lf 1026919682631073957)) (node (lf 98531217821732469624815622) (lf 9371846803936382615596) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7047258181) (lf 1008923970718318676) (lf 7047258181) (lf 7047258181)) (node (lf 3482023) (lf 138005219836022) (lf 3482023) (lf 3482023)))) (node (node (node (lf 2483200005) (lf 3457353) (lf 8560181039900245147660) (lf 2483200005)) (node (lf 35737416605737) (lf 756691604051656734) (lf 35737416605737) (lf 35737416605737)) (node (lf 130306960629901) (lf 7084369478396991160372) (lf 130306960629901) (lf 130306960629901)) (node (lf 16980484269) (lf 1130534357749841932) (lf 16980484269) (lf 16980484269))) (node (node (lf 43432789794827) (lf 3277175) (lf 118757322522646) (lf 43432789794827)) (node (lf 136901614280873) (lf 963857187447881758) (lf 136901614280873) (lf 136901614280873)) (node (lf 119311441748167) (lf 9298077847537477845046) (lf 119311441748167) (lf 119311441748167)) (node (lf 2023543) (lf 936833944711200790) (lf 2023543) (lf 2023543))) (node (node (lf 963870386419851410) (lf 918828887084204067) (lf 1044943972181000240) (lf 963870386419851410)) (node (lf 12819226783) (lf 8265105207707556298792) (lf 12819226783) (lf 12819226783)) (node (lf 6510338079) (lf 1008916274136907848) (lf 6510338079) (lf 6510338079)) (node (lf 2089211) (lf 135252279517302) (lf 2089211) (lf 2089211))) (node (node (lf 126456052433030) (lf 109964249645128) (lf 126456052433030) (lf 126456052433030)) (node (lf 44535120437257) (lf 8265105209906579554348) (lf 44535120437257) (lf 44535120437257)) (node (lf 16443547813) (lf 9372063005305799114848) (lf 16443547813) (lf 16443547813)) (node (lf 3244303) (lf 1108016360619688046) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1543577607) (lf 3424597) (lf 8560027918612425900046) (lf 1543577607)) (node (lf 64324987412501) (lf 6641611579735509680158) (lf 64324987412501) (lf 64324987412501)) (node (lf 100949364644900102929465358) (lf 7527172400960118521908) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16040943791) (lf 1130512367651176462) (lf 16040943791) (lf 16040943791))) (node (node (lf 14026924173) (lf 3408255) (lf 1062939679261065252) (lf 14026924173)) (node (lf 1548467) (lf 9371954882630858309662) (lf 1548467) (lf 1548467)) (node (lf 9076798002144061472918) (lf 9298167919530025418806) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 136905775538359) (lf 936838892849070116) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 1279072875734794252) (lf 107214061289518) (lf 1044949475108126800) (lf 1279072875734794252)) (node (lf 565315) (lf 7084360466799689891884) (lf 565315) (lf 565315)) (node (lf 193520556818512) (lf 1135019264605536332) (lf 193520556818512) (lf 193520556818512)) (node (lf 14093884496544365527102) (lf 1107993270875504708) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 128105521160329) (lf 1117004870861127756) (lf 128105521160329) (lf 128105521160329)) (node (lf 128107132035269) (lf 9150395804158429397038) (lf 128107132035269) (lf 128107132035269)) (node (lf 16577781959) (lf 1130493675550572552) (lf 16577781959) (lf 16577781959)) (node (lf 3178789) (lf 882780298319101960) (lf 3178789) (lf 3178789)))) (node (node (node (lf 2751537159) (lf 3473761) (lf 738671705970737172) (lf 2751537159)) (node (lf 103915996881045) (lf 9150395795362336374814) (lf 103915996881045) (lf 103915996881045)) (node (lf 1712333) (lf 963869282075836468) (lf 1712333) (lf 1712333)) (node (lf 130857723298000) (lf 1130493676355878932) (lf 130857723298000) (lf 130857723298000))) (node (node (lf 12013723795) (lf 86867056287774) (lf 9076680879959936892964) (lf 12013723795)) (node (lf 4362575925) (lf 9371729708147047514152) (lf 4362575925) (lf 4362575925)) (node (lf 1810643) (lf 9150503900445091135552) (lf 1810643) (lf 1810643)) (node (lf 9372063017957162926262) (lf 107762541953072) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 1351717) (lf 1144013269854748707) (lf 8707800059272789360708) (lf 1351717)) (node (lf 112713432342661) (lf 9371765739143089799212) (lf 112713432342661) (lf 112713432342661)) (node (lf 876579) (lf 9372081008709192351820) (lf 876579) (lf 876579)) (node (lf 2072769) (lf 1044949473161969744) (lf 2072769) (lf 2072769))) (node (node (lf 59926672416805) (lf 117653516222531) (lf 59926672416805) (lf 59926672416805)) (node (lf 5302214667) (lf 8265006131814288850990) (lf 5302214667) (lf 5302214667)) (node (lf 15638241481) (lf 1130533257969762312) (lf 15638241481) (lf 15638241481)) (node (lf 3309873) (lf 8560181037701221892104) (lf 3309873) (lf 3309873))))) (node (node (node (node (lf 1204363) (lf 3547567) (lf 7305649320498383061004) (lf 1204363)) (node (lf 11142328850567662002218) (lf 1135030264486920288) (lf 11142328850567662002218) (lf 11142328850567662002218)) (node (lf 100344827939109294114897932) (lf 1116988373153251374) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 68726792233005) (lf 1130511268005314572) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 5167489029) (lf 3162479) (lf 8781587009179482718228) (lf 5167489029)) (node (lf 16577405111) (lf 900806792530427934) (lf 16577405111) (lf 16577405111)) (node (lf 12544308438262509879316) (lf 9150449851752004452406) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 112434528969722038816768052) (lf 1098963531162615828) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 5838921751) (lf 1116999921246863400) (lf 9076861023945032040484) (lf 5838921751)) (node (lf 8523358271) (lf 9150485872852442087464) (lf 8523358271) (lf 8523358271)) (node (lf 8389369941) (lf 9371954901322555981888) (lf 8389369941) (lf 8389369941)) (node (lf 136905641107641) (lf 108864000450630) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 12282355881) (lf 1008913531800387648) (lf 1071975472529522768) (lf 12282355881)) (node (lf 963880284776317062) (lf 8265060173910305767468) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 7315693605) (lf 1117015860944044116) (lf 7315693605) (lf 7315693605)) (node (lf 3178761) (lf 1130534363923857512) (lf 3178761) (lf 3178761)))) (node (node (node (lf 10000343173) (lf 3359055) (lf 9076861010750892507148) (lf 10000343173)) (node (lf 1369129474381414440) (lf 6420241643651337650206) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 8707854109071898132620) (lf 8264961099116549947444) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 139104127393965) (lf 1130538755796418572) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 9961448981879698046982) (lf 3539321) (lf 972886381230080022) (lf 9961448981879698046982)) (node (lf 1116994424628740264) (lf 1144001175227056158) (lf 1116994424628740264) (lf 1116994424628740264)) (node (lf 122610110881943) (lf 1116992771199713334) (lf 122610110881943) (lf 122610110881943)) (node (lf 69827109511223) (lf 1130531059885998102) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 1543675913) (lf 963864884028997667) (lf 129756868476976) (lf 1543675913)) (node (lf 1441187619047702576) (lf 6641611587432091074604) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 8523604047) (lf 8265105225299742343240) (lf 8523604047) (lf 8523604047)) (node (lf 68727329366077) (lf 936856485035114564) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 57727112224777) (lf 963880277192015907) (lf 57727112224777) (lf 57727112224777)) (node (lf 12101532530700077006856) (lf 9150593961442522431532) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 7449944167) (lf 85221547401228) (lf 7449944167) (lf 7449944167)) (node (lf 3375389) (lf 8559928836122088685576) (lf 3375389) (lf 3375389)))) (node (node (node (lf 4764917767) (lf 3424599) (lf 9076536752677232869390) (lf 4764917767)) (node (lf 11363716799950764670996) (lf 7895990176750040891422) (lf 11363716799950764670996) (lf 11363716799950764670996)) (node (lf 53331750412365) (lf 918833285265195060) (lf 53331750412365) (lf 53331750412365)) (node (lf 140203773452463) (lf 1044920335231418382) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1155209) (lf 3539327) (lf 882806693040783396) (lf 1155209)) (node (lf 1564851) (lf 6420241649148895789096) (lf 1564851) (lf 1564851)) (node (lf 136904298930377) (lf 7527172407557188288576) (lf 136904298930377) (lf 136904298930377)) (node (lf 136905775308983) (lf 1044925283906158628) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 1288081174635470862) (lf 1135014320159031342) (lf 134154915610740) (lf 1288081174635470862)) (node (lf 1614019) (lf 8264952087519248678956) (lf 1614019) (lf 1614019)) (node (lf 15101272273) (lf 1117004865827668044) (lf 15101272273) (lf 15101272273)) (node (lf 2089213) (lf 118760544624710) (lf 2089213) (lf 2089213))) (node (node (lf 90068884478223274941366282) (lf 13086916686) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 128107668971721) (lf 7527091332868290822190) (lf 128107668971721) (lf 128107668971721)) (node (lf 66527500754985) (lf 138001058430984) (lf 66527500754985) (lf 66527500754985)) (node (lf 3326245) (lf 1044909887320358920) (lf 3326245) (lf 3326245)))) (node (node (node (lf 13490004103) (lf 3162467) (lf 7674584206371291693076) (lf 13490004103)) (node (lf 6936804533563976614036) (lf 7527091324072197799966) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1843409) (lf 1144013269855010868) (lf 1843409) (lf 1843409)) (node (lf 7986896979) (lf 101165002874900) (lf 7986896979) (lf 7986896979))) (node (node (lf 172051) (lf 1116979577060089886) (lf 8707755005684329529380) (lf 172051)) (node (lf 4094074925) (lf 8264952085320225423400) (lf 4094074925) (lf 4094074925)) (node (lf 1827027) (lf 963875879145553984) (lf 1827027) (lf 1827027)) (node (lf 206716307161204) (lf 114359611818032) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 88255274414891845003001860) (lf 918834384642424867) (lf 1044953873959944260) (lf 88255274414891845003001860)) (node (lf 918844288368394372) (lf 864785692092792876) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1990885) (lf 138546787287118) (lf 1990885) (lf 1990885)) (node (lf 1144052860462039232) (lf 1071971070926241872) (lf 1144052860462039232) (lf 1144052860462039232))) (node (node (lf 90673421238059478307651620) (lf 136347495596067) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 15772246155) (lf 7527172397661583638574) (lf 15772246155) (lf 15772246155)) (node (lf 15638012073) (lf 1130537656016338952) (lf 15638012073) (lf 15638012073)) (node (lf 3326259) (lf 8560226073697495678984) (lf 3326259) (lf 3326259)))))) (node (node (node (node (node (lf 90117) (lf 3506487) (lf 1071975467697684488) (lf 90117)) (node (lf 130303739076749) (lf 139646433132579) (lf 130303739076749) (lf 130303739076749)) (node (lf 59928551710733) (lf 8265060175009817395246) (lf 59928551710733) (lf 59928551710733)) (node (lf 16040960235) (lf 698139315498287116) (lf 16040960235) (lf 16040960235))) (node (node (lf 900812293645844612) (lf 3342691) (lf 891813891221798932) (lf 900812293645844612)) (node (lf 9002857885867424645268) (lf 9150404802561591132190) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 102158438002440724053245970) (lf 9150593965840568942644) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16577880275) (lf 1130512368053829652) (lf 16577880275) (lf 16577880275))) (node (node (lf 5704687637) (lf 878296496611885096) (lf 8707800041680603316260) (lf 5704687637)) (node (lf 1024061) (lf 819747496393097256) (lf 1024061) (lf 1024061)) (node (lf 2056403) (lf 963875879145603136) (lf 2056403) (lf 2056403)) (node (lf 16712130793) (lf 138004279394352) (lf 16712130793) (lf 16712130793))) (node (node (lf 99517145063557) (lf 1144014369366499382) (lf 8560226107782356140102) (lf 99517145063557)) (node (lf 47834058006599) (lf 9371810775139363586092) (lf 47834058006599) (lf 47834058006599)) (node (lf 1990891) (lf 1144031961552699470) (lf 1990891) (lf 1990891)) (node (lf 3227907) (lf 127557845606504) (lf 3227907) (lf 3227907)))) (node (node (node (lf 872488965) (lf 3342661) (lf 101164465389580) (lf 872488965)) (node (lf 131403384971407) (lf 1144050653250650179) (lf 131403384971407) (lf 131403384971407)) (node (lf 121510062301381) (lf 9371909855430677545006) (lf 121510062301381) (lf 121510062301381)) (node (lf 15906726061) (lf 118757658820620) (lf 15906726061) (lf 15906726061))) (node (node (lf 11610988677) (lf 3342703) (lf 738672805482364950) (lf 11610988677)) (node (lf 106115288719541) (lf 918821191039942686) (lf 106115288719541) (lf 106115288719541)) (node (lf 65426781003799) (lf 8265042165009354391606) (lf 65426781003799) (lf 65426781003799)) (node (lf 139104664461493) (lf 85222217875478) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 118209782145171) (lf 810742494416699427) (lf 129754720993328) (lf 118209782145171)) (node (lf 8523341855) (lf 8265060171711282511912) (lf 8523341855) (lf 8523341855)) (node (lf 15101305037) (lf 918844280784126024) (lf 15101305037) (lf 15101305037)) (node (lf 9187586568371679461560) (lf 127555698122856) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 15503532167) (lf 1144019866924613667) (lf 1071986468182671468) (lf 15503532167)) (node (lf 44535120453701) (lf 963864884029276204) (lf 44535120453701) (lf 44535120453701)) (node (lf 16443580645) (lf 1144052852273938516) (lf 16443580645) (lf 16443580645)) (node (lf 3178765) (lf 1130534364192292972) (lf 3178765) (lf 3178765)))) (node (node (node (lf 13221601413) (lf 3342673) (lf 972859992413749262) (lf 13221601413)) (node (lf 12148170899) (lf 774706002561171486) (lf 12148170899) (lf 12148170899)) (node (lf 61028331806735) (lf 864790089736650804) (lf 61028331806735) (lf 61028331806735)) (node (lf 69826438291535) (lf 1130493675953225742) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 10671480967) (lf 3416479) (lf 9076861016248450646038) (lf 10671480967)) (node (lf 1007677) (lf 1144001175227105310) (lf 1007677) (lf 1007677)) (node (lf 135804116164759) (lf 1135007169977679926) (lf 135804116164759) (lf 135804116164759)) (node (lf 69826975162455) (lf 137999715532836) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 1302683) (lf 1135014320024813612) (lf 936856486981271620) (lf 1302683)) (node (lf 175926223011888) (lf 783720898799976492) (lf 175926223011888) (lf 175926223011888)) (node (lf 14967038111) (lf 9371954905720602493000) (lf 14967038111) (lf 14967038111)) (node (lf 16980549853) (lf 1130531062973005892) (lf 16980549853) (lf 16980549853))) (node (node (lf 15637749925) (lf 112155421147171) (lf 15637749925) (lf 15637749925)) (node (lf 119311039013063) (lf 9372080991117006307372) (lf 119311039013063) (lf 119311039013063)) (node (lf 7986798663) (lf 698136016694919176) (lf 7986798663) (lf 7986798663)) (node (lf 3522845) (lf 972859992011096072) (lf 3522845) (lf 3522845)))) (node (node (node (lf 10134610055) (lf 3440987) (lf 972885281181564942) (lf 10134610055)) (node (lf 134702322573461) (lf 6715425577628246376478) (lf 134702322573461) (lf 134702322573461)) (node (lf 1513262256791076940) (lf 9298077846437966217268) (lf 1513262256791076940) (lf 1513262256791076940)) (node (lf 1958121) (lf 1130534357884059662) (lf 1958121) (lf 1958121))) (node (node (lf 1543675923) (lf 864777994370547742) (lf 1062950678135930916) (lf 1543675923)) (node (lf 1466523) (lf 774711500119310376) (lf 1466523) (lf 1466523)) (node (lf 136354476007624) (lf 9150485886046581620800) (lf 136354476007624) (lf 136354476007624)) (node (lf 140204310323383) (lf 1130534359360454692) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 1581215) (lf 107214463942708) (lf 7674737355146901635140) (lf 1581215)) (node (lf 46734412161093) (lf 7527091331768779194412) (lf 46734412161093) (lf 46734412161093)) (node (lf 876645) (lf 9298122895628379537484) (lf 876645) (lf 876645)) (node (lf 17114800321) (lf 1130533262130511942) (lf 17114800321) (lf 17114800321))) (node (node (lf 15772016811) (lf 136347495546947) (lf 15772016811) (lf 15772016811)) (node (lf 8560226109437932765320) (lf 9150404811357684154414) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 108807751456828358694338600) (lf 936833943771676680) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3457325) (lf 1044936277747367944) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3350935) (lf 828743704692031500) (lf 77978150488493595035746308)) (node (lf 1062952877763674252) (lf 1117010368419266646) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 59929625468997) (lf 95663149400110) (lf 59929625468997) (lf 59929625468997)) (node (lf 16040943787) (lf 738675560435449868) (lf 16040943787) (lf 16040943787))) (node (node (lf 9597722763) (lf 3309929) (lf 7305793440084505690132) (lf 9597722763)) (node (lf 1396180759832092722) (lf 7527136360068471586846) (lf 1396180759832092722) (lf 1396180759832092722)) (node (lf 1089988771729391762) (lf 9372080995515052818484) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 68727597867123) (lf 138003206012948) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 98966046916740) (lf 918841537642201128) (lf 1044953871812460580) (lf 98966046916740)) (node (lf 16980091061) (lf 8265006128515753967656) (lf 16980091061) (lf 16980091061)) (node (lf 9224371956932425629850) (lf 1144019866924777536) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 136905775456441) (lf 138004682096688) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 125905692565637) (lf 107215269249088) (lf 1071975471858434118) (lf 125905692565637)) (node (lf 98531217821735768226848834) (lf 8265042159511796252716) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 1876069) (lf 1135043453861691470) (lf 1876069) (lf 1876069)) (node (lf 3350935) (lf 130856380489838) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1409392645) (lf 3260743) (lf 7674728317161321299980) (lf 1409392645)) (node (lf 26941189365801) (lf 6346436652957855711262) (lf 26941189365801) (lf 26941189365801)) (node (lf 130306960629957) (lf 9298276001523035996206) (lf 130306960629957) (lf 130306960629957)) (node (lf 15906676941) (lf 1062934733606715404) (lf 15906676941) (lf 15906676941))) (node (node (lf 918828891447050372) (lf 3309941) (lf 7674584207470803320854) (lf 918828891447050372)) (node (lf 136901614297257) (lf 9298077834343338311710) (lf 136901614297257) (lf 136901614297257)) (node (lf 12618104422856248672278) (lf 7896125297933001785398) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 1117027414004498612) (lf 1130511268676403222) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 118209782145159) (lf 878307491996762156) (lf 1044942872669356080) (lf 118209782145159)) (node (lf 12819292335) (lf 963862685006020648) (lf 12819292335) (lf 12819292335)) (node (lf 6510338135) (lf 963880277192065096) (lf 6510338135) (lf 6510338135)) (node (lf 1007731) (lf 130854233006190) (lf 1007731) (lf 1007731))) (node (node (lf 126456052433064) (lf 918844288233209928) (lf 9076897092324469669996) (lf 126456052433064)) (node (lf 44535120453641) (lf 1144008871808450604) (lf 44535120453641) (lf 44535120453641)) (node (lf 15906676933) (lf 9372062999808240975958) (lf 15906676933) (lf 15906676933)) (node (lf 3326221) (lf 1130538762238869612) (lf 3326221) (lf 3326221)))) (node (node (node (lf 7231862348606289805445) (lf 3342675) (lf 7305649321597894688782) (lf 7231862348606289805445)) (node (lf 16308920467) (lf 9150359766565317345310) (lf 16308920467) (lf 16308920467)) (node (lf 61028197523471) (lf 9150449850652492824628) (lf 61028197523471) (lf 61028197523471)) (node (lf 13503584176538450182190) (lf 882790748645785614) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 783713206178758790) (lf 3539325) (lf 936838887815643172) (lf 783713206178758790)) (node (lf 417835) (lf 9371909846634584522782) (lf 417835) (lf 417835)) (node (lf 8191327264458147414166) (lf 9298122883533751631926) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 113039213253971786519593014) (lf 1130511269615927332) (lf 113039213253971786519593014) (lf 113039213253971786519593014))) (node (node (lf 156136825323532) (lf 864786790262095907) (lf 118760544862278) (lf 156136825323532)) (node (lf 1581245) (lf 9297942734051098345516) (lf 1581245) (lf 1581245)) (node (lf 1585320401457348688) (lf 963882476215320652) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 69826975227967) (lf 1130534361507938372) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 101716168319113) (lf 1008918473160097827) (lf 101716168319113) (lf 101716168319113)) (node (lf 119310502125705) (lf 810743596075876398) (lf 119310502125705) (lf 119310502125705)) (node (lf 16577847527) (lf 698140414741495816) (lf 16577847527) (lf 16577847527)) (node (lf 3473695) (lf 7674584199774221926408) (lf 3473695) (lf 3473695)))) (node (node (node (lf 13355901063) (lf 3375457) (lf 972891878251429902) (lf 13355901063)) (node (lf 101716973625493) (lf 810734799982854174) (lf 101716973625493) (lf 101716973625493)) (node (lf 14027432137) (lf 1008905279020580916) (lf 14027432137) (lf 14027432137)) (node (lf 15906709713) (lf 1130538755930636302) (lf 15906709713) (lf 15906709713))) (node (node (lf 10134659219) (lf 86866653634590) (lf 972885282657959972) (lf 10134659219)) (node (lf 2056347) (lf 7379481348182792060968) (lf 2056347) (lf 2056347)) (node (lf 778323) (lf 918839882737614912) (lf 778323) (lf 778323)) (node (lf 9372063017957968363702) (lf 1130538757407031332) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 303139) (lf 1008905279020367907) (lf 8781541999571487998020) (lf 303139)) (node (lf 97926681115941660810297348) (lf 8264961094718503436332) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 942183) (lf 9371954907919625748556) (lf 942183) (lf 942183)) (node (lf 2072825) (lf 1130538759688732742) (lf 2072825) (lf 2072825))) (node (node (lf 26941055131685) (lf 139646433083459) (lf 26941055131685) (lf 26941055131685)) (node (lf 1663051) (lf 864786791201767470) (lf 1663051) (lf 1663051)) (node (lf 15638257865) (lf 1044920334828765192) (lf 15638257865) (lf 15638257865)) (node (lf 3178801) (lf 8560172030501967134728) (lf 3178801) (lf 3178801))))) (node (node (node (node (lf 1138823) (lf 3473729) (lf 738667307924226060) (lf 1138823)) (node (lf 61026184060943) (lf 1117015860944044099) (lf 61026184060943) (lf 61026184060943)) (node (lf 100344237589254090412032012) (lf 1135002771931119662) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 68726792478765) (lf 101165472776204) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 1155085) (lf 3244397) (lf 7674737328758622568468) (lf 1155085)) (node (lf 12416639155) (lf 9150449838557864919070) (lf 12416639155) (lf 12416639155)) (node (lf 64327135043605) (lf 864791189650931766) (lf 64327135043605) (lf 64327135043605)) (node (lf 68727597867061) (lf 1130533258775068692) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 2080563207) (lf 107213658685480) (lf 1108004266595762212) (lf 2080563207)) (node (lf 4362592311) (lf 900812290088566824) (lf 4362592311) (lf 4362592311)) (node (lf 8389402717) (lf 9371909865326282195008) (lf 8389402717) (lf 8389402717)) (node (lf 16712114361) (lf 138005219033136) (lf 16712114361) (lf 16712114361))) (node (node (lf 1026915284316102788) (lf 963875879145463872) (lf 9076861042636729712710) (lf 1026915284316102788)) (node (lf 127008023060679) (lf 918828887218683948) (lf 127008023060679) (lf 127008023060679)) (node (lf 7047258149) (lf 1117010363385823316) (lf 7047258149) (lf 7047258149)) (node (lf 3514795) (lf 1062977065811017832) (lf 3514795) (lf 3514795)))) (node (node (node (lf 4630683653) (lf 3162443) (lf 972891878117212172) (lf 4630683653)) (node (lf 1369121227842879528) (lf 756691604454309918) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 8707854109071898132676) (lf 7379517383576880857140) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 15906480301) (lf 1098963530625744908) (lf 15906480301) (lf 15906480301))) (node (node (lf 25840603750407) (lf 3375481) (lf 936849887629803542) (lf 25840603750407)) (node (lf 136902151184553) (lf 1008893184392675358) (lf 136902151184553) (lf 136902151184553)) (node (lf 119311441748119) (lf 9371864823832450269238) (lf 119311441748119) (lf 119311441748119)) (node (lf 69827109511283) (lf 1130517865746268182) (lf 69827109511283) (lf 69827109511283))) (node (node (lf 963870385950048390) (lf 918841537910636588) (lf 1071965570347876400) (lf 963870385950048390)) (node (lf 17114325167) (lf 9150593959243499175976) (lf 17114325167) (lf 17114325167)) (node (lf 6376054863) (lf 1117002666804412488) (lf 6376054863) (lf 6376054863)) (node (lf 2056435) (lf 138005219573878) (lf 2056435) (lf 2056435))) (node (node (lf 1384489) (lf 109956800512035) (lf 1384489) (lf 1384489)) (node (lf 57729259970569) (lf 9150548925446248644652) (lf 57729259970569) (lf 57729259970569)) (node (lf 15369543845) (lf 9372081019704308629600) (lf 15369543845) (lf 15369543845)) (node (lf 3408153) (lf 1130538762373087342) (lf 3408153) (lf 3408153)))) (node (node (node (lf 4764803079) (lf 3539285) (lf 8707601871202370748430) (lf 4764803079)) (node (lf 64324987297813) (lf 6715398556030482104350) (lf 64324987297813) (lf 64324987297813)) (node (lf 100949364644899552838074382) (lf 8265042163909842763828) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 17114718439) (lf 936833944174329870) (lf 17114718439) (lf 17114718439))) (node (node (lf 1171593) (lf 3441023) (lf 1071946878650023972) (lf 1171593)) (node (lf 1548459) (lf 9298275992726942973982) (lf 1548459) (lf 1548459)) (node (lf 9076798001593970114710) (lf 9371954895824997842998) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 140204444672215) (lf 1130517866685792292) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 1302559) (lf 95663149309998) (lf 1062963873617641552) (lf 1302559)) (node (lf 581699) (lf 7527082324569524437036) (lf 581699) (lf 581699)) (node (lf 193520556802128) (lf 1144026463994495052) (lf 193520556802128) (lf 193520556802128)) (node (lf 17114783983) (lf 1130538759554515012) (lf 17114783983) (lf 17114783983))) (node (node (lf 1044936279962452104) (lf 1135019269370642508) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 128107668906181) (lf 9297969756748374245422) (lf 128107668906181) (lf 128107668906181)) (node (lf 2023655) (lf 85221278351368) (lf 2023655) (lf 2023655)) (node (lf 3195173) (lf 891787497708060680) (lf 3195173) (lf 3195173)))) (node (node (node (lf 4899020807) (lf 3490145) (lf 828752501322055700) (lf 4899020807)) (node (lf 134702859460773) (lf 9297969747952281223198) (lf 134702859460773) (lf 134702859460773)) (node (lf 15101206729) (lf 1008905279020630068) (lf 15101206729) (lf 15101206729)) (node (lf 1990771) (lf 85222083657748) (lf 1990771) (lf 1990771))) (node (node (lf 14161207443) (lf 107212987596830) (lf 7674737337554715590692) (lf 14161207443)) (node (lf 4362575917) (lf 7084360464600666636328) (lf 4362575917) (lf 4362575917)) (node (lf 1810635) (lf 9298077853035035983936) (lf 1810635) (lf 1810635)) (node (lf 9372058511608756486326) (lf 138001863180336) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 29140078370853) (lf 1144013269854871604) (lf 8781587035567761784900) (lf 29140078370853)) (node (lf 125907571875973) (lf 7379562415175108132908) (lf 125907571875973) (lf 125907571875973)) (node (lf 106994141370981130044981282) (lf 117653516222542) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 2040033) (lf 1130531063778312272) (lf 2040033) (lf 2040033))) (node (node (lf 59926672416781) (lf 117660831105108) (lf 59926672416781) (lf 59926672416781)) (node (lf 99740291179273090748661770) (lf 9150449847353957941294) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 15638241449) (lf 1071941932593037320) (lf 15638241449) (lf 15638241449)) (node (lf 3326257) (lf 8707754990291166740488) (lf 3326257) (lf 3326257))))) (node (node (node (node (lf 1597579) (lf 3178821) (lf 7674584201973245181964) (lf 1597579)) (node (lf 91277957943850287122169870) (lf 1144037459110920259) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 114912724082885) (lf 1135002771931168814) (lf 114912724082885) (lf 114912724082885)) (node (lf 13429788191944845590604) (lf 891797947766325260) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 5167751181) (lf 3211631) (lf 9002947938064399990804) (lf 5167751181)) (node (lf 135802102669463) (lf 8265042151815214858270) (lf 135802102669463) (lf 135802102669463)) (node (lf 12544308438262509764628) (lf 9298023804341949300790) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 136905641320629) (lf 1130537656821645332) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 47830836371475) (lf 1135014319756378152) (lf 108863999754288) (lf 47830836371475)) (node (lf 4228309023) (lf 9298059825442386935848) (lf 4228309023) (lf 4228309023)) (node (lf 761941) (lf 9298276011418640646208) (lf 761941) (lf 761941)) (node (lf 16712016089) (lf 138001998348358) (lf 16712016089) (lf 16712016089))) (node (node (lf 11745435783) (lf 1116998268757762112) (lf 1098997070293794896) (lf 11745435783)) (node (lf 1035937878814244998) (lf 9150503889449974857772) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 7852564549) (lf 1135030259721961556) (lf 7852564549) (lf 7852564549)) (node (lf 3211529) (lf 1099005862830047336) (lf 3211529) (lf 3211529)))) (node (node (node (lf 11074084997) (lf 3457359) (lf 6051198666989325418510) (lf 11074084997)) (node (lf 1466419) (lf 6641602572536254922782) (lf 1466419) (lf 1466419)) (node (lf 8707854107422429315212) (lf 9297978767246163886132) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 9298226494919463764140) (lf 698139315632504846) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 9961593105863866925062) (lf 3187075) (lf 972891878788300822) (lf 9961593105863866925062)) (node (lf 1116998273120780456) (lf 963857187447930910) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 135804250415303) (lf 1135007169977630774) (lf 135804250415303) (lf 135804250415303)) (node (lf 66528440279127) (lf 1062934734277804054) (lf 66528440279127) (lf 66528440279127))) (node (node (lf 153933104447496) (lf 1008900880973791267) (lf 130856380121136) (lf 153933104447496)) (node (lf 1441187619047702576) (lf 7084333445201925619756) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 6375989279) (lf 9298122893429356281928) (lf 6375989279) (lf 6375989279)) (node (lf 14020088513050675347548) (lf 1130517868833275972) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 57727649128457) (lf 1008916280780783688) (lf 57727649128457) (lf 57727649128457)) (node (lf 114912455614661) (lf 9298167914032467279916) (lf 114912455614661) (lf 114912455614661)) (node (lf 7986815079) (lf 90170356359204) (lf 7986815079) (lf 7986815079)) (node (lf 3391773) (lf 7231790284410349322248) (lf 3391773) (lf 3391773)))) (node (node (node (lf 9597689991) (lf 3490135) (lf 101164599607310) (lf 9597689991)) (node (lf 101716973740197) (lf 8264925058224903012382) (lf 101716973740197) (lf 101716973740197)) (node (lf 53331750412361) (lf 918833285667848244) (lf 53331750412361) (lf 53331750412361)) (node (lf 1144045712696983726) (lf 1130531059349127182) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 14026907785) (lf 107213658325027) (lf 891813892295540772) (lf 14026907785)) (node (lf 1564843) (lf 6641602578033813061672) (lf 1564843) (lf 1564843)) (node (lf 123159866687688) (lf 900825483825446976) (lf 123159866687688) (lf 123159866687688)) (node (lf 140204310421719) (lf 1130531060825522212) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 10671546511) (lf 1144009971319816227) (lf 135254427238518) (lf 10671546511)) (node (lf 1630403) (lf 9150395803058917769260) (lf 1630403) (lf 1630403)) (node (lf 15101272273) (lf 1135019264605585484) (lf 15101272273) (lf 15101272273)) (node (lf 17114833121) (lf 138003206422598) (lf 17114833121) (lf 17114833121))) (node (node (lf 11745468587) (lf 117653516173379) (lf 11745468587) (lf 11745468587)) (node (lf 119311039013001) (lf 819750794927980590) (lf 119311039013001) (lf 119311039013001)) (node (lf 66527500509225) (lf 882790748243132424) (lf 66527500509225) (lf 66527500509225)) (node (lf 3457321) (lf 882806691161735176) (lf 3457321) (lf 3457321)))) (node (node (node (lf 11342520453) (lf 3195235) (lf 972867689397911572) (lf 11342520453)) (node (lf 9002857885867424759972) (lf 819741998834958366) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1728595) (lf 8265105214304626065460) (lf 1728595) (lf 1728595)) (node (lf 7986896947) (lf 138001058529300) (lf 7986896947) (lf 7986896947))) (node (node (lf 172037) (lf 1134993975838007326) (lf 8781541981979301953572) (lf 172037)) (node (lf 499765) (lf 9297969753449839362088) (lf 499765) (lf 499765)) (node (lf 1827019) (lf 1008911876090347584) (lf 1827019) (lf 1827019)) (node (lf 206716307161192) (lf 138002668585008) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 88255274414894044026257412) (lf 100060793061411) (lf 1062968272469459012) (lf 88255274414894044026257412)) (node (lf 8412634141899923931268) (lf 7896071249239915102252) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1876163) (lf 139646433132622) (lf 1876163) (lf 1876163)) (node (lf 3162371) (lf 1130534362313244752) (lf 3162371) (lf 3162371))) (node (node (lf 90673421238059478307651596) (lf 136347495596099) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1053954476615417994) (lf 8265042160611307880494) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 136904835670185) (lf 1107970729612066824) (lf 136904835670185) (lf 136904835670185)) (node (lf 3391797) (lf 8707800026287440527368) (lf 3391797) (lf 3391797)))))) (node (node (node (node (node (lf 286725) (lf 3359035) (lf 1108004264716713992) (lf 286725)) (node (lf 846771849111306380) (lf 139646433132611) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 59928820162629) (lf 9150503890549486485550) (lf 59928820162629) (lf 59928820162629)) (node (lf 15906726091) (lf 1130484879725854732) (lf 15906726091) (lf 15906726091))) (node (node (lf 1138699) (lf 3178857) (lf 936849887495585812) (lf 1138699)) (node (lf 1499191) (lf 9297978755151535980574) (lf 1499191) (lf 1499191)) (node (lf 16309215443) (lf 9298167918430513791028) (lf 16309215443) (lf 16309215443)) (node (lf 16577880243) (lf 936833944576983060) (lf 16577880243) (lf 16577880243))) (node (node (lf 98966046916740) (lf 819747494782369827) (lf 8781587017975575740452) (lf 98966046916740)) (node (lf 12953559221) (lf 8264961092519480180776) (lf 12953559221) (lf 12953559221)) (node (lf 1728667) (lf 1008911876090396736) (lf 1728667) (lf 1728667)) (node (lf 16712130777) (lf 129752774836272) (lf 16712130777) (lf 16712130777))) (node (node (lf 125906229469349) (lf 900827140743299136) (lf 8707800060372300988486) (lf 125906229469349)) (node (lf 56630687948871) (lf 7527172396562072010796) (lf 56630687948871) (lf 56630687948871)) (node (lf 1925315) (lf 1117015860944044110) (lf 1925315) (lf 1925315)) (node (lf 3293443) (lf 138004280311912) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1409359877) (lf 3162439) (lf 118756651433996) (lf 1409359877)) (node (lf 16040583343) (lf 1144050657881211000) (lf 16040583343) (lf 16040583343)) (node (lf 130306155323589) (lf 9150593962542034059310) (lf 130306155323589) (lf 130306155323589)) (node (lf 139104127639757) (lf 138003205947404) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 13758472325) (lf 3482023) (lf 828752501456273430) (lf 13758472325)) (node (lf 101717107974313) (lf 7896125284738862252062) (lf 101717107974313) (lf 101717107974313)) (node (lf 65427317907527) (lf 9371846809433940754486) (lf 65427317907527) (lf 65427317907527)) (node (lf 1135043461982863588) (lf 137998776008726) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 100615985488007) (lf 878300894926897196) (lf 891820483057057840) (lf 100615985488007)) (node (lf 12953575607) (lf 9150503887250951602216) (lf 12953575607) (lf 12953575607)) (node (lf 16980353229) (lf 8265060189303468556360) (lf 16980353229) (lf 16980353229)) (node (lf 2056315) (lf 138004280049768) (lf 2056315) (lf 2056315))) (node (node (lf 12282355847) (lf 1144019866924638272) (lf 1108015265201700972) (lf 12282355847)) (node (lf 57729259987013) (lf 1008900880974069804) (lf 57729259987013) (lf 57729259987013)) (node (lf 15638241477) (lf 9150593984532266614870) (lf 15638241477) (lf 15638241477)) (node (lf 3195149) (lf 1099008061853302892) (lf 3195149) (lf 3195149)))) (node (node (node (lf 11074183301) (lf 3162451) (lf 738668407435853838) (lf 11074183301)) (node (lf 16308936883) (lf 774706002963824670) (lf 16308936883) (lf 16308936883)) (node (lf 43435743043599) (lf 864790090139303988) (lf 43435743043599) (lf 43435743043599)) (node (lf 69826438291503) (lf 85221681004558) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 11745353871) (lf 3441021) (lf 101166076002340) (lf 11745353871)) (node (lf 516147) (lf 8265105202209998159902) (lf 516147) (lf 516147)) (node (lf 122609976533143) (lf 1144014369366638646) (lf 122609976533143) (lf 122609976533143)) (node (lf 69826975162423) (lf 101166076878884) (lf 69826975162423) (lf 69826975162423))) (node (node (lf 1269907) (lf 1144021519279570988) (lf 118760410644548) (lf 1269907)) (node (lf 12953575609) (lf 7895990184446622285868) (lf 12953575609) (lf 12953575609)) (node (lf 17114587295) (lf 9298276015816687157320) (lf 17114587295) (lf 17114587295)) (node (lf 9335178535360133824700) (lf 1062957274601717828) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 12416524425) (lf 112163272900684) (lf 12416524425) (lf 12416524425)) (node (lf 128107132035271) (lf 7084360467899201519662) (lf 128107132035271) (lf 128107132035271)) (node (lf 16040927463) (lf 1130481580922486792) (lf 16040927463) (lf 16040927463)) (node (lf 3359007) (lf 738665108900970504) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1171591) (lf 3473755) (lf 8560172033800502018062) (lf 1171591)) (node (lf 103916265447589) (lf 7084360459103108497438) (lf 103916265447589) (lf 103916265447589)) (node (lf 1513262256791076936) (lf 9371864822732938641460) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 16040927441) (lf 1098963530759962638) (lf 16040927441) (lf 16040927441))) (node (node (lf 5570207763) (lf 878307491057238046) (lf 1098979475154960420) (lf 5570207763)) (node (lf 2056371) (lf 8264916056523206393896) (lf 2056371) (lf 2056371)) (node (lf 778333) (lf 9298059838636526469184) (lf 778333) (lf 778333)) (node (lf 140204310192311) (lf 1098968479434702884) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 1843359) (lf 98961684070435) (lf 972886384317087812) (lf 1843359)) (node (lf 97926681115943860034904130) (lf 819749695416352812) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 827459) (lf 9371909871923351961676) (lf 827459) (lf 827459)) (node (lf 2089185) (lf 1071965573368102982) (lf 2089185) (lf 2089185))) (node (node (lf 15771984011) (lf 136352529055822) (lf 15771984011) (lf 15771984011)) (node (lf 8560262138234951729288) (lf 9297978763947629002798) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 13282196222757367775272) (lf 1130517864806744072) (lf 13282196222757367775272) (lf 13282196222757367775272)) (node (lf 3359023) (lf 7305793433487435923464) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 1106053) (lf 3375425) (lf 972858892767887372) (lf 1106053)) (node (lf 8707709974640019669132) (lf 1135024762163740739) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 51132458639373) (lf 963865983540903982) (lf 51132458639373) (lf 51132458639373)) (node (lf 9224444023324234301610) (lf 1130493675819008012) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 13624254603) (lf 3342697) (lf 7674728321559367811092) (lf 13624254603)) (node (lf 11437512784544503578646) (lf 864777995511398430) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 64327135158341) (lf 7379562420672666271798) (lf 64327135158341) (lf 64327135158341)) (node (lf 68727329415253) (lf 1044920335634071572) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 12080816260) (lf 92364211552291) (lf 1062968270321975332) (lf 12080816260)) (node (lf 16980091053) (lf 9371810772940340330536) (lf 16980091053) (lf 16980091053)) (node (lf 1810525) (lf 8265105220901695832128) (lf 1810525) (lf 1810525)) (node (lf 136905775325369) (lf 134150821412912) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 125906229436549) (lf 105558753960000) (lf 1098997069622706246) (lf 125906229436549)) (node (lf 98530627489893313900199942) (lf 9150485875051465343020) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7315726437) (lf 1144050653250650190) (lf 7315726437) (lf 7315726437)) (node (lf 3416479) (lf 138004682965102) (lf 3416479) (lf 3416479)))) (node (node (node (lf 2483134469) (lf 3293511) (lf 972885281047347212) (lf 2483134469)) (node (lf 35737416622125) (lf 7379454321087469649950) (lf 35737416622125) (lf 35737416622125)) (node (lf 121509793800333) (lf 9372062977818008420398) (lf 121509793800333) (lf 121509793800333)) (node (lf 15906676909) (lf 1130533258238197772) (lf 15906676909) (lf 15906676909))) (node (node (lf 1171471) (lf 3162487) (lf 972867689532129302) (lf 1171471)) (node (lf 106115288703145) (lf 9371864810638310735902) (lf 106115288703145) (lf 106115288703145)) (node (lf 12618104419007622332438) (lf 8265060179407863906358) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 1135041812513980596) (lf 891797948437413910) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 819742003734659206) (lf 900814488306475052) (lf 936857579513495600) (lf 819742003734659206)) (node (lf 12819292319) (lf 1008898681950814248) (lf 12819292319) (lf 12819292319)) (node (lf 6510338127) (lf 1144024264971239496) (lf 6510338127) (lf 6510338127)) (node (lf 1007723) (lf 138004682702958) (lf 1007723) (lf 1007723))) (node (node (lf 126455515512966) (lf 109956397858851) (lf 126455515512966) (lf 126455515512966)) (node (lf 57729259986953) (lf 1008900880974118956) (lf 57729259986953) (lf 57729259986953)) (node (lf 15906676901) (lf 9372081014206750490710) (lf 15906676901) (lf 15906676901)) (node (lf 3162383) (lf 1099009161364930670) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1105927) (lf 3375445) (lf 7674584203072756809742) (lf 1105927)) (node (lf 1089971177462849682) (lf 9297933719155262193694) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 100949364644900102929465414) (lf 9298023803242437673012) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 13503516619794991923246) (lf 1130511268139532302) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 9597722761) (lf 3359103) (lf 118758262046756) (lf 9597722761)) (node (lf 11585104751533025017898) (lf 9150593953745941037086) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 9076798002144061571222) (lf 9371909859828724056118) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 113038991888536552793096246) (lf 891802896575283236) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 156136825651220) (lf 878307492130979886) (lf 1044943977549987910) (lf 156136825651220)) (node (lf 1581241) (lf 9371729710346070769708) (lf 1581241) (lf 1581241)) (node (lf 193520556818524) (lf 1008918473160114252) (lf 193520556818524) (lf 193520556818524)) (node (lf 14093884496544902529118) (lf 1098986071620747332) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 128105521160357) (lf 1008918479804039244) (lf 128105521160357) (lf 128105521160357)) (node (lf 128106595147913) (lf 7896017207143898185774) (lf 128106595147913) (lf 128106595147913)) (node (lf 16040911047) (lf 1130485978969063432) (lf 16040911047) (lf 16040911047)) (node (lf 3490079) (lf 972867688592605192) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1630343) (lf 3408225) (lf 1071975468100337678) (lf 1630343)) (node (lf 134702591025317) (lf 7896017198347805163550) (lf 134702591025317) (lf 134702591025317)) (node (lf 14027432137) (lf 1135006070466002996) (lf 14027432137) (lf 14027432137)) (node (lf 1941713) (lf 698140415546802196) (lf 1941713) (lf 1941713))) (node (node (lf 12013707411) (lf 107212987547678) (lf 8560172045895129923620) (lf 12013707411)) (node (lf 9224227824150015983770) (lf 7527055300772736909352) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 12765696389844770111562) (lf 7896125303430559924288) (lf 12765696389844770111562) (lf 12765696389844770111562)) (node (lf 9372063017957968232630) (lf 12349300784) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 352291) (lf 1008913530995081268) (lf 972891881875308612) (lf 352291)) (node (lf 97926681115943859833552900) (lf 9150404810258172526636) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 843811) (lf 9298276018015710412876) (lf 843811) (lf 843811)) (node (lf 16980582593) (lf 118761215713360) (lf 16980582593) (lf 16980582593))) (node (node (lf 59926403964941) (lf 139651063988302) (lf 59926403964941) (lf 59926403964941)) (node (lf 5302231115) (lf 864786791604420654) (lf 5302231115) (lf 5302231115)) (node (lf 15638257833) (lf 1130531058946473992) (lf 15638257833) (lf 15638257833)) (node (lf 3211569) (lf 7674737322161552801800) (lf 3211569) (lf 3211569))))) (node (node (node (node (lf 1204359) (lf 3506497) (lf 828752500785184780) (lf 1204359)) (node (lf 61026049810447) (lf 1117015865977405536) (lf 61026049810447) (lf 61026049810447)) (node (lf 100344827885064449117683724) (lf 1144009971320078382) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 68726792429645) (lf 138001058463756) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 3020005387) (lf 3309933) (lf 972886381095862292) (lf 3020005387)) (node (lf 12819308727) (lf 9298023791147809767454) (lf 12819308727) (lf 12819308727)) (node (lf 12544308438262509879364) (lf 7896071254737473241142) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 66528305913909) (lf 1071941933398343700) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 3691241495) (lf 1008898681950502947) (lf 8781695104366632828964) (lf 3691241495)) (node (lf 4362592303) (lf 7896107275837910876200) (lf 4362592303) (lf 4362592303)) (node (lf 794717) (lf 9150593972437638709312) (lf 794717) (lf 794717)) (node (lf 136905641238745) (lf 107764488822852) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 1026919682362613892) (lf 963877535526600768) (lf 1044953874765250640) (lf 1026919682362613892)) (node (lf 118210990497927) (lf 918828887621337132) (lf 118210990497927) (lf 118210990497927)) (node (lf 7852630117) (lf 1135024762163740756) (lf 7852630117) (lf 7852630117)) (node (lf 3547567) (lf 1130533264412213352) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4630814725) (lf 3457357) (lf 1044953870201847820) (lf 4630814725)) (node (lf 1369129474381430828) (lf 8264898036627138740254) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 8117504253868195217548) (lf 7527091336166825705524) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 139104127590573) (lf 1130537656284774412) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 43432789794823) (lf 3424633) (lf 118759605059606) (lf 43432789794823)) (node (lf 864792845495992488) (lf 1116979577060179998) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 122610110881991) (lf 100061195911222) (lf 122610110881991) (lf 122610110881991)) (node (lf 69827109511271) (lf 138003206029334) (lf 69827109511271) (lf 69827109511271))) (node (node (lf 963870386419851398) (lf 107213927071788) (lf 118761215098928) (lf 963870386419851398)) (node (lf 17114325151) (lf 9298167911833444024360) (lf 17114325151) (lf 17114325151)) (node (lf 8523604055) (lf 1135017065582329928) (lf 8523604055) (lf 8523604055)) (node (lf 2056427) (lf 891820488761327684) (lf 2056427) (lf 2056427))) (node (node (lf 26940786647049) (lf 109956800512067) (lf 26940786647049) (lf 26940786647049)) (node (lf 57729796874249) (lf 9298122878036193493036) (lf 57729796874249) (lf 57729796874249)) (node (lf 9003074085041038983332) (lf 9372081032898448162936) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3424537) (lf 972854494452875272) (lf 3424537) (lf 3424537)))) (node (node (node (lf 1543626759) (lf 3359063) (lf 8781388847497343172622) (lf 1543626759)) (node (lf 11363464594523139899412) (lf 7084333437505344225310) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 1712209) (lf 9298059832039456702516) (lf 1712209) (lf 1712209)) (node (lf 16040911023) (lf 1130517865209397262) (lf 16040911023) (lf 16040911023))) (node (node (lf 14026924169) (lf 3473791) (lf 1098968476816900132) (lf 14026924169)) (node (lf 1548443) (lf 9372062969021915398174) (lf 1548443) (lf 1548443)) (node (lf 123709622509769) (lf 9298276005921082507318) (lf 123709622509769) (lf 123709622509769)) (node (lf 136905775440087) (lf 118758262923300) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 1288081172555022350) (lf 107214061338670) (lf 127557845844072) (lf 1288081172555022350)) (node (lf 614467) (lf 810742496161595436) (lf 614467) (lf 614467)) (node (lf 1843423) (lf 963882476215369804) (lf 1843423) (lf 1843423)) (node (lf 9408965512754617893054) (lf 936857584546742342) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 1400875) (lf 1144026468625399884) (lf 1400875) (lf 1400875)) (node (lf 119310502109321) (lf 9371756733043346669614) (lf 119310502109321) (lf 119310502109321)) (node (lf 1892551) (lf 137997836484616) (lf 1892551) (lf 1892551)) (node (lf 3227941) (lf 936823494652854280) (lf 3227941) (lf 3227941)))) (node (node (node (lf 4899282953) (lf 3514795) (lf 7231862348601457147924) (lf 4899282953)) (node (lf 134702859460757) (lf 9371756724247253647390) (lf 134702859460757) (lf 134702859460757)) (node (lf 15101206729) (lf 1116991671688134708) (lf 15101206729) (lf 15101206729)) (node (lf 7986913395) (lf 137998641790996) (lf 7986913395) (lf 7986913395))) (node (node (lf 7748434236364146507923) (lf 1008893184392585246) (lf 972886382169604132) (lf 7748434236364146507923)) (node (lf 532541) (lf 7379508369780556333096) (lf 532541) (lf 532541)) (node (lf 2056413) (lf 9371864829330008408128) (lf 2056413) (lf 2056413)) (node (lf 2039929) (lf 108862053597232) (lf 2039929) (lf 2039929))) (node (node (lf 88253503491431971867082756) (lf 878307492667850806) (lf 9002947964452679057476) (lf 88253503491431971867082756)) (node (lf 125907840311429) (lf 7527136367765052981292) (lf 125907840311429) (lf 125907840311429)) (node (lf 1892581) (lf 123151745450062) (lf 1892581) (lf 1892581)) (node (lf 2040001) (lf 1062963871671484496) (lf 2040001) (lf 2040001))) (node (node (lf 59926403915789) (lf 123151745450051) (lf 59926403915789) (lf 59926403915789)) (node (lf 15772262603) (lf 9298023799943902789678) (lf 15772262603) (lf 15772262603)) (node (lf 16712016073) (lf 1130534357481406472) (lf 16712016073) (lf 16712016073)) (node (lf 3277107) (lf 8781541966586139164680) (lf 3277107) (lf 3277107))))) (node (node (node (node (lf 1597587) (lf 3195205) (lf 972867688861040652) (lf 1597587)) (node (lf 11142328850567594852366) (lf 1144037463741677664) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 130305886871749) (lf 1144009971320127534) (lf 130305886871749) (lf 130305886871749)) (node (lf 13429788191944845590572) (lf 1130512367516958732) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 9887797121270128132100) (lf 3244399) (lf 1044953870738718740) (lf 9887797121270128132100)) (node (lf 12282388631) (lf 9150485867354883948574) (lf 12282388631) (lf 12282388631)) (node (lf 1761367) (lf 9371810780636921724982) (lf 1761367) (lf 1761367)) (node (lf 139104664576181) (lf 1107970730417373204) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 47832447049751) (lf 1144021519011135528) (lf 114361557975088) (lf 47832447049751)) (node (lf 8523341879) (lf 9371846801737359360040) (lf 8523341879) (lf 8523341879)) (node (lf 8389369933) (lf 9372062987713613070400) (lf 8389369933) (lf 8389369933)) (node (lf 16712016057) (lf 114361558589520) (lf 16712016057) (lf 16712016057))) (node (node (lf 15503581353) (lf 1116999922857476160) (lf 1108004269548552272) (lf 15503581353)) (node (lf 8486466154191170060422) (lf 9298077842039919706156) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7852564517) (lf 1144037459110920276) (lf 7852564517) (lf 7852564517)) (node (lf 3227913) (lf 1130537662458789992) (lf 3227913) (lf 3227913)))) (node (node (node (lf 13221568645) (lf 3178833) (lf 828743704826249230) (lf 13221568645)) (node (lf 3691421747) (lf 6715389548831227346974) (lf 3691421747) (lf 3691421747)) (node (lf 8707854109071898083468) (lf 9371765743541136310324) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1957999) (lf 698140415144149006) (lf 1957999) (lf 1957999))) (node (node (lf 9961593105864873598982) (lf 3219847) (lf 1044953870872936470) (lf 9961593105864873598982)) (node (lf 1116998273120764072) (lf 1008893184392724510) (lf 1116998273120764072) (lf 1116998273120764072)) (node (lf 119311441649815) (lf 1144014369366589494) (lf 119311441649815) (lf 119311441649815)) (node (lf 66528440148023) (lf 1071941933532561430) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 18790662164) (lf 1008913530458210348) (lf 135254426697776) (lf 18790662164)) (node (lf 175926223028284) (lf 7379481350381815316524) (lf 175926223028284) (lf 175926223028284)) (node (lf 8523603999) (lf 9371909869724328706120) (lf 8523603999) (lf 8523603999)) (node (lf 14020088513050675216444) (lf 118760410406980) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 1333122667527872548) (lf 1117002671837872200) (lf 1333122667527872548) (lf 1333122667527872548)) (node (lf 119310502125765) (lf 9371954890327439704108) (lf 119310502125765) (lf 119310502125765)) (node (lf 7047274567) (lf 108862054031430) (lf 7047274567) (lf 7047274567)) (node (lf 3440925) (lf 7305577260705321746440) (lf 3440925) (lf 3440925)))) (node (node (node (lf 10134560903) (lf 3539287) (lf 118759604994062) (lf 10134560903)) (node (lf 134702591025331) (lf 9150368773764572102686) (lf 134702591025331) (lf 134702591025331)) (node (lf 53331750395977) (lf 7896125296833490157620) (lf 53331750395977) (lf 53331750395977)) (node (lf 16040960233) (lf 1062934733740933134) (lf 16040960233) (lf 16040960233))) (node (node (lf 1712269) (lf 13086916643) (lf 936849888569327652) (lf 1712269)) (node (lf 1564827) (lf 7084324435803647606824) (lf 1564827) (lf 1564827)) (node (lf 136354476007638) (lf 900825484228100160) (lf 136354476007638) (lf 136354476007638)) (node (lf 140204310421687) (lf 1062939682415673380) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 14966579351) (lf 1144021519413788718) (lf 1099005864776204392) (lf 14966579351)) (node (lf 1663171) (lf 9297969755648862617644) (lf 1663171) (lf 1663171)) (node (lf 1843417) (lf 1144026463994544204) (lf 1843417) (lf 1843417)) (node (lf 17114833089) (lf 1044943975603830854) (lf 17114833089) (lf 17114833089))) (node (node (lf 11611234443) (lf 117660831105102) (lf 11611234443) (lf 11611234443)) (node (lf 128107668906121) (lf 819750795330633774) (lf 128107668906121) (lf 128107668906121)) (node (lf 13282196222757368004680) (lf 1130511267736879112) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3244331) (lf 891813890416492552) (lf 3244331) (lf 3244331)))) (node (node (node (lf 13490004101) (lf 3228003) (lf 101165002260500) (lf 13490004101)) (node (lf 9002857885867424759956) (lf 819741999237611550) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 5839167571) (lf 9150548929844295155764) (lf 5839167571) (lf 5839167571)) (node (lf 16577896691) (lf 882790749048438804) (lf 16577896691) (lf 16577896691))) (node (node (lf 434197) (lf 1135014319085289502) (lf 9002902910864219226148) (lf 434197)) (node (lf 8389107765) (lf 9371756729744811786280) (lf 8389107765) (lf 8389107765)) (node (lf 2056415) (lf 1116998268757852224) (lf 2056415) (lf 2056415)) (node (lf 16712130805) (lf 14496784432) (lf 16712130805) (lf 16712130805))) (node (node (lf 99517413531813) (lf 100061195821110) (lf 1098997069488488516) (lf 99517413531813)) (node (lf 1026930679425286276) (lf 8265006130714777223212) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1925351) (lf 1008923970718318670) (lf 1925351) (lf 1925351)) (node (lf 3187075) (lf 1130537660848177232) (lf 3187075) (lf 3187075))) (node (node (lf 90673421238057828838834188) (lf 136352529055828) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 1679437) (lf 918829986730311726) (lf 1679437) (lf 1679437)) (node (lf 9150634525732254580904) (lf 1130538755527983112) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3424565) (lf 8781587002582412951560) (lf 3424565) (lf 3424565)))))) (node (node (node (node (node (lf 90119) (lf 3391803) (lf 9076861008551869251592) (lf 90119)) (node (lf 1062952877763674276) (lf 139651063988308) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 44535388872717) (lf 9298077843139431333934) (lf 44535388872717) (lf 44535388872717)) (node (lf 15906726059) (lf 698140415009931276) (lf 15906726059) (lf 15906726059))) (node (node (lf 1006739467) (lf 3211625) (lf 118759605043220) (lf 1006739467)) (node (lf 65424633258007) (lf 9371765731446508404766) (lf 65424633258007) (lf 65424633258007)) (node (lf 14430134419) (lf 9371954894725486215220) (lf 14430134419) (lf 14430134419)) (node (lf 9224480056519836713138) (lf 1130517865612050452) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10000416900) (lf 900812289282998307) (lf 9002947946860493013028) (lf 10000416900)) (node (lf 12953559213) (lf 7379562412976084877352) (lf 12953559213) (lf 12953559213)) (node (lf 2056395) (lf 1116998268757901376) (lf 2056395) (lf 2056395)) (node (lf 16712130745) (lf 138004547862576) (lf 16712130745) (lf 16712130745))) (node (node (lf 99517413499013) (lf 918841539252813888) (lf 1044953874094161990) (lf 99517413499013)) (node (lf 47834057990151) (lf 900814488709169196) (lf 47834057990151) (lf 47834057990151)) (node (lf 1990851) (lf 1135030259721961550) (lf 1990851) (lf 1990851)) (node (lf 3318163) (lf 129756868862060) (lf 3318163) (lf 3318163)))) (node (node (node (lf 2483101701) (lf 3211591) (lf 1062950676525318156) (lf 2483101701)) (node (lf 16040452239) (lf 1144052852273938499) (lf 16040452239) (lf 16040452239)) (node (lf 114912724033677) (lf 9298167915131978907694) (lf 114912724033677) (lf 114912724033677)) (node (lf 139104127639725) (lf 1044920335097200652) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 13758734477) (lf 3178869) (lf 7231862349700968775702) (lf 13758734477)) (node (lf 136901614297269) (lf 8265060166213724373022) (lf 136901614297269) (lf 136901614297269)) (node (lf 65426780905495) (lf 918834384776822838) (lf 65426780905495) (lf 65426780905495)) (node (lf 9298276040563618513076) (lf 138001058545686) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 118208171532423) (lf 819749693805658147) (lf 936856480001851440) (lf 118208171532423)) (node (lf 12953575599) (lf 9298077839840896450600) (lf 12953575599) (lf 12953575599)) (node (lf 138553499295948) (lf 9150503904843137646664) (lf 138553499295948) (lf 138553499295948)) (node (lf 1024123) (lf 129754721378412) (lf 1024123) (lf 1024123))) (node (node (lf 15503646895) (lf 1144021520621748288) (lf 9076861061328427384936) (lf 15503646895)) (node (lf 40136939708425) (lf 1116987273641574444) (lf 40136939708425) (lf 40136939708425)) (node (lf 15638241445) (lf 9371954913417183887446) (lf 15638241445) (lf 15638241445)) (node (lf 3244301) (lf 1130537662727225452) (lf 3244301) (lf 3244301)))) (node (node (node (lf 13221666949) (lf 3227987) (lf 828752500919402510) (lf 13221666949)) (node (lf 12282388627) (lf 7895981169550786134046) (lf 12282388627) (lf 12282388627)) (node (lf 61028197556239) (lf 7896071253637961613364) (lf 61028197556239) (lf 61028197556239)) (node (lf 69826438094895) (lf 137998239137806) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 96217938911371) (lf 3473789) (lf 882795691481890852) (lf 96217938911371)) (node (lf 516139) (lf 9150548917749667250206) (lf 516139) (lf 516139)) (node (lf 135804116066455) (lf 8265105215404137693238) (lf 135804116066455) (lf 135804116066455)) (node (lf 69826975031351) (lf 138001058660388) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 1269899) (lf 810743593928343587) (lf 1044942878038360132) (lf 1269899)) (node (lf 12953559225) (lf 8264925065921484406828) (lf 12953559225) (lf 12953559225)) (node (lf 1843297) (lf 9372081006510169096264) (lf 1843297) (lf 1843297)) (node (lf 2089087) (lf 1130533261996294212) (lf 2089087) (lf 2089087))) (node (node (lf 15637881001) (lf 112163272949836) (lf 15637881001) (lf 15637881001)) (node (lf 114912455614601) (lf 7527082325669036064814) (lf 114912455614601) (lf 114912455614601)) (node (lf 15638257863) (lf 698139315229851656) (lf 15638257863) (lf 15638257863)) (node (lf 3408159) (lf 828752500516749320) (lf 3408159) (lf 3408159)))) (node (node (node (lf 13355835527) (lf 3490139) (lf 972886380693209102) (lf 13355835527)) (node (lf 103916265447573) (lf 7527082316872943042590) (lf 103916265447573) (lf 103916265447573)) (node (lf 1513262256791060552) (lf 98961684283444) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 1958097) (lf 1130537656418992142) (lf 1958097) (lf 1958097))) (node (node (lf 3422740499) (lf 900827138461597726) (lf 7305793448880598712356) (lf 3422740499)) (node (lf 1400987) (lf 9150359772062875484200) (lf 1400987) (lf 1400987)) (node (lf 761939) (lf 9371846814931498893376) (lf 761939) (lf 761939)) (node (lf 135805189939383) (lf 1130537657895387172) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 1843393) (lf 107214463991860) (lf 8560181070686570725444) (lf 1843393)) (node (lf 97926090784102505085681668) (lf 819749695819005996) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 827427) (lf 9150593979034708475980) (lf 827427) (lf 827427)) (node (lf 2089153) (lf 1130534361642156102) (lf 2089153) (lf 2089153))) (node (node (lf 1053937981860438154) (lf 138546787237955) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 8560262142083443769480) (lf 9371765740242601426990) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 13282196222757233557544) (lf 118757658787848) (lf 13282196222757233557544) (lf 13282196222757233557544)) (node (lf 3457327) (lf 7674728314962298044424) (lf 3457327) (lf 3457327))))) (node (node (node (node (lf 1204357) (lf 3408193) (lf 6051207673089068548108) (lf 1204357)) (node (lf 1062952877763625100) (lf 1135024766928781398) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 59928551661581) (lf 1008901980485697582) (lf 59928551661581) (lf 59928551661581)) (node (lf 1941613) (lf 85221546786828) (lf 1941613) (lf 1941613))) (node (node (lf 11476787339) (lf 3178861) (lf 972885281584218132) (lf 11476787339)) (node (lf 1396180759362289686) (lf 7896071241543333707806) (lf 1396180759362289686) (lf 1396180759362289686)) (node (lf 46734814781461) (lf 7527136373262611120182) (lf 46734814781461) (lf 46734814781461)) (node (lf 68727597867109) (lf 1130531059751780372) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 1237015) (lf 107213658636328) (lf 1071975469576732708) (lf 1237015)) (node (lf 1135012671898681516) (lf 7527172394363048755240) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 6510321749) (lf 9150548936441364922432) (lf 6510321749) (lf 6510321749)) (node (lf 16712114409) (lf 138005084799024) (lf 16712114409) (lf 16712114409))) (node (node (lf 810742502202318980) (lf 107215269298240) (lf 8707908146763358076998) (lf 810742502202318980)) (node (lf 98531217785703672605851654) (lf 9298059827641410191404) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7852597349) (lf 1144052852273938510) (lf 7852597349) (lf 7852597349)) (node (lf 3449251) (lf 138005085618292) (lf 3449251) (lf 3449251)))) (node (node (node (lf 4630618117) (lf 3342663) (lf 972886380558991372) (lf 4630618117)) (node (lf 35737416622121) (lf 7527028273677414498334) (lf 35737416622121) (lf 35737416622121)) (node (lf 130305886822541) (lf 9372080992216517935150) (lf 130305886822541) (lf 130305886822541)) (node (lf 16980484301) (lf 1071941932861472780) (lf 16980484301) (lf 16980484301))) (node (node (lf 25840603750411) (lf 3252619) (lf 8560027923010472411158) (lf 25840603750411)) (node (lf 136902151184565) (lf 86867056377886) (lf 136902151184565) (lf 136902151184565)) (node (lf 12618104422856248573974) (lf 9150503894947532996662) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 1135043461982748852) (lf 1130512368188047382) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 963857191810515078) (lf 900827139401121836) (lf 118760543928368) (lf 963857191810515078)) (node (lf 17114325175) (lf 1134999473396285480) (lf 17114325175) (lf 17114325175)) (node (lf 8523620447) (lf 963880277192114248) (lf 8523620447) (lf 8523620447)) (node (lf 2072827) (lf 138005085356148) (lf 2072827) (lf 2072827))) (node (node (lf 126456052383878) (lf 109956397858883) (lf 126456052383878) (lf 126456052383878)) (node (lf 57729796874309) (lf 1144008871808499756) (lf 57729796874309) (lf 57729796874309)) (node (lf 16443547845) (lf 9298276029010826690656) (lf 16443547845) (lf 16443547845)) (node (lf 3211535) (lf 1130537662861443182) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1006706695) (lf 3391829) (lf 972867688995258382) (lf 1006706695)) (node (lf 1482805) (lf 9371720695450234617886) (lf 1482805) (lf 1482805)) (node (lf 100948774286038799349235726) (lf 9371810779537410097204) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 17114718443) (lf 891797947900542990) (lf 17114718443) (lf 17114718443))) (node (node (lf 1171597) (lf 3383707) (lf 1044925280483147812) (lf 1171597)) (node (lf 1564861) (lf 9298167906335885885470) (lf 1564861) (lf 1564861)) (node (lf 9076770979996205891734) (lf 9150593966940080570422) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 136905775538391) (lf 1130512369127571492) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 156136825651212) (lf 918841538044854318) (lf 118761215950928) (lf 156136825651212)) (node (lf 1597507) (lf 6715425585324827770924) (lf 1597507) (lf 1597507)) (node (lf 1585320401457348688) (lf 1117004865827618892) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 14093884496544902398014) (lf 1130537660042870852) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 128104447385737) (lf 1117004865827602467) (lf 128104447385737) (lf 128104447385737)) (node (lf 119311039013061) (lf 8264952088618760306734) (lf 119311039013061) (lf 119311039013061)) (node (lf 1958119) (lf 738675560167014408) (lf 1958119) (lf 1958119)) (node (lf 3522847) (lf 101164196954120) (lf 3522847) (lf 3522847)))) (node (node (node (lf 1122313) (lf 3440993) (lf 9076861011850404134926) (lf 1122313)) (node (lf 134702591025301) (lf 8264952079822667284510) (lf 134702591025301) (lf 134702591025301)) (node (lf 15101206733) (lf 1144013269854961716) (lf 15101206733) (lf 15101206733)) (node (lf 1908945) (lf 738675560972320788) (lf 1908945) (lf 1908945))) (node (node (lf 14161191059) (lf 86867056025630) (lf 8781532974780047196196) (lf 14161191059)) (node (lf 1548349) (lf 8264925063722461151272) (lf 1548349) (lf 1548349)) (node (lf 1827037) (lf 8265060184905422045248) (lf 1827037) (lf 1827037)) (node (lf 9150697582724241866934) (lf 16845832240) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 417827) (lf 1135006070465912884) (lf 8560226106682844512324) (lf 417827)) (node (lf 125907840344261) (lf 9297978762848117375020) (lf 125907840344261) (lf 125907840344261)) (node (lf 942187) (lf 9372062994310682837068) (lf 942187) (lf 942187)) (node (lf 2072801) (lf 138003206504528) (lf 2072801) (lf 2072801))) (node (node (lf 26941055082509) (lf 117653516222499) (lf 26941055082509) (lf 26941055082509)) (node (lf 7181295691) (lf 7896071250339426730030) (lf 7181295691) (lf 7181295691)) (node (lf 16712016101) (lf 1062934733338279944) (lf 16712016101) (lf 16712016101)) (node (lf 3244337) (lf 972886380290555912) (lf 3244337) (lf 3244337))))) (node (node (node (node (lf 1597575) (lf 3522881) (lf 7231862344203410636812) (lf 1597575)) (node (lf 11142112670088899674126) (lf 1135030259721961539) (lf 11142112670088899674126) (lf 11142112670088899674126)) (node (lf 100344827939109294114947084) (lf 1008901980485746734) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 68726792429613) (lf 882790748511567884) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 5167489035) (lf 3342701) (lf 972891878654083092) (lf 5167489035)) (node (lf 12416639127) (lf 9371810767442782191646) (lf 12416639127) (lf 12416639127)) (node (lf 12544200348022960848916) (lf 8265006136212335362102) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 68727329169461) (lf 1130534358286712852) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 5838725143) (lf 1008913530189774888) (lf 9076843009546522525732) (lf 5838725143)) (node (lf 4362592287) (lf 8265042157312772997160) (lf 4362592287) (lf 4362592287)) (node (lf 6241820749) (lf 9298167925027583557696) (lf 6241820749) (lf 6241820749)) (node (lf 136905641238713) (lf 138001864130628) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 1026919682631049348) (lf 1008911876090257472) (lf 1062968273274765392) (lf 1026919682631049348)) (node (lf 1035945575462789314) (lf 7896125292435443646508) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 7315693637) (lf 1144031961552699476) (lf 7315693637) (lf 7315693637)) (node (lf 3383707) (lf 1071984265065775208) (lf 3383707) (lf 3383707)))) (node (node (node (lf 9463472261) (lf 3490125) (lf 1062968268711362572) (lf 9463472261)) (node (lf 1369129474381430824) (lf 9371702681051725103134) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 8707800064226900869260) (lf 7896026217641687826484) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 130307497500845) (lf 1107970729880502284) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 43433863667727) (lf 3449251) (lf 972885281718435862) (lf 43433863667727)) (node (lf 1116998273120780468) (lf 1134993975838097438) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 135804653084887) (lf 1008906378532208694) (lf 135804653084887) (lf 135804653084887)) (node (lf 69827109511255) (lf 1044920335768289302) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 7896026205551422750854) (lf 107213927120940) (lf 1044949469739221040) (lf 7896026205551422750854)) (node (lf 1581121) (lf 9371954888128416448552) (lf 1581121) (lf 1581121)) (node (lf 6376054815) (lf 1144024264971288648) (lf 6376054815) (lf 6376054815)) (node (lf 2072701) (lf 1130512371275055172) (lf 2072701) (lf 2072701))) (node (node (lf 57727649128485) (lf 109964249694280) (lf 57727649128485) (lf 57727649128485)) (node (lf 12101532530700077023300) (lf 9371909854331165917228) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 1892455) (lf 85221278965768) (lf 1892455) (lf 1892455)) (node (lf 3522841) (lf 7674485120582419595272) (lf 3522841) (lf 3522841)))) (node (node (node (lf 4764852231) (lf 3408215) (lf 9002749776382260445198) (lf 4764852231)) (node (lf 11363716799950764785684) (lf 783713202218582046) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 44535523156041) (lf 9371846808334429126708) (lf 44535523156041) (lf 44535523156041)) (node (lf 17114718383) (lf 118757658837006) (lf 17114718383) (lf 17114718383))) (node (node (lf 1712271) (lf 3506559) (lf 1107975676205858852) (lf 1712271)) (node (lf 2056381) (lf 9372080983420424912926) (lf 2056381) (lf 2056381)) (node (lf 136903762043081) (lf 9372080996614564446262) (lf 136903762043081) (lf 136903762043081)) (node (lf 136905775440055) (lf 138003206144036) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 1288081174635470870) (lf 1008913530592428078) (lf 130856380727406) (lf 1288081174635470870)) (node (lf 680003) (lf 810742496564248620) (lf 680003) (lf 680003)) (node (lf 1843421) (lf 1008918473160163404) (lf 1843421) (lf 1843421)) (node (lf 17114833145) (lf 1130517868967493702) (lf 17114833145) (lf 17114833145))) (node (node (lf 3154485291) (lf 5637783619) (lf 3154485291) (lf 3154485291)) (node (lf 128106595131529) (lf 7084369475098456277038) (lf 128106595131529) (lf 128106595131529)) (node (lf 1908841) (lf 101165472743432) (lf 1908841) (lf 1908841)) (node (lf 3309861) (lf 118756382998536) (lf 3309861) (lf 3309861)))) (node (node (node (lf 9740205152082650513412) (lf 3539297) (lf 7305649324896429572116) (lf 9740205152082650513412)) (node (lf 134702322458773) (lf 7379517371482252951582) (lf 134702322458773) (lf 134702322458773)) (node (lf 1712329) (lf 1135006070466052148) (lf 1712329) (lf 1712329)) (node (lf 7852679251) (lf 101165472841748) (lf 7852679251) (lf 7852679251))) (node (node (lf 1220629) (lf 1008913529518686238) (lf 8560181053094384680996) (lf 1220629)) (node (lf 8389140541) (lf 810740297540993064) (lf 8389140541) (lf 8389140541)) (node (lf 1810587) (lf 105558754050112) (lf 1810587) (lf 1810587)) (node (lf 66528440393833) (lf 138001997414448) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 88255274378863047984037892) (lf 900827140072210486) (lf 9076734940747651481668) (lf 88255274378863047984037892)) (node (lf 1026932878649893058) (lf 864785691690139692) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 1925349) (lf 136347495596110) (lf 1925349) (lf 1925349)) (node (lf 1843393) (lf 1130533262801600592) (lf 1843393) (lf 1843393))) (node (node (lf 90671650296583557193433100) (lf 123158389325908) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 13758980235) (lf 9371810776238875213870) (lf 13758980235) (lf 13758980235)) (node (lf 16712016041) (lf 1098963530357309448) (lf 16712016041) (lf 16712016041)) (node (lf 3309875) (lf 972891877848776712) (lf 3309875) (lf 3309875))))) (node (node (node (node (lf 873778601320824964) (lf 3227973) (lf 8560027917512914272268) (lf 873778601320824964)) (node (lf 11745452175) (lf 1135043453861691459) (lf 11745452175) (lf 11745452175)) (node (lf 112713566560397) (lf 9150548926545760272430) (lf 112713566560397) (lf 112713566560397)) (node (lf 13429720636300764741676) (lf 936833944040112140) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 11610988683) (lf 3285391) (lf 1098997066267262996) (lf 11610988683)) (node (lf 16577388695) (lf 9371846796239801221150) (lf 16577388695) (lf 16577388695)) (node (lf 65426781003847) (lf 900819986267308086) (lf 65426781003847) (lf 65426781003847)) (node (lf 139104933028021) (lf 738675561106538518) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 100615985488019) (lf 783720896249823267) (lf 14497022000) (lf 100615985488019)) (node (lf 4228243487) (lf 918826688598081576) (lf 4228243487) (lf 4228243487)) (node (lf 761933) (lf 9372081002112122585152) (lf 761933) (lf 761933)) (node (lf 16711884985) (lf 138002669437008) (lf 16711884985) (lf 16711884985))) (node (node (lf 12282306695) (lf 1135012667535679552) (lf 9076861048134287851600) (lf 12282306695)) (node (lf 1035945575395639430) (lf 9371864818334892130348) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 6778560549) (lf 1135043453861691476) (lf 6778560549) (lf 6778560549)) (node (lf 3293449) (lf 1108013062084804712) (lf 3293449) (lf 3293449)))) (node (node (node (lf 10000375941) (lf 3211601) (lf 7674512145478718750734) (lf 10000375941)) (node (lf 92487031301390908245950482) (lf 7084324430306089467934) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 61028331806791) (lf 7379562419573154644020) (lf 61028331806791) (lf 61028331806791)) (node (lf 69826438324303) (lf 1130485979371716622) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 10671480971) (lf 3375485) (lf 1071975468637208598) (lf 10671480971)) (node (lf 516157) (lf 1116979577060229150) (lf 516157) (lf 516157)) (node (lf 135804250415255) (lf 1008906378532257846) (lf 135804250415255) (lf 135804250415255)) (node (lf 69826975260759) (lf 1130534358420930582) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 18790662152) (lf 1116987273641484332) (lf 1108015258624950320) (lf 18790662152)) (node (lf 1441187619047702576) (lf 7527055302971760164908) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 15101321431) (lf 9150593976835685220424) (lf 15101321431) (lf 15101321431)) (node (lf 14020088513050138345532) (lf 138003206406212) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 12416524453) (lf 1135017070347386952) (lf 12416524453) (lf 12416524453)) (node (lf 128106595147973) (lf 9298276000423524368428) (lf 128106595147973) (lf 128106595147973)) (node (lf 7986864231) (lf 698134917183275016) (lf 7986864231) (lf 7986864231)) (node (lf 3473693) (lf 7674512142180183867400) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1122439) (lf 3359067) (lf 7305793436785970806798) (lf 1122439)) (node (lf 99517816152213) (lf 9297942726354516951070) (lf 99517816152213) (lf 99517816152213)) (node (lf 12396644407632502292552) (lf 8265060178308352278580) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 1958125) (lf 1130533258372415502) (lf 1958125) (lf 1958125))) (node (node (lf 1712265) (lf 878296495940796446) (lf 118759605174308) (lf 1712265)) (node (lf 2056383) (lf 7379472340983537303592) (lf 2056383) (lf 2056383)) (node (lf 136354006221000) (lf 7896107289032050409536) (lf 136354006221000) (lf 136354006221000)) (node (lf 135805995245751) (lf 1130533259848810532) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 14966579343) (lf 864790088797028387) (lf 1108013064030961768) (lf 14966579343)) (node (lf 1728707) (lf 9371756731943835041836) (lf 1728707) (lf 1728707)) (node (lf 1843409) (lf 8265105227498765598796) (lf 1843409) (lf 1843409)) (node (lf 2089209) (lf 1130531063107223622) (lf 2089209) (lf 2089209))) (node (node (lf 15772000427) (lf 123151745400899) (lf 15772000427) (lf 15772000427)) (node (lf 8560262142083443769540) (lf 7896026214343152943150) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 13282196222757368004648) (lf 891797947497889800) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3309867) (lf 936849886690279432) (lf 3309867) (lf 3309867)))) (node (node (node (lf 110512261111941) (lf 3260771) (lf 118757188304916) (lf 110512261111941)) (node (lf 9002839869819446395028) (lf 7896026205547059920926) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 5704933395) (lf 9298122882434240004148) (lf 5704933395) (lf 5704933395)) (node (lf 16443662547) (lf 1130511268542185492) (lf 16443662547) (lf 16443662547))) (node (node (lf 696341) (lf 1144001175226966046) (lf 972891879727824932) (lf 696341)) (node (lf 499757) (lf 7379517376979811090472) (lf 499757) (lf 499757)) (node (lf 1826971) (lf 1135012667535769664) (lf 1826971) (lf 1826971)) (node (lf 136905775554777) (lf 16846094384) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 95119098552453) (lf 1135007169977540662) (lf 9076861041537218084932) (lf 95119098552453)) (node (lf 1026932878448541828) (lf 9150449846254446313516) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1990887) (lf 1117010363385823310) (lf 1990887) (lf 1990887)) (node (lf 3195139) (lf 1107999867945271376) (lf 3195139) (lf 3195139))) (node (node (lf 95119232770189) (lf 138546787287107) (lf 95119232770189) (lf 95119232770189)) (node (lf 59928551710789) (lf 918829987132964910) (lf 59928551710789) (lf 59928551710789)) (node (lf 7449976939) (lf 698136016963354636) (lf 7449976939) (lf 7449976939)) (node (lf 3359031) (lf 1044953869933412360) (lf 3359031) (lf 3359031)))))))
set_option maxRecDepth 524288 in
private def p36024 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x202c4178391093a137a325d1010c9619a491b4821917a21ec2b947878f0e2082456c8bb115948de91b90fea5cf171c1df92d58b4a17f291bd2d521e6440c0d990dd00a60d4c2e49237035e06b48558299052a44249598827117a207487f835325ae04e483c92e721d2228e2d288a2a5cf3b4c768836907fa103c80d803f021a041c8e5801901554b9614c81aea5c70d44014836aa5c3437439090fe8c974404334864a91470d64451522f897e48ba96fc7410d49192e880864b25aa43fa96ec7bb0f8d4b6e0f182eca5b30efc1cd5275a4ea207296ac5c706b60f241cd464ba2064404879864b21fd228e02392d48e13172491b464b80a64b5c03b87a1101620bc1a9864b22124acc85585c9246e4372325c05325ae01dc3d0880b114620bc384864b05324372325c5c90362084432585c10cc64412325c3530722127437687470ea644142ff864aa5af008401490e906b2169496ac3d306f94b4e01f9252a5a3129c33a86cca59f003400a8106a59b157426e52cb8dea12fc964c55d09c14b1e1b592c5a3ee209a961c26f02154afe41692bf0bb912e627d8432896712e4259850aa58313442f152bf90d2222a268d25b1109133e26784f909a14af6036920ca57719f42d78588a57316bc934481786b2205a95bc3a1077a178c2c890e8a56b009c011901aa567170c2538390a56321a43cf52af80ba020a38ac5a30e2a17f2956c5a30e2e17f2955c055010e002a3d8c8af0f614aa625e839ca54f003c006812c8e0319f438086ee872f0d6c1cb428380ce0e6a13fc28305a209fa952c7290a5e0c8c3a792a3a372055a8fac06d23e94a8609a8c4d06022d4209ac2f705e20bcc5ae4131826a005409846cb8b76163c33a85dd110a22ec45686ca8d5f01040c746a98d5e15e435447e3914a1f8a94fc6930d2a342294ec5bd0bc54a6e0eb821aa53316cc0cb5297865a0cc40d8529581d604ba949c80b111905de0b5802d03ea05da948c67d250d4a3e398872f0ef11bc633e86aa8ddb1bb42bf86f0a51b174c0d8528b864e20e2146c28d11a6200645b8800a5131adc66952878b961d4c37552858dd61ba414f84caa507077400f526f80a649ba1c7c353071d22a644f88a8a5030904176527f85aa0b9c102527d808e041a93dc5cf0b1149e60e285cf00be06b293bc0770fa71f4c93ac8bd0f3549ce44487ef915e1fba938d25b107949be1a9838f00ee209445d8798a4db0ed41d48de0a4d7040c3488e9a892b12544628851916e2142934c35907aa00f41be46838b121ccc341850aa4cf05ac8f7817a91830c5419d473b8a421cec3c6c8c10f1a4996436854c8e77148439d5263862a0cf2930c2f5067922d646286f90f1f1e3c45a525f86a20da292ec3530715496e45d8824a4b305ac0bb467f8e6619fa92bc3510b220ebc1b452558f4e1f5233fc67f0a15494e075810689d313a42a65251863604540ab524f863e02dc0ac524d8e521adc3a6524b8602186439f52498a9e13a619f841990e621d440a4415882a13a420c5247895621643e441098212003c0865245807616c413681cb0329490e02383788f03002c3c0877ea48318241fd439f80d60e7a91fc54f0ea248f6466886a8f6b050443784c7916e1ed21cfc35b098e17441cf523b86661d5291cc5a506ed48de14b81c7035d48d62c981768fb30d6c3ec523384920bb2918c4bd073d48be07581328eab1cc43aa521f86b6487a916c3590092007a455c3bf2435226645d88988f0f1e1c455522b9cc639842855229a446221a913c5b300920dea912c8691041488e45e87d2a443093c15b521f897a0f0c1cc521d878a486e2e392168fb312f41e1839c81db03b4176478b8f161f62048c147012148661ad8398a42f0d6c1cd520d86b6483290ac2610b621a043565213835e17242ea83e4a423148428a8bbaa40b14c429d8ba48f8b48143e247cb8c7a08a23c8c7910f951cee393873aa41f1cc40d885cf0ba61d52906c5d50735482e2e981aea41303c4096520781d604b2902c8cf10d520e60ed82288f2f14b428a844f0f2e20e2901c35b073d48061ad85d5073d47fe2ea81b0a3e718cc8f951fd83b618c410551fb903e1e9e45787a6a3f3233c41c4893915e224a8fbc8bd103947d62ea81ae8013002400085970c3e0da444988af103d21564678854a3e711ac21b483b8f7621b23c8c79110751f8646187e08f2f1e5c435854ea3e34704436485b90ea216a42cc78f10b147be41088690fad47b618391daa3d71ff445b87bca3d3207445e8886a3cf1a4c17e873ca3cb1ff445b88c4a3c70d0c46451e18126183c8ed51df8b961baa8eec8cd117d475e17d91d6a3b7076c10551d98e5e0c3431c874490f31c9c43c51d78e4e1484349873ca3ab471419e51d3901e1eee46187baa3a3471419d51cf82fa0c2410247fb91861fea8e6c35d06be142a8e5c2412393076c18482eca38f14840a651c5a382203a43cc5210e79205e2d7837c8f2b1e5440b477d8efa21e42b947e7914a1f9a3f2c8cf0fc9470e075801ea383230c46051bf901a46f646787c4a37705648dcc8d70f9b21d43e648cd919e23328dbc093041546d61848206a36715cc44288bb10f146c619f87c1919a233c40647938a5a14c455a43438f261f021a0c343057e0d028d7c51505ea05322a9c3f5086515462a984e50aa146b630682e70a15) (ReplayFast.packedGroup 6 0x12cc1b4825c8967042c87f805f2156016487983698baa0f2c90b43498b2217821a2c4ed059a4c7c43342b98ba2485a14dc061242d09a62e6921684bb042c26f90f3263a09a412e83a1074a43fc87492b9220e1bdc965425da1fe1dfc8848269263a437414d90790216137c37b9107257243a4019926900ba1bd487983531da63b4498d81c5052e209c15d82b9035206bc45e8345069209742bf85810aea15f42e7881d05da44141b481e125920ff435283fb0e8612ca3bfd0dd2586042a134d31d09be43cc08590dd21fe09a41d290e92572441c37b92c3221109a613490ca8ae34b141c74269a1564c2c83c90ff21ba038c98e86f509be43cc2de835302163b4c768931b25860714413882d221222f443486f70efe2284883834d25720af4874826900664c3c88280d301b2413480d92ab0896084c2b8864ca6174c7486e86f502160714961930b2211192e2d5864aa3970cac8e5531d89be43cc085805f263a0e841d290e9007a020c0e290dca63f21d4404530f838a017c93c85cf04420894987531981d64c6298ec4df21e616f486e931b105a21a444590ff09be49a42ee531b82164b0c88481c500be137c87985bd06a60e44959849d21560a5c0d781a90b9e4b2488252c380be0714972522f8ea61bb214dc10b0072137c02e80eb2586441c37b9109053648ba98cc29f02654c5601c9252a6270fdc21c530f835e4c1614982eca4d3042c26f858b0b2249a297ac0d302154b3601e83d5255d4b26108813102a6031482692c7089620a43d880bca56f150491d520b853e482a954c4d10bc14a761f492169f97084409881530179223614c870d0575213e2e981aa821b099c08648258e3e4b22380c8c3109d0ce68e98338896f174c14c8700891719fc28580f30915042e08590ca86d70d441b5437d80d20a7c946410ba1fe042c38f90dc8217042c1ad90ff1f96137c25b83a1076643a441284bd215604e483c804706fa15d49679216904b43fc25b83a1259112de08590ff1f964a7483c84b7097a4bd225bcfcb21fe12dc085929d20f24374412802509be06ec09c90ab25924aa48848077111a1e82954c06b0ba24aa414d8347057204cc38080f105012236405888d25994a7608590ff096e3f2c26f81bb21ba4c1425d84bd221242ac2dd805126162c6494e92b6a617137c37b910704de0d3415e5305a52e042a966c4df03764c1294ed30f077a43a2918c3bd242d209602890ab0fe30a5c8fa479f8b2216e42f0410ba1fe3f2c26f81bb21e60eb43f890dd0e1a1c648849107253a222c434879f2462014c1a9870d2212137c1d681bb0e32441c94e88851176209495990ab111621a43cf80eb261e43a4023810b054e4c4a94ec58f0dee4a723f8d0f31f96014c26f83ad0b7a0d4c25b81bb21ba4b3424e8391105a21a43f8930b215601a414b82bb03520cdc1088236a617137c87985bd06a63f2c1d68053259a12741c8882d10d2222c86e84b70376175c09c907926160f8c02392cf021a09bc883858f253a1bdc88492e58ba64b9225bc4df0bae074c38f84b6a627137c2dd8353075a014c1c892b3093a42ac034813301d648c69899078896f12dc8558069262a0d6c2ea9230a62b137c2eb81d3096e42ac7e590f306a616f41d6805325de0f8c98a849d0722209445d8799262641e498bc04724a54c5614b813102ca1372989c05309be0eb40dd802500ed4c460b28130a5974b2c88444b789be3f2c0dd8051096e01b42ea921707420ef48748591252e12ec88485bb0bc24c3e01484df03764c3644592b590d21e7c03b529780da480225bcfcb027241e4028810f09be175c0e990f306a616f41d6930b07c6011c966849d09aa0e4441288bb0f3212dc0868107055a03bc0b4854309a512de02384df03763b442e984b700ee4ad4967810d055a05a4067929702c14c2e26f90f3075a16f41a981bb259212741c8882d10d2222c9858021005243a41ac837d0b161782985c4df21e616f41a983ad093a0e4441288bb0f324c260dd8076a60f47a494e530589be0ef4874859126070e84980c5bb0bc14a4e3d092930bc14bfe94987a0a5c31e7c11988690fe1440e03591029137171c1cdc35b073521ee3268573113622f443d439b87420e6a91fc52f247d44062ff864c912322f444844dfa2024b8426f52fd8392020a97dc59b09261a6226fc4df21fd1eb645d87ac913b22bc44e52f983e6165c207923689bf137c1d092eea5ef032c1088232a5eb04e485552f38072020a977c55d09c5201646788050599137e26f805f25dd4bc61a682baa4d349a487452ef89be3f2c03490ab001a005409c810720f14b1e2e0844b071d137e26f8fcb22024b1c976c35b0b8e0f341cd52c7a2024b8487984df1f96440486e92c70e1242aa963d2c707ba43fa963c05903a20d4c0418021007a00e487490790b9206bc2fe92ad0532162c883910909264b1c95952eb86b20df2974c0bb0f6220a296cc50109f6132296bc58903c6194411452d58b9207241eb92d48c970d64021864aa5530a6c15d52378bfe187a881c5c706b60f24954482f8b02007a325c42f06f51596216841f0a15137e880864b25c2137c0d9858b0b9217f42b290e90b2e19a4881456587a643fa26fd2e10cd2440c2cb90e906b2137c2e392d889bf43cc881859721d215942b090ff00a64b5c1e980770f42)) (q (ReplayFast.packedGroup 6 0x16ac1bf48758b9a480a2f3c081017915c61ea90e689671c1c91743678c0621d205ec25d017a179c02f921906ce410482580590966020c010803d006e00e482490092076101c2b890510b9241dc38a904720ae4b0c2cd849320b20db496288728ae3016485784a720b24b9482344b3838a411a1b3c05f243209742b88367088243a21b3c25d017a179c02f92190ae207240418021007a00dc2e481ad0422233c01c8b11201e26e483b871506ce1c842fe84e10b42059c1048b870462336a1b3c0550422097486c9015243e41cc8728087092602ec2598366a0ef17240e490eb21be4b0c956907b2226444425384931a5d26e602a90c7202641c48668087080e1c5405d89b921a9403e02a90e7203241dc86d8087249e4ab405d90fd13731ebc249859b23ee0db2467d0a9214e403c2208057010e101c412d243017515c602f92190bce02f412e90a500aa233c0418021007a00dc01c89b9088215c441290eb221616f41c7882723ee415480e4571a1c240542b890d89a57433c8638571202526e602a90f721ce406483b835120aa101c04380e31036207c3d6877b0f4e26e4483809d022e02e411590c8919f097405e85e7214a015402f92190366071486d844100f6036486f90e10b7a233c1c786f51a5541560179054a14b017c90c90a5010600f401b88aea14b071485251098b360daa874d0e921e9441623085e107fa48e2695c4e11052151c8844c9f9a56046464f45e78bce43a402f921904ba414c01e91050105002e00580baa49f0ff420390e7249b00f445bc5a506f5179e12e85e7007a017c90c8083039222da91cc58b06f548d62539112a417091c07a400b8f62002a857c02f0b7a415496283908ae300bc82a85bd0ae122be80790af2152429c2de844100ae00bc2b89054914b210440f45e7915e018445290eb075e442a2f2c5e70ac2179287dc443088243ea8ecc061243143c62a28160a0430fdc04849ad9d9a3b3c28540bd84ba01748ec800f004200f401b89ad241604bc0a99239246a02f43849046935f26bc41440bd8882015c76985c9035a084405e87af0f6247dc414838f0ac2170c87890212497101c92f52438f5e1ec48fb88292483497c2b0838ea46b4764007805d025e26b4452816509b643d2905c05d135a22948ec803d04ba43a445749ada3b2003c02e825d246a04cc4d68297208e110486d49ad84ba476401e8037241600844d69051201241242039055103e26be4208460935b01748ec800f026648d412e803d006e482c01c8021135a26bc14b90db202a436483990e100ae021c82a80f90ef6206a905c05d241548e603d91d8a46b017490c5227a3d20d2290fd0d9080e4052905d21920a7414c87b83af21cd476602e92fd00ba020c02e921904ba06cc8ec80d9038a411c87090db00ae16f422088cf071e1bd4414884121be11942a384e0a3ff203419e51e786921644019888723ee0daa8ecc05d2432441612e81c5220946b62de838ea213210423251078b9a0e72882d0e10752436a87fc6f70bbd43ce2de838f24e21192874c55d0e36138282ac40724ad414e1d483a321d9233e2de85e5110a222492d8841071e118402b83fd2012101c204904920a6230e2d5837a917b22ec825844321f522ee220843f20a922de87a83a9221522c62e781ac915f43d41d190ea914b171c1ce489f8a2a1532245d1cd0915220e2e992848eff01a43bf488180b6485a365c6f70d9521fe39a91ac87330d641cc487d80d24c6243ac359257521ce1a992b290d31bdc8aa486582d648d2431c7272495218629a924c82f705ac0bd417582d605d20bcc16b02f10d961a8836486cf0d441b3436d86a20db21c8c35307211d3e394874e8e9b1ca43a648198e4e479a39ec7270e790e361a9838c8e7f1c9c39f47518e521d423e7c8190f9d1f0e40c87c28f6f20643db483790ea21ca405c875106d1f7e40587de8f13202c3c447f390161fca3d5c80b0f551e8640587a08fef21a43fb478590d21e12416c86910591ea643487a8906b229441a4831914a20c23edc8a50fb51ff645b87fc9013230c40447f591861fd2419c8cf10651ffe46787fe8fbb227c3ee485f913e22c23c1c8af0f05210645788408f4b22f43d247f991761fe21f9c8bb07e51dee45d877a8ae7220c2b9484b910215ca424c87f0ae5211e43e857289db218c276484590ca13b2419c85f09d9202643084ec8907212c2414807908e120a3fcc84509051fde424848287e720cc1f942cd90120b323fac807059908fe3fb823e8fbf1fe411f47dd8fea08fa0ecc7df03b11e0e3ee81d880171e0c005477b8ef6002a3c2c78500151e263c4800aa1bb015c963428386b60a0a0bbc59902ed432e1ae9240a15714ec927507986b2490a826c06b243d406e1ac92388fb301ac3ec40f5828a03d2343c7330d0d0fee1ae83fa86f30d641bc437f86b20dfa306c7350c190e761ad839c82c3050c0b047458e5e1d1243cc30310f10dee1ac837a86ef0d641bb4ed380d2482a384c0690e113b4603691fe90cf0d6491344df8a4a47621ccc42706f509761cc90f304ba015c26f481d803e16040d6477f826203140d4438b8b7a0d4c960838a89671eb440d439982160e641e590fe87330d6c08584b300ba0e6425e90fe89bf4bd48264263838a1fc2107c26305d9082610482d3041d12ce085805f21fe) (q (ReplayFast.packedGroup 6 0x41286dc5b304ee0dfc0538196a09346a404291a70b724904825900700a6493c1c7926f105200840138029108244648bf90490b66467c86d8460a49f112c21f906f01a2467a91ac591108941268259007004e00a488c917f0b66109c1bf50478b7210fc91a48ab8ab6136a042c0852096401c455919320920eac8235049a09245fc8d488ab232617048259007010a49047d58fa900ca4aec88c92ab004e493c8cf52bb80924102955c5a507a20e6481c913f223208240f78adf250b071c8b0521d808e205a1ccc043073141268d488ab232617048259007010a4904014926f087e411e06b919e908b0dac92f851708fa105c41a88449157412c80388ab00a2412486148aba55602141e2919f00ce412c803921d208e00a4455917ea43b412c80383b1261d411e04283c5233e019c920904b200e01dc3cd91f7243a411c81c521da43a01140239119249645fa90ecfab1f52486c1df917f24964464820c1c32081411e0678085a27e49048d4904b200e41bc027821322c24c1c823925b0f5a17240e3921d01760214043903925d2464c03691f5035a0a5411481db250a00fc05583fd01ba467c95d807708c221043ce5285a2c2412c98c9006a43b110c225919f232601b490e5047a2c24c1c8259007227e013c92087990f4601dc8239039010e4a1498cd0a102721c248615285a08e40e41d0904b200e4a148bf83b1233e4694390930b8ab6138a942d3070b4a011c97a837b22320ff40f7809ca08f411c8c9928521424c2c987d17f11464692985d04b200e0ec406e919ea60f412c8038021004e009488c90a125eb07342d392ed84d60652974d04721b94b2e2cf925e878b171c1e2524b8b3e492a964c5c10046493a963c3f50c194b1612082a0a5830dac95fc8230f4201da823d04b200e411c1d3804322fd4aee825900707420ec48bf80432573169497552b38b8e0efc95652aba50a4282939c5c1249f10fc9375241a49e49cc8d3904b200e44fc0da916122321c24022924121850f161e28282a553171c39083c90bf94a1682590070272430c88191a4a4e7412c80381bb227d49a62ea81aca49f412c803924f223206d489f5047a096401c1d083ab074e411a927d1610366412c803913f0376469c2d38709032a430c135924182724282100c2650401412e06c92412095413e1d485e0a097413c8d2904b248700f41ea90e4a09740e482590c322fe0d4401784072486034c837808700aa017c82590c3207244fc9798083214200ec071911902d607bc3bd87a30139490e8d283a10796464c02c921f087e110402f91a9104a41ba825d03922c2469402e9241259a45fc82583a107960f6c1ee9193233e469c2039055103e2104230843f08820a5c8d488af20dd412e81c91a524824b348bf913f255e00ec88c8209209607bc8278455080e10dc5705241838a458291ad2a9071d489e92f91e90bc1445e01681ef24b113b642884eca22b16c40ca510584820cac15050fb846649cc2f250f38aea485a877c03b010543b618491daa1d3029c21b50e580be020a86fc5a7032542b6132930ea153488c44385e0a0b31104879505190461e2c0bc504f81be467a825c1b7234e41263849160840308040c75047a33e45fc2d28398a08317242d3901f835e06b40ca91cb0325405e2d98194a0130b6c10544f38b66064a21ec06125d910de21b84f308793f2e31986709a5716449839054917716f41d4838f1052496c4208885220922be11385cf0361209611388b08d0b48d485645e7a44e41522b8c6f309121a1407a410d849e042205ec10d017a413a2b3c15302d102f612e80bd021a43a48258567208201641d083dd07aa414482490472586416425390af21c9159e08685e721d2412c12e80bd209e017c1d083dd07aa414482485671176173c0d78297208d159e06c9009080e42a2086c10d0392017c06c85c9035a084405e83d707ba0e8412e85710882015c875901d010e101c0178824821b02f41d0825d0ae2110402b90df258603640869117203e170c043838f10521ec405d821124f2445410990ce821b09742b8844100ae02f41d085bd071e496c4428829113a21043d8882721be017c0e280d907023f2c87683d5115e11942a38d2b021a177437a84dc821b16f406c84410ac6159c2c890fd1d963b2480b90ef261e00e408650ed84ba110402b83a10b7a0e3c41487b101b2433480e808721f202ec887821124f1437e12e80bd074215c486f83d521f643b402b84412472036480f5239805e101c90f522f8a9a2024436521f88c220fc41e91f724b6490287dc057088216f41c788291082118406c921ea1f3015c86e821325d142961208278a033174c0d6457180be02f41d0825d245e0f2c2b890a501b2406482a8407103e2104864907708c243e432f90faa45f43a487a51fb83c61622889c65f0b6943ee90090faa223221c2ee4fcb852e3f2c0d4510ba57e0e3a87ec2130c9943a602f9200a14b43a485290f6a1d30f2c1e6910aa1cf47a42ee50e581b2402286dc3fd06fd43661a6903aa1531184853c8a520a942961ee90f4a0ef165c043802f03e602748fd925ea0eb41548fb88870b22177281dc54702d1405e8fb805706a641d480b80e3010e40ec3c05057880a495a2b8d057079615c282bd0f5078243aa81dd055005641d2807c58d257d26e62c685dc919f) (ReplayFast.packedGroup 6 0x11f441953878d261a5469a53858a2620629c1c48701e94e0603281a8a6e74dcc462537f864614f43a8537d85f205cc12c537b8b5a064a9a2c0f7268907ae0f58254916b22d443c53258df24c943a747cb815a1f2a3f4c7e904354de62d681908fd31f343f4531f8a5e4c7a9bbc51d10c5479634b91e4a6eb0fb420b537390a212629b8c62d0c4616229a5c53526954dbe18c874ea6db232c993536b85fa1a5c39e485b90b612aa9b3c0a326cd4da60be8278a6cf027c00f5365848209f29b1c4fb08714d862d592eaa3a3474439e535f8a7a4c82942c5190df24a1439e535d8676471439f535b8a0210e2208c80b08214d661f68410a3cb0bf48f2873ca6af20043e453558b9e06aa9a9c657066601941145351919a1d429a7c7c310a54d363ca88b8a6971adc3a7534986061484307873ea68f05f413d53458d1209f29a1c3ed08a14d06032801ea67f232499ec8370a914cee3199339814e082a99bc26f0d514cd63c88450a3770c8c8dd874ea667191c3a8533181fa05328f2d1e504ad4cbe140932d85c2081a0a8c09302a14cae28c86910e794ca629c9320a64f1a4443c53258f1e234a991c6c70e9d4c8618e931f8d721d3a98ec0c504514bd62e481aaa50b1e3c462524f906a1efa42dc85b11ad202e40588c8a4831eec3d951c3808a063a8d3c10f0d620a828c9c06b243144fe2cf9116a233169c861c03b0325021698e92850109412e03191c2868b11f41a25039a4ee445a803c02900ed0e6e03288ae810b021488c924f263907fe01392771f5502168259007010a464c02992f5234d02160ff8085019e40e2042d1a7010a17340ff80670736412c803802702e24c74920913f1f56074c3eb88af25620a5c03b805121854c76042882503fd4c6e2c985e0a5eb490425a52e180ce09a2955c26b021144262499108a463124c8f351ab8b660f3c1cc482580ca20928d4c041032546962d992aaa33f12f4901517f808a4bd2086c10d02f1458602080e0a19716cc024901ea0df06b48e581ae8adb01a414b81ae852701142d8827703290806021837883ff412c803906f009e07fc0d982010526464c25a856c85270a4c04285cf00da48c2850c5af06fd3eae2c991168aef16cc024837e852706cc042904b200e45fc1d980290b2201dc3cd92b123ee488c445836b24be17941a483fd0b7a464c333919f0526415481c4293a2fe16442eb82930adb493c88c4293810a199c03686f52096401c8bf80290366173c7d58fa902f2093c34a91ab0d521d0c14983e9240612c404690ca852701b413480848403080404241ffa0de44fc04281ff0403198c8d341ffa096401c0dd80850b9e013c7d58fa922c207fc0d591f5035e08941109193002a003425a91190aee0bb412d824d0af206520ffd1612096401c0dd80850b9e013c7d58fa9052e0a5414990c303fe084411081a505da080401091a5223201040248045207245fc850808706a20ecc2c880e300ee1e6c9588781111615b42f051a58042412c80381bb0b2612d48c9921707424692100d1612096401c0dd804f0aee464c90b83a1040244640138593234b01dc3cd879d2562488c3f7888b02f208dc2f2824f066e1bd415e504d901e0cf2100d04b200e08041329039031e4c1c0f492e08c171fbc1194577a096401c02784b5223208041329039031e07a42bb44b58b7a0eb425a41ff85260a5404285cf2096401c02781ad002600340369193075a16f40ff9119096b009c2c990da83ff3eac7d484b503d215dc81c820103fd15de2de904b200e0eb40118087260e49bc3cd92b108821e94445919f013a0d242f083fd234a45fc2c583cf06f512d60c7819304ca15dc0f382ec8777182c0f34085a352490404291a7077640e425a904d223244fc98cc5930b7242a488b53078046013c03b504da09a4ac444584b5235202148d385b924820d242f0917f0b16163c02491ab260e4582974c1bf0fe1413682690c3096a0eec81c91a9010a469c2dc92412096401c974804d009e014c837919301ae467c2f3917f234a4c3e25e83bd24314ba625a904b200e0eec81c8023248201da826c4b52096401c1dd903900464904028807722c2413488c8085234e1e6c8fb83bb20724ba48cf905522fe012482590072352490425a805121fa163c8d5858b260d4ba697491a4a60f09b40df8194a5d34ac4445904d223212d48d48085234e16e492085e10692162c8bf83cf2557012497550fd804616e486dd29300ed413604291a70b26412c8038051096a0eec81c8023248201dc3cd9223222e44fa25ad04d096a430a826c085234e412c80383b5233e0eb48c9904d234912d61d08085234e412c80383b5233e0eb48c991a5076645fc7d58fa9027242842ad907909b6106c21184b1896a12c428543bb810a469c825900707760e841da83b3233e45fc021842706f141261fe925e8777436c920904b200e033c837804f00ee033c8379049232646a404291a70b7249043cc92b11132222c89f83490bc245fc2b1858b21fa0eec221919ea49f06fc8b041ff83fe0bb2918d2312349436e8d490492326412c803802922fe009c88c85b30776467c86d8443019e41ba1ddc3bb0731436e04291a70042412c8038027223200a48bf80252142436c8d5858f2092464c8d485b924821784444884108c20ff443383bd234903ae075810584d6)))) (q (q (ReplayFast.packedGroup 6 0x4f8c03b83b302723b240238e6ea7c716e42c6850909fe13dc282879d25621fbc44593c50bc239041d083ad050626b29f0c5b70baa17247668ed900a616341d690daa7b7051c0a18ad90426032c72053d59b9e06cc0dd81ad0b923b6297fc90125fe06cc0da81b7035a17246f553cb81ae370a97fd2ff05aa0b9c105802d124202bc2ff93c90b3205dc3ea88930c3e10243f793c50472051c0a193cb0196394a9e5c337028611e40b452ff92020b54173820b005a248405793c91c1636fc0da92ff1c16166401081b524b2488c44393cb1c4e071c70953cb8b7217841d983ad1c2e386c7118047261e380c09c8e06a5ff0b54173820b028e050c9f38ad892030b54173820b005a248405793c91202382c97f81b3036e24bc71352ff8b3200f42ff802124b21f5444987ef0c3e4f4406a93c51bfd240627b8509005a00f421d82d505ce082c49080af0bfe4f2448092ff0b3205dc3ea88930fde4be430f93d1278a035472553c5842608ca97fc03d1d9243f6207807b15c1240601e81b312024bfc7644901836600f40db8901081e24bc7a04901836643f2057d3c90a1213dc7178ee1279602bc6f9803d08763d242078ae1036e4f12057d3cb02d638bc010850909ee050c0da817712022b6451587d50fae1e9c0578e95008e10ec7a4840f15c102be71780af01ae398404380b301f21e12057ce2f0a1213dc05753cb8b3238bc010850909ee06cc0bb87d50fae1e9c91293cb007a011c6f98e9527aa02be21c8f79081202ba9eac145028604e47958f8b1d7a156c09682a902d102be28484ff09ee14140a38143167e290404e80af019648aa9e5ce2f0042142427b814308763d242078b3f1482497c1b693cb1be600e407f8e94a797142427f84f70a0a0e9c1d883b3013a3d947bc8f97015e0f149154921805a0b54173820b0a12051427b8147245a00ec022843b12423d247178df31d2a103c0f993cb03064f3e07e8b52a7972b840dd93c59f2e24be2e481ac924313dc2848147028a48b421d802d00760b54173820b124224bc6df81ad0b6e172471381bb278924be0f9892f25ff103c87ecb3f09fe0b740d685d30eaa2e7c3238b92925f376c0d685d50b923cd47a08053075a16340dd90fc9243011401d8021030624844978147028a48b40df8f14925f07cc207859725f22d4c44a922524be0db40818dc703860ecc74649218366070c71385b9278900b616a82e7041614240a284f7028e4f3c0168171245a4f1c9ea801f08764f2c1ad8e2b1f423d147b085c1005e06cc0e081c31bde3e4c1d3890380a6237e03b92ff069100b69e782d505ce082c0a282dd028e4f8c9f093c927ae00b4114801f06b24f6c9e483591c563b747a28099080e24bc7ba8f9301aa240c0da8dee805b4f240a2814727d2237c76e802d003e160449781ad1f2606cc48148df9242051c0a180cb028a051c00f835911bd4fa64908147028638bc9f3c213019637fa9e4d3e7279238aa9f0c509028a13dc0a393e0a7cf07bc0f98edca7cb051c0a180caa7c70b54173820b0a12051427b81471e0a4f8c70753cf85aa0b9c1058509028a13dc0a393cf1e0a383c9ea93e3a7c64f869f0843aa7c73b040fa8145028e4f5c2078ef127c30d6400f53d59c1e3c1416a82e7041614240a284f7028e48b49e3801f08763bc40d9835b081e165c0178ef527c226ac92f80811046374c3d093d4a7c30e941d38f01039e374a9e3c145028e4f1a9efc0810bf20f8a9eec57b003d4f6e06b93d0a7b30c5c19e53d7828a051c499801ea7a34f4420484051c2d4f4670f840f1e71237e0a189351266237c05b8e4b081e37fa9e7c2d505ce082c284814509ee051c00f83590af610ec9e88e2b279e3b740c981bf1e4d4f3e1ac8f45005e07bc49984071eea24bc3328f9292070d647a2859f03de00bc1ad8f61120607246f783a7279d24be1ad8f6106b23d141d281b710ca24bc48187d701024ac46f793d580a601da9e8c4f70a120d6421d835b279607c42cc893327a2385c70d803527aa389c2de83a5215306dc8548864a7ab13dc2848359087607c449993d11c2e10149e9c6651c3d4f461ac840f0812199c79c53cf80a640e29e5c57b06b60d649e581f31266103c2048f391d923cd40c981c10386376c7a083ad279b11dc49753cb9c16064c0df8e12924305140a38921003d4f260f88e0aa56b05140a392b5036606ec6df803b278f007c2bd8192a56b051c0a2922d1c2e16e49e2801f06b615ec70d8193074a07042f08dbf111600a402992b4a78b051c0a2922d1c2e00ec0228dbf1c060ecc8f384931c6616c470981bf2785055608b8154a78709b40c853c18336067490153bf8136053a9dec655242d4eee310862b0b114dd61af835b0995493e22c85110136053c9279374a773144c8ea873ea76f0c4c144833d276b200440853b38e6a182428553b18a2a4cc29d7c121024e007a9d6c52f0e52145440453ab89c6133a9d4c1e104514e9e1ac835d08654dd62889374a74b1a743518588a74714bc98f923d0a994e86295852f1a254e7e2bf85750d554c7e18e931ea73b20ec2a6539b9076153a9ccc5eb07260f7a9cbc50109f613329cac15927271f142a64ff9a2de3fe41d39182a7230e8c1d88fdca71f11f424c538d85e608b49c6533f8b62065a431c511267e218a9c6c1d703f54e2e3178432a713) (ReplayFast.packedGroup 6 0x4bfc6ed847f170a4b846ef83a90cc637aa23fc59907a60ef46f58ddf036e16f4827922902ed02260f98409028629046db81470b2e11fc1d0925f103e1e9c3f780cb01122e5223fcb8525c20e8c6ef43f3891e0b54173820b005a00246de8db70fda07cc010850909ee050c22a8e3306c20d442cb840f087624c4520855b01ae2e646e185310a2a152c043823510d602741d087a30f4e09a440f8ddf06da43f43bd847f1066180422283f29c670b54173820b005a00242478dbd0fda008497f8ddb02d6011c1e78dc720ee0f3c1348ddf06a643f406b8dc3010e38ca87ec057279541de2cc81f302ee05ec0d981b704a6375c2e78deb255a37da719d2b31b8d36f63f6850909ee00f421d8e3325fe037c01e80391cfa07cc9e8807b15c206dc03e8dbd1e8138ce27b8509007a10ec01c81f3081e38cc83b8e8500f601f45c283a31d02173c9de81aca0ef103c27b850908760f6c1348b851d020e943328e8c9c6703fc5ca4dbd807600e471985c51b7a1c52719c2d505c60a049e74dbd807200ec16a82e303a209e49e747ed804236fc01e803b0072385c9e48e0b0fda389c2e28dbd1c460f7438a81d11c2536f67018e0b1c2e0b541718e3305024ad23f6c597036e21943eb9223244a221c82b8e1f1c460f6c1348e1b074a16f42f0448f801200b43f6848f1c36173483b8e2721fa48046de50fd837617340108145028e48b487e85cd2403485c1e18e22a1fb385c1d9858d1c3e415c8fb88870bc216ec9018e23097638da83bc0090fda123c70d85cd242e0f247114dbd8fda01bc01680212792382c2cc81b521fa36f2247c7ed001200b401087f321b6389c2e2848f20ee0eac9e950778042436c713805300ee1e6c8fb92232402070c83b52019c1616646de5077804205140a3922d008a385c701859724be44249e88e2327b638ca247ce27005a004416a82e704160b740d981b51c16123c0d685a70b064b5a6ded3c924b2382a3f6c009005a008416a82e7041636f483b87ed2402436c3f98e58a1b7014c2c681bb075a16f486d520180a60d4c010808724024a4c7a08049008e3b64746816b036a05dc959cb970fa14a4e1d38234a40316340dd83ad0b7a4a4c98347ed804248040f98f5d03764acc3f6823304224afc0238e810272173c0d893e71d594afe28484f708763cd420783b308ee2e12959c58d0a12051427f84f70a0a051c8fb922302ee26b49168f35081e0ecc92f52018b9a11dc90b50fd8faa1fbc119821127ca038283bc06f0012051c0a183d101c136f63318008972f03e43bd4921a57e497a44ac49317291fce0a3814307a3089c0654235881e41da057c2e30a0a4b944904009805a004416a82e70416142427f84f705c6141443f8009036608d40da81bb091e02bc7708f9707a23caa247c2e30a0a382c7138e1307a3169c2e492e5172d02be27b8509005a13fc282887f05ce0b740578009036608d40da81bb07a210ec114802100220b54105848f21fa1fcc20793d1078a3cd23f9c5c909fe14143f98ec91e2a3cd42d392e925ca480495484cc8fe707cc0a18a410b2e4be444a88970f5248943f9836d24be02241d092171b7943f606b8670891f123c7a0859725f2103c1d38dcb912a489492f448f8b820d4c0f985ff0b92123c7628f150b4e165c97c840f0b12223c49886738ce61df2247c5c905c6141438492e5091e169c5cbc58912434f0c343448f89fe0e0428284d31d923a7c774840f094e2e5a1e8c049124108d600481b305ce0b74057822909ee13fc284850510fe00b400882d504160b8c87e93e11b7e07cc11a836125fe06dc6f58dd70b92169438492e50b12372c6fd8687255a4acc1e883d31bbe132c6f184a7087e2e8a11ad3e11b7e07cc6db82d505ce082c01682dd015e08a487e80210a1213dc0a1843b1bb6165c97c840f112a225c52087a9244a1fcc1b680898a3602b4108809d046a2e4c044831705ea14ec0ac87c70f762024247814ca7c30b9c16e80af27ab034c11452b58926094c5ab50fd81a637ca004c2e7015e084401682d50416002401090fd27aa36fc01e803b1c2e4f24705859725694f560f982330fda224491192f902ee4bfe97f8049007a373a97fcddb00763b2287ec50909ee38bc6f981f3007a10ec87e8f48801302bc108802d004200249e492ff0b324ad692c860b8c161f52004c2e705ba02bc114802d05aa082c284814509ee051c916843b008a051c0a2922d042200840a1800927aa4ad49f081f304661fb444892f927d339f409c8ea91e2a4f8e14b92a6a7c3385c1d393e0a56b051c0a2922d00ee1e6c3ce91f70fde08cc0f98e171c06165c884925f1c4638cc9e892b51c4e070c2e493db87b21c529eace2f1e9207cc2078ae1037e3caa004c147028a48b49ea805100a6051c0a2922d02864f6c004812d27c64f9e14b8f18a7c7014400492e927c500262ff8e0700123aa29f1c5ff1c263c54004c1f3081e00229edc05100a63d9475e92e91e554f5602983a127c24f6c9ea8f64a7c30e849ea8e1aa7b707cc11987ed11224be479a93d58baa0a0a97fd3c91c163b8411987ed11224be47648921808e39bc480c145028604e47628e9f052e04b2057c92112024bfc9ea8dcf05aa0b9c105802d015e4f2401093db27c206c49f181c71d894e562989394a7c700846e793e103a63b6414b8e9f00a2)) (q (ReplayFast.packedGroup 6 0xf477883a501be3bb477c92c320aa4f8c788881b1d46496c02c84a7072102be0dc8ec11dda0114739814327c602ba04ac04b029200b478081371ba606e404a8ec1008a39ca09bc3691df902560dc8ec11dda4ba4057404b805a3c040a480950012012c1d081371ba60ecc1da8ef11df215ce2128376826f00f477883af01be3be2097c145028612f4097404b805a3c040a4810d0042383c025803d007600e406f8ef11d8239cc77c905510461e2c07e8178809700b47808149021a02540108efd1ba604dc03b804b1dd904362c885931de20124760404b8f36488c8fb80210ae63c44386857d1de2012c0228e7322123c3433e826d0d55012e0108ec1021a012a2bec0210092011c7608e7302f2093c12986f11e1915ce958888b260111fe0c38204826f05140a1805300a23bd475184bd026e0a5c77640958292008477e802d1e02383c00482e705aa162c2ba85ab0b5a16a47788205012a11fc0258f011ba60ecc76085730fae04322b9d2b1244a492c77c807700a6014477a87d91d4511fe7868ec11de20b5417180391ce60a04249825300f62bda04acec102d63bc41a88f0d00420b541718143036606e47768dd300724b0c2b68e7305023c44751849304a619d437b80e316ae29ac97d809502261dec4534149828a051c00f857b02910a0e0d981b91dda4bb476041499dfa0a0c0168f01001210ec7788147028a007c1ad8ef501be374c23f81911c1e13fc28285731e1a05240d981b91dda3b040ca92e50ada06bc7888ea309a60a9c37b84a7141505261ad8ef5074a16f41ad8ef51dfa037c6e98053005e11540a1855b0afa39cc249910911e627dc40d8823029214c42a5925b0f4221ac1c89307237a05522bec145020d15ce96f87191dd911fe0a281470b0e007a21dc5ab079e10941bd4283828a051c141801e879b15741a68168878b0ebc2f342839df200b47808e0f0a1213dc1ac835b1de210d477a83af080e26ac1f19055103e210420383af01a611842208e4484df19ac004426987ae4baa0c8c145028e20ba0c6c0ff1a4503562be863a81131e2c2b9402d8cd20026016800901123bc4024803d1d82374c77e80d5036606e47808eed0b4a0f4c39085c90bf9035616a82e7041600b40048f051c1e02247788efd00923b040fa80471ce600f46e9802102ee1f543eb87a725620354780818d1df210241da809d000e01da0c6cf011d8205dc3eb92b11ba60f3c0c681911dea014c1d6807683231f64057418d9e02374c0c683ad0baa3bd20c6cec103ea374c0a2814315be04e40d0812d1d4503560248e0f008e00f46e98011031a172406a418d87a6142427b8439203503562d28ec11e0a05dc3e8859902d639cc06a8ef50cca0d4c782850909fe13dc282887f1e1216242ff85c10ce5035688180af82723a8a044c0091c1e3c1401682d505ce082c28484f706c2165c207843b011207d47608efd008a39cc05780d5032216c4786849301fa316a06ac1bf1dd902be01d8dd3008a0b541718183031a02bc1d983a71e023bd42e392a901aa09f2057c183008a39cc01d8dd306a2008492f881b015e26a45878071012a2e5a057c0451ce600ec6e98145028604e47518eed254e04bc15184d502d1022627b850906c210ec0048e0f1e0a103c01682d505ce082c0448045015e3bb206ac3a10e2a3bf2057c0af1ce609b49e740af9ce62254786408989ee14241b0843b0012383c782840f0b2e00b416a82e7041602240258eed021209bc5ca87451e1a2e743488b9b0e3e3bf2044cec1004200e473980fd02f61f5c91280ff06d9002601682d505ce082c28484f7001238ac044843b1e8a02bc6f7803b279209a403e8f610506397406a8f75080e0e8c5c2428381be3d847ba83a308822e1a134c009005a02bc6f7828300fa09a2141c009005a02bc6f7803b1dba4f240448f451c5600847d083c5227e0a0c3ea87ef079a3e4c1d78f75278a035472e43cd801200b40578def00763b740448f451c560f14010889b05050f1617382dd036606dc7c985c9035a0f344408228850744fc3eb92252496037c7ba40af80120b54173820b005a02247a28e2b004200441e28edd008a02bc7c981bb076611fc3008f610fe63e842ea85b90bce3dd414183c31f0d18061d981bb028e050c02980772562032c445879f044e3e8223fc00905aa0b9c105802d01123d1400880211c560f1476e8045015e3e4c1d981bb0b22397402793070f361e649588f8723ee496c44590551eea1e7c7d0847f0bc61bd42ac848f1ec20e4424e84dc891f0f0c134447f8b7616f47d48f6109760f0c90c40af9e8a0f1476e80af08fe0e841d3921b1ec102be2d3850905ce0b740d98f270b9206b405785890c1a209496b447f9e8a0f1476e85a71d2211fc3cd91f722123e940e193c31e4d11fe09c80771f0e3aec02991031ec10f160da913f0fae4ac423f8f93078a3d8402983a700ed11fe0da913f0fae4ac41d99307263239743f98fa0878b06d489f87d7244a4ac444d9307249639741e28f74811300f40238def1d2204e475d8143254e0a5c7934009805a0b54173820b0012123c044847f09ee00f401c850908761fb40f98601081e2e5407f8e888c0300f479e447f8112123c6f343f3810e0272044c2d505ce082c0168009091e1fb40f980210a1213dc6de83f30872378c20480e10112) (q (ReplayFast.packedGroup 6 0x562452c8a524bd3a2602293c69d0b01940654e5d8a420c0c39f4e53a15638de8df833c9c673c041d68ef49c5f0ecc79e4e2b9b7a383e22184411ec9381e03692689c07148439f4dbfa5ca13326dec50909fe13dc2828e53245610fc7274db781fe302a628c3a920b12bde29e935f2372494238ac7151c4d1fc601190da8e430eac9644149809605240328dc28ab7219c1e8c42504150b7651580b715c5064620088328293379c05680e10286156c0b4834d1bad041636984c880ff051401288af020a380a016c0350b3e00b489f404b8e420022016d1ef24bd0026016865f001100b60168149038a384c025802d113636f40a481c503823c7416a82e7040a142427b843500fe064416e83d1172e0ebc57b42dd8a1200b427b889b086a052416a82e7038208140e28f1d001201ec62841919eba3b647cb8f41087e07bc2038b9280ff05140a3835b0baa007c03f9216829336f4016804b028a051c3f881491c3e3dc40c8835b24d2007c108803b04ba06dc137c60b0af906466de81491ee23de4016889b1e72387c0258f55074a19cc1374149805a0b9c16e8149007606446db4149809600b46de87f10a1213dc44d843500120b9c16a820518a205242ea807d242d052628484f7086a05245c98ae31b7e101c70581b71c4d36fe7a081b71d9105260a48dbf080e01f45c283a3075e3d726dfcf35087e3d22628c145028e007c9eb857b0b0a18ec49a84590ede24f23f8c1e91b7e1fc46284dbf80764f1a3f8c89b07a21fc41d78e2703de3b623f8c89b07a2051427f8505028e36fc5cb835b0baa007c01080391c0e07bc76287f125ca480c90b83cb0999381e7058e271c5e380c2cf81b70b72479c3cf8887244637be08181789b7f226c1e88145028e0e0457b8e0b1c4e05240db890f162201f400f4af783de101c76c8ee1214e2bda6dec02d05ce0b740e485c91b6f4f540d64c519c3e07bc12e43d187a2385a003c407000d2e5e28484ff09ee141470d81ef1359226e0a2814706b200f400f47a5888239021e8c1ef1d9109be0698e5282932e5c70d402d80960524137889b005a0f42003c3a3005e118491c883f000e1e9404e4b97887e38ba57bc43f08c10f46284814509ee051c0a18e271bd63dc47ae83ab15ee0f440f78ed9245a10d41f189ab003e0114746813914823c8a1e8ce271bd63dc47ae8af7075614240a284f7028e0f4476c922d086a0f8c5c289ab003e01140c38e8d01fa31421e8caf700a60eac0118147028606d496480771f2e1e6c3d283f307a2396257bc0530756008c0a281470286101c7a0922d1db206d40f7807720721e742b087ef24de110497b8e58913705240168deb1136051c0a2835b003e011c74681391d6e4c3c7c1489b80960524137802d1ee237ac7138147028a0d6c00f80211e82226c76c80451d1a237c0a3814506b6007c0108e271ee2226c76c92e91e45237e09c8eb691370ec444d91ef249509be0a4826f11be48341e18f8291bf052413788df1eb929069f18eb691bf05241378deb11be3e5c713804b14823d041d3867301ae3962520c0090b5610947c183cf06ed26a601180291c2d24c67708ecd0b8249ba481d2550139237e3308008915f009c0118e0a913706d489f47ed9bbe0e946ed4149829205140a387210fda48b444ac89507660ed479c48959bc60ebc6ed47ed8e42052402581430fda36fc6e781ef036e3eac3ea8de70fde08e419b855d02d11fb60a2814707660ed41d68f391eda3d541ac930f003e3ac402381391d09179e79a85738b5615ca25bc79f21ba392a0c6cf8b0f3e3cf2097ce5700a204bc71e4149809612dc0dd8009028e050c3908149004606342f387ed0b7a12d4937825d087e110477083d11c811fb60dd85d70a1213fc27b8505135a07fc98c804f00a23d947278ead104a22bc14b81d28c033cd425a8ec88bcf008c0dd85d70a12051427b8147028648b421a83e30bce3cd479c85bd24de4b242208f4907a2392a2f3c0230bce3d542de89028bcf05140a384070bce26ac58785bd003e060c0228c5101fa3a020c6c4b70012012c39081490bae14240a284f7028e0d6c3008f6d0fda3b54916801f1e7a10d41f48045080e063474447ed837607fc98c804f1f161fcc72b46018012012c25b814902861fb4300855d02d20d3476246018e42002402584b70292197c1ad8145028e48b400f80450c0220be73e812f02723aa22c1c5830c7518061ad81bb0c02221c8fb882f20aa04e40978eb08c031e7c1a485b70b7618047d8482f828a051c916801f008a3a1482a8e7c8fdb06ec0f78fab03fe1f5402780510fde08cc108812f27ca38f20a4c1bb1c461fb444a8e0b0b26009c41792b11116226c2f08e170b7216ec1de8e2f029212ec883489b83761e7c32f8e2e905f01dc028882e912b06ec3f6835b028a051c00f80451c0604e4417c12f1c0d1fb60a281471c361c542de8053245a385c3ebc02911bd1c8633680088e2b382c70d84b580a612d225bc0090cda12dc6ed8dbf0286378c82a8407103e21046eb90d908cd19ce043844b21f1180625d92028afb06dc7d544b79b7e012c0048145028e48b46e781b72632197c6f94369897612da0a4c1bb1c6e3ba40ff9319009e3ec43f98e68826f014c1c840af8c0649ea04ac0df07bd012e0168f011c1e050c0a4804b012a3bd42de80af1ba6) (ReplayFast.packedGroup 6 0x1e6c8fb9223084a0daa0c6c12f1e8200a414183cd028e3d74029818d1db2080c02080ab07fa10a403b8f710f3647dc92f80cf0ac23964220926e831b014c0978f41031a00fc746859f00a600a414183cd028601dc3cd87991e4647dc911925b221205e47cd8f83049e16a438c86ab0cfa3e7c4398a40831b04bc7a0859f00520a0c0a380771d8a1e6c0f491f7209202aa097c3cd021b16ac02183668217042c03f8283032e07fc0068043007e0104086812f0fe60b742c8842f0f3e0d242f28ee11d2a16ec37a8fb11e560a649468211031a207c41187ef0f1608dc0bc8337244106363cf91091f5a0da40c6442f801a050c443888b23ee488c958836b00ee01442128e6d27c639da212cdef12010b760a193e8825f010c020803f06b60a0c1e6812f1d9239f47258593009e01dc3cd92b12446222c0bc85e104a616ec2dc8f4d1ea20b747a4412f801a010401f8283025e050c41191f70f42221c03b8349009e01442dd8e3d1cd20a7c953412f850610943cd8077009e04ba212c59106d60a0c911842511164ac403b804f1c8237bc71d4425a44616441b58283079a0d242f285bb0dea10947378e9d02f2093c34a8e990b521bc2212c283069216ec3cf92230b220dac1ad83cd221237bc7708ee91dca0b76301867d0b5249ea086c07f032e07fc0218041007e0a0c7608ef1021a39cc0678e45009e01dc3cd91f7244637bc1b541ff8216068e1ad8ed4832f042c1ad80211da9042e03f8283079a042c0108029004e00940d1842f0c0239f42d68203032e09ac78a41a3828e02ac10184448217042c16e8283079a109402980770f3647dc0ff83fd0236068a0ffc28300a601dc3cd922323ee0f340498147015607a4101886503fe11164678ec8884b0a0c1e681471eaa10a406880ab1c9e07a4101804f1d9a01dc3e9886482170b74141810b0f3601dc029804f019e393a085c09305060f3428484ff09ee14140a391f724461094085925707fa02ac0f4820310ca07fc4d64425879a16ac1b3c42f06fd042e14183cd0c023cd40b885bd24de033c220810a85bb010401f804301260a0c0a182dd0f3601dc02980511d5a4f8c78c42dd8506180491191f7050616441b581ff1d0237bc76641ff8b220d4414180530b7a01dc93787992562496c445839103fe1cac3968dbb02d61df20ffc5330b7a1644827925f07da21120d1c429085e3ce2085c1471c9639042178203015502e621783e280ff012c0328e65009601340378283079a02e403f8f5d1dea393c70d808703464c1c3cc87ad021602ec10988df1ec9042e77a83cd0096003403788df0215068e1da81a31ea9042e70d8e4f079a3d947078f550216068e1d083b3084a3cd2085c213079a16b414193070f3a1fbc11981e9032606fc78c407f879a02e4732804b009a0034141810b075a16f403f802300ee49bc3cc92b124b6222c0ff8e57034636f4730843b096d068e02680691c7a21cc73485bd079a16b400b82830c7a180c0d1927b1ba6413a0ffc04b00d20f34220844b03463ac43308ebc834716f40268391093a0f3443981a305ba07fc3308f8a85bb3de47bf84b31e3907fe00683cd087619847a441a38b7a0a0c1a4407f8b7a0eb414183cd1b7237fc03f879b0f3247dc92d838f0722111422484411c46387c21d89a9246a385a03fc07f1c2504761fe811b8b22497a085c3cd1e023964713804b001a179c339865f1f2d02e6732804b009a0a0c1e6814324fe22bc16e80770f361e64911925b03460d4c0858211034a01a40cd80b91e023b647138e591d6e05ac81c81ef010e1e042b08a2b02360e4205cc3530096013414188af00ee1e643d6925b0b7a0e440ff8e411c163a7c04380b902360474482877a83ff0a0c25a41a39eba3bd45cb88651d99042e02581ff009a0a0c45783cd1cca0b7403b879924b6068c2de926f021612d4571410b80de0a0c1e68661096a1e9408541a38096068c034804d050622bc1e68e6505ba01dc3cc925b0f36488c7808ed91c4e396475b913f207219cc4398f410b3a3e5c7cf83671f350b76025800d05ba0eb42f3c71507563dc216ec3a11eba0ed41d985e71ea907fe457927f1cca012c006806f05060f340a180e11e4e38cc0ff8715172e393c16e8ad88e2b0eb41d38f8308763d020ffc2831cca22bc7938e330a1213fc03780e124fe012c02684f70a0a01dc3cc925b12621c540ff8ae313591c5656c8aeb08ea11b417f8aef249e2bb20ffc8af1c6649fc025804d02861c540ff81ef05ba3962571ce4121ba3b82498c8af15c624c40f787149c6738cc77a8e451e023c242dc844b24dd3c9e03780e10cc20f32732c06d0095374e2c7867d1cc901fe03b930700fd1096212886691bf19840704283879a06cc3348dd31e4e16b4786804b001a3bb40ca826b00d20a0c0dd88df1d190a0e3348dd303663c9c786804b00d20a0a793cf271e0206e47604f27837606d476c4dd38cd23be40d981491ba637ac78681b71b9d0a0e33481b31d463c040dc8ec10b5a3c34025800d050604e47394eed9e4606ec7764f0d80823c32788c42f01551e1e3c392fa9e1b16b410181929e0b01e40044efd828a051c9ee4ef980be002606f80d900113b761d3838e9dab05140a3806d003d12ce14c84b2879b3c9c7c3814307993b162cf80351d7749dc92c4ea9812601bc0704e918a7a))))) (q (q (q (ReplayFast.packedGroup 6 0x2e92327c34311ad07de78081f68c43193c31051018a7233ea87ec545239943e68e9833ca1e349040a050d98a36436286dc51b05ea436607f814c84c30b8413082069c5f1ae437c44f78e5e0c24717820709ee09b43a250af81fe4e3a853c013035141de31e937e8dc71b8c3e450598606471a74ec4850d9e1a6c74e45e788fa179a828c3230a7a4a8c9bf4eed999e1adc6634dd79dda375a827c3a51fd93cd61818f349e830c0c2908f40a09301740965047a38221e281cc7bb08493ec618191c70f864db27d6c7cd11ae1e6a7d5d34f271d3ea6190934a84bf097c1764fa591923e861a1872c9f3f01740994f9b900206327cbc05f20313e4e11485cf1f17017c0d745e38742178a7c3c331239137be3168dee8db31b647c1c12905413dfe29e92509eeb1474204873e9ebb00340d4484f909e3b440d48069099d3c761208f1d23961ccc7ae4f7186260cf2762c545066a3b127b2c2f70e793d86372875485a318c41684f5da3961cd46ff46218c424b1a106c309041a09e27aac17d0411196632c923a830b1a840c2827e9ea318cc1044ec988962782762cec91d8a389a7a6c53926653d2671188d89e8b1e6c8d381568f974dfc3e58e909e831cfc8f184249e6b47043dd8521084a1cfc795c0930c1e43b2793c4ef26c53c8e39a81df05d93c7618481890d4209ea78cc63d0ce13c2611d88048487051412191c8819314841818f090299031e06480c69e2b1a449424f09a3c621e2782d38d1e031f8c3df4ef98d16208277ac46b1f953bc6344873c9dd319d437b87869dcb01a40d64ee18a4e142a76ec6a504f93b6618b8e37096d3b568df81589d9b0c24170825f04093b261be920f00ca0b12762c39b241e01a40b04ebd86de38f2758c2e105a60b9c73e4ead85c20b4c13d40c7818e007a74fccc7022e2a0274ec2450d0d1e1e3c389309d3309ec13e8045032524f649e85888da71b4c95b4e958486007a3f4d0ab063e1fa2371c4c7027d1b7637186dc9d1b38f4006803d24060f9a0f3c3f507ee079a740c04307d139f68fd82ec9cef010486f4e69862a39a2739c06525c939be8e983409cdb13cc1404e6986262f82732c24505d939862bc85750ddd396644987d49caf0bb40ef85889c5f0c247174e4f80d2483a725c1890411391671b92509c8300640994e3d87d20f7c03092029c77017c0d44e33830e0822717c20704b7096c1764e2b914e1a62713c545066a1d5236ec6dd0b1138960ef92c69c471e5419e4e1f862e056270dc32d05d9385e29b81569c270c240be82d10501383e0c281d29c17076c8da4dff834e1622106c2e104191a3634688209bf71b4436b85889bef05c40e94df382fa074a6f7c309031237ae0ed82069bcf194432a85889bbf0e8c91c4ddb8e5248fa6e9c2f72771373e1d490469a570ea46954dc78b7a413a6e1c3a9215d36ee2dc89b88293163c0a44db988aa38aa5cbc0531db9055629b815495db14f48dd4ae385f64cc256cc1b7263112d60dc84b48fef0d5c3fb480786ae201a3fcc3570ff1120e1ab8482847f05bc11f47df82de1f7a3eec16f0fb907660b681d88f0705b43c1482f85fe20ba3cdc53d0f351cae18e872a884b0c0c2124a41806a4b2a515c5b1278526a628c936a926300cc884487380b221ca482c44b0b82084c8804901a2b61bdc8ac44f3809213ca46fc1cf223122be1eb924c912b012494c4845864646f4466853d0f36055c358810f099920be28f93be8fe7147c19c93be8fdb147c19e91d3277d1f4e28a87a585f6153441d93b08f370c8c3a74781860614843dd91c1029a4d1443c472d8a3203fc181814c8e5714d499147158a5e1532378c52b113d18067128e230a15179e92381568a130b6c1678206896f14dc08b815689671534224d23d0e9d0b4617082d102fa081a222c22901164d02217c309056205f4996934688530bdc99544258a42053a1e6c06525190da6023936086cf127c40442c5866a43c2148c41d0856142a147c1bf25c90a0e2d480ae831b0a44162828e825f05140a3812e829316ec37b85e280ff1afc41040099df201fc0048de682173d6479e83a31ed90026085818d00c20022085c3cd00fe0a0c08583a1031a0ef46ed83c91bd616441ad8ed50042052401f8dc70082373c2128df706ce37cc3cf8887244605e46eb824f0e321d0435443678cbe0f32085c07f031a042c03f8149079a192c1b380dd11290d9e03f818d06ce042e6f5810b03450d9e03f83cd0292192c6ed818d06b60a0c76a8591001a10a4443879f0bc237cc2dd9107097637ea0c6c07f1df2052406e8ef900fe0d9c0c683cd0292192c3f68ddb0b22377c2de82831bc6413c443888524b60da4214d22323ee1644010803f00820dac6e38def1b9d0da603f8149085201341b4838e885310a41b4c44106d110a60a281471362007a0c6c18d00fe3be46f543679e0a063403f814906ce01fc06e8148884b4424129905086d3033c6e14367879a04341f142dd806a167c92c41ff88963d520cbc0170b1101fe03f818d8cd20f32085c00d243501fe1e6807f02160e84325818d075a0ecc7178f350346003401f882e831b042c03f83cd0742192c7a083b101ba3dc2097c041003d042e085807f028606341ad8ed5025e3c8c0288a40825f042c03f812f1e8206341ad8ed500823b642cf803f1d1a01b4014828300ee) (ReplayFast.packedGroup 6 0xdb2a2ed39b0295516e08a831b1da90ee62ed807507715166290854923e221e2954c86d0f7647042128e5d01264aa296ed05925ba055a146c23d0519515e29782f728ab0c64a29d44f0a9d514617b8715289f388c43b544d8d3e5072a25c33d258f4efc40a46258c4a4b1aa24c2f10679511e05b9334a88b14ac2a6537393521a5c9b9541180ca24ba9d8c321096544ae89583b3075a4492628c05718a14c1e17a9410a52314bc9834f4d8dfa4a42244c3211e990b9e17d93b08497092c24442d585ce002430782d50415510e013825ca43f0e8c90f5441863a2f5aa18c2f528614c660a29318a87f446456153518a5e4d442a6406b897a01aaa1ec319062a0c4c5f353fb86b64feaa1dd40327c250e67f483af1ffd487613d921d04f150de180873ca86b0064083543385fe053aa08c2ff28212d864178b60a86343e40a7542f8a5e14c42958aca9fab449c7ea83a7225950b63dd872ca857478c9bb5429862e12daa13c7bb084a024c184820b05c21e028dbc781084a0b848db439d862e4982035c06b07391f163e2854ea84b17542c454239da613220f2c1e50c1950867ed83a51fb944ae89583a72261507e8a383a722994fd69fa911ea80b500c7eccfe9280a3ffa7e8cfd91fa20e947e9541d86161d1299ed33d11ad1126224854ea83714bc38a831926a34d4443554198a5e4dbaa0bc55108320d02077c0ef020d50561f1835906de1622a09c3191bb55036a068eeea7f301949fc541186062e02a07c3b322d9386e0a18e1a8fdb0bfc3f6540d9bb206ec792540b8e2209f2a04c78110d9501e17a814ea807500c8bc83a7230d50161d28feea8070eb41d99164a803144c2878a00a7ff16b431d53fda34a10da9fdc5d527754fe69c0901925894fde433837720f216bc13f53f59fc206ec8aa45a38b46169c13d4ed1864a0c9c7684261861209829f9c5110a1e271a3f9c2ff04621fca259c52f0965160e2bc8582a7e31c4c14053ef863e3b529f6d25501554fae4178a3ea7d3029400f53e78b5a430a06ac57501a94f96184827c9caf0c2472b53e399e220bc5bf53e1a30246541d68ff6a65f0c2499753dd8b560dda9edc03905014e4e17b833c8f8b1f140ab4ed58a624e4c0ab4265862e3b5212dc26504b54f5e2d786a4a7a70b841698280a7a3144c2888cf2a79f3a5417653cb8afe15d435251d185ee47429e4c42905ee4752812d02503ea43329e3c54f0f8a05628f7c5130a22143c6ad4edd84fa19f48f78edca78742c47eb813920fd4efe41b8550a77b175c3384e41802639023e5c8cd237a076c19587caa76f20bc9bcd1d324314d0618c831715a14b2608192c925254cce18f84b69d3f13cc9bc86af086d380e18187bb2382109470180932665095e34a8256958b2b1474f46a78b621a9a126c24d26823212126c693276d06161588184802b065400a857904994ee60349208a56b0cac95a53b78d2231ca09dc13b02ad4e3617b873ea6db121428546838ba21a0a9b5c31b0646334a9b1c06f027d469e19191a7269539be7378ae2a6bf3dc49da818ca6af0c341765347832a08229a2c18104110dd61ba84368d5716bc355425785f6095c94953418d2a366a999c60f04114ace193830725654cc618c92faa37f0c8c8df523b863248ea244c4890d0d4c8e3829322a65b08f49db53238e221a1a98cc73304960bb2987d1bd119a1f2a983c5350a7235f2980c2f125bd4bfe94991e313514bee87c8ae284af040c12b52f782fe02a4104428d82320a32970c7bb15c54b7e18c833ca5b72034466934aa5af0c4c18c8cd2a597045c09e4f61865e3d82900c5c70b1144261969108844748043de408f8446023a964c7b90f7a20143fe81eaa5474a8c94c428d863a1b1c146872aa57f091c17652b78b4e065295ad1bd119a3d1417087caa567076c8f088d10f8e1f2a954c60f086d4a8e3e188cb23ad4a662908ae2a5270bec28d810302994796290810323c9478618185210f7647048f047cb86461f2a8f0c42523c21cfa946c6b126dd4a163dd814ca4ff012480b4257a3d6095a93bc20b040e49be0209114a4d306dc0da8fe2a4af01149295255808200fc13c4eeda49e3bb4669524fa49e36c435e8da6a49f1ae43638da49e033c0440641f985e607e2926c7b922032334880874ea497494c91c524784fa011413d52418a7a0c8c0ab4e9186463a4291fc03d086d202e91c803b04f1105620a880b26ed46fe19e91bf1efd48f61c983e6958b046408a8ac4a4773d243a85023a24643140fa90229f9f4d5c14441b983723f3a91cc27923de064a6ffc6a10d3637fa83bc73525b50a1e46690770e520c6c8de88cd1d220a1c056880503aa08a291ac125023e007a916c06924550a1e18e853d0f360a1c0ab4e658e663992915c2290777173c0d7408f811e0eea914c68b0ef94886243850aa43707d4862521985e60cfa906c7c92403131c09e46d9865a1b628fdc9cd003d46a68f791a904f1079e0f384389e8b14f419191bd119a3d128f7c2790b6209f270dc2411c35179e29b85e6a38f221c2ef51c584f616b474c413b82761f228ddc5250c5e1d128d3c8d70f9a12da780c8cd0f3507ee78081faa2070c8488151598a86058289fd1c510f13e0e1208f828937146c24d4a41880a290224dc0ff093504ee263813aa23303fc7d851098a8604a40b051039e9a)) (q (ReplayFast.packedGroup 6 0x11cc6f68df90b221bdc2ee8887110a47dc92d94a110e63724a518dcc88e7046c955811b162a439c35384730b86156c21d8ea71f3a3a3c498881b24b604dc24e8eb49d4f00a402986a70b8610ec2c88ea7110e222c8fb92b100ee10ec0dd948512623c3aa42c1bb1ce9439e21d86a70ab63d0ca3b85c321de1774442925b07b6377409b849d08e63ad638f84dc962b046c2e1855b0876070c58a86a71d6a3d0c87794770bba221492d88731d565214a488ddc9d6b1a9c2e1843b03863ad4a42948d0b22439ca5194971bf23a9c442925b29393a9e21d85dd0bc206ec753549d8b865242a4bc5910b861bdc24985dd110a496ca488dc8a1cf52342c88eb50386521435385c30876527497694971bf2372437b90e71261525ea4b92e2a93b070c2ba856ca91b156c75a81c3290a1a9c2e1843b1f3a37b4a4694979036496ca48c137093a22aaa46c43b1262528c7474eb589fa1ac4281838109a622aa753c6f71e1d2c5608d86b10ab60e0421d81c309fa140c7c284c901d637a4a468eb5094e3a9c58a548d8ab63e1408d80eb1bd210ec0e18ea709fa0e04358850309921cc458e8b150d8e0a5c57f4ea783763bfa08dcf210236156c792411b9e2e156c08d84a58b2210ec33686671e523bbca068f2d1b96036c70a411b8b22170c22a83530876070c39287310692221c44291f724b621cc75394851bb200a409b8b97293a046c252849f0a2e0fb4419886b0a96523435f866d0cce15647948f2d122a17fc410548d963a11cc59b500780a6401a075c03b1e7e16442e1843b248a3e3c37b85dd110e22148fb925b294221cc74580eb1d69442e72f8f4700ae1644885548580760f6c95752ed808a4bb2914c71f1e492486914881a8ccb1ccc39786a48ab7035c06e81c30cca0b7c174822905ae19ac10590df001a24ba21dc3a11242156ca428867087619bca44d48907560e9c79d54899bca0e8c6ee443b92420e84a4288670876156c6f08f37076219bc7ab54858ab60e848d2866f284b070c28384f5086a3c34219455b8ab6248421d94791bda3d7c1d59485284a3dcaa41d4891bc20e946ee455b8876248493683a103860ba416b948d290613cc43380a70ab549b69368de5075a3d5aa46c43b124249b4a4683ad074a3774a128de4a91b10ec490926d1bc23d5c1d994251e6d248602f8920a84b070ca4884f2a61b3d7c7a183a31ee524861d08920a4033cfc7ad83a31edd467e0e182e905ae063c0ca85ad041543ce2d9861aa1df1bd437b8f17292e3d3a7d7cfb30dee3eba490c1c321dd1f6603690f28faf070c04145618b4e480221dc3a12579070e0e183a1257a52b20e1c43b037e070c78d448f88ee26120e1c5d512421584a4681bf03661f6478f848f03861f5a247c06d1d4e0144986879f1e5a123c79047d99e3e1f647904921924206fc78b4921887606fca544561887606fc2b085b128491586a4681bf038607040d98561294e52b42ea861b28f6162c8cf89210bc2221c8fb94ab1e2d24867a18eb9005210140288920a53b178444391f7295639fc09c8eaaa33f01b42ea919f253952be7928f171e5e48c473d529d88aa1754036929ca95b10ec0df8f1aa95700a482b54a98b665092a53c1bf294e16b479454a7887606fca12cf1b0c371cd4399835b28491586a46843b037e070c0e087350e6616dca3d85610c363d7c7ca835b0b5a162230dc1c3037e10eca4685b728f607042b087350e6616e479485ad0b120d6c32f8f668ac3141c22a84f50c1e10cc2db81b30e6a1ccc78b84050ac2383c2c4835b07c626aa2b0c50708aa13d430784330ac215a4014840524be207c8fb8893110e186c79285e51e5e1a443498c5aa91b06fc0e08dd88d1b2244346861a887706fc0e0843b1bb1515e2899456a35712fca5347f18b9e1cd439884410cb6089c6e2443b838610ec3ebc1bf1e4910ee3eb947b0ba61cd439985b306b249ec02483ad0b7a014c0df81b31dde3cb4799948d0bca221492d838f087e3c8478f91ab087638543f88f288faf0eb42de8053037e06cc3eb8f16a94f1ccc39885d3053e1bcaa52c7330e62174c37454a3808a03aaa4fc7330e621c34a4f54a1874a24c2a4bc7330e5e525aa4fc5d109761ba2a4ec59107664b8aa4dcf690dee3daa87fd0ff076a178287fc7350a0e0bac27e84f51eae3df434190ff1f01524602482e905ae5242353c7330e5e09b438c86a6a61b00a498654998e661cbc13687130d4d1ab613686aca92f09b43535495869a4a3aa49c5cd1ebd52468d5843b0415523e38f8f84937b157c7b74977937a1ae44bb52018e6a1ccc1ad9200804b008c0128e04a91b1cbc37a86f727963cbaa45c40f24bd52261d683b31e6d521e2c685dea90b3e141d68de8a90737a47ad83a71e7d520679f83af1edd51fe25e9192a8fb51f41d483af1e6d51f67ab83a51e7551ee39a873306b216cc2c454799ebe3d0c1d38deca8ef16442c78f4e914b10142cb88a508cd51d60f89258a03b07c480e5473874610142cb838f0002497aa38c71508323dc2a37c0ff04464362a28c3190a265142a36c0ff20b251ae41d86f0a4cf167c9334031806216740bd526f84da49baa34c05d25e5519e1fa843884d300f41344dcb881e00bc6e592f8a8cb00d40bd5463867246ba7a4cf4926dd5186297933d26dd517e06c8436889314bc2245267a4ce) (q (ReplayFast.packedGroup 6 0x10fc0e18f0d01d6509439a872f0b5a18ec0f486e900fe10ec2b184071c2206ec70a8dc125da491401d85d30ab638d40ca8e390b8b093c774456380b610fc0e18f0d01d6509439a872f0b5a18ec0f486e90b2210ec2e2925f23ee158a374c0071c5117162d681c31e1a00cc0178e0525da38522b1c43f087620fc23044a581d6509402d8671071710fc2e0843b03861cd4174873305be1cc42d385c90b12065c4d889ed138a10142fa866913ca06b410882290716497424e86b7294a02121c5c9e5080a1ccc3978827105247dc44e864d0ac60e2c3528fa6871710142038e2d0e5e27a421d869125c603346f8405b80b63d0c1c586691e8d0e2e0758f3b0dd23d2c21f86e91e961704075838b00b63d0c2d38f3b284a10ec39a8733071a129420488a11c3220b41c780530b891ba61c58665838620922e2c0cd1bb9129602d8f430b4e03aca12843b03861cd4399838d0b921cd4399872f0b12065c4f486110cc63d2c2e0864d042224ba1c6cd21138a3e421c5c05b1e86169c0758f3b08763934220838d10520e2c779438d80ae1cd43998731071e0e3486e85b70b8612747a5927b1ea626c42fa86e88717227448286631e95016e0758f3b00fe10ec2de805b1c9a1924416888b1de610ec0e181bb1e2e3774922805f25ca51dc7a990ef0bb9016e1c585bd00fe10ec0e18ef303763c5c6ee805b248a4b94a3b8f5321de1774442925b24ba21cc24e8eab052e1dfa1c5c0eb1e76070c21f84411e962094726407f81d610ec0e184a51e7601fc73f82930b8a3d0c2de9477071638642f0888524b619240678e4c8c93015c22091ac8717024c252807f1cfe01148cf826b1e2d01fe07584a5070210ec0e1807f1e8e3c342d68e191de60e2c33283e30cbe3d2c33980d31c990e2e32f89131e7501fe07584a5284a10ec0e187350e661cbc30785c500fe242458d8b0f0c322b7c338927b0876070c39785b10312046c7a7407f894a17147a185bd087603ac07b838107c601fc2d8838b1ea603dc96194ae871712942d885750b8a3d0c2c685bd08761784442925b01ee070c4398eab0ada52ba03fc5c501d60e041f1803b07be12947a1858d0b7a10ec2f0888524b6070c39a873305ae0b940ca86ff1ea643bc4398eab00fe49ec2e789190ada502a03fc58d0b7a3cec2f088851132221c1a98f4b087e17fc324838b121a01fa37fc7350e662c541c080eb0b8a0f7c2528f430b1a16f421d85e1110a50941a981c30e661cbc48d88db121618443be870512321a2c3528f4e8b8b1294075843b0386169c37f8f3b0e6a1ccc48485890b8a244e7a5843f16211bfe0e180eb094a169c332cf3b0e6a1ccc2f585890cc63d2c21f890e894b03aca12843b03861cd439984a51626169c3328405161e242c7c846659626169c33280eb0876070c37f87330e5e1a9438b8f1e8dff1cd43998f7d0dfe124c4898f9096271294332803301d6509421d81c3162616c458c85bd163e48c47be4b1fa0ae47a474d4b199ee63e742028493163d2c4e25285970cca00cc075843b0e661cbc58c85bd0bc2479c443849323ee415c5894b19894a165c332803301d650941c0843b03861cd43998f73080a2c3c485925f07c6207c01d8893032607a491b927b1f31129633280eb08761ccc39784a51eee16b43348f730b7a479c2498b139ede3a9c7be44a58876070c58c8b130b62129437a8d2b0e6a1ccc7c285e90bea24242c44d2b8386141c27e84f50a0634ac7c48f0d0c012c4e3328b1901d60e0421d81c31d16175c1ef8b1309263e3a745c665163203aca1283810876070c7998dcd09262c4c48983e107be401c7454b198cca03aca12843b03863ad477c8f331b9a166c2498b131226401c7ca8e8b1631401e0e187350e663c342d68e291f2317ac2c44f338386101c07f8b1e9df316f41e286651d6a16f421d92311b993ad6399872f0b623a9e38886a49d3716f41a44dcd83863e9c7868e34963310ec0e18dcd1e1a37c4029802925811bfe3978b1316361a447b7871b1631199637f8665255603ac78f4907805e522a37fc665120e1bfa745c5a70876070c39a87330d4e24241ee8f889b9b10ec6e08e2d005219749398e30920f101c20292ab1c2a070c7868f288dff1994075942503862c7c95586ff01d650940e1872f164e10ec58789070d222c9426b84d9164251b459149078cca070c1498f2e89db11f4276938e8dff070c0759425121610ec58783810e6a1ccc1ef85a70d4f17242c4466581d650940e18e870ab639ec58f8e8b03861cbc59386a71d361a4438f8b248ab7070c20284071d263c3470244a58b621992239cdf103763c1a1edd22b1c7503ae2398f2101d60f6c37f8dcd08e6156c21d858f0b7a50342f0888b25623c5c8038dd881d71cc439781c308760d4c22a80eb0dfe37342de8559120e11cc2ad84a51e2d241e2c7890716362c7458b85130a5e1524435886d119a47049b7874f0e9a2c1c15f873f0bfe17843ba88871df22c626e6c55b08e63c9258ac5d30b111bfe07586ff1f223e3c2d886fd0cc91bfe2398f2f0b6211cc07587330e5e3ccc37f86a488e711cc2ac8af58e3e5252441c7330e62174c14c86ea88e703ac7c8870707021ccc281873109fa220a08dcb1b16261a5c57a40eb8ab60e0408d8b1508e63e1407583e488e72c5408d85c30ab610ec35383db21ce) (ReplayFast.packedGroup 6 0x4762c88dcb046a3d9c4128e508237000c79b859100b61154a12843b03863c340758e1d03d200bc2039055103e47dc3d3888707e639444128f670b72177478d94992586526a002c005023601fc6f8411b823601fc7c4411b80c200ec0e1811a800b001401d81c3023a01842ea92031e42070c27e850325d236fa08ec06102370f2c041400582360d6c02d8455284a10ec0e187350e6637b46fa8ddd0b1a17341a884050b1216c46fc811d031626e4443888523ee22b482b8365000a37a4346856f0b9a47d403682852406127425d86cd1bf9062e6f685bb1bfa01b4972940d161e2c9438283e8823b1bdc6fe8de9293e376208dc60f01a318f402d84550ce1016e068805b0006046c3378f5e823715840688f250236016a068c0d100b6000c08e86671ecd047602d811d07864af208ec0d100b6199c7c640d180b60344777811b00063bda068c05b023a034401d8061078e1f5a068c05b023a034478b811b838613f428185d523ea01b49748299242e480c1e184cc81a3016c08e85b90236163421d81c31b96062c0688dc124de37e417591f7110e177437a86f7110637f2175c43b038624c46e492ed1bd20f0c3ec40d1887616346e5863d0c1e070c0dd879f110e47dc068843b03860ba416b820b145638d44988e05045709ac8e1418b80b6046c21d858d1b96385402d811d0c7a070c068c2e905be03441148e06823b046c2c6800308763cdc6e58e1d023a1e7c44391f71e3610ec0e1926f1ed224c49558e82823b000c08d843b0b1a3cdc6e58e1d0376036c6f0411b800610ec0e1811b1e6e3d8c2d6866b1ebe04746f0803b032a093c78d92c3248a09ac7b58f691dd23a0a08ec66b1ebe3bdc21d81bb023a1e7c3308f66823b16440e18f0d1c3a00bc21d8887111647dc958836b00ee014475780ff24ae3a0a08dc561023601fc7ca411b8cce046c30d85ad257a0f1c239411b8316046c08e8fa308e203aa08ec43b0f3e221c8fb811d045600a40178df101b638b2115c11d0b2210ec0e1836b0456064c0c785b11f4e24c4749826b1e5108ae02280ff1d25047621d81c326f603ac010811c831701fc7a3411b86b610ec0e187350a0e1ccc17584fd09ea1cbc0c585d10d064dc42d881891f4e3e241e1811a83170d6c0e182e90e660b5c27e82df0a06381c2ea91f500da186c9b8818b257a480c10584450786048c266405b80063d5c02d8f7700ff16b430d405b9e3e000c7ab85611ee601fc7be800700b607a479d85910876070c39291f500da4ba414282991d663e0433a85bb04563dec4128efb1caa01542ee8885111622b495886cd093a441c7b783cb1bca00a4984422b8b7619d42c883510bfe36ec3658887110a1d2c3a4889123ee208445692370c3a05b4002816f0d9a0ffc2058739068a0daa03fc7330e5e16c43568f1e80b7000c7ab85611ee6509421d805b1c4203ac7bb807f07163df203fc07f1e3d03ae39a872f27fd01fe0038f3b0b22241c8fb8887081e01fc3838f810b76177203fcb9b03e63bea02dc0031eae15847b98f3b0876070c02086af0326093c2d88f7d000e3c7c1358e870b2224c43c391f70ad64442003c6f71f023c7ca4f8f6e800703ac03f805b0006001c7b9822b1efa118421d81c31e1a16b477d81bb1bca3c7c01d92c325da467c7c085c51d0d118607580070ce2000c075807f00b6001c7b9822b1efa16442de843b03863bec0dd8de51e3e4b0c2e78f810ada1bdc75985dd09a221ca115c22b1df50e2e0e18a2b1e3d08ae0dd8de5248a3c7a003c6690b4e1cd439986a70386004486f800301d63ddc3318f7b0bfe170402d859706a610ec17482d70e5e082c78f917f0e3a49bc7438f7d092624c450088dd124227f2001c0070cc6016c0e18003080a101c1158f951e1a38a2115c0070cbe001c02d80030cca16f4202807f087611cc37484411e52442c9619245010a1bdc7d34003800e10ec0e1838b00063c3471484a50cca3802001c00700b601fc21d81c30dfe3e54781855b0b2e015c2208461243e20fc41e8003112247dc92d87ad28e602ec2b4822b0c3d1bfe003807f0876199425286e98b7a10ec0e18e5f1c8e173c0dd8dc51c924b0c922856d1cd6399c71f86f7201e21ca252c441135e19221c5c00700b60e2c25245638b9e196a252c13703862094723438b894a016c09b8093000e01fc07594250876070c1c586f50ab606ec82a881f108211842338547251e20942e787f11c923e2c01d82a3233d156e4128e5a8717024c17482d704160e041c58f9503e62e6c5c2922907bd129632f8006871716f483a413780ae11046ef400780b601fc07594250876070c39a872f071604dc7d18f0d0b5a18ec71881e91e16101c00384411cc612946fa86691f3216f42c8905523ee3cb4443924525863ebc2ee44a587021ccc27e850303763e6479687090b9239cc2698ebf26e23ecc25389c8826f0e2c075805b284a10ec2cb8405094a37d4014925f103647dc92d8887026e3cb48bf87091d2e04e475f41379bea0e043988f9907c616f44dc8d29026e3cb437a86b711063eca252c05b080a183c1c580eb284a19c421d873505d21ccc16b85a711be0e342208e63019a082a1c5c0eb284a016c1c0838b087e10ec0e187350e661cbc2528f0d0b5a18ec2b19371136227141f184071c2a4bb4922855b1c6a124c4ec456380b6)))) (q (q (ReplayFast.packedGroup 6 0x21ac43688330f764704701905910f206542488677049e00c20cbc4730bba16742a880970136026404983030a4221ac43691c110f2397499588190d16100c018d1c11cba183c43c87bb20b211cc1ac864f0bba167421d85210e4e1a0c3468031121e24d4893942721da0d344a8822f131500c61ad835922c63ce479d85850b0215ec1a785870a5a20cc018819704b900c6072816b00621f443bd83870ff11a362bd8011032a380c492468386b60d649ef4661869a509a327c477087518763dd886d0aa1186e9df88c88bbb157c1ac8f3b1e7217422cec473087611dc50a87370af6161c1ac89f70d4a15be348917488e710ec18185210b3a198423984d90ade18742ee861a8c3b1484181859d08e6136432789f689b3135c26c8a090c3a27da2b7c56b08e616742b7864f13ee27cc3418167131d1a0e3e3942902ca23ca332c53313c1193e2ce84730ade0c0c29091191416187623e90d901fe17163de8851092d15be26a861c88e7167429085c507fa11642b5886d0ade135c239911913b117162ce85210b8a21b4332856f09ae193a2e2c45506b21eec21280932382171472e466189a21154330861b13ee1484332886d238239741ac87bb084a024c335c60f086e271a332c54d0a5a276230dc4550c36271a330c4d10876167422a83030a420d6c1ac84a510da177432784d70ade273486c87c31196397430784370bea03641f1464f8bba148488c8a150a9a14b44f2456f8ade15322eec59d08aa136430d911913a1167622a835b06b20f7c2fa864f0b3a177440783030eca1ddc3309119140e4b7c4c74661944a4b7c4ce464f88aa0d641ad83df0bea167430eca15223227da30dc523084d177622a83590f7647042b584251cba024c3078437138e27342528f3f1e7a17462aa85572399167622a83590b3a156c43687bb238215ac2128e5d0126171630784370b671cb44e3459d88aa0d641ad83df0bae0f841af85290ade4dd4264810f0d6217d40378303027e51bc3db88b90df627f22b7c52d0a5627722b5c3030ad31eec8e08f750849156e290854c88e7274422c89e4887711cc4dd843b08e626ec290855b10da26c42b0c52d0a99156e22a830306b21eec8e084251cba024c7ba860f086e26aa268c407080a3d0225ed1e31cb912963dd91c120b2124c43c4473936e0c0c0b38165130a239c18b90f90e59118634480f7019110ee181855110da1eec86c89b6884f0d741ac93a7086a183c0498f4086db124c1b6440b806e3a021e8d13d094e42c21e7c0df01b20f1e819825d03de44d21e1c3b50b2200a492f927506c90e363358208852b0a54982438b80be4bca1b2c04f076a01da1a2c053004e3aea175d213065624ba0cbc589032e004480f42379ffe3f340db8fd6845744ac7e8402d880e00b20e1c59d03de182c88b411b836e447202dc593036e371a002c03506d5000e02d80051ede070c00184f30aee109c17482d707a1016e001805b079e469202dc149000a3c7a012c30323aa3972002c0050bae070c00184f30b660d6439a8733234a15dc93d8ef4800b0014001805b07ae0f547c240058006001401290f3000651ec2e48f5e804b046c0e180030b660094976927f04da001422a947b0b6e13cc0f483590e6a1ccc1158f691d06163c77b81bb21fe222493d87ef1ece08cc9e28139042239447578297270108ae87980028237000c00285b30c363782012c0052952000a002c38108aa000ca3d85c9000a0f9c8d240058236000ca3d873506b21ccc2d9927b0b920524a068f2d000a1154001843b038608ac9398293004a08d60868670800b00140e18f951f323c343908e288457014c00287211b9e163c6e6411b800600140e184f3023637c20a4c55d15e9046e319857681a3034427940eb888210fc73140d1814e219a03fc64f0911016e8d28002800b000c30781c309e60ba416b820b0386000c27980a70aed000e00181c323ea01b42ea8561000a01bc02d845505be0b9403f92bd24060fa425e84bb1d720a8409c92ab1d1d01fe001861b0b62162c0e18e07042247d403f8561000a01bc02d8455284a10ec397873101a21014a5591f7110e03ac787811b281a0a6478985bb0dee177208dcb0f02920fa4789949f1ddd03aea55881f0fde101401481bb046e2ca459394511149034678b805b000a3bcc0dd807f0006186c2c581c31c0e08448fa843b25d20a647a990ef0b7643ec94e81e9045501fe03f87330e6a000c1ad80d11f4617342c485b11f4e00147a380290ac23e5421d81c31c0e209410880eb1e0e397c02780770f3a4ac43f7888b046e05247c48337010a223479440d180fe000c2b080d080ff01fc00140eb81d6000c03f8f0681d7000c2b0835b000a016c22a94250e6606ec7ca80eb0baa4dc2001c00500de016c22a9425000610ec0e18f3702363d7c1f182351ec63c3470e8ef7080e06ec587423580063cdc08d8f5f00b61154002806f07c6509421d81c3080a2c3c0dd8ef6823700140018f370052016c21d86691ec6165c202925f103e224c08d81e9246e198c7b3411b8b4e070c39a873321be0044353400580b61154a12800308761cd4174873305ae00142d385611e6e378446f86691ec6082c20286631ece0e34066811c800b000c002811b1bc104762218e508237000c0e1843b1e6e3d7c08d8f631dee04740c5c0d91c39) (ReplayFast.packedGroup 6 0xe2601a9266869f0d6c1ac8fd884570d6c1ac822b1fd23fbc1d18ff684570d6c1ac822b07560ec48b2422b86b60d648b683a72301073607f835d06b243640a582ff012647cc4a1410b938e1a444e84031806204142ae835b06b207342e8855f021507361ad83590abe4802082c22b03660414018835b069e0e241d884d107460ebc2b78ff10cc619a47fa8fd31fe6165c0e68fc9006a07c492c8e59246d07361ad83b1075e0e8c7f881cd272115be0e083a3075e166c2b7835b0bba44c22cdc35b0bba43da2b7c0d301b20ebc1d181b306b600d42cf856f03a241a4818808703de240c88b456f86b617748a643b9a30e07448a54389869e08ac082803106b60e241dc9181074e0e947fb81c923290ee6082803106b60d641dc80d9085e3fe404984250f86232c181871b142a4cac4fb442f8766413a1dcc1050062007400b801106b2006c4fb836323f610dc307859c871306cc018835b06b2154443687bb23820e2482c842510f2397401580930b36183c21b836d10461e2c0bb825d253225840be893303e644b47ea83a5039e44da1a7c10506b215bc1ad916300620d3c04980d9019e10947f390610f760eb4436916f0aa2198c7649172869f0d64082856f1e723cec1ad916322da08ac0d980310b0a16042bd834f002e00442c3902b07723f9c1d6916f0e36198c3349173224e45c42e085ff03e6410412e820902d616640bb893d12821f442a8877d10da1a2c82343b9820a0d642b7835b22c6034c83083b90c1e197c72e91731192112c41b855113c10ee61ac856f020a449c8b6902b045645c40f983b90aa221b43dd91c110f21a241ac81052056449c8b881f3045600c41d0830305ce43642718937085e259a1dcc3030a4216cc1dc92a3142916ce2c285810af6161c49e8f5512d915be115810500620d6c1ac856f0c9e459c1da8fe501b2034c81485b306b60d64332865f22d516ce1ad8359205204140189169086e10242d989c48ccb0d641ad905f224a459c1da8fe50c7a110c4f0845d038227148298fcb03de24d2327c56f06b60d64018864f22c915be01883a90756007400883590ade3fac06990650882276408380ff212115be018822b0ade193e38d83a109c51776334835901b210dc2d989c508ba27822d9c01d002e004400d845708b647ea2b7c3a907560d647f4917903a24512115c0310742005c0088083020a00c42d983a10b0215ec1ad835904563fdc7f38fed074a15ba115c3a10b0215ec1ad85dd07460ebc7f7822b1fe117761d085810af60d6c1ac8fe91fca0ea41158fea8b67041401883a10b0215ec1ad83590bba16cc436855107620eac1da91650456459a2d9c03106b21eec8e085b3084a3974049860f086e01d448545dd806201d448b45b380620e842c0857b06b60d642b5838922c60eb48b6856f9ff208ae38d85fc820b041411589f6897b12f482c447384820c249b443b98ebe1dd450e9331133108cea15882e8457037406f8455006211c4119855110da1eec8e0822b084a39740f985210aa221ac43691bd0f7647041c48ae31cba25844e289330c1e3d54876890b129e08bc855898702c623a2119c47101be0374082845500620c0c290835b06b2154443687bb238241642128ae310f2397407c85950c1e08ac0f983b9138e08cc1c1847322c90ee600e80170022006c49a89631eaa43b440e42338a5a154443b879510e220c4435872707da218c41986770ff21fac4538699077208ca115c35b06b219bc11542338472498c11944a58ff238aa239c3a106b60d6424e838309c21c7c8a0443b82da05bc3fa410588aa04141ffc0e50aa1041608292ff08aa1cdc2c285810af6007400b80110b0e006c4b680dd009611c48fd852713c20fb41ff860f0c3224f410490ed0006255c8e6843b0f721cb221dd1bd119a42ac24488f70a8a28721ffc52108223972082c45500620d8c252886d0aa211c44e64031887611cc0828557006211dc4fb801d0022041c07f9096806310ec23b81050aae27dc07f81050aae27dc018843b0a421c9c1ad83591f62416450a87b90f86135c4658a091cba11f4332860f10661c6c1ff83e328be27322abc55d08e6155c4de856f0abe3db22cecfa51cb915be2aa91cc89b30c140cbc24105461e02082c4730aa2065c082843b06b221b43dd91c1084a3974049860f084f11b421b41978062065c43683898f764704212840f1cb9065e2398550820b11cc2a8803110da12944e340e5a85a21b2018c64f006210ec181852106b60d6407284d90bea0f7a072c47306b200c421d852101ca109c27781052552153a082c35b06be14ac296852f13ba04144f640e586b611cc1ac91631e723cec01885dd0a421cdc393834f0a4e4734294854f10d621b43dd91c120b2109443c8e5d005616542d980970c22100c41980e50cee065c24887f70906276446e884b07121e220cbc49f22ee1c148b6410589ae0412018c4730bba0c0c290859d006210943dd87c310da232c2a7852d13ca4cac4ec40318126193c23985dd0b3a1cdc2bd858706b200c40cb866b0d4a15bc4ec466b88e617742ce864f012600c40cb835906061484296854f10da470472e932b0cd5065e290835913a2279421b852d0c1e153c8f88e5c8063024c32784730bba167421d85210e4e15ec00880990136025c0cb89e512821a0c29683ed0a9e)) (q (ReplayFast.packedGroup 6 0x6e3ba801a80634cf498f401b82ce0ee43b8859b103e237429785150a9a21ac3fc81670772006c466931f091200c44c089590f9623b200dc01b08aa059c1dc859b08e215ec01888f28af7059c1dc801b0b360f94238851508aa152c43687bb0b0a15ec9e6458585fe20bc346814c8af71db43c3455785464b121aec323096d07361a6912082170d340e9401b80361dc401889428037042c00d816707720d741ac857b086a10dc28685250c1e166c1f285570a9a21b43dd91c11cba07322c0c515272915ee0b383b90126058c3f4851505fe08ae9ce814e8217042c11581670eea138a2a4c2ff21b10f96297891682171dc42e8401b82ce0ee400d8683003616042bd858502161dd42fe410b86b2042c1f2917106b646142c2801b0b02161c2a481d105660aa47fd87670dd60e9c4e0897701091526085915307cb19a42c2410b82ce1dc408581051285042e0b383b90eea1dc43f5859b07ca27544e9852f0a9221b48e0810b286d0f963b8816707721fac2cd86190cd628a200dc66502ce0ee4008801b0b3602ac28a85850ee219a43db83dd01c202b41f247b78022006c05583a1002e0d648b69197226a466481985971b950a5610f82948ccb059c1dc86650b0a0f7446f80ad0a2a166c3b883e582c61edc3f493950a9a0c8c4368a2923820f9246fc011003602ac0704585802e16142bd86710ee218ea332c7710b0a15ec31d835906b60f841ef88df02ce0ee400b89130cca11644998919087e44bc0f890f4923344ec0f8910e9227005c1ad80110036468c89c9189221a10fc49a81ef015640da487c0cf045123f60018ed68f1b1e3439f48e9800609740f88efa8ccb27a44e2861912690d9e17488fc823b0ea41da8fe481d704740758f7b0896395208ec01706b63d9c08e8f5683ff36e46de81ff1ef1072e0018204802f005c1dc80958aba025200bc63d002e072c33288e90fd6504c1b38ddb064623b60b187b691d3072c00b863d0a2a1dc4a0983678cca14540e580170a5e18f46ed854f06460c84487836711ca2534439c0c52211072e33281cb002e18f40b181cf0a2a506a341c683138a11744d8468388b2116c4d541cb802e199431e81cb06464fcc9a841cb91da116447440178b36005c4d3877111b9005e2cd866513aa199c1ad83590cc6197c34189c1002e1174439855101b221b43dd89130412072c8a89143074a4522341c6670b3619944ea86630cbe246c28889190aa221b43dd8683123a08bc118895d128a24840499406924315ec00890ed268d24662cd86651232275248dc59b12422704341891a92430d6c1ac845d226e449c1d2912c92370d6c1ac801707c601bc1a08811098e050407f8a06802f005c00889c108ba020c439491988b227b248bc52d13d9244e4ea882f1289243e18c831d12e90d9e394863d10d621b446691f90ea21d3418c8987132a262c1f683670899243629787d2921714bc3a64909863a376a483c61d05cd23ce3f589d31452250c335c52f11e519963ce86650b3618f446e852f0a2a376c2a782bf10da1eec335814c920b164401a81b7244d19961ae835908aa199432f8433086e43a4049850d0b36151c31e88dd020a241428a93510632058c4d049058f6e23749bf803111a2250c3dd9432920724ac417898691fb000c10348f7a90651e2479d39b105d239e17f81f3029d23760188a2891b721dc3ca88b985ea3dc2456c2f709d1229e1788f70914314543ec489d8f760b9a446c03112b121ce1ad835910e63fe41d28889875a3f9a439c35b06b2458c217918290e3436407f90f0907f045c76a478787421e1a416c54d104f0bdca27474b86661d2a353c4590a9d166e2cd83370a8e05a40a186a70a1a1d643fc852d1047153443687bb104319ac8d7481f8062288240ec83b21b11fe601889e88b371d9c2cd411b823645422cdc7590b351fae289851113a51fa6296853111d91f662a587d790760b9a3dbc03111f9073e0e789868f5b42fc85890b9208619cc80847398006407a353c73121f90ee6353873913320bd4008801d0036005c1dc879d23f6147c0a687bb101e0cf41dc83190eb228723d3c173046243123cec4710ccb1494332478ba5264d3c24c478789c608aa3bfc141098e204419e46ff8dfe507c7f1477783ae02dc3f4474b8cae08a23a4c6311bd51ce6018877114311b3618c86cc8e4b064c13f46af860a1aba37fd421075a0ecc8a0468388ee1a0a374c69123a11b3617892db25bd1b2e8e9814c8d5f0904151827c8d5b0bdc7b846a781fe27da346c0ff138d19ae01880ff1401193e19093508aaf00c4500435f81fe51720e7c4591315025604a816704561dbc2ab89a0812b1d940e7864f063202542fa835b06be00c417a876f13d2288429c833d101a23349b7934b0d621774507466586ba0d649c541cf80621dbc5144195839e06521f2c9d526ee251204ac35b06b2193c04a83e48c9f08ac2ab876f137d177629f84c88ba300c44df43d187a244ba2cec53f0995166e01889a0877300c450c434f8b3251d2115c359077216742cd822b069e07448a283a3229d16ce0f882dc87730d6c1ac91650b3608ac2ce9181075e0ee22cec0df0455166e11583a1002e0044041456f83de40da1a7c34f22da0e948ca434f87520e8c8bc422b86b20d6c1a794030cde08aa1a7c22b0cde0d3a268c5410a15) (q (ReplayFast.packedGroup 6 0x1cbc2818e350eda1a54035860080a300cc04283af00a2197c045802903760d242dc9273078a4af470e434980063b8c0168e308117022c6fa4051806602141d780510116197c6fa408b800637440db80350b221cd439785b90f3e241444383fd23ee488c00282dd02f207a431d85a91bf21db434a8de900d71c7c6a24051806602141d780030a0e13f427a8503005206ec045865f1dc61e7c939888b135a4ac42ea807711fa01440358ea08117004425a81bb00520ebc2c8865f06921e7c443888b23ee488c958800502f20d9403b810100a24af47288eaf1d06022c01f904a86934af47b3408580063b2c04281ef1c320d2406c8ddc8693000c1a48eca810b000c76580851bba0d2625a877c810b0ba416b8003010a0814044c011006e0b9428181c50716017c95780f526cd02160018ecb036e02146ee8349038a2b7a042c0031d960ed401388650cbe488c7a588870b724c6a019c36d00060ba428382d709ea1cbc3988207086600cc7658f431e8e05ac2cc81f1036e02142da87130b2e2e3c5c88b85125a2b7c5c68611038a377444180271ea621942dd86b30111165e7a1834982925202042c0110e6a1ccc93d8670806713d4283843306da000c0428597006616d42d987b7103e09747be88e9006a06dc1a4886528fa488c00391c6903f00443db80030e6a1ccc20283af069219c477385890b963b5c775871f0dee349a3dbc01100060ba416b82070e6a1ccc76d8f7303e210145c283a30ce2524c2c445b380221cd439985b280670db404284f50a0e10cc00182e905ae081c38987b7006616ec40f8823080a2e140f888831dd5208e4418f80903f0ebca3e9481293e3e023dbc36d0b1705247c2403389ea141c219800305d20b5c1038033075e51f41d9825d1bca06dc030858b081e1e1e7108037038a020a2c5c8e9038a2b82019c59700060d2412e8405170a07cc7068033037603646e8403380061cbc9138033266e39c21a4c597006a07c4854408580061cbc7bb8edf1f2a00d42cf81b7075e162c38980850692221c9118179049e1aa2042c5bb110602122c5c0111f2a000c39a87330b6a3e9c2c585b38b6e16222c5c0031dbe167c01a872f0692221c7c491f724461db438f800502f21a546a2436d8022000c39a82e90a0e1ccc16b84f50e3a17240e388830b1219a4956858b0b4a198c337820708661e1c1b685b30f6e207c0a48f88903f000c40f882182923b5a40fc1f115be2e140da8405081e37940668e208f6f052479f45b380ca13d428384330b663cec7a3881f019a1edc2048e18903f52243bed2bd1e6d16ce00884f50a0e10cc39987350b12162c441881f1eee3df47c086751ef6000c12e816b06a217fc2df877d111e1f4497c85b31c4206d40668de4903f0e8c1d8881f1be222047b1481f80ca10143db87f9829237a23dbc00325e603343db81f10fd707cc70647b780060b9416b82810e5e2e545ce8b9b24d62d4a1b6c0031df63b0c7858f071de63c3c789816b006a17fc20283510b7e19d4425922514820db41d88e75071637523c3c0110b9219a433784f50a0e1ccc39a85890b4a10cc33192bd0f6e3bec7858ef70f0e3c1c779843f080a34823dbc0110b92071c174866305be08a4497805f0cde4af439987350b1216940a487b71f191fa65168b1d15d60f9458847b7a402000c7b78f5b1dae37a479f8035036a49ca3cec0031dc607c47d147879de60e8c77d476d806a47dc91180050d2e05e23a1c5a90d49052e07f814a8dd7004419582412396090c0a382d524aa069400f468d85c20b4c13c4049809213cc876901684df06dc0f7826e8ba3004405093e88b3700442d680ae8b0b0044097804a891f123c2c29033080a40b22c2c4090a1b103c8b6448fa32e40dc203917a87cb12248dc90aa87731adc9b7435b84823d121acc80d27b1073e18c852f0a2622b20afc515020b1c54075c4190af5025606283311071006e289882c802f513c2a64011802e00443fc4017812a0ee43ce93f30022166c00d83e513162764246854c802302541dc852d0022115423b847127e6152c00b810501d612344db40eb812a03ac00b41058036123c075c76b0f0d005e04a83b90a5a004423893f308aa005c2a5401da3b60b3c41c4011812a0ee429680112802153400bc86d0f76208400d8104802302541dc859b00361e749f98011134e073c2a8886b10da23343dd8489129a174448140118f3a03ac04a83b9003600440b4815f0a86005c22c868c802f005c1ad801d0ed613748c0844b23310076835876b09b9004604a83b90f3a14b49f9854d002212344e34011812a0ee4075801b002e0d6c00e801108b2041c0b490992126057c225903e81d70d6407586eb0f3a025400d81690a1a0ee42cd80170e8621ac43688cd0f7646bc246868d0b0a20bc19880c50452076c49b4743812a15841dc448d85ea20721acc0eb0dd61e7400e8011020e143404a83b90a5a166c00d8359131e269c4c381cf0e5203fc1f6908d245e1d0c246909a8dd7025400d86eb020b04144d046eb812a0ee4296850d104503ae04a83b90b36006c0b485150286473439780eb018a223446e8683864219ae323935081d7005c07545d18036005c0ed85d111ca1996198931c8ba314bc2a6886b0036516c3e589748b0f0bcc19e4585940e12244aa457b85ea4b7a2abc3250aad) (ReplayFast.packedGroup 6 0x1bbe17b935c8b37076c2cd46dd83b620e42cdd1db0b360812365c2f50d9615ea339c3190c970bc429092fa8c9348340ab4605a37a42aa300d4472155179e17a90f921b1179628d81030f15177e08b85e68b6f1c2413183de8b6b0a5c71d445f8752117c93891ac8b6707cc04e459989e64f9c21b45978c06173402d45938a1e15322c6c5310f89162e33e86fd0ddd1626302808d07f500460088e568afb004474a455f80224f3a2acc011246912d60088dfe818f00440634445802239f21edc0111d610f160088f1c8717004436e434980221112097c011025d02be00880ae85070044141434580224dc216fc0111bcd081e0088dfa835b00449d7419580224eea0c5c01127490226008936680d700449414061802249ea02dc0110b11007e008801e80a3014483684412315014621f844320cd00ce01d8194800b144c297878c800301ac2eb8001000601440e9803300b63b942e780050e62503458e8aeb257a2c443238f671dc612d46fa405b80d6175c000800300a2074ca068005006613f416f873105ca0b7403281610fd1014602f8005006600040358089257a0b7c172806105ba06cc02880d901be000c02d8ec31e163bdc77d82071d49016e001818b1ece3b8c7188f7b035a016a0c5c0030316097456c8e208317000c28384fd09ea140c0c589ad1c1a19cc0698e428317164c56c8e1d03163822103c593031701646e7405180660142030c05123564af403081b301a60d24777818b1e5906b644392230af9062e0018207110e06b49118ecf0afa062a103c00326363b1a0d6c003110e2214911925b21ba390c2be80d91c01018602f81ad255e4b3401b80df05d20b5c00182050bae141c27a872f086a001e06a8670800b001c019806b01be4af42eb8005007a01449b0867080a31cd43988562800f00cc000806b01124af42eb800305ae1cbc39882e5281a074c93688f70ab2001c028871104f61dd40308ae915f62bf45798adb15f2052611681ce80c30524238907880a34c2c0444033811200cc97740358a324dca019c01100a202243888705000201ac95e85d700061cd439982df05ca00d493d882500660d1415092cd222500ce044800100d6175ca0687111dde175c00182e905ae197c33382070b6a49b40198ade806b014400182d7000201ac95e85d705d20b7c11480d3281a035c067926d040a2b7c777803500c10146000806b0bae000c17482df03a64f5400887330e6a06742c4865f00d6175c000800303a6022438885b50cce01421b6c03d06f10d262dd85b91f650b7680c82a103510aae466848882f323643ca8f708293000c7638f2f04a639ea016c003005a3b0c70881f51e0d01ae03580890e364bba09ac5c903923e2a044c0011e4101ae792800186da0004035948f02f101ae00080df00d605e438f8de880d7000403592bd01be0d2416e8003026a520c1d680071eb63b3c7b5871f011205ac2c985bb0cce19b47b48f671ec61bdc33a81f1290e17fc49f91b2826b0e2c0a4800108aa000c17482d70e5e1cc41a6855f02f219b415582b1040e04d46a38ca519ce315c17b8119265904d61e28319026a0cf44068815119a20dc395855119450f1661f828d1919052600082dd08aa13f439787310a0605242648d3d1a760d342af8cdf28ae34e21c5c73100d6000406f834905ba4af43fc838b163a1cbc58d8455069a157c58b9457160d0e2e1a48003075a520c7678f5b1ed6001c38f80890cda3da47b186f703e22b9a1a4c003036e06ec6e8434580be0ba416f83da85bb1c1c4414179869a157c947408b80063b0a044c7330e5e4f5a000c00100d7052477f4005a8fa4c32000c005000200f49b0806a810b1484a18406b800a0004028c03d0a0e13d406c843906f10006002800706da000c95e803300d6000412e8edb1dbe374476783b50b1a06ec6e38671110a496c324805080031cc4042926d036e164c5c88089110e2214911925b10ca00040138de51bc2373c8d687f11be902260db80891eae16f498d4089836e016c2f2931b0dea1ad44418f6a810b3dcc7ca8ded1ebe16640da83ab068901ae01980070e6a1cbc2d5864b0c76197c030806b1ee637b47148f5f1f3206d4390406b80220184399873124da06dc5c88adf170e4eec2db819d26362cf44438647244615f4718406180060182019c0030066192c32f803500c3097476d8dd11d9e383477181bb0e4100d60f78e291b8212d470e4033800600cc01a80611dbe3e5425a8f6280c300d40168043000607c476d8ecf037616340298dcf11761e7422080519c861cd439885cf044e196a01ac0031ba207c46f8403391d23dda016c003005a1fac76f402d83e207bc716400780060ba416b82050c960d9a002c36d0b1600cc00187350e5e001412e8f3b006a167c0db865f1ef616e401680070f3e241444383fd244618ec0bc85a91efa4e1c3b6806b1edd001e001825d036e197c7bd85b91e7651f4a4083b30e3e379403080070afa1e1a003c00304ba167c399872f2446221c2ef80070e863df2016c00304ba06dc79d803505d20b5c0f4820510ca488c443879f076602246f2400580660214028865f075e000c0028ee3036e03641a44005800a000c41040058b720ebc39a872f036e00b4482931b07fa221c91182dd03d218ec2d480d90b2200d4911817923ee001428384fd09ea)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xd4c24a8759142d238e11e8256892b0d4c24a88e291e31b9409748e386a61d7c5094495892a27d242ec16311e9215e1ab83550e5223c2418c543035a0582171c2e32719106620c86ac8e8303743a086708f2314e44ef45c5866a1b947c1445388a61e440ac453786ae0d54298922e8823030c05f801e876f03dc357435386a6059c3b9876f133621744cf435988224dda1a9c3530a6e215a1a9c16512ee0d4c2e289d686a717141a9876514090d4e29d831706b20d441a983e5124246f4466815926fe1e6c22186b90af6204c41883b70bb6254c471897c86b31dcc1ac876514450d663b9816511f2261429e852106b126163b78a1e9307147c1a4435985ee0d541ab872906b1260641987b921b124462e28a0491e314f441948e38332244242bc5c513691e2e080877e8ec30bd419c8ae28eb71e2c1ce45378eb6215c29b816511fe0c64478475b8a6e05943ad88fb11c61d8447c48f18bce23c24bbc5c511e125d62e289fa8bcb1a542f245c586a20d5c28d80ff0b8a436a3c5c78b101d1b6612086d892e7203ca2448e3a23223c242bc1670a6e059447144958a420d441ab93270d22125229bc76f0a6d1da63ca857a8a6f14dc3b48167133d1da629b8769144e0c8c42b47698a6e1da44cf831710af179c4ff453792ea215c4ba87270a6e0d5c1aa8521060620cc40487b9101a22fc3e3905921b22b8c39e92510d1225cc9ec898c92e703dc4bb924112e61abc4c1497782720d341a88353229645141e08fe092eb1c9c1ab83550ec21484181897506b214ec4eb911913c525d63b087691336217688c898c86b320cc1ac48578a7614f44f547cf86a20d5c3488519092a10a229bc35106ae215c38085370a3625da29bc4d510ae1c044c0853712ea21743e79429022e26343b49241140926064f8851b1301215e26a8857130a13944ba851b13e1261626a89850a7614dc4ed498590ae0d5c1aa897513e22604426885310661f0c3948a110ed2436c4c9498186a20d5c4bbc0ff092d25d61ab8353022e12a24b6c305250106060c085f303a5259e063816092c736746d992ff190d25861aa8357101100d64d48035119213ac41b8592849b09346418d990d2e36ba4aec63323d9256600792ae92af09049f2495582ca2a7a4a8c68709e2140421c857692630704498494f8c1e3c623bbc6470eed253629f9202928b03f483e4897867e380c40747ab8f56225a4a1c09b1e0a20ba4a0c33111b924fe0c08dea927b47d4a1147398a4a1d122d8c05f007616c439c493781c601543bd400b80aa021c005460b848e4e0a1a7c34f03e2182a49ac6d104920a8220ac619082924ce1369114801f003c0068132926300ec872492d828a022416a492b8a5e48ea492d46b05cd2486406857a923b082493f84368237046c12e491b86561ccc41c873500c218b41b346dd8656076c0d2872f061a1b740448145257d1b76186872f0656076c16a92330db913a617a84e89233421c09c8fe0922f18e426f82930411052e28d814a877314bc1dc491382863e1a217c3af085d241600192ba8edb000c82045a78a861db2097c333025d16262cf946487b70b6c1ed442188421622019c5a700650d9e16b8366920718a471248fd85fe4b2247bc2f126590f1615383c491e751ec865425b8006096a1edc2e907b523b6124868691d34ad440648e5861a18e499c48df814e3d4246ec72f26ad22ee701904c915b0bd476c488f8a3e50c23a4c30d0e91223619c814e910b0bd4a31488385ea147c0a6471985021c6413c488185ee4f62432c65f041120b62898f6490470c4c2f34821a27e0cf240fc5310ab504f608a813c8ff30cf49a686fa8fe33c042bd47eb8cba434a3f4c27b08c209e23e2d0e3224607bc81347c189121f0446047b786260d22390c23d23c91bae18c82e313511a1634286eb21260ec484546eb874e0eac84646859f7a3eec1d18fbe88671a1487a434985f64bea171c8cb0f2a5122101c72106810736298853d0a7636220ddc265068104be32b8754807f10cc1938305042207a40ed8243007e06ec0a1850505c613fc16a925504f209f41a4817d025e1bac331805f00da3d346eb8f3102ce029c06e806909a6073410187b716462c145628b2d08ae1af475190fb1d6d1ede3db851108b228c4a2d8b028f6f28bc58086a5822a0c6c28a8ed4839b2c845958b3108b2080a0ddc433064e0c140ed81cd236a062473281bb0486010416f8348840742cc84281391fbd07360dd832703b60c14732803f040609fc2d480cf015f02bc11441bb8866472c19391c903b60c148e78205030e06ec2be80c1245506ee18281db064e39942cd8065251500fe0ed8433060a0c9c01f8ecd05aa0bb201fc433007e0c9c1218106837306ec0e681b9218906ee93490e103763f1a27ac0c7045110ce193830502ce058c21982e5000609ec399872f0d4a1c44790443385ca000c13c80f704f60004174850709ea1cbc39885af0b461a842d4836708ee10cc33887b70c7a00b43f492110f8a4c3c19187b920b22ea45dd8b9d08b2376a3f4cbc3175e44645e047c5949629347d88a448f6f4fb492a94348f3f38dc0ab479d83823e2a3c6c315045a4eda3c5c7bb21b51e1e30287b88c4b078c312477d845a23023b6c487024213323a1c6e10db6016a390c4190a991c6e18c934b0f8215ea38ac5150e29) (ReplayFast.packedGroup 6 0x252c67f49aba38239743078e0301120c240c389aa92970ffc67b461b8c361f644e3852d27a212745f4894b17ea0fb4393875f17ee1a9c1ff886b10da23348fc88330f7647043a6905910f2397407c86770b2a1844503c7f71095271e30d87d9138d129639383ed0a5a1a9c435886d0f76470472e887920b22b8c41986150cee03e425249c7a7a21d7c29689c70a95186e3ec861b140333f44ffccff223233da30dc7d90c3626766798cf1223233aa30dc7d9133a2fd45f9861b17d927a6983882f21b22de24cec52d0fb24f444ce86a7138f21ac43688cd0f7612244e3499d8fb24f44296854b10d647e44cd8ec4813f0cd4051809f019e20c24cdc5431ec2442431e899c8fb31f645f48ce90a5a14542a5886b119a1d642448cf48fb31dac3ec435f81360d7a3ecc5110e5e150c0a1854713fe2fac29683ed0a961f64435886d178a23348fc87bb105e2cec3ac8bf7275a266c23d832d0252442405680d70f2e27a41c0863d09a6132c36f84e30c6219c42f886e693ff1d64288814313fe0cb40949109015a030c06b80cf1402340429783210892152c3ec8ddb140b1ac44368c430c7a4b143dd82a5125e20bc338863116ed2806288852d0a961f64435886d23f21eec4f4882f0c7a191c6278b830c62082433881870ed927fe28889f50a5a152c3ec886b10da23343dd882f0912313c5c1830b0c62342c0a580931eaa082c16d89de8efb0bcc3be49fd8c4608224fdc615109527de044820a933b02b44f4499b8a5e266c4ce40318a5e00c24faccfd1a024e8c64841e587f207924f9c2fb254127c6383871f099d005600a922a931347044c449ed82524fe488449dfa702277a4c4d3491311277e88490a713bd27ae4838c8893d314b49a1406380c64822102c25b0409134639884d0897313bc25c49e785c203d403549e58a823d824f1caad28b632ca4f0c4850521277e8848f5d106127760ee809093b7297c528938514b9276653a938515a90a8617081df05421b7c02d48ed890a23b21bec37d0995275e091860a91db1b7c47649d599aa516c56940ed828a03b24e9c17d1d5a473a4e8d0971fee04e485d49cd8a26144460349c997a2040c60c49c79a161cb468f40e581ca164a4e2c3df007a0f9a4e0c1df0c4126fe18c8313150d26f62bd8c0893770c6418a8c1493730c4c18a8bda936f03fc6ae444f8a5a0fb422c844e8c37186c99348f18a8223c24dad1a5041125060ed8940815302a497b891c93630514910420d868a016c0c4820c935f14c49e3412b8256048c00f49ad8a5a23aa34bc9ad1896346c34b8d06935b4a7c62686911889188e311862d0e86197c71349ab80d6082a4d3c22f06811b6615386d88c6f18f49a846298c6e18a402d469f8d3e137a1b4c43506d210e2373c2410dce00424d2c69109312686388871f04f9267e37e870704f9097e001825e933b1d444cb864717e64c7c5eb48899ff210bc444916293370c84a204967989e34749c28d1e82030cc44b34035820200d24ccc4850d0d265e67e931f192126566c5931f19751b4e32b86d293270b9c63e498fa3621222446c2f51119189e31a862700b5211e2ca8846931b3e6c469441386c6104a4c5c371086d25d618a8974908f211c91b49878a62261a3c2c785109526263dd91b6930f14b455849858a7248ea4c0c31906263332454c5950d331a644548848926f1ccc919489386320c5c56548479126211a1a8c351126d002e1a8800a8f130d443c4477b86a21dea423c351108d212e1a8884a90930d44424478586a21e124bfc317062a29624bec53b12ed13d619881430c660c240ed8def21da39941b380a905be090c27a49778636045407f92dc92eb0c4c5ef474d8c861d342e1844c92df090c8e5813292c30c541a44953976608cc6b043b7876e41624a7c2ad1be521ee1a8830110d621b446691c126fe1e6ca1b873f0cea16fc2ca861310f5250e12087808dab0a8c36a4921983e20645e649118c32250a47fc3ed215602dc32393348fd30c240be82410fd1227e0be8e0281e303c444f48fb8c8e48ea47cc31905e6122411691b091eb144c002894f26a123ae99591f10b25227e034813290bb116432394128f9f09043c8c2a328111b5618282410f020d5a0bcc2f702f24c82367c1db0656472c7328367034e0d121adc5210f7222fc4738e5c86af1f1c468879b24820d56358810f0aad0d4e19282a306b50d4636a835306a225d44cd43518d9e0d4c1a8851506ae0d543c8922f0e4e0b241618017133d1e46367835306a214b44f389890f9e275a367c7590d9d1b563af86cf8d9e0d4c48889a48a6f1ee443588bf084a3dd42a7435386a214541ab83550daa14dc393922f0a5a0d4c0b188ea8dab1d741a986cf02c623fa29bc35302c623ea1a9c3510a2a14c436a87910a6e153439382c910d621b476a91bd0f76043c1a9899f022e2b8c9288a0d12de25fc37285568f231b541a885310d9e1454513872712c221b444f4353866e054c1a981688dab0d4428a86d5058614da36ac3510a2a14c42a6886d0f76054c367835302d21d7486c8a048d9f0d44297851506ae0d54394922e892b1b54367805a86a30d4c24a8a1b13ea1e441a98351132e0bd424a8a1b0e520d5c1aa851b1301215e151803e86a30d4c4fa80ff0a360d441ab8857109a125a42bc353092a286c42b885c892b)) (q (ReplayFast.packedGroup 6 0x516c302811112f61acc4de49d994d22adc40c8ab4868b363463793851b1d091e123855110da1eec43588cd013e058c3b38a31068a276418282a3140e27de151830513ed27662a8886d2382058c3b38adb13b2058c2a8886b119a12244838a68868b091c2a8886d10d646f404f8767146214448558249068a1544435886d04920c7c4d791bd21562334192937f042a0d3416642518aa221b43dd886b06064164a2c880501c619d412887de859b1ca441b886b1e8a08ec1668303120e31b2124d1bd21560c943b3830505460922503ca9f13122b5a4fbc7bb02c612245038989156d0d164838c6e849309047a287811b1d091e04f81630ece28c4123809f069a154443691c11462027c4fb8345049127de2a8886d15c2241c1828bd4868b154443588cd013e0c942a3879b1e8a1ac45168e0727550aa64838bd2848f0aa42a8886d2382091c124c9db14be0c144a1424785521544436886b064a1d9c1a58ae11e8a0b841238241049206840cf8ad9068a27da56cc55110da1eec56c4ae1a38230bc6169377270a2d344c48bd495bf01ec0704adb920e29ca56cc907105e2ce2503c82f148516362a8886b23f22334297874d0e520c8c9bf879b0b1a48bc31f86790222281a562c90714e92ac64178b7086fb0df42644a9f905e293a52cc0ff18392906296827094631dc404f4a2fa33244d4109906a8d4f2f9ca2d8a6084e3144435341b9869a06e212fc27104bd25b6192896c8b6307042d84a2d853a4ee24dfc317137d28ae18691fc944f071492145b5838a16d2410c2f510411e7e18b879e8e8b0c3431887449447057c6944a1d862a0c4c5ec49bb82be2ab24ced44918aa1ab461948fb862a0c6418b8a60813f027c4dd8a2b0ebe354c297899d143a352204fc9bb013e23ec22d8a2317f214b43af8d290912235c41b85931a45289660480b72729288631e923a91f7289c4dd899d013e28ac22a875f144a23ec6a88d530bea288247dc75f0a5a0bd4516852d01ca2ffc29680e50a5a23ec6ae4a2d85ea301c47d8d709457289c4dd899d1446353c5fe8d51062a4f246a44a23944e26ec4ce852d14460afc18a8c05180e23ac5ff4a2985ea48ea513c9bb133a289c5fe83150bce3522513c99d0eb2288c512c31506323022511c52d1409286e28a8016940b14543ec49bb940a027c4ce89bb1435288617b88f4937711643af89bb05ea28842b5904c94431d7c4dd8a1f8bce35e250dca05013e267422c8a1b062a304460991191815286e17a84590bce0cf46bc856b101d285e17a856b062a4132509c34918dd281604f899d0eb211640af89bb1435267604f899d13fb27f4674845b19b127f622e845919b527ee07e92dc8ad30c0c2b4886c933b027c4fd899d0ebe27f42fa875f08aa116467f8beb1a020c0c19088f4933b027c4fd8a051339284610c8443042d281622c8a0093f740ec3ac89fb13fb33d45f4832119d2191c28a935093f7027c22a875908b22fac68083210a5e14443b589f5065a04a488487d30a9a4ec49a880c314091816298858d0a9604544358605197127a64178b82939b21e433a89bd884a397404c80970c2218543c249ab920e29424cdc3091c06266c4c449a795c6299204fc09f2075266e0be82ba913f2f041198d6e90bb2e0c1198cf486bf4f441af885d0a5e153c43687bb07fe27a4675435f99e6347c6848b810a5e0d7a42ec3ff1a151e3607f88848c370c4c3f6435f8a220d7a305c5150aa221ac43688cd0f764f8c0f48cf5091b4e8c64741e9905e2d8498f8b8283b320bc5718b50813f26f430d81d9013e07a46049457180d07a618a81e9091a35420f4c52d03d2182c2a78513173a23e46b8460b90d621dc466879509121df45cf41e98a5a0c5428a854f10d621b443b88cd0f2a12244d394491ae22ca444f8c64813f07644de861b013e301c4e68bfd0a5a153c436887723821e543568bd917fe10a401a8c050db22f1a04fc1d9137a186c04f81e9172608b4a0b41e9862a07a4246c2f7289507a62968315173a0bcc11691ef2491027e0ec89bd0c36027c2968d5107fe352204fc515062a153c43b8795134e51249c9809f18c62c9c0be89fc83b3186c4de849d133607640f48a130a2214b4353886d23821eec43591f9119a0fb441791af21b62d345a5891f01f2504ca3093ad0e9a4e3431f86790fee27ea0f4c1e90f1a2ea41ff8ba083d30c5417a85110a5a2174924822d091907664cd85111422285c288852d0d4e21dc3ca886d23821eec43583ed03d2127417a91af280e436c57180f701f2025c50f8727271a3d9435688330c2219dc3fb81d9047e20142bd943d17aa04a4884860b018626aa50fc57b185d2866184898894272d041198c1294172e9c1198d8a9337266c5088c1307fe302a504d2c724c5266e288852d0d4e21ac8fc899b10ee1e5443687bb1412282a246cbaf091a152a4dec7590c36284c50c8bfd0a5a14542a788770f2a26f250cc3150a2a286428a852d0a9e21ac43688cd0f7612244db91ae942714443ac861b142626ec50c4a1d891a164a50cca190a5e286e2f38d7a94330bd4a294a17982a285629780eb0a9d284e28887590c3614b4353886d10ee1eec3ca8a090af6436c60e4a11862a1544507c87705ea388a506c5151295282e45c90db17b9282629689c78a22252e18a87d985ea005a30dc7d90c36) (q (ReplayFast.packedGroup 6 0x14444fa82f3142a2b6255ac3132861285617985110a5e51524faca1516e20bd455a460b806603a419880c522b204840938af315ea058c884851113ea182a57ac08914552bce57480e895d72eac2978319002d2ba60b18ae78a8e1de256cd44b0aa20c4c43687bb1561227e44f8db4956b0c4ca2549f588b227d2542c34d2569290e195928094770c6456a40e981d240ea518c2a7220926fe3b5886d10ee28c43ca89bf24c128c63dd8a951e6a269a516c53110d621b443b91bd0f2a49441ce81db193a326c98782cf23c128963e587b894171eec68f8ae323c20c246274a07905e2e0c86d8bae90c729f49d18abe81d31dd4074475d90d621b48de87bb24a22ac22a5c5310a22218c3ae854a93ef2b8c4178b5a93d71f4c53948f58a621f4a074c0330ece03a447a89eb0ee22b5a4f5c52f09ee1f7c43687bb105e27563b88a4c92472b8c4178a3a89ef14bc193851103b61f7c435886d119a1eec571892313d600fc27b8a85263e275227bc63109ed27ae531931f14e1248e403885714e523d6019876701d214c447a89230fbe21b43dd89e3905e1dc45e14923806603a43b388f50a62278c8de892324a214442a6886d0f7620bc3b88b6e93c714c428889ab90d61532491c0330ece23d429892b5054614442a6851110da1eec571882f0ee22d7247ac531064e14440ed87df10d64c3c431c86d0f762b8c43591bd24a2218c3b88cd690c7201c42b8c8a900f1b740678a2a8fbf14442a645378606144429b467795c620bc5af4251822a0c6c4fd40e98eea1d9c019849d01d2094433b47918a2208cc9518783149e28ec29793a30a9a1e4451e4783a54608cc40f878310d621b45af8923237a23343dd91c124824dfc3cd811302221e4e2df89cc8cef0844119830322324a8c33b83050f06293c4d58a430a5e0904151940904e11e0e9519119060608cc39385110a62207ca2d886b10da1eec8e08425029a21e472e8097080603dc07c86890d161844917880709061abc3c187df16e20c8c4024251860e278c12840e98e6e00cc193849d0f26227c0748a0a8cef14445af8b55124628ec00283ed08b218542c6425191ea1542074c45907fe14bc39383ed08b209c4431886b10da292c8de88cd23824eb4181828706464c3c920879b10f219dc074848303aa09423c9c793060e278c1388d8d25662ad24f1d1e110d926be4d8801e935714445218a4b147a1164018483b8a5a2eaa0fdc82f013607ea3aec4591b1d19ae5718b528ad3164c41d8548842b14546b78aad0a62278c2a6886d02a647049c284d918c9054e3b887671ae1027e5718bc68067027c0198153042a1dc46034215813e14540b1809f0066054c10a85690ece2ab418f8a248ad3354c3ae8d50842b058c10a83e50ee22aaa10ac7711aa1054e019809f02a62ff429682150ece302210ac7750a261cdc602854d274621ac4368bd9237a23348e0821524821e6c9c2810f0d62155c5e34153813e058c0a9809f006619ac0a98513013e00cc18f85690ece2892335c767155915a63b38d5282a7027c0b181528697353c9d18ca682a7027c01987750642144c0a9866b1541054e190851307ca353c57b881f27623b54653886d0d62043c8e08557270a3162019c153006628c404f834b08b23054609876302c623d4608434b82a600cc51884590696304a0a9c09f146200cc0a98775013d054e22c85110ad2054c3b38d8e82a7058c2978ab70fa6054c9f793b106aa31b22b4c1630ad223d622c88f522322aba47ac5110a620d122b4c5110ad621b43c9854c869714bc28883458ad21532166cc2b26ee2d22154cad726ee293a124c52d0a5e2ae2123cc2f26ee2d320a9d45b197500ce1238a31013e054c124803302c61d9c53042498066092210ad1c102c608544ed42498a2214bc2a7886d13562ba45758215860a058c15182410f02297a0a9c09f0eea027c51882470066054c573803313d5054e2a8886b119a027c5188247006614442448153140e027a0a9c1630aa221ac466848910da1eec01989f7145900ce3ba82150a62054c019876700ab14442a7886d238230bc61688630d4e20645a68bd5060e0a8c5704033842a144402a85110a62153c43588cd0f361ac48de9241021e3a440568323042a21b423b85570f760aa4181842515b2380c47a80930066038210ac7750ece0854288834b0a62153c43591bd215621b412491c10689085629885110a9e21ac8de831f02ae043c4d790ab119a18143cd937f064a1ac410a834d0aae0b324d5c1630f76297c41789ab14720c141578988945b0b9c5344247813e1dd412349958c5a392a123c247013e1d9c5188995145a2bcc0b18a6095e71444575c16314a600c452e4ae98aa221b48e0816313b528b604f8a31048e28b44ca89eb15cf058c182855110da1eec3b38ad7153e2b6e1a6898893d7154443691c10ece14444f5816315b6206453a4a2d932a154443588cd0a221224503c16314f600c455a49958ece14440a9834b0d4e14441a58055932a154443591bd24823a4402a851106464d4425985bf10da47043dd945b022225244e64995a8b62f921a5c55110da47043b385110c0a0d2c1a68995140e516c66b4a078a221eec4c4945b15612656a2d89eb19ae206461e46058a220c7c4d780b30aa221ac8de90ab27de21b48e087bb119a4ec49a885bf132a) (ReplayFast.packedGroup 6 0xb0c200922e8d4f058c3538fa926960afc86c8bec8d4f058c5f7848919f11816288803100aa0d140b193a10a9a21ac4668bf31a3a122467e43458a8e02ce3b8816880ab00c402a85110c0a02cc1a2874712a65114435886d119a1eec0b181e8868b02cc1a2889e8c0b144430286a70e8e25e4a22886d2382058c68f899b12cd25e60b18d128e8f14bc9d1854d10d623343a38fa902c62f5a3a3c16319291a9e3a383458a2214bc1a2854f10d62334353872b02c63262353c1631a1d1816288942f0c0a1f4c2a686a710da24e443d8a7515ae2a5c4b4c30915b524e6666945b15951816288893927461534435886d119a18148d38fa914a518165ef8ccb14fe15ac3024939848e1bc443591bd119a1cac1ae8a82848f33245638da924a246f429b40558062015428880b3048e24e44a9944510da1eec0b189e892a736b41198bb69273144429787d30a9a21ac43688cd0f7620bc49c8fa916962ce426c8b3a9273058c5bd42478a222424378886d0f7620bc4fb93e309b22efa059c511285e02cc2a6886b10da46f43dd91c1153e20bc1239333176d02ce28889530a9a21ac43688cd0f76470441780b3234e3ea451c40b3905e14445238bb5168a24e419193951daa1e6c05981110d6a27324a9c9090de221ac43691bd0f760d744178a4a9213254c6d4405595d2015247bc52b11b714b46c1474782c634721a2c51102c60d1468d44498d6e4ec202ac031285e1444224805515ae2a5c3e9854d060e29d43a3886c80ab00c4a1784490a2201542a6886d0ad636b4617887b863e20fa02ac031285e1124288854f10d646f402a8d1326662fda02ac511285e153c43687bb15c60c1c02a831f107e32043a38dac88931444224854d10d621b446687bb23822b8c46d88f71f52295452f887b13b523de5478ac910f629b246dca9315a621ec538474785462622224c511064620fc22488db26a21f4c2a684b31daa16fc43686b10d66043c08881130f7647042b587470aae344246dc511064620fc46d926488931444191883f0a9e11246ed886b10da1ac42df91bd0f7647049208ae3021e044408988db0d661d1c2ab8991139a344246dc7bb1326343c6d4887b854628623a3cc7f12d226f2369c80d06b64862360c313062e29e2352c3171c8919ae9e8945b191d0a1e17a85150a620c5c00b421595c63102018c2870ed600c2019ccf516ea33ac2978568806300cc14386d301d200c410a80c5221219ac67a8cb30626179c6ae466b8a2a0414297858d99e603946754587945a26fa261c52d002d12362468cf0850f151c01980e900620a1c10a8331018a130c884915919ea32cc087851505ea0c4c45c944b2862204422a8093098e4d8c07043ff955a1a946594287806603a40188287042a031488485150a5e153443b879507fe4e8c2bd8c8e87ff21dc3ca886d0f7615ec9f1434b93762a2a143c28708aa1d1c01980e90062145410a8331018a44248ac834b0242049c22d858714463362143c5150066076c01880e9042a031433291090c7a504c4848c8e842b40ec018c77502c603a40188767042900c60b18771006200cc07488db0a2a0c9c108899d11ee0ffc2c6824f0cd60a1c6b68af719610a1e1918211050e2bdc9a8881f10f64e52143c301139e32bc2a48287022a22fc9528e5d286e1b1436085950c261a62335cb9b15ee2d8a2c6c3230a2a14bc2c6866b15ee4d449ca854d196221ee4bc844310f5267655493a314f123de0ed85150a5e0c9c98789aa91b71dc428a852f11b623dc2a648db8a5e187428a852f0a9a2a1443543ff8f7246f44668e9126fe110c1ff40318eea00c2305cae314cd16365718c608063058c01843ff9aa22a844e18b930a2621ec40f403181d200cc3b382150a5e1dc424e85150a9e21ac43691bd119a470430588db00624944748937f196225e4657844707fe21e4347858c80632aa40188a7891b714bc3b885150a9e21b43dd886b11b623de436886b05464ad426c8aaa91b714545718a8514cd18763e98a668c1703a40198d5106962a846a79385256a0a8c62c458783b60224579922a89a322e45b2435f974e2db429688db04e103a61af80e90066151c261c543025e195c3ac83310286031433282c52752078c26183fb0a4e134222ec47b1065060e0c181d2883314b42978d0086bf03a40198331018a45640938121021e058c884860b08320d7c22e84590b0e2bac5d5458786321fb42f38ba088bb0d7c01980e9018a44240b1833122b2043c09081270c16106422e85870c361874558458796e2208c5d7445d821e144429783190a9e21ac43688770ffe1eec3ca88f70b0e117247bc31905120b0496f445da1b62d9a1afc03301d203148848163066245640878121024e182c20c835f08b21dac074816316ee08cc67f435f806603a4062910902c60cc48ac810f0242049c30584190ed60d7a20cc0c5066214440ed876b10720224915863d239e27d420c852f0632504c3a8845508ba236407087950102267220cc51113fa0c4c47b8a13191614b420c827093fb32f461e852d0fae09c24fac1db239e144456c89f508aa27f4579c08101c12b662888a0b1a0228564368a4093eb14bc484854f0fae30c2305c0e900660cc40629159024e0484884851115e62bd430589f508b2285456c8aeb8c3632f256cc3190fd9285617a8aea93eb)))) (q (q (ReplayFast.packedGroup 6 0x764026903b066a050c398803106220cbe062834505890c460268ec520750b2639883330486076c184874b26a60304496808908fe157a0e5c6bd031905560ec8055009a00c40aa804d0eb21444295854d10da21ac81d81cb031305f40c441cb8e021eec0c88e031a11062639883091c360774197824102863c8c0c48187071615647138825058905560aa87591a21055667c852d01ca340a02ac055009a00c40ec81cb0a2214ac2a6886d0f7621ac8de82c9015a03140aa89a68593076c3a542a98f76285467c41d98ece013202ac04d006201540ec80550a2214ac2a6886b10da058c38087bb055231140c8c47d21b2052c07f81908553144429587a483b3058c0e5cc4703b2241a02ac51100aa1d9c295854d10de131c43687bb134e21ec96580fd1789015602a8105930e1f7a02ac86b10da46f43dd805505ce29b202ac511020a116402a41058a62144415490ab00ab2b8c634404d820a0154018804d03961444295854d10da1eec19b8a0683972edc46d882f0f7621b42c98d96809b144402681cb0a56153443687bb05ea43643ec83131989072e4c08586809b144429b86050a561534435886d237a1eeca14894b009a1cbc12082f5029e436404981cb122630720e5ca6105aa472a026c5110a56153443591bd2852252c43687bb04820c2417a814f0126013430a81cb048230bc3088af0809b0bd4288852b0a9a21b43dd814f012621ac8de9429129609041848677039630bc02682a70f01072e18481db0396244a026c3090a2214ac2a6886d10d646f4a14894b10ee1e5433b82f50f76053c04982d5067a0b2418891af01f203dc437878f238230bc4ad8ae1185a20b439f8e030d16100c0c3825b245e077423d855913ce01344de86bb0bb21bea33bcad723c2298230ac24115ae28dc308c2a50f0118161208287159618146118913018a246a302c3150b0f179c6cb45378a2214dc2c3852b0a9a21ac43691bd0f7650a43028615018a1b7428885870a561534436861108b215ac6c7461595c629d2308c5370a2214ac2a6886d0f76181443591bd28522b1404a863d0a2214ac2a688770f2a21b48e087bb10d647e417a8ae3235e0cf44b88c8b18de03e416483ed089a48bc1c38385090226f2302c2e717a9161e2888c8115c61eec4368a411b0514de28883150a6e152e29587d88a6f0d2464044f785c20b4c13e42cb8fba2122161c8b916d109565a282331841041602a8511020907e6178823102e607e416582548323125c1618190893f10247da44518d8e216a200c0ff1a150d16034896e855322845e6424795c629b20f4c72b14a63ea454141d988b233e202ac03100aa07a428887752742091c1a282a90de221ac43688cd0f7607644f4872b16c20a9c120876b0e521eec41791f9119a14449838b81029e00142b5878108060b4c41986650c7a2ddc485849f08990d1612380c50662050c9d0851103b61dac41c8ad90c7a0d14378886b10da4d4446691f90f760afc4858ae3029a1b0c07c84f723821eec4af8c4d188627342b583ed070e11321a2c9911a2233e429b83ed08b209c446691f90e9a1134228886d1216015c3dd91c1139a03e482c4247848e0d14378886b10da46f43dd93eb06ba27a21a2d3a105532dec41787bb10da0d12123c5110ed6091c378886b10da161c30287cb1415091e9d08d13151e344429b91bd0f963dfc64a41e980aa1444018824702860cc406282a92742153443687bb15c607a44f48c4f03b613dc41c41e98a224e842a6886d0f7620bc571886f0f1e21ac46680c50662050c200854b27c607640f486b72696218412082bf0c7a05340a78665033203dc04982d315ba1bec37c85d70bb61a245b9828108ee19c49f380e08a97076c41c863d10c2312c27bcdef0612129673282de8803343c6238b7b274637bc18481db1072325449b82de8553058c123c0550a8e05a4018942f048e1bc4200877110da1eec41791c10a2212941548677178613643ae44a5860e47842a58ad688031bc443687bb105e21ac466851100e21cac2008a3d1246090418282a30f022752200c30723c213da123c031285e084428882471b561f4c2a68939190221b41208857060a1eec3c889e2848f00c43b8942f0422144412389090a9a21b43dd882f148e1e0c5da4247864e50bc28881db0802091c2a693a310d64c3c53f4401860e50bc42b87df10d621b43e591e113d501c6191883e80ab01543b58070868b164c6814071806201542008511068a12944bc852b0de221ac436886f0ffe1eec8e084c715c6058c4d18c9d1a3e27a462781190e4e0c0c21290590e7e380c0be80f908062c344198481027e063403886c913791296018805508020d1425286f110d62334395816317ae122464844a58a5e00c402a84a508010d162888163068a344c68f86f10606217443687bb23822b8c82c873d189e03dc34482a712ad0d160b186f50a221a9c378886b10da23343dd91c115c620bc1a28b81260e24a459d946d000a1cf49d886110c2a1afc3618698868b058c3a38bf5068a2f123a3c1630912310c1538309131233fa353c52f094b058c37a85111a2203942528cf88c0b1eec4178775152a28fc1a289a68803151c3ba8168868b0a9c50c405580aa1444018834502c64e842a6886b10da23343dd87010c0a1a9c6898d0b08fa03fc86c814b092e) (ReplayFast.packedGroup 6 0x1dac0b7875908ae321c64181690e3603148848c7a88af113c15e816f0eb205a4062910908ae08c43d391c31289115e5998b370e362cc2228cb7d1892113c5858d1507fe3412227c19902dd113629e88fe842f2d645dc86cd176105be3b58169089a085c5be8bf11a2a075c0b78cfb0c8e442405683211892341494987b90fca087210bc319042e30946418bb9045a1d8428d8d98842f0c6417a833d101a233410b9103168d085e18c8169042e179c60b421786320cf440688cd26961f9447c81d7045a35f488480ad042d05be0b78c48889b1d6468c8c29177a1df440787bb21b63672209caf9047a2c12201c8e31a0905be0b78d0c87ff1a54081929323d64df21c5c46d15e50e165b5831307090e1e5de8319070b179c5d642d985b20b8412280ae86bf23a419e433387da0cca1aac51f111905be0b78d048697026c5be416f88fa17920b6c16d02de20121a2c47d13490cce2999388865f145c1f6845708250c4629e872908ba2112166c3090d9d098634d8060844b05f48e789d308c21a320fbc09b03ee20ba111c22d0eed072e13092768323076c0cd8225263202220aac30d0c6a24fa0a9c6931041027e04084da80ab0154571404d82a600cc3ab809f0322055402681ca813f06440aa809f009a323c17a86f110da1eec86c8ca8832305540c8415382a61d7c0194191813e01340188cab19da0c4c2f38d5482a7027c026803102aa06440a981cb82321454a22886b0ffe14ac0e5831119e1054e026809f0a2a0554018803302a60644111944510da47043dd852b1962323c9c68a0504062874473832f16c5088ea22886b237a14ac11182cd05ee1b0400b4191995633b418981911409054e04f804d0062054c0b183450a56249419943459956145462e87b719d90cce61a8c4106230c4c50242cd8cd62a2a12ac5132719027e0198759013d06462968d4a82a71454026803102a6511443687bb0c162b8c41f82bf21b2316a0a9caa50a62054c62e409f84aa00c4026803302aa0644295809f19e6281418a8271180d027e04f803304aa1454018804d02aa0644a22886d23821eec29583031cba0764166801704060c544738271167d0b36a36804d19d50b0e16280e1021e4d8a04fc5150062013401981550322511443687bb15c6310417a82550a56005c18a8271013d09560aa903a84472aaca148cf2832314546b18ced05ee0a1c5528d4b0a5a005c18a8271180105563b3803282a7054c17340eb8a5e0c7436380eb09ce12ca082c51500e103ae395811908a100ce28a8031009a00cc075944510da1eec8d7815f136d03ae6b2852f1aaa03ac2c940338a2a00cc3b581550a56041402681630b1900ce026810502aa0644574872f288a21ac466816319ea33c42468fa904822fa44898032842b078400f4191a88a21b43dd816304290556082804d0062058c67641538f7621b42c98d54820b041402681530ed61454a22886b10da46f446687bb15c605540c88a8b155a2aac18282230e5629e2111c2a712850646a22886b237a0d743ba8cf482ab182c1ae8c6482a714540a98105009a1dc40c84153820a013428a815307fe01c44ce4153809a00c4a17851502a605520c8ccf500e20d2a0a9c241288a21b42a38779060a0a8c3c0815300e22aaa0aad44510da1eec43591bd0c3a0d745718c64820b00c4a17804d1aca14546768031009a2a9408287751ac1041619193a30fa612cc76a8cab06aa317202ac0fd0445013602a87590099015602a875f0099015602a8105006201340c88155070e0bd4288852b0a9a21dc3ca8f7110da1eec417888301f2095416185110a56153443b879510da1eec417886f0f1e470443588550a8a04bc13886b109a2249c5b786f9018a1a2c1628345021e12ba138c54504e10b0e2a2835f04e30314097833305890956288852b0a9a21b43dd888301f220bc43784c7238221ac42a91f9059a2d0448f8b4b07da1c9c41688090d160c441a2813f089e12bc02786bb139905562a281550a5a09c443688770f761e544e38255018a0b1441782c3025e0cce0cc8ed2820b01343ac8104865f0cd40a18731065d0416026875f0209091e18a944883230e1402a41058062013402a81050322091c15485110a56153443591bd28520b244f54247832201340188055020a0aa432b833303b608a405685110a56153443691c1271a20b443591bd28521eec8f0856b235e501c571830901f2100c4ec8a7111c21e5c345834483231444018804d00aa0414295854d10da1c043dd886b048e0e1c0c88c1a870f0c54288854a848f00c40268055020a0e1412385110a56153443683371c060e1c0c4899a870f1c9c29585110a9a21b48e0938d0f76501c201922f090246bc07c8ae30ad621bc263886b10aa47e45e4894706220d1409f84af089a113c0278792848f14441234385866e40ea123c52b0a9a0c5441341058ebe041428882a9048e11646c08a1718190aa632b8094848f091c2968d81181a0bdc50442478a9e21b43ec91c1062a25d4610892103b306247014105820a144443687bb03b20b24143824683b307644c3897f003507661438ac880ab015401881d905521444295854d10da1eec41785110a56153443687010f7621ac0c88b78868b0e1c1c289bc8623043c25082c5015a113a154cb7b055220ba0aacba30466360202ac15500aa)) (q (ReplayFast.packedGroup 6 0x524a1e8a0e8293145438a854d0a5a305200bc017029108662968a1a802f086417a8515062a130c17a8515062a005c18a852b0bce35ca10cc38704321ac437087530db600c40ca847105ea0c549de87f884330e1c018826d08e20bd428a8759062a130c713863d041a0c541618b65197608b40eb86d30fca0862161ce270c7a22e440884c7101a1f9428a83152862024c2f382c3174202b4116929a8773360c22d8d3c84b30bd428a8258870f0bd428a831504b3057c2f380170a5a35ea0a4c25902910d2e293848a85f314b46c0427788da030c20885d1131509b6184933b03ba18cc030847121d2029c4ca89c111be151419a8743106246941a08411077a169a12cc75f04b109ae295852d1afd096618a8a0d0a5a179c6bb420da21227942e282a5104905260a482590ed60c5410685e71b41083628a8315009a077e31880610616029c26f88df08e24cec87489951eaa245c34e826d03be4bac10685eb04ed096612c83150ed62f04116878d1b41096629782f50ed6096418a8ba7045a09aa0a4c04d0292029c18483370a8e4cec4ca82e103be158c17c4341906206b4269848708210c3605382f50a5e0c2419b85472676265417081df14420be605384710c6610dc46f8fcb0ef217a4381870f12a2016a13bc6371f950966323892a82930bd40a4827704b22f0c0728bae84b324ac3238ba901ca2e820a4c1490efa0c54116888501fe145440687e503ae35ec2968a11249105263be8815106e20344668489029209646c542d191ce0952155c6f110d621b446687bb077229648d742778a5e20ea135c51509d109663b58d8f0a5e164c6bc41fb8a56072e189801a837b11c40538633123906ae7848f44832311c474f416f843216e40de4155a8723fda0a8c04706f5040674690a0808301f403c801e802b1dc400a852502a2137c31c80a702d21d64472820905c20b6c0ee80410d3e0184136827708e23c9c21c850102aa06442ac816e80831dac0a8801511ca077c053863904121d6418691db09be11c4874927f273e469432d85f91f9500560a8830d0e5e005405981430082076c3328331128239942cd8243014602242e7819b00d2189c08081cb09de5072020c0b302c61dac0204191828623740aa81dd035905be37684dd02de331c8ad9289199d055607a841102c101860518e32808305540a886310eb2018415d804102de213c9aa81ab0b92138c23b867082df1bb492784dd22b501860598143002a0544186872f04820cb470d8f2303ba01840c5816f030e24cc2ac85d3258905be00a80b3065a05440a1830d04823c8c030818b0c6208242e4816e80c31cbc1868e1b03ba0cb412086310e8a13c42778061030e15640b080c313ce09ac16e406184124cbc051806082ab054400a817d0166050c186863105a23d542848f2302aa062c2f6816f8b9e1d020aac6311eaa028c0be85090e8a384c2778061a4a6033c0b04041992e39a42f38cbe802b1dc40a8816f02d228ac3a48041100e076c18681430cca031419889410ca200540c8815500c105be0b78bf1189233bc3ac8d1919f6147c03f8ae282df07ec18c816f04b215ec40682ab18d5096618c816f0632512440688cd0912260c6a641fb84b20c540fd8759190d09663ac8c2883f71d644c18d6a82df300c4c18bce82a31dc43ac8151070e2df20a8c16f061607ec8dd86890a4a18bca26877104b2054417c8d15192e0c7435c8e2f220222ca17cc16f03f61494317944d02a2096417983190bce0cf46cc8cbf101a1ae4466936f0a7235d20a8c2590e5205bc18581fb23761a2431784710a4a1dc439782f91a0a02cc0f38d0d05fe03fc28d8535271e13b442983eb0f86054421c42f984b205bc18581fb23761a24292862f289a11c439780b303ce0d046cc82f91b490d0618c871b0bce364212cc7590ee2367468c825925ae179a12cc1fb02de0c2c3ac862f1b3a46ec34484710a4a1cbc12c81e71b4e0be62a480ff0a363eaa12cc7710eb234646ce93410bcd087619181d70c8e02dc10e41e79c36442406780c503cd07ee3b881fb175a07ec5be8759177a085e18c85e683f71dac0fd41fd839a49420fdc771042e1d6468c8cef1a2a07ec64b831d0d72493441741fb842e05a43ac8d1919de07ec88480c519f620bc03f8bf083f7085c0b4816f0e5e0c2c70d81d519de0d2c3ac8d191a1a345435b82ff105e1ee43df87bd119a1f8c3c788611f5218f45f8819916161bec2eb85db19c211dc338860f03f606dc0fe421785f20c6412c841305e60be418c833d101a233410b86b926de14e41a0425982d20be418c83ff04b20314884840308271fb46b3440386320bcc19e880d101e23343dd934b105e357a1ffc8f906320d063f68d4c85f31d6417c844f25ae0c543dd8c29101e0d041188199166d0e1619186b70bbd0be63ac87ed1ad509663f68c0284af03049d441eb936217420b7c77103d62df40b7838483d705bc0f58c491872208c63941eb8ed607ac0b78c97080634520f5c16f0ed60adc08480fd1cf2095c189823d0eb241f40f5880f11fa4c046ce425781fa042417c8ccf197e1a54949825707fe21c484387bd082601bc27187fd0bf237dc12c41eb85f21fec0f587f4889f20bc6b542178fda32b20b7c7710ed611440b7875908ae2ef4227876b06322d6417882bd042e0d7c4398a4888af) (q (ReplayFast.packedGroup 6 0x60a228c2e105a6491a227c5a31d3111269298724888b491c925430b99be057c69e41e7801e494c0c98280809f031405c854709b60cc40b084fb0366058c39186b10cbe0704a0281e701ba013c8a78051193d013e8608fc3208642e485e90bf2176163c0278dce83cf10d422a854709b61544a02886b10da1eb446687bb03ce04641859419194902e623685fb010202e41c54429a42a1112209c4b902c1100e198814303b637bc18484a501290ede01d9160842b0854915435383c608a2185c11919190a3e2be924a8317058c026824f0062151c238835303161de4062854504e21d2c09782c505c20b4c43e85d300d2162c140828f04f9062e238830b0c5e46ec351869d05be189433885c903150d4e062833122b2442409381210ba203a4070883100f600ec01c82bb0d1a48aa13bc1db061211fa0f4c0e1007a10d20f3cd2f0a922e22074c1e1204100ce2bc85750de500c6019801100c200c43ba80e9060a1dc40f3944510da1d9c0f4824105461e0456b844915a507a60f48ac301d629f20f4c52b0de211f443588cd10aa07a456a8277150d096643687bb1582152452640e98a2a21ea073c5fb03a500c60308011006600c407487710ece01343ba83fd01cd03a63b88ac90ece50bc0728aba806300c41fe80e883b309646d1403180c200cc0188767076d039e18f853106a6144c9ca854d28b602dc43691c109b232e465e897b01ce21e432793b10cea190432281d886a7145418f8531272a1534a2d80b706a621aa1dbc7710a2a0c7c9ca80b70a621534436886b28b60edc1a984d919690ede298854d10da1eec435945b0e5a0d4e65d83531b1d0e1e29885150a9a21b43dd945b198615245b74341863e1602073c30101cd00c6019877500610c96a04854c806300cc030801100610c360ca855280631dc43b3803115aa2b4c161c52f01ca2afa018c76700621dc428a82c304921534436830d064a0c849d8864f0d6a1acc32081d8864b293c3198660861b09242a6886d23821eec43588cd286e1a2418693a309120edc53d430d84920c044758ac285872b5c3418ab683af14bc56a40e783ae1c9c18f85310a9a3b549d184b326a2001443586b50d66190430b88051092039c3ee421d891223543f3821c84db35e41f28da284330f9468e41e78a26143c56041df970215a4684406180c2077c3b88bd300222944298821883bf01840088a51050e2f12030c0610eea00ca05fc59314ad018600880330ee2018452e8c2b0a620c32030c771060a1d9c28a80610a62516c2a6886b10da46f446687bb238202fc192824105461e047a28c2e817f2f9c5f289491d2249049bf879b084a416443c8e5d010e044c08885ff0d661ad4015868f0f09018628a830514be298429793a30a9a1f3c5294033802240ea00bc5130586156a008c1630022077c00b875917d62fd4296826c8023058c0ef8017178a00cc0088bef0a2a2fdc297944510da1c041368bf5061618bc39c8689215e2fb2008c011070e2fd2008c5430a2a11c45fb81430e5e0c2c3b5862f0a4a1ce45f986a30d3a4e8c5eb832d048244240f386e7002202fc0a4806107260d021c3cbf70a5e09b60728bec83bf058c0ef801704da310c296875905563132136c16304d90aae0728c4484db077c00b8c4f188614bc24488d7106e164c622425583ea2d3a0efc1df002e0e1c02681630eb2237c13681890ebe1454500852d0a9a21ac43688550f7609544cd8c9b1a120aac68843878ebe3b140268759041a151c26e838687ff17c475e438782c64c1c28a8471140214b42a6886d0f76470486c814f16f234240498e5d0c1e239c0fa8437223e433415284f2866f20742c942d181be48fa155c47d04ef046435e84aa84ab341c3968d1a83bf005c0ef8255009a14b428a81630a9a21ac43688cd0f761c042448d0b0a922e0c26f863908e21a248748361093509560ef801704a909662a48bc284ab145434181630a5a347c0728d0a83bf005c12c876b04aa0c84297804d0a4a0c2c397851502c61534435886d119a1eec67e8cf7132e3ea40ef84710c5e15240f38ba284b3005c12a852f02c633fc0728cf684ab058c68041d98a5e14542a6886d23824d443948303000a1cf421d8846802f076400b825517a2057c5ea875917a644645e542558ebe076400b8bd50a5e1dac5e9821981ca2f2a0ecc3150a2a0bd42618315002e179c63341cf81ca31e20a4c0a70c664ff446f4017802e073c02682190eb208640a48515070e21b443b87bb23821e548d788b91b6e14b412c82550852080c4738bdd03b22d0a12cc0ff183508660a482ab02be308a0a4c1490eb205241068259043210a48e083fe8433052410682f517ba086460542598292083417a8be518260866189821882931bd419b854708e205241848633014e4cec0308f5521d21de417082db03ba06b448b91bb22b24e0c13b8816829311c40af8b4d029230bc397830b0c5e14940f3943d04b1052628a8c15029214b4161c86d04061eec8e082d0839f013400b82c3039d0e1e28a854d0de214b460641cf839e1d643af826b18560c360728c18839f0e1c3b5814910da1eec8d780ff05ea145460e8c1b039e001418688e716850ffe28a880f10da158445c8bda8587005c161820d0eb21d7c6158be318220c4c296801a8587005c16186d9070f057c61642c3802e) (ReplayFast.packedGroup 6 0x41401981cf124a005c2958513006601c40fdc0e514d504164928017006607ec3b88a73020a322a0fdc925002e00cc0fd8a65020a313a0fdc925002e00cc143815f14e9005e492852b009a004401d80c5006607ec3ac854502c609c4162812f13e6043c35882030a26153443587ff031a30c400b8b4e840731349af8c3a83f72494019852b0406058c3b5824905560134492801104061dac01d803302c627cc12485130a56153443691c10e7e183c3dd80c506620304238849d03f6109404980e1086e3c9c13b889502c202f42ac8254849331340af8c8a8407080c0b1873715cd080e0b18203009a2494008803b006603142388c4f189a2d44625862f0de2145417f886b10da23343dd8861029e18f40498248840701344928011007600cc06284710a561274378851505ea057c436820316be322c3dd862f029e024c0f780e1086e225405e403b818a11c404a80a711be0c940cc86550075086610c8cfc870f29a453989ad14d50d1600580b1888e02d405888330f12128c33c8482864b18cc46f8191014e43b20f4c6c703d107de17f81f6861714641a242d18a76180213bc03705a105262388148837b146c8574191837a064212fc31704bd028e0518276859701845e74031849e00c2150c2db05410b0e28c86e882070bec2878103015d09d613a828fa04a07cc80e4275a21a15bc89c40af8a6202bc2a6425f86460c7c5fb425b80c24a4c5f642598452069c1ed42498ce210dc96a80e083cf079c501422ba52633da107c3db0c1908161fd8ee083d3263439541e78e5210ea0ecc2d31db9075e2988248832f151409740ed84ea083a01fc66f27e900ce0268547049e00c401980ed02d20c240ed8327007e029c16a820481db079c07681d9049e00c429885130a9a21b41828775049e065c29885130a9a21b48e0886b28b61c9c193830301ca397443c8cc116ce185c309868b03ae1d9c66241d7919a46f4191930f24824dfc3cd81d5022216fc21d82cb100903b60ec8775006603b412087670546075c1618ad483af144c1828033287e14bc19240ed8eea00cc3b380ed2232075c07241d98ece07a43b8824f006208ac15185310a2a1534435886d256a1eec0ec422b83d21dc41c341e98ee200cc0f4876715ad07a601985150a5e09642a641e7806640ea060c1e101820fdc050809083bf174421b418b8ba2012a076c51510c62b0a075c4fb09de02940f440b98482290c001827a815f4a14436404f8a5e23da01dc79d01c100ce026818b049e00c42a3875f018a11c401d81990bee0ac40ce807b030602bc26d804f01721c8c01992eb01da070475640b98d421a6c1ed82df0cc9013e2a3824f0062062c01d82b10bee01ec0c180c5015e136c0ce800103321dac28a84710eea1d7c19881431c1e074c07084290336024c0508723003e15f4358804f05da097c1778571021e115c295822a809f062c01d82b1049e00c42fb807b08e2031407080a1033615f40c180af02860cc43b580011c1e06740e98429072e4bac0cc84f50ebe0b4c110827d0ce2494c218804e815f0ac42fb807b08e20e2c04080a11c1e12340cd93c1003e0f9c05c86710e0a092c16f403b88e2093c01880c509ea062c19880eb03be00ec15387131f260b84169845901064b3c22e828080774394052803b00720b4413f868d0c561a6c05741df81d6062c28a8471049e00c406284f50662050c2fa807d00f2060c0ef82a70e263e4c10a82e105a60ba438f81e70ce24a5c9f383df050210ac20e80f701de142c294806f0f6a15320f3c24f00621c4c38f865507fe0f6c383824a83bf093c01880eb00fa060c0c585f508e2031427a833103ce077c22287230cca3e4c36b865107fe081a0efc24f0062062c075807d00f217d423880c509ea1dd43b583310d121a8434d819305be199412b867105a61a34307828f01ee058429485150e7615340ef886d05ea4a120f3c471018a13d419883d50e221114076c66501b2197c21b40eb831603b438e824f0062062c23880ed0e260a9c06280e1014a060c23092bd0a8e136c27a87750ebe1c1c12d86650ce20b84169862b26c24dec0f3943b01d60c2a12dc24f006219540c580ed054e11c406280e1014a060c23092bd0a8e136c3ba875f0662050c383856d0442096c1dc80eb886612041e881b501d64f84209c3b50756461a1dcc54709b60c2c9f0845b0772057c67c40ed849e00c40c5846108e2031407080a509ea0cc423684450cca03b42f7865d25d6112420940ed849e00c419884f5018a11c423684450cca151c07080a50306062c23084db0002024c28a87230cbe3b4c0b08529097213cc13f810701da0bbc115446d849e00c423880c501c202940c1818b08c24af42a384db01261dac3af86a10d36205c16f866503c61c3c25a943b0ce2183c24d846d01d5126e7a08d3a88c311c42fa8461054e1c7c8fa83e688c3031424685f508e20384052818309ea0cc422286650caa194494b8461282a09fc12280ef26460f9a222c2e105a63ab422291c509e6104a246c5f508e21a8434d82df0e2219c49fd83e688531a6c1398428890340147e184a71fdd03ae57f80eb163911b62a3846c88ff13c49ad446d89b64fd2230c46d09e60f8c22ec0d90b31116601d93da88af08ac29793a126be33320c1c0c506624564093812110621744074407b80f6))))) (q (q (q (ReplayFast.packedGroup 6 0x5243dc91bd062242ac9288d1f17ea326c0af86e5242e13220a4cd09009e052209ec0051a2e11bc05f8523039610d41fb85011a1203fc0278165152a04f40a4c54902922e0209ec7b90f7a131c09e41cb800a345c68480ff009e339428d8165152a024c06c80dd02961ee43de84c710a2072c05280a1027a11ec0778497212e0ec47e0413d800a345c29f88451a3e073c09e8c9a839f1b9412d41cb9a12024c0a587bf106a33cc1978cfe817f3424002804f19ca345c29f80ff017e073c00081cb01b20804021841f25d626c42d2927d213a425c1da8fc08397013c67280bf234a072c9ee841d06d2403483d907f03de237c5c041cf809e469406e8573039709d41048b8082bf1b8432c415581220102072c55d1a2d013e0028d1701ca013c684414185be04161ed8228809f00140aa8d1f06461ca467f853b1a2e146c07f81051a2214fc26a87731a3605043249325021e1ac4266847b0932013c4264141800a346c57b8c9b07ca2fd407f8d1708ea1a5c0cc815f0d621e6c57688d111a602b43dd84c702963aa40a0415f800a14ec07f83230c92043c68b84d50a7e146c39484cd099e069423d85030a0a0e4c8378b810a921ee4027d1bd119a20cc0278e90820b001468b83850209055600287651a2d04163b98d1a820700140b28d16817f001468b85230aee0d8467983a106f2080480d93dd007a08245c0809b08f240d47da83b5017d03960b28a94817f45b4100903281671ccc39a805a815f0bd419c90da81530b3c804408f8a6611f41c184a880e31f140f881f32029018600281051a4901567d69240809f111c9bf404d800a2d645dd89a9175900ce3a981e50e8500c6018890122b900c634488691202457a00dc155003646541d8917880370ed4a074017800a3bb2008cd89000b00cc00281630022013400d852f00c20394002804f002e14540188a6b18ce2d5c4b280550eea31d200dc0610062006c53a8531039d0186008804d000a013c3b8803114e62d7429882ff066e31da002c04d08e2004481d80c500c20c0c038808f0306029407082770c1e0012047c0710a5e01840728017006231c203fc19500b617bc338407180c2004481d80c5009a11c400b803100363204627818310e6029461e80e10626374c307827680c30044026903b0076031423880170a2a00c400d806100e2060c43980a501c209dc3178c4d254251c461d4071802e057c6234061818a11c46458c810c5e060c052827701c1015618083230a5e1ca440f935111d612cc76a9395000a21ac321863f0d660444223861710961fdc419404f814e2572018c90d0062006c28a82e70f76203c436854d0a5a32f4453804f02c6075a027c01b083100c64868030806b23348de872906463a44920937f0f3605b41a2403185f61454008801b05ce03f43dd80af10da1534296803110e62ae2018c01b009d004603080310022015401a9301113a203a01ac0550a5e00d4018801105ce1eec436859317d9015601a80310022006c60a82e70a5a1eec4368070806b00c40b180550062004429787d70b260c8428a8349006a33da030c163006101560188163003600c400882e70f76203c43682471a1610642c9403180360154018806114c214bc17387bb10da02fa01ac07f05cd00c6047852f00aa00c405481fb006a4a643dc88cd09122aba054c08f00aa00c42a38515015202cc53940a9864214bc17383490f7621b42c98a8d0ee22b02047c0550036075c56180550062006c53a850f0b264b84436405580aa23d403040718b26307202ac53100e2015407283e50a6200c43e98c6680e301541f28031003601c43b8826d020631b2038c2870a6233dc038859280ab00c402a80b70681015600d8d7b020631ba00dc03300aa1d9c00d8545002204bc3ac86570d62023c0268471002e09c40628095058a4a840878ed30152080c0c140a9a6be30da047c055003600442a2812f066a1d9c0268471002e03140608c47058a20c41018ed28037015400b8759049202a400d8a7314da29a4478852d0396298a00dc0170eb209240548531062e006c02a808e815301543b38a65189a311c28988f10151092602a806104d61d645398249062a006c2968a6884d70a1c124425b82561332124c75900aa1d9c5328c4d0a260c7c02a8767272a02dc62140a9a8b630c2047c28714e501563af875900aa144c01a808f0152092412d88f10f6e330212dc0a9006a144c4b08c188493023c13587d2815300d43b38d06811f4a8c02ac2490a2a01541278109009a096c49282ab0492023c15f910913ae035c20886230151023e12781090ece013412d892505560924187808f057d015606282c5021e0152047c335028644244f289d701ae023c06784110c4224dc329865f06ea016a15fc51506921f4c29689b885570be43e9425b8ece1f4c2968cfe84ab4ed47b842498ece40ea115c19508d610e20fbc7290e4e36d205ec0d30179014602883c682e708c43f98173058e07da101c0a515bd0416433940480e321b403887bb0456310a038c86b10da46f43dd90ab04b5005e038875f0406249400b852b020a144c2a6886d238201c43ac8033049220fc15f873d0ece1a5a124c75906060e1c5384203924a005c29581050a26153443591bd006650a40fd410580e21d644928017006629cc01982870ece3132038c9250a56) (ReplayFast.packedGroup 6 0x94e167851b286107be9f08413085e3fba0a7c37b280900fe1a681990eea1d9c01f8167000a053c0c8c1d72546073a0a7c16302ce00143ba81990ece00fc0a792b50f724a4c94c848c807f059c0028163007e106423083db0a424acc95a843b008a1ee445f835b032250cc90d8e5c83bf0f1c1dc843b02ea481419189fa80e301c481141b9888203b6a3782ce8173448488d851320b5018619b836104660c7a025c49304a607bc1c44045883210ec1198432807f215c18282a302ce001402280f700c2155c0cc803f0442012c34482930cc6113c98a81b8807f01840d3803f0aad018602280f702ce00140b18857053e02e403083c70772032436a81750ec6077c1c240b98332069402280f702ce0014151830510ae0cac110804b0d120a4c33e8663089e0a0c0dc82df01b200e477e80ed005a03241e3404b83320694120827b1d1202e2022c305048201144cf82a302ce00142c64045860a0a8c85283350aae06940d3858512da088401fc16704820a8c0d2830510ae1dd40228335214a09f42c2819912da23cc2d891a9043e0384337847709c64af401f9405062101160b3800504820a8c0d28163060a0cac12b80f7252a04ac92a9247008a00e402586890332113c0dc866f0b460384059821f01d9113e064833680c3059c002824105460c1442b8557033215243ba858d01ee08cc25e80c90c1e1a2413d844f0ce211dc23880df09c64af4030458d84823b722a4c167000a058c101876703ae0d5c3dd854909190f360e982990799162e215845909361c8426145878b0e0a1c19081f28b0f0c6418a81ca8b0304f40a486b9099515ee07f84308aef1ca439381d68ae710ac24d92ff08b115be8a2914f075e4552239c2a508e515ae2f382ce8ad303fc24d40af815e12322b1c15b01a64f0a2a7c00508b2141429bc3150a6d00d629e803484332a4c10c8bf2885f0ea47ff411d8a9e2224217811c8ac32aa4678875b1ab1157e88c804e84f309e438c82ba8ab70cbc19c83370a421b2a2a8c8831ab5153e444854f07620e8c7f8454f9fd60eac8b3454d81ee12f20ded32b0d22231442881bc8a970c647a445478966116418985378bce1232240c43b02ea120414683d08a6b05d421d8673070d14369ee89b4897f00141e3433585ca000c13c41df878e1a441c1414f84064a8c22d40e588c602dc26c40c388ae08cc1c340338a8600cc0978ec4806700cc1548ec48067058c19a85430186058409381210ea612fc1cf810f01ca053c3588005260e00cc0ef85d108e24694a37838500a20b3a0efc005260e077a019c005260e1ac401981df899a4d7c22b40338dc21b6c0ca836f06e200ca0a7c1630ebe1ac400293070a1a0f1c1c18f15070900ce019801e81cb00140a7866f08e211dc06f94050a6a132c224861b01c9053e37086db000a077c29a80050a1a14cc0a7880e8a1b147c119809b08b22ad4259414fa3821eec983882f0a3e0f1c0a78e5d0ad6143229ad30728de12920efc19503bd030e19a8543018a030c9074533878e0e1c35683d08a63416444184f48a5f004485581ca8a57029c3198471086d00561d8852a800b001400a424d800a0932296c00512c5117e002845e8a5700144524525800a4d0228cc00526d5145e00292d68a2b00147344513800a3142288c0051275143e0028b468a13001452d4505800a309a281c0051b5d13d60028d6889db00146a644e9800a359a273c0051395119e002846688cb001423244df800a364226cc00517c113460028c38899b001465644cb800a328a261c005192d12e60028cce8967001466844ab800a334a254c0051a6112960028d568947001455e44a1800a32fa24dc0051a0912660028c16892f00146cc448d800a366a241c0051b3912060028bb088fb001469c447b800a357a23ac0051a1911b60028a9a88d700145534463800a2a02230c00514dd11760028a9088b700145664459800a345a22bc00519dd11260028ce0888f001468a4445800a25aa21dc00516b110ce0028c5e88630014639442b800a3122214c005190510660028c8487b7001464343d1800a2daa1e3c00517750ee60028a48872f00145d24393800a2e621c3c00516f90e160028bac870700145dc4379800a24521bac00515f10da60028aee86c300145724345800a28d21a0c00516090ce60028b0a866f001459a432f800a2cda18fc00516450c460028b1685ff001459942f9800a118a173c0051b0d0b3e0028d74858f001465b42c1800a33ea15fc00516590ae60028c02855700146074287800a2fc2135c0051849096e0028ab2849300146354239800a3612101c005159d07ee0028d4083e7001468c41f1800a2b420f2c0051ad5075e0028db2839f00146d841cb800a30a20bac005177905260028d42827b001469f4115800a314a081c00517f503960028b8a817f14f418b8115237e49441608fce811f18b49a2408586320212027c00501ca00140818a951a2e1d9468f8323017e344467f804f19ca12dc08b87c910b2023c68440bf800a345c29f804f19ca02fc68480ff039604f46798363205a423c04d809902124b3c0a4925301de132c15c84cc8293093c0278ce51a1233cc1b18039008a3fa4875807502ea1f543f78239225104f600281cb1a2e342428d80bf02ca2a5429f804f0a4611bc21a83eb0a0233fc29d813d001a)) (q (ReplayFast.packedGroup 6 0x48b404681db00aa0ad40c7907d20e64224137900a806f04f42fa81a71d1a04f42fa8297053e1c8c0d38559018200da09ec16302ca001409e82710ef104f60b18165000a0314078800f24a6001c3bc9087032e1d2c0ec8054823b148408e8517069211141ed811309a10476215847504fa07ca068c19d0ef206140a0869b038209fa046c331018a04740688403011a0bbc1698665245a18f432882a7096a09fc1db84f3252e049408781430ab21db4060810300de030c09f80ed0f6626143dd90db0905034612080f0811b04740628331028641dc068922d05d20232068c2a7096a4d92046c14306620bb40f0815d20ee100c062800f247204f40628331245a0ba4169800f01e23904201919312b20344238808d08e200640a1815d06960a0443390df02931c7ca0240d180320384068871905021c5c0f740d181a239dc081413d88ee04f405580e11f3e03cc102413d88ee04f4070859927e104f62fa847701b226843898e6d07d104b6197837902260d0208ec503088e073c18c82f705fe0474201838304620cec40787bb21b6125a08ec4470ce610a208ac0c5032e3b4c162410387c6047400c40e9a80a0062063c3630031028e25784eb095900b618e93248033028c01680c7003200b4051876f0891031e01680a30ee61122016c1670eea1d9c3b880c7029207ec951811501d21eec8e0905910f203dc34486af005a2bdc08140e98ee207ec3ba80c7254604543b3814901d2040e0b1846c81d32bdc1ab802c8147028c3b280e902060c5c2f38d36820703a408189550145040e3b280a282030a943f440e981d21dbc05140e981d2040405181030ee6031a081c3190bce26cc04a41018632179c69a40e98146059418c85e71531028e25480e90292028c00281fb0ebe11b418b93c9018d028e05180e9029209c408183150ebe031c002810103f5028e01683130145044e18c82f70c96179c012882102f2152c1c4923a82034f2425440e98632028a063c13d018e059c67140c7818e34cc3ad8a9c818f059409e409585ee0c6419e880d119a4dfc29e91bd1c3e1e7c40791c10f76416472e8879084a1654345802b0fe2044c08880870d6a17fc3c2406382ca001202ac0fd0af500de0808e3c805b00b464684cb02ca29dc18b85e7194100b60b384ca8033338c66e911919c9001e0038709006e0fa405f8055016616ac1b385af06e60ba428382d70e5e0b9404a829700d206bc0df81b102be00640908165035a19940b180c5020e024431e82830502024c180858b0a5a145c4c282528033001c384803707d202fc02a80b306de16bc1b985ab05ae0b9414b8069035e06fc0af810f240e04b4140801900c60d9c39780ab005a077a031c1670ee60ada02ac2970e12001c01b83e702ae025426084c507d201a405f81af037e06c402a8063254e04b400c81670ee60adc06380e1073619c414888ce818f1594055810d1c15018e0b28055852e1c24003803707ce055c04a84c1098a0fa403480bf0362018c1b8856500aa04840d680c701d1015614b815700d206bc0d8920900aa0e2a0abc143254e068a046c3fb0c120d4a031c709000e00dc1f380bf052e01a40d8808d01c203140318055843e0152046c005012a1c24003803707ce130426280bf052e01a40d8840b02ae06b40468ee082af0a5c0349209025a006405581db00ab05a41a38ed105d900de003870904aa4af405f829700d206c4003815f006e01540a481630892031407082830126021202ac165006f0a5c034815f012a043c01b86b102ae29dc02a8ca482af063440188010f9a204411e831b2482055c29d8d2c847b0d3445c8a88817f001c0af80950e120a5c034923d0baa174c0f78037069a05942658149063a1124051c5e7095100de087812d01e61324294853f08da0524265851924a21f24400818d0512160411e8115055e02fc2244007812a0a5c03481c50b6a15b4003893d09fa13fc29f854320924824903803702d200142ba81c5064e0c14157824305da430c9e593d2806f0d3415a4007852e01a40e283bb04c6025496192d90ada16d438484f101e604b401b800702c60ad201bc29700d203cc0968095038a15b42ba85b504c61c244e285b7035a03041bf4007810600dc01e80a302ca10d4002800682bf025414b81e902bd095695e81ee83d30594019415f83d202540af876502d1057e2a0829706520ab4727815f0ad907a61a682970ebe0ada04ad29703d21d7c0f48709012a0f9c2498297021e1d9423e84cb050604f43b386bd0892063417b825483d31c2404a83e709260a5c08781e9052e4c420f4c47d099607a40a440958e120a5c03481c51f3e3e2c2da8131077625640a280f3012a05941ef80050cca19c417480d502ba0a42249c709052e0e840f781c512b1113e0ce8140885f11dc579441384b6142424481f085171ae418e823d0ffe0a2a1c4c6750bfe1b14454406780ce21d21b0c53d0f3d030e061845886b70c0c44b430185ee0c041c3431185f60bd42154283800a0a0a149c48905810a0e2a38283000a058c101428d87b62bdc21442838506001402784b3051a140c3af80bf03ad0a361418005009e12cc37a8779051a141418982f51ca60b9a146c005051a0bc41798419059212fa146c0050d4a14ec17342838ece1dc43ba81d709662bdc281427d851a130a13dc6911169) (q (ReplayFast.packedGroup 6 0x277400f4061a546141202ac5210a3e1dc427a4051a10640f42899088808f2b041198a44807718ac0ca80b326d900de4f0819480672b8c07e90f080274a8c124400f89c61aa4084824d00aa427a001c331018a05940028163000644248ac8033024e04840078471007617440c180e1006e2b7c1db92bd28d200f413b862b0ef248b416982e101c2004c74e880b04f202fc0a04013856a0154842900b2106420409b903c801f000c062833122b2048409391090026003c00c847709ae17d401b80d90112102c02e923d042a0e7c003872301ce01a499f404587a208cc266400f818a0594001833122b2049c1d092bd002644241418521024200cc0b18005008e003c0224047874215d42f486551072035433880df06ee01fa022c0c500060cc48ac8127221201440d78165018a0384001833122b2049c1d092bd002644241418521024200cc0b180050bee018418080c30a2e0cf440791c10e7a1a24333807f275208a4433801f05c20b4c023828100890186070866710710146062816500060cc488482830066058c00280df00c22b7c4188257038a070402880c30cbe01c403ac1750a220e5c1e88539022501860628003066245640939109035d00de23b842f01c201f410a401382ca058c0628003221200cc0028778801f024c04480c30a2e50c2001c165018a000c23b80df08e2006495e801304e215143af82c5025e19bc270800f1cc2053a009c165000611c423b92bd0032037c0b18005018a0cc4009819d006e0a0c3bc85f70cce20e49d482290336030c03080690562074c228809f10ce007ca0287050495018628b80458c96011201bc19900270594001847108ee4af400c80dd01be058c00280c50662050c01b80130cde018433388390452030c17082d300fe219c046804500ea0f1c0b984f4811b0a9c90e40758a42030c0228535046239ba030c33706720cbc0308673078a0dd2009c2830cde004c2388477257a0064333866d107208a417082d300fe219c03a8071243a120203ac01900ea1c7c11b407f82921bfa009c339065e4a44096400382c6059400280c500060b14009877880d31a8434d8140809b01d400c401380261c7c38e804d01b24a5c02e404d80261c7402680c50006038403482b1011901a60b28283066203140b08529058a058c08e405190ca20e2009c013033605942fb8003252e01341418331018a058429484fb09f20b140b180690442197c03f811d00f602ac04f85792646014402ec3e700b9014606c80811e4e014204fc5f7033a1bcc2278723013e383a055c07b0afa0914048844f01b2383a03fc1650bee0314141833102c213f41628163000a050c344807f05da1a0422786a100aa032203fc689019203dc02a80d104e6074a034c5f7033a13e40028839045219c417081e300fe16a40a0863b0d3601a408480f480ff17dc338860f04520b8441c819d09f2001403f85830d0e01a42a6857080ff17dc338860f0452078c41c819d089e01fc2d6852101863ab428b82e30089004e19880c50006058427c80130bd217bc331870f0e06050411482e10d0d004e026816302ca000c94b8283066203140b08529058a02340708103008603ac1dd801301da02ac201811c81db013419880c502ca02340708003252e040c07583bb0126058c14181610a520b1401d84f3084a1f0c46588790d124b3c13f811c81d7010c41c93a91e2219c2046c16505060cc4062800302c213e40028f8b00be3e4c32a82e103b619c430780d500d2153407a405180320dec2b7404d83320cc4062800302c206940d3929700a2013435887070da21c140a0808d01d60ffc00c808303dd02360b28199066203140b08529058a058c0028143223e023441c83c50c7a0c442b9923b0a59023603080c304620bd42a58174809b0cc406281650006069c02881a50332058429484f9058a058c0028a31062215cc296810900aa0c6490580690ab648ec19e863d101e20e433887e10ff64704022860f03f20132034c0c101d6007a02ec1ef003101462f7871d126a050201bc16302ca001408a8778800705740b28143006e137426d86f50ebe17d402880f102ae036472084db09ba17d40028069252e04cc08180f3021a19c438f93230ca219541dd80e7282a000c1024051a52e01440b2803709ba066426d85f50ebe1bd40878163000a0314081807d24a6023414b831100aa420c81e81b9210901460b2803709ba0664062829d023e04943af86f509b6058c002833102864c5c1ea808d01c2015404485d100860c3c05581e10e3e39ec176403782c60594002805104e21de4028811f024a05941388037232600640b18005018a1bd40cc805d01c24b4c2e8808d040204f202ec16500a2066437a8271006e058c002806f28d2023418880550ae614b418c877e80a300dc0b29193021e058c00280c506620a0c007925302be017404180510ebe03b408e92910a5903b615880d080a3058c0b280050ef2058c0b2806f000a04fc263881101b20a0c06282a90cae0c0429980ed126201420afc00f02ca0a0c01b91930032043c0b18005018a07bc0af87790cc60aa4180870901da453c82e844322ad057e9298165232600640b180050dea1d7c2fb85ef011a4bac09ec0550d0900de09e86f50ebe17d401b815701b24a5c1f34157801e494c0b18165000a03141988211085e) (ReplayFast.packedGroup 6 0xcfc015849110120fbc1f883ed0c3e1eac2d941ad867a203446685e702e705cc241413f8efa0e5a090c767013904663b380a302d103ae07580e88147000c0b1875f013a0a0c0f4830309ba06b428a85e7067a137c24b84a1101a204435e87f90232215426380a30bae04fc1c0812100de11dc02e41ad8936111c26184750d7a09ea0cdc8672439065e7ed91410242451a0c7c523262506360e2856c831310b40f54027804e06d403b417da2da3fdc086918082e3157487a40ff81fe2dd204bc16b012e03e43bd416f85ee1f020a9d001023a46220a7cfb9021a41a20a6c53f23ea24f42ce4141854a09fa09cd035234210248ca412f9fee127c80040f1868a0afc19783e506d1039624d80c708ad033604e8011063215aa064c5f31c1d0276066809c815f09941ce409d8a9e1d7c04e80af08564a8c22340af8ebe02bc94c92a30f7609ac4078246815f1d7c04e82cb08520c549e48430813b1d7c06480e502d202bc04e850f07060c549e48384813b02bc3af80f1062a2444097809d09d104be3be880f0f761094049905901ee08b418a820d08e2137488f82a50ac600940708599051d02be00283c70a0a08b418a80ae81cb05a4064875f000a1164983820d088e11d40de849a81931d7c00280c908b2111c39385210ace1174106818908ea237c24d845701ca213419982c081931d7c00280c90a0a03c613591190931032606480050a6d032618a816905ea062445d402d8d721a4c17e802c802708e400982e6817b0a0c3ba80be80c309ac03082ca8117053406487b90d1223349468722802b433407884770aba0052014c43f08bd00560148139218e0054867825d0116221c8fb9055019e404a045c029025e02f48648015219e04e4863859101e2022c86b84bb00ce434c2dc814e811700548678139218e1644097930301e100a60978139218e03c405e90c907963f140148015219e164412e808b1d8241141e1836507fa1014958800501c2434444590c5028213742108527096105060788015219e1bd438685e30b76435a097c0bd219206cc70391f5007e03360018168817b04e400a8381020602f409c80150702040c0788081027200541c08103093a431c12e90cf019a411402b8dc301b2404a066c0f1093a005486785bd019a404c82a881b24b604bc412843f21a504e6862871f01e20f547e283bd2192014c00a90cf0b7a137424e81371056217c09c8141104a089c1cd83cd050a0a5c15290d7214605c486a80050d51050612e8513208904e607883d51f8a0ef48648053002a433c2de849d026e20a4420825d21a610fc0a040f1802a433c0a98fc50242432409c8153002a433c7e280f104ba006486381212192022c760816f0836108c25888aa82df005486781531f8a0064863907902dd05c637b92d082a7037c8628015219e09740938a27218d04e6a3f90a2802b054c86480151f8a0f7409c825d01e603548634139802a037c7e2401582a6432400a825d07b2043486388a320e204e48628709214500560a990c9023a0f4c863801502e243442e087ea82e3047400a90d10cba434c21f814124e22e5a0b7c13920e1054e1e492bc813b027400182b9045a0632080d119008d02760be809d099a0c4c9e484a4813b05f40c7809d02a610ca04ec0ff02fa040407f817d03360ae40cb8309049e14840c7828505ee1c9c27388c123a21bbc406880f10261a3c345860f0fca1eec3ed835b286241640b8809301f603e410581d5100a05bc11f87dd0f52212404e85ff010e086a0cdc4e70592000c0f2809508d5065e117810182020c7a0c7c317062a11ac00182b8831b0b0c252417d80e213d2089c2f10f1503fe1c980ff0eca2e7a07fc3190bce2e52072c0ff0615021607282c6808f128c0be8ac3008e29140428196808f05f456184a302ce2a345578539031a2b04477818f008e295c1188a330226066453e419782ce2a320c7c085148a06341168046831b1dbc251417d8eca128a042c07115820c640c6804715821da44658e5d0c1e02140498f5521da28cc1178a56808f2b040238a450a420bdc18c872911de19cc90c91d10dde1b4c40785950c2623343dd9059084a2abc07c81ed0a722014089874f0ea219ec3ee86431091011e56082f70632011c52b898f155d011e560831903b605f40c7804682fb0c945518521063219cc1aa86ef1e5629aa023cac106322a8c023867306b605f4535418f814e473c0c6c64b14d5060e14981f282f305d411981e482e7126424482ce82bf026c30c841682af46348cd80f322f90546184820a80ef0e8403b414f874217820a4c3a108cd05061d08464827b0e841b5413787420e42099c3a1071d04be1d0925c80330ecc00c412d87620062093c3af003101ce039801882430eb400c411d8756006208ac3a9003104361d3801881eb0e9400c40f387460062078c3b5003103b623c838681d7080428640158052005205ec0df0179039e16b833481ab169413440d186460d7a062c5a502a100b601684e5018a1cf205fc521017e116c23181f108c22064062c28b117d02fe05f81cf25460f6a05fc53d017e12e495184d0817f094414640ab83b60c1c19382ec813f23b436f867f272e0fdc095408d8baa01b44a64089923242d203fc01922f6465c1d191888037006c1f4801880a3014484240718ede0012034c501090e)))) (q (q (ReplayFast.packedGroup 6 0x234403083570825018603a801304820c1415181190f021f1c01f80630a5e07c2009c013000a04640c880130232018c0028075007e0184101845b011e475a030c005013601d2009c00500ea00fc030811900c6118400983da813b080c0eb850507ca0b9a04dc03f00c2004e1f28012811f4774209408ba792011a03dc2cd034a24b203ac16900c7058c05180030b0e01ec045806305060c0c03a408b8006060c143407b80c60a0c18180a30006161c46888d90f761e5482c833d0ad101d605180030359006600c846280ab121c2ce401d84ea123c07f4011a2aa04548a5400f8772026c235400d88f211c4006847708aa0464008808b0506007402a81e5072613b429c8075057208740b1800e80eb1294001897708d5015622a8477001a11e4045828300ea0154001847901160a0c22a8477001a11c400e811900f605d41c283b90a7225da03dc3ed08f2022c141851d08aa4ddc463883502bd0156008816300a901d61678075072d015623c808b0506115423b800d08e2046403d80548117004423c8119000a11c422a803f00c6022c0eb82e709ea14142268202811711c423c8119002200fc031808b03ca13b423583e50571022e22a800d08e211e408c8011007e018c02a847700f74ddc45f88cd02e601d6063809b082901560ba8393072e0ee4226850e803b0b1c03d83d0802311e408c800d00ea000c02a82830602004407683d101160ee2008c479023201d40018055001a0a0c180801108e211dc22a807b001e022c00e8456801f11e4238847708aa011c007846a81170734352407b8942003c266401180220b0416391bf04b501d623c8119000a11c4006847708aa023c03a80630116147403d861926ee22fc46388cd106a05cc063935905562444160407b82ea0e5c28783e5077101d623c800d000a0464047847108ee1154054807b00ea03b203dc07b26ee031c04e40a983ca0ae41c9845709da08b40b7407b8a3a186403d409da3ba05ca047c1d705ce0f1c22c85050362088c101408b83ca0ae41c9845709da088c235407b86021cfc46388cb106a1e549ac82ab027e0b0202ac03f011e11e4002877908e200fc23c8005011e000c006847700aa01ec1c283b9078e05d418086eb08760a9c068407b88f211dc2388005001a000c047803f00aa1154179866700f6022c023846b04b6003e063800e8117001400182f300f61494045833d101e47049bb8199063d022e0e682f30006149419580050aee08c4440879f1db206ec406880f021e02b48e0822926ee4af40ea81e508f627c40d5407b8a4a075c246820303320cdc026811301a20a9c20c405588aa03b4160845708b20076072800f8a3a18641f68358801b11e408c847108ee0374336820910ce02a406f80d7001a4af40078479000a199c3378779003a03a438f84db00aa03c403189de80ab01347ee8fe301ea065a006c00d001e11c423b847908aa1dd40b1805505061d9c05f405580aa058c002803f00c2022c03d8ae3057e1e1c1a2400d860e11e423b92bd001e11c43ba80dd01ae037c00682410546066c33784e301d100364ca8775257a000404e81a9001a0dec27192f501d1027616a91ed05b202aa048c4d904d6072c57b85088117018c219824908c20fb4168864702420f6a03dc04d00f60154019407b80c602742c3807b0121006616383e50955003e06f800f0bee022c238847701d6003c38f800f0bee022c2388477017a065c00c8fdd01ea3f8a05ec18108ee219c1cc838d03a5003e0078479000a1de4047c4790231003e0458479000a11dc04782ad0566003a047c0bd0eea023a05ec66d0cde3d5406d894e811f11e4238866f0cda1d9c183847701ba037c0b1810b011e082c05e886702fe07740d0819f01d2007c27081230541024614381f30582115c226845c811711dc95e401988ee043400c866700de11e4238866d257a46448c7913101ba035c00e9031029e103c10982b880f703f429887bb12e5018e0b1807b00c61cdc2b981190006161c03d80630a421cdc39383490a5a10c416581af019901ee08c81630006161c031830300f60a9c0d6849b2232111a03dc163000601ec0318091018604940ad81191c0e24bc458808b01be19c43078e5d117e232446683430e5a05ca045c0c908ee11c426d808a8193038411a810281870464031873702c601ec001877904820cb496282dd1f2e4b3c382808881230cb44f6407b80c61cdc08c807b0db21de2045d3f701d101ee1968091054a4b1408c80630e6e1de42fb870500f64a5c045847701be11c4064837f01d1022e08c832d01220a9496280630e6e1de494b85f701ce1c1403d83030a42017437e80d3010207041128161028213bc27d852901ee06e421a80c3011605e2073c0dd01b21c1402e4091854a067c03187370232050c094811f0ef217dc03d8411020e06140ae809109b611dc040842f034217441bf92030205024615285f700f6041c0c2801f0122037406c85d106fe006a048c18508e60a942fb807b085e464c97580e901be024481089310d190246293809107f2081c31d872304c219c2048c0e7091613dc04841b9a6c23c9c83c406380c6058c22c848d0232085c0eb41b1897e058c031848d0006141408c81d706421164116937921b506be28d848911a247047b2938d0b2a23643ca87bb0a720bd447c9059084a) (q (ReplayFast.packedGroup 6 0x157c0214031808e340c6ca8d9713de02546c9402991f6179a00bc00d002e03540098005003f17ac2f88096802f004c002801900c601840d9800d07be27141b780d9011e034c03c801709e6000c00f8501090e03bc23f803905b6181c02d85d3099e16d4458811b0d1a1d5435580310172014410c822f1391007e047837c802f022c03480170b963f2a001c09d00060f540084003800602740d98019000a0dbc03182df0576034c0514003813a06cc0608003007a0184036800d07fa017c041801f07aa0dbc16f8671032a069c04d81310051026e243809a81470cac12c403f811e121c01f93b3002e12548ef400b809e002c0238d031a0e469c685400b829644643dc8d0f237a002a050c30305ea013a04ec01100c20034036801307bd01b600680d500da0b7c06981350b920cac082406d8b42517a030c061002201b41b785d50123011402d83f5045501b6008806127f6109a030c013002201b406c8061008a006c205836f083e02840489296812f0114186805a80db00441e483bf0b8e10f40308045036617c402d85530c0e180c0368e0705d6243a048c08f247a0e5405989ae8117011402d862928cd01fe02d8903032501960a2818a800302cc1b7800080b30f8405f404b80c6012c03a8d8d003235dc10b8cfc8097012c038801913fd012e03880750096363c18c8a1e809701d4025801515720c5c9e48d7a8097005417b8319067a2034393804b02da0252025c319011500a685a914f22aa452c8ab80590051012644985e6808736ac5638d0f0646179a01cc0d901a60552019c1950179008e18b8a3a8043082487692b6803b179c023401180260012005cd1d06ba2a4a002c005001600f402f8083038a001400e91d900420034008914e8043002c06a8004803b001400580d50016001401e805f010600740cc819d1136023c1b680c1003e000424382910536005c97585790042018c9434021801a19c200ec00b000a00341b680d9011e00f497593610aea11fc14d837c800b002c006800501c2010c95c92bd00b9001606780150016003400e92bd00ba406c331866907fa00340028020803b4af4005800d00ba007408e913500463db40da825d00ca2412011c00d003a0474067805d0cd2008c0e3914e8047002c01180492821008e006811d226a40cc8cb802304ba0d3c1089410803b003402e9181003a19a40a9401d801a017489780cf205e003430780231eb2002c2d2801500c6007403285c9000a032c48285fd042202440d9834e804300347fb900120063fbc2ff85c1087e0be441e88990c9a0844742400b801a025c95e800b00fe17240c680aa8017003404b92bd014601fc005916d20d642ec00680d92066021c017806f126202a404e83cf007205ac84b83510f461f441f98589081a00ca005c09701b24af4051807f0096418c81690b722ca110402f8931039224bc05490eb0422008401c816b0016038c847404b812e4af403f80f30096425401c80a980be4bf2025c09701b24af4079902f080e01fc00680a9015607442e48931255a43d40258156812f003404b40a3801a034c04bd2bd017d01fe00692bd014501ce027872d161101360278b7f046633c200ec00d0026006400e80bf00ba219c45b80c50cd200840218275041203fc0978073009a01fc819825d212e465c0bb80970fa101fe0a9811d081240ba00ec019001a004c06c807f003a028c433803d118609d410480ff0272045481784092311007606c8019001a004c45786691262007203fc0d301b200340099135230240cc8358057010e030c457866322da28bc8cc844b01761ebc44892f90cd201fa061d13501464654433803d04ba0dec0db85af2336070c1088a2f24f2453a05fc17d017e3fa40798fee817f05f408e812d22c902f602d82df041d0076104801c8157452c8a780f3228902a6897913501e644a2051c0a322da459408a91788147028c8c080f52329028e0798127230d027612e80f321e900160c7800481370534002409182e20012046c08d0009023e29f8004810b135400240758eca0012031c77300090186234800480ab155400240458a46001201fc00502560152016c00508de148c2cb805b0c12062421c401982ce001200bc5dd000900560b2800480271574002c0750eea0012007c2f706c1001608c800500c6003c0f884ab039e004c3e381fc8027018c0f8851900ea0a0c00691c123ae0f6c4b48175002a05e2007c00d000a0a0c03a801300c6118c18e825b08b64ca4468802d08c225a43dd842500c60ee400a800e80270014141801300c602fa009c323000a01d4141800d060614840098019008a005446887c7007e4dfc3cd8e9124820844193863d0d62005c056822905c2078c030860f097a3d0472e80e3005622fc4648fa100690186141852106060c140068671026a1724070834d0126168c212805b0f8626644658ef0802b148418183050e4e1eec8e084251cba024c307843711ce07d40f680150fea13cc11d82ad0f0101161c18af707a100fe3e38e911efe018c0424019800a0a0c0098075001a18cc053852b08fe3c9c7aa834d143223443e3937f0f36490431e86b1002e043c7e592e709a5004e03a806300264acc048801907ca2bdc11c4013808a2bdc2748233070500160318005023201d401f809d00ea004c15183050232090401f80630f02) (ReplayFast.packedGroup 5 0x18c03a8019001a019c070809300160284456833d0092203c81c8d948027008403880150026005c00686710c7a0174037804b0a76009c01c806300ea006400a80230061009e006802100260174008804501b24c4c020807911360154040867106de0dc403a803f013e026a011c019022e385c828813b237a100417a91fe8043012c01080110bf2029c27980cf0126005400b853b07fa0efc003814910861e841b785eb01660f5c00c800d00aa01c43318029014207fc2b28033004602d42208ff5004e44ca019c015002e00e40ac87c7237a1eec406833d00c601d400c801500e6002c2428002804300540088017009614ec1eb85f906e20034070803300425042019c01500220f4c00b8071007200341eb80e1015a17e427980328073018c03a801906460c5c68e855f1a1500ce03880190142005400b8159237a2034019833d009d00ce3e380710032028401991c10f76006486c8e5d051e2de2019d1bd101a00544408016805f3b640184007806600e40098007007a00340088ff707ae45b406c9033005e034c835808700ae01f403c808100861db4497825d079e08442cf80bb0f5e47dc911813d02f60bec438403d800e004c0198011001a0174040807901a603648ca906b206616f402b8087026620a43d880bb042222c45174007802600e4019800d00a20174029800d0cc63ff42258fb7001a004403185f900320aec0238de50086001c4e882670079014e0068fde80a3004c006914f006600e4021801301b2034c00a8017002202040318019057a003489a8f6f20d640cc05b844b2332198c8ca826f215a0972023c00d057a3f7a021c011001a051c0a280411bc500e60098039001a42ec0218007801a001a021c00d008500e600680390087004c8a74039807200340099134807b0a54a0840398026003401c81b504ba043c037803c8073043c037800d0072510c009803d80ba45fc4e84039802200cc02980770f32496c01c806f001a004c8ce805d0e160a640e392f08073129c2e181368067004c00691808053198c45e804a8047110c025401d9932341c549897d009d005e0388019003a005c027401d80460c6400e402380ea2b5c00bc10100c601d400c8a9300460072002c045011a4a5c8fa81a3013d000e00980050026018c0018061001a01742f580590b4a024420f83710366005c03893d700b60654022866300aa183403f887f01de4f4a00bc00300c2018c009800d00ba01642d281b300320af42f58091083e00cc0848ee50111000e00a800300de018c03a8071002e0064014804704be045c37184b6805300a42af8218802f005c0318071003201d4018c0310092))) (q (ReplayFast.packedGroup 4 0x1eec2a88d5b01f6147c447826d0069001e001800500020e7440791c10f760bd476c83170bce004403180750032365c6ae80710fda223c4c188831b462ebc0498f7518f203dc012899b1c06001c4eb860f030e0e540358150800b018c03a80030002006400a8071009e001468e804d1a0e012c10c872d144a0072002c01900e2013c03a91191a160004001801900e2013c951911915ee27fc6758c4519260f941198bed00f62de2001c015002d000600280010032000c027800b0c1e39744648343117e46f47a084bd00560c0c290872d01f233dc855803500ea342a002c0010032000c027800b0c1e39744648343002a1cb454640018002000e317800a800301d400082f500320054031802f002d00060018011010a023c00586690001000e0088081011e002c3078009008a005400b8317000a107401d857f0006179c0128b2e800b00440428081001619a403e800d07be4e6400281948003002c30780090022003400d923d000200da005c071003e004c00c80a10022109c049806300ea005400b802f0015007e00680130022109c05280d9010a016400d85f9000a007a009c045002a0044006836f004219c431e805500e2005c01c8013070217341e080b300460e540258065005a14ec242850b0aca0fac07080ad08a5008e00a80170072) (q (ReplayFast.packedGroup 1 0x367c6d089f9101a1b2c04c853d14521fc400780f9015e02c4025400780e200040018005073a20348de80072482044418b85e705ea01d440781e7012a) (ReplayFast.packedGroup 0 0xc002831700c601d40008019002a001c03881f70ac2179c1ce851f111e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36024 : (runProg 6 (evenMask 217) (s36024,get4 s36024 0) p36024).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H2_R1_H3_R1_H2_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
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
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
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
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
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
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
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
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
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
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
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
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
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
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2501 := (m.upC 48 0 [52, 16] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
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
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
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
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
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
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3910 := (m.poolC true [19] [16, 32] 0 1 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4201 := (m.poolC true [14, 25] [16] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4225 := (m.poolC true [14, 41] [16] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4255 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4265 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4273 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4281 := (m.poolC true [19, 38] [16] 0 0 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4287 := (m.poolC true [19, 41] [32] 0 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4317 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4321 := (m.poolC true [21, 26] [16] 0 0 (by decide))
  have Z4325 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4369 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4373 := (m.poolC true [22, 26] [16] 0 0 (by decide))
  have Z4377 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4417 := (m.poolC true [22, 62] [16] 0 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4425 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4441 := (m.poolC true [25, 41] [16] 0 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4445 := (m.poolC true [25, 42] [16] 0 0 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4465 := (m.poolC true [25, 62] [16] 0 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4477 := (m.poolC true [26, 37] [16] 0 0 (by decide))
  have Z4481 := (m.poolC true [26, 38] [16] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4549 := (m.poolC true [31, 62] [16] 0 0 (by decide))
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
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4589 := (m.poolC true [37, 38] [16] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4601 := (m.poolC true [37, 47] [16] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4609 := (m.poolC true [37, 59] [16] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4661 := (m.poolC true [41, 59] [16] 0 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4669 := (m.poolC true [41, 62] [16] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [12, 60] 1 0 (by decide))
  have Z5879 := (m.poolC false [5] [12, 60] 1 0 (by decide))
  have Z5899 := (m.poolC false [17] [12, 60] 1 0 (by decide))
  have Z5919 := (m.poolC false [34] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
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
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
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
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6191 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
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
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h12 h14 h28 h44 h56 h64 h72 h76 h80 h83 h88 h103 h106 h120 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u83 := posOk (f:=f) (i:=83) ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mpr h83)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u78 := (R u14 Z671 14)
  have u16 := (R u80 Z777 80)
  have u19 := (R u83 Z936 83)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have u81 := (R u113 (R u83 (R u65 Z872 65) 83) 113)
  have good : Claims4 f s36024 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3575,(R Z6864 u44 44),(R u1 Z3 1)⟩,⟨Z1138,(R Z4668 u106 106),Z1138,Z1138⟩,⟨Z1931,Z5553,Z1931,Z1931⟩,⟨(R u49 Z2687 49),Z6032,(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨(R u72 Z186 72),Z3773,(R Z7238 u28 28),(R u72 Z186 72)⟩,⟨Z1358,Z5253,Z1358,Z1358⟩,⟨(R u45 Z2095 45),Z5642,(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨(R u113 Z2928 113),Z6198,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u12 Z475 12),Z4255,Z7540,(R u12 Z475 12)⟩,⟨(R u29 Z1509 29),Z5354,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2322 109),(R Z5731 u103 103),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3082,(R Z6470 u88 88),Z3082,Z3082⟩⟩,⟨⟨Z922,Z4508,(R Z7769 u44 44),Z922⟩,⟨Z1765,Z5462,Z1765,Z1765⟩,⟨(R u113 Z2513 113),(R Z5826 u103 103),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3320,Z6624,Z3320,Z3320⟩⟩⟩,⟨⟨⟨Z35,Z3639,Z6957,Z35⟩,⟨(R u83 Z1187 83),Z4724,(R u83 Z1187 83),(R u83 Z1187 83)⟩,⟨Z1960,Z5575,Z1960,Z1960⟩,⟨(R u120 Z2763 120),Z6072,(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨(R u72 Z277 72),Z3824,Z7285,(R u72 Z277 72)⟩,⟨Z1409,(R Z5277 u103 103),Z1409,Z1409⟩,⟨Z2204,(R Z5665 u106 106),Z2204,Z2204⟩,⟨Z2987,Z6240,Z2987,Z2987⟩⟩,⟨⟨Z551,Z4316,(R (R Z7637 u28 28) u88 88),Z551⟩,⟨(R u29 Z1568 29),Z5384,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u45 (R u14 Z2339 14) 45),(R Z5753 u103 103),(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,⟨Z3098,(R (R Z6508 u28 28) u44 44),Z3098,Z3098⟩⟩,⟨⟨(R u83 Z971 83),Z4548,(R Z7818 u44 44),(R u83 Z971 83)⟩,⟨Z1818,(R (R Z5481 u103 103) u106 106),Z1818,Z1818⟩,⟨(R u113 Z2549 113),(R Z5851 u106 106),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3359,Z6674,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3691,Z7054,(R u65 Z67 65)⟩,⟨(R u93 Z1281 93),Z5213,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1984,Z5599,Z1984,Z1984⟩,⟨Z2802,Z6114,Z2802,Z2802⟩⟩,⟨⟨(R u72 Z329 72),Z3874,(R Z7380 u44 44),(R u72 Z329 72)⟩,⟨(R u29 Z1469 29),(R Z5296 u106 106),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨Z2230,(R Z5690 u106 106),Z2230,Z2230⟩,⟨Z3012,(R Z6354 u88 88),Z3012,Z3012⟩⟩,⟨⟨(R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44),Z4360,(R Z7688 u28 28),(R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44)⟩,⟨(R (R (R Z1631 u16 16) u28 28) u64 64),(R Z5423 u103 103),(R (R (R Z1631 u16 16) u28 28) u64 64),(R (R (R Z1631 u16 16) u28 28) u64 64)⟩,⟨(R u109 Z2420 109),Z5781,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨(R u128 Z3195 128),Z6546,(R u128 Z3195 128),(R u128 Z3195 128)⟩⟩,⟨⟨(R u83 Z1018 83),Z4588,(R u83 Z1018 83),(R u83 Z1018 83)⟩,⟨Z1848,Z5507,Z1848,Z1848⟩,⟨(R u49 Z2587 49),Z5956,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3456,(R Z6757 u44 44),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3735,Z7129,(R u65 Z118 65)⟩,⟨Z1342,Z5234,Z1342,Z1342⟩,⟨(R (R Z2053 u8 8) u56 56),Z5622,(R (R Z2053 u8 8) u56 56),(R (R Z2053 u8 8) u56 56)⟩,⟨(R u120 Z2869 120),Z6154,(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩,⟨⟨(R (R u72 Z402 72) u88 88),Z4201,(R Z7516 u28 28),(R (R u72 Z402 72) u88 88)⟩,⟨(R u93 Z1493 93),Z5318,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R Z2293 u76 76),Z5712,(R Z2293 u76 76),(R Z2293 u76 76)⟩,⟨Z3042,Z6386,Z3042,Z3042⟩⟩,⟨⟨Z776,Z4436,(R Z7725 u28 28),Z776⟩,⟨Z1712,Z5443,Z1712,Z1712⟩,⟨(R u49 Z2490 49),Z5804,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨(R u128 Z3296 128),Z6582,(R u128 Z3296 128),(R u128 Z3296 128)⟩⟩,⟨⟨(R u93 Z1082 93),(R Z4632 u103 103),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1866,Z5527,Z1866,Z1866⟩,⟨(R Z2651 u56 56),Z5996,(R Z2651 u56 56),(R Z2651 u56 56)⟩,⟨Z3528,(R (R Z6832 u28 28) u44 44),Z3528,Z3528⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3595,Z6887,(R u1 Z11 1)⟩,⟨(R Z1144 u88 88),Z4676,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1940,Z5558,Z1940,Z1940⟩,⟨(R u113 Z2719 113),Z6040,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u1 Z201 1),Z3795,(R Z7242 u28 28),(R u1 Z201 1)⟩,⟨(R (R Z1381 u19 19) u28 28),Z5258,(R (R Z1381 u19 19) u28 28),(R (R Z1381 u19 19) u28 28)⟩,⟨(R u109 Z2128 109),Z5651,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2946,(R Z6206 u44 44),Z2946,Z2946⟩⟩,⟨⟨(R (R (R Z508 u76 76) u78 78) u106 106),Z4276,Z7544,(R (R (R Z508 u76 76) u78 78) u106 106)⟩,⟨(R u93 Z1531 93),(R Z5366 u106 106),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2326 109),(R Z5736 u106 106),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3086,(R Z6478 u88 88),Z3086,Z3086⟩⟩,⟨⟨Z927,(R Z4523 u103 103),(R Z7777 u44 44),Z927⟩,⟨Z1784,Z5467,Z1784,Z1784⟩,⟨(R u113 (R Z2521 u81 81) 113),(R Z5831 u103 103),(R u113 (R Z2521 u81 81) 113),(R u113 (R Z2521 u81 81) 113)⟩,⟨Z3327,(R Z6636 u44 44),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3645,Z6992,(R u1 Z39 1)⟩,⟨(R Z1198 u88 88),Z4732,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z1966,Z5580,Z1966,Z1966⟩,⟨Z2770,Z6080,Z2770,Z2770⟩⟩,⟨⟨Z292,Z3847,Z7311,Z292⟩,⟨Z1444,Z5282,Z1444,Z1444⟩,⟨(R Z2211 u44 44),(R Z5673 u106 106),(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R Z2995 u106 106),Z6254,(R Z2995 u106 106),(R Z2995 u106 106)⟩⟩,⟨⟨Z557,Z4325,(R (R Z7645 u44 44) u88 88),Z557⟩,⟨(R u93 Z1583 93),Z5389,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨Z2382,Z5760,Z2382,Z2382⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z6516 u28 28),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R u83 (R Z983 u81 81) 83),Z4553,Z7844,(R u83 (R Z983 u81 81) 83)⟩,⟨Z1824,(R Z5486 u103 103),Z1824,Z1824⟩,⟨(R u113 Z2553 113),Z5860,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3378,Z6682,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3704,Z7085,(R u65 Z71 65)⟩,⟨(R u93 Z1293 93),Z5217,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z1995,Z5603,Z1995,Z1995⟩,⟨(R Z2808 u56 56),(R Z6128 u28 28),(R Z2808 u56 56),(R Z2808 u56 56)⟩⟩,⟨⟨Z343,Z3878,(R Z7503 u88 88),Z343⟩,⟨(R u29 Z1476 29),Z5301,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨Z2236,Z5695,Z2236,Z2236⟩,⟨Z3019,Z6362,Z3019,Z3019⟩⟩,⟨⟨(R u14 Z689 14),Z4373,(R Z7697 u28 28),(R u14 Z689 14)⟩,⟨(R u128 Z1645 128),Z5428,(R u128 Z1645 128),(R u128 Z1645 128)⟩,⟨(R (R Z2456 u44 44) u64 64),(R (R Z5789 u103 103) u106 106),(R (R Z2456 u44 44) u64 64),(R (R Z2456 u44 44) u64 64)⟩,⟨Z3228,Z6554,Z3228,Z3228⟩⟩,⟨⟨(R u83 Z1025 83),Z4600,(R u83 Z1025 83),(R u83 Z1025 83)⟩,⟨Z1852,(R Z5513 u103 103),Z1852,Z1852⟩,⟨(R u113 (R u83 Z2605 83) 113),Z5964,(R u113 (R u83 Z2605 83) 113),(R u113 (R u83 Z2605 83) 113)⟩,⟨Z3463,Z6797,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u83 (R u65 Z128 65) 83),Z3756,Z7139,(R u83 (R u65 Z128 65) 83)⟩,⟨Z1346,(R Z5239 u103 103),Z1346,Z1346⟩,⟨Z2067,(R Z5626 u103 103),Z2067,Z2067⟩,⟨(R u128 (R u120 Z2877 120) 128),Z6162,(R u128 (R u120 Z2877 120) 128),(R u128 (R u120 Z2877 120) 128)⟩⟩,⟨⟨(R u1 Z421 1),Z4220,Z7523,(R u1 Z421 1)⟩,⟨(R u93 Z1497 93),Z5327,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2299 45),(R Z5717 u103 103),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3046,Z6394,Z3046,Z3046⟩⟩,⟨⟨(R u80 (R (R Z826 u76 76) u78 78) 80),Z4445,Z7736,(R u80 (R (R Z826 u76 76) u78 78) 80)⟩,⟨Z1735,Z5448,Z1735,Z1735⟩,⟨(R u49 Z2495 49),Z5809,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨(R u128 Z3300 128),Z6592,(R u128 Z3300 128),(R u128 Z3300 128)⟩⟩,⟨⟨Z1095,(R Z4644 u103 103),Z1095,Z1095⟩,⟨Z1870,Z5533,Z1870,Z1870⟩,⟨(R u120 Z2659 120),(R Z6004 u44 44),(R u120 Z2659 120),(R u120 Z2659 120)⟩,⟨Z3542,(R Z6841 u44 44),Z3542,Z3542⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3616,(R Z6925 u44 44),(R u65 Z23 65)⟩,⟨Z1148,Z4691,Z1148,Z1148⟩,⟨Z1945,(R Z5563 u103 103),Z1945,Z1945⟩,⟨Z2742,(R Z6056 u88 88),Z2742,Z2742⟩⟩,⟨⟨Z244,Z3811,Z7251,Z244⟩,⟨(R (R Z1385 u19 19) u28 28),Z5263,(R (R Z1385 u19 19) u28 28),(R (R Z1385 u19 19) u28 28)⟩,⟨Z2146,(R Z5655 u103 103),Z2146,Z2146⟩,⟨Z2958,Z6214,Z2958,Z2958⟩⟩,⟨⟨(R u12 Z513 12),(R Z4287 u106 106),(R Z7549 u44 44),(R u12 Z513 12)⟩,⟨Z1553,(R Z5374 u103 103),Z1553,Z1553⟩,⟨(R u45 Z2331 45),Z5741,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u128 Z3090 128),(R Z6486 u88 88),(R u128 Z3090 128),(R u128 Z3090 128)⟩⟩,⟨⟨(R Z931 u81 81),Z4529,Z7783,(R Z931 u81 81)⟩,⟨Z1789,Z5472,Z1789,Z1789⟩,⟨(R u49 Z2525 49),(R Z5838 u106 106),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3335,(R Z6648 u44 44),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3656,Z7003,(R u1 Z43 1)⟩,⟨Z1212,(R Z5200 u103 103),Z1212,Z1212⟩,⟨Z1970,Z5587,Z1970,Z1970⟩,⟨(R u120 Z2775 120),Z6088,(R u120 Z2775 120),(R u120 Z2775 120)⟩⟩,⟨⟨Z315,Z3855,(R (R Z7336 u44 44) u88 88),Z315⟩,⟨Z1454,(R Z5286 u103 103),Z1454,Z1454⟩,⟨Z2217,Z5678,Z2217,Z2217⟩,⟨Z2999,Z6262,Z2999,Z2999⟩⟩,⟨⟨(R Z561 u76 76),Z4333,(R Z7654 u88 88),(R Z561 u76 76)⟩,⟨(R u93 Z1593 93),Z5403,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u45 Z2386 45),(R Z5769 u106 106),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z6526 u28 28),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u83 (R Z988 u81 81) 83),(R Z4560 u103 103),(R u83 (R Z988 u81 81) 83),(R u83 (R Z988 u81 81) 83)⟩,⟨Z1831,Z5494,Z1831,Z1831⟩,⟨(R u113 Z2557 113),Z5867,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3385,Z6694,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3710,Z7089,(R u1 Z90 1)⟩,⟨Z1317,Z5222,Z1317,Z1317⟩,⟨Z2001,Z5608,Z2001,Z2001⟩,⟨(R u120 Z2817 120),Z6136,(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨(R u72 Z383 72),Z3882,(R Z7507 u88 88),(R u72 Z383 72)⟩,⟨(R u93 Z1485 93),Z5306,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2240,Z5700,Z2240,Z2240⟩,⟨Z3029,Z6370,Z3029,Z3029⟩⟩,⟨⟨(R u14 (R Z696 u13 13) 14),(R Z4392 u103 103),(R Z7706 u28 28),(R u14 (R Z696 u13 13) 14)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5432,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R (R (R Z2460 u16 16) u44 44) u64 64),(R Z5794 u103 103),(R (R (R Z2460 u16 16) u44 44) u64 64),(R (R (R Z2460 u16 16) u44 44) u64 64)⟩,⟨(R Z3235 u64 64),Z6562,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z1035,Z4612,Z1035,Z1035⟩,⟨Z1856,Z5518,Z1856,Z1856⟩,⟨(R u113 Z2615 113),Z5976,(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3488,(R Z6819 u88 88),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u12 Z149 12),Z3761,(R Z7203 u88 88),(R u12 Z149 12)⟩,⟨Z1350,Z5244,Z1350,Z1350⟩,⟨(R u120 (R u72 Z2072 72) 120),(R Z5632 u106 106),(R u120 (R u72 Z2072 72) 120),(R u120 (R u72 Z2072 72) 120)⟩,⟨(R u120 (R Z2889 u88 88) 120),Z6180,(R u120 (R Z2889 u88 88) 120),(R u120 (R Z2889 u88 88) 120)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4227 u106 106),Z7529,(R u65 Z446 65)⟩,⟨(R u29 Z1501 29),Z5339,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2314 109),Z5722,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3050,(R Z6454 u88 88),Z3050,Z3050⟩⟩,⟨⟨Z883,Z4465,Z7743,Z883⟩,⟨Z1751,Z5453,Z1751,Z1751⟩,⟨(R u49 Z2501 49),Z5816,(R u49 Z2501 49),(R u49 Z2501 49)⟩,⟨(R u128 (R u120 Z3305 120) 128),Z6606,(R u128 (R u120 Z3305 120) 128),(R u128 (R u120 Z3305 120) 128)⟩⟩,⟨⟨Z1108,(R Z4651 u106 106),Z1108,Z1108⟩,⟨(R u45 Z1886 45),Z5537,(R u45 Z1886 45),(R u45 Z1886 45)⟩,⟨(R u120 Z2666 120),Z6012,(R u120 Z2666 120),(R u120 Z2666 120)⟩,⟨Z3550,Z6850,Z3550,Z3550⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3620,Z6950,(R u65 Z28 65)⟩,⟨(R Z1170 u19 19),Z4704,(R Z1170 u19 19),(R Z1170 u19 19)⟩,⟨Z1950,(R Z5569 u106 106),Z1950,Z1950⟩,⟨Z2754,Z6064,Z2754,Z2754⟩⟩,⟨⟨(R u14 Z265 14),Z3818,Z7268,(R u14 Z265 14)⟩,⟨(R u83 Z1395 83),(R Z5270 u106 106),(R u83 Z1395 83),(R u83 Z1395 83)⟩,⟨(R Z2159 u44 44),Z5660,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨Z2970,Z6222,Z2970,Z2970⟩⟩,⟨⟨(R u12 Z522 12),Z4304,Z7559,(R u12 Z522 12)⟩,⟨(R u29 Z1557 29),Z5379,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u45 Z2335 45),Z5746,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3094,(R Z6498 u28 28),Z3094,Z3094⟩⟩,⟨⟨(R u83 Z967 83),Z4536,(R Z7799 u44 44),(R u83 Z967 83)⟩,⟨(R Z1813 u103 103),Z5476,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u49 Z2529 49),(R Z5844 u106 106),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3351,Z6660,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3680,Z7029,(R u65 Z63 65)⟩,⟨(R (R Z1227 u8 8) u56 56),Z5208,(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨Z1974,Z5593,Z1974,Z1974⟩,⟨Z2780,Z6096,Z2780,Z2780⟩⟩,⟨⟨(R Z321 u8 8),Z3864,(R Z7363 u44 44),(R Z321 u8 8)⟩,⟨(R Z1463 u76 76),(R Z5291 u103 103),(R Z1463 u76 76),(R Z1463 u76 76)⟩,⟨Z2222,(R Z5684 u103 103),Z2222,Z2222⟩,⟨Z3006,Z6272,Z3006,Z3006⟩⟩,⟨⟨(R u12 Z567 12),Z4345,(R (R Z7668 u44 44) u88 88),(R u12 Z567 12)⟩,⟨(R (R Z1627 u16 16) u28 28),Z5418,(R (R Z1627 u16 16) u28 28),(R (R Z1627 u16 16) u28 28)⟩,⟨(R u45 Z2396 45),Z5774,(R u45 Z2396 45),(R u45 Z2396 45)⟩,⟨Z3176,Z6538,Z3176,Z3176⟩⟩,⟨⟨Z1005,Z4565,Z1005,Z1005⟩,⟨(R Z1844 u44 44),Z5500,(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨(R u49 Z2576 49),Z5879,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3451,Z6742,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3719,Z7093,(R u1 Z103 1)⟩,⟨(R Z1333 u28 28),Z5229,(R Z1333 u28 28),(R Z1333 u28 28)⟩,⟨Z2032,(R Z5617 u103 103),Z2032,Z2032⟩,⟨Z2831,Z6146,Z2831,Z2831⟩⟩,⟨⟨(R u80 (R u72 Z390 72) 80),Z3886,(R Z7512 u28 28),(R u80 (R u72 Z390 72) 80)⟩,⟨(R u93 Z1489 93),Z5313,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2285,Z5708,Z2285,Z2285⟩,⟨Z3035,Z6378,Z3035,Z3035⟩⟩,⟨⟨(R (R Z748 u13 13) u16 16),Z4416,(R (R Z7715 u28 28) u44 44),(R (R Z748 u13 13) u16 16)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5438,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u128 Z2478 128),(R Z5799 u106 106),(R u128 Z2478 128),(R u128 Z2478 128)⟩,⟨(R u128 (R u120 Z3292 120) 128),(R Z6574 u44 44),(R u128 (R u120 Z3292 120) 128),(R u128 (R u120 Z3292 120) 128)⟩⟩,⟨⟨Z1065,(R (R Z4624 u103 103) u106 106),Z1065,Z1065⟩,⟨Z1861,Z5523,Z1861,Z1861⟩,⟨Z2637,(R Z5988 u28 28),Z2637,Z2637⟩,⟨Z3496,(R Z6823 u88 88),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u72 Z174 72),Z3765,Z7207,(R u72 Z174 72)⟩,⟨Z1354,Z5249,Z1354,Z1354⟩,⟨(R u120 (R u72 Z2076 72) 120),(R Z5637 u106 106),(R u120 (R u72 Z2076 72) 120),(R u120 (R u72 Z2076 72) 120)⟩,⟨(R u49 Z2907 49),(R Z6191 u28 28),(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨(R u14 (R u12 Z460 12) 14),Z4243,Z7534,(R u14 (R u12 Z460 12) 14)⟩,⟨(R u29 Z1505 29),Z5347,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2318 109),(R Z5726 u103 103),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R (R (R Z3075 u28 28) u44 44) u64 64),(R Z6462 u88 88),(R (R (R Z3075 u28 28) u44 44) u64 64),(R (R (R Z3075 u28 28) u44 44) u64 64)⟩⟩,⟨⟨Z907,Z4477,(R Z7748 u44 44),Z907⟩,⟨(R Z1760 u106 106),(R Z5457 u106 106),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u113 Z2508 113),(R (R Z5821 u103 103) u106 106),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨(R u128 Z3313 128),Z6614,(R u128 Z3313 128),(R u128 Z3313 128)⟩⟩,⟨⟨Z1117,(R Z4661 u106 106),Z1117,Z1117⟩,⟨(R u109 Z1917 109),Z5542,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u120 Z2673 120),Z6020,(R u120 Z2673 120),(R u120 Z2673 120)⟩,⟨Z3561,Z6857,Z3561,Z3561⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3578,(R Z6865 u44 44),(R u1 Z4 1)⟩,⟨Z1140,(R Z4669 u106 106),Z1140,Z1140⟩,⟨Z1934,Z5554,Z1934,Z1934⟩,⟨(R u113 Z2708 113),Z6034,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R Z191 u76 76),Z3774,(R Z7239 u28 28),(R Z191 u76 76)⟩,⟨Z1359,Z5255,Z1359,Z1359⟩,⟨Z2107,Z5644,Z2107,Z2107⟩,⟨(R u113 Z2933 113),Z6200,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u14 Z478 14),Z4256,Z7541,(R u14 Z478 14)⟩,⟨(R u29 (R u14 Z1510 14) 29),(R Z5355 u103 103),(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,⟨(R u109 Z2323 109),(R Z5732 u106 106),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u128 Z3083 128),(R Z6472 u88 88),(R u128 Z3083 128),(R u128 Z3083 128)⟩⟩,⟨⟨Z923,Z4511,Z7770,Z923⟩,⟨Z1770,Z5463,Z1770,Z1770⟩,⟨(R u113 Z2515 113),(R Z5827 u103 103),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3321,(R Z6630 u44 44),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3641,(R (R Z6971 u28 28) u88 88),(R u1 Z36 1)⟩,⟨Z1190,Z4727,Z1190,Z1190⟩,⟨Z1961,Z5576,Z1961,Z1961⟩,⟨(R u120 Z2764 120),(R Z6074 u44 44),(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨(R u72 Z285 72),Z3825,(R Z7308 u88 88),(R u72 Z285 72)⟩,⟨Z1440,(R Z5278 u106 106),Z1440,Z1440⟩,⟨Z2205,Z5667,Z2205,Z2205⟩,⟨Z2990,(R Z6246 u88 88),Z2990,Z2990⟩⟩,⟨⟨Z554,Z4317,(R (R Z7638 u28 28) u88 88),Z554⟩,⟨(R u29 Z1569 29),Z5385,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u109 Z2357 109),(R Z5754 u106 106),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3102,(R Z6510 u28 28),Z3102,Z3102⟩⟩,⟨⟨(R u83 Z972 83),Z4549,(R Z7823 u44 44),(R u83 Z972 83)⟩,⟨Z1819,(R Z5482 u103 103),Z1819,Z1819⟩,⟨(R u113 Z2550 113),(R Z5852 u106 106),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3372,Z6676,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3696,(R Z7061 u44 44),(R u65 Z68 65)⟩,⟨(R u93 Z1286 93),(R Z5214 u103 103),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1987,(R Z5600 u103 103),Z1987,Z1987⟩,⟨Z2804,Z6116,Z2804,Z2804⟩⟩,⟨⟨(R u72 Z331 72),Z3875,Z7390,(R u72 Z331 72)⟩,⟨(R u29 Z1472 29),(R Z5297 u106 106),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨Z2231,(R Z5691 u106 106),Z2231,Z2231⟩,⟨Z3016,(R Z6356 u88 88),Z3016,Z3016⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4364,(R Z7689 u28 28),(R u109 (R u93 Z660 93) 109)⟩,⟨(R (R (R Z1632 u16 16) u28 28) u64 64),(R Z5424 u106 106),(R (R (R Z1632 u16 16) u28 28) u64 64),(R (R (R Z1632 u16 16) u28 28) u64 64)⟩,⟨(R u109 Z2421 109),Z5782,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨(R u128 Z3196 128),Z6548,(R u128 Z3196 128),(R u128 Z3196 128)⟩⟩,⟨⟨(R u83 Z1019 83),(R Z4589 u103 103),(R u83 Z1019 83),(R u83 Z1019 83)⟩,⟨Z1849,Z5508,Z1849,Z1849⟩,⟨(R u49 Z2589 49),Z5958,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3458,(R Z6772 u44 44),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3737,(R Z7130 u44 44),(R u65 Z125 65)⟩,⟨Z1343,Z5235,Z1343,Z1343⟩,⟨(R (R Z2054 u8 8) u56 56),Z5623,(R (R Z2054 u8 8) u56 56),(R (R Z2054 u8 8) u56 56)⟩,⟨(R u128 (R u120 Z2871 120) 128),Z6156,(R u128 (R u120 Z2871 120) 128),(R u128 (R u120 Z2871 120) 128)⟩⟩,⟨⟨(R u1 Z408 1),Z4211,(R Z7517 u28 28),(R u1 Z408 1)⟩,⟨(R u93 Z1494 93),(R Z5319 u103 103),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R (R Z2294 u76 76) u106 106),Z5714,(R (R Z2294 u76 76) u106 106),(R (R Z2294 u76 76) u106 106)⟩,⟨Z3043,Z6388,Z3043,Z3043⟩⟩,⟨⟨(R u80 (R u72 Z811 72) 80),(R Z4440 u103 103),Z7733,(R u80 (R u72 Z811 72) 80)⟩,⟨Z1723,Z5445,Z1723,Z1723⟩,⟨(R u49 Z2491 49),Z5805,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨(R u128 Z3297 128),Z6584,(R u128 Z3297 128),(R u128 Z3297 128)⟩⟩,⟨⟨(R u93 Z1083 93),(R Z4639 u103 103),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1867,Z5529,Z1867,Z1867⟩,⟨Z2652,Z5998,Z2652,Z2652⟩,⟨Z3531,(R Z6833 u28 28),Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3613,(R Z6906 u28 28),(R u1 Z18 1)⟩,⟨(R Z1145 u88 88),Z4684,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1941,(R (R Z5559 u103 103) u106 106),Z1941,Z1941⟩,⟨(R u113 Z2720 113),Z6046,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3799,Z7248,(R u65 Z221 65)⟩,⟨(R (R Z1382 u19 19) u28 28),Z5259,(R (R Z1382 u19 19) u28 28),(R (R Z1382 u19 19) u28 28)⟩,⟨(R Z2133 u106 106),Z5652,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z2947,(R Z6208 u44 44),Z2947,Z2947⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),Z4280,(R Z7546 u44 44),(R (R Z509 u76 76) u106 106)⟩,⟨(R u93 Z1533 93),Z5368,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 Z2328 109),(R Z5737 u106 106),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3087,(R Z6480 u88 88),Z3087,Z3087⟩⟩,⟨⟨Z928,(R Z4524 u103 103),(R Z7778 u44 44),Z928⟩,⟨Z1786,Z5468,Z1786,Z1786⟩,⟨Z2522,(R Z5835 u103 103),Z2522,Z2522⟩,⟨Z3328,(R Z6638 u44 44),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3647,Z6993,(R u1 Z40 1)⟩,⟨Z1202,Z5193,Z1202,Z1202⟩,⟨Z1967,Z5584,Z1967,Z1967⟩,⟨(R u120 Z2772 120),Z6082,(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨(R Z298 u78 78),Z3848,Z7312,(R Z298 u78 78)⟩,⟨Z1448,Z5283,Z1448,Z1448⟩,⟨(R Z2212 u44 44),Z5674,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R Z2996 u106 106),Z6256,(R Z2996 u106 106),(R Z2996 u106 106)⟩⟩,⟨⟨Z558,Z4328,(R Z7646 u88 88),Z558⟩,⟨(R u93 Z1590 93),(R Z5391 u103 103),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u45 Z2383 45),(R Z5762 u103 103),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨(R u45 (R u29 Z3124 29) 45),(R Z6518 u28 28),(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩,⟨⟨(R u83 (R Z984 u81 81) 83),Z4556,Z7846,(R u83 (R Z984 u81 81) 83)⟩,⟨Z1825,(R Z5487 u103 103),Z1825,Z1825⟩,⟨(R u113 Z2554 113),Z5861,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3380,Z6684,Z3380,Z3380⟩⟩⟩,⟨⟨⟨Z87,Z3706,Z7086,Z87⟩,⟨(R u93 Z1299 93),Z5219,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z1996,Z5605,Z1996,Z1996⟩,⟨(R Z2809 u56 56),Z6130,(R Z2809 u56 56),(R Z2809 u56 56)⟩⟩,⟨⟨(R Z352 u103 103),Z3879,(R Z7504 u88 88),(R Z352 u103 103)⟩,⟨(R u29 Z1477 29),Z5302,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2237,Z5696,Z2237,Z2237⟩,⟨Z3021,Z6364,Z3021,Z3021⟩⟩,⟨⟨(R (R u14 (R Z693 u13 13) 14) u16 16),Z4377,(R (R Z7698 u28 28) u44 44),(R (R u14 (R Z693 u13 13) 14) u16 16)⟩,⟨(R u128 (R u80 Z1648 80) 128),Z5429,(R u128 (R u80 Z1648 80) 128),(R u128 (R u80 Z1648 80) 128)⟩,⟨(R (R Z2457 u16 16) u44 44),(R Z5790 u103 103),(R (R Z2457 u16 16) u44 44),(R (R Z2457 u16 16) u44 44)⟩,⟨Z3229,Z6556,Z3229,Z3229⟩⟩,⟨⟨Z1029,Z4601,Z1029,Z1029⟩,⟨Z1853,(R Z5514 u106 106),Z1853,Z1853⟩,⟨(R u113 Z2612 113),Z5966,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3464,Z6798,Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3758,(R Z7145 u44 44),(R u65 Z129 65)⟩,⟨Z1347,(R Z5240 u106 106),Z1347,Z1347⟩,⟨(R u120 Z2068 120),(R Z5627 u103 103),(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R u120 Z2878 120),Z6164,(R u120 Z2878 120),(R u120 Z2878 120)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4223 u103 103),(R Z7524 u44 44),(R u65 Z434 65)⟩,⟨(R u93 Z1498 93),Z5330,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 Z2302 45),(R Z5718 u106 106),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3047,Z6396,Z3047,Z3047⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4449,Z7737,(R u49 (R u1 Z840 1) 49)⟩,⟨Z1736,Z5449,Z1736,Z1736⟩,⟨(R u49 Z2496 49),Z5810,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨(R u128 (R u120 Z3301 120) 128),Z6596,(R u128 (R u120 Z3301 120) 128),(R u128 (R u120 Z3301 120) 128)⟩⟩,⟨⟨Z1096,(R Z4647 u103 103),Z1096,Z1096⟩,⟨Z1871,(R Z5534 u103 103),Z1871,Z1871⟩,⟨(R u120 Z2660 120),Z6006,(R u120 Z2660 120),(R u120 Z2660 120)⟩,⟨Z3545,Z6842,Z3545,Z3545⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3617,(R Z6947 u88 88),(R u65 Z24 65)⟩,⟨Z1158,Z4699,Z1158,Z1158⟩,⟨Z1946,(R Z5564 u103 103),Z1946,Z1946⟩,⟨Z2743,(R Z6058 u28 28),Z2743,Z2743⟩⟩,⟨⟨Z247,Z3813,Z7257,Z247⟩,⟨(R u83 Z1388 83),Z5265,(R u83 Z1388 83),(R u83 Z1388 83)⟩,⟨Z2156,(R Z5656 u106 106),Z2156,Z2156⟩,⟨Z2959,Z6216,Z2959,Z2959⟩⟩,⟨⟨(R u12 Z517 12),(R Z4288 u106 106),(R Z7550 u44 44),(R u12 Z517 12)⟩,⟨(R u29 Z1554 29),(R Z5375 u106 106),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u45 Z2332 45),Z5742,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u128 Z3091 128),(R Z6488 u88 88),(R u128 Z3091 128),(R u128 Z3091 128)⟩⟩,⟨⟨(R Z932 u81 81),Z4531,Z7789,(R Z932 u81 81)⟩,⟨Z1799,(R Z5473 u103 103),Z1799,Z1799⟩,⟨(R u49 Z2526 49),(R Z5840 u106 106),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3337,Z6654,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3661,(R Z7009 u44 44),(R u1 Z44 1)⟩,⟨(R (R Z1224 u8 8) u56 56),(R Z5201 u106 106),(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨Z1971,Z5588,Z1971,Z1971⟩,⟨(R u120 Z2776 120),Z6090,(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨Z317,Z3858,(R Z7345 u28 28),Z317⟩,⟨Z1457,(R Z5287 u103 103),Z1457,Z1457⟩,⟨Z2219,Z5679,Z2219,Z2219⟩,⟨Z3000,Z6264,Z3000,Z3000⟩⟩,⟨⟨(R Z562 u76 76),Z4336,(R Z7656 u88 88),(R Z562 u76 76)⟩,⟨(R u93 Z1594 93),Z5409,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u45 Z2393 45),(R Z5771 u106 106),(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z6528 u28 28),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z989,(R Z4561 u106 106),Z989,Z989⟩,⟨Z1834,Z5496,Z1834,Z1834⟩,⟨(R u113 Z2558 113),Z5868,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3433,Z6696,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3715,Z7090,(R u1 Z92 1)⟩,⟨Z1327,Z5223,Z1327,Z1327⟩,⟨Z2003,Z5612,Z2003,Z2003⟩,⟨(R u120 Z2818 120),Z6138,(R u120 Z2818 120),(R u120 Z2818 120)⟩⟩,⟨⟨(R u80 (R u72 Z384 72) 80),Z3883,(R Z7508 u88 88),(R u80 (R u72 Z384 72) 80)⟩,⟨(R u93 Z1486 93),Z5310,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2241,Z5701,Z2241,Z2241⟩,⟨Z3031,Z6372,Z3031,Z3031⟩⟩,⟨⟨Z724,(R Z4395 u106 106),(R Z7707 u28 28),Z724⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5434,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R (R (R Z2461 u16 16) u44 44) u64 64),(R Z5795 u103 103),(R (R (R Z2461 u16 16) u44 44) u64 64),(R (R (R Z2461 u16 16) u44 44) u64 64)⟩,⟨(R u128 Z3242 128),Z6564,(R u128 Z3242 128),(R u128 Z3242 128)⟩⟩,⟨⟨(R Z1041 u88 88),Z4616,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1858,Z5519,Z1858,Z1858⟩,⟨(R u113 (R u83 Z2616 83) 113),(R Z5982 u88 88),(R u113 (R u83 Z2616 83) 113),(R u113 (R u83 Z2616 83) 113)⟩,⟨Z3489,(R Z6820 u88 88),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u12 Z150 12),Z3762,(R Z7204 u28 28),(R u12 Z150 12)⟩,⟨Z1351,Z5245,Z1351,Z1351⟩,⟨(R u120 Z2073 120),(R Z5633 u106 106),(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨Z2893,(R Z6186 u88 88),Z2893,Z2893⟩⟩,⟨⟨(R u65 Z447 65),(R Z4228 u106 106),Z7531,(R u65 Z447 65)⟩,⟨(R u29 Z1502 29),Z5341,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2315 109),Z5723,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3051,(R Z6456 u88 88),Z3051,Z3051⟩⟩,⟨⟨Z894,Z4467,Z7744,Z894⟩,⟨Z1754,Z5454,Z1754,Z1754⟩,⟨(R u49 Z2505 49),(R (R Z5817 u103 103) u106 106),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨(R u128 (R u120 Z3307 120) 128),Z6608,(R u128 (R u120 Z3307 120) 128),(R u128 (R u120 Z3307 120) 128)⟩⟩,⟨⟨Z1111,(R Z4652 u106 106),Z1111,Z1111⟩,⟨Z1894,Z5539,Z1894,Z1894⟩,⟨(R u120 Z2667 120),Z6014,(R u120 Z2667 120),(R u120 Z2667 120)⟩,⟨Z3551,Z6851,Z3551,Z3551⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3632,Z6951,(R u65 Z30 65)⟩,⟨Z1172,Z4707,Z1172,Z1172⟩,⟨Z1951,(R Z5570 u106 106),Z1951,Z1951⟩,⟨(R Z2755 u56 56),Z6066,(R Z2755 u56 56),(R Z2755 u56 56)⟩⟩,⟨⟨(R u14 Z267 14),Z3820,Z7269,(R u14 Z267 14)⟩,⟨Z1396,Z5272,Z1396,Z1396⟩,⟨(R Z2162 u44 44),Z5661,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨Z2976,Z6224,Z2976,Z2976⟩⟩,⟨⟨Z525,Z4308,(R (R Z7634 u28 28) u88 88),Z525⟩,⟨(R u29 Z1565 29),Z5380,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u45 (R u14 Z2336 14) 45),Z5750,(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,⟨(R u128 Z3095 128),(R Z6500 u28 28),(R u128 Z3095 128),(R u128 Z3095 128)⟩⟩,⟨⟨(R u83 Z968 83),Z4543,(R Z7800 u44 44),(R u83 Z968 83)⟩,⟨(R Z1814 u103 103),Z5478,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u49 Z2530 49),(R Z5845 u106 106),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3352,Z6662,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3684,Z7039,(R u65 Z64 65)⟩,⟨Z1254,Z5209,Z1254,Z1254⟩,⟨Z1975,Z5596,Z1975,Z1975⟩,⟨Z2785,Z6102,Z2785,Z2785⟩⟩,⟨⟨(R Z323 u8 8),Z3866,(R Z7370 u44 44),(R Z323 u8 8)⟩,⟨(R Z1464 u76 76),(R Z5292 u106 106),(R Z1464 u76 76),(R Z1464 u76 76)⟩,⟨Z2223,(R Z5685 u103 103),Z2223,Z2223⟩,⟨Z3007,Z6274,Z3007,Z3007⟩⟩,⟨⟨(R (R (R u12 Z587 12) u16 16) u44 44),Z4349,(R (R Z7669 u44 44) u88 88),(R (R (R u12 Z587 12) u16 16) u44 44)⟩,⟨(R (R Z1628 u28 28) u64 64),Z5420,(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨(R u45 Z2397 45),Z5777,(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨(R Z3179 u64 64),Z6540,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z1008,Z4572,Z1008,Z1008⟩,⟨Z1845,Z5501,Z1845,Z1845⟩,⟨(R u49 Z2577 49),Z5899,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3452,Z6754,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3722,(R (R Z7107 u28 28) u88 88),(R u65 Z115 65)⟩,⟨Z1335,Z5230,Z1335,Z1335⟩,⟨Z2035,(R Z5618 u106 106),Z2035,Z2035⟩,⟨(R Z2839 u103 103),Z6148,(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨(R u72 Z392 72),Z3910,(R Z7513 u28 28),(R u72 Z392 72)⟩,⟨(R u93 Z1490 93),Z5314,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R (R Z2290 u76 76) u106 106),(R Z5709 u103 103),(R (R Z2290 u76 76) u106 106),(R (R Z2290 u76 76) u106 106)⟩,⟨Z3037,Z6380,Z3037,Z3037⟩⟩,⟨⟨(R u80 Z755 80),Z4417,(R (R Z7716 u28 28) u44 44),(R u80 Z755 80)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5440,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u80 Z2479 80),(R Z5800 u106 106),(R u80 Z2479 80),(R u80 Z2479 80)⟩,⟨(R u128 Z3293 128),(R Z6576 u44 44),(R u128 Z3293 128),(R u128 Z3293 128)⟩⟩,⟨⟨(R u93 Z1070 93),(R Z4627 u103 103),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1862,(R Z5524 u103 103),Z1862,Z1862⟩,⟨Z2648,Z5990,Z2648,Z2648⟩,⟨Z3512,(R Z6829 u28 28),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u72 Z179 72),Z3767,(R Z7208 u44 44),(R u72 Z179 72)⟩,⟨Z1355,(R Z5250 u103 103),Z1355,Z1355⟩,⟨Z2083,Z5638,Z2083,Z2083⟩,⟨(R u49 Z2908 49),(R Z6192 u28 28),(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨(R u14 (R u12 Z470 12) 14),Z4247,Z7535,(R u14 (R u12 Z470 12) 14)⟩,⟨(R u29 (R u14 Z1506 14) 29),Z5350,(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨(R u109 Z2319 109),(R Z5727 u103 103),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R (R (R Z3077 u28 28) u44 44) u64 64),(R Z6464 u88 88),(R (R (R Z3077 u28 28) u44 44) u64 64),(R (R (R Z3077 u28 28) u44 44) u64 64)⟩⟩,⟨⟨Z908,(R Z4481 u103 103),(R Z7749 u44 44),Z908⟩,⟨Z1761,Z5458,Z1761,Z1761⟩,⟨(R u113 Z2509 113),(R (R Z5822 u103 103) u106 106),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3317,Z6616,Z3317,Z3317⟩⟩,⟨⟨Z1119,(R Z4663 u106 106),Z1119,Z1119⟩,⟨(R Z1920 u103 103),Z5546,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2674,Z6022,Z2674,Z2674⟩,⟨Z3564,Z6858,Z3564,Z3564⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3589,(R Z6867 u44 44),(R u1 Z6 1)⟩,⟨(R Z1142 u88 88),(R Z4671 u106 106),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1936,Z5556,Z1936,Z1936⟩,⟨(R u113 Z2713 113),Z6036,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z194,Z3793,(R Z7240 u28 28),Z194⟩,⟨Z1360,Z5256,Z1360,Z1360⟩,⟨(R u109 Z2121 109),Z5645,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u113 Z2934 113),Z6202,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R (R Z506 u76 76) u78 78),Z4265,Z7542,(R (R Z506 u76 76) u78 78)⟩,⟨(R u93 Z1527 93),Z5358,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2324 109),(R Z5733 u106 106),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u128 Z3084 128),(R Z6474 u88 88),(R u128 Z3084 128),(R u128 Z3084 128)⟩⟩,⟨⟨Z924,Z4516,Z7771,Z924⟩,⟨Z1782,Z5464,Z1782,Z1782⟩,⟨(R u113 Z2516 113),(R Z5829 u103 103),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3325,(R Z6632 u44 44),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3642,(R (R Z6975 u44 44) u88 88),(R u1 Z37 1)⟩,⟨(R u83 Z1192 83),Z4728,(R u83 Z1192 83),(R u83 Z1192 83)⟩,⟨Z1962,Z5578,Z1962,Z1962⟩,⟨Z2768,(R Z6076 u44 44),Z2768,Z2768⟩⟩,⟨⟨(R u72 Z286 72),Z3830,(R Z7309 u28 28),(R u72 Z286 72)⟩,⟨Z1441,Z5279,Z1441,Z1441⟩,⟨Z2206,Z5671,Z2206,Z2206⟩,⟨(R Z2993 u106 106),(R Z6248 u88 88),(R Z2993 u106 106),(R Z2993 u106 106)⟩⟩,⟨⟨Z555,Z4320,(R Z7643 u88 88),Z555⟩,⟨(R u93 Z1580 93),Z5387,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u109 Z2363 109),Z5756,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3105,(R Z6512 u28 28),Z3105,Z3105⟩⟩,⟨⟨(R u83 Z979 83),Z4551,(R Z7825 u44 44),(R u83 Z979 83)⟩,⟨Z1821,(R Z5483 u103 103),Z1821,Z1821⟩,⟨(R u113 Z2551 113),Z5854,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3373,Z6678,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3697,(R Z7083 u88 88),(R u65 Z69 65)⟩,⟨(R u93 Z1287 93),(R Z5215 u106 106),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z1990,(R Z5601 u106 106),Z1990,Z1990⟩,⟨Z2805,(R Z6122 u88 88),Z2805,Z2805⟩⟩,⟨⟨(R u72 Z334 72),Z3876,(R (R Z7501 u28 28) u88 88),(R u72 Z334 72)⟩,⟨(R u29 Z1473 29),Z5298,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2233,(R Z5692 u106 106),Z2233,Z2233⟩,⟨Z3017,(R Z6358 u28 28),Z3017,Z3017⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4368,(R (R Z7690 u28 28) u44 44),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u128 Z1639 128),Z5425,(R u128 Z1639 128),(R u128 Z1639 128)⟩,⟨(R u109 Z2424 109),Z5786,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3209,Z6550,Z3209,Z3209⟩⟩,⟨⟨(R u83 Z1023 83),(R Z4592 u103 103),(R u83 Z1023 83),(R u83 Z1023 83)⟩,⟨Z1850,Z5510,Z1850,Z1850⟩,⟨(R u113 Z2602 113),Z5960,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3460,(R Z6794 u88 88),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u83 (R u65 Z126 65) 83),Z3738,Z7131,(R u83 (R u65 Z126 65) 83)⟩,⟨Z1344,Z5236,Z1344,Z1344⟩,⟨(R (R Z2055 u8 8) u56 56),Z5624,(R (R Z2055 u8 8) u56 56),(R (R Z2055 u8 8) u56 56)⟩,⟨(R u120 Z2872 120),Z6158,(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩,⟨⟨(R u1 Z415 1),Z4212,(R Z7519 u28 28),(R u1 Z415 1)⟩,⟨(R u93 Z1495 93),Z5322,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2297 45),Z5715,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3044,Z6390,Z3044,Z3044⟩⟩,⟨⟨(R u80 (R u72 Z812 72) 80),(R Z4441 u106 106),(R Z7734 u44 44),(R u80 (R u72 Z812 72) 80)⟩,⟨Z1733,(R Z5446 u103 103),Z1733,Z1733⟩,⟨(R u49 Z2493 49),Z5806,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨(R u128 (R u120 Z3298 120) 128),Z6586,(R u128 (R u120 Z3298 120) 128),(R u128 (R u120 Z3298 120) 128)⟩⟩,⟨⟨(R u93 Z1088 93),(R Z4640 u103 103),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1868,Z5530,Z1868,Z1868⟩,⟨(R Z2653 u56 56),Z6000,(R Z2653 u56 56),(R Z2653 u56 56)⟩,⟨Z3536,Z6839,Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3614,(R Z6910 u44 44),(R u65 Z19 65)⟩,⟨Z1146,Z4687,Z1146,Z1146⟩,⟨Z1942,(R Z5560 u103 103),Z1942,Z1942⟩,⟨Z2731,Z6048,Z2731,Z2731⟩⟩,⟨⟨(R u65 Z227 65),Z3800,Z7249,(R u65 Z227 65)⟩,⟨(R Z1383 u28 28),(R Z5261 u106 106),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨Z2144,Z5653,Z2144,Z2144⟩,⟨Z2952,Z6210,Z2952,Z2952⟩⟩,⟨⟨(R (R (R Z511 u76 76) u78 78) u106 106),(R Z4281 u103 103),(R Z7547 u44 44),(R (R (R Z511 u76 76) u78 78) u106 106)⟩,⟨(R u93 Z1535 93),Z5372,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨Z2329,Z5738,Z2329,Z2329⟩,⟨Z3088,(R Z6482 u88 88),Z3088,Z3088⟩⟩,⟨⟨Z929,(R Z4527 u106 106),(R Z7779 u44 44),Z929⟩,⟨Z1787,Z5470,Z1787,Z1787⟩,⟨(R u49 Z2523 49),(R Z5836 u103 103),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3331,(R Z6640 u44 44),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3649,(R Z6994 u44 44),(R u1 Z41 1)⟩,⟨Z1203,Z5198,Z1203,Z1203⟩,⟨Z1968,Z5585,Z1968,Z1968⟩,⟨(R u120 Z2773 120),Z6084,(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨Z300,Z3850,(R Z7313 u44 44),Z300⟩,⟨Z1450,Z5284,Z1450,Z1450⟩,⟨(R Z2213 u44 44),Z5675,(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨(R Z2997 u106 106),Z6258,(R Z2997 u106 106),(R Z2997 u106 106)⟩⟩,⟨⟨(R Z559 u76 76),Z4331,(R Z7652 u88 88),(R Z559 u76 76)⟩,⟨(R u93 Z1591 93),(R Z5392 u103 103),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u45 Z2384 45),(R Z5767 u103 103),(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨(R u45 (R u29 Z3125 29) 45),(R Z6520 u28 28),(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨(R u83 (R Z985 u81 81) 83),(R Z4557 u103 103),(R u83 (R Z985 u81 81) 83),(R u83 (R Z985 u81 81) 83)⟩,⟨Z1828,(R Z5489 u106 106),Z1828,Z1828⟩,⟨(R u113 Z2555 113),Z5862,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3382,Z6690,Z3382,Z3382⟩⟩⟩,⟨⟨⟨Z88,Z3707,Z7087,Z88⟩,⟨(R Z1304 u81 81),Z5220,(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨Z1998,Z5606,Z1998,Z1998⟩,⟨(R Z2810 u56 56),Z6132,(R Z2810 u56 56),(R Z2810 u56 56)⟩⟩,⟨⟨(R u72 Z380 72),Z3880,(R (R Z7505 u44 44) u88 88),(R u72 Z380 72)⟩,⟨(R u29 (R Z1483 u13 13) 29),Z5304,(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨Z2238,Z5697,Z2238,Z2238⟩,⟨Z3023,Z6366,Z3023,Z3023⟩⟩,⟨⟨(R (R u14 (R Z694 u13 13) 14) u16 16),Z4380,(R Z7699 u28 28),(R (R u14 (R Z694 u13 13) 14) u16 16)⟩,⟨(R u128 (R u80 Z1651 80) 128),Z5430,(R u128 (R u80 Z1651 80) 128),(R u128 (R u80 Z1651 80) 128)⟩,⟨(R (R (R Z2458 u16 16) u44 44) u64 64),(R Z5791 u103 103),(R (R (R Z2458 u16 16) u44 44) u64 64),(R (R (R Z2458 u16 16) u44 44) u64 64)⟩,⟨(R Z3232 u64 64),Z6558,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z1030,Z4604,Z1030,Z1030⟩,⟨Z1854,Z5515,Z1854,Z1854⟩,⟨(R u113 Z2613 113),Z5968,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3465,(R Z6799 u44 44),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u83 (R u65 Z130 65) 83),Z3759,(R Z7154 u44 44),(R u83 (R u65 Z130 65) 83)⟩,⟨Z1348,Z5241,Z1348,Z1348⟩,⟨(R u72 Z2069 72),(R Z5630 u103 103),(R u72 Z2069 72),(R u72 Z2069 72)⟩,⟨(R u128 (R u120 Z2880 120) 128),Z6170,(R u128 (R u120 Z2880 120) 128),(R u128 (R u120 Z2880 120) 128)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4224 u103 103),Z7525,(R u65 Z440 65)⟩,⟨(R u93 Z1499 93),Z5331,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 (R Z2312 u13 13) 45),Z5719,(R u45 (R Z2312 u13 13) 45),(R u45 (R Z2312 u13 13) 45)⟩,⟨Z3048,(R (R Z6450 u28 28) u88 88),Z3048,Z3048⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4452,(R Z7741 u44 44),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1737,Z5451,Z1737,Z1737⟩,⟨(R u49 Z2498 49),Z5814,(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨(R u128 Z3303 128),(R Z6602 u44 44),(R u128 Z3303 128),(R u128 Z3303 128)⟩⟩,⟨⟨Z1105,(R Z4648 u103 103),Z1105,Z1105⟩,⟨(R u45 Z1873 45),(R Z5535 u106 106),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u120 Z2661 120),Z6008,(R u120 Z2661 120),(R u120 Z2661 120)⟩,⟨Z3546,Z6848,Z3546,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3618,(R Z6948 u28 28),(R u65 Z25 65)⟩,⟨Z1164,Z4700,Z1164,Z1164⟩,⟨Z1947,(R Z5565 u103 103),Z1947,Z1947⟩,⟨Z2751,(R Z6060 u28 28),Z2751,Z2751⟩⟩,⟨⟨(R u14 Z255 14),Z3816,(R Z7258 u44 44),(R u14 Z255 14)⟩,⟨(R u83 Z1391 83),Z5266,(R u83 Z1391 83),(R u83 Z1391 83)⟩,⟨(R Z2157 u44 44),Z5657,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨Z2962,Z6218,Z2962,Z2962⟩⟩,⟨⟨(R u12 Z518 12),Z4293,Z7553,(R u12 Z518 12)⟩,⟨(R u29 Z1555 29),Z5376,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u45 (R u14 Z2333 14) 45),Z5744,(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,⟨Z3092,(R Z6494 u28 28),Z3092,Z3092⟩⟩,⟨⟨(R Z933 u81 81),Z4532,(R Z7797 u44 44),(R Z933 u81 81)⟩,⟨Z1800,(R Z5474 u106 106),Z1800,Z1800⟩,⟨(R u49 Z2527 49),(R Z5841 u106 106),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3339,Z6656,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3675,(R Z7016 u44 44),(R u1 Z45 1)⟩,⟨(R (R Z1225 u8 8) u56 56),Z5203,(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨Z1972,Z5589,Z1972,Z1972⟩,⟨Z2778,Z6092,Z2778,Z2778⟩⟩,⟨⟨Z318,Z3860,(R (R Z7346 u28 28) u44 44),Z318⟩,⟨(R Z1460 u76 76),(R Z5289 u103 103),(R Z1460 u76 76),(R Z1460 u76 76)⟩,⟨Z2220,(R (R Z5680 u103 103) u106 106),Z2220,Z2220⟩,⟨Z3004,(R Z6268 u44 44),Z3004,Z3004⟩⟩,⟨⟨(R Z563 u76 76),(R Z4340 u103 103),(R (R Z7660 u44 44) u88 88),(R Z563 u76 76)⟩,⟨(R u93 Z1595 93),Z5410,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u45 Z2394 45),(R Z5772 u106 106),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6534,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z1001,(R Z4563 u106 106),Z1001,Z1001⟩,⟨Z1837,Z5497,Z1837,Z1837⟩,⟨Z2574,Z5872,Z2574,Z2574⟩,⟨Z3434,(R Z6724 u44 44),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3716,Z7091,(R u1 Z99 1)⟩,⟨(R Z1328 u28 28),Z5224,(R Z1328 u28 28),(R Z1328 u28 28)⟩,⟨Z2030,Z5615,Z2030,Z2030⟩,⟨(R u120 Z2820 120),Z6140,(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨(R u72 Z386 72),Z3884,(R Z7509 u88 88),(R u72 Z386 72)⟩,⟨(R u93 Z1487 93),Z5311,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2273,Z5705,Z2273,Z2273⟩,⟨Z3033,(R Z6374 u44 44),Z3033,Z3033⟩⟩,⟨⟨(R (R Z746 u13 13) u16 16),(R Z4396 u106 106),(R (R Z7712 u28 28) u44 44),(R (R Z746 u13 13) u16 16)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5435 u103 103),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u128 (R u80 Z2471 80) 128),(R Z5796 u106 106),(R u128 (R u80 Z2471 80) 128),(R u128 (R u80 Z2471 80) 128)⟩,⟨Z3263,Z6570,Z3263,Z3263⟩⟩,⟨⟨Z1042,Z4620,Z1042,Z1042⟩,⟨Z1859,Z5520,Z1859,Z1859⟩,⟨(R u113 (R u83 Z2617 83) 113),(R Z5984 u88 88),(R u113 (R u83 Z2617 83) 113),(R u113 (R u83 Z2617 83) 113)⟩,⟨Z3491,(R Z6821 u88 88),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u12 Z161 12),Z3763,Z7205,(R u12 Z161 12)⟩,⟨Z1352,Z5246,Z1352,Z1352⟩,⟨(R u72 Z2074 72),(R Z5635 u106 106),(R u72 Z2074 72),(R u72 Z2074 72)⟩,⟨(R u49 Z2895 49),(R Z6188 u88 88),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z455,Z4235,(R Z7532 u44 44),Z455⟩,⟨(R u29 (R u14 Z1503 14) 29),Z5342,(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨(R u109 Z2316 109),Z5724,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3052,(R Z6458 u88 88),Z3052,Z3052⟩⟩,⟨⟨Z904,Z4472,Z7745,Z904⟩,⟨Z1757,Z5455,Z1757,Z1757⟩,⟨(R u113 Z2506 113),(R (R Z5818 u103 103) u106 106),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨(R u128 (R u120 Z3308 120) 128),Z6610,(R u128 (R u120 Z3308 120) 128),(R u128 (R u120 Z3308 120) 128)⟩⟩,⟨⟨Z1114,(R Z4655 u106 106),Z1114,Z1114⟩,⟨(R u109 Z1905 109),Z5540,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u120 Z2671 120),Z6016,(R u120 Z2671 120),(R u120 Z2671 120)⟩,⟨Z3559,Z6852,Z3559,Z3559⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3633,(R Z6952 u44 44),(R u65 Z32 65)⟩,⟨(R Z1174 u19 19),Z4708,(R Z1174 u19 19),(R Z1174 u19 19)⟩,⟨Z1956,(R Z5571 u106 106),Z1956,Z1956⟩,⟨(R Z2756 u56 56),Z6068,(R Z2756 u56 56),(R Z2756 u56 56)⟩⟩,⟨⟨(R Z270 u8 8),Z3821,(R Z7272 u44 44),(R Z270 u8 8)⟩,⟨(R u83 Z1400 83),Z5274,(R u83 Z1400 83),(R u83 Z1400 83)⟩,⟨Z2189,Z5662,Z2189,Z2189⟩,⟨Z2979,Z6226,Z2979,Z2979⟩⟩,⟨⟨Z531,Z4312,(R (R Z7635 u28 28) u88 88),Z531⟩,⟨(R u29 Z1566 29),Z5381,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u45 Z2337 45),Z5751,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R u128 Z3096 128),(R Z6502 u28 28),(R u128 Z3096 128),(R u128 Z3096 128)⟩⟩,⟨⟨(R u83 Z969 83),Z4544,(R Z7801 u44 44),(R u83 Z969 83)⟩,⟨Z1815,Z5479,Z1815,Z1815⟩,⟨(R u49 Z2531 49),(R Z5846 u106 106),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3353,Z6664,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3689,(R Z7042 u28 28),(R u65 Z65 65)⟩,⟨(R u29 Z1255 29),Z5210,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1976,Z5597,Z1976,Z1976⟩,⟨Z2787,Z6106,Z2787,Z2787⟩⟩,⟨⟨(R Z325 u8 8),Z3868,(R Z7377 u44 44),(R Z325 u8 8)⟩,⟨(R Z1465 u76 76),(R Z5293 u106 106),(R Z1465 u76 76),(R Z1465 u76 76)⟩,⟨Z2224,(R Z5686 u103 103),Z2224,Z2224⟩,⟨Z3009,Z6278,Z3009,Z3009⟩⟩,⟨⟨(R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44),Z4352,(R (R Z7671 u44 44) u88 88),(R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44)⟩,⟨(R (R (R Z1629 u16 16) u28 28) u64 64),Z5421,(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R (R Z1629 u16 16) u28 28) u64 64)⟩,⟨(R u45 Z2398 45),Z5778,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨(R Z3181 u64 64),(R Z6542 u44 44),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R (R Z1011 u19 19) u28 28),Z4580,(R (R Z1011 u19 19) u28 28),(R (R Z1011 u19 19) u28 28)⟩,⟨Z1846,Z5502,Z1846,Z1846⟩,⟨(R u49 Z2578 49),Z5919,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3454,Z6755,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3724,(R (R Z7121 u28 28) u44 44),(R u65 Z116 65)⟩,⟨Z1337,Z5232,Z1337,Z1337⟩,⟨Z2041,Z5619,Z2041,Z2041⟩,⟨(R u120 Z2867 120),Z6150,(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨(R u80 (R u72 Z394 72) 80),(R Z3946 u106 106),(R Z7514 u28 28),(R u80 (R u72 Z394 72) 80)⟩,⟨(R u93 Z1491 93),Z5316,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R (R Z2291 u76 76) u106 106),(R Z5710 u106 106),(R (R Z2291 u76 76) u106 106),(R (R Z2291 u76 76) u106 106)⟩,⟨Z3038,Z6382,Z3038,Z3038⟩⟩,⟨⟨(R u80 Z757 80),Z4420,(R Z7720 u28 28),(R u80 Z757 80)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5441,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u128 (R u80 Z2480 80) 128),(R Z5801 u106 106),(R u128 (R u80 Z2480 80) 128),(R u128 (R u80 Z2480 80) 128)⟩,⟨(R u128 Z3294 128),Z6578,(R u128 Z3294 128),(R u128 Z3294 128)⟩⟩,⟨⟨(R u93 Z1076 93),(R Z4628 u103 103),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1864,(R Z5525 u106 106),Z1864,Z1864⟩,⟨(R Z2649 u56 56),Z5992,(R Z2649 u56 56),(R Z2649 u56 56)⟩,⟨Z3521,(R Z6830 u28 28),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u72 Z180 72),Z3769,(R (R Z7227 u28 28) u88 88),(R u72 Z180 72)⟩,⟨Z1356,(R Z5251 u106 106),Z1356,Z1356⟩,⟨(R u45 Z2084 45),Z5640,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u113 Z2921 113),Z6194,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u14 (R u12 Z471 12) 14),Z4248,Z7536,(R u14 (R u12 Z471 12) 14)⟩,⟨(R u29 Z1507 29),Z5351,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2320 109),(R Z5729 u103 103),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u128 Z3079 128),(R (R Z6466 u44 44) u88 88),(R u128 Z3079 128),(R u128 Z3079 128)⟩⟩,⟨⟨Z920,(R Z4487 u106 106),(R Z7751 u44 44),Z920⟩,⟨(R Z1762 u106 106),Z5459,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u113 Z2511 113),(R Z5823 u103 103),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3318,Z6620,Z3318,Z3318⟩⟩,⟨⟨Z1120,(R Z4664 u106 106),Z1120,Z1120⟩,⟨Z1924,(R Z5551 u103 103),Z1924,Z1924⟩,⟨Z2678,Z6024,Z2678,Z2678⟩,⟨Z3566,Z6859,Z3566,Z3566⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3591,Z6876,(R u1 Z8 1)⟩,⟨(R Z1143 u88 88),(R Z4672 u106 106),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1937,Z5557,Z1937,Z1937⟩,⟨(R u113 Z2714 113),Z6038,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3794,(R (R Z7241 u28 28) u44 44),(R u1 Z195 1)⟩,⟨Z1376,Z5257,Z1376,Z1376⟩,⟨(R u109 Z2122 109),Z5646,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2942,Z6204,Z2942,Z2942⟩⟩,⟨⟨(R (R (R Z507 u76 76) u78 78) u106 106),Z4273,Z7543,(R (R (R Z507 u76 76) u78 78) u106 106)⟩,⟨(R u93 Z1528 93),Z5363,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2325 109),(R Z5735 u106 106),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u128 Z3085 128),(R Z6476 u88 88),(R u128 Z3085 128),(R u128 Z3085 128)⟩⟩,⟨⟨Z926,Z4520,(R Z7776 u44 44),Z926⟩,⟨Z1783,(R Z5465 u103 103),Z1783,Z1783⟩,⟨(R u113 Z2518 113),(R Z5830 u103 103),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3326,(R Z6634 u44 44),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3644,(R Z6987 u28 28),(R u1 Z38 1)⟩,⟨(R u83 Z1193 83),Z4731,(R u83 Z1193 83),(R u83 Z1193 83)⟩,⟨Z1963,Z5579,Z1963,Z1963⟩,⟨Z2769,Z6078,Z2769,Z2769⟩⟩,⟨⟨(R u72 Z289 72),Z3842,Z7310,(R u72 Z289 72)⟩,⟨Z1443,Z5280,Z1443,Z1443⟩,⟨Z2209,(R Z5672 u103 103),Z2209,Z2209⟩,⟨Z2994,(R Z6252 u28 28),Z2994,Z2994⟩⟩,⟨⟨Z556,Z4321,(R Z7644 u88 88),Z556⟩,⟨(R u93 Z1581 93),Z5388,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R (R Z2381 u78 78) u106 106),Z5758,(R (R Z2381 u78 78) u106 106),(R (R Z2381 u78 78) u106 106)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z6514 u28 28),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u83 Z980 83),Z4552,Z7835,(R u83 Z980 83)⟩,⟨Z1822,(R Z5485 u103 103),Z1822,Z1822⟩,⟨(R u113 Z2552 113),Z5856,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3375,Z6680,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3701,(R Z7084 u28 28),(R u65 Z70 65)⟩,⟨(R u93 Z1292 93),Z5216,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z1993,Z5602,Z1993,Z1993⟩,⟨Z2807,(R Z6124 u88 88),Z2807,Z2807⟩⟩,⟨⟨Z340,Z3877,(R Z7502 u88 88),Z340⟩,⟨(R u29 Z1474 29),Z5300,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2235,Z5693,Z2235,Z2235⟩,⟨Z3018,(R Z6360 u28 28),Z3018,Z3018⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4369,(R Z7691 u28 28),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u80 Z1644 80),Z5426,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨Z2435,Z5788,Z2435,Z2435⟩,⟨Z3211,Z6552,Z3211,Z3211⟩⟩,⟨⟨(R u83 Z1024 83),(R Z4596 u106 106),(R u83 Z1024 83),(R u83 Z1024 83)⟩,⟨Z1851,Z5512,Z1851,Z1851⟩,⟨(R u113 Z2604 113),Z5962,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3462,(R Z6795 u28 28),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3739,(R Z7138 u44 44),(R u65 Z127 65)⟩,⟨Z1345,Z5238,Z1345,Z1345⟩,⟨(R (R Z2056 u8 8) u56 56),(R (R Z5625 u103 103) u106 106),(R (R Z2056 u8 8) u56 56),(R (R Z2056 u8 8) u56 56)⟩,⟨(R u128 (R u120 Z2874 120) 128),Z6160,(R u128 (R u120 Z2874 120) 128),(R u128 (R u120 Z2874 120) 128)⟩⟩,⟨⟨(R u1 Z420 1),Z4216,Z7522,(R u1 Z420 1)⟩,⟨(R u93 Z1496 93),Z5324,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2298 45),Z5716,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3045,Z6392,Z3045,Z3045⟩⟩,⟨⟨(R u80 (R u72 Z823 72) 80),(R Z4444 u106 106),Z7735,(R u80 (R u72 Z823 72) 80)⟩,⟨Z1734,(R Z5447 u106 106),Z1734,Z1734⟩,⟨(R u49 Z2494 49),Z5808,(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨(R u128 (R u120 Z3299 120) 128),Z6588,(R u128 (R u120 Z3299 120) 128),(R u128 (R u120 Z3299 120) 128)⟩⟩,⟨⟨(R Z1091 u81 81),(R Z4643 u103 103),(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨Z1869,Z5531,Z1869,Z1869⟩,⟨(R Z2654 u56 56),(R Z6002 u44 44),(R Z2654 u56 56),(R Z2654 u56 56)⟩,⟨Z3540,Z6840,Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3615,Z6918,(R u65 Z21 65)⟩,⟨(R Z1147 u88 88),Z4688,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1943,(R Z5561 u103 103),Z1943,Z1943⟩,⟨Z2734,(R Z6054 u88 88),Z2734,Z2734⟩⟩,⟨⟨(R u65 Z232 65),Z3810,(R Z7250 u44 44),(R u65 Z232 65)⟩,⟨(R (R Z1384 u19 19) u28 28),Z5262,(R (R Z1384 u19 19) u28 28),(R (R Z1384 u19 19) u28 28)⟩,⟨Z2145,Z5654,Z2145,Z2145⟩,⟨Z2957,Z6212,Z2957,Z2957⟩⟩,⟨⟨Z512,(R Z4284 u103 103),(R Z7548 u44 44),Z512⟩,⟨(R Z1552 u78 78),Z5373,(R Z1552 u78 78),(R Z1552 u78 78)⟩,⟨(R u45 Z2330 45),Z5740,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u128 Z3089 128),(R Z6484 u88 88),(R u128 Z3089 128),(R u128 Z3089 128)⟩⟩,⟨⟨(R Z930 u81 81),(R Z4528 u106 106),Z7782,(R Z930 u81 81)⟩,⟨Z1788,Z5471,Z1788,Z1788⟩,⟨(R u49 Z2524 49),(R Z5837 u103 103),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3333,(R Z6644 u44 44),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3651,(R Z7002 u44 44),(R u1 Z42 1)⟩,⟨Z1206,Z5199,Z1206,Z1206⟩,⟨Z1969,Z5586,Z1969,Z1969⟩,⟨(R u120 Z2774 120),Z6086,(R u120 Z2774 120),(R u120 Z2774 120)⟩⟩,⟨⟨Z314,Z3854,Z7314,Z314⟩,⟨Z1452,(R (R Z5285 u103 103) u106 106),Z1452,Z1452⟩,⟨(R Z2214 u44 44),Z5677,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R Z2998 u106 106),Z6260,(R Z2998 u106 106),(R Z2998 u106 106)⟩⟩,⟨⟨(R Z560 u76 76),Z4332,(R (R Z7653 u44 44) u88 88),(R Z560 u76 76)⟩,⟨(R u93 Z1592 93),(R Z5401 u106 106),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u45 Z2385 45),(R Z5768 u106 106),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z6524 u28 28),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u83 (R Z986 u81 81) 83),(R Z4559 u103 103),(R u83 (R Z986 u81 81) 83),(R u83 (R Z986 u81 81) 83)⟩,⟨Z1830,(R Z5493 u106 106),Z1830,Z1830⟩,⟨(R u113 Z2556 113),Z5866,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3384,Z6692,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3708,(R Z7088 u44 44),(R u1 Z89 1)⟩,⟨Z1307,Z5221,Z1307,Z1307⟩,⟨Z1999,Z5607,Z1999,Z1999⟩,⟨(R u120 Z2815 120),Z6134,(R u120 Z2815 120),(R u120 Z2815 120)⟩⟩,⟨⟨(R u80 (R u72 Z381 72) 80),Z3881,(R Z7506 u88 88),(R u80 (R u72 Z381 72) 80)⟩,⟨(R u93 Z1484 93),Z5305,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2239,Z5699,Z2239,Z2239⟩,⟨Z3028,Z6368,Z3028,Z3028⟩⟩,⟨⟨(R (R u14 (R Z695 u13 13) 14) u16 16),Z4388,(R (R Z7705 u28 28) u44 44),(R (R u14 (R Z695 u13 13) 14) u16 16)⟩,⟨Z1659,Z5431,Z1659,Z1659⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z5793 u103 103),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨(R Z3234 u64 64),Z6560,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z1031,Z4609,Z1031,Z1031⟩,⟨Z1855,Z5516,Z1855,Z1855⟩,⟨(R u113 (R u83 Z2614 83) 113),Z5974,(R u113 (R u83 Z2614 83) 113),(R u113 (R u83 Z2614 83) 113)⟩,⟨Z3467,(R (R Z6818 u28 28) u88 88),Z3467,Z3467⟩⟩⟩,⟨⟨⟨Z141,Z3760,Z7165,Z141⟩,⟨Z1349,Z5242,Z1349,Z1349⟩,⟨(R u72 Z2071 72),(R Z5631 u103 103),(R u72 Z2071 72),(R u72 Z2071 72)⟩,⟨(R u128 (R u120 Z2883 120) 128),Z6178,(R u128 (R u120 Z2883 120) 128),(R u128 (R u120 Z2883 120) 128)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4225 u106 106),Z7527,(R u65 Z441 65)⟩,⟨Z1500,Z5335,Z1500,Z1500⟩,⟨(R u109 Z2313 109),Z5720,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3049,(R (R Z6452 u28 28) u88 88),Z3049,Z3049⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4463,Z7742,(R u49 (R u1 Z850 1) 49)⟩,⟨Z1750,Z5452,Z1750,Z1750⟩,⟨(R u49 Z2499 49),Z5815,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨(R u128 (R u120 Z3304 120) 128),(R Z6604 u44 44),(R u128 (R u120 Z3304 120) 128),(R u128 (R u120 Z3304 120) 128)⟩⟩,⟨⟨Z1107,(R Z4649 u106 106),Z1107,Z1107⟩,⟨(R u45 Z1885 45),Z5536,(R u45 Z1885 45),(R u45 Z1885 45)⟩,⟨(R u120 Z2665 120),Z6010,(R u120 Z2665 120),(R u120 Z2665 120)⟩,⟨Z3547,(R Z6849 u44 44),Z3547,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3619,Z6949,(R u65 Z27 65)⟩,⟨(R Z1169 u19 19),Z4703,(R Z1169 u19 19),(R Z1169 u19 19)⟩,⟨Z1948,(R Z5567 u106 106),Z1948,Z1948⟩,⟨Z2752,Z6062,Z2752,Z2752⟩⟩,⟨⟨(R u14 Z256 14),Z3817,(R Z7265 u44 44),(R u14 Z256 14)⟩,⟨(R u83 Z1394 83),Z5267,(R u83 Z1394 83),(R u83 Z1394 83)⟩,⟨(R Z2158 u44 44),Z5658,(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨Z2965,Z6220,Z2965,Z2965⟩⟩,⟨⟨(R u12 Z519 12),Z4296,Z7555,(R u12 Z519 12)⟩,⟨(R u29 Z1556 29),Z5377,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u45 Z2334 45),Z5745,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3093,(R Z6496 u28 28),Z3093,Z3093⟩⟩,⟨⟨(R Z934 u81 81),Z4535,(R Z7798 u44 44),(R Z934 u81 81)⟩,⟨(R Z1812 u103 103),Z5475,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u49 Z2528 49),(R Z5842 u106 106),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3341,Z6658,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3677,(R Z7017 u44 44),(R u65 Z62 65)⟩,⟨(R (R Z1226 u8 8) u56 56),Z5207,(R (R Z1226 u8 8) u56 56),(R (R Z1226 u8 8) u56 56)⟩,⟨Z1973,Z5592,Z1973,Z1973⟩,⟨Z2779,Z6094,Z2779,Z2779⟩⟩,⟨⟨Z320,Z3861,(R Z7355 u44 44),Z320⟩,⟨(R Z1462 u76 76),(R Z5290 u103 103),(R Z1462 u76 76),(R Z1462 u76 76)⟩,⟨Z2221,(R Z5682 u103 103),Z2221,Z2221⟩,⟨Z3005,Z6270,Z3005,Z3005⟩⟩,⟨⟨Z564,(R Z4344 u106 106),(R Z7661 u88 88),Z564⟩,⟨Z1606,Z5411,Z1606,Z1606⟩,⟨(R u45 Z2395 45),(R Z5773 u106 106),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3158,Z6536,Z3158,Z3158⟩⟩,⟨⟨Z1002,(R Z4564 u106 106),Z1002,Z1002⟩,⟨(R Z1839 u44 44),Z5498,(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨Z2575,Z5875,Z2575,Z2575⟩,⟨Z3439,Z6740,Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3718,Z7092,(R u1 Z101 1)⟩,⟨(R Z1330 u28 28),(R Z5228 u106 106),(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨Z2031,Z5616,Z2031,Z2031⟩,⟨(R u120 Z2822 120),(R Z6142 u44 44),(R u120 Z2822 120),(R u120 Z2822 120)⟩⟩,⟨⟨(R u80 (R u72 Z388 72) 80),Z3885,(R Z7510 u88 88),(R u80 (R u72 Z388 72) 80)⟩,⟨(R u93 Z1488 93),Z5312,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨Z2276,Z5707,Z2276,Z2276⟩,⟨Z3034,(R Z6376 u44 44),Z3034,Z3034⟩⟩,⟨⟨(R (R Z747 u13 13) u16 16),Z4404,(R (R Z7714 u28 28) u44 44),(R (R Z747 u13 13) u16 16)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5436 u106 106),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u128 (R u80 Z2477 80) 128),(R Z5797 u106 106),(R u128 (R u80 Z2477 80) 128),(R u128 (R u80 Z2477 80) 128)⟩,⟨(R u128 Z3291 128),Z6572,(R u128 Z3291 128),(R u128 Z3291 128)⟩⟩,⟨⟨(R u29 Z1044 29),(R (R Z4623 u103 103) u106 106),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1860,Z5521,Z1860,Z1860⟩,⟨Z2628,(R Z5986 u28 28),Z2628,Z2628⟩,⟨Z3495,(R (R Z6822 u44 44) u88 88),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3764,Z7206,(R Z164 u8 8)⟩,⟨Z1353,Z5248,Z1353,Z1353⟩,⟨(R u120 (R u72 Z2075 72) 120),(R Z5636 u106 106),(R u120 (R u72 Z2075 72) 120),(R u120 (R u72 Z2075 72) 120)⟩,⟨(R u49 Z2901 49),(R Z6190 u28 28),(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩,⟨⟨Z459,Z4236,Z7533,Z459⟩,⟨(R u29 Z1504 29),(R Z5345 u106 106),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2317 109),(R (R Z5725 u103 103) u106 106),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3054,(R Z6460 u88 88),Z3054,Z3054⟩⟩,⟨⟨Z906,Z4476,Z7746,Z906⟩,⟨(R Z1759 u106 106),(R Z5456 u103 103),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u113 Z2507 113),(R (R Z5820 u103 103) u106 106),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨(R u128 (R u120 Z3310 120) 128),Z6612,(R u128 (R u120 Z3310 120) 128),(R u128 (R u120 Z3310 120) 128)⟩⟩,⟨⟨Z1116,(R Z4656 u106 106),Z1116,Z1116⟩,⟨(R u109 Z1906 109),Z5541,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u120 Z2672 120),Z6018,(R u120 Z2672 120),(R u120 Z2672 120)⟩,⟨Z3560,(R Z6856 u44 44),Z3560,Z3560⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u81 81),Z3635,Z6953,(R (R u65 Z34 65) u81 81)⟩,⟨(R u83 Z1186 83),Z4723,(R u83 Z1186 83),(R u83 Z1186 83)⟩,⟨Z1957,Z5574,Z1957,Z1957⟩,⟨(R Z2757 u56 56),Z6070,(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨(R u72 Z276 72),Z3823,(R Z7275 u44 44),(R u72 Z276 72)⟩,⟨(R u83 Z1406 83),Z5276,(R u83 Z1406 83),(R u83 Z1406 83)⟩,⟨Z2203,(R Z5664 u103 103),Z2203,Z2203⟩,⟨Z2985,Z6238,Z2985,Z2985⟩⟩,⟨⟨Z550,Z4313,(R (R (R Z7636 u28 28) u44 44) u88 88),Z550⟩,⟨(R u29 Z1567 29),(R Z5383 u106 106),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u45 (R u14 Z2338 14) 45),Z5752,(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,⟨(R u128 Z3097 128),(R Z6504 u28 28),(R u128 Z3097 128),(R u128 Z3097 128)⟩⟩,⟨⟨(R u83 Z970 83),Z4547,Z7810,(R u83 Z970 83)⟩,⟨(R Z1817 u103 103),Z5480,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u49 Z2532 49),(R Z5850 u106 106),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3357,Z6666,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3690,Z7045,(R u65 Z66 65)⟩,⟨Z1278,Z5211,Z1278,Z1278⟩,⟨Z1983,Z5598,Z1983,Z1983⟩,⟨Z2801,Z6108,Z2801,Z2801⟩⟩,⟨⟨(R u72 Z328 72),Z3873,(R Z7379 u44 44),(R u72 Z328 72)⟩,⟨(R u29 Z1468 29),(R Z5295 u106 106),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2225,(R Z5688 u106 106),Z2225,Z2225⟩,⟨Z3011,Z6280,Z3011,Z3011⟩⟩,⟨⟨(R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44),Z4359,(R Z7680 u88 88),(R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44)⟩,⟨(R (R Z1630 u16 16) u64 64),Z5422,(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R u109 Z2409 109),Z5780,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨(R Z3182 u64 64),(R Z6544 u44 44),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R u83 Z1017 83),Z4584,(R u83 Z1017 83),(R u83 Z1017 83)⟩,⟨Z1847,Z5506,Z1847,Z1847⟩,⟨(R u49 Z2586 49),Z5954,(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3455,Z6756,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u83 (R u65 Z117 65) 83),Z3733,Z7128,(R u83 (R u65 Z117 65) 83)⟩,⟨Z1341,Z5233,Z1341,Z1341⟩,⟨(R Z2051 u56 56),Z5620,(R Z2051 u56 56),(R Z2051 u56 56)⟩,⟨(R u128 (R u120 Z2868 120) 128),Z6152,(R u128 (R u120 Z2868 120) 128),(R u128 (R u120 Z2868 120) 128)⟩⟩,⟨⟨(R u80 (R u72 Z397 72) 80),Z4196,(R (R Z7515 u28 28) u44 44),(R u80 (R u72 Z397 72) 80)⟩,⟨(R u93 Z1492 93),Z5317,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R (R Z2292 u76 76) u106 106),Z5711,(R (R Z2292 u76 76) u106 106),(R (R Z2292 u76 76) u106 106)⟩,⟨Z3041,Z6384,Z3041,Z3041⟩⟩,⟨⟨(R u80 Z759 80),Z4425,(R Z7721 u28 28),(R u80 Z759 80)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5442,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u128 (R u80 Z2481 80) 128),Z5802,(R u128 (R u80 Z2481 80) 128),(R u128 (R u80 Z2481 80) 128)⟩,⟨(R u128 (R u120 Z3295 120) 128),Z6580,(R u128 (R u120 Z3295 120) 128),(R u128 (R u120 Z3295 120) 128)⟩⟩,⟨⟨(R u93 Z1077 93),(R Z4631 u103 103),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1865,Z5526,Z1865,Z1865⟩,⟨(R Z2650 u56 56),Z5994,(R Z2650 u56 56),(R Z2650 u56 56)⟩,⟨Z3524,(R Z6831 u28 28),Z3524,Z3524⟩⟩⟩,⟨⟨⟨Z183,Z3771,(R (R Z7231 u44 44) u88 88),Z183⟩,⟨Z1357,Z5252,Z1357,Z1357⟩,⟨(R u45 Z2090 45),Z5641,(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨(R u113 Z2927 113),Z6196,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u14 (R u12 Z472 12) 14),Z4251,(R Z7539 u44 44),(R u14 (R u12 Z472 12) 14)⟩,⟨(R u29 (R u14 Z1508 14) 29),Z5353,(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨(R u109 Z2321 109),(R Z5730 u103 103),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3081,(R (R Z6468 u44 44) u88 88),Z3081,Z3081⟩⟩,⟨⟨Z921,Z4507,Z7761,Z921⟩,⟨(R Z1763 u106 106),Z5461,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u113 Z2512 113),(R Z5825 u103 103),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3319,Z6622,Z3319,Z3319⟩⟩,⟨⟨Z1127,(R Z4667 u106 106),Z1127,Z1127⟩,⟨Z1930,(R Z5552 u106 106),Z1930,Z1930⟩,⟨(R u49 Z2682 49),Z6030,(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3572,(R Z6863 u44 44),Z3572,Z3572⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36024 ok36024)
