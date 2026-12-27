import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1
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
private def s38965 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3277079) (lf 1071984264730181654) (lf 57349)) (node (lf 53330676293657) (lf 900825489529700416) (lf 53330676293657) (lf 53330676293657)) (node (lf 4228309023) (lf 7896125293534955274286) (lf 4228309023) (lf 4228309023)) (node (lf 1663131) (lf 1130522267014070342) (lf 1663131) (lf 1663131))) (node (node (lf 40134926082057) (lf 3211591) (lf 140753326932000) (lf 40134926082057)) (node (lf 59926403915789) (lf 1134990677302902808) (lf 59926403915789) (lf 59926403915789)) (node (lf 48933166964805) (lf 1130485978969063432) (lf 48933166964805) (lf 48933166964805)) (node (lf 7852564549) (lf 738665108095631368) (lf 7852564549) (lf 7852564549))) (node (node (lf 5570207763) (lf 3539327) (lf 1071971071664193574) (lf 5570207763)) (node (lf 101716973740197) (lf 7084333437505344225310) (lf 101716973740197) (lf 101716973740197)) (node (lf 114912724082885) (lf 1130494775867523092) (lf 114912724082885) (lf 114912724082885)) (node (lf 1135037413930598604) (lf 6051171644292049518604) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 31337759301641) (lf 112155286634531) (lf 1153049061244076102) (lf 31337759301641)) (node (lf 31339638497305) (lf 1135012667535654952) (lf 31339638497305) (lf 31339638497305)) (node (lf 65426915254343) (lf 1130517866685792292) (lf 65426915254343) (lf 65426915254343)) (node (lf 1693418338862825528) (lf 6789077440436839301140) (lf 1693418338862825528) (lf 1693418338862825528)))) (node (node (node (lf 1335443) (lf 3195173) (lf 936839987327189024) (lf 1335443)) (node (lf 125906229436549) (lf 918844280247222339) (lf 125906229436549) (lf 125906229436549)) (node (lf 11806208975238779568160) (lf 7527172400960118521908) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 15101321375) (lf 138004682899536) (lf 15101321375) (lf 15101321375))) (node (node (lf 1006739467) (lf 3408215) (lf 7674674287159932289060) (lf 1006739467)) (node (lf 1433647) (lf 8264925054926368129048) (lf 1433647) (lf 1433647)) (node (lf 48933703852041) (lf 1130522262853320712) (lf 48933703852041) (lf 48933703852041)) (node (lf 7986798663) (lf 7674584199774221926408) (lf 7986798663) (lf 7986798663))) (node (node (lf 12147925139) (lf 900827138058944536) (lf 1071975470918729784) (lf 12147925139)) (node (lf 9002839869819446395028) (lf 7896026205547059920926) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 5436399631) (lf 140754333892628) (lf 5436399631) (lf 5436399631)) (node (lf 24696914000) (lf 1071964472849498124) (lf 24696914000) (lf 24696914000))) (node (node (lf 101715094462613) (lf 900827139401121836) (lf 1108016364176457808) (lf 101715094462613)) (node (lf 105565532897432) (lf 7084360466799689891884) (lf 105565532897432) (lf 105565532897432)) (node (lf 135804250415255) (lf 882796796832153638) (lf 135804250415255) (lf 135804250415255)) (node (lf 141304224653533) (lf 1071946881200062484) (lf 141304224653533) (lf 141304224653533)))) (node (node (node (lf 11074084997) (lf 3408175) (lf 891820483057057824) (lf 11074084997)) (node (lf 819750800901554310) (lf 1135019267223158860) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 680003) (lf 8265042165009354391606) (lf 680003) (lf 680003)) (node (lf 141302345441489) (lf 1130537662458789992) (lf 141302345441489) (lf 141302345441489))) (node (node (lf 13758472331) (lf 3490145) (lf 9002902910864219226148) (lf 13758472331)) (node (lf 16040452239) (lf 8265006119719660945432) (lf 16040452239) (lf 16040452239)) (node (lf 114912455598217) (lf 738675560435449868) (lf 114912455598217) (lf 114912455598217)) (node (lf 860201) (lf 8707691939896383438856) (lf 860201) (lf 860201))) (node (node (lf 84022336846697872777953286) (lf 107212987236382) (lf 7969885260326791331908) (lf 84022336846697872777953286)) (node (lf 135802102669491) (lf 9298122870339612098590) (lf 135802102669491) (lf 135802102669491)) (node (lf 123709085556937) (lf 90170355646496) (lf 123709085556937) (lf 123709085556937)) (node (lf 139104664461493) (lf 738668406630514702) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 1269899) (lf 918829992434565166) (lf 9076861061328427384936) (lf 1269899)) (node (lf 1564827) (lf 7527172396562072010796) (lf 1564827) (lf 1564827)) (node (lf 6510288969) (lf 140754334040102) (lf 6510288969) (lf 6510288969)) (node (lf 17248813248) (lf 9076734914359372414996) (lf 17248813248) (lf 17248813248)))) (node (node (node (lf 4764852231) (lf 3522875) (lf 1044949469739221024) (lf 4764852231)) (node (lf 10920940896786378440740) (lf 6715326495137909162008) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 15369543813) (lf 9298167925027583557696) (lf 15369543813) (lf 15369543813)) (node (lf 1990887) (lf 140754334679156) (lf 1990887) (lf 1990887))) (node (node (lf 10671480967) (lf 3449251) (lf 9003056033251550101540) (lf 10671480967)) (node (lf 16308936883) (lf 864777994169024542) (lf 16308936883) (lf 16308936883)) (node (lf 13758980235) (lf 738675560569667598) (lf 13758980235) (lf 13758980235)) (node (lf 1941613) (lf 7969930263337716285448) (lf 1941613) (lf 1941613))) (node (node (lf 118209782210711) (lf 1008893184392585246) (lf 9076843027138708570180) (lf 118209782210711)) (node (lf 9076653869361651826838) (lf 819754091852234792) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 16443482329) (lf 15973179424) (lf 16443482329) (lf 16443482329)) (node (lf 135805928259766) (lf 1071946880797409294) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 1288063580368977934) (lf 1008905279020490804) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 8389107765) (lf 9297969756748374245422) (lf 8389107765) (lf 8389107765)) (node (lf 761931) (lf 1130512371275055172) (lf 761931) (lf 761931)) (node (lf 3178761) (lf 1107967979624333334) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 1106053) (lf 3440925) (lf 1153051257046138902) (lf 1106053)) (node (lf 352291) (lf 918839882200670272) (lf 352291) (lf 352291)) (node (lf 516127) (lf 9298122879135705120814) (lf 516127) (lf 516127)) (node (lf 8389402717) (lf 1130533262130511942) (lf 8389402717) (lf 8389402717))) (node (node (lf 79791760605869319544422404) (lf 3342663) (lf 1108019656671526944) (lf 79791760605869319544422404)) (node (lf 11068532865973856010252) (lf 7084324427007554584600) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 57729796874311) (lf 1130493675550572552) (lf 57729796874311) (lf 57729796874311)) (node (lf 16443580645) (lf 891787497707929608) (lf 16443580645) (lf 16443580645))) (node (node (lf 12013707411) (lf 878288798956634136) (lf 1071984265803923494) (lf 12013707411)) (node (lf 134702322573477) (lf 8264925058224903012382) (lf 134702322573477) (lf 134702322573477)) (node (lf 121510062301381) (lf 1130512368053829652) (lf 121510062301381) (lf 121510062301381)) (node (lf 9298226494919463764140) (lf 891789696731185164) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 31338296188949) (lf 123151745089571) (lf 1153056757825585222) (lf 31338296188949)) (node (lf 4362543145) (lf 1135017065582231592) (lf 4362543145) (lf 4362543145)) (node (lf 65426781003799) (lf 1130531060825522212) (lf 65426781003799) (lf 65426781003799)) (node (lf 2072827) (lf 891794094777696276) (lf 2072827) (lf 2072827)))) (node (node (node (lf 872488965) (lf 3211559) (lf 1107976775717404704) (lf 872488965)) (node (lf 1026919682161262724) (lf 963880284506996808) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 12953575609) (lf 7896125296833490157620) (lf 12953575609) (lf 12953575609)) (node (lf 53332287299617) (lf 1044953871208480856) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 11476770955) (lf 3277145) (lf 1071957877390245924) (lf 11476770955)) (node (lf 1360121175480811558) (lf 7379508360984463310872) (lf 1360121175480811558) (lf 1360121175480811558)) (node (lf 114912455614661) (lf 1130533257969762312) (lf 114912455614661) (lf 114912455614661)) (node (lf 16577798375) (lf 1153011673687425032) (lf 16577798375) (lf 16577798375))) (node (node (lf 12147925125) (lf 963859940656201752) (lf 1071984267011883064) (lf 12147925125)) (node (lf 31339772796967) (lf 7527136360068471586846) (lf 31339772796967) (lf 31339772796967)) (node (lf 183623408467982) (lf 747682760361295894) (lf 183623408467982) (lf 183623408467982)) (node (lf 16577896691) (lf 1071971069919363084) (lf 16577896691) (lf 16577896691))) (node (node (lf 119309428007063) (lf 963864889196724268) (lf 9003056061838852423768) (lf 119309428007063)) (node (lf 499755) (lf 8264952087519248678956) (lf 499755) (lf 499755)) (node (lf 9076798002144061571270) (lf 936839992360697894) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 9445872513899808129212) (lf 8707691946493453205524) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 13221601413) (lf 3375413) (lf 1062957271447273504) (lf 13221601413)) (node (lf 8486322024707295297670) (lf 1008923977362178134) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1728707) (lf 8265105215404137693238) (lf 1728707) (lf 1728707)) (node (lf 1153045214564909264) (lf 130857722667116) (lf 1153045214564909264) (lf 1153045214564909264))) (node (node (lf 112711552835717) (lf 3195235) (lf 8707800041680603316260) (lf 112711552835717)) (node (lf 8781505959233624260750) (lf 8265042148516679974936) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 128107668971721) (lf 936833944040112140) (lf 128107668971721) (lf 128107668971721)) (node (lf 15638249700) (lf 7674728314962298044424) (lf 15638249700) (lf 15638249700))) (node (node (lf 100615582834835) (lf 810737553727979550) (lf 1153030369411907652) (lf 100615582834835)) (node (lf 101717107859607) (lf 819749693805658152) (lf 101717107859607) (lf 101717107859607)) (node (lf 123159329734856) (lf 138001057775648) (lf 123159329734856) (lf 123159329734856)) (node (lf 2023543) (lf 936826793187606542) (lf 2023543) (lf 2023543))) (node (node (lf 6241394701) (lf 1008901980485607470) (lf 9076897090125446414440) (lf 6241394701)) (node (lf 2056371) (lf 7896125292435443646508) (lf 2056371) (lf 2056371)) (node (lf 15101272279) (lf 1130522266074546232) (lf 15101272279) (lf 15101272279)) (node (lf 3195139) (lf 9076861015148939018260) (lf 3195139) (lf 3195139)))) (node (node (node (lf 9597689991) (lf 3440961) (lf 140751447654432) (lf 9597689991)) (node (lf 3154485291) (lf 7895918115857467949080) (lf 3154485291) (lf 3154485291)) (node (lf 6912925767) (lf 8265105225299742343240) (lf 6912925767) (lf 6912925767)) (node (lf 1925315) (lf 5534689829625983565832) (lf 1925315) (lf 1925315))) (node (node (lf 9597722761) (lf 3391869) (lf 1153051257985663012) (lf 9597722761)) (node (lf 1482805) (lf 1134993975837786142) (lf 1482805) (lf 1482805)) (node (lf 59928820162635) (lf 891797947900542990) (lf 59928820162635) (lf 59928820162635)) (node (lf 68726792478765) (lf 8560262102494514708488) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 7896026205551489900690) (lf 1135014319085289502) (lf 7969930297422576746566) (lf 7896026205551489900690)) (node (lf 31339772813353) (lf 1008905279020367912) (lf 31339772813353) (lf 31339772813353)) (node (lf 16443449493) (lf 135250333057056) (lf 16443449493) (lf 16443449493)) (node (lf 1112522164304265398) (lf 1071947980309053454) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 999903581552459926) (lf 864791194952532022) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 12953559221) (lf 7896026214343152943150) (lf 12953559221) (lf 12953559221)) (node (lf 1810643) (lf 1130522266879852612) (lf 1810643) (lf 1810643)) (node (lf 3293449) (lf 7969732112650693017622) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 1597573) (lf 3359007) (lf 891802890870751264) (lf 1597573)) (node (lf 1400995) (lf 963875879145463872) (lf 1400995) (lf 1400995)) (node (lf 12819292335) (lf 7527091336166825705524) (lf 12819292335) (lf 12819292335)) (node (lf 1024093) (lf 1130538759688732742) (lf 1024093) (lf 1024093))) (node (node (lf 13490004103) (lf 3457357) (lf 7305658340891777351716) (lf 13490004103)) (node (lf 12684992677) (lf 8264916047727113371672) (lf 12684992677) (lf 12684992677)) (node (lf 57729259986953) (lf 1130504670667014152) (lf 57729259986953) (lf 57729259986953)) (node (lf 15906676933) (lf 130851010773000) (lf 15906676933) (lf 15906676933))) (node (node (lf 1220629) (lf 878296495538143256) (lf 1153051258119880742) (lf 1220629)) (node (lf 101716973625493) (lf 7379508364282998194206) (lf 101716973625493) (lf 101716973625493)) (node (lf 130305886822541) (lf 1044920335634071572) (lf 130305886822541) (lf 130305886822541)) (node (lf 131407344877742) (lf 130851279208460) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 48932092846101) (lf 138549404860456) (lf 1153040265822011472) (lf 48932092846101)) (node (lf 106115288719541) (lf 1008923970718318632) (lf 106115288719541) (lf 106115288719541)) (node (lf 12618104419557713788950) (lf 1098968479434702884) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 1711436585663037532) (lf 1062930883167911956) (lf 1711436585663037532) (lf 1711436585663037532)))) (node (node (node (lf 1409392645) (lf 3375401) (lf 936849882931986464) (lf 1409392645)) (node (lf 25841275035655) (lf 1135017065582231619) (lf 25841275035655) (lf 25841275035655)) (node (lf 141300197728441) (lf 9298167918430513791028) (lf 141300197728441) (lf 141300197728441)) (node (lf 1585320401323032608) (lf 138004682965080) (lf 1585320401323032608) (lf 1585320401323032608))) (node (node (lf 7453250302387237781643) (lf 3473755) (lf 7969876235535350530084) (lf 7453250302387237781643)) (node (lf 11745452199) (lf 7084369463003828371480) (lf 11745452199) (lf 11745452199)) (node (lf 119311039013063) (lf 1130537656016338952) (lf 119311039013063) (lf 119311039013063)) (node (lf 16040911047) (lf 7969741112153366380552) (lf 16040911047) (lf 16040911047))) (node (node (lf 47830836387863) (lf 1008895936929988632) (lf 1071986466035171384) (lf 47830836387863)) (node (lf 30239992635415) (lf 7527172388865490616350) (lf 30239992635415) (lf 30239992635415)) (node (lf 663629) (lf 1130522263792844822) (lf 663629) (lf 663629)) (node (lf 2007157) (lf 1071984264059093004) (lf 2007157) (lf 2007157))) (node (node (lf 119309428007049) (lf 1008900880973979692) (lf 9076861052532334362712) (lf 119309428007049)) (node (lf 1414164371881738282) (lf 7896026213243641315372) (lf 1414164371881738282) (lf 1414164371881738282)) (node (lf 9076798002144061472918) (lf 1044926383417786406) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 25636552766) (lf 7969876226739257507860) (lf 25636552766) (lf 25636552766)))) (node (node (node (lf 7231862348606289805445) (lf 3408183) (lf 936857579513495584) (lf 7231862348606289805445)) (node (lf 31338833174537) (lf 1135030259721961507) (lf 31338833174537) (lf 31338833174537)) (node (lf 11953940559313576148996) (lf 7896107289032050409536) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 843811) (lf 1108015261108060268) (lf 843811) (lf 843811))) (node (node (lf 2080497675) (lf 3408241) (lf 1153035864822644772) (lf 2080497675)) (node (lf 1581229) (lf 9298077831044803428376) (lf 1581229) (lf 1581229)) (node (lf 8560262142083443769540) (lf 1044920335097200652) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 15638233288) (lf 1071964472581062664) (lf 15638233288) (lf 15638233288))) (node (node (lf 118208171548823) (lf 878307491057238046) (lf 1071971073677459524) (lf 118208171548823)) (node (lf 135801968418983) (lf 963864884028997672) (lf 135801968418983) (lf 135801968418983)) (node (lf 1728659) (lf 138001997414432) (lf 1728659) (lf 1728659)) (node (lf 974903) (lf 140747018076174) (lf 974903) (lf 974903))) (node (node (lf 1279055281669701644) (lf 878301994975412276) (lf 140753462198380) (lf 1279055281669701644)) (node (lf 9224227824150015983770) (lf 9298122878036193493036) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 123709622509721) (lf 1130533261190987832) (lf 123709622509721) (lf 123709622509721)) (node (lf 3326211) (lf 1153055654958497812) (lf 3326211) (lf 3326211)))) (node (node (node (lf 10134610055) (lf 3547567) (lf 1108004263508508704) (lf 10134610055)) (node (lf 11745468587) (lf 783709901133512728) (lf 11745468587) (lf 11745468587)) (node (lf 118210990497927) (lf 9298122895628379537484) (lf 118210990497927) (lf 118210990497927)) (node (lf 8929278100447367282850) (lf 8559955857719852957704) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 1712271) (lf 3506557) (lf 7969822193439333613606) (lf 1712271)) (node (lf 31339638464533) (lf 7084324430306089467934) (lf 31339638464533) (lf 31339638464533)) (node (lf 51132727140365) (lf 1062934733740933134) (lf 51132727140365) (lf 51132727140365)) (node (lf 7315497005) (lf 8707908112678497615880) (lf 7315497005) (lf 7315497005))) (node (node (lf 1253401) (lf 95668450738216) (lf 1153035867104346182) (lf 1253401)) (node (lf 35737953558553) (lf 918834384642424872) (lf 35737953558553) (lf 35737953558553)) (node (lf 990910679371776148) (lf 747687708499165220) (lf 990910679371776148) (lf 990910679371776148)) (node (lf 7986815065) (lf 1071975468100157454) (lf 7986815065) (lf 7986815065))) (node (node (lf 4362346527) (lf 963870386754863158) (lf 4362346527) (lf 4362346527)) (node (lf 16980091061) (lf 7527136368864564609070) (lf 16980091061) (lf 16980091061)) (node (lf 1827027) (lf 1130533261996294212) (lf 1827027) (lf 1827027)) (node (lf 3244301) (lf 1071957876450721814) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 1597575) (lf 3490079) (lf 1107975676205760544) (lf 1597575)) (node (lf 88255274378863047984037892) (lf 1008913531800387648) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1581121) (lf 7527136372163099492404) (lf 1581121) (lf 1581121)) (node (lf 1810637) (lf 1044949473161969744) (lf 1810637) (lf 1810637))) (node (node (lf 110511187370117) (lf 3457359) (lf 8707610890496253411364) (lf 110511187370117)) (node (lf 15906349229) (lf 7084333434206809341976) (lf 15906349229) (lf 15906349229)) (node (lf 57730333745221) (lf 1130512367248523272) (lf 57730333745221) (lf 57730333745221)) (node (lf 15369543845) (lf 6125057697579801018376) (lf 15369543845) (lf 15369543845))) (node (node (lf 3556941829) (lf 864774695835664408) (lf 8707800052675719594040) (lf 3556941829)) (node (lf 134702322458773) (lf 9297969747952281223198) (lf 134702322458773) (lf 134702322458773)) (node (lf 8707854109071898132620) (lf 130852286791700) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7315726417) (lf 7674584201973245181964) (lf 7315726417) (lf 7315726417))) (node (node (lf 48932092846089) (lf 864785690750451747) (lf 1153049061915164752) (lf 48932092846089)) (node (lf 864792845495992472) (lf 7527055302971760164908) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 122610110881991) (lf 140748495478820) (lf 122610110881991) (lf 122610110881991)) (node (lf 14020088509751603462204) (lf 6789140490831622602772) (lf 14020088509751603462204) (lf 14020088509751603462204)))) (node (node (node (lf 4630683653) (lf 3440941) (lf 130854232195104) (lf 4630683653)) (node (lf 88859811120682653817520134) (lf 963882483530252364) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1597507) (lf 8265006136212335362102) (lf 1597507) (lf 1597507)) (node (lf 141302345490641) (lf 1062977065811017832) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 3020005381) (lf 3375457) (lf 7969885242734605287460) (lf 3020005381)) (node (lf 11745419407) (lf 8264961083723387158552) (lf 11745419407) (lf 11745419407)) (node (lf 119310502125705) (lf 140754333794312) (lf 119310502125705) (lf 119310502125705)) (node (lf 15503777959) (lf 1153012773199069192) (lf 15503777959) (lf 15503777959))) (node (node (lf 47832446984211) (lf 1134990677303123992) (lf 140753461772344) (lf 47832446984211)) (node (lf 93696104730989123407855654) (lf 7896125284738862252062) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 53331750395977) (lf 130852286808086) (lf 53331750395977) (lf 53331750395977)) (node (lf 16980549875) (lf 140753461411852) (lf 16980549875) (lf 16980549875))) (node (node (lf 972878684850667656) (lf 1135014320024813612) (lf 9076897081329353392216) (lf 972878684850667656)) (node (lf 1548443) (lf 7527136367765052981292) (lf 1548443) (lf 1548443)) (node (lf 6510288983) (lf 138004682555430) (lf 6510288983) (lf 6510288983)) (node (lf 17249042656) (lf 8560181044298291658772) (lf 17249042656) (lf 17249042656)))) (node (node (node (lf 2617319431) (lf 3359035) (lf 130855171833888) (lf 2617319431)) (node (lf 57728185999397) (lf 711652306692849688) (lf 57728185999397) (lf 57728185999397)) (node (lf 15369576645) (lf 8265060184905422045248) (lf 15369576645) (lf 15369576645)) (node (lf 1990885) (lf 138005220016246) (lf 1990885) (lf 1990885))) (node (node (lf 3154370575) (lf 3277173) (lf 9076770951952484466724) (lf 3154370575)) (node (lf 3557187603) (lf 774706000279437342) (lf 3557187603) (lf 3557187603)) (node (lf 8560262142083443769480) (lf 138004682342412) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 15906726059) (lf 8560181037701221892104) (lf 15906726059) (lf 15906726059))) (node (node (lf 100615985488019) (lf 963859941058854942) (lf 1071975471724036164) (lf 100615985488019)) (node (lf 7010591510958326464662) (lf 900815587817930792) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 14564352149) (lf 127553751547936) (lf 14564352149) (lf 14564352149)) (node (lf 7986667575) (lf 7305649321597894688782) (lf 7986667575) (lf 7986667575))) (node (node (lf 1302559) (lf 918841538447507508) (lf 1153056760912593012) (lf 1302559)) (node (lf 532541) (lf 7379508373079091216430) (lf 532541) (lf 532541)) (node (lf 14564270233) (lf 1107986673805738040) (lf 14564270233) (lf 14564270233)) (node (lf 3482023) (lf 936831191234117654) (lf 3482023) (lf 3482023)))) (node (node (node (lf 13355901063) (lf 3260741) (lf 1108013059601661984) (lf 13355901063)) (node (lf 15772016811) (lf 900803493189976088) (lf 15772016811) (lf 15772016811)) (node (lf 8486466154191170060422) (lf 698136016694919176) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7047258181) (lf 6789077433839769534472) (lf 7047258181) (lf 7047258181))) (node (node (lf 114358739894408) (lf 3408255) (lf 9076626837863919976486) (lf 114358739894408)) (node (lf 93089501971846011145191444) (lf 8264916051025648255006) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 100344237589254090412032012) (lf 698140415546802196) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 130307900154029) (lf 9076861008551869251592) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 48929945346069) (lf 107215269134376) (lf 1153040265150922822) (lf 48929945346069)) (node (lf 3825655833) (lf 900825483422728232) (lf 3825655833) (lf 3825655833)) (node (lf 1098999269854576788) (lf 882795697320525860) (lf 1098999269854576788) (lf 1098999269854576788)) (node (lf 7852597305) (lf 1153051256509267982) (lf 7852597305) (lf 7852597305))) (node (node (lf 53330676293663) (lf 1008913531129298998) (lf 53330676293663) (lf 53330676293663)) (node (lf 4362592303) (lf 7527172397661583638574) (lf 4362592303) (lf 4362592303)) (node (lf 1728715) (lf 140750642962500) (lf 1728715) (lf 1728715)) (node (lf 3195157) (lf 1071965573032230934) (lf 3195157) (lf 3195157)))))) (node (node (node (node (node (lf 155653) (lf 3424537) (lf 9076843001849941131286) (lf 155653)) (node (lf 10625756967207516225560) (lf 900825483422752832) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 516151) (lf 8265060175009817395246) (lf 516151) (lf 516151)) (node (lf 9224371956932425629850) (lf 1044943975603830854) (lf 9224371956932425629850) (lf 9224371956932425629850))) (node (node (lf 9740061028098481635332) (lf 3227975) (lf 134156391448608) (lf 9740061028098481635332)) (node (lf 11068316684945203691532) (lf 6420241640352802766872) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 57729259987013) (lf 85221278220296) (lf 57729259987013) (lf 57729259987013)) (node (lf 7852564517) (lf 747672307484590088) (lf 7852564517) (lf 7852564517))) (node (node (lf 3422740499) (lf 112163272884259) (lf 8560262118987189125158) (lf 3422740499)) (node (lf 101716973740181) (lf 7379481342685233922078) (lf 101716973740181) (lf 101716973740181)) (node (lf 130306155323595) (lf 1130504671472320532) (lf 130306155323595) (lf 130306155323595)) (node (lf 1135037413930598572) (lf 8559955859918876213260) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 48929945346057) (lf 112161125400616) (lf 9076861042636729712710) (lf 48929945346057)) (node (lf 3825639465) (lf 918844280247222312) (lf 3825639465) (lf 3825639465)) (node (lf 48934106488855) (lf 972867689868099620) (lf 48934106488855) (lf 48934106488855)) (node (lf 1693418338862694456) (lf 7969669061156398088212) (lf 1693418338862694456) (lf 1693418338862694456)))) (node (node (node (lf 1597587) (lf 3309861) (lf 972868784883023904) (lf 1597587)) (node (lf 810742502000967812) (lf 918844288233209928) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 1441187619047702560) (lf 7896107282434980642868) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 14967038111) (lf 1130537660848177232) (lf 14967038111) (lf 14967038111))) (node (node (lf 5033271307) (lf 3424599) (lf 7969822192339821985828) (lf 5033271307)) (node (lf 25841409253391) (lf 9297942723055982067736) (lf 25841409253391) (lf 25841409253391)) (node (lf 57729796874249) (lf 1044920334828765192) (lf 57729796874249) (lf 57729796874249)) (node (lf 7986798631) (lf 7969732104954111623176) (lf 7986798631) (lf 7986798631))) (node (node (lf 99516071190661) (lf 918823944382414872) (lf 9002983986652628320312) (lf 99516071190661)) (node (lf 9002857884217955877012) (lf 8264961087021922041886) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 183623811153990) (lf 85222217744406) (lf 183623811153990) (lf 183623811153990)) (node (lf 202317388120144) (lf 8560181039900245147660) (lf 202317388120144) (lf 202317388120144))) (node (node (lf 119307280507029) (lf 918828887084204067) (lf 140753461968976) (lf 119307280507029)) (node (lf 105565532881048) (lf 7379508371979579588652) (lf 105565532881048) (lf 105565532881048)) (node (lf 135804116164759) (lf 1130511269750145062) (lf 135804116164759) (lf 135804116164759)) (node (lf 9445872513900345131228) (lf 6789149498030877360148) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 13221568645) (lf 3457327) (lf 936856480001851424) (lf 13221568645)) (node (lf 1035927981531652258) (lf 1135019264605519939) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 1614019) (lf 9298059833138968330294) (lf 1614019) (lf 1614019)) (node (lf 1013431976714764496) (lf 1130538761970434152) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 11610988677) (lf 3514795) (lf 9076689887159191650340) (lf 11610988677)) (node (lf 96218744414351) (lf 9298023787849274884120) (lf 96218744414351) (lf 96218744414351)) (node (lf 128107668906181) (lf 1130504670935449612) (lf 128107668906181) (lf 128107668906181)) (node (lf 7047028777) (lf 1071957875511197704) (lf 7047028777) (lf 7047028777))) (node (node (lf 84023517438318590189256710) (lf 774708756708950046) (lf 8560181070686570725444) (lf 84023517438318590189256710)) (node (lf 105015777091751) (lf 9298167906335885885470) (lf 105015777091751) (lf 105015777091751)) (node (lf 14027432137) (lf 91269867290656) (lf 14027432137) (lf 14027432137)) (node (lf 16980549813) (lf 747675606019473422) (lf 16980549813) (lf 16980549813))) (node (node (lf 2214764557) (lf 963865983540813870) (lf 1153051262549065832) (lf 2214764557)) (node (lf 2056383) (lf 7896107278036934131756) (lf 2056383) (lf 2056383)) (node (lf 6510288921) (lf 1130511270958104632) (lf 6510288921) (lf 6510288921)) (node (lf 141304157438144) (lf 8560262109091584475156) (lf 141304157438144) (lf 141304157438144)))) (node (node (node (lf 2617434119) (lf 3350935) (lf 1062963868517138464) (lf 2617434119)) (node (lf 10920940896786378440712) (lf 7084261376612771282968) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 8412634141899923931268) (lf 7896125307828606435400) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1892547) (lf 140754334695542) (lf 1892547) (lf 1892547))) (node (node (lf 11745222791) (lf 3187075) (lf 9076843009546522525732) (lf 11745222791)) (node (lf 12282388627) (lf 900806791724859422) (lf 12282388627) (lf 12282388627)) (node (lf 15772246155) (lf 747682759824424974) (lf 15772246155) (lf 15772246155)) (node (lf 8389501035) (lf 8560226073697495678984) (lf 8389501035) (lf 8389501035))) (node (node (lf 118209782145159) (lf 1008913529518686238) (lf 1153049061109858372) (lf 118209782145159)) (node (lf 9076653868811560468630) (lf 864790088797028392) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14832836757) (lf 16846274592) (lf 14832836757) (lf 14832836757)) (node (lf 135805928128694) (lf 9002749776382260445198) (lf 135805928128694) (lf 135805928128694))) (node (node (lf 105014031999119) (lf 1008913530995081268) (lf 105014031999119) (lf 105014031999119)) (node (lf 499757) (lf 7084369475098456277038) (lf 499757) (lf 499757)) (node (lf 680011) (lf 936856485035114564) (lf 680011) (lf 680011)) (node (lf 3211529) (lf 140747554947094) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 1138821) (lf 3473693) (lf 140753461493782) (lf 1138821)) (node (lf 417827) (lf 918841539252813888) (lf 417827) (lf 417827)) (node (lf 12953575607) (lf 9298167915131978907694) (lf 12953575607) (lf 12953575607)) (node (lf 794717) (lf 130855172530246) (lf 794717) (lf 794717))) (node (node (lf 9740205152083657170950) (lf 3375433) (lf 140753863868448) (lf 9740205152083657170950)) (node (lf 11611234469) (lf 7379472332187444281368) (lf 11611234469) (lf 11611234469)) (node (lf 44535120453641) (lf 747682759421771784) (lf 44535120453641) (lf 44535120453641)) (node (lf 15638241477) (lf 972852292208558088) (lf 15638241477) (lf 15638241477))) (node (node (lf 12013723795) (lf 89620398538776) (lf 1153049059096592422) (lf 12013723795)) (node (lf 103916265447589) (lf 9297942726354516951070) (lf 103916265447589) (lf 103916265447589)) (node (lf 130306155323589) (lf 936833944576983060) (lf 130306155323589) (lf 130306155323589)) (node (lf 1135037413527748780) (lf 936825693675978764) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 48930482233365) (lf 123156241842216) (lf 8560262142076933308496) (lf 48930482233365)) (node (lf 4362543129) (lf 963882476215304232) (lf 4362543129) (lf 4362543129)) (node (lf 65426780905495) (lf 1062939682415673380) (lf 65426780905495) (lf 65426780905495)) (node (lf 2056435) (lf 936830091722489876) (lf 2056435) (lf 2056435)))) (node (node (node (lf 1409359877) (lf 3260711) (lf 140748628738080) (lf 1409359877)) (node (lf 8412526040113556504708) (lf 1008916274136809507) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 141300197744825) (lf 8265060178308352278580) (lf 141300197744825) (lf 141300197744825)) (node (lf 1585320401323098192) (lf 1130531064315183192) (lf 1585320401323098192) (lf 1585320401323098192))) (node (node (lf 13624254603) (lf 3359067) (lf 1153022670682914852) (lf 13624254603)) (node (lf 1360112928808026126) (lf 7527082313574408159256) (lf 1360112928808026126) (lf 1360112928808026126)) (node (lf 119310502125765) (lf 130852286693384) (lf 119310502125765) (lf 119310502125765)) (node (lf 15638257863) (lf 6789149491433807593480) (lf 15638257863) (lf 15638257863))) (node (node (lf 810731505810817156) (lf 963853888912908312) (lf 9003056044246666379320) (lf 810731505810817156)) (node (lf 31339772698647) (lf 7896071241543333707806) (lf 31339772698647) (lf 31339772698647)) (node (lf 1712209) (lf 1130494776001740822) (lf 1712209) (lf 1712209)) (node (lf 16443662547) (lf 1153035863212032012) (lf 16443662547) (lf 16443662547))) (node (node (lf 101715094446217) (lf 963864884029186092) (lf 9076843038133824847960) (lf 101715094446217)) (node (lf 516147) (lf 9297969755648862617644) (lf 516147) (lf 516147)) (node (lf 8191327264458147414166) (lf 1130517866820010022) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 9335178535360133824700) (lf 1153022669609173012) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 11074183301) (lf 3391797) (lf 130855037599776) (lf 11074183301)) (node (lf 31338833174565) (lf 1135024764781297750) (lf 31338833174565) (lf 31338833174565)) (node (lf 1613893) (lf 9298122883533751631926) (lf 1613893) (lf 1613893)) (node (lf 1153045214430691536) (lf 138004683128940) (lf 1153045214430691536) (lf 1153045214430691536))) (node (node (lf 918828891447050372) (lf 3309923) (lf 1071971071529975844) (lf 918828891447050372)) (node (lf 12953444525) (lf 9298059816646293913624) (lf 12953444525) (lf 12953444525)) (node (lf 119311039013001) (lf 1130517865075179532) (lf 119311039013001) (lf 119311039013001)) (node (lf 128108541542600) (lf 7969876220142187741192) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 118207768879251) (lf 878300893987373086) (lf 7969930296323065118788) (lf 118207768879251)) (node (lf 135802102669479) (lf 864785690750451752) (lf 135802102669479) (lf 135802102669479)) (node (lf 1728595) (lf 107762541953056) (lf 1728595) (lf 1728595)) (node (lf 974963) (lf 1044913185855111182) (lf 974963) (lf 974963))) (node (node (lf 6241624097) (lf 1008913530592428078) (lf 1153055660595642472) (lf 6241624097)) (node (lf 1400987) (lf 8265060173910305767468) (lf 1400987) (lf 1400987)) (node (lf 14564384969) (lf 1044936279022436408) (lf 14564384969) (lf 14564384969)) (node (lf 3219847) (lf 1153051256911921172) (lf 3219847) (lf 3219847)))) (node (node (node (lf 10134560903) (lf 3473729) (lf 1044953867785797664) (lf 10134560903)) (node (lf 3020251147) (lf 8264852997332330070040) (lf 3020251147) (lf 3020251147)) (node (lf 5839052807) (lf 9298122893429356281928) (lf 5839052807) (lf 5839052807)) (node (lf 1925283) (lf 666607513789169672) (lf 1925283) (lf 1925283))) (node (node (lf 1171597) (lf 3416479) (lf 1108016361223667748) (lf 1171597)) (node (lf 31339638579237) (lf 6420241643651337650206) (lf 31339638579237) (lf 31339638579237)) (node (lf 44535388921869) (lf 1130517865209397262) (lf 44535388921869) (lf 44535388921869)) (node (lf 7315693613) (lf 8707836055084459556872) (lf 7315693613) (lf 7315693613))) (node (node (lf 7896026202252887867526) (lf 94560953106467) (lf 8560226107782356140102) (lf 7896026202252887867526)) (node (lf 31339772813337) (lf 1135006070465789992) (lf 31339772813337) (lf 31339772813337)) (node (lf 16443482309) (lf 138005219033120) (lf 16443482309) (lf 16443482309)) (node (lf 7986913385) (lf 8560117990604973473806) (lf 7986913385) (lf 7986913385))) (node (node (lf 999903581552459918) (lf 864791188510081078) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 12953559213) (lf 8264961095818015064110) (lf 12953559213) (lf 12953559213)) (node (lf 1810635) (lf 1044942876092203076) (lf 1810635) (lf 1810635)) (node (lf 3326217) (lf 8560027923010472411158) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 1138823) (lf 3408159) (lf 936838887815544864) (lf 1138823)) (node (lf 1466531) (lf 963877535526600768) (lf 1466531) (lf 1466531)) (node (lf 12819292319) (lf 7896026217641687826484) (lf 12819292319) (lf 12819292319)) (node (lf 1843421) (lf 140750777180230) (lf 1843421) (lf 1843421))) (node (node (lf 110511187370119) (lf 3490125) (lf 7674593222366639472676) (lf 110511187370119)) (node (lf 11611185293) (lf 9297933715856727310360) (lf 11611185293) (lf 11611185293)) (node (lf 48933703852101) (lf 882790748243132424) (lf 48933703852101) (lf 48933703852101)) (node (lf 15906676901) (lf 1098953083653980168) (lf 15906676901) (lf 15906676901))) (node (node (lf 1677893651) (lf 783709901133471768) (lf 1108016361357885478) (lf 1677893651)) (node (lf 134702591025317) (lf 7527082316872943042590) (lf 134702591025317) (lf 134702591025317)) (node (lf 8707854109071898132676) (lf 1130531059751780372) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16040935598) (lf 1107962482066194444) (lf 16040935598) (lf 16040935598))) (node (node (lf 31338296188937) (lf 138551552344104) (lf 8707908152260916215888) (lf 31338296188937)) (node (lf 101717107974297) (lf 1135030259721961512) (lf 101717107974297) (lf 101717107974297)) (node (lf 12618104419557713690646) (lf 1130537657895387172) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 1711436585663037500) (lf 130851816079380) (lf 1711436585663037500) (lf 1711436585663037500)))) (node (node (node (lf 2483134469) (lf 3457321) (lf 972878680487821344) (lf 2483134469)) (node (lf 56628003282983) (lf 1135017070347386952) (lf 56628003282983) (lf 56628003282983)) (node (lf 17248559293) (lf 7379562420672666271798) (lf 17248559293) (lf 17248559293)) (node (lf 1585320401054597152) (lf 1130537661385048152) (lf 1585320401054597152) (lf 1585320401054597152))) (node (node (lf 1155085) (lf 3490139) (lf 8560172045895129923620) (lf 1155085)) (node (lf 11745452175) (lf 7379517368183718068248) (lf 11745452175) (lf 11745452175)) (node (lf 128107132035271) (lf 1107970729612066824) (lf 128107132035271) (lf 128107132035271)) (node (lf 16040911015) (lf 8560036922513145774088) (lf 16040911015) (lf 16040911015))) (node (node (lf 47830433718279) (lf 1008889885857701912) (lf 9076861034940148318264) (lf 47830433718279)) (node (lf 34638307581975) (lf 7896107270340352737310) (lf 34638307581975) (lf 34638307581975)) (node (lf 6510223433) (lf 1044920335768289302) (lf 6510223433) (lf 6510223433)) (node (lf 8389566579) (lf 1153049057351761932) (lf 8389566579) (lf 8389566579))) (node (node (lf 828746454143238280) (lf 1008913530458210348) (lf 1153051261475323992) (lf 828746454143238280)) (node (lf 1564861) (lf 8264961094718503436332) (lf 1564861) (lf 1564861)) (node (lf 9076798001593970114710) (lf 1130531060959739942) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3129406) (lf 8560172037099036901396) (lf 3129406) (lf 3129406)))) (node (node (node (lf 1105927) (lf 3424567) (lf 972886377069330464) (lf 1105927)) (node (lf 57728185999399) (lf 1135030262339436640) (lf 57728185999399) (lf 57728185999399)) (node (lf 13758963909) (lf 8265042170506912530496) (lf 13758963909) (lf 13758963909)) (node (lf 106994141370981130044981282) (lf 140754334613612) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 3154239499) (lf 3457393) (lf 8560262117887677497380) (lf 3154239499)) (node (lf 12886327468) (lf 8265105198911463276568) (lf 12886327468) (lf 12886327468)) (node (lf 7969930299079227113608) (lf 1130531059214909452) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1925227) (lf 1153029265873731592) (lf 1925227) (lf 1925227))) (node (node (lf 100615582834823) (lf 900806791725080606) (lf 1153035866970128452) (lf 100615582834823)) (node (lf 105015642742935) (lf 1008900880973791272) (lf 105015642742935) (lf 105015642742935)) (node (lf 14430134419) (lf 114359611818016) (lf 14430134419) (lf 14430134419)) (node (lf 7986798679) (lf 6125057700878335901710) (lf 7986798679) (lf 7986798679))) (node (node (lf 1279072875734892564) (lf 864790095440904244) (lf 9076897092324469669996) (lf 1279072875734892564)) (node (lf 1548349) (lf 9298167914032467279916) (lf 1548349) (lf 1548349)) (node (lf 119311441666201) (lf 130854233006136) (lf 119311441666201) (lf 119311441666201)) (node (lf 3350935) (lf 1153056754470141972) (lf 3350935) (lf 3350935)))) (node (node (node (lf 11208351879) (lf 3178821) (lf 140751984590880) (lf 11208351879)) (node (lf 11611234443) (lf 810731499300388888) (lf 11611234443) (lf 11611234443)) (node (lf 1035945575462789314) (lf 9298167931624653324364) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 1876069) (lf 8707529810309797806088) (lf 1876069) (lf 1876069))) (node (node (lf 1155209) (lf 3539325) (lf 8560118003799113007142) (lf 1155209)) (node (lf 64325255864357) (lf 7379472335485979164702) (lf 64325255864357) (lf 64325255864357)) (node (lf 59928820162573) (lf 130852286742542) (lf 59928820162573) (lf 59928820162573)) (node (lf 68726792233005) (lf 1071984263790657544) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 18143619768341) (lf 107214061027368) (lf 8560262136579375169606) (lf 18143619768341)) (node (lf 4362543159) (lf 963870381587218472) (lf 4362543159) (lf 4362543159)) (node (lf 1098999269854691476) (lf 1130494776941264932) (lf 1098999269854691476) (lf 1098999269854691476)) (node (lf 7986815033) (lf 1071984264193310734) (lf 7986815033) (lf 7986815033))) (node (node (lf 6509830175) (lf 963870381587324982) (lf 6509830175) (lf 6509830175)) (node (lf 16980091053) (lf 7896071250339426730030) (lf 16980091053) (lf 16980091053)) (node (lf 1827019) (lf 138004682801220) (lf 1827019) (lf 1827019)) (node (lf 3162383) (lf 1153022669743390742) (lf 3162383) (lf 3162383))))) (node (node (node (node (lf 1204363) (lf 3522847) (lf 140748494503968) (lf 1204363)) (node (lf 88255274414891845003001860) (lf 1135012670153392192) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 35738356228129) (lf 7896071253637961613364) (lf 35738356228129) (lf 35738356228129)) (node (lf 2072797) (lf 1130531063778312272) (lf 2072797) (lf 2072797))) (node (node (lf 13490135177) (lf 3490127) (lf 1071947981785448484) (lf 13490135177)) (node (lf 15906218125) (lf 7379481339386699038744) (lf 15906218125) (lf 15906218125)) (node (lf 48933166948361) (lf 936833943771676680) (lf 48933166948361) (lf 48933166948361)) (node (lf 1892455) (lf 6789140484234552836104) (lf 1892455) (lf 1892455))) (node (node (lf 10182836929063844724740) (lf 878307490654584856) (lf 1071971072872153144) (lf 10182836929063844724740)) (node (lf 6936804533563976614036) (lf 7084369466302363254814) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 8707854107422429315212) (lf 138004682407956) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 202317388120144) (lf 8560027917512914272268) (lf 202317388120144) (lf 202317388120144))) (node (node (lf 84628054252200188107210772) (lf 864785697394393132) (lf 9003074071839315427408) (lf 84628054252200188107210772)) (node (lf 105565532897460) (lf 7895990184446622285868) (lf 105565532897460) (lf 105565532897460)) (node (lf 135804653084887) (lf 140754334023716) (lf 135804653084887) (lf 135804653084887)) (node (lf 141304224719085) (lf 7305649324896429572116) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 4630814725) (lf 3457325) (lf 1098979471933243424) (lf 4630814725)) (node (lf 88859811120685952352403462) (lf 1008918477656555596) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 565315) (lf 9298023804341949300790) (lf 565315) (lf 565315)) (node (lf 123709890961617) (lf 1130533264412213352) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 5167751181) (lf 3408225) (lf 8560181053094384680996) (lf 5167751181)) (node (lf 16040452263) (lf 7379562404179991855128) (lf 16040452263) (lf 16040452263)) (node (lf 128106595147913) (lf 1130484879725854732) (lf 128106595147913) (lf 128106595147913)) (node (lf 9076870068535266164902) (lf 7674674271766769500168) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 30238650327047) (lf 1135014318682636312) (lf 9076897063737167347768) (lf 30238650327047)) (node (lf 93696104730989123407855638) (lf 8265060166213724373022) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 5436448841) (lf 138004682424342) (lf 5436448841) (lf 5436448841)) (node (lf 139104664576181) (lf 6051198666989325418510) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 972878684850651272) (lf 864786796906020910) (lf 1153055659521900632) (lf 972878684850651272)) (node (lf 2056381) (lf 7896071249239915102252) (lf 2056381) (lf 2056381)) (node (lf 53332287348761) (lf 1098969578946330662) (lf 53332287348761) (lf 53332287348761)) (node (lf 17249042624) (lf 1071965572898013204) (lf 17249042624) (lf 17249042624)))) (node (node (node (lf 4764803079) (lf 3391803) (lf 1107994367903711264) (lf 4764803079)) (node (lf 57727112224777) (lf 6346391613663047041048) (lf 57727112224777) (lf 57727112224777)) (node (lf 13490495621) (lf 9298077853035035983936) (lf 13490495621) (lf 13490495621)) (node (lf 1876163) (lf 17181925614) (lf 1876163) (lf 1876163))) (node (node (lf 9961448981879698046982) (lf 3252619) (lf 1153040262869221412) (lf 9961448981879698046982)) (node (lf 7717953587) (lf 783713199668396062) (lf 7717953587) (lf 7717953587)) (node (lf 8560262142083443753096) (lf 1130537656284774412) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16040943787) (lf 1071965572092706824) (lf 16040943787) (lf 16040943787))) (node (node (lf 118208171532435) (lf 963857187447791646) (lf 9076770969544670511172) (lf 118208171532435)) (node (lf 9076653869361651925158) (lf 963865983540641832) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 16443400389) (lf 138004279394336) (lf 16443400389) (lf 16443400389)) (node (lf 135805995245751) (lf 7674584203072756809742) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 18144022421519) (lf 963869282075574307) (lf 18144022421519) (lf 18144022421519)) (node (lf 8389140541) (lf 7527082325669036064814) (lf 8389140541) (lf 8389140541)) (node (lf 123709622395033) (lf 1130538758749208632) (lf 123709622395033) (lf 123709622395033)) (node (lf 3514795) (lf 972859988789952534) (lf 3514795) (lf 3514795)))) (node (node (node (lf 13356032135) (lf 3293509) (lf 140753058463776) (lf 13356032135)) (node (lf 8633859947400709554314) (lf 918817891967893528) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1035945575395639430) (lf 698139315229851656) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7047258149) (lf 7969669054559328321544) (lf 7047258149) (lf 7047258149))) (node (node (lf 1204243) (lf 3441023) (lf 1153022670817132582) (lf 1204243)) (node (lf 93091568025198314593337380) (lf 9297933719155262193694) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 100344827885064449117683724) (lf 85222083526676) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 139104127590605) (lf 1153051256106614792) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 18143619768329) (lf 109962102112296) (lf 8707908146763358076998) (lf 18143619768329)) (node (lf 35737953542185) (lf 918839882200645672) (lf 35737953542185) (lf 35737953542185)) (node (lf 1761367) (lf 891802896575283236) (lf 1761367) (lf 1761367)) (node (lf 7852466233) (lf 1108016359747272718) (lf 7852466233) (lf 7852466233))) (node (node (lf 4362346521) (lf 1135007172595253302) (lf 4362346521) (lf 4362346521)) (node (lf 4362592287) (lf 7896107279136445759534) (lf 4362592287) (lf 4362592287)) (node (lf 2056403) (lf 140754334285892) (lf 2056403) (lf 2056403)) (node (lf 3277077) (lf 1071971070590451734) (lf 3277077) (lf 3277077)))))) (node (node (node (node (node (lf 155659) (lf 3375389) (lf 1153049058022850582) (lf 155659)) (node (lf 303139) (lf 900827140743299136) (lf 303139) (lf 303139)) (node (lf 4228243487) (lf 9298077843139431333934) (lf 4228243487) (lf 4228243487)) (node (lf 1810525) (lf 1130531063107223622) (lf 1810525) (lf 1810525))) (node (node (lf 9740205143286557491204) (lf 3260743) (lf 135255903092768) (lf 9740205143286557491204)) (node (lf 11068532865973856059428) (lf 6641602569237720039448) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 40136939708425) (lf 137997836353544) (lf 40136939708425) (lf 40136939708425)) (node (lf 6778560549) (lf 828737101985218568) (lf 6778560549) (lf 6778560549))) (node (node (lf 5570224147) (lf 734173610880778264) (lf 9076770953051996094502) (lf 5570224147)) (node (lf 134702591025331) (lf 7527055295275178770462) (lf 134702591025331) (lf 134702591025331)) (node (lf 130305886871749) (lf 882790749048438804) (lf 130305886871749) (lf 130305886871749)) (node (lf 1067481769849749676) (lf 828739301008474124) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 48932092846103) (lf 112163272884264) (lf 1108016363505369158) (lf 48932092846103)) (node (lf 3825639449) (lf 963880277192015912) (lf 3825639449) (lf 3825639449)) (node (lf 65426915254295) (lf 1130522264732368932) (lf 65426915254295) (lf 65426915254295)) (node (lf 1693418338057388088) (lf 1153003977911222292) (lf 1693418338057388088) (lf 1693418338057388088)))) (node (node (node (lf 7158066364012550996100) (lf 3326245) (lf 1044926379994693664) (lf 7158066364012550996100)) (node (lf 1026919682631049378) (lf 963880277192015907) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 1441187619047669792) (lf 8265042163909842763828) (lf 1441187619047669792) (lf 1441187619047669792)) (node (lf 1843297) (lf 1130538760359821392) (lf 1843297) (lf 1843297))) (node (node (lf 2885804043) (lf 3473751) (lf 8560118002699601379364) (lf 2885804043)) (node (lf 34637770711055) (lf 6715425574329711493144) (lf 34637770711055) (lf 34637770711055)) (node (lf 57730333745161) (lf 1130531058946473992) (lf 57730333745161) (lf 57730333745161)) (node (lf 6912794663) (lf 8560027915313891016712) (lf 6912794663) (lf 6912794663))) (node (node (lf 10268876933) (lf 918817891968114712) (lf 9076770962947600744504) (lf 10268876933)) (node (lf 9002857885867424645268) (lf 9297978755151535980574) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1504246260973486094) (lf 137998775877654) (lf 1504246260973486094) (lf 1504246260973486094)) (node (lf 7986913395) (lf 7969930265536739541004) (lf 7986913395) (lf 7986913395))) (node (node (lf 101715094462601) (lf 918828892922937388) (lf 8707908156658962727000) (lf 101715094462601)) (node (lf 516157) (lf 7527082324569524437036) (lf 516157) (lf 516157)) (node (lf 122609976533143) (lf 891803996086911014) (lf 122609976533143) (lf 122609976533143)) (node (lf 9445872513900345131196) (lf 7969822183543728963604) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 10000375941) (lf 3506479) (lf 972885277557686304) (lf 10000375941)) (node (lf 1035923583015338118) (lf 1135019269370642508) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1630403) (lf 7896125297933001785398) (lf 1630403) (lf 1630403)) (node (lf 1153045214564942040) (lf 140753058881640) (lf 1153045214564942040) (lf 1153045214564942040))) (node (node (lf 13758472325) (lf 3539297) (lf 7969930278730879074340) (lf 13758472325)) (node (lf 105015105872015) (lf 7527172385566955733016) (lf 105015105872015) (lf 105015105872015)) (node (lf 119310502109321) (lf 882790748511567884) (lf 119310502109321) (lf 119310502109321)) (node (lf 7047028777) (lf 1153022668803866632) (lf 7047028777) (lf 7047028777))) (node (node (lf 84023517546404981246148614) (lf 783715955963707422) (lf 1071965576119238724) (lf 84023517546404981246148614)) (node (lf 105015777091735) (lf 783720896249823272) (lf 105015777091735) (lf 105015777091735)) (node (lf 15101206733) (lf 137999849668640) (lf 15101206733) (lf 15101206733)) (node (lf 16443547829) (lf 828740400520101902) (lf 16443547829) (lf 16443547829))) (node (node (lf 6241394709) (lf 963877534318641198) (lf 1108016365787070568) (lf 6241394709)) (node (lf 1466539) (lf 8265042159511796252716) (lf 1466539) (lf 1466539)) (node (lf 5973286937) (lf 1130512370469748792) (lf 5973286937) (lf 5973286937)) (node (lf 3162371) (lf 1071984264595963924) (lf 3162371) (lf 3162371)))) (node (node (node (lf 4764917767) (lf 3375425) (lf 130855843004448) (lf 4764917767)) (node (lf 10920940896786378424328) (lf 7379409281792660979736) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 1630279) (lf 8265060189303468556360) (lf 1630279) (lf 1630279)) (node (lf 1892515) (lf 8559919828922833928200) (lf 1892515) (lf 1892515))) (node (node (lf 11745353871) (lf 3219847) (lf 1153049058962374692) (lf 11745353871)) (node (lf 16308953267) (lf 918821190502776862) (lf 16308953267) (lf 16308953267)) (node (lf 1053954476615417994) (lf 882790748645785614) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 7315742797) (lf 1071971069650927624) (lf 7315742797) (lf 7315742797))) (node (node (lf 6715326495144419672198) (lf 1134996726899245086) (lf 9076861041537218084932) (lf 6715326495144419672198)) (node (lf 1515577) (lf 900818886352863272) (lf 1515577) (lf 1515577)) (node (lf 16443449541) (lf 134150821412896) (lf 16443449541) (lf 16443449541)) (node (lf 1112522164304265398) (lf 9076536752677232869390) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 855771350710796430) (lf 1135014320561684532) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 8389107757) (lf 7379517380278345973806) (lf 8389107757) (lf 8389107757)) (node (lf 190221686292554) (lf 1130517868833275972) (lf 190221686292554) (lf 190221686292554)) (node (lf 3227913) (lf 7305649325995941199894) (lf 3227913) (lf 3227913))))) (node (node (node (node (lf 1204357) (lf 3490077) (lf 747687700647411744) (lf 1204357)) (node (lf 1351843) (lf 963875879145439267) (lf 1351843) (lf 1351843)) (node (lf 12953575599) (lf 7084369478396991160372) (lf 12953575599) (lf 12953575599)) (node (lf 8389369933) (lf 138004682817606) (lf 8389369933) (lf 8389369933))) (node (node (lf 9740205152083657170948) (lf 3375437) (lf 140753998102560) (lf 9740205152083657170948)) (node (lf 11611234445) (lf 7527046284777389129752) (lf 11611234445) (lf 11611234445)) (node (lf 57730333745223) (lf 1130494775062216712) (lf 57730333745223) (lf 57730333745223)) (node (lf 15638241445) (lf 1044909887320227848) (lf 15638241445) (lf 15638241445))) (node (node (lf 14161207443) (lf 107212584583192) (lf 1071986464827211814) (lf 14161207443)) (node (lf 103916265447573) (lf 6715425577628246376478) (lf 103916265447573) (lf 103916265447573)) (node (lf 114912724033677) (lf 1130517865612050452) (lf 114912724033677) (lf 114912724033677)) (node (lf 16040935654) (lf 1044912086343483404) (lf 16040935654) (lf 16040935654))) (node (node (lf 31337759285257) (lf 123151745310760) (lf 8707836094666878156880) (lf 31337759285257)) (node (lf 3825541145) (lf 1008918473160097832) (lf 3825541145) (lf 3825541145)) (node (lf 12618104419557713788998) (lf 1130533259848810532) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 2056427) (lf 972858889278324756) (lf 2056427) (lf 2056427)))) (node (node (node (lf 2483101701) (lf 3309863) (lf 882806686598234144) (lf 2483101701)) (node (lf 1368103) (lf 1008916274136809539) (lf 1368103) (lf 1368103)) (node (lf 17248559295) (lf 8265105214304626065460) (lf 17248559295) (lf 17248559295)) (node (lf 12986944727638820388896) (lf 1062968269717995608) (lf 12986944727638820388896) (lf 12986944727638820388896))) (node (node (lf 11476787339) (lf 3391835) (lf 7305793448880598712356) (lf 11476787339)) (node (lf 1360121175480811534) (lf 7896017195049270280216) (lf 1360121175480811534) (lf 1360121175480811534)) (node (lf 128106595147973) (lf 138004682309640) (lf 128106595147973) (lf 128106595147973)) (node (lf 15638257831) (lf 7305658325498614562824) (lf 15638257831) (lf 15638257831))) (node (node (lf 1237015) (lf 963877532842246168) (lf 9076843020541638803512) (lf 1237015)) (node (lf 65424767508519) (lf 8265006123018195828766) (lf 65424767508519) (lf 65424767508519)) (node (lf 5436448841) (lf 1130504671606538262) (lf 5436448841) (lf 5436448841)) (node (lf 16577880275) (lf 8560262104693537964044) (lf 16577880275) (lf 16577880275))) (node (node (lf 119307280490633) (lf 963877534184423468) (lf 1153049062452035672) (lf 119307280490633)) (node (lf 516139) (lf 7084369473998944649260) (lf 516139) (lf 516139)) (node (lf 9076798002144061571222) (lf 972868789379727398) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3129462) (lf 7305793440084505690132) (lf 3129462) (lf 3129462)))) (node (node (node (lf 13221666949) (lf 3424565) (lf 1107993268392067104) (lf 13221666949)) (node (lf 22542605918217) (lf 1135024762163740739) (lf 22542605918217) (lf 22542605918217)) (node (lf 11953832472922519257092) (lf 9298167919530025418806) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 843877) (lf 1099008061853302892) (lf 843877) (lf 843877))) (node (node (lf 1171471) (lf 3285391) (lf 9002947946860493013028) (lf 1171471)) (node (lf 1433773) (lf 7896125281440327368728) (lf 1433773) (lf 1433773)) (node (lf 128107132035209) (lf 972862741059141644) (lf 128107132035209) (lf 128107132035209)) (node (lf 128108541542600) (lf 8560172030501967134728) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 87421443301511) (lf 864780749256523806) (lf 8560226106682844512324) (lf 87421443301511)) (node (lf 135802102669463) (lf 900814488306286632) (lf 135802102669463) (lf 135802102669463)) (node (lf 1761491) (lf 138001863180320) (lf 1761491) (lf 1761491)) (node (lf 7986896951) (lf 130851413426190) (lf 7986896951) (lf 7986896951))) (node (node (lf 4093812749) (lf 1135002774548742190) (lf 1153056760107286632) (lf 4093812749)) (node (lf 2056363) (lf 9298077842039919706156) (lf 2056363) (lf 2056363)) (node (lf 14564384921) (lf 1130531062167699512) (lf 14564384921) (lf 14564384921)) (node (lf 3260675) (lf 1108016360149925908) (lf 3260675) (lf 3260675)))) (node (node (node (lf 11208302727) (lf 3506497) (lf 130856379940896) (lf 11208302727)) (node (lf 3154468875) (lf 9297870665461944008728) (lf 3154468875) (lf 3154468875)) (node (lf 98531217821732469624815622) (lf 9298167929425630068808) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1990851) (lf 6789068426640514777096) (lf 1990851) (lf 1990851))) (node (node (lf 1171593) (lf 3441021) (lf 140753461608484) (lf 1171593)) (node (lf 29140480991253) (lf 6641602572536254922782) (lf 29140480991253) (lf 29140480991253)) (node (lf 59928820162629) (lf 1044920335231418382) (lf 59928820162629) (lf 59928820162629)) (node (lf 8389501005) (lf 1071975467697504264) (lf 8389501005) (lf 8389501005))) (node (node (lf 7896026205551489900678) (lf 94568939094056) (lf 8707800060372300988486) (lf 7896026205551489900678)) (node (lf 3825655861) (lf 864791188308672552) (lf 3825655861) (lf 3825655861)) (node (lf 16443285653) (lf 17181138976) (lf 16443285653) (lf 16443285653)) (node (lf 7986913369) (lf 1071964472983715854) (lf 7986913369) (lf 7986913369))) (node (node (lf 8191210140077751713934) (lf 900819985864613942) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 16980123837) (lf 9297978763947629002798) (lf 16980123837) (lf 16980123837)) (node (lf 2056413) (lf 1130531062973005892) (lf 2056413) (lf 2056413)) (node (lf 3178765) (lf 7969741119849947774998) (lf 3178765) (lf 3178765))))) (node (node (node (node (lf 1204359) (lf 3440927) (lf 1044925280483049504) (lf 1204359)) (node (lf 1351717) (lf 1008911880586788928) (lf 1351717) (lf 1351717)) (node (lf 12819226783) (lf 8264961099116549947444) (lf 12819226783) (lf 12819226783)) (node (lf 15101305037) (lf 140754334302278) (lf 15101305037) (lf 15101305037))) (node (node (lf 10268778629) (lf 3359055) (lf 7969741127546529169444) (lf 10268778629)) (node (lf 15906218149) (lf 6641611576436974796824) (lf 15906218149) (lf 15906218149)) (node (lf 57729796874309) (lf 1130511267736879112) (lf 57729796874309) (lf 57729796874309)) (node (lf 16443547845) (lf 1107960283042938888) (lf 16443547845) (lf 16443547845))) (node (node (lf 3556941843) (lf 819738699561877528) (lf 140753461624870) (lf 3556941843)) (node (lf 134702591025301) (lf 7896017198347805163550) (lf 134702591025301) (lf 134702591025301)) (node (lf 8117504253868195217548) (lf 1062934734143586324) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16040902830) (lf 140746883858444) (lf 16040902830) (lf 16040902830))) (node (node (lf 48930482233353) (lf 878300894926897196) (lf 1071984268622495824) (lf 48930482233353)) (node (lf 106115288719513) (lf 7084333445201925619756) (lf 106115288719513) (lf 106115288719513)) (node (lf 12618104419007622332438) (lf 1107975678689460260) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 1711436585662906428) (lf 1107966880112705556) (lf 1711436585662906428) (lf 1711436585662906428)))) (node (node (node (lf 4630618117) (lf 3375405) (lf 1044936275599491104) (lf 4630618117)) (node (lf 88858040197222780681601030) (lf 963882481382768716) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 17248559289) (lf 7527136373262611120182) (lf 17248559289) (lf 17248559289)) (node (lf 123710025179345) (lf 1130538760896692312) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 3020005387) (lf 3539291) (lf 9076680879959936892964) (lf 3020005387)) (node (lf 16040452267) (lf 7527091320773662916632) (lf 16040452267) (lf 16040452267)) (node (lf 114912455614601) (lf 1130538755527983112) (lf 114912455614601) (lf 114912455614601)) (node (lf 16577781959) (lf 8707610875103090622472) (lf 16577781959) (lf 16577781959))) (node (node (lf 47832447000599) (lf 1008913529116033048) (lf 1153051259327840312) (lf 47832447000599)) (node (lf 65424633159703) (lf 8265042151815214858270) (lf 65424633159703) (lf 65424633159703)) (node (lf 663625) (lf 1130531059885998102) (lf 663625) (lf 663625)) (node (lf 8389566517) (lf 9076861010750892507148) (lf 8389566517) (lf 8389566517))) (node (node (lf 972861642219094152) (lf 1135001675037114412) (lf 1108016364713328728) (lf 972861642219094152)) (node (lf 1548467) (lf 9297978762848117375020) (lf 1548467) (lf 1548467)) (node (lf 1777753) (lf 1062940781927301158) (lf 1777753) (lf 1777753)) (node (lf 25636552766) (lf 1071964473386369044) (lf 25636552766) (lf 25636552766)))) (node (node (node (lf 1006706695) (lf 3506487) (lf 1044943972181000224) (lf 1006706695)) (node (lf 57727112241161) (lf 1135030259721961539) (lf 57727112241161) (lf 57727112241161)) (node (lf 125907840344261) (lf 9298059838636526469184) (lf 125907840344261) (lf 125907840344261)) (node (lf 1892581) (lf 138005085798516) (lf 1892581) (lf 1892581))) (node (node (lf 2080497671) (lf 3482023) (lf 1071975469576552484) (lf 2080497671)) (node (lf 1466419) (lf 9298122867041077215256) (lf 1466419) (lf 1466419)) (node (lf 8560226109437932765320) (lf 1062934733606715404) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16040960235) (lf 7674737322161552801800) (lf 16040960235) (lf 16040960235))) (node (node (lf 118207768879239) (lf 900827138461597726) (lf 8560262135479863541828) (lf 118207768879239)) (node (lf 135802505322663) (lf 1135001672419213352) (lf 135802505322663) (lf 135802505322663)) (node (lf 14564352197) (lf 138002668584992) (lf 14564352197) (lf 14564352197)) (node (lf 7986667575) (lf 6789140487533087719438) (lf 7986667575) (lf 7986667575))) (node (node (lf 1279072875734892556) (lf 900818886352986164) (lf 1153056760375722092) (lf 1279072875734892556)) (node (lf 4362575925) (lf 6715425586424339398702) (lf 4362575925) (lf 4362575925)) (node (lf 15101272265) (lf 138004682702904) (lf 15101272265) (lf 15101272265)) (node (lf 3416479) (lf 828744798566613014) (lf 3416479) (lf 3416479)))) (node (node (node (lf 13355835527) (lf 3195205) (lf 130857453813792) (lf 13355835527)) (node (lf 15772000427) (lf 819738698689347608) (lf 15772000427) (lf 15772000427)) (node (lf 963880284776317062) (lf 9298167937122211463254) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 7315726437) (lf 1153002877594271752) (lf 7315726437) (lf 7315726437))) (node (node (lf 1712269) (lf 3359103) (lf 8707691956389057855526) (lf 1712269)) (node (lf 64325255864341) (lf 7527046288075924013086) (lf 64325255864341) (lf 64325255864341)) (node (lf 59928551661581) (lf 138004682358798) (lf 59928551661581) (lf 59928551661581)) (node (lf 139104127639757) (lf 1153049057083326472) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 13745439023113) (lf 100066497314856) (lf 1071975471858253894) (lf 13745439023113)) (node (lf 31339772715033) (lf 1008906378532012072) (lf 31339772715033) (lf 31339772715033)) (node (lf 1098997070428668052) (lf 828752501791981604) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 7986683961) (lf 1153049057485979662) (lf 7986683961) (lf 7986683961))) (node (node (lf 35736342749209) (lf 963877534855512118) (lf 35736342749209) (lf 35736342749209)) (node (lf 1564735) (lf 8265006131814288850990) (lf 1564735) (lf 1564735)) (node (lf 2056415) (lf 1130537660042870852) (lf 2056415) (lf 2056415)) (node (lf 3244303) (lf 1071964473520586774) (lf 3244303) (lf 3244303))))) (node (node (node (node (lf 1335435) (lf 3244321) (lf 828753594659684384) (lf 1335435)) (node (lf 88255274414894044026257412) (lf 1135012667535679552) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 11806208975238779568160) (lf 8265006135112823734324) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 16980353229) (lf 1062963871671484496) (lf 16980353229) (lf 16980353229))) (node (node (lf 900803497552822404) (lf 3539279) (lf 1153012775078117412) (lf 900803497552822404)) (node (lf 130303739076749) (lf 7527055291976643887128) (lf 130303739076749) (lf 130303739076749)) (node (lf 57729259970569) (lf 1130517864806744072) (lf 57729259970569) (lf 57729259970569)) (node (lf 7047274567) (lf 7231862342004387381256) (lf 7047274567) (lf 7047274567))) (node (node (lf 99516071190675) (lf 900803493189935128) (lf 9076734934150581715000) (lf 99516071190675)) (node (lf 9002857885867424759972) (lf 7379517371482252951582) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 8707854109071898083468) (lf 1130537656821645332) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 24696946792) (lf 8560117989505461846028) (lf 24696946792) (lf 24696946792))) (node (node (lf 84628054252196339615170568) (lf 864785690951942188) (lf 9076861048134287851600) (lf 84628054252196339615170568)) (node (lf 864792845495992472) (lf 8264925065921484406828) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 135804250415303) (lf 828753601303609382) (lf 135804250415303) (lf 135804250415303)) (node (lf 141304224719069) (lf 7674584206371291693076) (lf 141304224719069) (lf 141304224719069)))) (node (node (node (lf 9463472261) (lf 3506477) (lf 1107986671322202144) (lf 9463472261)) (node (lf 100617059360903) (lf 1008918473160097859) (lf 100617059360903) (lf 100617059360903)) (node (lf 581699) (lf 7527172402059630149686) (lf 581699) (lf 581699)) (node (lf 141302345474265) (lf 130857454231656) (lf 141302345474265) (lf 141302345474265))) (node (node (lf 9887797121270128132100) (lf 3440993) (lf 8707755005684329529380) (lf 9887797121270128132100)) (node (lf 12819226767) (lf 7527136356769936703512) (lf 12819226767) (lf 12819226767)) (node (lf 119311039013061) (lf 85221546655756) (lf 119311039013061) (lf 119311039013061)) (node (lf 1908841) (lf 7969822176946659196936) (lf 1908841) (lf 1908841))) (node (node (lf 47830836371463) (lf 89620801191966) (lf 1153056756886061112) (lf 47830836371463)) (node (lf 101717107957927) (lf 9298077834343338311710) (lf 101717107957927) (lf 101717107957927)) (node (lf 6510223437) (lf 140747891458070) (lf 6510223437) (lf 6510223437)) (node (lf 16443662517) (lf 6051207674188580175886) (lf 16443662517) (lf 16443662517))) (node (node (lf 1302683) (lf 864786790463569966) (lf 1153056759033544792) (lf 1302683)) (node (lf 1564851) (lf 8265006130714777223212) (lf 1564851) (lf 1564851)) (node (lf 5973401673) (lf 1107976778201088038) (lf 5973401673) (lf 5973401673)) (node (lf 141304157438144) (lf 8560226080294565445652) (lf 141304157438144) (lf 141304157438144)))) (node (node (node (lf 1543626759) (lf 3473723) (lf 140750776483872) (lf 1543626759)) (node (lf 57728185999369) (lf 6420178589958019465240) (lf 57728185999369) (lf 57728185999369)) (node (lf 15369609413) (lf 8265105220901695832128) (lf 15369609413) (lf 15369609413)) (node (lf 1876131) (lf 1130538762775740532) (lf 1876131) (lf 1876131))) (node (node (lf 10671480971) (lf 3375481) (lf 8707908128071660404772) (lf 10671480971)) (node (lf 12282405043) (lf 810734797835272222) (lf 12282405043) (lf 12282405043)) (node (lf 630859) (lf 140754333827084) (lf 630859) (lf 630859)) (node (lf 15772246187) (lf 9076689871766028861448) (lf 15772246187) (lf 15772246187))) (node (node (lf 100615985488007) (lf 963877533244899358) (lf 8707908145663846449220) (lf 100615985488007)) (node (lf 9076653869361651925142) (lf 1008901980485435432) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14161584277) (lf 129752774836256) (lf 14161584277) (lf 14161584277)) (node (lf 135805189939383) (lf 7969732108252646506510) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 1288063580436160534) (lf 963869287243235380) (lf 1288063580436160534) (lf 1288063580436160534)) (node (lf 4094074925) (lf 7896017207143898185774) (lf 4094074925) (lf 4094074925)) (node (lf 1008925627905540248) (lf 140754334187576) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 3547567) (lf 1044917583901622294) (lf 3547567) (lf 3547567)))) (node (node (node (lf 7305658333200028598407) (lf 3342661) (lf 130857722282016) (lf 7305658333200028598407)) (node (lf 1417261) (lf 963853888912687128) (lf 1417261) (lf 1417261)) (node (lf 1646665) (lf 1130484879457419272) (lf 1646665) (lf 1646665)) (node (lf 7315693637) (lf 1071939183813246984) (lf 7315693637) (lf 7315693637))) (node (node (lf 1543675923) (lf 3473791) (lf 1071965574105972774) (lf 1543675923)) (node (lf 93091568025198314593337364) (lf 6641611579735509680158) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 100344827939109294114947084) (lf 137998641659924) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 139104127590573) (lf 1108016359344619528) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 31338296188951) (lf 109955995164712) (lf 1071984267951407174) (lf 31338296188951)) (node (lf 35737953542169) (lf 963875879145439272) (lf 35737953542169) (lf 35737953542169)) (node (lf 48934106587207) (lf 1130512369127571492) (lf 48934106587207) (lf 48934106587207)) (node (lf 7047159865) (lf 140753461428238) (lf 7047159865) (lf 7047159865))) (node (node (lf 6509830169) (lf 1135014320695902262) (lf 6509830169) (lf 6509830169)) (node (lf 532543) (lf 8265042160611307880494) (lf 532543) (lf 532543)) (node (lf 1728667) (lf 1130517868967493702) (lf 1728667) (lf 1728667)) (node (lf 3162391) (lf 8560262110191096102934) (lf 3162391) (lf 3162391)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3391773) (lf 9076861016248450646038) (lf 77978150488493595035746308)) (node (lf 319523) (lf 918839888039215168) (lf 319523) (lf 319523)) (node (lf 516143) (lf 8265105211006091182126) (lf 516143) (lf 516143)) (node (lf 6510321741) (lf 1062958374113345606) (lf 6510321741) (lf 6510321741))) (node (node (lf 9740205152082650513412) (lf 3293511) (lf 17181818912) (lf 9740205152082650513412)) (node (lf 11068532865973856059404) (lf 6715389545532692463640) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 48933703852103) (lf 738675560167014408) (lf 48933703852103) (lf 48933703852103)) (node (lf 15906709733) (lf 882780298318970888) (lf 15906709733) (lf 15906709733))) (node (node (lf 10134659219) (lf 711652308504789016) (lf 8707908129171172032550) (lf 10134659219)) (node (lf 99517816152213) (lf 7895990176750040891422) (lf 99517816152213) (lf 99517816152213)) (node (lf 112713566560397) (lf 891797948303196180) (lf 112713566560397) (lf 112713566560397)) (node (lf 1135037413930401964) (lf 882782497342226444) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 18143619751945) (lf 117658683621416) (lf 140753461887046) (lf 18143619751945)) (node (lf 35737953443865) (lf 1008916274136809512) (lf 35737953443865) (lf 35737953443865)) (node (lf 65426781003847) (lf 1044925283906158628) (lf 65426781003847) (lf 65426781003847)) (node (lf 1693417238545760312) (lf 828743699054985236) (lf 1693417238545760312) (lf 1693417238545760312)))) (node (node (node (lf 1089541) (lf 3162407) (lf 130853024088096) (lf 1089541)) (node (lf 1026915284114751620) (lf 963880277192015939) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1441187618913452064) (lf 9298059832039456702516) (lf 1441187618913452064) (lf 1441187618913452064)) (node (lf 53332555800657) (lf 140754334384208) (lf 53332555800657) (lf 53332555800657))) (node (node (lf 9597722763) (lf 3490135) (lf 8707691955289546227748) (lf 9597722763)) (node (lf 11142112669538808283150) (lf 7084360455804573614104) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 99135754527523827993837576) (lf 1062934733338279944) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 16040927463) (lf 8707601867903835865096) (lf 16040927463) (lf 16040927463))) (node (node (lf 12147957909) (lf 918841536568459288) (lf 1153040264211398712) (lf 12147957909)) (node (lf 1499191) (lf 7379562407478526738462) (lf 1499191) (lf 1499191)) (node (lf 183623811153934) (lf 738675561106538518) (lf 183623811153934) (lf 183623811153934)) (node (lf 7852679251) (lf 8560226075896518934540) (lf 7852679251) (lf 7852679251))) (node (node (lf 119307280507017) (lf 918841537910636588) (lf 1071984269159366744) (lf 119307280507017)) (node (lf 499763) (lf 7896017206044386557996) (lf 499763) (lf 499763)) (node (lf 135804116066455) (lf 1130512369261789222) (lf 135804116066455) (lf 135804116066455)) (node (lf 9445872513900345000124) (lf 8560117993903508357140) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 11074117765) (lf 3522863) (lf 1044942872669356064) (lf 11074117765)) (node (lf 1035927981061849222) (lf 1008923970718318659) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1663171) (lf 8265060179407863906358) (lf 1663171) (lf 1663171)) (node (lf 1153045214564942032) (lf 140754334580840) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 13758734477) (lf 3162467) (lf 8560226089090658467876) (lf 13758734477)) (node (lf 131403384938639) (lf 7896107267041817853976) (lf 131403384938639) (lf 131403384938639)) (node (lf 128106595131529) (lf 1130511268005314572) (lf 128106595131529) (lf 128106595131529)) (node (lf 128108541542600) (lf 7305793433487435923464) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 87421443301523) (lf 783713201077731358) (lf 9076689904751377694788) (lf 87421443301523)) (node (lf 135802505339063) (lf 810742494416699432) (lf 135802505339063) (lf 135802505339063)) (node (lf 15101206729) (lf 101165472088096) (lf 15101206729) (lf 15101206729)) (node (lf 1135041812513980596) (lf 891790796242812942) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 4093911053) (lf 1008901984982138926) (lf 140753462165608) (lf 4093911053)) (node (lf 1466523) (lf 9298059827641410191404) (lf 1466523) (lf 1466523)) (node (lf 12691792317210438467608) (lf 1130517868027969592) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 3187075) (lf 1153049057888632852) (lf 3187075) (lf 3187075)))) (node (node (node (lf 4765048839) (lf 3408193) (lf 1107999865461932064) (lf 4765048839)) (node (lf 1400875) (lf 7526983234382605828120) (lf 1400875) (lf 1400875)) (node (lf 5839069255) (lf 9298077857433082495048) (lf 5839069255) (lf 5839069255)) (node (lf 1990891) (lf 1152998479547695112) (lf 1990891) (lf 1990891))) (node (node (lf 783713206178758790) (lf 3375485) (lf 9076861023945032040484) (lf 783713206178758790)) (node (lf 8929043885775664726162) (lf 1008893184392364062) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1679437) (lf 1130511268139532302) (lf 1679437) (lf 1679437)) (node (lf 7315742765) (lf 1153035862943596552) (lf 7315742765) (lf 7315742765))) (node (node (lf 7895918115861830975622) (lf 1134993975838007326) (lf 140753461870660) (lf 7895918115861830975622)) (node (lf 35737953558581) (lf 918833285130780712) (lf 35737953558581) (lf 35737953558581)) (node (lf 14564237461) (lf 138005084799008) (lf 14564237461) (lf 14564237461)) (node (lf 135805122822326) (lf 1153011674090078222) (lf 135805122822326) (lf 135805122822326))) (node (node (lf 999886538786652302) (lf 864791188308672547) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 1024061) (lf 7527091332868290822190) (lf 1024061) (lf 1024061)) (node (lf 1827037) (lf 972885282054144068) (lf 1827037) (lf 1827037)) (node (lf 3260681) (lf 7674584207470803320854) (lf 3260681) (lf 3260681))))) (node (node (node (node (lf 1335429) (lf 3522845) (lf 828752495148040224) (lf 1335429)) (node (lf 1368227) (lf 963875884313002048) (lf 1368227) (lf 1368227)) (node (lf 12953575583) (lf 7379517383576880857140) (lf 12953575583) (lf 12953575583)) (node (lf 761933) (lf 1130537660177088582) (lf 761933) (lf 761933))) (node (node (lf 10268778631) (lf 3391821) (lf 6789149506826970382372) (lf 10268778631)) (node (lf 15906218155) (lf 7895981166252251250712) (lf 15906218155) (lf 15906218155)) (node (lf 48933166964745) (lf 828747552714588168) (lf 48933166964745) (lf 48933166964745)) (node (lf 16443613413) (lf 1062924286098145288) (lf 16443613413) (lf 16443613413))) (node (node (lf 7748434236364146507923) (lf 774702703288090648) (lf 9076861025044543668262) (lf 7748434236364146507923)) (node (lf 134702859493557) (lf 7084360459103108497438) (lf 134702859493557) (lf 134702859493557)) (node (lf 130306960629957) (lf 1130522263658627092) (lf 130306960629957) (lf 130306960629957)) (node (lf 131407344877742) (lf 1062926485121400844) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 48929945329673) (lf 123158389325864) (lf 1071975472529342544) (lf 48929945329673)) (node (lf 94298575369917379513745432) (lf 1135019264605519912) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (node (lf 12617969311018801217558) (lf 130852890828836) (lf 12617969311018801217558) (lf 12617969311018801217558)) (node (lf 2072701) (lf 1044916484389994516) (lf 2072701) (lf 2072701)))) (node (node (node (lf 4630585349) (lf 3326247) (lf 891813885987192864) (lf 4630585349)) (node (lf 30239724216359) (lf 1008916280780783688) (lf 30239724216359) (lf 30239724216359)) (node (lf 12953559225) (lf 9298122882434240004148) (lf 12953559225) (lf 12953559225)) (node (lf 1585320401323098144) (lf 1130533263338471512) (lf 1585320401323098144) (lf 1585320401323098144))) (node (node (lf 13624270987) (lf 3440987) (lf 7674728330355460833316) (lf 13624270987)) (node (lf 1360121175480778766) (lf 8264952076524132401176) (lf 1360121175480778766) (lf 1360121175480778766)) (node (lf 110514274869385) (lf 1098963530357309448) (lf 110514274869385) (lf 110514274869385)) (node (lf 16577847527) (lf 7674593206973476683784) (lf 16577847527) (lf 16577847527))) (node (node (lf 30238650343447) (lf 1008889885857439768) (lf 1153049060304551992) (lf 30238650343447)) (node (lf 65424767508503) (lf 9298023791147809767454) (lf 65424767508503) (lf 65424767508503)) (node (lf 6510223437) (lf 1130517865746268182) (lf 6510223437) (lf 6510223437)) (node (lf 9224480056519836713138) (lf 8707908114877520871436) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 119309428007061) (lf 1008900885470511148) (lf 1071986468182655064) (lf 119309428007061)) (node (lf 417835) (lf 7527091331768779194412) (lf 417835) (lf 417835)) (node (lf 9076770979996205891734) (lf 1130522264866586662) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 25636552766) (lf 7674728321559367811092) (lf 25636552766) (lf 25636552766)))) (node (node (node (lf 13221798021) (lf 3359031) (lf 140750642249760) (lf 13221798021)) (node (lf 57727112241189) (lf 1135024766928781398) (lf 57727112241189) (lf 57727112241189)) (node (lf 97926681079912863791333380) (lf 7527172407557188288576) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 843843) (lf 1130537662727225452) (lf 843843) (lf 843843))) (node (node (lf 25840603750411) (lf 3375473) (lf 9076734923155465437220) (lf 25840603750411)) (node (lf 1581231) (lf 8265060162915189489688) (lf 1581231) (lf 1581231)) (node (lf 128107668906121) (lf 1130522263121756172) (lf 128107668906121) (lf 128107668906121)) (node (lf 15638249672) (lf 8707745983091911983112) (lf 15638249672) (lf 15638249672))) (node (node (lf 100615985504407) (lf 864777994370547742) (lf 8707800059272789360708) (lf 100615985504407)) (node (lf 100617327796375) (lf 918828887084204072) (lf 100617327796375) (lf 100617327796375)) (node (lf 1990867) (lf 108862053597216) (lf 1990867) (lf 1990867)) (node (lf 974935) (lf 1107963581577822222) (lf 974935) (lf 974935))) (node (node (lf 6241296397) (lf 1135002771931029550) (lf 1108016366055506028) (lf 6241296397)) (node (lf 2056347) (lf 8265105209906579554348) (lf 2056347) (lf 2056347)) (node (lf 123709622509769) (lf 1062950677531951160) (lf 123709622509769) (lf 123709622509769)) (node (lf 3293443) (lf 140753461477396) (lf 3293443) (lf 3293443)))) (node (node (node (lf 13355786375) (lf 3522881) (lf 1098997064119549984) (lf 13355786375)) (node (lf 7181033515) (lf 774702701744554008) (lf 7181033515) (lf 7181033515)) (node (lf 127008023060679) (lf 8265105227498765598796) (lf 127008023060679) (lf 127008023060679)) (node (lf 1990819) (lf 7969660047360073564168) (lf 1990819) (lf 1990819))) (node (node (lf 14026924169) (lf 3473789) (lf 7674674288259443916838) (lf 14026924169)) (node (lf 64324987412517) (lf 6715389548831227346974) (lf 64324987412517) (lf 64324987412517)) (node (lf 44535388872717) (lf 1130531059349127182) (lf 44535388872717) (lf 44535388872717)) (node (lf 8389500973) (lf 1153040260990173192) (lf 8389500973) (lf 8389500973))) (node (node (lf 7896026205551422750854) (lf 107213926793256) (lf 1071971073811677254) (lf 7896026205551422750854)) (node (lf 35737953558569) (lf 900819985864507432) (lf 35737953558569) (lf 35737953558569)) (node (lf 1098999269854691524) (lf 17181925408) (lf 1098999269854691524) (lf 1098999269854691524)) (node (lf 7986913337) (lf 1071971070053580814) (lf 7986913337) (lf 7986913337))) (node (node (lf 2214846489) (lf 900827140072210486) (lf 2214846489) (lf 2214846489)) (node (lf 12685058221) (lf 7379562416274619760686) (lf 12685058221) (lf 12685058221)) (node (lf 1810587) (lf 1062957274601717828) (lf 1810587) (lf 1810587)) (node (lf 3195149) (lf 8560117995003019984918) (lf 3195149) (lf 3195149))))) (node (node (node (node (lf 1335431) (lf 3473695) (lf 130852889853984) (lf 1335431)) (node (lf 29140078370853) (lf 1008911876090257472) (lf 29140078370853) (lf 29140078370853)) (node (lf 864796144030826654) (lf 7379562419573154644020) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 16980386013) (lf 1130522267685158992) (lf 16980386013) (lf 16980386013))) (node (node (lf 13490004101) (lf 3408207) (lf 8560036937906308562980) (lf 13490004101)) (node (lf 12684992653) (lf 6715398552731947221016) (lf 12684992653) (lf 12684992653)) (node (lf 44535120437257) (lf 891797947497889800) (lf 44535120437257) (lf 44535120437257)) (node (lf 16443547813) (lf 140746615422984) (lf 16443547813) (lf 16443547813))) (node (node (lf 3556974613) (lf 864780748853870616) (lf 1071965575313932344) (lf 3556974613)) (node (lf 134702859460773) (lf 8264952079822667284510) (lf 134702859460773) (lf 134702859460773)) (node (lf 8707800064226900869260) (lf 1130533258775068692) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 131407344877742) (lf 7305649320498383061004) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 48932092911641) (lf 819749701120606252) (lf 9076843033735778336848) (lf 48932092911641)) (node (lf 106115288703129) (lf 7379481350381815316524) (lf 106115288703129) (lf 106115288703129)) (node (lf 119311441748167) (lf 1130538757407031332) (lf 119311441748167) (lf 119311441748167)) (node (lf 1711436585126035516) (lf 140747420729364) (lf 1711436585126035516) (lf 1711436585126035516)))) (node (node (node (lf 2483200005) (lf 3391789) (lf 1062950674377408544) (lf 2483200005)) (node (lf 88859811084653856798556166) (lf 963882476215304259) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1153027620231151800) (lf 7896071254737473241142) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 141302345490649) (lf 140754334449752) (lf 141302345490649) (lf 141302345490649))) (node (node (lf 5167489035) (lf 3318163) (lf 7674737337554715590692) (lf 5167489035)) (node (lf 12819226791) (lf 7896026202248525037592) (lf 12819226791) (lf 12819226791)) (node (lf 128107668906183) (lf 140747891343368) (lf 128107668906183) (lf 128107668906183)) (node (lf 16577781927) (lf 1071947979906400264) (lf 16577781927) (lf 16577781927))) (node (node (lf 30238650327059) (lf 1134996726496591896) (lf 1108016362565845048) (lf 30238650327059)) (node (lf 93694038668630720082395158) (lf 9298059819944828796958) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 794705) (lf 1062934734277804054) (lf 794705) (lf 794705)) (node (lf 13724936101522781798452) (lf 1153051256375050252) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 972878684850667668) (lf 1135001672419401772) (lf 140753462034520) (lf 972878684850667668)) (node (lf 1548459) (lf 7379562415175108132908) (lf 1548459) (lf 1548459)) (node (lf 53332287348809) (lf 1130533259983028262) (lf 53332287348809) (lf 53332287348809)) (node (lf 141304224555201) (lf 7674737328758622568468) (lf 141304224555201) (lf 141304224555201)))) (node (node (node (lf 1543577607) (lf 3277113) (lf 1062958370958917664) (lf 1543577607)) (node (lf 31338833158153) (lf 1135030264486920288) (lf 31338833158153) (lf 31338833158153)) (node (lf 112713432342661) (lf 7896125303430559924288) (lf 112713432342661) (lf 112713432342661)) (node (lf 1925349) (lf 135255903395958) (lf 1925349) (lf 1925349))) (node (node (lf 3154239495) (lf 3506545) (lf 9002983975657512042532) (lf 3154239495)) (node (lf 3691421747) (lf 9298167903037351002136) (lf 3691421747) (lf 3691421747)) (node (lf 8560262138234951729288) (lf 1130533258238197772) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 15906726091) (lf 7969885227341442498568) (lf 15906726091) (lf 15906726091))) (node (node (lf 118209782161559) (lf 918821190502998046) (lf 8707836088069808390212) (lf 118209782161559)) (node (lf 135801968320663) (lf 864786790262095912) (lf 135801968320663) (lf 135801968320663)) (node (lf 16443449555) (lf 118757658394656) (lf 16443449555) (lf 16443449555)) (node (lf 7986896951) (lf 7231862345302922264590) (lf 7986896951) (lf 7986896951))) (node (node (lf 1279072875734794252) (lf 900827139937992756) (lf 140753999085686) (lf 1279072875734794252)) (node (lf 4362575917) (lf 7084360467899201519662) (lf 4362575917) (lf 4362575917)) (node (lf 15101272217) (lf 1130537659237564472) (lf 15101272217) (lf 15101272217)) (node (lf 3449251) (lf 891795194289324054) (lf 3449251) (lf 3449251)))) (node (node (node (lf 11208417415) (lf 3227973) (lf 1099005860212703264) (lf 11208417415)) (node (lf 11745452171) (lf 864774695634141208) (lf 11745452171) (lf 11745452171)) (node (lf 1035937878814244998) (lf 1130480481410842632) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 7852597349) (lf 675614713043927048) (lf 7852597349) (lf 7852597349))) (node (node (lf 1712265) (lf 3383707) (lf 1071957877524463654) (lf 1712265)) (node (lf 64324987297813) (lf 7895981169550786134046) (lf 64324987297813) (lf 64324987297813)) (node (lf 100344827939109294114947140) (lf 140754333843470) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 139104127639725) (lf 1071986462813945864) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 31337759301653) (lf 105564055535656) (lf 9076770970644182138950) (lf 31337759301653)) (node (lf 3825655849) (lf 1135007169977434152) (lf 3825655849) (lf 3825655849)) (node (lf 1098999269451923604) (lf 1130504672546062372) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 7852597337) (lf 9076861011850404134926) (lf 7852597337) (lf 7852597337))) (node (node (lf 53328528793625) (lf 1008906378532118582) (lf 53328528793625) (lf 53328528793625)) (node (lf 4362592311) (lf 9298023799943902789678) (lf 4362592311) (lf 4362592311)) (node (lf 1826971) (lf 1130538759554515012) (lf 1826971) (lf 1826971)) (node (lf 3178773) (lf 8560181045397803286550) (lf 3178773) (lf 3178773))))) (node (node (node (node (lf 1597579) (lf 3178789) (lf 891803990382395424) (lf 1597579)) (node (lf 99517413499013) (lf 918844280247222307) (lf 99517413499013) (lf 99517413499013)) (node (lf 1441187619047702584) (lf 9298023803242437673012) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 15101321431) (lf 1130533262801600592) (lf 15101321431) (lf 15101321431))) (node (node (lf 1138699) (lf 3359063) (lf 7305739405685070168100) (lf 1138699)) (node (lf 8707709974640019669132) (lf 7895990173451506008088) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 57730333810761) (lf 972862740790706184) (lf 57730333810761) (lf 57730333810761)) (node (lf 7047274535) (lf 7305649318299359805448) (lf 7047274535) (lf 7047274535))) (node (node (lf 10268876947) (lf 900803493190197272) (lf 8560262128882793775160) (lf 10268876947)) (node (lf 9002857885867424759956) (lf 7527091324072197799966) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 5436432399) (lf 1130538756333289492) (lf 5436432399) (lf 5436432399)) (node (lf 24696946768) (lf 1071957875779633164) (lf 24696946768) (lf 24696946768))) (node (node (lf 84122774184073) (lf 900814488306475052) (lf 1153051260938453072) (lf 84122774184073)) (node (lf 101717040857240) (lf 9297942734051098345516) (lf 101717040857240) (lf 101717040857240)) (node (lf 119311441649815) (lf 1130504672680280102) (lf 119311441649815) (lf 119311441649815)) (node (lf 141304224719037) (lf 8560027921910960783380) (lf 141304224719037) (lf 141304224719037)))) (node (node (node (lf 10000343173) (lf 3359023) (lf 140749836845088) (lf 10000343173)) (node (lf 127005875298439) (lf 1008918479804039244) (lf 127005875298439) (lf 127005875298439)) (node (lf 614467) (lf 7896107283534492270646) (lf 614467) (lf 614467)) (node (lf 141302345474257) (lf 138004683096168) (lf 141302345474257) (lf 141302345474257))) (node (node (lf 11610988683) (lf 3473761) (lf 1071965573971755044) (lf 11610988683)) (node (lf 16040583343) (lf 7896071238244798824472) (lf 16040583343) (lf 16040583343)) (node (lf 128107132035269) (lf 137998104789004) (lf 128107132035269) (lf 128107132035269)) (node (lf 860233) (lf 8560117987306438590472) (lf 860233) (lf 860233))) (node (node (lf 47832447049751) (lf 86865915215902) (lf 7674737355146901635140) (lf 47832447049751)) (node (lf 101717107957911) (lf 8265105202209998159902) (lf 101717107957911) (lf 101717107957911)) (node (lf 6510223433) (lf 140754333909014) (lf 6510223433) (lf 6510223433)) (node (lf 16980549861) (lf 1071939184215900174) (lf 16980549861) (lf 16980549861))) (node (node (lf 1269907) (lf 900827139535339566) (lf 1071986469256396904) (lf 1269907)) (node (lf 1564843) (lf 9298023798844391161900) (lf 1564843) (lf 1564843)) (node (lf 5973401625) (lf 140748629696550) (lf 5973401625) (lf 5973401625)) (node (lf 141304157438144) (lf 1071971070456234004) (lf 141304157438144) (lf 141304157438144)))) (node (node (node (lf 2617368583) (lf 3506491) (lf 972891874627551264) (lf 2617368583)) (node (lf 10920724715757726105608) (lf 6641539518842936737816) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 13758931077) (lf 9298122889031309770816) (lf 13758931077) (lf 13758931077)) (node (lf 1925351) (lf 140753864188020) (lf 1925351) (lf 1925351))) (node (node (lf 11745222795) (lf 3424633) (lf 1071984265669705764) (lf 11745222795)) (node (lf 12148170899) (lf 819741997224230942) (lf 12148170899) (lf 12148170899)) (node (lf 15772262603) (lf 698139315632504846) (lf 15772262603) (lf 15772262603)) (node (lf 9224444023324234301610) (lf 1153030365385375752) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 118208171532423) (lf 1008895937332641822) (lf 1071984267817189444) (lf 118208171532423)) (node (lf 9076626847213796245654) (lf 1135002771930857512) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 14832836805) (lf 138004547862560) (lf 14832836805) (lf 14832836805)) (node (lf 135805928259798) (lf 8560027918612425900046) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 1288063580436160526) (lf 963877534721294388) (lf 1288063580436160526) (lf 1288063580436160526)) (node (lf 499765) (lf 8264952088618760306734) (lf 499765) (lf 499765)) (node (lf 761939) (lf 891820488761327684) (lf 761939) (lf 761939)) (node (lf 3383707) (lf 130851950297110) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1122313) (lf 3162439) (lf 1108015258624950304) (lf 1122313)) (node (lf 24741897609229) (lf 1008889885857480728) (lf 24741897609229) (lf 24741897609229)) (node (lf 44535120453701) (lf 698140414741495816) (lf 44535120453701) (lf 44535120453701)) (node (lf 7315693605) (lf 1153003977105915912) (lf 7315693605) (lf 7315693605))) (node (node (lf 3422724115) (lf 3506559) (lf 8707800042780114944038) (lf 3422724115)) (node (lf 93091568025198314593222676) (lf 6715398556030482104350) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 100344827939109294114897932) (lf 1130493676355878932) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 139104127393965) (lf 140753461379080) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 48930482233367) (lf 109964249595944) (lf 9076843028238220197958) (lf 48930482233367)) (node (lf 4362543157) (lf 1008911876090232872) (lf 4362543157) (lf 4362543157)) (node (lf 48934106587159) (lf 936838892849070116) (lf 48934106587159) (lf 48934106587159)) (node (lf 1693418338862825560) (lf 675621310113693716) (lf 1693418338862825560) (lf 1693418338862825560))) (node (node (lf 6510092321) (lf 900825483422728227) (lf 6510092321) (lf 6510092321)) (node (lf 4228309039) (lf 9298059828740921819182) (lf 4228309039) (lf 4228309039)) (node (lf 2056395) (lf 972886381565771846) (lf 2056395) (lf 2056395)) (node (lf 3211543) (lf 1071975468637028374) (lf 3211543) (lf 3211543)))))))
set_option maxRecDepth 524288 in
private def p38965 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x20ea9c7c7bb0c914e3613482aca7171a6411548e9855a23a44758840a7131b5438753878e521d1a9c2c72927071a543a341eb87720ecc31081eaa703185c3dd537f868e0d041e8424988261054124537d8dde47da9bdc41106b14de60838166a6ef19549bac6570e1d20de9ba883684330814019828104311d9e3c487bc8ec71d8c3308766a65b0ec499688e6a6eb23ac47c464b8d6e0922324c64b0bce1922430c901076221c4430537386764dc647d885391c2214a9b7c6550e1d4db63b0875f06ae16aa9b5c34d0b554da63108642a6cf153c3975365860604aa9b1c21104e600929b0d33d011510ae21587c0a6bf1a9c386535d865a08e29adc2a10e214d6600b8670a6af0aec8dcc6b30e2144ee15f870ea24b44ec3bc8777224944ee89d877d23714d5621a87c0a6a71ac43865351887a019c236534f85821c4a46cc8cd11b14d3616e83d0a6970c8c1d153498ede1db488f5347841e1acc338534584724d0e90987e0a683021c410c821267f23943f1533d90fe238c3f0533b9c461dac71253398946122464c4e939d261dac74a4d1d9bae0bc468e472d8ce21e2c3968602a66f10f4103882710fe08e43aa846ca66b130c36353338d4e1b22998c379071630ca997c007103e238c3e2532d91ee216246fc3f9083d1f5647487d5117618ba3ebc7d711bd4cae21d844ea653207c993c8e310fd4c962f786010a294c8e1968b6ea643081410c4f81830e05ec0c98f80a63f3564688818702e6328c0358d3298f733e463f817318f533e60c3817b19f14c7635386c6a6370cd453a53138d1e1e6c9898702a63335a46ab87711ab14c5e21d8679092a113a98ac28f07a14c4e3dd82cb0e254c46178867b006e086a987c7430f4d48662099218a5ff4bfc317530d8c32114c28a530b880204bc0ee5309880a03640ef52d787f24b5a983c73f0e7219c2982c74f0f594c0e1f286f30f2d4c0631892ff884613fe46088c310d907a60de81e889f713ec2f084fea5fb183437691f6a5f7164497cd27f10291ea630e87a8a5ef14dc8d152f58f121e9c3d487290d1e19c2979c20d00821a5c1898228a5e3001c3e5c7cb0f9111ee03c847aa5df18c4976c7b325d7479c45c480391c2200a23dc4450b4e1ad423d52e9841e0d2412352e78cf6086295dc44525754b962ce8478a5c7156c2b58602a5c3083c3568244a5bf0d5c96152dd8d121b2296dc6b50e520d343b250f98c321462878d0f10ee243e2882c77d0ee6441296cc2dd06b54b5e1ed8422a5ab006c0b352d3820e05aa42bc8cd10ad4b0622292c0a5a3110c106804f00494b3e2a68602a59b12b495e47f991ca1fe2965ccf519e6180a964c699009e118a963c8b710f54b164728820a5871ca43b252c18b3e12c423a52bf89664af635592b2a577167c2588478904b16743b247d38fa6209295cc0250163070405852b7856e0ac41e848a9919a22a295ac44508e94ace2228476a55f111495752a5803605ba408d2a51021481e3ec88169133481c44c52b18daa1c32957c6b908ed4ab635b8246a557042c0b252a9820e0592953c5410c854a9647b88b8a547047c0928024a543199c3a3529f8c3215c294ec6b52537111423d5299a50218c294bc4450d7211ea94ac6150a821452949c6e105094a462a685768fe3236c3f8489591ee2252947c8cd0ff54a3630a8514a5171e243d4528991ca21d2943c6b9048d227e47b889ea50b201c45d47d98fb22262941c8eb106d4a068f988ba914f230c453527f8fae228a42ac8a71186215293ec87b116e208a93dc61d0a3549e61fe840717dd49de39a83e10f2949d636a8702a4e7479c3d8527191ea1c7a937c7d710a60cea936c6af0e1949ae35486c6a4d31a243a386610d8d499e32a87608da31b443bb877920651b4681a877b20d51b3e36786550da149963609256a4c740ec837877d20ed498633086670e19497e32a86570e1949763ed88f0a4b71abc3b0525991d21bbc3ea88d10e45495e3d692558e4223d647a88f7119d1f7e3ef88f50f65494e35386cea4a3489c37788ef0e3e234e3ec88d2a44f0f8c913524f8f6249368f388e6a49723e48f9923387be48ca924c3fd07ae0dfc923c86f0f6549161eb91e2a4870d8c1e282c8a483084410983d0a47f0ff491d8420a47b0f648f1523b901a1eca91cc78907e61bfc3d552378d821c8291ac76d0ed641aa919c6110e6a1e5290fc3f7243d48c6433880791d6201a917d221083d212e475884aa45b111c2248602a4570b5c17e5229a3ea1c8a913c6110dde1e5a912c2dd04e309c41f783d0a44718440e95221a3e6219a90fc2d7067548763088794a437049c0dd5219837a053c0f452178d121b1a90ac81f2427238c413521181b23d3238ac80d08491c4e389865f0e29483e432841e90df240420f87dd8fba21ba423c7dd108d4836432920b8fbe23d446352098ea21eba463c7510f591f1e3e388c70ca5481e46a88fca40b1ecc901c2ad240323f4421c8d5108547fe20687ba907f23dc41f51fd820e00928fdc1bd03d547e62a68572a3ef1c7c3cb91f591a247ce47588e8a3e321948f7c8f7102147b620487b323d7077c8f4c8ff1033230c40c51e791ee23d28f2c5e10a4d478e1fe91e18f66477e211880d91ea23dc43247db8fb62032213c5370c61109621383a50849477630583d903fe074a8edc3fb03b9) (ReplayFast.packedGroup 6 0x1d343b590d1219a113c369c565215d113e863843b0cf2113c32984e70da61b94864868f28bd12ae86386b528aa4b0c25590cd215e19dca0dc43b08a15036750940d27a25212a06d0c70fd222dc416940b21264f3ca3493b2a8171f8c47288750f92111475090c700f61ae423c84ab215e10ec9fdc67927f54d169a290a0a7e3081c11c5345a68a1f229b0c2070d3e50a29a2d0c70ee6433c35a93f08f933a8485b805b268a431c34e843d0f9215ec236887f11c61f84a058887116e20b49b085a1290a433c3b590cd21a210d4a339093040e08e4193940d07394d867f38ea1216e1f242bd93d126c10ace36c82b2a6c3431c34e843d1d42016c9b0540b82e206bca0e533786961adca1c47c9a16e4d14a058fe703521f248678ea100b6431c34e876b21a2433421a946721264cdc47187e1290a404c0c3941aa8cf0d241d0540b8f92433c85b93451d42016c21e93c70b1621fc47187e127a2022453e802b035e3e723e4d0b7268a1f241a68762a7cb4b4ca0547c9a16e4d143e490931fce3a849e88fe7290a431c3f488b7105a519c9d95345a18e4284a3f9093268a3f9c9f285a128c94f96a3f909321423a8402d93e50fd2520445b90cf105a02329f2d0a11d424f94a42c0011d41520610390c70d3a1fa445b882d04720c9ca4086af21954d16750805b218e1a749a2547fa142431ca3290c70d3a10f4750805b28fe15ec236887f11c61f8485085a1290a3f9aa3fd0a1218e5194a3f90a0a90b0604000548386ae5202325c077041e0d5c3255481a18e1de43b28729219951fe35b93f1a18e1de49f8547da8ee431aa38d471218d51ee02b94750fce516aa36c20f28d951e6863820f250e0d2ca3bc771219d51d6015818f011151ce2c1846ca8e31df4850546f80f211d2457c05928de083c84948a38bca228c47088aea8df016402b90931fce51b61a49286a8d701d494d53e7869a4f9aa34d0cf28cf0c9c3b154058d6e5012a32c773219d518e35b875ea8c31b5c30154099f3a00aca048088a8bf1e6c380545da67e0222a2dc0fd02f20512a23c1ab288d516623e92b2a84701e4a1154578ab2180aa2ac44500f2169c23c54538c3215ca23bc44500de11daa28c0ed1eb51fce47187f2a89f11f4367544d8142036aa25c01b01cd51260d69447807e0272a22c82711c61f840414005800a0502a21c8f710b20ec23f3c801119a1f9a3fac17f0fe950ee07e81790072046a863d43b218d510632f86c8a87f0ad436d8710a87b4f7c07c543ba1964fce35393f2828700ac07e814301091f261a587628ca31a1c04541438fc2238c3fe87eb10c622243f188e50f9210f423681430ca20344003543984860aec865543786564faaa1ac7290ec150ce22286ab097611daa18c20f250d15e60cf809c8aeb15d42f48578a85f05fc80948839f3a05cc80947f580c210f42c181db08da4f2c441800511b61fd406d542d9f3a3c640e19012a857238c3fe5429865608e2288c44300921442a13c30d07450c0e186830307a10236103808ca84b03f40a254238d56111425b93b8a8430ae4970541f8cc6199401253dba7b6221a288c51108c55076044802b1f394b96352843d064e0d349f58fe7105e160c431888908d91a8622286a9096e4b92159c2b3051e02b413d435580b61a821a8c35106aa0f42a0dc5691f394c5614c9314a83323944648652a82f1a1ca005415841e091aa09c6ab095a4e92a08c5b1267e0212a07c4c30d9d503618a940b9f3a50260c39012a80f1a1c364535d840e0164046c6a326b9022e36a87048003022c000808ca80b0d2c12352d383424b4aa01c6a70e21500635486c8a7ff1a1c9f653fd88764fee0178450a7f309e41e8533fa67e21d29fbc02f0b614fd634493eca7e7497c36453f1a19a4fbe394875ea7db1ab436453eb840e1a9411c53e98d5a4ba29f3c5a10ec54d16103818106564d1404553e58326404a9f1c6a925b9496e92d90caa6c34d8423646a1887a1a842c0846ca7c315ec3b153d984aa1a7c0c180890fd222dc41693d921954f7e14b828d07a14f769448880a7b722dc41653d9840e08e49e78237064e433c15086af24b64f5e33387168b6310ec34084508b5f16bc2f885b0a55f01ec95753d58b9a15342d653c988760194241858b278e4f240a253d380ae05140018088a7a305ec80953cf866a4eca9e6c77d0eee428418a90cca79710f4236814327930ed444253c78d42162c23653c581124f0e45b87e8a783069c9dfc06b01390d8635a806f08f10d7e1af83bd06c14ef602e81db02854eee02e80a1000d4c461029310a767081c9d953b98b3e11e29dbc00d001205929dac00902cd4d0e1038251046e4d0c04453b38d3e018c11c4473888a11ca1dac8cd10010c9603a847686430c941da8320a763184c9d7c61f0c854a1e03d9286a75b054431185aca757167423953a98a824e529d3c4bf274b1a2c3634c1fa74a307c1f28ba0a74b0f6c1ea83d7175505b60b48f87031e40ca0b4c18d03323e3200ac16d002a05a29d1c37b27354e869d093a3202a095c81a53a384b6097480753a19d1a3a1412c8e80a73f08340238222a73b0fec97f539b871a0e245535399a7323e3481981771fb54e669cc8f87030a3dfa9ccc19102f23f529cbc10702554e56309870b8baa190a383c70b0cae1c1a9c9c6150a394e46477883b91aa)) (q (ReplayFast.packedGroup 6 0x1ddc17d528781da000a868c0030136220a42fc5e50762217c459501389324f4a78cc6b52565220e03182390f964314001806f2566431c35a94768f97000c031823900de12e43e58003288e220a3e5c00328a2000c03182390862433c19a8207000606c411c84b900de511c04e80f31f3a009c02190131e3203f485781db087605049dd87cb0ffd209e86390a1061a3f9c84990a1218e018c11c8003086251923e4c8270f9121d601c93d2904f000c11c806f0972512441347e780de1b4e35892b2886312e4222859d06c108e686390b7086208e42468483218a42bc2b290cd0ef21dac3f390a0847310c443a8171218e08e485086d3218a1dc486790d124b70d3443f46d3847242842188003250e209a11cc43110ea431c85b877d0ef20e341bc90c5219a1b4c2b290af1d42424c92d93eb04723e72750d0c70efa3a84862443190ea3f9c441887502e2432c21890c4a197431c3be93cd21424ab4868443190ea05c46c08d7f24b6428499b90cf21a210d421883a107460b741a383d121961abca1f45118d221442972c6210bb94896208922490bf230c42f44318862509a369d0c70cee19e436990cc90eb42dc00190c710ea4d84862848d0efa1dc485090cf21a206ac9d5909310fe1b0497253ab80da113a9b0c875000606b4863925b21424a1c99b90cf21a210d41d083470d823f9c0018d7f01da3d6c80981e503b62962417c863105d4cde863876b21a2433418a92ad886a0e8a943c003218e01ac2b490cd0ed6433c1a685a125a5496e86387790ad24332750c773219e1adc2d09482915f094c9b0433d867a0f4243fc435074121d6001882781e650b2400c6af0ebd1f9e9f390ce88a3010c26293c0861b1df48624239807210f441488e510ea11420a1c20f06ae4ab2001d0c71d4208e412e90a10006016c45790b6800708e475090c704ba428412a9093000601ec22790cf27663a84863823904ba428412a9093000651b47f393d1218e3a8411c82552126000c03d86b904ba42846bf8d81048e10bc0a1830d035e0e8a0a1d0c71d4208e412a9093000601ec35c8f9d28b23a84863823904ba428412a9093000651b47f3820f00f61ae412282b91eb64a1c193901301fa00ac0ed81410fce0212001d0c71d4208e412a9093041e09748508003104e3f9a001cea127a2431c85b869d087a3a8424881430af611b444288cd100221fc47187e104720954849925b00e63d6c0428003266d496e86390b70d3a10f47508491028615ec2368885119a200411c82552126083c9d5800324b54eae75090c7216e1a7421e8491028615ec236887f11c61f840425337a77a404a0a1d0c71d4208e412a9093041e09748508143104f0d2403b88268287431c75090b709221a7421e823904aa424c7f393ab00e63d6c0a190c50306160c236887f2026238c0ed87e12796000c04241439d423f9c9e88fe702863e742b39336a773083c1a586b704854cde75090c7047209748508fe702863e740d790b709221af426a8ac7266e162c86753ab9fce431c750823904aa424c12e90a1089e433c9d593b38ee243129d5cea127a24eaa123c20f048e091419e92b6a7573a84863823904ba42840a18f9d035e42dc24882552126113c867858b0d7a2b1c9a2c56709a9050e85b934502864cdc8674143a18e3a8411c8255212601cc7ad81750922162c0a15337a18e3a8411c82552126083c12e933721414d16750817501fa431c85b8491087a08e412a9093041e0974850844f219e4f1c2c58885119a200492dc145064e209e12386b32195113e107940484733a84863823908fa127424884a5215e42dc8628443089e014c02c805721263f9c35c93b8889f3a848638239093a42bc25290c50ace3a848638239093a42bc25290c5092242dc23e844f0b3e110ca37444f9d423e7401590c7047212948628491216e11f47f380fd02ea209c2bd859d219e113c0a28801119a20ac9d992af2125209e8638ea1047212948628491216e1274857847d104e433c92d807b212651149e7525ba18e3a8411c8491216e11f424e90af088611d2413c4430fd31ad49d542399d42209c8498059104e424c9a287e904724314750857b218e1dc43bb90cf219a169c7f3925b1f3a15b4857802f27b1209e9a28827047251e4862525b8e5251ec193925aa7a710ec33c8450a68b1fa42bd8239218a3a8486390b7087a1a7402d846d110221fc47288e310ea1f843bb90cd28ea3e74863856d27f642ba961d23108391fa64138239218a3a8486387710eee433c86687290fd23f9c1a6925a8fd3431c3b890cf0eee4334464909300b2060c3f4947501123e74017856d215d1fa686388c921261a7c3f587e910c622dc444882d27660c9c96186b5216e432621e947291931adc1a592c2904f08e43e4d47121891b9603d929689574f5c3af444f864e0cd4a1890928473431c75082390af61f242ce90cf0b3e3f9c3b990a11b0235fc3b590d1219a113c84993cf066a209c41588e3119a1f8440093d127a5113e21a820f00f61ae49438245067a4adc18785cd074508e63e48ea1268a22bc11c8ea1218e113c867876b219a15a4a04444f84721f24a068fe700f24d14750834d27ca521211cc7c9281a3f9c03c93451d42431c3f187e92816239445b9093119221d441682070d3e08e419392d31f3a00ac25590cf218e) (q (ReplayFast.packedGroup 6 0x17e428a50bd800642f485092531f3d4c462f98642a58301b486550bda43a000c0308171219e4b04988803f0a42017485690bb1e2e404494390bd006a498405081db10e621dc3f987f1103a036c05e8203054209f420c82d2a623000c95cd21d25714b062908fe4a5570cac1298b6ea18b431403788f7258242c424a90d280c34aac7808061035a4c42030d0cf255601840018f5d266e3d7c3459343a1423d64001931d21994cde79e817106c23d6403285830d3a11b444288a90b8e18a47a052e7903617921b0c3610ee23d92955c6cf0006487495581ad25713fae0f385f11fd54b6e23186950ae54aae90e92ab03564b6a972c62103cd4b6e00192b98a423e6a956c0a125e13e6e78b901103863e6a955c003243a148485d90b90efa427a943d0b90c52404290ec06f2569428603788f69fd707940f383bd077e17cc08792b89f3f148485f40618d9e433c0018f9f00de01b4955806124393e7e0018f9f1ebe4a1c0d885651eaa1de47b14f9fa19e000c95a921d00c2432c7cf8489217d3e7e29090ba9e3713840584d7d9af635f43014061a14206c495681ad02e24b6c21e848900c23fac78d90971f3e0cac07e81db014200c41038141076a001a921c41124854b6e85090bb255a15943bc90c0a3b713bc99550cfa66e4b9c03590cf001a05ac0b3841325b623dc01f803d000647ec97291db0a423d0299bd2e7219e003496d803f007a000c035816b02ce104c47b91fb20224b948ed52dba19e0034035800325b64b9c0b3816b266e050c1a493431eb2432c86653438a4242ec8618773213d4cde0ec803f007a010c0138003039e4c4e78093119e76070c7a041cf8a42147c85d8f17215a3e6c84880a108764984103805f10e61f143f9810101fe036c0e781cd05460a9442f530f8f8a21ca973c095219d4b6e03592b4a583127c24990b2a19f01ac95a90cf000602740d292c0a5934a24a0d52c19eaa148484f52bb8b72170c56352ada14a122484f52ab9ebe12247ac528fa1821dac86152879eba127c7af5239a7b63a82867c003219e48e2931c6870d8d48e603592b5247149862779316a4733d042909010a17b139c27784f3215a42f490fc69108c5487680a84892021433e03593c1013a067c07986cf219d476e8ed90cd263a1a2c3448574a19f4ad400190cf23b73e6c0e18f16a20b498440050f1820e4de40b5841321a318848fd50cf8a423d743be8f5ea19b14847b050a1a14242e424490d2a1970aec863c6b30489431686290b908fe42c2862c493090e42b285bd28f000d42be56081f114d5428624f84872175424e35c847891ef1aac23c48eb819e4bc2472c6b726d9238e02c934291c307e49ce44ab8d5e12aa46dc6d52625235688290f08da31b4493140a588860292465c43d278d230e0339436918310649d148b782124d9245ac76b269122ce10292e682d3064c0b448b18f124c3a10ec2050439086e102821a889b10ec226487586ce487a11dc207047508d6103823488db10f42364237840e08da438c49910e9206e438881a901f21c4407485d9186217244dc8c31181224e461889a90c7230c44947d190c61f423f5c8630fd51f3e45b87ce910f22dc443489191aa2242419c8d510652136470884c90b723ac42d47cd91d61f32447c8eb111d22ae47b88aa909f23dc427481d91b620723f7c8e50fdd1f1647187c48ca7232c32945e5916a1792456c8b10bc922ae45585e490bb22cc2f2485b915a17921d8c85d07611f3642d83b0800f1f3400347c58f8a001a3e7c7cf000d1f463e880069fcf199c3814f9d8d6211ca7adc5c927613a8603393ea86c311141b04355891e0d52192c4450649092610782489b0308349c54d7f8f164d9a10cc67f04311ea63c487a8919b0964988488380f24b0243dc0792575043e0df810e8e5f1e2c397427b842209ea122c20f0489090e107824289cb111c272485983f2476a115c20d045508a61068228844b08341124227841a089a120c20f04811b7e3c686de8f4f1e243d347a58f121e923d1c7890f4511e6222847885cf084c1734223841a088a0f3c1bd03cd07b60de81ec83cb06f40f247ab8f121eaa424c3e72439118e2218462828701dc0a147cb8d6a5152286c07727d10ace10882b2861b01cca1042c588864b22161c61d247108e603080671ea50296286846280071f2c18690b70472019c849820f00c23d6c00180a500d635fc6c0884921420d2412080e5058a0b0c95583d1073e0fa41d04849814a0c3485b823900ce3a848494827804a198c12247fd8a9a16a23e5c30d216e08e40339093014a000c0d28ea1214111d60a38024861b000c052806b088a0c3486284b90b3e11d23e4c0dd00490c3605290c70efa1dc43bb90a1219e43342d392da814b000c052806d1fce1f2403290b70d724acc86387cb2142000c7f387c900ca42dc25c830c8f931f243e5c7fd00061f2c86280a500da3f9c03287fb216d1ff600187cb218a029403682390ff71ae425c92b28f97000c05293ab28f90cce25792b2814b3f9c84988270f964314a178fe72126209c0528f9d21a21f2c86590c4814b018c11c8003110612bc857843b08fa1f2c8628365218e1a7c10380fd10ea00e443d887310f222dc47188cd105a1f143fe87fb000e50ec9438f5b014a0ccc11d80cf02810cce1ef833106660ec442c88f71092) (ReplayFast.packedGroup 6 0x16962d2929a8db70a2c36d827aa8434ccc8e7541d805e0222a06d1cf0576502e38991cea81300a4043540580524fee02a8086a7df15948d853eb862608a22cbc5990b2e180a9f4c77723614f9e34584bf27b54f960278f62a7b7012405253d9a59a4592947c68b251d4f5e34693d3862208a29dec2f327794af603c92bca7a31a1499553bd8d06086a8edc68523b54eee35586caa7670b741ae53b1a8364e8e43e87eb010d4e763459334a6870cac5b75313893646c2987c4c90d9d4b7e35584b70d994b4e4548ef902ea063c803942323614b2696487e2a55722a477c848b090a46749d39164a53b4a5c12386550452089c180828b256e0f441a18240a52f0a441858222a51f12b423152878d72091292dc28b07a143c6036809ca1ab1f143f680bca19b00e4178821aa193018c19593f0a18f167c90e50c38d2e08a2860c2dd08220d7285cc5e70b5942d632a92b2a167031c28b50b1824e47e2856c14b021d427e03581a501394246020806d1ec540463468226800b01743f9942b000a036a7f2c5f10c853e7e01d868528360bc47cdc87d0fa6086a7b3d3bd20fd3d962c1848708d93d8e356868d1ebf50541228229244a089a7aec69904513d6643087ae9eaf1a641134f558526089a7a9c27d0526439c12788b2915322a40798fc920fe3cee0e18f349e03010411148a9807e22a48d881ad1e02460c03784b901393c060768f3b1eed22a60768f77007e3c04803819f1152460c79dc0f70a424672454c06b0b6a03dc04e84af097647044548f3a9e033c0407b919c9e033c048e080ed1eee14848c18f4180de50ca780c0ed1eee16d424f8f011e7b14848c14f018a563c0479dd10f2582473a780c06f1e0212bc4544f01845a04b4a23913306be4aaa454d1b111523c043be91329e2f00eca0d4f01813645948d8919d01e641fc79a85170c5213bc53d8b8d0c9210d40fd8b7a9153093c12990e722664bcc3bb91d290a31a7c12a823685db1f8c3f092c52426086c990823727e20f74176826907fe1f34428833a8a3b016412a94748a2f145c2f5851c90ff00e422647c9820e1f249bc42c7858e431a2b1c56328ad050607e8177028108e603290c8834f1adc96f405f8472069c7ac805f00064b04866480185ba0c6a394c6b704890b961728d7e8b8f09e4338451f821e00921b0c65f0e0108e602f806d0006432c7cf81a780be01b494b40fb8d4e501a02fc05f1ea6018400180fb1eba133c25c84c51ebe4d0c7ac8f570472069c0798f0124c221cc90990cd06c23d5436093f11ece0c9c43f43618ee61de49d98f64834f069c0d681b11e7a3cec9898f5481f7017c7a08f5300c2000c2da862901f63d6411c83611eaa147c2e38f3d0b0605fc569864925ca10d453481f1157d171e2e38f5f219a4ccc32c86891ec61db44008f648b8f0d847aa87711eca496c7b3451f8d4a11f40b881a51e7a160c23688851152171a1b0c77d0ef61dd47af8f6327c63d9207dc061097601bc7af8771253a3d9202fc00300c203ec25d93b10006148402f806101f6131c25d84cf08fa000c80890b9215a4a1c1b0909f0a3e02440798f17014200d42778f9b0e523f940ed8f9f0d4e4ccc339865726561c4443982a10fe6036a394c003215a3c5c277937921e24b4c1a2834d23f6430c2f385f30a2a1d3c637451f813601821b0c77b0eea43049f190c281f7000c29080fa839f13b498b40fb81f642cc03080032162073c1b084b9217640447f2851f0e5203cc78b472983b6017c9e94361a17201bc86a40fba166018400180f30a4203ec0e7d0910972425207dd0b10876112c394806b216a12e485d8f172686028401a8361273a4f4407d8253039e05ac84f834d0ad24a3a85ad0d5217142c685884b9277542c685c84af21611ca60d381a521a61ca485150b380c216d498790b30896134403793a325361dc435a86b121d542ce2da806127ae1344859806f0ee24a7485a53d780c2000c25790bb0ee21ddc86190c126ce3e7a9e9c0a124c20d84439810502061fcc06d82a50546071c0e4885e86c310ec02f820706c14f4602f820703b203640b3801501f60c9c3e7882d04754f3e40391dca79b0cfc0b548af80c622ba86ad29b0d6243529e5c8ab10094f1e358929aa777131485653b3a6ce3d8a86cc0392835435e30a85128e531dcc86c877921ae1ca440090d4a7631484848539d840e14849ce843b21594e76050805f26861484856803527394e8e94d86b121bd4e76930887324261f149f880fb064e05aa1b0c0a1006a0d829c9c121021d498601a9260a6cf1ca440040618d9e0182867d0cf166604bc61f50cf826a04c458e50c5826a11b2030d3931ebe433c79e936700c243129c9c061243a4d9c86780030a423f9485d90c58d824e4c8628a79170a04c4571539394f22e1409a8b6ea717010c3458462a6db17cc32353678a6a000a9a1c69f0d4a42ea030c0f300c14c4e03288af0ef220a47b192890aca3d5c01c8531262d4c3e2908002a573103c0f250c58826079285ec6a927dd318e171810e80c301840d69313000601840d692b886c34c3c930406180c2433c00190c5217a3c047ab8f3d1eba0d847ac80650b064d947af8003218a3d5c78084ef18c63d747a093430c521a1c9c98c68a6cb00d434e926111ef4f74236436180de23dc1b08f5ea6c318649a4c571266f)))) (q (q (ReplayFast.packedGroup 6 0x5224a6294e6a9b3030ca6c54e798aa0f9c308879529c3539447354c58c2e5354627853109ba538c47e87d90a4e03641668beea913538462a83e70c221cc439a8613182e5224a6254e5a3ce538e20487b2a9c31cc41f9861729aa1eac62786e10a62537e2049270a9bb0dec20f54db9fca15caa6cc0bf0049535e16e831ea9ab151406386ff2939534e2f98518a9a3219c20f54cf825a0d7a917c3db245e1e52a66c41f299748843cb54c9a5a613daa5cc75906764dc43d854898be252e432188e70a8a52243cb54c789ba13daa62c1270ae5530e30987310c220f9c3cb81270ae617c4321854529110bf61f082fca983214c40a54bf8d66090aa5ec7510f6250fc3c054bb8a621c82a5cc54b0be222ac32184dd0a8a313aa5bc551021d52d63a787b0a96703640f054b1845e442a17ec2fd109a23b43ca54af8d821c8aa56c6ed0f2348a43c854ab8a9a16aaa54c731063d529e1178338a94b0b5c3a8822f0672214c47d88c6a9471d3c3a88c3ea943187c2e88644a93f1374293549da6221462a4dc127063d52663608780a92f23c4a4ac89b0c55524e3a8944b118d52460b882d1291d49c693887b2a91f523c0fd81f114c9523e55d81ef164d52363109218a91707cc0f88c52a9131bb462753918dde489c9c8828487630b5c11783b1290f210c15454858eb2520e16b8f58a903101c2048b02a8ff50841678b26a8431054a10547d8b7218ca8f5c40923d61ec2a3dc6b508e5162606c8527112e22743ec885b103623f40f085890f6951e644c8522a8ef1374a32524f8e9e493a9f4d3e90a4d51ce08b81d2a8e3197c363546fa3e649daa34d3b7278151963d988990a4d517e05981d6a8bb23bc448945989ba13f2a2bc40f01e24342a2ac75123ad51469268794a8971e0ca1fc7d711f550ee92688c6a85b217447f51778b7a45da2abc5570c0550a63ac87b0a817187ca05542181ca4342a06c5d70c2619129bcc4fd26f2075aa05c5c90c894fbe2018751249e49da9f4d20703c14f66423889ca7af1f5c47653799122202a453c8a711fd4c4e35a8476a5a7218c47852ab8d2e08928fec4e50c0547562b9856f23a7013490f4fb1a08a070c7d851cf8d1e1d1c3338700a383012c11151b1825a1d241ae519d8a8e1b3a8c1c68d0449459611282230caa0024122513380f24ad2887c40b072a10da873c19f26f14286346907f8082089a809c4bb2141401e0c690cd104200027e4c07123f93e7e3528236821304241734f7780e2512c0b74f538cf600b43f187e1258a484c459821b10a20f741348f529ecf188c0f440ff81fe473c160940a9ea71a7c02c885127e23cf616b83ff1e771f3442082ac9e6b01d43694ef9805e0664a2e85b0915300aca3a933f2025215601784f1a5920222163c699097a4f6a080c073058d03fe4548ef9281a443c07f8101049a13c402590e6820321544548ef91eee01540809165005e021c3f1928901fe16c48e993130202459407f8685284e439a42ac8a91df204048b2849d2382125c8ce849b261e46c2326c67b005a1a7c02a87e30fc24b1490988b3043621449f882d707ba0a8c1529443106a0a1a278c0ff281a443c4548ef9049a094412a90e722664f5c8e0410181fe04048e0856d23a64fa42b380fe828302cc07c41019eee040425f84f082031a2c98e91ce81ff503488788a91df23ddc02a8fc9005603fc8998251031a020c3f181412512401c080864d0d4a1a7c8c191c100f2508c8d893d9039b00ac24d941a82033ddc4548ef900aa50348878fc9005603fc8998251031a020c3f092130fc64a2411b93f105460a9419481cd22ca10ec42a919d092e3e7ca0d887f21ce19cc27781011e6a23ae023822690bf1a2499941cd9f923ddc0e691c10d16473c3538855285913c679e919c839b03fc89984f1039a4592278c0ff226622a477c8fc90056503488782511eee01540c68083093a19e496441418fc250ac90987e3040e432419580fd0c9e08d4475814089d71a640278226839b1de43be93ef23a504064548ef91f9200aca06910f01fe44cc1288f7700aa063404187e30fde081c13e82931e6a028405e92f109d613c40e6810110bd03fe8ea84351e76503488788a91df23ddc02a8fc92556470407f91b1094a14743f0921310a20a843f192c5005603e47a982d29e773f2442ad07f01ea3cea07fd2ab23825034887869f11523be412a802b1eee01547b380870fc61f843fc921327e20c9c07f80fd02ea475421a885505d20e6a42ac8a91df200ac08d40ff9eee4aac8e088a91df200ac02a940d221e09547b380870fc2484c428820706ca1a7c2da93f1054a03fc8c191cf0d62401c03c859f253503fe0158055010e1f8499387e3087a11b406992f101fa040407f833b10aa16427b3c8a91df200ac02a91cf08fa128c248919d23061ac443d8473200e15ec07e817501061f84a158f66a55722a477c942925a6460ca06910f2876439c12691cf0d4e00ac7bb8055255650840435429a81a443c4548ef92876439c126802b1eee0154a10944f01115086a2787e3251222a477c802b284219cc3459428a877473ca1cc68d266550de02593d6a8671a1478b542f8c4647ea989c8a91df200bc2b49313283550b68ce86c71e7b12b479e400583b600127afc699009e3d7aa14d41b22c94ba603b92e8a84f012c34b83190451) (q (ReplayFast.packedGroup 6 0x5162ab0c73b0e8219c2aafc8c725d618baa8ac4130c4605840f454e989b6134c355929aa987104c0a781e4a91f188c0a881e6914b1d3c233858d0a4a1f64452548b8c4605440f45205880e4812a44c41302ba0792981c56d0a2d44760ef90dd902218ba7e0c40f0f8124c68a68ee3090a45aa476c93503f2242227ec90503f224c2206c497092a3bd21e9d1531da6128c8b1406187a60184a4742ff88125452030c3d3081a0184a4541c59d4e437412a90988283181ca4b930280c30f4c206948911da184c0f88bb700c2137405d860f0de214c427e888f11a252bc5bc406183e2313c2a294c318aa553c62885d70c86539c2f885f311f223ec47e88ff100e212c93f87d911a6206403087310ae607c46278bb707c604440a081d701661464370953716f105060f88c510e9e10242f085df024e305c0a081e10a52160c5bc86cf0d820e0c88f414183b616442ca877b0a42446c882911c80c307c4628874f08122edc03085df038a53a409681e10b2a148417f8fbf220a3f02030c1f1176e0f8ca74812d03c203340a081bb0ae615c404a87431b022de40308c16828304440cf814103ad53a60db811105ff049c60b82ff16f1530e0f885452a9e31445db94c329d2239aa61c61107c607c43ca85d724ee530c60b4061842e0182aacc0250cd61392607c37f06e6303aa7ec1550371536e37892658a6253f2476c40d07a623b4932839303e2315461988c711f247cc42485d72985499647683d3081a185c1c981f118662de43a892652a9e1d8caac86172a9e314409f875116f21b3c360900329b644cc290917eaab32de436786c1232d4996295926491db0f4c206948911da07c45db95590a56151462786f10c1e02ec26e84fd29ca2232aaccc17176e185c1b2954f18a2175c32185f129c61d3c47d87d716f21b3c10b86c129321cc42b78573009a360486f910521c523b61b283d3291255645db8c1718aa2de43c9c73507ca1bbc3c988ed11de213441d82faaabb107caadc80d0f6155660f8840caaaf175c9c755558a8a4e3aaa9c7bb0c89554630893eea6e7231c3a89372aa9f187c2e88642aa47185ca915203a4061ed2aa6c60924ed552e10b83830d8210d485255499136551e29b862aaa570fb43db910eaa3b0fb494555178d822e22a6dc4090eb2545a1e9d51d081a5224a9583d329b555161f48397086d536eaa28bc729c623e447e91f311a62d3436087210e3a14ac3768bc10c2a212491987311746175c09394daaa8b1edc167953b8e261b3ca9f8b4caa7301cc12043d387a654e488782cf2a8a54ec200840517c9551642188fd29c5550e13486f12a8302ec143553f8d82471aa9dc2cf0e2654eaa9ec269045e0aa2a9dc6cf238e1b04a9d8b58aa7354aca7188fd10861edc20482cf2a722ffca9dc2692a6954e647c91f3244d54de360871caa5f1f2c849835aaa071bc463343d3aa5610bc16784330d9e0fa41f683d32a061b048978383184e2f643779227080a544aa81cb8916b21bbc91388ef1076541405d8b830a8a540aa95d52b059e54bca8dc4052a3554d606c82acaa670f8c05d9505106a479ca98c4050f650bfe1ee821707060bfaa97c1f317f954b63498226aa5318443779528aa5707cc5e25529aa261e5aa93c53d24e14fa620284dd01b24fa2a92c0d927b30ab49ec8526a9530444a5455238f6e4a2aa90c60d29c353843cb551f8c1a1e5aa41c75129055476206948903de2a2c20482cf1536546e3d9826901b2480aa8cc0bb28b1545e09f87b52a2b47a40f04845908a0ab241cc07704810a261ee82d706d2085c17c8839051154463498224908b206442242a7845e0a9aa05c61328150bee10b8285075e0bea91dc7512a211036571840d166e522457986ef07ca48ec59382cf16065204913951384d2239c477883f1076234c1548285049e1c72206d48915e60f8c91d8b27081a1edc59a8ae30d820b3ca4087b311fa234ca85c5370e4151fe11286970d261eaa206d23b164e0fb4206947f166a07f4532910f163a1874a85840d24762c9c1f6861d0f4e1cc4201836d297a1b04571547fa47651fc57186cf0d82543638991c6881b48ec598840d11f2543459a8b270f6e185ca058b330e9e51fca88d4810f69543e1678b02aa1b5224579923b164e0b3c378853d290249c2206d48915e602ec91d8b27111e10343db8b350c0e1bc429e9458aa0b09a4143440da9122bcc378923b164e0fb4206861b0f4d1036a448af324762c9c1f692830176103442587312a0a2994a86861703fa2cd2a86d48915e602ec91d8b2707da543459a873110964a0c91d8b2729122bcc206950503fa2992a86c73110964a0c40383ed0f6e1bc405d860f03ae1034a828a65022e542e4588b10aa0b0d948878397163a2c4457182d7042e0bea206c437081a541414355098dde53f2a83c60d260520e64268838aa0b09a4581523ba9122bcc1fe83d72475540e2eb8648aa030f5ca7a54ff8c3e191aa7ec3fd24e153ee20f94f990ca53de8f394b48fbf1f7c47354f587fa491aa76c3f9248d5226a76948907b20ff491dd23b29e94dee11e937aa9eb53cc1c48ae2a9e70ff420f54f18e9e53be1fe87b0a9db52241688b26a923229c2c85489a9220b440f89489157553ae07680b0a913522c2eb9488a9d3479ca73c40929695226a44948aa98b151430a8642a913) (ReplayFast.packedGroup 6 0x38e425e85ef0bfa040c6c5804f0d320a94326825d1b9e4fac2b9464d826e387405284c1194e12f471682a51a2a063c0818d8b0d32013c0e081bf25a200a42548e0700b612fc71c869d08fa06f404487e124264c9cac982390eee15ec69b8e4d00ee36d4750832727d606ec00a42a5826e387405284bd1c5a12fc71c87770ada3932081c1371c3a02942608ca7005212fc71c84bd1c5a040c0e3c7771c99040e081856d1a2904e63be8dce820704dc70e80a50982329c25f8e3904b619ec2548e0700b61a7425e8e2d08fa51d43f087770efa1dc49938e4d1b9e3944ac982390af60bb44648db4814b04dc70e864d2afa0294678807500d2040a052d57d0c9a04dc70e80a51a6e01ac03c8103994e381c248848f0271029690a8def0c9a002409b8e1d02063314653802d0052362c66a86990149040e09b8e1d020603dc6534103a66a04b432680cd00fe01f490a8def0206504caeb4103a66a36d410392151bde193402981371c3a0ee42f781bd01ea357466a817b03b60284041893f0fc61f840e381c303924bc406d8d1502060a94151856d28861eac473879715d14cd6abe92151bde193403d806d1c0e329c248848f1c7238b434586ad266948560de957b026e38746628ca7093a126c09cc1391c713d4e34686ca998b04dc07b8e1c8c9b48543268e39026e38740df81c1037a03dc0788ca71aba33c4662806100aa124424e84a51c0e37bc71692d11b1619ec12d95d9009a34540c380830fc64b1410d82f71ea5485609b80f51c393d5e90a93209ea71594726464d826e387407b8ca7257e381c0de8d5d00c2123c09cd30f1c5904de7ab8cf12bc6576c09b8cd5009204e4257806f2bb104e609b8cd52bb601242218f5719e204e46c58ca7005a01547a995b32bca36d4af080870c9a504c71c4f539eae3d4aaf2c1bf0382083c03d8024abb73d5c67895e30272362c6f7868500763d5c678813719aa03cc653849700aa4ec4ad9c1391b16093412d82571b6a38e4af28dcea6831a1401d8f65a6824c827abc13701d6335209cc13719aa14ac09c4f53abc633c209cc293008e18042f781c101963d5c2894137ab6633c4af581372ba636d209bd5db194e08b47a981392bae1a3409b41399ea60834aed8ca72b6633c429586010bde02cc28c81bf038204e49688def09de2614012804b2bce357209cc02900b2021c3f0932724261f8c10386010bde02cc28c81bd00ea01c47038d37087a1a94750846d027e04e457280b725e13d4eaed8ca7005256cc6c58f651c72128c12d95e91b6a01647a98086abd356cc67895d38572574a7b2d5b319e23d941868db49ecb362caf48def2bd6576c653824d1ec957aeaed95e1abc2329a7b2d5db194e016401495b319e206f404387e124264c9cabd81bd095a130c7038e2d0d4a3a847b2846d046e0c9c69b857b05423ddaaf4d5db194e00a4ad98cf1092e476c43e830d0fd636d402c95dd849a021aaedd5b301da33c2acec1bf03825672ad9c1bf0382577465395e91b6a14847248e07088a1ac403792b3097638e404b8025041a362caed824f2b663572af4d5dd194e4b0472455e783863452af2c50d0d5a17dc2fe807b089e4acc94d84b70b59578e2908e06abc3122c25184971c0e38e4a098deeabbf4fac11483110ae5577603f80cd0c9f02cc29580f8826f4ccc72440db840e1fcc9098237046a036c32781370f89576e04a809b2bb3507c95955d79b6a095471c4de3837a320c6518de300c157560f98b28aba707040de807301cd57465bf81f115cd573e1278002ab9b386412a8da8ab9718441f38796ab9347c42104ce999da122467455c79c16570a672cced092a3392adac1bf038206f403080970136009427ec1bd09fa245e48b81ef129913f60fd84fc91db06f4ada81fb11d9571603d92869c1714847054d8f9b1e096c71e55c38c0217dc2f785fd259557061b183a0ab7f231c8f4930aab7b325c244848d1926326cac58c9ea16f42dc08d55b7ab7a56dc24184991bfd56f66ef8deb091a379aadbd5b71c0556ee32d865d004956263488043098256226a7cd4f1a9556e6334865b0a861c12adbc4811c5156d60de8a0b12a228640f9852f1aa556ce0de893d03de242aa01c6d5280556c60df81c10886010c01255af88fe37aaad6c93503de258aacec20d00820092662c1bf038256749688cc4ab574cfc22655a9831a0bc455455a7a4d616b2ad2c1bf00960c440d7812a998b00a40178cc4ab472ef40f98af0a5434a8438155a1884e567ea7288b8a8e31a1ca388704ab3b00b40148cc09927325c2418c929bc7567424e84a31bc5567664d8495192556563489594ab3701846b055998d624ac2acbc04d272d5656285808aa6b74d6c11b559380b611b2ac8c6912b11563e1a58760ab1b06fc0de859f02cd562e34884bd2b13142c231558580b6095cac2558784a256160cc8088ab07257c0f88a14a83f06fc0e0941eab031a1c26486c6aaff0cb45b048219042020aabec1bd2af701846ae557989621b4a6a7cd4f090635626c8c76d1b214ede1a493b6a84b15ec193805702ea5092abbc59d06b955d61fd84209163186c1f888b09ebf1ae403d8f5eaae70c4c112557181760752ab7c6910d1e15baab6c85310d155ae305947282bf056c0af8024aad3182c42d55678a9a172c2b855658886111c28955638c0e))) (q (ReplayFast.packedGroup 6 0x5940d8864d038e087409b81bd013603dc03084930932386210ec4fd02ca06940d885f70bde06f4ac495b1095e190c03080ed037a1b142e08d3319da076c4af41c790e2360a09bc1371b4104e607684fd02ca04e434386cf0132507c364413989fa05940d881ab0272071cac488c8838f06fc0e084d125a2338209cc1650c9a06942fb85fd036216ac27e81bf038206f410e80612b6e5624968805f027221c424381c68c9b19343fdc6f91a8113f60478164843b06f46a18db11b4a36b4246806082cb08740df81bd0df21fec693806b02ce05941a6834901e636546b88cc109fa361c07b8003194e56343b88d82994f15ec30085f70bde17f46be85a90912019c22893651af11fee3fd821d00da01ac694824f1a6603ec69c47fb997a087430085f70bde17f407984fd199233543fd834d069233442d48451194e132c2e788ed8a2a11f404b8ce91a2a1c1416888ed2b69329e0de806101ee071c65395af1c05334610e8cbd09fa332466a87fb06920d3407986f9037a56344388ce319a2027403080f70086071c249813699a3093c66888710c0217dc2f781bd096a12bc28a8643038e04dc2778629167607bc5674ce39b621dc46de47fb8bee17f4699824f1a52113c2d987fb0b5933560df85f70bfa06f40b28d33049e34a422794310b6533260df81bd02ce34cc1278d29258234e227ec1bf07820f1c0de8687280213f40b386c919921ab41b14cc9874210d469e4cbd8df208740df81bd1a4601ac0b38165069a0d246a084fd0c991be6020810289fb1b3c2fb85fd0976133c2d4421d89fa009c0218041007a00fc66a86570cbe1b54672827d0df21bdc6648cbd1a82352c34280f71aa613bc671821d10464b1c9e8926108fa1b2c6ac4ce399f60ba417b91cf1ac9332607b8009007a00fc02181bd012e018436580ed256656dcae18ce31c163322672c4fd19aa197c32b8d0b01ee002401e803f0082010c0de8d11012e018436580ed19ca4accadb4d0b89fa00f401f804301ee18042f785150e0e17f46b6879b0aed335627e8cd50c02010c2f7803d007e03dc28a804107720f1c6858cf09a2318041dc85f70bde0f1c28a86471a1710d438383a30f360c8a683c6870e09339630085ef0a2a06f40308ce302e633243678ce49993070c6644ce5837a33940ed8a6b0a72299a682c6872775338e6828d0b08fe12546838d110d0e4b7a66ac4fd007a00fc02080430c0217bc07b82d10a2a335432a870119c61e6c45883a299c70ee41e3934a99ab13f401f804107720f1c66a868f269533561dc83c70e024d2c00780112ac20e8a27ec12d0c0217bc07b810301da335404e80f3283e33a467184fd0a2a345438282cd013a507c30085ef09fa14541228d37283e027423e85f7271235849ca95b49a6f17dc2f784452712358447695c30c86382c26781c7000534560df81c12b7513f62fb85ef0bfa131c26295b1095e16ac321820f00be13f43264ce3825a17dc2fe82cf05a210d4122940719e24c9426284af0b56017c9c481c71c16338a678c3b90bde1c1c382868f0f4d33a60df81c10cd219ac0124ce199c2071c671852102723692671cced049e338a670c5f70c0217bc2fe80031afa14846704cd580de01b4076810301ee18042fb85ef0bfa06f404886cf19aa000c6be8d411b0e12240304cd5837a071c326806119d2329c2908e02994f093c2448da490e338a41278dac8c9b350c1278d58838f36a41278e188273380c1278d7a826f35e41278dea82070a54a9640a5814a04dc70e81c7194e12d470384cd1c721a742658e2d08fa06fc0de810310e64c9c11c87711a6e39443be806b1b9e0d340d28164820702940818def0272362c342803b08fa506a0e3c1031bde04e46c586850076029423e92c9038e381c02d81031bde04e46c5803b014a11f409b8e1d010e021412d8e39261e193471642a5a67e51d20e3c1031bde04e46c5803b014a11f409b8e1d096212cc7168e3904b6071c15280890c9b06546ae42a58272362c05281031bde1a1401d847d2591071e09b8e1d00aa193209cc1031bde029423e81371c3a04e400480270082012c6538d15038e381c25884b31c5a38e40c7887110fa1fac28e80851b6a015494382b919e1071e09c8027020637bc052847d026e38740e38e2d099238e433c941b014a04dc70e81c71c5a132471c869d02720104653805b00963454013800908fa06fc0de887310fa4c9c3f595930af602140b8817502ce34da0e3c1390082329c02d804b1a2a009c052847d031e021409c80a50082119408185b509ae1a3465381c70fc104e61529427014a04e471c81371c3a132408188c98bfa17bc2b842a5826e387405281391c72133465384b31c0e040c6f784c91c5a1a3423e8e4d27ee21cc0e3d32706aa50047284139826e387405282a5194e132c71681c7014a04dc70e82a5194e132c71692f302710a960818def0cf21af410680a508fa04dc70e81bf038200bc1528e07088a12c4af280251c5a575c02980791a6e060c27842a5820601fc35e80a508ca135c15295d704ba373cad28d1511923922662c69727d523260818def21961acc15d807704864ee469b832701fe03f40ba93c8854b040c6f78679054919360788cf0854b040c6f780a508fa016c01793b0820704dc70e810301ea3352081c1371c3a02942608ca7097e) (q (ReplayFast.packedGroup 6 0x1fee0de80610a8e1fea64dd2b10149325e00c9358991f4cac93e9320991712fcac84c87919206349e2882298ff1a1480348c98d0a4332438c67926551fd62549590878f4a643cb408b808e2322002c0a5026e022c3fa93ff10e20f1c0028cdf18f31e6c476c4350f750016a0b80050fea4ffc43888ed18f209346dd876d1b7931e66c88d9491db36b41268d8290e31a1c14a81030272011ca03865f0e0a4c942a186ce8feb04dc288c0fb195504e602781028117029409c8693052a022cab980050206013c227c04b0ae904e60458005026e32f46888ca30272113c64f4139811604dc65e8d111946574c63c8005193e04e463f800900f6325cade869d19061fd41508ce8889f113c3b88cb2827306fc2fb85fd037a01dc0a1834928da16a40b7408b826e022c288813919a1144664788711945022e09b810311da00248658cd4800b04dc30085ef01160014643869302060a54023804f0a2a144464d88ed91da328c6458253191d326e64381030012001409b90cb193633566948caa99371a4c9f64c87800a04dc1e38c87191e21c49ff8ca2990f04dc00283c7190e4ffc6684c87826e00141e393ff02710f1e6708c871916092c6474005800a0024081808b026e326c14d82d119aa1a1ca0086cf0d921ab467183c1078e1f0407c85db00e2570266acc9b053600140048103011604dc6538cbc993700140048103011604dc66a8cbd00f601cc6858d8f2b8e326a66accd5000a0024081808b026e18041e583c10bde1a1c07d86cf0d92130c356851501d60b24169843519c732dc66fcd99049a36fa66ac0050012040c04581370382032c6538cbd19931a1c2884ca780e603e2002c08b026e06fc1dc83c10bde0f1c0e08cc9000a040c14a804725a255cc67285110e0a1c1c32f86d50f4e10d407c95d3194e4acc94d85d30b3e1674ae04ca7837a13546f195cd194e122cacd4ca79c0609546d24511a882341a002ccc9011604dc0e081bd000a1b3c36484c30cbe507c6728705059a0a6c013c0e701f100160458137197a001412295c5283e04dc65e95d301f2009c02484d4800b022c09b8cbd2ba6332416680050cbe507c38280c501f100161678137197a022cae983b9078e001407c87c10f761e6c01385db0b9e0e8c94d93450645009e09b8511194d001609b8cbd0116574c10781bf038200142218025009203e2002c137197a083c04581bf03820014012844509aa329a002c137197a505419392e9059a0a84865808b2ba60ee42f7802719ca1c1c3d38569194e11f426a929b0af632ac66a8ced19f2015c04287e1285600140a280fd19bd332604581370caa195c34886870d2634546728cbd048a338c1668cf0997b332465e8ca299cb18042f780c50a29338e1678ca709aa1f042e7929a994f378c6728cd48117338c6938ca70992150c2a3808b199234cc32a8657048a0b3c16687c119e134ce6938ca70992338c0458cc9026e151c2a184bd01ea0ee42f78d33059a0b44122865f283e1c0402885690f821e9a699cd27194e1324671808b199204dc10785470a8612f407a81bf077217bc0e095b90e0a1c1c012865f00a215a412287a7059e1f02045cca70a8e150c2648ce3077217bc349829501161c1c694957326aa1e9a694cdd304ba38f2653cd2719c634a43498103052a012c9878ca71ab2095412e8d431a8e113cab98d690ed63592653c1bd00c21b0c0de8061038206fc96885ef0bfa37ac2428e03194e372cab985769a53349c671930f1992432c6c74ce5837a0184672825b093a35e2672c1bd00c233246f592af090a3392693cce30012040cac58d27261e06f46648cd500f601846728485092237aa693cce30012040c2648d119992363c685c6b305764e22676cd3304b6349a672ce0304b635ea671c137261e328c671854319ca321c1278c8b19d20aec6554ce9826e32ac359938899cb04dc3498295011632aa671c137261e328c64181bd19831b1403048ed91da3302670cce104ae09446b84ce19b3a09346ba4cd59a82096c6ac4cd19b96096c6ba413984ba04e2664ccc91b6209346c34cc984aa096c6b84cc19b9609546ce4cbd9916093c6434ca787820f1c1b2825d04a236c435c943100f621ecabb847892c7380c2428dea91db09741288db090e3096412e8c868273328c12b8d86826f04dc4388139037a01840e392c10d8a38f2328c157036d071e3569262826f21c432886f9026e059436781c690e3194437c8139026e17dc2f7887102ca071c26684c7099e190c30085ef01e6026c04888ec90e332f4036847d0ca21be409c8871194e17dc2f780f712c521c696095d3194e01b423e88710996133c2e7805f2b8e096470c4651826e19449608dd2997b111404b95e4994f01b41678097283e0912328c1370df205946e58687027217dc2f780f71ba64c74328847d0122133c16889638c8621c2328c0f301ee1a1c98e8651098e4c92464c693053a089a438d5b50ff713f4326c1f103e6286227ec1bd043b25440ff8962827304e410e93ff1a85087609b8d4704961fea0e3cd87049636c20b2c16504b2094c6b841659aea093c6ce4139826e351c6ac82590ff504de2fb85fd037a05940d881a509fa04dc107844f2b6216b49ff809b212656dc0309318826f05940d281b10bee17f409c81370d0e12ecad39012826f13f409c84452b3a) (ReplayFast.packedGroup 6 0x2cc28b437bac6630541bd8c38ac670da41b78c1cac6323c43ed8da485fb184417e557d8c220f9cabe8ce4ab6f56dc81a562f8892110c2b7562d8ea2566ab15c74f2c53479c3d655e1abc22192b13c3fd0f6558961eb8284ac4719ec10d428787ae0a1ab10c3f12bce1eaab0fc40903b958761f887430c361eaab0dc6c11b79586620481deac2f1b041bb8dbcac2b1d4492b561388be04a494f56118c32146c2fc8576a4e70ff493952d3abda010418d44fb89f64b4ca83560f8e0e4202b06c6630d5e439c0124eb984a63ae2b05c3f7083958261ed91e2ac0f172c2a6960588a64a7ab01c68f0e0508861108320ac03234c38e4337a9820cdaaf6c31b2bda089aaffc6930e054fe63c693f8abfb15342e5861908a615baafdc65f0e0557e60ae815900494b3e35994149d0718649674e819d1a3a0c1278e80abef1b0c38e55f5914e1632af9d5db10c957c61eb8422abdf2054401819a947728ec51f802491d757b4475831aa36310248f791e7236157b618d8697063d57ae209835a9c170b7470555e984d221123ccc60d0dda1e62af3c31d0d2649f2af2d0ff07a1578e47f881919f157868f38d36abb7479c64d55d984d20a0aaebd2211091574e2768d90ab9f101c15655cd8c32144aae3c62302c207b2ae1c6b50ec1562635b8760aafb203cac44eabaafa0d7274cceab1d32096475955c1ab1a1ca41ae55bd8bf617b42b8556baad63a1480e8255206956ee3e088b0ab731f0494555b7849e40729bdc15326f54b269648b7f071a2b02adad1e72b670ffc90455b18cc619a438655af881e10daad3c377071a2ae2ad2c0130481488e1f39222a72310249c894e2ab3b40ac196903eab371d3c624559189063b52ac6c2dd06b144961f39124a6cb0f9c3089364aa3f02cca8f558991e61e62ac3c1e900e247ea7acc3291eb150a6a148eb8ab0b377472382591b3555f635b8073048955ee3548760aae71afc3905571aae2095c128900caae33a0c1258e80aad755ac12982511d1955ae812825d1d05558e20394b4aac31ee4aa2555b8ef241d27acc3ff065a0a8c7ac5559a1f63ae412b909caa470964806551f8fb63392a6ac6ed18b1534e035816aa97b01b4a0a4e199c3223caa54c6e10a3151d630684f30f2d51ce0048240a8830b5418d54299d52093c77a5125a44621240889124a83f0f6c3ca47678ece35ba9ffc36f16a54fae3899086a7a30e4c328520d87fa0dcc90652f5a45a4bd29e6c7c1207d4f26370879b050a085418e4e398e8638e29e2c3bf053d48369068420a77701242b853b9835207a29d8c6bf0e454e468f481dca36334dc8d881dca7170e2421253658f2e4974672535b8bce534a9acc78d04ea0f4223ac14d08e94d560a394b6a68b18441f3934503a54d2e2e981b8a68b497442453359076202a992c4532acd4c6603b8244a5f70e241b98b749c93186472452f187f60e2cae48cf8a5d30e2457352c987120e2c53f52bb87f20fec584529982be07a2943d1ef2611171e1e283b70796171a397c2e10e5d49f618e831f0096089a92dc8d310d548564d789b30ce1476e3778bcaa39f0b7c0124deb8c32114c6f5856e908b4c242028844a24b1cc41915123824e38e287fc4df09c209ea873c277059143368308003049e40822e3d2410b8e0f4285bc0472021424e91884249ba7374c1915007ab9e43fa7cfc3ef0602496a7aac01b02d5394603682409c9b0ebc1544e4988a6144a056c0ad04f538e622985d90ae938b618083d09c3b044439885749c331f742114e0b88260f42703c0471ea937be09f81dc9bd717e42894de38dda547a6efc6c120f5374e1e2829e9b9f0c1c14f4dcb880e49c26dfc3e7272136f620194bc89e3120c2784dbb888e55626dac0592b0d36c62479584915312644544dad8c2e535264dc4070f651a0e3418c9a9b5314bcab14ca383fa55aa3c9c3830f25324e6518c929b4b0f7ca39451d894a1472019c03323b5042e08593cc9b43170495d4d9d87c635626ccc403285133961f38ce49b2b1a5cab94d9180764f426c7c0671f3d362e24d93f68b6300e42d845a58d6216926c3c06b21cd069e2d081a68fd311143f448cb80ca232a6c1c40f21a13606892876b0ee61dc4891422b8d2608aa6bec3ed2a4535ee263938a9af301ec8494d75809e36026b2c40923de479c6b24d71881e522a6b2cd3703ba1d2409685ac9abb181c29e86309ab3183cab84d438c42175c3224d418c1e108491895709a7b14dc9384d398c160f7c2e181fd0c5e4a14ab54d3788121ec2699c3e70c22201c8f981d329522122694c3f1024e1d0c18f4d2787fa34563a7955b199d3446305862e999f0e2c2124ccd999e33343014d0ba5f60772683c0a1006242da67cc13103b933c631792eb0f6133b60a7841306b133a68fd806099cb18440ea4ce38dfe1ea214ec7671c4d08ae023829d0455143e282850f0c0513c6017867909e21a7401786790b7e23dca0d4249849207a2428c05910a132ce2e285c30b7e31a2657c79b195719043dc4ca3892212746ef4c9b85ee086a288c5111946029464d8cab0d5e32cc6578cb69937326c6554caf8ed6236c6574ce180e2039a288c5110149337e0f88c58991f1a146474cd58d0a00ec66a4c8f8076323a66ac5b105ee3e6a668c6a500ce484c9ad4c9f80761a1499041bf837e07044b889730049))))) (q (q (q (ReplayFast.packedGroup 6 0x186428d50f5ad3253ba757c6130add3a7e1258eae9d3b3a742408e9ea14f17e42f5856ea133187ca554ea7a1323a9c760824b1d694266853825704a24262853d0a7049a43d2b8cc6190add5c5e0368244ada30fa4b688436ae2b1bc45aa57138b8618ca94cc40f253104be09784011c595c463db87a6a3f3184c2e491f8ac7b18443159281109155be45d880723e63394ae580b32c795186ab787010f1a5182b87c3db0c5e33c445d88c523e61f74a0f876f0841526e16e839329355c361ed86ef299657c2b85c71f2e13234c45f5707842e000ab82c63309fe5902939c74f07aa49ccb20570387aa0dfca7d46fb8df61cfc3d557018c4a5bfe3e08ce2adfb16e43c2486184d2218464d56fb8b7218ba422c0d910895be61ef81d2adef01cc97056f58e9e164ab79c40719e138e60938e3889e3016c2784db1805a36c2b62c3d92d895b760fa96dca6ab047c9aa4d438c26350a341c0370d05328e1ef8ca28b4b01e42d242ed806e0bb21d8c3ff0761036e02e80daa907100ca4145898812162217dc3dd05f51f2603887c8878f18241e3552f80f254ba056c3d10cbe02b2b78c40317c54b0e1ec92c2addf07cc0fe8908addb07cc0fe8a58a5db4bb431756d98b3e5b62b75cecb092a3ba2b74c1fd14c15b9e1f181d4ad8b0f8cb62569783fe5a5ab72c21f21295b8e00980090195209e1078826adc336745d652c3a5860752856c11d21595b7e2b2831ea4bb4974a8356dd87f633e2b6dc41707a15b6603c8478adaf1ae43384143828616a2a68c79723e60ff4a6856b9ad6e3b2cb5c8ee8ad5b5ab42bb56d58bf217ac2b956d387e21eaab4cd69911fd5b461de83b306395b3e31996cd89fe1092b65c4f51e155b262ec84d888ab135422184550ce15b1e1fe92eead8b0f9c5df42df8aa20b7a6bfc2e11afd5b0e24e914a9c1706f470556c1833229e2b5fc4490cda198c3b085b2ad7b0f640ea56b7ad6e45542429172ad775adc76596b989063b5ab5bc491093a4502856c55321595ad60ab958cad671a24346831c9a830f8c6a056b18c3a144ab57c5710ae61d14231464b87b255d2124c6b70c960922b56c2c506415aae2e08c50ad5336745785393818a009216fc2df272541fe349907ea15b0b7c856569383e607fcb4956a787f6108ab4dc3112d3535fe39e8d7eab6f56dc807456189d615c418c856e8aaf15842ab55d583fe5752b4bc1f3129957560f98ae0a207201c6ce50f3a2d2462c2488ee0a1bb07fcaea50d383e607fc0fe8a62a12f5a5c1c4837315bd425609180509d6313d45e04e2da1ba0772185c30b1c593a6e0da831103713a66758908f1d36093c12d8e98a11f3ac412e82531d313a6e74d8255211d3ac675890950496095c74c5095a1e6093475f4eb1a14a425c1288ea49d47434c751824f04b63ac2751cea304aa4252869d0d31dd2093488156a58b86170453c56a3878a0edc19156a185be0474087569f82a2174c2d5569d87ae0f6c4da569b858a0c4c2ba51cfa482473c1e85699913618c2910d221084938661ed8e19283d20461fd86311022077ab4bcae106ee2c6ab4ac37315dd5a4e2dc8b2a9eab004c7aa56918a764ec2918cd9d246257c2a7dc3fd29f520dea8288371935356605d86f11ab13c7678e81c31f4d5a3e80791832069599eb0088fc9c9b100c1ee9666866f07bc9858817108608bc7268336ad1b09a4154566396ba598c5ba552987c654a2b45c4eb2a224e7c28b56458bde5914002568995f207bc54856879d8643dc12a9128866f10240f7812f066d4dd699986a726e957be2df81312bde33e2b42cc9b249a378a17ec73505f94dc619d93712b650cde19b930aacc70b5c201966304d223e440988410f6a077419a82a8acc30b5cb3156498d2e1d1a643c02f190d5356a6a8c6086f70dec5ba8b6906ce2dfa7d1d6492cc230727cccfa31f4e093c7cc4137826e0a7ab41d2830505530616b840129815a0630d928aa94f08bc1bb8e4d294d59fe1208e5100ee06cab3ec75116e959ee30d856ea48f0f5c923567987fa0f6c923567790de3662b3ac5bf19361d3c360943fa87e1e12b39d201055559c61349484acdf492c64d54a58e9e495a1b4c369080e529294cc623253159b6367907aacd70f548f15669a55654443d2566784d20ec2b30c4192cc121d609688748e5b1ad439656658e9e46f2b31c26907ba1f32af1c4092bc652d2177d2830f9a0bbc14251dba3b631cc3788bd2a3b71bb48ed4ce387e6338a849c37d21263692b30d64907162abaab6c2d707ee582cab68338acbf0fcc1e8565d8d261c02b2dc45f00a159669189640acaf522c3b156558cca19ac386565387aa5902b28c3d9084549ce9398864ac9f0df49618da4a9730ebc16a94b88fa304d43e8564d8d3e4fc2b18c6112c6159061fe9640ac97188c9ea53cd873a4f32b24c37f070a2b02b23c6e10e391e8e39887a2ac8b1b84a8e56438d5619c23d1c6e10f45571e20995c69ab3541499a8d58ac830dfc210548587fe5212a5cc35b045a0aa2950c3af05d60a0a3e8c4032971045608a81190fa13aae34792a099db530c0a78eab19d958fe3468228855f0e0c5d442ab855e0eb4155524fa49e48cab1ec6e10a2d58eeb0285f9261958c6b1892329bdf10046f756398caa1d1ab1bc25b225d3d760278f5ca98304fc19d94c103b958d63448746ac67) (ReplayFast.packedGroup 6 0x5dc66f68d130b6221cc99397710f161d7c3b0857b069646346d957b7af3a043c3c593d3062206bc8e086730caa1a4c1cf875f069615ec07b97b71bda329471d8db3005e4634440928905264cac27a8cd2af6f32e46e082552ee54dae42b8465021e1e2c2fa85fb1bd238d4bba8e332f6e343c9e986550ebe4dac3b057b788ca1e2c2fd85f511ca36bc2d88873264e46342bd91051c615ec6bcd8dec90af5ea4bd888572f5f1dac9ae97ae90af215cbd457b58f1a4d5abd9c04109964f02bd8d79d1c8e1d24bd297752e954f4e02593d2af5f5dd471957adaf3e38cabd5c5450f715ea6bce8cab1c55215e3a488572e955e9e9ae8e52af4b391cbd1c76b1cc15e76bce84c92f4317b42fd856f2f3f509cade579d81e21a3498e810f2f0317d41e1977799d2358abaec7b91971043ea27810ea6bb19041c7c7890f710b1e2ff85ed0a2a022c289410fa6ba0e3c087972f194a3814247848b2eba386c16385672ebf334c68981c31ab54d761c7810f07765d547ae935d2ebe12442528e010aca1734707949b0ec65ddabafd755077632642468ca10aca1734658949b0ec61dac65a5755aebe32642418c94a6734ce464e84911bf94d76087838f267211f42fa83c326ba12442418c95193a13ac162854501e20b4464291fb215d4d76087838f267211f42fa83c3193237f424e8de109d60b142a280f105a247ec8578d50871f043c23e80f726ba53ac1c7868d263a37cc23f8e20a9d75e04162438fae8e0e3a9aec0f7021e4d7434686992e8e38129aec10f0df203dc020847d0bfe17b411382930a320b14ba386cf1c0942d6702838f9bda11fc70d410f88fa0f342ff85ed079217ec1068445216a0e3ca75804100de4d7437c80f701e603b428c80b1058a0094baa93c12892043a9aed6431bda0b1407b9780871f42d4b21847d26ba37b4162838f2f0317fc2f681392e3a14621c7d35d2c8642d46f685f5088a08342f6878d0bfe0f3c34c872d1c865b5c6d98f5d2f0238ac1c7876d1c810e3e17494270626344c6e6818f04a20e3abc0d35d2c8632ae3c48cab1c8d4d7685a84a3094a1e24bc0979d0ee61dac9ae97751c4638cc6558e60af3b17d4222820d0bda1e342ff83cf0d321cb43c48e351c4a32ac73157818f1637a4bcd97811bed5e6e3b9876b1b865dd46fa54eba16a53ac64a57978ee63242a75d79b2e7542d6222878d0f160834bcb849d216a19c435894eb00de32b2a75d797093a083485a847d09321254a75878b0f1a1114338979b8d6232b2a75c20d088a0f342ff83c90bf6010411394eb01ee385a85ad797093a11f485a57998ef2371a85ad0b500de5d84656423b905e08eabcbd6432f2d53ae9e09449021e0094a6c94eaac8708343469642af2f5d8471f57959b9a17d41e183c91a6a0604abb8db306b209441958a75104a390c3a793d516e520963c586b5104955dea1895771af15e4e6b387791a915e46b928d5aaecf5d9cbc7cdd70eee3722bc6c7191b995e2e01781ceadaf1e343c584452dad5b7e2b396deaf131dd471557878b42518a115c3190455518e3c59462af0b1e2cbc055c38f16570abc1cc9d093e3282bc0c6b50b3a1d7abbfc679093a4ff2bbece0f2ef71ddc70057798ed603fabbbc76b1c215dd63c587892ee94f863f0932727c24632bbac3132c915dce3c5875f0ec215ec1939238aee31abc71f576f8e9e398a998d33115660dcc55d4c0f981e30cc1b68c16aedb1d3c91cd2392319590e3c6878b088a590abb5c18d28395da63c685ff079e17d42f68df71bc2111439657678efa5d963bc8e32aec757fc704573f8ee603fa9aec76b2e7e15946eb48578f1232acb9f482b89ea4caa1c7d35d1056215c1968789071e10643dd8e46abff1e343c495feaec31e349a955ff852a57faa0ec49d2839397602c84450f1a1e2c106973b0ce21a5cbb08e5d0ed216743c585f50bf61d842d65761aec21e2c69a8e431bda39040c08769005e02242ce87e31c564a246c557618f165d847218ded0ed2126c2ce8e2aaec31e2c252849d1bee20946f4575f892212746f0575d9c561244650575b8e9e2fa2baccdfb090a32e24fac74f13e95d5e3c5957aaeab5d546f484951c2d5cceb998ddb1cbb1de472e57338ee65ccabaac499093e3792ba9ce252ea31dcc6e3574f8ee6370a857d0d3215e5d360f781fb16595d2e6ee87731cc55d262cf9132ae635cd4b985747ae8e122424a8de0ae8f37f42418de4ae635cc46e457458efa3802ba1d7251a895d066e280671b3d5cfe3b987711b91431e25c90c6ae7b19543af47178d5e1c5ab9dc78d0f16083422186990ce15ce63b98e58ae6f1a7434f8da6ae6b1df43b88ddaae671dac6eb57318ee638d2b97ce051bda121465246778cf219dc6fa571187da5c421e3c53d0dda0f1ab96c68d052a0892b95c619266f4cdc2bb500d9d02096c12a900cae1f0ff4304970eae530fe421183a905594c061fd9300abd30364af4572787ca1bbc1e3572583d20182b91c3732c155c86310840f03d14646017867d283515e6035803f0af145e6b90972322f2122c8c85723891e12848b857219dde3b9c2438edeaab35564128824b1d513f4617882f31fa15c7e19392131d41577601695dcae3b0a4c27553518052021285bc293216d463635293509e4b03dc0798003231a0864792571ba01e40741268e84ad33)) (q (ReplayFast.packedGroup 6 0x5d8425886bd021e0f0c1e48dd504ba32ec43d957706b234ec6dc8b6f065e3972663d7611c621df46ea4cbb8d6a5ce264ed7750d7a5e943b897ae8ceb040433a97628cf34d7c7064675ac8619d4aff8e3a8ceb57fc33c86748eaf393c3b5978501fd19e6aff97a68ceb38bc3bb979f1c9d0a766f886932f365da20d3c1011bfa590c70d81a7020237f4b218e1b088a1e342ff83cf0bea17b410686970e5a5dd4ba941a79c461dac3bb8e252f0a385a080c1a7058e0a743ab8cbb1c36331c7118d1f020219d48e083112f3104060d387571c421d5c0d381010526332a080c757034e387c13e81011976386c33c829d021e1e3401a84f5105621dc9ab87f11b56095464e80ed130233aa663c78d1c424d5c6d5825504a632749798dc699771d5c0d38e210f1a4d7a3abc78d0eae4d7c3ab8cbb269e330e2908cee99771d5cbda81a7058e347c14e87890e3236dc729825311da37425c5c2c71a3d1d5e0d38101053a0b1c3ab8e3f0d1a347c72584ed0cfa043c7038cd9006a20ac43b887d0fe21fac5c58cad00b602142908cf5061a36e41288dd5286e346c0c38d6297171a347038cd90bfe17d42f685fb214209f407692cb1303028405e4757834e0b1c68f87191c9504060808ded0f1a4d7c6f94101834e379414e85211be6339c0808da304aa03b464a429d834e0a74163878d0f121d5cb2e8df08eaf069c14e8de5058e043c3c4875717122e0c37984f3169a0a4c6634757853a1d5c08781a71bca119426a89810caa1a5c5c58df719765dcc6d14cbb9bea37b49d587792f192e2e14e87572f6126063ab829d1bda2604bcd8df693030a743c6878b041a260433886af1be526060d3829d1bca0b1c4c284f31c0e331a3abc29d034e0b1c3c6878b0f12083434687571bee1aa433889930dda26123abc10f053a1a349f687510e9e48e46d1429d834e0b1c21e810f0f1a1e2c3c4820d053a00e45c5867d0eae1a3465d84ed171e26144c0932b0ce221cc34d86a70d521b8c72c874b0f8d32ee3ab868d171619f414e80390222069c0878cbb2b7a506cbba887310fa371c99387eb1986327402084cf278249ac69788cb1c49330e02d8d009977044433a4757853a04442f685fb0eae1a5c2bb4757971619f414e8039034e0b1c21e810f0f1a1e2c3c4820d1976386c2768b8f130a260499586e30ce221cc34d92131c7e1f1c9a386af1b66390c3ab8ea099772e2c38c869d171619f40d382c7087a043c3c6878b0f1208347038ccb09ea20ac7108b8f130a260443986e30ce21f1c357874b1c492e2e0d382c70f1a1e245c5965d1c3d2e2e14e81112b7a0a7408881a7058e043c2f685fb0aee1a5cbba8cbb1716172c2e48b830a5e2e1a5c5c10f19862e2c3a78b850baa14bc5c84b8b8e9e2e2a661c6970f1a1e2466182950e11330e71d90bd01fd32ee3c687890e02394c6e88e4b0f721dcc7ad936701fd0a760d382c7021e17b42fd8cbb284e15bc14e8cc309de2e0c2ea85371719330e14e8cbb284e17ec2f6856f034e0b1c232810f1a1a330c2768b8309aa1c6466dc0f319a5330e66193d306221a4c8e0829319ad330ea138cdb1a1a375c0458cc29baf37443bc8e3a99b7393c0458cda9a1b012c686868d021e1e343c58789041a13b45c189850b9617543388b8b0d521d3c3dc8e62853b32eca1385fb0bda15bc0d382c7021e0a7470d868d1bae387c9b584f51c0e332a9b5c789170634b62ea87b91c4d0a7665d9427034e388c2fd85ed0ade0b1c0878d1f1c3e0a7466580f31a590a7627a8b830baa0a747138779086a371a6ebc68d0f1a1e243804d2d834e0b1c232810f0f12381c149868d09aa2e245c186f3169920ae01a882a9a3f1e343c4965c9a1b1a34703810319ad330e6618cdb0ef2334a65dc1a71a1a32ec163810f0bda17ec2bb95bd0d2e347c6968d12997713b42778d17011632ea68fcb830b962e2c85e874f1a3d34b63c687890e321c0468b4d2b8d525dca657c5fb0bda15ba11dc7770475069e0d385b52f4108ee3be8dd6834f08ec0d397a9195e1de46e44cafaf52069c11d935d0ef2377242bc0f7194919d62f685fb0aed069e11d88572f3a043c1e183c9034e37b47158dcd1c82390ca138d13007219d471d867d283621cc9938caf1a5636cc128918d194a15ecac74d2b8d2e1e2c087878d041a1adca318d2b0ce217342e5818d124132be0d3979d1c5639043c4869710ae19d471d8ded0bfe17b47038cd30a3613d45c7877f0cef4f5c4244675995e391a0d3c1a70cf219d433b8de91be232bc6fd4d01831a02220d3d7ad0476043c2fa83c31a02509c0d3935d1bf637746908039283621f43f58d2d1972132cbd98ddbae4a35ba696c05b2ed5069ea13869d0476215c087936b1bb6370c6818039283621cc9939741034e518c696857b00ca11b2ba0c69d08ca043c1e183c92e82367c23682550af63244ac7c7632f660d629b5c10f0bea0f0c12e82531a56323426597b32e8534aea138697021e1e343c5820d01ee32d463e81a70d6e518c64086710b9617340bb892084774dacbba823b1a034d74730423ba6d6215c11d88f7a6ba398a1a5c78b0d6e563a11dd36b2f3a043c3c6878b26ba5edcbb8869d2f7a1d7c3b0857b0b420c9c1a588f700ce5eec8c6870f11120a8411d48f79b46340469585b100ca23dabdec6af2f774dacbdcd35d1cb5) (q (ReplayFast.packedGroup 6 0x55bc3174d1b888618ccb1e88bb0e62201c8f9922319ca572c08880b31a2f1b84b084d0d888e110cab285150dc23406059936499eb110c8274ceb888e110c22486190ade573428a87310dc202ccabe4ce7a3e6201c221834390923874911433d86860cf266cc6550cbe1c1266bc6ad2749332e0369446998f01542518086993b015c64e4cbfa4264c9c86293f09957016c0168f64993b00b40c0825701112e2e310864491ef1d0ca4d487b87ca1bbc304879690af07f4b89482ba91a595a3abc68f0f364e1a396c1f103f62962385c67d105516c62d8906b20be122482946978d2e3f5c2c2905a8d2f160c2c08fe08d274b6c2b8467581fa4cba2d8c5b120c2123482845b1893e121c82a456b8c26190a261d5d52ba10876326821c8477142c2b5855b0f36518431c8548821f1b549b7870081df1b0435f8b868117185cb8840478986022c0778e17008e5cec7ae823b1b8e0c4c71187770eda043a11dc7750efa043e71286a91c3503be0238f5d04760c4c2d8869301de0e3c367867881df011c11d85b11eba0c4ca13973b021e130425f84a901de011c25f86930b620e3c33a4693821e011c7ae823b284e0c4c2d88545058a12a425f84c12e7603bc3be8d131ab65c740e18cd281df340c6e68c911b8a5cd435b8d9f0a3a095407746799bba19d63be8e468b6316c42a2823b0986011c7ae83132e760b1425f8e2b2e621abc71845b189860e3c71b423b8986011c34c85ed0bf608ec9e985728477130c02385b1097e08ecbc78dcc8477011c2d884bf098608ec261867484771de411d8e328ceb19d472045b1808e3d741dd83c9063e049c26182c50b6219e4349973101ee130c087869704ba29e40cc97648d2f011cb9d86af19591a4e3c497ab1bb916c602384c30b625cea33cce411b9a19d63bd8e2a8987011c7ae83bb07925b7c0238f5d062619d426186790d26130c33c8c9d11ed1a4e045933a8987011c261930f29d519e6023971d0d324f4cbaf4675808e5cec35797b9008e022c3c48d2d29d5069e717877d1ba10406257921c8117022c023973b027204047258dd10d4e1abcb9f8e3a8203022c02381390a5653acb9d804f198a069c72784c31c76392c357977881df1f84b8f93e08117022c29580472e7653ac07784c70d4e32b2077c0470a5653ac2fa85ed0e16011c295808b29d619d40d3973b0f121ee407786af020119d63c484c52eb90406ba58e468117022c03f852b008e5ceca7581a70b62136435881008b631a9c3548e591c621dd46ea429da7a6514a0d3c0470d32013c2f685fb2bbd022e02387890116130c2ea87b90e32391a080c7191c7d03be3c487b91cb5022e29594eb008f0404b21820d008e38fc222878d0f161ac492f8670808f19d40809643088a022c077810f0f1a1e2c10681a7053a37c471d802f09de335c0238e4b0d6219c434b8e4f0cf236dc12a80590526088c04387e3251216c43bc8d170622374233cc29d0202392c163c07b2195069e077852b058e069c68f8df0834f0404b2180ef0a560b1c655808b005e01fc080964301de14ac0d384db262e21cc909829d0cf2040404586931b6e1a7c02c93f1064e1d4441280fe8d27040410696d70d2e1d5a33cc101011603bc29582c704ba347c6e897750ead069e0809643011603bc29582c7021e2e0c68f8e3b04aa4abc6db410181de14ac1638101034e347c70441a7820237840d38e0501de14ac045807f09aa0b1c087878d09da2e0c12a8da726ae38320d3c10110f5022e04581012c861e3433c408b81de04040458e05053a1c64704408b81de14ac16381a7198e022c68f8ca8853b03bc2958b8a81170404106829d011603bc29582c72f3e1a4c3bb8d1f1c9d1a4e222878d0bfe0f3c2fa85ed041a38bc71986930ed61cb471a408b808203bc29582c7021e17d41e183c9097210c442b808b27825c94a1884ef1a4a30f46a283351ad5022e020810f0bea0f0c25c93c12e4a357c0458cbe998f069c077852b058e32ae68f8e3a834f1114087878d0f1617b42fd820d034e19d471f86b10ce21a5c2b785f5078612e479a88ed99d2356a42bc06f097210c404e93c103620d7233ac71901dd069e222878d0f1608346528cad0d6219c434b8cb10ed61ddc65a9785194103be08081a701de19d442b964301ee326233ac0ef020219d4702887b8d1a1b243538e0c8ceb03bc0d396431bda19d44768dcd04a236cc35c887b2c86571415c8cef00aa0834b6b86971c823734017810f03325042476d64301de391c471c78911d919d607796431bda069c33a88e32eea32ac65748e3805e19f4b21810f1b9a238c6d98059198e38ac6da8ef90fc639049448697284e20ac86c8e071e05331eb21810f07860f2425897950b3e1f2c5c2952f1c8632ee3ac8b6e91c7590c6e6810f041a571435c96d705721a5c6778e4100aa3be443dce2b096221ecbca40ef820203bc6f097611be503be0d388e30202331c0778c991b8a32ecba240ef8f1a03ba663c78d198e03be0779353195903be08785f5078612d43f380ef2eed331ebba81011932383cbbd8cbb821e17d41e197b309965c946a848e3834e040465d8e0d005e0404087878d1c2a5ed46d39737198e37143b98e110d5e1c3c15088e303324d747004cc782025dd49ae977c9977069c65d97752ec2395472d935d0eee38c265dc1a7198e) (ReplayFast.packedGroup 6 0x110c22487430c3615da965d02f1d0a124481a524b8e9e492c69b4dd98cda196c3318dd9088a17642e68a2f0d8e292435f875f0e9e119c8bf525d888e110c37f80c724f548e61f483972a8a0ef416895ec9bb3354c51786630cb611142218dd8a203188cb4f50c58aea158c3a34dd981361b2426b45638886112430d8570835f1e244fc8663088e19b422184490c3615bc2e681270ac606bc524876513c61d541b68dd89e2f110c2248ceb2936049c1f48577043a179c90c4eafa2a613d4795431f85ba0e4418f49fd918e27f2709c8bb111e36a2707c2dd0722102c1ac41418a5e0502484ceaf12a207ec4844ce7888a4174673848320f537e66ce92850c6532de20392ec8fa71f4c916962f196e35b42218df9088a384c0de86630cb6383c2ea806109061b1c7224cb78fa648b422184490aee110c6fc84451c260f040d681a3196e35b42ec84852e491f4e1e483bb008e58bc3e98f17218a110c2248576a18b011c6cd84451c2a0f0c22181ad034606bcbac8ddd1ade0bccb9285d321893c5e19181af06391f4eb1784431bf6011c6cd803b0d02111470a83bb0792198c01180190cda11242bb910105d20c748b4847d0b963c5c3af887310fa398c99387d31196086c69f97a502d60d242678dc1049a32e28b4c7890cc619b48b4914b0b921d7cbb78a28a2d3111470a84430032004404e9758a29724845198a2f03fa33aa880c023002204aa862c6630cda1d7cbb789de9cbf111c2248e5f1cc2180a850ce97049a40aa824c12d0e9216ba7b2d5712e353c0e28a829b0e053b2e975862a9d5f07c40f7891a9cbb0e24a7d4e5999d6293c3a790849cab288c334865b088e112451987010dda029472986029c9f17dc322463f9b4e18fa3fdc6170f12111c22487fa97172e2c0304e23a20214847b44e1f91ce38768f396268ff706f470e463f9c3e1114221863f0a8e134231fcd530cd2198c22384491c461e2430b870d1c9e18fc03087fb1c3918fe8438d610c7d393e6a986690cc61c349b480611a3e345c8324e239aa6281451983d90f761924295854525fa288a70fce230c92151c3248d531c3d388e3db8d53088a110c71184d1146633ac030861326d1388e3db94571c4538c637686ef134d388e6a98547146601846754e1f81e20b3c1688d83137e26844aa80612bd1383630f85aa9c13103ca174d539c1a354c23e8e091472387a6a9ce09092612642408d5308fa111451c80f722d538866758a569c3f11142218e1f2286127c89f4e1f891a121c8a64e1d8c42180a708c4152915383eb7795ac9c1b03dc6a94e099aa611142218ce71c1245048b980f7092a45a2704c0f71c12452c241918a9c13122423f91549aa7110c2228d5319ce37f6b5b848f094a126c8a14df5890212347664df3947e1bb452b4df188861124b3d4d538886111423e86630cb6354cb5d86c71dd1354e32d866308fa11146f884811aa537c632d866308fa110c76584451d8e12343638ecc9b47126476c4d5389321b1c76c4d2fa08a414c2428e8a9a5b10548fd4d1f8cd2198c222870d20b1345e4aa852123d9343630a95648c7f111c22486390c7e180a675cd0d08861114820811319d6339c82384911d0e03dc8214d0d822633ac6738d0d0906121474680f720c134360898ceb19ce11148289055093a03dc744459b8b363432675c11319d633d6222844319ea4104244904699eb11fc24a905499d7044c673c47d1473198c32d86c692071274ac84753a4ba3672399c3932d69164e104820b0f990d0e30894c92b9504ce68f8d531aaa33ac834411399ce044c2ea8d2e8227028c01180190022007c08985ed0bde186451d8cf5026623e405186110cd2198c32d866d118e27e464d89cb068623c43ed8d9d059a4852089c0a319ce34b408988f90b96164a21cc447088618642a18514868719a4331865b0cda541c93b9215244a278a089c4430892368a051c7530c2218c408980a3088622ec40391f32446339442495cb022202cc3988d16822733d408988bb0267201c8f98ce509ea572a089c7530c2218c2051c7530c2218c44818cf50ea6339c21c8443117222ec44a889f100e47cc9118ce51092572c01c870b0d020d0c43988770b6a17642e587f10e66249c51c8113026602f405080a30a4d36e630c962e99eb1d4c6dc878f0f7233d26dccdb919ea110c31c863f1a9a352c9164de58222488a6dcc44320853436331866d0ebd1d4e6738de50a6e1d4c2958d0c99d718f431b922c8ea736e429b85cb0baa33ac47c8593a60a2922099c0b50dd21f143e3813308d61d4c2c94de58baa36e2686ca3f0c3234326ebc3fd0841371e2228443089215d42b887310bce1e043c387490b7e16a45244db98a5636ae221844509a2369e331865b0d91346e279904899d70f9c40391f328ea33921a1c80723e60d0a673cda7145e346c3088ce7117618c42958ceb0a5e288a6d1cda30add369e68d8d2f888611243098d2f1b4715c469dc73102224d12697c44308923aba68dc5b51a36288c1f38de311ce23c43ed8d9d1342479c64d82cd137d34b62218449100e47cc911884902221cc42bb4d1f8c8235b46974d1b9a3e14ac6968d2f1a3628ba697c6410c6a18ec6b7922c9a5b14ac2f78d2d145e19046b64d2d8c22110c224862f2c7a22ec3988807244604442bb4d1f8c22110c6868615145e)))) (q (q (ReplayFast.packedGroup 6 0x89a268c65b002227d4268822700051346334865b0e0a27d431e8da713ea56c426891948f3b0a042cdc0f31e4d134626884450886369c26a89f52b6210d488d825912de0a040798f2889a3110c334865b0e0a27d46d39193088a029468684d10fa636fc8cd879d245a10d488c87730b3603fa686c9f5048e1ee46864dbf8ef210d488c463d8022110c00f919f01963abc31e8f2a9a1b19a432d87052205324e3788dca93eb091c29b811292c71ee488747d38f12091c3dc95b11cb518f614089a6848f56c4334865b0c7e091c3db863d0c6e190416887031a1a38c40528e4b2459091e16882470c2e196cad886150cd21c2471891d087a710a421782cf1b7d091e649861f048e27d4331866d0ebe397a123c2470c7e258c3e9808b0ff6198c00c80112a5617540309217013a0f4a722c48909463b1a123c63f1926187c2fb89630fa6022c1f687fb0f12198c32d8023003200447228e552a560e440b38229048e175490b809d19ea25fc4908955145240340988fdc9cab198c336875f13ea4232722cc930c3e1f4c1f686630cda10dc205876913ea56c48424c938c8e258e3e98d7d0dc21fec3c4863f0a5618d491681330c7e151c987806101ee111422185111926258a3e9c6630c7e396431a87d30baa485c9ab84450032004422185451caa02747d08e4524593966ad8932f0cd2198c32d80110cda007c323861f0ebe3964781870105a2032c7188f3703863f2a781c6690cb6111c2218f031a194d5e2eb863ea677031c28a532f8c7e175c334865b05a21c0c997863f0cc6008c008866d025617243af82272da20e444fa80ff1c621514686532f8ad218fa98bc5311b95397ead891d687a7110c1e947d38fa6397a980c373292549f607295c6a4bb14bc2998a22a42b15a418d515388064bba769ced322a63b7a696c0e51a593c3e27784ed1e1d45c61fd95f0a2a7120c77a4f178cd2196c78b8704a207467c718ce3113721bc45225063888e110cb4c40a3814628ca4a0c1f3128139166498e44a087410cb6590629fa75c2c31949f58ea227d26a8c445088610368a99171090646621e9ca19081a0f4a4d9c6690cb61c14b0e89b29a9b11142218d5b1a9a120c6a84fa1aeaa5cba6acc3e31ab13c5e30e87029d7f0f6c6f149358c1624d2759c131149d33d667a84450886410c828848320c137ce675893a9b7f19a400f83d105a209ea673c60b07b24c02524ca491425295e2218ce7209d29262338a04943311142218a191262120c517c4911d9128662228443227e240c8b549f988ce148a27fc4ff0841278e88188ba93b324844eb85c3126b07f449a49b393b236744ca498f8c5651bc45d49358c5a4a146514677872210da27ecceb12d1066e08b819a887302ccb7342fd8b8616e449641af8a625172089c1130cee2862089c419087208740d78a5707fa044c21c81fb109224d447389b323ce36fa0d7c2fd13c610e40fd8dd91269044e17e89e30832044c331866d0e6213f452b83f1131e27e44d9875f0f8229243d3874f0bce3f4c90c81ae9367111431181512a2a5afa4c7c419043a10e227ec445088613f44fc898f0bb2026c26b498f89fa28bc4c789b307b6184429a937c931f28bc3348663088a110c1668711131e14d4361917d22be465424280f71de527e66f9843889fb10e427e89f91be707ec49a49f985fa278c39886630cb6448c36344fd8f1e37cc0088023003e006451d860d07b61cc417e89e308721e5c47987dd03f624d478b89f907ee0dcc20f42fd89fa295c39a84fd14ae1844089837f05fa0eac91744fd8872106432684fd043a0f541bf8eb30c4653ec5244eb38f12186c9164dd783a6201c4338dd6883b0fe420e4dd9824e4b6a6dfd4b5149128fe29894589397387443244398cee28646758a5707b2044c33486630cb6008c00c80110cda007c4e588670872201c90a81d324ba183c51d49cb884a0e244c744398cee28641ec8113088e110c433886b100e234c0e981d11b3a18140598a3f0a36145421c86e10a564ec451746779d6610d42178dbf139619dc4f183df022619a4331865b004600446ec4eb39b7e19dc4f186690cc6196c387898f0d920e0c710c6c12251376638882d1131e08a44d9821704d23e841d8812b221e27e26e3d5db11cd36fe4c78dbf0cd2198c32d86c90d821c348e34dbf8cee278c4c783830cb6004411486630d921b0421a82cb214a085c4d946778cee263a3b2c2691b7d19de33b8663003209141c889f9282a091436086630cb61b2416784352962272a122c6630cb6006400882cf048a0b4436482271d3119de00c80110cee027409392db0f7248e233bc6c1013624d41c6809b126a044c331865b004600643368677099e172c5248dc713f205ac3b281351d7d371e1f482dd07223e9c168856924f919de331865b088a110c07b86c909a1044e98b81110886376408985750e62263c49a838d022e278c96d8a570cee371a089cdd9126a045c4f180110032388404e932f1432044496d8a5708fa133c08981c31d653afe3aa90029d67295c0088019013a19a432d80f305a21c0c21c8e311e5d38864c78dd9126a04447598187022e38844f14eb39b4e376449a838d1d7e198c00c811713c64cbc50c839113f25054759822f059e272a997cdd9126a07ec0888e21a5b6388218fc3e9063d4c5e360898ea5b7) (q (ReplayFast.packedGroup 6 0x7f452d40118886044c2248011088a261431980a30b6a354c4aa8909100a0064223811123b9028e4a8894b003318cc4c284430226087400c85cd024e354c2b180a292a300442218113043a53bc47f889b1a21252e3a48951130a1d444f7894b13a1257664d91e92611254631984450032055c2e685ae9297110c0898011043a0f544a84633930a110c0898449043a004400c863312aa25742e092732e1e252c6ec89688c6700441fe8443022608744bf94ef23d623ec47f927f1136264c4ca8cf10c66177c290858c932b110c2dc81129327110c0898011130a0ff410e8a290b82264c678497f930a1d3c514844302261704008821d132618bc46287dd1172479c8b88c9b12fe26b24c2c9851327110c3058112930b00442218113043a261429596c6930b00441fe8443022608746d585b525d925fe16689c48cdb0f54a6e4449803211249ab81128893004410e8ceb07b2182c22480190c5e22e446291e70fba19b44fe892129de5904209814f06ca1d249d989e48cdb0044224860b043a18bc45d880723ba04441ec80190ac64b6c2ec85cd0cda28a44ef89518a665c12336c0110892182c10e86638c5e22e48f394f0889316d46a981bd043a00441ec8ceb0b7211243c4861b1be2158c91687430222188c4ef965923b9112610e8019088a11245279101014519361ec97228c7f18bc46284fd8fba594210ec443043a0042221c63f0bae006210ec1ff0225004600c897f088600442228449043a440450984fd0226198c336875f0f8216e4b324443803217644bf421d80222544acf801112a225fc27e81130032026c2228443043a174c2698543141619346ae421d92fe13f40088a13022600442dc821d1a2125fe00c8011140a354c4bf85d7022525fe0088a051aa6006433184450cda18942e68a130ebe1d3c52487c1231125e607294c292e7170c1c589218c165b34317491b87fa4bfa486d3cf117524268f791e710b24124a7748e187b623823fdc53f0cb73b2c64d41338c4634b200cc011121a246c0898019140a24840fd863f19d604cc51987fb1a2e347a00cc91b022618fc331890d0cb61b1c22284430032353467a8d4f0c7618d491640199236044c00880190ff6242200cc91b022618fc331890d0cb61b1c00887bb003218d429a8d50803318fc2e480190c2645a4916491b8c4a25cc48d80110f82295a4b9c011121a281449082010b8625cc3058d390c5e275c45d880723ba044496d497380221894ad8893b8f86421a486c4fd00221f0408995b1210e198c32d86c9002256c448682012a7e25e2486d5b12a7e243227ec5d50c7d008e2f685f50c8d00660088023003206f40b389091be633ac27e8eb31a4524b63f18927a5125dfa48dc01103fe07f448d401185a20042488d3b92b5d1f4e2dc862a8f3b102c4b9466987224b6217ec40725dd091e76588c681d304440e940118022091c089866901d207f4488879d0022091c08996ef0c1607f417e479d822607f4305852b0f3a489c37788ef11e2224444d862b0b6a354c8a585432a32249a17ec247022606f400880e90a561f4c30d922d0c460bf449689358c564bac9824669848e044c074852b002219a4305893b117222ec8f38807126a2444651899525b604440e983a50f6524d612381130c1603a429580110cd224ec45d88070c36110c22483e32dce074c05981110aee4b6c49a854320c627643cd8a56926b19a430583e303a604442b185b51b3a26cc49a8926927703a429582470c62044a334c60b0cd2196c3818ceb137224ec4bf880711765c4a4bfcd9d2dce2914059906292e70e449d9496f881233e24a0d429049a096c8854861a142406a413c10b07a11b2e12e82591d51111e32d866d088643121e9c3e3048b101c430401fa4ee16e4a4b401181d214ac223844301ee0b3c07a83d3086a0044122896f12e6372c37086f124f62612008c3d3086a00640118011003e0b3c41380e901ee196c113852b0cd2198c38189411d323a9c36585431c610f4e00c80230022007c167882701d203dc32d82270a561f4c33186c907a625bc4b989411b960fb437086f10f5226121e9c0230cda3a6465e8395072e0b9c1e9494192de264c4b984d18dde372a074c4d101d225fc331865b088a110c07986c909a91e760fe893a8eaf14847a640e989a225fc07489a10eae02cc1238113088e110c30583e319d60754519880b2d6220ec3709505059e26fa3abc79d01d2134412381132b62111422384430892018497b8537231e45bc0fe89211ae228a42c0929f1b7257348d081270ead1e7607489a109a225fc2da80b3048e044c30583e30f3a075440388bb048e18bc089479d848e044cad886630cda01840fe89211ae214dc3af8a290e9e4682074c0e914721e7450c40e989a225fc0748d530cc6196c00886cb27821e744a0497f888e110c28a8f170a2d250667a8247022656c495c89410d8646523cec2470a66044a31ec5c30c5d1346123811309a2497426886630cb61b34334865b0e0a18f42689193088a45b4221914f0906196c01180190022007c1678827044e401c4bf463d93ea134437089a70022196c11380030f3a18f42168247022600446a98a1919ea4f0407681e50d8625024fac4d114711e76268879d1432269e4d086f114451e76221914d13ea000c3ce89a709ea166a4fac65b0022) (ReplayFast.packedGroup 6 0x93c24689a082c7071c70a83571972058c244859c82c7058c1aa834b1b8208fc0e389ac86af058c1aa834b1b8208fc0e38e150922269a1aac23f038e38542fa85fb1cc60d5465c849106ae34fc2d9858b17090d5e0e38e1506aa32e42488e63047e0d5c6e08679064e5db233cc1c71c2a12440238d9b005a1a7433d86792eda1d54350959326524c82350c27d0d7a5e9424880471b3600b434e867b087a08143c487550e9a564c44092c52832086c37482e91d56394a33cc7890ea2310a1abc1c71c2a058c1a484910ea22dba1aac1c71c2a03b407b8968847f071c70a8163008e366c2fa83c3049e096c6e08cb901da01b40d880f7013a389c6b791fb276e1224b9241c7808e366c11f83551c8e093c0e34355847e25fc2f685fb0d56485c2bb85ed0bf64e742b9423f86aa38dc1ab823f1c8e1aac9ce423f86aa38dc1ab823f1cc61594bd1435786aa38dc1ab86790d42220c69f46a18bea0f0c0968dda8cf3389c1ab8dfb047e398c3c687890cf2337438b8b8309da394c14d87091a0a1a8238bc3570cf2337411f8e630f1a17fc2f687890a260a6c6828e470ed6580c73046a18d1e5e9233cce271bf6011c6cd878d0bfe17b43c480b309de255428a8c8f04fa242438443579bf60d5c723849d092a32e42cec0f71c4d0d5e6fd83551c6e0d5c65c8497261e389a1abc6ab06aa38dc2f685fb00de512490b857686ab08fc73185f507860f242fd85b506aa37ec1ab8d3f0b5a16146bc8dc106c60cd461f84990936391c8098cb886af08fc7318771257a391a1aac23f06aa1aac1ab44778ee2398a1abc3571cc50d5611f8e6306aa0d5e3b88e4686ab1e343c5868b192e4aca11fc5f507861f2c6ed823f1c8e5e1471b86b51e321e343c5806f192e32e4345849b1bf508fe35a823f08ee32e211fc7cb1a7e058cbc28e37008e366c016825b00ae060c25280890fc2484c1a595c31b820c9cb2641c7a55e37020b1c1631bba071cbab8e630ede1dd473089b31c6d071e6ee80470f160eec3c483c91c8e19e43bc974b1c6e39843b086551329058e11f83551c2a35e40b18e470cf25d2c2ce8e3682c708fc10783551c2a5b5c35c81631bba011c6cd81c71972095c01683c307921a243458e611bf64ef441192c71b1638dc35096d906b90d56008823f041e1e343c583551c8e1ab43b4867086ab119411f8ddd008e366c0e38cb904ae00b43c585f507860f242fd84910cf60d5469f835d193a1f8c96288e51326086a1aac23f06ae5d2a11fc3271bba011c6cd81c71972095c01683c3079237041ad83590f9638547508829105a4b149e193bd1b62398471b89930b42086c85e867b1c8d058e6ee80471b36071c65c8257005a0f0c1e48355064e1c5c11f8dc106b2058c03c8e151d4220a441692c527864ef46d88e611c6e42f44c996231c8d08fe1aa8ddd008e366c0e38cb904ae1e343c585f5078601cc03d8077047e08f40f68e15192e1da4723849119d2221e5ac895d15c51da66ee80471b36071c65c825707760f24344868b2d663984bac82f316c91c5e1e183c906b601dc1ae43559bba011c6cd81c71972095c2fa85fb06aa01ec03b8e151a7e1c5c73185b3065e162c5b947178f1656221aac3551cc61c5cae18e148e2f0d547318dc11bba011c6cd81c71972095c3c68769105a363c15087171cb51da66e086a506aa398c6ee80471b36071c65c8257005a1e2c9e192c71b6238dc4438e61277a207c90990c91a7e16843b486af1cb5221e2b297571bf65dfc72343559b82014c6ee80471b36071c65c8257005a0234414882d258a221c9de8e61137e01e470a835512a126fe6ee80471b36071c65c8257005a3704029808d105a4f0c69f89b98302020a1aaccb906aa5d642b28e369367011c3c583bb0f120f2490a9634932b48549c34993808e366c17982f11cc215a469041c781ee37740238995038e5614723974b1366264c6e049b393661df471b49b3886226b670a89a79cb626863579772838f00444ca8ddd008e366c3c6878b0bda17ec0e38dc1049625ec4a889a11cc61aa433886890d1615ba4d0cdc11bba268470a89511a56398a4a8c3c307921d241ad9322838f03cc0e38950934337741e183c9284610c469f835d1cc60cbc5b749959c4e37740238d9b0bfe0f0c2f683c9132637041258995134237ec249847f1c6e3854a1184311a0a34fc1ae8e631ca6144c19784ed16e126867138993132a37740238d9b1b82092c2ff85ed1af6268471b84871c2a3414079851893431a2c6ee80471b360eec1e183c90ace1594228926b06363f4469f835d1cc60cbc5b049959c8e122424f8e151c6e10c4ba54993a582396a4bfc0471b3625fc6ee958504ae092c65c8dc100da071c079944919ae03dc4a88e371bf6124c713497f808e366c4bf8cb904b626163678e4692ff511c03780f700d238544b4ce270a4233da4aacdfb1ca6011c6cd83cd0bfe0eec2f68cdd053e146c1408eb092a3394c71380471b360f342ff83bb0bda146466e829f09e60a045e0494b8a9a17242b740a38146568c0f88af892131c1c34885148c67004406093928ac7158c7ea8e8502ea3e1a2b1cf811cda05cc73c4449889229dc1bf8a7288930e141c58b62888f29640f88a76888b00bcad58086888700349da421d83760cfc0da4113a1ba337c59d40a383e607fc578401983e6))) (q (ReplayFast.packedGroup 6 0x9261a58067035a0cb407680cd038e069c1e18d45190a35244a891eb1ad62b8c4158a790ef206346b3856919f9071e1a58067035a0cb40d38163071e175c2fa83c319d229e40fd8b7901da0b3c3898cad032637520d6c355035a4b040769780835b0d2c1ae835505ea058c03381a7038e06b412497872e65092602383c907760c6c2fa83c303665c946928aa9190a05d467e41c7808e0f241dd831b255e1af43c585f507861e249ae87470aca19cc32a868f038e4e8498c9724838f011c2fa83c3079e0184ac38249038e35dc3b98d96838f17b42ff8513038e37146f08c9918fe34220e3c1c72f2e32d20e3c7891956071c17b8e4a879f355438c8d5e86bb0d2c03381a705ea0d542b485f507865e4c030958704925cca1aac2f502c60d2c03381a7255e1af41aa935d26710d561e183c900da08ec22880f7047d0bde3c691b885eb058c03381a7255e083c35e83cd0bfe0f242fd82bb05724d7417b806d01e65124bc080b105ea08fa17bd3392f010bd600884510086147a11dc72906ba09020e7c02d00ae02220d3c1a700ce0d2c0e7878b0bea17ec4729730839f4abc0d341c78dde540a0d3c0670696058c02383cd079e0eec1e4832d039e069c1aa82f505ee071c2d08c89194232c424c8c950d2a15b411d93db063631f46548c77053e129a2d0c047079a17fc1e783bb0bea17b41e485fb094a12746c28e331bd21a542b6823b27b60c6c6878e2f053e3334253c2f105022d1a17bcdc9094a324217acc8d094a36ba0e3c04707920eec398831d065a0f0c0e38c8919420bcc24682f519321f2c1ac8c8106562d820e3c04707920eec398831d065a12942488d851c0200b417b93bd038e207c3e59213115e34c20d3c1630f121ee4033834b065a129c3c48b890f1a17d42f686430a8a2e0c37681a70e02474c3478cae894f019c1a58047094e0cb602385a1065a35da2d0c04704b2094c6b944a787760f2418d8b650b4206b2218d3130b55073e033834b008e0eec2f68789079217ec21881cf0af20c6c25397308b431e2c2f687890bf61d1c34a8570894f4e142b841cf894e0cb4023878d0f1216846e48daf1a6222bc4149289258a2334687856d1bd200ec64f827d2c0638bc0e78f248b430f24023878b07761e243be85a106364e0cade45a18bea0f0c2b68dc309325c946a444a7808e35dc3be8d8488630d2cbb38066865b09641278d9e85ef37241798e32838f0f241e1835b1b9236bc0e38e3485eb32d40238c8919220f0c1e48c8d06b6071e125957e80cf1b3c03341ad808e06b46bb8d9305ea33fa0d6cd1d05e60bdc68140a78d0e1c0a046c06d2891019e00880471b120d2c6e681630f1a1e2c1e183c900ce329412b802d014e36cc02c81ad038e10c4721835b065a02344ba8829258a4ef472084a70ce21ac471f44a78f122ddc0238d89005a19cc34793210dde38ea218c78b07860f243e586b506b21d820dbc359268506b61a58dcd02c6019c0538db3008e3624652825712a2390c3c6926d1c7d029e2fa83c3014e5e4465280a7038e06b46f68497093606dc70d41ad841e5b5c6e68d350302015c0238d89005a095c34a8e4110424ef2053cdcd014e1f2c6bc859f2f12390a053c077041e011c6c48ca5005a373412b8e0500b6071c053817101121f8c94492c5277a39040d68ded0d0a4ff20d6c0470f160eec3c483c90ada1a5418d8746814f37340e38ca5035a029a0e3ce05194a123c0e381b7a6ba38aa0d6c0471b1237341dd83c9035a15b418e8e4105e62aa40cc85671c5506b60238d891b9a0eec1e4831b2b52344a053c011194a381402d80471b12095c2fa83c31bda3e846438d13020e06b46698045004a356c0538ce8835b011c6c48257035a00cc0788e1a806700cc99f9408835b17d41e188ec80cf0d2c2fa83c3035a06dc03380ed21e203dc9578043047e23b2033c0471b1237346d9824b277e003401f80431a2637b4464881f24264c9c21894d3094e390c04680670eea38148638e2a894f15ec3e585a11c0a38ac240918c886337340238d891b66092c1e183c9064e0d6c75087cb1c0906de0d680471b120d2c6e683bb07860f2469a81b705d20c7418d856d007e37b4878868500760d646d9824b00c6086c40f9213011a230c72195c31c0906de69a81ad008e36241a58dcd0bfe17d41e185ed079206dc17982f11c82344c2b6803f1bda43c41ac8db3065603dc07680f31c3633bc0f68d5b19a614540ed84ef163d06de0d6834b036e4b0471f41b79a6a37341e183c906b236cc1958aa502fa356a0d6cd5b035a067c68981c319b506b61e18d5b0bea5c940f48d35069603dc70d80471b1237341dd85ed07921a846f681ad1c56190c0db86290ada0c7472082f30cf22c5a0d6c34b01ee356c2fa83c303d25c943508e1b008e36246e683bb079206b418d8d1305e210c470280ed198510c62da8d3500fe37341e183c908ca10c42538e4306ba222c19791e729c62c32350cd351c36011c6c48dcd07760f0c1e4844b092608fc7158431035a390c1ae831b1a260cbc1788b0d0cf3076c0768cee8b671bbc592459d80325a2223bc0592bb90d5e2b3832286ab5e0c25184a51c2d0d2e4718162847f5d1c85a41c7a672386c652848b1c09058e4c28e5b038e38540b18e370f1617d42fd823f1b8223940b184771c6d08fe23b80471b36) (q (ReplayFast.packedGroup 6 0x24166f2832291d308441098d611ac60f420b3c16708322712437c26911d2489a415c1fb03e224123c6c5ef1c9d19e607b864886371514457416790de0ff433786650ebe083c109867906ca0dfc1af835b025a059c1d98413063625244ee81f1296a47a4b0f431b8426083418d467987fa19e452586af296a24dc480948d0fba2594366c1f1084919e61fe866f0cca1d7c1ec84190cba083c0078213041a18444eb8929136619e496187310e6a044405989dd06420c8c1c983b307de261c1b189a91a8220ac3c6909f0d9a0bca494c1fb03e224a4a46895893af0f64a7d486f90de0dcc1c4897493a31eec6a1486f87fa21bca5a88c713e121be1fe83d910dd27163dd940a937f07d497849b987de0a7a4cbd59d21190c6e093831a91cb23944cb49b58c12507a4d9d5d7084126be2e1955e935b47ccaa649a78b862696304862e934304448fc499587ca0f1a4c9c3db078d261616b824492ff09a4996496983ee56fa476c8ed136a1bb44d249558a8e4e524a8c93d127f07cc4c549098cca197436448ed8dde1bc452048e58dde27ea471c5c12359235652986ef135d233620783ed24812326b4b958282d305a40c58195032e39b20b4c1691d7a0624737416982d2061c7d248c3918623240bd81871f0523264618e6f02e639ea461c18b032a05fc7344167841e005c010821302ce57ac0b5480d901a237a0b1c1631a5d22be30a949c85e740347409025049a4052178d01b207e0bc4179934491170f7c0fd964e9057248c51a8d27140d209e20882c8904b14c4a4f48218e8642c23f6c6ab28d51fa66fa8ec68f97103c31095872e42360c0de878907da35f43db84370566209a3e4d5c903b91e363098453252a17542fc85708e2f004c00487168f17119c8bb4769a07a40cc3b890348e9b18841e74747826216ec716472f882a03940f2472987ae53ea38bc62106b203840f347098b7618ba374c6c91d311aceaed88b88d5f0ff40fd8d148d430f6ca6584228cf30f646eb46738ae6565c2b74671a3de21622fdc1fb07aa1844b2740118c42434400881e88b8f151c3244033892e00ca04cc02d049a01647ab93f08127026404980248b6313ac83f85168b430c842759610839f05d40e7451f80ea4ad2283c5171aea000a282c3db2d4d129e9118d0719c911d630f87fc879f18542a28646879305240a9863287871acc15d833d048500460088fc88777004494c438f8022473a1aec0112bf10d66008847486ab00442e3415f8022057a1a5c01125450cce00894d8865b00443e442f780223faa17ac01126c50a9600893068547004433840258022009214ec4972ba5092602b89b8839b4acc32f84e4838f14848ba40db858a138428385f309ce13ac13e8f5d039a159c0e3824908a20b7c968805300da01bc034901f1e123e247eb81e71e8e081c01880fd014202f43f680db0f8a0a8c422893e8493073416285010a0a1b3c12482c509c214042838f5d2e920b7c17b92d0839b17e41628f5d039a0a7490d81270626514a14ec699054a504c82981cd1d120bd416285070a0241442508a79053a03e4186901e85eb063c0cc8f8927a640ba152c1cd058a138428085070c02013c7ae869905ea4f4c093812125a20cb48298e890b620a94b60902e865b0b14280850705ef01d407c42f5802207342f982c50a0215ac26f85070c0217e40278f5d0d32011c106945306261cf490d867105ea3d7c358956b20da5a945c385c514fd0bd674485b1054a05b453c41cd80220b1427085f91eba013c34c820d0d9e073404e802505be42b40d2913305ea40ba0e6c1cd00de0bd6829877d20a9071e16284e10a0217e47ae82f508a20b7c968806f20b21b3c0e342f58022159416284df0a02141c30085f91eba013c34c8047041a1b3c15287e91ebe1cbc33886b105ea3a4c74642f5a04e095483a42a5808e3a2482a825d04aa40bc80f8ca725390a7611682c509c217e40278f5d0d320a9417a829d28263a24128902f286e3314a2942f5841a0bd40379055263a416217ac011013a009416f90ad22661b3c82a42a5802208b427085f9041a1af4129829d039a027401282df215a0694899902e853b55ac662829c839b01bc81792f30539071e0e382c509c21414283860109d63d74228856705be4b44029806f00d20734124d05120aa1c6482b41cd840e139c13e843d039a3f747a58f8f04923c320e6c43d040e139c13e8253039a3d247858f8b1fb20926050823f806203f486a41cd808e14847a28f9f057e1c4a0e3c2c509c23d740e3845105be4b44037806d00d2407c81085211e85071e16284df1eba1a640e3856d27a61b420e3c011041a514c979873d0ce24d1c35788d5204906de0378332835b012c7b141a7854a07320b1c1631d12120474341638936123c820406782c60d2c03381a7035a06dc9ae81c72e92071c1e183c906b2209411f85650492389424a8df68493092424a975084931594ba7423f838e0f0c1e48359104a5cca0e3c3c926721af411f856500860f0c9e083592e661e243dc8f5b0ec506de12481c70696019c0d6832d0bea0f0c1e48d451a9247ec17a8ae311fe102440c81dd025a06da17ac34b00ce06b41968249038e17d41e18d451a9247ec4a88d3715c509260e3834b00ce06b419681a70b6a1e245c48249170e182431788b923ce35146a489510f59) (ReplayFast.packedGroup 6 0x2243f187e1211a4b1499384350436564c11c82e90d2e0bb48148349073506de838806920f23e54263901911b606dc82d877d207a42342608435110a22241da882f06ce1fe47f081a528ce0e848148327049e3a823fcc0650b06516c193809b07410d9e83884c72032236c0db905b00d241e43be903d098222141da88810ff2423421a8f95006e010c84f8fe10d2e16bc07e806502f2516c6288b850236093c1b344c180d241e434e804304723f8484f84c101da419c519c5211e9d28069579028836f06dc358908491b701a483c849f0a8303dc83344c780d241e483886f325e60e3e3bb908881b7236c8464073a55e416a034d40f0d1601a40398e9480fb1a2c039c4c700f901a603480730d16036c7a790670a4228ca039c0691e9e01cc7f0807920b6078e04f868b01b712fc03ed31d210901ce7ca9071031e01a403f812d036a01fc83880732032036c814807d049a1aac2568a79274e128483340db9e9e1ab403d93a720b6027e290906680e7002403f90b700e601f435693a701f101ce85b810308ca1aac256928f274e036c87c40699f2a027c038806900ea01cc7f08e9520b640a40ba802b281e41c42a0848f14764cf48c6409f813e503c838409f9ad635a451c9019259a416c5009029009e3e540768e950056063c2478103216e4044b1f80ff1e2609f4148828b14761f8c3f087ef264e463434b8a4120ce13cc84280bd0582027c07381e3071d290625f86ce947701640424a3994720c348144a399472416c2568f35210928e651a80f120cd28d60768e95049a122c07584771e261f8c84292c50582500c10c80fe94674b3482d4a29a6664212511c5650ef31de484444b5a0ce12d48424a1b8efa41c250cd0710efa1ddc81e908925e640641279029142b4b0484246f38efa40f22a0c07100ea1a5a27dc6f309f514262a095cc8a03118c28485010aaa180a509c49b1df105ae006800902d50cbe07e832f02ee0512396c3e524421e5a223c44703de1cb45704a0f8afe216a505c3d903f2219443391ef100e21640bc81d2940f101ca94436787aa0d9a410c5cd104106b602381ac940b123c6fa4903892a240a500c04727c900861f9802088eb172423a4669881619a24a5c613129527f6267808c91ef0fc447b46fb8c3a1bea1aac3bf06a91f9e0239090896b12d43f349fb808e3632177c3dd05dd27d63c492f4866f0ffc19b49f187fe529a1d5c3ab29711ade35b960c914b16f4452436786ce55b24f7c3dd2ce120460fc881093cb0ffca9e49df83f6424a4eec3a7254127660238f9e93af101c90149cd808e4a72185c04706150f361b2908e86ab0f341aa49c7a9ca219227fc4ff0c5d254694388b8927f1e24b2f493d8a42416248bc5470bb64da2415c82b122d221e4bb81f112791c3e2a385db0c91059649f842d0cca24fc32e88870d920fb43c4866b041e0844109820d07a20b3c21a870f02ca38f2443c3ed0f1219ac33282110426221c4a883d1059e257e3878d6092a310b449f4887927e1edc4438950927f221c1f687890cd61974108821312be0f442f785f71ada5914168951d0e0a24f41e7893e92bf257c167866b0cca1c3c32e89a98d9254fa4bac22f2229257e167866b0cca1c3c205866f12be25d24d0c373101a48224c5c37329f5257e3b094548e2b1c54a98402184220834010494587e60a7a49bc365084923361b9897486c7083c10987490ea21d3c4f48a0f02ae10441b14827841e08444134887837a1e2446640218dfe0a7a007c66b0cca44ec21683b30cba083c108820d059a0084007829f01e603d406388871f82232449b86c905e524de4648977127a262c4d48982910f199432e820f041a221c20992e5126e26ec4bb89e9045e426c75b825b0d92442249bc6650cba083c337820d02ce185c9b486c90ec224dc74c897506e61d4489b493783520e82443c6650cba221c36481670c2e24dc83e90650e3241d2443c9bb129a281c06c85311edd003e4d08021059a19ac332913b085a0fd40078887119225144dd92111299251637083d908462194433886d23de47cc44d95cb128a4c244af89c18c16109a4a2c9cd0dfe2512491c53719cd221e44386e1041e083449181671376253450d80d92b963da47b088ef049e5802491c6e10cca197437f87a10d92248c4a4c937041e08348139017049e41d2491ca0702c714c4938400f93420b3421683f50cca1974107800f002e083429580f7138219042a2854724c6118c959816300c237f44438ea31d3a37d4756824f1db1221e491897682c7199400b92b31292058c44349c1919225244bb893d19ce262a4d9c3d90c1e074a4a2c9c7128a27044d4c53d19cd268614d86e100420b343358665227610b41fa89a10a5649c24d0c4130dc20fd410780f9134226ec4bb89e9193634f411788f924e2285471191f30a6a14c487e95cb1402281c25c8dad1435268637083f51246589c47e88d32a6d248e370892280430b3421683f50766084400b820d003a033407680eb01e20a7c37080e7082600844bb89239a7a49944c589830dfe059a010c021137627a464d822f2ce5008601081670f7d00864a481fb03fe1b8437f87a124ca003c00b8021003a28ec49185d726d12526332820f041a25224c3c6c112b3599ca714949a80e0bca49bc3d9105607c4aa7893d1cba2562494c7311341)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x14c11c80fe80a7150437c9019210a00e483c803f00a642243bb90710972416c290934f1e9d014e36a8001209a013c347908d0f3649d4380827d09ce323a027c03f007241e4029902904aa3a5450c84b90996013a029c03920f2014c80c825b142a3a52029c4c7007241e46b48d6b002600240368e9504ba40f494b8053252e088c11383010caa195c95b824304f60cf201fc03920f20004826803f1d2a249c01f8e95007241e46b48d6b105201cc12e825504b640f48149019210a432c04f8013001252fc94b86db0679036e02c8057205251b47f0409f807241e415082bb10a240a2039c7e300e6416c8428001209a00fc74a802f1e6a4fec7a740738fc60004826803f1d2a00bc02d8086807f01cc01f905a80e728040399019013e1be407f409f807208e483c4073807241e401f905b00e603fc38c84b480e700e483c824f007e416c03780732112036c84240738002413401c90790eee335483894491f2900fe01f8540807300e474a86cf099a12ec027d06720b600fe29080ed1e9d00e6000904d0072126c24b804f20e100e601c9029000241340399085007e3e5404f94392031027e02c8685049a069a01fd08500e600fc81e8039205250dc80c885f000241348448d8b10fa1fac23b408986265cb203ec0f11e9d01ce8429071007240a40399019261e419c1268001209a1a9c07d933301fe1b3c32b829d096e21cc668905a80e71a34514404fa61e419a01fc03920520164000904d005e094401f804f105220b494493c31b6a0224838818d1f2a15a49fb9088807f00fc80c8001209a11f4242905b0d563d4a027c0392052094402c8001209a00bc9d1803f20320004826802f009e416c0398fe1284601e483892bf1b16419c844807d0cfa03fcb9683191f2a21fc85b84ef1e2501f6000904d2656436427684ef1f2a03fc1158f1280e700fc80c80392052094402c8001209a0cac11a82a1210a500c07f870b216e3c4a027c039205209446c782a1009e03fca019084809f00048c8904c807f0004826803f009e1f8c9449432809f00e481480590002413401f8251005e021a01fc03920520944000904d005e11f4242849b20b641c435594231fc2485c84493bd10464f0c124403980e6013c50a8e950002413401f8f9500720c347a7805500fa1f8c944809e80fb513c042404f942a3a5401f8f95031a05d481e850d1fc100fe039803f0d5a000482681ad1d2a013c26484b320e2416c34b805b0a1a4c6481e807d14264b74844404f809e4c3c838404f807e15ec6bc86ad0d2e013c98c41ad807e15ec4fe84cd202641c42bc8696807f00fca1b901900e606b474a84cd199506b6000904d007614347f08057013e21f43f5930f20e2126c0c18084813f0004826930f27ea41c46c5908880e7419c02796f72b8a01ca01fc6cf007e3a5481e8d6908fa027c82d84b700f6571483881ad00fa40641868001209a1a1474a81991e9e015442a409f807e3a5481e86ad08ca013cb7b92e12632090c7a78fe12912060404f84c9037216bc54f80d914d101f66b48d6b04ae406402590112c7e0adc1838270809f0aec842403f841e01b401f92e1009e15e408384cd0976009406f906700e728cc82d404f80da4b8435694bd2182013c26684bb20ce073c82d404f80da4b846b487e7203227f48388001209a0b340398465090216bc5c28c23042e2f0a000c04f20f2000403e8e948003000402790790ace06dc80c943720e240f42b6877b211106de0279079036e504c82d41b7809e41e40db824d03c506de0279079036e078e814830d03c63d3a0e7c30d146506de000804f20f2159c838848f009a06dc83393e719163c4c07f867f050232aa0dbc04f20f2148451a8f4e80d31a649e9404f800215b4844804f0eee41c2027c567000306dc000903d00d2288c83c400180d241e4000869d0982416a000cd691ad6086c81480012032013c34c9297044e014e14583c32109000610d9029036e00dc74a806920f2096c0004037808613140d890f08003000402990888003086c81481b700d241e47ca8683103e50ac000822908fa124482d946d286235e4a128fe080033e5434188232786081410d9029006e3a540e78001211a3f840b8843528cd086e103821b203201a483c824f058e00dc74a8f9500a642243418823278611da029c565036d00de7ca8037036e010c262856501da06c4228809d01e625f48448f4f1fc2014c7898683014219d2163c21b203206dc0349079058e08a674a804304510b1e23e806920f206dc02c84910946416c83382c7001255e484242c78fea03fc163828101ea3c4a176c59708f10b1e0349079049e3e5401b81b71ad235ac459881f242608dc15090850d621c4423986570b321402114c47d0362027407b806f20ce122482d421b809e1a641138d690452276408180ff036e01a410d9078847303dc38c90668437423438c90670c8210aa0dbc06920f241c41c7903d06ce01a483c823920b60e3c81e84c120e206dc74a8f95005619ec12d82c72052016428e82ed0fc61f8409692c5242606d410d93f105d20c9c1ce843521190b1e11c82c720b5131e865908489831a7c81482c7858e42121c7c069143641e211cd07100d241e4379806920f23e5483881b71d2a08e41b3d019009e33141c7423986ca016c34e8465031e1294015867b04b6) (ReplayFast.packedGroup 6 0x12a442444b58c2a4a9a259c09b036912a63b68d3688f3255430f8a4d29ce24043ee847901b2273c16682cf136e28740f8917088f3539c47e87d9087a10fc2944471a5ce0772057c5471eb502ae2ea843b08f212d42598a4d0c3e184c2a680af08e212a46f38de92ace180c055820e895312a49ca40af8baa187c309854d087610f470094ab1bfe450430181550296114c22d8dbb015702bc05584c8899b17542e344b1888210fc25844cba85a1eca264c547013603e2263c5d5271d130637695ca89771bb41a144b5927212ce220843f0c2212c642e88ff29c511de23b83c0866b110421e843f10b60cd223cc441087a1d3c2c68477a4fe23eca7343bb888210f4098858e866b22841dd4099866a0262232c7310f0d11562e196ce885744bc77a825122150f361e69163090a46021e6c49d092245221e4c8c108910f0e21f844110b50f062ef83bb8e9e16321cec619268a212408888f12a3e4d221c7c72111ea538a1b3c37306f20db4553429d8c2e1eaa124c24905390d8e310823903d10d761eb841e834f18249f7403b8076069a1acc3fd07b65c3c30484210eea1deca2894ee8697053ca6181b301ba038410743339dfa44dc1289112865b03cc195c27701610c1e025963e85ef031c9ad42bd842e405a036c68f0dae06b2002c00500d90a9600287168127001404942a3800a0f22008c005002109c60028632849f00141dd4243800a115211cc00506b908a600283588427001435b4211800a27d20afc00502bd083e002834a841b00141994205800a0cb20e7c00505ed071600282a4835b00141514025800a0092097c1f7025d069ea1986851f35059e30485c10a66263a0b2c7550001050e2e192fe814b07140529107049a3bc2052c25b049e3ad2007c0cd240900163358665001e0b3c38880a5000a0814052866b0cca003c167871105a219744b681650e06050c4c84005814a19ac332800f059e1c44168865d02ca1c0c8e88005034e2642002c00f05a2197433581650e0603cc07b80a50cca083c33788ed02ce14642f98647000a10a4205840f11ca08a43b08996800b03dc0b380a5001e0b440b288ed01e6197433587030a3217cc32385ff000a03b4107820d248247ec2178229207e406c125902a82cf003c16881650c3223b2002c65d0cd61c0c2f78004814b19ac332800f059e1c44168865d086a10cc2168165039e1c0c052821101ee03cc0b380052481059e32e866b0e06083c2ff8167035902964c8896d0dde0294725924084231974332820f041a1ba2002c601000a059e28c88ec804302ccb1d40178dde14dc30491f6801f005cb2a866b0cba003c01087bb2d3a1c0c8f191d102ce07fc46a4021801e005cb1389010fba0ff4b2a820f041a008488a90ed0422092c46682d312da209caf880e5110d08461ec841e80431f0400780172c4e24043ee83fd05a65084010896d110e57c2010c7c1001e0b4ca1086650cba1b2430b80172caa008407b8948826f0dbc20f4021841e08341e6801d87b253d2007c0172c4e5954332865d059a1b2400e878907e6008400782132482090c079813680430084107820d222a43b48e3824f1306499429886e1234603d4138401d8cca197436489010fba083c10687bb222a43b48e3824f132225c41ed88df0d7e0e2c3be897b121617648db4017acaa199432e80170f7626a44bb4017acaa005c1f883f313a6266c332865d041a25dc36486c1042e437a00bc7892caa199400b866f003a08e40e7924111d206f410888c9105603c4073954f06c61d7c72b4239acaa005c00e83f50f6623f44218239129a0af44dd80e701b20c047be800f13350af6b2a86650cba19bc15e882712ee1b243b089e90d821d448e2430181b20b1e13495ce84735954332866f082a104c3b089e90ea208e48eb4211841e08440de83c119e6253416480d913750a767878f0684e3084410689448043031c01042138cd619941088213001e0b3449f81bd110e257a124d0431e1e346a09bc211041a0ee409b4239885a08e2121c20f041a242465e4239801e0b4a11ad55921f642ac1268ec4845741ec127902a8453235411481f3128508a646a86ef03e62592113c24b2215086e89790fb049e42aa102c20f041a4454876824d1dfd078e4a09429213a095487241cf8bda17bc92041b78dda18341fe86a0835b27ec6db824b1ba1069e377896c82871bbc8e840fb8f86420206dc37f245d027e1b994ec80fb15342e485ac80e713ac227406d86964aa202bd4310285014e30e87aa809f173c9d7403f8e9e52d42df943e807313bc23f8d9127ba232a000c03920f20004826803f093a3a5424a8540807f0004826803920f2014c74a802f00da419c03e903d007e1f8c94488712f16498427380ff1e26423414d87070f361de201fc0390002014c01f806d09b61354833904d1d2a00bc0279079198e3d3c03a807300b240a435c805680fb014c74a8039007e000403684d501b6413483c892d00e70004029904d1d2a00bc027808680db000482680531d2a00bc027806d20b6016c043803920f20004029904d125a3a52036c07d007e12c4838803920f2000482680531d2a5dfc0298e95009e00e483c8001209a01544548f950eee422443e87eb280a507478981990306011481e8fe1198a51b480c84772051015e02b929b0b3e3f82029c03920f2)) (q (ReplayFast.packedGroup 6 0x188c4b0458f815618cc52a858f07be0f8c4f08699136118ce220843f0c65163e36a80ab0cba163c52a465d81561b5421e843f0f6623f447f87d90a4614ac29a8a2d0fb6114c30c843b087a0744059865d2292145cacc91668dab02ac204840712c204cc4e445018a0227da1e1c43d087e382406683c28a53033429446b98bb21ade04d84530a86136a358c3d903e204fc3e4468583e24c2233fc6d7251519ee3b687948ceb045c1c2922a8bdb150cb1d41ed8c46057c0f6451d88a6150c853851489f71bbc39644f9819a132e1349204899305840ab890687870f0c44b852888e3110421e84708977038406e802488ef0384a4443bb8e9e0eea238c4030eb217b21ddc3850f0502ae1dd80ab088210f425d874f08e2280c2de84ca88e302ac25d84c909f211c423b44f9888210fc308833510b616f447c867488e3132425d874f08e202ac220843d01161cc427c952b0ec6000403085bd0b1a227c46e86bf0efd13e627c85bd0b7e247a27cc74f088210f4265c58d24fe23ec3d64477897602ac21e8a3112ce16f423b8334899312ec2389721025a19ac28e861124fe23ec26485d70f965084ab189ce899318146c180cd0c4202ac220843f26d21ab429588a5146112ee25d8471146e1854264895b0996175c27b44cb88e20eec50884c912b61f2c5268611099513de2a29368899311c405584a9144d12ee30784fb09ee13e433d867f08e2183c27d867b0c26188426493690d5a14ac25d8a4c8cff11c40558a270c1e110421e843f12b6216c44b852d0a4a036416589c28cf713ec0558441087e0cd4335885b0b7a04b447c97210ceb539c4a944f988e202ac4d584f9133d13ee23883bb0156280c50884f98b7a0cd227bc0bb0c1e11c421d84f709f21884b9086ad025a19ac526856b0a5613ea335c441087e228c28e44f98176183c0558441087e13e419a85e50b7a203c0308d9c89f3183c23880ab0876110421f8a27115a224429684f889ef183c2388441087e16d4264833512b6175c49585e503de19d2264c5b50c1e5c8409684c90997508423884b1864e270a238c5c908e112a621e843f0a6a12a2238c4710c3e0eec25894c5141112c61dd84710962253ca8a89eb080619aa258c3bb08e2187c20494c50cd62822238c6b108e2139c30f843b088210fc33d86b709621bb427b88ab111912c605584cb08e2187c35686bf0cfe171449c868509611ade30f86ad0d6211c405584bb14611ac629884708ceb203c6ce447188e2502a319d2230c224f2a238c61f298a1edc26580ab1442290c33a86bf0cfe02ac51085c50c661a9c204847111f204b469b874900f919fe21d843d0cfd12c625889668a83150438d463392ae35c449244cb8c3e18cc26546ad8c2e1edc32244cb8cf602ac265467b8c0a19d432244cb887a10fc1e184cb112e0fd42948523019a14d46744675877619d43db860f141119d6308860f148518ce30f94c48b1f184426544c9888210f42c743bb89920eea257c5451eb50eee055867514420eec2578060877702ac33a8a21077623e431994c50c42187c4a98a2707f652d2319c5b50776219c0558633199e289c2e8891e877702ac33a8a210776254c257c621298a16d4319867a877702ac25785b50776247c2e88633144d12be05586751442110421f94c50c3e289c257927302ca216c48f89d513da184447b8a308d4f47cc40392231252212203ec61f00f91a76107802508be15c234cc7430585132629a843d087e132234bc473256a195400484628bdf16f42f74685a91e05449ea854d0b2f16ac35a8324864f110421f859682cb0c9c0b2467fa08a41aca099052877716d405583bb0cf7172451343bb87764be4b6e467587fa19ae21e843f0a6251e43d9454190c6235a280c441087e50b46cc44cb888210fc26544bb887610fc25d40ab8a8e14042a084190a8e19bc05583fd12b618cc332866b0b6a04b4483809b03720d9400e466f8b9e013c9c086488cd716fc3194665a96a229c28e465d88a64c94afe81110f3658cc0e8463387fa17ba0b2c76302c917be220843d0e9e17b6afa94b4873b114c1ce87311bd6429c3708d01261915062ca85408b5f101c2ccc53128c9165ea168c9a8b1f0f0c450858e8a8302ac2cb89670c22151c2a045978b2e13363db84cc8b2f02ac4a785958a8e14022a0c0ab088210fc7ad895b10ba1d3c47f87ac8a0318849ca40ab8156185c21e843f099a1edc2a385010a82013c50894e311f623f493f87d90a3a076c2944541815613343db8501096228242a385d529c647b49c888f9019a04b440385411232026c6d680f9036a2674059811107c607422a0c0ab099a1edc28085470c2e578c0278a108a0307c4280451d888210f43a785948a0302ac30b8547009e4e4409694e312021f748b884b10baa140404d89370371140648087dd11fe206420485011b5a333c4874501924a33e451b44b1887a10fc25844c9a8f2589a258c531095351e4a714479888210f43ac859488e3110421f8470815702ac25484b108f22932258c5470962181402744afadba16fc40a927f077512a625480aa88f310f42df847708f112a62ea8441087e07bc30888ab10b62014409922319ca07bcb0f8111087610f40bc81751f62414c2578e8a88f3110421f85bf10b622841dd40ab815611e4220843f0c2222ac42d88e711f2) (q (ReplayFast.packedGroup 6 0x1de430596c68d670f64b05462d923e1de43168bf10c161aca316c607123e1de42e1862d1172479ca8a885e8d67170c359862c924b0fc43a087a4923f2a6455e87790c0e0bf248cc3d711bd1de60ff89192a2a1de40fb8b011652170c303865a8ef32af454c877914c524660fe891890bf217c3d9491990be189455e8a9909ba51943bc80cd14c6188c8fd83b30f8234f437086ed2d022b0a48ac5c3048d24461b98a96921f45bc8ca848322a107b6a9c81ec921736048d44677881619da453c607114d07b6ae395a503d9242629f82fc81331a8c04c47ff8ffe3fca483c6cb1de923c62fe83d08f431e8437b91fc91db1364269868b266523a632c926683db571ca3981ec91af235c2b848e58d6a50d246dc5710ae6235e39f846291ab09cc0584783a43e15b43d546df8c361f9c3d586df0389094e00182531d760934877425384ae3a7a113d5b7044e094ca914227a02a092c812421b8436089c1298259213910ae21587831d8a095487d4227844e4392466d0612062094c810416d82da39ac74281911d150d8632a8360919718243038ad0919318243038c049183129424c8ec8915b101c58048a98a6e0bf2453c53d05f922964a884269043186c41048a3824e581a450c1212c0919fe26e852f0a49084633f8210913f57f469d9606910f16b42d481550da5032622f80c90a2d165e0a886230b2e4eb2442c043009a06d21b3c88706ce2212443c36707160dfc552488595620e14606488186f22db243fc5e921710f161e28dce8f071e0c215421f843e0c8a380d3590e0121c64988903145e44fa42fc4072de121767ae90c30add0f361e68ed290ab1174b8c485184ea0a7a282c7dd0a09209e0aa8826905f1d444f8482d8d82542a415c6090c565c2491b4827829600923bcc40501b2163a049c5d3004a024ca7e446d8ef2220423648238b8214cc3154815ace6326a3ffc1751f551fe61ea837f29e91fd61c5837f15590ed63058478800f0ed40034279859209e438247e78dfa1bdc0d647db8ea230da38fc6f10e3d1f3e20192708f970f7c0ea47c78c0e11e23e2c6591fcd1c5e2eb856a8dab0fe436a46538e2e194a3cac6c12cd9069e0d38be88f0f1d445d8478384ba3ae2148c28b05220f42253c7512eb502ae05584a6822b02ac08a40078156001a3bec0ab0f89194e05586528ef302aca0c472d81561f1a38bc0ab0f9d1c46066812d25c91bce35f87848493092482146e983063f8a36dc6111b491b561fb8be8802f0f9400b466b8cd6406a0a1c3fd028519ae21a900e88830e4422046658ea22c82328c75106e655721b7c36f29e9036e39a80da8c670b746764605aa72090403b92b88bdf1b041c745e5801e530a2c7c52f28ed0eb606c9309240e2092143d2310de202ec6ce83ad266a0a1a280c53f2ae513ee1fe91df19351326310840f07da1edc3e589110d5912c6361872089530e2c27d44558716115223cc5372d8d11c629b9726819f0174067823f900e47cc11f442190ca22e44738421134a1dec4da423f81560f9c308922303aa378c11f444187d20b74699843c8233587c08c9618887f278c6ae41458c16568208cc0ab0e6a0174b189233268a23c407e81190fb6051467292ad0ffd10f640988f91a6e587c21dc749025a1e7219ac6bf0a6a1c82193c61904e2117c9a442bd819a523a055c0ab0c160af4220843f2ad222ec21342bd8156182c0ff843b066a0af419343358876103c21d80ab0c16110421f9569066a10f447c948b118e27cc4bc84b0887b0cd40558441087e55a447c88c7087607f448a951512550cd6055860b0b720cd221dc0ab03e607fc4a78441087e55a447c82cf1936251a193c32713790af6220843f015655a445081fd03fe2464397813312f204b4508847913d505960fd8cce815702ac15e893302ca285c1e1c1fb07b20e2c91f43c183e2478a15ec0ab02ca285c1ec83fd131a0e2415e920f015625840b28a1702e20ff48f394ef296a1d243a88a4713ee1324b2542bd8156059450b898d0712072e1ec81f1247d07260f8895c82cb02ac4c681cb015607243088a550c1e28f41e0893302ca0b3c4e48c9b11fa234c302882113c20fb42e686c106d21c7439089f70dc214ac0ab865100a606e40799302839702ac16789c90392184452a860502ca0f04499882113c20e544fb83691319072621f84410156217447f82cf193627220b2c1650156291c1e08933066a19ac2da85bd025a28b404d81b9072a14020b2c0ab148e0f0449986110c1e295451e81650396072415e89f7080611c433285ef0b6a04b409f8a2d12c2026c2298543081e079407094e8857b02ac1e0893311ee278416782d1139226c44c6956304d2085cb4188f882cb02ac523861114aa1d3c3078a3d07da1bec1e0893302ca00044fb88f7059e278416884ab1362089415e898c878302ac220843f078228f430785e5103610ec52383c312c207bc98482cf139110ee05583c1147a183c2df8334878302ac21e843b148e1d3c2df87ad066a229c1e0443b8156186421d858f0c6604440de932512c212a4516465d816652a221dc0ab087607bc4b0840f02660f0c3118e0903d2561c0e480dd02b60094138845f0e263c82319c0ab0c32163c0888117264a2784516863314aa18441e184a912c118ce0558619264a28b42a687890e8658742bb84a90a1e) (ReplayFast.packedGroup 6 0x149e5699421153d11aea718469a49a13021fbc3f70ef10eae3a483aa828711a42358652826b07f429381350eaa064400386250f8222c4305870902864a1431e4527826a064400383b518ad10864b287ac826b04d421085bb081e1d3c29b87ad128623ec47e85e10bbe49fc3ec85910a4e04b406681e48877186c3a19620884307f400381910c16170c31788b923ce326c1678c00826b064400384210876064438f85bb1262177caf18135163d10ee59c8969188910863aa81910e3e10ec30584210e1222e445d91e7100e326c4948b050596256a21dc1910e3e001c305843b16711d560fe875492cb552447f49618b7622ae29b89348eab182c00381910eaa22ac38488b923ce366445d896112e22594b048c3492e325cc62d4965a3e6201c0de8c9b10f6582431e8bf117720b7491283ef008e1d1a4b0c191000e22ac38488b923ce259464d896092cb1c2445d91f31172479c1688c9b10f60b3c5cc48ab98e222ac23c8c56915711c41688bc88eab182c0c8875508421c2459e88b91176479c8f98c9b244e2c1457a82cb12c91d563058191000e2ce40b6843b18ad198e20087551a1504d66cc81351155050e3318143185125b664d8bf092c30b3c6024931884224c221dc4090b86557c69c8cf11c5a311421d8c28883b47c41eb841c83370df40cd495387de382a4a6c3c7177d1d1e8f988072249080613b8200832306443a346638b76198a0a1c3d5028522ae3ac94908ecf253445f47478e8e16ec33dc6070cf5161e26e87ad0a46161c42d47478c0e001c3a3853d03fa10fc17e8bbb059a2fca3a3c00703fa181c29e82fd087e0b3c1688b9a8cf714bc31588b923ce22543d684dd0a46161c455442188121d1a018c74f2de5001e30580310ece001c4a984791579001e3b3895300622af400381f90266299a1acc3db07fa5c3c1ac842110ce479c8f9867b29dd2436304970c82db0f6430583fb02da18bc27f890d1c5918f66d28c188063001c3b3895300620394ae3862512c218f24b3cc5b08e22ee2018c9530c4a001c3b3896112ca10244a98625000e1d9c4b0860b006118f6305863d118a1f742e1955f199e30d24b2c97316512586099811292bf247c940887a92b72bd41f181d302221d0c18f4119a466239c8f78118926326bc58f49299b4a2c4a3e3c8c717591d9e3b386231a5a001a3b3c95321a624a43b389530f8e298a446c6f10a7a181c6d4888d111e479c45d88d10f5a18ac3b8871a925324a44a990d28ce30ff4af8420188224d320c8c53d0401061606f80e3004905b61ec819102da55d440281850ce106468ee83d902da0644aba476792a6434c4b0876712be24c23b3c96112a61d9c86989319aba434c45d88072d520e2c4ad4767800e10444b0895321a618943b387c1126235b44ab82dd12ca0fc415ac3d1056a421a4b2c8b912ca0d948d84965918a1f7445d91f3100e5b146ce957509822efa4b0c2cd000d257e86986070c7a22ec40385c32b7e5b841c58607025e18bc45d88c5100e1f7421296e092b7434c2e186070c5e22ec40389132d51255e1d1903f089311241c0939a92a70b3c003494d91a652ba17dc84b25060bbc17d493183ee24c24a4c8c7164924c6303863c8e3f07f44a9404587c602ec378853d126220f4a824007808a1c7c00381fd1539001e38f8007129a38240668949193623f442182c7129d25364a6871f008a254e0f98a6692a30364902494f85a22a324a6c71f008a07dc29b8c9b11fa234c91b8ae48e3f1c7c02280070a7a2534a8a8e09019a07f454b840328ed2536022871f129207cc52e494983fa01124a3c269080a1374a9249318c0e525238fc007008a24c4312853d193623f4469871f05a216724a2c53d1925250e76587ac928313ac8e085709273101cb30416182c21e72022c04511522a7429b97131172479ca7188c7160a54545f348a98c1622a249bc53725dd24ce06e824e9263001c704892d819a163a022c0450c4a1ee49f5492b8b82170c532424984921392110c7450252088236ec6ed0de22a4a25ec6ed0de22bea022c0450c4a14bc2a4871320c9057e1c2819a808b14bc02286dd02be170c38980f520da3f4c78884bd09ea412a36ec0451242001a124c6dd07a1011602282490b86057e303815f11723572124c5cb20bd057e8f38c9b2b422972022c0070f1206f420786231c1207a406e815f0c36153422d86032ace139436b8045049124860788e08921b05dc48647838a621c7a358c04d0f05163e203858e8ceb100c9b9451d88021ac21bac6190a3905b63058a0a80cb01941ba416982d205b222ac3df0ce90f161f783c48403080422a43c988320f221b1c41306c514262298508923f07dc4d347c987f61f221bac6a5197d0cde1ba83368e8f07dc3a3491383fe2482408c1112bd9001e29b80068ef3182c1ec84fe8d670dc4359462d8a5e14cc627432f8b8632da05bc1fd157500c62e192ec800f15ec3bc891f125618b422a83fb153a244c30390f50c62204445c88bb118a47bc40387dd03ba4774b5e86cd01fa01741978031016e001a316c92b123e18b43bc845514b924ae48f87790c5a2fc458089298c0e568248fc91f0ef2115431687791252181c4ae8b2892531de417e491f923e18b43bc895d0f8e299a13ac27304ea1392227c2c5089d249e2608aa290bf0fe4af8462d8c5a)))) (q (q (ReplayFast.packedGroup 6 0x19b404fc09f188d19b61668c0307f20fcc3c485e504ce326c705890118561f743368b8c931f2f2c1eb898f131738444bc8c6f1316311a4c7c3fd17960f5c60182690bca311caed8865083e589c47e920510863d641544897803a31640ec8113248a2f2c1ec84fb0ca70b3460142338dd61b9c05c8232803b003c00e8653059a225a4adc0bf041a209c04781b8912f2dfc5fa87cf8d82326c47e88d329751c9e3618c528ca72ef437882d30ca62cb44bc8c390a621f3a329cb7f177a1bc44c3401d801e194c166801d06ca0dfc97d826f07122b9c3938b68903720bcad9479987fa59da393c4130c65194e169826f07b253d497d897925d116463cd95e684df07c491e426d819a1662082c53109ba1bb43068405104a4f6444b889d075209b4137888f23e6216c40d8847147e531c3cc81e1055600d43408727020a08c4119c2330ca5152e2a585b50b21253e30694cc924f023c012489187aa4a0c3e682eb2c491ff606c882486bb0dfc1ae475586fe237a38fc11d02460092388c80b075a2e72293c6112e1911a62e687fc874b02ec5de430186e61472105c38916d106de104820b2885003e180800f131e06dc6c1942108d203341d28a9d15a2101c437894e874b50846c180cd08d207641d241b78602003c4c781b714ce149c4a745298222517a293c52715a2538c47e88d30dde1c447ad45278c3e185c1678d7d0f6e2a7437086472a6223d438841b7931e0c0400781b705a20b3c293861f0c2e0b3c6be87b70d5a1c4c66c86470b9e560403086bf238d11a630f86170f6e24843234301801e0b4418043a588d214a41d285988a53378cb4288e7112a1c7a293c52714da1d5452e45278812538c47c91f3132e249a180c00f131e0c046c19421099203342938a8d153a2244568452788d214a454785271123101c4374529a60a23f43ec882488d316bc5514301801e263c2348a8d14ce538c47e88430602256a234c8910dba11a452d8a6d017614a2234c6dd08d22a3c56a83e52a4111a636e94e708d223e4549888f0c1e26a2448c2cf1afa022c3db8cd90d1e1c14333875f0e26475c3a7898312fa251c534446988d2539a388c52b0a8e1c6c35f8ac48a53541c30681ae874f23ec47e927f0fb2119cb7a858d025a178c29492e482c70e2420f404f9526546c536400f931e06dc0078163009e2af41ec9421153a589c48087dd134e237a027c04f131e06dc007816328422a642988c9b11fa234c91b8a7686770dccad989010fba23f442188fb10a61d4446f83a9074e573c388833a809f003c4c781b702c65084027899f112200724cfc3d92c4e24043ee88df06e60e2453a404f8826013c868416382c62af42988a6308121374a3280d9059a2a620b1c16303e2299a0b1c99f059a058a4cfc1f10a62326c47e88d3246e29620b1c1f114b9003e4c7800f133d013e29880cd07fa51da007d421009e2af45468a9d07f209a40078ab52bb621941b9835c801f508454e8413001e4342027c04f28422a6420381631511013ea1092650dba1bc430b8a83080e1c4c26e85311936519447e80cd11a64344a5d84130d7e2a1c54587510a8e013c3b191a0935302ec51f499f933e299c55e83fb151a589c48087dd06ba269e1c48a7a933f267c54486f10a62537c531499f933e536c298838f0d8229ba4d2c407132f13742988996901b54c41ea837f1019267e53194db14b5267626e852d13f1263e4c782d110c5265e06c9464905f23f442188fb10a620ba431c98f059e265a41ec60f07c602eca82883d10c628fa4cbca91132e2a824cdc53125f9265e56789918de24c5a4a3c531128d263e56083d9259253d24c6d5150991260e3a78a8e92fb1d3c54f49718e9e2b52498d515152d217e9419292836f06dc42f8acf10160b44548491187be520a405c6f10c1e202a42fc1b715821f0449881b7248a2a42274c2dd064506de0db84e9059e15fe3db93ea89d313a4488857f15122a646ac8abc8aff24442bf8a9d151a57cc42f457f92220a1c54183f907b2108c43291e7296a54c4ad98a8f0afe5454543491192222a24a108a6308122af40b1c6f102c524461fe89cb2be24e2c537457f850e296a274c2cd036e0fcc4888abd12e2183c274859514c513a653b86c11532185ca989391071e23e447d88fd0fae234c38e897d0dc213a455f87ab10b61d3c398857f0efd24461668971122213f61fc962709fa24024bec5470cdd244648883d929f6151c3378a9e92f7000491a906f0ee241da4bbc3f30dfa1a243d54971859a25c436786bf0e2641d24b8d23d157525a68a6918b09363b8a498c2cd27d51fa6b5c8dfd0fd124a626d86ab09a5244654c838914e122464888a988e13101ca8941b7836e1c243dc480b817636744058891147d06de3848acf15ae1bb4b0782d1036d1c260db870905a224a44988a8c92b70b3c54e4931859e2a745038a7a925306dc38482d109821d4c47391e71252326c5414929a842538c52d4779950e08bc537475587ce5a122ccc4dd0b311c7e52e8d83019a2092384cad105a22a4c1678d59154516be26e85ae815703f4055463da48a2a320dbc1b715a22b0c1fe83d924622a4c27d82cd154506de0db8ac1157a13043a988e71512479c31e8a632842326c54c463da3ce0b34a988a98836f0ff40db86112e1a2a341ed84fb059a2a722f0c12d00f9) (q (ReplayFast.packedGroup 6 0x7bc4314331a506234438e426197d6251c6234143828609840b8801d0c3a0cc4169863301ca25e439789b5187205340a386e1118e09c45bf88fd134e234cafb8c528c670cc41308171003a18740a1824f136a1b8459689870985140e370835d84d248140668dcb0c9e20da198c26102863074198898f04c2050c1ae8c5d0f8230740b8801d0c3a2ef4127854d0b9a1cfc26186b91282085c876933321c90d760a18b2d183a0984127874f0f82538c47d87d702e2007430e84c30d720e0c4ac87a30f010cc60a18c1d177a09841f18bf504d20cc420385e518720b5ca4288908663050c5fa8b2d2a362ef2130c14304c256ec60e426182860d7461c826115820dac16b833102860d7461c8bbd17ea0e9649c88f9118d0d76add814304c2545462e8477158230741ae8c59022e0b4c072872f025a056413883850e9e16fc98288fb10061f5c0ce86f300fe24bc629435d977a30741ee8ac10de2137429883a5022e183c9bc42af87c6550a130c14315825d34127c14304c2093c5de840f0a0635c41ae839512f21c4c3199039055e2d4a281c24f02862ef4167824f04c2050c5de8a91081e2e74389840705d62ecc1ae8b5303da08bc81342ebaa2a2f3c01f8b52849f098417589a9081e093c6b88397059e18cc1ae424f93520bac13081bd13920d747048623026603741278711018a1e24281481589962a82388c7130e2220524e4c2eb087626a240ac71310c620541c69038935356ec1754503ac3a3a0c28189a885d7098417589cb1ae20d744d0d4c3072a03b41a5498f82661cbc4bc8c5d025a30e43ac82d708061ed447d837b24dd224679d82bd18b90bae17582cf05d6263c30e82610e2622441ae8e0901c203341f680ed073e51fc1208f6509962d72448d51511222abc4cfcbdf185a2da44cbc407007f0e34360803e912322448438435132e29fa4c7c2eb059e218c17589a10e2622461c290390e2310d4843433182661f4462e42eb828630741d1899716fd0b862df865284c3263c17082611122050c59682cf16122b9c47b89c885c3098444882e1059e050c5bf8171003a1b0430e89b50dc22562170c26111221c441cb88f705d6187420483e305c25884398899f2c2e2d741988b7485c30b54170824517d62d7436083770ea240d4abd800086bb1d8cb16800084c322440a1835d165a09841678b0884c32c5c57386c1042e0e0c4cb8395164608bc13095b510610d761ae82cf1397050c60e8b7f042e050c5bf86c10f82406c8c1907a9357150c2ec8dea86bb0d7438883ed05d618744e58365086a1e9c4d5899f0e62586a4e5c40907c6272c60a833117bd272e4cb966286bb2244388839506ba26ac4cbc21707061b04b4748919122263e57c8143177a0b3c4ae8b9c912322441678997131e2c244e588908757479c41f944307561eba4e5cae70876272640d8b22932f22444c78a6b16122c5c1c28d591676187458b83ed15ce51fc10b899713871c4c8764997886a265a4c7c891059e263c4e195bf133d270e2048ab915420f8c198c2692b664e4412288fd0662521a4ddc3851829263e448898f08770b741c8843a931f2244167889107da0bac30e898f0f4e4aac1ae87131356085c876498f9122263c1ae843513560e044cb49a1985635645ef4891ab762242388c1430e2122460a1889115811c46af48bf485d71c44175481596ba35645c6479988a6314a0a1c3d9028620544dd8bb313421e6454889bd83f6272c3594799882a522c5e793ff0f3126ee40a8143134225e40728a912b8e1abc5e749a182860f6420c80a323c520560a183d9173a0fe440a89a1176520560a18b9d07f20f644dd87b323c624043ee94f306ca20540fd8a90902b104ca61814f291603345e78815045a5634b818ba893770f6420c80a309f526de3a195fc935318743a1812908be4cda0a1c3c30285265e08b821713523e1a448c7c112ad0d764cb8b1685d72cecaf48c0282870f640a182eb11220d724dac3f12b7126c66ba95110a35269e04d892f8a8603e2448c41907b20ff43d989010fba107cadd80e52986269a0a1c14307b20d7697d94f4828749141ec814305d6104c1ae841b872618ca1aed4c3019a5454448841b125e23f448088430fba0d741638bde925f0dfc4d84891a9e6219441f94fb058e301a175d24507b2387443283fd0832058c2614143a48a106400e861d07b242bc550841308ee54541fc82690e262b4c1228c9b240a0b5447c88fd1202033406988430fba47ec0f282a9083e17cc0ac822d06ca09c41ad847b2b764a0c4978aaf05b60b644ee889105d602e437086e70dd6146c0a18d75217d1bce2de86f29363326c5ef48558a2e146422f84e100491cfe39f8854935f01fc13246b98d7a1ae407749ababd22d724d4d1c1201d269e1bf8aae84170dfc105499fabd22faa4cbd5e917bd263eaf48aa0931707ec143488b8c1e222a44cc09b2695225e44c899c8b2f165ca4746538e9e512cab1441d8e3e06ca04fc41d26110076007801d18b219b463983db0ca62cec44b82cd18061efc04f82cd18060f6ca6180cd0e26326c40a890101da1f745c68eff04a2237a44bc6531676316463983db1316476c38387bf0e264742329cc73112e194c0ec8c5907b6044c27d489798b231cc5e583fb03b2044c293466d803a316400788971676263c1668c0307b2) (ReplayFast.packedGroup 6 0x53d2112c0ad04fa1c1c8ed8399059e08943348c3118562f7c1f287092a0d19a6056827d23b61c1c10b87b921d1089611293770cd10e66056827d23b61c1c00e87bf02e207b489a83990cda43a410b8c311856307460f869b8c1a5342336d1c123063c047e591c31df605d412a900906924442334d1831e0245948df8ef704aa4432329cedb1de6120c768437d8c660df2327c00d001205ba1b9cec1206e061c7d4436b86e60daa319c633118225a2319c493093e128476645af80e24b5467045039f1a3dfc0c18e6a88db1bb461843b19dc643cc2468ed486fb5bac770437397261bb45c641ed86e607b45bf437986f20072048c097012200921bcc17107450dce1c0838718390dae5c98b7f16d22e345ae83f907b60df44a742b3aa72394407c40ad815a0b44159433392663822159d5bb05660b4405642b3815a0b34159427584ea180a159c7c1056605c47d18713074644e2198c15302920832159c0ad05a20aca171c00122fe45848cb847f00c10ace05696ff0cd90abea4790ad09750aa696981b284630dcc118427f87e24f2213dd20113c908c63a8823084c35b8c065820f2775092e171811f296d08c6af086cc83db0df45b441c784e221520a1c843080e54d2056c143059e050c1f6826106d602b45ae8beb06ee1d4420186c10f5e23ec47e87d711a6526438e87310dc2014c32940ad84d209840a180ad03da0e5c20383ed04f60f8c154871304961b3c04d85430a061ea402982310e824f8c36493ed06661aac3ba962d0ba648140e3918e84971874360826907da1e24a9f8e3d085a09fc1258053048a437c3a082d509d6381c1e890ff0a350aa636086330ca60cc4157427b84d209840a180ad03da0e5c2038b752b660f8c47c87cd04db0b546944261815a23dc0f6424ba25246fc12b82811de603cc79841ed815a050c0f6839506d6050c1f681ed086a59a41258bdf16ba085c4e1424b82860fb40f684352cd202b41ca8713049635c413087810ec609a41ee821721d60ec4acd426196d22dd44f78b908497092c3c0826907ba085c1d882608497101c125426196461014134826101b21ea49c6885f1081092e1348ae716d20acc06c83dd1e7507b613d836b04962f7c5ae81ed0d82085c136424b84f60dac134840702861c4c05683ed06f2103c6b887632c5a326c902913711fa033442191fb0552179ca3f90eb07c6092c7ac8b7486f309ec1b5826907c6546c58b8b2307622b9a1b5cb9d0c9e2d4a159cb6905ae2dd213dc143015a0fb4389827b17522e745a983830d82326c894826d11fa1b3c469809b246e1c7476185310dc209345e5805327ea43da13dc2b317be09ec5ae42b3828602b41f6840b04d21794159861d28fe25441bc836a849f026c1274379962e0e0c573436b962e2b9c10b86c10de50ace134840707c60eac4188835119e0abc6158b8d042e1b0491b9205050614ac06680b301f20e0c4d7427b842e1b041c1826d8e2644a48c190a8849f17640dd41ed97be0db45f540ad82860b3c0a1826d049e0dac056861d081e06f41f6878903da10d4a8e87a70dea0c141e882b304f638247aa92b883db1874389840f07da10dc0f695a70d820de4327823187c608c21bccbeb118e36f447e873111a6591cb6942318d8244a4367847d04d2101c13f913100a61bac373874127c61b249f691370d361aac87b874f0e96445c103823108d909fe37085910e3a0b543e688d083db2d4c53f8b5d16ea09a41bc875104fe44da056c36b0286093c389826d03da16bc6648435081e06f41f687892a3a1e9449285e7060a1b2405691fa8b5f10d4a9f8b5316ba26445c641ed8e2607b435e85af2b4e332489886538c661bc45ce864f90362eca319cc031036311a2d7cb75171a14c4b0a41ed8e26103c3198e0903da033407685af2b4e5a1a2d7cb5d0b5e2e32319c71310c60bbc5a986b916b9093e0a182cf049d0a261448a7e849f093c1b5863314d62a8455c8a7f105e54c2319c2890c66206c39f463383de2c8a21dc43b032605f473e443b9d8605ec7f8436b84da10ec0a142ef871a3882175c39105ba5acc36493ed0d5219a2136c143059e050c127826d15222ea45ce859d081e101c1758bb305ae0dac3e88bcf0c4607a4096875126e109fe4eb864f0ec509b60a186330ca609b430e83ed28fe1c4c1cf82ef0e22382406680eb04fe2f7c5b487819036305213fc27f06d626ea13fc3dd21523c7c10b827f16ba3cf45ba4633849e18cc329878103de2c241d28b228f030f7455089851571194e0a1826d0c3a0fb4127947f0f025454177c7130e22267c1f68385102a0e145ae8b9104d2101c64d85bf11f2194c39882ef0dc2014a388caaf14fe1c4410b843521d91e063c086338c662aba3c0c7130f020a241c28815842e1e8e876843521511e065358aa101b2205239fc1ef16111c4653f82170d820e0c379d0a526ea42a2136c143059e09b2319c1ef162d0a260f78ae684db218c319826d17522e745a9840705d60da45d9426d828618cc43186f304da2f7c5f58c0316ba045c05d828884db1bcc1368c2b188e39345c6426d880e1ae41368e088de7545435c8c0316ba301c360853129491ae62038c9b11fa234c3c18b8d007e31ba327c0cd1c1118ce3198af9162e2c2459d83dd04d21bc45738217050a4a0c468953685131bc41444633849e))) (q (ReplayFast.packedGroup 6 0x2c2a074c0e9152a01cc57e81f7028903a6039812f01d229740f98073025e03a40a28a5c81d307f409a814501d22c2c238815b85a22baa074c60b0b86557c3178aff1176201c34c874315d60c7c1f180e8825f01cc31f812f032204d452e8aa3153a07e44c9412f8c7e143c0ad80c707de1894857863f0f862c0454c8bf70b86182448f812f11762f8c8f982dd109234cc3a395cb0e620c443708b572c221b04229966c82b71894857863f086e056c1fd816d02c110de5808a99172a257c5fb416195462434541415b961629745758609095101ce236807302b605845eb8d7117ba106e3a785b90a6e182c4a1416187c205846b883970c1609b41bdc5b9115509b6389876316b62fa42538377226d058630583e117c618943a888c711fe226c1368bf30ec616e431f87bd237a17640b0426d87c22f8c46388ff1136182c15785d302c3208c5f7415b80e611b40ad8a950c1614dc42b88b923ce01cc236815b0a6e2a5448a930517aa54545ee415b82b6001c09a8a9d12fa14dc293841a82b7152c0b082d102b62a0c00b8aa282b7103c31287b905a20fa421b8391037a07f46b786690c4609b449081e92b0e1864741815b09be1c0c0e3416186f629c429b86c124ae58543a4897d02c22a5a1bdc2d103fa0fa4b0e88b106f619a416e83910b210dee3c481bd06f5152e54c81fd0c1618942e1863f0f862fdc31788b91176479c8f987130f5a212497b876b0a861b3c8e34191953206445f8445d8cc258e2039c45d0a9601cc37582d11ae21aa464d88fd1086101c134866d0bca1a72375c45d05a201cc22e854b1ae2326c47c88fd23e6210c29b860b0cb61bac2dc8ba68dd716d420782c71b961bac06686e107da187495c91fb2a3a014c0a3814d0be609c428d85190ada10d407b81ba8dd735c42079227058e372c61780cd0dc216dc95c91fb184e051c0a685e70a86071a2a5c45d00e60b44375854b0de7182c37946eb9c12033464d88fd11fe210c29b82c70e7e170c542454b8dd62ab222ec07308da152c22e807308da182c64d88ff1136189438987c110464bdc2a18c168de714dc388454b80e611b43758aa688bb3064303845d0a5e137464d8c1b11f223f4ab4865b0fb21bca22ec92d291d106e303894286531ffc0c681811f0905de73f8ec502ee39d211ac235230610aa181c5371fa509b630c8e830a9a1d1422e90ff060615da05bc53f2e4d01ce23680b708361e5c096840f07c21814168839707d210dc6b88625080e1ee4136874f0f6223ec93f81270e86186cb0e83212a5a04e4039854b0aed09b63b184070e261ecc47e88d304da44dc889832907a720b45b94329865208bc1e98b5084db1e1c1f1826d04891e5e1cb92b901ba0384076841c8f0316e4b55441b8c4a1f041f0871308361d8c3bcd1d70e971d3c3ed473f9136224c8f2862a8e4f326c47e88d310591c462dc8ecb2ac502de05b87098a6e1c2227cc4f91c111c26b0e86e11b9502de23680b68de715f429140b78dd6182c31286f30f7a2b0c1f38c9b11fe226c05b9685157902de3898537084e4bdc31585430b8202da379cc9b11f247cc47e88430de51bd62ff95e48de7101c20783e90c4a1ee438982d1086e0e4430291150ef24e340668e090ec6475c43d89708b4347cc40383e719ca488c3cb80b302221b842d046eb83fa1b9e305832e86f7188c1bd8e090252048425d46b99b322ac2355c4190c4a1f040ff93ea8d532e9c5d2867b8b7219ea018c5b900611a7660889e516cd1a6e07080dd26aa083c19384ba8cdb1bc4a9346698ec6129c000463f8c4a56ea293c5c30b722a7a287c1ff0c1625cc1ac8aa288db07fc1da437b8c3a0dea20dc5cd055d0f86209841a873307fc27e428583fe0a121bdc7432c3a1534287929086f3150c1ce42af855e048c1578151012a06d216dd6fb29ee22e216cc6251b42177483942858c1618fa119c4052965082e30c869c81a70a8c1258270803b02b400e82d1059e034c6188ba917be281c5b440d3815a007416780d305a22f4cb378b9c81af4e7c4d840d387ba082c5288c0b172609a410b84071936481412288f911fa034c06b82db05b24a0c42182852bb208ccb46420b84160dd66e3922684171e4c5ae401d841600741ba8b7f059a02b43df8bf518c21c4c64d88f911fa47cc46995cb0dc20de429585430e4e1c821bcd1a3216614d43cc4375841630740568c61177a1e4c5bf41ed88a607b4986420b8ff200741058375015a0de40fd8aaf059a2f7c1fc80c718620f6ca7a87b306f623e4a61921923e603c4ae586e126b50de6056960918610dd605687f918622ea41b5ce1f244d08961fd81f125ae219443391ef03be033c0ee420b84160892116c3fb03e2149a112c7f9162e0fec0568c3107b6271c20f41ed89be145cb01837483c310448d8410f81b20aac0f0822d299d0076056810f003a0b441678b5317262da45c68b5d07ba5a1200ec0ad003a30ac60e846d24c90076056801d021e089416691db16a62e4c5bf8b8d03da0f7434d4225815a00741b5810f815a089408782d1059e2f4c5d48bcb173a0f84b42410f815a00740f6810f186230ac60e83db0c1a11b4a68410f803a07b411280ad021e0b348ed8bd317962ef41f0869a821f0e6400e81ed015a1efc1bc913506f200740f680ad0f7e043c89c4399815a53541ea801d03da) (q (ReplayFast.packedGroup 6 0x2d2201bc2e902760b3401b807b026a232c04296fb117647cc383862505621b742d080fa810b04d40038acd151e265456a407b8b4218fa01dc86d11365bea01bc2e90276177c01d82d90d9e41ec01b85b52d4a1864293854d010a158474b901b21e208aa01bc5df00760ba409d86cf20f60b3c16c8d6d1ade41cc30c88b10a9a01ec0428e9701ee03cc0bb85b1207e406c1d0822b05ba023401b92b7061e15da03dc60b0faa01ea042cd6d04ba095412d903f2056406c15b822080f71afc2c8403b85d204ec060803b0b6a01ec289809080f7177c2a1803b0b6a01ec07588b103d901ee2ef8e97007616d4174813b0a8611f406084e71ea203e402a80c508a6144c82784db09a6009422290b700f6218201dc5df0a8641a4839803b01da12e42f28f508077177c839803b05d204ec22985cb209e02141609086810b3a5c017847d09ce113443e87eb059e150c7a880f900aa031422280850cc6192c83d90b710c20aec84346638742005481f81811fc5192e6b6817704aa096c81f902b203608f44e645e58a424172289c5511141138649484db0d921a243438dea818309dc06f84e1018202c226fd5fd062a581a154c2a915b10ca6b5c87e91bfa28146d1430b850e2a3a158ca8d244e2b42121c48b22e50886158830a82ef096412e901b1d2e03cc2d8415d865205da094d5bb0f7900ee174813b01ca177c458803b05d204ec16782cd0bc900ee174813b082a00ec0f2412187c6182c0e941038bce17c420a81bd025208842bb80510e060c249fc403b8bbe137c2bd82e902761894458803b02ba056416682710a9608e4094845f0206150c16c4103824217749b0403b8c32177c26f857b05d204ec20a816b059e0e848fd82d9207e17cc23e84530a864c34289904f01e6040c74b901b04ae00ea090c12100f2090a313cf511d2e0154a268f148bcb189c1f385e48c4f04d446585370c6222ec8f985e51bc611c454645e5826a232c23c8ac28bbf18942d087c089bf137c2d0c2e9059e04ea2c8cb89244e2d3226fc63f0b22182c26f813502da0d6456a44df8c7e164431287c305b2150c29b90688487114c98685172536137c32a87028243114c2a5930d0a2e137c3e296030e065cac32a868702520484121823929a5164617481330275152e13b8f1a8a4f1534b09450f82b61bcc07444a9a96a23fc44d85b90c16551a09dc15b01d216e409d44379bde04fc8f788b928fa5bec2ef86270cc50cbe1f4867682c314fc62a415b82c2048c074807302b607cc197415b80e603a4091816102b60cbe1978b39128a143a197c43703fa29a41688af709522bdc1f483e304d20e5c305832f048a326c16a920511f223fc0668807113618ac29f8b33134e02cc062881103ad10de21b850f85a22bda21bc4370953005c5a044378c1632dc197c5c30b821d0c534912316650586091832f02c107de05581dc82c307dc074807302c254c447e88d30a6e48dcb76416182c207de091832f03ed09ee203827b0f650f1e92c887a87330254493432f872e189441085cd024e486c3dc8095247107de09180e900e607da18fc1fd14d907de0fb8709063e07f400b8a6c83ef07dc37382d114b507de384860b000e0f8c13e8537084e22ec45f880723e6234c0e9872102221afcb0381f6863f0b4400c43118dc25872154c87b15d10a9e09a8acc850b09a4153423b824e17349e842318b8231520fbcaf3244e2cda0c8c6ef07ca5382091c073024607fc0c881f3165506460c881f703e608c2082c0d9020908c631490d30c4a2cbc2e083e700c2228c97e811283ef07cc59786250a6e20ac26141919042434a0b6c135157d048e091816192ba03a20adc60b114904ee3058cb6824701cc074812307322caa091c07301d2048c1cc8b2f07ce04ec0ad85b50b82049c2a68b272c0a0f1c594415b8a6e20ac570413b8c160cbc531412380e603a441080070d32001c09d812310da226c4db892b1a2104ee53185c32c3a1b84181412387f257c4212838b14b503a6029807315fa07cc305805300e6568457e4093880218243178e2d223a22ec09d8807047e0284672405381d201cc0298093024607cc0ad8397024e093c03085c1025f182443d853f292d048e074809300a60b441f38397024e093c3048471172e0f1c29f85c1173218c4b1e88bb0e621682049c07302da024a055c05d0156074a049c07301d2014c0498609024617041ac819117de0f9c44f83c717e1048e304862f117647cc470878f0c4a1f0c26095cb10922fc4370873113561e545ab40938c120d64580405381d201cc09781f700a607cc585405383ee07cc0fb816105a22bac1cb860b07d208c457f82dd221e164456d86c101262c1c3a785370c5622fc45e88d30fae1c8c3bf86f10e62014c582409387d20e5c16e840b0c1642b40ab87330f3a0aa411d87490246004c04980610a7e250a118c60b03f314dc12341f783ee0e5c1f486250f72443c81f8bed06ee2d7a0fbc82111ee19a2097c073025e05b60f981ff160104be0748073025e05840b68bf70b7217046048bff114630144648d5d0a5e231487a87dd0eea192a0b6c821032216e447b823117d1058658585b910422c1a097c073025e058431f8bf718120fec30582da82c318fc585412f81d201cc097816102d906462dc8bf282db2fdc1fd828482c32084074412f9042) (ReplayFast.packedGroup 6 0x23fc3eb889b10462ffc04d84530bb2150c26d816d0d7a5bf46044147828e068a0f6c1ff2419051e015810300e6189438981ed0836101c0a38d710f6623e447e88d307a624e41b48b50828f1f040a381f98ec61f043bc41ed8056040c35541478f1218640de8146834700ac08186250e26068c0f681f91ae21d8c25391d7086a09b20fcc7890c3206f45f987c1028d07b601581030af6182c0f0975b03a50786305875903a716e421041a38f1201cc30c81bd0c4a10643e097030282051e311948b02a217342a685ab275a3a0c1d986b50421040e30c8d2d0e5e01ec06081030be605340a38229034609c422f89b100a105b6a45948f077a1a6a0a0c46d17e504a62a68596820734b439780c10be205340a3820a818b326c4d688f88107530ca8a80cd18ae163c5f9405398960e945e8403ba44e58ac473402b8c16014c0418007007600ac29b80ab0c5607fc2dc816c815704d429b8007117222ec8f388952c4e05b42c38abc81070ba4029850f0c4a00ac01d90af01ca1cbc09980c1010608e404b85dd1b421f0436791ad03fa07fc35f8aba812f03142a1809701f1020e17480530a1e00ac312803b215e04ccadd81ff0a6e020c31585c30b722afa041c8b91176479c8f987c7010607f435c408390f6317a029c05305d201cc3978147029a34b403d803b0c4a020c06082712b76053438f8229028e17cc2f385f10416117c0d485770a36425418b810281070ba402980731a5a17d42f385f101ca1cbc03d8415037a189404185b5024e486c2b88573060a0c3c1e882770452098422d854901f1020e174805300e600ac4bc84150e5e053469685e701ca00ec31280830252074c0a080ab0a6e54220e9c1ff03f22eb2094c1ff03f230ea055c1f91869020e3e083f1136a1e9c66c92b10e761d041aa94150591014e015803b05d2020c0ad812900a602ac0b0c7fb00c102ae015803b05d2020c0ad812901560e4c09fc127049d04a62bd969281570ba4041815b007602ac01585d9027e1d642bd86250ec604a48de413f83fe2c6a041c03b0056020c060813f05ba0e4c0e9413f827e020c01580ab0c4a00ec05186250f8205841b295d50d82078445180610d9e238a0f0d69303c2046a0b0d5d5212e1b04893912f2d26228c367413f805602ac312803b014605841b283932baa16d436081e10236174c09f41e18e522c6c3a7943f1b31058604180c1005600ec0b082dd03a74dec38f95d50c4a1f0436081d300c21b3c29f8fc7233203d40eac1c31e65074e9bd84110182026c2a181b302920a8c01289a708ae0ae428b835b282e10aa0b0c02b015600ec2da8161027f018429f862b1172479cb13813e82c318943e085d302361d8c84b874f227904fe0fc8b1a810700ac055803b0c4a028c86e80830726575429e86f100ba1b04a579693119e0f1c41091e71291020e041802b0076437431280a30f821bc409f80610b821afc8d99471235904fe04d921a810700ac01d90dd0c4a028c2da80828277193cb7192a50195046e0ff8b2a81fb51b428684d6817318943dc910f164a09ec57440b5963e09ec57240ab83e600aa041c05d2ba900ee174803a80bb1bc429e87670c5500ee167850e8057182c01540318c021bd2015c2e90056056c0188052805700dc05c823b015602d4305808300ba00ac2388b4100762ba205cc0b501060f6402e802b241a182c0f640ab816a020c305805d005602aa05ac02b00ba020c01b88f7104202d41ec860b03c216e49068b20816b2bdcb4a8aef0b720fda055c35915f5020e02e802b059e2bc40418471165d024e40380aa807700ec9c5405d9246182c21380370276024c16782570c16017410086310c5e097429585b50f021d4c1ce96fb18ad0176167809304ae109c45f88d31176201c45c91ef2c3a1b84174803702e20f8c6ce81d503a602e405a805d08022db461a94af1c7214fc619405d83be077402e80fd02361fdc3be89e7027e2832049c037104208ec049816107f657c4110886c82c3182c0b084270a0a23120b0c60b045621b444d8426812700dc1678821024e024c23881608443226c4e040aba3de077c0db80aa82c3182c2a685cd187605845c0843f0d8218c41bb8c5b117a581ca2987d704621192049cbad177e26641f38093129a1704110425dadf6317a100c8bb040247cc43d8c5f027e30ea12bcbad086e2eea115c64d176905860b09607087e259a110cbb72c0e2ee2100c8b9117647bc8f9885903ba100461d9227175907b61ac8b24827704ec45c41e187c6246a0bbc53d1bf104ee16e839303c103ee18e80470109023604689071d89023604696372155023612b86cb21c9021616e937b0e3e0704100402b806e00ac03dc72f1a5a17cc0728095065a08a2015c2cf0c4a56ec01b872f00f606840d48979082a522c3b180011a5a17d407282cf037a0a840b886250f7a3a5c7a88f9700aa00ac042830506260c3c95b902b10c21a8ca228236810b18943de90730eda422a03dc07b01070b3c31f407b806e0b3c31287bd207e25e420a948b0ec6000403d877520e501ee01b82cf0c4a1ef474b80e51ea2015481f8979082a522c3b180011a5a17d439781d9037a0a840b885b503463e5c01580850e62023480d82570c1601ec041862f0fc222ec3f988070872189a046c31706120ad2042d03f0ede422a03dcb4b2602))))) (q (q (q (ReplayFast.packedGroup 6 0x48dc38d84f1298d05861148ce08127024c433415b825e1eaa06bc01f059a007c16880d724f218943e0860b003e05840f982db02b6072c671820113fe305c05c8c548403182c1ec835909f62ffa0e5d2790c1607cc16d815b04020f7c0e582fd09f618b20e5cbef02cf0dfc0e541618c4a1f0406b860b003e05841048ce304f5058631287c127d6007c01580d703fe2fbc64d88f923e648cc05b826c81af007c16680d68237186c2b986b10add035e130811b0c16170406b8161196e03a20b0c5c10c1618bc46287dd117647ccb2992330ff62fda06bc5c1003e091c01580d702ce02da06bc01f0b82091c01581ff01ae1cd4316963c8237007c31287c119c61e3c30585c101ae091c31788b929ca18bc46287dd1172479c0b096530235091e30581ff03e605860b08b0081af1704305801f0056091c317955f118a1f74b2980d7051214e417e8be2848f1704305810303fe091c14487fb17c50a2630585c10a7218ac45c88952986020c066846709ba1492142c95d17fd09ee0308b2706b22cda136c60b0c5a2fbc32d80c50f0109ae5fb858f18b5091e29c86070b82091a130c2d1003d02161c98084838f18640e3425d9186140a12bd6ed0511092e1f482ea833707ec0cd41158012045211dc007054d08d61ff8284846316d43194047808e0a42115c3d50ea908860fd86b2842314dc00741ed92f20f820f0c2e90a1d056e174815a826b05c409a412f8f121e8208cc3f30dbd045600683268207189430581ff016e044c06bc01f059a2fc464d88ff1136551c2dc80c518ad02de0f981ff0c1602dc5978537003e0b345fb86250f7e1c4c32d92f70a8631542db80c518bd02deb80801e80bb040c015c2cd00e5007e00f814503e6007e06b805d003e00ac57a852f022a02dc47e41159936045205cd5510231017630580b92b4200ac00f805c822b0b3c57540b98056007c0f9805d80ba2bcc30588230a6622fc05bc8d3246e2b62015c1d7005502d626987ed09b5017604d85d90a86114c27040458bb241ca015c045003e00ac312805d0136176405a87b9016e045480d821702ee0de405c411584464e7c8e08062816b017406b8045003e00ac1f6861b047651fc05a822b017310fc57240b5887e2c4a02ec045003e1894367805d0f72377c05a405d8056007c06b80450d9e02e41f6861b28fe0b3c02e8ae315b6182c48440b99622182c29f82fd03c102de08a8379163102d657480b715c50176360824a808b07b402e804504620f7406b801f005618943dc80b5085e08841548dc715b502d67809165025e10bc11a405d808a08c406b801f0c4a0b3c3dc910f00ba18a412b879301722c2a02ec01f0c160f74015805d016a026c2ec8543025e5a2c108425795d2134456d412f95d22b6c377835c816b01840b0812f161501160f6861b01ae0fb4118801f005651fc02285c100c208ec05a8adb128a2b9205ac21707061b0412593750f4501161f682570bb208ec305805d072a02d456d804515c902d610b83832145017602e82470a7a02d4582425780c21b3c35f824b15b6182c0b0424b842e552c872423b8136176437d84530a8624a436484da80bb2c7c02e8ade846300ac00f80d70c160b3c074811b080e23f433688d3162608c42da86290b821c8403086bd0d6d08c64b2811a8457085c1c1866a8443085c1c190aa8423085c86d420ba3823c040dd420980c22cc44538b028403308445380e883db0b3c06b41e1859e03a20b0c161196d075e0f98144834f53e48b841779632085c574414788121662094c1490495046e64d80e8822b2bb458987531631035e06b814503e6035e0a3801f15e2035c08a81290c16109c45d8807024204442dc85c11656581c5934115803e051c57880d702ee437405d888c81af007c0a380d70236007c3058af1005614dcaa38303117622fc370880711a65b9c39080b305021afc2838543164d035e00f81470c162bc406b90dd0de214f405d8e130c55035e00f860b0056189408a8061034e035c2e687c10d7e1b3c8d641158a6e04520d3c01f00c214fc49a4147828e0ed20d1c3d523c105de00f8629005604542e0806082db17642f64147803e00ac08186252492028a094caf1087e2ca208dcaf102ee2ca208ac54302061894051968b2e0e5752081c1ff03e62c3a06bc1f30235018e22d85752556014200fc01f018a018c20d80d7020604544d08082822b31145d8894517d1040e4bc82cf186d035e00f80c50836182c03183d901ae530c23b814f01ba0ff4125820f004a02541a581b506ca16d40ff84fe81af00ac6228c1317620ff41bf81ff1a81018e00f80c500560784305840301ae040c03982d70252051c1b68751118e244402988f911f623f447f812d100e214c3ec889b25720ce40668063022a163c5cd411584120f7c05d826b03ae04544448823231a19fa0a3cbc9074a3002094cbbb074a2fca081c72f025a014c1678c1a81af0f640f640c5a91e038406e820f02a21734259812880a70db416b8674803f00ac081807301a6014c100801f018a069a00fc02b01a6014c08180730c1214dc00f40d38c324864a618477029e17cc06e80d30496035c012820f012a596a029c02b020601cc0a3816d0346014c100c62302a217342a685ab275a04a447295fc834700ac08181470de605b60398bed0c160db43a888c711f6) (q (ReplayFast.packedGroup 6 0x42400e8167015a30b463a837f2466239c479884f0fba1b3448c8b3f180e25e43978c49003e21d20b3c01d034e0424a46942102ce0dfc36a924682cf1b540b341a7803a04249248b1503e2491200ec007003a5c0c0d3948d0ec6508415285d70c26245c95a81d2834f5c0c08481a707ae07920d3c3fb03e2069a0e5c6152675024e0f883fb0c220f6436687c901262192084c1090396001c1fe970303e631d45e881e1291a5084625833b181107865a0880d03c107ce1fe861101b5072e003801d02120ff40f98c2f03962c54a46942102cd072e4ed8ba7044a072a0f9c7bb03e62eac6a181f683e70f641fe94b511f2164c47f881923e6201c3a781710982572c0f986e11a862c4c576854505ee0f3a0fcc007003907ce1f3861107fa07ca0fbc3fd296a23fc40c8b190d0a0b345f041f383e207dc8f541e1859a3022084c109000e1fe405686170bae36b40f081f3162a30a44d281ca83e7001c05685d71b5a0b3438983fd296a23e40f98afd17b607c49c8860f09ba283c83641f387b20ff4a5a88ff10321a140f2ce5d15b907861fe82a5291a0b3448b92b50ec6059c0e9c3fd0e9e52d448087dd0f16303c5ec83d911bd072e1668bdc82cf304c19d8bdc828b0cd492d822a821304245d3800707fa52d447e87d911f20f6405686170bae05145d2854526d20f045764145800e02b430b860f133a14c426e885b1746148c2a389170afa2bb40f8905e8243114c724879b0add042600380ad02125084a46970307fa2ec419d8b9a8213059cb818af68207040c4858d8122561dd48e441038e6222d46c091ab0ef644b2074c6f11651020e1be8231010625a424b91548107128cb61405d800e59f2029d0011ee6076c83a40378c3e1744aa9402b9d7e47d4b48402186523a645bc401f800e58b200cc6ef0dda2ee200bc1092db5001e01081ff000e0b3c003801f004207f431290af083604cc02e40078032106c00f8007004207f4015803705a2545400b402b803e00840fe8083000e59bc54c4019803e00840fe8083000e1e3c0f9860b14ba371c0fc4007803e00840fe8007003204cc20d82cf00b900660108625059e42ba003c01f004207f400c8007005600de168802103fa106c01b802103fa106c04188c700a623e409681d3153e24e45474037952e2a1c27c8ab68057106ca8a8a9f0e4e29f2003c02103fa007c00c841b03c2001c3128ac315321f0402e84071936338ca8a88f902062ac200cc02103fa020c1ef800703e6189485781cb14ba0fb430e8407193623e447e928311a600dc00c8269048a24e428082d52dd2018420585430062095c015838305f61974aec40378042189416890ae8043008400f80368043008416781210c1603a4010814524fa14dc23c9153181905160a2860b01d207942dd84791835079601082cd03ca182c074862f118a1f74338837b1835079630580e908f22e820a2c121003e03a4010841b02662ab2090c0e9028a0794010860b000e0b345768201084e22ec45f880711a6048408896070a022c42100c0e90c16258458a41e5803e03a40a28a5e81d3008416781e5003e03a20f2c3b503ca182c2e1801f0b72008455f927d2b42298a0f2c021059e007c0f280e986ce03a20fcd27714d9079601082cf0042182c31788b91176201ca728ca3118a1f7400f81e5083649f455f87f512250796b298a62838b071417240e98c4a4f32039d62911b9008601080e91a7201ca010c0210836007c0748a9f0c1614dc8a9893080431b9c010801f193623e447f88071136182c074800700e618c4317852b0b6a1f2cb7c80b302220454b1d83331b4100860748073004203a4b3580728043101c00f8c9b000e182c97792ed11f2242429585b5100e2aecb7c87cb02220082074c01f028a22a40748d3914b9005e00b8a8e83af179c2f88f5d060e15c20e9c40f1ecd072e0f9831e83471ff49038232805700ac52d821714b101d695a913300ea07920a0c22903cd04d62be885a8247193c442410395322a9cb308a8881af052463140b78bc6148a055c6ff2165020e0f9802a808b101c92740078106007c0228037026a02dc0038aa715560a1c1668a84800f007c09a8007157a10fc1668a88800f007c0038135059a02ac185823a8157007c16681350c7a007c3058007026a5bec45d88071b3a02aa05bc045026a007c05b8abd114e2a6205bc01f0c1604d410896c6815749cc5474045808a020e16782d1003e04d4108800701062a740558acc8107007c09a82110c16001c04180ab128a2a3a055c60b0e21020e0038135153e25f40e94045803e001c09a804500bb07fc55f4045803e182c09a80ab04221f4a015c1e100e6297a00fc01f059a007c16881d7003e0114074802b0836048a015c02b161e017427e4045808a020c20d83fd0206101c06b4083808a12a404181030c4a1f0438980b7210d040e580966f165d02de05b87df246502de05b8c5f057a09aa06bc0c517e5020e0ff81a2808b040c1fa804507fa101c0a0948b1601011604185b90c4a1f0402280d68207020c305893681071e3c0ff810301060fd4456948b0cf6101c5f94083895207fc00f86250f82338c29b871301ae182c3d988f911fa23fc44788d3113618ac0e59693010607e20e5c09b1dfe007c29b878f02060fcc305861b25161e9c37086fd0dee1ce40d6846f230e) (ReplayFast.packedGroup 6 0x1c4c367822120ea45f4062804b01da3bca062c221158e031429a92568097061c0c98fc522520134025834922be437c8848485049a2e12062ca7d15aa281c1688982802304d4a1085950e261b3c6c180dd01c25c8420780b70ec607940b58011013a082411090751f8a3bcc0c380c484431afc3608b8484131b3c3a781eb00023bf47e686bf0d82061c53c41eb8e9e47120f2cd830c4203c438b41cd8a6a494209ad4571eb5031653e881b156d02de05b859500ce03142ca86131b0603740708621037a54547ad854d0a8a180c27281cd0cce197c3b08474818b02dc09a8595081e360c062942100ea10d407886cf03d61c4c0f28a9b05de2d620f5c713153e0bbc5ad4135816e184c6c1862101e2191a05bc0c503d6165409a942107fa0f0c54f80b7153507aea10859517de04d45f9874f03d62fc444b87ac83d750842ca8bef026a2fcc2a2871303ca02dc1fa8074826b03141049515284207ac3098f5b0b92151c5f785c5026907ae06281eb041312bc00741eb8b925084a8a83fd021226f45f38f5b0a9a16642a38221019a222c5f681eb04122f5209ad42117c61d4431086430e26151c8da8bef04561afc8d340c58b2a04d4152948d2842175c06292b50ec610845f4975b0f15108638984038d7e1d4436791c4826b1654152948d284218845f284030ea21c5c2eb80c50a8a1d8c5fd8bf90e264ad48c294b50c1e46d426e813511f10886b1388f923e63afc48087dd07b6088427d88df03f60d9400785d1291e054406e88990372165c2a9839884435454a108be704420314007441b8d5e0cb220ac403067503ee16e80fb29ad02de3a780b68817469492991ae87ef0b3c1fb4401810a20021fdc0bb1e5d0fde168835d015a0d6437782a907c31b0491383dfac0223ba1eed2292b950f56b33930487a714242f993a8877716fc1dd43c78caa57ea1dec6ef0dda2e621dacb590a8e0aa21d3c4bd15ea1bbc59e43a598f633ec64181751a450e7e21d903886e73b940bd8ffa831b0dcc0c68e8f031239ca0c6c18d03263e42019c24d00650e763a7878a86ff09ac184830f0c221bb400386a0844b098418b825705f6089411b437d84d607c4181437b81865b920d3c53b0dda069a189c26d045e0cd2180ce671dce3a5c1808efa861b466483d91c31e660c06279811285730ad4151829106020a22103c00707b65332053c0ad0f7e078c14482a305720a1c11282a88113419408590170d1a029c9f6902704a240e4a1b8f93031e41b4a07904b0cfa1a0483e80892105042e1269027061a0dec7a6906d0d9e12dc49e40a7a0ca1a349f6902704a2029c81c9437022e3e4a053c68d02e2081c1289039286e3e4c0c7817520da3f7c96f90590d4a503c82580a700e21d5a053d0b71e221a346b084ef265621cc43c932711b2564c2bd810b0d925004330865f0002029c84183131b2a0e7cb1a828b068a24fa053c7250e6e1cb43c786e320fa0a54053437b8332060c81c850d1fbd0de626487b72815071e2a281c6800f001c95d40ad800e02b2007c007001d03be00380ee86ef001c8ed4369800e4b221b3c00725f50d7e0038a9086bb001c5ce435b800e2c221acc00718150d560038c728697001c5f54339800e310219ac00718710cce0038c4c865b001c5e74327800e31a2192c00718b90c7e0038c748407001c1014317800e2cd2187c00716750c2e0038b228613001c5964307800e2b02181c00718c10bf60038c5885f7001c62942f7800e2ea2176c00718590bae0038ad685cb001c56442db800e2eca16cc00717a50b5e0038af88583001c5e542bd800e2ef215cc00713110ade0038a7e856b001c5c842b1800e2da2154c00716b90a9e0038b528547001c5734291800e2dd2144c00716fd0a1e0038b9284f7001c5c3426d800e2fd2135c007168509860038c6c84af001c5154247800e319211dc007184908de0038bfc8463001c5e241dd88121a9c47c88131a6e07743a485e0845723a4935402b8dda00aa10cc12704231d0c2b940b788ce16f429a80b684131d0c08d42018746086c223895683ff176c0dc41fd9f5e3ef42418fb683ef001c00781fb03de14c459441f39d2e1ba483941b3800e31840ef81b30b92317a0f2c4670a6a45ba0d9c00718c20794597942117ee077c2da81b318aa1d3c1d3956283cb06cc62a853508ce077c2da81e188121d3c05b41df836631540ef8c5f0b7a077c0f040b78f6a23ec47e927f0fb202dc2c641e198be1eec3a791b7220a46f20efc007138a31820e9c5cf0c3e12d20d9c00718c2151c263402d9f0e1a0c81d856502e205a49cc8043277d00a696592af1d0a40d42529033093a40b4965956b005206cc7a24029aad640747429035094a40cc24e902d094640c4965802d005220a2016c69f00b208dc1508713207100a66a38d490fde4b14014900f005a074c459903704fa142cac5869119b21c142af80090dae0bb2014d71d09d60b14782827d09ce00a44c041d3843203d478241b3a03a0c9435a97490ace00047ea835f0ac606cc98d41b7800e007462e800703a630e40568c1d080606da0e9c007015a30744bc8bf5080e06de003924f18c104f600383db0d9a21940db8225180e07c41ed87c90d9a04f44328867047e47bc06881de813f001c5f5809f1765069e361879082cf514c29488ae8213185427b401d800e))) (q (ReplayFast.packedGroup 6 0x3c8c0e18fb8836f3cb40e18fc283270a6438040e78d9e187c2a681570736019c1f78153053e1b841b094612566144407384a5092237fa073ce29091e380a064c13305a2274408d8133026a0434061800900160b3416880e701f215140c980c903533d7422785710e565922064c0090016039c07c8545036a06ec028844b035215cc0db9269019106de0ab839a8193193c00e834903be04141798b7b0dda03220d4c54d0ab6193c367819d869a25ea0c9c009036a06ec0068393138a05ba0a9c3cb04e904ce0568132826b186c3098132821b04d4086813385a21b3c3e180ef20f63f1c0a98549003e04ca0a9c0c703a9043608d81bb021a17c42b985710d2a118c2a280c7115e31e4324410da98a1a4c08d87170d9e03c407a94c5036a04d416885f90bfa04342a7854d11aa44cc012822902a601dc0ce83ef0325067608d81b5021a1c5c07a80f10bf22354012815303760b441cd419b95c226945ab419380ce06ec1b2969b03260a7cb5192e3065201841798b8515c62de428e8b6e8327487c1b083290ebe0184179800119762e1209ac11b059a0b4405686cf037606d46d6871311b617c42fc810d0a9e153438b913301ea03c446a802502a601dc3b1839b0d761f9cb0e411b811e025404d80f701e603b409a81930c2e0fcc2eb871702c636b42f888d50236083c46b4193826a03dc168955682cb17ac9b641638bd64c420acc87f2a9d041662789ff164e2fbc0828b78826b026c00f86cf02690536135837d06aa0eb41ac4137a0d2467c3768112826b02b407b809b05a204ce3e180ef233241ec29a80608173492c05c40c989ba14b41a140b781023bd2025c3c724c500f6056803b007a0fdc05b853509a214d40258286816f14d41fb82d1054e012e25888f5193500f600f803b007a012a03dc30303f60baa025c713015a1efc29a91a301ee421c77f804b060e0204144404b83f60adc36180b6807b00f405687bf00761cbc0999133230e012c77f80f30af204da025c48f0922122c8db91c7261e468a01ec2cd0e5e34b42d285f30bce497c05687bf003e00ec93a804b00d6494c04e8043007a146c2a485350819012e3978d2d0b4a02b43df801f0076494c1e684eb009645e429582bb03c60a1c92882a6809704cc2ee401f8076012c05680c9026a07b400f8713059a01ec39782cf029a06a43df9253259e10ac14381cd054d007e09a804b015a007c2079560803f00ec02580ad0f7e007c0788535234504de8438fcf03863ce200fc04b015a1efc09a81ed291e007a09ac04b03f1038632980e1092212148af40e1a2fa12748a240c98076012c05680c91ae238440a8948f0b2e1efc38980e101ba154c8db8399004a3bfc442849b22cd032602580c9081e02b43dc954503f1032602581b7009602b43df81ed003f03bc3b1801f0d9e4732025c03b00ea012c05bc53524aa589a03ac0b70bae01d205bc5d1019101d6a1087130022523415292b500761d8c1ce8763080630da01dc13700ea04d401d8c3f07b239745b7403b807604d420a80b6826f01d401d80b7026a0fe40ac8151026e0cec5594137807604d405b95f302c901d609a803b08264344066948d016e589c47e89010996210c3ee972900ea07ec545413582b204b401d8011016e101c09b841321a2033409a803b082643440668011291a2aec05b8407021216d403387b311f223ec47e884b1006210c1638bb716f20aac156826707520ebc4a98c170702045c17c824d033904de09b803a82b300ec05b862103d20fd4209815903ce03740708011019a589c48092050fba0ea420f8365181e03b420e933082b300ec31081e9082604de00880b7186656cc4178b78826b166462740db8c924e0432140c9a91e165c2f480f126d101d601d841321a203c4064803b291a545423b8621082607a40ac807501b607ec10690d101ba08e409680cd07b202dc1fc81bd0ad604dc2da842310ca21a444a8803026a066c1f9829d2c3a1cc461183c905c104de06683f90c2615ac323842310ca225409a812f0aaa1564076829500a104d64128c66819300eca4684770c42104c0f4815900ea036c0fd90d101ba08e41ec80b707f21514211886b11a6117c06480ab0dc254dc5c440db9596003c37f81c680eb00ec23b8621082607a40ac90d101ba08e4066948d07b202dc1fc861100ce01d453c813504ce254c06d8aa8826b0fe4156884310d6058a03ac61107f207ec2fd92d70d42386443386e10dda1cc44039223022201d416e83ef043d01d60e38c20807701d411b803b059a08c201dc075046e02b41308135067249f401d8326826b02b413080c5a876489a03ac0ad04c201d464d88f923e6489c168823080eb02b403a833905f602b413083e707fe326c48087dd026e09ea03ac26100ea59bc11d407583da0b94062840700e903161c6827a80eb07b41728413037a01d4a8a85dd196603bc367911e80eb09841f3861105ba0a841c882fb11be07ec917886705a62764398880707de2412025d48d002202dc35f86c116f210545b740119b0603341bc80b70b2a004435f86c11712101c43782d116990046a1080b72e42360c1bc8595026a103c03a80110c42486406e83630096056438986cf01c210640ec907522fa03b4779805b018a003c101854504e220748ca8f310fca122c9a840c5832644a41a681ea8097) (q (ReplayFast.packedGroup 6 0xc007854500461854063851502ca02ac08240238006003c011810982121d3416881508047000c0078023281e0532011c003059a0b440a08003001e008c0b0800305a205341d0815104350586001800f05a20584a628151079d0586001800f0a8a031c9ad8003001e1bfc14c8023059a0b440a687bb0282086c1d1856505ba0d5a011c003001e151430a80c7059a0b4415981610c92008c0b283cf0a3217dc1478299067a05040468043098a43c20b0c003001e0b440a681518f761594161414d8a8a0b446d6938e828f16042c19002828b0ecc9e2414194b229c40e48a76827b19547ae86910ace06342b193191d32111c81a8719206100a62238029003d04e62ea83a3001e159c23184490ac6172422141379982111a00bc01710e2240c722413583c6111a099cfdf02ea3e4a092c71920c9047e1f785652b16159c1628dd282373f54a34956a82331b3c077907a821b230c086411583f60a22086c25d021a05d40c78fda821b3a2c0bc8e76820b0b443dd40fd8dda06bc26040e78d2a0a72036c38929e900ae24c849b1de5009e1d68bfe803f01845bc84fd16b1005e4388017092e11fc76c40179d9a122c8a14007a3a2471c38c91a28007046c16682d104fa000c2e685d90bae03bc36780ad03f21f0c1f780170bae02b42ec85cd003e0894003802706b20d6c15483890279009e77a85d70bb217348e38f9d079a46042b2848b29360f64390836724b6237a00bc2fb064a119c8e38f9d2301000e1688027024e07e40018dad2aa9000e013812703f2184c00b81a1024a047c064802b00da000c07387cf05a20074166871318ae3064594840501b23cfc7b885850d82493c7bd8f73036625dca0040e785a2009c093802b003a049408f81f9002e0684064806d059a2fc458085310bdd000e1688027024e00ac00e8125023e07e400b81a1019201b430982cd019a03ac07886430be221740018bf1028e2c02001c2d1059a07e400e811b0e26000c594896d12a223f49c7826711a60fcc3609647053d000e4128531113a000c7728847049a0aaa064c4bb25c901b60138127059a0b44015801d16fa2b845bd8b5709ba14c430785888057009c00b81a1024e07e430982cd05a23d6ca05861f0a9a52ac2d685470d6a0e6c033875b06820d1c0a987130f760464300893e802f009c09381f90c26047c092811b059a0b440dc812d00da00747ad854d12b60544413815502ae14ac2a2854704e60904367885d1d3200ac00b8ae317064fa41da40178ada1b3c09383292566005c22e402b8d9e475414f83f30da2018403a802b16be05145b5407583e22b92036c027024e07e4036859500e901b6013812703f20b44166811b037204b403681b31b5a0fcc3098017014e151c4aa866f01921af44bb81d727da1b24494856d053a1b8407382530a620f5462b40e783362dea064d6c909b611ec061c56d0205029e6278bef03462c9a00bc3f30f12184c08f8125024e11f436786b1065244cc03c882702ae252c17a81c10e72005a036c1f90f1e4e3c2a2854701e21b3c4e881050f1e4e3c295806d17ae2fc45ab860d0e6a069a036c06d16f6306459486bf070603647b5406d87ce4bf2013c11b0376046c0da806d0c26186c16881f90f860e4c06186190bd6179c064811b059a09f441c802711aa03740788f77029a02d422c80e701fa0a5405340fd860204dc18687192222420412a84c281cf5004a098468816b15d449492dd09b5009e036861303f20e4c1b280c30c3217ac2f380c9004e046c16682d1104e043405a40c380da184c0fc82e90c32186c0648027023605c416682d1017e03d414d81bb036a08a41c980e680db0324013811b02e20b34168806d018e0a5c05f80f5051a0a6c0dd81b504520cc406180ad03f20ba4073c0e70f860df40898531026d030e4aa85f10bea17dc2b9841707a20c141cd406d8192009c08d82cd05a201b42ca854712aa06ec0da8f5b01f217dc0b08f7704e608741a2893f271d01b606180c902da009c08d82cd05a207e409f81b506ca0e4c07e806d2daa15cc2a8810d0026235406e816e821b02b43e1883903f20ba40b88161045203e407382b9097e0df408981e30c221bb409c82071ef20c2406c826c80db02b416881f90f860b3409f839310720fbc08d873d198a01b40b0822901f20ae425f81e280db004c00d827302de0a7c25d836100d903f60fc80c9027e0e4c08d81b507de02b4061845902da009c16682d1055e15344138573038209cc6628305053e105c0c9406d80da02c2073c0ad029a0dfc07382fd075a09b2073c3670125030e06495670ae217c42fc80b58192255405682d103f21f0c2ba873102da009c08d82cd027e06d407e8cc5072602d429580f111aa050415c81e310c2053435e81130c2252b205ac0b501f1009e08d82cd00160024061845b06f607e43098547004d032608d82cd05a204d40868009018604cc0dd81b501ce03243c483f30d9e1c4c08a805108c206b40d48241073620843b1961d256a35fc35d87e683530d240ab834d256a1aec0d441ad87e61bdc42841a9838a06b208ad69b1eba0a2c1cd8571067e0d144784027a6d2009a073c5450229032608d81bb026a0434064969b035103261688135021a0024099811b037606d44e886cf0192018406180e7256a1afc0db81c71cca070c73841c7891e) (ReplayFast.packedGroup 6 0x235401a921d0a42451201ac091006a45640c5817f00b500d631b9166805b0654040804722b100a616687130036008c00182d1005200d402a915101ee03c42a38ed1006600b40ca9159261e220c0704055806a00a416687130036008c02c8ed102f606547fa915900aa11f424597492289016601a8029059a1c4c00d800305a203b44aa803300b2451424486cf22bd016e7da81071fe901667a0915f08fa127c90e91590b3e079c09b403580520b343898023006a03dc02c805b12aa00cc24a847f00be44a47a0911680bf06240be805f0af23f147a08fba80bf40047a08ff880b7446c0c4817d1f7e3fec4aa857880b300d407b8029059a1c4c00d800305a2016402d895500664874367890e80b7036c2e7803307421b3ca8a91950d8a111a02cc03500520b34389802312aa00cc249849508fe01647a0921d00de469ca23859f1f8a05cc80040598d9e45f201ac029059a1c4c01a805508fa125424b86cf1de501564aa8032806b0b340118713005200d47728373032a463c023847d090a5d248b740478baa00ca01ac029059a1c4c00d802300060b440788547005a00ac019c03b00c100ae367802b01c2220c776849d234d00b60f3844700c2020473e817f1dda4c3c3618ef280530b34389801b004609f48258d61005200b481c803520ca03dc0788547011a3a447a6974900aa41642428033204e20e403b834f06a64b8402393a100b100d681c8d61059a09f401a8e91092e00cc81395c5107201dc1a7835325c2416402393a100b601669a09016806700bc13e805904a2021c9a087e3202e4a2414982951e221c2c83e402d8052006c16687132096008c00182d104fa00b48328033006b03cc076803480670b3438982d10006008c00d8029005a41946b18d6120963a441d183a128ce0cfc1a2902713b24f7c02c901700663c42016c71301ee151c748802d20da063c7c983a307421b3c18a819c8053006c16687132096008c13e8fdf00be00a481c405f83023a4401cc0f701e603b483280359e223d3401a84ef014202f43f8887724c241d47a0893c80530b343898023005203dc06e802d8c82421a014c2cd0e263f7c16880db210e0b3438990650036000c16883a10f760e8c7ad904b0e860fcc6b18d6104fa420c14e868105360a3c14a8f1126fe0cf480b8001204e00e404c90591d2212e490e401b85a2006c01480db005a013400d8029017e008c00182cd05a217d42fb861f0e26017c0558069116e032406380dda0da3a440c18fde818f031c22340c98006005410283452879031e0638e7d02fe3bb2063c17b032a3fa4126825b1fda3ff434593ec8157017c16687130c3e00b4014801b017e008c0558065011902ae0268003002a08149cb856d01f20fbc16e829306390236836903903323a42032c08d00c9017e014814d00bd02360cb817d1ffd0196890817f1fe1017e016856d1af603cc00d802902c603b446a861f017e361c16687130bce008c00182d1271e0fcc358809105be0e8c2248e21088e1b42016c01b005202fc0118003059a0b4401680f301da02347ae814d074611246bd856b0c3e040402f80ab088e0192055c0ab0d823c7205bc5e91fc902ae389806504b241d2046c01b00520b44046402d85a2006c0148023000600b4046c6130ad617c4108938e805b0e8c0b440298baa023400d80bf0046000c168802901e603b4021856521e2184c7ad8567005a0e841d180b7052a0b1428c96d3015500b63678567008602740378565005a0fbca6b80c7071a032409b8fef02e63e9a064c8cd023640d48178489219d031e223806507162202032d031205e14847a2402d8d9e010c04e806f1eba112402f80c7088e40c481a902f203a00b47ea848900ca207a063c6cf044e3e6409b81731fdd00a6046802300060b4430985670aca155401482c5018e0e8405b83a2818f5ab42248562805315942b3801b0c26023405f802300060b3416882c30f76191c01483a102b9023600d80bf0046000c16682d108a2159c2ea86cf1eb60054221808d0aca0b1423180b70746112409e408d818e16bc07c4029811a0a54014408d80520a4c9ad82c480531b3c05b83a30892023401440b787de13a200dc0bf0046000c16682d101ea15142a382c50036190405b85c90d9e110c08f84630caa4c6410040b7803618d42a385450aca18ec32080f501ee02fc011800305a2159c1628555016e0a64348813906420c8c16e83a0816f019c0ae815313720e8a00dc5450a8e0b1407a80f7017e008c00182d10192043402691d30aba118c30986570d1602dc31c806702a60a7c1dc83ef0c0604ac00d84e4816f184c0f98447171604dc05b40c98a8a151c16280f501ee02fc0118003059a0b44064921f08c6184c32a868b0d2a4c6406e8645281617c400a81350ae619cc1e283ef033a0c7206ec4630d2a184c90f82c50c72019c06e81690c260e8cb6987ba81bb15749cb815313710326026844302d247e4a0583a30f7631e4b0e40bf800606f431080bf01ea03c42a2854721a2079c16281450826487c309800b02d617242a6940b025e518205fc0bf02120b440648621037a184c2b285550c8e1eec1f9815a8193188406d40bf8c420b44005801b017e037406480f908a2036a011c2d10006003c2a28615018e008c14a851902ca42cc7ae961d0f7502ae3dd81648047)))) (q (q (ReplayFast.packedGroup 6 0x12c04686db1b4a183c6338385022e026402280e5017e101425795ef18d502360468099008a309c1678bd901b247ac3a781dd1845009e04c8027123a01141678a9b010e2b2caf480c6811b0264046832f088201143db80a1013a319a050c0450f6e012c6ce8003178d027602287b7004e2b2caf184af18d5023604c804b008a009c04e808d0222488c05087b7017102860508044811b023404c809d008a009c8fc874303ba02e6adf8aca8133543c0488b3700062b8c5038af281230b3c048404b859e012c048c57f0089012e40788f3100a479c01d80990096489c57987b305965202025c091009620148f78807008a25bc0ee80fd1845026601d80910096201c61380fd166d024601d802714ca20148f780908097026440487d7109a200c0228027009602e404587310192132404e94a3018a0db422a94c1158d032604c80451012200c02580b9004e1f5c0458731131a0314a728804818b29941dd8b32817301140138acb18d616fc0af812d02625c8459b4099901e23cc40291e7008a02643db923324160274a8a94e3166d0266a0580448123009c16793091535012e40788f32465011601382e500760c5c022809d0096204c985404b815a09848f99227019d011601d80c4804f0114013940b008a009c0258091072a443ca46952b07d6018481f838317120ba439a82f12556422a025c0270172018404c80b900c201140138091221e54ac1f58c2717461bbc840804b1d560f1c3e2875f0191024604880b9808a009c6a14099865e0232022c0270076018408c4027804e1edc05640278076011403080270172098463386150a8a026205cc0270f720184022808d0c3e1744a6281dd1661009e013804507ce02746f188e7059e479c91d402780c22cdc1678026808b011406987b7291a018405c8101020a0b445e3410588d60b4457940b980c2287c6338b310172110461041018ea635641678bfe81a701141238003046202b4130875300c235c4193950711ce479cab182cf046d011608080452a2a0184062c317018a095c22080b904750116080832701a601840a780ad04c20b3c3cb8237008a08ea069c101018a041418b814f0f2e000c06941058882492c11d4101872a18543db8545291a553c03082cf02022fec5128b33010e31aa080d48100c21d3ca5a800111f201bc93584ab02020a1459b4101a3e62124aad903881fb56fc21e809c81cb0f6401991e281c3187c2e880da819f000c11840c98192472c8ec85d70ee246ea064c0c90ed61ddc2eb91bc819347343b691ad0ba241ec030948d2945031e16787b7000654ea062c0ad04c102fe5ff82cf18a902f6086800e814f029c0fe40ab8be61912053c0a71f7211fc7d940a7891212547d640a1a816023204ec033013a48f4619409d807601841678be5014230f401d809c81430ce42a280a100c23d6c04640a180220ce204ec3ad16390266aa7808c812f00b4857409180c202363b194a300010226a10802c810f18440c8802a80f70f6c1f282bc80470b3c389401f872e07e200dc39303f1005600a801f0036008c76b406f8cb25cf2034c6bf2a2d017e30b80ac80b7110c04e405585fe538a023c0472e2a2e3a023c6ef0dda2d3a01ec303070e00b4135803d138e109201ec1f5005a09aa017c18702f63e12016c003005a00bc169402d805a01541ed8047007a000c1fe962711f224048f987dd1d7e0b0402d82db00be0d7c1b8841e80bf0304072872f012e08a202dd27d12f2106c1af4055808e00bc00182bc808f00bc072802d0e5e00f40238055066a016417e80c1012e08e202ac0c50059011e1b5802d805e02b4181800305b20f5c14382d3008e0e24072833329f600b2023c003005e02b4143830305b20f5c1b7402f815a00bc01c833307ee206c1434039815a00e40fc402f80aa011c0fc82e9005d011e167804680b3184405d80fc80ab0fdc05682a1008e5454168832d080e1ee4197924f05ed011e3c787b905a21c4c023835d05b60a9c3028974808f489c47391e71936231c1a5402f8f1e00bc01cc7b9065d00be91388e723ce545498282ec805b571c18f402baa624e448f680cf11f100a6ae2917c8047007c2448ee8803f005400d849f090e3b6200dc4a30942090a00ac3b121e61294247916a80070b341688015015a000c389893a8007005400182d1215e00540568003059a0b4438987bf00f60da489c83a12a2a007c08a801b04da59d4192401facf20c1a00dc3872cf1005600d8023059a0b4438980290be6187c310802d007201540238e91002a007c83285470c6a0374836812d005606640538bf90e2a2cc200fc01b005200540168039059a1c4c011861f0c42011c748802f05a209f4295849700b2405c149829501f241f40929075210e02243f6863709a6007a02cc497191e042c12d9074802b008c014861f0c42011c01682cd0e26005483284ed09de41f414d8f10802b008c014861f0c42011c01c802d0bee17d41668713000603d431a8f1101ba023427a8015067e41f41a2931480ab15140e5404780060b4422382cd03de07ec5808997165500e601680290c4217cc16687130036008c00182d104fa03dc07981cb007207dc794803509ea07bc0fd8dcb160100d60f781fb165100b601486210c3e17cc16687130036008c00182d12096111c0168ed101ee03cc07691511eda) (q (ReplayFast.packedGroup 6 0xf1ca03875f23ae1c4c3a7953f16b50036028802b0a8a05941678713001a435ca07800680a30b3c001803f077a1e3c383802d00a203fc3a78b5b1736129c3c9832f17b90146167802d007e1e3c0018707077a12ac8e8402d807e1e3c00682cf000600ac30f85cf079e1b3c38383bd005900fe006802b059e000c0288d7d173e35f40088b0b16be1b0401f8c090c3e173c1e786cf180a1bc48e1403f881235f45af803f1546176c0254051801a00ac02885d50d9d0146036802b00a21754006406d859e000c5af83c7271254fa028c02b059e024402881650022003430b808b29fe1c4c03680f30aca4a342eb808d001e016c03dd00502e641d2036c2cf002200ac04880510c2e53fc036808b001a000c03d95c50aca005a03dc8b12a22078a036cadb00962d6a028c02b0006151438388b1000600ac2a2870701161a3c38286d7001a15943c4863501ee03d41679511281a15a42ab800f00a2591498f81be801b00ac16780030c92171c3c680f501ee1514367809100f601b43838cd90f120fb404586ad0d1e187c382809d0cce1b6490f91d3001a029c458842907a20b9c887833f017901b66be806c80f71e3c1de8707238501b65af8b9f180a031437883fa80bb09a41198143102d00f613780030056022401e83c307b201b452c404187b20f0452d403d87e21e2430a854505ba0e4c07d8085020223ac27585150a2e1e6c0b2403987c65502016c091238500ae0fc80ad000600b401583f7008200f41c98127003602b401680390f8601741be80a30dde025c2ec807b036a1c1c0898efb2a0e23bc46986c123861c8c286852b222202d412684eb21d1025e37786cf01de0f7477a812b022a458c8c084eb2862078a02ec0ad0f86046402e807b8bb2114c2a180b4807b00e43e1803d012e046402e84df00f642041e394071bbd01ee03d86ef057a0cb41af89bf05ad01761bb960e808302b401583f70f8601041b48097207d010600181f900560fdc09f80ad005a00e43e186cf01de44bc1c481b3057a1bbc09783dc80730a9c1438289045a0a8a015c1f9015a0a8406483e90056258c15080c903f200ac1cb8127049e1b3c00183e9015a59fc02087b9007101061538287052201741ff82152882034201cc3972472086c020842a80570a840648039005501761538765050d00e601c80c880570fdc0168407015a000c02e83e7005a326c47c91f30b26489c16b859d00550176143833304d60cdc175404b824a012c09781e0803706c400d805d086a19e2049c09320aa41ac08590468127024c08b81312081024e829810d2089010e02186130d2501760d881a500ba026c04980ab019b007400186cf0122487406680bf220a033a040c2171832020492b40cf809645f2066c0910d9e315c5dd8081017603dc2cd409381ee026c0d8801b012a01740d580b7012503063b1874b01220b8a055c1b1034a026c00d80f70c3e02dc21880dc813f17ac05540938c265aba03fc1850655017600d81b1011e06940d594c50be215149c7801f04e25a84631839a803f151432494c50be2185418d879b0ae5006e00d801f000601fc04480ad034a0d941cd805d07fa024c16b826b07ae107c43382df23e60e64a8380c1061d024e04d807f0736027c05681a501de024a04fc1a5012a033202ec39b00fe025404d805d034a031404f80cd85be061204fc089061202b4049c6cf0f863dd408c81db200901fe0478095013601740d281ab06ca01fc0498335057a09b418980c504c620c441f8235019a033c07981ce812706ac0d881a500ba026c0478e51012a0d9403f83fd012603dc07980ed039e0f64069830b03e2027a069c22f083e21ac419826304be1af46608215219a04148114093815a0d741ac83d70c22034a02ec1b1026a0e6c1b282890136023c02e82a3015a0a1c17481710125017605682af0f7a017415a8763256a012c8c44135815a0a1c308839705624fbc14840278936009a099c49d004d04c624c8026825f14d4013412b892e009a092c5bd004d047e24880268237123c0134117891a009a08ac48b004d043e2428026821b120c013410b8902009a084c4a5004d041624f8026818b1b1401340bf818a02fa06ec5d102b1026604c80dc82030e4c20040fb872603ea00ec419003903f630d821880230044016405f80be5b4a073c40707550396202810e81ab110c9cb40d38dde533201ec2eb007a0a1a068c3e712fe489a067c0d90611032600182d2818f02dc0b340c5828e3ff42c591aa817f3fdc8b9858522fd02e6124860280d71b841e9405b80d6016a053c1bb02d2003a050c0270b5249ac194409d804e1b1c2398328805f02740178efe813b04cc7484099813206540bf8e7c81333ffc0bd8eec81231afc013408d8baa15942b48027243a029a041c08309b6009a040c53b004d018690f80e708c5012e2338026808b0204013401589b20054013401789aa005c013403b8652009a019c5c5004f0394013803b008a00cc62a404581ca009c17d804b157600ec03080450c2e553c628874f00022c9ca3d910523da24f4832404b804e039401d8b2700c2012caf18c508097009c07282fb1eb6011601380e500762c9c03082fb0a8a313c1d6880b17de0b345db40338c220f9c01380e5164e01844ff94e323da23e406a80d127225384377823e804f00cc01d8091004e) (ReplayFast.packedGroup 6 0x16c02c80f7007e017a00bc01722fe3b74099914680bf001c36787630e96005c048917e807f44cc23981b519b200fc1cd405d9de2469408d917a80b70004007802b0a8e016601580b7000e0e6c07e938e80ab01547758ecf02623bc202ac05522ae04248ae40558266009c8d2404381d22bc2002c3b724be0b22000c00f0002001401580430bae001c07b938f0055010e04d86cf000e0324047809501ee03cc076802b0072185c02980b702c60cac95a83990086030400e811d2d5d010e107804280a7175c01540058056003c2eb8004809f1c1c02391c2800b003c0008763005606e401c80a7020e05bc03b807900e2000c09d80f90a8e0012010c031001707c41d340058d9e029c001800b000a082c18c81028017030c05340058d9e001c010921b00390006015800f0072001c001861f0ba20324029820b009614ac2a380f701ea03c436781b902aa052c002800b04ee01fc2fc809f09c6015c0278e9905920ecc8ff806100aa0002002c1550ba20014053405591d2168c2d380a08097001c0254053800e003c064802b0ba242b402980ed01e603dc1cc81630655014e01585d124350006367800100a30244028838f15c101460f8807529b62b62027c2bf110e084c386404b81c200aa022c007019100fe18a805e8073001c04480c88063001c00180190365008e74680231d1500be8279073004e3a5a016c5d900c500a6048838e804704c4743401b9dde3bd408b8ede800300043b487750ee641aa008c0111d0e3a340868e88802f005c08b810b22c1005e8d5810d22b500460089047021e4152008c11f02664102006c091025e1c82003c0070052006c0018011005a2bd400680d91346005c3608007059e00ac40d8087071e01543898baf03de04bc096800f01360e54011402d800e1bb400b86c107ce0f7c6f14017802e000c00d8047000e0044006802f006209a4016803915c900c641a883b23ce23bca83953115c900be001801b002200345a789a515b1006e0038011001a00ac001854507ce006c0178ad912d61844a98808729c223e40f786e1100e47cc53788490e62175c063402f800e00a61ba800c8037001c00d8a070019006e001802b059e1c4c2a280110036074c0148af70d8201ac1ea40298056151416787130036001c30883e700d6538200dc6cf018a028a003c017002200340018007025a006c57d80d900a9006e00d802b000e04b400b8011001a017457486c1193623f4469871d00a21c8200dc007025a005c0068003003600a402e8bcc8053006c003812d0346003200dc0170022003400183a715f620f459e4007802e004400680030036001c5748b55171e011ca994007859e1c4c00d8007086a005c008802b0006008c07680290136003c177838d099e019481c40298e0e1b3c06291bf00a60e9a011c02f001e175c0dc401b802e0044006800300362ba4a8d8b548037003400d86c12cce326a00dc02b0c2a15140038435085a10cc00b8011001a0b3c00186e100362bec13483e30d82206c2d980e7106a233c91b802301660a0c0bb87131c1e092c26585210051008e57d851900620b54122401b805618542a28007086a10cc00b800d059e000ca9888fd11fe210c469881900b2206c91b8bb500360c6c28c85170c0217fc87f84eb281e03940978351098a3a6200dc02b000e10d400b82cf000603cc389812f005e07fc5494007802e0044006802b0006001c5748b5500362a0438780690056005c003800d00222ba40018b5500362a0438786cf059e543200dc26903de2112003c023002e0044006802b0006001c027870f007d001e01580170006006c07b80f30c92059401f84cf098a4a3438380068037402c843817b1dfd005e04b804b0036005c16787130d9e03140228ef28097012c00d802b0f6e005c6be808b059e1c4c30b800301ee03cca7f864902ca15949468cc90baa0234062807a8097006c0b8802b0f6e185c008804b01ee53fc32485d500b5012e0158017059e1c4c04b808b0d9e0314779804b0d5a469c30f811b226645f2025d74922fa043c042401b8096005c01582cf0f6e35f4045800301ee03cc37c864902ca15949468cc919b2003cb8b801b0435012e01587b7002e0b3c389808b0096192404b86cf018a3bcc8ca812b010b15948af404b802e00ac16787130f6e151c01fc6cf018a471a00bc02b1afa1b84045868f059e1c4c3db83ed0022000c00b854701ee151466c87050dae502c458803f001e54ac2eb809d0246487a01fc789007e02640428569074900fe0b8878901aa110c030809d010a14446b081871a3100be21d839f1d2206047ef4017805635f4001801719921edc324861729fe0b3c389808b002217542b285d7007e003c02d808d012201ea00bc02b0f6e0594324861729fe0b3c389808b002217542b285690bae1b3c94680f3002e4ad403c802f14b2012c53e40a3825e465204bc4cd0055021631a855680b3546c006403f99b2498c2398016801b0b3c015800d0f6e00fc5af86c100222c2c0018b9f12b20e3c37086f1025e0f4c602403f859e000c01f83bd07ce0044042809700b22c1204bc61129c102164cd8b98807f000c1f3801100560b3c01f8aeb168a1b0430894e100db0e3c028c6e107a604ba01fc011059e1bbc01683e115b500b63088190801b0b3c389802d007e1e3c001800d0f8a))) (q (ReplayFast.packedGroup 5 0x140038a77001300e400181f1248a0102002c001000a00ac2a28649016e001c07e87ba800b001c01580010a8a00140b180b70c921854090938e800b1b3c01585450c92001c00280ed01e6023c064854b041e007c3dd4005805618542a2954f000e005495791330a3e06e406480170735000601c8007000600ac00780010022002c01080250a56151c07b80f10192004c00e8009000a008c9578016804700ec90f803e800b000c1118007019200e40158031000a08f48658d790076118c34a806f12f6040c04880510692469c05f802321c22eec10b8c1a800b104400b803b08c600140304017a8f63e7489992428013104400492b5007635d4442804d014e0d24016803f002e009a016c6912b2a09e2013cbbb169604947514017802e009c75180c5042e42ec08d8ea4804f1bc45bd4023824a1db45dd808121c5004e0ab81b500260024026803b255e4acc369875d2485004e0ab81b523821044295802d00764abc0ab81b900ce187c309940b0a9a252c9ea875d06821eec959879f002602e465e80511aae352c0138022805b055c20884630cae502c84c9353255e1eec16483b700c100960158f5b004a000c01080f30106012406580a9002a5b8c075804508224f1c37282c8804b001c064802b02c6001c01280f90656026c1cc804b02920332012c02101da020c00a80e301be03b401580031eb604a41078697005a0612010c021004a000cb7180f301d6001c01580c908221b3c017866f29d100be36784ad0d16012447693ed21ce032a012c0070056008406486cf013603e406f80e30cde00bc0948024805f001c01080c90d9e026c07c80e308b653a2010d19d0055006e003802b233a4e3a00bc6f118310046000802b001e00442eb808f01ee03cc076802b000602dc0b1801707321c7c06b401787260b74058832b077e0edc969819f2b81004600780010726486c005c053001d0006015800f0bae002c00080af00550006005800f0022000400388210735004600580111eb600aa008c0070056000c38380f70016003c36780170022006c02a84eb014a02443dd804e803700e40018020802300442f48036802f003c3dd86cf0e0e52842f48011002e0bcc0239080802f13ac01740118c3e50c402b8e0c801700040078039000e000c02d805901ee004438380170d2e1b3c02e803100161eec839801b0236417202ec6cf007f024402e40178006016438380f70072001c1cd86cf00aa011c018800b012635e48998e9b05e50046007800100b600ac02c80f706ca00e40038003007e018c02f83d90d9e1d8c008801703e253ec332406387360fc4091806080bf000c003800f0002) (q (ReplayFast.packedGroup 4 0x16006802b0c3e531400080070072001401a923d0002001c01c8005006a1534015800d0c3e000c5dc8b2907c635944028831119e23749c8812d00fa2dec3a4838d0d8254dc3c2818302f2099414081d0800b002c015861f000200e400380030c1e004c00881ef12aa2bc404880bb0009004e405800b0072001c001801315e1002e2a6802b001a187c00080390006002c0fd898b0c1e10944ef886510ce201c4d9811123f21d0c6b28aec802700ac003800d0c3e036c2958547005100460fd81ef0085003e0198091081500362e4802a80170e2c000400980021abc00481ef2bc500263a780010b7e000401c800715c21b041c680730f0900162988541147d000601580050bae00240038a770072298c0058ac300020c444c3400b800e002453b8003151200e453186ef130d0026002802b2c4e23f446985d500190016002800900160006003800315122a9c01580010a8a5a2c53b821707461b041c190a927e64292004c0090016001401c8a5f000a00e4001924914b5002e00280390016003c536800700720014531802b000215141fe800314b60f8c32486512c4e540453088f906ca0b7401e928314ba09a413f961c801f001c01c80050016298c001836b14b5002e00586e1000a001c00180091512587437781b280130014004400b930e) (ReplayFast.packedGroup 2 0x83c30012000c0028007177600e459594e311fa234c005878318ad002e0048007000a00e459594e311fa234c5be802b2a6e1b0403640058056184c015861f001a190c2a38003000a53143838007001e06cc00c800a801f00040fd802b0a8e00040198091003641aa005c00f0001)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38965 : (runProg 6 (evenMask 217) (s38965,get4 s38965 0) p38965).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1.H3 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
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
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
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
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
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
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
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
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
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
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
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
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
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
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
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
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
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
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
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
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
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
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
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
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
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
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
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
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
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
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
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
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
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
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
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
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3938 := (m.poolC true [37] [16, 32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4081 := (m.poolC true [11, 35] [16] 0 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [14, 19] [32] 0 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4253 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4325 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4445 := (m.poolC true [25, 42] [16] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4469 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [35, 47] [16] 0 0 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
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
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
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
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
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
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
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
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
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
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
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
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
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
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h14 h39 h56 h60 h63 h64 h72 h80 h84 h88 h103 h106 h120 h124 h127
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u78 := (R u14 Z671 14)
  have u24 := (R u88 Z1201 88)
  have u29 := Z1466
  have u93 := Z1467
  have u42 := (R u106 Z2136 106)
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u63 (R u45 (R u39 Z2396 39) 45) 63)
  have u49 := Z2488
  have u113 := Z2489
  have u55 := (R u63 (R u56 (R u39 Z2795 39) 56) 63)
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have good : Claims4 f s38965 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3427,(R Z7384 u55 55),(R u1 Z3 1)⟩,⟨Z796,Z4514,Z796,Z796⟩,⟨(R u29 Z1565 29),Z5553,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u109 Z2326 109),Z6576,(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨Z161,Z3644,(R (R Z7482 u64 64) u80 80),Z161⟩,⟨Z1114,(R Z4950 u84 84),Z1114,Z1114⟩,⟨Z1820,Z5968,Z1820,Z1820⟩,⟨(R u49 Z2530 49),(R Z6779 u80 80),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u1 Z415 1),Z3886,(R Z7608 u55 55),(R u1 Z415 1)⟩,⟨Z1335,Z5224,Z1335,Z1335⟩,⟨Z1951,Z6184,Z1951,Z1951⟩,⟨(R Z2781 u120 120),Z6887,(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨Z573,(R Z4277 u84 84),(R Z7786 u64 64),Z573⟩,⟨Z1427,(R Z5371 u84 84),Z1427,Z1427⟩,⟨Z2197,Z6372,Z2197,Z2197⟩,⟨(R (R u60 Z3074 60) u64 64),Z7177,(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3489,(R Z7415 u80 80),(R u65 Z31 65)⟩,⟨Z929,Z4555,Z929,Z929⟩,⟨(R Z1629 u64 64),Z5608,(R Z1629 u64 64),(R Z1629 u64 64)⟩,⟨(R u109 Z2412 109),(R Z6616 u55 55),(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨(R u1 Z195 1),Z3718,Z7514,(R u1 Z195 1)⟩,⟨Z1148,Z4974,Z1148,Z1148⟩,⟨Z1836,Z6004,Z1836,Z1836⟩,⟨(R u49 Z2589 49),Z6798,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u106 Z495 106),Z4084,(R Z7714 u55 55),(R u106 Z495 106)⟩,⟨Z1357,Z5252,Z1357,Z1357⟩,⟨(R u39 Z1984 39),(R Z6232 u64 64),(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨(R (R u56 (R (R Z2865 u24 24) u55 55) 56) u64 64),(R Z6997 u55 55),(R (R u56 (R (R Z2865 u24 24) u55 55) 56) u64 64),(R (R u56 (R (R Z2865 u24 24) u55 55) 56) u64 64)⟩⟩,⟨⟨Z594,Z4332,(R Z7813 u55 55),Z594⟩,⟨(R (R Z1464 u84 84) u124 124),Z5432,(R (R Z1464 u84 84) u124 124),(R (R Z1464 u84 84) u124 124)⟩,⟨Z2225,Z6410,Z2225,Z2225⟩,⟨Z3198,(R Z7211 u55 55),Z3198,Z3198⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3538,(R Z7444 u80 80),(R u65 Z64 65)⟩,⟨(R Z983 u84 84),Z4614,(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5667,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2478,Z6664,Z2478,Z2478⟩⟩,⟨⟨(R u72 Z277 72),Z3762,Z7536,(R u72 Z277 72)⟩,⟨(R u88 Z1184 88),Z5007,(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨Z1857,Z6046,Z1857,Z1857⟩,⟨(R u60 (R u56 Z2646 56) 60),Z6834,(R u60 (R u56 Z2646 56) 60),(R u60 (R u56 Z2646 56) 60)⟩⟩,⟨⟨Z533,(R Z4192 u84 84),Z7734,Z533⟩,⟨Z1390,Z5301,Z1390,Z1390⟩,⟨Z2067,(R Z6294 u80 80),Z2067,Z2067⟩,⟨Z2990,(R Z7068 u80 80),Z2990,Z2990⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4386,Z7835,(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1491 93),Z5464,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u60 Z2259 60),(R Z6448 u64 64),(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨(R (R (R Z3315 u120 120) u124 124) u127 127),Z7270,(R (R (R Z3315 u120 120) u124 124) u127 127),(R (R (R Z3315 u120 120) u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3596,(R Z7462 u80 80),(R u1 Z101 1)⟩,⟨(R Z1011 u24 24),Z4925,(R Z1011 u24 24),(R Z1011 u24 24)⟩,⟨(R u106 Z1758 106),Z5745,(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨(R u113 Z2512 113),(R Z6708 u64 64),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u72 Z331 72),Z3861,Z7554,(R u72 Z331 72)⟩,⟨(R u93 Z1287 93),(R Z5197 u84 84),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u109 Z1906 109),Z6114,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2734,Z6856,Z2734,Z2734⟩⟩,⟨⟨Z557,Z4235,Z7757,Z557⟩,⟨Z1411,(R Z5340 u84 84),Z1411,Z1411⟩,⟨(R u106 Z2174 106),(R (R Z6334 u55 55) u80 80),(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨(R (R Z3047 u124 124) u127 127),(R Z7091 u55 55),(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨(R (R Z750 u13 13) u47 47),Z4451,(R (R Z750 u13 13) u47 47),(R (R Z750 u13 13) u47 47)⟩,⟨(R u29 Z1507 29),Z5519,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 Z2299 45),Z6536,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3351,(R Z7305 u80 80),Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3454,(R Z7391 u64 64),(R u65 Z19 65)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4519,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u63 (R u29 Z1569 29) 63),Z5575,(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R u45 Z2332 45),Z6584,(R u45 Z2332 45),(R u45 Z2332 45)⟩⟩,⟨⟨Z165,Z3651,(R Z7486 u80 80),Z165⟩,⟨(R Z1121 u24 24),Z4955,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1824,Z5976,Z1824,Z1824⟩,⟨(R u113 Z2550 113),(R Z6784 u80 80),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u65 Z440 65),Z4056,(R Z7619 u55 55),(R u65 Z440 65)⟩,⟨Z1342,Z5230,Z1342,Z1342⟩,⟨Z1961,Z6200,Z1961,Z1961⟩,⟨Z2785,(R Z6937 u80 80),Z2785,Z2785⟩⟩,⟨⟨Z577,(R Z4293 u84 84),(R Z7796 u64 64),Z577⟩,⟨(R u60 Z1431 60),(R Z5380 u84 84),(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨Z2205,Z6380,Z2205,Z2205⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z7193 u80 80),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3500,(R Z7421 u80 80),(R u1 Z36 1)⟩,⟨(R Z933 u84 84),Z4568,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R u88 Z1637 88),Z5619,(R u88 Z1637 88),(R u88 Z1637 88)⟩,⟨Z2453,Z6630,Z2453,Z2453⟩⟩,⟨⟨(R u65 Z226 65),Z3729,(R Z7518 u55 55),(R u65 Z226 65)⟩,⟨(R (R Z1170 u24 24) u55 55),Z4981,(R (R Z1170 u24 24) u55 55),(R (R Z1170 u24 24) u55 55)⟩,⟨Z1845,Z6012,Z1845,Z1845⟩,⟨(R u113 Z2603 113),(R Z6805 u64 64),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u106 Z505 106),Z4098,(R Z7719 u55 55),(R u106 Z505 106)⟩,⟨Z1362,Z5259,Z1362,Z1362⟩,⟨(R (R (R u39 Z2003 39) u47 47) u55 55),Z6242,(R (R (R u39 Z2003 39) u47 47) u55 55),(R (R (R u39 Z2003 39) u47 47) u55 55)⟩,⟨(R u113 Z2921 113),(R Z7012 u55 55),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z601,Z4346,Z7820,Z601⟩,⟨(R u29 Z1470 29),Z5438,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2236,Z6418,Z2236,Z2236⟩,⟨Z3208,Z7243,Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3563,(R Z7448 u80 80),(R u65 Z68 65)⟩,⟨Z988,Z4676,Z988,Z988⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5693,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2486 u80 80),(R Z6674 u55 55),(R Z2486 u80 80),(R Z2486 u80 80)⟩⟩,⟨⟨Z292,Z3767,Z7541,Z292⟩,⟨Z1200,Z5016,Z1200,Z1200⟩,⟨Z1861,Z6070,Z1861,Z1861⟩,⟨(R (R (R Z2676 u84 84) u120 120) u124 124),Z6840,(R (R (R Z2676 u84 84) u120 120) u124 124),(R (R (R Z2676 u84 84) u120 120) u124 124)⟩⟩,⟨⟨Z541,Z4202,(R Z7740 u64 64),Z541⟩,⟨Z1394,(R Z5315 u84 84),Z1394,Z1394⟩,⟨(R (R Z2077 u103 103) u120 120),(R Z6308 u80 80),(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,⟨Z2999,(R Z7074 u80 80),Z2999,Z2999⟩⟩,⟨⟨(R u14 Z686 14),Z4403,Z7840,(R u14 Z686 14)⟩,⟨(R u93 Z1495 93),Z5475,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u106 Z2269 106),Z6508,(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨Z3319,Z7285,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3616,(R (R Z7467 u64 64) u80 80),(R u65 Z115 65)⟩,⟨(R u29 Z1044 29),Z4931,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u39 Z1782 39),Z5774,(R u39 Z1782 39),(R u39 Z1782 39)⟩,⟨(R u113 Z2516 113),Z6748,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u72 Z380 72),Z3874,(R Z7560 u64 64),(R u72 Z380 72)⟩,⟨Z1307,(R Z5206 u84 84),Z1307,Z1307⟩,⟨Z1927,Z6134,Z1927,Z1927⟩,⟨Z2743,Z6863,Z2743,Z2743⟩⟩,⟨⟨Z561,Z4248,Z7769,Z561⟩,⟨Z1415,(R Z5347 u84 84),Z1415,Z1415⟩,⟨(R u106 Z2178 106),(R Z6342 u80 80),(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R Z3051 u127 127),(R Z7103 u55 55),(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩,⟨⟨(R Z773 u80 80),Z4470,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u93 Z1527 93),Z5526,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2314 109),Z6544,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3357,Z7313,Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3460,(R Z7402 u80 80),(R u65 Z23 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4531,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1590 93),Z5589,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u45 (R u14 Z2339 14) 45),Z6596,(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩⟩,⟨⟨(R u72 Z174 72),Z3675,Z7492,(R u72 Z174 72)⟩,⟨(R u88 Z1132 88),Z4961,(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨Z1828,Z5988,Z1828,Z1828⟩,⟨(R u113 Z2554 113),(R (R Z6789 u55 55) u80 80),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z459,Z4064,(R Z7626 u64 64),Z459⟩,⟨Z1347,Z5237,Z1347,Z1347⟩,⟨Z1969,Z6210,Z1969,Z1969⟩,⟨(R (R Z2836 u103 103) u120 120),(R (R Z6942 u55 55) u80 80),(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨Z581,(R Z4306 u84 84),(R Z7802 u64 64),Z581⟩,⟨Z1440,(R Z5403 u84 84),Z1440,Z1440⟩,⟨(R Z2212 u47 47),Z6390,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R (R Z3179 u61 61) u64 64),(R Z7197 u80 80),(R (R Z3179 u61 61) u64 64),(R (R Z3179 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3508,(R Z7436 u80 80),(R u1 Z40 1)⟩,⟨Z942,Z4583,Z942,Z942⟩,⟨Z1645,Z5645,Z1645,Z1645⟩,⟨(R (R Z2459 u47 47) u64 64),(R Z6640 u55 55),(R (R Z2459 u47 47) u64 64),(R (R Z2459 u47 47) u64 64)⟩⟩,⟨⟨Z244,Z3738,Z7524,Z244⟩,⟨(R u88 Z1175 88),Z4991,(R u88 Z1175 88),(R u88 Z1175 88)⟩,⟨Z1849,Z6020,Z1849,Z1849⟩,⟨(R u113 Z2613 113),Z6811,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z519,Z4102,(R Z7723 u55 55),Z519⟩,⟨Z1374,Z5268,Z1374,Z1374⟩,⟨(R u56 (R u39 Z2033 39) 56),Z6268,(R u56 (R u39 Z2033 39) 56),(R u56 (R u39 Z2033 39) 56)⟩,⟨Z2946,(R Z7023 u55 55),Z2946,Z2946⟩⟩,⟨⟨Z611,Z4351,Z7825,Z611⟩,⟨(R (R u29 (R Z1483 u13 13) 29) u61 61),Z5448,(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R u29 (R Z1483 u13 13) 29) u61 61)⟩,⟨Z2240,Z6426,Z2240,Z2240⟩,⟨(R (R u63 (R (R Z3234 u47 47) u61 61) 63) u64 64),Z7250,(R (R u63 (R (R Z3234 u47 47) u61 61) 63) u64 64),(R (R u63 (R (R Z3234 u47 47) u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨Z87,Z3574,(R Z7453 u80 80),Z87⟩,⟨Z997,Z4701,Z997,Z997⟩,⟨(R Z1736 u42 42),Z5711,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u49 Z2498 49),Z6682,(R u49 Z2498 49),(R u49 Z2498 49)⟩⟩,⟨⟨(R u39 Z315 39),Z3827,(R Z7545 u64 64),(R u39 Z315 39)⟩,⟨(R u88 (R u72 Z1241 72) 88),Z5027,(R u88 (R u72 Z1241 72) 88),(R u88 (R u72 Z1241 72) 88)⟩,⟨Z1865,Z6078,Z1865,Z1865⟩,⟨(R (R (R Z2680 u84 84) u120 120) u124 124),(R Z6844 u55 55),(R (R (R Z2680 u84 84) u120 120) u124 124),(R (R (R Z2680 u84 84) u120 120) u124 124)⟩⟩,⟨⟨Z545,Z4212,(R Z7744 u55 55),Z545⟩,⟨Z1401,(R Z5321 u84 84),Z1401,Z1401⟩,⟨(R u109 (R u106 Z2116 106) 109),(R Z6316 u80 80),(R u109 (R u106 Z2116 106) 109),(R u109 (R u106 Z2116 106) 109)⟩,⟨(R u63 (R u60 Z3006 60) 63),(R (R Z7081 u64 64) u80 80),(R u63 (R u60 Z3006 60) 63),(R u63 (R u60 Z3006 60) 63)⟩⟩,⟨⟨(R u14 (R Z692 u13 13) 14),Z4424,(R (R Z7845 u55 55) u64 64),(R u14 (R Z692 u13 13) 14)⟩,⟨(R u93 Z1499 93),Z5497,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨Z2275,Z6516,Z2275,Z2275⟩,⟨Z3327,(R Z7291 u64 64),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3620,(R Z7472 u80 80),(R u65 Z125 65)⟩,⟨(R u93 Z1070 93),(R Z4938 u84 84),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1800,Z5805,Z1800,Z1800⟩,⟨(R u113 Z2521 113),Z6758,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u88 (R u72 Z389 72) 88),Z3878,Z7581,(R u88 (R u72 Z389 72) 88)⟩,⟨Z1321,Z5211,Z1321,Z1321⟩,⟨Z1939,Z6150,Z1939,Z1939⟩,⟨(R u56 Z2750 56),Z6869,(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨Z565,(R Z4258 u84 84),(R Z7775 u64 64),Z565⟩,⟨Z1419,(R Z5354 u84 84),Z1419,Z1419⟩,⟨(R u106 Z2184 106),Z6350,(R u106 Z2184 106),(R u106 Z2184 106)⟩,⟨(R u60 Z3060 60),(R Z7154 u55 55),(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨(R u14 Z780 14),Z4490,(R u14 Z780 14),(R u14 Z780 14)⟩,⟨(R u93 Z1533 93),Z5533,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 Z2318 109),Z6552,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3375,(R Z7349 u55 55),Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3465,(R Z7409 u80 80),(R u65 Z27 65)⟩,⟨Z906,Z4536,Z906,Z906⟩,⟨Z1606,Z5599,Z1606,Z1606⟩,⟨(R u109 (R u106 Z2360 106) 109),Z6606,(R u109 (R u106 Z2360 106) 109),(R u109 (R u106 Z2360 106) 109)⟩⟩,⟨⟨Z182,Z3684,Z7496,Z182⟩,⟨(R u88 Z1136 88),Z4968,(R u88 Z1136 88),(R u88 Z1136 88)⟩,⟨Z1832,Z5996,Z1832,Z1832⟩,⟨(R u113 Z2558 113),Z6793,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u14 Z476 14),Z4079,Z7707,(R u14 Z476 14)⟩,⟨Z1353,Z5245,Z1353,Z1353⟩,⟨Z1974,(R Z6218 u55 55),Z1974,Z1974⟩,⟨(R u56 Z2852 56),Z6951,(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨Z585,Z4325,(R Z7807 u64 64),Z585⟩,⟨(R Z1460 u84 84),Z5422,(R Z1460 u84 84),(R Z1460 u84 84)⟩,⟨Z2220,(R Z6398 u64 64),Z2220,Z2220⟩,⟨(R Z3183 u61 61),Z7204,(R Z3183 u61 61),(R Z3183 u61 61)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3530,(R (R Z7440 u55 55) u80 80),(R u1 Z44 1)⟩,⟨Z960,Z4600,Z960,Z960⟩,⟨Z1659,Z5658,Z1659,Z1659⟩,⟨Z2469,Z6654,Z2469,Z2469⟩⟩,⟨⟨(R u14 Z264 14),Z3758,Z7532,(R u14 Z264 14)⟩,⟨(R u88 Z1180 88),Z4997,(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨Z1853,(R Z6028 u64 64),Z1853,Z1853⟩,⟨(R u113 Z2617 113),(R Z6817 u64 64),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z528,Z4115,(R (R Z7729 u55 55) u64 64),Z528⟩,⟨Z1382,Z5279,Z1382,Z1382⟩,⟨Z2041,(R Z6278 u55 55),Z2041,Z2041⟩,⟨(R u106 Z2978 106),(R (R Z7033 u55 55) u64 64),(R u106 Z2978 106),(R u106 Z2978 106)⟩⟩,⟨⟨(R Z616 u80 80),Z4364,Z7830,(R Z616 u80 80)⟩,⟨(R u93 Z1487 93),Z5455,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u60 Z2248 60),(R Z6436 u55 55),(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨(R (R (R Z3311 u120 120) u124 124) u127 127),Z7259,(R (R (R Z3311 u120 120) u124 124) u127 127),(R (R (R Z3311 u120 120) u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3589,(R (R Z7457 u55 55) u80 80),(R u1 Z91 1)⟩,⟨Z1004,(R Z4921 u84 84),Z1004,Z1004⟩,⟨(R u106 Z1752 106),Z5720,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u113 Z2508 113),(R Z6696 u55 55),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u39 Z320 39),Z3847,Z7550,(R u39 Z320 39)⟩,⟨(R u29 Z1260 29),(R Z5193 u84 84),(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z1869,(R Z6088 u55 55),Z1869,Z1869⟩,⟨(R u113 Z2714 113),Z6850,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z550,Z4230,(R Z7750 u55 55),Z550⟩,⟨Z1407,(R Z5330 u84 84),Z1407,Z1407⟩,⟨(R u106 Z2166 106),(R Z6326 u80 80),(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R u63 Z3018 63),Z7086,(R u63 Z3018 63),(R u63 Z3018 63)⟩⟩,⟨⟨Z724,Z4436,(R Z7852 u64 64),Z724⟩,⟨(R u29 (R u14 Z1503 14) 29),Z5511,(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨(R u106 Z2283 106),Z6526,(R u106 Z2283 106),(R u106 Z2283 106)⟩,⟨Z3335,(R Z7299 u80 80),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3637,(R Z7477 u80 80),(R u65 Z129 65)⟩,⟨(R u93 Z1083 93),(R Z4942 u84 84),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1815,Z5958,Z1815,Z1815⟩,⟨(R u49 Z2525 49),Z6768,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R (R u72 Z401 72) u80 80),Z3882,Z7586,(R (R u72 Z401 72) u80 80)⟩,⟨Z1328,Z5217,Z1328,Z1328⟩,⟨Z1946,Z6170,Z1946,Z1946⟩,⟨Z2770,Z6876,Z2770,Z2770⟩⟩,⟨⟨Z569,(R Z4272 u84 84),(R Z7781 u64 64),Z569⟩,⟨(R u60 Z1423 60),(R Z5363 u84 84),(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R u106 Z2188 106),Z6362,(R u106 Z2188 106),(R u106 Z2188 106)⟩,⟨(R u60 Z3067 60),(R Z7166 u64 64),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨Z787,Z4496,Z787,Z787⟩,⟨(R u29 Z1555 29),Z5542,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2322 109),(R Z6566 u64 64),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3413,(R Z7366 u55 55),Z3413,Z3413⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3434,Z7386,(R u1 Z5 1)⟩,⟨(R Z802 u8 8),Z4515,(R Z802 u8 8),(R Z802 u8 8)⟩,⟨(R u63 (R u29 Z1566 29) 63),Z5554,(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R u109 Z2328 109),Z6578,(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩,⟨⟨(R Z162 u8 8),Z3645,(R (R Z7483 u55 55) u80 80),(R Z162 u8 8)⟩,⟨(R Z1116 u24 24),Z4952,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1821,(R Z5970 u80 80),Z1821,Z1821⟩,⟨(R u49 Z2531 49),(R Z6780 u80 80),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u1 Z420 1),Z3938,Z7612,(R u1 Z420 1)⟩,⟨Z1336,Z5225,Z1336,Z1336⟩,⟨Z1953,Z6192,Z1953,Z1953⟩,⟨(R Z2782 u120 120),Z6911,(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨Z574,(R Z4278 u84 84),Z7789,Z574⟩,⟨(R u60 Z1428 60),(R Z5373 u84 84),(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨Z2198,Z6374,Z2198,Z2198⟩,⟨(R (R u60 Z3075 60) u64 64),Z7181,(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3495,(R Z7416 u80 80),(R u65 Z32 65)⟩,⟨(R Z930 u84 84),Z4556,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R (R Z1630 u24 24) u64 64),Z5611,(R (R Z1630 u24 24) u64 64),(R (R Z1630 u24 24) u64 64)⟩,⟨(R u109 Z2421 109),Z6620,(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨(R u1 Z201 1),Z3719,Z7515,(R u1 Z201 1)⟩,⟨Z1160,Z4977,Z1160,Z1160⟩,⟨Z1837,Z6006,Z1837,Z1837⟩,⟨(R u49 Z2590 49),Z6799,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z499,Z4086,Z7715,Z499⟩,⟨Z1358,Z5253,Z1358,Z1358⟩,⟨(R (R (R u39 Z1998 39) u47 47) u55 55),(R Z6234 u80 80),(R (R (R u39 Z1998 39) u47 47) u55 55),(R (R (R u39 Z1998 39) u47 47) u55 55)⟩,⟨(R (R u56 (R Z2866 u24 24) 56) u64 64),Z7003,(R (R u56 (R Z2866 u24 24) 56) u64 64),(R (R u56 (R Z2866 u24 24) 56) u64 64)⟩⟩,⟨⟨Z595,Z4333,(R (R Z7814 u55 55) u64 64),Z595⟩,⟨(R (R Z1465 u84 84) u124 124),Z5433,(R (R Z1465 u84 84) u124 124),(R (R Z1465 u84 84) u124 124)⟩,⟨Z2231,Z6412,Z2231,Z2231⟩,⟨Z3205,Z7216,Z3205,Z3205⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3540,(R Z7445 u80 80),(R u65 Z65 65)⟩,⟨(R Z984 u84 84),Z4615,(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5670,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R Z2483 u80 80),Z6668,(R Z2483 u80 80),(R Z2483 u80 80)⟩⟩,⟨⟨(R u72 Z285 72),Z3763,Z7537,(R u72 Z285 72)⟩,⟨Z1186,Z5010,Z1186,Z1186⟩,⟨Z1858,Z6060,Z1858,Z1858⟩,⟨(R u56 Z2647 56),(R Z6835 u55 55),(R u56 Z2647 56),(R u56 Z2647 56)⟩⟩,⟨⟨Z534,Z4194,Z7735,Z534⟩,⟨Z1391,Z5305,Z1391,Z1391⟩,⟨(R u72 Z2069 72),(R Z6298 u80 80),(R u72 Z2069 72),(R u72 Z2069 72)⟩,⟨(R u106 Z2991 106),(R Z7069 u80 80),(R u106 Z2991 106),(R u106 Z2991 106)⟩⟩,⟨⟨(R u14 Z682 14),Z4399,(R Z7836 u64 64),(R u14 Z682 14)⟩,⟨(R u93 Z1492 93),Z5467,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u60 Z2261 60),Z6496,(R u60 Z2261 60),(R u60 Z2261 60)⟩,⟨(R (R Z3316 u120 120) u124 124),Z7272,(R (R Z3316 u120 120) u124 124),(R (R Z3316 u120 120) u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3613,(R Z7463 u80 80),(R u1 Z102 1)⟩,⟨(R Z1014 u24 24),Z4926,(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨Z1761,Z5755,Z1761,Z1761⟩,⟨(R u113 Z2513 113),(R Z6712 u64 64),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u72 Z332 72),Z3866,Z7555,(R u72 Z332 72)⟩,⟨(R u93 Z1292 93),(R Z5198 u84 84),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u109 Z1917 109),Z6118,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u56 Z2736 56),Z6857,(R u56 Z2736 56),(R u56 Z2736 56)⟩⟩,⟨⟨Z558,Z4236,(R Z7758 u64 64),Z558⟩,⟨Z1412,(R Z5341 u84 84),Z1412,Z1412⟩,⟨(R u106 Z2175 106),(R (R Z6336 u55 55) u80 80),(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨(R (R Z3048 u124 124) u127 127),Z7092,(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩,⟨⟨Z767,Z4452,Z767,Z767⟩,⟨(R u29 (R u14 Z1508 14) 29),Z5521,(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨(R u45 Z2306 45),Z6538,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3352,(R (R Z7306 u64 64) u80 80),Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3455,(R (R Z7394 u55 55) u64 64),(R u65 Z20 65)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4520,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 Z1580 93),Z5579,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u45 (R u14 Z2333 14) 45),(R Z6586 u55 55),(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩⟩,⟨⟨(R Z166 u8 8),Z3652,(R (R Z7487 u64 64) u80 80),(R Z166 u8 8)⟩,⟨(R u88 Z1122 88),Z4956,(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨Z1825,Z5978,Z1825,Z1825⟩,⟨(R u113 Z2551 113),(R Z6786 u80 80),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4058 u84 84),(R Z7622 u64 64),(R u65 Z446 65)⟩,⟨Z1344,Z5233,Z1344,Z1344⟩,⟨Z1962,Z6202,Z1962,Z1962⟩,⟨(R Z2786 u120 120),(R Z6938 u80 80),(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨Z578,(R Z4294 u84 84),Z7797,Z578⟩,⟨(R u60 Z1432 60),(R Z5384 u84 84),(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨Z2209,Z6382,Z2209,Z2209⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z7194 u80 80),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3503,(R (R Z7422 u64 64) u80 80),(R u1 Z37 1)⟩,⟨Z934,Z4569,Z934,Z934⟩,⟨Z1639,Z5620,Z1639,Z1639⟩,⟨(R (R Z2456 u47 47) u64 64),Z6632,(R (R Z2456 u47 47) u64 64),(R (R Z2456 u47 47) u64 64)⟩⟩,⟨⟨(R u65 Z227 65),Z3733,(R Z7521 u64 64),(R u65 Z227 65)⟩,⟨(R (R Z1171 u24 24) u55 55),Z4982,(R (R Z1171 u24 24) u55 55),(R (R Z1171 u24 24) u55 55)⟩,⟨Z1846,(R Z6014 u55 55),Z1846,Z1846⟩,⟨(R u113 Z2604 113),Z6807,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R Z506 u78 78),Z4099,Z7720,(R Z506 u78 78)⟩,⟨Z1368,Z5262,Z1368,Z1368⟩,⟨Z2030,Z6244,Z2030,Z2030⟩,⟨(R u113 Z2927 113),(R Z7015 u64 64),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z605,Z4347,Z7821,Z605⟩,⟨(R u29 Z1473 29),Z5441,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2237,Z6420,Z2237,Z2237⟩,⟨Z3209,(R Z7247 u64 64),Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3564,(R (R Z7449 u55 55) u80 80),(R u65 Z69 65)⟩,⟨Z991,Z4686,Z991,Z991⟩,⟨Z1712,Z5696,Z1712,Z1712⟩,⟨(R Z2487 u80 80),(R Z6676 u55 55),(R Z2487 u80 80),(R Z2487 u80 80)⟩⟩,⟨⟨(R Z298 u78 78),Z3773,(R Z7542 u55 55),(R Z298 u78 78)⟩,⟨(R u88 Z1229 88),Z5019,(R u88 Z1229 88),(R u88 Z1229 88)⟩,⟨Z1862,Z6072,Z1862,Z1862⟩,⟨(R (R Z2677 u84 84) u120 120),Z6841,(R (R Z2677 u84 84) u120 120),(R (R Z2677 u84 84) u120 120)⟩⟩,⟨⟨Z542,Z4204,Z7741,Z542⟩,⟨Z1395,(R Z5316 u84 84),Z1395,Z1395⟩,⟨Z2083,(R Z6310 u80 80),Z2083,Z2083⟩,⟨(R u63 (R u60 Z3000 60) 63),(R Z7076 u80 80),(R u63 (R u60 Z3000 60) 63),(R u63 (R u60 Z3000 60) 63)⟩⟩,⟨⟨(R u14 Z687 14),Z4404,(R Z7841 u64 64),(R u14 Z687 14)⟩,⟨(R u93 Z1496 93),Z5476,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u106 Z2270 106),Z6510,(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨Z3320,(R Z7286 u64 64),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3617,(R Z7468 u80 80),(R u65 Z116 65)⟩,⟨(R u29 Z1050 29),Z4932,(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨(R u39 Z1783 39),Z5777,(R u39 Z1783 39),(R u39 Z1783 39)⟩,⟨(R u113 Z2517 113),(R Z6749 u80 80),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u88 (R u72 Z382 72) 88),Z3875,(R Z7562 u55 55),(R u88 (R u72 Z382 72) 88)⟩,⟨Z1309,Z5208,Z1309,Z1309⟩,⟨Z1928,Z6140,Z1928,Z1928⟩,⟨(R u56 Z2747 56),Z6864,(R u56 Z2747 56),(R u56 Z2747 56)⟩⟩,⟨⟨Z562,(R Z4253 u84 84),Z7770,Z562⟩,⟨Z1416,(R Z5350 u84 84),Z1416,Z1416⟩,⟨(R u106 Z2179 106),(R Z6344 u80 80),(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨(R u60 Z3054 60),Z7122,(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨(R Z774 u80 80),Z4471,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u93 Z1528 93),Z5527,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2315 109),Z6546,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3359,Z7314,Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3462,(R Z7403 u80 80),(R u65 Z24 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4532,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1591 93),Z5592,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u109 (R u106 Z2356 106) 109),(R Z6598 u64 64),(R u109 (R u106 Z2356 106) 109),(R u109 (R u106 Z2356 106) 109)⟩⟩,⟨⟨Z176,Z3677,Z7493,Z176⟩,⟨(R u88 Z1133 88),Z4964,(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨Z1829,Z5990,Z1829,Z1829⟩,⟨(R u113 Z2555 113),(R Z6790 u80 80),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u14 Z460 14),Z4065,(R Z7628 u55 55),(R u14 Z460 14)⟩,⟨Z1348,Z5238,Z1348,Z1348⟩,⟨Z1971,Z6212,Z1971,Z1971⟩,⟨(R (R (R Z2837 u103 103) u120 120) u127 127),(R Z6944 u80 80),(R (R (R Z2837 u103 103) u120 120) u127 127),(R (R (R Z2837 u103 103) u120 120) u127 127)⟩⟩,⟨⟨Z582,(R Z4308 u84 84),Z7803,Z582⟩,⟨Z1442,(R Z5410 u84 84),Z1442,Z1442⟩,⟨(R Z2214 u47 47),Z6392,(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨(R (R Z3180 u61 61) u64 64),(R (R Z7198 u55 55) u80 80),(R (R Z3180 u61 61) u64 64),(R (R Z3180 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3512,(R Z7437 u80 80),(R u1 Z41 1)⟩,⟨Z943,Z4584,Z943,Z943⟩,⟨(R u88 Z1647 88),Z5653,(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R (R Z2460 u47 47) u64 64),Z6644,(R (R Z2460 u47 47) u64 64),(R (R Z2460 u47 47) u64 64)⟩⟩,⟨⟨Z247,Z3739,Z7525,Z247⟩,⟨(R u88 Z1177 88),Z4992,(R u88 Z1177 88),(R u88 Z1177 88)⟩,⟨Z1850,Z6022,Z1850,Z1850⟩,⟨(R u113 Z2614 113),Z6812,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z521,Z4103,Z7725,Z521⟩,⟨Z1377,Z5271,Z1377,Z1377⟩,⟨(R u39 Z2035 39),Z6270,(R u39 Z2035 39),(R u39 Z2035 39)⟩,⟨(R u60 Z2947 60),(R Z7026 u64 64),(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩,⟨⟨(R Z612 u80 80),Z4352,(R Z7826 u64 64),(R Z612 u80 80)⟩,⟨(R u93 Z1484 93),Z5449,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2241,Z6428,Z2241,Z2241⟩,⟨(R (R u63 (R (R (R Z3235 u47 47) u55 55) u61 61) 63) u64 64),Z7251,(R (R u63 (R (R (R Z3235 u47 47) u55 55) u61 61) 63) u64 64),(R (R u63 (R (R (R Z3235 u47 47) u55 55) u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨Z88,Z3575,(R Z7454 u80 80),Z88⟩,⟨Z998,Z4702,Z998,Z998⟩,⟨(R u106 Z1749 106),Z5712,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u49 Z2505 49),(R Z6688 u64 64),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R u39 Z316 39),Z3829,Z7546,(R u39 Z316 39)⟩,⟨(R (R u88 (R Z1249 u84 84) 88) u120 120),Z5042,(R (R u88 (R Z1249 u84 84) 88) u120 120),(R (R u88 (R Z1249 u84 84) 88) u120 120)⟩,⟨Z1866,Z6080,Z1866,Z1866⟩,⟨Z2681,(R Z6847 u64 64),Z2681,Z2681⟩⟩,⟨⟨Z546,Z4215,(R Z7747 u64 64),Z546⟩,⟨Z1403,(R Z5322 u84 84),Z1403,Z1403⟩,⟨(R u109 Z2122 109),(R Z6318 u80 80),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u60 Z3007 60),Z7082,(R u60 Z3007 60),(R u60 Z3007 60)⟩⟩,⟨⟨(R u14 (R Z694 u13 13) 14),Z4426,Z7846,(R u14 (R Z694 u13 13) 14)⟩,⟨Z1500,Z5501,Z1500,Z1500⟩,⟨Z2277,(R Z6518 u55 55),Z2277,Z2277⟩,⟨Z3328,(R Z7292 u64 64),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3632,(R (R Z7473 u64 64) u80 80),(R u65 Z126 65)⟩,⟨(R u93 Z1076 93),(R Z4939 u84 84),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R Z1812 u103 103),Z5809,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨Z2522,Z6759,Z2522,Z2522⟩⟩,⟨⟨(R u88 (R u72 Z391 72) 88),Z3879,Z7582,(R u88 (R u72 Z391 72) 88)⟩,⟨Z1322,Z5212,Z1322,Z1322⟩,⟨Z1940,(R Z6154 u55 55),Z1940,Z1940⟩,⟨Z2754,(R Z6870 u55 55),Z2754,Z2754⟩⟩,⟨⟨Z566,(R Z4260 u84 84),Z7776,Z566⟩,⟨(R u60 Z1420 60),(R Z5357 u84 84),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u106 Z2185 106),Z6352,(R u106 Z2185 106),(R u106 Z2185 106)⟩,⟨(R u60 Z3061 60),(R Z7159 u55 55),(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨(R u14 Z781 14),Z4491,(R u14 Z781 14),(R u14 Z781 14)⟩,⟨(R u93 Z1535 93),Z5536,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 Z2319 109),(R Z6556 u55 55),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3382,(R Z7352 u64 64),Z3382,Z3382⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3467,(R (R Z7410 u64 64) u80 80),(R u65 Z28 65)⟩,⟨Z907,Z4546,Z907,Z907⟩,⟨Z1612,Z5602,Z1612,Z1612⟩,⟨(R u109 (R u106 Z2361 106) 109),Z6608,(R u109 (R u106 Z2361 106) 109),(R u109 (R u106 Z2361 106) 109)⟩⟩,⟨⟨(R u72 Z185 72),Z3686,(R Z7497 u55 55),(R u72 Z185 72)⟩,⟨(R u88 Z1137 88),Z4969,(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨Z1833,Z5998,Z1833,Z1833⟩,⟨Z2575,Z6795,Z2575,Z2575⟩⟩,⟨⟨(R Z483 u42 42),Z4080,(R Z7708 u55 55),(R Z483 u42 42)⟩,⟨Z1354,Z5247,Z1354,Z1354⟩,⟨Z1975,(R Z6220 u55 55),Z1975,Z1975⟩,⟨(R (R u56 (R Z2861 u55 55) 56) u64 64),Z6953,(R (R u56 (R Z2861 u55 55) 56) u64 64),(R (R u56 (R Z2861 u55 55) 56) u64 64)⟩⟩,⟨⟨Z588,Z4326,Z7809,Z588⟩,⟨(R (R Z1461 u84 84) u124 124),Z5425,(R (R Z1461 u84 84) u124 124),(R (R Z1461 u84 84) u124 124)⟩,⟨Z2221,(R Z6400 u64 64),Z2221,Z2221⟩,⟨Z3195,Z7206,Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3531,(R Z7441 u80 80),(R u1 Z45 1)⟩,⟨Z962,Z4602,Z962,Z962⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5661,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2472,Z6656,Z2472,Z2472⟩⟩,⟨⟨(R u14 Z267 14),Z3759,Z7533,(R u14 Z267 14)⟩,⟨(R u88 Z1181 88),Z5002,(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨Z1854,Z6036,Z1854,Z1854⟩,⟨Z2626,Z6831,Z2626,Z2626⟩⟩,⟨⟨Z529,Z4116,Z7730,Z529⟩,⟨Z1383,Z5280,Z1383,Z1383⟩,⟨(R u56 Z2042 56),(R Z6280 u55 55),(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨Z2979,Z7039,Z2979,Z2979⟩⟩,⟨⟨(R Z617 u80 80),Z4378,(R Z7831 u64 64),(R Z617 u80 80)⟩,⟨(R u93 Z1488 93),Z5458,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨Z2249,Z6438,Z2249,Z2249⟩,⟨(R (R (R Z3312 u120 120) u124 124) u127 127),(R Z7261 u55 55),(R (R (R Z3312 u120 120) u124 124) u127 127),(R (R (R Z3312 u120 120) u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3591,(R Z7459 u80 80),(R u1 Z92 1)⟩,⟨Z1005,Z4922,Z1005,Z1005⟩,⟨(R u106 Z1753 106),Z5723,(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u113 Z2509 113),(R (R Z6700 u55 55) u64 64),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R Z321 u8 8),Z3854,(R Z7551 u64 64),(R Z321 u8 8)⟩,⟨(R u29 Z1261 29),(R Z5194 u84 84),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z1870,Z6092,Z1870,Z1870⟩,⟨(R u113 Z2720 113),(R Z6852 u55 55),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z551,Z4231,Z7752,Z551⟩,⟨Z1408,(R Z5334 u84 84),Z1408,Z1408⟩,⟨(R u106 Z2170 106),(R Z6328 u80 80),(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨Z3041,Z7087,Z3041,Z3041⟩⟩,⟨⟨Z729,Z4445,Z729,Z729⟩,⟨(R u29 Z1504 29),Z5512,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨Z2286,Z6528,Z2286,Z2286⟩,⟨Z3337,(R Z7300 u80 80),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3639,(R (R Z7478 u64 64) u80 80),(R u65 Z130 65)⟩,⟨Z1091,(R Z4943 u84 84),Z1091,Z1091⟩,⟨(R Z1817 u103 103),Z5962,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u49 Z2526 49),Z6772,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z406,Z3883,(R Z7587 u64 64),Z406⟩,⟨Z1329,Z5220,Z1329,Z1329⟩,⟨Z1947,(R Z6174 u80 80),Z1947,Z1947⟩,⟨Z2777,(R Z6877 u64 64),Z2777,Z2777⟩⟩,⟨⟨Z570,(R Z4274 u84 84),Z7782,Z570⟩,⟨Z1424,(R Z5364 u84 84),Z1424,Z1424⟩,⟨Z2189,Z6366,Z2189,Z2189⟩,⟨(R u60 Z3068 60),(R Z7168 u55 55),(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩,⟨⟨(R u14 Z789 14),Z4506,(R u14 Z789 14),(R u14 Z789 14)⟩,⟨(R u29 Z1556 29),Z5545,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u109 Z2323 109),(R Z6568 u64 64),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3417,(R Z7373 u55 55),Z3417,Z3417⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3451,(R Z7387 u64 64),(R u1 Z12 1)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4516,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1567 29),Z5557,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨Z2329,Z6580,Z2329,Z2329⟩⟩,⟨⟨(R Z163 u8 8),Z3647,(R (R Z7484 u55 55) u80 80),(R Z163 u8 8)⟩,⟨(R Z1117 u24 24),Z4953,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1822,(R Z5972 u80 80),Z1822,Z1822⟩,⟨(R u49 Z2532 49),(R Z6782 u80 80),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u1 Z421 1),Z4054,Z7616,(R u1 Z421 1)⟩,⟨Z1337,Z5226,Z1337,Z1337⟩,⟨Z1956,Z6194,Z1956,Z1956⟩,⟨(R Z2783 u120 120),(R Z6935 u80 80),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨Z575,(R Z4280 u84 84),(R Z7792 u55 55),Z575⟩,⟨(R u60 Z1429 60),(R Z5376 u84 84),(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨Z2199,Z6376,Z2199,Z2199⟩,⟨(R (R u60 Z3077 60) u64 64),(R Z7187 u64 64),(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3496,(R Z7417 u80 80),(R u65 Z34 65)⟩,⟨(R Z931 u84 84),Z4565,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R (R Z1631 u24 24) u64 64),Z5612,(R (R Z1631 u24 24) u64 64),(R (R Z1631 u24 24) u64 64)⟩,⟨Z2435,Z6624,Z2435,Z2435⟩⟩,⟨⟨(R u1 Z206 1),Z3721,Z7516,(R u1 Z206 1)⟩,⟨Z1165,Z4979,Z1165,Z1165⟩,⟨Z1838,Z6008,Z1838,Z1838⟩,⟨(R u49 Z2591 49),Z6800,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u106 Z500 106),Z4087,Z7716,(R u106 Z500 106)⟩,⟨Z1359,Z5256,Z1359,Z1359⟩,⟨(R (R u39 Z1999 39) u47 47),(R Z6236 u80 80),(R (R u39 Z1999 39) u47 47),(R (R u39 Z1999 39) u47 47)⟩,⟨(R u49 Z2895 49),Z7009,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z599,Z4334,Z7818,Z599⟩,⟨(R u29 Z1468 29),Z5434,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2233,Z6414,Z2233,Z2233⟩,⟨Z3206,Z7241,Z3206,Z3206⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3542,(R Z7446 u80 80),(R u65 Z66 65)⟩,⟨(R Z985 u84 84),Z4616,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5674,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R Z2484 u80 80),(R Z6670 u64 64),(R Z2484 u80 80),(R Z2484 u80 80)⟩⟩,⟨⟨(R u72 Z286 72),Z3764,Z7539,(R u72 Z286 72)⟩,⟨Z1191,Z5012,Z1191,Z1191⟩,⟨Z1859,Z6062,Z1859,Z1859⟩,⟨(R u60 Z2648 60),(R Z6838 u64 64),(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨Z536,Z4198,(R Z7737 u55 55),Z536⟩,⟨Z1392,(R Z5313 u84 84),Z1392,Z1392⟩,⟨(R u72 Z2071 72),(R Z6300 u80 80),(R u72 Z2071 72),(R u72 Z2071 72)⟩,⟨(R u106 Z2992 106),(R Z7071 u80 80),(R u106 Z2992 106),(R u106 Z2992 106)⟩⟩,⟨⟨(R u14 Z684 14),Z4400,(R Z7838 u55 55),(R u14 Z684 14)⟩,⟨(R u93 Z1493 93),Z5468,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u60 Z2262 60),Z6500,(R u60 Z2262 60),(R u60 Z2262 60)⟩,⟨Z3317,(R Z7279 u55 55),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3614,(R (R Z7464 u55 55) u80 80),(R u1 Z103 1)⟩,⟨(R Z1015 u24 24),Z4927,(R Z1015 u24 24),(R Z1015 u24 24)⟩,⟨Z1765,Z5756,Z1765,Z1765⟩,⟨(R u113 Z2514 113),Z6725,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u72 Z334 72),Z3868,(R Z7556 u64 64),(R u72 Z334 72)⟩,⟨(R u93 Z1293 93),(R Z5199 u84 84),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R Z1920 u103 103),Z6130,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u56 Z2737 56),(R Z6859 u55 55),(R u56 Z2737 56),(R u56 Z2737 56)⟩⟩,⟨⟨Z559,Z4246,Z7761,Z559⟩,⟨Z1413,(R Z5342 u84 84),Z1413,Z1413⟩,⟨(R u106 Z2176 106),(R Z6338 u80 80),(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R Z3049 u124 124),Z7093,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨(R Z771 u80 80),Z4464,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u29 Z1509 29),Z5522,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R (R (R u45 (R Z2312 u13 13) 45) u47 47) u61 61),Z6540,(R (R (R u45 (R Z2312 u13 13) 45) u47 47) u61 61),(R (R (R u45 (R Z2312 u13 13) 45) u47 47) u61 61)⟩,⟨Z3353,Z7311,Z3353,Z3353⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3456,(R Z7398 u80 80),(R u65 Z21 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4529,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1581 93),Z5587,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u45 Z2337 45),(R Z6588 u55 55),(R u45 Z2337 45),(R u45 Z2337 45)⟩⟩,⟨⟨(R Z167 u8 8),Z3671,(R (R Z7488 u64 64) u80 80),(R Z167 u8 8)⟩,⟨(R u88 Z1124 88),Z4957,(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨Z1826,Z5980,Z1826,Z1826⟩,⟨(R u113 Z2552 113),(R Z6787 u80 80),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4060 u84 84),(R Z7623 u55 55),(R u65 Z447 65)⟩,⟨Z1345,Z5235,Z1345,Z1345⟩,⟨Z1963,Z6204,Z1963,Z1963⟩,⟨(R (R (R Z2834 u103 103) u120 120) u127 127),(R Z6940 u80 80),(R (R (R Z2834 u103 103) u120 120) u127 127),(R (R (R Z2834 u103 103) u120 120) u127 127)⟩⟩,⟨⟨Z579,(R Z4295 u84 84),Z7798,Z579⟩,⟨(R u60 Z1433 60),(R Z5385 u84 84),(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨(R Z2210 u47 47),Z6384,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7195 u80 80),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3505,(R Z7434 u80 80),(R u1 Z38 1)⟩,⟨Z936,Z4571,Z936,Z936⟩,⟨(R u88 Z1641 88),Z5638,(R u88 Z1641 88),(R u88 Z1641 88)⟩,⟨(R Z2457 u47 47),Z6634,(R Z2457 u47 47),(R Z2457 u47 47)⟩⟩,⟨⟨(R u65 Z232 65),Z3735,Z7522,(R u65 Z232 65)⟩,⟨(R (R Z1172 u24 24) u55 55),Z4985,(R (R Z1172 u24 24) u55 55),(R (R Z1172 u24 24) u55 55)⟩,⟨Z1847,(R Z6016 u55 55),Z1847,Z1847⟩,⟨(R u113 Z2605 113),Z6809,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z512,Z4100,Z7721,Z512⟩,⟨Z1369,Z5263,Z1369,Z1369⟩,⟨(R u39 Z2031 39),Z6252,(R u39 Z2031 39),(R u39 Z2031 39)⟩,⟨(R u113 Z2933 113),Z7016,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z606,Z4348,(R Z7822 u64 64),Z606⟩,⟨(R u29 Z1474 29),Z5443,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2238,Z6422,Z2238,Z2238⟩,⟨(R (R u63 (R (R (R Z3232 u47 47) u55 55) u61 61) 63) u64 64),Z7248,(R (R u63 (R (R (R Z3232 u47 47) u55 55) u61 61) 63) u64 64),(R (R u63 (R (R (R Z3232 u47 47) u55 55) u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3566,(R Z7451 u80 80),(R u65 Z70 65)⟩,⟨Z992,Z4687,Z992,Z992⟩,⟨(R Z1734 u42 42),Z5700,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u49 Z2490 49),Z6678,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z300,Z3823,Z7543,Z300⟩,⟨(R u88 (R u72 Z1230 72) 88),Z5023,(R u88 (R u72 Z1230 72) 88),(R u88 (R u72 Z1230 72) 88)⟩,⟨Z1863,Z6074,Z1863,Z1863⟩,⟨(R (R Z2678 u84 84) u124 124),Z6842,(R (R Z2678 u84 84) u124 124),(R (R Z2678 u84 84) u124 124)⟩⟩,⟨⟨Z543,Z4210,Z7742,Z543⟩,⟨Z1396,(R Z5317 u84 84),Z1396,Z1396⟩,⟨(R u109 (R u106 Z2110 106) 109),(R Z6312 u80 80),(R u109 (R u106 Z2110 106) 109),(R u109 (R u106 Z2110 106) 109)⟩,⟨(R u60 Z3003 60),(R (R Z7078 u55 55) u80 80),(R u60 Z3003 60),(R u60 Z3003 60)⟩⟩,⟨⟨(R u14 Z688 14),Z4414,(R Z7842 u64 64),(R u14 Z688 14)⟩,⟨(R u93 Z1497 93),Z5479,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u106 Z2272 106),Z6512,(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨Z3323,(R Z7288 u55 55),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3618,(R (R Z7470 u55 55) u80 80),(R u65 Z117 65)⟩,⟨(R u29 Z1056 29),Z4935,(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z1789,Z5781,Z1789,Z1789⟩,⟨(R u113 Z2518 113),Z6753,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u88 (R u72 Z385 72) 88),Z3876,(R (R Z7563 u55 55) u64 64),(R u88 (R u72 Z385 72) 88)⟩,⟨Z1315,Z5209,Z1315,Z1315⟩,⟨Z1936,Z6146,Z1936,Z1936⟩,⟨(R u56 Z2748 56),(R Z6865 u55 55),(R u56 Z2748 56),(R u56 Z2748 56)⟩⟩,⟨⟨Z563,(R Z4254 u84 84),Z7771,Z563⟩,⟨(R u60 Z1417 60),(R Z5352 u84 84),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u106 Z2182 106),(R (R Z6346 u64 64) u80 80),(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u60 Z3055 60),(R Z7133 u55 55),(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨Z776,Z4475,Z776,Z776⟩,⟨(R u93 Z1530 93),Z5530,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u109 Z2316 109),Z6548,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3372,Z7325,Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3463,(R Z7405 u80 80),(R u65 Z25 65)⟩,⟨Z883,Z4534,Z883,Z883⟩,⟨(R u93 Z1593 93),Z5593,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u109 Z2357 109),(R Z6600 u64 64),(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨(R u72 Z178 72),Z3680,Z7494,(R u72 Z178 72)⟩,⟨(R u88 Z1134 88),Z4966,(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨Z1830,Z5992,Z1830,Z1830⟩,⟨(R u113 Z2556 113),(R Z6791 u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u14 Z465 14),Z4075,(R (R Z7629 u55 55) u64 64),(R u14 Z465 14)⟩,⟨Z1349,Z5241,Z1349,Z1349⟩,⟨Z1972,Z6214,Z1972,Z1972⟩,⟨(R (R (R Z2838 u103 103) u120 120) u127 127),(R (R Z6945 u64 64) u80 80),(R (R (R Z2838 u103 103) u120 120) u127 127),(R (R (R Z2838 u103 103) u120 120) u127 127)⟩⟩,⟨⟨Z583,Z4320,(R Z7804 u55 55),Z583⟩,⟨Z1445,Z5420,Z1445,Z1445⟩,⟨(R Z2215 u47 47),Z6394,(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R (R Z3181 u61 61) u64 64),(R Z7200 u80 80),(R (R Z3181 u61 61) u64 64),(R (R Z3181 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3527,(R Z7438 u80 80),(R u1 Z42 1)⟩,⟨Z957,Z4598,Z957,Z957⟩,⟨(R u88 Z1650 88),Z5654,(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨Z2466,Z6648,Z2466,Z2466⟩⟩,⟨⟨(R u14 Z255 14),Z3741,Z7529,(R u14 Z255 14)⟩,⟨(R u88 Z1178 88),Z4993,(R u88 Z1178 88),(R u88 Z1178 88)⟩,⟨Z1851,Z6024,Z1851,Z1851⟩,⟨(R u113 Z2615 113),Z6813,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z522,Z4104,(R Z7726 u64 64),Z522⟩,⟨Z1380,Z5272,Z1380,Z1380⟩,⟨(R u56 (R u39 Z2036 39) 56),Z6272,(R u56 (R u39 Z2036 39) 56),(R u56 (R u39 Z2036 39) 56)⟩,⟨(R u60 Z2959 60),Z7029,(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨(R Z613 u80 80),Z4362,(R Z7828 u55 55),(R Z613 u80 80)⟩,⟨(R u93 Z1485 93),Z5452,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2242,Z6430,Z2242,Z2242⟩,⟨(R u63 (R (R (R Z3237 u47 47) u55 55) u61 61) 63),(R Z7253 u55 55),(R u63 (R (R (R Z3237 u47 47) u55 55) u61 61) 63),(R u63 (R (R (R Z3237 u47 47) u55 55) u61 61) 63)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3578,(R Z7455 u80 80),(R u1 Z89 1)⟩,⟨Z999,Z4703,Z999,Z999⟩,⟨Z1750,Z5715,Z1750,Z1750⟩,⟨(R u113 Z2506 113),(R Z6692 u55 55),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u39 Z318 39),Z3830,(R Z7548 u55 55),(R u39 Z318 39)⟩,⟨Z1254,Z5045,Z1254,Z1254⟩,⟨Z1867,Z6082,Z1867,Z1867⟩,⟨(R u113 Z2708 113),Z6848,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z547,Z4216,Z7748,Z547⟩,⟨Z1404,(R Z5325 u84 84),Z1404,Z1404⟩,⟨(R u106 Z2164 106),(R Z6320 u80 80),(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u60 Z3009 60),Z7084,(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨(R u14 (R Z695 u13 13) 14),Z4431,(R Z7848 u64 64),(R u14 (R Z695 u13 13) 14)⟩,⟨(R u29 Z1501 29),Z5509,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u106 Z2279 106),(R Z6520 u55 55),(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨Z3331,(R Z7296 u80 80),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3633,(R (R Z7475 u55 55) u80 80),(R u65 Z127 65)⟩,⟨(R u93 Z1077 93),(R Z4940 u84 84),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R Z1813 u103 103),Z5855,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u49 Z2523 49),(R Z6763 u64 64),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u88 (R u72 Z395 72) 88),Z3880,Z7583,(R u88 (R u72 Z395 72) 88)⟩,⟨Z1323,Z5213,Z1323,Z1323⟩,⟨Z1943,(R Z6156 u55 55),Z1943,Z1943⟩,⟨Z2768,(R Z6873 u64 64),Z2768,Z2768⟩⟩,⟨⟨Z567,(R Z4266 u84 84),(R Z7778 u55 55),Z567⟩,⟨Z1421,(R Z5358 u84 84),Z1421,Z1421⟩,⟨(R u106 Z2186 106),Z6358,(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨(R u60 Z3062 60),(R Z7162 u64 64),(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨Z783,Z4492,Z783,Z783⟩,⟨Z1553,Z5537,Z1553,Z1553⟩,⟨(R u109 Z2320 109),Z6560,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3385,(R Z7358 u55 55),Z3385,Z3385⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3471,(R Z7412 u80 80),(R u65 Z29 65)⟩,⟨Z908,Z4547,Z908,Z908⟩,⟨(R Z1627 u24 24),Z5603,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u109 Z2363 109),Z6610,(R u109 Z2363 109),(R u109 Z2363 109)⟩⟩,⟨⟨(R Z191 u84 84),Z3688,(R Z7500 u64 64),(R Z191 u84 84)⟩,⟨Z1140,Z4970,Z1140,Z1140⟩,⟨Z1834,Z6000,Z1834,Z1834⟩,⟨(R u49 Z2578 49),Z6796,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z488,Z4081,Z7710,Z488⟩,⟨Z1355,Z5248,Z1355,Z1355⟩,⟨Z1976,Z6224,Z1976,Z1976⟩,⟨(R (R u56 (R (R Z2862 u24 24) u55 55) 56) u64 64),Z6986,(R (R u56 (R (R Z2862 u24 24) u55 55) 56) u64 64),(R (R u56 (R (R Z2862 u24 24) u55 55) 56) u64 64)⟩⟩,⟨⟨Z589,Z4327,Z7810,Z589⟩,⟨(R Z1462 u124 124),Z5426,(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨Z2223,Z6406,Z2223,Z2223⟩,⟨Z3196,Z7207,Z3196,Z3196⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3533,(R Z7442 u80 80),(R u65 Z62 65)⟩,⟨Z979,Z4603,Z979,Z979⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5663,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2473,(R Z6658 u55 55),Z2473,Z2473⟩⟩,⟨⟨(R Z270 u8 8),Z3760,Z7534,(R Z270 u8 8)⟩,⟨(R u88 Z1182 88),Z5003,(R u88 Z1182 88),(R u88 Z1182 88)⟩,⟨Z1855,(R Z6042 u80 80),Z1855,Z1855⟩,⟨Z2628,Z6832,Z2628,Z2628⟩⟩,⟨⟨Z530,(R Z4190 u84 84),(R Z7732 u64 64),Z530⟩,⟨Z1388,Z5283,Z1388,Z1388⟩,⟨(R u56 Z2044 56),(R Z6290 u64 64),(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u106 Z2982 106),Z7054,(R u106 Z2982 106),(R u106 Z2982 106)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4379,(R Z7832 u64 64),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1489 93),Z5459,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u60 Z2250 60),Z6442,(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨(R (R Z3313 u124 124) u127 127),Z7266,(R (R Z3313 u124 124) u127 127),(R (R Z3313 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3594,(R (R Z7460 u64 64) u80 80),(R u1 Z99 1)⟩,⟨Z1009,Z4923,Z1009,Z1009⟩,⟨(R u106 Z1755 106),Z5738,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u113 Z2510 113),Z6704,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u72 Z328 72),Z3858,Z7552,(R u72 Z328 72)⟩,⟨(R u93 Z1281 93),(R Z5195 u84 84),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u45 (R u39 Z1873 39) 45),(R Z6100 u64 64),(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨(R u113 Z2726 113),Z6854,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z555,Z4232,Z7754,Z555⟩,⟨Z1409,(R Z5335 u84 84),Z1409,Z1409⟩,⟨(R u106 Z2171 106),(R Z6330 u80 80),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨Z3045,Z7088,Z3045,Z3045⟩⟩,⟨⟨(R (R Z747 u13 13) u47 47),Z4446,(R (R Z747 u13 13) u47 47),(R (R Z747 u13 13) u47 47)⟩,⟨(R u29 Z1505 29),Z5515,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R Z2293 u124 124),(R Z6532 u64 64),(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨Z3339,(R Z7301 u80 80),Z3339,Z3339⟩⟩⟩,⟨⟨⟨Z139,Z3641,(R (R Z7479 u55 55) u80 80),Z139⟩,⟨Z1095,(R Z4946 u84 84),Z1095,Z1095⟩,⟨Z1818,Z5964,Z1818,Z1818⟩,⟨(R u49 Z2528 49),(R Z6775 u55 55),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u1 Z408 1),Z3884,(R Z7601 u55 55),(R u1 Z408 1)⟩,⟨Z1330,Z5222,Z1330,Z1330⟩,⟨Z1948,(R Z6176 u80 80),Z1948,Z1948⟩,⟨Z2778,(R Z6879 u55 55),Z2778,Z2778⟩⟩,⟨⟨Z571,(R Z4275 u84 84),(R Z7783 u55 55),Z571⟩,⟨Z1425,(R Z5367 u84 84),Z1425,Z1425⟩,⟨Z2191,Z6368,Z2191,Z2191⟩,⟨(R u60 Z3072 60),(R (R Z7169 u55 55) u64 64),(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩,⟨⟨(R u14 Z790 14),Z4508,(R u14 Z790 14),(R u14 Z790 14)⟩,⟨(R u63 (R u29 Z1557 29) 63),Z5546,(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R u109 Z2324 109),Z6572,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3422,Z7377,Z3422,Z3422⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3452,Z7390,(R u1 Z18 1)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4518,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u63 (R u29 Z1568 29) 63),Z5572,(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u45 Z2331 45),Z6582,(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨(R Z164 u8 8),Z3649,(R (R (R Z7485 u55 55) u64 64) u80 80),(R Z164 u8 8)⟩,⟨(R Z1119 u24 24),Z4954,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1823,Z5974,Z1823,Z1823⟩,⟨(R u113 Z2549 113),(R Z6783 u80 80),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u65 Z434 65),Z4055,Z7618,(R u65 Z434 65)⟩,⟨Z1341,Z5229,Z1341,Z1341⟩,⟨Z1957,Z6198,Z1957,Z1957⟩,⟨(R Z2784 u120 120),(R Z6936 u80 80),(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨Z576,(R Z4290 u84 84),(R (R Z7793 u55 55) u64 64),Z576⟩,⟨Z1430,(R Z5377 u84 84),Z1430,Z1430⟩,⟨Z2203,Z6378,Z2203,Z2203⟩,⟨(R (R u60 Z3078 60) u64 64),(R Z7191 u80 80),(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩⟩,⟨⟨⟨Z35,Z3498,(R (R Z7419 u55 55) u80 80),Z35⟩,⟨(R Z932 u84 84),Z4567,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R (R Z1632 u24 24) u64 64),Z5615,(R (R Z1632 u24 24) u64 64),(R (R Z1632 u24 24) u64 64)⟩,⟨Z2446,(R Z6628 u64 64),Z2446,Z2446⟩⟩,⟨⟨(R u65 Z221 65),Z3722,Z7517,(R u65 Z221 65)⟩,⟨(R Z1169 u24 24),Z4980,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z1842,Z6010,Z1842,Z1842⟩,⟨(R u113 Z2602 113),Z6801,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u106 Z501 106),Z4088,(R Z7717 u64 64),(R u106 Z501 106)⟩,⟨Z1360,Z5258,Z1360,Z1360⟩,⟨(R (R (R u39 Z2001 39) u47 47) u55 55),Z6238,(R (R (R u39 Z2001 39) u47 47) u55 55),(R (R (R u39 Z2001 39) u47 47) u55 55)⟩,⟨(R u49 Z2901 49),Z7010,(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩,⟨⟨Z600,Z4336,(R Z7819 u55 55),Z600⟩,⟨(R u29 Z1469 29),Z5437,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨Z2235,Z6416,Z2235,Z2235⟩,⟨Z3207,Z7242,Z3207,Z3207⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3543,(R Z7447 u80 80),(R u65 Z67 65)⟩,⟨(R Z986 u84 84),Z4675,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5675,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R Z2485 u80 80),(R Z6672 u64 64),(R Z2485 u80 80),(R Z2485 u80 80)⟩⟩,⟨⟨(R u72 Z289 72),Z3765,Z7540,(R u72 Z289 72)⟩,⟨Z1193,Z5015,Z1193,Z1193⟩,⟨Z1860,Z6064,Z1860,Z1860⟩,⟨(R (R Z2675 u120 120) u124 124),Z6839,(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨Z539,Z4199,Z7739,Z539⟩,⟨Z1393,(R Z5314 u84 84),Z1393,Z1393⟩,⟨(R u72 Z2074 72),(R Z6306 u80 80),(R u72 Z2074 72),(R u72 Z2074 72)⟩,⟨(R Z2994 u124 124),(R Z7073 u80 80),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R u14 Z685 14),Z4402,(R (R Z7839 u55 55) u64 64),(R u14 Z685 14)⟩,⟨(R u93 Z1494 93),Z5471,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R Z2264 u42 42),Z6504,(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨Z3318,(R Z7282 u64 64),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3615,(R Z7466 u80 80),(R u1 Z104 1)⟩,⟨Z1042,Z4928,Z1042,Z1042⟩,⟨(R u39 Z1770 39),Z5759,(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u113 Z2515 113),(R Z6730 u64 64),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R Z352 u103 103),Z3873,Z7559,(R Z352 u103 103)⟩,⟨Z1304,(R Z5203 u84 84),Z1304,Z1304⟩,⟨Z1924,Z6132,Z1924,Z1924⟩,⟨(R u56 Z2738 56),(R Z6862 u64 64),(R u56 Z2738 56),(R u56 Z2738 56)⟩⟩,⟨⟨Z560,Z4247,(R (R Z7765 u55 55) u64 64),Z560⟩,⟨Z1414,(R Z5343 u84 84),Z1414,Z1414⟩,⟨(R u106 Z2177 106),(R Z6340 u80 80),(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R (R Z3050 u124 124) u127 127),(R Z7094 u64 64),(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩,⟨⟨(R Z772 u80 80),Z4469,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u29 (R u14 Z1510 14) 29),Z5523,(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,⟨(R u109 Z2313 109),Z6542,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3355,Z7312,Z3355,Z3355⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3458,(R Z7400 u80 80),(R u65 Z22 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4530,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1582 93),Z5588,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u45 (R u14 Z2338 14) 45),Z6592,(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩⟩,⟨⟨(R u72 Z172 72),Z3672,Z7490,(R u72 Z172 72)⟩,⟨(R u88 Z1125 88),Z4960,(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨Z1827,Z5986,Z1827,Z1827⟩,⟨(R u113 Z2553 113),(R Z6788 u80 80),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z455,Z4063,Z7625,Z455⟩,⟨Z1346,Z5236,Z1346,Z1346⟩,⟨Z1967,Z6208,Z1967,Z1967⟩,⟨(R (R Z2835 u120 120) u127 127),(R Z6941 u80 80),(R (R Z2835 u120 120) u127 127),(R (R Z2835 u120 120) u127 127)⟩⟩,⟨⟨Z580,(R Z4296 u84 84),(R Z7799 u55 55),Z580⟩,⟨Z1434,(R Z5388 u84 84),Z1434,Z1434⟩,⟨(R Z2211 u47 47),(R Z6386 u55 55),(R Z2211 u47 47),(R Z2211 u47 47)⟩,⟨Z3158,(R Z7196 u80 80),Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3506,(R Z7435 u80 80),(R u1 Z39 1)⟩,⟨Z941,Z4572,Z941,Z941⟩,⟨(R u88 Z1643 88),Z5641,(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨(R (R Z2458 u47 47) u64 64),Z6636,(R (R Z2458 u47 47) u64 64),(R (R Z2458 u47 47) u64 64)⟩⟩,⟨⟨(R u65 Z233 65),Z3737,Z7523,(R u65 Z233 65)⟩,⟨(R (R Z1173 u24 24) u55 55),Z4986,(R (R Z1173 u24 24) u55 55),(R (R Z1173 u24 24) u55 55)⟩,⟨Z1848,Z6018,Z1848,Z1848⟩,⟨(R u113 Z2612 113),Z6810,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z518,Z4101,(R Z7722 u64 64),Z518⟩,⟨Z1370,Z5266,Z1370,Z1370⟩,⟨(R u39 Z2032 39),Z6264,(R u39 Z2032 39),(R u39 Z2032 39)⟩,⟨Z2942,Z7022,Z2942,Z2942⟩⟩,⟨⟨Z607,Z4350,(R Z7823 u55 55),Z607⟩,⟨(R u29 Z1477 29),Z5445,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2239,Z6424,Z2239,Z2239⟩,⟨(R (R u63 (R (R Z3233 u55 55) u61 61) 63) u64 64),Z7249,(R (R u63 (R (R Z3233 u55 55) u61 61) 63) u64 64),(R (R u63 (R (R Z3233 u55 55) u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3572,(R (R Z7452 u64 64) u80 80),(R u65 Z71 65)⟩,⟨Z993,Z4688,Z993,Z993⟩,⟨Z1735,Z5708,Z1735,Z1735⟩,⟨(R u49 Z2497 49),Z6680,(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨Z314,Z3826,Z7544,Z314⟩,⟨(R u88 (R u72 Z1235 72) 88),Z5024,(R u88 (R u72 Z1235 72) 88),(R u88 (R u72 Z1235 72) 88)⟩,⟨Z1864,Z6076,Z1864,Z1864⟩,⟨(R (R (R Z2679 u84 84) u120 120) u124 124),Z6843,(R (R (R Z2679 u84 84) u120 120) u124 124),(R (R (R Z2679 u84 84) u120 120) u124 124)⟩⟩,⟨⟨Z544,Z4211,Z7743,Z544⟩,⟨Z1400,(R Z5318 u84 84),Z1400,Z1400⟩,⟨(R u109 (R u106 Z2115 106) 109),(R Z6314 u80 80),(R u109 (R u106 Z2115 106) 109),(R u109 (R u106 Z2115 106) 109)⟩,⟨(R u63 (R u60 Z3005 60) 63),(R Z7080 u80 80),(R u63 (R u60 Z3005 60) 63),(R u63 (R u60 Z3005 60) 63)⟩⟩,⟨⟨(R u14 Z689 14),Z4415,(R Z7844 u55 55),(R u14 Z689 14)⟩,⟨(R u93 Z1498 93),Z5494,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨Z2273,Z6514,Z2273,Z2273⟩,⟨Z3325,(R (R Z7289 u55 55) u64 64),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3619,(R Z7471 u80 80),(R u65 Z118 65)⟩,⟨(R u29 Z1057 29),(R Z4937 u84 84),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1799,Z5802,Z1799,Z1799⟩,⟨(R u113 Z2519 113),Z6757,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u72 Z386 72),Z3877,Z7580,(R u72 Z386 72)⟩,⟨Z1316,Z5210,Z1316,Z1316⟩,⟨Z1937,Z6148,Z1937,Z1937⟩,⟨(R u56 Z2749 56),(R Z6868 u64 64),(R u56 Z2749 56),(R u56 Z2749 56)⟩⟩,⟨⟨Z564,(R Z4256 u84 84),(R Z7772 u55 55),Z564⟩,⟨Z1418,(R Z5353 u84 84),Z1418,Z1418⟩,⟨(R u106 Z2183 106),(R (R Z6348 u64 64) u80 80),(R u106 Z2183 106),(R u106 Z2183 106)⟩,⟨(R u60 Z3056 60),(R Z7148 u55 55),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨(R u14 Z778 14),Z4476,(R u14 Z778 14),(R u14 Z778 14)⟩,⟨(R u93 Z1531 93),Z5532,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2317 109),Z6550,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3373,Z7347,Z3373,Z3373⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3464,(R (R Z7407 u55 55) u80 80),(R u65 Z26 65)⟩,⟨Z894,Z4535,Z894,Z894⟩,⟨(R Z1604 u127 127),Z5598,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u109 Z2358 109),Z6604,(R u109 Z2358 109),(R u109 Z2358 109)⟩⟩,⟨⟨(R u72 Z180 72),Z3682,Z7495,(R u72 Z180 72)⟩,⟨(R u88 Z1135 88),Z4967,(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨Z1831,Z5994,Z1831,Z1831⟩,⟨(R u113 Z2557 113),(R (R Z6792 u64 64) u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u14 Z471 14),Z4078,(R Z7701 u55 55),(R u14 Z471 14)⟩,⟨Z1351,Z5242,Z1351,Z1351⟩,⟨Z1973,Z6216,Z1973,Z1973⟩,⟨(R (R Z2839 u103 103) u127 127),Z6950,(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨Z584,Z4322,Z7806,Z584⟩,⟨Z1451,Z5421,Z1451,Z1451⟩,⟨Z2217,Z6396,Z2217,Z2217⟩,⟨(R (R Z3182 u61 61) u64 64),(R (R Z7201 u64 64) u80 80),(R (R Z3182 u61 61) u64 64),(R (R Z3182 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3528,(R Z7439 u80 80),(R u1 Z43 1)⟩,⟨Z959,Z4599,Z959,Z959⟩,⟨(R Z1655 u80 80),Z5657,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨Z2467,(R Z6652 u64 64),Z2467,Z2467⟩⟩,⟨⟨(R u14 Z256 14),Z3756,Z7531,(R u14 Z256 14)⟩,⟨(R u88 Z1179 88),Z4996,(R u88 Z1179 88),(R u88 Z1179 88)⟩,⟨Z1852,(R Z6026 u64 64),Z1852,Z1852⟩,⟨(R u113 Z2616 113),(R Z6814 u55 55),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z524,Z4114,(R Z7728 u55 55),Z524⟩,⟨Z1381,Z5275,Z1381,Z1381⟩,⟨(R u56 (R u39 Z2038 39) 56),Z6274,(R u56 (R u39 Z2038 39) 56),(R u56 (R u39 Z2038 39) 56)⟩,⟨(R Z2971 u42 42),(R Z7030 u64 64),(R Z2971 u42 42),(R Z2971 u42 42)⟩⟩,⟨⟨(R Z614 u80 80),Z4363,(R (R Z7829 u55 55) u64 64),(R Z614 u80 80)⟩,⟨(R u93 Z1486 93),Z5454,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2247,Z6432,Z2247,Z2247⟩,⟨Z3306,Z7257,Z3306,Z3306⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3585,(R Z7456 u80 80),(R u1 Z90 1)⟩,⟨Z1003,Z4704,Z1003,Z1003⟩,⟨Z1751,Z5719,Z1751,Z1751⟩,⟨(R u113 Z2507 113),(R Z6694 u55 55),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u39 Z319 39),Z3831,Z7549,(R u39 Z319 39)⟩,⟨(R u29 Z1255 29),Z5049,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1868,Z6084,Z1868,Z1868⟩,⟨(R u113 Z2713 113),Z6849,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z548,Z4219,Z7749,Z548⟩,⟨Z1406,(R Z5329 u84 84),Z1406,Z1406⟩,⟨(R u106 Z2165 106),(R Z6322 u80 80),(R u106 Z2165 106),(R u106 Z2165 106)⟩,⟨(R u63 Z3012 63),Z7085,(R u63 Z3012 63),(R u63 Z3012 63)⟩⟩,⟨⟨(R u14 (R Z696 u13 13) 14),Z4432,(R (R Z7851 u55 55) u64 64),(R u14 (R Z696 u13 13) 14)⟩,⟨(R u29 Z1502 29),Z5510,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u106 Z2281 106),Z6524,(R u106 Z2281 106),(R u106 Z2281 106)⟩,⟨Z3333,(R Z7298 u80 80),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3635,(R Z7476 u80 80),(R u65 Z128 65)⟩,⟨(R u93 Z1082 93),(R Z4941 u84 84),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R Z1814 u103 103),Z5956,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u49 Z2524 49),(R Z6764 u80 80),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u88 (R u72 Z398 72) 88),Z3881,(R Z7584 u55 55),(R u88 (R u72 Z398 72) 88)⟩,⟨Z1327,Z5216,Z1327,Z1327⟩,⟨Z1945,(R Z6168 u64 64),Z1945,Z1945⟩,⟨Z2769,(R Z6874 u55 55),Z2769,Z2769⟩⟩,⟨⟨Z568,(R Z4270 u84 84),Z7780,Z568⟩,⟨(R u60 Z1422 60),(R Z5361 u84 84),(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨(R u106 Z2187 106),Z6360,(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨(R u60 Z3066 60),Z7165,(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨Z784,Z4495,Z784,Z784⟩,⟨(R u29 Z1554 29),Z5540,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2321 109),Z6564,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3412,Z7364,Z3412,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3488,(R Z7414 u80 80),(R u65 Z30 65)⟩,⟨Z926,Z4553,Z926,Z926⟩,⟨(R (R Z1628 u24 24) u64 64),Z5606,(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u109 Z2409 109),Z6612,(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨Z194,Z3716,Z7513,Z194⟩,⟨Z1146,Z4973,Z1146,Z1146⟩,⟨Z1835,Z6002,Z1835,Z1835⟩,⟨(R u49 Z2579 49),Z6797,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u106 Z489 106),Z4083,Z7712,(R u106 Z489 106)⟩,⟨Z1356,Z5249,Z1356,Z1356⟩,⟨(R u39 Z1981 39),Z6228,(R u39 Z1981 39),(R u39 Z1981 39)⟩,⟨(R (R u56 (R (R Z2864 u24 24) u55 55) 56) u64 64),(R Z6988 u55 55),(R (R u56 (R (R Z2864 u24 24) u55 55) 56) u64 64),(R (R u56 (R (R Z2864 u24 24) u55 55) 56) u64 64)⟩⟩,⟨⟨Z593,Z4331,(R Z7811 u64 64),Z593⟩,⟨(R (R Z1463 u84 84) u124 124),Z5429,(R (R Z1463 u84 84) u124 124),(R (R Z1463 u84 84) u124 124)⟩,⟨Z2224,Z6408,Z2224,Z2224⟩,⟨Z3197,Z7209,Z3197,Z3197⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3536,(R (R Z7443 u64 64) u80 80),(R u65 Z63 65)⟩,⟨Z982,Z4604,Z982,Z982⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5666,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2475,(R Z6660 u55 55),Z2475,Z2475⟩⟩,⟨⟨(R u72 Z276 72),Z3761,(R Z7535 u55 55),(R u72 Z276 72)⟩,⟨(R u88 Z1183 88),Z5006,(R u88 Z1183 88),(R u88 Z1183 88)⟩,⟨Z1856,(R Z6044 u80 80),Z1856,Z1856⟩,⟨(R u60 (R u56 Z2645 56) 60),Z6833,(R u60 (R u56 Z2645 56) 60),(R u60 (R u56 Z2645 56) 60)⟩⟩,⟨⟨Z531,(R Z4191 u84 84),Z7733,Z531⟩,⟨Z1389,Z5298,Z1389,Z1389⟩,⟨(R u56 Z2047 56),(R Z6292 u64 64),(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u106 Z2989 106),(R Z7064 u55 55),(R u106 Z2989 106),(R u106 Z2989 106)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4384,(R Z7833 u55 55),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1490 93),Z5462,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u60 Z2252 60),(R Z6446 u64 64),(R u60 Z2252 60),(R u60 Z2252 60)⟩,⟨(R (R Z3314 u120 120) u127 127),(R Z7268 u55 55),(R (R Z3314 u120 120) u127 127),(R (R Z3314 u120 120) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3595,(R Z7461 u80 80),(R u1 Z100 1)⟩,⟨(R Z1010 u24 24),Z4924,(R Z1010 u24 24),(R Z1010 u24 24)⟩,⟨(R u106 Z1756 106),Z5741,(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨(R u113 Z2511 113),(R Z6706 u64 64),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u72 Z329 72),Z3860,(R Z7553 u55 55),(R u72 Z329 72)⟩,⟨(R u93 Z1286 93),(R Z5196 u84 84),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u109 Z1905 109),Z6102,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2731,(R Z6855 u64 64),Z2731,Z2731⟩⟩,⟨⟨Z556,Z4234,(R Z7755 u55 55),Z556⟩,⟨Z1410,(R Z5338 u84 84),Z1410,Z1410⟩,⟨(R u106 Z2173 106),(R Z6332 u80 80),(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨(R (R Z3046 u124 124) u127 127),Z7089,(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨(R (R Z748 u13 13) u47 47),Z4448,(R (R Z748 u13 13) u47 47),(R (R Z748 u13 13) u47 47)⟩,⟨(R u29 (R u14 Z1506 14) 29),Z5516,(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨(R u45 Z2298 45),Z6534,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3341,(R (R Z7303 u55 55) u80 80),Z3341,Z3341⟩⟩⟩,⟨⟨⟨Z141,Z3642,(R Z7481 u80 80),Z141⟩,⟨Z1101,(R Z4947 u84 84),Z1101,Z1101⟩,⟨Z1819,Z5966,Z1819,Z1819⟩,⟨(R u49 Z2529 49),(R Z6778 u64 64),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u1 Z414 1),Z3885,Z7607,(R u1 Z414 1)⟩,⟨Z1333,Z5223,Z1333,Z1333⟩,⟨Z1950,Z6180,Z1950,Z1950⟩,⟨Z2780,(R (R Z6880 u55 55) u64 64),Z2780,Z2780⟩⟩,⟨⟨Z572,(R Z4276 u84 84),Z7785,Z572⟩,⟨(R u60 Z1426 60),(R Z5368 u84 84),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨Z2193,Z6370,Z2193,Z2193⟩,⟨(R (R u60 Z3073 60) u64 64),(R Z7173 u80 80),(R (R u60 Z3073 60) u64 64),(R (R u60 Z3073 60) u64 64)⟩⟩,⟨⟨(R u14 Z793 14),Z4513,(R u14 Z793 14),(R u14 Z793 14)⟩,⟨(R u29 Z1564 29),Z5549,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2325 109),Z6574,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3424,(R Z7379 u55 55),Z3424,Z3424⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38965 ok38965)
