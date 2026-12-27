import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H4_R1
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
private def s30577 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3490139) (lf 57349) (lf 57349)) (node (lf 57728185999369) (lf 7527082315773431414812) (lf 57728185999369) (lf 57728185999369)) (node (lf 48933166964805) (lf 16845488142) (lf 48933166964805) (lf 48933166964805)) (node (lf 1892455) (lf 118757322850326) (lf 1892455) (lf 1892455))) (node (node (lf 4899282953) (lf 900827138327379996) (lf 4899282953) (lf 4899282953)) (node (lf 1433769) (lf 9298059819944828796958) (lf 1433769) (lf 1433769)) (node (lf 114912724082829) (lf 2097403) (lf 114912724082829) (lf 114912724082829)) (node (lf 2105583) (lf 135255500439656) (lf 2105583) (lf 2105583))) (node (node (lf 29139004465171) (lf 900827139401121836) (lf 29139004465171) (lf 29139004465171)) (node (lf 1515577) (lf 8265042159511796252716) (lf 1515577) (lf 1515577)) (node (lf 12618104419557713788998) (lf 1130534362850115672) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 14020088509751603462204) (lf 9076770976141740277840) (lf 14020088509751603462204) (lf 14020088509751603462204))) (node (node (lf 85837127663780156267462668) (lf 1008911876090257472) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 9298023808193998979228) (lf 7896107289032050409536) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 1810637) (lf 90169349013516) (lf 1810637) (lf 1810637)) (lf 3424553))) (node (node (node (lf 1204363) (lf 3211625) (lf 1204363) (lf 1204363)) (node (lf 12416524425) (lf 8265042150715703230492) (lf 12416524425) (lf 12416524425)) (node (lf 48933703852041) (lf 1130504671472320532) (lf 48933703852041) (lf 48933703852041)) (node (lf 16577781959) (lf 134151425392676) (lf 16577781959) (lf 16577781959))) (node (node (lf 7453250302387237781643) (lf 774706001822973982) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 8929043885775664726162) (lf 9297942731852075089960) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 7449747471) (lf 1130534359494672422) (lf 7449747471) (lf 7449747471)) (node (lf 16443662515) (lf 8560181053094384680996) (lf 16443662515) (lf 16443662515))) (node (node (lf 99516339626117) (lf 864786790463569966) (lf 99516339626117) (lf 99516339626117)) (node (lf 12953526455) (lf 7379517380278345973806) (lf 12953526455) (lf 12953526455)) (node (lf 9076770979996205891734) (lf 140754334679156) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 141304224555201)) (node (node (lf 8191210140077751713934) (lf 1008918479804039244) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12819292319) (lf 9298167931624653324364) (lf 12819292319) (lf 12819292319)) (node (lf 141302345490649) (lf 9076536751577721241612) (lf 141302345490649) (lf 141302345490649)) (lf 3506485))) (node (node (node (lf 9463472261) (lf 3441021) (lf 9463472261) (lf 9463472261)) (node (lf 59926403964965) (lf 6641602572536254922782) (lf 59926403964965) (lf 59926403964965)) (node (lf 128107132035269) (lf 1130531059885998102) (lf 128107132035269) (lf 128107132035269)) (node (lf 9224444023324234301610) (lf 129754720993336) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 918828891447050372) (lf 1008893184392585246) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 103916265447589) (lf 7896125290236420390952) (lf 103916265447589) (lf 103916265447589)) (node (lf 15101206733) (lf 1130512371275055172) (lf 15101206733) (lf 15101206733)) (node (lf 974935) (lf 1153035866164822072) (lf 974935) (lf 974935))) (node (node (lf 14429905047) (lf 963869282075697204) (lf 14429905047) (lf 14429905047)) (node (lf 1548467) (lf 8265105211006091182126) (lf 1548467) (lf 1548467)) (node (lf 1777865) (lf 118756383326216) (lf 1777865) (lf 1777865)) (lf 3375377)) (node (node (lf 88255274414894044026257412) (lf 6641539521041959993372) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 565315) (lf 1130517864806744072) (lf 565315) (lf 565315)) (node (lf 1990885) (lf 91268994875406) (lf 1990885) (lf 1990885)) (lf 3473729))) (node (node (node (lf 2617368583) (lf 774708756574732316) (lf 2617368583) (lf 2617368583)) (node (lf 61026049810471) (lf 7084360459103108497438) (lf 61026049810471) (lf 61026049810471)) (node (lf 13758980235) (lf 13959913552) (lf 13758980235) (lf 13758980235)) (node (lf 15906676909) (lf 134153707094086) (lf 15906676909) (lf 15906676909))) (node (node (lf 95668115988614) (lf 918841537642201128) (lf 95668115988614) (lf 95668115988614)) (node (lf 30239992635415) (lf 7527082324569524437036) (lf 30239992635415) (lf 30239992635415)) (node (lf 14564237461) (lf 1130534361642156102) (lf 14564237461) (lf 14564237461)) (node (lf 7986815065) (lf 1153040265016705092) (lf 7986815065) (lf 7986815065))) (node (node (lf 101165137297544) (lf 1008906383028650038) (lf 101165137297544) (lf 101165137297544)) (node (lf 8389140541) (lf 8265060178308352278580) (lf 8389140541) (lf 8389140541)) (node (lf 1728715) (lf 8560181037701221892104) (lf 1728715) (lf 1728715)) (lf 3359007)) (node (node (lf 127005875364007) (lf 7084324429206577840156) (lf 127005875364007) (lf 127005875364007)) (node (lf 13490495621) (lf 1130504670935449612) (lf 13490495621) (lf 13490495621)) (node (lf 7047258149) (lf 8560036925811680657422) (lf 7047258149) (lf 7047258149)) (lf 3391821)))) (node (node (node (node (lf 286739) (lf 3408225) (lf 286739) (lf 286739)) (node (lf 11342766245) (lf 7084369465202851627036) (lf 11342766245) (lf 11342766245)) (node (lf 57729796874311) (lf 1130512367651176462) (lf 57729796874311) (lf 57729796874311)) (node (lf 7986864231) (lf 7674737329858134196246) (lf 7986864231) (lf 7986864231))) (node (node (lf 11342520453) (lf 963859940924637212) (lf 11342520453) (lf 11342520453)) (node (lf 1581229) (lf 8265105202209998159902) (lf 1581229) (lf 1581229)) (node (lf 114912724033677) (lf 1130512369127571492) (lf 114912724033677) (lf 114912724033677)) (node (lf 1941737) (lf 135255903092846) (lf 1941737) (lf 1941737))) (node (node (lf 10537312403) (lf 963864884029186092) (lf 10537312403) (lf 10537312403)) (node (lf 35737953558569) (lf 9298077842039919706156) (lf 35737953558569) (lf 35737953558569)) (node (lf 122610110881991) (lf 1130533264412213352) (lf 122610110881991) (lf 122610110881991)) (node (lf 9445872513900345131196) (lf 1153051260938453072) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 990895282651873428) (lf 1135014321366990912) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 4362592287) (lf 8265060184905422045248) (lf 4362592287) (lf 4362592287)) (node (lf 14832738461) (lf 108861046964236) (lf 14832738461) (lf 14832738461)) (lf 3391789))) (node (node (node (lf 7158066364012550996100) (lf 3309933) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8560118005452542083208) (lf 9298077833243826683932) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 99135754527527676485861384) (lf 1130522263658627092) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1908841) (lf 108862791794726) (lf 1908841) (lf 1908841))) (node (node (lf 3020136461) (lf 819744752982736926) (lf 3020136461) (lf 3020136461)) (node (lf 29140480991253) (lf 7084369471799921393704) (lf 29140480991253) (lf 29140480991253)) (node (lf 1712209) (lf 1130511270958104632) (lf 1712209) (lf 1712209)) (node (lf 8389566579) (lf 8781623046772594769956) (lf 8389566579) (lf 8389566579))) (node (node (lf 1237015) (lf 1008901984982138926) (lf 1237015) (lf 1237015)) (node (lf 12953526441) (lf 7379562416274619760686) (lf 12953526441) (lf 12953526441)) (node (lf 53332287348809) (lf 78074452492296) (lf 53332287348809) (lf 53332287348809)) (lf 3195139)) (node (node (lf 352291) (lf 1008923970718318627) (lf 352291) (lf 352291)) (node (lf 1441187619047702584) (lf 1130481580922486792) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 141302345474257) (lf 7674674273965792755724) (lf 141302345474257) (lf 141302345474257)) (lf 3473719))) (node (node (node (lf 10000375941) (lf 3359103) (lf 10000375941) (lf 10000375941)) (node (lf 11068532865973856059428) (lf 7895981169550786134046) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 128106595131529) (lf 11006148635) (lf 128106595131529) (lf 128106595131529)) (node (lf 68726792233005) (lf 17181376568) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 1171471) (lf 1135014319085289502) (lf 1171471) (lf 1171471)) (node (lf 134702322458773) (lf 9298122875837170237480) (lf 134702322458773) (lf 134702322458773)) (node (lf 7718232147) (lf 1130522266879852612) (lf 7718232147) (lf 7718232147)) (node (lf 7986667575) (lf 7674737355146901635140) (lf 7986667575) (lf 7986667575))) (node (node (lf 118208171532423) (lf 1008913530995081268) (lf 118208171532423) (lf 118208171532423)) (node (lf 1564851) (lf 7379517383576880857140) (lf 1564851) (lf 1564851)) (node (lf 761883) (lf 17180983304) (lf 761883) (lf 761883)) (lf 3522833)) (node (node (lf 8412526040113757855906) (lf 7526983236581629083676) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1614019) (lf 1130531058946473992) (lf 1614019) (lf 1614019)) (node (lf 1990887) (lf 114358739402766) (lf 1990887) (lf 1990887)) (lf 3178821))) (node (node (node (lf 9597689991) (lf 878297595318222876) (lf 9597689991) (lf 9597689991)) (node (lf 11142328850567594819598) (lf 8264952079822667284510) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 59928820162629) (lf 16846094424) (lf 59928820162629) (lf 59928820162629)) (node (lf 139104127393965) (lf 127557308317776) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 5435940873) (lf 1008913530189774888) (lf 5435940873) (lf 5435940873)) (node (lf 93696104730989123407855638) (lf 7379517379178834346028) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1098999269854691524) (lf 972891879123910736) (lf 1098999269854691524) (lf 1098999269854691524)) (node (lf 7852597305) (lf 8560226107782356140102) (lf 7852597305) (lf 7852597305))) (node (node (lf 118759605059720) (lf 1135007169977540662) (lf 118759605059720) (lf 118759605059720)) (node (lf 4094009373) (lf 7379562420672666271798) (lf 4094009373) (lf 4094009373)) (node (lf 9224371956932425629850) (lf 8707800026287440527368) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3490079)) (node (node (lf 8486322021408760414342) (lf 8264916049926136627228) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1630279) (lf 936833944040112140) (lf 1630279) (lf 1630279)) (node (lf 7852564549) (lf 1153035863346249742) (lf 7852564549) (lf 7852564549)) (lf 3408207)))) (node (node (node (node (lf 1138821) (lf 3514795) (lf 1138821) (lf 1138821)) (node (lf 11342766217) (lf 9297978754052024352796) (lf 11342766217) (lf 11342766217)) (node (lf 57729259986953) (lf 1071941932995690510) (lf 57729259986953) (lf 57729259986953)) (node (lf 6912794663) (lf 8560262110191096102934) (lf 6912794663) (lf 6912794663))) (node (node (lf 1138699) (lf 1008895937198424092) (lf 1138699) (lf 1138699)) (node (lf 3691421747) (lf 7084324435803647606824) (lf 3691421747) (lf 3691421747)) (node (lf 8707854109071898132676) (lf 828753601303609382) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 17248886993) (lf 17181884534) (lf 17248886993) (lf 17248886993))) (node (node (lf 10537312403) (lf 1008913530458210348) (lf 10537312403) (lf 10537312403)) (node (lf 4362543157) (lf 6715425586424339398702) (lf 4362543157) (lf 4362543157)) (node (lf 135804250415255) (lf 140754334580840) (lf 135804250415255) (lf 135804250415255)) (node (lf 7986864191) (lf 1153049062452035672) (lf 7986864191) (lf 7986864191))) (node (node (lf 1288046537603203086) (lf 963880284506996808) (lf 1288046537603203086) (lf 1288046537603203086)) (node (lf 516151) (lf 9298167925027583557696) (lf 516151) (lf 516151)) (node (lf 14967038111) (lf 129751768203276) (lf 14967038111) (lf 14967038111)) (lf 3522861))) (node (node (node (lf 2483101701) (lf 3252619) (lf 2483101701) (lf 2483101701)) (node (lf 7181033515) (lf 6715371534432717832222) (lf 7181033515) (lf 7181033515)) (node (lf 110514274869385) (lf 10403102742) (lf 110514274869385) (lf 110514274869385)) (node (lf 13282128667113555558440) (lf 134151559610406) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 95118293049483) (lf 878307491057238046) (lf 95118293049483) (lf 95118293049483)) (node (lf 64325255864341) (lf 7379562412976084877352) (lf 64325255864341) (lf 64325255864341)) (node (lf 6510223433) (lf 1044936279022436408) (lf 6510223433) (lf 6510223433)) (node (lf 7852564533) (lf 9002839861568947552294) (lf 7852564533) (lf 7852564533))) (node (node (lf 10671546515) (lf 1135002771931029550) (lf 10671546515) (lf 10671546515)) (node (lf 499755) (lf 9298023799943902789678) (lf 499755) (lf 499755)) (node (lf 15101272279) (lf 6124994647185017716744) (lf 15101272279) (lf 15101272279)) (lf 3449251)) (node (node (lf 1400995) (lf 1135024762163740739) (lf 1400995) (lf 1400995)) (node (lf 175926223028280) (lf 1130493675550572552) (lf 175926223028280) (lf 175926223028280)) (node (lf 1153045214564942040) (lf 9002893890470824935436) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3440955))) (node (node (node (lf 13221666949) (lf 3473791) (lf 13221666949) (lf 13221666949)) (node (lf 11611234469) (lf 6715398556030482104350) (lf 11611234469) (lf 11611234469)) (node (lf 8560262142083443769540) (lf 16845684774) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 13429788191944845393964) (lf 127556503011396) (lf 13429788191944845393964) (lf 13429788191944845393964))) (node (node (lf 385039) (lf 810740302842593320) (lf 385039) (lf 385039)) (node (lf 9002839869819446395028) (lf 7084333445201925619756) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1728659) (lf 1130537660042870852) (lf 1728659) (lf 1728659)) (node (lf 135805928259766) (lf 1153030369411907652) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 12416376981) (lf 864791194952532022) (lf 12416376981) (lf 12416376981)) (node (lf 2056371) (lf 7527136372163099492404) (lf 2056371) (lf 2056371)) (node (lf 1810643) (lf 9076626821371245559816) (lf 1810643) (lf 1810643)) (lf 3277079)) (node (node (lf 1368103) (lf 6346436651858344083484) (lf 1368103) (lf 1368103)) (node (lf 1613893) (lf 1130538755527983112) (lf 1613893) (lf 1613893)) (node (lf 1925315) (lf 130851414065166) (lf 1925315) (lf 1925315)) (lf 3293509))) (node (node (node (lf 10134610055) (lf 819744752848519196) (lf 10134610055) (lf 10134610055)) (node (lf 11745419407) (lf 8264961087021922041886) (lf 11745419407) (lf 11745419407)) (node (lf 59928551661581) (lf 16846274670) (lf 59928551661581) (lf 59928551661581)) (node (lf 7449960495) (lf 135253889826896) (lf 7449960495) (lf 7449960495))) (node (node (lf 149538950201356) (lf 810742501865848876) (lf 149538950201356) (lf 149538950201356)) (node (lf 135802102669479) (lf 9297978762848117375020) (lf 135802102669479) (lf 135802102669479)) (node (lf 1098999269451923604) (lf 1130533262801600592) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 1693418338862694456) (lf 8560262136579375169606) (lf 1693418338862694456) (lf 1693418338862694456))) (node (node (lf 1286299) (lf 918839888039215168) (lf 1286299) (lf 1286299)) (node (lf 12953559197) (lf 7896107283534492270646) (lf 12953559197) (lf 12953559197)) (node (lf 6510321693) (lf 1153040260990173192) (lf 6510321693) (lf 6510321693)) (lf 3260709)) (node (node (lf 22542605918217) (lf 7084333436405832597532) (lf 22542605918217) (lf 22542605918217)) (node (lf 118210990497927) (lf 1130531059214909452) (lf 118210990497927) (lf 118210990497927)) (node (lf 15638241477) (lf 107762072190996) (lf 15638241477) (lf 15638241477)) (lf 3408215)))) (node (node (node (node (lf 1138823) (lf 3228003) (lf 1138823) (lf 1138823)) (node (lf 11342749833) (lf 8265006121918684200988) (lf 11342749833) (lf 11342749833)) (node (lf 57730333745221) (lf 140754333843470) (lf 57730333745221) (lf 57730333745221)) (node (lf 15638257831) (lf 108862657576996) (lf 15638257831) (lf 15638257831))) (node (node (lf 11476770955) (lf 1134992876326379548) (lf 11476770955) (lf 11476770955)) (node (lf 12148170899) (lf 9297933724652820332584) (lf 12148170899) (lf 12148170899)) (node (lf 8707854107422429315212) (lf 1130522264866586662) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1153052362330144976) (lf 1153022670682914852) (lf 1153052362330144976) (lf 1153052362330144976))) (node (node (lf 1286293) (lf 810743601377476654) (lf 1286293) (lf 1286293)) (node (lf 106115288719541) (lf 7896017207143898185774) (lf 106115288719541) (lf 106115288719541)) (node (lf 135804116066455) (lf 1130537662861443182) (lf 135804116066455) (lf 135804116066455)) (lf 25636487230)) (node (node (lf 855771350710796430) (lf 1135017070347386952) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 12953575607) (lf 9298122893429356281928) (lf 12953575607) (lf 12953575607)) (node (lf 193520556802136) (lf 17181016076) (lf 193520556802136) (lf 193520556802136)) (lf 3522863))) (node (node (node (lf 4630618117) (lf 3219847) (lf 4630618117) (lf 4630618117)) (node (lf 15772016811) (lf 7895963155152276619294) (lf 15772016811) (lf 15772016811)) (node (lf 128107668906183) (lf 1130511268676403222) (lf 128107668906183) (lf 128107668906183)) (node (lf 7449976939) (lf 108863999754296) (lf 7449976939) (lf 7449976939))) (node (node (lf 112711552835717) (lf 918821190502998046) (lf 112711552835717) (lf 112711552835717)) (node (lf 93091568025198314593337364) (lf 7527172394363048755240) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 6510223437) (lf 1130537659237564472) (lf 6510223437) (lf 6510223437)) (node (lf 16980549813) (lf 9002902921859335503928) (lf 16980549813) (lf 16980549813))) (node (node (lf 12282224791) (lf 900818892459933748) (lf 12282224791) (lf 12282224791)) (node (lf 516123) (lf 9298059828740921819182) (lf 516123) (lf 516123)) (node (lf 15101272279) (lf 101164197019656) (lf 15101272279) (lf 15101272279)) (lf 3178761)) (node (node (lf 55528894341157) (lf 1135030264486920288) (lf 55528894341157) (lf 55528894341157)) (node (lf 12953559225) (lf 1130504670667014152) (lf 12953559225) (lf 12953559225)) (node (lf 876645) (lf 1153035863212032012) (lf 876645) (lf 876645)) (lf 3350935))) (node (node (node (lf 1543577607) (lf 734173611149213724) (lf 1543577607) (lf 1543577607)) (node (lf 15906218125) (lf 7895990176750040891422) (lf 15906218125) (lf 15906218125)) (node (lf 8560262142083443753096) (lf 13154607172) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 15906726061) (lf 114362497499206) (lf 15906726061) (lf 15906726061))) (node (node (lf 783713206178758790) (lf 900812295390167080) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 31339772796967) (lf 8264925065921484406828) (lf 31339772796967) (lf 31339772796967)) (node (lf 14161584277) (lf 972886381565771846) (lf 14161584277) (lf 14161584277)) (node (lf 1112522164304265398) (lf 1153035866970128452) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 12416360585) (lf 918834384642531382) (lf 12416360585) (lf 12416360585)) (node (lf 1548349) (lf 7527172400960118521908) (lf 1548349) (lf 1548349)) (node (lf 1827027) (lf 8560172030501967134728) (lf 1827027) (lf 1827027)) (lf 3440925)) (node (node (lf 88859811120682653817520134) (lf 8264898035527627112476) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 11953940559313576148996) (lf 10403020812) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 8929278100447367282850) (lf 6125057700878335901710) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3260743))) (node (node (node (lf 13355901063) (lf 864776894858919964) (lf 13355901063) (lf 13355901063)) (node (lf 11745468585) (lf 8265006123018195828766) (lf 11745468585) (lf 11745468585)) (node (lf 100344827939109294114947084) (lf 16510050422) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 131407344877742) (lf 135254426697816) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 10134659219) (lf 864785690951942188) (lf 10134659219) (lf 10134659219)) (node (lf 9076653869361651925142) (lf 8265006130714777223212) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 65426915254343) (lf 140754334384208) (lf 65426915254343) (lf 65426915254343)) (node (lf 2056427) (lf 9076843028238220197958) (lf 2056427) (lf 2056427))) (node (node (lf 1286173) (lf 963875879145463872) (lf 1286173) (lf 1286173)) (node (lf 16980091061) (lf 8265105215404137693238) (lf 16980091061) (lf 16980091061)) (node (lf 1843421) (lf 8781289767206029213708) (lf 1843421) (lf 1843421)) (lf 3260711)) (node (node (lf 57727112241161) (lf 8264925057125391384604) (lf 57727112241161) (lf 57727112241161)) (node (lf 8486466154191170060422) (lf 1130538755796418572) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15906676901) (lf 135249863294996) (lf 15906676901) (lf 15906676901)) (lf 3359067))))) (node (node (node (node (node (lf 155653) (lf 3539291) (lf 155653) (lf 155653)) (node (lf 10920724715757726105608) (lf 7896017197248293535772) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 57729259987013) (lf 1130494775464869902) (lf 57729259987013) (lf 57729259987013)) (node (lf 7449944167) (lf 127553416003606) (lf 7449944167) (lf 7449944167))) (node (node (lf 9740205152082650513412) (lf 918823944650850332) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 1581231) (lf 7896125284738862252062) (lf 1581231) (lf 1581231)) (node (lf 130305886871749) (lf 1130494776941264932) (lf 130305886871749) (lf 130305886871749)) (node (lf 1958097) (lf 17181769832) (lf 1958097) (lf 1958097))) (node (node (lf 29139004465157) (lf 918828892922937388) (lf 29139004465157) (lf 29139004465157)) (node (lf 35737953558581) (lf 9298059827641410191404) (lf 35737953558581) (lf 35737953558581)) (node (lf 12618104419557713690646) (lf 1130537661385048152) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 141304224719085) (lf 1153040265822011472) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 103914386137229) (lf 1008913531800387648) (lf 103914386137229) (lf 103914386137229)) (node (lf 1564735) (lf 8265042170506912530496) (lf 1564735) (lf 1564735)) (node (lf 2072797) (lf 91268860657676) (lf 2072797) (lf 2072797)) (lf 3457321))) (node (node (node (lf 1335435) (lf 3309929) (lf 1335435) (lf 1335435)) (node (lf 15637881001) (lf 9298059818845317169180) (lf 15637881001) (lf 15637881001)) (node (lf 57729796874249) (lf 1130511268542185492) (lf 57729796874249) (lf 57729796874249)) (node (lf 16577781927) (lf 135250937036836) (lf 16577781927) (lf 16577781927))) (node (node (lf 1155085) (lf 783715955963707422) (lf 1155085) (lf 1155085)) (node (lf 1482805) (lf 7379508369780556333096) (lf 1482805) (lf 1482805)) (node (lf 7449665551) (lf 1130537658029604902) (lf 7449665551) (lf 7449665551)) (node (lf 16577880275) (lf 8781541981979301953572) (lf 16577880275) (lf 16577880275))) (node (node (lf 10537312389) (lf 918829992434565166) (lf 10537312389) (lf 10537312389)) (node (lf 12416639145) (lf 7896026214343152943150) (lf 12416639145) (lf 12416639145)) (node (lf 9076798002144061472918) (lf 140754334695542) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 17248821441)) (node (node (lf 1335331) (lf 1135019267223158860) (lf 1335331) (lf 1335331)) (node (lf 12819226783) (lf 9298167937122211463254) (lf 12819226783) (lf 12819226783)) (node (lf 141302345490641) (lf 1153011673955860492) (lf 141302345490641) (lf 141302345490641)) (lf 3359031))) (node (node (node (lf 10000343173) (lf 3473789) (lf 10000343173) (lf 10000343173)) (node (lf 59927477723173) (lf 7084324430306089467934) (lf 59927477723173) (lf 59927477723173)) (node (lf 114912455598217) (lf 1130534358420930582) (lf 114912455598217) (lf 114912455598217)) (node (lf 1941613) (lf 130854232637496) (lf 1941613) (lf 1941613))) (node (node (lf 918828892453707914) (lf 1008913529518686238) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 101716973625493) (lf 8265060171711282511912) (lf 101716973625493) (lf 101716973625493)) (node (lf 15101206729) (lf 936856485035114564) (lf 15101206729) (lf 15101206729)) (node (lf 974903) (lf 9002983986652628320312) (lf 974903) (lf 974903))) (node (node (lf 100615985488019) (lf 963877534721294388) (lf 100615985488019) (lf 100615985488019)) (node (lf 1548459) (lf 9298122879135705120814) (lf 1548459) (lf 1548459)) (node (lf 15101272265) (lf 127552476479496) (lf 15101272265) (lf 15101272265)) (lf 3408145)) (node (node (lf 99517413531813) (lf 6715326497336932417564) (lf 99517413531813) (lf 99517413531813)) (node (lf 581699) (lf 972862740790706184) (lf 581699) (lf 581699)) (node (lf 1876163) (lf 101164599672846) (lf 1876163) (lf 1876163)) (lf 3506497))) (node (node (node (lf 2617434119) (lf 878296495806578716) (lf 2617434119) (lf 2617434119)) (node (lf 61026049777679) (lf 7379508364282998194206) (lf 61026049777679) (lf 61026049777679)) (node (lf 15772246155) (lf 16846028880) (lf 15772246155) (lf 15772246155)) (node (lf 16980484301) (lf 135253218738246) (lf 16980484301) (lf 16980484301))) (node (node (lf 783713206178758790) (lf 963877533915988008) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 65425170161703) (lf 8264952087519248678956) (lf 65425170161703) (lf 65425170161703)) (node (lf 16443449493) (lf 1130537660177088582) (lf 16443449493) (lf 16443449493)) (node (lf 7986815033) (lf 1153049061109858372) (lf 7986815033) (lf 7986815033))) (node (node (lf 118757323341960) (lf 1008906378532118582) (lf 118757323341960) (lf 118757323341960)) (node (lf 4094074925) (lf 9298077846437966217268) (lf 4094074925) (lf 4094074925)) (node (lf 2056403) (lf 1153030365385375752) (lf 2056403) (lf 2056403)) (lf 3408159)) (node (node (lf 6715398561535624495238) (lf 7379472334386467536924) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 15369609413) (lf 882790748511567884) (lf 15369609413) (lf 15369609413)) (node (lf 7852630117) (lf 9076626824669780443150) (lf 7852630117) (lf 7852630117)) (lf 3457357)))) (node (node (node (node (lf 548883) (lf 3440993) (lf 548883) (lf 548883)) (node (lf 101716168335525) (lf 7379517370382741323804) (lf 101716168335525) (lf 101716168335525)) (node (lf 44535120453641) (lf 1130517865209397262) (lf 44535120453641) (lf 44535120453641)) (node (lf 7449927719) (lf 8560181045397803286550) (lf 7449927719) (lf 7449927719))) (node (node (lf 13490004101) (lf 963856087936163868) (lf 13490004101) (lf 13490004101)) (node (lf 1581225) (lf 9298122870339612098590) (lf 1581225) (lf 1581225)) (node (lf 130306960629957) (lf 1130533259848810532) (lf 130306960629957) (lf 130306960629957)) (node (lf 17248919761) (lf 17181818990) (lf 17248919761) (lf 17248919761))) (node (node (lf 12147925139) (lf 963877534184423468) (lf 12147925139) (lf 12147925139)) (node (lf 4362543159) (lf 8265105209906579554348) (lf 4362543159) (lf 4362543159)) (node (lf 135804653084887) (lf 1130534363923857512) (lf 135804653084887) (lf 135804653084887)) (node (lf 9445872513900345000124) (lf 1153052360450097232) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 990895282651873420) (lf 918844280247222339) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 532543) (lf 9298077853035035983936) (lf 532543) (lf 532543)) (node (lf 16980353181) (lf 114358605185036) (lf 16980353181) (lf 16980353181)) (lf 3440941))) (node (node (node (lf 1089541) (lf 3342701) (lf 1089541) (lf 1089541)) (node (lf 1400875) (lf 8265105201110486532124) (lf 1400875) (lf 1400875)) (node (lf 114912455614661) (lf 1130531059751780372) (lf 114912455614661) (lf 114912455614661)) (node (lf 7047274537) (lf 114360350015526) (lf 7047274537) (lf 7047274537))) (node (node (lf 5167620109) (lf 878301993499017246) (lf 5167620109) (lf 5167620109)) (node (lf 64324987412501) (lf 7379517376979811090472) (lf 64324987412501) (lf 64324987412501)) (node (lf 5436448841) (lf 1130512370469748792) (lf 5436448841) (lf 5436448841)) (node (lf 7852679221) (lf 8781695104366632828964) (lf 7852679221) (lf 7852679221))) (node (node (lf 47832447049751) (lf 1008901980485607470) (lf 47832447049751) (lf 47832447049751)) (node (lf 864792845495992488) (lf 7527136368864564609070) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 6510288983) (lf 6124958618387998687240) (lf 6510288983) (lf 6510288983)) (lf 3219847)) (node (node (lf 417827) (lf 1008923970718318659) (lf 417827) (lf 417827)) (node (lf 1441187619047702584) (lf 1130484879457419272) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 141302345441489) (lf 8560117989505461846028) (lf 141302345441489) (lf 141302345441489)) (lf 3277113))) (node (node (node (lf 11074117765) (lf 3383707) (lf 11074117765) (lf 11074117765)) (node (lf 11068532857727317475340) (lf 8264916051025648255006) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 119311039013001) (lf 16845668388) (lf 119311039013001) (lf 119311039013001)) (node (lf 13429788191944845590604) (lf 108864805060676) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 122887) (lf 774711505823563816) (lf 122887) (lf 122887)) (node (lf 6936804533563976614036) (lf 9298167911833444024360) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 5839151123) (lf 1130531062973005892) (lf 5839151123) (lf 5839151123)) (node (lf 135805995245751) (lf 7969885260326791331908) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 118209782210711) (lf 1135006073083625524) (lf 118209782210711) (lf 118209782210711)) (node (lf 1564843) (lf 8264961099116549947444) (lf 1564843) (lf 1564843)) (node (lf 680011) (lf 7305649318299359805448) (lf 680011) (lf 680011)) (lf 3195157)) (node (node (lf 8412490009117514285188) (lf 7895918118056491204636) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1630403) (lf 1130533257969762312) (lf 1630403) (lf 1630403)) (node (lf 1892547) (lf 118756785979406) (lf 1892547) (lf 1892547)) (lf 3195205))) (node (node (node (lf 10134560903) (lf 810737553593761820) (lf 10134560903) (lf 10134560903)) (node (lf 11745452199) (lf 9297969747952281223198) (lf 11745452199) (lf 11745452199)) (node (lf 44535388872717) (lf 15570526312) (lf 44535388872717) (lf 44535388872717)) (node (lf 9298226494919463764140) (lf 129756331606096) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 5435924489) (lf 1134999476013858856) (lf 5435924489) (lf 5435924489)) (node (lf 101717107957927) (lf 7527091331768779194412) (lf 101717107957927) (lf 101717107957927)) (node (lf 990910679371776148) (lf 1130522267685158992) (lf 990910679371776148) (lf 990910679371776148)) (node (lf 7852466233) (lf 8707800060372300988486) (lf 7852466233) (lf 7852466233))) (node (node (lf 118759605043336) (lf 1135014320695902262) (lf 118759605043336) (lf 118759605043336)) (node (lf 8389107757) (lf 7896071254737473241142) (lf 8389107757) (lf 8389107757)) (node (lf 1810525) (lf 1153035862943596552) (lf 1810525) (lf 1810525)) (lf 3178789)) (node (node (lf 8486322024707295297670) (lf 9297933718055750565916) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 5839069255) (lf 1130517865075179532) (lf 5839069255) (lf 5839069255)) (node (lf 7852564517) (lf 8781623034677966864398) (lf 7852564517) (lf 7852564517)) (lf 3457359)))) (node (node (node (node (lf 1204357) (lf 3539297) (lf 1204357) (lf 1204357)) (node (lf 15637749927) (lf 7379562406379015110684) (lf 15637749927) (lf 15637749927)) (node (lf 48933703852101) (lf 1130534357884059662) (lf 48933703852101) (lf 48933703852101)) (node (lf 16040927463) (lf 9076843001849941131286) (lf 16040927463) (lf 16040927463))) (node (node (lf 1006739467) (lf 1008892084880957468) (lf 1006739467) (lf 1006739467)) (node (lf 7717953587) (lf 7379472340983537303592) (lf 7717953587) (lf 7717953587)) (node (lf 8117504253868195217548) (lf 1130504672680280102) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 2105577) (lf 9002758795676143108132) (lf 2105577) (lf 2105577))) (node (node (lf 12147925139) (lf 1135001675037114412) (lf 12147925139) (lf 12147925139)) (node (lf 3825639465) (lf 7084360467899201519662) (lf 3825639465) (lf 3825639465)) (node (lf 135804116164807) (lf 1130534364192292972) (lf 135804116164807) (lf 135804116164807)) (node (lf 25636552814) (lf 1153056759033544792) (lf 25636552814) (lf 25636552814))) (node (node (lf 1288063580369010710) (lf 1008916280780783688) (lf 1288063580369010710) (lf 1288063580369010710)) (node (lf 4228243487) (lf 8265060189303468556360) (lf 4228243487) (lf 4228243487)) (node (lf 1843297) (lf 130851279847436) (lf 1843297) (lf 1843297)) (lf 3359023))) (node (node (node (lf 4630585349) (lf 3424633) (lf 4630585349) (lf 4630585349)) (node (lf 90068884478223274941366282) (lf 7084306415907579953182) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 119311039013063) (lf 16845553686) (lf 119311039013063) (lf 119311039013063)) (node (lf 15638257865) (lf 135251071254566) (lf 15638257865) (lf 15638257865))) (node (node (lf 112710479093899) (lf 900806791725080606) (lf 112710479093899) (lf 112710479093899)) (node (lf 64324987297813) (lf 7527136365566029725736) (lf 64324987297813) (lf 64324987297813)) (node (lf 663625) (lf 1130531062167699512) (lf 663625) (lf 663625)) (node (lf 68727329300533) (lf 9076626837863919976486) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 12282159251) (lf 819754099167117364) (lf 12282159251) (lf 12282159251)) (node (lf 499739) (lf 7527172397661583638574) (lf 499739) (lf 499739)) (node (lf 14564384969) (lf 7305586267904576503816) (lf 14564384969) (lf 14564384969)) (lf 3482023)) (node (node (lf 1466531) (lf 1135024766928781398) (lf 1466531) (lf 1466531)) (node (lf 175926223011896) (lf 747682759421771784) (lf 175926223011896) (lf 175926223011896)) (node (lf 1153045214564942032) (lf 1153029266142167052) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3473723))) (node (node (node (lf 13221798021) (lf 3506559) (lf 13221798021) (lf 13221798021)) (node (lf 12684992677) (lf 7084333437505344225310) (lf 12684992677) (lf 12684992677)) (node (lf 7969930299079227113608) (lf 12349300792) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 13429788191944442740780) (lf 134153572876356) (lf 13429788191944442740780) (lf 13429788191944442740780))) (node (node (lf 3154370575) (lf 819747502097350696) (lf 3154370575) (lf 3154370575)) (node (lf 9002857884217955877012) (lf 7379481350381815316524) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 16309215443) (lf 1130538759554515012) (lf 16309215443) (lf 16309215443)) (node (lf 135805928128694) (lf 7969930296323065118788) (lf 135805928128694) (lf 135805928128694))) (node (node (lf 12416376969) (lf 864791188510081078) (lf 12416376969) (lf 12416376969)) (node (lf 2056363) (lf 7896071253637961613364) (lf 2056363) (lf 2056363)) (node (lf 1810635) (lf 7305793433487435923464) (lf 1810635) (lf 1810635)) (lf 3326231)) (node (node (lf 30239724216359) (lf 6715371533333206204444) (lf 30239724216359) (lf 30239724216359)) (node (lf 11953940561512800755778) (lf 140754333794312) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 1925283) (lf 134149948997646) (lf 1925283) (lf 1925283)) (lf 3342661))) (node (node (node (lf 11208351879) (lf 819740898585133084) (lf 11208351879) (lf 11208351879)) (node (lf 16040452263) (lf 7379562407478526738462) (lf 16040452263) (lf 16040452263)) (node (lf 100344827939109294114947140) (lf 16375832692) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 909415) (lf 17181573200) (lf 909415) (lf 909415))) (node (node (lf 149538950201352) (lf 819749701120606252) (lf 149538950201352) (lf 149538950201352)) (node (lf 135801968320663) (lf 7379562415175108132908) (lf 135801968320663) (lf 135801968320663)) (node (lf 1098999269854576788) (lf 1130534362313244752) (lf 1098999269854576788) (lf 1098999269854576788)) (node (lf 1693417238545760312) (lf 8781623065464292442182) (lf 1693417238545760312) (lf 1693417238545760312))) (node (node (lf 1302683) (lf 918839882200670272) (lf 1302683) (lf 1302683)) (node (lf 16980123837) (lf 8265042165009354391606) (lf 16980123837) (lf 16980123837)) (node (lf 8389369933) (lf 78074720927756) (lf 8389369933) (lf 8389369933)) (lf 3309861)) (node (node (lf 57727112241189) (lf 7379481341585722294300) (lf 57727112241189) (lf 57727112241189)) (node (lf 1035945575462789314) (lf 1130533258238197772) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 15638241445) (lf 118757188632596) (lf 15638241445) (lf 15638241445)) (lf 3424599)))) (node (node (node (node (lf 1204359) (lf 3309923) (lf 1204359) (lf 1204359)) (node (lf 15637749925) (lf 9298023790048298139676) (lf 15637749925) (lf 15637749925)) (node (lf 48933166948361) (lf 9932333076) (lf 48933166948361) (lf 48933166948361)) (node (lf 16577847527) (lf 114360215797796) (lf 16577847527) (lf 16577847527))) (node (node (lf 13624254603) (lf 1135014318951071772) (lf 13624254603) (lf 13624254603)) (node (lf 16308936883) (lf 7084333443002902364200) (lf 16308936883) (lf 16308936883)) (node (lf 8707854109071898083468) (lf 1044926383417786406) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 7986913395) (lf 8560172045895129923620) (lf 7986913395) (lf 7986913395))) (node (node (lf 12147925125) (lf 819750800632234030) (lf 12147925125) (lf 12147925125)) (node (lf 101717107974313) (lf 8264952088618760306734) (lf 101717107974313) (lf 101717107974313)) (node (lf 9076798002144061571270) (lf 1130538762373087342) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 210014640652350)) (node (node (lf 999886538786652302) (lf 963882476215304259) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 12953575599) (lf 9298167929425630068808) (lf 12953575599) (lf 12953575599)) (node (lf 193520556802128) (lf 7305649320498383061004) (lf 193520556802128) (lf 193520556802128)) (lf 3391797))) (node (node (node (lf 2483200005) (lf 3375485) (lf 2483200005) (lf 2483200005)) (node (lf 8633859947400709554314) (lf 8264898036627138740254) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 119310502125705) (lf 1130512368188047382) (lf 119310502125705) (lf 119310502125705)) (node (lf 7315742763) (lf 114361557975096) (lf 7315742763) (lf 7315742763))) (node (node (lf 112711552966797) (lf 963857187447791646) (lf 112711552966797) (lf 112711552966797)) (node (lf 101716973740197) (lf 7896107275837910876200) (lf 101716973740197) (lf 101716973740197)) (node (lf 6510223433) (lf 1107986671322202139) (lf 6510223433) (lf 6510223433)) (node (lf 1135041812513980596) (lf 7969930289725995352120) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 14429708439) (lf 900818886352986164) (lf 14429708439) (lf 14429708439)) (node (lf 417835) (lf 7896125293534955274286) (lf 417835) (lf 417835)) (node (lf 14564384969) (lf 107761266884616) (lf 14564384969) (lf 14564384969)) (lf 3211529)) (node (node (lf 88253503491431971867082756) (lf 6198817663272125448220) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 17248559293) (lf 1130511267736879112) (lf 17248559293) (lf 17248559293)) (node (lf 106994141370981130044981282) (lf 1153051256375050252) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3375425))) (node (node (node (lf 2617319431) (lf 711654507528044572) (lf 2617319431) (lf 2617319431)) (node (lf 130303739076749) (lf 8264925058224903012382) (lf 130303739076749) (lf 130303739076749)) (node (lf 1663051) (lf 16845930564) (lf 1663051) (lf 1663051)) (node (lf 139104127639757) (lf 118760544075846) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 86871016292486) (lf 900827139132686376) (lf 86871016292486) (lf 86871016292486)) (node (lf 31339772698647) (lf 9297942734051098345516) (lf 31339772698647) (lf 31339772698647)) (node (lf 14832836805) (lf 1130522267014070342) (lf 14832836805) (lf 14832836805)) (node (lf 7986913385) (lf 8560262135479863541828) (lf 7986913385) (lf 7986913385))) (node (node (lf 14563844233) (lf 963870386754863158) (lf 14563844233) (lf 14563844233)) (node (lf 4362575925) (lf 7896107282434980642868) (lf 4362575925) (lf 4362575925)) (node (lf 1827019) (lf 1153029265873731592) (lf 1827019) (lf 1827019)) (lf 3473693)) (node (node (lf 88859811120685952352403462) (lf 9297915703657241051164) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 11953940561512599404548) (lf 16845471756) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 7315726437) (lf 6789140487533087719438) (lf 7315726437) (lf 7315726437)) (lf 3293511))) (node (node (node (lf 13356032135) (lf 878307490923020316) (lf 13356032135) (lf 13356032135)) (node (lf 12953444525) (lf 9298023791147809767454) (lf 12953444525) (lf 12953444525)) (node (lf 100344827939107644646129676) (lf 16846340214) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1958125) (lf 17181638744) (lf 1958125) (lf 1958125))) (node (node (lf 12013707411) (lf 878307491996762156) (lf 12013707411) (lf 12013707411)) (node (lf 9076626847213796245654) (lf 9298023798844391161900) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 48934106488855) (lf 1044953871208480856) (lf 48934106488855) (lf 48934106488855)) (node (lf 2072701) (lf 1153049061244076102) (lf 2072701) (lf 2072701))) (node (node (lf 10478020865789331144716) (lf 963877535526600768) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 12684992669) (lf 9298122883533751631926) (lf 12684992669) (lf 12684992669)) (node (lf 15101305037) (lf 81373255860236) (lf 15101305037) (lf 15101305037)) (lf 3309863)) (node (node (lf 31338833158153) (lf 9297942725255005323292) (lf 31338833158153) (lf 31338833158153)) (node (lf 1035945575395639430) (lf 140747891376140) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16443547845) (lf 17181081620) (lf 16443547845) (lf 16443547845)) (lf 3391835))))) (node (node (node (node (node (lf 548869) (lf 3318163) (lf 548869) (lf 548869)) (node (lf 10920940896786378440740) (lf 8264952078723155656732) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 40136939708425) (lf 1130504671069667342) (lf 40136939708425) (lf 40136939708425)) (node (lf 7047274567) (lf 135249997512726) (lf 7047274567) (lf 7047274567))) (node (node (lf 11342520455) (lf 918820090991370268) (lf 11342520455) (lf 11342520455)) (node (lf 12953428137) (lf 8265060166213724373022) (lf 12953428137) (lf 12953428137)) (node (lf 112713566560397) (lf 1130504672546062372) (lf 112713566560397) (lf 112713566560397)) (node (lf 17248919785) (lf 135255768875116) (lf 17248919785) (lf 17248919785))) (node (node (lf 10182836931262867980292) (lf 918841537910636588) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 31339772813353) (lf 7896125292435443646508) (lf 31339772813353) (lf 31339772813353)) (node (lf 12618104419007622332438) (lf 1130538760896692312) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 139104664527037) (lf 8707908152260916215888) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 846763051944411276) (lf 1135012670153392192) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 4362592311) (lf 9298059838636526469184) (lf 4362592311) (lf 4362592311)) (node (lf 1810589) (lf 101164465455116) (lf 1810589) (lf 1810589)) (lf 3326251))) (node (node (node (lf 1597579) (lf 3178861) (lf 1597579) (lf 1597579)) (node (lf 15637749897) (lf 7896125283639350624284) (lf 15637749897) (lf 15637749897)) (node (lf 57730333745161) (lf 1130512368053829652) (lf 57730333745161) (lf 57730333745161)) (node (lf 15503777959) (lf 17181212708) (lf 15503777959) (lf 15503777959))) (node (node (lf 1946263563) (lf 810737553727979550) (lf 1946263563) (lf 1946263563)) (node (lf 31339638579237) (lf 8264952085320225423400) (lf 31339638579237) (lf 31339638579237)) (node (lf 1504246260973486094) (lf 1130538757541249062) (lf 1504246260973486094) (lf 1504246260973486094)) (node (lf 9224480056519836713138) (lf 9002902910864219226148) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 12147990677) (lf 918829986596020270) (lf 12147990677) (lf 12147990677)) (node (lf 12953526453) (lf 8264961095818015064110) (lf 12953526453) (lf 12953526453)) (node (lf 9076798001593970114710) (lf 76974940848136) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 141304157438144)) (node (node (lf 303139) (lf 1135019264605519939) (lf 303139) (lf 303139)) (node (lf 864796144030826654) (lf 137997836312584) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 123709890961617) (lf 7674593209172499939340) (lf 123709890961617) (lf 123709890961617)) (lf 3408183))) (node (node (node (lf 11074084997) (lf 3506557) (lf 11074084997) (lf 11074084997)) (node (lf 59926403915789) (lf 7379472335485979164702) (lf 59926403915789) (lf 59926403915789)) (node (lf 128107668906181) (lf 1130537656955863062) (lf 128107668906181) (lf 128107668906181)) (node (lf 59930564993069) (lf 134152767569976) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 7527046286980775231620) (lf 1134996726899245086) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 134702591025317) (lf 9298077839840896450600) (lf 134702591025317) (lf 134702591025317)) (node (lf 123159329734856) (lf 1130517868833275972) (lf 123159329734856) (lf 123159329734856)) (node (lf 7986667575) (lf 9076897063737167347768) (lf 7986667575) (lf 7986667575))) (node (node (lf 118208171532435) (lf 1008905283517022260) (lf 118208171532435) (lf 118208171532435)) (node (lf 1548443) (lf 9298167915131978907694) (lf 1548443) (lf 1548443)) (node (lf 761939) (lf 129751499767816) (lf 761939) (lf 761939)) (lf 3457297)) (node (node (lf 99517413499013) (lf 7084261378811794538524) (lf 99517413499013) (lf 99517413499013)) (node (lf 614467) (lf 1130522262853320712) (lf 614467) (lf 614467)) (node (lf 1876131) (lf 107761669537806) (lf 1876131) (lf 1876131)) (lf 3522881))) (node (node (node (lf 4764917767) (lf 783715955829489692) (lf 4764917767) (lf 4764917767)) (node (lf 11142112669538808283150) (lf 7527082316872943042590) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 1053954476615417994) (lf 14496235547) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 16980484269) (lf 17181491270) (lf 16980484269) (lf 16980484269))) (node (node (lf 1006739465) (lf 1008898686447255592) (lf 1006739465) (lf 1006739465)) (node (lf 65424633159703) (lf 9297969755648862617644) (lf 65424633159703) (lf 65424633159703)) (node (lf 14832672917) (lf 1130538759688732742) (lf 14832672917) (lf 14832672917)) (node (lf 7986683961) (lf 1153051260133146692) (lf 7986683961) (lf 7986683961))) (node (node (lf 118759605059732) (lf 1008913531129298998) (lf 118759605059732) (lf 118759605059732)) (node (lf 4094074909) (lf 8265105214304626065460) (lf 4094074909) (lf 4094074909)) (node (lf 2056395) (lf 7969930263337716285448) (lf 2056395) (lf 2056395)) (lf 3440927)) (node (node (lf 8486322024707362447522) (lf 7527046286976412385308) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 13758931077) (lf 1130511268005314572) (lf 13758931077) (lf 13758931077)) (node (lf 7315693637) (lf 7969876223440722624526) (lf 7315693637) (lf 7315693637)) (lf 3490125)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3473761) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 92919941079177) (lf 7896026204447548293148) (lf 92919941079177) (lf 92919941079177)) (node (lf 57730333745223) (lf 1130531059349127182) (lf 57730333745223) (lf 57730333745223)) (node (lf 7986798663) (lf 7969930271034297679894) (lf 7986798663) (lf 7986798663))) (node (node (lf 13490266249) (lf 963877533110681628) (lf 13490266249) (lf 13490266249)) (node (lf 105564794618024) (lf 9298167906335885885470) (lf 105564794618024) (lf 105564794618024)) (node (lf 121509793800333) (lf 1130534359360454692) (lf 121509793800333) (lf 121509793800333)) (node (lf 2105581) (lf 135256305746036) (lf 2105581) (lf 2105581))) (node (node (lf 1220755) (lf 1008900885470511148) (lf 1220755) (lf 1220755)) (node (lf 3825655849) (lf 9298122878036193493036) (lf 3825655849) (lf 3825655849)) (node (lf 135804250415303) (lf 1130537662458789992) (lf 135804250415303) (lf 135804250415303)) (node (lf 9445872513899808129212) (lf 1153056758496673872) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 8117414155484147122316) (lf 918844288233209928) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 4228309039) (lf 8265105220901695832128) (lf 4228309039) (lf 4228309039)) (node (lf 15101321431) (lf 118756651761676) (lf 15101321431) (lf 15101321431)) (lf 3457325))) (node (node (node (lf 872488965) (lf 3285391) (lf 872488965) (lf 872488965)) (node (lf 3154485291) (lf 9298122869240100470812) (lf 3154485291) (lf 3154485291)) (node (lf 119310502125765) (lf 1130533258775068692) (lf 119310502125765) (lf 119310502125765)) (node (lf 7047258185) (lf 118758396592166) (lf 7047258185) (lf 7047258185))) (node (node (lf 5167751181) (lf 864780749256523806) (lf 5167751181) (lf 5167751181)) (node (lf 31339638464533) (lf 8264961092519480180776) (lf 31339638464533) (lf 31339638464533)) (node (lf 6510223437) (lf 1130517868027969592) (lf 6510223437) (lf 6510223437)) (node (lf 68727329415221) (lf 9076870031144286797860) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 10256632915856606773254) (lf 1008913530592428078) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 516157) (lf 7896071250339426730030) (lf 516157) (lf 516157)) (node (lf 5973401673) (lf 8559928836122088685576) (lf 5973401673) (lf 5973401673)) (lf 3260675)) (node (node (lf 1351843) (lf 1008923977362178134) (lf 1351843) (lf 1351843)) (node (lf 1441187619047702584) (lf 1130485978969063432) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 9445746397716005191888) (lf 9076626823570268815372) (lf 9445746397716005191888) (lf 9445746397716005191888)) (lf 3359035))) (node (node (node (lf 13221601413) (lf 3408255) (lf 13221601413) (lf 13221601413)) (node (lf 11068532865973856059404) (lf 9297933719155262193694) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 128107132035209) (lf 11140382747) (lf 128107132035209) (lf 128107132035209)) (node (lf 13429788191944845590572) (lf 114362363281476) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 3154370575) (lf 878296496611885096) (lf 3154370575) (lf 3154370575)) (node (lf 9002857885867424759972) (lf 6641611587432091074604) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1761491) (lf 1130533261996294212) (lf 1761491) (lf 1761491)) (node (lf 135805189939383) (lf 8560181070686570725444) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 7896026205551422750854) (lf 1135006070465912884) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 2056383) (lf 9297978767246163886132) (lf 2056383) (lf 2056383)) (node (lf 1558296054108602394) (lf 1153011673687425032) (lf 1558296054108602394) (lf 1558296054108602394)) (lf 3277077)) (node (node (lf 8412526037914533249156) (lf 8264852999531353325596) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1663171) (lf 1130534357481406472) (lf 1663171) (lf 1663171)) (node (lf 1892515) (lf 127552879132686) (lf 1892515) (lf 1892515)) (lf 3227973))) (node (node (node (lf 11208302727) (lf 810733699330375708) (lf 11208302727) (lf 11208302727)) (node (lf 11745452175) (lf 7084369466302363254814) (lf 11745452175) (lf 11745452175)) (node (lf 59928820162573) (lf 16846225512) (lf 59928820162573) (lf 59928820162573)) (node (lf 1957999) (lf 130855843250256) (lf 1957999) (lf 1957999))) (node (node (lf 149534520999944) (lf 1135014319756378152) (lf 149534520999944) (lf 149534520999944)) (node (lf 105015777091751) (lf 7896026213243641315372) (lf 105015777091751) (lf 105015777091751)) (node (lf 1098999269854691476) (lf 1044949473161969744) (lf 1098999269854691476) (lf 1098999269854691476)) (node (lf 7047159865) (lf 9076734941847163109446) (lf 7047159865) (lf 7047159865))) (node (node (lf 237595) (lf 900825483422752832) (lf 237595) (lf 237595)) (node (lf 8389107741) (lf 8265006136212335362102) (lf 8389107741) (lf 8389107741)) (node (lf 6510321741) (lf 8560262102494514708488) (lf 6510321741) (lf 6510321741)) (lf 3195173)) (node (node (lf 1384489) (lf 6641611578635998052380) (lf 1384489) (lf 1384489)) (node (lf 98531217821732469624815622) (lf 972862741059141644) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 6778560549) (lf 9076897040647423164430) (lf 6778560549) (lf 6778560549)) (lf 3539279)))) (node (node (node (node (lf 1335429) (lf 3162467) (lf 1335429) (lf 1335429)) (node (lf 101716168335497) (lf 7527136358968959959068) (lf 101716168335497) (lf 101716168335497)) (node (lf 57729796874309) (lf 1130537656418992142) (lf 57729796874309) (lf 57729796874309)) (node (lf 16577798375) (lf 91270471270436) (lf 16577798375) (lf 16577798375))) (node (node (lf 2885787659) (lf 1008913529384468508) (lf 2885787659) (lf 2885787659)) (node (lf 7717969971) (lf 7527046293573482151976) (lf 7717969971) (lf 7717969971)) (node (lf 8707800064226900869260) (lf 1130511269750145062) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1908945) (lf 9002839860469435924516) (lf 1908945) (lf 1908945))) (node (node (lf 10537312389) (lf 1135001672419401772) (lf 10537312389) (lf 10537312389)) (node (lf 4362543145) (lf 7379508373079091216430) (lf 4362543145) (lf 4362543145)) (node (lf 135804116164759) (lf 1130537662727225452) (lf 135804116164759) (lf 135804116164759)) (lf 210014640652350)) (node (node (lf 1288063580369010702) (lf 1135017068199903304) (lf 1288063580369010702) (lf 1288063580369010702)) (node (lf 516143) (lf 9298077857433082495048) (lf 516143) (lf 516143)) (node (lf 1585320401323098192) (lf 134149814779916) (lf 1585320401323098192) (lf 1585320401323098192)) (lf 3408175))) (node (node (node (lf 1409392645) (lf 3449251) (lf 1409392645) (lf 1409392645)) (node (lf 11745468587) (lf 7379454321087469649950) (lf 11745468587) (lf 11745468587)) (node (lf 128107132035271) (lf 1130494776001740822) (lf 128107132035271) (lf 128107132035271)) (node (lf 15638012073) (lf 17181229094) (lf 15638012073) (lf 15638012073))) (node (node (lf 95118293049477) (lf 900827138461597726) (lf 95118293049477) (lf 95118293049477)) (node (lf 93089501971846011145191444) (lf 8265006128515753967656) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 794705) (lf 1130533261190987832) (lf 794705) (lf 794705)) (node (lf 16980549875) (lf 1153022670817132582) (lf 16980549875) (lf 16980549875))) (node (node (lf 14429642899) (lf 864790095440904244) (lf 14429642899) (lf 14429642899)) (node (lf 516147) (lf 7896107279136445759534) (lf 516147) (lf 516147)) (node (lf 1777879) (lf 90169080578056) (lf 1777879) (lf 1777879)) (lf 3514795)) (node (node (lf 1351717) (lf 1135030262339436640) (lf 1351717) (lf 1351717)) (node (lf 12953575609) (lf 1130494775062216712) (lf 12953575609) (lf 12953575609)) (node (lf 1153045214564909264) (lf 8560226075896518934540) (lf 1153045214564909264) (lf 1153045214564909264)) (lf 3506491))) (node (node (node (lf 1105927) (lf 3539327) (lf 1105927) (lf 1105927)) (node (lf 11611185293) (lf 7379481342685233922078) (lf 11611185293) (lf 11611185293)) (node (lf 8560226109437932765320) (lf 16845832248) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16980484331) (lf 135253084520516) (lf 16980484331) (lf 16980484331))) (node (node (lf 96217938911371) (lf 878301994170105896) (lf 96217938911371) (lf 96217938911371)) (node (lf 9002857885867424645268) (lf 7527055302971760164908) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 14430134419) (lf 140754334285892) (lf 14430134419) (lf 14430134419)) (node (lf 1112522164304265398) (lf 8560226106682844512324) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 14563860617) (lf 878307492667850806) (lf 14563860617) (lf 14563860617)) (node (lf 2056347) (lf 8265006135112823734324) (lf 2056347) (lf 2056347)) (node (lf 2056413) (lf 7674728314962298044424) (lf 2056413) (lf 2056413)) (lf 3375389)) (node (node (lf 88859811120685952419553314) (lf 7084306414808068325404) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 11953832472922519257092) (lf 1130481581190922252) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 1990851) (lf 135249460641806) (lf 1990851) (lf 1990851)) (lf 3162439))) (node (node (node (lf 13355835527) (lf 864776894657355804) (lf 13355835527) (lf 13355835527)) (node (lf 12819226767) (lf 7527136360068471586846) (lf 12819226767) (lf 12819226767)) (node (lf 100344237589254090412032012) (lf 16846323828) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 7449927727) (lf 127557845188696) (lf 7449927727) (lf 7449927727))) (node (node (lf 149538950184968) (lf 864785690750451747) (lf 149538950184968) (lf 149538950184968)) (node (lf 7010591510958326464662) (lf 7527136367765052981292) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1761367) (lf 1130537660848177232) (lf 1761367) (lf 1761367)) (node (lf 2072827) (lf 9076770970644182138950) (lf 2072827) (lf 2072827))) (node (node (lf 1269907) (lf 918841539252813888) (lf 1269907) (lf 1269907)) (node (lf 12685058221) (lf 9298059833138968330294) (lf 12685058221) (lf 12685058221)) (node (lf 6241755165) (lf 6124958620587021942796) (lf 6241755165) (lf 6241755165)) (lf 3162407)) (node (node (lf 31338833174537) (lf 7527055294175667142684) (lf 31338833174537) (lf 31338833174537)) (node (lf 963880284776317062) (lf 1130534357749841932) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 16443613413) (lf 127553281785876) (lf 16443613413) (lf 16443613413)) (lf 3473751)))) (node (node (node (node (lf 1335431) (lf 3342691) (lf 1335431) (lf 1335431)) (node (lf 101716168319113) (lf 7527172387765978988572) (lf 101716168319113) (lf 101716168319113)) (node (lf 57729259970569) (lf 16845537300) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040911047) (lf 118758262374436) (lf 16040911047) (lf 16040911047))) (node (node (lf 11476787339) (lf 756694358199435294) (lf 11476787339) (lf 11476787339)) (node (lf 12282388627) (lf 7379481348182792060968) (lf 12282388627) (lf 12282388627)) (node (lf 7449747527) (lf 1130531060959739942) (lf 7449747527) (lf 7449747527)) (node (lf 7986896947) (lf 9076680879959936892964) (lf 7986896947) (lf 7986896947))) (node (node (lf 1220741) (lf 864786790262095907) (lf 1220741) (lf 1220741)) (node (lf 12416639157) (lf 9297969756748374245422) (lf 12416639157) (lf 12416639157)) (node (lf 8191327264458147414166) (lf 140754334629998) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 17249050849)) (node (node (lf 999903581552459926) (lf 1008918477656555596) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 12953575583) (lf 8265105227498765598796) (lf 12953575583) (lf 12953575583)) (node (lf 193520556769360) (lf 7969732107153134878732) (lf 193520556769360) (lf 193520556769360)) (lf 3424565))) (node (node (node (lf 4630683653) (lf 3391869) (lf 4630683653) (lf 4630683653)) (node (lf 1417261) (lf 9297915704756752678942) (lf 1417261) (lf 1417261)) (node (lf 128106595147913) (lf 1130517865746268182) (lf 128106595147913) (lf 128106595147913)) (node (lf 7449960491) (lf 118759604551736) (lf 7449960491) (lf 7449960491))) (node (node (lf 774704907278172292) (lf 963877533244899358) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 134702322573477) (lf 8265042157312772997160) (lf 134702322573477) (lf 134702322573477)) (node (lf 123709085556937) (lf 1130538758749208632) (lf 123709085556937) (lf 123709085556937)) (node (lf 2023543) (lf 8560226100085774745656) (lf 2023543) (lf 2023543))) (node (node (lf 12282159239) (lf 918833285130903604) (lf 12282159239) (lf 12282159239)) (node (lf 11584834534455200006170) (lf 8265060175009817395246) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 15101272265) (lf 108860778528776) (lf 15101272265) (lf 15101272265)) (lf 3293449)) (node (node (lf 88255274378863047984037892) (lf 6346391615862070296604) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 17248559289) (lf 1130512367248523272) (lf 17248559289) (lf 17248559289)) (node (lf 1892581) (lf 82472901722126) (lf 1892581) (lf 1892581)) (lf 3408193))) (node (node (node (lf 4764803079) (lf 878288799225069596) (lf 4764803079) (lf 4764803079)) (node (lf 8707709974640019669132) (lf 9297942726354516951070) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 630859) (lf 13288824902) (lf 630859) (lf 630859)) (node (lf 16980484325) (lf 127556637229126) (lf 16980484325) (lf 16980484325))) (node (node (lf 95667109314694) (lf 918826693899681832) (lf 95667109314694) (lf 95667109314694)) (node (lf 65424767508519) (lf 7084360466799689891884) (lf 65424767508519) (lf 65424767508519)) (node (lf 16443482329) (lf 1130531063107223622) (lf 16443482329) (lf 16443482329)) (node (lf 7986913369) (lf 8781623064364780814404) (lf 7986913369) (lf 7986913369))) (node (node (lf 14564139157) (lf 963870381587324982) (lf 14564139157) (lf 14564139157)) (node (lf 4362575917) (lf 8265042163909842763828) (lf 4362575917) (lf 4362575917)) (node (lf 2056415) (lf 7674737322161552801800) (lf 2056415) (lf 2056415)) (lf 3490077)) (node (node (lf 100617059377319) (lf 6420241642551826022428) (lf 100617059377319) (lf 100617059377319)) (node (lf 13758963909) (lf 1130494775330652172) (lf 13758963909) (lf 13758963909)) (node (lf 7852597349) (lf 6789149494732342476814) (lf 7852597349) (lf 7852597349)) (lf 3457353))) (node (node (node (lf 1122313) (lf 900809546141335580) (lf 1122313) (lf 1122313)) (node (lf 1433773) (lf 7527172388865490616350) (lf 1433773) (lf 1433773)) (node (lf 100344827939109294114897932) (lf 2097179) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1958121) (lf 129757942218856) (lf 1958121) (lf 1958121))) (node (node (lf 7748434236364146507923) (lf 900814494413422636) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9076653869361651826838) (lf 7527172396562072010796) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 65426915254295) (lf 1130531064315183192) (lf 65426915254295) (lf 65426915254295)) (node (lf 1711436585662906428) (lf 8560262142076933308496) (lf 1711436585662906428) (lf 1711436585662906428))) (node (node (lf 10478164998020038606868) (lf 1008911876090232867) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 16980091053) (lf 9298167919530025418806) (lf 16980091053) (lf 16980091053)) (node (lf 16980386013) (lf 7231790286609372577804) (lf 16980386013) (lf 16980386013)) (lf 3326247)) (node (node (lf 57728185999397) (lf 7084360458003596869660) (lf 57728185999397) (lf 57728185999397)) (node (lf 1646665) (lf 140754333827084) (lf 1646665) (lf 1646665)) (node (lf 16443547813) (lf 91269531746326) (lf 16443547813) (lf 16443547813)) (lf 3440987))))) (node (node (node (node (node (lf 548871) (lf 3375457) (lf 548871) (lf 548871)) (node (lf 10920940896786378424328) (lf 9297969746852769595420) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 48933703852103) (lf 1130511268139532302) (lf 48933703852103) (lf 48933703852103)) (node (lf 7047274535) (lf 7305658333195195957270) (lf 7047274535) (lf 7047274535))) (node (node (lf 13490004103) (lf 918841536836894748) (lf 13490004103) (lf 13490004103)) (node (lf 1417385) (lf 9298077834343338311710) (lf 1417385) (lf 1417385)) (node (lf 130306155323589) (lf 891802896575283236) (lf 130306155323589) (lf 130306155323589)) (node (lf 15906709713) (lf 17181802604) (lf 15906709713) (lf 15906709713))) (node (node (lf 1243022085866012676) (lf 963864889196724268) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 3825655861) (lf 8265060173910305767468) (lf 3825655861) (lf 3825655861)) (node (lf 119311441748167) (lf 140754334449752) (lf 119311441748167) (lf 119311441748167)) (node (lf 9445872513900345131228) (lf 9003056057440805912656) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 990878240020267148) (lf 1135012667535679552) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 4362592303) (lf 7896125303430559924288) (lf 4362592303) (lf 4362592303)) (node (lf 16980353229) (lf 107761535320076) (lf 16980353229) (lf 16980353229)) (lf 3375405))) (node (node (node (lf 1597587) (lf 3244397) (lf 1597587) (lf 1597587)) (node (lf 128105521160329) (lf 8265060165114212745244) (lf 128105521160329) (lf 128105521160329)) (node (lf 99135754527527676485877768) (lf 1130517865612050452) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 9076870068535266164902) (lf 101166210285606) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 24740957888523) (lf 878300893987373086) (lf 24740957888523) (lf 24740957888523)) (node (lf 31339638579221) (lf 9297969753449839362088) (lf 31339638579221) (lf 31339638579221)) (node (lf 1504262754050588686) (lf 140754334040102) (lf 1504262754050588686) (lf 1504262754050588686)) (node (lf 2007157) (lf 9076689887159191650340) (lf 2007157) (lf 2007157))) (node (node (lf 12147925125) (lf 963865983540813870) (lf 12147925125) (lf 12147925125)) (node (lf 12416622761) (lf 9297978763947629002798) (lf 12416622761) (lf 12416622761)) (node (lf 1777753) (lf 8559919828922833928200) (lf 1777753) (lf 1777753)) (lf 3187075)) (node (node (lf 319523) (lf 1135019269370642508) (lf 319523) (lf 319523)) (node (lf 1581121) (lf 1130480481410842632) (lf 1581121) (lf 1581121)) (node (lf 141302345474265) (lf 9076545758776975998988) (lf 141302345474265) (lf 141302345474265)) (lf 3424567))) (node (node (node (lf 13221568645) (lf 3539325) (lf 13221568645) (lf 13221568645)) (node (lf 11068316684945203691532) (lf 7527046288075924013086) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 119310502109321) (lf 1130538756467507222) (lf 119310502109321) (lf 119310502109321)) (node (lf 59930162339885) (lf 135252279214136) (lf 59930162339885) (lf 59930162339885))) (node (node (lf 918828892453707908) (lf 1134993975838007326) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 134702859460773) (lf 8265105207707556298792) (lf 134702859460773) (lf 134702859460773)) (node (lf 1728595) (lf 972885282054144068) (lf 1728595) (lf 1728595)) (node (lf 7986896951) (lf 1153056756886061112) (lf 7986896951) (lf 7986896951))) (node (node (lf 100615985488007) (lf 1008905279020490804) (lf 100615985488007) (lf 100615985488007)) (node (lf 2056381) (lf 7084369478396991160372) (lf 2056381) (lf 2056381)) (node (lf 761931) (lf 135249057988616) (lf 761931) (lf 761931)) (lf 3490065)) (node (node (lf 6641602578041397330052) (lf 7379409283991684235292) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 680003) (lf 1044920334828765192) (lf 680003) (lf 680003)) (node (lf 1925351) (lf 108861181181966) (lf 1925351) (lf 1925351)) (lf 3547567))) (node (node (node (lf 4765048839) (lf 783712101566103580) (lf 4765048839) (lf 4765048839)) (node (lf 11142328850567594852366) (lf 7896017198347805163550) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 1679437) (lf 14496784472) (lf 1679437) (lf 1679437)) (node (lf 15906480301) (lf 118761215164496) (lf 15906480301) (lf 15906480301))) (node (node (lf 5435940877) (lf 1008898681950724136) (lf 5435940877) (lf 5435940877)) (node (lf 93696104730989123407855654) (lf 7084369473998944649260) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 16443285653) (lf 140754334302278) (lf 16443285653) (lf 16443285653)) (node (lf 7852597337) (lf 7969930297422576746566) (lf 7852597337) (lf 7852597337))) (node (node (lf 972878684649324680) (lf 1135007172595253302) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 8389107765) (lf 9298167918430513791028) (lf 8389107765) (lf 8389107765)) (node (lf 1663131) (lf 8560226073697495678984) (lf 1663131) (lf 1663131)) (lf 3473695)) (node (node (lf 8486285992611741450374) (lf 7895981168451274506268) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 8412634141899923931268) (lf 1130512367516958732) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7315693605) (lf 7969885230639977381902) (lf 7315693605) (lf 7315693605)) (lf 3359055)))) (node (node (node (node (lf 1106053) (lf 3490145) (lf 1106053) (lf 1106053)) (node (lf 12416524455) (lf 8264961085922410414108) (lf 12416524455) (lf 12416524455)) (node (lf 48933166964745) (lf 1130533258372415502) (lf 48933166964745) (lf 48933166964745)) (node (lf 7986798631) (lf 9076734915458884042774) (lf 7986798631) (lf 7986798631))) (node (node (lf 900812293645844612) (lf 1008892084880695324) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 1466419) (lf 6715389554328785485864) (lf 1466419) (lf 1466419)) (node (lf 130305886822541) (lf 1130538757407031332) (lf 130305886822541) (lf 130305886822541)) (node (lf 1941713) (lf 17181868148) (lf 1941713) (lf 1941713))) (node (node (lf 99516339626131) (lf 1008900880973979692) (lf 99516339626131) (lf 99516339626131)) (node (lf 35737953542185) (lf 9298167914032467279916) (lf 35737953542185) (lf 35737953542185)) (node (lf 119311441649815) (lf 1130538761970434152) (lf 119311441649815) (lf 119311441649815)) (node (lf 9335178535360133824700) (lf 9076843038133824847960) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 1302559) (lf 963880277192015939) (lf 1302559) (lf 1302559)) (node (lf 4228309023) (lf 9298122889031309770816) (lf 4228309023) (lf 4228309023)) (node (lf 15101321375) (lf 127552744914956) (lf 15101321375) (lf 15101321375)) (lf 3506477))) (node (node (node (lf 1409359877) (lf 3482023) (lf 1409359877) (lf 1409359877)) (node (lf 3154468875) (lf 9298167905236374257692) (lf 3154468875) (lf 3154468875)) (node (lf 128106595147973) (lf 1130538756333289492) (lf 128106595147973) (lf 128106595147973)) (node (lf 7047028777) (lf 127554489745446) (lf 7047028777) (lf 7047028777))) (node (node (lf 42334217805837) (lf 864777994370547742) (lf 42334217805837) (lf 42334217805837)) (node (lf 64325255864357) (lf 9297978760649094119464) (lf 64325255864357) (lf 64325255864357)) (node (lf 663629) (lf 1130522266074546232) (lf 663629) (lf 663629)) (node (lf 8389566517) (lf 7674674288259443916838) (lf 8389566517) (lf 8389566517))) (node (node (lf 10256777044238822162438) (lf 1135002774548742190) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 499763) (lf 8265006131814288850990) (lf 499763) (lf 499763)) (node (lf 6510288969) (lf 1152999579059339272) (lf 6510288969) (lf 6510288969)) (lf 3326211)) (node (node (lf 1368227) (lf 1135024764781297750) (lf 1368227) (lf 1368227)) (node (lf 175926223028284) (lf 16845438984) (lf 175926223028284) (lf 175926223028284)) (node (lf 1013431976714764496) (lf 1153022669072302092) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3391803))) (node (node (node (lf 11074183301) (lf 3441023) (lf 11074183301) (lf 11074183301)) (node (lf 11068532865973856010252) (lf 6641611579735509680158) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 128107668906121) (lf 11141341222) (lf 128107668906121) (lf 128107668906121)) (node (lf 13429720636300764741676) (lf 118760409858116) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 253967) (lf 783718705078321192) (lf 253967) (lf 253967)) (node (lf 9002857885867424759956) (lf 6715398563727063498796) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1990867) (lf 1130534361507938372) (lf 1990867) (lf 1990867)) (node (lf 135805928259798) (lf 9076689904751377694788) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 10134659209) (lf 1135014320561684532) (lf 10134659209) (lf 10134659209)) (node (lf 1466539) (lf 7379562419573154644020) (lf 1466539) (lf 1466539)) (node (lf 1827037) (lf 7305658325498614562824) (lf 1827037) (lf 1827037)) (lf 3211543)) (node (node (lf 8412526040113556504708) (lf 9297870667660967264284) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1728707) (lf 1130537656016338952) (lf 1728707) (lf 1728707)) (node (lf 1990891) (lf 129751902421006) (lf 1990891) (lf 1990891)) (lf 3260741))) (node (node (node (lf 13355786375) (lf 878300893853155356) (lf 13355786375) (lf 13355786375)) (node (lf 12819226791) (lf 7379517371482252951582) (lf 12819226791) (lf 12819226791)) (node (lf 59929625468997) (lf 16846258284) (lf 59929625468997) (lf 59929625468997)) (node (lf 909419) (lf 134154378182736) (lf 909419) (lf 909419))) (node (node (lf 1225023080049508360) (lf 783720904101576748) (lf 1225023080049508360) (lf 1225023080049508360)) (node (lf 101717107859607) (lf 8264961094718503436332) (lf 101717107859607) (lf 101717107859607)) (node (lf 1098997070428668052) (lf 1130531063778312272) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 1693418338862825560) (lf 1153035867104346182) (lf 1693418338862825560) (lf 1693418338862825560))) (node (node (lf 253979) (lf 900827140743299136) (lf 253979) (lf 253979)) (node (lf 12953559221) (lf 7527172402059630149686) (lf 12953559221) (lf 12953559221)) (node (lf 8389402717) (lf 9076770936559321677832) (lf 8389402717) (lf 8389402717)) (lf 3227941)) (node (node (lf 31338833174565) (lf 6715398554930970476572) (lf 31338833174565) (lf 31338833174565)) (node (lf 127008023060679) (lf 1130522263121756172) (lf 127008023060679) (lf 127008023060679)) (node (lf 16443580645) (lf 101165002326036) (lf 16443580645) (lf 16443580645)) (lf 3359063)))) (node (node (node (node (lf 1597573) (lf 3195235) (lf 1597573) (lf 1597573)) (node (lf 12416524453) (lf 7896071240443822080028) (lf 12416524453) (lf 12416524453)) (node (lf 44535120437257) (lf 1130538755930636302) (lf 44535120437257) (lf 44535120437257)) (node (lf 15638257863) (lf 101166076067876) (lf 15638257863) (lf 15638257863))) (node (node (lf 9597722763) (lf 1134996726765027356) (lf 9597722763) (lf 9597722763)) (node (lf 12282405043) (lf 8264916056523206393896) (lf 12282405043) (lf 12282405043)) (node (lf 8707854109071898132620) (lf 1130512369261789222) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 2105553) (lf 9076626836764408348708) (lf 2105553) (lf 2105553))) (node (node (lf 12147990677) (lf 1135014320024813612) (lf 12147990677) (lf 12147990677)) (node (lf 11511056563710617616424) (lf 7527082325669036064814) (lf 11511056563710617616424) (lf 11511056563710617616424)) (node (lf 135804653068487) (lf 140754334613612) (lf 135804653068487) (lf 135804653068487)) (lf 25636552766)) (node (node (lf 10551816850382935736334) (lf 1135017065582231619) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 516127) (lf 8265105225299742343240) (lf 516127) (lf 516127)) (node (lf 1585320401323098192) (lf 135249326424076) (lf 1585320401323098192) (lf 1585320401323098192)) (lf 3457327))) (node (node (node (lf 2483134469) (lf 3187075) (lf 2483134469) (lf 2483134469)) (node (lf 11745452171) (lf 7527028273677414498334) (lf 11745452171) (lf 11745452171)) (node (lf 114912455614601) (lf 1130504671606538262) (lf 114912455614601) (lf 114912455614601)) (node (lf 1049465172316979368) (lf 107764488110136) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 112710479093893) (lf 918823944785068062) (lf 112710479093893) (lf 112710479093893)) (node (lf 93091568025198314593337380) (lf 9298023796645367906344) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 5436448841) (lf 1130534360702631992) (lf 5436448841) (lf 5436448841)) (node (lf 16980549861) (lf 1153035864956862502) (lf 16980549861) (lf 16980549861))) (node (node (lf 10671546503) (lf 878307492533633076) (lf 10671546503) (lf 10671546503)) (node (lf 516139) (lf 8265042160611307880494) (lf 516139) (lf 516139)) (node (lf 123709622509769) (lf 91268592222216) (lf 123709622509769) (lf 123709622509769)) (lf 3547567)) (node (node (lf 29140078370853) (lf 1135030259721961539) (lf 29140078370853) (lf 29140078370853)) (node (lf 17248559295) (lf 828747552714588168) (lf 17248559295) (lf 17248559295)) (node (lf 1153045214430691536) (lf 8707800028486463782924) (lf 1153045214430691536) (lf 1153045214430691536)) (lf 3522875))) (node (node (node (lf 1006706695) (lf 98966985793588) (lf 1006706695) (lf 1006706695)) (node (lf 15906218149) (lf 7527055295275178770462) (lf 15906218149) (lf 15906218149)) (node (lf 8560262142083443769480) (lf 13153894427) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 15906726093) (lf 17181474884) (lf 15906726093) (lf 15906726093))) (node (node (lf 96217938911367) (lf 864783498371137576) (lf 96217938911367) (lf 96217938911367)) (node (lf 1499191) (lf 7895990184446622285868) (lf 1499191) (lf 1499191)) (node (lf 16443449555) (lf 1130517868967493702) (lf 16443449555) (lf 16443449555)) (node (lf 135805122822326) (lf 8707800059272789360708) (lf 135805122822326) (lf 135805122822326))) (node (node (lf 14564139159) (lf 900819985864613942) (lf 14564139159) (lf 14564139159)) (node (lf 9224227824150015983770) (lf 9298023803242437673012) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1810587) (lf 7969876220142187741192) (lf 1810587) (lf 1810587)) (lf 3391773)) (node (node (lf 88859811084653856798556166) (lf 7527028272577902870556) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 97926681079912863791333380) (lf 1130484879725854732) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1990819) (lf 17181032462) (lf 1990819) (lf 1990819)) (lf 3211591))) (node (node (node (lf 11208417415) (lf 864780749122306076) (lf 11208417415) (lf 11208417415)) (node (lf 8781505959233624260750) (lf 7896071241543333707806) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 100344827885064449117683724) (lf 16509747227) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 909359) (lf 134154915053656) (lf 909359) (lf 909359))) (node (node (lf 1543675923) (lf 864785697394393132) (lf 1543675923) (lf 1543675923)) (node (lf 9076653869361651925158) (lf 7896071249239915102252) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 48934106587207) (lf 1130538760359821392) (lf 48934106587207) (lf 48934106587207)) (node (lf 2056435) (lf 1153040265150922822) (lf 2056435) (lf 2056435))) (node (node (lf 1269899) (lf 963875884313002048) (lf 1269899) (lf 1269899)) (node (lf 12685058205) (lf 8265060179407863906358) (lf 12685058205) (lf 12685058205)) (node (lf 8389369885) (lf 7674485122781442850828) (lf 8389369885) (lf 8389369885)) (lf 3211559)) (node (node (lf 57728185999399) (lf 7895990175650529263644) (lf 57728185999399) (lf 57728185999399)) (node (lf 1035937878814244998) (lf 1130537656284774412) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 15906676933) (lf 134150351650836) (lf 15906676933) (lf 15906676933)) (lf 3490135)))) (node (node (node (node (lf 1597575) (lf 3178857) (lf 1597575) (lf 1597575)) (node (lf 128104447385737) (lf 7896107269240841109532) (lf 128104447385737) (lf 128104447385737)) (node (lf 57730333810761) (lf 1130494775867523092) (lf 57730333810761) (lf 57730333810761)) (node (lf 16040911015) (lf 127554355527716) (lf 16040911015) (lf 16040911015))) (node (node (lf 13624270987) (lf 774708756708950046) (lf 13624270987) (lf 13624270987)) (node (lf 16308953267) (lf 8264925063722461151272) (lf 16308953267) (lf 16308953267)) (node (lf 5436399631) (lf 1130533259983028262) (lf 5436399631) (lf 5436399631)) (node (lf 16577896691) (lf 7969885242734605287460) (lf 16577896691) (lf 16577896691))) (node (node (lf 1482901) (lf 864786796906020910) (lf 1482901) (lf 1482901)) (node (lf 106115288719529) (lf 7084369475098456277038) (lf 106115288719529) (lf 106115288719529)) (node (lf 9076798002144061571222) (lf 1130538762775740532) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 17249050817)) (node (node (lf 999903581552459918) (lf 1008918473160097859) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 12819292335) (lf 9298122895628379537484) (lf 12819292335) (lf 12819292335)) (node (lf 123710025179345) (lf 8560027917512914272268) (lf 123710025179345) (lf 123710025179345)) (lf 3473717))) (node (node (node (lf 4630814725) (lf 3416479) (lf 4630814725) (lf 4630814725)) (node (lf 24741897609229) (lf 6420241643651337650206) (lf 24741897609229) (lf 24741897609229)) (node (lf 119311039013061) (lf 1130522263792844822) (lf 119311039013061) (lf 119311039013061)) (node (lf 16040943787) (lf 127555697705016) (lf 16040943787) (lf 16040943787))) (node (node (lf 918820095354028164) (lf 1008895937332641822) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 134702322573461) (lf 9298059825442386935848) (lf 134702322573461) (lf 134702322573461)) (node (lf 14027432137) (lf 140754334187576) (lf 14027432137) (lf 14027432137)) (node (lf 974963) (lf 9002947957855609290808) (lf 974963) (lf 974963))) (node (node (lf 14429642887) (lf 963869287243235380) (lf 14429642887) (lf 14429642887)) (node (lf 1564861) (lf 9298077843139431333934) (lf 1564861) (lf 1564861)) (node (lf 1843417) (lf 114358336749576) (lf 1843417) (lf 1843417)) (lf 3326217)) (node (node (lf 88255274414891845003001860) (lf 6420178592157042720796) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1153027620231151800) (lf 936833943771676680) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1925349) (lf 90169483231246) (lf 1925349) (lf 1925349)) (lf 3440961))) (node (node (node (lf 1543626759) (lf 756694358065217564) (lf 1543626759) (lf 1543626759)) (node (lf 1433647) (lf 6715425577628246376478) (lf 1433647) (lf 1433647)) (node (lf 15772262603) (lf 16845946950) (lf 15772262603) (lf 15772262603)) (node (lf 15906676941) (lf 130855172161606) (lf 15906676941) (lf 15906676941))) (node (node (lf 95668115988618) (lf 918826688061136936) (lf 95668115988618) (lf 95668115988618)) (node (lf 65424767508503) (lf 7379508371979579588652) (lf 65424767508503) (lf 65424767508503)) (node (lf 16443449541) (lf 1130533262130511942) (lf 16443449541) (lf 16443449541)) (node (lf 7986913337) (lf 9076770969544670511172) (lf 7986913337) (lf 7986913337))) (node (node (lf 14564139145) (lf 963877534855512118) (lf 14564139145) (lf 14564139145)) (node (lf 4362575901) (lf 9298059832039456702516) (lf 4362575901) (lf 4362575901)) (node (lf 1826971) (lf 7969885227341442498568) (lf 1826971) (lf 1826971)) (lf 3522845)) (node (node (lf 100617059360903) (lf 6641602571436743295004) (lf 100617059360903) (lf 100617059360903)) (node (lf 15369576645) (lf 828739301008433164) (lf 15369576645) (lf 15369576645)) (node (lf 7047258181) (lf 7674593210272011567118) (lf 7047258181) (lf 7047258181)) (lf 3375437))) (node (node (node (lf 2751537159) (lf 900805692213452828) (lf 2751537159) (lf 2751537159)) (node (lf 12953444521) (lf 8265042151815214858270) (lf 12953444521) (lf 12953444521)) (node (lf 114912724082885) (lf 2097307) (lf 114912724082885) (lf 114912724082885)) (node (lf 17248936145) (lf 134155988795496) (lf 17248936145) (lf 17248936145))) (node (node (lf 1220629) (lf 900814488306475052) (lf 1220629) (lf 1220629)) (node (lf 9076653868811560468630) (lf 7896107278036934131756) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 65426780905495) (lf 1130533263338471512) (lf 65426780905495) (lf 65426780905495)) (node (lf 1711436585126035516) (lf 9002983999846767853648) (lf 1711436585126035516) (lf 1711436585126035516))) (node (node (lf 10478164998020038606860) (lf 1008911880586788928) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 16980091037) (lf 7527172407557188288576) (lf 16980091037) (lf 16980091037)) (node (lf 15101304989) (lf 7969669056758351577100) (lf 15101304989) (lf 15101304989)) (lf 3375401)) (node (node (lf 57727112224777) (lf 7379508363183486566428) (lf 57727112224777) (lf 57727112224777)) (node (lf 44535120453701) (lf 10403037198) (lf 44535120453701) (lf 44535120453701)) (node (lf 15369543845) (lf 108861718052886) (lf 15369543845) (lf 15369543845)) (lf 3473755))))))
set_option maxRecDepth 524288 in
private def p30577 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3f5e0d28fd6a03b069c303806303b10fce1e583f2905b069c07b82db03b204bc3bc8751905a1d4216ac07507ed0b4616a834105a1406e2bc90198b1a16ba7cfc07b1f3d405e09d85910a3d405608c858509d9404e8088b5706d62b72808c36106b60d74572500fa01e404470f81fb1c7d40460ff82011c2d403e6a18d3903fa34d26fdce8f1c4a0acc6fd500d835a012c0e3500b8af214f42d750098e3a16ca803c573015a1ca4324824d200b210c3c6c82f0f191e463e38790a00708b413350018bfe073a26cc4d90ad13ffe04b80bc9ffb1a7c35d4f078d3e17ec35d4db7815a36da77fc5ff024a073a75fc39f05e93af60568a269d773aec7838efd0dd63af20dec1a5006e09140de4ebb9d7e3bfc3748eba9d7f1bb43738ebe9ff7025c06e4ff9812e036236bc09701811b4e37a87248b6f1b4c2e486d68b6b16dc2a785b48f6f215419e87c70f6d1e9e41a87a69fef161427383b2831705c40c54ff58b1e16ba7f9c17702e202fa7f8c09701b50b7616e81d89fdf00742ec4fed8786019c1f64feb852e0d5a1a2c3450ad13fa641c873a906f1dd440f47d58faa20dc39c4fe7884610245de46a38bb21bdc35185689fcb0cf43dd884b0f593f8e1c383aa9fc30d7c1d6483390821bc4398c73110650f5e1e083d69afb00dc01f8d7c9fbf20dc3ea4fdd85ba2aaa7edc1a503793f661e085df082a0f5a7ebc2ad0bc200ec0df4fd5846a027406c4fcb8d721c2a7dfc45d0ada11d2063c13b0b220682061c0c30022031a7d3c4b901e13d061d08f409c5316041ee84929bfb05bc1c980d3032930c61c38fbe8d6f1adc35a85d88e571b04389472986d6192437f470d8b360ebc23ec80f10221f0a0cec173033911de23b854708f908762c3870c804306b402285fd058a08740e6401b8042006c2c880da8a2b0034395872887f7026c24080c087eb14542b442f38b361c640f5c849100d038602c805b00ba015c02a80e11b8e37fc7148271035e3f4472e81eb0c46398c3718e39041e0bbc0f141eb9fa239740d78fcb03d638e417986e31cc5084e2f081bc81c3016402d805700aa0f2c1098c311b7a37f4138862501c20fec7d3859107420672109c0eb00b6015c02a82131b9238ac13886251fa23e9c7e58e6905e638ec3718e708427016c02b805507ea18947de8fcb04263f647e88fd51b99084e3128fcb1f7a09c41098fd59b961bb46e14fcb835e3f5a7dec3cb1f79084e0d7862504e237341098fd51f953f667d38625079603840a583fa9faf083c17781e89fab05040f44fd38c3207a27e8c1af0c32084c0f34fcf85e63f027e6c581092d3f2e1e584350c2e0fe27dfc361075d1eae41687aa87eb01541fa8fbf1c590fd61e583f49f7f01547df8e2f07963f341fd86211f953f3602a8fbf1c5e14647e5c6e11c653f262158fb49f8f0f240d6805300513f1626685688e9720e43a54c11982630442b44fc38bfe014c1f347d1900a1f423b6c8390ed93f0634f86d487eb143c21983f49f7f10d430b8fb49f7b143c21983f884df143436a40a182ee0282135c26f04d60d5a7ddc09f01b53ee61e583f49f6b0f2c1fb4faf87963ed23b0cfaf0ec13ede0c6855506ad3cf625287330ecd1fae79e87ea9f6b18941fb4fb3835e07aa791c57f1e453ec61bd81888fcf15c4252859b0fce3ebe42588068247048c088c11100510476086811d005106262c281889f5b16042754fab8c423ea61e583fa9f2b05c47ca4fa7835e18940f54f9382e23e4a7d2c84b0fcd20c608387cf0e9b20b43a648279062209a7d1c6f50e193e8641c87ca9f3f18940f44f9d904e20c43e647ef90961fba7cdc75710111cce39987ea8f1320fc3c44f99907a20223fbc8110fed3e5e39887f29f1b05c47c64f958b123e4e1b8818a9f23161c24c4f258b123c927c6c58b1f193e3e3e5883910413e361bf818a9f171abc1b386fc9f13212438b4f878f3a20d44204f858b7a1b427c1cf830dce1ba471e4f839c7e1bac73a4f819c8a39dc3768e7e9eff0c4c0db8e169efb3c7c4224f7b872e29ba093c12707ca13ca7bcc7171eef212441d4f75909a3dce41e8f6186ca3d827b8c2ff069e09da7b7c1b103660d5a7b5cf6b07593db60a081629ed73c9c38c4f698dea0df4334870e9ecf1b7436d8e749ecb07cc7114f6380d2023c00880da9ec315dc35786fc9ebf1ccc3a280f09ebb1ef43abc83f0ead3d6e7a683aa8e8f1f0c07887358e6a1d1a7acc36106ba2c0a3cdc83f0f353d5e1e683cf0ad13d5614b8f509ea70d841af8a229e67033c7994f51846a0dd41ab4f4f82da15dc0be4f4d907a1ef27a5c3771e93045c1d94f47864605a27a2c5770df93d0e08f816a9e8305cc09c819c8eeb20dc3ba40df81be00640704f3f8f760eaa40ac8550f8b0eac39bc7370f891e6639b87988e4f1c9c40a85ba9e7b20bc4284f3b8e323ce61338f3790a21e5e41787968f27212c3c940f981f200a20cfc173033d3cd626684ec907b20fc41e4f3382de0e241d781951e631eec797c84b0ec13cb6429876990221da2424c84b10913cae2dd881f106e2052794c3af1e4f212442587ba9e4b05c405d8f2386f6062a790c35f02da0ebc05487c302fe3c7e39a875c9e3b03c478dc757107e1d0a0c4c171023206221d9c17103110ec61d9832d07613c660b6857106be05f278bc16f0712064a78ac45f0921) (ReplayFast.packedGroup 6 0x110c04750c58bfe072a861c255039541be1e1906f0ff9430602281c6a17f1db418381be887b01bc21e808e8ee31d343b850bd808e112404750bb822e0ddc85cc589076542c601f9068a14f181c0fc81d6a08f1cec39c876d0eea06fc7ed81d703b20d8c154822d071a1cb43d282e88937016c0fc9064892b12542a9849a9f9f18440338775208e075a7d5c029028603627c1d0571f7d1ff603287fc9d5b188c7e74eab8d3e1c1435d47858f1a1e12754c5990f622022753c29705953a9631181e69d4308e42ec4e9f813208ea74ec5892149212e6df8e1b093e212a70cc6931c49212e7c1884b087a3862425ce1b093e212a74dc4691fb1212e4258f831c363a6c21d8e189d373a7c0378ea890973e0c70d8527214e212c1e8845100de12847558fa90dc2188430e8eac9097149c7c1884b08a23a6c03786e11f563a72425cf831c3610c475086e10dce3a9c75290b11095413e031904e9d5312847d4861d1d5142de2bc84eaa16b119c1e94eab89423ea430e8eaaa167044c07e4fbf80723efa858c69f20e942be19f82fea15b011c855c5f107cd42a630a8636a10701b484150a7893e386a852c3710765428e1ce81989f073e0c6df50518c2a4142850c61520753e0e8488f831c35427e14e80fca13b16240c3509b89d642662b08492a12f156c2d75095842201b441f50938b1e066a28ac0930a2942460378fb88c1f184c307484b893e212a847c4610141321e6438c890ad13dc61cf8f70a11736fc0738d80a0af3e3c8035031a00e177c01e88211f4241a2803c5df0c613f2e81890389f7f11ac7ec4f83893e38627c0c5f707cd3bfe2c7819e9d4715fc0c3484b89423a8a41fc2730c3e079a41ac74d001920be31283f8903b185c1fc41e9841e07a240dc1ad1dfd20661b5900690233e0c7c0480f8792422a402c073210518361e1860c9007019c82b4213834a084a400c6f51f951f1e2568fbe824f1604093417d82da05f20cac16f032907060d281c0837706940dd41bf834a06fa0bfc16d02fd06060b6818082f705b40bd43d387820f4a1eac3c107a90f6e1e083da832f05bc0cb419382de064a0c8c16f0321076e0d381da87db0f0c1f641d7834e075a0eac1a703a90f6620c83d88ebf1f1c3af47498f8e1d223d9c8110f651f96408880e8f7320443f242338f7208ca397c7b90e5d1cfe3dc873e8fb720143ed47e3905e1f8a3eec82f0fb91e0e41787828e8b20bc3a2479d906a1e723c0c8350f011ec641f87b08e5b20fc39647e1907e1f823dac84b0f691e8e42587a28b7720742dd47ff903616ea3fdc8190b751536401854c8ff31ffc2a647b58ff215323d9c8010a991ec63fd854c867b1ed419e47af8f620cf23c2c7b306791cb63d7833c84671e14119400d8e5a0032397c72f0019414e0b89052a11b15fc7fa501b8a62406a81cc06720710bf61e582fc85ab0f2c16a5001835a40020dec5e7037935f601d8d7c818f05cc063421d8dea08727ebc1fd1fad3ef603c8fbc9e4705c479140fd82ea03f2352c6f70d4908ee0d8823a83cf06bc0f341e5835e0792232c3cd08c906160b88184830f05c40c3418d82e206320e7c1ad039d07360d681cc839306b40e441cb835a072a0f1c1af03c5190637c86408e171bd438547098dea1c22383c6f50e0d0fe61e583f8854306cc15041c7835a071a0cdc173033506860b981a0833305cc0cc470f8dea1c3a7a2c36d1e890f9e1e483e68a33188428c504980e641227e1c3c91f853da62c38f68a11712241f350898052172c0f35087802209c406e451b899a146a842c1310051420e108808ea10301b40d7821104e2079a83fc43b1f6941f62188fb487b300f41ec507b8c3a3ed283cc43b0796143417e448f8bee123a7aac39f1ea91d763ae833d10221ed23bec7b90ef9413e0fb904e85d70bac1ab409d81b20a347fc809d0d1a097283bc5d70b9a1b3a83ac61b0d9d41ce16b9032906f20dc318507180220372837c5150fad07a60d781e903ce0bac13543d98782177c1ec506d841e3e7a835cf5d07511ff61e187fc89cb09c47fd44d989ca1362834c3c107b107660d381d8a09f069c303904ea0cf097c7fd4f9f835e3e7a832c02f01051ff627d83ec8fe715343f988350ff93e7e1778f9ea0c7188c36748398a2e20e228cc3cb00f214641fc482d80c620b2830c58109d9417e30b83f7879601bc1fb47ad90961eb419e505d850e02f282dc37505a5416612f828c8ea71ee43a9505785b640e282ac69f0da13f4e0d78f9e89e706bc7e944ef89de154427950538b0a061a828c6370b821b3a307c4490c1d413e16d81d8891f0f24026848ea09b18e4327504b81ee04ba824c2711fa1411e12f80dca06340c43ed448f891e0f9a822c48d090a15a241cc5130ad1205e41c88170b75410e0d781e8a083185c217860f8be218da16ec1a700b6183c16e503f878200cc1ec4fe98eae1d8a3e5cfe90f9540f60198522a0771a7c3675039834e18440ec5037878640cc1f650358a2216da819c4f50b6d40c6402877aa05f156c248502d84b2123c060502b8c361b642e786788a470f042f483d88a4314842ac85229f5f01ec7d750298a6a409e266851e80070164097800301054076172901c8c1b183427f83eca04b208c811c0830e7b201439e42fd8c4201bc1fc42fb85f60d2417e502180821b5a80fc5ef0c6d)) (q (ReplayFast.packedGroup 6 0x7dc5db4c91993632c40fc8c90993708040fa8c9aa46f05040b2425b8bf2096c0e551ad84ae46b2284c5fd0a111dc62f582b30ee148d643280a911dd48ce020808ea463159c0b8855702ee030c05e804d0921038e13880e2a45f14240e6922d858613b2915c5db03f218c2071c17702e601cc07152298d1a31fa913c57706da1bfa912cf310759439603d90e4a0e71dd47ef903920e60fb241ac835020d1f5627d87d498d731ac62c51eb809e47aa910c05d07d917de2fb9220a4470bc43685221890e0f9a90fc1f50105487636181d8a437278c0558afca0f710cc83d4c6b98ba100c63552198a8213aa90bc4f505ae01648254cc38a1a0be25f4c38907592f8e5f4846d08d22f8a5f4cbe908e2330a400c58306f22002865c62500f6432a78ac2c50391197e057817e8caf195c32f85d882933e3402491d8828b05140a4802887df12fc3318587099a14cc1ee83ef09d23c5435b521582da15c43d85213899a14cc27551eb859247aa908c3c9079a124232ec65d0caa1762795d13503d61662322c6470c8a3caa79dc22d01a23cea907c3a10b22052c0ce520d8ae247ca905c3a102720662904c5910276066a903c5910276067279dc3950cee3cea902c6630931480e2b891f31f361662900c4b523ff15c48f991fd9f36166a8fdc0cf096a06543b0859c8e931d2440951f9810203d21f7c63307de11428fbc195049f1d842cc424b849e0cc412551f58a6a47828f9c369015205fa8f8ced51ace10147744f2b9e5618c28c9c58b232547662c591d8a3df045c168519786ba465a8f6c58b06fe1c2c346870ea3d717f40e751db8b16476a829c11920a546be1bb91ae8e5315b48a88728a3d3198c24851e78d7a0bda8f2c0290ba611928f1c31106162d228f0c11909d5477e39b854ca3bb15fc7a551db822e47661bf83b284cf19dc13351d7875647567938716a3a715dc89542e9819e0ba28e8c58d0a7216ba8e7c22d237b033433b91bca35315f48d44f398cee3ce438d51cd8c4607928e5c0a3030947262b78f8aa38f08b440c51c589aa03f28e1c043011d47061b987211c0d46fe1b98fa2a37b0e5c133879710a246d28ddc36f064a0efa8dcc07303c546de28c882f05ed46d61cb8718a36714fc2da51b18f3a0ada8d7c117030946b62fc81caa357099c3cc84a6a2bb03fc8ae51a98e423e8a8d3c07703c546962fc81c8a347074c1324f879f0e0ada8d0c579225d467e19d82b6a33b1e3c78f8180a33707248ccc5fd0bf21c3a8cbc22d0499465632485730e01464e1bf8fa2a32315cc394518f86fe06228c6c3ab066a0ada8c5c58d0b6546261d591878f76461642491628cc3450c3de41df83be3afa32cc6610cb217628c1c6c123030e2c38b517f861e3f8a8bed137100d45ee4249179872e458a8b2c37d22c945de1e884e8a2eb0a5c8b9c1c3059545c62ad8496a2df1af409482fa9eb70d847ad86fc9083205489a41118afe3c8c1d98049016204423b2c36710810ba61c7812b0d8a065c17487a70ec945962be9164a2db17ec1f3516b8c3e07928b4c6970b5d459e26880fca2cb1c748a951638d821c5a420c2b90f3a210437e42599f1a162c12c8fa2a2c3045c167515f899a14728aec6a7059d456e186915983a60b9a5b8c6c10d862dc28abd097092d455608f82cea2a719947d15151908a1f942ca514f8b1e3d023dbc6c905221eda8a6c52b0b39452e1cb871722933cb40ca51478c420fca8a2c6770e313de63608f78a28720f47c547eb8e321fac253447988ba11e28a0cf770df91bc6378913f8e62213a89ec7b310a544ee33b871a89af135c2b4450387d6140a89cc6c90e2d44de4249135872244ce3618716a2630a443d6512f8b1a44ba893d12708e944be29885b0a25b15cc895c3910d863de47c546198c3207923ccc7990fd944a63988840a24f1f8c3ad47f78fee214a892c62107ed448e35e8716a2431ee4422511f8bfa072288ec4ed09d201447c0511b809e071a88cc1290d7a0be288bc733094944562f981c8a22707240e385bd001e079a888c57f03153e9e03c8fb89c0f0e6419083be9a9f02b406681951f4e34ce3a287669a63381c699806700ca34c2699ce071a9e018c6994e0780b2016c02e8e068fab016c207861101061f541f6510f8be601140e540f980e203e2886c61103ad03860708082a217181c02d90a703b20a441c6872d0f2a099a884c07520f510fe2ff843f101d441e3d6878704991236026848d07cd441602581caa2070edc1ab50b18bda42c2350c6a10541432e2ff80532195440602785fd0592073287fc7bd075918fe128863f047543f601980829f3f082c7cf4509842e0b140e645078a12141c2b447718ee206fa87dc263214d206e40d80bca1f317c4220880f809a203a87bc4790fc61fe2873c5f121cd43d616181cca1e30abc87850f38bda0f5a878c5eb037d43be22f8640a1db0a5c17c47718ee2041a875c2db155510e630b84390c6d43a612981e90b7a07340e582bb04a209ac1ab82ed03c5094e12982c1038d439e21783e6a1cb18940f350e384a20d5a870c3d71f1e18c286fc069012e3f3a86ec03d055a06fa86dc06305b6076286cc5fd0399435e2a7851ea1ab16f47da50d3823e3cd2868c13501f9433e2f981caa19b15642d750cba086079c0e68f55039543262ff81cc8f6f1edc38a50c7808e) (ReplayFast.packedGroup 6 0x4c661b08f32a62f1eec988cf2f24e14c2e89a8aee812b4abc04a836107164c2c14b9311075d4c5692e93139e5a064a988c39f0f761ef479788490eae4c4497e9119a4ba44640c953118f762124842530ba55e4c2a987c5510ac21262985c38b06c24c2a986c3a3018d4c2e1d787bd0eae1eec4249309a26a4b8a977c4b325dd4c1e12381b505a14c1618a83b0a60306cc95c52ed86122582957c27d012942161cf9084a3df1bfc7be91a8a247153c8b842598d4e3d1489a8a0e812b47bc04a836107160ebc3de875725da0d841c583af0f7a20f43c487bb1e5e0a5c946912306ee045c12c8f4905961a9c52581b50dfa08b4123856b255d448e1c58361075e1eec797928d0f7a1d5c97e836107160ebc3dd8849052e0e84842c13922460be204ad1ef052e025412c86a706c20e2c1d787bd107a1bf42b58f4a812b0d8484289f9071602541d75085a3de0e1c1ba829706c20ebc3dd87bd1e5e21248ae930125fe4212980c297074204e417c86bd22750b860b78f2f0f260b843d651efa6024a4c1b083af0f7a1d5c8f792ed95b220649348b3d217627e28f7d29326020d841d787bd107a4c147a4928925260d841d787bb1e5e065479d8a4a9e930ddc85d91af1e92153c2b586fd0d4e09648f7834925d94c16980929306c20ebc3de875725c61bec39292c0a5df0c2404083a90e6a03ca842c195139918ee09b9084812b15dc1ba823d0f7a4bbc3ab883d235249047a286ff012a178c31d5301850e4c02981c069011d4c0637d872525a6392297fc9cd019a27e27afcf5f0ecd4bf6525926913994bee56c926913f14b8e9718aeea5f304c48b352f789660fac25252e18f461e4c0e9830925c14bd60b5816500d6023a979c535099a4052415c0810c5e081a31dc63b046620ac32752f196e612cc0798081050e2ab2977c7bd0f7605b48ae828f0f590b9e19d826105cd4bb60cf804b0dad3d468ae8a1882eb05d414c8f50a57715dc1b692e702f9035e06b92baa5d7370c8dc8e26a5d3074c71352e79efa3d12972c78d0eb54b8e9348a0ea5c3456419d8264a5bf283c9208b76a5bb27e49208b3ca5b70c2c50752d987ba484a96bc19f012e4a1296ad15d0ec504867ce864e821f043c0908028a5a70c541858aaca5a33d741d752cf8b024a02966c68d092d4b2e1ee8494a5930b4486284eea58f4a9454252c5a54a292a961cf31032949e62b9864924f14b061858e48a57f118494252bd9e5e37f295dc0d500514ae614c8028a56f16041ee926b09d10b8613282e1032d4ace2b9864925654ad61b5857724d23df437f52b3815a464442187e308f14ac604f809709254abe051818ca463047c93f47358e6a1f0a2b3c5570ace48c424b52ad9cd2386c0f98e2aa55737046df81f31b994a8e1d992a303153a867b78ea106ad4aa61c4838514e1433e02590cea54f03445925293870e4a4a952c38924e14a8e02480c0a543062c1d980490dad4a7e7ae83b0a53b360c8d780ab14314a6e0678dc8a53303446eb529783a6370294acdbf1b9a07fc0f98d2925063702949c38516494a467f785d9004a0372947c3c907961142946c0cd0329499e93382d2a517209c3b7528981a2033c52d5287958649044ec5285833a067c03880dca1c70dd415d90e2a50701b40f1528187ba124293fc3dd0a8213ba93ec2bb06ad49ee15d825c824716140915279815a11e62578478849b1924126527781fe1a9c27751e18a82478293ac7bd24e71d5c9205271819e065240cc36123222064423833724df1cdc1d750c38096430a936c12b032549ae2b0849081770dd409280bb031949a62bb91f2a4cf0d3c12e5247836a092a126c0ad049948ee3dc878ea1d30ddc1d94d4f8726353a105c20b21d1206e029881a868b161c1a2522b8c0e48aa8f2c3cd23c9487e02d921e9f0710547c152058bd648ea8fac4cd23e945862c3920484b30ddc8b040e186fa0962016c02d01c1126e212849aa1f7016c87d502d809a40b2119c1a90465197e1b4865ea2730e4489c51a986da491a272c07309c943ce01f90f2a21b019c8864f158bfa3c5281ec41b2079148e01e8522a32b0dac8ca4ead8a223ab2129c21704a51836032860ca21f0e7477f42bf86e2062207dc2bf01f5431602990c4a15b0dcc8d4421f843e443a800c449215920be03d882e890f014c80043458dea121c23f83451f45498e1cb8f2f1092498a932c39d240d498e92e81930d7a04a428f519fa33e091a32fc5750cbd49862c7853f0b61497e0c581490181048e1d9818b012e048a92ec3970e2d45761b685770eae20f40be915d1e89496e1bc811f0d720b3a92cc1dd1d7d495e2bd84c10b5949561ae83a8a48315d4920411186f604425f7c5710b312fb65f78bed0ad1494e18483b0a4a3065469980f2906b0ddc0c44093812600d441a4f7b87223dea927c58f0e4616ca926c599249707ac38b524982720e8417a52478aee05fa922ca1301562dfa921c589031519a6334821ca48302ac0bf523f8da633e2245c045043246b2241c483091615a291ecf3d032103ee07d86a0a14f016c85350b19f4242c282fc44920bd48ee15981bea473085c1674837906e075a633cc5918ce100462e50dd807e17b47ed4fef803e3fba658c5ed21b9326e2ef83d68bef10ac2fb4c918856121c7e1425b8096096a5dbc05323592ece6488bc71766))) (q (q (ReplayFast.packedGroup 6 0x6529a4c4af268b034407840e381c619949a25253871e494a9a2c0e306ea4d149a3c5830e1d4d1635c80e2a687016c0ec533f9e624a3298ac1f31c4d077e09e81dea3cf0e741df4eb5872e0a5c17b933307371af4094931481c7479c0718eb507360e8c53c839f16da4c4636180cf2295494e98887548143156c05880a09e6f0db49204eb581c60e0c8f382891d6a074479b8b2e9ea319dc6e84eb5850e3ad48f38289165e038c55a8f5107422db40e987251c693d4618e83a49d6b0a1c14491e701c63d441d08b6d165e2ad40e98eb49ea3479c1448b2f01c60e0c53c83a5019a4a343b187670e8a1d5c92991e71ea24cfc0b08141171a4d06360914aa67f03fc08b8a19267b0db47a74f5181c60d2492991e71ea14a5e066929681c709f4071533b90a61da493853398aaa43a299bc6c116f14cd62018d5ca6670a5c17a51ef86da15dc8f752c781464b1a998c8470e014cbe5568ac70d8a4cb60688dd4a6570674038819ea65320ec4249138a4f73fec0cc50e38d7a49ec8a58a3a9fab2764563915d109a44ea6f1caad24f628ec361914a81c7378c7ea91e705120c741078ab5165e07440f191b900ee066453c80cd1802038c87186189fab378c18e82872652378c8f38289165e2db40e98c51189e438c70a8fd51a6e07fc94ece2f0d2638d27eacb2f16da074c6278c51265629e4066861900d23f547fc8667253a2e22995cb6d240e2e3436285b71c6502ee2c280baa653479c1448ab4a64f188c03981e6a64b038c6008356a63f0b7c6ea4f1ba3523c6c0765313872e44e40959312a6134c240fd81f51c294c2669b81ef1a694b7696e81f703ea350a96ece2f040234da89dc39522c53ede0fe8e2e9bc70a24143925323ce0dd459792dd14f20e4c89d8de3052e3edc50c92d525193ede1ba8171022e0b2c12a82511f6d378e59780cd156a2db48e691b9061a1b0c6f1513ba3ce4b745978a79019a0e4c9848b6d052e0bdc17a86bd0252065c3b4885322753d461ba807d01da028c8d78f50a613479c1438ab5165e074c96e8a79019a037c6e052dda3ce2cbc96e82970272492417c81d10d7a1c561ca8714a5bb479c14392dd165d1c5633b8714a5bb479c5b6838d156a074c79bc2691e6e451296dc1fd1c294b1e78f91a89d6b1c941868eb4a55f1c5c8ae884c81c7038c5ff4dbd80e601dc6de47158e2a21443cb8268a4a7479c1448b90a48f0c3471351e7874e02528cbd26f108d09a633b8268a2eb0d84899c38b210b0ebc3dd8849228936be2b9846d0dfd09a606882689b574a345464bdf81fe4c7a447c0ab0b7119d69578b7c8ca70d8437e46458e4a392212cc6d31901025612c811723b2025214aca4b251a2b6212cc25907160a54180831d258e1eec3de88490eae4c948999308852b096404a82952646030c8ba83790dea0e2c1d787bb0f7a21249238a2713d202b43228297073e42144e68bd924ba09ac8f34645812a0964991917507160ebc3de9247144e27a405680c325b63612173c6bd24b90a5612c9175012a0e2c1d787bd0eae4c9406192dd0ca60a340f6924713d20e2c1d787bd0f12289c05691971126223c3ab93090f76212496d86c31b5e2f7c92982e70e2a1a4c25b82950cea19146d55247823e491a992c09526470de496fc5870cc61ae4387517586be0d744f447a39e7627a212cc259264609f418e832706020e2c1d887bb0f7a21243d1875722ea44cc96f5323812a1ae47b4531f814605ea969d06b02f545d6969835f13f245d45074259812a0964329c29724b519467f4928c8b73194c2dc865084b309f412c5309941e0d7c96f4259850e0962960c30b04550b9e3d188490f5a1b0c1738714a2eb0e2c8ba52539b5e1a5c6d44259a5a60ec43dd8849071608ac12c5175865e0d7c4ec86c322b108ae1d887bb10920e2c8994095812a4c7c1bb811722ea2c3c9848b0f06ba1c94115831d26362df2115c38b06ba0ebc3dd884922c62e8c3de8789022e0ddc0b892c116fa0a5c0a082cb036a091c115822d168a0e7c92c835715960c5465f5175812a0e2c8ba8327063a2b2c5be86c323aa494a8bac095263e1c941bb81171c920c541858acb22ea2df2990c11f05a14c7e04a8a2f06be0e2c1d787bb1092458c08f8ba30e2e14d43618b7d263b0c7491b531b871621061858840a613028c056818d0b122e82978c0cf1ebd47e625b91f885c3033417052efa5a24902970cfe92481491e3ab858306be49043c48379160e1ae4054870f05a2190c9235295a4ea0ec230cd2950c323702963c3a924aa0d7c4f4421d8cc60872962c35f24814abe56581d316894a1e1c588409e9344dc3dd4095906a025212cd1451649025604a825906020d841c583ad0f7a1d5c3dd8849063a09f4984425986020c74193825906c20e2c1d687c10e8a1ef43ab87bb10924a1c9638f49255e4b1497152c7a26a4a9a962c849250e0d847a492af25e14a1e89a8aac84b30c9c180836107160eb43de8757107a047c3dd8849063a096494392c525be4b7406892af87164aba962c30106c20e2c1d687bd107a047c3dd8849063a096493f52af8d864b82943c36124fe4a1a93dca9f019a28ea7eac3751ff23f5493d8356a52701a4038816282af055c0ce4f49a5262a7c59292ef166d025604a92af06c20e2c1d787bb0f7a3cbc41e83611e924b148c890bb258d) (ReplayFast.packedGroup 6 0x158427851cda5d647327c4c38b1f114bae97582970026051c97ed20b04e24922975d32701c6025457c8b6d25fa286485d92eaa5fb4c9c071809515f244dc934510586ee44120a3c147239b4c9c04a8b90a2434c5c1d44fe9a39a01141654147828e0c747f44eb5873e3ad27f4d3270026051c1cf829701c620d48908a4b14f24bf41b58fe8a243448488c836b0eaa1eec9348fd51431448657c836107120ebc88c87ba9d6b077475a5105822e44148d74147906a051a23bc477224246420a3c0e3028e4c9e1418012828f025457c8b6d14f2051c50c532581ea1284076531f846e02cc847530b870a0ea2983c5f30bde0b4297fc533099a4bee1ee8faca5d74acc5c45149a36a0e5c8a451cd859647340e552e780d23fc2971c4cd0a6616041ee84e8828f494c9344143828e050c01452df871e49c296ed2e723513f162c08fc49a6f350c69b81f31a694b5600780dc9bbb37747fd4ebda5be3af2957c37901c6087475e8d98a54f0de496f80c29d7b3af44f480ab160d44de89b87549d7b02a475e40138026038c192928d864e0a323fbc7f70a014a261ae83ae933b26744d08028a20b473488282caa4f73cec57c5119872e3cbc4249118a39b0b2c2fe82ce802720d400951ab872a034433b84af08ba46aa802d0050e01378e6f1928ca2b74cfc7ea50e3893a37426f1c769067937860568649049534ae07682470f2e34aa6d5c0cd229534ce7978793872e49c209bcd3301d9004e3c990e3002604dc6f0816d06f236ac6f14de1a1c637828a2c5830cc61c3a879c84924b9438e09b871f10011e8e0e882f6826f04dc3c9c9f901c61e8a133c79304cd04de09b90e3070e0d7c84250e381c60d7c5a292fb1fd31d5c3de8fd587160eba7dbc8491e370e548a24dbd81521e9e1168246836b16440d041378026038c09b8b91165e2be41b59269015208b43ad878d0f4d04de1b7816d002636f409b9265051606d46d5c369045a455414783950f5a02a41b487870f4f047c98341b581c62c3c5858a97072a1b0489d884d109e4abc3ab87a7051e0a5c8ad92e2826f004c1ca813722aa0a3c116836902da1eb439687550ec649a46d5413781c606d414b81369b7b0dbc00980e3168a4bec3aa8849023e0b3c14b91351649004e0098dbd012a28626f1c0e3012a2be26f0c095165d36f635c8dbc9bbf36146e18ff91bbb003c7ff4dbd802636f26eccf4d1e8936f6071809517222be493487550f262be4597822d04cf0e5406882669aeb11a48794d2b83e209925d9c58109211d761b59195200a09323a1c59102960682170c6210da1004e35c828b00250a5678f885283cf4b9c93441b581c62c3c4f492d5052905361708754826f0a543b48853261502663af93308027004c1b786a701c602640a6839d24ca0efc34b86930d1a04dc0da81e702721d0a0f3c0c90b6e46e40f38a9713b22ab456380a90ca31b246cb41e7877e1a4c80781e700fa19d40e98aef141e18660548f1a836b2d144fc92e725f504de9058199033e16dc09b854f0ab6078c24b81b5265e4ab495592a703a6039c6c141b5968a2b649598b3c829b004c1b780e3036a0a5c1cc82cb0c3203240a68743029e0efc349900f0ca11d0e14b93330e834c9c17c414d94b60e5c0a64619836a0e64009836f01c618643a087430ca30e545658a9713b228ec32892688e870efc6df8dc30d2607f46e6474181c61a9c97f80cd151a4b9c97e461981c635d20f3c3bf25d638543498fb6836b037c04c80e32512079c6f081b503c647346e1931f1b7906d66b98dc103a64d2a04cc01306de038c0da839d24ca0efc34086970d261a3404c8297241604e4924807324f5026605185b701323ffc08d80410596403c1478acb152e2a7c4ec8aad23520db4116838d02da1d7204cc173018606640cf81370a9e156c2ae81e3242212447b785fb009a02f404c835721de0a6c2ec83dd1f72189a0dac0e300260dbc0da8619052e0b2c08d8fff017a05dc04c83572512300230cc0132512038c05181e71bc20e3430c80ed0e86004400780d90e811d0e05180e303ce37841c6861901da3ffc05e80190e83078c6f181d31bba07ec6ec46198e823cbc6d587430eae1d04797928d25f9079e5928391029906d6071801306de0d241c183990596046c7ff9289029a37846f181d30c3105365a28a5b25f63fa40ca401381c60dbc0da85fd0396431416482bd0026003c022804b029a079c93283bf02c21a0434b86930d1a04e424a81e30b6e2ecc69580c91bbe3f545654ddfa5ba38fc97581f91a7134ae99792dd1b86389c1318e4297672d1456c93510c922cf20f3cd2b0bfa038c0e58011001e03641648013008a053415e81b506de35d46ef8bb303ce171c11d93249a5b158c2aa84ea9767038c99982f702821a7c36790a10b8e08ec8718bb31a5a30141ab4d2d976634b46018356a6972a5c05489d89a5b07dc0fa8d2c9aeb296c1cb934a9a5717f407181cb0022003c06c8045009606d40f18de3269e377c6f081d31bba35d434a8d2aa6a32d144fc8ad925f602a43ad878d049537865be92e314e24af43aa4d2b83a637841008d2a9bbf4bfc0668a8d25fa292c1b6875b015208b43c682469aeb35d46ef80eb1a554d3e5928391269505361cc839d02d6058429a814ca69b4b7469c8e2703f238fa9a5cb4514b64bec3aa8f2f2512)) (q (ReplayFast.packedGroup 6 0x503c91954398fa20f6aa1bc58109d150d6390870a9e6b15e42988f34a4cf0dd40e19266a86715dc2ca8f991e894d4e4048757107a46a491380a326a54d569aa83b0a8630d842cc924d1012204c41e87370ca61b7c1d6542f852e0c748aa48339066194aa16c47d0b3950ae1b9871f043950a61f484a48c2f185c1f954278b3a11f49af50ef86b60c448c4465b8cb643baa03d407229950962958598a8470d940be5421872a49328f0c58523c1065e1c78196a83f0dc48f352f9821a4be2930c57924c1481601d9204a67300c470d50478076411a885c1f92215467e1b1919e8f6f0e443db506f80ca41ba7d5c0711f5546de03c91b6a4fb05c4161933924f950761c88b1ea0d70d7c835541b9aae10546b6541986d61bf2a0bc36902fd505609980fca11306bc84454138d9e0bea835d06b02fd135608584d4859f137c16754119efa46427f0c3891fc1503e00c800f0179503631285d8a8174fd49fbcd5727ee35b29e0d3c110a50d261a4833f059950261c5870ca80f11f41d8540587160bcaa01c56f0ada2b12a00c56f0ae2288a14cc4d105314ffe20e8ed2a7fb1994998464da51619329fdc3cf0baa172c3688524a7f30d7c0bf53f5a7ea3b6c2028ef0a7ef100c6af53f58822107476553f3a40627127eac3611fa928a62fc866a89ab135451453f18a5e22029f7c52f13e54fb68dc8ea521d94fae78b8a6d07614fa60a09332a7cf162c7c6809724bd4f967989288a7c70e2c8cb53018d862832087c37726020b3c16681ad021d4f862c48490a1a302ac4de50b387ce00542ec4b998a5e2e6214cc299216528a614c90d089bb15bc2b8856d1451025604a8e1689af137426b53df89722dfa3e5c7cb243d4f767738efd08223592536ca6d062a0c2c51853db86be0d741b089eaa7b3370c71d80e71b094f569ea93d91b16039469f53d981ce03a469253d780de011404753d59b9235cc0758d28849f093c0c953d3815a02a44e453d1808a4c0a93ec2c124f94f3e573920314114f361c39196a79704ec29d851ca793033448f4a878ade15b454353c78ade15b45c553c589762e529e1c37702e24ae67b792b906ad109e3178426a7831f942cd4eaf83a63aba9dfc6a7232f0d848cb8652a77b0e249ddc59b0ec206529dcc52f14e529b6519830d14d9182e305882c966712ec25c8b32a2b30e348ac41978256065a8c4c38b23114ede86291a5201a12529dad00d2236061274ac1b71d294ece08c84f09f8317f435d469f8d3e1aec2de8fc0a3eb16148fa53ada70e4eb42ec4147828e2ab4552830315694ec605a811503094b5600892d4a75f004400780daa75b3fbc01280d88f4703443d153ab84ce1e1a9c8d1d902124e4490553a9836e2ad29d3c16d02de27329adc58309d1061e2c48115030d205640a9138854f05b49ad82a703014e967928b60a7470cac72453a1819a49429cfc591204d4e7688f91a5201a121c88d92eaa73706dc7124709a23e469438453999b0a403470b539784e2482a9cac35b0571061e05b8186a7270d6c1ae8ae2a723052406b538f86b60eba9c6c3610dfd4e2e82a869f21910e6e07f839a8d47188435152bf8ab64afa92cc22d06c61cb23d1c677094d1c061b3870087371e6c15c41dd873e07741cb925907360bda147c7630ece1cb43cb828f0f460992334c37d0cd14dde2669376a7130e2489052e1a5c249c29b0c1dd0646492298ac36526c13d3e98a8f4ea6a30d949a89240a70f008c00e80d8a70b3eb478384eca2630e3489853839eba4d7a3c2d3830f0a2d529c1c311060e2db29c0c291056d3dae1c58f6aa6ff481c2db537d86b64d7a9bdc35f075d4de632186a70e013e267c487baa4eb49d49af52ef86be4bba9b1c35f26c54dde29a84ec894f117425784a6a6ab4d543dd53759e5e1eec9afc38b26bd4dce3318706a363164481447afa3621eba9b8c3c9079a4d1c8b0536f81be35ca9b6c4fb03251aae35586b10b754dae30b85d8a6d30e1c116925504ce1eea3c2c30b16951d0e1d08742854f0ab41538785048d4d6e1b1935aa6cf08b48d542a98552091a7b9cf730ec637f29b2c30304554d8e1c593619ee61ef49afc31107594c9e1b69326a6bb0e1492a535b8eaa1d6c3d6878d26b30cec15282468e5f0404081872e8e83482c09c874124914d5e2f981cca6ab3cbc8e64f799ef23d829a9c64309294b2e25f92caa6a31d7c4238f609b7b06dc6de53278eae20f47a782b11e894c561598f44a4db0e3c93652a78d5e079a864c5bd0d753af602990c88ca317bc35d426d80d203720a3c14716960c3c5b64147860a0c245aa40998aee0db404c91a881c7008c00a80be8027051c8ed8012812b4c5471f4013802602541cf8297028e0de437a80e30ca24a9c75e8bd906ae1a0434b826d1b26362c2508d72a55f07cc6c7525b852e0c7492d52538186366204ac09523b6051a328d2a7255e051a04ad327254e004c92983a301c6481c04a8b8d0b6e2db49a88650a66f1b0c99b535195f202a450c534fa1e61eea953c0e3254e051a929c14723b64c9c04a8a791432038c57c8b6d269e2e24929865ea69f4c8c0a35239a4720b4a9a5c019001e03029a3c025002e02f299fc39703254cc61bc86b9268d4cbe0209082a39b0e5c0ca4147a39a0c749938013028e0e8c9038095171a16dc5b687250d923a42975c5810932) (q (ReplayFast.packedGroup 6 0xb22001c003043631b2164cfcb0c21019e37c86f707964daa001cc550006086440d82c9176a019c5dd46d788ce070e02582550dad019e10c8067177a1bb45e2850f184a1bdc0e140678c0e08640f68403200e177c20180670dc62f443038821103e3e843ba8fdf03ae07641f6825f05ae13d48158bcd09462ea40388ffb174e00e483442c99036315400181ed0dee1bd40d686ed0dc61ba461485fd1f820b246968ce5186a34c420e903f0f921f4c3ba873f203a14442db86cf05ae18043109343192d4076652805b188134c637c856506aa15742aa8cd319820f2c3514ce58bbe176c66a868d199930d640d84110c0a07b431888211f4240fc62d4c298dee340c68f8d210a2241d43678d190c42338c24e869719e9206e62a881b186a339461486ed0dd2340a614c4e718521bb464c4c2988220174a32860103da1bb43718c291a0a00bc04190730e71339626f834706a2138491c8287090d30d662a8c3509be08643748bce986b08643768bc4903717fc1e4821918aa1be42b283550aba15540d6881b177a1a8c612c6e317a1206e40d8c2519be1a346734c25903631542ff83c90df215941aa855d0aaa06b4351882d0d1a51da416c6e31d09206e62a8003103601e4416855d0bfe06b41e485550df215941aa86a30dc65174682481b83da3154a3286010006325c02d86e319ca186c6708c35103e208c3ba873d03b243ec16b8c09206a336c212849b005a30945f38255012e206a61ad22b084a1ba466d84df19c520b6287842d1f7110fe36d946909be32e20e1c6210d9d000e10c81ed0436000c5dc8c93196630dc02d8607105a32f461a81c31952401c411873d1881070e10c8bb9043632cc61a860703da1be42b283550aba15540d683c90bfe5194351861b195632dc0e1881f10463f7c39e87fd195e12740168cad087e2f820e1c2191772086c6598c3503da1bdc37a901d197234c40e18fc0a03b181c2ee86309a6315740d683c90aaa1be42b283550bfe1a8c65591eb184200bc3ea84df195d30d620e8411195232ac3109464905b08640018bb91926016c61b821b196607b41a38351203a1dec39e8287105a109420e8caf195213841678486905b1b6c65c91eb20ca3082401c47107ad000e10d81ed0006200c4168c9d00b60b743bd873d186a332c0198083188f105c6778c458d2e344261ac21b0dbe1b9468684df19f920b637180029007086c10c86e31791000e10d8351069a0bd410c81ed0dee000c40182e117a1200e1e586f90aca1bdc1aa855d0aaa06b44168c9d186a329402c86210d46519436c85fd192a14346518c411932200c39d482d80b61f6c3108d0f188e413c3bd873d1882334c41684251a0a137ca3f4c41883a43f23edc05b07961be437b81ad28ca17642fe87db28fe1b6428686f70aba158c368851e8fb71f6c37b8d0f1996343436c80330106143439d8cfd10073e8481e47db8dee1f6c6878ccb0db2106c2868cfc8fb71bdc212841d19a609bc664400384360d441a682f5043207b437b87db28ca000ca43948528b2520c36c945f09ea200c208841d1981200e10c948d1779000e69886f700061b445e840039006000c62048038dee1b44623400385b6000c401904f19b9000e37b87790ef61d4439e8003010613d401986d919a5310637b946e8fb70864698821b06a20d3417a81ed0c021f6c64e8bb5192e32942088c410e723f7c81b4c41882200b40418bdd005e095460f91eb28c11f6e10c8d31043607b43ed861b1a1e2f446238ce50822413c3bd873d105b00b404186e917f200bc68f825523d630ba3edc2191a62086c1a8834d05ea189c3ed82db175a31042db8c3b082218042ae856309ea14741f687d71f421ba462284df1872177c81f47db8c02086c10c81ed0aba158c0ec87790ef61d4439e87db0b6e13d428e948f19ba30ec5de882d184a000c20e84e11981523e10c81ed07da52342088c4128b220b42708c2aa91b08640f68bc9175a100c4168bbb09c22eaaa45c6c11645522666a840517a5521e5e88ce5080a334aa42cbb5192e101464a495f8d82257aa41d483178a336c2028cc8a907520c5dd840f1981520e200841b17795206657840d1955516ea2d8cbd28ff1ba468f545b8dc6516aa3eccf728f71b8c65654798dc632a2a3bccbf0dc6348aa3ac50f1f4d51cea398409082a3302a39ccd708063312a38d47108061034664547199b61064660546f8da23292a36ccab00ce324aa35c5af0da551a637186e1195d519e2de86cea8cb1be437b81ad079217fc2ec54638dc6346aa30c6e91945517e3028607192d517637686e11979516e36d8cb8a8b333746658405179150d61b99434842b01b410a808e841b01b4022820d011d515e2fd8f34a8ab0dc40c250998b02426427854538586403241bc607106d514669b81ff03f23852a18c38b0ade50c2a27c3890e19513606784b52779512e185930aa16b163c1ce819c9ae300cc2f290689ac742d42624d5b9ab635c46b14ee185ae40e26b8ced108363bda6adcd5b1ae210147704d5b8802103c6ad5439a87220a2976c8e525da25faa24c8d311ae0c0c468544785ae1dd481c544584363fb2867c25521893fb612a90ce8c2318447f654439c2e389c0f88d38a88309146a2543fa5a23c628eac38b23aa3f529e0d3c1230150f62bc84e8a87715842a984e8a467) (ReplayFast.packedGroup 6 0x32f25f5c00302ba1eac0ed81ad186e33bc2f98c2f19e2339c23890c317d5339e37c86f7197b2ae44708c3b8c66176261bc003184e44040ae8cf50ac6155427487ab03b630dc6788cbd17d6056c61d4cbd88e22ae429e923f19f21ba41de8cac987705743d583e903b6000c37a90c304aa17cc22a8abf1572192454948038072200a61bc003220233d42fc8c91195a30bc3748cee985f1a1467c4c2d800617cc8618003235a2fca615cbe117ee1ba45f84c2782ba309c61687ab03b6000c2aa856309e234b42fe8c2f186e30aa616c00308d211ac616825b17ad30be55c8533158242843608c2e986f181461b8f8317ad30de00190c282bb05742938a3102ba149c1f6c5630aaa13a20aecfcb07da0574611c6970dd232fa562cfa50f450fb60ae8ce70d2a076c001834d06a20fb46658cfd196634346879101185600f46118d090bca41a43e48fdf158a435464e81f50c222f2427a90f4958b0fb434a8d0d0dea17f46738c231a12000c8808ccb0aca0d1c2aa90c317e212640c68471158a275c37791291e89308e3458d1087db0fb42ef85db199a1a2c66a43ed986e208440f88231f421cf461d8c7519ce076c00181ad0bfa44041f68cbd19a6308c6b1844b177601748324d638eea1be437b88db0bb2188c30d8c95199e19dc8864cbd800644040ed90691f8200f45d5844b0a7e358a18bc0030aca15742aa85630d1e0c5a61bcc3b0c0a05740ed90cf0c620fb600191010c0a057467381db1fce32f46548c21007a41a43e48fdf21fa3ab48158c3709ea01941f650fd8c0a0fa40ed834d06a251b464983ed03f213d45dc90f58b6e055417a4fe7840207dc6288fe717a2435629a902aa19f076c65c8631040207dc5e78fe7194505760ae8feca09f1bdc311922282bb0b242aa856302ba13c2691cd230c613fb634b8d06862f33fc861831699cf339c7e546c78d8e205a673c6950d2e339a7f3c44b0419348e5e981f9194d339e35e8bed059251da648c04f21e930fe36d8c3b9462340a5f6cd110db6348216ec1f505b928c600191011a590c5e2388bec859f31c42518c0083b70ff4167831714623f0c0ed8c3b0d22522261dcc3b081610146624c3b97820ffc5dd41db859e0ff45188fc303b60c5c5de8cc1082e335c61cc69119cd28c618b80031462431412a860094630c5c3d580030aca15543478fed09311eae00185650aaa124c12d84908c03000c2b285550c0243142498687093118062b285550cce1a5424b431798da076c1678c5f08222eba16dcfe71782104466b42cf83b6000c0228c91059e4d5c75e831719ba51c4036806b1876325c0348c090aba0d341a8815f05b632aa18bc1db00060b3c75e804526ae3244034806b00da0c5c2018c6c862f15741a68351199632546038c3928e2057c16d8ca8859f324403481db07fa0b3c18b87790c0219f43d583ff1816128c67947ab980e128c66747799a463f0a300d4730c010c5e16781db062e17cc2ff947319b90c5e0ed848b059e01141fe80030aca15540e58255092e3f0ca398cdd0d26339a167c1db059e0c5c34a8cdc862f324403581db187601b464b80691812000c2ae834d06a20b6c655815f219d0b6e0d0830103ee0b6c17a80cf14610b3e64882a3069a01a42ae806b034201b400186f506a23f2c206840321aa0c0417a8779062e0d1c1a88c3f059e30e23bcc34706a2326464a82cf82b60b3a18bc2db03ee413c5578a310ef21b8c1cb87ab24ba0c5c42a836124dd43561a38351219e057c0ad82cf1951433e0ed85550ac65204010922c9f971a546364c91808a0ff4001808e988b3374300cccb07fe33ba0edc3fd0006076c9eb860083b7076c03383fd1922332c7e18c451a47000c2b28555176e433c24b4c459922019c6224c9183b6108c212843f904a324437186db087e0b2467a86971a4132462ae83cb035a155437c856506aa17fc3518cf7188f1a5c69148258dee33243be8fcb19a51df637186db19520b24668460180ce2f2431681db177615741e581ad0aaa1be42b283550bfe1a8c5e88067179218046238bc08c0332440ed8bbb28ca15741e581ad0aaa1be42b283550bfe1a8c5e89037176a0ff4300806717921df441287750c5e001c90e4c91835a076c5dd85ff206e2ed40d394650c3a2f342ae83cb0aaa1be42b283550d462f4430083fd00a6019c5e48c47178232443be8bcb104e18e43fd869b179e14243718bb8988f107c5e284df0db62f3a3bed4650c3a2f347e184670006431411e8c91209a2f2a0edcc47083a0ff420a81db17821a5c5e941db80064f5a02ac5fd0bf216f42ef83c105aa435402a807900f601bc5d68bb5178a2f2c5e78ba90c0e1a0c5e6863904c6076c8198bd083b7069c34d82e50b761df40ed4c478006019c6238bc907fa4f5a033c1ad0be6019a137c6f70c4209ba661cfd3198620ba839c67f19cd418e63a86e918a940f60198e9aa06f1be437b83cb2819000e1048002a06b1444815c6f720c5000e10b8002994b40ac64c82c9194640cc36d8ca4a0671bdc7e5502b87961be42b283550aba15540d686e1194a1a8c2fe86e719450b8637b82e0a03b0b245e74fcb8c4214343674fc18bbe107481f4ce58db63a1261ac41d198930a636d8d1a85931bdc37a82c8984b01d406e481b8e723f7c819861085930b147e0421b8dee1b3c36884f505ae))))) (q (q (q (ReplayFast.packedGroup 6 0x10ec27442f1835a1bdc37c83cb0c3a17642fe82f102be3152178c2f10d02341a178c6e70d02348212ac06b07961be437b81ad17922f3430e85d90bfa07365e786db0dce2f448198bc480d70154001863900d62f245dd85db0c0611a40e68ba71f063efc3e487cd104e192c2508ba904aa2ed413890e484ab2eec1e081a703ee1c9c5dc86a92039073602a84a90f56070c2508ba880d701ac2de83f700d617f421d83ec80d701ac0228003039609540ae81ad0efa011400181cb047a15741e581ad0aaa1be42b283550d46176c02a8469209a20a43e88fbf1d362fe401e86e1187e056c5eb406b808a015431c81db0006332c2f2846900d6072c861823d039a2fc2035c06f0b7a17f483f83ec80ab01543e9815d00d633740ae8c3880d701540338c6c80ab1f4c02a806b199e19fc66a406b80aa1f4c03581a118562f3433f8bd280d701543e9806b02ba41cc670406b80aa1f4c5f081db000601ac164868305e2346218bc6e71a010bc61788ca1245620847d08d7085e33f4c1788c2885bf07e402d883680d701543e983170d0610cc31481db00060d341a88cb7040201ac7de8cc305ea310c6508aab05be1f6a18bc0550fa61a0c68086ed196d01ae310946280ab1f4c29181a100d6180c5f085db03b6000c37a80550dae3e845d583170a4e10cc62a8201157e1a5c21f80331006326c3248a9304aa2ff218bcbe10bb605740ed81ad17ba0804318881f10461dd439e831719a217f481b8d3105ba325218bc5db03b600cc4018c9b17da340c2fe831697db076c0198c9b08ce08041ec921f1882015c5f68bf7038630525f6c003035a17f48808c0497bb000c6548caf19720f648808c2097571f4c2918c228daf180c2ed81db035a2084318922b0402324c81b85fd19721b9c7d78433195d01565f085db03b62ee402a88210c621b8c3768fe7178901565dd8be10bb6076c0018fa110062e9c86186ed00a9148e0d0806b17c2176c0ed8003185a208440f8fa10eea0b2460c86d717762f3c4018523174e2fb45d546d785923e845f085db03b6000c36b90fb192a328c401852317ba307c5f6c25528a51b5e5f0866d1f421b5c30185db03b6300c0fc805b03b20b5c5f64c03992a300c40180751ff62f7236bc5db03b60d4c1a6825f04ee429c64a880300662f7436b8c9a97db3e845f081db17da0b846b88cd2985b0b241e58be103b61be42b283550aba15540d68bed185a1b9c62386a32066413c64c922b00aa2092616cbcf1a3e48ac8278ca297db0b24314869717d906860ae8c5e80d70574615806b0896336c0d086ed195506860ae80210dce338a035c0450cda076c00183530aba0d341069303011e325c604827700d6098c0d080cf14a930ae0018bd49833000c2ae85630c4a3f4c03d8f9f05e23ed47d484330a3d01565e2843300a9301681b8c1e97d7345436d90331d092f8634786971a2d2f5621b93d6945333342fc877d8efa34c23e9c15d19ae019c67783d502ba335c0338cef07961be42b283550aba15540d685fd0d460b24a3e460d8df21bd451443d599ea1b6c3738cf7206633aa0e6c121100505760e6815d18c507360e6867d039a1a0430681cd07aa05743d583e900061be46088d11093e2f540e18bdd03f207dc5d387d317c12f560018353069a300c5ea81f704aa3014806927d018518360e686811a221be40e68c110c1a127c7df87c91f423f7c4108bea982309cc30f867897d7076c37b8ca70c2213d45f5907528ed2fae30685df0c0a05741f481db000630643e98d2287af1eac56041cd82ba1eac24e81cd1582344a0e6c49d0c1a0f540ed85e508d207345e6803307ae1f247ef8beb0d2634725f5cbcd1a16181410081f9244232dc65086c1209e346a0e6c49d0aca15742aa85631856073424f8c10839b342c02283d502ba0fa4001834d0fa62fac0348cb70b7a4f440fb81cb039a1144650827d02aa4fb2615c0030df21bdc0d685f3043e127c609827d252218cc9e84beb8c520f540ae83e900061f4c8408cb703ee3282560c6f90dea17e461547d3808a01a4047815f08a11cfe33c8cce87ab0f54306c15d198a3354340849d199d0f560ae87ab03b6000c37c86f7035a2b045f585f3186e2fac2f98ac10bca0f5401e80ff02ba076c0018d2d20d21f243e98fdf0e7e30b45e0844f02aa42a461e860d19ed30b602e808297d70f5407f85550ac62fac2fe84f0984f3a6c7c78c2c97d70f540ed8beb158217941ea803d02ba1eac1f481db000633bc688846915720f5c22a87cd008a209c0e5823d209a1a046854ac187aa05740ed8ac119e230bc5f58cee95830f5407f8d2d07aa03fc0ae87ab03b6000c2aa856309e22fac56085330a622ae42568abc9583076c0018c2715821b0455d853d095a2b1a560c6c11581309e2fe86f90dea309c615c2570cd5309e68490a11d092fae302903087ab05743d581db000615542b18c27220213a45f58c2b007211ac55c88e107aa14cc3e48ac10eea1b0461d8c9d0c0a3e0a61dc6f90dee06b42f98c3a993b343c81585b71dc23272615cbeb0006309c88085630aaa13a40ae87ab03b630ac2348541157130b630290069857000c6158c91058617e488d825517e530ae0019101197a30b4673825b1855339e65a86e91a1132f60018d1504b62fda616c04f185a17cc0ed80030df21bdc0d68c3788d2) (ReplayFast.packedGroup 6 0x14f4286442d8c02026604c842c8be702ac893442d887e15dc1e4859b1012150421644418be611041e485a30b52316c62c8f568c0318042bb86fb0b8617541e4855700263e2c35d884509de3c7c07f933c8c03150421f45f387923932222c5cb0baa1b3a04cc43f0be6180425a809909521112224c5a70b423d5a04cc099096a14cc29e8449109a26b42e583cb0baa0f2436786c10e56127476745f3887e17cc2548601096a1112300c53d013111164d085810889026628680988bfb0e2c1d6409989520f2425a81790df6170c013801f002e17540128099133a17cc2ab80bf0156004c35786bb1b61155e009894888930db43ab883d1b5e46a2216c757107a10b221fc557132611242bb843f1012166c2548099095a26322f9c46b08d247ba2d2cf7d244d155e224850d87920f3c2bc850d09d61a9c07f92ba8a1b0f241e7943c88930db40bc8017079200942938449131a02fc05592410eae1d7c404884717de489c4c9850d0b56169c2d08be317b63d5a286c3c91b662fec23485231b7111b62d58c7f0a45112623684a90a1a148c22489928a4716ac2cf85a519023d5a286c4a90aae14344c985ab18fd14362bb83c9079e1664a1988090d4e1d5c99e80ff09e111b62bb83c9088a15ec4c993530b3111261e4859d286620243538757107a4cf48d4922701fe028c32192ea888b0f341e492110926190c221c0a323dd11061e48e5681330f341e483cf0b0213a45d984930d4e190c0518098887f20f43ab83c9085b3d1493b933c87ef0f2c1e48421081e3b22176cfef01b90bae17682ea87db178431843d78afe3fc41aac58f0b610c5e8a7937e85e3179440141a1834239d473384091cb50b261648dff09fa398a164c4fb09f238120edc4eb22da13b20d0c1a11cd2103472c41a1883e101c72e406b8af216ba033c8bf01a624a202ac57d2869000e0358067034233ac02a946500063af41648cad058a33d437386dd03b50b2637286ed03b733dc30a8cee8343000c02a8ebd0bfe068416282f103b63f0c40786970c020d520edc05503420bc40018ebd058a4404a3281db0886110421582c900aa11041788697062d0b266108cb3177232aca2e86231926126c0fc82c886ab32fc18bc6ed1a210bc60358fec834301ac00180550bfe15542b181a1192213b20d0c00300aa3af41a3835122a901ae035815d8d2e3202035c00300aa43143bc853d02b9019e001805505e201ac0338bb719bd019e03384a900aa1de421681a080cf0bc403580550bfe0f2400186f90aca0d542ae8555035a2edc66f8cb500ce1a8c18b42f180d60154a328003176e0bc41eb849d1a250f5e65a86130c360c5e4168d0885e301ac02a8003176e12a43bc946500a614240d08d15088a342424e8d130c363392164c739288e206a12ac49f093a304a035c06b09520154a32877904aa11240338613177a12745e6425580aa12a43bc806b04aa111c5d742558006015486282890952190c37c855d0aaa0b246088254859312a402a8003218a0a2432194650592186c34c82e58aba1554a3542c980aa068416494650c4e1a04a3b8d1085930154254877900d617fc1e486f90aca0d542ae8555035a1a8c2168431178a0684a2e8bc880d7190c254805528ca000c862855d0aaa01f40358779051218cc22b861d04ab51ac34c41c3992241820d0c0550bfe014c00185550ac648ba035c06b0a7a015400190c502bb0a2412c406b89521de402ac003035a0154254806b00fa0684033815d21ca189403d90370bfa20fc1388faf1f5211642868255038634642508c148387070c2508c2883871b6c60b415d82ba070a12acc0d0942342a0e1c1a100ce01ac02a84a90f5603a40758c0d03862fc20aec15d00d6015425487ab03b6000c37c85db04aa32540fc922b05be207c12f8775059211b45f290c3038616f460390fb0e7d0b260d0806700d601f402a84a90f56076c0018ab908b2149c412425580aa05740d0806b03b640f47d08821245609541008ca5192509560ed806b02ba015481e8fa1104248ac8038603194e1a04650415d85ca01540ae8ccd08d62fcc03584a90f5603a40e18c0e82bb015425487ab02ba2b04666415d8342019c02a84a90f560954035803300fa068403380550952057422c8fd90f921dd417282c9034201ac1788c9f0c0e016c0ec82d70d8609bc74242f1834206b481b85fd17d50b260d0806b00aa12a43d58201158232d41648bea82bb0684033806b00aa12a43d581db00062ae45608d0903f23ebc64f406b80d605740338bbd043e08f466085f300aa12a43d581db00062b048618cdf17ce179423488030f9a209c826867d19c101ae0ae806b18bd096e2508c0880d7015425487ab00d60bc412d8ac117950b9602a84a907ad096e0ae81ad1452096c1e5805509521eac37b81ad14620b9437386e11a2a347c30686210cb10b961e586f90aca0d542ae8555035a33fc68185f90db61a8c682425b80aa12a43d581db00060d341a8843b20f20fb412d81551fa611ac6198b6f18a20b9463d425b800631bc12d8bda85e301ac02a84a90f5609565608d0880d701ac12a8c6d18b601bc001834d06a206b41788fd3206e17f41f6883f062e34621f6d07902aa057c17c42f198e201542348c51035a1bdc37c83cb0c3a17642fe805509521eac0ed80030aaa158c17881f71572)) (q (ReplayFast.packedGroup 6 0xa8c2ab47db9e9a2fa23e9c017004a50ac38f80e101811eae1bf818c89e31614278473f87920f3c35c858309e11b6e2028d42885b1b6c216815f0e7e0c8c2a089930a6a25942e583cb0baa0f244d686d50d8a351c72a84051cc51cfe36d842d02be150447485cb0b86264c31b80810c5e350a216c557085a260c36d83cb062238e42a0853513260fac4d642e985220c1c174442d81fe170c00b842d0f560c8439f836f052e0b2c144828b03951cfe21687ab064226e42e180170baa252435d86af05120a2c48881cf0e7e23a23d5c9b90b8617543d589490d761abc4a489650b96170c00f801705060a24145892d1f6624440e788e9036e074c74947ab92ca172c00f85d5064a0a0c14586d1125a3ecc47486c30efb0c340e98eb28ef31b047ba925c8e7f0c4c74a442d81fe172c00f91d906e61c7ca1582831c0e24b47d989651342225436d85cb002e175401280bf0156155c1838535135a1b543628da71b5a074c21647278d7613ba37cc59127951b6e07f85c30baa0f2400986d789de1aec351c3c9079e1a1e2c184ea88d71bd40b8858b1ead0316443889b0ba2170c00b83c9004a03143358863232219244228ee51b761f94235859c8cb344d44b5450d8562269c2e885c3002e0f2401280c50cd6245c057865f1b6636ec3ab84690a19189e1e58e650c4e100c74146239102263405789008c3b0e2c92644a7894e3e943aa46139cee38f41578e1c8bd304a435e85208b4712e42cd452383d61652237c3cd079247a21ebc46f09860f5c27bc6930b6905760ae88c913661b047388e890942452a237c3f708de16d438e852288df168c1eb83f70796007c1e480250d0e1a4426085b1131a16342c7845d1322036c45a816f019e0e5c9388dcb1b8e37146e7876309ee11bc3d845a38afa168a1ebc3d70e3a168c1e583c9098611422d1c3f70a450f5e1fb85b50982130c4c683d71b3202ac05688811e4624021ebc5b50986130400b80251fe602fc2bf85b10aba0f5a291c15d133110fe1648e0087ef0fdc21f85230bd21a4c2d145e98d2e0fda291c43f0826106420083f707961a4c34b8ee887ef148c21f83f7079208942f48401081a3b8a2f4c3cb07923b4420c8efa8b4f163c2bf85b08b470f2c1e485a31d9a107c76445a3881a101c76a443f87ee0f2429185a30b4e089421f45a78a460fdc11286971e22168c20183c90b4e379434184a31db916a61d192068b4f007c2918025050203722d2c54f0765168e1e583c91d96148c1fb82251de2105477386971ded148e00b801f07fa023c1fb443f887e3b4c2018efc887f10241ff8eda87ef0f241e5843f07ee11243488d5a88934fd4207842508363b3221fc3f7087e1a4429183cb079211242d0c401081a3562216c32911d10fde1fb842c8a470f2c1e493f68a170f241e7935a89af218c05589048893354c220c4191ac110fe1e583c91ab510b61e583c9085a355c6af83ff1ac910b61e583c9085a102c20b8eca885b0f2c1e48ed3080a3b9a0aec57902ba10fc2da8e730796399422082b1034210b41e683cf0ad2163c29e88b5093e12748a444459ce21274731443f85620684216815d0882112439183cb079210fc26b844903420f2c1e683cf110225bc2bf908d071615a445a858d236a264422288530d821da473c936d1cc510fe22481a1079610fc72c84a11cb61a4c9478e5d11021b84846914b1169048631c8120887f06841e683cf093a10fc733850b110215fc84684a30ad222d42c6914b09f22642285c3cb0792135e3498450888305741e58c8118be318c340849d18e1057615881a1085a130c44084c1131a4acc4808f2302ba0f5e0d0857f0a46007c1e683cf0a1615a41eb858f1bae033c45a442d82e22204261855f201506861e583c903410ac61e583c9085a0ac40d0c44109ae06846338c5d07fe10fa26bc3cb18be100c1ff862718d9068626b8441079a0f3c28581a10b42169c2b441a18796188c31381a08a170f341e785a30b5215a226bc441079639943098401087e39ea220c44107960f2462d8e571c96316420384491c9d0ac621683cb0792187431384d71c963944208840d1a76393c158859d101220f47a2815f0dd238da158c55709ae0f241e58e4b085a18743138e51081a393c2088d3b0df6056c6f882b102be38da158c2a30b8617541e482b10d76394a26bc42d0c3a189c26b84050802100c73a8d4302be38fc28580a32352056c3ab875f1bea2024423859d1e8a0ac42ab450b885a135c201861d0c4e39a42008e75080a350c0af8e3f1d06009c00f8017004a363c01c850b02b605546fa8e0301ee17a4404859d0aae267415185a48bd34c9c418883d1e8a17a41ed450b88e21a2c73e44d7885a187431383cb1cba107420c8d3d1cb6135c0af8e3889af10b41e5861d0c4e397420c8e5b18be0f2463583cd0cb2135c3718e630a16111232cc3cb0c3a189c72e86e91cc1189e34986951ce5188e20983ff1cb51876216861d0d26184a30ec3cb0792187472584091ca118761ff84151cb9184e1e583c91cae0ffc73243f787ee0f2c1e486128c2b107499a46138c26354c2038d548c27104c2008d5c87ef106c1fb45a58df6170c2ea86bb079a0f241e7858109e2126407f86430b4a4cf2306c29706ea45ca300d4110cbd1436404859c887f11b46308c63089239ca216c43f085a) (ReplayFast.packedGroup 6 0x5e278801708de0a8200bc01707ae150c0d0896e88df20c437a801710f6172c00f85d5004a15c4237859b100e20244248757241a23ec39388b102e61d944bd913912aa482c06e8f55126e1b3c1b286c112be39c43458e908e4f005c43d857110621c9c237c017095212e42374831802e2412237c46f12e91b661c491fa8daf12d42ce45fd8ae2166423e85c28bd33cbc4248f170bd246022e1c35f0bf914367318e89093a39c20abc15723cd05761cc815c89af38cc74482631ba9005e144801688a7148c89a43198b2a07ac395415d863243b2013c5c30baa0f2436b401788a6499400b85c30516072c01384a902ba0a842e5801f0baa135c06490a32416410c36c850d10c6388c71981ef03e2391c0a98d4689af114c93280170b860a2c0e580270952057415085cb0baa135c367883110ba14347118e3310c607cc34a8e8090c7238c46a917d22992176190813905f520c62e5801f272e410a26bd2650b96007c2ea802501ba482c36c850d1ba9114e15f802709520574150845310c6217426b889b0fa715bc393c59b0cff34cc40344d782ba0a84141871f12ca21a46a7888688a7057415080270952114c9a3871f12ca19ac26b8d988cd702a46cc46278a56480a311c56f0c2b3e2c29591508ba305bc1cb8de288a715c415891fd122d0f360af81530a41009e01385d1268e0f3471484528ba3114c1e483cf23c111b61cb91fa88a717442298027002e0f2401280bd092a0574150801f002e12ec560846c8ba3009c22983cd07924f841b8858907ee057415083b302b612c4236c3cb0792185434289b888a70574150802728560f341e48901133215bc1b582b111024f8432186ff089f21143f2821f8ade031625a859a804f057415080c5145203142e585c3004e18dc01382250792087c2298ed707963bac0628d69080a113a229c689004f03142e885c3004e007c00b802508a619ac14582830fa646b4060808f2112386c30a88db0c4620c2229c21f018a0f2c1e48eeb1dae3c14201844f931a240400b8025018236da10fc6270c86087c227871f0d31113e10f80c5003e005c236828b011e185210fc0c50b96170c1458636818b0a0c062871f1756009400f80dd0c4e0f2c7778f0b094637a2062cbab0ba2170c00f866b018a114c31a844f043e386c39382830d263f447848eb71d8207bc33f47278b8617541e4832502b21c9a229c3cb0792150422840c59216057415083cb0792114c22a85270d260312485c15d05422eac2e183cb003e005c1e487d31216114c22a85270c6a072c70d89a705061a4c7e88d6b03e23ada485c017004a03040ae837117560a842e183cb07920f3c14581cb1c364a8c0c291af0a9e056c0a784510a3a1a4c4ce890a9757057425a82a0859f0b3c62f47eb872a19dc06887ea88db2634480864913310576391857908da16340ae91c10b961754367850d1d2111b62d9846d07ad2b06145808e946328c431383cb1cb2371c2508e5e9573033c9a04a318c4e28c424f90e29463372431384a31cd926862518c0a82bb0f5c23686270b9617542d9858d0b1e1b3c0ae48ed9eee4642313c62711c30a84466c53f07ad20c66d281f31b6919fe47088ed0c922332313c66d0c4e12d427888c3280a19b431384b50cfe13c4461897510f60bcc2cd832d134113c6278811923b220c2485c8e3128606dc4854a29897212ec4c649b99db23bbc2028d6a8cff17442e5867e89e30f241e7811909e119fe14186788c4f0f341e486270d0619ec9f046278c4e11bc33f89648c4f12d433683cd0792189c4dc857105e6166c19688090eae05fc0518581092526e631384b50cda0f341e4889b0ade0bcc2cd832d101220f437f86431765189e25a867f097e26e4313888093730ac43138998935b0e2494449a7919a238439488ec8133220404c899892bf0f341e4924102fe25d40518f908a1b1b0c4af40c58a1a03124d0d273101126762958f0293273d7c0ca49898ae20d7ca2746278792189c72b461587960f2430a91f1080610446aa461587960f2476486151dd1260e3f1880c90670c4435786bd106525ae23e83ac922f483448b49658cd24dc24a4c595125b450c404491183e2386a482c87b05622622474c319077d230e2b8856d110d22561c993a08fa71f4c7c648318b861754416c8350d75206e1d0813921d91d961e585910276483c9fd45578b160dfc8c9821d0f8911ae1be9152885b05f43ab87bd0bf90a86150842d06fe11ac10e876488d70a84235871f130511ae2ab82a1085a11ac1ad838b26be43bc3dd89ad1e5e164493888c28ecb464c3328764885b009c00f8017004a225440d898306be155c2169275133910b62ab88951036260c1af82a1085a0f341e4916101464e0c0bd446f8b0e11ba401c11f0e7d1f16332925e8ecb0dfc2c5802524bd0a862ab82a30542260c4dc842d0b8617541e483cf0d761d94158856b276622523b2c3110d5e0d847c58765108e0cd43e242a1900620b44a4881b112a0dc40b885d10b86009c00b85d5004a0a0c14483bd076a0a2c11d8911039e23a40db8c4b06ae381c150482d900625242e1801705120a2c48881cf1efe23a2414c5830e3e209633291be9037206c4dc8283125a200c4a48365085a0a2c144942b11d224444d08dbd015215d48ce481b900625242bb8283125a3e2c7db883a9007))) (q (q (ReplayFast.packedGroup 6 0x39640348dc70942183c72f425582aa0a647e3806f00d239646c480e71b8d086e72c8d8901d634f20e1c06f1c7200840e1420980de41f20e6c2092195069e10c8bd480c7018c69e84011a75018e20d840f1c95001e640800704aa073416780630d2e069ca3a81a7069a0d4417a826f0436137c1428cf7082a334a142c285082a51ea142c4df28f1086e0d3834d06a20bd4137945a834f0d4416d862907ee137c1a6815505ea516c29a85b680c70b3c0e682550c52001c640800300c608a40d3828b0da5069e0d385ab18c6314462a86e318f641e462f849d0436186c6384063850a001c12a82cf034e15741a6835118a231540cf82b1146a214c1cb8769032604a403142b1800e095416781a7050a15741a68c5118aa067c158925d14690a160038255059e069c0e685270c52000c37a828504522afc1708abd0ade31445d78c4b18aa016c2f082b1284220da170c00704aa0b3c0d3862900060a1411480c9069a314462a82b1229631ec18b8a34850b01f4064800704aa0b3c0d381cd00060d1c2aa86f506a2056c1658285189631541d98c1d055a2d7c4ff8b4f0aee1ba49f1428580060d441a382cb0aaa1bd46258c55076630741568b5f154627fc142861915bd0b3e1678007039a0d341a882e1000e0b941718c8104aa073417c8161206a516a17cc00306a20d1c1658faf0c521bdc37a86970d76137c2fa900f0006317c6258baf18b6318c6378031184d0b960038255039a138c83142e3859e32040038255039a3ebc171869705b50b8e1a6835105c301b4108815504c10b3e7d7827304e20b3a130cea505f2078a12dc0031895069e001825b034e321212dc00303fa07dc6414215a24a14720e6c255000e07320eacf0709d5073663486ed18a9069e0fe81f3192502763498c6c80c70bd4875400799021a5c640800304aa001c2f085db03a9001e0038215039a095404e806318a2016c16b8003034e096c40f88231fbe1cf41708261191d0b8602d800305c216dc27a861119120986018808284b7181c31841a7842a0954003809d0d86018a04ec00303f207fc6414063800e09540e68c81042a1a04001809d191a3284303805b00c502760038255039a32040018603034e016c0ec809d0eea207c91581d58d1a322a0d3c21518a10276301806383b21dd440f83ec800f005c04e8255039a320410a86810602000c5e08bb5179a2ec45d283bd034e181c2f081f307da1274410881f177a3e843b6877504b62ea403a82e50146025c1a980070002018c0df8213175a0d8c28c8bd105c6075413083c904be3fe40a5868d07f22f2c2e68d751f5601345dd43c996d21c4433883ab102e1eec34e87ac85c70d8c00381a705c60a44363863d0c72441a1a9c003176207cc30383ed10421db417280750bc2419c41b42e580062ec45d381bd0d1a2f2a04ec255039a320410a868100060d4c2ae834d013a09dc1108c511896067c0f983c884b7098c0308836813b000c1a3855d069a01a40a983bd044230cc0ce8c511896018c04e85e103e6097c41b4255879631b20e6c3cb18da32040e683bd05c907360af81cd09be095421184151775095661a8bc0839b0b6c0e6842307a90856640868107963ebc10a8cef1a16127466e421587963ebc10782150006095470d8cd719e6096c0ff8bc10bd2268212dc67709462a741388c0a84ab0f2c7d7820f042a096c2b1865909ca095232cc49d179a03ac5fa4563800615942ae85550ac62ef46438ce103fe19dc2508a9d04e2302212dc5e904aa096c67045e980da421c4024215842a3ebc1fbd473188908567d783f7008e08521fbc2db19de2f242058cdc87971a4c64043c9953a1c9c51a42b1869a0d4435e82f71fb90a861c4835f0ae2092e968817e8133133429884e8804f30c47988dfc804b06dc125401f97122d848778b9c802f233415082b1002e0f2c1e4801f004a196429383f7116a17a43aa91f501324fc401380ff1e310266012801f119a0a841e491f50a6a047c1fb86a301311c9e78d8f2d1bf9196632c8017071623348fd82a08cb3009400f82b1116a14d41fb45fd86b6509a012c01f119a0a841588017004a22d445e852f21de50c445388031191009600b838b119a0a8401291812296213c4298f970fca17f432c924d0b3a151424f85008cb3233429582a08bfb233415080172302214c3f2801f1322142e29783cf89761672012c01f002e0e2c46682a10d82264429791fa803f0f3c158801f004a036c51843cf919a0a8400b83cb095212fc1e7859b100e21248c086bd0a1614ec29085e9028217f2285c017119a0a848c0944d0a150f3e46682a107920f3c8f088c28bfb0ac436188aa8a170ac436088bc89e313fc72d42b191c2005c27882b106be15c42858599100e204c42487370e4e19642fe918126be0e8409c83010d7a43b44a74727802e13c428585710b3220243ab8f1901fe0d7c351873f0a8214d43938991128612c4a134727802e13c428585d58ae216642e5c8071092460a278c50b09e205cc00b943111361bd42c18f570b222234877880310dd142e28584f107960f3c29593f10df22232285c52707ee05cc00b817906be0ac429585cb0dea160c28586a31eae1ae407f859112864e0c78c45cb87960f3c4d986f9013111be1af944a87af0e8409c831d21d907ae2cc88130e6e4dea0d0c1eb2299) (ReplayFast.packedGroup 6 0xa940f8929c863f17140d785d7035a18a40f9945102be38b435d86e71c610a962e685c5002a00742eb86bb24fe023c31b8d428317005401180bd064203042c481710b9a17140d785d7036606b41d9818b051a0e7c1678c4b18a207c40ac8bae83170c840b88037004e17342e281af0362175c0d981ad11ae233c1cf82cf0dea312c62888eb1faa320400387c10d1a1a0434983fd0e8a31bc13b8c6d0bce032416f80ec806f0c8482c4027870200dc056831f004e1b1c37183710519009e18f82a5031e4e1c01b80a9015a009c05188031b8603940668d391246062c4324803863e0a9401b818f270e028c0d6822127aa1a3c34b8805037519ee2e985cd0cf24e1c3b28f5110c90a9618f8037015202b4013838101460074011867b01ba200c0b9920f250a3bfc2a7855d1ede0d644188865054a03446e1483181463e347c988311e76247a418c01d004603740d781b307160ea43dd88490e2e1af417b87251bae0884402c0e51a91200e79d88a28cf70cfc1d08859248622da18fc2810702028c82986c6854b1b1c444831f063621dc12ad0ef10d506ee6df82451b9d00de0138381119600dc18d831f11e223dc1ad81bb2712227a0ddd20f21de241a01bc027054a23bc01b83a1113e4e1c0668dc2806f06bc0138e27035a385c6298c550702232c2e281b305ae0bdc17a8f6f006e1dac3b68775104240e471c851907fa18d412a8e3e806f00dc0de81bb1fb6390415185eb1d563912152c3810502232a013c381054a232c14082a5060206bc0d98027113e483c1d0907705ed009e15288ef019a063c9c380270702232c18080a3100a200c347867b1b924f546e8808d05fa12746e34805831e4e1c47780cd035e0bec6ea81410d82241a013c2a506020e0405181af036606b4924889f100a0bdc1cc839f11ee23bc9c38027019a373c6df8913037a3e343b78861104e223a402c2a5060217342eb86cf10071af40d781b32492227c0a08ebf1b5623ba3b2c0cf10b11b8e05186c724862372152c0a9060206bc0d992490eca216415286e31d7e0bec43286bd1b551b8e05481af0366492442c81ad02521b8c3bdc11f05951b8e054836f10ee17461c493e503250a961c087650d8e02a418081af036649240d6886b0dc6023443e82a5029e05040aa88890a5a38741568df2854b0d8c42c8301035e06cc0d68ebf270e2194066822d1b7e0a942e846e387021d9436381ad035e0c0411481b324921b8c122877b0d1235123bdc0eb0d121a543498f088dc700740d680230dc51d9605190528dc734d407280db1b7d062e0d781b30b1242740c5814f089b0cfc17a4381889a0e02369c39906e23dba1c0c5cd035e175c0d98381241e0e843714567835e06cc92443818eca1b4c05480ad03da028c0d781ad063a0c84146839f07021dec07585670d2a1a3ca288e7d048a387a2b3c1af035a2444715438183da00540d8801d036606b40478159100612fc84e838110d606dc2b38c4b06ad159e91485669007414c4414381803a06b425f909d070221ac3318587036e125c70d8fbb21151dee0d781ad1a6e34d434494408ecb1bdc44f86110da51cfe1dc8f6e8c230c7419088f10c2223da388c35b22411bde1d0920f0b9a06bc2eb81b30dc704e436782fe889b06bc0d98301249207b400a801d035a06bc984808f0146008c37181ed002a00740d681af2612023c01181ef03fa38bc2268e2b01ce036c6e046e39c2a07dc70f844d1c36036c84546d383da028c0d78015003a06b401180952886023c22680db27b11b1e46580a910bd1ae6011801d002a06c417180bd063a361235bc6b921a51a8e07987490b351a762d08d528cbb006400780be8cb748940c94659823e3cd232bc575015641aa31ec38922b518ee1d18efe894f129c920461f87120d7c79442398472196a30dd271096a4bc230cc529079d005e1d180168ac7158c7f1461186b64e22307c7930ec20312024c3710afe444402483b28247067c99581228beb458c79385c2809342d4024910e885b0d7c21645e981fe1d5c99e45d9819e4d522d5c35b26ea1e4a179c67705e5158e7db87ba802f163c77f80170339146e18085c289cb022c04380288093025c024801689ab0b4486292ea87ef4a7c8f943ef80ea3ee21eace711baa03a46a343cb892a121c70d43c9907621147978f1f032a0d4e99e809323510d46067845d095e48f21a6c58d0a350d1e30f827305d6079207cc5df0c0611c48704017802e03e217cc0172165043e00b810e85cb005c95c42e3802e4f0a0a1c01702850b8600b863a85b7005c9c840d7802e035a167c0171d41048e00b81228223005c0884145802e051208ec01702390b1600b865c8563005c1f74285802e195a137c0170d6d07ee00b85d88053005c01441d98c0e016c0fd803104de076404185e1217e1cea137c05b03f600c4811877a84ab181c1f6421b8f820eaa0e1c1c31bd6127c77941c3893a12846f341139f86118423f84851d7a044c12a81131f8611fc242821b1f86118423f84851d7a51d414c82851f8d044e0e18fc308c211fc2428ebd04de044c7e3821b1f8611fc242828580ea4f52137c1c31f86158475e9061058a3d0a0e1c0171f8611842b08ebd00a617fc0d6826f038600a414c84d502a63e9c1428e388387070c03782859cb61bb472e426f9f86014c047905f08fe)) (q (ReplayFast.packedGroup 6 0x43c8e846d3835e06cc0d6831d26660cfc3bd46b98ade0d8418887db1f1509560c5920f1111062e44b81af0366062c42c9249229e04e41d0831d11220bfc435856f0a5620ca0c5c18b063a0952165cf992849062e1c484f5112e062c09482cb112215bc295824e859713d42e685c5003a175c16586bb10d60c4418f853f1d863ea475c84f90d9e3b12165c4f50b9a06bc2eb81b3035a047c165833f0d9e0bda31ac56f0ca5184e6ec83ac8c2317342eb86d10a4117b61c48385115117ae2b785988ba34cf42c4c0ff1e69159e054817a8a3315bc8cb45118b161eaa21ec6af11490efe25f928086931b0c4b3431f8d5e225a176c39d06e63dba171c37b01810a962bd915683b306bc0d68e251c6a07cc34a8e82826f173400e84c31f69043e2e6801d1f91027643080ad1105018e00a8023017a19a4071403f8afa495c260866322e100de39690fe804f005400e8023004e00dc0ec803f0d4e018c04e810f017a361411286e91b1d02760ec809d054a06cc0d782f7004e018c03e8137241e41da09bc8a5019e04dc8e642a5813a018c03e803f0d4e076401381ad07420e7c1a488a5054a246409b8dfc85bb05c437a837f1edd062e2e681af0bae504a04ec1d9007e018c04e81550d4e00dc11288108307034406788a2813b07640d781b3249200fc0d68ebf270e027406781ad03b200fc0d781b31d7e4e1c04e80d1114502766e182af1b7d018e01f86a703b200dc0d781b3035a018c17a8ebf05f60e841a486bd270e0c7c0c18399013a1abc1b1818b1309060e45282a52295018e0d68037035e076401f81ed004e0b5c0318d811b06361469285eb055e00c40df876b0ee61dd439e903905ba36246cb851907fa487a031c03703b200fc0d681af04521a9c00a801d004602f4060810f0b1218d40d681af04521a9c0d9869505021a24349870700c60bdc1d0938707aa1b7c72440638306174c2e685c50bae008c28c82ed1cca14642e2806305c64a6448c42e38d4e06b430986af0a220fac4d7418392721abc4ca406380c6103c203880f1a7d00fe0ec8037004e060c01f83a1073e0b8a1c0c015004602f485c80c085c74e1c19f82cf09c617140d780150bae06b401182e304520c7c34a86bb27aa20d405e42e3802a008c0c480bd1b0a0b8c6c6431f835e00540d6802304521a54344869327aa464c05e42cfa70e171400a85d7036606b401182cb0d76476405e8d811b0a35cc6bd82ad054900fe0c181d9006e07b401381af002a06cc0d6802305ae0bdc17a82cf017a36046c18d85007e138c26f8d7b1b0e35f42f68cb10ed61dcc3ba87d1207241a46c483fd0a3100fe01380150046060c16780bd006e07640d981af05ea36146c181ad1b02363401f816b05c71bb41128d8e807f139c6c3814f007e17b4692841b0f9640fa167c1af03b206cc17b85c50bae0b3c37a882c859f05c42e28015036200740d9802305c60d5c1bf8ffc8307008c00a81d9003a009c6ca80bd021e31d41c08e450ace060c1cf93871ba60a9418893c911590a9645280cd1231060e2b38023002a00740878c75070206b47108e4518e606bc0d881b305ea0d5c09481831bee0ab447889350ba222920ecc323006d062e1d0839f118a18f4497409d91e21abc4894037804e00dc04e83010dee184444f409d919606bc00a81b1003a06b401180ed017a03042c4809d18aa0254a21856707021a5485e8689051a12441cf867d1f7609da04ec015004602f406085891196027447b90bb061e23c201bc027036206cc15281d917b62f6401b88d707320d5c1b9836f031500de013803703b236145ec8bdb054a17342e285d703660e9c146839f059e414c42f831f06f223ac93487570f7a3f520ecc2a5006e17342e281af002a06c400e85d7036606b401180bd02e2076462a8e1707020a341cf82cf05ee0b8c0c1837f11a237bc1598ffd1c890e060b886d283b30a9401b8015004602f40608589013a235c14681b3035e0e7c17b817103b20ddc18fc31111a1076635e839f1ede1bd48ea88ea813b05c40d781b3035a0e641b883bf214a0bd47b7814f189631440038baf07fa076404e42a5806e009c0d78015036606b401180ed017a03040b88589054a0e641b890a505ea3dbc0a7930918a90a9600a8023018206bc00e81b3035a0a341cf8ebf05ee0a9470b9309011e49240a084bf01b6212a152c015004602f406085890b8a06bc0d682a5261207bc0fe814f02aa38bc7a591d91c5a1a4c7fe86eb1d1d0a960d781ad012a1a4c72440ed835e06b46c08d8303de361201bc027035e00540d680ed1b02360c01b81f303e2363c692843d0d2a19f46c48d8b093a364a01bc02701da2f645ed8037060217342e285d70366233c1cf82cf054a0dcc46b8f8d10be36641fb871d0ae22392152c037119e0e7c01380ed17b60c0435c802701da062e46888eb0b8a175c35d86af1b2903b601b8301004e17140d780150362175c0d68023017a0c840c5833f03060dfc1bb82a511ae233c47588d1063e06e435d86af1c6237ec1d886970d021a4c3e08e6f04ee39fc3a280c901da108c16f431f91a223ac2e285d7035a1aec3578e20854b005401180bd03160ddc1bf81830182171400e85d7035a0a9418f8d35011e1aec93f431f835a06bc70a81f91c32387a152c015004602f40c5837706fe060c06081af063e) (q (ReplayFast.packedGroup 6 0x38602a91d901fe0b741c180bf007e0384009894506b60ebc3de879b23da1a9c115896107420e7c2fa892884570c0c148939481c3015416e83831f1a028c30d822b096a038212ecf651c65038602a837f0b161bec0d781ad00460974951823d01c219943878ff70d261a0434b82871c9a4ab47368e1b1cd6179486e88cf0ce2193212ec0551e4a009c960891b1e7623ca115c05505ba0e0c13e83a3073e227c4548f49251106f63ab80e790120312033c4b5070a1c32031c35f071226241d780e7258501862b8835f2811015605f803f0dea00540d881b30046018c13e80bd00ce08ac02a8bd9050206f41bc835707060e8c03084b9116e220c150897080c306b46c081af1b06362c0308695255d08fe25a9408845708fc031827d05021b1c031827d004e08fc13b803f017e019c186822b059d08fe00a802300c609f405e86630b0e00fc05f80670dea06c40d98bd9050206f41bc8fa306ae1a5c1c1827507460b3c6c585891ae506f60d68015004602f46c08027037a0cac07641bd91ae217c46588d311a251241af8571070a0a4411f935c80cf005401180bd035a22440098945121a02a46c08281036e2392031c0bf007e1bd40d78015036206cc011806702e606f405180bd00c60bb41be83570d261a5c1d0825d1252004c4b088e525da0cac974425d835e06b42e888cf096a4ab20dec0bf007e097401381bd0b3e034448f886512360e142af45b98ae23c822cfc0d1125106f612e801d004606f402a80dd1ae506f612e85d30b9a00740d680230cc603746e78dbf1ae6091433c8f5111dd019e37d81ad270e019c0f682ed04ba167c02a84670cc6060c6df8dcf037606f494585b88b3f019c1769387030635ca176c01500464172033c0bf007e0bb405180630d261a5c03388d7113a0e242cf4067a70e06bc0d692ab255a12d403342ed817e0a3412ec1b1035a0df4332825c817f00fc37a8015036206cc011837305da50ac14193870c3a0a2405f805505162f646b983570bd20ed407688e5119e146c44e467b835e06b46c08d831ae6363c6c9826303e6233a30ec71f28560dcc2c588252545174678d88510e8a174228dc4b90a3517d64a2897f117e0d6c31e45d1896a4d122cfc8e50c3622722afc57106be0e9625a870c859f21dc90088f684ef21c405488f281b31a243499192813b0d94920406191ca235c46588dd06ba15b4386403f804615f401f837f22ca1c7410e925e80ab1ae404e403f8e3a15f401f87070d1e46ca01fc5d100aa036438e91650afa1bd42e280150a7e49842d885b5007e157c26183e71ede1c1400e802301b606bc0d881ad0d061a5413b867b051a1ae40f68d831b22364c6c08d731b0e363c6c6826300c2179c20c883681b34594013871d0afa0074011833f1f4603641d180db0d1e16cc2da8015003a167c2a193d50502023a06cd2610749015638e91650ba215f437a801d00460dcca1590ad05060154176868f01b216cc2da855f1ede0ed433d93d50d72056c16745ed876a370a176c1730dea0bb22e8c0150046459405e45898eca0d7c1d787bb1092128438c451b9bfa03347af443d8afa3fd21e4c10f13690c261b6856f287e0acc8cb42ff835e06c40d98c4f1c6a314488141a386da0ebc3de875723521f0c3f2883d0ade465c353943f01fe241c5f781a30e1a149c47e8daf09de0f7448142f78d661ab42dd42f586120eb20d1c52917dd024e0c5809312663d242374093831606bc0d98093074204e417f86bd20ee3e2417a40938316043c4a2894b05ee15c41e4810f128a062c4a582f7087a0e242b8885706be068c32d906b287e4d5407b805f01250f2636f86eb0c390bde2b8885706be068c95d8635107621144238f2f0fca1cdca12944b127e24cc17a88a50712065478b805f01ee0f2217ac1af03660e840a5851b05e905463538588821f0bdc2e685d70a721744087831d0af2133408f84eb0da215e429c86e30699043e2e285d70d7614e42c6857901323cd40a8915f021e01aa2e8c5ed05ee062c1c585c50bae1aec29c858d06be17444a5831107521eec3de87570af2133479a80ff284615d44d184c11fea498c46245d1871617142eb86bb06be0ebc3de87570ba117b617b818b06be06bc2fa833f27d2481c2f686f70da6231237bc1af05ee17d419f93e9240e17b40c581ad063f15dc1af83af063e465a369c3af0f760d2487946b9815202ac48145e99246033445b442d836606b482d431f8d4e1ef42f482d0847f05b43dd87bd0f5a1d5c11f941685ef062c18f838b0bae173436781af036610b4180831105f60bdc094833f074217d4452893f22c63cb499f45f5836606b43bd442d871610b42fa89ae885b0e2c1af81ad0aee1ae4309842d0d4e1abc07f893f063a0b4235cc35f23110c7e0c5838b0d72170c3dd8849063d1ae6185896712b6184636091d4863f458c89a895a84ab130c7fa42098af63fd20c5c897031621c4185820911120d848c44209831621c41858897070a0d8410481290276196c42c4209912e062c18f88910ade095443886b90d4e047c29a85cd0c2213bc10481628d7315bc18583851eb50c7e2c6818b0b9a175c368902884ab062c438830b112e0e14435831f1eb5062e44b85c50bae062c444814104aa21641c486d30d7621ac188831f0d7222447ad85390b1a15ac8af80990dc7) (ReplayFast.packedGroup 6 0x94c001820b0396398c03982511baa01761a3814e807700b4719806500363a04017815f1a8e07fc6fc803b00ba1d3a032c02f02be351c00d8e8103fe37e41f6882100bb1db4032403b87fa083c2088e6320da3f4c41792171c0900b60168e2300363a040f9803b0bc237e402e8e8d240a1db4410863080bb137c017403b805a388c017805d07fa006c74081f303a200bc02d84110846398c738803b0022003c83d80710ed61dd40eb825f01ba135a038c2bd005d019690284df1d1900ee0178c7918f617dc742803b047a09146cb880f091216f49a583fb09b6141c1fc403b8bee3a1400d8e8103e637e401d81d104261dac3b78775104e075c3418e8909ae176c03884670b7a0f9a016c02f00363a0463c8c7b0bfe085c8618d97005a0ff426d815f1a8e104473181130a0e0fbc0728dd4805b00bc00d8e81005a07e402e402d80a617fc10b90c31b2e1424746802f00363a04016805d82be351a016c5dd005a1cf44118630805f006c7408e790122391c02e801b1d0200bc73180911c8e029c73c80651a8e37e463b85e103fe03ac719805b0936411c094816281d701940178e630122391c8368162814f181c3018e331d1201ec107883e8123006c2288e80805f39e400d8e810ce2006c7408df91cf201946a3802f00bb388c029850901d500be180805d0c0a0fa4212802f18ee17840ff80830e761ce4748876d1fbe0ef40df92210ffa0a8c16490471c66083c177832a80cb39e400d8e811bf2011c1218e230bc20b1c1568e630c0a1bb47238e91044210e41de87d70fb21d2c3b6875107aa00ec0d280f700ca13ec825906f05ae024419582a30382041411e80a702f202f46cb443980363a04302842f8ffa0f560a98e04855b0ab473c42df9f5e38ca156c01b1d02011c21882ac858f011c00d8e8107fa103473182ad80de1a94047424380363a0473c8671004203ae3738e8c80e310ac16a401b803637540758d4720be01c20a7c4a31d1103ae00d8dd500fa03946cb90f907a901c634a8e63093e39c200dc01b00d201cc6a38e3300e203ac71141078d263a4200dc01b1c46053c6a380eba88a365c07581068037006c8248e328037006c083c6951ce101c60a78d4703e200c403880751c0a398c3ea8e7909c2137c6fc8e8d01ee1dc200dc1071d02053c6a381f10036088c723824307fa102c2108e631cf2207488484e10a1e13d47448df90c163812121c1071d02053c6a3801b0446391c0f8803100b6020c39d876d21e23a3412184e71bf1090e0838e810036088c723814f1a8e00c402d81f101061cec3b682ad037e179c3448e848037041c740801b085e398c0838e81093a19f4744401b820e3a040a78d4703e2090c018805b0be231e463d88d901d6365c0268097091a0f9c014848509a215a400d881d1cc63f3c39c8082857b137c6fc92051d19090e2f8840b0842398c21c8e78829f01a411290bc820f041c6cb804d0486351c034814f07fa107c0478e790442137c15e8e46829f01a402681f30c0e17843188821103e1db43ba90df1cc610c404782211c8e3f5c86d814e8487041c6cb8097205a3a140f985e1019231dc018842324560b7c410881f04be1db43ba8213037e090c120910b093a398c03a8ffa820f041c0758d46820f041c731849d1d121a0474842c389be0af63748e8c820f011c0348431011e0884723810708a1053e6fc814f1c09041e218853507dd00260f682c31bf200247468f15223e0b1c15e8e471fd200f61008d46801300f430185df07821aa435787ff0012041a161d10122363a3416186e91c8d084684a8e891c8e08440fe8e23008a122c7428451088e112c72a8e7108d21ba4746910121b20b1c15e8df91fd200f411e8e9b1f3a176a228c6ed1cf110de73c86290dda1b9c7488e471d1a008471181f31c66425474484511baa1acc21b84a11ce11ace31484511baa425474484a31cc5114684086250d2e1142356c6971d211a9611086718dda391a06dcff501b519362ad85591c522f7c97d44778c9211da30ec3210b6d17d639d8082877f16041df41cd8a6a1ada001c0030399168620785a08bb7176c82645e98af2462a1a6c531069902662bc8098854f0da415345d186ca3d3a197c32f26b109361b5824c8b3f02b48fc4269872a09a22c4c3951e71082e001820a853f0a7c352455f86221c4228dc52f0bf90c1e08c83890a22028c30d42ed87124a2416ecd330f750b3e8a682b9a2f6201a13ac311280d08ae2b7857113b608ac15f8ab6845715bc1158a3d071247ec3c980cf1e5e452c3dd86e5076108ae2b794030ae2276c13a822b156d09d67928a991e760a0c550422b8ade500c2b889db071608ac1d7928906b62a6405d8aa6845715bc1c587bb0f8621243f291810d7a458c89a8ac9155e052c1d0939f045614cc25d8abe845745349038ac881c325ac2cc40bf815647ba02ac57520d500fe02a8f8d01460b7405f803f01c225fc11583a1073e22b448f80271e4a146c4b8422b817e038402a82dd04ea24d4115884d0ec60ae41d18f1b123d0ae61c19271115909d641a805484571e6c11586a701c202fc4a8829100aa476407f82751e4a23dc1b18307057109d615180bf12a200fc4bf805506fe162c0d7802312e24a8c25c827d0cca0a1c48f91930d2e235c19583071d5d08ae02a837f0b16008c38791450f89)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xcc49940eb804e0054011818b017a366403182770152227c1c285a90345007601380e3035a00bc03d8e25035e38d401f8015004600740c580bd1b3209dc1c2830901260414180831e803b0a0401380e3035a00bc03d8e25035e38d46408c7d18fe0d842b780eb01f20414180801d123224cc1c3822d18620b647f2401d802a06c400e81b3035a008c1bb82e5059a0e0c9df410583da0ec472487c30442088c3f28d491d0600c430385e1037e1db4410850b07d903e641a88f081d70a0401380e3035a00bc03d8e250ade03ac18182af279a246a075c661076100be071802f12fe03ac4868013004e25144b0838506060a4492a87bd01f22394140892918fa496207cc1ad273503ae017897f01c601ec01f828704fa24a41c38013128a0d84472830f07521ef441e8757035a38942e88fb10315038e017803f0e4901ee01f802f136a01ec07180e9896a39ca071c03f03b223ac143802701d101ee4da89850d2e1a343408693035e06b41c584b51c5639ac70d8e6d255a23ac1408287125e244c13182450e8e4a22017c03f005e261403d853101c503a62e685d70da20d2400140e38b9a175c071407b8b260f242bf85d30b9a17142eb807b118a0e2407485b50952130434a81370986265417c80cf08924942074c5cd0bae1a5c2d7858d01c726bc36780838d82000a03dc57f1fea1a5c2d3402f8a7e020c01f91dd021e00bc43b836d1e8a20ec4228f2f1e3e038c2bd807b0f2622b2071c03f021e21dc9208970805f1a9c2e685d7035a4c8408f86590a7e0c74277897712a21b54362802e810700fc041810f0b8a175c35d853f0afe03a407185b081d315fc34b85af01c7156480a40db8b1a474429c80e8810714fc04140a7a28245e2041c5c50bae00fc35d8091126a1abc07188ad014e036c08c808281d31a5c2d840db8b9a00742eb80230982474406d86cf12ee1b040678dec814f038c2e6801d0046029c26091d101b639bc7d48dd3093e3982071c57b0afe029e071897110ee02ac6ca40918af201c2041c57f002a008c1d982e31d4501ee2c7916906a901c62c792610a7e45a2032c7c300bb1f94062405997b61cfc0764053817a19aa01dcbff18023dba019c377022e0e048d7402da2de4972010c4cd0a62147a00dd0c5009e13ba008c5870e1d002629b90188007000c72a81071d0200241fe8403082a10747318e711a8e00447d781a704b900460838e8100063954004841d1a8e105473884031cc600440d38e2280230044723800907fa000c72a81071d02100c731803b083a351c20c8e791f5e38cc0ad8df91fae1dac3ba90db005900460838e8100063954004841d1a8e10640484009800639540838e810022351c0298e7100121cec7d0903d01d50026083800300220084029845908aa39c46a380e91baa01d4004805b1c66189400d4009800600446a38e550066002404140538006395400481071d02014c731860520ae041c74080111a8e000c7e08e5480a700840838e81086639e402980a70ce1014e0838e81000639540088d471f8200240838e810006415c72a403d8b4a067200dc0591f52143c70240118012000c72a81071d02177c0388e850d5a39c423480110c6220847d083d28023041c74086070c06006c719400980123a14008803d1a8d00460298e3303da041c7408c7918f608040ff8e470022388a01ec0091d0a008401e8e89020e3a0400184370876112c2224053820e014c740403d820e3a0401e8e3300a707e40f98d470916388a01ec1ed020e3a0463c8c7b007a004484a8e2303fe351a004c0210006041c74080091c6607e40fb8d471c8e057c21b40098042000c0838e810012388c0ff8d47086e425421d844b0a190026010803d03da000c72a81071d02177c63c8053107e3a2431c820b0096365c17884710f9a1f3c3e888270e9a4134325823d001100f60838e811c8e084401e405383da041c7408c7918f60064007807300da01ec6ea8d471cc60804723825300a6094402e405384a6071c0e582bb0b7a16fc13581e504760baa008c5f904ae46b40e48011001e0b0415d81e904d6171c11d82eb03c500ee0838e810c0e0b7a010c0211a8e000c72a81071d0200ec7d08fc0807700846a381071d0231e463d8777007607b410081f903fe391c7198e231f5e398c07c8e8900a6019400c800f22d6094c31f82ea81f331e42518dd504e201cc838820a807700ec7484065820e3a0412f8273214e38ca01dc821000639540838e810bbe18c4301803a8043000c72a81071d02008471990951d1201949978d97007203e4075ce8500e31a347484065820e3a040388e2303fa391c032809182be39e2032c1071d0201c471181fd1c8e05646fc80651cc618140018e5507b21f247ef842e80e300841068e3280cb0b7c010c0711c46041c740809103ee391c0108e8d02be0192048c0711c4602442458e84812301c471180911cc608649eb4091800639540838e810c0e177c31888211f420bc46cb881f0eea443486f932c80e3041c7408607000639540f98071000642c472a40719042401a00dd0951d11000e001801b1d01014e0f6883e8007000c2738e8d00a601963738e7880a71384001403b8d023a22016d4751c09000e01780031c8e006c1618e808007006c74080030c0a029c731400398f231ec0168e33041e00ec71180530bfe) (ReplayFast.packedGroup 6 0x86429f838905621c9c4cd89250b1a133493187bb03e6512c9be8301062a256449e8eb511bd0af6088802907ca13aa15dc4c10b690abe25982ae84e71c7492b426b87e63ee42de800f07cd08ee1f38098843309ac11d853f043109ae11d853f04d6163c121426b895208ec004871d055e09cc42d868f232508ee048838b0476414c7d880a304d60aec25481fa857700244cb901b13620ac6296826e84d700241e0826b11662284255847684d715cc00483c1078e0f140b787b30ff221143f1919108ea12ac47f423b80120ac4135823a8563216c44c816f078a0f1c2b987b30f863f52135c57304d507ee0fd88c6855f0e240fd42ada41204ec81484cd050b147431082d4847708ec4cb425b878e0f1412d401786f63c8c05883b3016a005a121c57d048508ee11d889884ef477449d4273847622ca121c71d0b6108ee25b8242805f0b5c01742118a4e14e4108858f1e8216dc00182710d862572108c271117507ee067823a8013130c00482110a7a07ec10c88c7211a22620fdc53d042200240fd8219118d08261f0921283f714f421e81fb0a7a08441398209134909ce96287570f7a11bc8a7896884e30e2c137402f8b6e00ba137c3c7078609ba108c53d042109be36087f722c506961ee81a50d4e4adca1d8643088638a2108c5791fea406c0fd80091176084442d8fb1002a228495988b8842315dc108426b82da098e1c58361078e0f143da87b10f7620ec42683ad0dfa1b7c8c04211871605b41e383c50f62084212ec743226a21ca12dd13d1e35094642187e308f507ee26181fb04a1094e391828924a507ee29e81fa84a3130c00488af0b1e402a121c3c1078a4b142ba85f284770f0c1e28f3d032907961e383c30d821412004c0090e3a079210cc71d0b69084e8c78878842321348b1420d816602dc037802883e70d845f441af9e5e1da43dd885317d21b948c04009841a14f400484c30b6a1c8c29e821102de01ac0f9855922f24bec42689730ae606ba108c16f078e0f1408c81f310f245e42bb913c83cb14f42da83c1078639942158e56801308340f284c3042215ac2bb85730012130c7ea87bb109245e44cd8015111508460b783c7078a1ed43d8883b109a194c36e925c841b082c1cb858d13624cec8bc420b8986402a0f8c38906be4b820f2c53d078207c40f289b10b1a15e4266820b07e208346638cc9242615a4088809f019e3792106c42b2015082e29e858d0af213341e083c319b6457c66c8ecb0ad204fc09a83dd07c2479404f80cf1bcd07960f881e483fb118408841e5a63214f40b783c707860f140f984a9097a07f40f2897283fb0afc0fe85770ae622120fec16f078e0f143fc873307860f1406784a483e707cc0fdc7230b6907ce80d897883cb15cc06791170ff106b60f281ac820b0f1c1e183c50f6204120f8c3c7078607a6360850103cb3e5c427917883b30dfc38e821c820b1fc408241d78b22457a0e5c36f1fd500de1c5822d06ba00da0e4d3c5174107060c585470fd506fe0c18f9b013906ce1c691a2836315cc2d141af878a0f1c3d841ad8a8a04163608500802b0f742a085810232478405e909b09a2133c08280b3002a069e3198458834b160495d8f4501fe2114963909a8287163c0a1819c834715bc895419387160d84a18856f075a1b9437591412301062e1ca84b505e5060e2b685a282b70dfc9f3414f86ba50220a2c01316b9005600a84e4802f005400b4123802a048a024c0150091050e00a8142826f0054170411d802a0b6a06bc01501ad044e00a81448223005408e410f802a0b12083c0150561041600a828481f3005408840ed802a09ba075c01503f500a600a802881c7117497b40bd877e158497d4093836e467a03dc54f0339019e2c3937280b3130c2da405386b6502201dc56f0a5e12c44a44033819a35ca017c6c5000500b62c792610a7e1a44035402781020fac6a54023870e1abc8cb401d90923cbc0168192802b008c00e8289005e0eec1db868d002a05c47b785550aca001c1df92a2802b00741448015004602f401783b707760ef414582ff004e05cc7b7825b18aa2f6c0f786c6804f00741448027002a008c05e802f0d2e1a0434983bd05160a0c2e985cd0b8a175c9d680530cf64f641868276805f007414482830ba617342e281af002a175c0118033275a014c013803b017a00bc02c8277252e48d202ccbd900b20ed4076402f804e06bc44f88a310b200bc454403b803a00cc2eb85c50ba60a0c2e693ad00a60dc40c181af035a37046df803b03de17b2029c28905160a0c4678f3b119500ce00e8289051617342eb80270066234c368803f8d86000a019c01d0512009c1ce8173050606bc00a8023006602f402c8277246a074c6288f6f0772491a019c39d02e606bc1b8941f1ede157412d8c51033a07c40a98bae805f02a40e98d82803b007401780e30066019c46b403381c6007403d802f05020a1c48f88f7004e2544019803f106a24d201fc38d06d608b463e856f0522017419e403391ee0054011805310ed007603d802f0ade038c01f81ad06c2389400e828704fa00cc0c580eb119e0e1c8cb8309287e1a9c04980ff085903ae071802f00cf07640744033990231fc1b0856f06f63dbc1c183a4803b00bc03d83610ade038c01f8027003a0a340758067035a389446988f3036e)) (q (ReplayFast.packedGroup 6 0x12017c009000a00bc2bb8575136e50ac4cf40d3873a0c8490581391c0e05841a08283051601a41309248805f0024002816d04b60412002c0050012224c8c78005001226dc06988c1112600bc29382b113561b040c4826302320d0419f837b06ee414c4c092f9121e251c8c081f30d5e21344cf883d23290ac6002800901a6230400a889281a70014004802f072e034c4db826313020d840d7927084c7001400482bf112507ce0c380b3016e04dc15840d3800a00248c78892800b0014069802f0a5e21fc2b788990ada221429581071115034e25a8005005e14ac445859b100e3e9406980c9109200141e383c51e361ed4433816f261a216a0c2c13f1f1a02de05980b7005101ee4c187c6802b062419f9206800b1614002802f0a4e00548c7852f132e046496c89a50ada0afc4c392f323ea13341e383c5106a3ec44a68f0720220c4480b88c702de477c5f44015a31e14ac4d84005805e01ec2958004801712fc00a4005800a0afc4bc4005871606141e08c570016001441a8fb10232250448484871836312428c81b70ee106162b7826280f715bc0c492f306b21a9c22786fc8083025c0b19293008200a2017c02f030a01ec0f982c50ade0f1c1e28ea90a6a31920f4c585099a07a2162c56f106a250412ec92d0b3107ce0c2802f03e60afc08c825c855f1f9436b41f3a31e26c203dc185005e01ea091c73310a23c6a03dc0091356048c2c5807b001207cc7a5894683e70024188831303e62602091c009136e0afc09141f38516239a091c009135601ec4c09319118216440918835128d048e00483031e82258a03dc00900f6230415f8981024626dc16e81f2824747b41e091d909c6048a03dc1190b220024157807b13010abe1d3825d80124764128c725042714d473d41e98a6613b20c6c59100f506160048893030a15bc44c856d110a06340048893096a06142b788990ada22142ce88130cc61cdc998937d10d906160048893005e0f1c1e28ea90b32201c4248fa5111605bc42d8009112612d406980c904b9034e1e183c5094900be01780d30012224c2b788990ada22140c2818da85621e20c2c2af01a7034c8c7818502320afc0c6821307820f140f4897309721654394880911f21f841bd91cb08e907a61e383c30bd607a440388090fde20f428086df0c69063615f8119030a084c004899f001226042c2818d04a219247d8890e84a30f041e282512719063600480a3015a06341bd890e83cb12bc23a4185934a046400489b70ada12e41e083c503ca165c40487e108ea02b448a837b0309079600489b70ada12e41e083c501460792109c0090ade15cc4cf41fb82de0b12069c21301a60b3416582cd031e0afc0698987071212d40fd42cd81a60b344638189030e414c1a080b325f204dc13884b5038224c2166c0d30ade00ba165c16f078a0f1c2b78ea881a7002415f80d285634a4c0cc42718746035c0cc4213857e09c410942af89ea0b320f4c3c7078a16640f4880706661ed2137c56f05963e2a0f4c3c7078a038419c8ea883cb16644c184748247139c7274105850624aa069c271130101ee1b8839d024501261ce807b214900be082833904dd002601782bf0092034c157800910fe222c42d839705610126069802f055e443c85a8049019204a444581e50fea1ccc157888b001221fc1e292f6805f00bc0f488af05aa0e448a7895285ab00bc157897900120ac44b641e9855e00bc4bc83c7078600244b6852d03d1034e0b6802f05aa034c16d8577130e0b64457871d24c10b661e1802f001225b429681ac81a70b6416a80d302da0f0c171852d020a0b7c0d688b885bf002416a82d905be50ac17042e380120b5416c82df01a6262ca15899685bf05b41e383c50aee04143d8852d109a0b7a170c2d502da00241e18997118e14b40d6810485b30b54360839d062e000a16ac0d3055e266c157802f12f20ab629f87230575034e0b6857505b60ab416c82d501a605b42ba82db0af2163c29f87230b61034e1578009131e15d40b683c707860f1445d87b10fd212ac25280d304f6249a16ac2db00120f1c1e2810505aa1ec42968129109a42d416fd17911650b66157800912120b6447f42db855e00bc004896d12f20b66296810485ab0f1c1e287f303c90ab62ba816d078e0f14156854c858b0f1c1e287b4855f14c413b802f055e22bc2c683c50af216bc25487eb0b522482157c2770b1a00bc15782c712e50abe13b802f0b1a090c4c3816f001225b41e383c50ae61ed43ef84ab0ae600bc1e083c508e611d432480a311f23c8c0558878855b1d7c32f40eb88be03aa13bc7232341086635e8020842315f439085b0805f0864017818f042100be156802f07160ac413b4219855a00bc1c582b1043213042bd82ae858315ec29882c4855b163429882c7043300bc10c800907160ac44cd858d0a62090c4d282c1055a22e2166c27111150abe7fa8277855e22ea017c0090432262c017887f05aa00242c6898f21de09da017c0090432262c017884d059a0b1c2c7858d1166263c1c49162859b149c00482cc85ab0b54163402f801200bc16ac527059b14e4138898e805f05b4004821913160f1c1e282c70b1a263c877802f0f6224ec4ab857724b6265a163c57b058b13042d74151907a1d5c99e81511e890b0e38e88008043163401042c186c2) (ReplayFast.packedGroup 6 0x1401f8b0d04b73cec1418b4283e700145d1803f161a2e3c1c592890f861f940c18b9f0f7a1d5c9068a2d096a16740058b98807f0a2401f8005171e07cc5a18233078507ce1198a8b1bfa1d9c3a281f31e463c940519349173d08ce8a782da807f0a2401f417f86ca05fa01fc27d007d07ce516807186be18f201fc005171e001401f8b9f1e4a28b41af8ba30ae22d0c1c383a4807f00145a18ba309720702002c03f0506001401f80710e46096c1f0407180e2001401f8723051205e40618143878a3662093c1d30e2901c601f8283000a00fc156807103e627da038c2bf007f001401f812706c201c42bb814307163c841d787bb1e5e09f41c041438aee0e8c8a783170716000c790827d07b101c60938005007e01c40a1838b04660ca44e5423387164774792832906c2299c52483110d5e0eac3de90530f121e6c051919f036e0a0451c414386c2163c1d1914f033e06741c580d5026e061c0a1407180e20bfc7d883ba80e30d848a7838b00e2050e4208a0c80e315fc0384127800a00fc1198143142e049c53b87930ec61d5c93482d8824f163c1d1914f033e06745b580d5026e44d4426883d1e8a3d843538b530a7e049a0a1c233000a00fc0a18a77019e414c00580a3170212cc18f4233970e0c2401f41438b1e0e8c0cf819d0466050a194c0cf25863f5217fd319139508ce00b818715ee4acc5c3403f800a00fc7ea87bb1e5e212411983c7239a3c6c52c4233a29e16dc0018f1b079101ae29f806a83e7048c512418b867e4b5a01fcb2d000a0bfc8a7803f16d5024e1898092800b062c194800526322a22002c32903160ccc1c589a906c2097c0098fd516ca1eec3de88490eae20f438c86730cde07cc515816d0aee3c848d4933d1e8a0294155800504661eb20f9cfb10312414c585834110324be45ce818703e50cce194818b22ea2d02194c19303150be61bd93b085d70be4596418b83160a0c0c58b8d06522bdc1848b870ade03149008809142e20f485d82ea865309f40c542e1925a0312147c0c50ec24b7a0d9c56f0b363e648c8418b8666062c1ea83d316820f5454480cd072605bc0098b65051e0ca41908ac716f20a441708b0b045a49643ca81b285c33c948e98a2a851f004c5b2836707aa2a245a083ef16160b841cc828e87df004c5b28f251ee628aa1f0c0df078e375a1e9c28907a62b5c15f89f703ce4ad490191ff0d4e190c293852f09524adc59a43d38ade0f8425a83d2834b15040d243e1857e3cec4f34009872a15bc06680091bf90f561ea8b411e760a2458543d585120f541f783210c3a0f821f7c3d505120e7414583ef23ce39241a087410b6e000c1ec86df03cd0fbe0bc868d0d2e0fbc7a0920b1bba448a1f7c5b707c3000c1ec81e70dba480a1ecc6c315d90f5616e82bf13ed0f4e2cd91ff100e4af4524418b83162e321e3c0cf01a22962199c3c7066500268a5876323ee20f400443c98d86522a1e3c2bf078e004c5ce8a2b26a22d921e3c28901860f141e384b51b150f1e34b8d98878b0f1405680ab13cd0f1658280a914490cce5c38b8d09722cb41e28333142d0f168e38fb115ed0cce05580d106650f0e54582a187164c5c94482a0878302ac19943bd87a210a21ddcfd50f763cbc1c088190f262a0a1c0c7931491005e2bf801685ef193c4138380800b001417b4353800a0d4a1dbc0050d550e46002872e801b00140064381800a1fea1bbc0050ffd0d560028816869700142dd434987120e1c52c43478f2629da126c22d04990cf613e8b2c86673c748d4431f9ebe4732184d2b305b10bfe3938a7685f33c940918b868327064c10f42f38ade0d84a0442f181ae4c7a177c2dd16590bae7c58b5285cb15b40a7418b8ade062c596423f86c208fa171c29122b10b8601f8b788247048c3d142df9cf61a5c73342dd896a070216dc03f16f50b6613e8af685ab12d43e942a184fa2c32031c06305410b360c58a58851f0e5c0b78dfd019a08b48a586bd051d0b2e14b92fc858b0c2c76342b1852e1d02131d1b903c601dc8514261874618ec0ce81438262035a04bc3a10286025c77f41578b1e0e741b9872102ae084212dc57b0982493a0fdd1d902123e340a481f384e202cc09b41dd87160d74842419388fa064a0aec813025f1cdc9be401b838e447c00d4105852e0c6c0ee402fa67e00bc8e6403f8b6e00fa081c34b223100be00286af00be3d8495d884501ee040c78f812f235214543a7401d8ec6213492e933f0d7a04a40ae40098dba3d12002c009000a15c41e383c5242a039a004c009005e2604002835f0716007418081050cb6170c7b581290f7619b4797884903f647348c091630aee15d406486bd0d8626ac4db899f12c614d42908dfd12563dc40838fae820b00741808009005e2604002835f071607ca00ec009005e2604002835f071604144738315003a07ce79f8009118200bc4c0838b109246048b186bd0d8626ac4b1814123610076004802f130204144738315000a0d7c1c5865b0b863dac09487bb0cda21240fd918122c615dc2ba86bd0d8626ac4db899f12c614d400e85211f5e439431292e3047203b2082c009020a258c140892b001200bc4c0800506be0e2c009863d075e251c46087bb21de04e442489ab2302164435e9028820b0024017898106161b0c8c088550e6e002401789810b86))) (q (q (ReplayFast.packedGroup 6 0xa7a04ac095014207dc96d40a19c3e07bc71740618ade15b459f405d9f0e1c0201cc42508323552004c107017204bc01c810700ba200405c8fb109ba12d4030859b100e3cbc13e81c9001229ec6fe8b308013028453a8009165507264f88dfd138904be13e80df025e375a083c05d0b26041a0e0c583039904be06780d114a504862a8926a8227047c97f4107a7fa1c92074c36101c102e602e81070b263ec49fe80b9095212fc39282130a5e3d4ca009408817301742c993fd0e4a03a201cc59300ba0964333858108ce4ff4266823d02e6164413e856908c24a141c187251d0e02e423f84811cae36642f280390d060f6c0908e8a8173164426680b902260a640cd802900ea075c29285270d7a0aba083c27d00ba4ff40978533020e164c392412f9f6212d402e93fd09ba0c2403080df1f6212d42c9805d27fa13740018725280a041c6eb8e7b1ce604bc2518e64825f10d43708e8280c309f402e93fd0b261c9408385330b264ff4392920f099a047c80b80610df1041e2c984c501d1018631083750da241542e7829b05a613bc33c81c521ce10ac12b869880bb07247d8805d00c204bc0838571018a20243ab809d284603fc97f860f14e9041e4e282df0c1e15b40838a14825f072429984cd00c201740b98591096a04bc2b880c510121d5c41e809d284603fc97f86f9202e0fa43108f6117161bd42c1856909da116c35a87e701920e02097c4b50b2205cc0e48533099a01747d882df0dea160c2b4845b020e28542b685a3100e21247d2913514121d0c0a580c92852075a030c05d096a070413e8b1280bb12d40e48fb100ba04bc030857100c603144048757258a3c6453280ff25fd04be097937d0f761f0c79787e5254a03141df856d020e2722097c9c1289a15bc2b68a07020e2802030c57100a50176030817303923ec41e1853300ba0df42c1813b0cca09f418f870e80bb14cc26686f9202e0fa431086bd078a1d0c064805d0a8e129409787ec878b1af482a92e309ba01721e1cfb1038209f44f641c9896a07247d883c3078a0f1e2b8860e878b284c297846c85bf27f41dd8a1a83930f0c0e493b90a6a0b7a1e1cfb107860e248fd8063071214bc2af89fe87873ec40e483c5078609f42fe81c1149d0f0e2b883c302bb057406243c59382146c4e343c38a5e298a1dfc9cf13820eee22791c8866715bc2b88a1a862f131473941c9896a13342c88173000e3ec42c983330a6a04ec142901703ae1d0c06386bd0c42449439283a320aa0c5c0e4433382e619942c1837d0e1e14d409d827d063d0c5e2c094370ad2411423f831681730f9405c849486131af49e04285827616441429016839313740e483090665072626e918110a621543f287370392166a199c59b0666492a0e4c593097207246188b32874b0e941dd84030db50eee72e841d1a790e967258e51082234ea1c0c7430da10dee1c4938e86930d242b78a7a869329847c58a7a867b0cf48fa43478aa2435a0f4d2131e0e07a219ed16d25e50cce1ca941c865316743a480f4863f1bd42c884cd273e075c35a85690c421b44076874308c63092157c717055e214a18bcd6b1bd203946dc405da3020174429430989764f7a17fc4b927790b3609f82cc85f3028c1cb861a85df0fa429042eb8ada0d6c25c940885b70c348ac42cd826a00a2150c1350212059212dc52f0962165211cc28900e107ee002871f00e3001403881fb0afa198c38e8707098216d42d9855b09be12420fdc071000a459411a83c5018607ce38e8d98833f131c87b407180e22e34002801316ca067c0f985ab151107ce0098b6506b607cc5a0827d16160e2c0fd8a2b01520c449be92c125a63dac3dd87bd0f822de407f866d10921e243cd8745027208e48c093250d7a096c35380ed233e07840db82fb06462b1a12dd14524fe0d045cb936101022b1a0fdc1f303f62d020f9c01316ca0d6c899419f80e22e340028b9d033e28ac96287570f7a004c9be8b64833f12bc12d8a890712067c06781f31615096e0918b41258204745bc41f3815a264a0cfc01316ca0d6c31e827d168101c611a819f00e2096c1c580050cc607cc94487bd0f861d5c3f2920d096a1674293852f143e07f696583bf017a503c0fe41f3896a07ca0cfc07104b609f4792819f0ae20a8403182cc85433c9425a82a084970d7c125419f85ba27da038c25b071601c411a819f05d612e416d42eb960a3c8451242db829e07ca11ad18f000901c612d8235096a09f40cf80710543166ca04880710260d7c15088490e6e46041d886bd26020c0440d4235800a0df40c44071846a12e45128a8300e22cea12dc2eb142e0b6c12d42eb800a0bac1778a77072e47ec297800b17010bbe0fd82ee85d72e1c0c188071e5e0d1c5c3800505d6060c40388490b160dfc950920b226a2daa175c183100e3cbc1758a771bfa0cf2175c03f05d50b6e13e82ee85531e241ad8387045a0aa492c42d9896a0182150c35f06b6280a12dd20115ed08d61a4819f046a26249778a82846b27dc4e580cd277900363a8800c84670e2c2dc41f380c2279a0d8c389262d067e2b8856d1449035e7cc80c481433cdc7cd81b0807f0e8c11a837b05f200f413880d7026e02840cf403d8262042401e4005800a00fc586825b000a00fc5868b8f03e62a2c8e782a1168507ce002823303e6) (ReplayFast.packedGroup 6 0x27b42b881ca820702d40048a4f1e4a0b3c58b40bb801202d452780bb078e27b205dc009065a02d400482ed149d018679792a4801302d40048061017615bc081823903970ae4a124103816a002403080bb064a0dbc2b786fb057e040c4ee836d039614ac297800515a6044c56a84b923fa49020e5c36d023e15bc2cc880710123cbc3ab883d22ba490437e829715aa1a9c0e7858126ed040e08192030a4e047c19281e70d4e4c84277828b2189040e15f80bb0ade1bec16989f5020650942cc800502264fba081c2bf06de15bc40388091e5e20f4a0c86a7285e4b7c4f740f78a56001205dc1cb057e26fc90181e70c0214bc3538a5724622952030c0090ade08fc00480610a5614bc2428b2902262cac11c84b90785018605a800900c21bec2b78599100e20247978757107a20d44f88f450d4e0ac41ba942f0175017e02f80f702f902ee11c926d13de018c58f40618ade08fc5294009816a018400480bb020614ac11c82bf08fd040e1cb810313f615c4901819b03d5040e19281711e9615542b585991e56201c0818b2683d708e456d40bb8382496c05d41cfa4062b5c9368ace801329740f5800914b2476c4df8571284a201c424925b070100268ed89bf0012480c51f4061816a073c0f5845b166214ac2978b431672044c59f8061030612b440993c1106a1cdc3728fe113f5116e0e084850a56476c92d89f708b62c8a0f5ca5d0a56070452c41cf816a120424581cf16622d0c1c4819b0ad615c47a589fa839f07ac8ed9323039d07ae24691db03d51236596917b100e50942b693231655122e5298a5d14b20e2c0cd856d2646295a240c0b509160704240448b83822972242c52b1659120636c8b3083d7166440388490712460c0f589f688a70f74965937921310b3e25c82ce83970a2451f41038206072a213c37904390ac65688b3124d227c205ac2dd016a0ac45898289016a0b741588b1324ca2c6456684270c4e27b2213c0b505ba0ac4196c2bf16250ac61588427165612e42b68481001201c429584530b2a2c7c4038809063a21243ab80b122c60cb44f84481884e2cac25c8ad123fe20d44f84427884e0ac61ce9265064a0a2c15880ba884f42ec4f89323166215c49008ad1047214aca128809101a1d5c41e87dd023e46a47a2922701461a9c321923124ce12d45948a9b01020fac21343cf8b9243221e4cf3b15b90c662b8819a85ef20f43ab836d23524cf437f80a301fe190c26a42338bc60bda0f7c4bb23fd064e2958318817716dc1e48002816b0b7405a838b01764a240c98acc81770b7405a83a70f761f0c42487e52306460489a80710d7a2c442c8814b273e07bc29383cf162902d616e80b50176064e11c84b50b96453205dd1db01760b644ee40bb84664b0492d89ee816b0b7405a8239090a02ec0c9447f93f6480456d40b588fe08cc0c990bb090202d205dc52b07161b0492680bb00c1121629585d48903018411f447f95b615bc23f4193832627ea23fc23f15b509b62958070833750948c28806816b2b6c1c592890f7a1f0c3ab87e5241a060c4fd90bb167d02c608b91af21d202d4058854f026e066c136816083d715c40f542bd8b020af223ec535246d0d56337867306a90926802824888f70c4c6ed43cb9c3646941e540eb892a3f341f180ea88db00e42364477868242ba239c34101f900e6239803907e111ce209841f08423562238cd6727ba10346ae446da8363592225c44b149511a6525844b14d10b6e14882da88c708b42c4445b8616116a21ec363045a10f222dc6c308b5113611686c10b110a761a0844c821b0a74086916685b71cb43d282da88b74d3c2e14455954a0a4455644518a5a140a227c5b7266e000a0d3c1a701d9112e0db8a3a888f125424b83e508c200a2154c757055205ea21cc3110871012e1bf858b2332012a222c2852411110e36086f1227508260148111041110f633b87b6887706dc55643a187421d02149c39106960edc14982b6869f0e2c40a424b8aea092a081c34f0205046e14b91048217042c08d802888730c5455241ab835206ac3d644378cee35e221ac6af06ce029a219c6c11e1907160e28028885f23b48b143ab862a0eaa134c7a30f3209a2216c36d25c110ae3918d98885315e427643fd8c5e020469343fb80e20fe61c5918725110c0e6fe87670e661e8a01bc303052200da14ac29522c50fce0018f671cee1b8473f43f19daa3bf420d8d6686a7502c224869c81ef03dc1a943ef87164bba1f0c56f27190f6e25a914c87b32004346933087ab074c70a432d865a4902157c237055d0f4e36093c0878b0cec15a43c383662b42197c32f24b10efe1378b30870344e41c043998b6e020a1c0d13b14a10df689d89f0863f12d40a7402f9ec220ec797802e861312e40a742df8ada183a169c4b903650abe1cf8fea853f0d841af89ce8537148c3894299815a434212cc0ab015a2772104c583041106161ae83611611041e0288106826b04d40c241cb8732072a11cc0090471095e1af861284270e2432d41f786fa199438740e98ade03a2070c57106be03820e7c5710ada27d2027c35d2895012e0e7804f009614420f7c533204d075e1cc88e880130a2400441cd899a1a1a0e4c54f205d04be2e08f84820f3e04273870e8087011c02184ea8143134c05040b99f5e449417d40a18d96)) (q (ReplayFast.packedGroup 6 0x27c104400d8b2204ec81481730a6a133428e85830dea20e431086d10b9e119404f920880030004829800d03120d0497c833f02320afc8c785930e4a12d401a8001231e0afc00684b50b261c9427a85b70a561b047898f0d0a82131201ac139006a150418b4041896a01045a892b316ad01060a782f30ada2d8a01ac04103310036000818906824be4829833f02320afc0c3803d016602dc09b819900d205841c083230519000625a800d000200d42b880e903420d940df859b100e20244248757227205f457580ff01a61c7c30a8b0881d300d4000800d005203a4877811c81d315c41e98adc806b0004006802913ca277c2b680e9006a18544f540e98052277c87789e0800347fc0068001034200d426e861501d100d627a85830e3e0dcc8df8e070d1e10ca000c00d0186063c014803501ee0b5c09c90ef142a21d42b680ad030614ac360819b100e2024406942105360ce43f0874513e2117423c87c70cde19cc3da86470992132c1aa83770e9e1f440858a1320d21504000812d1afd042e140859f13a904060a78a1a806b280417289fc801b12d408585710262166c403880910921d5c0068035284605fc07f80a30c2a44e4a15858115e244ec09c8f4101a62b6c08682710ab60f9424c868b092500d60d0800d821615c42cd88090eae201c3f78fa5109204c40c7802903ea508c0bf8101006a029489c852b0d8243bc006826f08b5003647a852b0cc604ac579845107d614042a584a5019600320fad18315b9042e09884b50052277c87789e1285627ac08586148263189c25a81310342188c0e0d42b01d30a0c07441a1850602d2098c4b5005204c43118029026247fc0c780f705ae43bc50d88750cc614ac360914d0256201c4058a1310923e943f787310e560df41f584510cde19cc280854b09964bdc0658281025a27543a983b7059503de87781a101ed04c68ff83f913f90036006812c825715040fe411d80522bd40df8adc8223044497d411b9c1e3c0427d8eec82272bd492c8b2a821300f41d181730dea47642c5811d06fe0424951823706ae1a848f6403d830e00f409882f1026d00f61d18271033a042401e855908e503f617784a481ef44e450440e99e7627ea073c35d0755035e90189ce80530a8c014823e809f26f415f8a42808b2bec4f08f3715e900a6140804f00521bd41bc804503821124400405f8d1e1a5c8c94045852e0c740744029906a017c014804501ae0a0c08f852701ee4c74199821281af011408f805f0a4e00a407e80e7064a4b2435380bb03d6035ca0c40e7a4022712022c11f00be00a4022828301cd042e2b7857113d5039e29383330a56001498e81f4808b00a407e80bb148626f45268325008a039a02fc8350052013c07e828300bd01163ab883d2352011407086a705ed017e08f807d0666093c22d85991012203441e87dd00be0dac169920328321bfc50a89d50d4e190c93f923314264bac31784bb0779017e2cc8809107a1d5c15188f513c2017c79b8f45071e2bd435393cf063a0bda074c0771fd101167a29419137900a641a93db1e6600a429383a701fa09b408f931d14da0ec43e187e5025500a636c83a7009e03f405d85991012204c41e873707620c0453681eb07c218d432186a7096a0a5c0ef807d01fa0ca435180a301920384196810b05a201148628029261e5052070c29927a6291a027c0e1038220d40748527009e0c7419283010226047c0b1812902360ccc0fa8213851e480450441f5851e2b9a08dd3db0425044e07480e1009e0c9407e852f023629ec52189c514e618040898a74823703a429380fd009e0c9408f816302520c7408d812b843e07aa074c0e1009e0c942c9825081c30f640278325063a0c0407e80f700e207d441a82af01c20ccc2cc88071e5e49b49e740e1a7b60e2410980e901c204ac50842af817616644098737260a093e9f98a42845712d406793ba840301348b641f5845600142cc880710263cbc39b83b1155249b4519404f809e3d0a08dc8130e6e201c79793ea80ef0a5c0ef81e10215013e29380fd0506046c03b880101fa149c141811b00ee476c237853b009e1a4c1d2847f0dad01de2c987251a923924536811f02c204a412781f5040238d403b8e82849f08ac127411b8506496c08d41e182ee0aba08dc11b052e0e7c29380fd0b261c946a48e49023e14d42a0844102c246dc72b81291cca1014a008599100e3cbc1eb81f5040238d474181e1260e18da23fc8071026212439b913514de2ba44d68b688883137c22043d7946a3c5c55842cb8c5e1bba07ec3a305960a5c09c83d7063a077c75f81e1240e3d04905855901aa042c0b080fd04e2011481d82d0874b403c9a690c51fa60e92165c2cb0746481c237c39900e1013e25a859d1012204c3ab8737009e2a44547846f13a1013e90689d313aa013c4e844338b6e10ca165c325059649941d184492375116e57d92031435093e1cb824e88930e040fd4441a18a13841684353a8160d4c22485a108810f0e2058ef080ef01dc279438189ea0e621b7ce0d09fe3b9a196c237211d0ae62f286392872192a0ebc36f03ad0ac63608daa83d707ac526423f85ba00220f5d201139d073e2978a1280bf0db48fb824f0b323e6c02f41cb845a468a081c52f170902ee2b78571139d002600480b5149e02ec56682390206) (q (ReplayFast.packedGroup 6 0x6fc595400985ba01040988a5d07760022098c00100820b74004823921de20a45294041808204c439382d5078e27ea020c1310e4e04440208829000101061cb84f506320102098c7270012000409882bf047243bc1678b2a82633c94000407786ea0c740f08077052e3a9c0ef81c4825b0c2c52f411d9f62000201ac9f1165215c4a11817f0a820f7407f80a30069044611c8000821b0a24000410b9e3a05fa081c35b061e0ea2080c30505c503a61ad930a81af0a4411681b7060a1eba03acfb91f4e01d40cc4041808227c2069c35b22fd003600682bc80ef0c7403b40538b02111a022c38d039500e629380388077002458d40298b0a07a2000c001008a014c15f803b072e08ac2b8856d13c90006022803b057e00040298029148226f40df8a46807700ec1e380d68077034c01d80d70002014c5268a45097e069201dc0d70002014c069803b0ae214bc33f8598805f474c01740d780a6011415f802913be034c1dd89ea81a750ac0224053a402014a04fc54124fe4bec26786ba80a7014c16a80d3008a014c15f828305be027a069c045057e070205dc28113b501ee1f581ac80a70114145807b01d2011415f80010176014c0698f8b108a3c7c90640d380f6011415f800103d5014e01480530a82006c03d80e9008a0afc00089cf034626ec4e18313036e0c8474c8697096a386a03dc0450516011415f800128564f4c061871f00f6160c1b980292336368c0db89bb037e28da029c045057e0004080805305160112029c52f0052000402282bf01a6040c05d80d71f16014c4224103808a0afc000802906e61c7ca15870901864f4c25d8da3036e47fc4dd4101a402271a074c045057e000403d4053808a0afc00080bb00a5034e4e081ef14c501ee01480e91381014e3f2825a808b034c00080451486014c16f8af4808b0114080807b0206011408c80d300a600a45a8810b278e0b845c5410b85f21442081c101008a034c029800114ea01ee056852b00e247d41e8807b030504060228101015a12e42ce88090fc2040c080810b09721674403884922f201c2085c00101a6040402284b90366463c53d4103a3ea0f443e3410180a6011401480d3231e4f1c5a8825d171501961b181b700c9034e069856d289a0402069c1010712034c02980290abe2b82080c0d30002014c523802905d6290201dc029148200ec52640d381a615b418440fd82823d1a07bc3c5048d039e1858b4c81bb0adc19a80e681a70fec0298045000200a406980dd07124bcc35385190b562d8a06eca87063d034e0228307008a0fec02980010052299418883b10f7a1e243cd811925e6144435380a3233e06dc51b828101a501868c389ac80a7014c03080dd100e03dc10f8afa81ef03dc03880dd100e014c0308001148603f402240f781ba201c0298061008a18640058af281bb014c00080611a66290a030c00100a60114014806101ba002c25a859b0b3a15bc08140dd900e3cbc3c98809107a0d22030c04501ba03dc03080fd826a0e5c06784b524e203148fd914b0ece151c29386bd0e6603f207bc67f01bb0114000805301ba002c2858a7281bb01140008053101a1e0c0148a61009612d479d8a53050228cc06e81b714e612fc70d40dd946603560db8313105501861ed807080a7000402280530232018406a800b0b5600a42858ade81ab00a452090ef00e24bfc2858a4480c3014c000880700c2204c39b80dc80a70bb40294057a1de01c2029c4b5008a0004029802906ba015c00580d50ade146c54040d580520004022835d02ba015e25a80d480a712d40148001008a012c1ae80d500a6152408c851101460e2c1d787bb0f821f0c42481ab0e8a1f948c0871901e203d42ce805704ea01c48fa84891c364ce40dc81b70d7e14bc1aa85f481ab002c1c58a63075e14bca164065860a4e02031c5351ed9011602283c700c50116022800101aa018e022806300024ebc7ff89c50202183c1cb833323f6198c96581ce808b0194022806301920e240ca8f2f0f764dea032c0450ae2019407b800101b903de900804481bb00a49be8a4080d304cc086404580c603240008069008a0e240ca8f2f0f7626b44f2856d05fd018e06e800100c603dc080c9c505be2852031c00101ba0404031857101c206f49fc410180520114952860f1e5e15b43dd937d140101164de8045063d03a601492011481037600080dd01d203de1e380d481d327141cb84b5019e47ec6e484bf039d037616c8069800200a403489bd13be0e241ad8793035e47ea034c2ed000212d41c5814f251202ec3e186630fca04ac034859c81ab480452140d394ae0774523409f8e4e27d2020c041001101a629789c6801b05dc00640458ae215b44e44041a1de27da01ad30f1f5900362c0856908c20af2000c001006a003415f9265018607ec0a1400d800201c42c8813b2052005401a800d096a137435e80290b364f044048757107a011402091ff23920402006c00100e2003401ac001006a4994a158004806b00040389209006a14d42668591027614742c0828500ea03741ee84bf256100d629a84cd0b2204ec28e83a3018e0a1403a80d50221004629a84cd0b2204ec28e90290c4205cc37a8fc508be03b49719437050a120c0da833f002100362c8813b205214d4266851d02e61bd42c18839001a1d0c086828500ea) (ReplayFast.packedGroup 6 0x2a120e2c00114e107060008a68837f000453c41bd800225f20dcc001172106d60008b88836700045c141ad80022b8a0d1c00116c106860008b54833700045b3419980022bba0cbc001161d064e0008a4a83230004583418b80022be20c4c001158d061e0008aa48307000454f417f80022a5a0bec001147505de0008aac82c3000455a415d80022b2a0a7c00113d1050e0008a18827f0004510413d8002289a09cc001140904de00089d8826b0004561413380022cf2098c00113f104b60008b2e824f0004546411d80022e6a08cc0011725045e0008b36822b0004580411386d2159a088c57f1e9600b205ac0b513a202b44eb40b5815202ac54a40b3800202d4592409f80023de45c8408d80022bbc3648b0a80f74e7470b4043859213c4001403d87ba4b3c38184e8806b01ec53d402d807a0052014c02b046a00542c68539048500560158235231e023400a802902a6057c0ac858525e613340c4905323ea010c1a085fb1e0e0f9c8e2820d0a4100a600a802b046a046497990530a6a47d4100818702c6427405982cc802b02348c7802b046a046400a91f507be00a404f802d08620f32016c3010a76058c0a0832b006a0a0401640b780022be45c88b89238e2cba046c02b046a044c046858502321334829853500860cf41508165027e02da046c113011a020c0888e48822700ac11a8535023205aa088d18f0e49043682090a90a4100e62368039021a0fc420b8eda821b108c9ff410980022be49d48b5481df000423440e78002176451d409380024e4a041c00108722d541898ab480db00045c185d914fd01860008af916aa2ad45c481b7096e386a027c00117060c445ae404d80022d1433a8714807f00045978b6d024e2ad2016c3b1036200b201ec57f0056036c11a403580022d545c88b89225a2db2016c00114b6048c542402b906a00ac141804f007e00ac016803d1e4a013401a901300c24624036812c80c33c94030404d807e00b4015803d009e298401a839722c6214c3b480cf032e01b45a34035805a076401f402d809e00fc2bf802b09ea00d4049918f202601841c580e701de0e8c31d80830d8204548c08ea3109a4084026883d021201d429f802d09de0d4c3538adf232a2d62084c54304a903be520842f14c9039e535914f01ce4622030c6c123aa0e240308ae4812700d4027918f16ae2d449598adc8107163c130407b94ea4acc52140598a860162027c10d070243bc027406d8a7e04642bf806c809f00fc8c7914f0afe05e403d8083023214fc7d8804f256601b453a408380f61abc015803f231e15fc8bc8435109a15cc3c4879b023214fc7d89053014601b457a809305022aca036c2c700da15649c2407b807e463c8a78a7b22f2214442987450ed2046429f90530146033c0c8812902c601f40418b8b095e03ba01fc00100f600ac01f8ab914d100fe000803f007a04245718b6125662d9a03dc07b021b0a0c01540f9a4f248ec6f0407ba1de01ea06ec5410035031618881b701b901ee00080c506ce00ac357827d15f24acc5c4803d14f2029c0058b830a5a01ea065c3670ae619243ae833b00b903168c7800121de2e4201ac27d00570afc015803523ba02c4589918f0c222c72058c2bf09ea00d4058914f073102c61c0803523ba00ac05880cb06c2031431e80f8819747747d883c8816300d401580b1019600d48ee802b056203e679d8a40819700d401580c581f204f479291dd018a048c53240c5870e033431e8dfd26aa0cc43b3876906021e5c429826503a20b9c17d40b1a3ba463c5ab4049a6521bf201ac02b006a004c01d4035857e13d4015810d022616dc05280490df61c9406290bb006a0d8405880cb051a0c9c16240b1a17602c405a8301069d03160008b4b0f0a2d541b0834e80930004015810d022613d41ca80a50b6e0314088811723b60c940248b7d0516469c3be8aca822300040688110818b000427a802b021a044c2db80a5018a04748ed8b7d0e4a0c2c7638fb125190476000918f16cd044e000920b1e8203242a78f4b0d820e54088c6770e3621443cb873320061e8c9d28ae2821b00ac0098001056229a2062c0011722476c5aa40138002004a015c02b018a04642bf858f1d46062c1d940c58002031415f90ef165d02d600080b4819700045bb91c715dd031687782bf006b000401a40b582462dda01ad27b00023c940918b88805743bc15f802b14a63ec479d8a42805700d401586fb05463ec404180c5016a2caa062c6af0189020e29f857f02320b1c2ac901503aa020a036d0530312046403480b7027a058c0368476818b0e5c062833b237903160b78367014e458c2b98113109902d62b98434806b0afc01a404180020102052c001266d00d60008b2f14f20e4c0b7802b06ce1abc8b180a7109a15cc5c490531f62002c0518af9170614b401a8442805743bc15f802a808310ec577402b80563c9402081d914f62cc457d80cd08990106000918f172100d63c4832e8057463c5988b8b1f624d9c57d400988ce00ac1f282b91c6d0006004827d00010026088810d001202d48778001023a002416e80b513e201042b880c50cce201c404880b1f4a1fbc3ab873102fe508c01a80a5077e0fac29489f10ae2010425a891d1ed21a9c36081930dde1404339866f0c5a152c264834b25ee032c1c8404193e2))))) (q (q (q (ReplayFast.packedGroup 6 0x4c019818702fe093c0bb813506c602b400d871f00ba08b41c6804b02f2464c0f3864302de441a025c17f045a04d41b18177026e05b40259265087a0622025c137071a05f40a692408067004c0258033028e0cac0f0403f8346006c0d640338026012c15b80c30e3e0dcc141805d0e123604019803f1b0500ce13191b9006603ba025c02d0096036438f82830aae03ec00c81e3012900fe0e9804103e900c612391310f0d0026026942b054200a4026942b0062004c0a38009065609f406f81951b850026014804d2856004c0a3832b0012042403d4009809a00a4018942b0cc6004c0a3832b1c82024c11583a90f763cbc01f86810d261a5c72193b7006e002409580952106403a01fd42b0026051c9d14037a54a05f2018c0312856004c0a3802d0cc60044195838b014a16dc7428cbb006e024c095939d07523a5c3dd81bb01f209141208dad0f5a48cc12780811aa100dea15814704fa00da018d42b0026051c0f4832b002201c405285b7007e09f4084939d1d2d00a6026802900b600c20f6c6c303f9024e049814306ca06820ddc00103164a1c0cc40f983664a1c0f5405b802208fa01bc3b10f76212407c403185020a1c02680292856004c0168239009a50ac06f819503da00046e18223042e08841078dcd1b7e34a46e0860700b600c42118dc9009a50ac33184a90d2e08741ac8036832b033c0688212806f000406f82650026081401b80cf1326065479782170f7606ec1d4818a806f07140c981bf038200dc1094205800239220f7c287018500c6018902507d9078606182b71b0900a6026828b03c20a8c01481ef03d206d40a19137043507be00081ef06b64a1a0f7c38b03fa195c0f740b3a58202ca0f0c28b0002004c0fa81a3034200a41c286570271013602681e08337004c0cd41e183724b040f0404d8516078416482830d86013203fc36505220c349c082b5040a080c358862b00fe0a4a164c15d03c206e4009819b06b63d2410842c5a31201c215ec0d102590ade15782b903210aa60c581b526ce04b2147c193031a036a146cf2f0f760dea142c72700b909d60b6835b01520aa210dc013013a068201fc2d70d9204b401f80d1050e118c0c541e588ba079207ccf1b2582080207bc275051a0a141478d5e81ab1704a3340cb879e40ea062c3cf203d01860dc80130336018409380010bb101861cf81b9240e015a00dc001005a006c0d080f70271006e062802d0002018407b8137036e0d8c233823d018602b406a801b048e1e0c19b821a818b00b4000806101ee04dc0db83630196082407c878b0f121e743de80c481ab1e243de878b0f3a00b4000806101ee04dc0db8363231a1e2c3c0802d0002018407b8467047a030c056801b805a04dc0db823d01aa1abc09f82090a82160c00d8d9d057a1a346d140f9805a000403080f7026e06dc1b18467047a030c0568025048e190c19b81030f7a1f043cd8745233e167c09f85830a82006c15e8d9c81ef15d41fb406188ce08f401680c3015a0584030801b218244542a083fd036501860168143015a000411e81090aea03dc07f816d08ce01843c787910f72117425780f90a9a11d470d81b9098e0f4426285832431018611e8467005a030c08480ad0002050c0b08363004a091c6f08643067606e415b81b300c218bc34a8d9e856f160c2ba8363015a15046ce82bd056e1e8478f91f2857b1a9c37387070d26367a07bc36301ee06020c1c18300760c3c09642b9815a02a409e423b847a0abc0548a1c813308ec04c80511e690ac61c5839502590abe05580ad01b50a868ed802c85370a6c0fe40e99eba03a214dd2c503dd0a6609b80ab02690a5e18d860c851f0a342048d6c851b09d4142841f080e3582142c42308420f0a13ac47127ba10942078ee884df1544866426d89f213ec7094265845604b41c981be84c3154c84b425d868e474212dc11f08f909664269134805f1de40174211870a0bd20a7c38b23ad038e2c685390421036e0a780db012226f206dc0e313ce053c2bc80da81c70e5c8b188530ed24a944f0814f04b2279c391853f00b216d44f184c113ca033c071873310a245e212cc277029d0176141805c83cf04dc0c6817c81ef1d6c3ac878d0f3a03da02ec2bf0026079c144821f026202a41458183007606dc189939907720c84100805d041a50ac38480c31b010196703832106820e8202ec2910626087c0db813106d215dc357806500ba032c3cf864302661e0c09580d5022d079e0f38289043d079e38f82bf041a04c400981e70d5e00ea12ac259015227d207dc3710b161c7c7d186550e161bd40b883211f1a476407d8e9f076a0d5a0c6c18d046d094679d81ac846f00ac11a4083a54e062a000c001002608da000c0830602004c000801504a20c4412a8287035909561c5835f01524a243dd87bd10921d5c8b1817b00e203fc23e4251862204e2041c2510026020a128c281050e04b479d818a8003000421c424f80021152121c001089508fe000844e828b00040a2401f8002007a0a3c001028d08e600093a6846f00043c2422b80024aa210fc00115b1084e0008a5a841b00045a24209800228ba100c001164907f60008a0e83eb00045a541ef80022dda0f5c00116e507a60008b6c83c300045be41df80022e5a0eec001145507460008b8c839f00044e641cb8002) (ReplayFast.packedGroup 6 0x1b60368077225e15ec071804f01d246ec1c18289148a2c0c2168afc812f01b403b91a10132025c0368077009e03a41448a4515fe0ba429f80d90b6a470425484c11606033c1e08afc81330a0c145806d00ee026493080ae8133013c07480a901320c4c0db807700da0274151828b047a4e6419080a4815f013c0748a9d146a02a41c980cd132612a48d9409985060a2c0368077012e027404c809b1545027611e804f0b1a14e492b80f8813301dc04c809b83ae029204cc04f01d20da458a8a63015237f41c9822d019a1d8c3b387890e8a34aa04bc06d24c201de391806d8512045479d805c80d71634160404f857e005c08881b28043005c3c98a72802f005c8ea8020802f0e9c027816500d6008400b838b0aee3c8498c8a4480d7008400b806b22ea2b4c1d1804f0b1e0e9c0ce86c30d8203640a5807080d700841c59289074e1eec424806b0c2201c2035d20f226a0362010c021002e3d641c583a7075e1eec797884922c601c495292c11502483c06c401780d6008409f802100d6005c3938a80802f0084035804f00da2e5403b80e9002e048c59c4077804201ac03683ef172901b6010806b1e4a09f47a99133167101ae0358fb101d101ae1b0838b075e0e2c02783a70f761ef4424916302a201c202ac7bb02050086010835f01d2013c1d381108043013c38e8801009e4594010806b074e013c088838b01d204ec03680e907160c449be8055028e1eea036ca6325c22d62010c06b009e15f48b2871d084e13048c583a700e2008487782ed14c501ae027806b1f1a052404b80d9014a1b0c00181d922ca05247c6858f02e615f437a815b0182424c04d83f480d7013c035806d018604ec0f9406da2ca013a035c04f0982013c2c7857d2011013e1d38013005a01ac074838b009e04742bb8f20809f03a40a2838b00260e9c02790ef0cae077c08c801100d901ae0a2811526fa1eec4248f1b015d009634b806a80432bcc56f90ef15fd00760128467003a0364361931324ba01c4429853f0b1a13343b4933f0252008428e812f0c42415404c401d804a0074066914b0d7a1b04038814100410076012801d022e1eec03b8b2903e22b4c1bd930501d22c5454e8125052d01de012801d022e1eec3aa8007073e02740828b4f15e605d403b4105800e4c14962814d01d204140b88f551525027601281170eaa02740b2c11101d1045e1cb8f2f10924cfc38b917902521af40108070804b007408a8145004a06cc1ad863d015f09f408b4025828a20a408e85731f1620ec7978dfd04f6045a00ec1890ec61ef400e814526fa37f402e81b2803b0594074865f0eb61e3405781890ec64cfc094884d072e45e438b86bd0d86008406c800500e200748568dfd16b6190c59a802504fe2aea0b2c1890ec64cfc09487bd109a0e5c0dd918f02c906ee2178717043208d20c4c23d0eae197c074883d23221e4c79787bb02ca0624233815b098a12bc94d41898f261d5c32f80e90ed2214c1cb91790e2e08d435e8021069a04a41f4835082cb20d45af937d057e2e120a6cb15154609e456f4147823221241d391810d7a1b04361807101b2163426685310042498c0a58a7c827f09f459c413b8476486a074c13f01d2288c38e813f01d2288c09d8a13238204fc8d080a4827704ec09f89ff21de468450f413b81d2200451140f9818608ec6cc40e981d2271c09f80f901f7453c05240e981f2287c074931301b103a607c8a1f01d2284c37d813f22f21b04429876906424cfc00181290a7e05a40b282fd023e27fc06586af1cee13ec73040f981d2284c13b813e81d303e498c89c70b5203a207cd17513e503a63088a1e81b307ac0748b7522ca03645b480e916ea2ba4141942b16424d9c5b740e981b22da40748a0b031a29bc07c8f2516de0a0c1818b2081f303a45058ae901b22da40c68a6f0506473c59040e986da03645b480e916de49043ad878d01f20a0c59040f981b22da4126828915d103a607c8a6f0aee03645b48f7b24e21c9c3b18b210eae09ec8f98ae881b303a406c8a6e81d303a407cc1eb0b1e0b0405240e981d22dd45b7881915d20e2c07c8315050e2aaa07cc57306c20eb432b87bd141620d441e8f8b169103a60f580e91002478c1d887bb24c23cbc9528a6e81d31c740f540d98e4e2c841c592711e5e1eec944827d15d102cea2b83e6814b16dc5b88002802b005402e8131025a0ac498a4015854600540c6805d042616ac0964095850a05f2026cf1b0425012e025809503fa013400981f503d20e2c98a8008812b004c04a80010126002405286af250e0682052c09500121bec009804b0e4a08fc747859102764e2c814409580960136932823e8097004c02581cf03fa04e40f693652296050c066805c8097004c02581c1038a474c004404b80260e5c98881f524e21d8c41e8f61001100ce3918058805307f40e9813080130134014800900660a2402680290012004c0198fb10096024e02d81a106be04e202dc35b06ca050a025c029009a0024019827d009602cc0da404b80520024026801300663ec4025805b03ea068409c92c51eba084202dc04d0052002401980131f62012c13e809500b6024c098409583d20a6c10087570f7a034a049c1d304d1016e05592410eb61d5c3a287bd04224d24096404b828e061c0bb8135026e058407492408067)) (q (ReplayFast.packedGroup 6 0x4afc96a854f1ffe1a5c966402b85120084a15819706c60a2c0ae81b700ba0a0c15180750f4e1e1c7978009057e37f4093920b1bba00aa03ac0a301523e5410440218042022c02e402b9b02444c88a90c11b06363c0fc8d2480430a2403a8021055e094a010c02b002601741b8818d00ea0a24141828b276a12bc068802101be0e4c6df8dc9112a264c34a80ad1b9a07fc0bf402b8e4600aa045c12300eb0a2403a81910026068c1458135036e022c14180d1011e06341b893b501be36fa047c08b051201d40c8801303460d8c1458135036e08b415b93ab0f4d01d6045828905060a2c391808f018601d405a80d101224dba03ac03305060a2c040809f221e055c932839d00ea4b540029303012e34f204fc28901161c8c04780c300660a0c06f809f01c2034404e8d770d0610da04fc0330116026e04e8894811f15fc058808e81170a0c02e8723011627d4015c57f0056023e8978234811705e414482830136030c215805c810f458c0e8403d9e360832006c3dd0dea00f400684e908be021c0d340778006010c019805780860564001815f0e4616d426080770b62156402b90b680ef15e400140438006057c0ac8077019e010c2c682c70115010e03b80cf008e023c037800302a6057c0ac80710086027c16384c10ab202cc06540cf82b2057c00180770af242dc2ac826f099a16c4848869100f9032e03890910b6e010a03bc0cb02be000c261826f00b21c74043815302b210c403b8071008616dc2bc831d03aa10a2065c15902be000c261826f0416153c27540c5938a02ac53a407d80fa397473a81151ca102ce2da831d0e3a032c830409f81aa0f9a045c047016501f603e812f029a392a03ece5b0232393a03bc58d218e10c4137851c80af011c2bc81da80ab1634137821501d100de360814502e5000e0a9815f02b20c040b2831d0642000c045802d006e483c7a080710ab2427c1388093009e4624096807725f606d201bc30102ca0c74190802d012600dc0d09389038100de0b2831d0642000c016815f0126056401b8143037e01540388397013e4b840da86630179015618e8321005a050c0498159072e4b8497f81b4806f059418e8321005a00dc02b81cf02b60e24797805480af000c1808165063a0c8401b802d0126056403e838b02061ef43ab92c500ae072a03ec3890362040a02bd2ff058900de0c3816100ae05f4146803680af0584907805680070594001920f00fa05f41908161063a00b4049815f006e3d8c06781af1b9501f60b2831d0642000c907815302be0564180807d014e3d8c06293050f761f0479787450f06081c95280ef013a03cc13e8194818b06fc0678dcd02e203142f7810d039905d698287bb0f7a3cbc3ab815b258a4a940e5400382ca0c84038831d005a057c0a2817502c2029c3608e7520a2000a0bac09306024622062c0c502e105ce04b8ef482e313bc266906120010596009832b057e012a0add2a5039d005e20d801682a3107400b414d8832005a040c081002d052e20b80168293105400b41478842005a0a2c52d002d04fe20880168277103c00b412f881a005a095c40b002d04a62048016824b101c00b411d880a005a08cc403002d04562008016820b0ffc00b4101884a005a07dc423002d03e620f8016814f18bc00b40a5814e0292010c18d004103de962821a81d314e412e40b184be02c2071c4bf08a5002e005812a81b30dac12440c1a122185c01c40bf8826005a057c1fb00e246fc00240a784da384427f8f0e8087010c21f40a59c163bc427e8ef8813b12cc00b409b84aa0abc56a40998506037a01cc03908b2005a04bc3eb002d005600a820c80ef034433b91ab0662129a036d269045a099c3aa406b88ae03dc00b4027802601c4360823d02f201ac061940f0cc604ac140801724663ee480681610212009a035c07100260a0411e801b021206d433192cb273a005c6d083eb228e366a027c13921de050a024c1ad21de062a010c05d1e76064a00ec19902fe04040d640178042005c036801d169e06cc1618b8500920aec03540498d2e005c03681b3003a2d3c1618b85004201ac00b806d036600745a782c3170a00842bc804f01d2012405191a90eaa045c7fa8a728093005c036802100920a940d9404980da005c0d9801d169e0b0c5c2804f01d2190c95a80bf15e6199c5bf402180da005c29f81b2803b005c03681b30a7e01b400b81b300ee2e1400e858f00921a9c00b806d036615e402780e902da1c7492b85ad0e0e2dfc92284a90c8644742ba845d033d00760368017009e03a403b8b8500921a9c539801d16fe3da457980a906ca06cc01087630eae05ec07f90610ab209ca03bc6af009101ae02780e90aee0124353801700da06cc2bc816d16fe491479b845d0eb61d7c2a687e3098e45dc0f2404980da005c0d9804900d614c4266844480d7012400b806d01f606ca024c06d002e06cc29f801700da01245c281b30e3a005c0368049170a29cc00e8b7f072e06cc02780e90cd22bcc1b480a900421d8c3b4875710a605ec07f806b22c62e02035c58d099a17a41a281cc809301dc00b806d036601240358b808093013c074806d0aee0db400b81b30092029c06c914f14e501de00b804f00da491496e80e880db026404b807724ca01b203bc097013201dc144809b15bd01b6036828915bd) (ReplayFast.packedGroup 6 0x457c2a7801f004f14d4365825b1e0e194403e401f821e3e8a00dc1410a6a02e40b440118042007c00981a1005a00c400d801103723d84015883b10923c6c045401b808a004c01680310342016c0da92410eb61d140558281003612bc04681608023004c01680310342016c00880710d82198c2c1801303420004013818b03ee09f435382b1025a0af422180870b12149c0a2884d06760e6c05e402781523cec013812c803f004c0168029007a00041c580310cae004c907801e807b0004009809300220b12014c0130716000402e8031012605b42e186570f761ef442481ab0eae20f401e82571ed600a40a7408d810203d2030c38b1e52460201ec061007900a634d8028811709f40964017802e3b4c6aa813b1d91005e0458017023a3b9a045cd5d022a3592041cce901f633ea03fc6c122c644fc37740758d2600e2036c69300d5017e2df83e308c9013e6a0812f1a79010672b8e7b002e352201fc145014e1bca018c04b0042050c0098139009e4df40ee87bb1e5e483c0ad40298c1219bc7a2922724d208ca011c0050036008c05584af03de362a011c001036a006c009828102660e1c0d1835f07521ef413a80648037008400980230052006c02f81608037004c01080230052000400280310036036c13e80408063004c049807f248202ac6d4875701861ef413e82b1075100a600281b5034604d40328031005206dc06e8e1a8047004c0118009095e06d409a801f241e05d2011c4af006206d2002c0210986004c0168023097e130c01f830100ea0ec426184bf0046020c0028075002612a43dd87c11e5e1d1495281cb074601b407880c9018e007a036c27d056d001609e813500ea12a403682b90009020e26184bf004600fc03a801300fe04dc09c80830262034c56287ba8107130c0118013097e00fc03a807f003609f406d407f80260c04049929480eb004c2548161036a017e0a18073015609f4036403f898612fc01f805f036a02ac0a1405f898612fc01f82b9000a130c25f8023007e004c14c80ab056e04e4187809307160ea43dd8fa50f4609f4098403f8986004c01184bf00be01cc01f8135003605fa039c18b003606d201fc4c3002612fc011805f007e0c3c0f0405f8986004c01184bf0952017c13e806d028604f409c813126921cd4069406d802601b40da81a1057a15d4085406d8026024c039874501e20ac403687bd0eae03dc068813280db01b41d49349030501ce3ad87c101ee01b60d180d30265019600281b480bf04d40b081370716092a011c4c3097e0a1c010805f0026008c37d800900020c8c0f04023850e130c25f8021050202dc000802280bf008414384c3097e0004009806500be0a04011c02326d204cc40c820c804706440d68197043e15cc011406585020aa202ec0130059011609681230369010609181308077046c1b784fd09f2382200ac015007500ae0418142800b00140158361074e000413e8563026500c609e93630026068a015c005005300241d380130346007c9be87bb1e5e483c0e58dfd04fa04ca002c191000a1c741ec8ae1062206441d3811124c2036c52385c3022e1eea002c19107160e9c58481110a7e036c98a8ae1023e2c241d381910222036c1c5931515c2061498d8aeb229e4c7452380050c3e460a010c021055a007601082890516017403682a3008200c401481a9045a08bc118802b031e4994032828f011a066400e81d30f4a1ea43cd878300fd00ae02e8029045a00c4020806d054600841448283051601140c980cd013236fa014c28b05060a24010806d054600c40148065008a0c8402080df032a11ea014c03100da0a8c010828905060a2c01482bf005601169db90c1038e1a5c25f92d501020654697402b85160a24010805d005601b4020804500620a0c15180752506078c039940f21160f2c34b84bf0102353203ac08b0d5e01d2045c3d5033101d61b3808b00ea07f2045c38d01ad011615f8238805300c4141828b031a098c022816d00523132022d265006200ac036836700ba0a240228199011a0e3416d4045831a00c4020802b00da0d9c02e8283011600a40fe838d05220c1489892590efe1e1c3ca82030f4e0394022408b80ba0e54144802100da00ac1b380410152091c3c3878f1e3e15dc0c0878b0f0200c415387ad05560364321800b0102029c1034031808200ac036836700ba0084144828b02fe08b4045818f00ca079c0bb816d015200c2045c28b0129010603682a300ba0a24145808b02fe023c121816f072602441908041049e496412c4091851600ac045828902fe01b4047824300ba03341c9822d05060afc0bf81370aee02a41538dde811f01741458289011605fc116802b00da0d9c010818f00ca079c020816d0aee02a48988755107606041599418811701b4015805d004250ac14482830516022c9328005011e0194357809080cb0e740c6828905060a2c032409185460c4c131804103a61b14758869f0ef9023e0db818f051e15dc190912b0081022e145828900da090c0db802b00ba00846fe87630eae20f415f80db0aee508c07f808b011e028c8d48e9d01b5023e1b3945501b615dc071408b8102026a03ac0a90f4e4b94934406d80da017401090bb00e901b6015805d0512004c09c806d035901d6144825080570084a15802b033501967a0920b00ca))) (q (q (ReplayFast.packedGroup 5 0x9ac060404d8d261a54004404b802e04ac0a58eca8093012c07c80488097012c09280bf1d99012e76a81151dd1012600c812f029a3b22022c68d0011006600c8ed31d9604a476d401980323b9c08c8efc803304140a48ef080030064000404389ee0002019c0330001010685b8000807f09bc000403d84c20002018c059000100be0888000805b0b1c000402b854a0002013d1a1000100968a780008047406c000401d9fea000200dc53f000100562bc80008027150c00040118e3a0002006c7230001002e2608000801316d400040078d820182001d16500030074009802d009600b400180010646081414386930d2e1a340f08e3f1c76002c07d80f90252001c69c8e3d1c72022417e908302aa0bea001c02d006200040118003030e4d8c004801101cd000e001802d0035000e0118003047a00b4049803100020e2c00a83a90df619942c1846b03ee1efc00486a70e6201a432b8065001a001c01f8070802b00041d8827d0f76005479788491bfa0132011c00302c2008c016804a804706840de802d0062004403481bf005e06e4332858308d607dc3538025001a008a012c011037e0e5c00380a703a2051403f400d8b0600142a083dd024207240064003805a00c4012832b0006004401381bd02c206840848073037e4e740178d3503720204014c6630015009e01680250656024c018800107160ea43de8757258a009c01481970092019433180710016001a014c02d00620094195809300020e2c1d487bd0eae000c08980ff00c60b12013d269005100960168031000200940138011001215dc1fb8029a6c606b2013c001012607849ce8e17271203ba012c001021201ec039401b8022012a00cc57d0e3a16b2003c0190d2e001a00cc007003614d48d084c500ce00840008e7b0c8a009c34a8d4902023a0a003c007013a39ca003c5350282001c290801900d61b3400d84cd22be153c27485f101fa18da00fc147024a02fc6a940198282015400780070042000471d8e3d024a38e2003c141000e02e4007c32300ed001e0a08faf000e0bec1908477068e03a40b1807500361c948a28106800f001c00d80a102821b3428b85131f6a006400786930072007c0b1802509064114075402587ce017c26c401f803e00946768101177d00960a380f9178d007e0418bc28037007c2c680250035007e00d8535003e007400086970d26009c71e8e3f01f238ea013c3230005007e29a86970d2600e427380628037050400d83210646010c29a816309ce010200dc1410a6a006c7d7852122be1b2c366854f0ab6009c076801f021e0d0c320909502d1006e0a0829d05f61b2c36685350036) (ReplayFast.packedGroup 4 0x1a006c00f004600941cc400b802200c2004c01b00121a540078023001200348a3800b04d6424436081451e1e3b7c0a88d6e801f008c007400d8046003c03e80090016008c006804707ce035401b400d80460034007c02100e100360a2809700923bc2004c017003600340118009002a01b40388057001e054c11385b7003d005600d8009002a00ac02a40178042006c00e80170032008c417861721223e9c143822902ce047c24340198046006c0388019006d007e052803b025203e4027401980360064035801d010a007c01185b700d200540228052803f005c00d801900d6011c1f385fb013a3aea00cc01b0085005e00e80230036030400c8225002d007604e8023003600fc00e8027008200248e1806f003d009e00b803902d201e440e401d8036007427380511d76006c01e8009002a42ac3428fcc803b05ac02392f4802b006c01180270096013400c8015091e007405792e70012051404b8ee70d0200b2025c027008601aa016c1450385009e0118237004e503c7dc4027804608dc0258667005a07248a3861721223e9c0b184e707e5008e0138697004500ae346802a809f1b0477a400d801a0022025c65d1f7101260278101027e396a00fc09d03f6025c0a28ee68033012400c4017802e007c00b804b1aae04146af40558046)) (q (ReplayFast.packedGroup 2 0x2009c00300510006003800f002e2ae40068009006600bc0028013138a49a41b48a7b0c9a000200bc00d001200cc0178005001627145218003002b069453d400b9572003a003c00900160024019800f005e00548c186c1000e4d0442a91d506be033439b89fb260a02ea00ac0090066003c017800d053e) (q (ReplayFast.packedGroup 1 0x3142578003006a048c13e8a5280070024019802f000a004400180c31b7100060038001072e00340048033005e00144e2801500260022000c00f052a) (ReplayFast.packedGroup 0 0x24019800d000e002c0008a75005e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30577 : (runProg 6 (evenMask 217) (s30577,get4 s30577 0) p30577).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H4_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z512 := (m.sepC 10 (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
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
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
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
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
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
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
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
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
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
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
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
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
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
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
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
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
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
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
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
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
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
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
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
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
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
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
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
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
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
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3923 := (m.poolC true [25] [16, 32] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4145 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4279 := (m.poolC true [19, 37] [32] 0 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4325 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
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
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4377 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4673 := (m.poolC true [42, 47] [16] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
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
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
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
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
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
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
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
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [12, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6057 := (m.poolC false [5, 27] [12] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6173 := (m.poolC false [9, 15] [12] 0 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6293 := (m.poolC false [15, 17] [12] 0 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6297 := (m.poolC false [15, 18] [12] 0 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6345 := (m.poolC false [15, 63] [12] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6525 := (m.poolC false [27, 58] [12] 0 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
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
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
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
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  intro h8 h16 h39 h60 h63 h64 h72 h76 h80 h88 h103 h106 h120 h124 h127
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u24 := (R u88 Z1201 88)
  have u29 := Z1466
  have u93 := Z1467
  have u42 := (R u106 Z2136 106)
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u63 (R u45 (R u39 Z2396 39) 45) 63)
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have good : Claims4 f s30577 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3739,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1009,Z5118,Z1009,Z1009⟩,⟨Z1820,(R (R Z6112 u16 16) u80 80),Z1820,Z1820⟩,⟨Z2575,(R (R Z7300 u16 16) u80 80),Z2575,Z2575⟩⟩,⟨⟨(R u8 Z160 8),Z4152,(R u8 Z160 8),(R u8 Z160 8)⟩,⟨(R u120 (R u88 Z1234 88) 120),Z5275,(R u120 (R u88 Z1234 88) 120),(R u120 (R u88 Z1234 88) 120)⟩,⟨Z1954,(R (R (R Z6348 u16 16) u64 64) u80 80),Z1954,Z1954⟩,⟨(R u120 (R u88 Z2875 88) 120),(R (R Z7477 u16 16) u80 80),(R u120 (R u88 Z2875 88) 120),(R u120 (R u88 Z2875 88) 120)⟩⟩,⟨⟨Z465,Z4332,Z465,Z465⟩,⟨Z1413,Z5468,Z1413,Z1413⟩,⟨(R Z2210 u47 47),Z6640,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R Z3183 u61 61),Z7801,(R Z3183 u61 61),(R Z3183 u61 61)⟩⟩,⟨⟨Z696,Z4535,Z696,Z696⟩,⟨Z1552,Z5711,Z1552,Z1552⟩,⟨(R u109 (R u106 Z2360 106) 109),(R (R Z6932 u16 16) u80 80),(R u109 (R u106 Z2360 106) 109),(R u109 (R u106 Z2360 106) 109)⟩,Z3510⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3794,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u88 Z1032 88),Z5152,(R u88 Z1032 88),(R u88 Z1032 88)⟩,⟨Z1836,Z6192,Z1836,Z1836⟩,⟨(R u113 Z2615 113),(R (R Z7408 u16 16) u80 80),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z244,Z4195,Z244,Z244⟩,⟨Z1304,Z5338,Z1304,Z1304⟩,⟨(R u39 Z1987 39),Z6436,(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨(R u113 Z2928 113),Z7533,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z502,Z4379,Z502,Z502⟩,⟨(R u76 Z1445 76),Z5522,(R u76 Z1445 76),(R u76 Z1445 76)⟩,⟨Z2239,(R Z6708 u64 64),Z2239,Z2239⟩,Z3306⟩,⟨⟨Z776,Z4604,Z776,Z776⟩,⟨(R u93 Z1591 93),Z5809,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨Z2467,Z6957,Z2467,Z2467⟩,Z3569⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3876,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1102,Z5209,Z1102,Z1102⟩,⟨Z1856,Z6272,Z1856,Z1856⟩,⟨Z2731,(R (R Z7439 u16 16) u80 80),Z2731,Z2731⟩⟩,⟨⟨(R Z296 u72 72),Z4235,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1344,Z5384,Z1344,Z1344⟩,⟨(R u120 Z2070 120),Z6536,(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨(R u63 (R u60 Z3005 60) 63),(R Z7711 u64 64),(R u63 (R u60 Z3005 60) 63),(R u63 (R u60 Z3005 60) 63)⟩⟩,⟨⟨(R u76 Z548 76),Z4447,(R u76 Z548 76),(R u76 Z548 76)⟩,⟨(R u93 Z1485 93),Z5572,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u106 (R u76 Z2283 76) 106),(R (R Z6786 u16 16) u80 80),(R u106 (R u76 Z2283 76) 106),(R u106 (R u76 Z2283 76) 106)⟩,Z3392⟩,⟨⟨Z908,Z5060,Z908,Z908⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6000,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2508 113),(R (R Z7069 u16 16) u80 80),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3617⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4130,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1161,Z5236,Z1161,Z1161⟩,⟨(R u109 Z1906 109),(R (R Z6318 u16 16) u80 80),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u120 Z2773 120),(R (R Z7458 u16 16) u80 80),(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),Z4280,(R (R Z351 u72 72) u103 103),(R (R Z351 u72 72) u103 103)⟩,⟨Z1374,Z5434,Z1374,Z1374⟩,⟨(R u106 Z2177 106),Z6588,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R u60 Z3060 60),(R Z7753 u64 64),(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨(R (R u76 Z612 76) u80 80),Z4494,(R (R u76 Z612 76) u80 80),(R (R u76 Z612 76) u80 80)⟩,⟨(R u29 Z1504 29),Z5620,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2322 109),Z6850,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3460⟩,⟨⟨Z980,Z5091,Z980,Z980⟩,⟨(R u106 Z1753 106),Z6060,(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u49 Z2526 49),Z7101,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3672⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3759,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u88 Z1016 88),Z5127,(R u88 Z1016 88),(R u88 Z1016 88)⟩,⟨Z1824,Z6136,Z1824,Z1824⟩,⟨(R u49 Z2586 49),Z7362,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R u76 Z181 76),Z4166,(R u76 Z181 76),(R u76 Z181 76)⟩,⟨(R u120 (R u88 Z1242 88) 120),Z5298,(R u120 (R u88 Z1242 88) 120),(R u120 (R u88 Z1242 88) 120)⟩,⟨Z1963,Z6368,Z1963,Z1963⟩,⟨(R u120 (R u88 Z2879 88) 120),(R (R Z7484 u16 16) u80 80),(R u120 (R u88 Z2879 88) 120),(R u120 (R u88 Z2879 88) 120)⟩⟩,⟨⟨(R u76 Z486 76),Z4347,(R u76 Z486 76),(R u76 Z486 76)⟩,⟨Z1418,Z5479,Z1418,Z1418⟩,⟨Z2220,Z6656,Z2220,Z2220⟩,⟨Z3206,(R Z7811 u64 64),Z3206,Z3206⟩⟩,⟨⟨(R Z720 u80 80),Z4548,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u29 Z1556 29),Z5720,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u109 Z2364 109),(R (R Z6937 u16 16) u80 80),(R u109 Z2364 109),(R u109 Z2364 109)⟩,Z3528⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3816,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1039,Z5163,Z1039,Z1039⟩,⟨Z1844,Z6208,Z1844,Z1844⟩,⟨Z2628,(R (R Z7414 u16 16) u80 80),Z2628,Z2628⟩⟩,⟨⟨(R u8 Z261 8),Z4206,(R u8 Z261 8),(R u8 Z261 8)⟩,⟨Z1315,Z5352,Z1315,Z1315⟩,⟨Z2030,Z6496,Z2030,Z2030⟩,⟨(R u60 Z2947 60),Z7548,(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩,⟨⟨Z512,Z4402,Z512,Z512⟩,⟨(R u76 Z1456 76),Z5532,(R u76 Z1456 76),(R u76 Z1456 76)⟩,⟨Z2247,(R (R Z6733 u16 16) u80 80),Z2247,Z2247⟩,Z3319⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4673,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R (R Z1627 u16 16) u24 24),Z5960,(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨Z2475,Z6984,Z2475,Z2475⟩,Z3577⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3880,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1117 u24 24),Z5216,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1860,(R (R Z6293 u16 16) u80 80),Z1860,Z1860⟩,⟨Z2754,(R (R (R Z7443 u16 16) u64 64) u80 80),Z2754,Z2754⟩⟩,⟨⟨Z300,Z4248,Z300,Z300⟩,⟨Z1353,Z5406,Z1353,Z1353⟩,⟨(R u45 Z2095 45),Z6544,(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨(R u63 Z3018 63),Z7733,(R u63 Z3018 63),(R u63 Z3018 63)⟩⟩,⟨⟨Z556,Z4452,Z556,Z556⟩,⟨(R u93 Z1489 93),Z5588,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2301 45),(R (R (R Z6792 u16 16) u64 64) u80 80),(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3399⟩,⟨⟨Z931,Z5064,Z931,Z931⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6008,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2512 113),(R (R Z7074 u16 16) u80 80),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3632⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4136,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1173 u24 24),Z5242,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z1936,(R (R Z6324 u16 16) u80 80),Z1936,Z1936⟩,⟨Z2780,(R (R Z7462 u16 16) u80 80),Z2780,Z2780⟩⟩,⟨⟨(R u8 Z360 8),Z4296,(R u8 Z360 8),(R u8 Z360 8)⟩,⟨Z1383,Z5444,Z1383,Z1383⟩,⟨(R u106 Z2183 106),Z6602,(R u106 Z2183 106),(R u106 Z2183 106)⟩,⟨(R u60 Z3067 60),Z7770,(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨(R (R u76 Z616 76) u80 80),Z4507,(R (R u76 Z616 76) u80 80),(R (R u76 Z616 76) u80 80)⟩,⟨(R u29 Z1508 29),Z5653,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2328 109),Z6858,(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3465⟩,⟨⟨Z986,Z5097,Z986,Z986⟩,⟨Z1765,Z6070,Z1765,Z1765⟩,⟨(R u49 Z2530 49),(R Z7151 u64 64),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3682⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3763,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u88 Z1021 88),Z5136,(R u88 Z1021 88),(R u88 Z1021 88)⟩,⟨Z1828,Z6154,Z1828,Z1828⟩,⟨(R u49 Z2591 49),Z7377,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z194,Z4170,Z194,Z194⟩,⟨(R u29 Z1255 29),Z5316,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1971,Z6406,Z1971,Z1971⟩,⟨(R u120 Z2883 120),(R (R (R Z7488 u16 16) u64 64) u80 80),(R u120 Z2883 120),(R u120 Z2883 120)⟩⟩,⟨⟨(R u106 Z492 106),Z4352,(R u106 Z492 106),(R u106 Z492 106)⟩,⟨(R u60 Z1426 60),Z5509,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨Z2225,(R Z6672 u64 64),Z2225,Z2225⟩,⟨(R u63 Z3229 63),(R Z7822 u64 64),(R u63 Z3229 63),(R u63 Z3229 63)⟩⟩,⟨⟨(R (R Z746 u16 16) u47 47),Z4568,(R (R Z746 u16 16) u47 47),(R (R Z746 u16 16) u47 47)⟩,⟨(R u63 (R u29 Z1566 29) 63),Z5745,(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R u109 Z2421 109),(R (R Z6941 u16 16) u80 80),(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3534⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3854,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u29 Z1057 29),Z5196,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1848,(R (R Z6234 u16 16) u80 80),Z1848,Z1848⟩,⟨(R Z2651 u56 56),(R (R Z7420 u16 16) u80 80),(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨Z281,Z4212,Z281,Z281⟩,⟨Z1323,Z5363,Z1323,Z1323⟩,⟨(R u39 Z2035 39),Z6510,(R u39 Z2035 39),(R u39 Z2035 39)⟩,⟨(R u60 Z2961 60),Z7585,(R u60 Z2961 60),(R u60 Z2961 60)⟩⟩,⟨⟨(R u76 Z539 76),Z4415,(R u76 Z539 76),(R u76 Z539 76)⟩,⟨(R u29 Z1470 29),Z5540,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u106 Z2269 106),Z6766,(R u106 Z2269 106),(R u106 Z2269 106)⟩,Z3333⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4687,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),Z5976,(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨(R Z2484 u80 80),Z6998,(R Z2484 u80 80),(R Z2484 u80 80)⟩,Z3593⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3884,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u88 Z1122 88),Z5223,(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨Z1865,(R (R Z6300 u16 16) u80 80),Z1865,Z1865⟩,⟨(R Z2758 u56 56),(R (R Z7447 u16 16) u80 80),(R Z2758 u56 56),(R Z2758 u56 56)⟩⟩,⟨⟨(R u39 (R u8 Z310 8) 39),Z4262,(R u39 (R u8 Z310 8) 39),(R u39 (R u8 Z310 8) 39)⟩,⟨Z1357,Z5420,Z1357,Z1357⟩,⟨(R u109 (R u106 Z2116 106) 109),Z6560,(R u109 (R u106 Z2116 106) 109),(R u109 (R u106 Z2116 106) 109)⟩,⟨(R (R Z3047 u124 124) u127 127),(R Z7740 u64 64),(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨(R u76 Z594 76),Z4470,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u93 Z1495 93),Z5599,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2314 109),Z6837,(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3427⟩,⟨⟨Z936,Z5073,Z936,Z936⟩,⟨Z1712,Z6024,Z1712,Z1712⟩,⟨(R u113 Z2516 113),(R (R Z7078 u16 16) u80 80),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3639⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4142,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u88 Z1180 88),Z5253,(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨Z1943,(R (R Z6336 u16 16) u80 80),Z1943,Z1943⟩,⟨(R u63 Z2802 63),(R (R Z7466 u16 16) u80 80),(R u63 Z2802 63),(R u63 Z2802 63)⟩⟩,⟨⟨(R (R (R u8 Z377 8) u16 16) u24 24),Z4318,(R (R (R u8 Z377 8) u16 16) u24 24),(R (R (R u8 Z377 8) u16 16) u24 24)⟩,⟨Z1395,Z5452,Z1395,Z1395⟩,⟨(R u106 Z2187 106),Z6612,(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨(R (R u60 Z3075 60) u64 64),Z7776,(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4518,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1529 93),Z5666,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u45 Z2333 45),(R Z6868 u64 64),(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3493⟩,⟨⟨Z992,Z5104,Z992,Z992⟩,⟨Z1800,Z6080,Z1800,Z1800⟩,⟨(R u113 Z2551 113),(R (R Z7192 u16 16) u80 80),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3718⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3769,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u88 Z1027 88),Z5143,(R u88 Z1027 88),(R u88 Z1027 88)⟩,⟨Z1832,(R Z6168 u64 64),Z1832,Z1832⟩,⟨(R u113 Z2605 113),(R (R Z7402 u16 16) u80 80),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u65 Z226 65),Z4183,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u93 Z1286 93),Z5325,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1975,Z6424,Z1975,Z1975⟩,⟨(R u120 Z2887 120),(R Z7521 u64 64),(R u120 Z2887 120),(R u120 Z2887 120)⟩⟩,⟨⟨(R u106 (R u76 Z498 76) 106),Z4370,(R u106 (R u76 Z498 76) 106),(R u106 (R u76 Z498 76) 106)⟩,⟨Z1440,Z5515,Z1440,Z1440⟩,⟨Z2235,Z6692,Z2235,Z2235⟩,(R (R u63 (R (R Z3235 u47 47) u61 61) 63) u64 64)⟩,⟨⟨(R Z771 u80 80),Z4584,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u93 Z1580 93),Z5777,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R (R (R Z2458 u16 16) u47 47) u64 64),(R (R (R Z6945 u16 16) u64 64) u80 80),(R (R (R Z2458 u16 16) u47 47) u64 64),(R (R (R Z2458 u16 16) u47 47) u64 64)⟩,Z3543⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3868,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u93 Z1083 93),Z5202,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1852,Z6256,Z1852,Z1852⟩,⟨(R u49 Z2682 49),(R (R Z7435 u16 16) u80 80),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z292,Z4219,Z292,Z292⟩,⟨Z1330,Z5373,Z1330,Z1330⟩,⟨(R u8 Z2045 8),Z6524,(R u8 Z2045 8),(R u8 Z2045 8)⟩,⟨(R u106 Z2991 106),Z7702,(R u106 Z2991 106),(R u106 Z2991 106)⟩⟩,⟨⟨(R u76 Z544 76),Z4430,(R u76 Z544 76),(R u76 Z544 76)⟩,⟨(R u29 Z1475 29),Z5549,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u76 Z2275 76),(R (R Z6782 u16 16) u80 80),(R u76 Z2275 76),(R u76 Z2275 76)⟩,Z3351⟩,⟨⟨Z901,Z4704,Z901,Z901⟩,⟨(R u88 Z1643 88),Z5988,(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨(R u49 Z2491 49),(R Z7015 u64 64),(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3613⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4122,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u88 Z1137 88),Z5229,(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨Z1870,(R (R Z6310 u16 16) u80 80),Z1870,Z1870⟩,⟨(R u120 Z2764 120),(R (R Z7453 u16 16) u80 80),(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨(R Z347 u72 72),Z4274,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1362,Z5426,Z1362,Z1362⟩,⟨(R u106 Z2171 106),Z6574,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R Z3051 u127 127),(R Z7747 u64 64),(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩,⟨⟨(R u76 Z605 76),Z4479,(R u76 Z605 76),(R u76 Z605 76)⟩,⟨Z1500,Z5608,Z1500,Z1500⟩,⟨(R u109 Z2318 109),Z6842,(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3454⟩,⟨⟨Z960,Z5083,Z960,Z960⟩,⟨(R Z1736 u42 42),(R (R Z6042 u16 16) u80 80),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u113 Z2521 113),Z7082,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3647⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4147,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u88 Z1228 88),Z5263,(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨Z1948,(R (R Z6342 u16 16) u80 80),Z1948,Z1948⟩,⟨(R (R Z2839 u103 103) u127 127),(R (R Z7472 u16 16) u80 80),(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨(R u65 Z434 65),Z4327,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1409,Z5459,Z1409,Z1409⟩,⟨Z2197,(R Z6628 u64 64),Z2197,Z2197⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7785,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z671,Z4531,Z671,Z671⟩,⟨(R u93 Z1533 93),Z5693,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 (R u106 Z2356 106) 109),Z6897,(R u109 (R u106 Z2356 106) 109),(R u109 (R u106 Z2356 106) 109)⟩,Z3503⟩,⟨⟨Z999,Z5110,Z999,Z999⟩,⟨Z1815,Z6096,Z1815,Z1815⟩,⟨(R u113 Z2555 113),(R (R Z7200 u16 16) u80 80),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3741,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z1010 u24 24),Z5121,(R Z1010 u24 24),(R Z1010 u24 24)⟩,⟨Z1821,Z6120,Z1821,Z1821⟩,⟨(R u49 Z2576 49),(R (R Z7301 u16 16) u80 80),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R Z165 u12 12),Z4154,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨(R u120 (R u88 Z1236 88) 120),Z5279,(R u120 (R u88 Z1236 88) 120),(R u120 (R u88 Z1236 88) 120)⟩,⟨Z1956,Z6352,Z1956,Z1956⟩,⟨(R u120 (R u88 Z2876 88) 120),(R (R (R Z7478 u16 16) u64 64) u80 80),(R u120 (R u88 Z2876 88) 120),(R u120 (R u88 Z2876 88) 120)⟩⟩,⟨⟨Z476,Z4334,Z476,Z476⟩,⟨Z1414,Z5471,Z1414,Z1414⟩,⟨(R Z2214 u47 47),Z6644,(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨Z3195,(R Z7802 u64 64),Z3195,Z3195⟩⟩,⟨⟨Z714,Z4536,Z714,Z714⟩,⟨Z1553,Z5712,Z1553,Z1553⟩,⟨(R u109 (R u106 Z2361 106) 109),(R (R Z6933 u16 16) u80 80),(R u109 (R u106 Z2361 106) 109),(R u109 (R u106 Z2361 106) 109)⟩,Z3512⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3799,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u88 Z1033 88),Z5155,(R u88 Z1033 88),(R u88 Z1033 88)⟩,⟨Z1837,Z6196,Z1837,Z1837⟩,⟨(R u113 Z2616 113),(R (R Z7409 u16 16) u80 80),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z247,Z4198,Z247,Z247⟩,⟨Z1307,Z5342,Z1307,Z1307⟩,⟨(R u39 Z1996 39),Z6440,(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨(R u113 Z2933 113),Z7535,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u106 Z503 106),Z4386,(R u106 Z503 106),(R u106 Z503 106)⟩,⟨(R u76 Z1447 76),Z5526,(R u76 Z1447 76),(R u76 Z1447 76)⟩,⟨Z2240,(R Z6712 u64 64),Z2240,Z2240⟩,(R u120 Z3310 120)⟩,⟨⟨Z830,Z4614,Z830,Z830⟩,⟨(R u93 Z1593 93),Z5855,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨Z2469,(R Z6958 u64 64),Z2469,Z2469⟩,Z3572⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3877,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1113,Z5211,Z1113,Z1113⟩,⟨Z1857,Z6280,Z1857,Z1857⟩,⟨Z2734,(R (R Z7440 u16 16) u80 80),Z2734,Z2734⟩⟩,⟨⟨(R Z297 u72 72),Z4236,(R Z297 u72 72),(R Z297 u72 72)⟩,⟨Z1347,Z5385,Z1347,Z1347⟩,⟨(R u120 Z2073 120),Z6538,(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R u63 (R u60 Z3006 60) 63),Z7715,(R u63 (R u60 Z3006 60) 63),(R u63 (R u60 Z3006 60) 63)⟩⟩,⟨⟨Z550,Z4448,Z550,Z550⟩,⟨(R u93 Z1486 93),Z5575,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u76 Z2286 76),(R (R Z6787 u16 16) u80 80),(R u76 Z2286 76),(R u76 Z2286 76)⟩,Z3393⟩,⟨⟨Z920,Z5061,Z920,Z920⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6002,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2509 113),(R (R Z7071 u16 16) u80 80),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3618⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4132,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1167,Z5237,Z1167,Z1167⟩,⟨(R u109 Z1917 109),(R (R Z6320 u16 16) u80 80),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u120 Z2774 120),(R (R Z7459 u16 16) u80 80),(R u120 Z2774 120),(R u120 Z2774 120)⟩⟩,⟨⟨(R Z352 u103 103),Z4292,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1378,Z5438,Z1378,Z1378⟩,⟨(R u106 Z2178 106),Z6592,(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R u60 Z3061 60),(R Z7758 u64 64),(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨(R (R u76 Z613 76) u80 80),Z4495,(R (R u76 Z613 76) u80 80),(R (R u76 Z613 76) u80 80)⟩,⟨(R u29 Z1505 29),Z5623,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2323 109),(R Z6855 u64 64),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3462⟩,⟨⟨Z983,Z5092,Z983,Z983⟩,⟨(R u106 Z1755 106),Z6062,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u49 Z2527 49),Z7126,(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3675⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3760,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1017,Z5128,Z1017,Z1017⟩,⟨Z1825,Z6140,Z1825,Z1825⟩,⟨(R u49 Z2588 49),Z7364,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u76 Z182 76),Z4167,(R u76 Z182 76),(R u76 Z182 76)⟩,⟨(R u120 (R u88 Z1245 88) 120),Z5301,(R u120 (R u88 Z1245 88) 120),(R u120 (R u88 Z1245 88) 120)⟩,⟨Z1967,Z6384,Z1967,Z1967⟩,⟨(R u120 Z2880 120),(R (R (R Z7485 u16 16) u64 64) u80 80),(R u120 Z2880 120),(R u120 Z2880 120)⟩⟩,⟨⟨(R u76 Z488 76),Z4348,(R u76 Z488 76),(R u76 Z488 76)⟩,⟨(R u60 Z1420 60),Z5494,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨Z2221,Z6660,Z2221,Z2221⟩,⟨Z3207,(R Z7814 u64 64),Z3207,Z3207⟩⟩,⟨⟨(R Z721 u80 80),Z4555,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u63 (R u29 Z1557 29) 63),Z5723,(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R u109 Z2365 109),(R (R Z6938 u16 16) u80 80),(R u109 Z2365 109),(R u109 Z2365 109)⟩,Z3530⟩⟩,⟨⟨⟨Z35,Z3817,Z35,Z35⟩,⟨Z1042,Z5178,Z1042,Z1042⟩,⟨Z1845,Z6212,Z1845,Z1845⟩,⟨(R u60 Z2637 60),(R (R Z7415 u16 16) u80 80),(R u60 Z2637 60),(R u60 Z2637 60)⟩⟩,⟨⟨(R u8 Z262 8),Z4208,(R u8 Z262 8),(R u8 Z262 8)⟩,⟨Z1317,Z5353,Z1317,Z1317⟩,⟨(R u39 Z2031 39),Z6500,(R u39 Z2031 39),(R u39 Z2031 39)⟩,⟨(R u60 Z2950 60),Z7553,(R u60 Z2950 60),(R u60 Z2950 60)⟩⟩,⟨⟨Z531,Z4403,Z531,Z531⟩,⟨(R Z1461 u124 124),Z5533,(R Z1461 u124 124),(R Z1461 u124 124)⟩,⟨(R u60 Z2248 60),Z6735,(R u60 Z2248 60),(R u60 Z2248 60)⟩,Z3320⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4675,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R (R Z1628 u24 24) u64 64),Z5964,(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨Z2478,Z6986,Z2478,Z2478⟩,Z3585⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3881,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1118 u24 24),Z5217,(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z1862,(R (R Z6296 u16 16) u80 80),Z1862,Z1862⟩,⟨(R Z2755 u56 56),(R (R Z7444 u16 16) u80 80),(R Z2755 u56 56),(R Z2755 u56 56)⟩⟩,⟨⟨(R u39 (R u8 Z307 8) 39),Z4254,(R u39 (R u8 Z307 8) 39),(R u39 (R u8 Z307 8) 39)⟩,⟨Z1354,Z5410,Z1354,Z1354⟩,⟨(R u45 Z2096 45),Z6548,(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨Z3041,Z7734,Z3041,Z3041⟩⟩,⟨⟨Z557,Z4462,Z557,Z557⟩,⟨(R u93 Z1490 93),Z5593,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2306 45),Z6797,(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3413⟩,⟨⟨Z932,Z5067,Z932,Z932⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6012,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2513 113),(R (R Z7075 u16 16) u80 80),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3633⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4138,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u88 Z1175 88),Z5245,(R u88 Z1175 88),(R u88 Z1175 88)⟩,⟨Z1937,(R (R Z6326 u16 16) u80 80),Z1937,Z1937⟩,⟨Z2785,(R (R Z7463 u16 16) u80 80),Z2785,Z2785⟩⟩,⟨⟨(R u8 Z366 8),Z4306,(R u8 Z366 8),(R u8 Z366 8)⟩,⟨Z1388,Z5445,Z1388,Z1388⟩,⟨(R u106 Z2184 106),Z6604,(R u106 Z2184 106),(R u106 Z2184 106)⟩,⟨(R u60 Z3068 60),Z7771,(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩,⟨⟨(R (R u76 Z617 76) u80 80),Z4508,(R (R u76 Z617 76) u80 80),(R (R u76 Z617 76) u80 80)⟩,⟨(R u29 Z1509 29),Z5657,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨Z2329,(R Z6862 u64 64),Z2329,Z2329⟩,Z3488⟩,⟨⟨Z988,Z5100,Z988,Z988⟩,⟨(R u39 Z1770 39),Z6072,(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u49 Z2531 49),Z7154,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3684⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3764,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u88 Z1022 88),Z5138,(R u88 Z1022 88),(R u88 Z1022 88)⟩,⟨Z1829,Z6156,Z1829,Z1829⟩,⟨(R u113 Z2602 113),Z7386,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u1 Z195 1),Z4171,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u29 Z1261 29),Z5317,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z1972,Z6408,Z1972,Z1972⟩,⟨(R u120 (R u88 Z2884 88) 120),Z7498,(R u120 (R u88 Z2884 88) 120),(R u120 (R u88 Z2884 88) 120)⟩⟩,⟨⟨(R u106 Z495 106),Z4362,(R u106 Z495 106),(R u106 Z495 106)⟩,⟨(R u60 Z1428 60),Z5510,(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨Z2229,Z6676,Z2229,Z2229⟩,⟨(R (R u63 (R (R Z3232 u47 47) u61 61) 63) u64 64),(R Z7832 u64 64),(R (R u63 (R (R Z3232 u47 47) u61 61) 63) u64 64),(R (R u63 (R (R Z3232 u47 47) u61 61) 63) u64 64)⟩⟩,⟨⟨(R (R Z747 u16 16) u47 47),Z4572,(R (R Z747 u16 16) u47 47),(R (R Z747 u16 16) u47 47)⟩,⟨(R u29 Z1567 29),Z5756,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨Z2435,(R (R Z6942 u16 16) u80 80),Z2435,Z2435⟩,Z3536⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3860,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1065,Z5197,Z1065,Z1065⟩,⟨Z1849,(R (R Z6236 u16 16) u80 80),Z1849,Z1849⟩,⟨(R u120 Z2660 120),(R (R Z7421 u16 16) u80 80),(R u120 Z2660 120),(R u120 Z2660 120)⟩⟩,⟨⟨Z282,Z4215,Z282,Z282⟩,⟨Z1327,Z5364,Z1327,Z1327⟩,⟨(R u39 (R u8 Z2037 8) 39),Z6512,(R u39 (R u8 Z2037 8) 39),(R u39 (R u8 Z2037 8) 39)⟩,⟨Z2964,Z7586,Z2964,Z2964⟩⟩,⟨⟨(R u76 Z541 76),Z4422,(R u76 Z541 76),(R u76 Z541 76)⟩,⟨(R u29 Z1471 29),Z5542,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u106 Z2270 106),Z6770,(R u106 Z2270 106),(R u106 Z2270 106)⟩,Z3335⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4688,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),Z5978,(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨(R Z2485 u80 80),(R Z7000 u64 64),(R Z2485 u80 80),(R Z2485 u80 80)⟩,Z3594⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3885,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u88 Z1132 88),Z5224,(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨Z1866,(R (R Z6306 u16 16) u80 80),Z1866,Z1866⟩,⟨(R Z2760 u56 56),(R (R Z7450 u16 16) u80 80),(R Z2760 u56 56),(R Z2760 u56 56)⟩⟩,⟨⟨(R u39 Z320 39),Z4266,(R u39 Z320 39),(R u39 Z320 39)⟩,⟨Z1358,Z5421,Z1358,Z1358⟩,⟨(R u109 Z2121 109),Z6564,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R (R Z3048 u124 124) u127 127),Z7741,(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩,⟨⟨(R u76 Z599 76),Z4471,(R u76 Z599 76),(R u76 Z599 76)⟩,⟨(R u93 Z1497 93),Z5602,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2315 109),Z6839,(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3430⟩,⟨⟨Z941,Z5076,Z941,Z941⟩,⟨(R Z1733 u42 42),(R Z6028 u64 64),(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨(R u113 Z2517 113),(R (R Z7079 u16 16) u80 80),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3641⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4143,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u88 Z1181 88),Z5258,(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨Z1945,(R (R Z6338 u16 16) u80 80),Z1945,Z1945⟩,⟨(R u63 (R u39 Z2804 39) 63),(R (R (R Z7467 u16 16) u64 64) u80 80),(R u63 (R u39 Z2804 39) 63),(R u63 (R u39 Z2804 39) 63)⟩⟩,⟨⟨(R (R (R u8 Z378 8) u16 16) u24 24),Z4322,(R (R (R u8 Z378 8) u16 16) u24 24),(R (R (R u8 Z378 8) u16 16) u24 24)⟩,⟨Z1406,Z5454,Z1406,Z1406⟩,⟨(R u106 Z2188 106),Z6616,(R u106 Z2188 106),(R u106 Z2188 106)⟩,⟨(R (R u60 Z3078 60) u64 64),Z7778,(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4519,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1530 93),Z5667,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u45 Z2337 45),(R (R Z6886 u16 16) u80 80),(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3495⟩,⟨⟨Z993,Z5105,Z993,Z993⟩,⟨(R Z1812 u103 103),Z6084,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2552 113),(R (R Z7195 u16 16) u80 80),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3719⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3773,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u88 Z1028 88),Z5146,(R u88 Z1028 88),(R u88 Z1028 88)⟩,⟨Z1833,(R (R Z6173 u16 16) u80 80),Z1833,Z1833⟩,⟨(R u113 Z2612 113),(R (R Z7403 u16 16) u80 80),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u65 Z227 65),Z4184,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u93 Z1287 93),Z5329,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z1976,Z6426,Z1976,Z1976⟩,⟨(R u49 Z2895 49),Z7525,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u76 Z499 76),Z4374,(R u76 Z499 76),(R u76 Z499 76)⟩,⟨Z1441,Z5516,Z1441,Z1441⟩,⟨Z2236,Z6696,Z2236,Z2236⟩,(R u63 (R (R Z3237 u47 47) u61 61) 63)⟩,⟨⟨(R Z772 u80 80),Z4599,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u93 Z1581 93),Z5781,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R (R (R Z2459 u16 16) u47 47) u64 64),Z6950,(R (R (R Z2459 u16 16) u47 47) u64 64),(R (R (R Z2459 u16 16) u47 47) u64 64)⟩,Z3564⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3873,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1091,Z5203,Z1091,Z1091⟩,⟨Z1853,Z6260,Z1853,Z1853⟩,⟨(R u49 Z2688 49),(R (R Z7436 u16 16) u80 80),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z293,Z4231,Z293,Z293⟩,⟨Z1335,Z5376,Z1335,Z1335⟩,⟨(R u8 Z2048 8),Z6525,(R u8 Z2048 8),(R u8 Z2048 8)⟩,⟨(R Z2994 u124 124),Z7705,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R u76 Z545 76),Z4431,(R u76 Z545 76),(R u76 Z545 76)⟩,⟨(R u29 Z1477 29),Z5553,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u76 Z2277 76),(R (R Z6783 u16 16) u80 80),(R u76 Z2277 76),(R u76 Z2277 76)⟩,Z3352⟩,⟨⟨Z904,Z5057,Z904,Z904⟩,⟨(R u88 Z1647 88),Z5992,(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R u49 Z2505 49),(R Z7030 u64 64),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3614⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4123,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1140,Z5230,Z1140,Z1140⟩,⟨Z1871,(R (R Z6312 u16 16) u80 80),Z1871,Z1871⟩,⟨Z2768,(R (R Z7454 u16 16) u80 80),Z2768,Z2768⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z4276,(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨Z1368,Z5429,Z1368,Z1368⟩,⟨(R u106 Z2173 106),Z6576,(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨(R u60 Z3054 60),Z7748,(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨(R u76 Z606 76),Z4490,(R u76 Z606 76),(R u76 Z606 76)⟩,⟨(R u29 Z1501 29),Z5611,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2319 109),(R Z6847 u64 64),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3455⟩,⟨⟨Z962,Z5086,Z962,Z962⟩,⟨(R Z1737 u42 42),(R (R Z6044 u16 16) u80 80),(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u49 Z2523 49),Z7084,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3649⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4148,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u88 Z1229 88),Z5266,(R u88 Z1229 88),(R u88 Z1229 88)⟩,⟨Z1949,(R (R Z6344 u16 16) u80 80),Z1949,Z1949⟩,⟨(R u120 (R u88 Z2870 88) 120),(R (R (R Z7473 u16 16) u64 64) u80 80),(R u120 (R u88 Z2870 88) 120),(R u120 (R u88 Z2870 88) 120)⟩⟩,⟨⟨(R u65 Z440 65),Z4328,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1410,Z5462,Z1410,Z1410⟩,⟨Z2198,Z6630,Z2198,Z2198⟩,⟨Z3158,(R Z7786 u64 64),Z3158,Z3158⟩⟩,⟨⟨(R Z692 u16 16),Z4532,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u93 Z1534 93),Z5696,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 Z2357 109),(R (R Z6902 u16 16) u80 80),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3505⟩,⟨⟨Z1003,Z5113,Z1003,Z1003⟩,⟨(R Z1817 u103 103),(R Z6098 u64 64),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2556 113),(R (R (R Z7201 u16 16) u64 64) u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3756,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z1011 u24 24),Z5122,(R Z1011 u24 24),(R Z1011 u24 24)⟩,⟨Z1822,Z6128,Z1822,Z1822⟩,⟨(R u49 Z2578 49),(R (R Z7305 u16 16) u80 80),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u76 Z175 76),Z4155,(R u76 Z175 76),(R u76 Z175 76)⟩,⟨(R u88 Z1238 88),Z5280,(R u88 Z1238 88),(R u88 Z1238 88)⟩,⟨Z1957,Z6360,Z1957,Z1957⟩,⟨(R u120 Z2877 120),(R (R Z7481 u16 16) u80 80),(R u120 Z2877 120),(R u120 Z2877 120)⟩⟩,⟨⟨(R Z480 u12 12),Z4336,(R Z480 u12 12),(R Z480 u12 12)⟩,⟨Z1415,Z5475,Z1415,Z1415⟩,⟨(R Z2215 u47 47),Z6648,(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨Z3202,Z7803,Z3202,Z3202⟩⟩,⟨⟨(R Z718 u80 80),Z4546,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u29 Z1554 29),Z5715,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 (R u106 Z2362 106) 109),(R (R Z6935 u16 16) u80 80),(R u109 (R u106 Z2362 106) 109),(R u109 (R u106 Z2362 106) 109)⟩,Z3525⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3810,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u88 Z1034 88),Z5159,(R u88 Z1034 88),(R u88 Z1034 88)⟩,⟨Z1838,Z6200,Z1838,Z1838⟩,⟨(R u113 Z2617 113),(R (R (R Z7410 u16 16) u64 64) u80 80),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u8 Z249 8),Z4202,(R u8 Z249 8),(R u8 Z249 8)⟩,⟨Z1309,Z5347,Z1309,Z1309⟩,⟨(R (R u39 Z1999 39) u47 47),Z6444,(R (R u39 Z1999 39) u47 47),(R (R u39 Z1999 39) u47 47)⟩,⟨Z2942,Z7536,Z2942,Z2942⟩⟩,⟨⟨(R u106 Z504 106),Z4387,(R u106 Z504 106),(R u106 Z504 106)⟩,⟨(R u76 Z1451 76),Z5527,(R u76 Z1451 76),(R u76 Z1451 76)⟩,⟨Z2241,(R (R Z6716 u16 16) u80 80),Z2241,Z2241⟩,(R (R Z3313 u124 124) u127 127)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4615,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1604 u127 127),Z5874,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨Z2472,Z6963,Z2472,Z2472⟩,Z3574⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3878,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1114,Z5212,Z1114,Z1114⟩,⟨Z1858,Z6284,Z1858,Z1858⟩,⟨Z2744,(R (R Z7441 u16 16) u80 80),Z2744,Z2744⟩⟩,⟨⟨Z298,Z4246,Z298,Z298⟩,⟨Z1348,Z5388,Z1348,Z1348⟩,⟨(R (R Z2078 u72 72) u103 103),Z6540,(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨(R u60 Z3009 60),Z7730,(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨Z551,Z4450,Z551,Z551⟩,⟨(R u93 Z1487 93),Z5579,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2298 45),(R (R Z6788 u16 16) u80 80),(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3395⟩,⟨⟨Z926,Z5062,Z926,Z926⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6004,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2510 113),(R (R Z7072 u16 16) u80 80),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3619⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4134,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R Z1169 u24 24),Z5238,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨(R Z1920 u103 103),(R (R Z6321 u16 16) u80 80),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u120 Z2775 120),(R (R (R Z7460 u16 16) u64 64) u80 80),(R u120 Z2775 120),(R u120 Z2775 120)⟩⟩,⟨⟨(R u8 Z354 8),Z4294,(R u8 Z354 8),(R u8 Z354 8)⟩,⟨Z1380,Z5441,Z1380,Z1380⟩,⟨(R u106 Z2180 106),Z6596,(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R u60 Z3062 60),(R Z7762 u64 64),(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨(R (R u76 Z614 76) u80 80),Z4496,(R (R u76 Z614 76) u80 80),(R (R u76 Z614 76) u80 80)⟩,⟨(R u29 Z1506 29),Z5638,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2325 109),Z6856,(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3463⟩,⟨⟨Z984,Z5093,Z984,Z984⟩,⟨(R u106 Z1756 106),Z6064,(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨(R u49 Z2528 49),Z7130,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3677⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3761,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1018,Z5132,Z1018,Z1018⟩,⟨Z1826,Z6148,Z1826,Z1826⟩,⟨(R u49 Z2589 49),Z7370,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u76 Z187 76),Z4168,(R u76 Z187 76),(R u76 Z187 76)⟩,⟨(R u88 (R Z1248 u72 72) 88),Z5305,(R u88 (R Z1248 u72 72) 88),(R u88 (R Z1248 u72 72) 88)⟩,⟨Z1968,Z6388,Z1968,Z1968⟩,⟨(R u120 (R u88 Z2881 88) 120),(R (R Z7486 u16 16) u80 80),(R u120 (R u88 Z2881 88) 120),(R u120 (R u88 Z2881 88) 120)⟩⟩,⟨⟨(R u106 (R u76 Z489 76) 106),Z4350,(R u106 (R u76 Z489 76) 106),(R u106 (R u76 Z489 76) 106)⟩,⟨(R u60 Z1422 60),Z5497,(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨Z2223,Z6664,Z2223,Z2223⟩,⟨Z3208,(R Z7817 u64 64),Z3208,Z3208⟩⟩,⟨⟨Z722,Z4556,Z722,Z722⟩,⟨(R u29 Z1564 29),Z5738,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2409 109),(R (R Z6939 u16 16) u80 80),(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3531⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3823,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u29 Z1044 29),Z5181,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1846,Z6216,Z1846,Z1846⟩,⟨(R u60 Z2642 60),(R (R Z7416 u16 16) u80 80),(R u60 Z2642 60),(R u60 Z2642 60)⟩⟩,⟨⟨(R u8 Z263 8),Z4210,(R u8 Z263 8),(R u8 Z263 8)⟩,⟨Z1321,Z5358,Z1321,Z1321⟩,⟨(R u39 Z2032 39),Z6504,(R u39 Z2032 39),(R u39 Z2032 39)⟩,⟨Z2953,Z7562,Z2953,Z2953⟩⟩,⟨⟨(R Z533 u12 12),Z4404,(R Z533 u12 12),(R Z533 u12 12)⟩,⟨(R u29 Z1468 29),Z5536,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u60 Z2250 60),Z6742,(R u60 Z2250 60),(R u60 Z2250 60)⟩,Z3323⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4676,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R (R Z1629 u16 16) u64 64),Z5968,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨Z2482,Z6990,Z2482,Z2482⟩,Z3589⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3882,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1119 u24 24),Z5220,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1863,(R (R Z6297 u16 16) u80 80),Z1863,Z1863⟩,⟨(R Z2756 u56 56),(R (R Z7445 u16 16) u80 80),(R Z2756 u56 56),(R Z2756 u56 56)⟩⟩,⟨⟨(R u8 Z308 8),Z4256,(R u8 Z308 8),(R u8 Z308 8)⟩,⟨Z1355,Z5418,Z1355,Z1355⟩,⟨(R u109 (R u106 Z2110 106) 109),Z6552,(R u109 (R u106 Z2110 106) 109),(R u109 (R u106 Z2110 106) 109)⟩,⟨Z3045,Z7735,Z3045,Z3045⟩⟩,⟨⟨Z564,Z4463,Z564,Z564⟩,⟨(R u93 Z1492 93),Z5596,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R (R (R u45 Z2312 45) u47 47) u61 61),(R Z6805 u64 64),(R (R (R u45 Z2312 45) u47 47) u61 61),(R (R (R u45 Z2312 45) u47 47) u61 61)⟩,Z3417⟩,⟨⟨Z933,Z5068,Z933,Z933⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6016,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2514 113),(R (R Z7076 u16 16) u80 80),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3635⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4139,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u88 Z1177 88),Z5247,(R u88 Z1177 88),(R u88 Z1177 88)⟩,⟨Z1940,(R (R Z6328 u16 16) u80 80),Z1940,Z1940⟩,⟨Z2787,(R (R Z7464 u16 16) u80 80),Z2787,Z2787⟩⟩,⟨⟨(R (R (R u8 Z374 8) u16 16) u24 24),Z4308,(R (R (R u8 Z374 8) u16 16) u24 24),(R (R (R u8 Z374 8) u16 16) u24 24)⟩,⟨Z1391,Z5448,Z1391,Z1391⟩,⟨(R u106 Z2185 106),Z6606,(R u106 Z2185 106),(R u106 Z2185 106)⟩,⟨(R u60 Z3072 60),Z7774,(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4515,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1510 29),Z5658,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u45 Z2331 45),Z6863,(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3489⟩,⟨⟨Z989,Z5102,Z989,Z989⟩,⟨Z1789,Z6074,Z1789,Z1789⟩,⟨(R u49 Z2532 49),Z7170,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3688⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3765,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1023,Z5139,Z1023,Z1023⟩,⟨Z1830,Z6160,Z1830,Z1830⟩,⟨(R u113 Z2603 113),(R (R Z7398 u16 16) u80 80),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u1 Z200 1),Z4172,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u29 Z1267 29),Z5318,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z1973,Z6412,Z1973,Z1973⟩,⟨(R u120 (R u88 Z2885 88) 120),Z7519,(R u120 (R u88 Z2885 88) 120),(R u120 (R u88 Z2885 88) 120)⟩⟩,⟨⟨(R u76 Z496 76),Z4363,(R u76 Z496 76),(R u76 Z496 76)⟩,⟨(R u60 Z1431 60),Z5511,(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨Z2231,Z6680,Z2231,Z2231⟩,(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩,⟨⟨(R (R Z748 u16 16) u47 47),Z4582,(R (R Z748 u16 16) u47 47),(R (R Z748 u16 16) u47 47)⟩,⟨(R u63 (R u29 Z1568 29) 63),Z5759,(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R (R Z2456 u47 47) u64 64),(R (R Z6943 u16 16) u80 80),(R (R Z2456 u47 47) u64 64),(R (R Z2456 u47 47) u64 64)⟩,Z3538⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3861,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u93 Z1070 93),Z5198,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1850,Z6244,Z1850,Z1850⟩,⟨(R u120 Z2673 120),(R (R (R Z7422 u16 16) u64 64) u80 80),(R u120 Z2673 120),(R u120 Z2673 120)⟩⟩,⟨⟨Z290,Z4216,Z290,Z290⟩,⟨Z1328,Z5368,Z1328,Z1328⟩,⟨(R u39 (R u8 Z2039 8) 39),Z6516,(R u39 (R u8 Z2039 8) 39),(R u39 (R u8 Z2039 8) 39)⟩,⟨(R u106 Z2978 106),(R Z7587 u64 64),(R u106 Z2978 106),(R u106 Z2978 106)⟩⟩,⟨⟨(R u76 Z542 76),Z4426,(R u76 Z542 76),(R u76 Z542 76)⟩,⟨(R u29 Z1473 29),Z5545,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u106 (R u76 Z2272 76) 106),(R (R Z6779 u16 16) u80 80),(R u106 (R u76 Z2272 76) 106),(R u106 (R u76 Z2272 76) 106)⟩,Z3337⟩,⟨⟨Z883,Z4702,Z883,Z883⟩,⟨(R u88 Z1637 88),Z5980,(R u88 Z1637 88),(R u88 Z1637 88)⟩,⟨(R Z2486 u80 80),Z7010,(R Z2486 u80 80),(R Z2486 u80 80)⟩,Z3595⟩⟩,⟨⟨⟨Z88,Z3886,Z88,Z88⟩,⟨(R u88 Z1133 88),Z5225,(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨Z1867,(R (R Z6308 u16 16) u80 80),Z1867,Z1867⟩,⟨(R u120 Z2762 120),(R (R Z7451 u16 16) u80 80),(R u120 Z2762 120),(R u120 Z2762 120)⟩⟩,⟨⟨Z340,Z4268,Z340,Z340⟩,⟨Z1359,Z5422,Z1359,Z1359⟩,⟨(R u109 Z2122 109),(R Z6568 u64 64),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R Z3049 u124 124),Z7742,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨(R u76 Z600 76),Z4472,(R u76 Z600 76),(R u76 Z600 76)⟩,⟨(R u93 Z1498 93),Z5603,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2316 109),Z6840,(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3451⟩,⟨⟨Z958,Z5077,Z958,Z958⟩,⟨(R Z1734 u42 42),Z6032,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u113 Z2518 113),(R (R Z7080 u16 16) u80 80),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3642⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4145,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u88 Z1182 88),Z5259,(R u88 Z1182 88),(R u88 Z1182 88)⟩,⟨Z1946,(R (R Z6340 u16 16) u80 80),Z1946,Z1946⟩,⟨(R u63 Z2805 63),(R (R Z7468 u16 16) u80 80),(R u63 Z2805 63),(R u63 Z2805 63)⟩⟩,⟨⟨(R (R (R u8 Z379 8) u16 16) u24 24),Z4325,(R (R (R u8 Z379 8) u16 16) u24 24),(R (R (R u8 Z379 8) u16 16) u24 24)⟩,⟨Z1407,Z5455,Z1407,Z1407⟩,⟨Z2189,Z6620,Z2189,Z2189⟩,⟨(R u109 (R u93 Z3141 93) 109),Z7780,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4520,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1531 93),Z5670,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2338 45),Z6888,(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3498⟩,⟨⟨Z997,Z5106,Z997,Z997⟩,⟨(R Z1813 u103 103),Z6088,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2553 113),(R (R Z7196 u16 16) u80 80),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3721⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3774,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1029,Z5148,Z1029,Z1029⟩,⟨Z1834,(R (R Z6176 u16 16) u80 80),Z1834,Z1834⟩,⟨(R u113 Z2613 113),(R (R Z7404 u16 16) u80 80),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u65 Z232 65),Z4190,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u93 Z1292 93),Z5330,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u39 Z1983 39),Z6428,(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨(R u49 Z2908 49),Z7529,(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨(R u106 (R u76 Z500 76) 106),Z4377,(R u106 (R u76 Z500 76) 106),(R u106 (R u76 Z500 76) 106)⟩,⟨(R u76 Z1442 76),Z5519,(R u76 Z1442 76),(R u76 Z1442 76)⟩,⟨Z2237,(R Z6700 u64 64),Z2237,Z2237⟩,(R u120 Z3304 120)⟩,⟨⟨(R Z773 u80 80),Z4602,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u93 Z1582 93),Z5802,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R (R (R Z2460 u16 16) u47 47) u64 64),Z6952,(R (R (R Z2460 u16 16) u47 47) u64 64),(R (R (R Z2460 u16 16) u47 47) u64 64)⟩,Z3566⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3874,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1095,Z5206,Z1095,Z1095⟩,⟨Z1854,Z6264,Z1854,Z1854⟩,⟨(R u49 Z2694 49),(R (R Z7437 u16 16) u80 80),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R Z294 u72 72),Z4232,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1342,Z5377,Z1342,Z1342⟩,⟨Z2067,Z6528,Z2067,Z2067⟩,⟨Z2999,Z7706,Z2999,Z2999⟩⟩,⟨⟨(R u76 Z546 76),Z4435,(R u76 Z546 76),(R u76 Z546 76)⟩,⟨(R (R u29 Z1483 29) u61 61),Z5554,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u106 Z2279 106),(R (R Z6784 u16 16) u80 80),(R u106 Z2279 106),(R u106 Z2279 106)⟩,Z3357⟩,⟨⟨Z906,Z5058,Z906,Z906⟩,⟨(R u88 Z1650 88),Z5996,(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u113 Z2506 113),(R (R Z7053 u16 16) u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3615⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4124,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1146,Z5233,Z1146,Z1146⟩,⟨(R u45 (R u39 Z1873 39) 45),(R (R Z6314 u16 16) u80 80),(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨(R u120 Z2771 120),(R (R Z7455 u16 16) u80 80),(R u120 Z2771 120),(R u120 Z2771 120)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z4278,(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1369,Z5432,Z1369,Z1369⟩,⟨(R u106 Z2174 106),Z6580,(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨(R u60 Z3055 60),Z7750,(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨(R u76 Z607 76),Z4491,(R u76 Z607 76),(R u76 Z607 76)⟩,⟨(R u29 Z1502 29),Z5612,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2320 109),Z6848,(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3456⟩,⟨⟨Z967,Z5088,Z967,Z967⟩,⟨(R u106 Z1749 106),Z6052,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u49 Z2524 49),Z7096,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3656⟩⟩,⟨⟨⟨Z141,Z4150,Z141,Z141⟩,⟨(R u120 (R u88 Z1231 88) 120),Z5268,(R u120 (R u88 Z1231 88) 120),(R u120 (R u88 Z1231 88) 120)⟩,⟨Z1950,(R (R (R Z6345 u16 16) u64 64) u80 80),Z1950,Z1950⟩,⟨(R u120 (R u88 Z2873 88) 120),(R (R Z7474 u16 16) u80 80),(R u120 (R u88 Z2873 88) 120),(R u120 (R u88 Z2873 88) 120)⟩⟩,⟨⟨Z455,Z4330,Z455,Z455⟩,⟨Z1411,Z5464,Z1411,Z1411⟩,⟨Z2199,Z6632,Z2199,Z2199⟩,⟨(R (R Z3181 u61 61) u64 64),Z7797,(R (R Z3181 u61 61) u64 64),(R (R Z3181 u61 61) u64 64)⟩⟩,⟨⟨(R Z694 u16 16),Z4533,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u93 Z1535 93),Z5700,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 Z2358 109),Z6907,(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3506⟩,⟨⟨Z1004,Z5116,Z1004,Z1004⟩,⟨Z1818,(R Z6100 u64 64),Z1818,Z1818⟩,⟨(R u113 Z2557 113),(R (R Z7294 u16 16) u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3737⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3758,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R Z1015 u24 24),Z5125,(R Z1015 u24 24),(R Z1015 u24 24)⟩,⟨Z1823,Z6132,Z1823,Z1823⟩,⟨(R u49 Z2579 49),Z7323,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u76 Z176 76),Z4156,(R u76 Z176 76),(R u76 Z176 76)⟩,⟨(R u120 (R u88 Z1240 88) 120),Z5283,(R u120 (R u88 Z1240 88) 120),(R u120 (R u88 Z1240 88) 120)⟩,⟨Z1962,Z6366,Z1962,Z1962⟩,⟨(R u120 Z2878 120),(R (R (R Z7482 u16 16) u64 64) u80 80),(R u120 Z2878 120),(R u120 Z2878 120)⟩⟩,⟨⟨(R (R Z483 u12 12) u42 42),Z4346,(R (R Z483 u12 12) u42 42),(R (R Z483 u12 12) u42 42)⟩,⟨(R u60 Z1417 60),Z5476,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨Z2217,(R Z6652 u64 64),Z2217,Z2217⟩,⟨Z3205,Z7805,Z3205,Z3205⟩⟩,⟨⟨(R Z719 u80 80),Z4547,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u29 Z1555 29),Z5719,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2363 109),(R (R Z6936 u16 16) u80 80),(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3527⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3813,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1035,Z5160,Z1035,Z1035⟩,⟨Z1843,Z6204,Z1843,Z1843⟩,⟨Z2626,(R (R Z7412 u16 16) u80 80),Z2626,Z2626⟩⟩,⟨⟨Z255,Z4204,Z255,Z255⟩,⟨Z1310,Z5350,Z1310,Z1310⟩,⟨(R (R u39 Z2001 39) u47 47),(R Z6448 u64 64),(R (R u39 Z2001 39) u47 47),(R (R u39 Z2001 39) u47 47)⟩,⟨Z2946,Z7537,Z2946,Z2946⟩⟩,⟨⟨(R u106 Z505 106),Z4399,(R u106 Z505 106),(R u106 Z505 106)⟩,⟨(R u76 Z1453 76),Z5530,(R u76 Z1453 76),(R u76 Z1453 76)⟩,⟨Z2242,Z6725,Z2242,Z2242⟩,Z3318⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4616,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1606,Z5956,Z1606,Z1606⟩,⟨Z2473,Z6969,Z2473,Z2473⟩,Z3575⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3879,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1116 u24 24),Z5213,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1859,Z6288,Z1859,Z1859⟩,⟨Z2753,(R (R Z7442 u16 16) u80 80),Z2753,Z2753⟩⟩,⟨⟨(R Z299 u72 72),Z4247,(R Z299 u72 72),(R Z299 u72 72)⟩,⟨Z1351,Z5403,Z1351,Z1351⟩,⟨Z2083,Z6542,Z2083,Z2083⟩,⟨(R u63 Z3012 63),(R Z7732 u64 64),(R u63 Z3012 63),(R u63 Z3012 63)⟩⟩,⟨⟨Z555,Z4451,Z555,Z555⟩,⟨(R u93 Z1488 93),Z5587,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2299 45),(R (R Z6791 u16 16) u80 80),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3397⟩,⟨⟨Z930,Z5063,Z930,Z930⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6006,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2511 113),(R (R Z7073 u16 16) u80 80),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3620⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4135,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1172 u24 24),Z5241,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1924,(R (R Z6322 u16 16) u80 80),Z1924,Z1924⟩,⟨(R u120 Z2776 120),(R (R Z7461 u16 16) u80 80),(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨(R u8 Z357 8),Z4295,(R u8 Z357 8),(R u8 Z357 8)⟩,⟨Z1382,Z5443,Z1382,Z1382⟩,⟨(R u106 Z2182 106),(R Z6600 u64 64),(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u60 Z3066 60),Z7769,(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨(R u76 Z615 76),Z4506,(R u76 Z615 76),(R u76 Z615 76)⟩,⟨(R u29 Z1507 29),Z5645,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2326 109),Z6857,(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3464⟩,⟨⟨Z985,Z5096,Z985,Z985⟩,⟨Z1761,Z6068,Z1761,Z1761⟩,⟨(R u49 Z2529 49),Z7138,(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3680⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3762,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u88 Z1020 88),Z5133,(R u88 Z1020 88),(R u88 Z1020 88)⟩,⟨Z1827,Z6152,Z1827,Z1827⟩,⟨(R u49 Z2590 49),Z7375,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R Z190 u72 72),Z4169,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1254,Z5315,Z1254,Z1254⟩,⟨Z1969,Z6396,Z1969,Z1969⟩,⟨(R u120 (R u88 Z2882 88) 120),(R (R (R Z7487 u16 16) u64 64) u80 80),(R u120 (R u88 Z2882 88) 120),(R u120 (R u88 Z2882 88) 120)⟩⟩,⟨⟨Z491,Z4351,Z491,Z491⟩,⟨Z1424,Z5501,Z1424,Z1424⟩,⟨Z2224,Z6668,Z2224,Z2224⟩,⟨Z3209,Z7821,Z3209,Z3209⟩⟩,⟨⟨Z724,Z4567,Z724,Z724⟩,⟨(R u29 Z1565 29),Z5741,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u109 Z2412 109),(R (R Z6940 u16 16) u80 80),(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3533⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3830,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u29 Z1056 29),Z5185,(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z1847,Z6228,Z1847,Z1847⟩,⟨(R u60 Z2648 60),(R (R Z7417 u16 16) u80 80),(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨Z267,Z4211,Z267,Z267⟩,⟨Z1322,Z5361,Z1322,Z1322⟩,⟨(R u39 (R u8 Z2034 8) 39),Z6508,(R u39 (R u8 Z2034 8) 39),(R u39 (R u8 Z2034 8) 39)⟩,⟨(R u60 Z2959 60),Z7580,(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨(R Z536 u12 12),Z4414,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u29 Z1469 29),Z5537,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u60 Z2259 60),(R Z6747 u64 64),(R u60 Z2259 60),(R u60 Z2259 60)⟩,Z3327⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4686,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R Z5972 u16 16) u80 80),(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R Z2483 u80 80),(R Z6991 u64 64),(R Z2483 u80 80),(R Z2483 u80 80)⟩,Z3591⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3883,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1121 u24 24),Z5222,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1864,(R (R Z6298 u16 16) u80 80),Z1864,Z1864⟩,⟨(R Z2757 u56 56),(R (R Z7446 u16 16) u80 80),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨(R u39 (R u8 Z309 8) 39),Z4258,(R u39 (R u8 Z309 8) 39),(R u39 (R u8 Z309 8) 39)⟩,⟨Z1356,Z5419,Z1356,Z1356⟩,⟨(R u109 (R u106 Z2115 106) 109),Z6556,(R u109 (R u106 Z2115 106) 109),(R u109 (R u106 Z2115 106) 109)⟩,⟨(R (R Z3046 u124 124) u127 127),Z7739,(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨(R u76 Z593 76),Z4464,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u93 Z1493 93),Z5598,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2313 109),Z6809,(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3424⟩,⟨⟨Z934,Z5071,Z934,Z934⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6020,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2515 113),(R (R Z7077 u16 16) u80 80),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3637⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4140,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u88 Z1179 88),Z5248,(R u88 Z1179 88),(R u88 Z1179 88)⟩,⟨Z1941,(R (R Z6332 u16 16) u80 80),Z1941,Z1941⟩,⟨(R u63 (R u39 Z2801 39) 63),(R (R Z7465 u16 16) u80 80),(R u63 (R u39 Z2801 39) 63),(R u63 (R u39 Z2801 39) 63)⟩⟩,⟨⟨(R (R u8 Z376 8) u24 24),Z4314,(R (R u8 Z376 8) u24 24),(R (R u8 Z376 8) u24 24)⟩,⟨Z1394,Z5449,Z1394,Z1394⟩,⟨(R u106 Z2186 106),Z6608,(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨(R (R u60 Z3073 60) u64 64),(R Z7775 u64 64),(R (R u60 Z3073 60) u64 64),(R (R u60 Z3073 60) u64 64)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4516,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1527 93),Z5663,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2332 45),Z6867,(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3491⟩,⟨⟨Z991,Z5103,Z991,Z991⟩,⟨Z1799,Z6076,Z1799,Z1799⟩,⟨(R u113 Z2550 113),(R (R Z7191 u16 16) u80 80),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3716⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3767,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u88 Z1026 88),Z5142,(R u88 Z1026 88),(R u88 Z1026 88)⟩,⟨Z1831,Z6164,Z1831,Z1831⟩,⟨(R u113 Z2604 113),(R (R Z7400 u16 16) u80 80),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u65 Z221 65),Z4182,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u93 Z1281 93),Z5322,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1974,Z6416,Z1974,Z1974⟩,⟨(R u120 (R u88 Z2886 88) 120),Z7520,(R u120 (R u88 Z2886 88) 120),(R u120 (R u88 Z2886 88) 120)⟩⟩,⟨⟨(R u76 Z497 76),Z4364,(R u76 Z497 76),(R u76 Z497 76)⟩,⟨(R Z1434 u12 12),Z5512,(R Z1434 u12 12),(R Z1434 u12 12)⟩,⟨Z2232,(R Z6688 u64 64),Z2232,Z2232⟩,(R (R u63 (R (R Z3234 u47 47) u61 61) 63) u64 64)⟩,⟨⟨(R Z750 u47 47),Z4583,(R Z750 u47 47),(R Z750 u47 47)⟩,⟨(R u63 (R u29 Z1569 29) 63),Z5774,(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R (R Z2457 u16 16) u47 47),(R (R Z6944 u16 16) u80 80),(R (R Z2457 u16 16) u47 47),(R (R Z2457 u16 16) u47 47)⟩,Z3540⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3866,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u93 Z1082 93),Z5199,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1851,Z6252,Z1851,Z1851⟩,⟨(R Z2678 u124 124),(R (R Z7434 u16 16) u80 80),(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨Z291,Z4218,Z291,Z291⟩,⟨Z1329,Z5371,Z1329,Z1329⟩,⟨(R u8 Z2043 8),Z6520,(R u8 Z2043 8),(R u8 Z2043 8)⟩,⟨(R u106 Z2989 106),(R Z7611 u64 64),(R u106 Z2989 106),(R u106 Z2989 106)⟩⟩,⟨⟨(R u76 Z543 76),Z4428,(R u76 Z543 76),(R u76 Z543 76)⟩,⟨(R u29 Z1474 29),Z5546,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2273,(R (R Z6780 u16 16) u80 80),Z2273,Z2273⟩,Z3339⟩,⟨⟨Z894,Z4703,Z894,Z894⟩,⟨(R u88 Z1641 88),Z5986,(R u88 Z1641 88),(R u88 Z1641 88)⟩,⟨(R Z2487 u80 80),Z7011,(R Z2487 u80 80),(R Z2487 u80 80)⟩,Z3596⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3923,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u88 Z1134 88),Z5226,(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨Z1869,(R (R Z6309 u16 16) u80 80),Z1869,Z1869⟩,⟨(R u120 Z2763 120),(R (R (R Z7452 u16 16) u64 64) u80 80),(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨Z343,Z4270,Z343,Z343⟩,⟨Z1360,Z5425,Z1360,Z1360⟩,⟨(R u106 Z2165 106),Z6572,(R u106 Z2165 106),(R u106 Z2165 106)⟩,⟨(R (R Z3050 u124 124) u127 127),Z7743,(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩,⟨⟨(R u76 Z601 76),Z4475,(R u76 Z601 76),(R u76 Z601 76)⟩,⟨(R u93 Z1499 93),Z5606,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2317 109),Z6841,(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3452⟩,⟨⟨Z959,Z5079,Z959,Z959⟩,⟨Z1735,Z6036,Z1735,Z1735⟩,⟨(R u113 Z2519 113),(R (R (R Z7081 u16 16) u64 64) u80 80),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3644⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4146,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1200,Z5262,Z1200,Z1200⟩,⟨Z1947,(R (R Z6341 u16 16) u80 80),Z1947,Z1947⟩,⟨(R u63 (R u39 Z2807 39) 63),(R (R Z7471 u16 16) u80 80),(R u63 (R u39 Z2807 39) 63),(R u63 (R u39 Z2807 39) 63)⟩⟩,⟨⟨(R u1 Z408 1),Z4326,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1408,Z5458,Z1408,Z1408⟩,⟨Z2191,Z6624,Z2191,Z2191⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z7781 u64 64),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4530,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1532 93),Z5675,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u45 Z2339 45),Z6893,(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3500⟩,⟨⟨Z998,Z5109,Z998,Z998⟩,⟨(R Z1814 u103 103),Z6092,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2554 113),(R (R Z7199 u16 16) u80 80),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3722⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3793,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1031,Z5151,Z1031,Z1031⟩,⟨Z1835,Z6184,Z1835,Z1835⟩,⟨(R u113 Z2614 113),(R (R Z7405 u16 16) u80 80),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u65 Z233 65),Z4194,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u93 Z1293 93),Z5335,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u39 Z1984 39),Z6432,(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨(R u113 Z2921 113),Z7532,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u106 (R u76 Z501 76) 106),Z4378,(R u106 (R u76 Z501 76) 106),(R u106 (R u76 Z501 76) 106)⟩,⟨Z1444,Z5521,Z1444,Z1444⟩,⟨Z2238,Z6704,Z2238,Z2238⟩,(R u120 Z3305 120)⟩,⟨⟨(R Z774 u80 80),Z4603,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u93 Z1590 93),Z5805,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2466,Z6953,Z2466,Z2466⟩,Z3568⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3875,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1101,Z5208,Z1101,Z1101⟩,⟨Z1855,Z6268,Z1855,Z1855⟩,⟨(R u113 Z2720 113),(R (R Z7438 u16 16) u80 80),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R Z295 u72 72),Z4234,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1343,Z5380,Z1343,Z1343⟩,⟨(R u120 Z2068 120),(R Z6532 u64 64),(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R u63 (R u60 Z3000 60) 63),Z7709,(R u63 (R u60 Z3000 60) 63),(R u63 (R u60 Z3000 60) 63)⟩⟩,⟨⟨(R u76 Z547 76),Z4446,(R u76 Z547 76),(R u76 Z547 76)⟩,⟨(R u93 Z1484 93),Z5557,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u106 (R u76 Z2281 76) 106),(R (R Z6785 u16 16) u80 80),(R u106 (R u76 Z2281 76) 106),(R u106 (R u76 Z2281 76) 106)⟩,Z3359⟩,⟨⟨Z907,Z5059,Z907,Z907⟩,⟨(R Z1655 u80 80),Z5998,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2507 113),(R (R Z7068 u16 16) u80 80),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3616⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4126,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1148,Z5235,Z1148,Z1148⟩,⟨(R u109 Z1905 109),(R (R Z6316 u16 16) u80 80),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u120 Z2772 120),(R (R Z7457 u16 16) u80 80),(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z4279,(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨Z1370,Z5433,Z1370,Z1370⟩,⟨(R u106 Z2176 106),Z6584,(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R u60 Z3056 60),Z7752,(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨(R u76 Z611 76),Z4492,(R u76 Z611 76),(R u76 Z611 76)⟩,⟨(R u29 Z1503 29),Z5615,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2321 109),Z6849,(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3458⟩,⟨⟨Z979,Z5089,Z979,Z979⟩,⟨(R u106 Z1752 106),Z6057,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u49 Z2525 49),Z7099,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3671⟩⟩,⟨⟨⟨(R u8 Z147 8),Z4151,(R u8 Z147 8),(R u8 Z147 8)⟩,⟨(R u88 Z1232 88),Z5272,(R u88 Z1232 88),(R u88 Z1232 88)⟩,⟨Z1951,(R (R (R Z6346 u16 16) u64 64) u80 80),Z1951,Z1951⟩,⟨(R u120 Z2874 120),(R (R Z7476 u16 16) u80 80),(R u120 Z2874 120),(R u120 Z2874 120)⟩⟩,⟨⟨Z459,Z4331,Z459,Z459⟩,⟨Z1412,Z5467,Z1412,Z1412⟩,⟨Z2209,Z6636,Z2209,Z2209⟩,⟨(R (R Z3182 u61 61) u64 64),Z7800,(R (R Z3182 u61 61) u64 64),(R (R Z3182 u61 61) u64 64)⟩⟩,⟨⟨(R Z695 u16 16),Z4534,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u93 Z1536 93),Z5708,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u109 Z2359 109),Z6925,(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3508⟩,⟨⟨Z1005,Z5117,Z1005,Z1005⟩,⟨Z1819,(R (R Z6110 u16 16) u80 80),Z1819,Z1819⟩,⟨(R u113 Z2558 113),(R (R Z7298 u16 16) u80 80),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3738⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30577 ok30577)
