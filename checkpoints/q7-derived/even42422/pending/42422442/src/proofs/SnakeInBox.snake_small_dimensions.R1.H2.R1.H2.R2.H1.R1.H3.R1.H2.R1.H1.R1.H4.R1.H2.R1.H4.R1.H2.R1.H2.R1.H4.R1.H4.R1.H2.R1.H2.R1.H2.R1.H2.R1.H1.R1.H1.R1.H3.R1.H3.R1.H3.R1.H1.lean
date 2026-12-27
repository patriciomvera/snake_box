import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1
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
private def s32199 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1080953530431176720) (lf 57349) (lf 57349)) (node (lf 999903581552427150) (lf 7527055291976643887128) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 1663171) (lf 123158187999296) (lf 1663171) (lf 1663171)) (lf 108807456308923179341512744)) (node (node (lf 92918464454791) (lf 918823944785068062) (lf 92918464454791) (lf 92918464454791)) (node (lf 101716168319113) (lf 7895990175650529263644) (lf 101716168319113) (lf 101716168319113)) (node (lf 1663115) (lf 8560262102494514708488) (lf 1663115) (lf 1663115)) (lf 132507192107241)) (node (node (lf 25840603766799) (lf 1080976073842098252) (lf 25840603766799) (lf 25840603766799)) (node (lf 16308920467) (lf 105563719991326) (lf 16308920467) (lf 16308920467)) (node (lf 118211661586583) (lf 1998964) (lf 118211661586583) (lf 118211661586583)) (lf 3227913)) (node (node (lf 87421443301523) (lf 8855220860888101011472) (lf 87421443301523) (lf 87421443301523)) (node (lf 12953526441) (lf 7527136367765052981292) (lf 12953526441) (lf 12953526441)) (node (lf 15101305049) (lf 9076897063737167347768) (lf 15101305049) (lf 15101305049)) (lf 3211591))) (node (node (node (lf 1597587) (lf 864780748853870616) (lf 1597587) (lf 1597587)) (node (lf 88255274414891845003001860) (lf 8855301930079440338968) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 98531217821732469624815622) (lf 123159664394326) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 15906726059)) (node (node (lf 7379382255801213173892) (lf 918841537642201128) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 11745452171) (lf 7527172387765978988572) (lf 11745452171) (lf 11745452171)) (node (lf 8707854107422429315212) (lf 101164465455116) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 134706416615604)) (node (node (lf 11745222795) (lf 6198790635077291409424) (lf 11745222795) (lf 11745222795)) (node (lf 134702322573461) (lf 8855401012569777553438) (lf 134702322573461) (lf 134702322573461)) (node (lf 6510288921) (lf 127557845188696) (lf 6510288921) (lf 6510288921)) (lf 3522841)) (node (node (lf 7895918115861830975622) (lf 8265060158517142978576) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1564843) (lf 8855401020266358947884) (lf 1564843) (lf 1564843)) (lf 1925315) (lf 3440993))) (node (node (node (lf 11074183301) (lf 756694358065217564) (lf 11074183301) (lf 11074183301)) (node (lf 88859811084653856798556166) (lf 6198817663272125448220) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 7047028807) (lf 107761266884616) (lf 7047028807) (lf 7047028807)) (lf 130307900154029)) (node (node (lf 24740957921293) (lf 11678277678) (lf 24740957921293) (lf 24740957921293)) (node (lf 846771849111306380) (lf 6641584558137745408030) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 5167980561) (lf 7305793440084505690132) (lf 5167980561) (lf 5167980561)) (lf 7852466233)) (node (node (lf 9731948680) (lf 7379400270195359711248) (lf 9731948680) (lf 9731948680)) (node (lf 12819308711) (lf 8264952085320225423400) (lf 12819308711) (lf 12819308711)) (node (lf 1827027) (lf 107763280150566) (lf 1827027) (lf 1827027)) (lf 3227943)) (node (node (lf 101715094462601) (lf 8264843990133075312664) (lf 101715094462601) (lf 101715094462601)) (node (lf 1548469) (lf 8265060175009817395246) (lf 1548469) (lf 1548469)) (lf 15638241445) (lf 3375481))) (node (node (node (lf 10134610055) (lf 963859940924637212) (lf 10134610055) (lf 10134610055)) (node (lf 31338833174537) (lf 8264898035527627112476) (lf 31338833174537) (lf 31338833174537)) (node (lf 119310502125705) (lf 118756383326216) (lf 119310502125705) (lf 119310502125705)) (lf 7449927727)) (node (node (lf 95118293082253) (lf 1008911880586788928) (lf 95118293082253) (lf 95118293082253)) (node (lf 131403384938639) (lf 6641611579735509680158) (lf 131403384938639) (lf 131403384938639)) (node (lf 1761367) (lf 127554355527716) (lf 1761367) (lf 1761367)) (lf 1720439936224313406)) (node (node (lf 99516339626131) (lf 92368640737296) (lf 99516339626131) (lf 99516339626131)) (node (lf 1107989974287171734) (lf 6641611587432091074604) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 794719) (lf 127557845188696) (lf 794719) (lf 794719)) (lf 3473723)) (node (node (lf 1279072875734867988) (lf 7084306412609045069848) (lf 1279072875734867988) (lf 1279072875734867988)) (node (lf 12819226783) (lf 7896125296833490157620) (lf 12819226783) (lf 12819226783)) (lf 6912794663) (lf 734172510832263184)))) (node (node (node (node (lf 1138821) (lf 734173610880778264) (lf 1138821) (lf 1138821)) (node (lf 417827) (lf 8855220865286147522584) (lf 417827) (lf 417827)) (node (lf 11953940559313576148996) (lf 8855446067257749012544) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 132506789388489)) (node (node (lf 110512261111943) (lf 10603749406) (lf 110512261111943) (lf 110512261111943)) (node (lf 1044936279962468516) (lf 7379508363183486566428) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 5167947789) (lf 81373255860236) (lf 5167947789) (lf 5167947789)) (lf 132507124990184)) (node (node (lf 9961448981879765196806) (lf 14362894422) (lf 9961448981879765196806) (lf 9961448981879765196806)) (node (lf 29140480991253) (lf 7527172388865490616350) (lf 29140480991253) (lf 29140480991253)) (node (lf 8191327264458147414166) (lf 118759604551736) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3244303)) (node (node (lf 10671562903) (lf 98965710602256) (lf 10671562903) (lf 10671562903)) (node (lf 101716973658265) (lf 7527172396562072010796) (lf 101716973658265) (lf 101716973658265)) (node (lf 876647) (lf 8560262135479863541828) (lf 876647) (lf 876647)) (lf 3211601))) (node (node (node (lf 1409392645) (lf 918823944382414872) (lf 1409392645) (lf 1409392645)) (node (lf 125905692598437) (lf 8265042148516679974936) (lf 125905692598437) (lf 125905692598437)) (node (lf 118210990497927) (lf 76974940848136) (lf 118210990497927) (lf 118210990497927)) (lf 1071986469458493610)) (node (node (lf 7379454317793767399556) (lf 810742501865848876) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 59927477723173) (lf 8855337961075482624028) (lf 59927477723173) (lf 59927477723173)) (node (lf 16040681615) (lf 101164599672846) (lf 16040681615) (lf 16040681615)) (lf 974935)) (node (node (lf 11745353871) (lf 7084234350616960499728) (lf 11745353871) (lf 11745353871)) (node (lf 134702591025301) (lf 7379472340983537303592) (lf 134702591025301) (lf 134702591025301)) (node (lf 119311441666201) (lf 134155988795496) (lf 119311441666201) (lf 119311441666201)) (lf 3473693)) (node (node (lf 48929945346069) (lf 131951059927056) (lf 48929945346069) (lf 48929945346069)) (node (lf 4362575925) (lf 7896017207143898185774) (lf 4362575925) (lf 4362575925)) (lf 8929278100447367282850) (lf 3195235))) (node (node (node (lf 1543577607) (lf 810737553593761820) (lf 1543577607) (lf 1543577607)) (node (lf 127005338443943) (lf 7379409283991684235292) (lf 127005338443943) (lf 127005338443943)) (node (lf 5973286981) (lf 129751499767816) (lf 5973286981) (lf 5973286981)) (lf 16175177933)) (node (node (lf 42333143932933) (lf 864790095440904244) (lf 42333143932933) (lf 42333143932933)) (node (lf 8707709974640019669132) (lf 92369580261406) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 7584096329) (lf 1228822) (lf 7584096329) (lf 7584096329)) (lf 1693418338057388088)) (node (node (lf 10134659219) (lf 8855139796094808195088) (lf 10134659219) (lf 10134659219)) (node (lf 16577405095) (lf 8265006128515753967656) (lf 16577405095) (lf 16577405095)) (node (lf 1810525) (lf 107764488110136) (lf 1810525) (lf 1810525)) (lf 3244331)) (node (node (lf 119307280490633) (lf 6420178589958019465240) (lf 119307280490633) (lf 119307280490633)) (node (lf 1564735) (lf 131953073193006) (lf 1564735) (lf 1564735)) (lf 16443547813) (lf 3187075))) (node (node (node (lf 13355901063) (lf 1080953531236483100) (lf 13355901063) (lf 13355901063)) (node (lf 57728185999397) (lf 7084324429206577840156) (lf 57728185999397) (lf 57728185999397)) (node (lf 128106595131529) (lf 7305739390291907379208) (lf 128106595131529) (lf 128106595131529)) (lf 16175194343)) (node (node (lf 112710479093893) (lf 918844288233209928) (lf 112710479093893) (lf 112710479093893)) (node (lf 1071952929991475342) (lf 95668115193886) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 65426780905495) (lf 101166210285606) (lf 65426780905495) (lf 65426780905495)) (lf 16107962560)) (node (node (lf 99516339626117) (lf 7084324422609508073488) (lf 99516339626117) (lf 99516339626117)) (node (lf 35737953542169) (lf 95669054717996) (lf 35737953542169) (lf 35737953542169)) (node (lf 778271) (lf 135255500439656) (lf 778271) (lf 778271)) (lf 3375425)) (node (node (lf 103364630315148) (lf 8855193843688383250456) (lf 103364630315148) (lf 103364630315148)) (node (lf 1441187619047702584) (lf 123157382692916) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 15638257831) (lf 774708755769425936)))) (node (node (node (node (lf 1138823) (lf 774702701744513048) (lf 1138823) (lf 1138823)) (node (lf 1466531) (lf 7896017195049270280216) (lf 1466531) (lf 1466531)) (node (lf 125907571875973) (lf 123158724870216) (lf 125907571875973) (lf 125907571875973)) (lf 1080992019110461640)) (node (node (lf 92919001325701) (lf 1080950779504255006) (lf 92919001325701) (lf 92919001325701)) (node (lf 1044936279962452104) (lf 8264952078723155656732) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 112713566560397) (lf 1146892) (lf 112713566560397) (lf 112713566560397)) (lf 16443662515)) (node (node (lf 87420906365063) (lf 16107044899) (lf 87420906365063) (lf 87420906365063)) (node (lf 64324987297813) (lf 112160789856286) (lf 64324987297813) (lf 64324987297813)) (node (lf 9076798001593970114710) (lf 108864805060676) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3277077)) (node (node (lf 14429659287) (lf 7527136352371890192400) (lf 14429659287) (lf 14429659287)) (node (lf 499755) (lf 112161729380396) (lf 499755) (lf 499755)) (node (lf 1990885) (lf 8707908146763358076998) (lf 1990885) (lf 1990885)) (lf 3490135))) (node (node (node (lf 4630814725) (lf 963853888912908312) (lf 4630814725) (lf 4630814725)) (node (lf 125906229502117) (lf 8265060162915189489688) (lf 125906229502117) (lf 125906229502117)) (node (lf 15503777927) (lf 7305577260705321746440) (lf 15503777927) (lf 15503777927)) (lf 13429734148749317144620)) (node (node (lf 11476770955) (lf 963864889196724268) (lf 11476770955) (lf 11476770955)) (node (lf 11068532857727317475340) (lf 8855355975473992138780) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 130856783528134) (lf 107762072190996) (lf 130856783528134) (lf 130856783528134)) (lf 7986913385)) (node (node (lf 1140973577) (lf 7895891089861657165840) (lf 1140973577) (lf 1140973577)) (node (lf 6936804533563976614036) (lf 7084333443002902364200) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 119311374549144) (lf 8560036937906308562980) (lf 119311374549144) (lf 119311374549144)) (lf 3440927)) (node (node (lf 48929945329673) (lf 6346382606463792283672) (lf 48929945329673) (lf 48929945329673)) (node (lf 4094074909) (lf 7527136368864564609070) (lf 4094074909) (lf 4094074909)) (lf 7315693637) (lf 3342697))) (node (node (node (lf 2617368583) (lf 900809546141335580) (lf 2617368583) (lf 2617368583)) (node (lf 11745419399) (lf 8264852999531353325596) (lf 11745419399) (lf 11745419399)) (node (lf 57729259970569) (lf 7305649318299359805448) (lf 57729259970569) (lf 57729259970569)) (lf 15906676909)) (node (node (lf 95117487743115) (lf 1008905283517022260) (lf 95117487743115) (lf 95117487743115)) (node (lf 61026049777679) (lf 6641602572536254922782) (lf 61026049777679) (lf 61026049777679)) (node (lf 1513271053890715720) (lf 130851950936086) (lf 1513271053890715720) (lf 1513271053890715720)) (lf 2007229)) (node (node (lf 945853788350218387) (lf 7379409277394614468624) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 12819161239) (lf 7896125290236420390952) (lf 12819161239) (lf 12819161239)) (node (lf 15101305037) (lf 130854232637496) (lf 15101305037) (lf 15101305037)) (lf 3457325)) (node (node (lf 972861642219094152) (lf 7526983234382605828120) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 4228243487) (lf 7527136372163099492404) (lf 4228243487) (lf 4228243487)) (lf 7449944167) (lf 3383707))) (node (node (node (lf 22541666230281) (lf 878296495940796446) (lf 22541666230281) (lf 22541666230281)) (node (lf 10920940896786378440740) (lf 7895981168451274506268) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 1044945627757707400) (lf 8707745983091911983112) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 16040911023)) (node (node (lf 7526974222789667537028) (lf 1080973874818842696) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1466419) (lf 7379508364282998194206) (lf 1466419) (lf 1466419)) (node (lf 119311441748167) (lf 135251071254566) (lf 119311441748167) (lf 119311441748167)) (lf 3260675)) (node (node (lf 810731505810817156) (lf 8264916043329066860560) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 3825639449) (lf 7084360466799689891884) (lf 3825639449) (lf 3825639449)) (node (lf 1827031) (lf 8560262128882793775160) (lf 1827031) (lf 1827031)) (lf 3506497)) (node (node (lf 990895282651824268) (lf 7379472332187444281368) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 12953559225) (lf 8855446060660679245876) (lf 12953559225) (lf 12953559225)) (lf 16577781959) (lf 878307490117713936)))) (node (node (node (node (lf 1204363) (lf 783715955561054232) (lf 1204363) (lf 1204363)) (node (lf 29140078338053) (lf 7527136356769936703512) (lf 29140078338053) (lf 29140078338053)) (node (lf 1026930679425286276) (lf 131955086458956) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 1080992018976014504)) (node (node (lf 110511187435657) (lf 810740302842593320) (lf 110511187435657) (lf 110511187435657)) (node (lf 90068884478223274941366282) (lf 105563585773596) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1062970472097464516) (lf 118756651761676) (lf 1062970472097464516) (lf 1062970472097464516)) (lf 1108019665060905138)) (node (node (lf 10671497359) (lf 1080981565829988419) (lf 10671497359) (lf 10671497359)) (node (lf 93091568025198314593222676) (lf 117658348077086) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 5973401673) (lf 134153572876356) (lf 5973401673) (lf 5973401673)) (lf 3375385)) (node (node (lf 10671546503) (lf 109960827043856) (lf 10671546503) (lf 10671546503)) (node (lf 1564861) (lf 117659287601196) (lf 1564861) (lf 1564861)) (node (lf 1990887) (lf 9003074076237361938520) (lf 1990887) (lf 1990887)) (lf 3539291))) (node (node (node (lf 13221568645) (lf 1080953530968047640) (lf 13221568645) (lf 13221568645)) (node (lf 8412490009117514285188) (lf 131951596797976) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 48933166964805) (lf 90169080578056) (lf 48933166964805) (lf 48933166964805)) (lf 132507057873101)) (node (node (lf 909820592747806859) (lf 810743601377476654) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 130303739125925) (lf 8265105201110486532124) (lf 130303739125925) (lf 130303739125925)) (node (lf 130856783495310) (lf 107762072190996) (lf 130856783495310) (lf 130856783495310)) (lf 7986815033)) (node (node (lf 79724123619464) (lf 6346382602065745772560) (lf 79724123619464) (lf 79724123619464)) (node (lf 9002857884217955877012) (lf 8855220874082240544808) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1558297154291384394) (lf 135250937036836) (lf 1558297154291384394) (lf 1558297154291384394)) (lf 3178789)) (node (node (lf 10330573028832560988168) (lf 7379400274593406222360) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 12953559197) (lf 7527172397661583638574) (lf 12953559197) (lf 12953559197)) (lf 6778560549) (lf 3342703))) (node (node (node (lf 9597689991) (lf 918841536836894748) (lf 9597689991) (lf 9597689991)) (node (lf 1384489) (lf 7379454319987958022172) (lf 1384489) (lf 1384489)) (node (lf 119310502125765) (lf 6789149491433807593480) (lf 119310502125765) (lf 119310502125765)) (lf 7584211051)) (node (node (lf 112711552835723) (lf 12885450816) (lf 112711552835723) (lf 112711552835723)) (node (lf 96218744414351) (lf 94568603549726) (lf 96218744414351) (lf 96218744414351)) (node (lf 16309215443) (lf 101166076067876) (lf 16309215443) (lf 16309215443)) (lf 210014640652382)) (node (node (lf 29139004465157) (lf 8855148803294062952464) (lf 29139004465157) (lf 29139004465157)) (node (lf 855785096216887446) (lf 123156577386536) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 14832738461) (lf 127556503011396) (lf 14832738461) (lf 14832738461)) (lf 3391797)) (node (node (lf 972878684850651272) (lf 8855148807692109463576) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 12953575599) (lf 7527172400960118521908) (lf 12953575599) (lf 12953575599)) (lf 7449927751) (lf 3506559))) (node (node (node (lf 79791760605869319544422404) (lf 864780749256523806) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 128104447402149) (lf 7084333436405832597532) (lf 128104447402149) (lf 128104447402149)) (node (lf 1679563) (lf 8560181037701221892104) (lf 1679563) (lf 1679563)) (lf 7584211053)) (node (node (lf 7527046286980976582788) (lf 963882476215304227) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 12148170899) (lf 8264952079822667284510) (lf 12148170899) (lf 12148170899)) (node (lf 135804653084887) (lf 1769560) (lf 135804653084887) (lf 135804653084887)) (lf 3514795)) (node (node (lf 17044108140563) (lf 7379481334988652527632) (lf 17044108140563) (lf 17044108140563)) (node (lf 3825541145) (lf 7896017206044386557996) (lf 3825541145) (lf 3825541145)) (node (lf 6510338137) (lf 8781695115361749106744) (lf 6510338137) (lf 6510338137)) (lf 3195205)) (node (node (lf 104464276177038) (lf 8264916047727113371672) (lf 104464276177038) (lf 104464276177038)) (node (lf 614467) (lf 112163071557696) (lf 614467) (lf 614467)) (lf 1908841) (lf 10939924496))))) (node (node (node (node (node (lf 155659) (lf 1080971122617221136) (lf 155659) (lf 155659)) (node (lf 303139) (lf 95667712540696) (lf 303139) (lf 303139)) (node (lf 1728707) (lf 131954281152576) (lf 1728707) (lf 1728707)) (lf 132506789404873)) (node (node (lf 110510650499207) (lf 918821190502998046) (lf 110510650499207) (lf 110510650499207)) (node (lf 128104447385737) (lf 8264925057125391384604) (lf 128104447385737) (lf 128104447385737)) (node (lf 1679437) (lf 8707836055084459556872) (lf 1679437) (lf 1679437)) (lf 16175194349)) (node (node (lf 25840603750411) (lf 14362001443) (lf 25840603750411) (lf 25840603750411)) (node (lf 1482805) (lf 7896071241543333707806) (lf 1482805) (lf 1482805)) (node (lf 135804116164759) (lf 2015350) (lf 135804116164759) (lf 135804116164759)) (lf 3326217)) (node (node (lf 10268893331) (lf 7084360451406527102992) (lf 10268893331) (lf 10268893331)) (node (lf 12953526425) (lf 105564659515436) (lf 12953526425) (lf 12953526425)) (node (lf 123709958095064) (lf 8707755023276515573828) (lf 123709958095064) (lf 123709958095064)) (lf 3293511))) (node (node (node (lf 7158066364012550996100) (lf 878307490654584856) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 88255274414894044026257412) (lf 7527172385566955733016) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 14430052551) (lf 131955757547606) (lf 14430052551) (lf 14430052551)) (lf 16040943819)) (node (node (lf 7379454313395251101828) (lf 11275624488) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 15772016811) (lf 109961632350236) (lf 15772016811) (lf 15772016811)) (node (lf 1062970472097415308) (lf 129751768203276) (lf 1062970472097415308) (lf 1062970472097415308)) (lf 2023543)) (node (node (lf 96217938911367) (lf 6346364587667236257808) (lf 96217938911367) (lf 96217938911367)) (node (lf 103916265447589) (lf 6420241649148895789096) (lf 103916265447589) (lf 103916265447589)) (node (lf 5973286937) (lf 129756868477016) (lf 5973286937) (lf 5973286937)) (lf 3375389)) (node (node (lf 1253401) (lf 8855355968876922372112) (lf 1253401) (lf 1253401)) (node (lf 1466539) (lf 7084360467899201519662) (lf 1466539) (lf 1466539)) (lf 1925283) (lf 3490145))) (node (node (node (lf 13221666949) (lf 774708756574732316) (lf 13221666949) (lf 13221666949)) (node (lf 10847144904496058220550) (lf 6346391615862070296604) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 4899528713) (lf 108860778528776) (lf 4899528713) (lf 4899528713)) (lf 16175177957)) (node (node (lf 42333143965709) (lf 11677491246) (lf 42333143965709) (lf 42333143965709)) (node (lf 1062952877763674276) (lf 7084306415907579953182) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 7584096333) (lf 8560172037099036901396) (lf 7584096333) (lf 7584096333)) (lf 7047159865)) (node (node (lf 9731932296) (lf 7526974222785304559632) (lf 9731932296) (lf 9731932296)) (node (lf 12819308695) (lf 7527136365566029725736) (lf 12819308695) (lf 12819308695)) (node (lf 1827019) (lf 127554489745446) (lf 1827019) (lf 1827019)) (lf 3309863)) (node (node (lf 119307280507017) (lf 8855139800492854706200) (lf 119307280507017) (lf 119307280507017)) (node (lf 12684992669) (lf 8855355985369596788782) (lf 12684992669) (lf 12684992669)) (lf 15906676933) (lf 3424633))) (node (node (node (lf 11208351879) (lf 963877533110681628) (lf 11208351879) (lf 11208351879)) (node (lf 57728185999399) (lf 8855193845887406506012) (lf 57728185999399) (lf 57728185999399)) (node (lf 128106595147913) (lf 127552476479496) (lf 128106595147913) (lf 128106595147913)) (lf 13503521126143666995246)) (node (node (lf 112710479126669) (lf 1008913531800387648) (lf 112710479126669) (lf 112710479126669)) (node (lf 131404458745999) (lf 7084333437505344225310) (lf 131404458745999) (lf 131404458745999)) (node (lf 48934106587159) (lf 129753378816036) (lf 48934106587159) (lf 48934106587159)) (lf 1974497)) (node (node (lf 86321931657349) (lf 7895963147455695224848) (lf 86321931657349) (lf 86321931657349)) (node (lf 1107989973884518550) (lf 7084333445201925619756) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 6510338079) (lf 135254426697816) (lf 6510338079) (lf 6510338079)) (lf 3506491)) (node (node (lf 1279072875734867980) (lf 7379454317788934766616) (lf 1279072875734867980) (lf 1279072875734867980)) (node (lf 1581121) (lf 8265060178308352278580) (lf 1581121) (lf 1581121)) (lf 16040927463) (lf 878287698908119056)))) (node (node (node (node (lf 1204357) (lf 711652308504789016) (lf 1204357) (lf 1204357)) (node (lf 1351843) (lf 7084360455804573614104) (lf 1351843) (lf 1351843)) (node (lf 11953940561512599404548) (lf 112163608428616) (lf 11953940561512599404548) (lf 11953940561512599404548)) (lf 132506789388457)) (node (node (lf 84122371432581) (lf 13087522846) (lf 84122371432581) (lf 84122371432581)) (node (lf 1044928033423917192) (lf 7527082315773431414812) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 7315496973) (lf 82472767504396) (lf 7315496973) (lf 7315496973)) (lf 7986913395)) (node (node (lf 87420906365067) (lf 15033172003) (lf 87420906365067) (lf 87420906365067)) (node (lf 31339638464533) (lf 109961766567966) (lf 31339638464533) (lf 31339638464533)) (node (lf 9076798002144061571222) (lf 127555697705016) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3260687)) (node (node (lf 118208171548823) (lf 8264952072126085890064) (lf 118208171548823) (lf 118208171548823)) (node (lf 106115288604825) (lf 109962706092076) (lf 106115288604825) (lf 106115288604825)) (node (lf 106994141370981130044981282) (lf 9003056050843736145988) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3244369))) (node (node (node (lf 4630618117) (lf 10939990040) (lf 4630618117) (lf 4630618117)) (node (lf 99517145063557) (lf 8855337958876459368472) (lf 99517145063557) (lf 99517145063557)) (node (lf 127007083520135) (lf 78074452492296) (lf 127007083520135) (lf 127007083520135)) (lf 1941613)) (node (node (lf 1006739467) (lf 864785697394393132) (lf 1006739467) (lf 1006739467)) (node (lf 59926403915789) (lf 112160655638556) (lf 59926403915789) (lf 59926403915789)) (node (lf 14966907023) (lf 107761669537806) (lf 14966907023) (lf 14966907023)) (lf 16577880279)) (node (node (lf 6420178585566483398790) (lf 7379382255796850196496) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 103915996881045) (lf 94569274638376) (lf 103915996881045) (lf 103915996881045)) (node (lf 123709622395033) (lf 91270471270436) (lf 123709622395033) (lf 123709622395033)) (lf 3490077)) (node (node (lf 31337759301641) (lf 8855446040869469945872) (lf 31337759301641) (lf 31337759301641)) (node (lf 4362575917) (lf 8264952088618760306734) (lf 4362575917) (lf 4362575917)) (lf 7315726437) (lf 3228003))) (node (node (node (lf 2617319431) (lf 864776894657355804) (lf 2617319431) (lf 2617319431)) (node (lf 11342766215) (lf 7526983236581629083676) (lf 11342766215) (lf 11342766215)) (node (lf 7047028805) (lf 6125057697579801018376) (lf 7047028805) (lf 7047028805)) (lf 16175177901)) (node (node (lf 42334217674757) (lf 918833290969448500) (lf 42334217674757) (lf 42334217674757)) (node (lf 1062952877763625100) (lf 7895963155152276619294) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 6510157841) (lf 107762206408726) (lf 6510157841) (lf 6510157841)) (lf 1693417238545760312)) (node (node (lf 12013707411) (lf 6346391609265000529936) (lf 12013707411) (lf 12013707411)) (node (lf 16577405079) (lf 7527172394363048755240) (lf 16577405079) (lf 16577405079)) (node (lf 6510321741) (lf 118759604551736) (lf 6510321741) (lf 6510321741)) (lf 3375405)) (node (node (lf 119309428007061) (lf 6641539518842936737816) (lf 119309428007061) (lf 119309428007061)) (node (lf 4362592303) (lf 8265105211006091182126) (lf 4362592303) (lf 4362592303)) (lf 15369543845) (lf 3219847))) (node (node (node (lf 13356032135) (lf 1080971123422527516) (lf 13356032135) (lf 13356032135)) (node (lf 57727112224777) (lf 7379472334386467536924) (lf 57727112224777) (lf 57727112224777)) (node (lf 128107668906121) (lf 8560117987306438590472) (lf 128107668906121) (lf 128107668906121)) (lf 132507192058031)) (node (node (lf 112711552835717) (lf 13422362691) (lf 112711552835717) (lf 112711552835717)) (node (lf 1071961176664260750) (lf 8264925058224903012382) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 103367511432038939215151174) (lf 118758396592166) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3195139)) (node (node (lf 6641530511650192507012) (lf 7379472327789397770256) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 4362543157) (lf 7895990184446622285868) (lf 4362543157) (lf 4362543157)) (node (lf 15101321431) (lf 7305793459875714990136) (lf 15101321431) (lf 15101321431)) (lf 3408193)) (node (node (lf 120956816359564) (lf 6420241640352802766872) (lf 120956816359564) (lf 120956816359564)) (node (lf 175926223028284) (lf 131953475846196) (lf 175926223028284) (lf 175926223028284)) (lf 16577847527) (lf 878296495001272336)))) (node (node (node (node (lf 1204359) (lf 774708756306296856) (lf 1204359) (lf 1204359)) (node (lf 1351717) (lf 8264952076524132401176) (lf 1351717) (lf 1351717)) (node (lf 1026932878649893058) (lf 131954818023496) (lf 1026932878649893058) (lf 1026932878649893058)) (lf 1080992019110461608)) (node (node (lf 110511187370117) (lf 1080971123556745246) (lf 110511187370117) (lf 110511187370117)) (node (lf 1400875) (lf 8855247889082935050268) (lf 1400875) (lf 1400875)) (node (lf 130306960629957) (lf 101164465455116) (lf 130306960629957) (lf 130306960629957)) (lf 16577880275)) (node (node (lf 96216999387271) (lf 16107044931) (lf 96216999387271) (lf 96216999387271)) (node (lf 93089501971846011145191444) (lf 7896125284738862252062) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 1777753) (lf 118760409858116) (lf 1777753) (lf 1777753)) (lf 3162391)) (node (node (lf 10671546515) (lf 105562780467216) (lf 10671546515) (lf 10671546515)) (node (lf 516139) (lf 7896125292435443646508) (lf 516139) (lf 516139)) (node (lf 1876163) (lf 8707908156658962727000) (lf 1876163) (lf 1876163)) (lf 3539287))) (node (node (node (lf 9463472261) (lf 963877532842246168) (lf 9463472261) (lf 9463472261)) (node (lf 125905692565637) (lf 8855355973274968883224) (lf 125905692565637) (lf 125905692565637)) (node (lf 8486466154191170060422) (lf 82472499068936) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 13429734148749316948012)) (node (node (lf 13624254603) (lf 963877534184423468) (lf 13624254603) (lf 13624254603)) (node (lf 11068532865973856059404) (lf 117658213859356) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 122059348295822) (lf 118757188632596) (lf 122059348295822) (lf 122059348295822)) (lf 7986913369)) (node (node (lf 1140957193) (lf 8264825971336519286800) (lf 1140957193) (lf 1140957193)) (node (lf 9002857885867424759972) (lf 7379481348182792060968) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 123159866572952) (lf 101166076067876) (lf 123159866572952) (lf 123159866572952)) (lf 3473695)) (node (node (lf 48932092846101) (lf 6420169582758764707864) (lf 48932092846101) (lf 48932092846101)) (node (lf 4094009373) (lf 105564793733166) (lf 4094009373) (lf 4094009373)) (lf 7315693605) (lf 3195245))) (node (node (node (lf 2617434119) (lf 900805692213452828) (lf 2617434119) (lf 2617434119)) (node (lf 15503581351) (lf 8855148809891132719132) (lf 15503581351) (lf 15503581351)) (node (lf 7047159881) (lf 7969732104954111623176) (lf 7047159881) (lf 7047159881)) (lf 15906480301)) (node (node (lf 112709673787531) (lf 900827140743299136) (lf 112709673787531) (lf 112709673787531)) (node (lf 11142112669538808283150) (lf 7084324430306089467934) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 1513262256455483408) (lf 8707908120375079010326) (lf 1513262256455483408) (lf 1513262256455483408)) (lf 1941725)) (node (node (lf 1220629) (lf 7526983229984559317008) (lf 1220629) (lf 1220629)) (node (lf 16577454247) (lf 8265060171711282511912) (lf 16577454247) (lf 16577454247)) (node (lf 1843421) (lf 135252279214136) (lf 1843421) (lf 1843421)) (lf 3359023)) (node (node (lf 972878684850667668) (lf 86871619387416) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 516143) (lf 105565196386356) (lf 516143) (lf 516143)) (lf 7047274567) (lf 3408255))) (node (node (node (lf 40133852274697) (lf 783715955963707422) (lf 40133852274697) (lf 40133852274697)) (node (lf 10920940896786378440712) (lf 8264916049926136627228) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 1044953874296258696) (lf 9002893888271801679880) (lf 1044953874296258696) (lf 1044953874296258696)) (lf 1080995317913796782)) (node (node (lf 7527046280383705464964) (lf 13691543628) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 3557187603) (lf 7527082316872943042590) (lf 3557187603) (lf 3557187603)) (node (lf 135804250415315) (lf 1507384) (lf 135804250415315) (lf 135804250415315)) (lf 3293443)) (node (node (lf 810733704834072708) (lf 8855211853688846254096) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 35737953443865) (lf 7379508371979579588652) (lf 35737953443865) (lf 35737953443865)) (node (lf 14967038111) (lf 9002983986652628320312) (lf 14967038111) (lf 14967038111)) (lf 3522881)) (node (node (lf 1302559) (lf 7527046284777389129752) (lf 1302559) (lf 1302559)) (node (lf 106115624304824) (lf 7527172407557188288576) (lf 106115624304824) (lf 106115624304824)) (lf 16577781927) (lf 900827137522073616)))) (node (node (node (node (lf 1335435) (lf 783709902542848024) (lf 1335435) (lf 1335435)) (node (lf 55528894341157) (lf 105563317338136) (lf 55528894341157) (lf 55528894341157)) (node (lf 1026932878448541828) (lf 8265105227498765598796) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 7449976939)) (node (node (lf 110512261177481) (lf 864783498371137576) (lf 110512261177481) (lf 110512261177481)) (node (lf 11745468587) (lf 7896071240443822080028) (lf 11745468587) (lf 11745468587)) (node (lf 990904631520952460) (lf 129751768203276) (lf 990904631520952460) (lf 990904631520952460)) (lf 2007157)) (node (node (lf 11745239183) (lf 1080981571400237142) (lf 11745239183) (lf 11745239183)) (node (lf 101716973740197) (lf 123155906297886) (lf 101716973740197) (lf 101716973740197)) (node (lf 5973401625) (lf 118760544075846) (lf 5973401625) (lf 5973401625)) (lf 3408153)) (node (node (lf 118208171532423) (lf 8265042144118633463824) (lf 118208171532423) (lf 118208171532423)) (node (lf 1548467) (lf 123156845821996) (lf 1548467) (lf 1548467)) (node (lf 1892547) (lf 9076897081329353392216) (lf 1892547) (lf 1892547)) (lf 3318163))) (node (node (node (lf 10000375941) (lf 1080971123154092056) (lf 10000375941) (lf 10000375941)) (node (lf 8412526037914533249156) (lf 8265105198911463276568) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 57729259987013) (lf 91268592222216) (lf 57729259987013) (lf 57729259987013)) (lf 132507057873069)) (node (node (lf 1155085) (lf 864786796906020910) (lf 1155085) (lf 1155085)) (node (lf 130303739125901) (lf 8855401011470265925660) (lf 130303739125901) (lf 130303739125901)) (node (lf 1071978770662473870) (lf 118757188632596) (lf 1071978770662473870) (lf 1071978770662473870)) (lf 7986683961)) (node (node (lf 79724123619464) (lf 6420169578360718196752) (lf 79724123619464) (lf 79724123619464)) (node (lf 9002857885867424645268) (lf 7084360464600666636328) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1827037) (lf 8560118002699601379364) (lf 1827037) (lf 1827037)) (lf 3195173)) (node (node (lf 10330573028832560971784) (lf 7526974227183351070744) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 1581245) (lf 109962840309806) (lf 1581245) (lf 1581245)) (lf 15906709733) (lf 3457393))) (node (node (node (lf 10134560903) (lf 10940022812) (lf 10134560903) (lf 10134560903)) (node (lf 31338833174565) (lf 7527028272577902870556) (lf 31338833174565) (lf 31338833174565)) (node (lf 128106595147973) (lf 7969741112153366380552) (lf 128106595147973) (lf 128106595147973)) (lf 7584211047)) (node (node (lf 86321394720901) (lf 13087801408) (lf 86321394720901) (lf 86321394720901)) (node (lf 131403384971431) (lf 7895981169550786134046) (lf 131403384971431) (lf 131403384971431)) (node (lf 14430134419) (lf 107763145932836) (lf 14430134419) (lf 14430134419)) (lf 210014640652350)) (node (node (lf 10182836929063844724740) (lf 6420223621556246741008) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 1107989974287270054) (lf 131952670539816) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 1810589) (lf 129755526299716) (lf 1810589) (lf 1810589)) (lf 3424565)) (node (node (lf 1286173) (lf 6346436649659320827928) (lf 1286173) (lf 1286173)) (node (lf 12953575583) (lf 109963242962996) (lf 12953575583) (lf 12953575583)) (lf 7449927719) (lf 3539327))) (node (node (node (lf 79791760605869320014209030) (lf 864777994370547742) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 101716168335497) (lf 7379481341585722294300) (lf 101716168335497) (lf 101716168335497)) (node (lf 15772262603) (lf 8707754990291166740488) (lf 15772262603) (lf 15772262603)) (lf 7584211049)) (node (node (lf 1171471) (lf 963882476215304259) (lf 1171471) (lf 1171471)) (node (lf 16308936883) (lf 8855247890182446678046) (lf 16308936883) (lf 16308936883)) (node (lf 122610110881943) (lf 1900648) (lf 122610110881943) (lf 122610110881943)) (lf 3547567)) (node (node (lf 17044108140551) (lf 7527055287578597376016) (lf 17044108140551) (lf 17044108140551)) (node (lf 12953526453) (lf 8264952087519248678956) (lf 12953526453) (lf 12953526453)) (node (lf 6510321753) (lf 9003056044246666379320) (lf 6510321753) (lf 6510321753)) (lf 3227973)) (node (node (lf 122056462221454) (lf 6641611576436974796824) (lf 122056462221454) (lf 122056462221454)) (node (lf 680003) (lf 7896125303430559924288) (lf 680003) (lf 680003)) (lf 7047258153) (lf 9664225296))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 734172511369134104) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 319523) (lf 7895990173451506008088) (lf 319523) (lf 319523)) (node (lf 1613893) (lf 8265105220901695832128) (lf 1613893) (lf 1613893)) (lf 132506789404841)) (node (node (lf 92919001325703) (lf 918841536971112478) (lf 92919001325703) (lf 92919001325703)) (node (lf 128105521160329) (lf 8855220867485170778140) (lf 128105521160329) (lf 128105521160329)) (node (lf 7315497035) (lf 8707908112678497615880) (lf 7315497035) (lf 7315497035)) (lf 16175194345)) (node (node (lf 25840603750407) (lf 14362632278) (lf 25840603750407) (lf 25840603750407)) (node (lf 31339638579237) (lf 8265006123018195828766) (lf 31339638579237) (lf 31339638579237)) (node (lf 122609976533143) (lf 107764488110136) (lf 122609976533143) (lf 122609976533143)) (lf 3162383)) (node (node (lf 118207768879251) (lf 7379508356586416799760) (lf 118207768879251) (lf 118207768879251)) (node (lf 12416524441) (lf 7896071249239915102252) (lf 12416524441) (lf 12416524441)) (node (lf 843877) (lf 9002902928456405270596) (lf 843877) (lf 843877)) (lf 3457357))) (node (node (node (lf 2483101701) (lf 900803493190197272) (lf 2483101701) (lf 2483101701)) (node (lf 99517413531813) (lf 109961363914776) (lf 99517413531813) (lf 99517413531813)) (node (lf 15503794375) (lf 131956428636256) (lf 15503794375) (lf 15503794375)) (lf 16040943787)) (node (node (lf 7379454317793297612932) (lf 1080956280485314600) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 8633859947400709554314) (lf 7896107269240841109532) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 16040681671) (lf 90169483231246) (lf 16040681671) (lf 16040681671)) (lf 974963)) (node (node (lf 10671480967) (lf 6420151563962208682000) (lf 10671480967) (lf 10671480967)) (node (lf 101716973625493) (lf 6641602578033813061672) (lf 101716973625493) (lf 101716973625493)) (node (lf 123709622509769) (lf 134154915053656) (lf 123709622509769) (lf 123709622509769)) (lf 3391773)) (node (node (lf 13745439023113) (lf 117657408552976) (lf 13745439023113) (lf 13745439023113)) (node (lf 104466222563498) (lf 7379508373079091216430) (lf 104466222563498) (lf 104466222563498)) (lf 1990851) (lf 3514795))) (node (node (node (lf 13221798021) (lf 878296495806578716) (lf 13221798021) (lf 13221798021)) (node (lf 11745435815) (lf 6641539521041959993372) (lf 11745435815) (lf 11745435815)) (node (lf 48933166964745) (lf 118756383326216) (lf 48933166964745) (lf 48933166964745)) (lf 132507057823949)) (node (node (lf 42334217707533) (lf 1008901984982138926) (lf 42334217707533) (lf 42334217707533)) (node (lf 1062944631225090188) (lf 7379454321087469649950) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 6510190609) (lf 8560181044298291658772) (lf 6510190609) (lf 6510190609)) (lf 1693418338862825560)) (node (node (lf 1204243) (lf 85771570872336) (lf 1204243) (lf 1204243)) (node (lf 16577454265) (lf 105564391079976) (lf 16577454265) (lf 16577454265)) (node (lf 1728715) (lf 8560118003799113007142) (lf 1728715) (lf 1728715)) (lf 3326247)) (node (node (lf 119309428007063) (lf 6198817661073102192664) (lf 119309428007063) (lf 119309428007063)) (node (lf 1548461) (lf 117659421818926) (lf 1548461) (lf 1548461)) (lf 15906676901) (lf 3449251))) (node (node (node (lf 13355835527) (lf 1008895937198424092) (lf 13355835527) (lf 13355835527)) (node (lf 57727112241161) (lf 6420241642551826022428) (lf 57727112241161) (lf 57727112241161)) (node (lf 128107668906181) (lf 130851011411976) (lf 128107668906181) (lf 128107668906181)) (lf 16175194347)) (node (node (lf 112711552868493) (lf 1080969474624847936) (lf 112711552868493) (lf 112711552868493)) (node (lf 855780147877691534) (lf 7379481342685233922078) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 48934106488855) (lf 134151425392676) (lf 48934106488855) (lf 48934106488855)) (lf 1974465)) (node (node (lf 99516339658901) (lf 8264898028930557345808) (lf 99516339658901) (lf 99516339658901)) (node (lf 1515577) (lf 7379481350381815316524) (lf 1515577) (lf 1515577)) (node (lf 778327) (lf 129757942218856) (lf 778327) (lf 778327)) (lf 3522875)) (node (node (lf 10478164998020038557708) (lf 7527028270378879615000) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 1441187619047702584) (lf 8855355988668131672116) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 16577798375) (lf 711647910458277904)))) (node (node (node (node (lf 1335429) (lf 878288798956634136) (lf 1335429) (lf 1335429)) (node (lf 1368227) (lf 7527082313574408159256) (lf 1368227) (lf 1368227)) (node (lf 125907840344261) (lf 8855355999663247949896) (lf 125907840344261) (lf 125907840344261)) (lf 128108474212521)) (node (node (lf 92918464454789) (lf 963877533244899358) (lf 92918464454789) (lf 92918464454789)) (node (lf 8560118005452542083208) (lf 98966515908636) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 100344827939107644646129676) (lf 90169349013516) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 16577896691)) (node (node (lf 96216999387275) (lf 15033172035) (lf 96216999387275) (lf 96216999387275)) (node (lf 64325255864357) (lf 7896107270340352737310) (lf 64325255864357) (lf 64325255864357)) (node (lf 9076770979996205891734) (lf 129754720993336) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3457297)) (node (node (lf 10268893319) (lf 8855247882485865283600) (lf 10268893319) (lf 10268893319)) (node (lf 864792845361676440) (lf 7896107278036934131756) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 1892581) (lf 9076843027138708570180) (lf 1892581) (lf 1892581)) (lf 3359063))) (node (node (node (lf 2483200005) (lf 10201096216) (lf 2483200005) (lf 2483200005)) (node (lf 125906229469349) (lf 112160387203096) (lf 125906229469349) (lf 125906229469349)) (node (lf 15503909063) (lf 81372987424776) (lf 15503909063) (lf 15503909063)) (lf 62129722466349)) (node (node (lf 2885804043) (lf 900827139401121836) (lf 2885804043) (lf 2885804043)) (node (lf 11068316684945203691532) (lf 7896125283639350624284) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 16040648847) (lf 1212436) (lf 16040648847) (lf 16040648847)) (lf 16577781975)) (node (node (lf 1187857) (lf 7526956208386795044880) (lf 1187857) (lf 1187857)) (node (lf 134702859460773) (lf 7895981175048344272936) (lf 134702859460773) (lf 134702859460773)) (node (lf 123159866687688) (lf 6789149506826970382372) (lf 123159866687688) (lf 123159866687688)) (lf 3359007)) (node (node (lf 48932092846103) (lf 5829873772398985314328) (lf 48932092846103) (lf 48932092846103)) (node (lf 4362575901) (lf 8855247898978539700270) (lf 4362575901) (lf 4362575901)) (lf 7047258181) (lf 3309923))) (node (node (node (lf 4764803079) (lf 864780749122306076) (lf 4764803079) (lf 4764803079)) (node (lf 15503532199) (lf 86871887822876) (lf 15503532199) (lf 15503532199)) (node (lf 4899512329) (lf 90169080578056) (lf 4899512329) (lf 4899512329)) (lf 132507057627309)) (node (node (lf 42334217805837) (lf 12080930868) (lf 42334217805837) (lf 42334217805837)) (node (lf 1433647) (lf 8264898036627138740254) (lf 1433647) (lf 1433647)) (node (lf 7583899665) (lf 129752439291926) (lf 7583899665) (lf 7583899665)) (lf 2007277)) (node (node (lf 14161191059) (lf 6641539514444890226704) (lf 14161191059) (lf 14161191059)) (node (lf 12013854871) (lf 8265042157312772997160) (lf 12013854871) (lf 12013854871)) (node (lf 6510321693) (lf 127555697705016) (lf 6510321693) (lf 6510321693)) (lf 3391789)) (node (node (lf 119309428007049) (lf 7084261376612771282968) (lf 119309428007049) (lf 119309428007049)) (node (lf 4362592287) (lf 8855401021365870575662) (lf 4362592287) (lf 4362592287)) (lf 9003074085041038983332) (lf 3416479))) (node (node (node (lf 7305658333200028598407) (lf 756694358199435294) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 57728185999369) (lf 7527046286976412385308) (lf 57728185999369) (lf 57728185999369)) (node (lf 1044953874296258756) (lf 7969876220142187741192) (lf 1044953874296258756) (lf 1044953874296258756)) (lf 16175194287)) (node (node (lf 112711552966797) (lf 13423370312) (lf 112711552966797) (lf 112711552966797)) (node (lf 1071961176664227982) (lf 8855220868584682405918) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 103366625961301253300994070) (lf 127554489745446) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (lf 3219847)) (node (node (lf 702645114753925252) (lf 7527046280379342618640) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 31339638497305) (lf 8264925065921484406828) (lf 31339638497305) (lf 31339638497305)) (node (lf 1843423) (lf 8560172056890246201400) (lf 1843423) (lf 1843423)) (lf 3440961)) (node (node (lf 120958896808084) (lf 6641602569237720039448) (lf 120958896808084) (lf 120958896808084)) (node (lf 175926223028280) (lf 8265105214304626065460) (lf 175926223028280) (lf 175926223028280)) (lf 16040911047) (lf 878297594512916496)))) (node (node (node (node (lf 1335431) (lf 878296495538143256) (lf 1335431) (lf 1335431)) (node (lf 29140078370853) (lf 8855247886883911794712) (lf 29140078370853) (lf 29140078370853)) (node (lf 918844288368394372) (lf 117661435084876) (lf 918844288368394372) (lf 918844288368394372)) (lf 1049465172316979368)) (node (node (lf 110512261111941) (lf 774711505823563816) (lf 110512261111941) (lf 110512261111941)) (node (lf 3154485291) (lf 7379562406379015110684) (lf 3154485291) (lf 3154485291)) (node (lf 121509793800333) (lf 107761535320076) (lf 121509793800333) (lf 121509793800333)) (lf 16577880243)) (node (node (lf 9731956871) (lf 16107724912) (lf 9731956871) (lf 9731956871)) (node (lf 93091568025198314593337380) (lf 8265060166213724373022) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 6510288983) (lf 127556503011396) (lf 6510288983) (lf 6510288983)) (lf 3211543)) (node (node (lf 118208171532435) (lf 8265006115321614434320) (lf 118208171532435) (lf 118208171532435)) (node (lf 417835) (lf 8265060173910305767468) (lf 417835) (lf 417835)) (node (lf 1876131) (lf 9003056061838852423768) (lf 1876131) (lf 1876131)) (lf 3391835))) (node (node (node (lf 10000343173) (lf 1008895936929988632) (lf 10000343173) (lf 10000343173)) (node (lf 6641602578041397330052) (lf 117657945423896) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1646665) (lf 82472499068936) (lf 1646665) (lf 1646665)) (lf 13429734148748914294828)) (node (node (lf 11476787339) (lf 1008900880973791267) (lf 11476787339) (lf 11476787339)) (node (lf 11068532865973856010252) (lf 123155772080156) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 130855441318030) (lf 129752305074196) (lf 130855441318030) (lf 130855441318030)) (lf 7986913337)) (node (node (lf 1224988445433233416) (lf 8855121781696298680336) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 9002857885867424759956) (lf 95668786282536) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 778333) (lf 118758262374436) (lf 778333) (lf 778333)) (lf 3490079)) (node (node (lf 48932092846089) (lf 6641530511643681980440) (lf 48932092846089) (lf 48932092846089)) (node (lf 12953559221) (lf 7896071250339426730030) (lf 12953559221) (lf 12953559221)) (lf 7852564549) (lf 3244397))) (node (node (node (lf 4764917767) (lf 900827138327379996) (lf 4764917767) (lf 4764917767)) (node (lf 15503515783) (lf 6420223628153316507676) (lf 15503515783) (lf 15503515783)) (node (lf 5973286921) (lf 8560027915313891016712) (lf 5973286921) (lf 5973286921)) (lf 8855504637150434525356)) (node (node (lf 95118293049483) (lf 918841539252813888) (lf 95118293049483) (lf 95118293049483)) (node (lf 11142328850567594852390) (lf 7379472335485979164702) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 1513271052548505616) (lf 91270471270436) (lf 1513271052548505616) (lf 1513271052548505616)) (lf 1941693)) (node (node (lf 29139004465171) (lf 86871082516496) (lf 29139004465171) (lf 29139004465171)) (node (lf 16577454231) (lf 8855355982071061905448) (lf 16577454231) (lf 16577454231)) (node (lf 15101304989) (lf 108864805060676) (lf 15101304989) (lf 15101304989)) (lf 3457327)) (node (node (lf 7969822186296669536392) (lf 7895918115857467949080) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 516127) (lf 7896071253637961613364) (lf 516127) (lf 516127)) (lf 7047274535) (lf 3441023))) (node (node (node (lf 40134926016521) (lf 878297595452440606) (lf 40134926016521) (lf 40134926016521)) (node (lf 101716168335525) (lf 8855211860285916020764) (lf 101716168335525) (lf 101716168335525)) (node (lf 1044953874296242312) (lf 9076680864566774104072) (lf 1044953874296242312) (lf 1044953874296242312)) (lf 1974385)) (node (node (lf 7527046286980976582794) (lf 13690830915) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 7717953587) (lf 98966650126366) (lf 7717953587) (lf 7717953587)) (node (lf 119311441748119) (lf 1605700) (lf 119311441748119) (lf 119311441748119)) (lf 3449251)) (node (node (lf 810733705035423876) (lf 6641611572038928285712) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 4362543145) (lf 7527082324569524437036) (lf 4362543145) (lf 4362543145)) (node (lf 1826975) (lf 9076770962947600744504) (lf 1826975) (lf 1826975)) (lf 3547567)) (node (node (lf 1288081174635470870) (lf 94568200896536) (lf 1288081174635470870) (lf 1288081174635470870)) (node (lf 565315) (lf 109964048269376) (lf 565315) (lf 565315)) (lf 15503777959) (lf 918823943845543952)))) (node (node (node (node (lf 1597579) (lf 878297595049787416) (lf 1597579) (lf 1597579)) (node (lf 88255274414894044227608610) (lf 7896071238244798824472) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 1630279) (lf 8855401037858544992332) (lf 1630279) (lf 1630279)) (lf 7449960491)) (node (node (lf 110512261243017) (lf 900827139132686376) (lf 110512261243017) (lf 110512261243017)) (node (lf 11611234443) (lf 8265006121918684200988) (lf 11611234443) (lf 11611234443)) (node (lf 1062962225558880396) (lf 134149814779916) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 16443662517)) (node (node (lf 96217938911371) (lf 5756068777307456864272) (lf 96217938911371) (lf 96217938911371)) (node (lf 99517816152213) (lf 131951999451166) (lf 99517816152213) (lf 99517816152213)) (node (lf 6510288969) (lf 127556637229126) (lf 6510288969) (lf 6510288969)) (lf 3424537)) (node (node (lf 14429708439) (lf 8855337954478412857360) (lf 14429708439) (lf 14429708439)) (node (lf 1548459) (lf 131952938975276) (lf 1548459) (lf 1548459)) (node (lf 1892515) (lf 9076897090125446414440) (lf 1892515) (lf 1892515)) (lf 3375457))) (node (node (node (lf 11074117765) (lf 734173611149213724) (lf 11074117765) (lf 11074117765)) (node (lf 8412526040113556504708) (lf 8855401009271242670104) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 40136939708425) (lf 1114120) (lf 40136939708425) (lf 40136939708425)) (lf 15906726093)) (node (node (lf 24740957888523) (lf 918829992434565166) (lf 24740957888523) (lf 24740957888523)) (node (lf 130304812884133) (lf 6346436652957855711262) (lf 130304812884133) (lf 130304812884133)) (node (lf 6510190665) (lf 127553281785876) (lf 6510190665) (lf 6510190665)) (lf 7852597337)) (node (node (lf 79724123619464) (lf 6641530507245635469328) (lf 79724123619464) (lf 79724123619464)) (node (lf 12416606375) (lf 98967321215016) (lf 12416606375) (lf 12416606375)) (node (lf 1810643) (lf 8560262117887677497380) (lf 1810643) (lf 1810643)) (lf 3227941)) (node (node (lf 84122774184073) (lf 85772107743256) (lf 84122774184073) (lf 84122774184073)) (node (lf 12685058221) (lf 8855337970971087274030) (lf 12685058221) (lf 12685058221)) (lf 16443580645) (lf 3482023))) (node (node (node (lf 11208302727) (lf 10469531676) (lf 11208302727) (lf 11208302727)) (node (lf 22542605918217) (lf 92369446043676) (lf 22542605918217) (lf 22542605918217)) (node (lf 110514274869385) (lf 8560036922513145774088) (lf 110514274869385) (lf 110514274869385)) (lf 7584210991)) (node (node (lf 95117487743109) (lf 963875884313002048) (lf 95117487743109) (lf 95117487743109)) (node (lf 131403384971407) (lf 8264916051025648255006) (lf 131403384971407) (lf 131403384971407)) (node (lf 16309182611) (lf 108862657576996) (lf 16309182611) (lf 16309182611)) (lf 210014640521278)) (node (node (lf 86321931657363) (lf 7379454313390888255504) (lf 86321931657363) (lf 86321931657363)) (node (lf 1107989974287270038) (lf 8265105207707556298792) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 1826911) (lf 130855037943876) (lf 1826911) (lf 1826911)) (lf 3359035)) (node (node (lf 1279055281468375052) (lf 6420223625954293252120) (lf 1279055281468375052) (lf 1279055281468375052)) (node (lf 1564847) (lf 8265042163909842763828) (lf 1564847) (lf 1564847)) (lf 7986798663) (lf 734170311808974864))) (node (node (node (lf 79791760605869320014209028) (lf 878307491057238046) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 128105521160359) (lf 7527055294175667142684) (lf 128105521160359) (lf 128105521160359)) (node (lf 13758980235) (lf 9002902895471056437256) (lf 13758980235) (lf 13758980235)) (lf 7584194665)) (node (node (lf 17043571204107) (lf 963882483530252364) (lf 17043571204107) (lf 17043571204107)) (node (lf 1466515) (lf 7379562407478526738462) (lf 1466515) (lf 1466515)) (node (lf 135804250415303) (lf 1933420) (lf 135804250415303) (lf 135804250415303)) (lf 3383707)) (node (node (lf 47830836387863) (lf 95667175669776) (lf 47830836387863) (lf 47830836387863)) (node (lf 12416622761) (lf 8855247897879028072492) (lf 12416622761) (lf 12416622761)) (node (lf 1585320401457348696) (lf 9076843020541638803512) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3260741)) (node (node (lf 122058542669974) (lf 7084333434206809341976) (lf 122058542669974) (lf 122058542669974)) (node (lf 1614019) (lf 8265060184905422045248) (lf 1614019) (lf 1614019)) (lf 7584161865) (lf 13087408144))))) (node (node (node (node (node (lf 1106053) (lf 878287699444989976) (lf 1106053) (lf 1106053)) (node (lf 352291) (lf 8264925054926368129048) (lf 352291) (lf 352291)) (node (lf 97926681079912863791333380) (lf 8855401031261475225664) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 128108608430249)) (node (node (lf 110511187370119) (lf 10940039198) (lf 110511187370119) (lf 110511187370119)) (node (lf 828755251310133384) (lf 7084360458003596869660) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 7315497029) (lf 78074720927756) (lf 7315497029) (lf 7315497029)) (lf 16175177961)) (node (node (lf 9961448974183116652550) (lf 14362001475) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 31339638579221) (lf 8855301933377975222302) (lf 31339638579221) (lf 31339638579221)) (node (lf 9076798002144061571270) (lf 108863999754296) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3211535)) (node (node (lf 87421443301511) (lf 7527082309176361648144) (lf 87421443301511) (lf 87421443301511)) (node (lf 106115288703129) (lf 8265006130714777223212) (lf 106115288703129) (lf 106115288703129)) (node (lf 876645) (lf 9076689904751377694788) (lf 876645) (lf 876645)) (lf 3178833))) (node (node (node (lf 4630585349) (lf 900827138058944536) (lf 4630585349) (lf 4630585349)) (node (lf 95119098552453) (lf 7896107267041817853976) (lf 95119098552453) (lf 95119098552453)) (node (lf 13490512007) (lf 8855446079352376918102) (lf 13490512007) (lf 13490512007)) (lf 15772246187)) (node (node (lf 7379454317793767399558) (lf 783720904101576748) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 1417261) (lf 8265042150715703230492) (lf 1417261) (lf 1417261)) (node (lf 13624729743) (lf 1163278) (lf 13624729743) (lf 13624729743)) (lf 974951)) (node (node (lf 11745222791) (lf 6641512492847125954576) (lf 11745222791) (lf 11745222791)) (node (lf 134702591025317) (lf 7084324435803647606824) (lf 134702591025317) (lf 134702591025317)) (node (lf 123709622509721) (lf 129757942218856) (lf 123709622509721) (lf 123709622509721)) (lf 3440925)) (node (node (lf 31337759301653) (lf 123154966773776) (lf 31337759301653) (lf 31337759301653)) (node (lf 1548349) (lf 98967723868206) (lf 1548349) (lf 1548349)) (lf 1990819) (lf 3539297))) (node (node (node (lf 7231862348606289805445) (lf 783715955829489692) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 96218610196615) (lf 7084261378811794538524) (lf 96218610196615) (lf 96218610196615)) (node (lf 57729259986953) (lf 127552476479496) (lf 57729259986953) (lf 57729259986953)) (lf 132507057823917)) (node (node (lf 24740957888517) (lf 1080959579020197934) (lf 24740957888517) (lf 24740957888517)) (node (lf 1062952877763674252) (lf 7527028273677414498334) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 7583932433) (lf 8707908119275567382548) (lf 7583932433) (lf 7583932433)) (lf 1693418338862694456)) (node (node (lf 1543675923) (lf 8264843985735028801552) (lf 1543675923) (lf 1543675923)) (node (lf 12416508055) (lf 7896071247040891846696) (lf 12416508055) (lf 12416508055)) (node (lf 122060556353738) (lf 8560262118987189125158) (lf 122060556353738) (lf 122060556353738)) (lf 3457321)) (node (node (lf 101715094446217) (lf 6346391613663047041048) (lf 101715094446217) (lf 101715094446217)) (node (lf 1548445) (lf 123156980039726) (lf 1548445) (lf 1548445)) (lf 16443547845) (lf 3539321))) (node (node (node (lf 11208417415) (lf 1008913529384468508) (lf 11208417415) (lf 11208417415)) (node (lf 31338833158153) (lf 6641602571436743295004) (lf 31338833158153) (lf 31338833158153)) (node (lf 119310502109321) (lf 7231952413996934955016) (lf 119310502109321) (lf 119310502109321)) (lf 132507192090799)) (node (node (lf 95118293049477) (lf 1080971125838446656) (lf 95118293049477) (lf 95118293049477)) (node (lf 1071961176664260774) (lf 7527055295275178770462) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 65426915254295) (lf 1359910) (lf 65426915254295) (lf 65426915254295)) (lf 1843393)) (node (node (lf 99516071190661) (lf 6641602564839673528336) (lf 99516071190661) (lf 99516071190661)) (node (lf 35737953542185) (lf 7527055302971760164908) (lf 35737953542185) (lf 35737953542185)) (node (lf 6376054815) (lf 130857453863016) (lf 6376054815) (lf 6376054815)) (lf 3350935)) (node (node (lf 103914386137229) (lf 8264898033328603856920) (lf 103914386137229) (lf 103914386137229)) (node (lf 1441187619047702584) (lf 117659824472116) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 15638257863) (lf 878288798419763216)))) (node (node (node (node (lf 1597573) (lf 756694357796782104) (lf 1597573) (lf 1597573)) (node (lf 1400995) (lf 98966247473176) (lf 1400995) (lf 1400995)) (node (lf 112713432342661) (lf 117661166649416) (lf 112713432342661) (lf 112713432342661)) (lf 132506789159081)) (node (node (lf 110510650499205) (lf 1080953531370700830) (lf 110510650499205) (lf 110510650499205)) (node (lf 1044936279962468488) (lf 7896017197248293535772) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 130305886871749) (lf 91268860657676) (lf 130305886871749) (lf 130305886871749)) (lf 16443662547)) (node (node (lf 9731956875) (lf 15033983072) (lf 9731956875) (lf 9731956875)) (node (lf 64325255864341) (lf 8855337962174994251806) (lf 64325255864341) (lf 64325255864341)) (node (lf 9076798002144061472918) (lf 134152767569976) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3178773)) (node (node (lf 118207768879239) (lf 7379562399781945344016) (lf 118207768879239) (lf 118207768879239)) (node (lf 516157) (lf 8265042159511796252716) (lf 516157) (lf 516157)) (node (lf 1925349) (lf 8560262136579375169606) (lf 1925349) (lf 1925349)) (lf 3424599))) (node (node (node (lf 4630683653) (lf 13087473688) (lf 4630683653) (lf 4630683653)) (node (lf 99517413499013) (lf 7896125281440327368728) (lf 99517413499013) (lf 99517413499013)) (node (lf 14430036103) (lf 81372987424776) (lf 14430036103) (lf 14430036103)) (lf 59930162339885)) (node (node (lf 9597722763) (lf 11543273516) (lf 9597722763) (lf 9597722763)) (node (lf 11068532865973856059428) (lf 8265060165114212745244) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 16040845455) (lf 101165002326036) (lf 16040845455) (lf 16040845455)) (lf 135805928259798)) (node (node (lf 1140973581) (lf 83572547584016) (lf 1140973581) (lf 1140973581)) (node (lf 134702322458773) (lf 8264916056523206393896) (lf 134702322458773) (lf 134702322458773)) (node (lf 123159866687640) (lf 7969741127546529169444) (lf 123159866687640) (lf 123159866687640)) (lf 3408159)) (node (node (lf 31337759285257) (lf 6198808653873847435288) (lf 31337759285257) (lf 31337759285257)) (node (lf 4094074925) (lf 7379562416274619760686) (lf 4094074925) (lf 4094074925)) (lf 7047258149) (lf 3211625))) (node (node (node (lf 1543626759) (lf 878307490923020316) (lf 1543626759) (lf 1543626759)) (node (lf 127004935774343) (lf 7895918118056491204636) (lf 127004935774343) (lf 127004935774343)) (node (lf 48933166948361) (lf 6789140484234552836104) (lf 48933166948361) (lf 48933166948361)) (lf 15906676941)) (node (node (lf 86321394720907) (lf 1008905279020367907) (lf 86321394720907) (lf 86321394720907)) (node (lf 61026049810447) (lf 8855193846986918133790) (lf 61026049810447) (lf 61026049810447)) (node (lf 7584096273) (lf 118757322850326) (lf 7584096273) (lf 7584096273)) (lf 2007261)) (node (node (lf 14161207443) (lf 7084261372214724771856) (lf 14161207443) (lf 14161207443)) (node (lf 16577355943) (lf 112161460944936) (lf 16577355943) (lf 16577355943)) (node (lf 6241755165) (lf 129754720993336) (lf 6241755165) (lf 6241755165)) (lf 3440941)) (node (node (lf 828746454143238280) (lf 7379409281792660979736) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 532543) (lf 7379562419573154644020) (lf 532543) (lf 532543)) (lf 1892455) (lf 3359103))) (node (node (node (lf 1122313) (lf 774708756708950046) (lf 1122313) (lf 1122313)) (node (lf 10920724715757726105608) (lf 94568469331996) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 972888033719779464) (lf 8560172030501967134728) (lf 972888033719779464) (lf 972888033719779464)) (lf 16040943791)) (node (node (lf 6346382602072256233604) (lf 963880284506996808) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 8781505959233624260750) (lf 7084360459103108497438) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 103367511432038939215151126) (lf 134151559610406) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3227907)) (node (node (lf 810733705035423890) (lf 94567664025616) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 3825639465) (lf 8855220876281263800364) (lf 3825639465) (lf 3825639465)) (node (lf 15101321375) (lf 8560181064089500958776) (lf 15101321375) (lf 15101321375)) (lf 3473729)) (node (node (lf 120958896808076) (lf 7084324427007554584600) (lf 120958896808076) (lf 120958896808076)) (node (lf 175926223011896) (lf 8855401024664405458996) (lf 175926223011896) (lf 175926223011896)) (lf 16040911015) (lf 864780748316999696)))) (node (node (node (node (lf 1597575) (lf 783709901133471768) (lf 1597575) (lf 1597575)) (node (lf 55528357437477) (lf 7379562404179991855128) (lf 55528357437477) (lf 55528357437477)) (node (lf 8412634141899923931268) (lf 123158993305676) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 1080992019110232232)) (node (node (lf 92919001391241) (lf 783718705078321192) (lf 92919001391241) (lf 92919001391241)) (node (lf 3020251147) (lf 7527136358968959959068) (lf 3020251147) (lf 3020251147)) (node (lf 130305886822541) (lf 108861046964236) (lf 130305886822541) (lf 130305886822541)) (lf 16309182643)) (node (node (lf 96217938927759) (lf 1080981565829988387) (lf 96217938927759) (lf 96217938927759)) (node (lf 93091568025198314593337364) (lf 8855355976573503766558) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 53332287348761) (lf 129755526299716) (lf 53332287348761) (lf 53332287348761)) (lf 3277079)) (node (node (lf 14429642899) (lf 7527172381168909221904) (lf 14429642899) (lf 14429642899)) (node (lf 1414164371881738282) (lf 8855355984270085161004) (lf 1414164371881738282) (lf 1414164371881738282)) (node (lf 1925351) (lf 9076843038133824847960) (lf 1925351) (lf 1925351)) (lf 3490139))) (node (node (node (lf 11074084997) (lf 1080947480969109528) (lf 11074084997) (lf 11074084997)) (node (lf 8412526040113757855906) (lf 123155503644696) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 4899528773) (lf 7305586267904576503816) (lf 4899528773) (lf 4899528773)) (lf 16175177963)) (node (node (lf 13624270987) (lf 1080971124496269356) (lf 13624270987) (lf 13624270987)) (node (lf 95119232770189) (lf 131951865233436) (lf 95119232770189) (lf 95119232770189)) (node (lf 130856783528078) (lf 101165002326036) (lf 130856783528078) (lf 130856783528078)) (lf 7986815065)) (node (node (lf 79724190736521) (lf 5829873768000938803216) (lf 79724190736521) (lf 79724190736521)) (node (lf 9002839869819446395028) (lf 8264925063722461151272) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 761939) (lf 127554355527716) (lf 761939) (lf 761939)) (lf 3522847)) (node (node (lf 10330573028832560988180) (lf 7084252369413516525592) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 12953559213) (lf 8265006131814288850990) (lf 12953559213) (lf 12953559213)) (lf 7852564517) (lf 3285391))) (node (node (node (lf 4765048839) (lf 918823944650850332) (lf 4765048839) (lf 4765048839)) (node (lf 8486285992611741450374) (lf 7084306414808068325404) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 7047028745) (lf 91268592222216) (lf 7047028745) (lf 7047028745)) (lf 1957999)) (node (node (lf 112710479093899) (lf 12886237248) (lf 112710479093899) (lf 112710479093899)) (node (lf 11142328850567594852366) (lf 7527046288075924013086) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 1513271053890682896) (lf 1343524) (lf 1513271053890682896) (lf 1513271053890682896)) (lf 134156258083004)) (node (node (lf 29139004497941) (lf 8264852992934283558928) (lf 29139004497941) (lf 29139004497941)) (node (lf 16577257623) (lf 117659019165736) (lf 16577257623) (lf 16577257623)) (node (lf 1810637) (lf 118760409858116) (lf 1810637) (lf 1810637)) (lf 3375413)) (node (node (lf 972878684850667656) (lf 8264852997332330070040) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 1581247) (lf 8265006135112823734324) (lf 1581247) (lf 1581247)) (lf 7986864231) (lf 3473791))) (node (node (node (lf 79791760605864921497911300) (lf 810737553727979550) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 92919941079177) (lf 6641611578635998052380) (lf 92919941079177) (lf 92919941079177)) (node (lf 1663051) (lf 7969885227341442498568) (lf 1663051) (lf 1663051)) (lf 62129856946281)) (node (node (lf 7527046286980775231620) (lf 13691805772) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1482931) (lf 7896017198347805163550) (lf 1482931) (lf 1482931)) (node (lf 122610110881991) (lf 1622086) (lf 122610110881991) (lf 122610110881991)) (lf 3482023)) (node (node (lf 1237015) (lf 7084333429808762830864) (lf 1237015) (lf 1237015)) (node (lf 4362543129) (lf 98967589650476) (lf 4362543129) (lf 4362543129)) (node (lf 1843297) (lf 8707908139066776682552) (lf 1843297) (lf 1843297)) (lf 3178821)) (node (node (lf 1288081174635470862) (lf 7895981166252251250712) (lf 1288081174635470862) (lf 1288081174635470862)) (node (lf 581699) (lf 8265042170506912530496) (lf 581699) (lf 581699)) (lf 9076870068535266164902) (lf 918841536031588368)))) (node (node (node (node (lf 1335443) (lf 810737553325326360) (lf 1335443) (lf 1335443)) (node (lf 88255274378863047984037892) (lf 8265006119719660945432) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12027736542807803314182) (lf 8855446073854818779212) (lf 12027736542807803314182) (lf 12027736542807803314182)) (lf 16040960235)) (node (node (lf 6198790635083801870468) (lf 918826693899681832) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 15772000427) (lf 8855301932278463594524) (lf 15772000427) (lf 15772000427)) (node (lf 1062970472097464460) (lf 90169349013516) (lf 1062970472097464460) (lf 1062970472097464460)) (lf 16443547829)) (node (node (lf 10671480971) (lf 5829855753602429288464) (lf 10671480971) (lf 10671480971)) (node (lf 134702322573477) (lf 8265105202209998159902) (lf 134702322573477) (lf 134702322573477)) (node (lf 53332287234073) (lf 129755660517446) (lf 53332287234073) (lf 53332287234073)) (lf 3490073)) (node (node (lf 14429642887) (lf 112159850332176) (lf 14429642887) (lf 14429642887)) (node (lf 1564851) (lf 8265105209906579554348) (lf 1564851) (lf 1564851)) (lf 1990891) (lf 3408225))) (node (node (node (lf 13221601413) (lf 878288799225069596) (lf 13221601413) (lf 13221601413)) (node (lf 1368103) (lf 8855446045267516456984) (lf 1368103) (lf 1368103)) (node (lf 5973286983) (lf 101164197019656) (lf 5973286983) (lf 5973286983)) (lf 15906726061)) (node (node (lf 42333143932939) (lf 918841538044854318) (lf 42333143932939) (lf 42333143932939)) (node (lf 130303739076749) (lf 6420223629252828135454) (lf 130303739076749) (lf 130303739076749)) (node (lf 7583932489) (lf 129752305074196) (lf 7583932489) (lf 7583932489)) (lf 7852597305)) (node (node (lf 9731948684) (lf 7084252365015470014480) (lf 9731948684) (lf 9731948684)) (node (lf 16577405107) (lf 7896017203845363302440) (lf 16577405107) (lf 16577405107)) (node (lf 1810635) (lf 101166210285606) (lf 1810635) (lf 1810635)) (lf 3162407)) (node (node (lf 119307280507029) (lf 7895909108658213191704) (lf 119307280507029) (lf 119307280507029)) (node (lf 12685058205) (lf 112161863598126) (lf 12685058205) (lf 12685058205)) (lf 15638241477) (lf 3252619))) (node (node (node (lf 13355786375) (lf 13087506460) (lf 13355786375) (lf 13355786375)) (node (lf 57727112241189) (lf 7895963154052764991516) (lf 57727112241189) (lf 57727112241189)) (node (lf 128107668906183) (lf 101164197019656) (lf 128107668906183) (lf 128107668906183)) (lf 7449960495)) (node (node (lf 112709673787525) (lf 963877535526600768) (lf 112709673787525) (lf 112709673787525)) (node (lf 131404458746023) (lf 8855211861385427648542) (lf 131404458746023) (lf 131404458746023)) (node (lf 1089988771729391762) (lf 118758262374436) (lf 1089988771729391762) (lf 1089988771729391762)) (lf 210014103650366)) (node (node (lf 99516071190675) (lf 7527028265980833103888) (lf 99516071190675) (lf 99516071190675)) (node (lf 1107986675349635222) (lf 8855401018067335692328) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 6510338135) (lf 127556637229126) (lf 6510338135) (lf 6510338135)) (lf 3391803)) (node (node (lf 1279072873654419468) (lf 6641584554839210524696) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 1564831) (lf 112162266251316) (lf 1564831) (lf 1564831)) (lf 7986798631) (lf 878285499884830736))) (node (node (node (lf 84122371432583) (lf 900827138461597726) (lf 84122371432583) (lf 84122371432583)) (node (lf 128104447402121) (lf 95667980976156) (lf 128104447402121) (lf 128104447402121)) (node (lf 1925323) (lf 9076689871766028861448) (lf 1925323) (lf 1925323)) (lf 1657386792662171752)) (node (node (lf 17043571204103) (lf 1008918477656555596) (lf 17043571204103) (lf 17043571204103)) (node (lf 1990835) (lf 7527136360068471586846) (lf 1990835) (lf 1990835)) (node (lf 119311441649815) (lf 1949806) (lf 119311441649815) (lf 119311441649815)) (lf 3211529)) (node (node (lf 10256777027746147745798) (lf 8264925050528321617936) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 12416622745) (lf 7379562415175108132908) (lf 12416622745) (lf 12416622745)) (node (lf 15101321433) (lf 8781713129760258621496) (lf 15101321433) (lf 15101321433)) (lf 3162439)) (node (node (lf 122058542669966) (lf 7379481339386699038744) (lf 122058542669966) (lf 122058542669966)) (node (lf 1630403) (lf 117660629778496) (lf 1630403) (lf 1630403)) (lf 7584161833) (lf 963877532305375248))))))
set_option maxRecDepth 524288 in
private def p32199 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x13f41b04edb8a7614fc2594eaf8b863aba6e9c3dd1ba5393e1068e4f05b60b7c76b4ed988fa127a76bc33d07493b5623c849e9da715c47414ed18bd61aba767c61f1b3d3b361ef81f89d9715142884ec98ae2142a763c5751d8b11e42584e818ab23a02761cddf07c93b067198547029e137a755ce430d5d3a4e10282d1048110261fa84088487081412147d187820e923a1c2051d560b443a147b18242008a381c7030f6218023e5c147035205fa3a2c1c70e891f260348e928f7312ac2a340038006041a3d9c7cb0f6512e623c8546896b12d42a184b88e0b1f24382476783921d1601a80a48cc7198c3a287670f711e0e2df878288330ff401f84188ebb1f443ae83969d7f068c2984ebd81da05b22c2c68d0d5d0c3e187815a883f161420f4ebb87820cc275cc5bd0d0a38fa75bc3fd08313ad62f286129d6715142a185068eef00bc0a3840902fe1ddc389c7c90e253abe1fe803f1d5d3ac623c84b69d27179c1ff845f1d253abe24b84169d5b125424885469c4f0ffc2f2845f1c4d3aae2ec841e9d53154c71a43538322075a1a7c34f06a60e923d4c7cb0f52162a03ec5e708b616fc30a407b803203da000c07b000201f2753c0bb02851e0e1fe87828a0b14142a34ea582360502751c7250e5d3a8615183a49c9712b40a047799c961de274fc1e702e51e0e021846508311d0e3c1874304813a766ff87808e871e6c3a14e9b8a861262721c59f0ce513ee27d84f589ea151a287c3ff08ba390a286c50d0a82143a74cc68d0b8e16a26e4c533084614ba2eec3fd1b9113a62ee84e908413a5e02d80a486c317c402f843286bf0d7c1cf83609d2b16f430a47418e821c263df87089d2713fc21947b7800e068238bc7b70e2d0cee142846b014d0cde19d839b066d3a462b083d51d1f1b74746cdb503e93a2e2b884230a0d33867458e8d19c2099c6854e8d84d609b466c4e8b988e30fc1348c389d13082c01e82349d0f0f342b18e2a9d0b0de41ba8a0a9d0711e42594e818032035c6e747518f7a1d4205bc4b9096202dc0954e7f8b9608f273ec61f0ce539ee05780ee9cf3047c0114e7787ba0d6273ac149034139ce2c68e718b1e19ca6dfcdbf05ad39be0628aae8f631d9c3d84e6d864205aa735c14902e139a6057812a9ccf15c42a34e65815e03ca6edcddb0a8d398e2a88e349cc314ec29f84b09cbf0ff42a8841a9cbb15d40fe47658fb60e5c3ba87649cb70ff42e3841a9cb30b0c165829d01e138161f08e049b3715bc2c14d61815e03c26a9cd531ac13606107829d004535d61ec83f28d8704540a046bf802a16a22f0c5e1083f0fdc20f441387fa104a35ec6c30d7e1af46ba46c39b021b0c6cd421f804a087a6b8c2f707491ace35a86b31ae1395e021816c9cab08342f785a89ca7053c27a84de9ca315b42594e4f84f617bc02e82569c9b0164718421f8406110c12e804b043e1cee03b873b1c971f2c37f4e498efe1e1a723c29b05c939161fe84671c8700e420c4e418b521a4c2a34e3f8bc6184a71ec3cb07cd1f0e1d683e88deb1bd43e1440787ea101a3bfc7c90efd38ee66b8cfb04be339a71cc203043d38de1fa85ad0896101a71ac56d0b0538ce34785469c630a6c05a812a9c5f05240b640f9831615cc10040f581ea002407c4dcb87be372a715ce2b0af938b635486d89c570fac0bac7a30f4a1dc20b7c4ef0f1e1cc2054c16f001605d2053c0a9000e029a376c04308291bae00286ed0dd535a636f8d638f9e1e7238ec7c50e3935866b08d4d0d7635a26a9cd531a961ae46b14d538d861adc6a94e298b7e104a713c4fd0865389605a82d90255388e2de86129c430bfc1d24e1f85ee0d6a70ec0190341386e2e184930835386614d82c09c2f14042a34e158b96011420b4e138f961cea708c14b0749382e2a88e068e5b382c3964e0f8cae0baa706c5551b4d382e3e8879c9c130a6c1754e0788f2126a702c575025207fa701c77d0e231edc38847b58f7e1ed2700c551093537fe3e587789bfb1c943cf474d8f9a1d323c8c7a50f211e3e37a878e9bf715646fcc3b903dd37de2ab84a09b5315646d44df38ab637ca6fac7790f961eba6f9c3c703dd37c61e783d3175d34a62ff82151a6d349614d82e69a13179430846198c321af435f8d088c33342c3608d208c2f185c2c686189a1f343c69286c31a511eee0388c3c8def1bdc3dd4def876e0fca1c5c38b07e537b61c38db09bd70d8c1d182ee9bd303a40f74de7841e08441d24de585360b1a6f1c47d0a8d37861e286530dad377e3b587258f9a1c926eec225077a0b026edc14f03f9376618b8dd78ed61d663e687589bab100420185469ba70bdc6e8c29b077a0e923c6c3bf02ca07b237ec6fd0f1a13ba6e7c1ef03d60efc0b84dcd870a075a6e5c18903f937262e384188e7f1f2439f4dc79b560fb26e2c101194d370e3b483e68ee71f6c1f386fb8df61dca6dfcdbf0dbd370616b8dbf8fae1d563de87548ea71f443a94dbd8292008a6ddc22b051936e63b48db78fa21cb26dac7d90e6b1e9439a47cf8fa21f3a6d9c0bb058d36c61da83f29b5f0ef41614dad87d636ae3e787d10ed136a60768da7878607ba6d2c3cb0e570eb41f580c10ee2078c37cc6f90e550fbe2cf858f078e156c0f686d702ca1a821f6c3ef071e0fb26d1c54d075a07826d0c563079a07d26cfc47f0961) (ReplayFast.packedGroup 6 0x192424c50259c66137a811c24520433b94173501f8a4e400280ec18f03ad406e2e0823ca03315543c6501781c637ca80ac3c703d9404e6d586dca023038c0f5500f89b605421c5c3d9071540362178e82a0171974804c3d50ad21b7a803c15f02ce008a802c4810171400e0b281e89c87166472150018aaa38d27ffc69309bd3ff63638f8d0db9383e07d8e0e846f171411b4315872a0c527fdc65d0db53fe62f586729fef08dc7fac5c90b8a1b5a7f9c0e31bf53fc614a82b29fdf11e424c4fed822605027f5c66d023612da218c43109693f262408fc89fd3094473b463b8c8e18ec2d44fe78116050a7f2c3cf1f6b15947da4fe38d523f861e786dc9e3f0f5c78f4fdf82360b927eec35906b606443a14fdb8a66142a277c79109dd3f661c083f29faf089417c83309f630f0c07081e902ba058c03f80971b023ec27eac5510b053f2e06e8fca9fa70d9c1f34fd1844a0cc27e7c5e90c213f3632e86de9f9703440114fc9821e02e27e3c225050d3f1617b83349f87150c24f4fc18b863ada7dfc6a302ee0d7a7dec24b06b13eee2aa8e0d03da00ec06a815d00453ee62aa81ec9f670f0c7d94fb784ba350a7dac6a90db93ece2aa8f849f6303840f482c70582058c7d7c5c504753eb61128fa91f571b341614fa9844a0cca7d3c0e11be53e9621685a89f4714f471a4fa18a4e38d27cfc527085e063c2864f9d8ade372a7cdc3d307aa2b927c4c3e11f113e661ea86dd1b6a07da7cbce330d413e560ab81e09f270ce47c8c3a305853e3e3638f8d8dea1f527c5c5551df53e2608b8e2c9f0f045c17547918f221f627c2c0e103dd36c61eb837b1b613e0e02082349f0305dc351835c9eff09141724f7d8aaa07ba7bdc70d0e653de60de8e749eef00dc11c4ef188c63bc26dec0611b793dd635082f70fa105ce1e181728487012c1214f73807a050a3e2c0630f893dc601e82389edf15cc0ff4e9f80763a7a7b6c5cb008a3ce27b5cdd304ad3da602085c9065e08ea7b3c03f08293d962e5804508353d8e1eb8dec8e07174c22380250b5e1c0a7b0c2a50749189631282a49ebf167c2c786a08e071c0c03b4f5d8b96011475b44f789ee13c42a34f3b808617723dcc45b1d6d09e613c8f3a8f17129c3dc47018f161c027adc5bd0c213d662dc84069eaf11ec3144f5585ee0d727a9c14903f93d4601f8eee9e9f179c7a6c45f0c293d2e2fa82569e9301740524f478b9208ea796cf2d0f5d3d1617b83dd06b93d0e29d850a9e830ef46f24f3f830a054279ec1831b0114162e082388a0314042824ef98bc63be279dc5e90b823ce612b823b1ba608e279bc5cb04753cd62e582389e6700e420a41c180b6070404f4f318ae23ac2797c5710a0d3cb670982209e57017c23180a29e5300e423480a29e4f0594792c3bf1e4715640f644a38aee1ba224ec49d0a7e128a71bc64d0d110b2e0a482cb1ce91f1617087c49beb37d471b4f2187be0d7234ac4dd0d2a054278fc38307e53c7615d841f8c423c42015c02b0912107a3a4c7510e911dfe2be875f0f3d107e26a87890f0e37fc3bf841e9e370bdc1984f198be6095a78bc2a30b513c562a08545096d3c4e3128f1181620a92787c5210a2a28f2786c5e30b761a043094f0b8a2a2692724c77b09a917862f08e4909a53c263928da29e0f1a4c76849318a4214544984e37805638da782c68d1da13c0e2da84089e031c1c08346ef8dde041a77fc66d09693bf62df8e449df70ee40f64ef98d0a184277bc5e50b093a7610680230f9b0bf40a847098f9a34ca377c7090ddd090674e82409deb150c2c1477b8f161dea779c5c31da91d0601c805f0e813bc602f87a29ddf16fc75b4eed88fa02e26f5c3dd1bd53bae1d18362883f107c2034df59bea3baa513c5150a42289a102c2050bc13bae2d686009dd317b421947418866163475b42059c92135a084c2050e82042271bc4891c6d3b062e184169d5715042a284b29d3312040114e6d819e008a716c56f03fd37a62aa81ea9a1f1a1430b47cd9a6e098c69547c58bde095a3dfc56d1d051ef60d087ad87be1eae2ba81fe8f4b17d421947a38bce10ca3bbc1a90eed1e6e6ea8ec08e8717ac75545d98bb21d0a30cc6191a1d1e661fe8e9889d30fdc2744797829639b2359c6b10d651dd62b28e2c884315646f4421d84060872111c20304450886101822088170fd4205424187ee1082102c20504811cde3ba87368e431dd439047618f4a1d823cac7a50f451c7e3d2871e8de71e6c37947858f7a1e123a3c7bd0e8d1c363de870c8eb71f143ad475f8f9a1d7a378c7cd0de10a663df82988f171efc3c5458b8f5a162a3b1c7ab0b1514e63cc85388ec31e5c29c475f8f2a14e21cbc763072d1d263b083968de31d7c1cb42998e920a62002c6f100091bbe37780048de71bcc0024ee78aaa366a19dc1cd067539fe1058e7e9ca7100c72945e180ae1782376c3fd0dd937be1ec8dee9c370ff470d4e2987fa38a2712c0631c490a9610782a484af083412b423d841608f211dc20b047508de10582368473082c11c441587fa105220dc3fd083510ce1ff843289bf100c26f4235841608d220bc3fd082d38561fe8e149bc3155c6f04ee587460e841ad4ee38046166c12b4ee18302008a165c10b00450b16162839d05953b7e29f84b69dbb19b434441d382a6074a1b0c46107fe)) (q (ReplayFast.packedGroup 6 0x46261158330a30f18ac36682af04260cca8c2c7252225460e0a981dd01822e6a8c0c5ff19f545fe11f80fb05a545f62ab8ed4a2f7062485a83df074a0d742f9829f0d7e095a8bcc3c1044a192c8bbce59216645d60b38330a2e70f9486a83ad14e5444e1d69112a2e30eb4855516f81f63ac28b6c2a1074945ae21184b4a2d343647c081f4a2cb15d43369164a2cf0dd41f6516582523ac28b1c2111be9383e8048e0f212d3f0e29d8fc2a2c30f7c85a8189047e0b4c07d81f8a22b15a488a515f8cae1a22770c1871dc1457602c80a2a25703b4895515b877a0e94198822f1b0139e60928e789ba30f440fb47b1824e1ec2091c2f91ba10476091811ca2b308bc0b38336a09b05a482651578ea21ca28aac54321f5454e54190ab178145461178d60a29f0254146514d82c205a4011514b8d361b1a8a4cddf07d5451e0c490d2a28b36e41f55143879a0ddc84990c0a28336e40fb513f86ea0ddc4f3513d832a07f289dc61f05853af601d8ebca27317bc10691378b5244d614f83a4a2670e8c1ce8332823b0474011513182be008a897c2fb0d3144b61998335008208e238fc71f0ee118a623f86289beb0be401145d18ba237d2895c55903e1448e1d291230a8d44a684d8338a24f058401151258a8a12c2891c47b08fa0a9278bcde71e2e0e92282c03d0a09448601e8e7aa23f07bc0f6803b1cc933c66ef83ec99df33b467886b119dd4476648911b825e329a88cc1331921445e17d83a4a22b04040fb5113956a42ac60b5111874a379c14f85a8a11f10048475109877a4422887c03f0835443605a82a4a21708bc162510985860c6e18d83a4a20f0a7c7ab5105879a07da881c3c301da3792880c6fb07d543fe1ef83a4a1fb08948598330a1f70a7c314422d845a0a4287cc37307d943de17b8fa8a1eb0e8c16450f385ae1d4c3b450f18cca19a42d44f2185ee3c82877c3bf03d943b61128290a1d715c425b50e9877a08c484ac29b0585199e333866b0b5141462ac90509f63433c7d8402b886e00aa120c43b048117562ea90949beb112c6fa4e8180123a02827c5c7209d3f361e98fcc9de711e477942218b6e0882816c0852059439e08990389f2b0ec47ca4fa9877a3ea2381c26b0e05289e28e8a268533081c14c50e5876641e286cc56921b1428e2b68eb09f0b154476a4f5980623d627bcc5eb21453c0e0178f029ae7016c7bc44e987863e1202ac05509d11af635e86b10d721adc6b950d38aea434a2e9c5c50ba542a62e390a89e6b011479a47a580d61e9273fc0451cfd43861ea8db70f9e4382871c3db20b543862b490d903ea1a8c0bb850a849309246924315862a0ab283cc54f20f1437e2a783e91bbe41e286ec54d076214842be8dfd20e5436e0f7819b01e543661ea86dca1af091473b50138aca0f3c3549013218d43561d583e4a09f104c2ac904ea157153c85550d387c204a410050d18ac215f2779cef309353eee1e18fbaa19f038480150cd849219ac69250cb8f3a15f2864c55f0a9a15f2863c37707d943160ce8ecc82df05bc0fa50c387420e6416150c18ace05f40fa50bf81f607da85ec4790aae194c24f50bb8aea42e608c81fea16f15f46b186dc9eff0f747bf44ef8a6e14d41e786a909de1b7285ac18907be0d62859c3a3073608941614f91877a3e441994e9f9d3e12da858c0431f8142be2ac81eea15b3d7424e50ab8186078a74fce6900ca12c22e9c03d057e08f22d6c48f0926151a120c0270b5a090403c86ff1bfe1022120c5d3004e16b428d8241081101ee01d81e700f63a7a854c04308351ee62df87b884430c4411050a78142028c0e682888bb3015c2ec46bf802e1afa340c6810ce542962e1803f092e106a851c61f0d0619ca850c42700d9426e01e909aa11b16ec8464003800605fa84fc5c3082542760de809ea137171415f8238a13300ec077473b8b7200c439d8e38a12f15a40fb50958b56099430050939b720fa27a5c06b1e9542463a8876ea11f0ffc258508d8d0e184a845c997128203344b550898bd2184a7ccc5691f3109f62f4827d0c2541be020906e8e07013438150878c3e3952842c22f0581420e7248406a103101c3bc8076a0ff158c396507d8bd2095a83dc3cd07d13db62fa806b1ed941e606681e28c8b09141c2828e8c7318e432285a8a0ef188c2a35075841e083417250738a9a3e520cdcdf3007640520cac1950336008a838c5610a9a1d7a837c32f206141b615082eaa0d70ff42008498a0d3190c31b85a8a0cf1a7434f85a8a0cb0f7c2b9819d03f9418e2cc858d0d4141866f9855b078e07b401d841b1cb6190c36b505f87be06240fc505d8ae6062c0fd505b8ae6062c0fe505987be06640fc50578a9a411a82ac479209e1262829c54d208e37f42be505183e23cec24e504f8b8e3cec75b904d81d207c2825c5450a86142a396c1f7056b1cb42be42b1856a0e4415844bb8f9e36dc1ea900903ee195c07d84baa09315c476584ba9d231a8c0bb8e90a08f0ecc06081e2a08b0f6c37450438aaa14c471a5041848a0ba281fc115085e12d281ec24b06bd40ee05d80fb027d40e60408140a06f13dc25950158ab6405281ac3ab1fe140ce04b8142a063172411e502f8ab61e32816c38504960a1a176c571085e12ea174c2ed07420ba2815c15d02a1400e1df9002a053046c33682eaa04f) (ReplayFast.packedGroup 6 0x90c32591a901ce106c12182250c9619d412c82a7060633f466b8cf50b66087439e87b5090e161a127c32920290086121837d004243dc12140218d9a090c1be82430e7204b46d8824f0dd21a7c34e8225077a46ac8d48331058603ac75e820f053e0084009906718ae181472a8e368e73090c1be812d1b62090c3748225077a46ac8d4833100763962127c2431b6204b407c8389049e37848bc8bfd098e3022127c6cd0e7236c412786e882df159c0b7424f9b6203e447088e304860e2411283bd235646a419882c301d6057c1d0829f1b0244dc12790668e73090c0968389044a0ef48bb46319cd2001c6b042438486192c27ccdb10dd1090e27c83bd048616262ad901506521b5a121c4f906ca34dc1218de107da1dac39291131569090e6d884f919fa0ef41538303025a0ca434e869f064e32b466b802d0b66088c39c873d0e7e1ed412186750dd1090e67e8cd70b660b0c14f82c5054e161c31884830b12186c72c8cff001e00cc72a8c3d19ce09741214d379b623002695c1871d9931366268d371f6e318a626cc4d04ca09ac69544f99ba613e279ec18d1fd113e66d884f91e7a33cc07c913e863f0e8c18f82c289f336c467984f90c6744fc5a48379143d13e66d88cf307be0f241d083bd01f240bc5a48bb7160a2a7408091150e5e1ccc392870d0eaa13e45fe85570ca60b0c31986e889f342ac061839109f1315e14482870c0e0282626cc4d04be315a8f6c41b1eca00fc16051bf877a08bc8df51eb801e00840b651e98bde19ca747c56907aa0bdc1ad91df0a871a8c0bb8e8e8173150c06a80b8a3cf1aa47cc51e5884a12d28f1c63b0c5318a42d451e188f245ba746c3d50ad23a3480451bd87aa46f28efc2f706b147761de816901ce07a28edcce7187a335c6568cf904ba06c44f351d999ce329c1688cfea3af00cc04f51d1877a47428eac6050b5138c67188e69058d45be21185710961456e1d182c09e7b44dc1de83f3176e238c0968b4905ee0e9479e835d0be6095c0319059194e04045824f3d99e60bdc03382570bd233ec134826d19ae30f41178f3d22dd44de1de83f311c2238c8ad822505120bdc1ad8fa90bca1a342de9136a3a700cc050515b877a0fcc471812d169233cc673826105ee0d6461e805b22de060c8ad519d8ae246728e8c2310b7a0cca8e7c06304ad473602c80a3239700240954c3b89be151a61ccc3904ce098466a4c399876096c61c51c9a392098c1308c46a39333b41368c3aa38f0f4c7da431d863a0e928b7c3bd00b645bc04f51c585ee06248e290b4a34f15d40fe91a703fd47161ae85f304ae018c0fc516f845e45ba8e1c3d1236947060398bf6a37f00cc16046e18d461b828adc3bd074a456c0b38d80a37b0a6c1728d2501f6195c8d99096a37708c47c851b987b60fca8dbc05d1e3136d66da8fcca36b197488a91b39b6a40227dec1991f7946c61bb8cf2a1d315947e646478c8e43a28d7c17703f946b6351817706c5468607691978ab23b528c8ceab0a1146168098ab8a307419451d517b82a646b28b7c035066145861d1833881f340bc07c44f385a60644279515395ba44545b648678756468227cc13504c20b4a279c23f06bd03e61bf86e9025a03e427984f901ea45fc1e783eb0ed646145578a73018a324227cd17f07820f3c2ab86490dae1a7434f83eb0ed236dc3e784f910ce21948a3866714a23ed484b8ab9224703ec79844f987ba0bdc1e783eb0ed21f3c27c90d7048a06241ad8b1b1ed71a8c86c44f987820bdc1f5876b0e4a3daa279c0f922fe0f3c1f5876b0e4a13cc8a983cf22fe0fac3b48db7222a1dac392875305ee444c5398a51052a4582279c0f922fe0f3c1f587690ea61f3c6db83c10aae192436b869d22de0bdc8bd82f70aae1dac39287691b6e0f048c18bc70662445458d8189216a0f7c126827706ba075435784f309f2448a8b7c0f922de45fe1d683ab14e545be17b83cf07d61da43b58db70f9e1d4c392916f22f72a0c5398fb5222a0a5455c8a51216a45fc862516f87823dae32485570dae1a7c8c1833104723cd401e849c8f6739e40ff40f986fe03e231ac65722dd03e63748dd30c961ecc0b3815f02a60f041e780f9044a46a481682c3017636048c8886681f31ecc17b864b02a60f048cb80f90c6a062485a83df06ba08341d285f3053e3dac00b806320ce080429d86d681f30bdc1e783ed0ed21dac6db87cf0e4a03e41d68a831f6a445455c8a510ae6062c85a83df04020d7403186ad04ad03e617b83c122a644547da80f90d3a1a7c8bd8b152156294207cc2f707820ccc36b82310a9207845288ab9216a0f7c8bd80f900c6166412b51978f66192c0a983cf0aae33cc8cb83eb0ed61c941ba8ed514c246b605d81dca3230eb48a481dc8f67374c1e082f70662089419a869f0d3a45ec3748cf30c9618d42ab86328c6b0dd41e78a61166e2b345a983ad23224452319c4830cea0a9c23c849919fa3d7421a84d10f121ecc2c3c6350b0e18ca8d5c64b216543d61de90f5066146a611282c4a34f060473c51a58c9a0b12218c67100461ec421851a3898e306a8d0c331074a084c14982aca33f0a8c314519da24a142281ad0912069466e2949199884611ba8cbc3ad06ea29828cac3c11f59464e8a490aaa3233a8c855518f86ea33ca8c6c6cf1baa419a8c5c0c11921))) (q (q (ReplayFast.packedGroup 6 0x49f672186a0a48b03ec922454387ba09141ea856921ae150c1ad527b8aea379c2ac842108f2376c09a5279878a0e9293bc14f0a8d49d62e386a0a3ab182c8ea527382ae05ac656527180360054095526f8bf201bc14543138762055c1898f94a4db0f1432980f91bc149ae17f835aa4d309141ee91bc9dbf14ec76f5267848a0f7469251fd879e47f2932c4dd0d31498e26e8150a4c30c041d2525f9b6e1f3c707525d8752493292dc3ad07d5307e8e18c1e9fb30f5c7ec5259884611ca8c9c3ad2325495e1b48ec31f294956105820d0511494e01980f0a4a30bf41ae524f9e6e1da2926c3cf2439492e3b492498f9e3ed2177cdb70f9e425c80480fb05dd476e14491db051d491e1b58371143d49160bb86a30cae37aa177c65705dd490e315867ea4830f6491fc3bb07e548f61ec83bb1fb148ee29a8fcca473155c32484791f6d48de5eb8377142548d63e78fcca4670e640ff474981f64312183c30b060e1d241564395875e0e5283ccff122ae41e2918c157245f02a4656522d86120ab2915c2451bd540861ee8245070248ac39a87d921b240243518657204148ae1c083d50ad2425c0fa80fb02ee3dfc1d190d6a44319b48204e6f87ba39ba8f8d1f10e4d48761b583e88c4b0bf486b42dd85ba18921cac7230e521d743a88394a3b700dc81850bf847e0b521cac395060a0ab211dc5c50475426612882e4a0d70bf41d24f379b6e425a11dc037047539be6db87cf22d20e8c707c3d51c1d107e0228f3686271c9c3ad831281f30b1c161803d1e8d0086096802101f20f0417b83dd083e156c80a83a50542436c737837b06524262737c12d00420f0420f855b01f20f7417b83a50542436c80a81611d42379c0cd8e6f1b6241ac84cd1770dd141ae1ee82f7048a0d6c366906b243939be20f902f1b6239ba7acc03b0671107e20f84f89cdf18cc679477b807a00ec198441f804239bc01080f9083e0df47ac83dd05ee0f0409680f5242637048bb869d0d3e0ca4193877b20ca3c5c297825323b51dee20f83c1025a008407a91770d3e1a741be8f591b82484c07c86e506ca0f7417b8c01187a0fb46f38f1724421da43338253079a15a46db90bf05d1107e07c8021025a107c5ca812d004203e420f877b1921107e1ee82f70782107c84c4f598dca3d62914c4fb19f145b60988c3ca13345b484c522787560aba912c5751ba9488e1d582b2a443275c0388acca43f001c0b6521d85ee008c83385eb23f1486e1e0912d0dad48661e0800f20ce485e19a80410665426684c91eea42b004400380f2a427007400780ee883f107c1d25175845645d2908c56907aa07d284bc3d5212d483e301842508e1482e1df920aa41b47d401b83309d1f0f741228e8ea41705948f79002a41328dc2918c109aeb0ed46ba52078cda3ac2902d1170b51480e15080d71dd9480621191918ae246428ffc65701f60ba28fec7730dbd47ee150900485cf083c10682e6a3f309447f4806105d141363d8904ca3ef1bdc33f51f58662472411c51b18cde19c42d451898cae40228a9c1990326008a826c2e920da09440114ebd807600f419b441f87460a84077803b231103e601080f905ee0dec1e08ebd0ab640546f983290dae340420f83a5068a1ba468186870d6233ea75ec3c1004203e41bd86e9209a32443bd91770c920c9c67e8cd705563af2826c0f9025a00841be837f1b8230f45ac8071146d40d624090da9cdf32443bd8b958aae192476a48678aae381a3bdc86714e6030c5ca4625816a1892268c77b09a137068eb8033002203ba625d03509e5219e0608e6e854b15641df904c81f303e4433855b077e008480a8df30336058417b83df20ca379c1d2841f01621b5c152869d0b42165c01186af03320d723c8c79109d51ece26d85468e1b0efc0b49188826b15d46ea87b281f32f1c8a9829510ce312c6f980f9026a2c148d889d6826b0f4c05d8101052a04b488a8f990e6636dc351870d0eaa1da409a82d305ae08fc32b835f09e637043548c050ae2067c21180b689e70eac1f540f987a603e45828101222a3e6439986a30d521d542798c04a2a72f1c1e9802118962e1c8a980f91b6e27e43b490c6a3e70f5c1f947318e6247c638e81b6a24f0efc2ac8f2708423a0489390ee9f4b12dc25a847f1f4947be8e48f71066145a62b483d51b6e1f3c8b451c98662172419a51c18d46144239fc479096e199439f4fbd87be3ef287fc2f721fd46e68dc91148e7b11e439e51b98e6a0e5a896c3330b8a44b28bcc1011f313dee7bd813490cf219c6258a9d01f246c44e051778aae192436b51738fb21cd4860513f8f9e436289bd1570565444e0ce91dea1ef0f3c1f54fb79daa12646a1c03f1cf5219e1e08c4b004204b45e38ebd01823d647db8c0107960bdc87b9173192632a46a1876b1cf60f7c3a6803b10cd43de6008377146d3ede5e380fb02021eb458d4f5981f2300275ec021173537068e08a1e9a87324c6548d379cd2001c73d4ce98cba0f4c6e08fcc98bb121c7ac4c5987a6197416b4c4b876a46e46254c578aea372a3d5c0fb0f55312e5e386e51636470c61248e384d2350a3dacc59189609a462e473f896e19a42d486390e7b171c24c473987a636dc88a4243a39230fc67482651a15008601082431b620ef42ad86d70b0f192c3744243804236a427c869f0042) (ReplayFast.packedGroup 6 0x171c19b53058782155c91c91770c924152912d225247248942bb81690a664c12912c16926260a9423c8559244a19243445313877e447e2ad911ea61f16f42e08332a60b03d467c911925993ede2ab8fb6a5b7131494ec4cb181548963438eef093144461e085889e5b4b2c2b18d45879a07dc6db876907d933ae5138cf882d305a4307930b1a8917566dc84f28b5734846228d2319d6337c2d585d5004a3cb26a2c1690c1e444423886891c3608ac6a251118aee05a43078689094e12ac211911104b219d470d86491cca17428d0c54d0a962aaa888c22b05220a2c96d804307821b4c3668c3b06711f7628a8b1882d31f7498281690c961a241de864b1cc21b5c34e869f0c060c7c8d0930f222202bc7f780f0a2230ef41638f4107420a7c888922525394c3e1de83fd22220e84161820b23c546861de8e610dae0c7c34e869f0aee468420d846f21de1e34197852f058615c41d0930e863f0ef418f53118a9623da987d08f22211f7698281691cc24c3c73d87dd08e20f0470d86d71daa1a7c20d47dda60a4c3c0b486870c0618243728e7b2232398476a841b08de0f0436b869d0fba14a477b837f239f0bdc8fa81bf06ba0d7c1ee91ce8fbb15dc2978571211e367c2d487f50fba379c3f487e10fde0f2486fc3b321bd4c3e1df930502d239842bb81ef0f1a399423c916f261b14bc84149058a2a2412985c64b0d114c160b4930508e2010c02283c10d121b34984c2f706714c160b48e610d0e180c982919f26054c1e2be879d0f3e36dc392909725d94c1673080090aea367c981c00d001e4c061e092fda0ce1b5a85bc561216d05a697e92f702d2108c25584a707824c04344864b0c861b4c3668649047230ec896841b0672072c23a5301894e1a1c22f807d25f6358488c87b4a5fb4bdc21184ab094e0f0497e86890c961b4c3668c3b06fe44b297fc54d12894bf697b816708be0dfc0ec52fb8aae126297cc00d045e442414f90671a7930ee17c8c3aa5ef108c2bb8dc9210709ac67c4e1b8c86192420d45b1890e16c48414c3b85f630ea0b4d02f0aee37240b44d2f877e458c19a8333041645320b4c169077e34bc34484751c36170c20d849703dd34be21184ab094e1a1c69752f58ab21262697c3bf204a156c0b090ee82d315dc6e482a502d20efc97a868908ea34bc0f452f580160efc21184ab094e1a1c812d2f10ab6409436b52f387aa41fa978c55b0a8d4bbe105820d05191f763f783770fb94bb6976894a9f27082c7c952ed926e43944a952eb8186290a099c0f519f6324461e84570266422a2e8ccfb192233fc2e88cf48ef71dec07b52e990da4aec44d52e795a6439452352c381be008a561cabd15864b0c55f52e58b8a3dda79fc2f91e7d4b8e16282c31cb20e8c3bd40098012001c09552e1898a2fca888c3bd22214b7e96f851f13794b7e29089b8a5bb30e467952638306498a8b6c51d154544c604d8140a21f00ec8984f93841a0a1a7accdc9028634bc2384d478e4a43926a2c37d052134f61de8f929a7705343c54d319eb203da697c5c3221d34b61cf83990671326601a91310149316e17c833898ab00d419c40578286443c237402b9a2633ac68d8c9900ae00aa615cc29185509ae290826a985304bc0988c28989f017c01b80a29857321c0998c2a8f6b3c2c67c4323a2da329a15ac563056a07d218dc0c50182292a135c5151469099e01b915c84c70c8c18d41d183a20c940eb426184c2098c133825f04d61ed2131c26104da098c3da4267989e0994696426184c2315412d82670f6931566a2825d18d5098669d8d3104c231524afc4cb097a257a629cd3d18a6097c1358c5a98a7314c1328d2e9a7b34f4640825d1a8d278e290851d13c54b6e1c4827b0a5e11d288cd11918794b6628a8bfea5af10cc2cc84dea2c3396416282c30076458296ac18b0a521422969c06100c6477a968c25b19ad4b3e1df8df59bce37d41d24f0b9e16108c966c51d13314b2e29089d2a15f038c85752c387960eac14a92c309e54b262908a1aa58f424c0fb52c587a241fa961c75d0ed14b0628e8bf4a57f13145a552bd81c2050a95dc563079a1cb295cc1b118c206bc65d4c5f8a421b220d8cd4b18be06c465b4e0f8f9e36dc14d83dd1c1d4ade08c905e9bbf43946ef84f2a56b0f3c3b98fb48b4b16942c986a08e971d2c7f852b3812e0502958c3df217541e6066862d20f14abe1e890c0a3ef47dc3eb52ad9e6a08dc744849ca46b418c339474ba46a1d2a738ce3f0bc639c2955c51b02fa1cc486050b98aea0f6c85c52a98a9e3e527efc2451fbd4a9e0c6825106bd4a967448f8303d14a8e1d2833d05c94a76938929d0b51472e02c91cb0141491e073816303d148de9239236a54300dc04f529f8032004c095529d8d7e0074095529b895a11b2947c289050e0274308528ba02a0574945905ea35f15640b1928e8c4b060c312513d9f1a1b221cac575235d0c1e2b9913c83cb0e5418381e4a2570f0c895529987b6397288ac3d322294a5e0ab8ab4a52b02ec6f95293842a335a948ce8919b14a3e07481eaa51b0ea41d58b7aa517066c08e46db833a434a2efc5db0bbe1b6a944cdf30336436c732906c9a5739e469580229c8317c47205287852a0ebc378528581f612d2941c47f0ca945ce1ea91731f694a06004801902e149fe80a819b02e1)) (q (ReplayFast.packedGroup 6 0x3b4c08784a9095e1cec1c492ef21da0a4411583c125fa050c78580f68e770dfc39d45cd8782003c006803f007a419c2e692048e773b4c2e887c50056043c08a81190cda1a143418ac3077a049439d88a181ca42f239dd0cf048603ec28981432342037439d895b0a52008c44ec89d097a2282561c5d11da61f1434282430056046433286690cda1a0c32b86e507822b0c2ab91770e7a4c0c34e85290d5e473a561c3c101f6144c0a1902f23423b8c5614f0ba5f6155c1fe9300958747bc1788e9515853b8e0a9908a9da7050401540118022001c07b4905841a3b8a39dc5610afa1e746db87cf0486425c56591c7157d1746372802b0ba2050c8178141015e04541bf81d903ae057c0c8873b08f2192497d83fd221e241467c473b82a60bdc0158141022a04640a180af078204b43bd82a70c9604943448fcb261e0ffc2cd8e6100ae454430a832f04b2430c1ff83fd0e764b643ee931922d21c8c6d1473b99be346c6898c45009a10dc39d4e999d86078a4adc15f1e7d17462bb83c10056050c8178141015e03ec08c811b022a12648d082f706fe1dec32581250d121744302860f1f5a3ea4296829f0d9e15c431845d186fe0f0417b930f0e5a14a40c885d10c291cb62bb83c105ee4c3c32585130a5a117c3018e6104ae454434e8ef723c6387c1e485610afa1cb43ce888d10ea1ed63e791c68ba315c42f385e52249126623c864925f6155c76a86891ea211e4344846508be398424c426d88b214b2015c7b5005615dc2e8868504da256c6e485331d3241842384e999b923b4c297495b84da17443da802b0aee199433486850d06256c6e485331db611c48a893031cb509b681785d10d06256c1364e958ac615f43ce87cf2011256e23c86650cd20f0497d85570e7a0ff4207849f2602006c09280ee8f5b0404962426d8ba21a1432b87b50a261eb40158323244a15842be879d0f3e1f3c3928e9512b614a41bf90ed04d9256e3d685d10cae19b4015857706461a0c91287b50a2615842be879d0f9e1e7c3928e950cd21a14296837f21da469c4ad8f65048611c403582569d2b40249764e75879a430270dc0671ce917462e887b5005615dc6e484b48ba30dfc2e847c3879a1f0a2e8ce950cea3a6412c90ed052208ac81786890c92386c07a85d09d333a541e086890d9a192c17b912c9ba304046e84e958f6a00ac2bb93130bce1f2422f8e951e16073c0b3815f0a5a3a642ca8f930c293a563da802b2626117c2f38edf0d0e3a54785c7b500564c4c22f85770a653a661ff90eb085e3a623dac02b0f6a1a141918cf9259a3c2c23942b7a6160ef43439313024a4552131ce3b056e098a74ac3891d2a45428aac6851dbe179c34383ff231a455498053138d0a12d2284c5710a111ed601584b506461ed2982c06908654be6008800701dd18a61088628a5c743ac219462987460bec3144f918a962d3a79cc53b22a108c683383bd024a3e4419a82311e71319e633843b18d135be6b6843d1add478e2d4829f23c5469e1de92e2a31b192c1de85e7096e049429f847f0c6145862c68432a2a30f0436b51098ac23f82812c39f07320cca79cc2fb21e1257e0b281d88c630f0431847ad80561eb239ec3c10cca19a423c855722ee4bec39e93031d6d18c68c686d683a305d41f641698032002c079402b8dca00aa099c14d02d900ae0b4802b0d0a04cc87687c504861a0c1de8125095e199433484ad231a43b41de91771f223d94238895e824b082c991402b82660ef40b484af0cca19a425684a90cda1a1434180fb0cea162481292fb08e24684015932b0c62446407d81d118a64c4a015c3bd0aee16243f183a1024a07f401581c50a651f8e1de82c322a20b1a015c3bd0b120d940fe91091bce463479c822f056e446401591a703161fc43f187ff075a4ad279cc3bd22c100ae118822f044a0adc79c9119005540961de83fd204a45dc193932320cd40961fe83bd1eca0b0c72c83a100864be27dbc55b0dad04ce0b484af0cca19a425684a90cda1a1434180fb265e4a7c93890251f6e04ca812c3c1223e4bc4812930509b211c41fe840d0b514bf6978855b08064bf2983cf6508e104ce69b91a122324c1c289847302654cbe16e932d878243fa015cc5300554ca626284cb15414c9e88690fe98a71474290892a84cb30f467d826519cd16ae62985aaa63b1fdc25e87f282d31b940b44e15a29a07b20b4ce15077a05a4325931d08f2155c8bb92fb093e1a7c20c531d9c2a192c0b480fb263a40bc8d0932726520744995c51326254ca61de812105364ca47a041d1877a38c4004806103a23962994c2c3007a03c2993cc57263945661de822f22b20c7c1985325875a078a991c20f05854c760b4931ca6431c943b5931f879e0fa298ec5770a6633e496d92cca62f152c5fc49638a962efa4adc95b238e258a2d5cc451a42115c2d55313a6264c5c25e89512576263a136ccf3187a33ec136895ea60f15849834f3f89b63cfa98dc3ab21ed4c6628e8854a62f4bcc4a953158a3a2a82989c4cb098a4bcc5844e1582d24c1470a508b8ac215f43ce879f1b6e1c94845909703c20ecc55e52258a96267a845d097148138560b493131c2a4894817908aa6270dfc912508b81ea44646488cf5187a113484552bf8322477a892d1250a21257e4af92bf12b9385670a84130dda) (q (ReplayFast.packedGroup 6 0x20ca927d32103c1493610a8d32a43f17e4365521d8aae409a6b7c64b21b531ae2998d5698cf319c6b78c6aa40b10041fe855901c6126a8fdc64b212947be2ac80e303e146ee1e791baa02315648084d6b87820cd2633cc67088e11446b5416f8d5205ba8f5c3751a15473e21e8c46a3770ea4925924c9bef10041fe865301ca37da8d5c57325a9469e04c81d8a33f156c6ea50b3a1663ea28c6c2f706f60f5c1ac515591d2130c478512d899e1fda887c3d30f71433e1e790b6a11f05dc351850c9eb30ffc1fe8f58a04f10041fe9026a0c340243f34f6f87b63dba723c3d91c8d355e6ab843f07fa41841ff8d109aaf0ff46ab908ea13b14ec0f6508f87fe346a6abc4371aad422e19782c49eaf164c2cd83ff07fa3d5a841c56d211d41ce2b68546a0c30ffc22484371a3541561ff83fd20aa34442208d14a0ab10dc2258d1ca06f166c2c98610a00f0bdc1de8fd09f5b0dfc95f46f1840e08243784f59813211ba7abc46f1e5a11b27a7c3ff080215d408c84b29e7f122c68b4f2d8136184a789c4c3098a246c4018517013220ea47ec5150a4223f441984c501321ffa785c7e7098a221276bc521104d0d061a08ed69da7187c31082ea9d7b16342cb86549d4710d42dd8d088e8b055c52e460180ba1d12204c5af0c0109a667d826919e500c601884089d33016c84e4e418be61aba6b4c3ff1c81134662e848709a134c61f5839105ad34be071849c99d7016405042238062088a636d1491b45303610a836d1a652676606899d097a268a606c4cb098a30324cbc4c9099e265a598c05d04ad2b0e009921e860f0f6c18349e39f2a3a8c8604905a49e0fb23e8c3b71e3d1dde30286888ecb18f47ab466f87aa3ed2318c3a9243918a62ff8d0a8b130a543b28fcc84c7157c28a857c84630ec40f0422ba5c612d202bc3d3216d00ae02b83bf046200ac34385888057015c1df823100561a0c2c4402b80ae00ac118822b0d121b34561837d04c5090602682408c4b0e143124221805a088213ec5bd04f918261d890728b9b04848fd4301860249922d5c66f233d0c561d783148977156482a44998ae240da1a1c56909750b2e03082ca856f0fd43bb426381b6033c3448649077e15dc84d82f7067205040b0811b022a4184482826308ea38ec4f18cf884c737242e6405784620d94115802b0dca0d0c0a180bb01ca0df432591a100ae1a1433686690cca098c0a08119095a11cc24c42638cae0ef409280e50aee144c6e4853308e20ff47b2930105863b6c1d087c504c62cc202bc02b06860ef42bb86e50462192c092822b0286039405d8365056e1a2408c85ab0c52182497b80568c53468424cc49919f116ae318852e89334b2c96483cd068a4b7a1a1c02b144e0d0a1a2c3ad1d310d0e1a1802b04561b940a080fb04620d9479692c8868700ac11585770dca0504087811b028608c417b837d18da0d0c3428cf91b9214cc29784991cc2180c2b880f70c524c0a1a1cceb06fa0bdc07d85770cea0c0c34486690cca12b425787c51e261f441a283431c7616ac299852f08e214441fe853d260221042a692e899d70f04193803d22ee03da636c3c10c921b3484d8d308e5b1e7c86846298b1e3d3c6cf45cd88e214ca118c02b0b9a4af4314868300561734115814301ba1cb400b801302da08c2396c5cd0c521a1487686690cda08ac12b82430e5a00ac2e686290d0a19b4876866904ae090c372814301ca468432b8b30944f04640a0472d8a26278c92c826a8c5300ac2e692bd0b9a0ef4115864b0d120494314872d0c0a46ac7d482250d3a0cc48f591e28e5b1734015864b0d1218a4115814301ca037420d83bd024a0adc08a872d0a2609ac8cc8a268e5b00ac2e6864b0d1215dc15b8115023608ac0a180e5234204641de812501f633e439686319b9214cc2b88e610c06367c3184a278a261854513859b0bce17942b8919d1f96053c28346298b7a46ea2e6c02b0c521a0c34286690cca0f042e68141095212bc97e820d1f26090c45145cd8c521a0c1e086650cd21a14115802b1da6045408784a905ba050c2e692fb0aae037c1fe930122c6007c7c9816d23dd2cc63dc83cf07a62cc23dcc5611ad215f23bdc4ff26091cf644e80f68c5300ac39e8ceb07fe050c0a08115021e129c25583c10c52156c0cd901501c64bc470a90611a5e31b40b0868f09be16547c986cd2332185434446298c5219243668ebd01ed18a61ff86890bce18a497d80df0f7118a61e080f70ef63af434f862899d71cf4115802b19d61a1c366861899d71a246758479096215c48414ceb9cc245442de83c1028612d4087811500ae3c2c8778c6d0c2a3e4c8a6908f0ae233aa785c2f70ef531b62cd859d2299257e636844b1901227600c816c8e7b1cf4015822b0aee1a1c3248f590a651cf60158ed3022a046c08c80fb0a2608ac2bb86890dca372424c8e610a6614bc8a8860f0c0618242b8869d20fa423c6cf85a90e7a082c96e92e88e7b152c47945d18766078a115c37f0ba21a14769895f21da1f1412183bd0d060494015822b095a11cc08781150e7a227480382309dc70f241d2495f8456257c01585d10d0a08ac76984ad08e6043c3418ac303b2059c39e80f69587050c015473b88f24bea118c3c1024a199433482308b9b0f043bd80f7073e1732115c5d10cca19a434286830056) (ReplayFast.packedGroup 6 0x5c411887d0e12237a431c36907d121661f08f868fff113421b8c42801f003c3f6c4af121d003e2bb8c6b001e23b22aec3ad263d003e257800e803b1224688400f802e1ba4431890f0ffe1fb42358513243a2164095800f003a1a24369864b1baa03dc2ae813f0afa03ec3ce879f1b6e1c9484b8f4f11f91fb6095840122de1fb23ffcdf3026e1ffa431c12b080245bc1fe83ff08de04ac841852e900703ec8ec401790c6005c40186e5095e243c09583ff0802398425884b50ae203ec2748871112621ac48d90970a9a36dc3ce826290e312bc48784c310060ffc09584b5023603ec20084b10aba218c37280171bee221445f8db5212d218e85c8803802e10041fe92e9100521561c781e2908b04ac1ff84010aea12c23f3c3d70fcd20fe1bd8e1e907715847e6481d8ac2437240ac3d91a491ffe09583ff09691fce07082c08fd7054c0f047e786f63d523efc5710a211c261ea90c084bf1c2412f825b11c516261e985888e5b0f548dc459382360ba200bc8e9095e243c2c980170fd61b9426788b6802f12bc4878593002e3fcc422854d102a1fcc09583ff080245bc76384b5116621c407d851725e5164e2c986e502560ffc00b84011d8e1fcc8b7883a8b27005c257890f02560ffc20083fd0cea164c05d872d0fbe484c403854d0766174439492fb0ea218ac7f8881d023612d23efc72d002e12bc4879205099e1f7a396c0170fe612bc487812b07fe1004267872d240a45bc76387ff22e61f9a396c0170cea164c3f99213017604ac1ff83fd0e5a2034237472d880212bc487812b07fe144c8b78ec7096a03ec396854d10c645cc41f472d8e5a1744979883e8e5b1c9439647f3802e1b942c988d5115a215425787f3121d2156257890f10aa3b5c474c3bb1e3d215605d84af121e3fcc42a854d0766078c392879f095e434448748d58dca40dc82a459388020ff424d85930939203609b84b48b3714842be422b87723c7a00bc4af121e235447883e311d220342cd8017080204ac11580fb07fe12c42b8811b1e9e4b547cd887f11de145483f48f191e2455246ac4af121e04ac1ff8401096215d446a86e5110923561ff812b096a398464f880301f610048b788d50a2612bc48783e31a6220349794d31895e355a64fc3ff025612d407d8401096215d446a8513095e243c42c86e525e6221644284c3112523f6442883f21ca21c2401c4af1006243a46ac4af121e2354401c6e510052356095840122de12bc48787ed8fda33e2257d083025704ac48786e3095d097e69f825f1a9921d61e783770689217e08b90c4901b1b9495f47f7870637ba095c12b1e9e217c47b84af0fee19b42b0865707fe152c25e887f1f3640243dc87d90a261cd43ca81f703ea03ec0bb919104c623ba3fbc12b10be12bc32b866d0fee221443a854b07a61ee42898f590a4220323fbc12b0ac2217c32b83ff080240241ea87d90e6a07dc07d84b30ae21fb498887b88fdb144c7ac92648257158442f84af0cae0ffc00b8401003a23543fb854b0cda1fb41e986df0fb21e5447e812b096615c413187fe91fb195c2b088d5095e217c3fb866d0fda0f4c36f87d90f2a152c86888e907fe005c00783fd0806144c236846f0c1e027c8d588fc91ab158442f84af0cae0ffc20084c50cda22fc1e986df0fae1f643ed87550e6a1bec88a8f0b0aea12cc07d8c9f1a62235264fc6e5095d23a698e84c5099623a2446c215193d217e90e84ae8eeb02ec09f46198912121c64d45a1879a13ca2c9c5a10b26155c32a45a587960faa257c915095e1dd42d284cf121d1696257859b0b4219cc2d286570c321ff23bac56d0aa2375230cc61907fe10041fe811b1db612cc24d85710ada038c48785130eea0f5442f87b88eeb20fc44687751ac643226dcc0fb212d20ee449883b22e6246a480c099028123c626484bd1201234e0e68140895f16842cd88f10ada234c33984af1b720f140a086e91c8e393c6f74db991e215b42d2853b0ae2234c6ab84af001e007407b813e9aaf16842c983c71f4e195436b92bd0a5d234e478856d11a523c62cd85a10ce60ffc20084b3023637542a988d39006243a413c3b320f118661ff84010aea04a425945a58cae16842cd86731b7216947028ea9121e0ffc20083fd0c32158441387d90f2a23dc2a5857d100611bc08d8f130ae212ca413cea9121e100c2b086d920121a8c745877511191866754890f07fe10041fe855908da4bd424d85f90c56038c30c90612012133c4494619a3ee24522d2ce051d52243c6ab859b0b260ffc20188f110fe15841ea90090fb21f6c39a86fb03ea130c0bb88e90a1236a447788ad218213cc41388d3205e0e0c2d286110c3136e62d0859b0ce63814754890f1aae195c20083fd1b723cb443f8855201215342ab87d30fe61c9424d8df7017617444564f2d8b36164c1ff83fd08de11b4796840107fa484c974c65325f5484e20083fd24263d5e2ab849a9b733aa448792e91eae200e6dc8803098a2402974cea9121e355c8aa52e387720fca896c3cd24b536e6261912c933b39d46dc907a90bf153442f47f38fe6200c26588f08fe7133c26487f2932f2674261899698d710d463552df82ea0fa296ac52d1aad409e2a4902710b120be290882ea57f152c90e88d493c70f444f148598a9a152c42c52bd8f1a1692932c5210a2a))))) (q (q (q (ReplayFast.packedGroup 6 0x324a15bc017192204b4006801b01de0f1c0968053056e16742ca85a70422225c1ee890e856f005c096800d041e084400d8c9101de0adc1eb83b907490ade096800d0036005c64880ef052a0d94107821100a6226c1d583cb21aa1da46db875d056e0e941ef911510d90ade1058cd703ce0efc65683091131005e420812d002e07cc938911a802f005c06080bb10de419400b80c1060a0adc05d8df30e5a33ca420c01701820c1415b80bb07ba3814420923d10a221be6f9883c90a30f74106820f1be621341ea88509083031405d820d041e210444f886d1bf60f5444d8851a1aa0bbc3b4472d908221841c0837d109a46ec4244017860a0adc44a872d06fa0e0445488ab075221444588e0510de005c106820f05dd22c618282b7112a1cb41c088ab06fa22a41d488a707960f943b48db71e5241948dd88b09e53229c88a886e90a30f7c1ee886f114e0404482472d860a33ca2eac35b0b3a169c3574305860a0d94096820d0422175485a886f0e5a0d6c1ee88a724e23712396c30506ca17542ce85a70d5e1a8c1068211216a21bc0c88e7722f2229a2eac30510260d9405d800d003e084410585d506e222a41da833106661b3c0f7816c8bab204c1bb88aa89cb33f4155c2ab19ad0c1618284e50182379c1e083c70776212485883691099139605d812d07be0f74938911c860b03041b2820d042242d494a883d060a139473b835f108e1a8c8bc44e5856e2104060820d042242d441e820b02ee0644430856709ca0cc40de8f9289cb03041da884d06770f342ea81f4860b0adc94a884101820d941068211216a082c424833b013a214418281bd0322070c430851919be0c2c6594305875e20f41b2812d041a08441058e7724e2211c0808295194a0c14396433b856e4a5442083651f250ade87881c1825a33cc029c20d19ce082c66b820d1c760964006801504ba30f40e0833b0146027c7958f29199233e421a81c719ee33d402984e5195a16e415b50f1841a082c9688ce6908322540608840a1632014060881285d70f7414d82eb07860e9417e82ff0fe203540738022a12702441138286a11f091470f508785d60b9c08e5083a12607d27f4c2f71fd1420617b837f066941e62a780c3068941a61e58ddea0cf0f348a28dd08ecb0a8c3b2506182fa145c15a505582323b32826c3e1022e07e2796c3e11e5940de8c884b5204f05dc32b8e8ca00b15c42118e829fc7145c2be4fd38a2e43226d5c3cf06ee3ed46d5855c9fa3158c6e84fcb8ca6440a7ddc3db24f53ec621185089f4b0f3c43147f185361fc2704c29b1c121fc61728de50fe20b02090c29b01aa04848024f878f3a3d663e7866e9eaf0eb4927471f83761c7c1f44f4f87c61ba27a2cdb71b413cb62b78e2d001e07f278bc3cd0e631cc40fa42bd85720af41d24f138126021c0114f0b9d563a2a025c027089a012c8404f09815e00ec0074ee183fe0e640f74cf199e2411a3bcc5530ade0f1c0f68f7d033638b40fe80af001d01e60ab836919e20772018c5b900f21de401845ed8c3e17b42d44e9d8ad23a7276bc40f01d2126a74ec3d51b6e1f3c84b86df01f6195c8514e79830606340694e6d807e429420d8dbd8b8e1b5a007c00f1b790c1e00783069c2b003c70a4e55801e478a6fbc00f260137d600791629bab003c6fa4db5801e4b3a64cc00f19313606007914c9ac7003c8a94d2b801e34aa6abc00f1dc134fe007928a9a63003c8264c9f801e46c239fc00f0e7d31ae00791269837003c7d24b3b801e43c23d8c00f0f61246e0078e788863003c218411d801e047248ac00f2271243e0078f169213003c7dd463b801e18ea333c00f0ccd0656007819491fb003c8344639801e18e247bc00f20cd23c60078fca91df003c7d842cb801e0b2a476c00f1d39239e0078d8091c7003c72a45a9801e16a2011c00f0045237e2268c5c91b73c641ae4079804a012403c48d5801e3e4c8ea48bf80ba09fc3b348b78bca1aba459c58d0d5d22b60a68ddb073207b227ac5551dce13d40fe488b879a0eb42a68885a292078a43fc369133921ae24f90b11c0d213e2169048908b0e8c1ce83309067085415840d3801e034c961482f801e036c7364823904627841b589de90470dc41bb8b3a8e8b1d1459e4807a14a49d436b47f1801e171484347b780161eda3efcbfd17c612be8dd8c1a8807439458843ff86ce0fb2095c1651fa1003e00787f1100d003e351812b001e0ffc20181910fbd10061bf8f44825704ac257884508024b5443f440188021fc63f88f9888031aa4257812b25aa23ba095c8230e6a1f64257890f0ac22214095840122de3f8c4844823900e04ac1ff9285212d201e422888a8ffb15847f147f182560ffc94247ed87523f4a1fec11720bd003e3f6882f001d005e3b4907a801f005c3fe800f0ac20ff495f857c87fb0ff400b87fd109e208c8cf400f802e003c3fe87f1099e239a3fec3fd0ffa20cc4038377115a133c43548ad83a2409c86848338ffa20cc8689311099e487448a4833879e1e743e78fb5233e22b42b88832915b1e9c37d90c68ffb003c3fe48238f3a36dc2b885751045224e1bb81758a9a43440ba855c87fb1534007882f110a43443cf87250ffa0eb40f180bb08020ff48558f5711ed221600b88da90fb3c243cf48638752218a438cdb70f9e36848478fe09047) (ReplayFast.packedGroup 6 0x22fe01a8e988ef3203c3bc483f87ae20fa300c46b117d09ee13d8600844716e411146418c82441a0f2c3b303c923961ee92a285cf0b9c69848c78ae2306a460c3cb189522e60b39158914b0efc70a489b9676395244bc00d243110c62ce843091030e248ba486990d2153429a8f9114ba2d5c44084cf16b5223e6f0865301da44ac7b482c491031b945a288811b522caa440c3cd09e60eac3b490671b6e2cd484b80fb10e715c490348699f220f542a68a5d0cde1f6c26786fb16b636a43728b2b09e62d12421ce6f0ed1083e96f857c824b0494107482b86121d72092c3c50249200e07291a4841f083c108810924f11fce1e187f28ff322e483d45df87ba3f7a2d1c3ab075a210a084c3df0211012e2dc804a8213220440087f9003e042444d85a30dd2154c71a837d100649fc2ef48038b3a1654106820b012e14ac41545df909a2324006801f24e620822d1c801113621a43fc410991021fe42d1810906ca0f7443488968213168c1068ce711020f243fc824f07da1da43e7880310e6046c2ef8ca700a20422401c3ed0ed21f3c6db8cf30b4622043fc8803118e225c84b900901f619ec0a0828519f5200e10688988b470b3444087f90b4616741068673100633fc32e888f114a24141b28868917b153c1a248818416083412c88471c7521a62ce859524aa3e4c04d86108ff3093c3fc48139b8e402a127c24f10d2204c6d4801690d3204c1e3855b025a006c86d81258c960492127c801049e1ba2097c3ad079a158c1f5812f2281204e127880110261ba2428c3c523f5204e096800d0036204c00b820f04160f1432582c890930eb4636483d8756419a41cc54d1b4920261d890aa861708441058eba849f1b8c185880f07ba093a2eac4231e15093e185880f07be20f4424830b101e0f2440483770baa0fb43b487cf049e1a8c86c8ffb10e5093e41e88490616203c1e4880906ee17542d1859d0ce60834127883906bd1756096888f0ad217546a2483987da1da43e78db702ee04b4938921110e6197485184c71101202641c8819236a2022127c30b10d2093c4288869825a0c2c40783df24e20f1c2a986d70b461674339820d002e476432988c7098e22f2430c5251c6921267ce88490b461674339812d24e208348ec88c090930c2c1ee880e907b1b9c371830b101e0f7c1e4812d07ba32a240fc37706d6207a231c3dd06c50c2e1858e77041e082c00b83c50592194c479430b9e461b9c0968e770dc621241e0830b10d2131c472430b841a083c4268805218e0f3c3b490ff107a118c1854849801a007c0b5820f0416005c1e282c90d9a21240618869191a3274644831111912126424906510c121a610782111dc6464a03cc3ad00f12186107812d0422218443c83d519520f741d24861879e464c26388689093213442491bb10c13c8e73b86e30aa638d4096859d0b2a08340068015041614ac30890a7223139de0968db5801a006c409c0ef102603c2654c8bb0fde23948da8878994b04046a24c8f875a153c0f04c398cba3a32468c375256923361ef911291970df484748b98ed236dc3e788988f7b04643de48b189ca326c455c2ab192122a61f4876d0dea083410585210e3e49bc365489f875a225244cd09723fe4022440d0091101216e2a6885a912b158c2a683e9068a1da405d8db703ee221e07d813c90ef146c1864841841a083c1f0884090af158436f482990ae20a430488ca90df03040ee482b8c220a2a396c82b0e5a2332436c55b03d520061eb880090a316542d386a0908f16742ca86129083045c17248138ca60f1409248018776379a396c15710b5176604b8f928bab200408088c688c70f74177430d8ace05f478b430b90d21f848da884683830ec492b40f38a9a234200bc0f3002e04b40e042b787560f2c1bb83e48383003400d880f0bb103ce079846300de0c2c34d82b7002e082c1ef83dd204a21dc39688b91ef64452079c46306160adc0e08017025a003400f820b00360c0c2ea809d061a03bc407839902e203ca186cc8d061a324a2eac12d002a0adc106821108c6003405090b5061621040c8881307ba1752409c20b025a204a420c463025a003400a80a104160adc185820d042242d40968e77102749c440988c10202221a409cca9061a3292231c1c1056e3e4a185c2b70382005c680881307be0f7418540f3801a006c0778f2301e50c2e09683990616165400680150b4e006c35084631f2602840b285d981de3242231c20d04160a1c21a812d24e209642d1859d041a495430784630ce6339c6538cff0bb233da185c12d24e20034108820b00360cc480a80ef191a324c6438c8906161cb2409cd010b2a083c2d38f74901f083c10883c707491cb643b810111710ade096800d0036005c0e0837d070a3244077801f24fd096e454881302ae210a0e0c017025a0adc44a825b06ca070212dc89504b633cc006801b01de03cc44a820d002a082c61c884123ae22ac793836711510ade00b8c91056e33cc096800d003603bc39682b70b3a165410780150b4e084410588411136335c436880f10a20f744878db503ce22641858cac901f0034107801500360f7c0c48db5101e0da444c4851912e04b4428486d825a083410883591cee0f7c44b8851a4e23714436484187ae4b8a396c2b7060b43c4679425b841a082c6468c8f04b6)) (q (ReplayFast.packedGroup 6 0x3fcc37287e5099e2242277c9090abe0fdc1fd84ed0f1e1e84277857c8e6f0fdc1fd855f09da1e4c39b92109213146448648fb878e156c736886d008642a420d85c31a611b1e1b886c68a331b9c28c47839fe61fea3b0c0a70c2e311a28cc8d90ec21e0c63583cf0a321b8c48c4783993e35a23b0c78318d632a448483cf0a3223ec83287609213327c73189090a26246c64d49099212398c75f8c9f8f06398c42e8c9f11fa1da474e906511111e0e65488f51212341c63585fd0cea15541fa856d1cc611e42a39015033605343c1853109be072c2c885991c661a4c75b86111ada362c35a8d8c8f0713dc1fa83f71abe1e0c6aa4d69995223d26b1c03f0bb904a623c85510ada434c09490a31d0619c470b93048ec332a43b088829aaf1c940a98c8e8a3314643c847e18786383406a81ed01ce1f8269fc5530b0534ae20a8413000e4582654cca91a0f1b8c4894ca9921212fc4754c9f923620b264dcb3b1061246e28985271235326601c805f014131ae48488ea90a705742d4476191ea15a44848761097e214a3b0c54f075a0f341fd83f90ec21dc41f54c5d8aa62182484c9091d512cee1e7879092132424289852512370f3c483879187f60fdc3548fb50aca1e42208c4230a1246748c884d909b61a1494d830b08220b2a3c2c53d1f6112363c2848c92131b9c46c48ff87be1de247ec3770ab914e61fd83f90a721cdc0fa48f7918e23c607d88e183ee3e6439a86a30fb2462446ec4231d6645ba46bcdb70e6a1da43ec907b0d763f82464c0990275231e211903690cb231c43244eb8ace0fec1fb86a909d6231e3c787d50cdd231674e8768917701c41b681ba915b0ed46b848ab86ee06dc7c086c6845308a430582909153047410048a785ee3f1419c837d1ee1229614d839b05fa0b0c6f2803d003d228e17b8d6a91370fe41fd875e90f30f7481148658a6e14d435484ea90b73b0c0ee463d8c7a008a426c3c70ab64a22423cd051a1610ec68347a380ca1e8a420c5530dad186647f8618906b05743d8482f8ade17640fe482981c60f1c2ad864922ee306c7e1849f20a2151482584590a2120862ba84790ab20b2c40fc8ad0a8d20668b286e8901f0ee47dd4805878e447a400c56d1d891fd609b91d684ef09dc654400d801a3c223f7c00d1e251fa60068e788bdb00342f647e1801a3cb2175c00d05d51ec6006882e81a70034069400f801a003a183c00d060d1e6600688a48e7f003444d472d801a37da333c00d193118ee0068d808c7300346b445d9801a358a2d4c00d1a55169e0068d568b47003469f459d801a327a2cac00d0e7d13960068c6a862b0034463430b801a2cea09ac00d02690c1600687b08597003448d411d801a047212dc00d0c75093e0068666832b00340ca4211801a23f2106c00d0c71082e00688f682d700344784125801a2422079c00d0595014e0068798804700342d4401f801a008a00bc2bd0471003600680f300a6007c00682590b3a423410585950c2a10d44238685025a335c00b8cfd19fe11a462e8cf4821319e433e8d6681e70c14006401f801a08341058e3a8037085418a4017801a08341058cd719ce097461e401587a636fa006c017001a0424407400d9146005c00d820d003e082c93f800d050e0a2c3439110801b007c00d927f202a054c6f983c71002083400680150422082c1be82890666183c34d80a1026e08341058289049e1fbc09286e30d0a0ba446b80f302d6229c46283ab06ee22a20b5c20d23b103ce10691d91031006e1e3855b024a165410685a70416006c81786a11a6245dc34390db012e0a2a00bc801002e176439687e101e6219409285a3100a0ddc1f487710f2a148442d90d081e71f8445180170bb21cb4079830b103d03ce1d683eb0ed61c94092800d003e082c3fa816b195a096c6ef8829104213941a287e901e5208632486d50212379a3fac37d19e51fa61d683e90ed61c941a281dd0a9a055c41a47e19146005c2ec884d0e5a23842a68821041a14842b090b721ba15f435488c90f3a23741be90651e5621e2396c00d003e1b8c0848de7078205ac3968cac8bb3228c2ce8595041a082c1c282890bb24a3c3f0820b049e04946da87e911561fd43438c9a8fc3093c3f047f5849e082c05d80cd09ca192481987f4802f049440080170fdf0f3c3f783d507a621e442088ba996f055c65b4fbf877e42ba64ac29518b1186630c8c949f6f0d9c86f4f9381c615642ba81191dc13cfe07191968617003400f837d02da0c2a47fc6191e7d20a641488fe9f230dbc7424f2b8f9e36dc2b48f2b03e93dd63548d029ed305dc8e04f498a5638d2795cfbf21b13ca61f092789e4708a484a4f0b835a06ac6224ee38aae1b5a76bc6a91f6a146c89e4ebb845e37d274cc351069a0e92713ce270d6a340a377c04f01561bba73bc16924fd395684e81fc9c930bf48074e158b3e1952704d0631eb537f6035827898bb121c62e86791c9134c61e38fb69a5f0c9c7a34ca9806e3d22653c347067a0542646c3dd20ea323264ec6091bfa3f4a646c3dd05360b9412883c5191a41ac4784c8d878a0f7414d8e211c1132261d68e2a98db0dac10741a9875a1da43b58db70e4a36840d481e090d33e44434854d14ba405c4b04c4b8cae3cc260dc6491a5d0b9e1ee82e691e7156476b487f875221fa205c02f0815) (q (ReplayFast.packedGroup 6 0x222e4d28c07098e2fea40cce3324e904c60988c20855311e4719859482632ffc4458131055226941e7906b09e61dac392905715650aa6098888b0dd243c45ff8561079e19242ab8ed50aea3fbc01f8e7b1d62195c33486650dbe1cb43ed90a7220104c640c86e917fe43c44458f13026219242d5866d0c9234c42ab8fef0b8e3b541e783c709762e6427987691b6e2c6484b8da102ee03ec25a8f1523ca109c01189130d2240aa098c81917fe269437490f111160f3c3248d31202a054c837852f04d6348c66f8b19173228d415483770e3e04c44824819a1e22064789c9a517fe222c87886e90ac23b1c8438b189d8f192469883c70aae3b5423c85751fde38cc2e3830b100e3cac763488b8dd243c43248bff134a0f146f08da91e2621446f2803d11160964697918e9e270f3c6d486490aae3b546b480bb1e2615345594f139e2622161d688849e2715845409107149d2b2e6f088510b920f143248de5007a0a6c78983e11e8e49e48668691049e1906320802291170f143248de5017635a43368acb1116444e9348a5ea20f04047cc92bb0d763512881c3ab1c5543ce27983ed06ee27da449c521112543c687889a4994b0ddc65250f1898a3052858c74d07520f2c14a922d250d42ae073801ea14f0eb41d48a8ea13b094c70f42198432086c3b1508f8a9630526efd01502c6377c6f9508797320eac8338bc4a0eb05fc002c717000941c61e7854d0e5541ae56d812f14e1413e349904b829e137a811c6510c7e008a08ec0eb217902e61f0829b07863f1472a84ed023a169c05c81fe9cab06040ae8e549ff70ec40f14fdf8a563f5234bc5470d2e137a565d26715952cfe1ba8b3e9f8b0f0c92347638de6162a14cc2990ec53eee26791a29f033a7458c4f7d881a3fba7b8c2251b5d1f862aa87e09ed723141f54d8d8a6a3602377cd8d1d6d0fd61fa86ee800b0fd4002476387ea1d8a2c5c3f50b151ea61fa87a88de70fd437946eb87ea1baa7a0c3c3105d3cee2668b0c9e5b055c5f34f1387c219341de829b0c8e3d0488b80eb1e2520862b782a509ca14c441084271d053cae287802a9e27093c09190869e1304749014ee18cae47f2761c3cb052a43cc86a4ebf8ac2397273cc4cf098a3072097c12f1115397629090529c3714bc67c4e1786f637de737879c907f1f9c70d883e905f15547be81ed00760f7c41780af1c59379e80a800d1be5229612d88a49bbf03544294dbf87ae0e049714db58ca63b526c6c00b09bd362e6ef862d019a43941c99157244536061e78dad1f9935d634d921e9adb0f6c2ba880f100a07fa6b5c377041d35a632585751bc2155c5ca847925f638cc2e380eb06161cfc75b84251d8d3556329873a92130bdc1be854291bb36dc3e788d9848a2262457c3d521be43941b28e6f0e45222610a8831a54a335a3bfc3d5056a1dfc85b482586f635d240dc3a122d1202e39787d321b21f96908877f8d4605dc3f343fb812e04f21fcc51318d50fd63f288d9121215841fa854d07f60fe4838877f0a261cbc3e988dd21c6222480490972422436432b8d548fcb35a41fa89090a9a0fec1fc90710f3e098c418882507aa0f4c40587e521a6206a412cd6907ea24242a683fb07f215843bf851d104a41c43cf8263115e20c26b4c9090ac20fd42a683fb07f214843bf48af8a2622ba6aac0fb02ee341e3518c6a91b32364484856107ea15341fd83f920e21dfc3b587d3075a0f3c88486bb07d112362468728995302ec3158ed4993f0a842ec4c9b8aea04647584b3b86d60d1444dc0bb172921ee26c912e90bb0f2c8c943f587ea2422416c55908f215c480288f30a8e043c08a84db003d15ee0a9886c8a730f6c2b9887b1edd13ae0488625010a007a1fac85d09d620b427583f511b90fde42184f287eb13ac2bd84eb16761e0c1fa83f7202a37cc0cd815d0a724174057801f00ca344229cc5610a2622241ea8539113605dc3e9872f21b2402484b86a30cae03ec635d04b21d52cee27583c70ab6144c1fa83f71be640bc2118b3b111246ac26c88071a212cee2b083d50a72226c0bb87d31ed61432448c5e5121a184a3c1c3c70f06413c448886c9233063c48c491b810e24666f9891381ae03a400f490d8b7a16ec6984907885e1422416c521105923d601f8e5a91d702640a148dd8a2a241a457c7d30ff71b7436f86a30cae237239bc2950029146632b912289d713ac483890910ba1cdc441851911111cde484885d078e236439b90af0ff636a4457479381c62e523c1c0431e763f04698473791ea152c39b45198f2614643728913099e1e0a457c8af07560f3c2b083eb0ed21f3c36f86570996478447541fb8ae607ea461c42f209122468528d30910715cc7b783db1be6405443dc00d03f907ee2ad811903f63b840cd80cf03291f960ce819110151e4e1fd83f90ac61dfa39bc5610e6d13ae275885c8f2340546f980cf0336214a28cc519121a152c47a45a3a0be042e277810b003d13b61f0811d03f113ae276879109d60f4c2d1478fa02a37cc0cd878e8b4722242d188c28f1f035c42944ed89da20b2277c11120b10e561ef839489db13b40be84ef167605dc43d83df1cb91cde1fd83f90efd13be0be817725322222276c90910ba1cdc27783f707f6157c276878f0f4215f42a5879311b2203c47a46c78d521b1a3c9c88310f6) (ReplayFast.packedGroup 6 0x18c2824c5130dde4b320b1c3c3003e16a40b181f0a0630b1c162804111cd40ae755851088db063c0c2846c9ebf18fc775cf5f1a611bbe21186ee9b4f067c0cb801e90430b1416382751dd511b62d48df281cf36a447d80e70aee161c6d38513259a403c4108ddf12aa4b3428984230a0e1364350890d08d920862ad81651042063c0438f8186fe07526d3c0e71b52489481590651b4e40c40c8922521a21e9c37d83cf0f72195c86786a324ba25344c3907f01f6412421184bd1f0140c686887a70df6497486389269b4f15dc2c3869d2056039c6d49225219e1a8c2ad83c303da369c0b08329065e16a40cf835f1eaa09541d090231b5d40ae0738992a03b03ec4634821878605944ad88209e8714f47a1500f8a4224ba7ddc2f706c53eae867805712ed3bb6776801e9f03263c92e89848d7f1ab435586be9ef7136428848a987c222a2776c8e71dd93d8626592e09ea73aac2844f3b8f161422795c29f05913a4617e83588d33136434c4e799b9231aa284c5090a22144c70ac6a3219d370e3c585109b1b1e9c37d86308ea3063c3a848c38cae03ec870854521d521c6960842310a520860f885a981aa42aa08fc64b1bc9039e08f8da910e2230c07385a90a92152c6d380bb099e374c60c8bbf005601bc41045a9a3ba0f542b185771b1a4aec2be90b70f720ad407d879d0d46195c0bb90491b9216a26c6cda90786144c6c6853d1b4e07b496d8423118e003442940e79b52039c2a5856317be0ea492e90670ed2383c5df40e78ae20f542b18da90aee039c6c6857d216e0ad43ce86a302ee43846e485109b1b144c283842325b5350e14d83dd24fe324e17e92788a0f15c42848e910a0d230e6d48b5e90e340bc7e283c3023e158c6d48d4310e215242a58da703da2f7c06a815d07520dac92e801f23fa1da40c786571b6e1f3c84b90d901f61a8c4614871823e350c7e283d5202a37cc0ae80d5003e063c21788530a264aec85b8c930f7116a62b8856321c221c429e84db085e16a26a1cfc507aa36a498b90151be6057406a801f031e10bc4298513216e1ee483f8c938d46195c07d904890a714343518f9901f64642073c3c30a7a136c6d381ed01ce05c208fd065023e36a442992cb122e43443d386fb218e36a426289d08b0f161c6984b5f898a2fe248bc54b1621047e08f8da9116f131458848539b5220762628afe8f5709441828e468f1f10bc2864751830a007a394c4c312b110a6214846e8de714a400f87ef20391bbe05b818f233916a600f80d51b4d047e7e2905b073e41740c5811f0b52214c807412b878604aa282c4ad0d110e2e426802d0776269437386e50dde20745cf8ab901821ca46138b9f00422fb41c18c570de60e2c5ae85ff042a0dbc6858cd90a0a324a394c9a5005a1b9c372881d184e1bbc5cf884d157203041d98a3b00422fb40ab81dd0e461ca43e787530ea21eac58f878f20122d7433c88328f570f5c6138e05173e1eac5e5481d805a20744d247ab8f56325240ec6e5099e308a377c9a5005a1b9c372881d1b620a6c6f7838124da1bba40ec02d0dca1b9c42689a5103a22dc62b86f2916f00b437389a5109a207455c8a3b004248c45f6481d8fa21b946d888b7099e28f440e8bee916f133c55d4337908a3eac19b488b844a377416286cd22652136016822b1099222617f88b690eb164470a484d805a1b9443a802d07762694373884d11162d745cf802111122fb2445c02d0dce4c3243ac02d1b52269437386ee909b36fc016482b8026001c0b848219fa204047bd478f963e408437947398032052c7b046f3984e2f2c8e18b1e8ddf3eec73c8c268d6f45a43ce46a7a062174c69845fb84d6308209ac5751ea604d22c5c245070a49aa231cd431fdd04c617b825308c500b609886e3005a308a139c3cf0e5500b62c58bff134a00b409885fb04e6293c3538e9d0ed24332139c3cf075a09cc1f546a79502470c52745fb9c0a26945ff858b026200b435383cf08f215b42a985470dde17ec27987690ed61f3c3a987250d6e411c29a8fcd178917ee4fb8f490bf51bbe86387690ed61d4c3928b9907561adc8238d8d17891ade2b68a81052a316407d83df21460804721904a8d4f11e42b685530a8e378432990bd1c663fbc05d85c70dde1e6c86986a71e9228d2353d0c70ed21f3c5598bc5247621d22c5cbff134a00b409885531b5203fc1e7858b0d6e3d2435346b7a1e623144ea46a79b5217ec27987691d3a3cea2fdc4cd1719162e5ff8131005a03fc86382739f021da2137c5ab0e5903fe23c856d0aa61e3c77390150336207c410817081fb36dc1d483691b8500b644589a5205630741e79087205604c439c87791642222c4d2906b07da24143b480fb1b6e1f3c90890d9201205dc35186571bd60f74128802d147a0494426402da0d61de4590890501f60fb43b487cf21b21a8c6db921102ee402432b922b16be37ac1298251047e1a9c352876d0e3a1dbc3a380fd01fe0f3c48b856d0aa605e4038827304de17ec35b81bb005a12dc379848108fe162c795861d17de0ea441550cd8b420fb4538837522251de61f087788e73222c09889a5205630745e683cb0e72421e8c98aba8e7341ac1f688ff0ed21ce4590506b86d60ddc5f79019147940ae60a84c713493cae1e382f7121218ec105872d225221b2789c0130865)))) (q (q (ReplayFast.packedGroup 6 0x21b2412c009078e156c73b81ee8fef15c47cb45ed8a6631aa286ce730bd90cf614d850c8013014c19e87f700a60cf44128053067a0f6414d8009201e25842b08def070249b4912857d0f3a497c4aa49619c0a0cf602986e50679239632b916a868f00dc1a340b78a6615c46e480b722de45ac73080610a8a370a40ac6bd1b290d1e01a8845237d0cf619e87d100a50cf67b78053102a3d2c1db857107ae419491f8349068e0cf4288854524f244d471291e921d520567b780090aee403c4b08cf90a66205423588e4902b00247b789610aee403c67c85331b92099473891e1096a489407d85610afa1e746db909720ca2052472ce3b2542016402d905a917f197488748a5921a184240ac72912a51b4e211857122d63fe47558c4e85870b0416180b30da6151a3f1c095081e11c219fc6ab0d5a0cfa043c751010d1a0630f85e30d011e3e14f913a84cf15c425482668a1b094428683a485d7391c12882ea8ce3094c88040098012014c6f783d905360edc93c8e2111ca0d0417e8305102a19c42ce90232155143617f825311490cfe19f87e2860f14ec74d40e787460544473400980a61b947b7905d2236014c073830700110e7e2f28eb2860f01642118571076e438c04985291c9a39a471880b705823ebc7bc83871bda14341cf88bf0d9a0cd2004d05d01ce01647b7809f20ca0022073cf6f20ba444c029911b01f64464057830701ce09943c784651aaa13142678c188f1f44648cc8c610f1e16fc75a43078846438c294800908e646643a88f2881cf446426780e7167227a46d480eb0a42298c183854d258a2b3a889c57120ca444a82ec0530dca014c88d84231ede3ec4294905d20b6016c8eb911ca0b7108c82d505d876e41746154f2988ca16fc71fce3f1e5141762118eab200a15c482e511b80a61b944cb811d8ca60472889cf4b0f8a018c05b51079cd640527b7c0531ede0edc8f951018d5a0d7a6eec8451bb943f61d1829f06ba1aac01150f5844a0cda82ecff9096a39b462785e308e1416e2b88ff9096a412675585110d5a313a7fcc4231db539260cb8e489f6315c425a84b31d6611fc7fc45c1851e17041434f6f8702014a630cf6f223202bc183803f233106c695c81b1036a06cc6174c3598c206b461a4e599f82381a627d0770ce52f0e21788e696bf178c2cc83148f1f39a4030878e96ab4a7c0048170916f0b1c2e282c08fc744d40114647899e13145e140e7899e13145aa40878a523ec2029c8b700a6128c015864712b6039c3f1808713251f8e3258479172a378497d80eb01b21fbc2ee40878946191c07380871ec1191e07389930946014c72c8b5f01cf22dc07342678f660c12073c0530fc6128c2b880e70c8e4bfc1de802b0c96412429481c3039a07248798267189e47347a94c4f885e313a133d05b20ba0e7c1338330a093192c015851325fe15dc299846b079e457c3dc47e38946014c3f18de10d3a1a7c2b8873f061610b47624e599bc21a7c34e85570ae235a423c802b06160aa48b791ca8fc739642519049010f014c4ad80e70ae200ac21180930fde021c32588e709021f8c259504989463964073864725fe014c9668e150c9615c40c88f430a1a41242854e5981ce191c97f900f1c2a128c72c80530ae2108c7458eb30a7a136432584b122a21a7c1854e5981ce014c1de802b014e192c11291a900663962879c3bd21f9313e0518c4f006643d2824c4d922a210b434f873e9e53108c8ce46478c8e22de6e980528c8f4194323812f075a22dc2d28ae8916f128c83286470a9a04bc3b58725264a02ec5ca88b69c6f133c58b48718bce1432323cf2910e2014c2b884a30c9a412414d866d0c8e47847628e371b5e10b430a82830055412623c8de1172a1a7c34e902786163a7a794c8711b7335a4251487181ce41948d08f290f3a1f3c8138423209221c421185710ac20f3c6dc86dea093039c7bd502781ce4ca27bdc4cf098a2ac2794c05301ce15dc7948f7b234237848f0869f0d3a1ba4334873e9ef73ca40738f7b204e4122866c5570e59412652690050ac603ec2be8f990d762412813cf7b01ce133c6b48ab69ef7039c79dc4c515553ca607384cb1545214e2a68a988b83170430846ef85363ca2223c51d131d014e2518571088e11e432686ef10a6108c8f090050cda199433483c5172a37842ab92fb1cd2201c02980611ef5214e25184470c9a047623c811d1bc2177497d46ef894635a4223c4a301ce468483286ef1e76108c4388561088e15c4289900f12aa412481388529e771bbc073906523424b342b084478afa1e9c37d84468ddf039c83291a109464b6c21188710dde3cec2b0857d0f3a1e7c6db872521993cee21191a10ae20f3c3dc8db98cae45bc05b8e61096a15140308f3a8ddf039c25192db084621c48328db90ddd21c61e2864b0cda21446f284b5007a3582377d2c91602144c2b886ef204e21c26dcc513084615841e787fb0fb21cd445b8db9206d43c628984232596158c1e688f1206d433687890cd148e445453c50f195de44545d150cd90122fe2377c5290ddd18d66db87cf094b425c31a900888a3129427b44479326262482589548877111c228843b239d114668e84511885111e6888d15088e3102855c23305853bb677680d9003d421e4a2892f02ae2622835c47308de16fc20d504b879a) (ReplayFast.packedGroup 6 0x14247b7883b0cba1f64746873502ee425c07d84c920b6302a573c3d300a642e4461850915ce2c5c34189d095cf230c2848d6d146620ec3ec8ae70e6a1e545874e3195e643745254d6d8a4239da587c56307a207dc0fa857d01f605dc5874d479a8e0fe2472c57911c9326629089f498c31fec2864c53818a4baa5dec42306852c3e289920095db3d2c1a1425b86ba0d7c1d182fd05fe0934125825b18c1142602986e50a1125ce2b8834321c210b426c8210919728e428f8c128a13142428688ca92b314845014919897a130c2908a2a919714244cb85090a96014c85c84bd09862ef473b8b0e846705ac81182c7058a0a7c4738233004515e62bc85132596231c1ea88f08a131424461c6e500a514262a580530a1200242b084c3098a24d44c0852107a615f4472879f12b21c9444188c286871f3c6db85710686484486c85451ed1230e4a490e512e5142602990b90846130c46185131f6203ec28483d307aa2bb2284c5130a421422461c4c30ac242e42a5857d0f3a1b8458e487d95be439452945c5841644ba286c5210a3a289212ec4c3098a24d20d3c1a710f9012e12e804a802f171400b41a98a9a06a2187c02f061d0cae721850c863b0cac18e46a7807a1a9a2c5c3dd0b1522b61de8fd682570e2409548aba17235b20c2c18512311fd61eb88ac8fe715547a4411f878a047a3a0c00907151b4e22e87408bdb117464c45eb80b21fd22eac29b1efd13d61ee88ca881716d420541fb879a420a0cac56b09e9014e2f6819511561b4c0fd85770baa1fcc2f585710a6623844618c5300a5230e1bb85630ae22e441d5931b23fa2414461876898a70f1c2bb864b01c2161c74d886d058a20ac81885c90292136c350868d0a151fce62987f29b3f0f1432586d698a7158c1bb852123423eaa0fdc5ed032a22ac6cf83cf0a42314c71881fb0ac2302c265896d244a440a629cd9f18a6132c29083cf0aee14cc8d0889314fa417402b89430cae1a8c08c819d18d5367e51184cb1c8e24b2629c89315412b9e51184c9146522ae2f681950baa41942f586d3115623842b186e10ed2218c98d8bdf1d362e42470c9170ac22ec41d583a915ae3a6c57948ab8fe646847a947f39126292a369d0650baa06542f685eb06ee1b4c60c8813177d1b4e5738b17122e1a0e32e905c8bd70f2c1e68ae68bab0654516450993b2158c47041b9a2d61b4c2f585d4832b12f42f68e61032a1fcc0dc83770a42152c1e78c5306ee14842a58577112629242b0905d21a22ec432b87a107561bd44558ad4837317b40ca83cf1cc2152c2628521037200242b08bb10afa0eac3ce86e1129506e673085ed06ee148421187f30a9606e42b1907f056a2ec42be80fb02ee0e9c3d08ff922d6379c37a86830d46452c36b41b99cc217b41bb8521032a108c2a585711126158482e90d11762195c3d083ab22d645bc81f871d021e15142848177032e15ec0dc801f148601bc06e81428fe70654730854b098612f42f687f3161e14841bb8c538ac63eaa3f9c5ed098606546298e610a9614847cb856121a22ec43d087a707560ea438e86f50df643e43f94c5387960f3457641959cc2152c26284bd0bda0654723800912d6314c1e7856106ee0eac10741959cc217b40ca83cf0012108c2a584c50ae217b42b0905d1762195c1d383ab075245ac6cf932712cd06562a581949cc312f47308a249f5f1f3c3fd4e618bda13142a58faf1cc23d4c48f4e618bda3d4c9658561079e108c2b887b90afa433c32b87a70d4645ac8b7903f1cc21bec2a28dc30c62459c98d8197139627144e3816b06fa222a7a9c3cf21e223920cac423079e15c408c916b09663d4c32b8481032a1ee4047851308de00fc09e4faf8a9613142f68561079e391c00489230756403c7154fab83a215f26b5c00912d92fce1d58bb18a4235aa5d7c54d075a083a1fcc5630fa61cbc3cf90d92012484484b857d0d46195c0bb80fb07f1263e50c84c512511b861ea86e08bdb263c2f68bb114322bfc5d78bf30a3e4c5c73bc3d30aee015c3dc907f1cee0ad26f3c57120552ebe5d7898f0bda286429093171bcd2ebe2f6898f14322bfc54b854d175d39de32b80fb02ee1a8c73b4de79bce0f544724de7884615c457183d300ae4174351865722d645bc2a28de70a2117b62a584bd131e17b25d7c3d50a422392370c4230ae236dc3e781f703ea03ec0bb916b1d56195c37085108bdb15dc7d58afd175e285c1e8852120ba42dc83f82b50cae1a8c07d81770bd93eae2b08fab0a423ebc1e983d515c53ebe2be87b90f3a195c6db916b01f607dc5804fab93fa27341e992c911cb41fc3dc80fb11c9263e4c7856114321484723800913222e048298a97100a43124c7c4bd098a3ebc2a585731c8e25dc4c783d30a42108c82e8fab0cae1a8c0ce9124a0bb14843dc4faf9c8e24a27cbc2b520fe05dc07d905a9edf152c60c4f29875247f274dc57700a635d607085870c963a6a567c54d0a9629f2455c64b0b0e35d434447f38aee2b7c5678afb00a6148447e822514a61fcc2c382f706fa0e84422869b02a622aa74dd08b10d915ee0bb8197036e1ec42bd4e7798d645ac2994e4d828e0fd2723c119218938c67d380529c4b0eac71e4d958df638f26aac13f028604540524c6182d60b1a627c9a30cba25ea59cc63b10d9258611e8041007a)) (q (ReplayFast.packedGroup 6 0x497a408c811025a0b347c48dc9138d030e71880c5018626c2718c91d019a248a70bc36b13f527262d48e0c902f272440b8dc9a422393484b497b9b923e5237ec5370df9191e323897a9bef0f6c09a46379f4e07ac31b473d80761cf26e4c15723e10b9e33682e690f3195c43c4d718abe3f8a64fc37d23bd2f961be90f497b33cb45594b978542171258bc3a3073a0cd257fcc9f21fd2af61f184a2945725a4872893e934739ac928817092e70f7c09ac55b033604d480a41eb822e07aa4a9c6571dbd23866f9819b0c6e033c2ec904c83d70f7c0ff81f90a7613bc0c987b11b9e04e401a81ea8e73066c88346379be6033c80a83c70ab60f7c27787b10f321ce431b8eea904b045441248d987aa418243dc0530af715dc98641ad8a3606a6354805682d30f44830405391b2014c0d6800902d206a20d6c05310be06b2139c1b30ed106b643d85770dd2014c13981a910f607c42bb83cf0af60eac1bb931f0ed206b4470457b80a606a47d3827310f607c42bb8ad70a4206b438c87690af63e945ba459b81762ce2139c87b03e22fe20d4c1a912e607c4139894300a60ddc9948f7b1c0a19b4525916b0ac603ec6a2427383e225cc0d48053034e38142a6800912a609cc56b41a990f625cc00481f100a626445c08a970a9a411c392879f1c0a166c57f41a7875a15342b183cd035215f410781a70569263e1d583ad14d925ce43d857712e61ba22cdc5630b3525ce7b480531297047c428864b01ba239608d866d096a3b746fe82e890f721ec46cc1f1145921ee0298e0510f522664d19047172d21ee44c86e503e221ec58b84cf12a521ee372889911b2133c4cb922510f523664cb8f6f10f5226602983d903e215dc08d889925c640541b2852102a6050403781bb0e3206cc58848998ac207c444c86e50a4215840f8805311b213244a5854d11ca385c2be494b83e22aaa472c56103e2153486e887b17b1236629085611562153486e857d1c2e2f9244ccdb11c6121ee1ea88e484230eac1d4896683e3014c702821103e221ec44c48a78136050a43dc1f10422014c723887a9133131448f487b89862762427cebd211901b6041806c904b020c0a04729936216844db42a38dd63c02137c26f21b507c6151821103e209722bcc7b324fd07c60f885788cd705640aa83f48af3158c2a58053098615f425e85131456046c46342a384221b94151854b097a263c2628f53125505a61e3855b21b60a846f981690b8a49fa151c5630a9615dc0d980530f3a15f433686cb0a19084610882a31d362af2151c4c505450a36122828c854707c410885790e5109be05990ea842315e415185790012152c10886e5098a253c2b0894b079e2fca108c57904de08422e2c3dd1ae109be3ce8db70f9e436435190090cae48440bb855b001220140298577104a1714427826e8b8b25cc6e48342842315e410882a38ac2152c2be84c5201d08462bc80090f3e1c9410886e51d09084602986e50f3a1f3c804865721b21a8c6db921102ee425c07d8deb04a60f742bb8df724be2364151820b10f608448a8853d0a763d0c288853308be1a222bdc3c70ab60f7417b86431d4215ec396821109b21aac2e2457b85ee0f7433586ad05d23eec1ad811306ca15ea321c3c707ba0bdc1d282a11d42156c12982510e5a082c59c863b0c86229a0f8c79d0aee06ce3e790d90d46402432b8db7242205dc84b80fb1cf20d0a0d6c7cf21b21a8c80486571b6e48440bb909701f622641ee8e6f04a2091492f906d071a0e7431d8e490f6207c429e853b1e8614442998461027906a61d681b3035241ec39181ad1e8906ce6d183ad035206cc83d4e85a5ce0ddc7424e9b8ac6152c2cd45798af215dc74d86e89f2f0a6c2ef4f6980a6046c2b88feb15cf04fc0a0848115cd3a6e72380529d0b14842b0854b0afa1e7c3d387250df64b9c1e783e902ea39de1d58a429c8f046c3368141027e1b2c820903f1c6f00cc05248d98f3a1f3c6db88d90719317e08d92208db3208c1b68e848af31b642bc8abd89862c724c0c1bb00de05022bcc05307b215e497183650a4240540a985630a96014c2be87a10e3a06ec43ec06f1d491b6602983d90af24b8c08d866d1dbe45ac0a082e904f63bea365c11b22d515e602989810af21b2c2618a528d9715841ec854b191a0eec290857d0f3a1e7c3d087cf0e4a1bd4872887d1c8e0dec365824509ea1a8c36c86570b251b2e17b8521157a0de42ff8c5f0d961a8c34d8f55066a485c0cb816c8af315e44c08e369cc312fc5444579930215e40294c8d823632322bcc3d90a9615e43ce879f1b6e1f3c92f87252422436414d8f9521ca05dc35187e71233130c5be45798ac6152c2be85791231391e7ca90e515a138de2618ab69303014c4c083d9023619b48368d6d827e0504573c03301ed26061ec829b2051230e76786549107130c26289808a1343940669136816f12f4262896a80a71424573805312f6230c323405380a635b48d0888315ce35b491289170a122b9c0048d6d17220a541e985350aee445408087351f3200543ec86a30cae132c60580b70ff535b62848a2d1ada230c573850900a614841e987b9189e1eb44418e369adb14245738009118614841e985610afa1ee43cf8c4f0cba1c945cb904715612c3e7d7872295cf14245df805321722b9c48b8ae71186) (q (ReplayFast.packedGroup 6 0x8fc04190a080eb1ba4036c6e700ea28e450d806d011228041e589f326361da43a987cf1f6a402c64a8a2f0e922742044c06d018627ac07883cb13620eb41f587690f9e3ed480589f720ca0222078c06d01860f1c4f580f11246470c41789c681e327ac6f980cf0aa623fc4e3865d10263a341ba836b02ee276c4f684bf0f3227c4040824b022a4282061c06d01e20eac3168d8b136623046c080c30ad24ac404440f180da0eac3168df3017623041e783eb0ed21f3c7da84bf140a31744ff406d81e2286449080f11f12273450c89ef00da26dc4f783b30c5a14241c990e50e461f3c2b486df0cde12fc32b8a1d0d96285a036cf89139a0f546f980cf0176286431685530236085c50e8fb50fa61f643a68735097e484450b81770436282c3cc842704a201b210dc3af10660acc4f082930bbd085e50c8c5d097e285a078c0f1145a085c3bc821b098e247a10dc21b098e248a10dc3cf0c5a13cc3b4876b1b6e1f3c3a69211212e402486c817701f6195c35183dd1bd648ac128925f1cde41b4149838d0b36488a10bc779078e37cc1e78217138e13cc3b487cf1f6a12fc4ea8c5d139d085e1e7821709e649748b389ed1212276a10bc3cf017604b416687690ed636dc3e7874d2422425c7da900921b2013c32b86590cb61a94242862d24460ac41038293052e041c383870b0f521c5c10b821b02fe05143d890e70b8a277a242c9f70d9612fc4f840f181e227cc4dd848501ea462c496448581e20f3c4c783eb0ed21f3c2b68f8902362744804865715ce12da078c0f101ea03c40618c90833f153c99240f19f1202241e680f10ed21dac6db87cf0e4a3ed424283ad033d12162b489bf0dc212fc4dc419f8a9e439464781e300522042078c3cd24b61ca2044c9ad1b16271a03ac075011203c44f48a21141228cc1e291670ed236dc24289c31f6624d488a819e890b282451089e922ce1da43e783cb1f6a28f43b587251b6e0dd441b88bd191e032405f819720ca27620cbd211212e051c082907481e303c47d98075078a065c4e58a00832f3ecc1e281970fc20b4e8e1892e832f3ecc263892481e3022403a83c501e228644db892b0a9e065c4e692b11241065e4f085ff13fa19742a9900b0ad23a343e987d50fae1bd437b867f18ba18ac2428a1d0dae1d7c354869b09c61b12078c08900ea03c44f28a0113760dd41d68813256a205a078c92b032e0b4c07883cb116e1f6c37d83eb22ce0eb44d748b787963ed462e92b113a90b4e0cb88130ad236041d68375135d0b26245867e832f26cc4ee83ad256a3174502408980ea02245048a2114660f1445b8fb3126a065c0cfc82f13b1065e1e583c5222a15a4080873320ce3e64482875507220ea435186a906ca0b4c50a8a3d047e08947728e1f06be40940cb819f0d9a16a416448b7944228241e583c51386153c1d6885d126a22dc4ec856f144e0fa492e83df06ca285471681fd1116003487a4a278ed61c9499280bb1447046409f48b7875a0f2c1f587690ed636dc392909720764c92044c075078a022450088b71f66272e49691c3105e274245bca19079626ec1d683eb0ed21f3c80590e9102f27448328a2e811301d41e2808913fa205c7d98929238620bc4e64817811224ac4db854f102e273445b8921898e24a245bc09b144d205e4fe83c52386402c49487d30fb2026c3928735212e03ec09e80bb03be3fec0a98be514151f86263882f123d02260448fb3098e24ba309cfb5109917362929198811324ac0448e3101e3131c48e83ad1b02159462e802c811324ac1e2809b079e022451389ad01e20dac1d6836507d6272c3b58d5721e903c6495809b01120f3c4d68ea71179022609680f106ca02242b483cf0cba402c6c087d707220eb41d4875505aa26d4113c23f1f8d03c60f983cf102626cc2a78f570aba22f43b480c91b6e205a044ce1701120bdc7e3829f1f520934105408986ca385c17b919480eb28e407885cd011228644f283cf22ce17fc3b487cf1f6a28bc36d89d114320f3c49689e522ce1da43e78fb5145e0d0c21186171446029c03a8c46811302246e98d4281e317340788a33144224d41e283cf0536184c83c89c30fc2089a309c36b0b8a2852078c6130fc203c493489d081e3173430987e101e1184e0448a1913760f3c1d683eb0ed21f3c7da8a2f24d21b6c4e845cd9f663e247cb85cd1442270c4ec89e906ea0b0e161855c8b9b3e5c7c48fb3011228644e889e522ce0b0e7078768844f49a44ec40899256154c6468c5d071602244e282270c2617947ba42279c0a3234078c4c724d2247a044c29b078a022470289210bfe131c4948e7923d5022614d83c50aa615b471a88b701e20224113842520460f74710422788e202541408226811302242308245051d02262388089012a089c15f85cd1926007a113c29b078a38649298d611d560b0a078ce85078a1b5c84a8de5044a089c35080f1016638ca723c31f01f127161e286510b7a1b5a45bc3c523da39b445b4921938a24844d789e107aa464a495c92b097e391c9588a171372273c4ff83ad0ad23602495cc8d12553a161e286511e4539e62e2838c925712fc263892a99270a6c1ee8c929c8f391c4ff49dd93fa0dd44ee4e4d9f22208a723c92b142e21744dc4e3193fa0f3c7184e179c2e27f2718c9fd124a464c4d94dc987b2) (ReplayFast.packedGroup 6 0x30142b286a90a361bf40bb8a01823207e237ec157036e1bf44bd40f181e2284a4ffcc01163627fc5008bab2376497450ec273179528068b98a0116f62e7c50bc27324b928068b98e250ed206cc61049ff90621e4c03649f79cfe1272418c831184927ce04b8dcc8e330de42ff8ed68dfb1bf438c49ef8326034a418c83111d21ba2418c831173527a681d909693cb05dc3eb918d0eaa42fa418c6e91b6220c24f0d0e5182d20c64188be9146e277e0549297195920c637483bb1b7e3fcc5ac8831042a2f8c31685ff19fa213c67d49dd9a021b3467e49d5a2e62f2a4e7c82d23dd258612287f8910f055c10a8887195d242e10a8acc894301e457c899d17d903f607e8a50846f39fc11b84a091ab489c65482ac919f11e446748d1879e22d21b3c21506ce4a42467c7b310ef15c47988e83065610bc43b48b98e4a42c40ee48b5a49613ca443cf8319b11eae1b587aa90ef034c76a486b86ee21da416c0e308f220b44354843874a0b6c1b148278c9e433240dc3691bb2218a07ec3cd152203f455c472987561ca23c8c377102503f607e90c08e2b0f1c2ad8ff512c1122e2a781c084b70eb432592b715f20dfc45c8645159a096c1ba895b1a9e122c2438ca11a9203443798f668c8b0dfc7b8822521e640b414e883284131ba4044817f033f19140368bc7075a0f1432585c5191e067c0a980bb058e0824413890b0b362d62104c3ad0b8a067c06480bf0176233c104859b17da2d043548097110e3e62271d0ed053e1a7446a420987420e8c0c8854f119e138c2cd836516820d6404b8229049a43f20afc4ef05ee0dfc1ef91c502be093485a417f80da1ba4044864502fe082438a8763a0ca2c6a38ac3a9256e096a375c58504ae0d8a12dcacd11a22c7a104c06d06062c6c1e28dcb041214ec6cf420987be41940c4838504b6418c2c2417f8a9e0ea41e2864b03e60f342b4836b117a1f847ab81fb017602fc064876902aa0b1c6db8293212e1d7402782090dd61c548dd817e8c8b3e9c55a421b87564ad458f408980da1ba404485a322fe0ff41e78763043619145bd8add06fe24243bc8375165d19161e790df06ca0f741fe8375115e2be456683c105ee025c122862509ea191486b88811f5a18140c6801f0d5e0a84710421b8ec60ff4166812d043622d456e836b1035086e3b1836b04351de642183e88ec7168c55a40cb81961d8a2d1c55b078e07b46f9883500fe3fb2044cbc700da168c044906916f60f0417b8791116a0eb42a7859b0b8a2cbc0f18097110202ec09e80fb022a043c7cc801f0d52256c5cf40898ef202243c8d2b715b9022645a80888ef30f2c353c36b21bd168e03689cf0f221a9c3bc855b205e0f1c0cd81ed0b462be23c8ca730f222b722d1c15d0b451a9e3538779a56e2942353c29507520c0c1e5855b078e066c0f68df302ba02ec35388350b4640b456682150ef20ab24e7c06d139e2754539902f16f527560368ab5116f156c81783c703da37cc3538835205a22da3bcc74d0ed61de245bcb410ad20eac1e588b706ea4ad43b48bed0f9e27524e7c3030752273c53985690ab60f1c0f68df30d4e20d48168b2f06ce0f2c71e8769256a1f3c4ea8b9e939f2ad4181855b078e07b46f986a7106a40b44e7836b079638943b487cf0ad2275636f8657207d273e6f980bb13770a541d4836b1c4a1dac3a682ad042a26ea460c37f1181061e0c3811901ba022c09c48c981762322477c115027107a607083c303d205747e288ef0272205c4e5c115003d270614d8de5058208ec09c4187a17641541d08181030e169c0b58fc893774ad45ae48858a9e22124dac3ad079e15743b586f1103715a41d6854f079e15741a281fb1eae1da406481471b6e0fd40fb42338746206a0afc385078a089417b8fa906621a740af82329257003c0eb49218a5a075a41bd0631c45175612286250baa0e1441b48ff80fe007a460c2f7241522de3bc8b40906f044c0869093003d20ce0af8167003d209e11283891bb9205e14e8fc8859317fc16448118a5248023f0d07b07d20f2c57547ab86ea2d023d4c20704121d723bcc37507cd1dce72184de8ebf0df419947298e523fc2365d00b07520dac3654729a122389238bcdf30c5602ec911470b822a40e2383c29b07b249e46f9819b202a052c3d585a88d9736543ed46a58ed2435232dc7a3096d19668d981f68bbf26bc1b389b48b370dd42cd45c5879e45222cdc54f079e22f406480bf09c715747ab87691b6e1f3c0cbd1c7032d12161ce82a121b5092e1df90ef02c21ec40f7406d946e1b8c036421b879e437a10bc7731fc103c650f91bb2305030e1d68cfd07d6122c3b58725033d02262a783cb06d646ec92e88bd1eae1da406480bf1b6e065a03acdd7063101b60368075126628c42638a3e80eb01d485c806d00ea0eec5188a3f13ae02244e080c313f203c41ec8def05360d048de40f1947e281c80587d30fae1f6437b8735212e03ec51f8a0701e236c450940f18e4a19742a78ffb0176122c25f867f145217fc09e809b13cd030e31683b3104e43942848a070e460a4c6e4408980da275c0368a3f00ea37cc06780bb14623e9c4fc862d0ab6022450383d9023633f47698655121a33ec2ff8dbf13cd02261ea85690c5a0a54805865d0e9600543eb8e8d075e12fc07d875502ee284c51482d50f32)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1f3c6db83d7242240241ea909721b205dc35180ad05e245a41b1838115d902b62eb8f950e4e1d6c37c815707620c4c18b8397040616dc34580ad0c3a0b3c14c40c38a9e3e5439187cf1b6e15a43848bcb1f9a309a020c0890082252c37440758bce12d2020c0890312192c1e2804100ea030c58240758312010408680890c960f1403a80c315f101d61e780890c96057c1e2807501870f7c08c8a010332064c0b582c5058e04f401b88e680eb2c542458a508083057c0d1923700822edc5eb8bfd021a2a741d881570a9e278c0f082ab1809010604481890c960f3402080751522030c5f1407582be068c4ef4041879a057c0d192370112192c070886d0b0e0b140a9869b042617240208f4700ea45cc5f683c50c960b1c1d082c5008211d42cc86ab1cd6208487e4075875201d44314189836606249588b04831306240d9c15f036630245db8bd717fa402c3e98725021a4aa454e41b3834648dc0d988131756285c4ea41b383462fc492e91bb0ed206cc6134189821a1d8c5f48c1702be068c29780a9252e06242a781c107962f1a0c4c15f1572146c65d415f81120c6432582a106321b9404483190c9606240af42ff80fe096e294842884530d9c47342099db612d46cf86650cd2082a0cfc64b12b605ac08a842f207e3b6c33286690e59057e0af8c0082ff192c7b880970712138c859415f863202240bf830300da057c12d819f182d05fe04483190c9605fc0c4c851023e00f4472417f845202240368319031205fc1048c008313192c1e281891b964194277853b1b3e418c07c83a307421baa104c209182d05fe5828b1502fe2be2114c31900da025c044864b070a08a423a82ff20661c2c0a080dd02d6106c0c184dd13e6128429685710d561a643678dc28943183c282847088eb1cfc185877684b702247d38b0504b6294218cc08911420c621b6c817003e0d9e03f88ee863302241e286e91e3e01b216cc09704750ade08d89c0854303948be425b80da0f8c3748089162a05fc12d428f81ca36d2086cfa701132e6c41886e518020a844188089078204348bb869b051e405c83282b7079e2ae4354851b1f6a0ddc7c742b79b563082150cb9b05424adc51b42a190621b94600828f85422c6c147810c85430f3c45a8c20851f4c6c2528768821b2e6c41886e5256204346004271839e025c906410d821a068c18c41f98c764052086c06d021a09c404483cf07820a3c15b863303f233cc73c82a105b235b215bc37709410a3e5e08a8306ee437a138c10d00da0eac13840cb8c5e032a138c089106209c45758377228628743f042718c8619b42c9421b86fa0934302828920de4052086c06d056e1da43b58725021a278452881b323090436036883101120adc3b5874d021a18cc1388d310d3e1a7410d855b061640fc125421b856e1da46db821b1cea3082138c06d056e1dac3a682950e2d043647d855b052a022417b83ab10620df40868d310d3e1a74138809b0c1e11c423a828f0d1214bc27b862311c509c6904853303d70ddc6a5410d8782461a044c089173503c6086906c811303c4474808883bb0ecc284408997d203c404481dd07fa2f1a0eec08903ba03c441881eb0c9230041b5827106ce2c6c1d785690aba2f1c8fe876907ba195c92f87f905b23cc21b3d1bb184109c61e78a51150615a41b583af24ba1de48fe87f90ede0e1432b823f0e8e298434482150bf209c20f5c1a306cd022607881a3106207ac82f81891b96419404486491f860c1c05d81371cfe0db44dd8c0086db0e144f9829108ca14b2044cc01011212ba0f5c0f107a607ac1b68c008b4715c4291c7b301a50db658d8557052a0ebc1f587690ed636dc3e7875d0e9a1bc484b900905ea0bcc08281030cc2197c10c88d483d70b340d181ea86cf300418cc089182d07ae60b817f1801077607883c71e3e20c4470871501e2168c0ee8bd715f222dc5d541dd8346405c4188df3202a20d481681dd0b4601fc05d8153078e0ebc5e38295042a0dbc156874f0eb60c6434d8d311a661a1c78e8341189907765a4808916a503c641886e501e20db43ef80f181e207ac0ee83cf16f60ea44fc8369071a27fc3bc885f15b907ae0f580f103ba0d9c5098a910a4636ac08b90c517d90d9e0ee838d0c6607ac07883670a46045c8628637249a46147c18cb68c6f29846d58b5c8a470e3431983ab079e1de431b4367871a18cc418806d13ce1924926836713ed07ae1d580f103ba07ac38a8633071a0f3c3bc852286db2a745c38bd703ba2d2450f836d071a221a3efcb8717ae07745a48a1f0e2a0e346064637959a29444438af88a472b349268af8894309140fcc3cf22fe1fe456e8a5121be2c520eec83118be03c691b863701e103f61ef84ef03f227bc09f40f1906203c45c38bd7143e2edc54e83af02ae03f48328b05055643940ee889b17f90aae2b487230e4e36dc370871d212e2fdc07d8523130103f65eb8a9d02ae0f4c60292ab160a0f7c51340f181e24ac41e7917f01fa0aac5d58aeb150649740ab876910b636dc4f442ab879e277c5bd8af91522389486f87690ae218d45f140fd93fe0f3c8bf883101fa437c3ef864919fa128405d89f7055527fe5bd91bb173d03c603689f91426281c0788e252376275c3b48a3b094b36dc3e78571094918de91b88310c6e27fa513cbd7153a) (ReplayFast.packedGroup 6 0xddc1e3830d0c9245dc8b98ba90942038c8f78c1b20a2103c2e386a11cd61a3441444a1843627ec09a8ae1034e29dc43d83cd0ac600245b090d50ed21b8425d430d843627ec09a8ae11746069c53b83c70a420ddc43d8559175a133c4ba91ef02a60c344168ba8843736c410d44299d2a146483f42738d6e15f2130c3d705ee0dec8b44255899e2f2210dc13504e621ec2518bb31142280c10d8ae9034e29fa10dc3c1079e45dc324855701c647bc828849f02c20ca4837847d08f62ce403390cd0436180c12a8261157e1584591886917e50aae2d08a6484e704d4251887b0aee4c341e091770d3e1a745ca857108f2409a09acc57026907fe392879f04c504d609a81ff2172128a0ffc1ff04e625d409a84cf175909ce139813503fe21ec15589250633133c50442ab86320aac6d4897d09421d043cf87250f3a1f3c214854d1f6a0e3c0f184af817642f2214c4cf15090aae4be8319055610a4250c4cf150a3f4c5e644298f3e1c9453f905716d10c664be852100120c642b09053099e2dba18cc3b509c6002454287f5218a0b7426691e114f509ce251813584e642e40ff8135176509ce3728272855713bc272427383fe04d42bb897713fa21ec155827316c50aae290856120a63b1c53c41ff85564adc15590b9055607fc09a8a0b10f60c645ea91c70fb21e547e99017150d0c6643d84290557315c0ff813505560c643a084a125fe122a250c3190e8212841e984cf048e2a4a250c3190e820f4c37283db848e2a1a155c1ff05560f6c1e984a1124e4bfc341898c894312842678a14894315842678b7d1cba2a4a1edc8ab0556128a1acc3d30d050aae0ff813505560f6c1ac86e513050f6e3728a0a86b31b945b88ebf150d07fe62b81fe848f153410141ff895e128409a824710f6155c37283db06b214244a4883b0fae1d5426489410aea11e40ff8ddb01f60b2c64a840f25d224e2284c6e50a0b133c55b4359848e203c43d424790f60d6449f84cf048e2a7a277c3db06f64b4c82c44e38ab23bec29c81ee89431284257c87b0aee42e41e081190aea062437444a190f61284257854d07a6138c13587b900ae197435487411741138e1e985610a9a09ac27144af801213bc1e985610a9a138c257900e89df2e74267896e89c7414c3dc865d135112be28983d30ac2133c82b8b0f119512860ed82478aea35a412341a98a2a15340d4448b8a2a06a2214c5570ae6046423c8e830f6610bc43b80d317291046072864d215a200a09ad2b102690e5e29089bc86cf02340a143138a2a2aca0c4c557055245da09ac135174e04d44be813503121d04189902f07c615dc1398acf03250c4e0c483e30aee0c4a0c4c189205e0f8c1acc20110f506ce809802c831329fc2ba9071099e2dbc12384c516cd04d60c481351311062609a8973079606243a0855f0a2a04ec0d98a8b0a96064e0c9826283132a342678188836735a40c5c4cf152504d60d9813503160f8c004802d0abe40bc97f83590afa064e0c9879c86b30f8c14c418b957a0f2c81783e30316158419fd2ff027638ac1d589388317062c14cc5150059062e289818b08224b3209ac13505310c666d4887a84bb09744964135855615dc822813485573b1c43d429983660a64155431384e621ea155c5770aea41140fe930d00a6155c23c900f24510a6697f857507960a64004874112621aa485b4299848e21ea0d9c1b3053215dc1558f4e859f0f2c10142aba05e1d041e58d692342080a14cc1b3001215ea139cd690dd106ce0d98273205e468414c8f3a8543158471542999b4a21745c84273836640bc2ba8abd048f155c1e08b9522ee00ac1548237806639ea101c26324921e72100cec7094506ce2bb9065261906661f6876903271f3c3fe41898a9a21741d68da516ea16945be815f8ed61c9444d93248277153464441239d1208da088cfc9139604ea086c0c312bd039e1cd815081871124229845518dd01a603481a0815b349c2258d1681132b744858af880cf023c041801e808302244508089078a010405680c30536216408b83e10dde445c3f882e5024603740b585ef048e019c81188a91c8e3ce2061c0ad2172030a070c0dd2215030e0c486e9015a01040af81a301120f1417b83df21fe44d414e80e70416030c1178d2f0bb23d542f983588187010405683df01120f1417b913502be068c073820b0d3e1a7487f829d0c963e9c16280dd0bb2030c0708f1b1f760cfc7688ef70d1103862f480e081870bdc194816d1eaa030c1ac40e7878a43fc14e83df05ee192c7d38d9f0a7a14ec086822f0bb2080408880e7064a236c1ac410d858a34f406e810c8313010404480ad044a0f1417b83df21fe0df489a8fa9041609344668ee51dee0a22086ce2f03f903862f78688815b01046d880ac8187004c78c40ad82be068c04480410dd235d406180e102be022458d864b015a02ec60b82c51eca1862070c29f0742192c8d4822506fa037487991331c5e082c1268c9e8187057c02080890c960f147b882c701762c6c056c1a30c6602b460b8c01079e22f2056c1a3153a29848b9916704e62ae2020c041191a0222020c0410dca010485c815f015a2f8c5d58bf115f245cc32e8bed1d1a40240bb87d90e6a425c07d905b097e2f72056c15f06e2305c58d808900823e9c55a815f0a9e0a9c0618f950e46)) (q (ReplayFast.packedGroup 6 0x43244de41ad86f60bdc7d38dbf0ab61fd46f9901524363c440d6883e83d727640f584c31fe627420dcc1b905a628e20f5c9d9135a14542cc41b993b2133c48f417f81c2059c29d813522e605fa0d6c5970b0905fe372817f0c0a06b20bfc87b1fe605fa0b3c53b01c2128c0b381b9026a274c2708577059e15342a589bd145a10ac3549179125d06e60b38a1a82df28640b4c54b0405059e25180e10a7604d428b887b078245dc324869f0d3a08a41e581671b5206e40be81690a6e05ba0dcc4750371059e11483cb03e2059c43d822909c215dc29786490a2e44440f5422996020f440f8d0c10e6a1f648e341b98c0a35c43d386fb160243e4564419fa1d2300a0b3c55f09c209ac302857d0f4e1bec2ae8b0081c3038437280e102ce3d8c3a088a110f5059e29d813501c200540b3819f037240bc2618ba115764394392880a8373120c43d419f826a14ec070801502ce067c0dc8c1d17260e1c1da902f03e22ab20dccb9918460e1c1da81b903e3133c4d283b30a9a158c32e883b0b123a343e982f102ee1c943f58270837306e4559419f826a14ec0708015033e059a0dccff31099067e43d819f0a9a158c0dc8f0f09dd06e62a685770bf622fa0cfc3d107163fcc55d8a71052a197441d89e51d19059e590816709862c4a0b3cb210fba0e2c7f98599149d036e211860f08e5015e2628954802b038400a84831ec607c200ac0e10dca0384155819f0a7600541c380db07a208a48d08167056a05dc02b86a30fcd059e1c385130af208cc04c81670371082628e8b8a81b7256c0b29003019e036c3d8875100fe073a00ac2ab033e14ec8178209234200242b1830b189e35ac74a82950a26005480e89968617158c6e884cf0e5e3dec39288988413067c104853a8557067c15580e10dca14ec1e8830b051f144c0298563051e1432185c0531fe60b1c07d8586858f0f442b181f720fe1cd42a687d920162ada155c0e10a761b94155420d841a3b52155c05304130f44104428f91e24012104c209051e26a4150c4c913310a3e26584cf182508262b18632833f038409a8209033d022e04588fe84130824588838712b60ed411483f3074200ac045807f003e034c7e44229870e11e44ad85570b0e0454087801f1066022c0e784fb03b10826372817e833f038429d81350dca05fc0298557033e08241478ade8413067c02985571fe615c423c85870f6604540698ed50ca64b2c2cc8a42833f2c7414a80530b0e03ec2b08ce882ff2c74267895481c30384016830b094614ec09a819f041221ec114854b034640bc150817f0556240c2cd8b568557158c52f831306ea3eaa150cb99205e158c1e5854b075641a41898e2a84530f2c2a5902f149e0eb43ee82a0841303845ff419f81c20c2c60a40e18a7a038429d830b00a6128c104847b12b60f040cf82290e81067e26282ab058e067c28e916d20d22e2a163c54b07a241fc15a80fb02ee20442b1854b0afa1e9c37d931b058e0eb425e8a6a858f152c74342ab8ac60b1c966896f05564c6a163c3d10ac60cfa104c53d01c214ec18584a308f6014c4ad820906da08248d0898f058e3a1c2bcc51d18150b1e0cf80528413158c004898f20ce267a070c30b0a7614f4251847b262e014c5fc85790e820384960819f813200aa070c3d120fe03ec32580e1077a256c0cf820917860b1a2bcca991a8e2e0a29ec1350a76128c185863700a611ec29e895b0af20db632580e1033e0db2114c64b033e038411482c68a7b002429e4637826a2c0223dd02f00a50c2e31b84a3005a0f0432491770d3e1a745ca802b0e760c2c369880c88570f048bb85570c923c9c8f780e30a5e058424f905108fa11ec0338b39219a10ac30184728c77156479f80e31cb118de2ca84a28c6740148f080fb0cae19622cac4790ae20f043248557172a4bec8bb802b0f6600fc34e859500b218be057801e8c47039447584108a7b14f44aa461d9c5604ec73b46058a9a29322f9c65d0e6d175e1d6854d1d0d169608784b28b33153445f45938a9a2ada2c3c5710aae233a2bccad9149a41a458845738ae240322aec3cb09e60fb41bb89c68a7b2b6441c8a4c8a77086c5d345099f0e098a186c8830c8d059e0b3810f125508ce29491a68437086c09a823315d214243728515178a0c3428e8513070e256c5dd91a702ce108c379810f206d142681785390efd13be2be879d1b6e0f543f290b68467086c09a823315d214245d9895b0a2614745dd84ef0a72258c0b2818512363e02277c51d1776144c277902f013229fc1bf819103aa054c6d18f570a671c8c35d913e89df158c00484ef05571b843b44233826a08cc574821b055640bc29c44ef8b422da2155cbb3043640bc1e682030ac60f342774233894604d4574821b0ac62ecc81785390afa1e74155853b0c960f041bf82330a6514ee10d8563079a04ec1e6902f0a72158c2be87a70df613cc53242ab8a72002415545398a9a29fa155c3cd0ac615f43d386fb02760aaa299c19f058d142628a8bc489df04ec540430d9792133c4be421b84360c345d4821b13f604d48b98ae0861b086c4fd852110f60c3409a8ae107aa13bc7f98a770a9a10a2277c21b13f604d4570887b0aae14842b1800912ea2d848298a7709c711e42b88578894315641e389ce861b086c4fd813515c22e8c0d38a7710f6) (ReplayFast.packedGroup 6 0x3c41578107075a0f342b1812d06120c2c1368bc8861724441d6854d079a158c166830b0ed21dac6db87251b4207dc0f0866b03c50c2e83d83ff06ca2d6c2a183a31efd0c2607882af020e0eb42a683cd0ac604b42d087690ed621246db872502b205546d081f703c61bc46c083f48007013c26a87870e0a1c4c00141078226041c5bb42f58a2a2f9a083c3ad0ac6068c0898beb1b02041a0e9c3ad0a9a0f342b18baf056a15f41b281770f3e1c940e981e0855f032c0788103879a158c1df8a6f0b421da46db87cf1b42442436f81770d46195c635842a81e3040c15782f301e2315c56c8b1120d20f3c5748fb718be2b22078cc5701e10bce62b8a4c855f040c62b82af163a2b646c58b10855f315c52982198986292a081cc570226040c1858a4d075a2bd42b083cf15b20864574826da6360a543b4876b10921d743e7874d06121b7c4a988d48433481c2b887dc82070c2c62b83b5161640143ee40f182262bd2065cc570a2609b48d0838701962c042b1857d0f3e1c941ed40cb870e09b48d0851318ae044c54b8a8714d2212c52383af0ac615f43cf874d01e229e414a83d1056a41fc0278103221e4a1c330865f05ea0bcc10c82af01960ab2078c38704da144c8d08c57148e0f543dc865701e10f6e5c1839fa1ca2fe21c3c26d2342144c1f08563079a15f43d386fb0c620e1a078cd6d07ba03c2136c51318ae0e7c13688530ac215f43ce879f0f9e1c941ed8b0120120f5432b840111363fea200c8531e6210021edc11317a509b6289839f070e0f6c1e6857704da11d63b4863084db19243e790090cae3cc425a826d0e750f6e62b8605075215841e78c6c873f144c0968c5707b60e7c42985610afa1e743cf8db70e4a2c041ea8475076208c47fd87a9180600a40aa88bf063511d61ea88530a2610a4200c20315350e7e28983e10ac610042a6857d0f3e1c941cf44018ac6144c200859314de13242d08aa30ed21b84215d1bb156510061d48e8687c3144c185cc570c0a0c2a1edc11318ae144c1c38aef10a60f543dc86571e620f6c5ea43878a26315c1df854d0616158c2be879f0e4a0e1a1dfc11315190e7e3ba8ffa870f1dd4992436d8ffa2dc21add16502690b4e8dd8968830324f48dd893e81cf46bc07381811e12169a073c3e109da07f40ae8e550a82039a167d1bb182909ce832802c84a70b4c53741138606044c09a8253059e04c48178a4c84a70b3c181811301c2086c0988273205e094c4298a6f26361ed43b443138202479a169c853107a2512139c30302260f0416780e109c204c4817838706261b9417b83d71fb209cc2a485932436297434d86a922d217fc3e086c484e70c0c07083d705ee13841898131070e157c13942cf8a9a0c0c08980e10916086a129c303022603840dc821a83b315340dcc3d1040506461c483bf05ee18945cb8f3d0e1a007a05bc8c7016d044e098902f1c0a044c56c8113037206440eac5151731064608981b904120f04098895b05ee0dfc79e82d3172e06440ea801e83730db453781139c0a076452682cf1c0a076430283f304a6144c70283f302621f744ad83cf0e5625540898b1121ca437c39187cf0d764422089c3c10c9209c42ab917703721a74089824f01a61d94344849f0416179c1cf42539c0a094c1ad85610afa1e7c39290e5079e080c589435b82620f041bf82d321021a7417b91c907ba0644338890e84a70f04098827122ee1a74127876504160bdc1bf83dd04a60d6a1f9c6e516010ed62648b1c86b738541ad437b879a439429990de86db0f542a6836d0261041e097854d079a158c27988490ed21dac6db87251b4207dc2e8804f028e031c05e815b020e1c14387436da16e0ad435181770801076648481d886171584185433f8b421da42b88563099618d43708aa0863748441fa909683b304c40ec83c106350c862be84cf0b250c6e17b837f05a64832187c51324024b6a185c3cf0c390a96629831b15ad07660ec837f0261076609882a503b20f04169c2f71e7a2e5c41942a5854a0b3e09883dd1bda128a152c57702620bdc79e83c1172e20cc0e788a31e3647240c8869d1e6a14b41ee920f121d0a3e97a83071d9509862058e03061d0756294809303a905fe5158990826304c41818dd302cd05d63dc90b720fe491415a4161922e080a098c87b026205fc965828f04d504c609882cf0606059c1e086e522ee09c434e824f0eca082c0ba8a1b04c2058451a83cd048e26f20bac595059d05860bf830302ce26b430290cf02ea1a8c1b283dd213904c6290832122e60b3c181816702620b4c1528f2502c20b9a169c321059e069c8b98595156504c618582cf0606059c09883bf1e4a2ffc8bb82710c860f7417b869d06520b4c487413186420f5418582cf0606059c4298649056a1ee485b81770cae1a8c3b2813121990c8619f82cf0606059c13883bf22ee1a7412782619e4a0c8419491f904c10cfe185817f0c0a2c041e785611762224c73b428f87aa0a3a185c6e5059d0b4e3568e1e859f15dc27c42ab82364012138c58d0b1e209a130c5591d021e62119c4431b1d08a601b8c5483e30ecc2a681e083d7181c306802283730f0432491770d3e1a74127876505d21a242f4820a835b0a6c1de908482ff0c0c702816782fe059c070853b026a1b9427081b9035a07ac13582610f3a))) (q (q (ReplayFast.packedGroup 6 0x158447d90151be620d403f81110a2605fc28e8c0e82ff37cc80a883500fe11bc032890082bf044c049817f18ae000c0788561202a37cc41a807f02bd05fe2a591bb17bd057e1d5851502230f342bb92bb056a083c07d817706ca240449040f18ac2245c3ee857d0f4e1bec0c9925d15ed024e0898003012603c4251899302fe057c088802d04c61aa428a88651f32107407d81011dfe2eca0afc17f0126057a088c3c722ee19242ac8479022212ec20692f482ff315c0788b0082bf0f543ce8db70f9e425c8048fb501f6195c798802c82470e1414640f181e2315c0498ad9079a158c00183c70946048c3b48db70f9e07dc07d81890ae219bc0164123a0960412088c4790fed03c604980f10222158c1e685a10ed236dc0fb80fb0f9e312c42b4111805a16847ac876881e3024c0018c5702262bd41e384790ab215dc374864922ee3fbc2e387f7005a0dac0cc40b78ac20f3c1074093800642bc1ce901102ba46bc0718fc902221fbc31d40038006024c05b812301e2315c0c580fb07b63cdc39140f1824602dc049800301f6046c078856302be0f6a091c123016e024c00180f101f605fa078c09301e105fe2ab86490a9a0f5484b8f9920fe1cbc39a86a30a264b0496c8b830e4a1f642e890090176195c24f849d0d12116c75941238126300c0498b830126133c4c98c570006024c07d811b0245057e3918db703ee0f445d941238ac2048c1ea81f70e661d5464a8bb2824717cc57140b79532024e00180fb01260eb405b8563079a45140fb40b798ae2b6405b80930a9a315c1e7872b12a902de00180b70ac603ec1e681f71b6e1da498d8631020902de05b80f598ae2b6205bcc57012602dc001811b02460f3c07a86308247044c5688af320d214ea07ac76b0e4a100a05bc0b70126153462b8113079e03d459d8ad081eb02dc049854d02be4c6a05bc0930006315c56c811b01f6315c05b925d0ed21dc43a98795163a153407d8ae904c60f2c14a82d71632195c8f084c9161502de2a68c5702262bec29d83cb052a4c6c3b487710ea61e5413182d715ee195c8f084c915e1024e00180fb02260bcc2b183cd03ee36dc3b485a10c62299a001c003016e06040498969098a2e02049cc57000602dc091818101ea044c0c5817f0182321c7b084c518522f4404e8093168608d4446417f8ac615340bf87230e4a1f3c3cf857d0a26111c33788c70059062e40e894e830302dc5c18c57016e1584091854d000606040c5904720a61c941fc82988317000c05b8992830315844a7905309962bf48028298824702dc001893f0246131454b412398ae02dc5238113000624fc0c081231b8a29e2091c47914d22a1c3368edf2082048a0c0c0b700062a7c267893e8247295c083c123252502de0c080b718ae41c405ec12f15b102de0c0854d0006041c2b181e3022602f44b381d30afa144c4b680b705a6269205ec00303c6041c0c08113017a15344c3818b21c9078e083818100060eb42a681e28317158c39187251b6e1f3c3cf83f91b4244240c5857c83c70f3474383eb0ed236dc3e786351b4244242b8818b89ce269205ec3cd0ac60eb42a68e8710920fac05e815902aa1da43b58db70f521c946d081f707ea4c92083c003020d06060018c570316060407a81e3042213145364211898a468415741e3854a32420c0c18b0006250c0898c57126e12f44a08181005a14a4463418b8422158c0f180030226062c1848a670752419c532887303e10c260c582110ac6078c00183ab0b42419c3b487cf061218d42b881f0861314ec43987fd00590abe2b183ab079a38ac2d087691b6e36843e79109067e0aba0c5c1e30316133c53a418b8422158c0f180030b421dc43ca818b237600b4802916d06410abe273802c8317044c0c5421198ae290c0898a45000615841e784f30ed21f3c36f86571e6207c68dd802c83c7315c00189370ac6044c108893d030200b41b58ee11e61041e62b8954818f158c2a6857d117e031a081cf1506563aaa063c79d1b6e48443cf87250a9a0ecc0f885d1018e051c065cdb707aa1ea418d40038196000c078810315322e0c0838bf9073e1c8c6db87cf097a2fd4463921121b2139c5ff41078a2a2ffc083900517e9041e21a92c08207000c078856310a6032c089857d0f3e1c945e98a9917063fec1cf80bb07f62d1495682151a6903c662b8b008007032c07881070206000c08283ad0a9a0f342b1836b041e225404c8208820b044c5bb400382060f3415785d7000602f4082812d03460dec1e68308820b1a9c5df40038bae19d41e6812d0346120c05e91bb0c6214740018768817b0eb42a683cd0ac64c6c2e287691092078c6db87cf0f5205640aa80bd1b4207dc36e84e7020a00143e5430988ea0b3433a83cd0ac636dc3e78da10dba139c28e8002855f040c08982af17be41a4457853a855f040c1d6854d0b8a226c0f140039b6e000a136c56318d9000e1e685631b42000c0fb41d3879a3632083c10703a62e742618b9083a703c408391a103a609b41e682af0d4e3062157c3ad0b42362c3b587250992078c4648c0a84db044c136891916e909b60898beb1b162f7a0e9cab709862aaa083c0f101960abc0e9810704da0eb42a683cd06121c8c3b481e30fda02ec1fd8b2a86130f342b18db70f9e368488486df09ce195c7988b9884db) (ReplayFast.packedGroup 6 0x3ec32b8f310a5d06e697f81b885a706642ab80150c920b4c69890631b52000c93f929f05ae13842c28f7485af2134154c5710551066643d81992342000c0dcc5090e810666004884d07aa06641898963040506661ea9225040503861e981990005005600a80e116390666101874081c3133c4aa80158372066407083d1002a3f44150c7350fb23ed200ac9a90372133c18180150332130c32e8e8d02ee267c08985771bc21ba434e918d1c821f9a0dcc2a11792133c0dc42a183720b5c8e182a11fa21cd43ec90090cae0f442c984cb1826478430942a183721eb42898fd10e6a1f648e183d10ac60a8446582f30ff6308a179c51714710a8600185150e8106e64be81b9131107de97f820283730b5c0dc89a907a2158c7e687d90e6a07dc07d89a5200a0a820dcc2d707a206e410192ff054a45cc49a41b989c20f442b18fcd0cba1f4c3eb87db1d1a1d5437d817702fa06e497f82a51b52248c14a928726360b541788929047e0f5c1b1874319fd0b5e16b830d0012040426291c31f321aa460e42d785ae0c3212ec17f04b90b5e91283d10012080c4d242d39b52044a167cddf00050ad60a68170855f327452642a59b52000a14cc9b710122862004c0530012000a146c741000509b67f980be843704c449342198bd20d7a108c0c1111907a697c91d283a3155c5ca847903c6168a0cbc11b10e5062e0ab8a98822f0da40e840fd81ca194c1e28de481e3045c07e40db81b603c40c581d322e62bd20c5c0bf01e20d6a09dc5170abe15f43d386fb193a23647d28a4681e31b940788111a02e02fa078c0db193a03c207ad1732376291a078d1bb1531036e37280db000a04c450740dba56202fc00291bb0a2a273435483d5216e19242a68f3f136d03467c980be8193224469c40bf800a21ea055c3a91b01021e8dd89fc80570064146400580061f4425186e501560f540028099017e00ac5e980870156001404c854d075a227c1ba8e870a260bd406d8b3c817f02ac1ea8087000a000c04c854d017e080c5ff85290846466428384730b7e1364301873e817f0dac44f40ab8dca001404c80ab01e200ac57a40ab800600140c38b01000622840c380870762192c04c854d06d60f3c1a2811101760b147b2919b1631024e2b183cd0125001600280298fa2000a002c4a30006252c372802901ea000c04384111be2153410180e1161600145e783ad031500165858df117ea302c2a68203075a15841b5925d068a3d5c0fd92c7016e1da405f80c902aa013c3e587a9000900a6001894b0dca00a400184110a3a14ec043854d0ac20f4c10180e1027612f45e840298006061c043812d0a3a0ec42a681a30ac215f43ce879f0f4e36dc3e787250df63fec118925d0052055458083d5212e484437880ab032e0fd2043c00303d2021a049c36b258d021e13680030132050c06e80d10422021c0c380e5120203ec0498a4b23ce2ab2049c54b043209b404c8003120203ec0c3894b028603740688211010e024c3e88a9881270a6415292bb0436024a152c02b14890a661e7856107520dac9638a4c851b0e2441988ac84db000c10c81871296188c1468a4915423e6c2a5826d14b24acc07d916d20fd09b61468003030e29243e88a9522da09b2146c0030432188c0c384bd262a292c1468a5b256603ec14c86e5152d0a668d092ba851b000c10c81870c46292c13687d1152d09b61ba8cf9120a33cc07d88d284b706044e5421980061f4410c408789b6021a10dc51501c1086610c81e90005086610c8a9f0006130c4508a9684332adc10c825b0006158c1d4821b1142130c6c08a7c84b7130c00188a12562292a10dcc8d0005086610c83cd04b62a4c00188a11562152c10d820301c1096e261800311422aaa10cc0f114a6000c45082188437374c001421191d620940b5420f8746391a104c50d241106b606e81ac802b138400a41e3822a15ca0eac53b1755074e0d1813082cf0c0c0b340e1860603820ccc30304350606068881682ff068c43d415f8ae2370a082c3c5066d03d60c3800281e30ff409a4093a3ce2a3a018c6a32079000e47480030062024c5fc84c51325015e3378b008007000c80a8df3106a015c0188825097a2fd202bc03101262fe2018c0f100ae00c4262896e81e300c40498b9080af000c02b83cd0ac600c40498b910a9603c41d480f502fe082463640f587520f342b181d518d903c6018810480af03d4018c0570ac600c42a580f10302044c0cc83ab02be412c1e687691b6e07dc07d8da102ee1f3c289836b23fa442432b8d06833313144c44057830200c462b80568303000c01880f10126044c80a8df3106a06041e6817f033218c421783430ed106662a583ab03172f6c28e8e868303000c07880310126315c0bf84bd161505fe80a8df3106a01fc47d825a806300c40bf83cd01e2024c0898bdf0302489431887690686108c94e418182262f7c0af83cd0ac60eac1b588d703f6267c0fb817701f60c3a018c003202a37cc41a807f012623ec0bf856302261c5407883ab03460bfc2bc8bdf03020d940e581fb19be31146898215089a00c20c0cc0b06d630fc2268d0482ff024c62b8b108223157c088415f87560f3413640f181e2024c08984c5059e2f7a078c0f1005a024c91281928223145463640f198ae0eac049811301e2057c049908f0006)) (q (ReplayFast.packedGroup 6 0x45e1e784f324ba27b2004c0f50156014c0968009109a04461e781312376080c2a58a0c81eb02ac07a86e5143503d607a80ab147103d6267805281c3381400a40ab802a000c2ad83c3015621446cf811f0b92035405c40ab8156005205ec3c3017902e614d83dd1c42093c05c40bd824219b405cc3dd067a3492055c0030242156c2bb8c9302c6049c17586e880a70444029821b002a000c04380b91f9602ac3ce8515244a4342055c0150f9e374c337894c80a702f407a80bd00a61b940554053802a19b404389a500a603462b88f31024e05a2055c0bd060602ac00a866d078e156c001864b1b3e0a6c93380f8817b15dc05e826d0dd102f600a84a31c0a02f4043892e817b02f4152892e817b4894131879d0f9e02f4001866f123d02f600a83d90536497c115891e815746ec4944087800600143a04015802a1b9405e401581a206a40bf8087017a02ac00a813501c207440c440d18352045c043c015010e05fc76380bc810f00546fb801501a20b3c05e819f002a04d40558086817b05bc05e41178156005409a8c9d14fd02f600a80bd217202ac4be40e1976a2a041e78166817b02ac12a8199015614e40708015026a045c0e0811902fe02f45e241c192ee24ec1e781c0822f02ac29c8015026a32746b8811714f1066600a80e102fe203c25140e1802a02ac070819918ae0c620d4c01518ae02ac5014199802a42e40558c5712490386070816f899e02ac5e440e18156005409a80e125620b4a070c0ab002a038400280bf023202f450240e181560a3449240ab82de1b9400a80ab02fe05bc40780e10ac20664290832083330054055817f02de203c09a879d0f3e1f3c392883b0c122ada0b7c0ab01c204b40b7817f002a062405580e1025a05bc2b08015026a0664190851704e506663ce879f0f4e1f3c39286fb107618247d28a9e82df02ac0bf8201002905a6762855908f21ecc21685471226136410640e181c21b94055817f07a6005409a816902de326c32b88570fa61f6c39286fb0c123e9454c416f82d20384055817f031200520b4c0e1015605fc763801481c302ac2b08015026a4374055817f002a128c40790b925fe0d644a440ab82d21b9407080ab099e28e2070cc57002902ae0b480ab002a04d485c80e1123a0ec497f8303210e078439187cf10761b9449a40e1815605a400a90b925fe03820b4c19902d206a40b78015026a15841d48d81025a02ac0c48a3882df005409a819902d205ba0d4c0ab033204b40b48015098a133c50c8a21031315d46b49239246606220b4c0ab033205a40018db9002905a609680030e82005409a91bb025a000c3a083d3048e05a454b4199815606642b08015026a06a40ec83a903ca326c32b836b23f907962b08015026a0ea46c080ab07a6247497f89351ad22e5449180bb052a07941a241d9a56224a20d4c3d3017e002412989a483330f4c00281f7000502ae00a8df7015600541678561026a06641d48d811d8e28e20ccc2cf143502ae00a82cf015604d40b7c12d001200b41e991bb02dd02ae00a8df7002a03440cc80ab033f2134763800883330f4c00a92b101560b3c76382528157158400a813503320a9449480ab12690666167825c82cf15340e040bd83a2161a00ac0bd15d2066405e8015000a059c0cf8605149a2bd41e9860903821c8c3e7883b07e62c720cfc0bd002a00140b38af5017e038c136856116022e541d48d811639066605e801502c300144e940bd817a14ec2b1816121ba005405e816107aa066453f80bf09422f120ccc53b20c221fc29c826d1765058605e8015000a280a05ec015017a05840cc819f034e036c05f86e503a22ffa0cfc0db017e00140e88a348333076405f85570a9a00140b384790332067c1fc81e30ae2161c39287b301f6043c7ca80d3003e0b1c703851f081e2f6a0cfcbe70c121c8c3e7900b1845066605f8005146a161c07d90970e6a1f648058a3882c302f400a8161017e036c0e88ab282c302f400a800502c206645598571017e078c23c85570b0e1ecc07d810f01a60b1c00f8e070a3e103c5514199817e00144e189bf107622842c387d7136203ec3aa8c9482c326f446c817d1872164a05ec015017a03d63c980be817b09b40028167017e02f407a84a117ce158c1d48d81184503d613680bd017e12845ff40bd800a02f407a887f02fa3a3432e8bea81eb02fc00280f507520eac45089ec81eb158c6c08a38817b286c95787350fb2067a00ac19915d20054372801503320584154816707a60bd42b081a9017a21ec01680f525961534829861d15a503d652389ad148a290c17983ab06d23b8205ec2f501ea153417f872b01790bfe4e68c9d15dd06a63a081a901eb26b407a8a4485eb4bfc49b891f129a1b940e0894e8553000c3a0816103320f4c302820283ef07dc3a0416182c221ec17a884d02c200542ac8167078e45dc80a8b5505510bd60b084e10af505860cc80031b52000c1e981610e810bce91c8f3085af06341c2903c85a746ec4bb425382fe05a449641b9a3c228920ccc01503320b4c0dc82f300061b941ea856304a614e416b802d0ae218d44ac90ca84a7000c2b18fd106261cd401687d905ea1eb42a6825285eb144c63042f387aa1d0418982d78a72080a0dcc1990aee0b4c1ea92ff0372044c00190870152403c83f87b91966) (q (ReplayFast.packedGroup 6 0x2d32073c715052103866f983c70ab6201486d80b309310276004884d0a5240540708009109a039c04e806319e503c603186cd0006343466c84d11a09039e6f9819b202a057437980b30a52156c0eb850108e503860e39258803700a405e83cf07d21dac3a687590186000c5c78bdd00362d3206dc8a51a1221c2061c10d0186115c2268d8881971a8426c868d1d91032604e8e3e817f018c144834f1aa502260018088817b000c946406380061eac5eb836f169100c61158031024a3f140098063060a018c14d8031024a0f7484c406380623d7c004884d0a4e04940c78555078636a43718e0d1cda241c2a2842f1f3e1afc4868e7305da018c02c8cf504ca33dc67d8c3d048233e2018c031017a1ba2018c0030052021c80a815d1be616a4004884d08da377c5e38003163610bc0808343120a1da41b2800322ce412c0ea8b41020200c47cc4009817e032c0048191118102fe05f86e701e202fc0708da90012039c0648df30e2a03d456883ab256a0dd406d8ac081eb03846d480f10e2a02fc6f980c90cde1f6c37d80db0b42459c59240f181922f4a070c0e101e202fc2aa84e1078e40546f9880521b6057490a80b30ada151c96b84b281e3032405f8989001203c480080be81e304940098fc5060a15541e181ed03920c8a070c7f3017d032606486e7017d032605f86e32376300c06580bf170637cc38a86a901b62d1410a80c91a51036e00484e10c4a0e1406d8913010a3cf495388890245036e0048625078e0f742aa84e1090a436c71080b309be41ca065c0bf0012049412883dd0536049c17240bf845602fa063c3cf07ed02fe00486e9202a066c0ae82e6802b0f3c10b4009802a02fc80c8ba700123e7405f4009818e02fc2aa9019002a138418990151be60574371800915f6131c57940c7817e406400a8988817f000c00a80bf03aa00844bf40bf98ae0054817800313160c4c57c402180060082055c00317d1005662b8014812721d426f4015a37600543728015012602ac2ac8efb02ba37ec27080088157000c0558bc6816f1a3c26f40ab80062c6c1898086812700543738003010e2f1c0018b1b0006307c00184c71849021e00189a6802b005402bc6e30053000c60040159602264c60191c31765002623c856d0a8e1dcc74f4005890237d2001c0030226374c00a400380121b940018009002a015c0658029000a217c06d889317a9001600a80290006002406d8057000a217c5084057802a002400180bf0052001406580db032e2bdc50881a717a900260048003017e03c400a4009801200a457a400980ae002400180bf00520054043851f01e9021e02b80cb0a9a0f5405b800280af032c2a6800911b2000c05f812d005200545f780fd16f214840634009800600140148a0e8007000c37280928007024c06580ab010e00a400180e1022200b40bf800900ae0052088c5610052145c7e990530f3a1f3c1b640e1941641c44f640ab819615340018093005200543a080ab0326153450588d915960bfa055c741000600a40bf81111415021e06580030052086c44989828007032c2a6808703fe00540018093023e02ec065854d0156021a065c00900522a32055c8550405024e01480ab131100a60148119022e1b94049802901961d040708121002a15dc8078c990412415c26786db0e462ef458e4121934a133c7874117822e00a408cc0bf000a00542bb826b0556082208bc09301c200a4964900f04d604bc83292ca8127024c01440e18196021c0148009072d032e28a802881271454043402980520054166812d0ac2024c2a683b10afa1e743cf87251ff608c40ac81550196182495881608127038400a8029000a00242bb80a9022e024c08c885f17b214bc659411980122932049c093002a00a405f83bb0012155c07e90211fee29bc9498a5c816f10a405f4093822e00a400a809310be0482049c1170052038405f8093005200140048605016e291a049c1210ac20dc409883a90232024a098c009153104860048ab2822f00a407080bf002a45cc0788009055d03860148005001226f202bc66d05e500a62b080290012015c043811701c20f8c1d480b7005a41944de860506d2351408cc51923f9045e3a08087001215342be879f0e4a1824118908720a627d2070c00901c2214c08c92fe81c3015c070811702331b9408c41178ac215f43d0871d010e002400a802d136e41940c58b0111760f540ba824514ad0386004894480af46ec02b40b7879e0ea40048015219e02dc3dc86a306ca0da443c85de80af1584014805701c232744978a1b20a6045c4fa40e180ae03843728009128a04660048504822f0eec00a829b1fb249b2070c009002a214c4db8e050275015e27085610052002400a800300ae0f1414d865310a615f43cf872501c236cc7fd40e18012005401484e11532015e1dd800305363784329906301f23c8c2c2858b0d4100a602b91bb0052015e043887a8053015c0148009234215842be879d0f9e03840bf866f13a5015e00491a10ac215f43cf87250f3a1f3c0bf801513260a648a3805681eb0aac5ed40d188f2399a055c4cf17d5014e33680d0801300242908053001215dc0d18e1a80a700240bf855903a6068c271400980a602ac09880f5002a04b40048fcb022e132c3b487cf079e04643fe884c8233158436f86570371) (ReplayFast.packedGroup 6 0x459c1b6437b82ca3e740b286e7152a26e4809906515490dbe0b2856b1f4643821b6ca89121229621b1c6172301059e7f780eb05490486020812082c3059c0c983ad02c1059e1d483b102cd0d760c58df714dd03360d48df702c1031606680c51bee06e21a9c3a906a50d6e1b88bea86b31764748801e86a7030445c42f5997a19f465f42f3850a185a119c2f304660bd463b434f811a3dca1a2c2911f9e0a1a19fc59111650cf608d813e866f09a466c432b8dce010211ac5530081076611a8e8902c700dc0a141598aa211e483940cd82c60764066815882c7031406081628643176c749431b97d6055c55b43198826427c6de4313879e0f4c092430fa05e006a0e8d17103a10c36327863c820711e408192fa86170df48034309902626d2183ca5714aa1e4452042ff85fe35fc33e8d7885ff19e433d8d7685eb0bcc2208c8085e708cc229843f18f108ce22b845504650bb633c8d2685d30ef498442e790c23ada172c4650c2d044e054811285a7333462481a519690b3e1678ce50b6a336a167c5b90b6e3462165cccb0912322a163c531014a10bc824903e8587474475a42af89ee4b5a09cc13918450aae2e3884085530f1431f8f2a854b3f0420a85dd1dc50a8629f8ef4851b2a7c55d8139825a0a841468567079a0eb43548fb522e600547cc87d30fb228e41b2837501f61c9439a8b5b2422025c0bb81cf22f604e2146c04105520a9414689d91b56294a146c12d05190aa67ce8b1c854b04b40ed82a1851e01048dd8beb156e0a6680c8fbf00d90a3e4d48041051a26a41478fb306ee40540a9886b15be0eac95a428f94a60f341508e74851b4ac44d4426f8dfa14d44bd426d89b605c20c7c90904de063c136896684df091408d8f7f05d20e8c32b854320120d946e3418fa18e1da426684bf031e3a744b6426d84da09bc1e68bbd022e1da401080bd07d509be5948909048a2dcc1d483690ff109b61f181b284d70ddc95a41178a4a045a131d2dd20fa3382106c4790ada1efc19584b683ef15442318f8483cb4be477487be835f146c363419f8aa23fba09dcd0d189206bc65a41318052079409d813106d600840cb413b805204ec1b580aa827740bc014802102b20eb41ba813b079e315c0cf8569121208346c081f704c6063c98d90690ed207643e786351f6a15c44d242638c9619120f2c37706e2064c020802103c909761de83a51baa3aec06e824e84ab0504385802b04b5094e7558ee91e29093e1cd915a848f11342d84241878243fc1ef856f0aa60bdc2cf85970c42189c35791510a8e1e6c26f835d1f76004c1be82568007000c94b406d800601b2102c003040908c600185e08437000c4eb4217800627e2106c00312fd08260018b6c8407000c57542018006281a0ffc00309a507de00189aa83cb000c4ca41d9800626820ebc00309ad074e0018c1083a3000c60b41c780062c6a0e0c003146d06fe0018bc6837b000c52841b980062c520d4c00315f1069e0018b04833f000c4ab41998006287a0cbc0031425064e0018bd68323000c514418f800625c20c5c00315b906260018b86830f000c5cd41858006279a0bfc003168105d60018b3682df000c597416980062b320b3c003153905960018aa682c7000c557416180062a420aec00315690566001894682ab000c5ac413b8006259209ac003169904c60018932825f000c5e0412780062f2a092c003176d048e0018c248243000c4cd411f876621ba08cc5531f41045e2b488f682270e344118745195d0446057813724a504362aa878d003503f6292856b1fa903d640f84990732108416540f180be10ca042c12d006200241c4812b02ca213417c90031f8a03542d48751010a073a073c7a501c3129c27b40db8aaa43ba020c0030081032e2a88d9a813b000c0208f9d019602741e780db15662c641b587c321be1da474e8c1481b72bdc54786e317de362c2d088c517c1032e468809d817e0274065818717d6036c57b8a8f214e15a46c08ba90586175459f40db800601042a98beb11423d2464680db1cc22a2a06dc565075a36045d340cb830e46ec6118c8d1632032c32e8bc4819715a41b58f28813b02745bb40c980063aa402040bf80061b8c020409da3762e62031c063102a1af46bd86bb1b39018e34d86b30d7a365c3608d7c80370024426901f0036018c004884d202a07240de890d013a1a1c0658d30813b243406480da80c7006c0318d310d0e1ba2031c01b121a066c0318eb70012213436686a109b21a3404e80bf030a0c1c28540bf8012213400d890d00c63be40188df3078e156c402826e813b006c0319063121a1a8434686150d9a066c75b901502ba00c438a8df3001221340e581bf050e0384489806b051d018e004884d0a52006c48686e90d0e180c1f78d31004613643468e8a8037405403181c7039602743c18df3017600c41e380bf0dd245dc34d8365070a006a05fd01500c6071c0e5809d0f0637cc0188715078e156c86d80b1070a0d040618003189a2d32031c09d0f0637cc0cd80310e2a0f1c07386e90cea02fc03180a300be48548bb884701e102fe80a80e7039205740cd80310e2a37cc1e38085003e02c405f8cf281cf0024426835300122134018901502ba02743c1819b0e2a37cc2ad81bf01ce018c07a8c6709fa13dc059801f00d60d7a07ac00319c2))))) (q (q (q (ReplayFast.packedGroup 6 0x8147d9825b02d6209403a814101020174113c38d04be044a03acef900ea1842102c0410d9a0aec15f863f0ada08d41e280131c920a8c811836d0082228403686e71f6608d42128e35191a081409081eb071a098c089420580da335c04d846b071a09a4089409d8ca2079402086e7030222847d986e3046a0f147a48fa104ba01fc366801f18b6027402484bf17f1016e15f80410dce06047d986e3046a0f14102805b1f421b3403f801f18b60274601407f80fe1b0a02dc8a100da081402086e318320afc3738fb300b604140e9cbeb06360aaa082c6cd05d1016e020825102d6096c450806d040a0aec15f865103ca15b437381811f661b8c11a83c503a640fc21780491df20484113808100b60c6c71a82c71cf20412128c8a100da081402086e318320afc3738fb3046a0f143668c5b17d60c6c128886105570a342a78c0306d23d5a151c30124c20d5434a42518ada39241b6423396be3d6a102c8a1008208d437181e50ca20afc315825d00da09440a98c19057602ec37381811f660f1471a85130d9a0a342a781df0e4e1c74102806f022206ec1bc853106ca44c4033882302960cca102c1530ada3ecc09682a70282096c0a6814b0a8e1e2c23b82330ffe075c3c480a91c260c0c1998223068233741028cd484bb3d2471a81cb03920d140a0861704b634ec0904251857601040c08fb3046a3e84054816d15860be412e83c9008222843718c19057e02ec7d983c500821b9c3668333156e300c1b288bc83cb22840f28651083508ce2a7848d03bd07d633d8d5083cb0f1402088a11cb621020eecec10556105a0d0c00700161ef40d041d380ce17320dbcde70a22136c12d41958082040a0c8c2350aa6040a0c7c5c31c89059e02080868157008405541659882110c6884135879a1c7a095c47304660122090c47108760122081c021010d03fe05d8728818b02ec6fd80c4814f19ec67f4049814e01245fa40a78dce04841dd812d11d206447ec8135014e1eea074d0df07260772024c1d300921b8c60940d783ee3b540f290a2818f194c1e281672179012602482590cea0d8a024c049018e257406b84c71695035e02480c7079e074c1f180d7158a04a459980e916520eac2798d810ed215943a9802d0e923252074c0c703a6035c562812916660f3c6d48165075a0fac6c0876b0a6a1c94257932481af031c0e98e9d0ed244b42d08165111e2ca2063c0c701ae059407480ff0ed21f3c585804907c63f9413940ff875a43da074c3ad079e3dac0e940d7818e01241e781d307c636a4095810d01ae470c07f8b6513e23a743b48863031d035e0748da901ae2b52074c0f503a5035e1e784f30ed61d343b48753075619d40e9855102b2035c5728c9501f61e0c08140d788f20f1c3c192f5093618ac05d80e901ae0acc14983dd074a388417e8431061904ae6d48049025625ac4a880ff879e03fc0e9412b878e20bc0e940c7818e01241f1812b00da404c016819520ca25420cac1d3018e06540b283c7105e131c5844195879e464c605412b80920f3c0e983e3021a3e740b2895123262c22063c0490ad2031c0ca91c310263604365898506ee0eb41d582f700da0594095896a832b25e42638bb8818f49a42b483cf07ba242412280c706de1da46db87cf05de07d486c83a32359031e1b2836b018e2dca024c12d06f601240ca81b704a20a8c1588b8906120dd41b58b2912122dca158cc8d05470dec02483ad04a215a46c081b7032a19d40968bb916ca0c241b2837506ee0dac599806d174a025c17b822521da47441a24251836e065402483ad06f64ac41e781d315aa2c241288ae50cba360444283eb0aca1dac3b78553161a1c9437b8fa1191e0b240368153158a055c1858af084a306549588c8d15a906de0ca92b1036e228456a41b783a601241d683cf1ed506561bd80491b16302c0e983cf09e61da49588e9d161501261e7819509e61da43e781d302ca01242aa8fb51c6a405c0368527181d06560e9816500920a647d9855513e238d40e983e30a4e0652024c1d302ca3ecc2aa837b256219d41e7901502a60ddc1c4851300922b542b488130e622d940bb81b707522dcc12589091fd2094430b8b29064a38ea0dbc1d31f660dec9588ad510262d941e7815310fa1c7a024d015202e0e1c1c4851306ee37cc05d815306f64ac409683cf075613cc38f876d00de1c740db8049161218b43948ea515c9012602483cf09e61dac3a687690f9e0eac6f980bb0cea204c482900902f20d0c3d4842d114a0a5c315867705d90a5e15882b3004a0a5c1514389a002074a1c3c1a32086074a1bdcc130dc6074a1b7d07b24ba0eac5b9419596fe2dcc8dd8b8c81ff231427940f59dce15b42aa819508f203d407f419588f2065407f436d8a62160a001c1c1000602aa113c227198a10dc66142278882112c660416582ca0dec52486e7152a0db41138a892376497455287690a4e0dba113c36d06f629240b283d50ad21b8c55486e7152a0dfc1c3890914f6402c6c0865d23861f5c1c883ab12821d5416a8a6b012e089a1c3c1650dc62aa43738a9514b2185c1ba862886db0dec52481650ad21b8c55486e7152a26e41bb881314f60db43b48db70f9e441490890091fc203ec0bb86570d4648ac1b18a5886db0dec52481650dc62aa43738a9506ee204c53d83d510c6) (ReplayFast.packedGroup 6 0x11c4508041002e03747f3806d0dce1b6400b8007078a019c83e804706ca010406e86e3045e0b0412782c31dc902de00b80dd016e04f40238365114201047f3806d0dce08d409086d9045e030c12782a9084a225a05bc04706ca005c450804101ba3f9c03686e7068e1b6203ac78b01c202da023c01701ba011c01a8142808f005c06e80470072050a023c041078a005c06e86e30dce3f9c08282c5049e011c0478075071a1b34114410581ba058a03ac0490c2e01d2061c3c506320124003800b0242030c045c78b01c24b5a03acd050896342a033c0dd035a0ada02dc4bf0091005e02d8017027d01560fa8d0a803b04e4601401784b6010402d8a2303ca15b4373818111423ecc37182351c6a050c289806f00ce005c0a9800f029a07242a3878b00da12a400e807506ca06ec38d87210e4a1f1c04580a700aa21840db80490d46041436440a7814e33ea045c46b05e501d60a18cf31c6a0724036837900ea0ddc5a24075813601240828cfb1d460d7a00ec05b0286010411a8e35002e18040e480670c563ecc054801d0692340c67d86b113b9015660c828d0a9e323c0f08b07180e0e3c955401d80b6050c02082351c6a005c300811b111646dc6818cf30d7233ea00bc04100ce1b3431f805b028608d471a825b023604542b686e7030222847d986e3078a01d40368e490a62026c2358461002e47a425885450f9a329c74c835101160ae408986d9066d005e02082351c6a016c0a1825b00ce01d42b686cd078a3ecc45081810dce045408d8e490a621184235809b05fa01b400e8f79096215143e6834b06aa022c00b8226803b010411a8e3500b6050c12d806700ea1b8c2b681e50ca21b3408d8e490a62118423584350c7e04b418090230bee12a42a38e5309621d0c4718d0302220b2c02a801d192d015602a87811bfe34046568f0319e90446677823119ed01d602086cd028608d471a811b0386073403a81cd03863d241b080e706bd022e58b8dd480eb01042b686e3078a420417e87cd05b2498c2a282c1204612c41d085ef1fb9019e020805b028608d471a81e511421b8c162807500ce0a0c30b4075828611ac033c6191832017667e867d19f5016e0f280410dc608d41e2805b1082017403a811b026e022c21a8f4910c2044409089c500ce178c75c8e430ce61a84112878e80cf22840368041078a21043738fb30dc604b415381511832019c67a830303ae1e247098487044604ec1938ce282a333f433c8cfe8223228411a80411e9201b44308e350dce3ecc371842508be129c25690fb0e5a019c084c10919f9022e020823500ea38d409b81e501160274056c0e10a6102760b280488117010411a8075026e096c08a805d078a016c42081e50dc63e84045825520c610cc7ad81208117045411a80411f4238d41e288410dc6185c090878b08661374729906306fe073a03ac05d00820f1402d8841030208d471a814100ea3d247d0807f0116025c0e1820f04a6054203ac141008208d471a805d078a016c42081e511423ecc371809d00ea03e414d829f015a118491a84b4815b01b40248617015901d604e88a100da050402e804100b607947d986e30136012403a80ad815a33ea03ac0410dc608d44e28074815b17e4056867d0636112c6584105889633d204ec141008208d471a805d078a016c42080bb03ca15b4371869d0d3e027443083150b3a0c2c74b82c6813b4ac411a80411c6a05041e288410a621184755856d096a41dc39685cf0d3a1a7c471846b013610d4450806d00820f14420869d0d3e12d42ce8f05063e1b9c4508fb3025a0a9c681809d064e04146938d1519da34742438230820b1ae4679409d860638ec66b833106ca027467d85af043a384c3d78409060e2d1445e8b4e813b0f541e78b0080cf074c60c405d808208d41e2805b1082019c02e809d1f6638d40a092b1039235cc0548329065e36bc1d091de813b010411a83c500b621040f281810dc6045412d8137029a1e2c090809d1e9220cc704409d80ce010411a83c500b621040f2813704b605343c581211dee003402e8fb301520ca41af405d80820f1402d884103ca15b47d986e3046a017408a825b026e05342a3878b08fe04844e282790bd2097410580a880bb019c0208235078a016c4208fb31c6a050495881c900ba35cc05485310f2e0ca41978daf01360e8414d88da80cf010411a83c500b621047d98fa10f2e0274033823500823e841e288411f66050443082770152430c34e869f122a0c5204ec23500823e8402d81e50ada3ecc12d800d026e05343d9878b02be11fc05481210bca1cb2033c04103023ecc371823500823e840a0886101522b0c33383290d3e0cbc119828880b702ec020818111423ecc11a83c5057e0aec02d809d020a1b340b5811100ce2184054816d15860be43af866680cf010411a8e35078a3ecc45081810dce14c4958851300de054c036806701361184235814b096a02a419983651c9e39e40dd8e3b0e360c1c10287250a9e077a0b5c6cd0082041415f805b013a0aec0f281811f6608d41e282a702d6087c213801f029a09463c58140843f04b4412801f0152052c1998341059e335c67b8c3d043e339a102cb51168621ac563416b8092050412d814d0f1605963ff8164820b0afc08280410dc6079432888a1057e016c04e806d0dce)) (q (ReplayFast.packedGroup 6 0x74c10540d5875a0eac53740c39ece3ccc0a140bd840a07ba029c0531a2a05ac68e4053836e0644688404582ae02aa011c1950ab60f1c698869b0046011406a86e5010e006c80a8153026203e405e808700360f740988199034e064c0c483af11ba45cc3ab802d062e0bc402940bd832a021c098801b202a054c1ee83c70ab602f41e781250352086c06192b505e200b4029c3a500a604ea092c195017a021c098801b12c203e61c68cf281ab1ba405cc123008a008c698819501aa06a481080b902fd035669880d5032a1c54949815481ab048c0ca81db06ba40840b780b98bfe20dc67d4045832a008c38a83c7008a075410492931fb205d2022c08700460114091819503aa08241d7855b003604941008cfd06d2066c80a862d024e15c4097826d097101160ca81d504120ebc10180870dca04c400d8125040216840938569033640543b4826d002a07ec5de85710d4605dc7ed40239a620f1c0118df301aa06fc42885c90171008e37481bf1a620f1c2d5829b032a0f6402280f90d223c8c2ce824900450316181818b04260fc411a80c5194618b40dc85571be60e040de8ff7042205a2062c12d018203140de4213846e45f411b83bb1dc6062c1d78303025a02ec1188233059a0a541e9865d08f209047e687d30fae1d343aa82ad05aa084c11f91db050e075c23492fa848311e42ab83030aca0e2c3fb86751ce616f48f0815f1acd08de26381b8846b0e041184233a482080a118c18b060605a47449292845f428c03641c18dce0702114c065016d089e2a8814102860184069856d08f249da04ac2f709ea091457f9217012a3bdc6dd42239c0e3bcc7228142820f06140cb806d020e085a10fc30502b2200426e859c82db310c0b68c4082ab055481080b4843b0024426420f98ea05ac63f420b82d631f207cc3c50d9a03e20fbc36103ed014630d80510bb60b4433141f78f4a0d7a0f7cd15010a34820e3c55103ee3fbc22c87be81ff0cd4099912e816b02d40f78b00816b087410580b5149a03fc4aa8b1d1b522b640eb820b041e274c1bb81c708f202d4526855520262c648f0900511e6195c13380fb1d862ba210ec0ff12aa082c10e8b1c841f082c1f180ff12aa083c0e3421d898e2c42107c02b043d07be37381c681ff03fc1958b0081ff03fc57a836b038e154c00b8ad904162c741e780ff15ea0ebc1f387690ede1f3c37b91bb041e2c645888c5d00b503fe0e386e71602005c56c81c70aa608741058b1d01fe2ba41118b1121ce092c0f742238416088a07fc20b01fe2c44111cfbf043f02d452640ff802e2b641058b1d0782071c2a9862d01fe07be6c58a4c81ff0a640f7837701fd08760e3821d0dce2c0210ecac904162c7400b8ad9038e0eac10e8a4d1f7e0a64588837300b6317495a8b18843b02d4105c6e3038d02d61058ad9079e071c58e84f30aa6362c3b4876f16221f3c37b80b512aa083e23c81c70ada2c747f28b1903c61ecc0698f850c5603f40af867f041e197457440b5963a0f3c1058ad909e61da43e781c70e5614d40eb80b51fca2c62105c3ad03b60f3c0e38017078a082c1f586530ed21dac23c8f8525f61f3c39280bb01d60a947f29325163214d405a420f8236428c7c286572485049e101899d024d082e526895523262c42102c1b702c6344a0ffc7851c6907d62b685a483e34ad40c941e5a0ca07c203bc43500ed078621a84068093113c02441df898201220ebc4cd0091074e2268048836f112c02441b588aa01220d8c445009106b62218048832311040244181887e01220b9c43d009105b621c804882d710dc024416588ae01220b1c4530091057e2fe804882930f7c1ac413d8482065209dc29b0909009e01382468273068c36c4113826e08da028c051064100ae096810c803704b400d4013802600aa088c1910e590416281904e81db06448a840dd87ba210a061c3a9103502d629287fa806b15546f480351b9d0216224804880e736a403640639a9e19f46a6404585360edc1ec83a4808701cc0244001800202142e5850f0086050404340438b9601147ae856d1cbe11642c1400f9cbe0b9a000c001214a3db47ae88a71eda3d740428f65008612ac22c8583010d00062e580451bfa3db47ae8275010a3d9400780430906116421a82590a1e000425585828087154424a80ec800312b4344812305fe030c0218000801f3d942418085008a3d7422c84351eda09d412c85cb0a1e37f41a8800f00c6053c25680dd02b2124c3448123018606c4000c1ff0e020002031c04506a20d341ab8f65010a3d7422c8f6d04ea01ac6fe801f016a3a640828e7f065a018a082c0af057a3b642a880ed914e021a007c0450b96052400780b51d320c740b9823c81bb053c3c540858b96143c04291188187318c33d8c64810b030c0968f6d008a17d403585cb01ba02bc00f8085092a03b4890878b09ba12b432040ed808a3db406180dd010a125403580af01da1e6473f4085825a01b473280851ac103762e5850f0645030e7b6827519e6172c28783231eba116406181b519f1030e06185cb0a1e4462061cf5d08b23db413a85cb0a1e06c4785800d186502de2f3806781c210ca023c08d0102007a021cc35036a06ac6674017802e03741b38067008e0d944508041002e03747f3806d0dce0f1405b804500860b0442286d880cf) (q (ReplayFast.packedGroup 6 0x2184001419b9d3a000a0cccf8b0005065e8518002832b397c00141939c6a000a0c5c56b000506262bf8002830f149c00141818a4a000a0bfc56d000505ce295800282db1b8c00141678ade000a0a4c6e7000504c62c18002825f160400141258aaa000a08ac553000504462a8800281a3000c0688fd50132044468d80c302d6344a088c00301a23f5404c80c3010b06040428d1081a303440048ef081a3000c7ea8099018602f2007c00f1471033600b8ebc817339341c68054801f02e4053800f01720172015c1b51b25003e001806d0aa200ac7798e070286000c2b680390a1e1efc08a8fd5001e119c088402b800601b424b80d1024a033402f802b0221049603680b9092e0492068c06d0172125c09180d1024b392c09041239cc6000a025c12d19ae33d461e804b19cd0466088805f0199041e00184790056041a088c0031cc6031470580cd026e3ba48514107800615444308e01093e006c7e0410388ce034623080cd8006154470381370f7d031600185510da61efc09b8222817302e406281431dfa000c0368e0b0173000c03685511c6a02e40a0811b000601b42a8802b0a62119422f8fef0d022002062c0031cc601b205cc00300da02e42b68fd508d6061205cc003026e08ba055c0030aa2193c7be408980360482039c2b50a8d01160018555078607b4001804507860a6c1ee8e11139101160018fb3020620ac022404980063ecc0818072808b000c1e18fb8808705bc08c899e8063185c05b8610804701246228d1b02e6344a010c25f0476090a001c00302cd006e01c81308007006c374800307060f5c91f86e88007008c055830300060082011c031004601ca018c02300da11e43748023015601b418183bb0aae3f6408340238346008c02280230043008491740238dd200c4383812d1bee1b9c01882cd0086008a018c6e7032a00c43728123025a37dc04486cd018a02e2018c6e7025a37dc01880cc81131b9c6fb812d019a0ee42ad86d7011200c680a819500622d52066c12d0dce1b946fb80d10172048c1668d310cba33fc0ca8e7324f903160ed91c3018a0332068c0890dce36a437281231bee08dc37386e5024602246d491c305d6131c0974089825a010e37381950ab637e42e9819b0ab63bec6fb83c7032a08ac7ec8cd702fe02248b9838b04da15c406890350a8d00ae2a884790ada078c29140298056419401486e30056005c62b816d00862ecc1e98a1b18060f145ff86a90aca146c87487190faa2d1437a81870d361b347fe81af024a0d945e985f921fe0bdc112813d02220a747de824d229e05220c3c0290dc6300c00b89931bc2131c5fc40439c0a00ae05a8017132600a43718c0323862ecc0158a1b07aa45cc5ff811724d2057c0218760805700a437180171326300c8e18bb3030e1c8c0158a991ba600a42b680171326154c5e9880917f211e46f086531032067a0c3c7cf0cde00245ff416d82da015e02b8c0282db075c4c9411980b605bc4d4400982320022020c8b102d9002647480410011058630b8385016e058410c861082c3185c05b8d0882bb00e4152400980121ba2098c03f02850436373810c8207406401840878aca0f3c6d68fe0803704b437280098012040c043801b032e064c83281b2810f00a40f28008803700a40048103010e006c0b08189031604c4189815d07ca1dac39281d1037e0d4c6b48186831704c40f882728313451c004c103031205840ae8009005a021c0988029079e0f943b4876b0e4a074425280b4831300a4043801b202a04c494081890046062c0d481970ad232920c5c3cf07520fa43b48db7222a02d20c4c3c70ab619246b7400983120024014901502a646ec0d4886b032d06260148161026246ec0f841859a1e02dc77c417f830a065c10a8216808b01140ae417b8aa23b620bac4950a4505be0eb81df183105b630c8b90809305b402481b11a21039e228853080f7005c03d8840816f16ec2de860b0c1a16340b7812302ea30640ef89a902f6021424381d302d6347c0738285190616040a0870b016d039e09181df13520214243816b1a3e039c13f817f1b321f241b0835e81cf074c0428c830b821604073814082ff02046918e271a1905ee2df8cf482f331040d68d1082ef074c62441758b7e182c0b781230b76067a0b7c60d03ae059c30685bb0b7e154c71a8cfd19ea19e40e9816b19fe30f467b84511de104d609a816b035a31c209acd8303a631ea027c32b009d020e73f901b0f160482027c08301f6013c9588b030ad215542748b8502de046c2f98bb481070f1c027816f202e2fec2aa84e9170a016c412913102763fdc5a3929317a9013e80b817702ea01b41bb816f202a4ac41e7815302ea4004289855509d2013c56d881316d6046c0a0806f0e3e0ea45bc813b010614c2027c16f202a4ac41e790d50ed61d343168df301761ca40a990010a2604b402d88250f62051405a83ab0566081c2b48d45026a013c78b4177a002144c1e7855509d22e4c1d5816f11f204b46f990150176054c9588b130ad205d403683770b4236043988d4523fa04d433c876b02f605e43a6829682eb40546f9807f106905be3718c22809f013c14b4169a6120e320aac155188206dc623415582ca074c68a413b8aaa092a093c37701aa4ad2092c6a91f6a3e3436240f981f236140d68c7281f3) (ReplayFast.packedGroup 6 0x3642e3840d002200340a0401181b60ba407b80111c39018601f8167028202bc030800d021604ec0a78ead01ee396c69e40d98f6e037a034c143034614c43db806902424c1c06c80e5047101a60d18069029e04bc12840d980ee009406c803f01bf079420d40d986fa08b203bc53109fe048403b8f6681af044423c8639035d03160b98122810701cc0c281ae80b3016423c8111093e035c06c84eb1cd101ce03981ad02ca3472003c11103f216b47e080830016001c15740bd88f205fc32d81ae816f485c07f40a982fe12c2041c48f213d01fe01f8eb70b22394c0ac8f6680ef12440c5814100c205d2039cc470322310a032cb2d164e36ac4ed4041828204fc02f8e36805f1274020402b82da00bc0b9802b0c2e058405b8097031a060c1a28143028200f4317402b865605cc032801b1f82018c015807280c705cc0314065805e061c0b98065038607dc0294065830e05cc0a1814102421e9403284330be20d7c3f4808a805f05cc0e681c500ee00bc0b0808a805f05cc0e680770186061c03f80f5005e05e203fc141024212b4033868880ef0e0c0e68143038a00bc0b980771d5e01fc0b0807302be356203fc64900ef07340a180df02e61cec777802b02da01ce0c3801c805f05cc0c3802f00ee06dc0b58d1d02e605ac017818700ee01cc0b9809702da185a03bc40501ea01fc39d8ee90d1204241088c18805f05cc0db81d3030e020c01780f518c500be041814300ee120c0b981d302d610140d186cd01f202a4618802f08161df438880bd038a30dc0a3815b06060c442e98c50817b30c40a081430906068c0e78c6900c209840a280d2815305cc04184050d9a03e40e9816b039631a420281210b76081435a80bc810701dc0b98405030e046203bc17300cd01ce0e98c42805700ac33e810918c606b47258d5e80c73ccc08380c4809b041c298402780be1144774402582e6003c04d846b004a05241c68e4d00c500960b6818102920072007c17302da33f40a18025001e02a40f38fa701c606c40a48d31071a3934831867d1c463532007c04d004a05cc0b6800f19fa04b403990150636009c0968cb908b2119420f8cf7197a1c0c66b4073804a05040b68cfd0cfa05440b18cfa809b00940b9816d001e33f40398077010606640a0815102c60132041c38d02ed01ce0a0814302e605b467e80a900760494103867900e63192012c025187901de80a831b185901366178c630cfa0c6a012c173004a0d3c0268141028640540578017047a02ac07b404d828202a40b8814d024a3e9c041402584b205cc0b6800f19fa335c0798025202a0c6c65640258b6600940a0812d02a212b467b804d00ee1bfc6ff8e131c7218b40f0805d08ca33d20d2ccc9034a32b2079c1c90282050c0b9816d001e02a401d80e3040e03cc0d58cf31a02017413e88f5009503ce0b980a9024a06040798cfd0cf23344039c18900e5081e0b980a901c63e9c0f381b1840e06c20e4c25902e607240b68cfd19ae08245f58311195908260128141025a05442568cf7009a01dc37f8dff1c26088417a88df08ca32e20e4c69b1a6202a20bbce4d187d01ce2548072826b05cc09a4163823639c209ac16d001d00ae0b1802b041204d20b1c02b02c631ec0c88c8482c705940d68d90805705dc0b1820d039245f439d803f04163bbc015420b84161cea0e4cd171a5608340b1842d041e1dec37681c91c52331c0d28cd2841f38a4015420d82c631c464282098b7e104c2df841922f9058e0b28c710412058c6414209841213fc10586ed05a60722105c20909e20562104cd2b03f345f40ac803f1d6e16442c68f1309bd072603681871a5503c62338f32817b083c0e981ad1b0d02160bf8085034e030a042c0bd010a02fc073c5e70061033e2f180308117050c0a080af002e0454061812100ca033c80a80f70016022a067c065015e005c01d80f7106a08242984051819e04548548137039201b405f806703f2082c12c808102760834073810918320d6c078827b042235046ad8d5d00a232aa108c487036e3592106d0a900a5082e854876700be014a0fcc0310c2e418c04081f884130454070420782e6060403680a9250204540a486d103b6436c096804f051e300a0a9c019019e00d2078cd0b036e3412033c16d213e019c021820700a5029e25a818500a5019e03380cd0085019e0c9812f0a2600c410481490086019c0a0806f00be03c400484f708a201b42408d6d03f240540a980a706b62fac0dd871d0eda3e946014209802e010a033c06500cd064e08a8192840f1a1c0668030840b1a1c68440f59de21e8c0a04085810a03d2101c1870245080601c805f08ba028a025c04b19ea121c67e4041858a0102011c46f004507fe06a90f683f704446f140d182fe034207acd1302d6346a001c0f5000505ee0bd8002821b043400141f5a002000a03dc07b0005013e0278002827704ec00141f183fe000a0f7c21f000507b60fa8002838f071c00141e5844e000a0f1cf41000503f607e8002806b00d400141dd83ba000a06bc0d70005077e728800282b305640014117822e000a0eacfa3000507461508002837f34fc00141bd841a000a06dc0db0005032e065800283733d2400141b59fbe000a0d9cc5d000504a609480028363210400141af9002000a0d4c7bf0005069e7ea8002833f)))) (q (q (ReplayFast.packedGroup 6 0xc091401782fe11e40888eb11c661672001c005000e000c00b8181134a24bc8b980b4802f001402083e30006006c003892f016a04741bb819b0d4a25ba001c0050006001c02083e3002e060400789a4802f010c0b6812908f2044427b81af019e39cc00b4041800a05244c9403f82fe1a5a01ec37d012900de17d80b6806307bc0d4402f822a201a015c16d00ed00960b68a62804305b45ad401d800a043200dc3d5000a0f3c4a7401780e639140294011a2e6013a007c005132624bc6d58944801b06040fa400b87aa045a002c0bf000a00440c0842303e2074400781ed011e369a002c00d02fe00440158149037e005c002801b04b2002c012838d03b2213c670400b84b205040878143002e04540068011104a04ec1e0801d01ee39b4076800b007a1a7c03a80892112012a00dc0050282046c08781430292005c0bf81bf005600340368011104a006c09d873d01ee0684035401d801a00440bf8143002e209409d8141021e03dc00581150d9a00dc25380310b76022200dc01702fe00440128ebd0daa174c73e8f1d003600742dd845f1185007614883410515006e015884f01722d6a002c149002e04540bf81bf00560034008882501361184235800516b6017475e86d51d9e195419f801b0496405439c927f0172052c06e8e7c803700ac006806d2562019400d8b44800b00440bf81bf08ce11ac230808f0136005c08a800d104a001436686d1004a04ec34f8f77003a120407b802e803b0044412813b011e026c015817f0a8e30ec054813323ea393c71d400582fe06fc008800501da0092002c01102fe05240df846b08c2023c04d8017022a00344128ebd25ca1b547678655067e007401080051875008600888250276003475e802b06721cf419e82571c750076008808f013600ac006806d104a04e41c6801d0042015459882df05b61f1419e89a31d32077c75580b311d90036008817f104a04440d3822301a6003422c84251fde0c34013c4dd02b100360bf8011034e0444111882501a600fc0a0811b08f202a4020802708ca4ac4006901700560564030806a808304447f784710d9a3de430f8f0d060207aa01fc103002100de04985468037006c0088125033e013c011c3ab04d5006e008801b022a067c0118c14803718b40088115033e00dc00d837701d22aca01bc011022a067c6c58a4f00470a9c093401b8ace05f419d400f801e04ac01185bf006e006c0ca4037807e00dc0cf8010806f004401b802b0f6e41aa01fc10502b100de01180110196006c835400f83aa3cba006c011214a003c0c0800d0b9601a2018c017250603b2013c1350023010401b8011008e00ac042803f02b204bc01880ad027e0234013801701ed009e0208051202900460208085025e00c4008810f0902009c25b404180620504042802b0082044405640418082022c04240418062050404c80848063024404b803100b203340678037009a12d40208283026e00ba02cc09100b2025a028c0850056054c01b8081025e1e6480b8df300a2019c03d4091809a014c02080a3008200dc1418687009a00ba020c04d013900de04886170082027c01b80a3826e4c4a01bc0910c2e027c343802b009a355401b802e813f013404e8041810a02440158041013304bc1144097809a014a048c085025e010c026802b00a60384020404d809a030a008c02b03160042026c08500560132032c06514dd01f647481c0807700ec44e80ee806b002c019803480d7069461e402184b20e340104043800e14c2000c17f00d60004088804308b204c2021c04300d611e40bf8111026213dc298400180d605fc08882591c0e000402f803300fa1184098407d814a00ac051400180fa000412c8091189901f612c81110e7601ac0bf85e70b763d34098406b84b206bc021806b0e763c34031406b84b206bc091806b0d0a0b92035c12303520964021806b00020992035c1110bd6063c76a40638352044470385eb02410006088817f0262096404b80011e9611e4088845909ee018a000c14904b2025c2fa873b061a0964088817f012e01ac03e8131000e1cec0ac838d09ca018400084791c661b540b4407d84b2025c04c807d04b2026404b85f50e7616ec7a6812281330964000809700d6044467080991c0e00cc05e809f0372028a05ec111012e01ac04c8e07006600ac091846101490266100845d007200ac0524001812e0004048409783521f140d740918e76426c433407f800e064a02cc0cf035d010e003812280570324003c173000e05b406780e7035e38a402c8076800f05cc0b68059030e00ac0218073000e055202cc1c300b1018e3d281a905c206ba02cc06311d20c3c0b9818700fe025c04880f100721b4c0c781a900b2457204bc173030e05b40c280bd008502460b9805302e6061c031816d00be3ba404b8091008623a4187812f0312065c70380d91cf5025e02f817300c605b4051803310ce010a031c0d10132061c0e681f7013203440b680970c2e018c029407fa0aa3b340b381fd073201fc10181b5043a036c089815d10cd036e03f816701b306d408e407f82da010c08a81b880ef02740738154800f05fc003404f809e2132030c14d0266395c01d8866807f136c29840118a620212006c00d02e601fa006c00d03023d44008400da14a0032008c18100ed0036030803f0a62) (ReplayFast.packedGroup 5 0x104351819d1e4200041be80208017011c02a8078801300f486940038006003c0049173024a002a004c00f00060494004800b833e013a004c003003a0024024806d0002002c00e81491435002e33787db0df646ec1f6931b00d20d944f589db1d1e27b2001c003001645cc045400b8016003e047800880070024001800b011d000e0018009001e01f40168193000e01b44db8001135e1aa4043926901a9003e03489b3001e01a40288a7c801f07cc03488e914f204540008479033629543b4931b24ba07fc00b8a770ca6378417b80131daa1cec4408d6300ce006c005806105ad00260018011013223a400e8009005a007c007805323cd007e4748009005a007400f866f23761f6c01186fb1212459c0124011800601140928027033e0042013c1a3004e00d402c809300be06a41e381dd014d009e3c1802a802f0f1c1e28a6e8007005c0ed8027000600bc0218123000500be09184790222001c01784f7010500be08880911daa063c43340278366005c0138149022a00b48b981b900d9009e0ed802702460314233846b08c2219c0d480630fc60172013c02f03e6076c013808d00e601ea013c02f0daa02ac08a8065024611e40c0845f035206bc16e82e30b3a009c01f83a480cb00bc0558065032e478407d91e7011501962ce802700ca11c4256807480cb103c24b830500d500be0ed80970245005e00b802f029200a2017c07f022a0eb41f1806d228600b40cf8002802f00040888653078a378439d8ed50b8e03ac08e800b011645cc8f380fb00a606a40cb8017084e0194776802f166a004c501409d80522e0a01dc17f01ad0016002803a813705fc0fd400382da05bc001409982da28e204bc005038d025608f8002812700146754091800a07a2047c1d7000502360b681bc811700141c5402d800a00b2044c0050bd902166788002810341e4001407ba232000a03bc17f187501d6191800280e7001469b4071800a3702035cc2b000501a68e1800280cf00140bf8e9e80cb05b4721406182da1d0a02ec0051cf5016e0bf8e3280b3001405040558182000a029c101000501462638002809b01c4001404b800a03ba023c16d173901160b68ab6808305b4611402382da2faa00fc16d153d003e0b68a84801b05b460c4003829200144c9800502da000c4d483e3133e003c4b78d8b003e2514006802c801f05b4002800300fe01b41bb89a907c6267c011800f128a00b42a7830911fa3d5c05a8769210e43143a9932d1ba603ec1498c5912f9008e0b68005000601fc03683771352078c05a881312fa374c022401f800601fc011806c801b003402d401b803e3bb4057817a8007)) (q (ReplayFast.packedGroup 3 0x2eca00ac1a303b60454006800900220f0401480050d9a45f2002c03300e20014025801908fa026c05880771ffe137c1d2805b006e0a04696401380aa02ec5c190bd002300040288bf9001700346d5802c80130034016801104d600a4007800d005a146c00486a917a60dc41ca826e80130f04005800f001a4cb40048b45009a30f2008c3ad0052002c1d983ad07620e9c1c7800f001a00b40008b710e322c9c9968009801204f4788910d00d5003e00180b4801b00040d9808e8017023c000c05700020ddc08a8dab079e0104040800d01fa031a000c00300ae0eb41bb800b004602d402380850a6a153c6d58015001a) (q (ReplayFast.packedGroup 2 0x6cc001400583260004003808f013100060a4800080071aa40164001800602d44b980012026419401640019532002c004806f001a00b428d800117a60dc40ab81bb0e361c9404a809c80030044004800d005a045400081db03460f0413880130052001400a80ed0c562e0c1d9856510ce1d2c04480390062) (ReplayFast.packedGroup 1 0xc98007000600040364003800a000c6814005801e0014055815920ca1a4c78386af0b2e00ea001c149000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32199 : (runProg 6 (evenMask 217) (s32199,get4 s32199 0) p32199).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1.H1 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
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
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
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
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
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
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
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
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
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
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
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
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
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
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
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
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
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
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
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
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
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
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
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
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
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
  have Z2643 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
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
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4061 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4105 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4145 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4597 := (m.poolC true [37, 42] [16] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4653 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4677 := (m.poolC true [42, 55] [16] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [12] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  intro h16 h24 h42 h60 h63 h64 h80 h88 h91 h103 h104 h106 h124 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u27 := (R u91 Z1360 91)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have u125 := (R u126 (R u109 (R u93 Z3141 93) 109) 126)
  have u62 := (R u126 Z3158 126)
  have u13 := (R (R (R (R Z6301 u16 16) u24 24) u80 80) u88 88)
  have u77 := (R (R (R (R Z6302 u16 16) u24 24) u80 80) u88 88)
  have u40 := (R (R (R (R (R Z7426 u16 16) u24 24) u80 80) u88 88) u104 104)
  have u128 := (R (R (R (R (R Z7433 u16 16) u24 24) u64 64) u80 80) u88 88)
  have good : Claims4 f s32199 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4034,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z776 u77 77),Z4970,(R Z776 u77 77),(R Z776 u77 77)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5733 u42 42) u106 106),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,Z2651⟩,⟨⟨Z173,Z4218,Z173,Z173⟩,⟨Z1029,Z5109,Z1029,Z1029⟩,⟨(R u109 (R u103 Z1912 103) 109),Z6863,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,Z2867⟩,⟨⟨Z308,Z4608,Z308,Z308⟩,⟨(R u93 Z1299 93),(R (R Z5261 u42 42) u106 106),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2230,(R (R (R (R Z7431 u16 16) u24 24) u80 80) u88 88),Z2230,Z2230⟩,Z3353⟩,⟨⟨Z539,Z4822,Z539,Z539⟩,⟨(R u91 Z1444 91),Z5455,(R u91 Z1444 91),(R u91 Z1444 91)⟩,⟨(R u128 Z2473 128),Z7730,(R u128 Z2473 128),(R u128 Z2473 128)⟩,Z3644⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4078,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z907,Z5008,Z907,Z907⟩,⟨Z1789,(R (R Z5838 u42 42) u106 106),Z1789,Z1789⟩,(R u113 Z2714 113)⟩,⟨⟨Z189,Z4280,Z189,Z189⟩,⟨(R u93 Z1082 93),Z5148,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1975,(R (R Z6971 u24 24) u88 88),Z1975,Z1975⟩,(R (R Z2996 u106 106) u124 124)⟩,⟨⟨(R u103 Z342 103),Z4735,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1343,Z5299,Z1343,Z1343⟩,⟨(R u60 Z2261 60),(R (R Z7468 u16 16) u80 80),(R u60 Z2261 60),(R u60 Z2261 60)⟩,Z3439⟩,⟨⟨Z560,Z4871,Z560,Z560⟩,⟨(R u93 Z1490 93),Z5495,(R u93 Z1490 93),(R u93 Z1490 93)⟩,(R u113 Z2516 113),Z3760⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4126,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z959,Z5057,Z959,Z959⟩,⟨(R u40 Z1824 40),(R (R Z6783 u16 16) u80 80),(R u40 Z1824 40),(R u40 Z1824 40)⟩,Z2770⟩,⟨⟨Z261,(R (R Z4394 u42 42) u106 106),Z261,Z261⟩,⟨(R Z1142 u88 88),Z5195,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u40 Z2043 40),Z7248,(R u40 Z2043 40),(R u40 Z2043 40)⟩,(R u60 Z3068 60)⟩,⟨⟨(R (R (R Z404 u80 80) u88 88) u104 104),Z4758,(R (R (R Z404 u80 80) u88 88) u104 104),(R (R (R Z404 u80 80) u88 88) u104 104)⟩,⟨(R u91 Z1391 91),Z5347,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u109 Z2318 109),(R (R Z7568 u24 24) u88 88),(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3501⟩,⟨⟨Z599,Z4916,Z599,Z599⟩,⟨(R u126 (R u93 Z1533 93) 126),Z5554,(R u126 (R u93 Z1533 93) 126),(R u126 (R u93 Z1533 93) 126)⟩,(R u113 Z2552 113),Z3858⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4166,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z997,Z5083,Z997,Z997⟩,⟨Z1853,(R (R Z6822 u24 24) u88 88),Z1853,Z1853⟩,(R u63 Z2805 63)⟩,⟨⟨Z287,Z4534,Z287,Z287⟩,⟨Z1193,Z5222,Z1193,Z1193⟩,⟨Z2189,(R (R Z7405 u16 16) u80 80),Z2189,Z2189⟩,(R u63 (R Z3237 u61 61) 63)⟩,⟨⟨Z491,(R (R Z4792 u42 42) u106 106),Z491,Z491⟩,⟨(R u91 Z1411 91),Z5418,(R u91 Z1411 91),(R u91 Z1411 91)⟩,⟨(R u63 (R u45 Z2385 45) 63),(R (R Z7667 u24 24) u88 88),(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩,Z3594⟩,⟨⟨(R (R Z694 u13 13) u16 16),Z4941,(R (R Z694 u13 13) u16 16),(R (R Z694 u13 13) u16 16)⟩,⟨(R u93 Z1593 93),Z5619,(R u93 Z1593 93),(R u93 Z1593 93)⟩,(R u49 Z2591 49),Z3978⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4054,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4975,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R Z1736 u42 42),Z5743,(R Z1736 u42 42),(R Z1736 u42 42)⟩,Z2666⟩,⟨⟨Z177,(R (R Z4227 u42 42) u106 106),Z177,Z177⟩,⟨(R Z1037 u88 88),Z5117,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R u40 Z1937 40),(R (R Z6902 u16 16) u80 80),(R u40 Z1937 40),(R u40 Z1937 40)⟩,(R (R Z2889 u88 88) u104 104)⟩,⟨⟨(R Z325 u39 39),(R (R Z4652 u42 42) u106 106),(R Z325 u39 39),(R Z325 u39 39)⟩,⟨Z1315,Z5268,Z1315,Z1315⟩,⟨Z2237,(R (R Z7437 u16 16) u80 80),Z2237,Z2237⟩,Z3385⟩,⟨⟨(R u91 Z544 91),(R (R Z4831 u42 42) u106 106),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1453,Z5464,Z1453,Z1453⟩,⟨(R u49 Z2495 49),Z7748,(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3690⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4086,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z922,Z5016,Z922,Z922⟩,⟨Z1800,(R (R Z6716 u16 16) u80 80),Z1800,Z1800⟩,(R Z2731 u125 125)⟩,⟨⟨Z193,Z4318,Z193,Z193⟩,⟨Z1113,Z5153,Z1113,Z1113⟩,⟨(R u103 Z2019 103),(R (R Z7071 u16 16) u80 80),(R u103 Z2019 103),(R u103 Z2019 103)⟩,(R u63 (R u60 Z3005 60) 63)⟩,⟨⟨(R u103 Z346 103),Z4740,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1349,Z5317,Z1349,Z1349⟩,⟨Z2277,(R (R Z7476 u16 16) u80 80),Z2277,Z2277⟩,Z3455⟩,⟨⟨Z569,(R (R Z4885 u42 42) u106 106),Z569,Z569⟩,⟨(R u29 Z1501 29),Z5515,(R u29 Z1501 29),(R u29 Z1501 29)⟩,(R u113 Z2521 113),Z3767⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4138,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z969,Z5063,Z969,Z969⟩,⟨(R u40 Z1829 40),(R (R Z6788 u16 16) u80 80),(R u40 Z1829 40),(R u40 Z1829 40)⟩,(R u126 Z2774 126)⟩,⟨⟨Z265,Z4426,Z265,Z265⟩,⟨Z1146,(R (R Z5201 u42 42) u106 106),Z1146,Z1146⟩,⟨(R u40 Z2047 40),(R (R (R (R Z7295 u16 16) u24 24) u80 80) u88 88),(R u40 Z2047 40),(R u40 Z2047 40)⟩,(R (R u60 Z3077 60) u64 64)⟩,⟨⟨(R u65 Z434 65),Z4764,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u91 Z1395 91),Z5368,(R u91 Z1395 91),(R u91 Z1395 91)⟩,⟨Z2329,(R (R Z7633 u24 24) u88 88),Z2329,Z2329⟩,Z3521⟩,⟨⟨Z606,Z4923,Z606,Z606⟩,⟨Z1553,(R (R Z5568 u42 42) u106 106),Z1553,Z1553⟩,(R u113 Z2557 113),Z3866⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4174,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1004,Z5091,Z1004,Z1004⟩,⟨Z1860,Z6830,Z1860,Z1860⟩,(R u103 Z2819 103)⟩,⟨⟨Z291,Z4556,Z291,Z291⟩,⟨(R Z1197 u88 88),(R (R Z5228 u42 42) u106 106),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2209,(R (R Z7412 u16 16) u80 80),Z2209,Z2209⟩,(R u128 (R (R Z3315 u124 124) u127 127) 128)⟩,⟨⟨Z502,Z4802,Z502,Z502⟩,⟨Z1425,(R (R Z5424 u42 42) u106 106),Z1425,Z1425⟩,⟨(R u63 (R u45 Z2398 45) 63),(R (R Z7676 u24 24) u88 88),(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩,Z3614⟩,⟨⟨(R (R Z718 u77 77) u80 80),Z4948,(R (R Z718 u77 77) u80 80),(R (R Z718 u77 77) u80 80)⟩,⟨(R (R Z1629 u16 16) u64 64),(R (R Z5633 u42 42) u106 106),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,(R u113 Z2605 113),Z3990⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4061,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4985,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1754,(R (R Z5769 u42 42) u106 106),Z1754,Z1754⟩,(R Z2675 u124 124)⟩,⟨⟨Z181,Z4239,Z181,Z181⟩,⟨(R Z1041 u88 88),Z5122,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1957,(R (R (R (R Z6934 u16 16) u24 24) u80 80) u88 88),Z1957,Z1957⟩,(R u113 Z2928 113)⟩,⟨⟨Z331,(R (R Z4657 u42 42) u106 106),Z331,Z331⟩,⟨Z1327,(R (R Z5278 u42 42) u106 106),Z1327,Z1327⟩,⟨Z2241,(R (R Z7444 u16 16) u80 80),Z2241,Z2241⟩,Z3417⟩,⟨⟨(R u91 Z548 91),Z4850,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u29 Z1470 29),(R (R Z5474 u42 42) u106 106),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u113 Z2508 113),Z7782,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3722⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4099,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z927,Z5024,Z927,Z927⟩,⟨(R u103 Z1810 103),Z6755,(R u103 Z1810 103),(R u103 Z1810 103)⟩,(R Z2756 u62 62)⟩,⟨⟨(R u65 Z226 65),Z4346,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1118 u24 24),Z5161,(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨(R (R u103 Z2024 103) u104 104),(R (R Z7192 u16 16) u80 80),(R (R u103 Z2024 103) u104 104),(R (R u103 Z2024 103) u104 104)⟩,(R u60 Z3054 60)⟩,⟨⟨(R u40 Z360 40),Z4745,(R u40 Z360 40),(R u40 Z360 40)⟩,⟨Z1354,Z5329,Z1354,Z1354⟩,⟨(R (R Z2292 u106 106) u124 124),Z7495,(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,Z3463⟩,⟨⟨Z580,Z4906,Z580,Z580⟩,⟨(R u29 Z1506 29),Z5533,(R u29 Z1506 29),(R u29 Z1506 29)⟩,(R u49 Z2528 49),Z3800⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4150,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u91 Z979 91),Z5068,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1834,Z6797,Z1834,Z1834⟩,(R u126 Z2778 126)⟩,⟨⟨Z276,Z4450,Z276,Z276⟩,⟨Z1167,Z5209,Z1167,Z1167⟩,⟨(R u40 (R Z2051 u39 39) 40),(R (R Z7339 u24 24) u88 88),(R u40 (R Z2051 u39 39) 40),(R u40 (R Z2051 u39 39) 40)⟩,(R u128 (R u126 Z3197 126) 128)⟩,⟨⟨(R Z455 u77 77),Z4774,(R Z455 u77 77),(R Z455 u77 77)⟩,⟨(R u91 Z1403 91),Z5384,(R u91 Z1403 91),(R u91 Z1403 91)⟩,⟨(R u109 Z2357 109),(R (R Z7639 u24 24) u88 88),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3531⟩,⟨⟨(R Z613 u80 80),Z4928,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u29 Z1567 29),Z5599,(R u29 Z1567 29),(R u29 Z1567 29)⟩,(R u49 Z2576 49),Z3881⟩⟩,⟨⟨⟨Z158,Z4196,Z158,Z158⟩,⟨(R Z1011 u24 24),Z5096,(R Z1011 u24 24),(R Z1011 u24 24)⟩,⟨(R Z1867 u104 104),Z6843,(R Z1867 u104 104),(R Z1867 u104 104)⟩,(R u103 Z2832 103)⟩,⟨⟨Z295,Z4576,Z295,Z295⟩,⟨Z1254,Z5237,Z1254,Z1254⟩,⟨Z2217,(R (R Z7421 u16 16) u80 80),Z2217,Z2217⟩,Z3323⟩,⟨⟨(R Z509 u106 106),Z4808,(R Z509 u106 106),(R Z509 u106 106)⟩,⟨(R u60 Z1429 60),Z5432,(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z7712,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,Z3618⟩,⟨⟨(R Z722 u77 77),Z4956,(R Z722 u77 77),(R Z722 u77 77)⟩,⟨(R u128 Z1645 128),Z5643,(R u128 Z1645 128),(R u128 Z1645 128)⟩,(R u113 Z2615 113),Z4008⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4066,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z900,Z5003,Z900,Z900⟩,⟨(R Z1762 u106 106),(R (R Z5798 u42 42) u106 106),(R Z1762 u106 106),(R Z1762 u106 106)⟩,(R Z2680 u124 124)⟩,⟨⟨Z185,Z4262,Z185,Z185⟩,⟨Z1065,(R (R Z5141 u42 42) u106 106),Z1065,Z1065⟩,⟨(R Z1971 u104 104),(R (R Z6939 u16 16) u80 80),(R Z1971 u104 104),(R Z1971 u104 104)⟩,(R Z2942 u125 125)⟩,⟨⟨(R u103 Z335 103),Z4679,(R u103 Z335 103),(R u103 Z335 103)⟩,⟨Z1333,(R (R Z5292 u42 42) u106 106),Z1333,Z1333⟩,⟨(R u60 Z2250 60),(R (R Z7450 u16 16) u80 80),(R u60 Z2250 60),(R u60 Z2250 60)⟩,Z3432⟩,⟨⟨(R u91 Z555 91),(R (R Z4861 u42 42) u106 106),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u93 Z1484 93),(R (R Z5488 u42 42) u106 106),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u113 Z2512 113),Z7824,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3741⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4106,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z932,(R (R Z5038 u42 42) u106 106),Z932,Z932⟩,⟨Z1820,(R (R Z6779 u16 16) u80 80),Z1820,Z1820⟩,Z2763⟩,⟨⟨(R Z244 u77 77),Z4370,(R Z244 u77 77),(R Z244 u77 77)⟩,⟨Z1128,Z5178,Z1128,Z1128⟩,⟨(R (R u103 Z2028 103) u104 104),(R (R Z7228 u24 24) u88 88),(R (R u103 Z2028 103) u104 104),(R (R u103 Z2028 103) u104 104)⟩,(R u60 Z3061 60)⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z4753,(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨Z1358,Z5336,Z1358,Z1358⟩,⟨(R (R u45 (R Z2312 u13 13) 45) u61 61),(R (R Z7510 u24 24) u88 88),(R (R u45 (R Z2312 u13 13) 45) u61 61),(R (R u45 (R Z2312 u13 13) 45) u61 61)⟩,Z3488⟩,⟨⟨(R Z590 u16 16),Z4911,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u93 Z1529 93),Z5542,(R u93 Z1529 93),(R u93 Z1529 93)⟩,(R u49 Z2532 49),Z3825⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4156,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z989,Z5078,Z989,Z989⟩,⟨Z1846,Z6807,Z1846,Z1846⟩,(R u63 Z2789 63)⟩,⟨⟨Z283,(R (R Z4527 u42 42) u106 106),Z283,Z283⟩,⟨Z1186,(R (R Z5215 u42 42) u106 106),Z1186,Z1186⟩,⟨(R u109 Z2121 109),(R (R Z7400 u16 16) u80 80),(R u109 Z2121 109),(R u109 Z2121 109)⟩,(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩,⟨⟨Z476,Z4780,Z476,Z476⟩,⟨(R u91 Z1407 91),(R (R Z5398 u42 42) u106 106),(R u91 Z1407 91),(R u91 Z1407 91)⟩,⟨(R u109 Z2364 109),(R (R Z7646 u24 24) u88 88),(R u109 Z2364 109),(R u109 Z2364 109)⟩,Z3564⟩,⟨⟨(R Z617 u80 80),Z4933,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u93 Z1581 93),Z5608,(R u93 Z1581 93),(R u93 Z1581 93)⟩,(R u49 Z2587 49),Z3885⟩⟩,⟨⟨⟨Z165,Z4210,Z165,Z165⟩,⟨Z1019,Z5104,Z1019,Z1019⟩,⟨(R u109 (R u103 Z1899 103) 109),Z6850,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,(R u40 Z2843 40)⟩,⟨⟨Z299,Z4597,Z299,Z299⟩,⟨(R u93 Z1286 93),Z5242,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2221,(R (R (R (R Z7427 u16 16) u24 24) u80 80) u88 88),Z2221,Z2221⟩,Z3337⟩,⟨⟨Z513,Z4816,Z513,Z513⟩,⟨(R u60 Z1433 60),Z5437,(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨(R u40 Z2440 40),Z7719,(R u40 Z2440 40),(R u40 Z2440 40)⟩,Z3633⟩,⟨⟨(R (R Z771 u77 77) u80 80),Z4961,(R (R Z771 u77 77) u80 80),(R (R Z771 u77 77) u80 80)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5718 u42 42) u106 106),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,Z2628,(R (R Z4022 u42 42) u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z4036,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u49 (R u1 Z840 1) 49),(R (R Z4972 u42 42) u106 106),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5734 u42 42) u106 106),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,Z2660⟩,⟨⟨Z174,Z4219,Z174,Z174⟩,⟨Z1031,Z5110,Z1031,Z1031⟩,⟨Z1924,Z6864,Z1924,Z1924⟩,(R u128 Z2868 128)⟩,⟨⟨Z314,(R (R Z4649 u42 42) u106 106),Z314,Z314⟩,⟨Z1307,Z5262,Z1307,Z1307⟩,⟨Z2231,(R (R (R (R Z7432 u16 16) u24 24) u80 80) u88 88),Z2231,Z2231⟩,Z3359⟩,⟨⟨(R u91 Z541 91),Z4827,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u91 Z1445 91),(R (R Z5457 u42 42) u106 106),(R u91 Z1445 91),(R u91 Z1445 91)⟩,⟨(R (R Z2483 u80 80) u104 104),Z7736,(R (R Z2483 u80 80) u104 104),(R (R Z2483 u80 80) u104 104)⟩,Z3649⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4080,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z908,Z5012,Z908,Z908⟩,⟨(R u103 Z1796 103),(R (R Z5839 u42 42) u106 106),(R u103 Z1796 103),(R u103 Z1796 103)⟩,(R u113 Z2719 113)⟩,⟨⟨Z190,(R (R Z4286 u42 42) u106 106),Z190,Z190⟩,⟨(R u93 Z1083 93),(R (R Z5150 u42 42) u106 106),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R Z1976 u104 104),(R (R Z6977 u24 24) u88 88),(R Z1976 u104 104),(R Z1976 u104 104)⟩,Z2999⟩,⟨⟨Z343,Z4736,Z343,Z343⟩,⟨Z1344,Z5313,Z1344,Z1344⟩,⟨(R u60 Z2262 60),(R (R Z7469 u16 16) u80 80),(R u60 Z2262 60),(R u60 Z2262 60)⟩,Z3451⟩,⟨⟨Z565,Z4872,Z565,Z565⟩,⟨(R u93 Z1493 93),Z5510,(R u93 Z1493 93),(R u93 Z1493 93)⟩,(R u113 Z2517 113),Z3762⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4130,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z960 u27 27),Z5058,(R Z960 u27 27),(R Z960 u27 27)⟩,⟨(R u40 Z1825 40),(R (R Z6784 u16 16) u80 80),(R u40 Z1825 40),(R u40 Z1825 40)⟩,(R u126 Z2771 126)⟩,⟨⟨Z262,(R (R Z4395 u42 42) u106 106),Z262,Z262⟩,⟨(R Z1143 u88 88),Z5197,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u40 Z2044 40),Z7251,(R u40 Z2044 40),(R u40 Z2044 40)⟩,(R u60 Z3072 60)⟩,⟨⟨(R (R (R Z405 u80 80) u88 88) u104 104),Z4759,(R (R (R Z405 u80 80) u88 88) u104 104),(R (R (R Z405 u80 80) u88 88) u104 104)⟩,⟨(R u91 Z1392 91),Z5364,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u109 Z2319 109),(R (R Z7572 u24 24) u88 88),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3505⟩,⟨⟨Z600,Z4917,Z600,Z600⟩,⟨(R u93 Z1534 93),Z5555,(R u93 Z1534 93),(R u93 Z1534 93)⟩,(R u113 Z2554 113),Z3860⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4168,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z998,Z5084,Z998,Z998⟩,⟨Z1854,(R (R Z6823 u24 24) u88 88),Z1854,Z1854⟩,(R Z2810 u39 39)⟩,⟨⟨Z288,Z4536,Z288,Z288⟩,⟨Z1194,Z5224,Z1194,Z1194⟩,⟨Z2193,(R (R Z7406 u16 16) u80 80),Z2193,Z2193⟩,(R u128 (R u126 Z3304 126) 128)⟩,⟨⟨Z496,Z4793,Z496,Z496⟩,⟨(R u91 Z1412 91),Z5420,(R u91 Z1412 91),(R u91 Z1412 91)⟩,⟨(R u45 Z2386 45),(R (R Z7671 u24 24) u88 88),(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3595⟩,⟨⟨(R (R Z695 u13 13) u16 16),Z4942,(R (R Z695 u13 13) u16 16),(R (R Z695 u13 13) u16 16)⟩,⟨Z1606,Z5620,Z1606,Z1606⟩,(R u113 Z2602 113),Z3980⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4055,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4980,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1737 u42 42),(R (R Z5754 u42 42) u106 106),(R Z1737 u42 42),(R Z1737 u42 42)⟩,Z2667⟩,⟨⟨Z178,(R (R Z4228 u42 42) u106 106),Z178,Z178⟩,⟨(R Z1038 u88 88),Z5118,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R u40 Z1940 40),(R (R Z6917 u16 16) u80 80),(R u40 Z1940 40),(R u40 Z1940 40)⟩,(R u49 Z2895 49)⟩,⟨⟨Z328,(R (R Z4653 u42 42) u106 106),Z328,Z328⟩,⟨Z1321,(R (R Z5270 u42 42) u106 106),Z1321,Z1321⟩,⟨Z2238,(R (R Z7438 u16 16) u80 80),Z2238,Z2238⟩,Z3386⟩,⟨⟨Z545,Z4833,Z545,Z545⟩,⟨Z1456,(R (R Z5466 u42 42) u106 106),Z1456,Z1456⟩,⟨(R u49 Z2505 49),Z7756,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3691⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4094 u42 42) u106 106),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z923,Z5017,Z923,Z923⟩,⟨Z1801,(R (R Z6733 u16 16) u80 80),Z1801,Z1801⟩,Z2734⟩,⟨⟨(R u1 Z195 1),Z4326,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1114,(R (R Z5158 u42 42) u106 106),Z1114,Z1114⟩,⟨(R u103 Z2021 103),(R (R Z7108 u24 24) u88 88),(R u103 Z2021 103),(R u103 Z2021 103)⟩,(R u91 Z3041 91)⟩,⟨⟨Z347,Z4741,Z347,Z347⟩,⟨Z1350,(R (R Z5320 u42 42) u106 106),Z1350,Z1350⟩,⟨Z2286,(R (R Z7489 u24 24) u88 88),Z2286,Z2286⟩,Z3456⟩,⟨⟨Z573,Z4894,Z573,Z573⟩,⟨(R u29 Z1502 29),Z5516,(R u29 Z1502 29),(R u29 Z1502 29)⟩,(R u49 Z2523 49),Z3769⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4145,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u91 Z970 91),Z5064,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u40 Z1830 40),Z6793,(R u40 Z1830 40),(R u40 Z1830 40)⟩,(R u126 Z2775 126)⟩,⟨⟨Z266,Z4434,Z266,Z266⟩,⟨(R Z1147 u88 88),Z5202,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u40 Z2048 40),(R (R Z7297 u16 16) u80 80),(R u40 Z2048 40),(R u40 Z2048 40)⟩,(R (R u60 Z3078 60) u64 64)⟩,⟨⟨(R u65 Z440 65),Z4769,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u91 Z1396 91),Z5373,(R u91 Z1396 91),(R u91 Z1396 91)⟩,⟨(R u45 Z2331 45),(R (R Z7636 u24 24) u88 88),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3527⟩,⟨⟨Z607,Z4924,Z607,Z607⟩,⟨(R u29 Z1555 29),Z5572,(R u29 Z1555 29),(R u29 Z1555 29)⟩,(R u113 Z2558 113),Z3868⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4176,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1005,Z5092,Z1005,Z1005⟩,⟨Z1864,Z6833,Z1864,Z1864⟩,Z2820⟩,⟨⟨Z292,(R (R Z4563 u42 42) u106 106),Z292,Z292⟩,⟨(R Z1198 u88 88),Z5230,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2210,(R (R Z7416 u16 16) u80 80),Z2210,Z2210⟩,Z3319⟩,⟨⟨Z506,Z4803,Z506,Z506⟩,⟨(R u60 Z1426 60),Z5425,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u109 Z2409 109),Z7688,(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3615⟩,⟨⟨(R (R Z719 u77 77) u80 80),Z4952,(R (R Z719 u77 77) u80 80),(R (R Z719 u77 77) u80 80)⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R Z5634 u42 42) u106 106),(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,(R u113 Z2612 113),Z3992⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4062,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z883,Z4986,Z883,Z883⟩,⟨(R Z1759 u106 106),(R (R Z5770 u42 42) u106 106),(R Z1759 u106 106),(R Z1759 u106 106)⟩,(R Z2676 u124 124)⟩,⟨⟨Z182,Z4240,Z182,Z182⟩,⟨Z1042,Z5123,Z1042,Z1042⟩,⟨Z1967,(R (R Z6935 u16 16) u80 80),Z1967,Z1967⟩,(R u113 Z2933 113)⟩,⟨⟨Z332,(R (R Z4659 u42 42) u106 106),Z332,Z332⟩,⟨Z1328,Z5279,Z1328,Z1328⟩,⟨Z2242,(R (R Z7446 u16 16) u80 80),Z2242,Z2242⟩,Z3422⟩,⟨⟨(R u91 Z550 91),(R (R Z4852 u42 42) u106 106),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u29 Z1474 29),Z5475,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u113 Z2509 113),Z7818,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3724⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4100,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z928,Z5025,Z928,Z928⟩,⟨Z1815,(R (R Z6764 u16 16) u80 80),Z1815,Z1815⟩,(R Z2758 u62 62)⟩,⟨⟨(R u65 Z227 65),Z4348,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1119 u24 24),(R (R Z5172 u42 42) u106 106),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨(R (R u103 Z2025 103) u104 104),(R (R Z7195 u16 16) u80 80),(R (R u103 Z2025 103) u104 104),(R (R u103 Z2025 103) u104 104)⟩,(R u60 Z3055 60)⟩,⟨⟨(R u40 Z366 40),Z4746,(R u40 Z366 40),(R u40 Z366 40)⟩,⟨Z1355,Z5330,Z1355,Z1355⟩,⟨(R (R Z2294 u106 106) u124 124),(R (R Z7501 u24 24) u88 88),(R (R Z2294 u106 106) u124 124),(R (R Z2294 u106 106) u124 124)⟩,Z3464⟩,⟨⟨Z581,Z4907,Z581,Z581⟩,⟨(R u29 Z1508 29),(R (R Z5535 u42 42) u106 106),(R u29 Z1508 29),(R u29 Z1508 29)⟩,(R u49 Z2529 49),Z3811⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4151,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u91 Z980 91),Z5069,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u40 Z1835 40),Z6799,(R u40 Z1835 40),(R u40 Z1835 40)⟩,(R u126 Z2780 126)⟩,⟨⟨Z277,Z4516,Z277,Z277⟩,⟨(R Z1169 u24 24),Z5211,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨(R u40 (R Z2052 u39 39) 40),Z7383,(R u40 (R Z2052 u39 39) 40),(R u40 (R Z2052 u39 39) 40)⟩,(R u128 (R u126 Z3198 126) 128)⟩,⟨⟨Z459,Z4775,Z459,Z459⟩,⟨(R u91 Z1404 91),Z5385,(R u91 Z1404 91),(R u91 Z1404 91)⟩,⟨(R u126 (R u109 Z2358 109) 126),(R (R Z7641 u24 24) u88 88),(R u126 (R u109 Z2358 109) 126),(R u126 (R u109 Z2358 109) 126)⟩,Z3536⟩,⟨⟨(R Z614 u80 80),(R (R Z4930 u42 42) u106 106),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u63 (R u29 Z1568 29) 63),(R (R Z5601 u42 42) u106 106),(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,(R u49 Z2578 49),Z3882⟩⟩,⟨⟨⟨Z159,Z4198,Z159,Z159⟩,⟨(R Z1014 u24 24),Z5097,(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨(R Z1869 u104 104),Z6845,(R Z1869 u104 104),(R Z1869 u104 104)⟩,(R Z2835 u127 127)⟩,⟨⟨Z296,(R (R Z4594 u42 42) u106 106),Z296,Z296⟩,⟨(R u29 Z1260 29),Z5238,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z2218,(R (R (R (R Z7423 u16 16) u24 24) u80 80) u88 88),Z2218,Z2218⟩,Z3325⟩,⟨⟨(R Z510 u106 106),Z4809,(R Z510 u106 106),(R Z510 u106 106)⟩,⟨Z1430,Z5433,Z1430,Z1430⟩,⟨(R u109 Z2421 109),Z7715,(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3619⟩,⟨⟨Z724,Z4957,Z724,Z724⟩,⟨(R (R Z1653 u80 80) u88 88),Z5708,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,(R u113 Z2616 113),Z4012⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4067,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z901,(R (R Z5005 u42 42) u106 106),Z901,Z901⟩,⟨(R Z1763 u106 106),Z5802,(R Z1763 u106 106),(R Z1763 u106 106)⟩,(R u49 Z2682 49)⟩,⟨⟨Z186,Z4270,Z186,Z186⟩,⟨(R u93 Z1070 93),Z5142,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R Z1972 u104 104),(R (R Z6941 u16 16) u80 80),(R Z1972 u104 104),(R Z1972 u104 104)⟩,Z2946⟩,⟨⟨(R u103 Z336 103),Z4680,(R u103 Z336 103),(R u103 Z336 103)⟩,⟨Z1335,(R (R Z5293 u42 42) u106 106),Z1335,Z1335⟩,⟨(R u60 Z2252 60),(R (R Z7454 u16 16) u80 80),(R u60 Z2252 60),(R u60 Z2252 60)⟩,Z3433⟩,⟨⟨Z556,Z4863,Z556,Z556⟩,⟨(R u93 Z1485 93),(R (R Z5489 u42 42) u106 106),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u113 Z2513 113),Z7830,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4108,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z933,Z5042,Z933,Z933⟩,⟨Z1821,(R (R Z6780 u16 16) u80 80),Z1821,Z1821⟩,Z2764⟩,⟨⟨Z247,Z4378,Z247,Z247⟩,⟨Z1131,Z5179,Z1131,Z1131⟩,⟨(R u103 Z2029 103),(R (R Z7231 u24 24) u88 88),(R u103 Z2029 103),(R u103 Z2029 103)⟩,(R u60 Z3062 60)⟩,⟨⟨(R (R Z401 u80 80) u104 104),Z4754,(R (R Z401 u80 80) u104 104),(R (R Z401 u80 80) u104 104)⟩,⟨Z1359,Z5341,Z1359,Z1359⟩,⟨(R u109 Z2313 109),Z7516,(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3489⟩,⟨⟨(R Z591 u16 16),Z4912,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u126 (R u93 Z1530 93) 126),(R (R Z5544 u42 42) u106 106),(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,(R u113 Z2549 113),Z3829⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4162 u42 42) u106 106),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z991,Z5079,Z991,Z991⟩,⟨Z1847,Z6811,Z1847,Z1847⟩,(R u63 Z2792 63)⟩,⟨⟨Z284,(R (R Z4528 u42 42) u106 106),Z284,Z284⟩,⟨Z1187,Z5216,Z1187,Z1187⟩,⟨(R u109 Z2122 109),(R (R Z7401 u16 16) u80 80),(R u109 Z2122 109),(R u109 Z2122 109)⟩,(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩,⟨⟨(R Z483 u42 42),Z4785,(R Z483 u42 42),(R Z483 u42 42)⟩,⟨(R u91 Z1408 91),(R (R Z5399 u42 42) u106 106),(R u91 Z1408 91),(R u91 Z1408 91)⟩,⟨(R u126 (R u109 Z2365 109) 126),(R (R Z7647 u24 24) u88 88),(R u126 (R u109 Z2365 109) 126),(R u126 (R u109 Z2365 109) 126)⟩,Z3566⟩,⟨⟨Z671,Z4937,Z671,Z671⟩,⟨(R u93 Z1582 93),(R (R Z5610 u42 42) u106 106),(R u93 Z1582 93),(R u93 Z1582 93)⟩,(R u49 Z2588 49),Z3886⟩⟩,⟨⟨⟨Z166,Z4211,Z166,Z166⟩,⟨Z1023,Z5105,Z1023,Z1023⟩,⟨(R u109 Z1905 109),Z6851,(R u109 Z1905 109),(R u109 Z1905 109)⟩,(R u40 Z2846 40)⟩,⟨⟨Z300,Z4599,Z300,Z300⟩,⟨(R u93 Z1287 93),Z5243,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2222,(R (R (R (R Z7428 u16 16) u24 24) u80 80) u88 88),Z2222,Z2222⟩,Z3339⟩,⟨⟨Z517,Z4817,Z517,Z517⟩,⟨(R u91 Z1440 91),Z5438,(R u91 Z1440 91),(R u91 Z1440 91)⟩,⟨(R u40 Z2446 40),Z7720,(R u40 Z2446 40),(R u40 Z2446 40)⟩,Z3635⟩,⟨⟨(R (R Z772 u77 77) u80 80),Z4966,(R (R Z772 u77 77) u80 80),(R (R Z772 u77 77) u80 80)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5719,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u60 Z2643 60),(R (R Z4023 u42 42) u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z4050,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4973,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1712,Z5738,Z1712,Z1712⟩,Z2661⟩,⟨⟨Z175,Z4220,Z175,Z175⟩,⟨Z1035,Z5111,Z1035,Z1035⟩,⟨(R u40 Z1927 40),Z6869,(R u40 Z1927 40),(R u40 Z1927 40)⟩,(R u128 Z2871 128)⟩,⟨⟨Z317,(R (R Z4650 u42 42) u106 106),Z317,Z317⟩,⟨Z1309,Z5263,Z1309,Z1309⟩,⟨Z2233,(R (R Z7434 u16 16) u80 80),Z2233,Z2233⟩,Z3382⟩,⟨⟨Z542,Z4828,Z542,Z542⟩,⟨(R u91 Z1447 91),Z5458,(R u91 Z1447 91),(R u91 Z1447 91)⟩,⟨(R u49 Z2490 49),Z7738,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3675⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4083,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z920,(R (R Z5014 u42 42) u106 106),Z920,Z920⟩,⟨(R u103 Z1797 103),(R (R Z5843 u42 42) u106 106),(R u103 Z1797 103),(R u103 Z1797 103)⟩,(R u113 Z2720 113)⟩,⟨⟨Z191,Z4298,Z191,Z191⟩,⟨Z1091,Z5151,Z1091,Z1091⟩,⟨(R u103 Z2015 103),(R (R Z7068 u16 16) u80 80),(R u103 Z2015 103),(R u103 Z2015 103)⟩,(R u63 (R u60 Z3000 60) 63)⟩,⟨⟨(R u103 Z344 103),Z4737,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1347,Z5314,Z1347,Z1347⟩,⟨Z2273,(R (R Z7471 u16 16) u80 80),Z2273,Z2273⟩,Z3452⟩,⟨⟨Z567,(R (R Z4883 u42 42) u106 106),Z567,Z567⟩,⟨(R (R u93 (R Z1499 u77 77) 93) u125 125),Z5511,(R (R u93 (R Z1499 u77 77) 93) u125 125),(R (R u93 (R Z1499 u77 77) 93) u125 125)⟩,(R u113 Z2518 113),Z3763⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4132,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u91 Z967 91),Z5060,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1827,(R (R Z6786 u16 16) u80 80),Z1827,Z1827⟩,Z2772⟩,⟨⟨Z263,Z4402,Z263,Z263⟩,⟨(R Z1144 u88 88),Z5198,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u40 Z2045 40),Z7259,(R u40 Z2045 40),(R u40 Z2045 40)⟩,(R (R u60 Z3073 60) u64 64)⟩,⟨⟨Z406,(R (R Z4761 u42 42) u106 106),Z406,Z406⟩,⟨(R u91 Z1393 91),(R (R Z5366 u42 42) u106 106),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u109 Z2322 109),Z7582,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3506⟩,⟨⟨Z601,Z4921,Z601,Z601⟩,⟨(R u126 (R u93 Z1535 93) 126),(R (R Z5566 u42 42) u106 106),(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,(R u113 Z2555 113),Z3861⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4170,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z999,Z5088,Z999,Z999⟩,⟨Z1858,(R (R Z6825 u24 24) u88 88),Z1858,Z1858⟩,(R u103 Z2816 103)⟩,⟨⟨Z289,Z4538,Z289,Z289⟩,⟨(R Z1195 u88 88),Z5225,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2198,(R (R Z7408 u16 16) u80 80),Z2198,Z2198⟩,(R u128 (R u126 Z3305 126) 128)⟩,⟨⟨Z497,Z4794,Z497,Z497⟩,⟨Z1413,Z5421,Z1413,Z1413⟩,⟨(R u63 (R u45 Z2394 45) 63),(R (R Z7673 u24 24) u88 88),(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩,Z3596⟩,⟨⟨(R Z696 u13 13),Z4943,(R Z696 u13 13),(R Z696 u13 13)⟩,⟨(R (R Z1627 u16 16) u24 24),Z5621,(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,(R u113 Z2603 113),Z3983⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4056,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4982,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1750,Z5757,Z1750,Z1750⟩,Z2670⟩,⟨⟨Z179,Z4232,Z179,Z179⟩,⟨Z1039,(R (R Z5120 u42 42) u106 106),Z1039,Z1039⟩,⟨Z1949,(R (R Z6932 u16 16) u80 80),Z1949,Z1949⟩,(R u113 Z2921 113)⟩,⟨⟨Z329,(R (R Z4655 u42 42) u106 106),Z329,Z329⟩,⟨Z1322,Z5271,Z1322,Z1322⟩,⟨Z2239,(R (R Z7439 u16 16) u80 80),Z2239,Z2239⟩,Z3395⟩,⟨⟨(R u91 Z546 91),Z4834,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R Z1465 u124 124),Z5467,(R Z1465 u124 124),(R Z1465 u124 124)⟩,⟨(R u113 Z2506 113),Z7757,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3716⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4095 u42 42) u106 106),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z924,(R (R Z5022 u42 42) u106 106),Z924,Z924⟩,⟨(R u103 Z1808 103),(R (R Z6749 u16 16) u80 80),(R u103 Z1808 103),(R u103 Z1808 103)⟩,Z2750⟩,⟨⟨(R u1 Z206 1),Z4332,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R Z1116 u24 24),Z5159,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨(R u103 Z2022 103),(R (R (R (R Z7190 u16 16) u24 24) u80 80) u88 88),(R u103 Z2022 103),(R u103 Z2022 103)⟩,(R u91 Z3045 91)⟩,⟨⟨Z353,Z4742,Z353,Z353⟩,⟨Z1351,Z5321,Z1351,Z1351⟩,⟨(R (R Z2289 u106 106) u124 124),Z7490,(R (R Z2289 u106 106) u124 124),(R (R Z2289 u106 106) u124 124)⟩,Z3460⟩,⟨⟨Z575,Z4904,Z575,Z575⟩,⟨(R u29 Z1503 29),Z5517,(R u29 Z1503 29),(R u29 Z1503 29)⟩,(R u49 Z2525 49),Z3773⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4146,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u91 Z971 91),(R (R Z5066 u42 42) u106 106),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u40 Z1831 40),(R (R Z6794 u24 24) u88 88),(R u40 Z1831 40),(R u40 Z1831 40)⟩,Z2776⟩,⟨⟨Z267,(R (R Z4442 u42 42) u106 106),Z267,Z267⟩,⟨Z1148,Z5203,Z1148,Z1148⟩,⟨(R u40 Z2049 40),(R (R Z7302 u16 16) u80 80),(R u40 Z2049 40),(R u40 Z2049 40)⟩,(R u128 (R u126 Z3195 126) 128)⟩,⟨⟨(R u65 Z441 65),Z4771,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u91 Z1400 91),Z5377,(R u91 Z1400 91),(R u91 Z1400 91)⟩,⟨(R u45 Z2333 45),(R (R Z7637 u24 24) u88 88),(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3528⟩,⟨⟨Z611,Z4926,Z611,Z611⟩,⟨(R u29 Z1556 29),Z5573,(R u29 Z1556 29),(R u29 Z1556 29)⟩,Z2574,Z3875⟩⟩,⟨⟨⟨Z139,Z4190,Z139,Z139⟩,⟨Z1009,Z5093,Z1009,Z1009⟩,⟨(R Z1865 u104 104),Z6841,(R Z1865 u104 104),(R Z1865 u104 104)⟩,(R u103 Z2823 103)⟩,⟨⟨Z293,(R (R Z4564 u42 42) u106 106),Z293,Z293⟩,⟨(R Z1199 u88 88),Z5231,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2211,(R (R Z7417 u16 16) u80 80),Z2211,Z2211⟩,Z3320⟩,⟨⟨(R Z507 u106 106),Z4804,(R Z507 u106 106),(R Z507 u106 106)⟩,⟨Z1427,Z5426,Z1427,Z1427⟩,⟨(R u109 (R u103 Z2410 103) 109),Z7691,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,Z3616⟩,⟨⟨(R (R Z720 u77 77) u80 80),Z4953,(R (R Z720 u77 77) u80 80),(R (R Z720 u77 77) u80 80)⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),Z5638,(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,(R u113 Z2613 113),Z3996⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4064,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z894,Z4987,Z894,Z894⟩,⟨(R Z1760 u106 106),(R (R Z5796 u42 42) u106 106),(R Z1760 u106 106),(R Z1760 u106 106)⟩,(R Z2678 u124 124)⟩,⟨⟨Z183,Z4254,Z183,Z183⟩,⟨(R u29 Z1044 29),Z5138,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1968,(R (R Z6936 u16 16) u80 80),Z1968,Z1968⟩,(R u113 Z2934 113)⟩,⟨⟨(R u103 Z333 103),(R (R Z4660 u42 42) u106 106),(R u103 Z333 103),(R u103 Z333 103)⟩,⟨Z1329,Z5280,Z1329,Z1329⟩,⟨(R u60 Z2248 60),(R (R Z7447 u16 16) u80 80),(R u60 Z2248 60),(R u60 Z2248 60)⟩,Z3424⟩,⟨⟨Z551,Z4854,Z551,Z551⟩,⟨(R u29 Z1477 29),Z5476,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u113 Z2510 113),Z7820,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3735⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4102,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z930,(R (R Z5036 u42 42) u106 106),Z930,Z930⟩,⟨Z1818,(R (R Z6767 u24 24) u88 88),Z1818,Z1818⟩,(R Z2760 u62 62)⟩,⟨⟨(R u65 Z232 65),Z4349,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1121 u24 24),(R (R Z5173 u42 42) u106 106),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨(R (R u103 Z2026 103) u104 104),(R (R Z7197 u16 16) u80 80),(R (R u103 Z2026 103) u104 104),(R (R u103 Z2026 103) u104 104)⟩,(R u60 Z3056 60)⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z4747,(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨Z1356,(R (R Z5333 u42 42) u106 106),Z1356,Z1356⟩,⟨(R u45 Z2297 45),(R (R Z7505 u24 24) u88 88),(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3465⟩,⟨⟨Z585,Z4908,Z585,Z585⟩,⟨(R u93 Z1527 93),Z5536,(R u93 Z1527 93),(R u93 Z1527 93)⟩,(R u49 Z2530 49),Z3813⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4152,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u91 Z982 91),Z5074,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u40 Z1836 40),Z6800,(R u40 Z1836 40),(R u40 Z1836 40)⟩,Z2783⟩,⟨⟨Z281,Z4520,Z281,Z281⟩,⟨(R Z1170 u24 24),Z5212,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨(R u40 (R Z2053 u39 39) 40),(R (R Z7398 u16 16) u80 80),(R u40 (R Z2053 u39 39) 40),(R u40 (R Z2053 u39 39) 40)⟩,(R u128 (R u126 Z3199 126) 128)⟩,⟨⟨Z465,(R (R Z4777 u42 42) u106 106),Z465,Z465⟩,⟨(R u91 Z1405 91),Z5386,(R u91 Z1405 91),(R u91 Z1405 91)⟩,⟨(R u109 Z2359 109),(R (R Z7643 u24 24) u88 88),(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3540⟩,⟨⟨Z615,Z4931,Z615,Z615⟩,⟨(R u63 (R u29 Z1569 29) 63),Z5602,(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,(R u49 Z2579 49),Z3883⟩⟩,⟨⟨⟨Z160,Z4200,Z160,Z160⟩,⟨Z1017,Z5098,Z1017,Z1017⟩,⟨(R Z1870 u104 104),Z6846,(R Z1870 u104 104),(R Z1870 u104 104)⟩,Z2840⟩,⟨⟨Z297,(R (R Z4595 u42 42) u106 106),Z297,Z297⟩,⟨(R u29 Z1261 29),(R (R Z5240 u42 42) u106 106),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z2219,(R (R (R (R Z7424 u16 16) u24 24) u80 80) u88 88),Z2219,Z2219⟩,Z3333⟩,⟨⟨(R Z511 u106 106),Z4813,(R Z511 u106 106),(R Z511 u106 106)⟩,⟨(R u60 Z1431 60),Z5434,(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨(R u109 (R u103 Z2423 103) 109),Z7716,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,Z3620⟩,⟨⟨(R (R Z747 u13 13) u16 16),(R (R Z4959 u42 42) u106 106),(R (R Z747 u13 13) u16 16),(R (R Z747 u13 13) u16 16)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5710 u42 42) u106 106),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u113 Z2617 113),Z4014⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4068,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z905,Z5006,Z905,Z905⟩,⟨Z1765,Z5803,Z1765,Z1765⟩,(R u49 Z2694 49)⟩,⟨⟨Z187,Z4276,Z187,Z187⟩,⟨(R u93 Z1076 93),Z5143,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R Z1973 u104 104),(R (R Z6943 u16 16) u80 80),(R Z1973 u104 104),(R Z1973 u104 104)⟩,(R u126 Z2979 126)⟩,⟨⟨Z340,Z4733,Z340,Z340⟩,⟨Z1341,(R (R Z5294 u42 42) u106 106),Z1341,Z1341⟩,⟨(R u60 Z2259 60),(R (R Z7455 u16 16) u80 80),(R u60 Z2259 60),(R u60 Z2259 60)⟩,Z3434⟩,⟨⟨(R u91 Z557 91),Z4864,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u93 Z1486 93),(R (R Z5490 u42 42) u106 106),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u113 Z2514 113),Z7840,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3758⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4122,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z934,Z5043,Z934,Z934⟩,⟨Z1822,(R (R (R (R Z6781 u16 16) u24 24) u80 80) u88 88),Z1822,Z1822⟩,(R u126 Z2768 126)⟩,⟨⟨Z255,Z4386,Z255,Z255⟩,⟨Z1139,Z5193,Z1139,Z1139⟩,⟨(R u40 Z2041 40),(R (R Z7232 u24 24) u88 88),(R u40 Z2041 40),(R u40 Z2041 40)⟩,(R u60 Z3066 60)⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z4755,(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨(R u91 Z1388 91),(R (R Z5345 u42 42) u106 106),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u109 Z2314 109),Z7546,(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3491⟩,⟨⟨Z593,(R (R Z4914 u42 42) u106 106),Z593,Z593⟩,⟨(R u93 Z1531 93),Z5547,(R u93 Z1531 93),(R u93 Z1531 93)⟩,(R u113 Z2550 113),Z3830⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4163 u42 42) u106 106),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z992,(R (R Z5081 u42 42) u106 106),Z992,Z992⟩,⟨Z1848,Z6812,Z1848,Z1848⟩,(R u63 Z2796 63)⟩,⟨⟨Z285,Z4530,Z285,Z285⟩,⟨Z1190,Z5217,Z1190,Z1190⟩,⟨(R u109 Z2128 109),(R (R Z7402 u16 16) u80 80),(R u109 Z2128 109),(R u109 Z2128 109)⟩,(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩,⟨⟨Z486,Z4789,Z486,Z486⟩,⟨(R u91 Z1409 91),Z5403,(R u91 Z1409 91),(R u91 Z1409 91)⟩,⟨Z2382,(R (R Z7648 u24 24) u88 88),Z2382,Z2382⟩,Z3589⟩,⟨⟨(R (R Z692 u13 13) u16 16),Z4938,(R (R Z692 u13 13) u16 16),(R (R Z692 u13 13) u16 16)⟩,⟨(R u93 (R u91 Z1590 91) 93),Z5612,(R u93 (R u91 Z1590 91) 93),(R u93 (R u91 Z1590 91) 93)⟩,(R u49 Z2589 49),Z3974⟩⟩,⟨⟨⟨Z167,Z4212,Z167,Z167⟩,⟨Z1024,Z5106,Z1024,Z1024⟩,⟨(R u109 Z1906 109),Z6853,(R u109 Z1906 109),(R u109 Z1906 109)⟩,(R u40 Z2852 40)⟩,⟨⟨Z302,Z4600,Z302,Z302⟩,⟨(R u93 (R u91 Z1292 91) 93),Z5258,(R u93 (R u91 Z1292 91) 93),(R u93 (R u91 Z1292 91) 93)⟩,⟨Z2223,(R (R (R (R Z7429 u16 16) u24 24) u80 80) u88 88),Z2223,Z2223⟩,Z3341⟩,⟨⟨Z519,(R (R Z4819 u42 42) u106 106),Z519,Z519⟩,⟨(R u91 Z1441 91),Z5439,(R u91 Z1441 91),(R u91 Z1441 91)⟩,⟨(R (R Z2458 u16 16) u64 64),Z7721,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3637⟩,⟨⟨(R (R Z773 u77 77) u80 80),Z4968,(R (R Z773 u77 77) u80 80),(R (R Z773 u77 77) u80 80)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5720,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u60 Z2645 60),(R (R Z4024 u42 42) u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4052,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4974,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1735,Z5739,Z1735,Z1735⟩,Z2664⟩,⟨⟨Z176,(R (R Z4226 u42 42) u106 106),Z176,Z176⟩,⟨(R Z1036 u88 88),Z5116,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R u40 Z1936 40),(R (R Z6886 u16 16) u80 80),(R u40 Z1936 40),(R u40 Z1936 40)⟩,(R u128 Z2877 128)⟩,⟨⟨(R Z323 u39 39),(R (R Z4651 u42 42) u106 106),(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1310,Z5264,Z1310,Z1310⟩,⟨Z2236,(R (R Z7435 u16 16) u80 80),Z2236,Z2236⟩,Z3384⟩,⟨⟨Z543,Z4829,Z543,Z543⟩,⟨Z1451,Z5459,Z1451,Z1451⟩,⟨(R u49 Z2491 49),Z7739,(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3689⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4084,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z921,Z5015,Z921,Z921⟩,⟨(R u103 Z1798 103),Z5853,(R u103 Z1798 103),(R u103 Z1798 103)⟩,(R u113 Z2726 113)⟩,⟨⟨Z192,Z4314,Z192,Z192⟩,⟨Z1095,Z5152,Z1095,Z1095⟩,⟨(R u103 Z2016 103),(R (R (R (R Z7070 u16 16) u24 24) u80 80) u88 88),(R u103 Z2016 103),(R u103 Z2016 103)⟩,(R u63 (R u60 Z3004 60) 63)⟩,⟨⟨(R u103 Z345 103),Z4738,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1348,Z5316,Z1348,Z1348⟩,⟨Z2275,(R (R Z7474 u16 16) u80 80),Z2275,Z2275⟩,Z3454⟩,⟨⟨Z568,(R (R Z4884 u42 42) u106 106),Z568,Z568⟩,⟨Z1500,(R (R Z5514 u42 42) u106 106),Z1500,Z1500⟩,(R u113 Z2519 113),Z3764⟩⟩,⟨⟨⟨Z87,Z4134,Z87,Z87⟩,⟨Z968,Z5062,Z968,Z968⟩,⟨Z1828,(R (R Z6787 u16 16) u80 80),Z1828,Z1828⟩,Z2773⟩,⟨⟨Z264,Z4406,Z264,Z264⟩,⟨(R Z1145 u88 88),Z5199,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u40 Z2046 40),Z7278,(R u40 Z2046 40),(R u40 Z2046 40)⟩,(R (R u60 Z3075 60) u64 64)⟩,⟨⟨(R u1 Z408 1),Z4763,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u91 Z1394 91),Z5367,(R u91 Z1394 91),(R u91 Z1394 91)⟩,⟨(R (R u109 (R Z2328 u77 77) 109) u125 125),Z7612,(R (R u109 (R Z2328 u77 77) 109) u125 125),(R (R u109 (R Z2328 u77 77) 109) u125 125)⟩,Z3512⟩,⟨⟨Z605,Z4922,Z605,Z605⟩,⟨(R u126 (R u93 Z1536 93) 126),(R (R Z5567 u42 42) u106 106),(R u126 (R u93 Z1536 93) 126),(R u126 (R u93 Z1536 93) 126)⟩,(R u113 Z2556 113),Z3864⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4172,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1003,Z5089,Z1003,Z1003⟩,⟨Z1859,Z6829,Z1859,Z1859⟩,Z2817⟩,⟨⟨Z290,Z4540,Z290,Z290⟩,⟨(R Z1196 u88 88),Z5226,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2199,(R (R (R (R Z7411 u16 16) u24 24) u80 80) u88 88),Z2199,Z2199⟩,(R u128 (R u126 Z3306 126) 128)⟩,⟨⟨Z499,Z4800,Z499,Z499⟩,⟨Z1424,Z5422,Z1424,Z1424⟩,⟨(R u45 Z2395 45),(R (R Z7674 u24 24) u88 88),(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3613⟩,⟨⟨Z714,Z4947,Z714,Z714⟩,⟨(R (R Z1628 u24 24) u64 64),(R (R Z5632 u42 42) u106 106),(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,(R u113 Z2604 113),Z3984⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4058,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R (R Z4984 u42 42) u106 106),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1751,(R (R Z5768 u42 42) u106 106),Z1751,Z1751⟩,Z2673⟩,⟨⟨Z180,Z4238,Z180,Z180⟩,⟨(R Z1040 u88 88),Z5121,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1956,(R (R Z6933 u16 16) u80 80),Z1956,Z1956⟩,(R u113 Z2927 113)⟩,⟨⟨(R u103 Z330 103),(R (R Z4656 u42 42) u106 106),(R u103 Z330 103),(R u103 Z330 103)⟩,⟨Z1323,Z5273,Z1323,Z1323⟩,⟨Z2240,(R (R Z7441 u16 16) u80 80),Z2240,Z2240⟩,Z3412⟩,⟨⟨Z547,Z4849,Z547,Z547⟩,⟨(R u29 Z1468 29),Z5468,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u113 Z2507 113),Z7776,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3719⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4096 u42 42) u106 106),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z926,Z5023,Z926,Z926⟩,⟨(R u103 Z1809 103),(R (R Z6752 u24 24) u88 88),(R u103 Z1809 103),(R u103 Z1809 103)⟩,Z2753⟩,⟨⟨(R u65 Z221 65),(R (R Z4343 u42 42) u106 106),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1117 u24 24),Z5160,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨(R u103 Z2023 103),(R (R Z7191 u16 16) u80 80),(R u103 Z2023 103),(R u103 Z2023 103)⟩,(R (R Z3046 u124 124) u127 127)⟩,⟨⟨(R u40 Z357 40),(R (R Z4744 u42 42) u106 106),(R u40 Z357 40),(R u40 Z357 40)⟩,⟨Z1353,Z5322,Z1353,Z1353⟩,⟨(R (R Z2291 u106 106) u124 124),Z7494,(R (R Z2291 u106 106) u124 124),(R (R Z2291 u106 106) u124 124)⟩,Z3462⟩,⟨⟨Z579,Z4905,Z579,Z579⟩,⟨(R u29 Z1505 29),Z5532,(R u29 Z1505 29),(R u29 Z1505 29)⟩,(R u49 Z2526 49),Z3794⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4148,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z972,Z5067,Z972,Z972⟩,⟨Z1833,Z6795,Z1833,Z1833⟩,(R u126 Z2777 126)⟩,⟨⟨Z275,Z4449,Z275,Z275⟩,⟨Z1164,Z5204,Z1164,Z1164⟩,⟨(R u40 Z2050 40),(R (R Z7336 u24 24) u88 88),(R u40 Z2050 40),(R u40 Z2050 40)⟩,(R u128 (R u126 Z3196 126) 128)⟩,⟨⟨(R u65 Z447 65),Z4773,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u91 Z1401 91),(R (R Z5383 u42 42) u106 106),(R u91 Z1401 91),(R u91 Z1401 91)⟩,⟨(R u45 Z2338 45),(R (R Z7638 u24 24) u88 88),(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3530⟩,⟨⟨(R Z612 u80 80),Z4927,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u63 (R u29 Z1557 29) 63),Z5598,(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,Z2575,Z3880⟩⟩,⟨⟨⟨Z141,Z4194,Z141,Z141⟩,⟨(R Z1010 u24 24),(R (R Z5095 u42 42) u106 106),(R Z1010 u24 24),(R Z1010 u24 24)⟩,⟨(R Z1866 u104 104),Z6842,(R Z1866 u104 104),(R Z1866 u104 104)⟩,(R u103 Z2829 103)⟩,⟨⟨Z294,Z4568,Z294,Z294⟩,⟨Z1200,Z5236,Z1200,Z1200⟩,⟨Z2212,(R (R Z7420 u16 16) u80 80),Z2212,Z2212⟩,Z3321⟩,⟨⟨(R Z508 u106 106),(R (R Z4806 u42 42) u106 106),(R Z508 u106 106),(R Z508 u106 106)⟩,⟨(R u60 Z1428 60),Z5427,(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R u109 Z2412 109),Z7699,(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3617⟩,⟨⟨(R (R Z721 u77 77) u80 80),Z4955,(R (R Z721 u77 77) u80 80),(R (R Z721 u77 77) u80 80)⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),Z5639,(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,(R u113 Z2614 113),Z4006⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4065,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z896,Z5002,Z896,Z896⟩,⟨Z1761,(R (R Z5797 u42 42) u106 106),Z1761,Z1761⟩,(R Z2679 u124 124)⟩,⟨⟨Z184,Z4258,Z184,Z184⟩,⟨(R u29 Z1050 29),Z5139,(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z1969,(R (R Z6937 u16 16) u80 80),Z1969,Z1969⟩,(R u113 Z2939 113)⟩,⟨⟨Z334,Z4677,Z334,Z334⟩,⟨Z1330,Z5281,Z1330,Z1330⟩,⟨Z2249,(R (R Z7448 u16 16) u80 80),Z2249,Z2249⟩,Z3427⟩,⟨⟨(R u91 Z554 91),Z4859,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R (R u29 (R Z1483 u13 13) 29) u61 61),Z5477,(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R u29 (R Z1483 u13 13) 29) u61 61)⟩,⟨(R u113 Z2511 113),Z7821,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3739⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4105,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z931,(R (R Z5037 u42 42) u106 106),Z931,Z931⟩,⟨(R u40 Z1819 40),Z6770,(R u40 Z1819 40),(R u40 Z1819 40)⟩,(R u126 Z2762 126)⟩,⟨⟨(R u65 Z233 65),Z4356,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1127,(R (R Z5174 u42 42) u106 106),Z1127,Z1127⟩,⟨(R (R u103 Z2027 103) u104 104),(R (R Z7227 u24 24) u88 88),(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,(R u60 Z3060 60)⟩,⟨⟨Z380,Z4751,Z380,Z380⟩,⟨Z1357,Z5335,Z1357,Z1357⟩,⟨(R u45 Z2298 45),(R (R Z7506 u24 24) u88 88),(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3467⟩,⟨⟨(R Z588 u16 16),Z4910,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u93 Z1528 93),Z5537,(R u93 Z1528 93),(R u93 Z1528 93)⟩,(R u49 Z2531 49),Z3823⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4154,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z985,Z5077,Z985,Z985⟩,⟨(R u40 Z1837 40),(R (R Z6806 u24 24) u88 88),(R u40 Z1837 40),(R u40 Z1837 40)⟩,Z2787⟩,⟨⟨Z282,(R (R Z4526 u42 42) u106 106),Z282,Z282⟩,⟨(R Z1172 u24 24),Z5213,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R u40 (R Z2055 u39 39) 40),(R (R (R (R Z7399 u16 16) u24 24) u80 80) u88 88),(R u40 (R Z2055 u39 39) 40),(R u40 (R Z2055 u39 39) 40)⟩,(R u126 (R Z3209 u125 125) 126)⟩,⟨⟨Z471,Z4779,Z471,Z471⟩,⟨(R u91 Z1406 91),(R (R Z5397 u42 42) u106 106),(R u91 Z1406 91),(R u91 Z1406 91)⟩,⟨(R u126 (R u109 Z2363 109) 126),(R (R Z7645 u24 24) u88 88),(R u126 (R u109 Z2363 109) 126),(R u126 (R u109 Z2363 109) 126)⟩,Z3563⟩,⟨⟨(R Z616 u80 80),Z4932,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u93 (R u91 Z1580 91) 93),Z5603,(R u93 (R u91 Z1580 91) 93),(R u93 (R u91 Z1580 91) 93)⟩,(R u49 Z2586 49),Z3884⟩⟩,⟨⟨⟨Z164,Z4202,Z164,Z164⟩,⟨Z1018,Z5102,Z1018,Z1018⟩,⟨Z1871,Z6849,Z1871,Z1871⟩,Z2841⟩,⟨⟨Z298,(R (R Z4596 u42 42) u106 106),Z298,Z298⟩,⟨(R u93 (R u91 Z1281 91) 93),Z5241,(R u93 (R u91 Z1281 91) 93),(R u93 (R u91 Z1281 91) 93)⟩,⟨Z2220,(R (R (R (R Z7425 u16 16) u24 24) u80 80) u88 88),Z2220,Z2220⟩,Z3335⟩,⟨⟨Z512,Z4815,Z512,Z512⟩,⟨(R u60 Z1432 60),(R (R Z5436 u42 42) u106 106),(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨Z2435,Z7718,Z2435,Z2435⟩,Z3632⟩,⟨⟨(R (R Z748 u13 13) u16 16),Z4960,(R (R Z748 u13 13) u16 16),(R (R Z748 u13 13) u16 16)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5712,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,Z2626,Z4016⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4070,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z906,Z5007,Z906,Z906⟩,⟨(R Z1788 u39 39),Z5807,(R Z1788 u39 39),(R Z1788 u39 39)⟩,(R u113 Z2708 113)⟩,⟨⟨Z188,Z4278,Z188,Z188⟩,⟨(R u93 Z1077 93),Z5144,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R Z1974 u104 104),(R (R Z6947 u24 24) u88 88),(R Z1974 u104 104),(R Z1974 u104 104)⟩,(R u126 Z2990 126)⟩,⟨⟨(R u103 Z341 103),Z4734,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1342,Z5298,Z1342,Z1342⟩,⟨Z2260,(R (R Z7456 u16 16) u80 80),Z2260,Z2260⟩,Z3437⟩,⟨⟨(R u91 Z558 91),(R (R Z4869 u42 42) u106 106),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u93 Z1489 93),Z5494,(R u93 Z1489 93),(R u93 Z1489 93)⟩,(R u113 Z2515 113),Z3759⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4124,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z936,Z5047,Z936,Z936⟩,⟨(R u40 Z1823 40),(R (R Z6782 u16 16) u80 80),(R u40 Z1823 40),(R u40 Z1823 40)⟩,(R u126 Z2769 126)⟩,⟨⟨Z256,Z4388,Z256,Z256⟩,⟨Z1140,Z5194,Z1140,Z1140⟩,⟨(R u40 Z2042 40),(R (R Z7233 u24 24) u88 88),(R u40 Z2042 40),(R u40 Z2042 40)⟩,(R u60 Z3067 60)⟩,⟨⟨(R (R (R Z403 u80 80) u88 88) u104 104),Z4757,(R (R (R Z403 u80 80) u88 88) u104 104),(R (R (R Z403 u80 80) u88 88) u104 104)⟩,⟨(R u91 Z1390 91),Z5346,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u109 Z2315 109),(R (R Z7567 u24 24) u88 88),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3498⟩,⟨⟨Z595,Z4915,Z595,Z595⟩,⟨(R u93 Z1532 93),(R (R Z5552 u42 42) u106 106),(R u93 Z1532 93),(R u93 Z1532 93)⟩,(R u113 Z2551 113),Z3854⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4164 u42 42) u106 106),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z993,Z5082,Z993,Z993⟩,⟨Z1852,(R (R Z6818 u24 24) u88 88),Z1852,Z1852⟩,(R u63 Z2802 63)⟩,⟨⟨Z286,Z4532,Z286,Z286⟩,⟨Z1192,Z5218,Z1192,Z1192⟩,⟨(R Z2133 u106 106),(R (R Z7404 u16 16) u80 80),(R Z2133 u106 106),(R Z2133 u106 106)⟩,(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩,⟨⟨Z488,Z4790,Z488,Z488⟩,⟨(R u91 Z1410 91),Z5404,(R u91 Z1410 91),(R u91 Z1410 91)⟩,⟨(R u45 Z2383 45),(R (R Z7654 u24 24) u88 88),(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3591⟩,⟨⟨(R (R Z693 u13 13) u16 16),Z4939,(R (R Z693 u13 13) u16 16),(R (R Z693 u13 13) u16 16)⟩,⟨(R u93 (R u91 Z1591 91) 93),(R (R Z5618 u42 42) u106 106),(R u93 (R u91 Z1591 91) 93),(R u93 (R u91 Z1591 91) 93)⟩,(R u49 Z2590 49),Z3976⟩⟩,⟨⟨⟨Z172,Z4216,Z172,Z172⟩,⟨Z1025,(R (R Z5108 u42 42) u106 106),Z1025,Z1025⟩,⟨(R u109 (R u103 Z1911 103) 109),Z6854,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,(R (R Z2862 u24 24) u64 64)⟩,⟨⟨Z305,Z4602,Z305,Z305⟩,⟨(R u93 (R u91 Z1293 91) 93),Z5259,(R u93 (R u91 Z1293 91) 93),(R u93 (R u91 Z1293 91) 93)⟩,⟨Z2224,(R (R (R (R Z7430 u16 16) u24 24) u80 80) u88 88),Z2224,Z2224⟩,Z3352⟩,⟨⟨(R Z536 u27 27),Z4821,(R Z536 u27 27),(R Z536 u27 27)⟩,⟨(R u91 Z1442 91),Z5454,(R u91 Z1442 91),(R u91 Z1442 91)⟩,⟨(R u128 Z2467 128),Z7723,(R u128 Z2467 128),(R u128 Z2467 128)⟩,Z3642⟩,⟨⟨(R (R Z774 u77 77) u80 80),Z4969,(R (R Z774 u77 77) u80 80),(R (R Z774 u77 77) u80 80)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5732 u42 42) u106 106),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u60 Z2646 60),Z4028⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32199 ok32199)
