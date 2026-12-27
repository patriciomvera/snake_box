import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1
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
private def s25849 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 105564793733166) (lf 57349) (lf 57349)) (node (lf 1071961176664227982) (lf 882790748511567884) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 16309215443) (lf 1098960780235685910) (lf 16309215443) (lf 16309215443)) (lf 8121147449)) (node (node (lf 5033271307) (lf 139648446742556) (lf 5033271307) (lf 5033271307)) (node (lf 9076653869361651826838) (lf 85222218055702) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1663131) (lf 8781695128555888640080) (lf 1663131) (lf 1663131)) (lf 141303956119745)) (node (node (lf 117108525670533) (lf 109962840309806) (lf 117108525670533) (lf 117108525670533)) (node (lf 4228309023) (lf 1130534360702631992) (lf 4228309023) (lf 4228309023)) (lf 6912794663) (lf 3309881)) (node (node (lf 15101075613) (lf 7896026217641687826484) (lf 15101075613) (lf 15101075613)) (node (lf 114362699776136) (lf 140753327317100) (lf 114362699776136) (lf 114362699776136)) (lf 16577896691) (lf 3441021))) (node (node (node (lf 4630585349) (lf 139650057355316) (lf 4630585349) (lf 4630585349)) (node (lf 1089971177462849682) (lf 698140415144149006) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 1098999269653364884) (lf 1153022670682914852) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 1121531563521933496)) (node (node (lf 112711552835723) (lf 100066161770526) (lf 112711552835723) (lf 112711552835723)) (node (lf 136902151184565) (lf 747687708499165220) (lf 136902151184565) (lf 136902151184565)) (lf 6510338079) (lf 3514795)) (node (node (lf 12282224791) (lf 123158724870216) (lf 12282224791) (lf 12282224791)) (node (lf 1581121) (lf 1098986071620747332) (lf 1581121) (lf 1581121)) (lf 1925227) (lf 3342661)) (node (node (lf 100617059360903) (lf 9298122900026426048596) (lf 100617059360903) (lf 100617059360903)) (node (lf 12249124497688531386436) (lf 882780298453483528) (lf 12249124497688531386436) (lf 12249124497688531386436)) (lf 136905641320629) (lf 100066027552796))) (node (node (node (lf 13221798021) (lf 117661166649416) (lf 13221798021) (lf 13221798021)) (node (lf 101716973625493) (lf 1130534357884059662) (lf 101716973625493) (lf 101716973625493)) (node (lf 1108007568553951382) (lf 1044926379994955814) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 1711436586065690684)) (node (node (lf 96217938911371) (lf 9297942726354516951070) (lf 96217938911371) (lf 96217938911371)) (node (lf 1564827) (lf 1107975678689460260) (lf 1564827) (lf 1564827)) (lf 193520556818512) (lf 3326231)) (node (node (lf 12416360585) (lf 138555109113976) (lf 12416360585) (lf 12416360585)) (node (lf 116561924391109) (lf 135250333057094) (lf 116561924391109) (lf 116561924391109)) (lf 130307900154029) (lf 3342681)) (node (node (lf 15771984011) (lf 1130493675550572552) (lf 15771984011) (lf 15771984011)) (node (lf 8707854107422429315212) (lf 6051207674188580175886) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 69827109511223) (lf 116558836432926))) (node (node (node (lf 10134610055) (lf 139654620758136) (lf 10134610055) (lf 10134610055)) (node (lf 65424767508503) (lf 1130531059751780372) (lf 65424767508503) (lf 65424767508503)) (node (lf 1549304248956256328) (lf 1153035866970128452) (lf 1549304248956256328) (lf 1549304248956256328)) (lf 141304358887647)) (node (node (lf 1220629) (lf 9371900839435329765406) (lf 1220629) (lf 1220629)) (node (lf 8389107741) (lf 1098969578946330662) (lf 8389107741) (lf 8389107741)) (lf 7047258149) (lf 3309861)) (node (node (lf 8117414155484147122316) (lf 9371810775139363586092) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 57729259986953) (lf 1071984265065775208) (lf 57729259986953) (lf 57729259986953)) (lf 131407344877742) (lf 3260777)) (node (node (lf 1062952877763625100) (lf 1130534357481406472) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 6510223433) (lf 738671707447132180) (lf 6510223433) (lf 6510223433)) (lf 140204310421687) (lf 2031736)))) (node (node (node (node (lf 1161938600137375748) (lf 117659421818926) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 532527) (lf 1044920335097200652) (lf 532527) (lf 532527)) (node (lf 1744981) (lf 1153035863883120662) (lf 1744981) (lf 1744981)) (lf 8121032761)) (node (node (lf 13624270987) (lf 9371720694350722990108) (lf 13624270987) (lf 13624270987)) (node (lf 66524279136309) (lf 1130531059885998102) (lf 66524279136309) (lf 66524279136309)) (node (lf 16980386013) (lf 9076861048134287851600) (lf 16980386013) (lf 16980386013)) (lf 1157564759124213952)) (node (node (lf 1237015) (lf 112162266251316) (lf 1237015) (lf 1237015)) (node (lf 8523341855) (lf 140749837656120) (lf 8523341855) (lf 8523341855)) (lf 16577847527) (lf 3506491)) (node (node (lf 1315079681447600132) (lf 7822284278442500816950) (lf 1315079681447600132) (lf 1315079681447600132)) (node (lf 1044949476249731208) (lf 1108016360619688046) (lf 1044949476249731208) (lf 1044949476249731208)) (lf 16577880243) (lf 3359103))) (node (node (node (lf 2483200005) (lf 117659958689846) (lf 2483200005) (lf 2483200005)) (node (lf 64324987412501) (lf 738668412469018638) (lf 64324987412501) (lf 64324987412501)) (node (lf 1761367) (lf 1044925280483328036) (lf 1761367) (lf 1761367)) (lf 1024123)) (node (node (lf 112711552966797) (lf 117658348077086) (lf 112711552966797) (lf 112711552966797)) (node (lf 516157) (lf 882795697320525860) (lf 516157) (lf 516157)) (lf 1040479) (lf 3211529)) (node (node (lf 14429905047) (lf 116561923440716) (lf 14429905047) (lf 14429905047)) (node (lf 1613893) (lf 140750642962500) (lf 1613893) (lf 1613893)) (lf 15906726059) (lf 3293511)) (node (node (lf 126456052433063) (lf 85221547401228) (lf 126456052433063) (lf 126456052433063)) (node (lf 112713566560397) (lf 936823494653034504) (lf 112713566560397) (lf 112713566560397)) (lf 139104933028053) (lf 116558702215196))) (node (node (node (lf 1543577607) (lf 139651399532616) (lf 1543577607) (lf 1543577607)) (node (lf 134702859460773) (lf 140747891392526) (lf 134702859460773) (lf 134702859460773)) (node (lf 6510272597) (lf 1153052357631524902) (lf 6510272597) (lf 6510272597)) (lf 9445872513900345131228)) (node (node (lf 95668115988618) (lf 7896017198347805163550) (lf 95668115988618) (lf 95668115988618)) (node (lf 2056371) (lf 1130504672680280102) (lf 2056371) (lf 2056371)) (lf 17248821457) (lf 3473693)) (node (node (lf 237595) (lf 7379508371979579588652) (lf 237595) (lf 237595)) (node (lf 116561924366468) (lf 1044949473161969744) (lf 116561924366468) (lf 116561924366468)) (lf 130307833036972) (lf 3490139)) (node (node (lf 7315234853) (lf 1130504670667014152) (lf 7315234853) (lf 7315234853)) (node (lf 5436399631) (lf 6789140487533087719438) (lf 5436399631) (lf 5436399631)) (lf 69826975031351) (lf 138549069316126))) (node (node (node (lf 1122313) (lf 6420178592157042720796) (lf 1122313) (lf 1122313)) (node (lf 101717107957927) (lf 1130534358286712852) (lf 101717107957927) (lf 101717107957927)) (node (lf 1810643) (lf 1044949469739221062) (lf 1810643) (lf 1810643)) (lf 9445881521099734106302)) (node (node (lf 10182981059645083369476) (lf 98967589650476) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 12685058221) (lf 140748629696550) (lf 12685058221) (lf 12685058221)) (lf 7852564549) (lf 3227943)) (node (node (lf 10551960982613777399822) (lf 7822338316140471222316) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 7047028805) (lf 1108013062084804712) (lf 7047028805) (lf 7047028805)) (lf 7449976937) (lf 3375473)) (node (node (lf 7449468943) (lf 1130538755527983112) (lf 7449468943) (lf 7449468943)) (node (lf 6510223437) (lf 1153035863748902932) (lf 6510223437) (lf 6510223437)) (lf 140204310192311) (lf 98967589650476)))) (node (node (node (node (lf 1138823) (lf 139649654702126) (lf 1138823) (lf 1138823)) (node (lf 3691421747) (lf 1071941932861472780) (lf 3691421747) (lf 3691421747)) (node (lf 5704818709) (lf 1153052356557783062) (lf 5704818709) (lf 5704818709)) (lf 141303956300009)) (node (node (lf 24740957888523) (lf 9150404801462079504412) (lf 24740957888523) (lf 24740957888523)) (node (lf 1405189058732695604) (lf 1098963531296833558) (lf 1405189058732695604) (lf 1405189058732695604)) (node (lf 16980353229) (lf 9076870070726705397868) (lf 16980353229) (lf 16980353229)) (lf 3187075)) (node (node (lf 47832447049751) (lf 117659958689846) (lf 47832447049751) (lf 47832447049751)) (node (lf 17114341567) (lf 936856485035114564) (lf 17114341567) (lf 17114341567)) (lf 8121032777) (lf 3408193)) (node (node (lf 98967590576260) (lf 7527172407557188288576) (lf 98967590576260) (lf 98967590576260)) (node (lf 13758980235) (lf 1108019659154571380) (lf 13758980235) (lf 13758980235)) (lf 68727329415221) (lf 3473791))) (node (node (node (lf 10000343173) (lf 109964048269376) (lf 10000343173) (lf 10000343173)) (node (lf 64324987297813) (lf 882790748645785614) (lf 64324987297813) (lf 64324987297813)) (node (lf 5839052823) (lf 140748494782500) (lf 5839052823) (lf 5839052823)) (lf 2072827)) (node (node (lf 918828892453707914) (lf 7084324430306089467934) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 94905178124558540946620442) (lf 1044925283906158628) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (lf 17114603743) (lf 3178765)) (node (node (lf 1237141) (lf 139651667968076) (lf 1237141) (lf 1237141)) (node (lf 11953940565911115726917) (lf 127553751547974) (lf 11953940565911115726917) (lf 11953940565911115726917)) (lf 1941613) (lf 3490125)) (node (node (lf 3154485291) (lf 130852286586990) (lf 3154485291) (lf 3154485291)) (node (lf 130306155323533) (lf 1153035862943596552) (lf 130306155323533) (lf 130306155323533)) (lf 1135043461982863572) (lf 1294366))) (node (node (node (lf 2617368583) (lf 139651667968076) (lf 2617368583) (lf 2617368583)) (node (lf 9002857885867424759956) (lf 1130494775867523092) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 8120967255) (lf 9002947957855609290808) (lf 8120967255) (lf 8120967255)) (lf 9335178535360133824700)) (node (node (lf 1543675923) (lf 7527136360068471586846) (lf 1543675923) (lf 1543675923)) (node (lf 4362575925) (lf 137999849930790) (lf 4362575925) (lf 4362575925)) (lf 942183) (lf 3408159)) (node (node (lf 1269907) (lf 9297969755648862617644) (lf 1269907) (lf 1269907)) (node (lf 4899528773) (lf 1071971070926241872) (lf 4899528773) (lf 4899528773)) (lf 8523735087) (lf 3408225)) (node (node (lf 130303739125925) (lf 137997836664840) (lf 130303739125925) (lf 130303739125925)) (node (lf 7449862215) (lf 8560027918612425900046) (lf 7449862215) (lf 7449862215)) (lf 136905775538359) (lf 1474612))) (node (node (node (lf 1188989884648439812) (lf 9297870667660967264284) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 135801968418983) (lf 140754333892628) (lf 135801968418983) (lf 135801968418983)) (node (lf 1827027) (lf 1071984262045827142) (lf 1827027) (lf 1827027)) (lf 141304359002361)) (node (node (lf 117110136283283) (lf 116559775957036) (lf 117110136283283) (lf 117110136283283)) (node (lf 16980091053) (lf 101165472202808) (lf 16980091053) (lf 16980091053)) (lf 7449944167) (lf 3162411)) (node (node (lf 8191210140077751713934) (lf 9150539918246993887276) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 5436416009) (lf 1071986464089030764) (lf 5436416009) (lf 5436416009)) (lf 909417) (lf 3277175)) (node (node (lf 131403384971407) (lf 698139315498287116) (lf 131403384971407) (lf 131403384971407)) (node (lf 14027423944) (lf 7674584207470803320854) (lf 14027423944) (lf 14027423944)) (lf 9372063017957968232630) (lf 112161729380396)))) (node (node (node (node (lf 1089541) (lf 112162266251316) (lf 1089541) (lf 1089541)) (node (lf 16308936883) (lf 1107970729880502284) (lf 16308936883) (lf 16308936883)) (node (lf 134705007206597) (lf 747687702794911780) (lf 134705007206597) (lf 134705007206597)) (lf 136905641238713)) (node (node (lf 9887652997285959254020) (lf 7527172387765978988572) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 12953526455) (lf 140747554906134) (lf 12953526455) (lf 12953526455)) (lf 1826911) (lf 3285391)) (node (node (lf 10671546515) (lf 136352327729216) (lf 10671546515) (lf 10671546515)) (node (lf 12819226783) (lf 1062957274601717828) (lf 12819226783) (lf 12819226783)) (lf 16644907238) (lf 3195205)) (node (node (lf 1368103) (lf 7896125307828606435400) (lf 1368103) (lf 1368103)) (node (lf 59928820162629) (lf 140753998405750) (lf 59928820162629) (lf 59928820162629)) (lf 68727329169461) (lf 1277980))) (node (node (node (lf 11074117765) (lf 138551351017536) (lf 11074117765) (lf 11074117765)) (node (lf 99517816152213) (lf 1044920335231418382) (lf 99517816152213) (lf 99517816152213)) (node (lf 103367511432038389123694614) (lf 9002947946860493013028) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 2072701)) (node (node (lf 2080497675) (lf 9150359766565317345310) (lf 2080497675) (lf 2080497675)) (node (lf 1548443) (lf 1071946881670430756) (lf 1548443) (lf 1548443)) (lf 17114587295) (lf 3195157)) (node (node (lf 1515671) (lf 139652204838996) (lf 1515671) (lf 1515671)) (node (lf 117111747322053) (lf 130852286480454) (lf 117111747322053) (lf 117111747322053)) (lf 7315497005) (lf 3178841)) (node (node (lf 11611234443) (lf 698139315229851656) (lf 11611234443) (lf 11611234443)) (node (lf 8707854109071898132676) (lf 738667309400621068) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 1135043461982617780) (lf 100066161770526))) (node (node (node (lf 4765048839) (lf 139652204838996) (lf 4765048839) (lf 4765048839)) (node (lf 1499191) (lf 137998641971220) (lf 1499191) (lf 1499191)) (node (lf 8120967241) (lf 936856480001867844) (lf 8120967241) (lf 8120967241)) (lf 115457101795695841518534718)) (node (node (lf 12013723795) (lf 9371810767442782191646) (lf 12013723795) (lf 12013723795)) (node (lf 4094074909) (lf 1130531060959739942) (lf 4094074909) (lf 4094074909)) (lf 1990891) (lf 3522847)) (node (node (lf 1279038238836817932) (lf 7379562415175108132908) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 57729796874311) (lf 1130538760359821392) (lf 57729796874311) (lf 57729796874311)) (lf 140203773485231) (lf 3162467)) (node (node (lf 1062952877763674276) (lf 1130531058946473992) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 12322920488879407054862) (lf 936826793187917838) (lf 12322920488879407054862) (lf 12322920488879407054862)) (lf 136905775440087) (lf 1671244))) (node (node (node (lf 13490004101) (lf 109961632350236) (lf 13490004101) (lf 13490004101)) (node (lf 7010591510958326464662) (lf 1130494776001740822) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1728715) (lf 1108019656671526982) (lf 1728715) (lf 1728715)) (lf 141304358969537)) (node (node (lf 12147925125) (lf 139649520484396) (lf 12147925125) (lf 12147925125)) (node (lf 4362592303) (lf 1130531062167699512) (lf 4362592303) (lf 4362592303)) (lf 7449927751) (lf 3424567)) (node (node (lf 1843359) (lf 7896026214343152943150) (lf 1843359) (lf 1843359)) (node (lf 114912455598217) (lf 1108015258624950299) (lf 114912455598217) (lf 114912455598217)) (lf 860241) (lf 3219847)) (node (node (lf 855780147877691534) (lf 1130493675819008012) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 5839167571) (lf 1153022669743390742) (lf 5839167571) (lf 5839167571)) (lf 2039929) (lf 138550008840236))))) (node (node (node (node (node (lf 155653) (lf 109962840309806) (lf 155653) (lf 155653)) (node (lf 8781505959233624260750) (lf 85221546967052) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 14430134419) (lf 140747555258390) (lf 14430134419) (lf 14430134419)) (lf 8121131113)) (node (node (lf 9597722763) (lf 7084324429206577840156) (lf 9597722763) (lf 9597722763)) (node (lf 9076653868811560468630) (lf 137998776188950) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9224371956932425629850) (lf 9003056057440805912656) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 1157564759124410592)) (node (node (lf 117110136348821) (lf 116559910174766) (lf 117110136348821) (lf 117110136348821)) (node (lf 8523341879) (lf 1098979474550980664) (lf 8523341879) (lf 8523341879)) (lf 16040927463) (lf 3359035)) (node (node (lf 1843393) (lf 7527172400960118521908) (lf 1843393) (lf 1843393)) (node (lf 1044949476249731208) (lf 140754334613612) (lf 1044949476249731208) (lf 1044949476249731208)) (lf 16443662547) (lf 3473789))) (node (node (node (lf 1409392645) (lf 105565330604086) (lf 1409392645) (lf 1409392645)) (node (lf 1482805) (lf 1130485979371716622) (lf 1482805) (lf 1482805)) (node (lf 1098995421161226388) (lf 882795691616272420) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 1153058410315186360)) (node (node (lf 95118293049477) (lf 105563719991326) (lf 95118293049477) (lf 95118293049477)) (node (lf 16711622837) (lf 1130494776941264932) (lf 16711622837) (lf 16711622837)) (lf 778327) (lf 3547567)) (node (node (lf 14429708439) (lf 136352864600136) (lf 14429708439) (lf 14429708439)) (node (lf 1441187619047702584) (lf 1130537660042870852) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 7449976939) (lf 3162439)) (node (node (lf 127005875364007) (lf 9371909876321398472788) (lf 127005875364007) (lf 127005875364007)) (node (lf 12249124497688531386380) (lf 7674728314962298044424) (lf 12249124497688531386380) (lf 12249124497688531386380)) (lf 139104664576213) (lf 105563585773596))) (node (node (node (lf 7231862348606289805445) (lf 123158724870216) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 134702591025317) (lf 1098963530759962638) (lf 134702591025317) (lf 134702591025317)) (node (lf 135254360342678) (lf 140748629000230) (lf 135254360342678) (lf 135254360342678)) (lf 141304224719085)) (node (node (lf 96217938911367) (lf 9371729702649489375262) (lf 96217938911367) (lf 96217938911367)) (node (lf 2056383) (lf 1130538757407031332) (lf 2056383) (lf 2056383)) (lf 15101321425) (lf 3375389)) (node (node (lf 1515657) (lf 139654620758136) (lf 1515657) (lf 1515657)) (node (lf 954875284611965060) (lf 138005219033158) (lf 954875284611965060) (lf 954875284611965060)) (lf 139104127393965) (lf 3359067)) (node (node (lf 1053937981860438154) (lf 747682759421771784) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 8707854109071898083468) (lf 7674521152677973508110) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 66528440148023) (lf 117658348077086))) (node (node (node (lf 11208351879) (lf 139654889193596) (lf 11208351879) (lf 11208351879)) (node (lf 65424633159703) (lf 1062934734143586324) (lf 65424633159703) (lf 65424633159703)) (node (lf 680011) (lf 1153049061109858372) (lf 680011) (lf 680011)) (lf 141304358887615)) (node (node (lf 46731190509587) (lf 9150548917749667250206) (lf 46731190509587) (lf 46731190509587)) (node (lf 12953559221) (lf 1130537658029604902) (lf 12953559221) (lf 12953559221)) (lf 7852630117) (lf 3326245)) (node (node (lf 1302559) (lf 7527172396562072010796) (lf 1302559) (lf 1302559)) (node (lf 5436416069) (lf 1130534363923857512) (lf 5436416069) (lf 5436416069)) (lf 139654017663150) (lf 3309929)) (node (node (lf 1433647) (lf 1098963530357309448) (lf 1433647) (lf 1433647)) (node (lf 663625) (lf 7674584206371291693076) (lf 663625) (lf 663625)) (lf 135805995245751) (lf 2064508)))) (node (node (node (node (lf 1106053) (lf 123156980039726) (lf 1106053) (lf 1106053)) (node (lf 532525) (lf 1130531059214909452) (lf 532525) (lf 532525)) (node (lf 5704933397) (lf 1153049058022850582) (lf 5704933397) (lf 5704933397)) (lf 141303956300021)) (node (node (lf 13624500363) (lf 6715398554930970476572) (lf 13624500363) (lf 13624500363)) (node (lf 66524816023607) (lf 1062934734277804054) (lf 66524816023607) (lf 66524816023607)) (node (lf 14832804045) (lf 1153051260938453072) (lf 14832804045) (lf 14832804045)) (lf 1157564758855778496)) (node (node (lf 47830836371475) (lf 116560312827956) (lf 47830836371475) (lf 47830836371475)) (node (lf 12953575607) (lf 140754334187576) (lf 12953575607) (lf 12953575607)) (lf 16040911015) (lf 3522875)) (node (node (lf 1315106069726666756) (lf 9298023804341949300790) (lf 1315106069726666756) (lf 1315106069726666756)) (node (lf 630859) (lf 1130538762373087342) (lf 630859) (lf 630859)) (lf 16309182643) (lf 3383707))) (node (node (node (lf 4630683653) (lf 136351656640566) (lf 4630683653) (lf 4630683653)) (node (lf 31339638464533) (lf 747682759824424974) (lf 31339638464533) (lf 31339638464533)) (node (lf 5839151175) (lf 1071946878650204196) (lf 5839151175) (lf 5839151175)) (lf 1040507)) (node (node (lf 774704907278172292) (lf 139648580960286) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 499763) (lf 1130511269615927332) (lf 499763) (lf 499763)) (lf 778271) (lf 3260681)) (node (node (lf 118209782210711) (lf 117661435084876) (lf 118209782210711) (lf 118209782210711)) (node (lf 46734412161093) (lf 140754334285892) (lf 46734412161093) (lf 46734412161093)) (lf 16040943819) (lf 3342663)) (node (node (lf 126455515504774) (lf 137998775836694) (lf 126455515504774) (lf 126455515504774)) (node (lf 130305886871693) (lf 1044909887320539144) (lf 130305886871693) (lf 130305886871693)) (lf 139104933028021) (lf 136349911810076))) (node (node (node (lf 2617319431) (lf 116561923440716) (lf 2617319431) (lf 2617319431)) (node (lf 134702322458773) (lf 1130485979774369812) (lf 134702322458773) (lf 134702322458773)) (node (lf 5839167561) (lf 1153029269094957112) (lf 5839167561) (lf 5839167561)) (lf 9445872513900345131196)) (node (node (lf 95668115988614) (lf 9150395795362336374814) (lf 95668115988614) (lf 95668115988614)) (node (lf 1400987) (lf 882796796832153638) (lf 1400987) (lf 1400987)) (lf 1153045214564942032) (lf 3490077)) (node (node (lf 253979) (lf 7527082324569524437036) (lf 253979) (lf 253979)) (node (lf 5839069255) (lf 1130531063778312272) (lf 5839069255) (lf 5839069255)) (lf 138554371571884) (lf 3539291)) (node (node (lf 7315234829) (lf 882790748243132424) (lf 7315234829) (lf 7315234829)) (node (lf 7449747471) (lf 7231862345302922264590) (lf 7449747471) (lf 7449747471)) (lf 113038991888536552793096246) (lf 139648580960286))) (node (node (node (lf 145136138895364) (lf 6715326497336932417564) (lf 145136138895364) (lf 145136138895364)) (node (lf 101717107859607) (lf 1130537656821645332) (lf 101717107859607) (lf 101717107859607)) (node (lf 1810635) (lf 1071971067906097222) (lf 1810635) (lf 1810635)) (lf 9445881521099733975230)) (node (node (lf 10537312403) (lf 100067101294636) (lf 10537312403) (lf 10537312403)) (node (lf 12685058205) (lf 140754334040102) (lf 12685058205) (lf 12685058205)) (lf 7852564517) (lf 3260711)) (node (node (lf 10671546511) (lf 9298077842039919706156) (lf 10671546511) (lf 10671546511)) (node (lf 4899512329) (lf 1130538761970434152) (lf 4899512329) (lf 4899512329)) (lf 7449976913) (lf 3482023)) (node (node (lf 25841409253391) (lf 140747891343368) (lf 25841409253391) (lf 25841409253391)) (node (lf 6510223433) (lf 1153049057888632852) (lf 6510223433) (lf 6510223433)) (lf 135805189939383) (lf 100067101294636)))) (node (node (node (node (lf 1204359) (lf 100067638165556) (lf 1204359) (lf 1204359)) (node (lf 3691405331) (lf 1130534357749841932) (lf 3691405331) (lf 3691405331)) (node (lf 7852433429) (lf 9076897045045469675542) (lf 7852433429) (lf 7852433429)) (lf 141303956299961)) (node (node (lf 42333143932939) (lf 9297978754052024352796) (lf 42333143932939) (lf 42333143932939)) (node (lf 106115288719541) (lf 1130537656955863062) (lf 106115288719541) (lf 106115288719541)) (node (lf 14832738461) (lf 9076897092324469669996) (lf 14832738461) (lf 14832738461)) (lf 3195139)) (node (node (lf 10256632915856606773254) (lf 136351656640566) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 12819292335) (lf 1130517868833275972) (lf 12819292335) (lf 12819292335)) (lf 13282196222757368004680) (lf 3522881)) (node (node (lf 12081004709) (lf 9298113881832055013440) (lf 12081004709) (lf 12081004709)) (node (lf 15772246155) (lf 1130538762775740532) (lf 15772246155) (lf 15772246155)) (lf 68727597867093) (lf 3506559))) (node (node (node (lf 11074084997) (lf 112163071557696) (lf 11074084997) (lf 11074084997)) (node (lf 93089501971846011145191444) (lf 85221681184782) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 7986667543) (lf 8560226089090658467876) (lf 7986667543) (lf 7986667543)) (lf 2089211)) (node (node (lf 7527046286980775231620) (lf 7527046288075924013086) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1564861) (lf 1130531060825522212) (lf 1564861) (lf 1564861)) (lf 15101321375) (lf 3195149)) (node (node (lf 10134659209) (lf 117661971955796) (lf 10134659209) (lf 10134659209)) (node (lf 11953868503918762827780) (lf 138004279394374) (lf 11953868503918762827780) (lf 11953868503918762827780)) (lf 8389501035) (lf 3359055)) (node (node (lf 7181017131) (lf 698134917183275016) (lf 7181017131) (lf 7181017131)) (node (lf 130306960629957) (lf 1153049057083326472) (lf 130306960629957) (lf 130306960629957)) (lf 1135043461982863540) (lf 94568603549726))) (node (node (node (lf 4764852231) (lf 117661971955796) (lf 4764852231) (lf 4764852231)) (node (lf 9002839869819446395028) (lf 1130504671472320532) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 8120885321) (lf 1153035866164822072) (lf 8120885321) (lf 8120885321)) (lf 14093884496544902529118)) (node (node (lf 10134659219) (lf 7822284265248361283614) (lf 10134659219) (lf 10134659219)) (node (lf 4362575901) (lf 936839992360697894) (lf 4362575901) (lf 4362575901)) (lf 1594336947366314084) (lf 3440927)) (node (node (lf 1269899) (lf 7084369473998944649260) (lf 1269899) (lf 1269899)) (node (lf 57729259987013) (lf 1130534362313244752) (lf 57729259987013) (lf 57729259987013)) (lf 909359) (lf 3490145)) (node (node (lf 130304812884133) (lf 936833943771676680) (lf 130304812884133) (lf 130304812884133)) (node (lf 6375923727) (lf 8781388847497343172622) (lf 6375923727) (lf 6375923727)) (lf 140204444672231) (lf 1490998))) (node (node (node (lf 145140366778374) (lf 94568469331996) (lf 145140366778374) (lf 145140366778374)) (node (lf 135801968418967) (lf 738675561106538518) (lf 135801968418967) (lf 135801968418967)) (node (lf 1827019) (lf 140753058463814) (lf 1827019) (lf 1827019)) (lf 141304359002337)) (node (node (lf 10537312389) (lf 117659287601196) (lf 10537312389) (lf 10537312389)) (node (lf 16980091037) (lf 138001057890360) (lf 16980091037) (lf 16980091037)) (lf 7986815079) (lf 3244337)) (node (node (lf 1302685) (lf 9298113870836938735660) (lf 1302685) (lf 1302685)) (node (lf 57729796874249) (lf 1130534364192292972) (lf 57729796874249) (lf 57729796874249)) (lf 909393) (lf 3309943)) (node (node (lf 131404458746023) (lf 1130484879725854732) (lf 131404458746023) (lf 131404458746023)) (node (lf 15034097868) (lf 8560027923010472411158) (lf 15034097868) (lf 15034097868)) (lf 9150697582724241866934) (lf 116559775957036)))) (node (node (node (node (lf 872488965) (lf 116560312827956) (lf 872488965) (lf 872488965)) (node (lf 12282388627) (lf 140747891376140) (lf 12282388627) (lf 12282388627)) (node (lf 134704470204565) (lf 7674593222366639472676) (lf 134704470204565) (lf 134704470204565)) (lf 141303956185273)) (node (node (lf 9887797121270128132100) (lf 9150485866255372320796) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 136902151184567) (lf 140747891458070) (lf 136902151184567) (lf 136902151184567)) (lf 6510338135) (lf 3350935)) (node (node (lf 12282159251) (lf 112163608428616) (lf 12282159251) (lf 12282159251)) (node (lf 17114325167) (lf 1130533261996294212) (lf 17114325167) (lf 17114325167)) (lf 15638249672) (lf 3227973)) (node (node (lf 1324087980348203014) (lf 7896161336625625464904) (lf 1324087980348203014) (lf 1324087980348203014)) (node (lf 44535388872717) (lf 140754334695542) (lf 44535388872717) (lf 44535388872717)) (lf 112434528969722038816768052) (lf 94568469331996))) (node (node (node (lf 13221601413) (lf 139650862661696) (lf 13221601413) (lf 13221601413)) (node (lf 134702322573477) (lf 1130531059349127182) (lf 134702322573477) (lf 134702322573477)) (node (lf 135804116164759) (lf 9076734923155465437220) (lf 135804116164759) (lf 135804116164759)) (lf 1711436586065756268)) (node (node (lf 2080497671) (lf 9297933719155262193694) (lf 2080497671) (lf 2080497671)) (node (lf 2056381) (lf 1130534359360454692) (lf 2056381) (lf 2056381)) (lf 1144037465621446814) (lf 3277077)) (node (node (lf 12416376969) (lf 136353804124246) (lf 12416376969) (lf 12416376969)) (node (lf 112713432342661) (lf 138004682096710) (lf 112713432342661) (lf 112713432342661)) (lf 68726792233005) (lf 3211609)) (node (node (lf 15772000427) (lf 1130484879457419272) (lf 15772000427) (lf 15772000427)) (node (lf 8117504253868195217548) (lf 1153035863212032012) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 2023543) (lf 105563719991326))) (node (node (node (lf 9597689991) (lf 136353804124246) (lf 9597689991) (lf 9597689991)) (node (lf 34638441930775) (lf 936833944576983060) (lf 34638441930775) (lf 34638441930775)) (node (lf 1549291054145634376) (lf 1044942872669372484) (lf 1549291054145634376) (lf 1549291054145634376)) (lf 141304358953199)) (node (node (lf 14161207443) (lf 9150485867354883948574) (lf 14161207443) (lf 14161207443)) (node (lf 8389107765) (lf 1062940781927301158) (lf 8389107765) (lf 8389107765)) (lf 16242262246) (lf 3178789)) (node (node (lf 1279055281468424212) (lf 7527136367765052981292) (lf 1279055281468424212) (lf 1279055281468424212)) (node (lf 44535120453641) (lf 140754334384208) (lf 44535120453641) (lf 44535120453641)) (lf 140203773452463) (lf 3195235)) (node (node (lf 1062944631225090188) (lf 1062934733338279944) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1712209) (lf 9076861011850404134926) (lf 1712209) (lf 1712209)) (lf 136905775440055) (lf 1736788))) (node (node (node (lf 109960357789828) (lf 112160655638556) (lf 109960357789828) (lf 109960357789828)) (node (lf 9076653869361651925158) (lf 1130504671606538262) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 2056403) (lf 140753863868486) (lf 2056403) (lf 2056403)) (lf 141304224751841)) (node (node (lf 14295408773) (lf 98967723868206) (lf 14295408773) (lf 14295408773)) (node (lf 4362592287) (lf 1062950677531951160) (lf 4362592287) (lf 4362592287)) (lf 7449927719) (lf 3178809)) (node (node (lf 15101075615) (lf 7896107279136445759534) (lf 15101075615) (lf 15101075615)) (node (lf 128106595131529) (lf 1108015261108060268) (lf 128106595131529) (lf 128106595131529)) (lf 1657385143260479568) (lf 3375485)) (node (node (lf 1071961176664260774) (lf 747682759690207244) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 14430150867) (lf 1153029266813255702) (lf 14430150867) (lf 14430150867)) (lf 8121147509) (lf 139649520484396))))) (node (node (node (node (node (lf 155655) (lf 112161863598126) (lf 155655) (lf 155655)) (node (lf 4362461229) (lf 137998105100300) (lf 4362461229) (lf 4362461229)) (node (lf 16309182611) (lf 8560226081394077073430) (lf 16309182611) (lf 16309182611)) (lf 66528306077753)) (node (node (lf 13624254603) (lf 7527046286976412385308) (lf 13624254603) (lf 13624254603)) (node (lf 1515577) (lf 936833944711200790) (lf 1515577) (lf 1515577)) (node (lf 15101305045) (lf 1153049061915164752) (lf 15101305045) (lf 15101305045)) (lf 1157564759124410560)) (node (node (lf 117110136283269) (lf 139649654702126) (lf 117110136283269) (lf 117110136283269)) (node (lf 4228243487) (lf 1130537659237564472) (lf 4228243487) (lf 4228243487)) (lf 16577798375) (lf 3391803)) (node (node (lf 123158188507292) (lf 7896107282434980642868) (lf 123158188507292) (lf 123158188507292)) (node (lf 127556839309448) (lf 1099009161364930670) (lf 127556839309448) (lf 127556839309448)) (lf 16443662515) (lf 3506557))) (node (node (node (lf 2483134469) (lf 112162400469046) (lf 2483134469) (lf 2483134469)) (node (lf 64325255864371) (lf 738668406630473742) (lf 64325255864371) (lf 64325255864371)) (node (lf 9003002017000365523092) (lf 7674728330355460833316) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 1153058410180968632)) (node (node (lf 112710479093893) (lf 109961766567966) (lf 112710479093893) (lf 112710479093893)) (node (lf 16711688377) (lf 828752501791981604) (lf 16711688377) (lf 16711688377)) (lf 8523604055) (lf 3383707)) (node (node (lf 12282159239) (lf 138551887888456) (lf 12282159239) (lf 12282159239)) (node (lf 17248559289) (lf 1107993270875504708) (lf 17248559289) (lf 17248559289)) (lf 16040960235) (lf 3211591)) (node (node (lf 127005338427527) (lf 9372062998708729348180) (lf 127005338427527) (lf 127005338427527)) (node (lf 114912724082885) (lf 8560172030501967134728) (lf 114912724082885) (lf 114912724082885)) (lf 139104664576181) (lf 109961632350236))) (node (node (node (lf 1105927) (lf 136352864600136) (lf 1105927) (lf 1105927)) (node (lf 134702591025301) (lf 1107970730014720014) (lf 134702591025301) (lf 134702591025301)) (node (lf 135254830145686) (lf 1153035864956862502) (lf 135254830145686) (lf 135254830145686)) (lf 141304224653533)) (node (node (lf 86871016292486) (lf 7379508364282998194206) (lf 86871016292486) (lf 86871016292486)) (node (lf 1466539) (lf 140748495478820) (lf 1466539) (lf 1466539)) (lf 17248821471) (lf 3391773)) (node (node (lf 101165137297544) (lf 139654889193596) (lf 101165137297544) (lf 101165137297544)) (node (lf 112163609419908) (lf 17181139014) (lf 112163609419908) (lf 112163609419908)) (lf 138554371817676) (lf 3391835)) (node (node (lf 1417261) (lf 1130494775062216712) (lf 1417261) (lf 1417261)) (node (lf 5436432399) (lf 1153003977508569102) (lf 5436432399) (lf 5436432399)) (lf 69826975260727) (lf 123155906297886))) (node (node (node (lf 11208417415) (lf 86871887822876) (lf 11208417415) (lf 11208417415)) (node (lf 93696104730989123407855654) (lf 1130533258775068692) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 12765696389844098957338) (lf 9076861041537218084932) (lf 12765696389844098957338) (lf 12765696389844098957338)) (lf 140204310388927)) (node (node (lf 29139004465157) (lf 9372062969021915398174) (lf 29139004465157) (lf 29139004465157)) (node (lf 12953559213) (lf 1107976778201088038) (lf 12953559213) (lf 12953559213)) (lf 7315693637) (lf 3162407)) (node (node (lf 10551960965571011592206) (lf 7896107278036934131756) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 57729796874309) (lf 1099005862830047336) (lf 57729796874309) (lf 57729796874309)) (lf 139654017630382) (lf 3342697)) (node (node (lf 3154436111) (lf 1130537656016338952) (lf 3154436111) (lf 3154436111)) (node (lf 794705) (lf 1153022669609173012) (lf 794705) (lf 794705)) (lf 140204310323415) (lf 2080894)))) (node (node (node (node (lf 1138821) (lf 136351119769646) (lf 1138821) (lf 1138821)) (node (lf 167130062766124) (lf 1062934733606715404) (lf 167130062766124) (lf 167130062766124)) (node (lf 46734814781461) (lf 9076861016248450646038) (lf 46734814781461) (lf 46734814781461)) (lf 136905775554793)) (node (node (lf 7453250302387237781643) (lf 7822203199355556839452) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 66524816023605) (lf 1071941933532561430) (lf 66524816023605) (lf 66524816023605)) (node (lf 16980353237) (lf 1153052360450097232) (lf 16980353237) (lf 16980353237)) (lf 1157563659344150720)) (node (node (lf 47832446984211) (lf 109963377180726) (lf 47832446984211) (lf 47832446984211)) (node (lf 12953575599) (lf 107762541969476) (lf 12953575599) (lf 12953575599)) (lf 16577781927) (lf 3350935)) (node (node (lf 1315106070263537668) (lf 9150539923744552026166) (lf 1315106070263537668) (lf 1315106070263537668)) (node (lf 614411) (lf 140753461534830) (lf 614411) (lf 614411)) (lf 9224480056519836713138) (lf 3408255))) (node (node (node (lf 4630814725) (lf 138550679928886) (lf 4630814725) (lf 4630814725)) (node (lf 64325255864357) (lf 1130494775464869902) (lf 64325255864357) (lf 64325255864357)) (node (lf 6376054855) (lf 1098968476817080356) (lf 6376054855) (lf 6376054855)) (lf 1007731)) (node (node (lf 918820095354028164) (lf 6420241643651337650206) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 499739) (lf 90170355925028) (lf 499739) (lf 499739)) (lf 8523603999) (lf 3293449)) (node (node (lf 118209782145159) (lf 136353133035596) (lf 118209782145159) (lf 118209782145159)) (node (lf 55531042086981) (lf 114359611818054) (lf 55531042086981) (lf 55531042086981)) (lf 16040943787) (lf 3391821)) (node (node (lf 126456052375686) (lf 137999715434523) (lf 126456052375686) (lf 126456052375686)) (node (lf 130306155323589) (lf 140746615734280) (lf 130306155323589) (lf 130306155323589)) (lf 136905641074869) (lf 138548935098396))) (node (node (node (lf 4764803079) (lf 136353133035596) (lf 4764803079) (lf 4764803079)) (node (lf 6936804533563976614036) (lf 738675560972320788) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 8120885333) (lf 140749836959800) (lf 8120885333) (lf 8120885333)) (lf 9445872513900345000124)) (node (node (lf 783713206178758790) (lf 9150404802561591132190) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 2056363) (lf 1130511269750145062) (lf 2056363) (lf 2056363)) (lf 843877) (lf 3522845)) (node (node (lf 1286299) (lf 7822230229749414133804) (lf 1286299) (lf 1286299)) (node (lf 12027736550504451858438) (lf 1062963871671484496) (lf 12027736550504451858438) (lf 12027736550504451858438)) (lf 1957999) (lf 3318163)) (node (node (lf 59926403915789) (lf 1130511267736879112) (lf 59926403915789) (lf 59926403915789)) (node (lf 7449698375) (lf 738668408912248846) (lf 7449698375) (lf 7449698375)) (lf 140204444672243) (lf 1409068))) (node (node (node (lf 1188989884648439812) (lf 7084261378811794538524) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 135802102669479) (lf 1130538756333289492) (lf 135802102669479) (lf 135802102669479)) (node (lf 2056413) (lf 1107999865461932102) (lf 2056413) (lf 2056413)) (lf 9445881521099197104318)) (node (node (lf 12147925139) (lf 109962706092076) (lf 12147925139) (lf 12147925139)) (node (lf 16980091061) (lf 882806692436803640) (lf 16980091061) (lf 16980091061)) (lf 6778560549) (lf 3309863)) (node (node (lf 12819095695) (lf 9371864818334892130348) (lf 12819095695) (lf 12819095695)) (node (lf 57729259970569) (lf 140753058881640) (lf 57729259970569) (lf 57729259970569)) (lf 909421) (lf 3195253)) (node (node (lf 34637770711055) (lf 140754333794312) (lf 34637770711055) (lf 34637770711055)) (node (lf 123709085556937) (lf 9076861015148939018260) (lf 123709085556937) (lf 123709085556937)) (lf 9372063017957968363734) (lf 105564659515436)))) (node (node (node (node (lf 1204363) (lf 105565196386356) (lf 1204363) (lf 1204363)) (node (lf 12282405043) (lf 1098963530625744908) (lf 12282405043) (lf 12282405043)) (node (lf 64327135043605) (lf 1153055655092715542) (lf 64327135043605) (lf 64327135043605)) (lf 136905775456441)) (node (node (lf 42333143932933) (lf 7379562406379015110684) (lf 42333143932933) (lf 42333143932933)) (node (lf 12416639157) (lf 1107970730551590934) (lf 12416639157) (lf 12416639157)) (node (lf 16980353181) (lf 1153056760375722092) (lf 16980353181) (lf 16980353181)) (lf 3219847)) (node (node (lf 10256777031044682629126) (lf 139650191573046) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 12819292319) (lf 1044942876092203076) (lf 12819292319) (lf 12819292319)) (lf 136904835915977) (lf 3547567)) (node (node (lf 11544076420) (lf 9371900858127027437632) (lf 11544076420) (lf 11544076420)) (node (lf 128656552321162) (lf 140753864188020) (lf 128656552321162) (lf 128656552321162)) (lf 68727597867061) (lf 3539327))) (node (node (node (lf 13221568645) (lf 116561118134336) (lf 13221568645) (lf 13221568645)) (node (lf 93091568025198314593337364) (lf 137998239318030) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 47834326425623) (lf 8707800041680603316260) (lf 47834326425623) (lf 47834326425623)) (lf 2056435)) (node (node (lf 918828892453707908) (lf 7822194193255813709854) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 1548467) (lf 1062939682415673380) (lf 1548467) (lf 1548467)) (lf 17114587351) (lf 3244301)) (node (node (lf 12416376981) (lf 136353669906516) (lf 12416376981) (lf 12416376981)) (node (lf 11953940561512800755716) (lf 129752774836294) (lf 11953940561512800755716) (lf 11953940561512800755716)) (lf 8389501005) (lf 3457359)) (node (node (lf 10994736874783114616842) (lf 1130480481410842632) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 121509793800333) (lf 9076861008551869251592) (lf 121509793800333) (lf 121509793800333)) (lf 1117027414004367540) (lf 95668115193886))) (node (node (node (lf 2617434119) (lf 136353669906516) (lf 2617434119) (lf 2617434119)) (node (lf 9002857884217955877012) (lf 1130511268542185492) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 6510256201) (lf 1153049060304551992) (lf 6510256201) (lf 6510256201)) (lf 14093884496544902398014)) (node (node (lf 12013707411) (lf 7896071241543333707806) (lf 12013707411) (lf 12013707411)) (node (lf 8389140541) (lf 1130517866820010022) (lf 8389140541) (lf 8389140541)) (lf 1925351) (lf 3473695)) (node (node (lf 33537050976269) (lf 7379517379178834346028) (lf 33537050976269) (lf 33537050976269)) (node (lf 40136939708425) (lf 1130537660848177232) (lf 40136939708425) (lf 40136939708425)) (lf 7449960495) (lf 3514795)) (node (node (lf 130303739076749) (lf 1130517864806744072) (lf 130303739076749) (lf 130303739076749)) (node (lf 7449665551) (lf 9076536752677232869390) (lf 7449665551) (lf 7449665551)) (lf 140204444672215) (lf 1572928))) (node (node (node (lf 145140366778372) (lf 95667980976156) (lf 145140366778372) (lf 145140366778372)) (node (lf 135802505322663) (lf 1130493676490096662) (lf 135802505322663) (lf 135802505322663)) (node (lf 2056415) (lf 1108015258624950342) (lf 2056415) (lf 2056415)) (lf 141304359002305)) (node (node (lf 12147990677) (lf 136350985551916) (lf 12147990677) (lf 12147990677)) (node (lf 9298023808193998979228) (lf 936849887965347896) (lf 9298023808193998979228) (lf 9298023808193998979228)) (lf 7047274567) (lf 3424565)) (node (node (lf 12953313437) (lf 9371900847131911159852) (lf 12953313437) (lf 12953313437)) (node (lf 7047028745) (lf 1099008061853302892) (lf 7047028745) (lf 7047028745)) (lf 893033) (lf 3449251)) (node (node (lf 131403384938639) (lf 698140415009931276) (lf 131403384938639) (lf 131403384938639)) (node (lf 15034097864) (lf 1153011674626949142) (lf 15034097864) (lf 15034097864)) (lf 9372063017957162926262) (lf 117659287601196)))) (node (node (node (node (lf 1409359877) (lf 136351522422836) (lf 1409359877) (lf 1409359877)) (node (lf 16308953267) (lf 140754333827084) (lf 16308953267) (lf 16308953267)) (node (lf 1098999269653364932) (lf 828752496087728164) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 1153058410315284712)) (node (node (lf 95118293049483) (lf 94568603549726) (lf 95118293049483) (lf 95118293049483)) (node (lf 16711622839) (lf 140747555692566) (lf 16711622839) (lf 16711622839)) (lf 794719) (lf 3449251)) (node (node (lf 14429642899) (lf 116561655005256) (lf 14429642899) (lf 14429642899)) (node (lf 17114325151) (lf 1071964473856475204) (lf 17114325151) (lf 17114325151)) (lf 136355080093896) (lf 3260741)) (node (node (lf 1324114368627269638) (lf 9371909869724328706120) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 59928820162573) (lf 1153003977105915912) (lf 59928820162573) (lf 59928820162573)) (lf 139104933028083) (lf 95667980976156))) (node (node (node (lf 11074183301) (lf 112163608428616) (lf 11074183301) (lf 11074183301)) (node (lf 134702322573461) (lf 1062934733740933134) (lf 134702322573461) (lf 134702322573461)) (node (lf 135254830145746) (lf 1153035864822644772) (lf 135254830145746) (lf 135254830145746)) (lf 14020088513050675347516)) (node (node (lf 3154370575) (lf 9371720695450234617886) (lf 3154370575) (lf 3154370575)) (node (lf 1564851) (lf 1098968479434702884) (lf 1564851) (lf 1564851)) (lf 1843297) (lf 3162391)) (node (node (lf 1220745) (lf 139652339056726) (lf 1220745) (lf 1220745)) (node (lf 117111478853765) (lf 134150821412934) (lf 117111478853765) (lf 117111478853765)) (lf 139104127639757) (lf 3277145)) (node (node (lf 11745452171) (lf 698140414741495816) (lf 11745452171) (lf 11745452171)) (node (lf 8707800064226900869260) (lf 9076861010750892507148) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 69827109511283) (lf 109961766567966))) (node (node (node (lf 10134560903) (lf 136354475212896) (lf 10134560903) (lf 10134560903)) (node (lf 31339772698647) (lf 1130517865612050452) (lf 31339772698647) (lf 31339772698647)) (node (lf 1549304248285167688) (lf 140750642266180) (lf 1549304248285167688) (lf 1549304248285167688)) (lf 141304358953183)) (node (node (lf 14161436819) (lf 7896161313535881281566) (lf 14161436819) (lf 14161436819)) (node (lf 4094009373) (lf 1071947981182058534) (lf 4094009373) (lf 4094009373)) (lf 7852597349) (lf 3195173)) (node (node (lf 1279055281468424204) (lf 7822284272944942678060) (lf 1279055281468424204) (lf 1279055281468424204)) (node (lf 7047028807) (lf 1062977065811017832) (lf 7047028807) (lf 7047028807)) (lf 139654017663206) (lf 3178857)) (node (node (lf 1062952877763674252) (lf 1130533257969762312) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 6510223437) (lf 1153052356020912142) (lf 6510223437) (lf 6510223437)) (lf 136905775308983) (lf 1753174))) (node (node (node (lf 1006739467) (lf 117658213859356) (lf 1006739467) (lf 1006739467)) (node (lf 9076653869361651925142) (lf 882790749182656534) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1728667) (lf 140753998102598) (lf 1728667) (lf 1728667)) (lf 141304224751809)) (node (node (lf 14295670933) (lf 100067235512366) (lf 14295670933) (lf 14295670933)) (node (lf 8523358271) (lf 1130533261190987832) (lf 8523358271) (lf 8523358271)) (lf 7986798663) (lf 3211577)) (node (node (lf 1581213) (lf 9371846805035894243374) (lf 1581213) (lf 1581213)) (node (lf 128107132035209) (lf 1108015258960576620) (lf 128107132035209) (lf 128107132035209)) (lf 1990771) (lf 3391869)) (node (node (lf 1071952929991475342) (lf 828747552983023628) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 16309199059) (lf 936831191234428950) (lf 16309199059) (lf 16309199059)) (lf 8121147497) (lf 98967723868206))))) (node (node (node (node (node (lf 155659) (lf 116559910174766) (lf 155659) (lf 155659)) (node (lf 385069) (lf 936833944040112140) (lf 385069) (lf 385069)) (node (lf 1089988771796639890) (lf 9076734915458884042774) (lf 1089988771796639890) (lf 1089988771796639890)) (lf 8121131065)) (node (node (lf 11476787339) (lf 7822194192156302082076) (lf 11476787339) (lf 11476787339)) (node (lf 35737953558581) (lf 1044920335768289302) (lf 35737953558581) (lf 35737953558581)) (node (lf 15101305037) (lf 8781713142954398154832) (lf 15101305037) (lf 15101305037)) (lf 9482770506747171569856)) (node (node (lf 7822230220957683957892) (lf 109963242962996) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 8523341871) (lf 1130538758749208632) (lf 8523341871) (lf 8523341871)) (lf 15638257831) (lf 3440955)) (node (node (lf 1351717) (lf 9150485879449511854132) (lf 1351717) (lf 1351717)) (node (lf 127557309112456) (lf 1130537662861443182) (lf 127557309112456) (lf 127557309112456)) (lf 16577880275) (lf 3539325))) (node (node (node (lf 4630618117) (lf 116560447045686) (lf 4630618117) (lf 4630618117)) (node (lf 29140480991253) (lf 738675560569667598) (lf 29140480991253) (lf 29140480991253)) (node (lf 1098999269653250196) (lf 936838887815823396) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 2056315)) (node (node (lf 112711552835717) (lf 112160789856286) (lf 112711552835717) (lf 112711552835717)) (node (lf 1116998273120780468) (lf 1130504672546062372) (lf 1116998273120780468) (lf 1116998273120780468)) (lf 6376054815) (lf 3178761)) (node (node (lf 14429642887) (lf 139651399532616) (lf 14429642887) (lf 14429642887)) (node (lf 1153027620231151800) (lf 1130538759554515012) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 15906726091) (lf 3260743)) (node (node (lf 100067236438150) (lf 9372062999808240975958) (lf 100067236438150) (lf 100067236438150)) (node (lf 130305886871749) (lf 1153029265873731592) (lf 130305886871749) (lf 130305886871749)) (lf 134706483601589) (lf 112160655638556))) (node (node (node (lf 1006706695) (lf 138551887888456) (lf 1006706695) (lf 1006706695)) (node (lf 103915996881045) (lf 1130538755930636302) (lf 103915996881045) (lf 103915996881045)) (node (lf 1108007568553951382) (lf 9076861025044543668262) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 141304224653501)) (node (node (lf 95667109314694) (lf 7527082316872943042590) (lf 95667109314694) (lf 95667109314694)) (node (lf 1466523) (lf 140754334023716) (lf 1466523) (lf 1466523)) (lf 15101305041) (lf 3440925)) (node (node (lf 1269787) (lf 7895990184446622285868) (lf 1269787) (lf 1269787)) (node (lf 116561655931012) (lf 17181925446) (lf 116561655931012) (lf 116561655931012)) (lf 138554371817644) (lf 3473755)) (node (node (lf 3020201997) (lf 828747552714588168) (lf 3020201997) (lf 3020201997)) (node (lf 7449747527) (lf 6125057700878335901710) (lf 7449747527) (lf 7449747527)) (lf 65428660084791) (lf 136350046027806))) (node (node (node (lf 747680011046158471) (lf 6346391615862070296604) (lf 747680011046158471) (lf 747680011046158471)) (node (lf 93696104730989123407855638) (lf 1071941933398343700) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1827037) (lf 1153056757691367492) (lf 1827037) (lf 1827037)) (lf 9445881521099734106334)) (node (node (lf 46732801187861) (lf 95669054717996) (lf 46732801187861) (lf 46732801187861)) (node (lf 16980123837) (lf 1130538757541249062) (lf 16980123837) (lf 16980123837)) (lf 7315693605) (lf 3211559)) (node (node (lf 10551960982613777399830) (lf 9371846803936382615596) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 44535120437257) (lf 1130537662458789992) (lf 44535120437257) (lf 44535120437257)) (lf 1144045712696983726) (lf 3285391)) (node (node (lf 7449468967) (lf 1107970729612066824) (lf 7449468967) (lf 7449468967)) (node (lf 5436448841) (lf 140747421040660) (lf 5436448841) (lf 5436448841)) (lf 140204310323383) (lf 95669054717996)))) (node (node (node (node (lf 1204357) (lf 138550143057966) (lf 1204357) (lf 1204357)) (node (lf 1466419) (lf 1130533258238197772) (lf 1466419) (lf 1466419)) (node (lf 7852433477) (lf 1153051257046138902) (lf 7852433477) (lf 7852433477)) (lf 136905775554745)) (node (node (lf 1155085) (lf 9371729701549977747484) (lf 1155085) (lf 1155085)) (node (lf 1405189058262908980) (lf 1130534358420930582) (lf 1405189058262908980) (lf 1405189058262908980)) (node (lf 14832803997) (lf 9076861061328427384936) (lf 14832803997) (lf 14832803997)) (lf 3162371)) (node (node (lf 47830836371463) (lf 112162400469046) (lf 47830836371463) (lf 47830836371463)) (node (lf 12953575583) (lf 138001863196740) (lf 12953575583) (lf 12953575583)) (lf 1908841) (lf 3375425)) (node (node (lf 99517413499013) (lf 9298113876334496874550) (lf 99517413499013) (lf 99517413499013)) (node (lf 15772262603) (lf 140754334629998) (lf 15772262603) (lf 15772262603)) (lf 2007157) (lf 3441023))) (node (node (node (lf 9463472261) (lf 139650191573046) (lf 9463472261) (lf 9463472261)) (node (lf 64325255864341) (lf 1130504671069667342) (lf 64325255864341) (lf 64325255864341)) (node (lf 7986667591) (lf 1107975676206039076) (lf 7986667591) (lf 7986667591)) (lf 1007723)) (node (node (lf 918828891447050372) (lf 6715389548831227346974) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 516147) (lf 137999715713060) (lf 516147) (lf 516147)) (lf 15101321431) (lf 3326217)) (node (node (lf 7896026205551422750854) (lf 138552156323916) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 46734412128261) (lf 138002668585030) (lf 46734412128261) (lf 46734412128261)) (lf 9224444023324234301610) (lf 3457357)) (node (node (lf 1035927981531652230) (lf 129752774959212) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 114912724033677) (lf 8560226073697495678984) (lf 114912724033677) (lf 114912724033677)) (lf 139104664330421) (lf 139648446742556))) (node (node (node (lf 1543626759) (lf 138552156323916) (lf 1543626759) (lf 1543626759)) (node (lf 9002857885867424759972) (lf 1130493676355878932) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 6510272585) (lf 8560226100085774745656) (lf 6510272585) (lf 6510272585)) (lf 9445872513899808129212)) (node (node (lf 1204243) (lf 7379562407478526738462) (lf 1204243) (lf 1204243)) (node (lf 9224227824150015983770) (lf 91269867552806) (lf 9224227824150015983770) (lf 9224227824150015983770)) (lf 942181) (lf 3359007)) (node (node (lf 1302683) (lf 9150395803058917769260) (lf 1302683) (lf 1302683)) (node (lf 1646665) (lf 1130533262801600592) (lf 1646665) (lf 1646665)) (lf 1040495) (lf 3375457)) (node (node (lf 95119232770189) (lf 85221278531592) (lf 95119232770189) (lf 95119232770189)) (node (lf 5033746447) (lf 7674584203072756809742) (lf 5033746447) (lf 5033746447)) (lf 136905775538391) (lf 1425454))) (node (node (node (lf 1188989884648439812) (lf 9150296715071022415900) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 135802102669463) (lf 140747891441684) (lf 135802102669463) (lf 135802102669463)) (node (lf 1810587) (lf 140751447654470) (lf 1810587) (lf 1810587)) (lf 9408965512754617893054)) (node (node (lf 14295408787) (lf 112161729380396) (lf 14295408787) (lf 14295408787)) (node (lf 12684992669) (lf 1130511270958104632) (lf 12684992669) (lf 12684992669)) (lf 1892455) (lf 3326247)) (node (node (lf 105014031999119) (lf 7896161321232462676012) (lf 105014031999119) (lf 105014031999119)) (node (lf 7047094345) (lf 140754334580840) (lf 7047094345) (lf 7047094345)) (lf 7449944145) (lf 3252619)) (node (node (lf 96218744414351) (lf 698136016963354636) (lf 96218744414351) (lf 96218744414351)) (node (lf 123159329734856) (lf 738672806958759958) (lf 123159329734856) (lf 123159329734856)) (lf 9372063017957968363702) (lf 109962706092076)))) (node (node (node (node (lf 80273610948740) (lf 109963242962996) (lf 80273610948740) (lf 80273610948740)) (node (lf 12148170899) (lf 1130537656284774412) (lf 12148170899) (lf 12148170899)) (node (lf 134704470319301) (lf 1153056754604359702) (lf 134704470319301) (lf 134704470319301)) (lf 141303956283625)) (node (node (lf 42334217805837) (lf 9298023790048298139676) (lf 42334217805837) (lf 42334217805837)) (node (lf 136901614297269) (lf 1130538756467507222) (lf 136901614297269) (lf 136901614297269)) (lf 9298167940976408625308) (lf 3260675)) (node (node (lf 10256777044238822162438) (lf 109964048269376) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 17114325175) (lf 1130531062973005892) (lf 17114325175) (lf 17114325175)) (lf 136355080093896) (lf 3178821)) (node (node (lf 12080947332) (lf 9298122889031309770816) (lf 12080947332) (lf 12080947332)) (node (lf 1679437) (lf 140754334679156) (lf 1679437) (lf 1679437)) (lf 66528305913909) (lf 86871887822876))) (node (node (node (lf 10000375941) (lf 136352327729216) (lf 10000375941) (lf 10000375941)) (node (lf 101716973740197) (lf 936833944174329870) (lf 101716973740197) (lf 101716973740197)) (node (lf 65426780905495) (lf 8781587017975575740452) (lf 65426780905495) (lf 65426780905495)) (lf 2056427)) (node (node (lf 1171471) (lf 7895981169550786134046) (lf 1171471) (lf 1171471)) (node (lf 1548459) (lf 1130533259848810532) (lf 1548459) (lf 1548459)) (lf 14967038111) (lf 3162383)) (node (node (lf 1237129) (lf 138552693194836) (lf 1237129) (lf 1237129)) (node (lf 11953940565910847266820) (lf 138004547862598) (lf 11953940565910847266820) (lf 11953940565910847266820)) (lf 8389500973) (lf 3424599)) (node (node (lf 11745468587) (lf 698136016694919176) (lf 11745468587) (lf 11745468587)) (node (lf 130305886822541) (lf 6051171644292049518604) (lf 130305886822541) (lf 130305886822541)) (lf 1135041812513849524) (lf 98966650126366))) (node (node (node (lf 4764917767) (lf 138552693194836) (lf 4764917767) (lf 4764917767)) (node (lf 9002857885867424645268) (lf 85222083837972) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 8120967253) (lf 9076861034940148318264) (lf 8120967253) (lf 8120967253)) (lf 14093884496544365527102)) (node (node (lf 14161191059) (lf 9298023791147809767454) (lf 14161191059) (lf 14161191059)) (node (lf 4094074925) (lf 1044926383417786406) (lf 4094074925) (lf 4094074925)) (lf 1990887) (lf 3490079)) (node (node (lf 10478020865789331144716) (lf 7822239236948668891180) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 5436416071) (lf 1107999867945271376) (lf 5436416071) (lf 5436416071)) (lf 8523735087) (lf 3539297)) (node (node (lf 846771849111306380) (lf 1044920334828765192) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 12322920488879407054918) (lf 1153012773601722382) (lf 12322920488879407054918) (lf 12322920488879407054918)) (lf 140204444672183) (lf 1638472))) (node (node (node (lf 13490004103) (lf 100066027552796) (lf 13490004103) (lf 13490004103)) (node (lf 135801968320663) (lf 747682760361295894) (lf 135801968320663) (lf 135801968320663)) (node (lf 1826971) (lf 140753461166150) (lf 1826971) (lf 1826971)) (lf 141304358969569)) (node (node (lf 14295474325) (lf 138550008840236) (lf 14295474325) (lf 14295474325)) (node (lf 4362592311) (lf 1130517868027969592) (lf 4362592311) (lf 4362592311)) (lf 7047274535) (lf 3408183)) (node (node (lf 1581215) (lf 9371909854331165917228) (lf 1581215) (lf 1581215)) (node (lf 128107132035269) (lf 1130537662727225452) (lf 128107132035269) (lf 128107132035269)) (lf 893009) (lf 3187075)) (node (node (lf 131404458745999) (lf 738675560435449868) (lf 131404458745999) (lf 131404458745999)) (node (lf 1728595) (lf 1153012774138593302) (lf 1728595) (lf 1728595)) (lf 9372058511608756486326) (lf 136350985551916)))) (node (node (node (node (lf 2483101701) (lf 138550545711156) (lf 2483101701) (lf 2483101701)) (node (lf 16308920467) (lf 698139315632504846) (lf 16308920467) (lf 16308920467)) (node (lf 990909030104334484) (lf 7674674287159932289060) (lf 990909030104334484) (lf 990909030104334484)) (lf 1153058410315284664)) (node (node (lf 112710479093899) (lf 95668115193886) (lf 112710479093899) (lf 112710479093899)) (node (lf 12953526453) (lf 140754333909014) (lf 12953526453) (lf 12953526453)) (lf 8523620447) (lf 3482023)) (node (node (lf 10671546503) (lf 117661166649416) (lf 10671546503) (lf 10671546503)) (node (lf 9371810785588483047582) (lf 1130534361507938372) (lf 9371810785588483047582) (lf 9371810785588483047582)) (lf 16644907208) (lf 3293509)) (node (node (lf 1324114369164140550) (lf 9150548947436481200212) (lf 1324114369164140550) (lf 1324114369164140550)) (node (lf 59928551661581) (lf 7674584199774221926408) (lf 59928551661581) (lf 59928551661581)) (lf 136905641320661) (lf 98966515908636))) (node (node (node (lf 13221666949) (lf 116561655005256) (lf 13221666949) (lf 13221666949)) (node (lf 103916265447589) (lf 1071941932995690510) (lf 103916265447589) (lf 103916265447589)) (node (lf 122060220809366) (lf 9076861023945032040484) (lf 122060220809366) (lf 122060220809366)) (lf 1711436586065756220)) (node (node (lf 9961448981879698046982) (lf 7527055295275178770462) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 1564843) (lf 1130537657895387172) (lf 1564843) (lf 1564843)) (lf 6510338129) (lf 3277079)) (node (node (lf 1515669) (lf 136354475212896) (lf 1515669) (lf 1515669)) (node (lf 117111747289221) (lf 138005084799046) (lf 117111747289221) (lf 117111747289221)) (lf 139104127639725) (lf 3293529)) (node (node (lf 15772016811) (lf 738675560167014408) (lf 15772016811) (lf 15772016811)) (node (lf 8707854109071898132620) (lf 6051198666989325418510) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 69827109511255) (lf 112160789856286))) (node (node (node (lf 11208302727) (lf 138555109113976) (lf 11208302727) (lf 11208302727)) (node (lf 65424767508519) (lf 1044920335634071572) (lf 65424767508519) (lf 65424767508519)) (node (lf 1549304248956272712) (lf 8560226106682844512324) (lf 1549304248956272712) (lf 1549304248956272712)) (lf 141304358953151)) (node (node (lf 7748434236364146507923) (lf 9150539910550412492830) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 8389107757) (lf 1130534359494672422) (lf 8389107757) (lf 8389107757)) (lf 7047258181) (lf 3227941)) (node (node (lf 10537312397) (lf 7896071249239915102252) (lf 10537312397) (lf 10537312397)) (node (lf 4899528713) (lf 1130533264412213352) (lf 4899528713) (lf 4899528713)) (lf 1144045712696983726) (lf 3211625)) (node (node (lf 8707709974640019669132) (lf 1071941932593037320) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 663629) (lf 1153003977911222292) (lf 663629) (lf 663629)) (lf 140204310421719) (lf 1835104))) (node (node (node (lf 2885787659) (lf 136349911810076) (lf 2885787659) (lf 2885787659)) (node (lf 9076626847213796245654) (lf 1130511268676403222) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 2056395) (lf 8707908152260916215888) (lf 2056395) (lf 2056395)) (lf 141304224555201)) (node (node (lf 99516339626117) (lf 105564793733166) (lf 99516339626117) (lf 99516339626117)) (node (lf 4228309039) (lf 1071957876786708536) (lf 4228309039) (lf 4228309039)) (lf 7986798631) (lf 3277113)) (node (node (lf 1843357) (lf 7896161322331974303790) (lf 1843357) (lf 1843357)) (node (lf 127557309112516) (lf 1130538762238869612) (lf 127557309112516) (lf 127557309112516)) (lf 7986913395) (lf 3416479)) (node (node (lf 1071961176664260750) (lf 1130504670935449612) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 14295916691) (lf 1044917583901933590) (lf 14295916691) (lf 14295916691)) (lf 66528440295481) (lf 100067235512366))))))
set_option maxRecDepth 524288 in
private def p25849 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1b96283826a8d7309740cf86b90dc9159e613804d186a159c6fb8c1f1b9a306c28381ad04da36126e6cc27009a14046f58def1bee307c13785050bf201346e680729bf307940ce4df78bf237d63008c3b1be7141428c4df18a02067c1a68259085217ca6f7cbf10862373a6f6c1e30199373628086a90d5e1ab43bc870d0e9a1d6c39586ed069a067421481e31b9a17ca6f5cc271bc701346c2cc3b1b0a37a22b3cc271bc6306c280804d00e61abc356870d0e9a1cac3768de9069a067c0ce8c3b085209640f181e70acd373626c857d0ac2134c2918c368acf30dc6e685669bc7309c02680730d5e1c343958de91876141c6f18bf104ee06b26f4c4fd085e0d326f1cc27009a01cc357870d0e5636fc6f18c3a9bcf09640d64de5807e05126f1c7e11bc3184461e4ddf8e9a1bb26eec4730771159e28485f709b2159a6edcd650eb9376600e813117c5375e0f3819c9bab151c6e9c4d90b613746274840f066d373e6c2834c8d731ddc3538072819f1aa43bc86b907aa2f3c0b5812f0262033c5f18413003a08bc0744dcd8cb630f2222c5ef0ab2136a221c44308e211126e5c3fb0881372609e8be29b8f104419b4dc59b7e370408b4dc384c636ca6e0c2570e4d36fe27e8437069936f66d2804d1b771d8c03882818e9a1ab213fc27f057a0a026dcc5b1043216e26dbc1e3019536d60ce8d7900e136ce27b8055033d36c62c0860f0be536be068825d033e36b608b86eb04af1d9c35f425384ae0ad41294dab824612dc2204da986ee145a6d3c5d70831369627a85129b47182c61e4da1810602aa6cfc5810b65320e1898278989f31446418c51189d320e3038c828ecb1c343b241cd804a07340c54c518c12180c6284d958b0236526cec083015d366e31986310d0d17d623a82ce8be317c426b85f49b3314340d74d01861a34026cbc7950e170ac438a870a8df31dd437c4d958a12196c2f74d938bde17b413b843e9b23020c0564d8f82a605340564d8d87fa16326c5c7250edb1de43b64d89810603126c3c1b9002d36166b780729b07097c0cf4d8180b20d326bfc215059d35f615c82cb03ad35ee28584da9883012c0268c409af3158c3534d778572120a6bacd75103e164c40d4d758b2a165c42b46dd80de1b743b7c7790d511bce3b786f29ae7158c3ae4d7180de35be39187770d4d34a60098d289adb06dc0fc4d6b960a08ac5354d698a0614626b3c2d3064535963bb87229ac711bc24083ba9ac3097c486463d8c5218f26afc1f90ac1357628185168b0718d42c14d5b89be0d9419a45838b06120a6acc22b09c200a40c64d5789be0da42894d55851e1b943bb86fa9aa716bc3264d51824612dc0b840b589720c7433640b18162003405a4d4f89160ce41dd4d4d8c6612d42f4866a9a97052c18280bd02d135262d184da8a770b7c29d86409a8f14946a04d458c6212342d486509a870c44336415b8292104c0ad464f8922193a6a0c6310c9a34fe2c084da9a7b00cc69dc243032d1a5600486950d2534e629583949a6f18cc2e6866b08e2163269ac4c10cae34ce652874e9a63000468c4d2f863619ba135c26b035934b6270818a88330c5c3344417882e10642414d2b897a0612694c0150189349e10e82ce9a4b122c1df473d842a09ea34cc6990e7a1172683c14d1a0d19be319866e8dff1d9c37f4d238082005a124c23b04920b3a673c0050002339a690c7790d7129061718184947f290451f84829a3f346c3af4d1d80820d1238fc74d0e3d339e0748ce708b9346e3bc86dc8dc705ac064469b8d361b8a046c1530119346622e8ce9066d345e3b08d158ece1cf2689c0890189341e24182bb02c11b3e68386ce9a2315340ff4d0f8d3e1b52352c6a50d9d18ee314863a9a1b14942ae4d0b8c6606bc285850d0cdd342628681ac9a0f1e2c3a74d0581de03ec00b4d0389b216ca680c1b703fd33fe245841e99fb1cdc2604cfb890e0fb41dd4cf98e361ad63b786b48e671e2c39946bb8ece1aea67bc5810b6133d624383ba99cf339c35c4cf38c62193a678c7790e311cd634887508d3f1a7c39a46a58d4a33be3a784c08e6f1df43a8469d8d3a1cda676c71f0e9a1b82675c2e5199d33a638c8ce78ef21cea672c6f50eea1b1a334c6330cd1338e38c87790ebd33860a78153018918fe2ca82db0c7d337e29285468f031bd43ba878099bb06dc0fd4cdb89ae13642ae4cd98d421e1266bc08f0a62333a3c4c7890f161da266ac105067e109a65ec2dd1979334e652877a99a318ac254854f0ca5331616c8cc4999f06dc0ee4ccd8722120a665c63105e2150c3284cc98c5218fa663c05b00f600340624cc58c52165431f46f18e260c8a362c7110d231dfc36241b58d221bc40da4cc3814e063c0ef4cc1867e005a65fc0e10b1e108265ec5370c8132ee10a8cb9836e0ba41674cb78292056a65ac20b0fdd1c4e3be87108acb1b6c2b1c7770dc9032e2b184d50ac90326064801101951a8e35187128eb31a443ac84d299670c6c186868499630fec210477d8efe1df2657c05b018932a63158ca8995b1c3c655c78b0d9d32a6255814b0a9e0c2432b8169194f1e4c36bc7550dad32963c587889947023c0ee4ca185d20762365c7890f161c3a350c6a10d95327e3fb8097109932761f2849d0981326e0a482d302b532660a584a105f6059a64bc38f0771) (q (ReplayFast.packedGroup 6 0x12ac6a54d438c66350a6f3c5070a35037e0a880de8b1b18d42c646678c66199a335c6330cd519b6319866c82c305340b0452f8c6e14ba326c6310c99192e318864a8c9318c43244171829e05c2328c6310ca136be1708cc89a13019468446e580ca1b926a6c3171a9902d631980b4999712446654d7380a601645e34ce3875e0d1265dc3fb0879000e2be8137000530ee08c8016984f0da46714bf18d1616a434441e189ee35cc0cf400397e2000c02b8c2683b7076c15b81e08e13119415887090e91307e1b48d98983700ac6cc4be3862632ea384c7550e111bbe38686ee800715f409e8002973f0e441df47738a122e7a001c003028615f235fc4b51a5d000e5f18003184e13d460f86bf183637f46d746bf984e000c60f835d17c613d42be805f1bfa2fc406884310ee60d3461d87270a1a1d9c35f8de71c0d37f609b857c9b5f2fc42188dae99c700ac6ab8ce31b3101d62ff80751ae735cc2894d0984ee34226ccc4df1b8d30f60b18184987314341368db0986f14242e34b9f8cb617b2391c06504ee36622becb9f0afa10a43918c26986b012435e819b1c0d1c8e001837509ea0134391834c8d5b13743018da48afb000c5cf83750a1e309c1c384f5009a30e461e8c1b123e10bc61d857d17c6007403886ad0e9a1bb40ce81e7186e142461a4c3d809a000c1ba87231bd230f22bec04d000613d41ba857c9b4710c41a64c39973e309c001850f070e0dd460f86091246247c218842f17e230ec0988be3003a36f426e8da3187137ee27b8df88aab14342aa4c3d9876143461ac0030aea15c461a8c3d186e37d6292865b0ab9378e29384829b93149432185448ecb1d94357472380060d846f187229a6b01546d74c3389161082381c49f1a69000e61380030e060d7c70e4703984e30cc001835f173e307c6e485070e06306a6e4c00318660d3c28d4d5584be355403a46b78eee1ada6d6c263086e36b46c247039c2e140402c84311b5e3722349c78b0e060ac20cdc6bf0ece1aaa067c1e5000235e40cd4003819e30cc00181430d2537860688dc5882200ac0744c2588261172349cc330d26033a5e7c2e904a9232e2c085ec8d27000c09c86931836000c0228bf1173e309c2808431069a1c8c3bb86a7027e2f8c35ec01d00e11a4e001804500ca018c6138bf1173e2f3c2188dfd003a0344349806c8007309c001805f00ba011460d8501183e37fc5f846938d4e1ddc35e86a90ef21a4c08a80b90011000e60f8c27008a000c0328061023e049c0928c1b0e8230ec6f08c1f173e2f3c3a08c3b0a0a17cc2c08c390c0e04c461c8501183e2f8c129801d045e232c05e8db4908313642b04773886e09846e24003984e2fc45cf8c1f008a000c61d8de1184e2e7c38c8e091835000e13080028e33140435c46c184ba3612213c5dd04fd033e0678b9f186637d46fd81370d81108e2118469084d133e208802b08ba1cec39f87790e9a1c643b98337099e172a3a0c0591c191b066138bf1108210c460f837b184a015c2fc87411836097436047419082309c5f8843106f6309428a80570bf206b412c86c19b92045e0688411022e1174360870d0e8121065f88c271082306c60f825d0a02015c218834d0e4e1d9c35f811701a23722420c507035a2fc46138431108217742214e1d82862e7a6facc33019e2e7c0a18c1f1bea1f8270dc47908e610f26ffc25d086237fc1a64e19858a07e270bc13717e13856015841101a20cdc08b87171c271ddc35e4e11899a383e12e819e89ff00ec27f4dcd8e5237342e54e0d9bd2377c03a4e0b8e3210443bc873b08c1381e06881169c0705ac0624e0184c636fc6ffcd851bbf377c39444ff876e0d121dac04900e10ea61da83a90905033e61984ff019d378e3bb86a7000113fe6138de31bc213fa6f8c55d1bd7173426d4dcf809a37a23adc27104ea0b3a27fcdcf184e1d6c6f58c1b009a000426686ad0e9a1bb40ce81e309fd37ae613804d1c0d1d6e613875b1b9f14146f5475b809a30d42718c3900021abc386872b1bd230ec2c084cd0d5e1ab4386874d0e561bb41a68df1085210c47018c1a800713f400144d38ef21d6c2694dcd8e9a1dca6c1c6a900d9159e3b7806c80070134218834d0e461c9c3bb87670d4e1afc0368003022d13fe0f385c7186d01d627f8d8280e714942a4400180e6000403a455584da06b2067c5671866309c0268dff183614042aa8deb0a0a18543068c1f18721ae45f880730d5e1ab4386874d0e561bb41a68d85033a10a412c81e30b8e033c61b45c78a4a15822aacc270a0201346e68c1f0aaa00745f1857d9b9e10c470045558a02013403786a90d5e1ab43bc870d0e9a1d6c39586ed069a36140ce81e30afa30ec2e384d30a42155461b8dd98a0615822bec501033a078c2be4dcd984e140402686b917e23764280804d00de1aa435786ad0ef21c343a6875b0e561bb46c2819d04be078c6e64dff9866382c613804d00e61abc386872b1bd237fa705cc331c13141c28c4e0780e61abc386872b035a37a461d827717e210c41a684f91ad230da6e6cc3b0afb14146f884d90afa134c2aa8dcc9ba7374c2a24e058b02190c2d84e038be609dc5f84e01826a2fc26ffcde1187537f609f8be29bf7186c61e4df7837e0b3a3b7c76f0e3137be0108dd08acf159c6194dcd8ac230da6c2c501033d) (ReplayFast.packedGroup 6 0x1acc0c98197038a010404c8c6509be0cdc071869484d701941354e39979638e45da4e43807a092c0cb4e41979600045da4e3f89c2009271ec041069134e60428d389c77071c3e641c38a5a070a71cc36118e938de26c85b49c6b006c023806e9c5b01041a34e1380e21aa468d80249c070e5c19a4c918ec62f2614080008227044c5e441db86ee0f42089cbcb176a31d41af8c9118ea13e45e58bb5009a044c63281db188e079c1e3819d19121bb41bb828107a201bc00d8bbc83b7044c6328c9118ea38b45bf8b7b00c6380c0ed83c71911380e0208bc083b70ddc1e88bbd187e076c0e388ec99c700fc71043d18076338a089cc9118ea13e45e58bb5009a38b45bc8b7d004201bc1e683d1078e1aa43538cf11a36158c6b28e1309f60d346238113187e13b40128dd7866e0cd41fc83a30e5e1d12089c0630a0e2f2c5da804d16fe2dec5e0800d007a06b45f682591bae3034068811302c603126ebc06316fe2dec5e0800d1c0513ee27d8dd69b43057c6d04e2d9c5a2f6a719c241032d38c627d876a9c4f08b47134e2f8c2e145a716cc9107aa31d2715c4ed0669389e275818c9c4b03f41284e15871e14ba707c21504f9382e30b8c949bfb10c463a4dbd8d1e1ac404d4025804a071c0c54da3805608ac0c64d9380aa383a68fc02d06a6063468f8da49aa70ba46674c2b81fa32c2611c11d01bd1a6e01684ed1b8e08ac390869b03192fbe02c85011bad2f861b48bd0979704dc5e54bd5879232225e9c43106ae0d325e4cbc9191d2f46276818b19da0cda5e6c35118e92f2e63a8c0d0862110c3ee4bc98ae232425e0c507177f06b40d5819717c6065237bc2bf03b91a663a384310d2f1a6439343c3850a09fc12e8910844f1aa43538d1b0ac606340c5819d033e0b5c11381b105fe1a5c37b8266877b0ef423583c290bb196c6de485b8056389a205c85b10ba112442a41af83ea142c0d7411783ea354a040c117179a045c2058081069e2f2c5e984f9026e2f0402b84310e8e1c9c12b805f027a050c5df8bc91c0e096413081ad0a1a2f525e5c05f069e142c0d68259027a04dc5df8bc100ae10c470382570e4e1d1c26684f51c2a2f441bd8bca8e8f015c6d145cb8b3a136a267c601099d096e2bf8dd10b961d1c38e411780060f2409b813d0102102c712805f06f62fbc0278be11846141c0d68259069e000c2b98c2b186235a42fc861104b6045a6b9c215049933e610e8d8c997b06fc26d4c2d88360d225e3c4d50a89102e205813717822f1c0408bcd0a0235cc1a78431069a1cac37786c11b2530762848dfc9833139403e80270396026c67c83348817000c1e48003028604dc2058c19183a2fbc616825d1862382c30887e0881732f420584310fb938a6208845c9c4f10441994e238a0a183428c4e0b84fe096c4144dc199b617da6c9c143179130be7058748985b000c1e48c1d0c0e18046168c2f18621dcc7114d5b890a107a617c3c9185d1dce2c0860b0ee534d624383b899ab137430285129773009c6ad4bb789d20cda3c5c0350689147628286150a3902063c58081005e04dc7138bc1179a10c402b813d02862efc4cc8bc9178e09742808e071b820d32514c02b1ba128962188d349333017c03d46d98a0a183446544bf899a0cd2040c081026e000c66a86d9176e2f2c5e0839b179a10c44cc813d177e104425f899a8db3000c0408cd5026e04f4205804f00060f246118bb917c2009c03e839b01a21044199868f0e2d12fe2458465883e11e41dd440b87922fba12dc431086630ba040c1371c4e2edc3c5800301022f445e68e1f1b2502065e08a25145200d45e68057086213d41a687250e4e095c68a8e29097e04f40a18bbf179203440118e070c12045434a825b08ba02040b4840b0db21192714c45b08120d1a713ce250006387c7114e2580060f2465e4e2387960f246154e2188360d1a3c5c0030f160d5c5e64e17827a10823c5c78b1c2e387e281851a9c2f385c0014e1d8a0a146a70bc357079630aa708c5f30bda0c54706c4b902e11dd606887749c0b0e440464aaf955a2abc241478b8f16000a6fdc0511bf5380627b819c9bff377c6c24d5b8736356a6feccdb0bd936f666d87729b5b140c6864d9387920f1c5e94d538a1606aa66ac36306ae308a65ec5791851306e35d80088f170dbc1ab8c28888b1424222477f8a1a364a3bcc04b1b691dde1b08dbc80eb13dc03a477580b236b238cc0590e311ab61ae86ac8ee3011c6fd476b809637e23b3c0551c211d5602c8e008d830164360453b8c5214ea3a9c6311aa51d362458cd482d3052c0b4415d829205720abc14902ad05660a4815882cf052c0b341658296059232cc62b0cb1195631586548ca718ac329474b8c5232f231fc6290c7d190631486408caf18ac32b474986d2306a38ac60b1c091b6638a86d88d9b1c5436647078eaa1c1a398c7550ea51c363aa87308d5f1c34357473f8e9a1cfa394c74d0e511cbe3b5872e8deb1dd437a47058efe1c1234bc77f0d2d1cb63bf872c8e871e2c3a147478ece1dc2359c7790d651a3e3bb868e88cb1d2c23247458e8e11923a1c74308c91c1e3a484648e0b1d1423242b18e0e0ac234bc7050561002634b80088d1f1a3c0044dd58c8637526c2c0591b09373e1af8dce9b1b18d46c641cd89ce07326a8c14f1aa1193e318864e9a97))) (q (q (ReplayFast.packedGroup 6 0x398e28681a89cc304a413e4e5f861212b432b4c1f81c2307a72ec2450b65396e2c3840683e716240f94d11816e344272cc5d70cd52ede24f8bb69caf0bcc67947818b321e0272ac38b0745394e33d8e518b561932727c4b10cdd39360d08c8298af129462b4e4b85fa1952632c4a918c9390616d8599199138e60db831b03fd38ce255830918c9388608b827e9b8316a46e047078e0e1e126fec479077d3706178867b1adf1224326470d8e1a0e8268cc38b0741325607e84208f131e242bd478185b61e046644c938df21b4a647c50b035131d61ff80de98cb153c32b4c578b7e1952623c19703ad30fe17085310c8130d61fd843e983f163c12843d987160f62606c063002d2fb62848dc097b70c2432a8ca702d12f56047853103b92f362ab86568f031e0411a4bcb858a07625dec5c90ca92ee61818bb78b821952364c72f0d911c363868784976b0e542414b7f883a2df601f834496f3012c1af850100e235bc1a646eb89da009217fc4110056346216bc03303290ac60168e2719da3742153c501033907ce06a8220833f018c0d74113803e1b7471f40cf97921b82003cc75054e044c0678117188e14040cf8bcb176a001c61f801f00962de45be806f0d521a9c1408d1b0ac635943b1818b031a36140ce874705ae084417f81b105621be413382891c4e144c64981f3191d0a9e0038c3f09c2323c08984eb054d092628186170a3107de258866a833f2f2c5da835f18e9001e0898bcb176a001c1a78c7506c2387c647416f8042159c6e84007800e31d2069c01d0d7a1dbc60f4007833e044c0678117188e2f2c5da80d317da0074124816f000e090c11f8c9303ee0654375824718ca348c6c3808303b91bae5e58bb5003a14b6025856683ef2f2c5da801d009601042968c64800f09245e58bb501a62fb400e8007191e044c0678117188e012c0cb804118ca07dc649852d8ace091a0fbcdfd022505be1248bcb176a034c5f6801d000e323c0898503019e045c6238501033e012c5bf8b7b001e065c11b8243047e05bc5ea8c0c82df005406d858d09b614b416781f702de0332124cbcb176a034c5f6801d0226033c08b8c470a02067c375877903c6092400a8c348493044c0678117188e14045e58bb50096034c5f6801d00e21a9c6b2834d0852158c6c282590dd6067c0b5812e848f10545db40d3800e323c0898503033e2f2c5da80cf022e311c025803d1c66065c3758239048e034c12486a7179a01c2124c0d30226033c08b8c470a022f2c5da804b16fe2dec2b18d651b0a06741a6825903c610a4097816f059e14b42b040078492001c7058bec8133180c3bb40078492044c0678117188e14040cf8bcb176a012c5bf8b7b003a01c435486a70ac635940ce834d03c6001c11b823f192a032c33182cf010e031a003c4a317962ed400e8cf10226033c08b8c47009602dc2a68b7916fa065c020803918ca2ef426f8337177202641fc80070719092608980cf022e311c280819f17962ed40258b7f16f6315c3758bdb17da007403887790d4e0a040f185631aca1d8c6c2834d04b210a466a8c931c420054124816f025d38860678c3582d60332124c00d010e09240cb4bdb833e033c5e58bb51c86034c649860509ba1ddc5e6c021003631945de80831a45067e5e58bb5019e31d40cf8c8f06c2044c08b8c470a0201846068745979a00021c6c04b00421a541c683d90d3e1d125eac071179b1a9c38ccd650e8d1bae08980cf022e311c6068bcb176a1c6462b419f8226033c08b8c4718ea0184606800b032e088c0cf8c570d82097437586ff051e17e46b4419f8016065c0898159854635a208bc063022d033e71c813f18ae067c5e58bb517b6011c0ac8c47179a303412e80ce979b04c471c419f833e2f34632419f833e2ef461a8bd5191d30d65e58bb506ea39040ac8c4717962ed45ed86a70ac630d43b88c8e97ab2f6c0ed8bd4833f38e401f8159188e2f6c5e58bb5186a323c27b819f1c42324c26e83750c0638d43b28512833f05646238bcb176a30d464784f717b60d3c71a86a70ac6011c0cf8e4d1c96315a420c4d7108139360ac8c471c7209740988c0c9c9704fc71c4c3597b630d470f81129c9300741b58dc69c8f00e40ca4e458456062271ccbed17b605646238bcb176a0074023806b0d4e158c6fc850118e9382e01e8e3282b305646478bdb1c16319461a8de69c172f2c5da8bdb008e00847058c9300d61aa4678836b1ba1382e0ac8c8f03e6044a6fec6191ad132262c28220986b0ddc5eacbd518e90a9e64981f39c1635a20accbdb1c722f2c5da80010d4e3594089850b16fe2dec0f98159054e30fc01c8197032a322461a84f518e932260d58be3035930d671c806518ea1d1c60642a797962ed400e8e3900020a043b186a91a3613846ac818d18ae088c09c8c0d191217e464a8325054e09646fe8c34991338e46d28c7482b3023c5f6815f0af2325464484c90f321f7c0ac8d998d221d4464e41f39c722f2c5da800105021d8c3548d1b008e2ef403e8e3f187e07cc5f68e4319261ab463a41f397962ed471c80010d52346c5de8e3f187e33c4089850b0132366415982bf03e607740d5800b032936665e58bb5177a006c089850b1b323194020819505d2354c0ee81ab03520b14032829504f9366671c8d98813333c45e58bb50036) (ReplayFast.packedGroup 6 0x2b144e7835113952b161b5835f1619033e06982cb02a20ae40a980cf158a2b845728d2303ae16d2572c375139e0d4c4e54ae1819e2b841b789d295c3033c1b9836116592b1606783750ee52b062b88b38948716d450047738ae2277a38ac5091be913c6335855c835f0cec00b40cf81a60b2c0a882b902a613c406789b31396348c0eb89bf1c7e15c468d89df0ebe14940d7860313c627ac3218546835f054c0a88d23137e13846d289ce819f06bc0678a01192215c458e8b290e2a1a9c6b28b0d09ea373c3568b8d164a2c8421487728e2b38d46708a30819f034c16581510572054c69181d7019e32440a981511a4627dc2708da51405033e067815302a2348c2b885791572000c2dac3ad00e506be06982cb02a20ae40a985f90c12180c2fe85b51a46075c5608715142a2c0c55e81130ae2012c0238b8515c2290c13681ae9583286456081130ae2012c0238b8915ca3a8c522471582a605446918b990e2a286c56281130ae2012c5744b9982a605446918b991436033c5624b998c8605440a98cc10a9516d6237847d15da2c845948b99164913c6069832909e217e430486030bfa16d4237847d138e278c4f589e717331c542c086431cba107a5cacb950a1614245724b959712143456e45b581a613c400080210bfa180c26f86a919e20cdc2268b9509ea008426f8337081216d25cac02109be1aa4678833708121a9c6b285b5171b01341a644f189be05440a684f10a26309c3af876319e2346c1408001136626e401386eb066e37444df840913c600f4279c24b020d13c627784f109e62e343548b9900022e525c6ccf117192e6600089de971b13dc27984f109de137c5c689df172b279c6fa89ea971b00846f78335066e0e5c2048b8d170a2e446fa8b94971b2ba45c48dc917312ba62c08715171a2ba436fc5251af516d65a08b450e2a2cf2273c4f30bfa144a1cec3ad0689091e2178b78831316a421040d39d16006415c82cb03ba1204237839d141a06241e08b1901a6276c01980311d122ad45318247073e2d341be8b5d08222f821cfc39b0fe1091e59a83510fdd034e1ce82b90596077474581891632283400c839f156a00f41238b5d06da034c273857116e1139e74981f51d522b6a069c39d05720b2c0ee8e8b03122c6400c8a0d073e2ad401e824716ba0db45318a3d008e034a123cb19048e0d5459a424796320e7c55a8a6309ce1aa435386ab19e234842b186ff048e2dd42da8b350dbe2b6c28381931d0e06b41118afb129b096414785f90a311b7e0a9814f0a021dac6f645b5800a064c1118dc4873f1bac3708281166a01341aa806e8313283402080351d12276c0c4839e89cf00041af8b34873f2cd41af88ec831300d44ed8041156a00fc5318019067a392435486a71a3635940c581891c7e3914275822316ba2bec5ba8b350c32373c2da858116f50e7674582b905960774240846f1d3a139c4a681cb073e00d41e086df1d360e741be8e8c8dbf11bc01a848107821b7c4a64a6f8286093236fc03503960fc41cec39d0fe10e7e15c82cb03ba3a2c74e84e7129a072c7538e990dbe0e7c74f89cb007e3abc1cb846f08fa0d0453784208dbf139c74e8e8b05720b2c0ee894d1d32273c0e580191d623a7c0e686df0d6a3acc67089b69d6701f404d4eb1890211bc19483510782258a74cce8b1d3a139c15c82cb03ba2534753848108de3ac4194839f07823a62758c9cb06ee3abe2ba89d69d333a2c74e84e705720b2c0ee8e9912993a9e2bb89d2929b120423789b3006a00cc01883c11d1215d4504894d1d4e0e744f88a0108de11f420f841112d13a9e281837d1c5e286a4a6c9f113ee280415c846f058e11f450a8255084a2532273cea709ce280a724c34f0001139e7538e8b06be0064026806f0d5233c468d8e4913ee139c7574e4982a2054c691803d140227c42728e489d5f3a240c589f69d5b01340a9814f019a07d44fd8eab8a0236d2754c04b09ee36d2067c0cf1c7d3a865198ea1159d01ae026806a96130d7c1b88b2c94df0e5c1a08503057236a471786190b5a35147548b09045629ba754c53512a13a9e0e582b9059607743e64ea591de14d447b4ea382a6053c750c1f5019930661cf8c18929b1054118894c9d3f3a7c0208035137d3a7e4e5803315513a7615c82cb03ba3a7474487cc9d3b0ae416581dd0902054423781531a460f042b68b1d14223a6e1cf8e99839623ba74bc50703553a2674b8e8914193a5e0e381cb15693a5674a81e903ca2b7274ac48108ee11bc23e8a2b03ce28fa749c153029e03326afc2cb0582357a6dac153029e03340f18db49d230bec191439d9d220e741cc8a009d23281c1cf8b109d1f0b2c160856119c207e26f6c19d1bda28f2746c57516293a2e0a88153002d3a260e489f68ea7123417687528d2f10bc34b8de89d0f090c0c94e85812e0572741c45508ae2112740c3dd012e05743648e549cff12dc2ee812b088139f61fd841e8323092c0c84e7b8b4a136a5dbc303176d1cd639a84c09cf302940b04e7788f211cc22048d9893e128446c430f861e0c743454e7598be2ebc1aa8c688e0f18a43834e7385e6193272bc4951cad39c607a82529cdf0c6c736c5d5040312d433541fd84020afc0fe4e6b87f21d0a383c7070c8139862f48e609cd303dc20f4e67896219dc732c31b0cd9)) (q (ReplayFast.packedGroup 6 0x23ec15c82cb030e075c06980cf004a0e0c0a881530a0601cc6b181af0a35038e4f5864313c502460128b09004a033c1c18091140605440a980e313ee348c0c9857314220f2475689ee81c7013406982cb0572061c00f81d700de1aa46788e2b140215cc508852500e6151c0c489fb079214046da89ee8123009404880e305720b2c0c381d702a2054c47788ed035e358a071c025019e0e0c069848105960ae423b846f08fa23fc0eb8aaf00360f1c55c852500e6151c6b1818901c523fe0a981511a461204012846f11fd06460a981511a4606422b3c04d0acd06461c08de681c701340c8409180021aa40e381c50036009406980cf0706240c07183c701222ae429280730a8e358c0c4819195420f242808db5144d06262818151057211bc163847d02a635ec00b833b0312145a048c3c719e2071400d848102a2053423781531a460eec0398b1d066a13a45c281910122299a071ccf1038e07142408151029a11bc0a98aad1a460eec586833509d22cf40c88a57012321ec04880e292070094240815108de054c0268aad1a4623fe1dd83811235226655c8aff1c16299a1c1c48102a2053423781531412275c5a48b3100360d6c02683df11fe071c5588d2307760e0c58a88990122005c01e8a5f1b06038e678869501c60cca47fca0913ae2d2459883df009a0d6c00d848102a20534237815311fe2ac469183bb07062c5444c8963002e00f40c78a5f1306039c036876f066523fe1ef804d06b6006c0a9814f078e01bc7098b610d5213343598eb3147236d406681f515ad23ee2b989de90eb0b1c23e85251ad2136c30c86150b1915960378d7909f5133e01f8a5a84b715cc58841898b3a1634308864c80a7075c71d8ab0804b033c012805305960b045988189019e00940298b6102a6053c1ea80cd1471009602982cb057200940eb8565136621d44e789df09f2054c0a88d231396009c16582c10a320f544db8e9303f606b412c825b15ca279a12dc5190bf2146c1a7842f04b6278c47f8e43138e133c4dc487593be054c0a88d2305960b0428385051d16270c0fd803d03ce26e44f389cf139611dc237847d087a107c208842f12fd159667082cb00a60b040ff815302a20ae401281d71a46064c240847708de11f443a84ef0a0e141474a8abd0cde1594482854f147d21d650a8ce10596014c16081ff02a6054415c802503ae348c0c9814d08de11f40d58e95002e063c01e841f157a012c43a88fb00de240c35380e70ac6299c7188a1e957b2b745678aa587aa28aa50ac15302a20ae4165802503ae348c562480b83f63a4a0c9c01b00422802012c05305960b04012818999c207fa012c05301a60624012819310163a4c74b8e95158a200a405c0d30312120416582c119f633840ff880b0c0f181c10482070fd9181e30387e690170b2c16081ff10163a5c74a485b9a06151a405c14d08ee0b040a7880b0fce1ed43ce8c9d0e9e1d44652877d1c661d2c408880f0cea19b20c9c0d3057211bc2a4854b09aa216c3268193129f186c28c419390b6064c069885b02a6054400b80190312009450a834f129e2aa455e80010ede37ba50ac0d30a92135428d494f929e00043548d1b1c4e2c843758a1490b7054c0a780c510b5253e4fe8af115da2a9402684ed1c2523fe30c851890b70b2c02982c103fe034c2a586430a92135415c81ab0a323a5430c88e7064e181e10588fe8acb011c3b586ed05022b14037418988de11f41d6837716fa0d042a4854b09aa06246d4402580a6277c16582c1004a07ec74989b707aa273a012c05301a626cc012854709aa0b2c1608ce10a4307fc0d540259396277c16582c108de11f40128521138607ec0f385651d0e382c4f189b9084a1054481456593d6190c0c9c2b9058e064c0ca803d04a1148615c82c70a0e14640c98195035a16ac01e84f1852e0942012c9df0aca26fc2788025072e152429084ed038e1bac36d885b13d6181c3ac84f9139d216e23b847d0aaa09ac4f389bd088210cc4794607938e26fc15c82c70c86278c127857f045a279c3088607129d15964df81c713be0b2c16089c303f6079c47344f1937e13bc28389c3139e079c02c86eb0aca0672012c4ed004a13b401386e10e3e0cd41a889ce80a7034c292805309e2151c5b2885a96db007c00d89f696cb140c23b82c10a3206b4570c55d0ce2396242dc5031d1d13c606980530b6a033c50489d7162a006c2788ab10dd613b4370828110b6384c71a804b14723a8c56b485b86aa2cc2278c9d715c2216c277850b18822b5c03786a71b6a13c242dc5251d1e216c0238ea31471216e03983970b6a2c5403786a919e20cd42748b650322216c52f4191807a0642278c5630ed628e2029c0d3019e0b2c15c81d700a613c45048ae100362f842848df516d92f865b48b8916612e6620887da971301346b88dce95d3140c2ae44f18a06034c292847705822ba46b484f108fa140c0698525058e185c594c58d09b52ba628185190a06034c29282b90596075c0a981511a4612040a682c108de053c30886150c1a0c9c32685450a3633ec0c24053819e034c29282b90596075c570815302a2348c4e589d70a06273c00b84db007a26e428c84110bf2014c4e1805915ca273c34b89e680a717e44e781ad022e17444db89e700a61a5a572c61113d52b860a981511a46) (ReplayFast.packedGroup 6 0x7e44054a318fae033402f8a1f966a0d7c4ed4a158ac60672066c0d3019a2cd24f8c03b075e363a066c9f116ba024c5a68a01075e2c641a98093169a28041d78b19072e27c45ae82cb057205340a98a1513b600bc05580cd03b1285626f80210ace0cd2500c2cb057205340a980ad016200e40ec45678042159a4f8cb3519c228f41ea8e1f16e1271e017807a930713b4016835b8dba062a049c35b012628341ed82cb0572229e0ec8481029a11bc0a980b1015600ec1dc435b812628341ed848102a211bc0a9803906b62cd445383c91479229e02d89db114e2b6c59a8501008a260c0a780010d4e158c0ce89b383c603224c1c3571669229e4538063130628f2453c093141a054c01c83db08de12040a8835b9a460ee46c74093811e260c51e835b138e26cc4ed8983147a0f6c04780d30036012c03786a71aca158c354848108de023c1df814d029e018459a8a8b0a0236141a68111021a229c43280930d29271e56d806300490d6e4d9835b13b526ce4c18a3d011e016c069498387922cd21adc35b16690906120842092ff12b40b4497b96a213ec569496396720246546809115b9251e1708640920704442e48a9491fb32b419143cb84b60f2c374c3c916711b6e64f87aa84b7120423b846f08fa28dc51f83c7146508360a6814f03090696012800b034a26dc03182b9059608340ee89db1366072c4e789c300c226f423b847d029e22740ca89bf039a1b6c2b18d85022210fc479420d841a00940d289b700c6270c03082cb05821ba44ef81fb03ce096c4f587f58a0a184428c46e9841a00940d289b70dd21fd243acdf51a811fd603089bd00c6270c16082c7138e1bce13c825d0fa51ba62818874841b00940d289b7136608340f187f4841b26dc10689d684b726f44e189cf08ee0b04163847d13ce0a0c223843704c625e2106c063138601144e78501033a1ba4379800b029a053c12d820d0af20c844e989eb099206123fac14f019106960d289ce899f09e412e88fc81d3306c07444bf875a077212dc1c5097d06960d283c913a5069601284cf138601944de843108ee11f421f89b305960ae40a781a503c607a44ef81af03ba276c0e580bd116d06be28585c6834b009426789c300ca26f423b847d087e06bc0d2843113660b2c15c81dd13b6072c3fa41a5859602dc16081ff004a01944d980450016069412d84bf838e06544df425b937a10c412d8072834b0b2c05b82c103fe149401281a500ca26f421889b3008a002c15c846f058e11f40e281d71af6065c12d85451cf616346fa864c84b70e5c1d689cb004e0d4475986b10d6a359438d84bf069906be0d783d513bd06be28581af13ae171c2ba89da835f142c0128065137a10c423b847d087e26cc12d81af12f5133e05b802503320b0416581f903ca14040228df90dda0f241ea872913a6277c12d8de913ce032c32d89ea84b726cc16582b908ee11f41ae83510696275c4e58503019636a42e381dd13b6072c4a385d5087906be1bb89cb0b8e30644ed405380a602462188b7880a7007409f89f0804b034c0128091019e014a0c4c1af06d206220d7cb0d06ba2c520c4c3511661033e01a83790739014e15c82cb004a3a2c01981d700a6033c01881891c7627c20c4c47d08de00c420f8033035e06241b4841100f224720d7c2b9029a0b1c478887301ce29bc47440cf806200cc034846f08fa3a7c526841f1731014e0678a09004a0b2c0a882b902a6005c0198052819f024401282cb057211dc160837d0a36140c28385051d1607ec33780331d26075c74a890511ce153c50881c715710246012815102a602440678a07004a133c240846f07760b2c15c814d03ae06ba067c57901a6033c240846f004a133c1dd825b0a1606b4481811714720f2459849038a16149423b82c11ad22b842a2439f8ae2284212dc96304b62d442b88b4884b70094066802512c6240c240846f099e0eec16582b903ae260c1cf825b1639240e0e282d712fe240a4c1c579141125fe4bf8a090ade28424bfc1c70ae62ae24b1c0cf05960b040a9814f0a0e06ac06281fe9207281c0e380028313062450040cf99c2033a47fc48108ee11bc23e8a03038e2aba47dca3903ca2b5a477c5251bb1033e01284cf11de0b2c15c80cf03ae12040a6846f077606ba477c2c1059607e44fd89ef101707943e745558ce21932267c15102a600d400b4383879228c20d7c7990fb2025c3e6419185960b044054189838e2aa2067c025019b05440a980918066005a012c2cb0582054c0a7802501222cb40c48b51019e07ec06683d5146d033e012809113a606bc50380cf07060b2c15c819103ae000c0e38b2d02a211dc23e8153002e133c3728555088e2a145ab843711e5133e0018b2d009a2bd458481c700de384c35484ed1a362c4472284ce8323009404889d3165a06bc0c48b5109f201340a881531a462c441aa806f0d4e35940c88d090e8e2a120c8cb8916ad062647780d30a4a033c01283830a06158404889d3165a01340d782cb058206240fc8eab15a5062606980cf004a0e0c16582b9031206440eb41898a4a01cc2a381891ac523be01280911612274a048c3df012106be0a8815316da348c0c9409181a6033c0128383090205442378153012206bc4df8d23077623ec28185250a8a0b1c23e89eb0c8637d459441af8122)))) (q (q (ReplayFast.packedGroup 6 0x2abc0a38aa88acb360c023c153029e013402580471d41084e2a48030828f137c0a3804d09ea01bc3538d65069a1594316862f0eb1044e02982131582023c0188147029a054c02684f500de1aa43538cf11a3635941a68571136216d42b28b1d02260edc69681c50165159625184df0af2159419a45b59362128c0478147007600e458e8ab909be38ac2bc85658716375a1cfcd8f06e70ec41db8b10842700c400c8021003e15c4089c14d02a62c7455c83b7017f07540594053804a02fc03180530db2009405f806300a600c4089821306e6006c1cf4373804a011403786a70ac638040f3802500c601844b14213804a01145048ad716c2006c2b240538062014c089c5b506be0dcc5984053817e00c4292802500c2018c022811300a6280c5678a81003601bc35385631c02370c0f180931681014e0128045017e018c03080310a4a044c27a821313ea27ec35c805313f9084e0a7801b00de1a9c2b18d650e8a29dc4d98e0082272cc45048ad7150e006c280875500de2da43538213012502fe05f81130d662cc235bc47705820b1c23e858d0c8619aa359ca33140600c41b98e350d4e158c6fd8acf0d521acc00d807d004a002c163847d158214942858d7b0aba065c0ca81c501360e5c2a2876b16890dce1b98b2d069e0db421a8b0c822702fc012804502260d8435b80650e12006c03786a90d4e1acc6b2877100ca1d145104771804a0194018800b058e11f403e83d50e8a2a34292850b1af615740cb8195038a026c1cb854515361dae73d865b0b191d1627a87468e1313d41b0874513e91ade27a8361004a011401882cb058207e435b801b13de27ec3b883d50dda28443948525069a024c2178a188d6f0b0416581f9004a0d840228031090211dc237847d00de1a9c2b186b7145613ec51f8b89148a14240f58a488d6f0d84012804500de1a9c2b182c1059607e41ea8361006237ec55e85250ac22e245ca455f89be0cd2089c025008a282451c801b06be01bc353856302262a1c0328ad70a021daa089ca391412009405f80690212044c03341eb8a4a196c2af411380160d7c1ea8b610a16011408981c50329044e018852500fa006c15c846f00de1aa435386b31aca026c6df839716d221d42a240bf804a011401882cb0582053c6be8b6d0b6a01bc35486a71a363594405870903c607e40ff8065017e2ac45048a39150e384c0e3807d0d2a133444e810b069902fe012804516da01bc35386b71aca35f427a834d0226289c4fb8a7300fa02fc085868e8227009402284e109ea00c40a381130af226a44f781eb1486281a405cb3111fe34b455645b59afa0d7c598837306da2cb458685b515811dbe51383d515711c266be87cf040e1f3236ccad70ae22b722b3ce950f9d13ce67e8640886b0eb468e438d95a6079451b424585960b0403181ff0351041e01c810682ab153c4d2410783aa0652069c00b005e0092066c3b11b1d024e2848560806303340498b4d048a276c59a837d16ba13d40aa8b1901a62ad4276834f00621c5c6788d650ebe1d1c6d28a8b0c1204ec57d4031819a024c5a6824513b62cd41be8b5d02aa2c640698ab509da00b41a78151029a0cdc6e3840914c600c4083814104462bec3048d1e848b2cd402681551632034c55a802d019a0d3c23b847d048a2a2c21f8071019a01a40aa8385166a2c640698ab509da00b41a782b908de1aa43538cf11aca37bc19b8dcf0e8e2dd42048b7b09f2160430686d916e216c432d8cf2848b2cd402681551632034c55a84ed005a03341a7813114c604366e3876f0d79034e086800b0072034a086c2451c8603341a7810d16ba024c5a68b3506fa276c026824514c6055458c8411071a065c1218afb07a637cc5bd43d38c021a5a1c6c5f90c1a1a5c0034245821a2d740668093169a2cd41be89db069e055458c8b750ace37ba086c0cd02a2054c08689db03db01dc00b410d966a013427a81551632137c066834f03da023c0868e350d4e0a041ea85631aca1d8c5b88b8d0a2610a42fc876b15b6034c0328b81151621746df8006821b023c0668155009a13d458c8021069e024c4d78147147a01bc01286a90d4e018403185631aca2a2c56d8b8d0ae236cc21a84a3021a0e320f6c04d02aa2c6401080cd069e05340a9814f141a07b451e80ad19c20e5c031833501922b6c38b821383c628520f6c155163203341a78093135e051c0f5c04d004201bc35486a707a60f3c6788d651bae2e320aac093169a05544f88a0c82ab024c5a680cd06f2276c2798a63048a2ad40a981511a46006c59a804d06ee2d7427a834f135e051c0a6814f00e21aa435385631aca2e343a384a308562a2c0308065147a2b6c03e83cf1b0a067434a821303da07ac05e879702aa1c22279c245156a01040498b4d019a0de44ed801b166a01341bb8b5d069e05440a6807105021d8c3568b75083613ca122c093169a03341bc89db0036202c531803f01262d34066837913b6006c1bb8b5d09c22cd4122809916e909164058a6301262d34066837913b60ddc5ae84e1166a05440a6841b020e091457d86090eed202e0498b4d019a0de44ed837716ba138459a804d09ea0d3c4d781470d7a1ddc35386030c1217f46b28b7515f62dec5c687470852089c61c8ada819b03343eb880b147a016c50f480b816e28c456d82cb0582) (q (ReplayFast.packedGroup 6 0x159e02b8dbe812308f4048456580820652290c4951ce513c61bd878a87670c246558ca507650f2e7198d3319390ece256838d02ce16ec0848440873f0fa42604101820205821cec215020613c21c6c3090ca90e0e17086910efa32dc60f8dae858312945de425b89620c5c3354245895a32ac652816704c21952109c5ad084107ae25c831d0cde0a740908e2101c503a603e802301d1078e250862b09821c0c3a7854d1956340405b8168835f34cc32a41a989720c7433541a588ce11c40cec5ad1929064e090831504f106462d5864a831307ec0ff80831819051e2a1864e8227174c6f540e3863a383206ac3a70766120a069c02109be13d403887770d521a9c6788d65066e11345c640cd82da0c6c06440b3803e13843bb409181aa322201fc03f185902063a38ddf1b25014e0a8815302250146118818c808f16a43264031875a1512000c001008e273c02380010062274c04083c9136d00c60008047139e0004023805113ae00c40d2835d09ea033401d805280a300c404082cb058201440ff85250002011c0d283b1020e076c0398545137e272c4e781c5005a0d445e8840f01c5014604880511d2e000402389d70ee601440d7803080a300040238081136e00c44e181e500a2273c15386ed0e5202cc4eb835d07aa37a44ef8c3713cd02ce0008047006202044db89cf07aa23bc4ef4091808e00040d2803100160332040c001008e069401880810016033400080470102273c03089bd00c6270c28080450062274c1ab83c717a61d544ef872b13ce1bbc28482a703c607ac4f540818002011c0a381a4808f011c0698e8a808f01dc02380250582017c165805b03f21f3c040803111f61f5c0c480cf06de0e32040c04700621484012805b0582017c16581f90acd011e069803108ee11f406680b309fe0644745805f00b6017421f80810122062428180468123054c0a680ab038a363c1cb806f01210646069819100f501be276806e8323034c6c7803102a605340558541019a017c02d8d5f008d02fe09b8440816705340a981d5015502461c18b0c80df00b41ce40539396137c01883b1029a03340588019006e00e40e289b9137e014c5e886e11a36105438f875f13c6144c2fc89eb0c8600b42768e2b066e0e5c2048dd2808f011c240847708de11f45a88b39079228fa023c2cb058207ec0234053805a13b40c54001806206440008053158a06745844047829e03241e5825b07aa2cb2000c477000211bc240847d0062014c0c88047033a2c340488a03017e0094022806f0d52346c3758aaf0d561bfc353856303522ce427d8acf0a0e065c12285190446096414b85f9051e2bc2048c0cd0061011e0008b2d0122000401880530326084c0838aad0a0e06442928047161a0edc26d85650a89011e0598045008d084e0c98031020e0004567804b032606440188aad0166084c586419380022cb4000819100a600c40d480918ae62ce2000c19100a600c40268091003602fc0c98a0700021a9c6b28de9143214142b98a111bea286a0c9c0310322024400f80210326084c5544193820e00c205fc01f004205340a9819d03262aa41d880be812306440188091019a15f4048839f0c5a096c1e583d516a118b60a785b580c636221cfc2cb0582053c0fd80c904b60f2c1cf8ad28afb024401880530a4a140c2da85450a8e0ec40e281d50afa00c41db83b10a061494026856103c618b40fa898307070e0c588462d80620edc026806f13061a9c5658563054d15f602680690afa01bc35385630792158451381e303ea0a9c55045b580620644048814d02a602b42a180aa8acb140c2b240918062014c0c880910353140c29284db058e11f46b481a90b1a16842ce81971afa151a0d4c5030a4a37c2048c04d00de1aac37f86a70ac61aa4012819100a612041658477058211bc23e809103fe16d428380650c5a133427c8a11147e2a34709807d0ede1a540cb80d10352088c4a688988c5b013403786a71aca0d343168431151918b61ea843114410246026806f0d4e35942b1802500c60184316834d012213ec2188a76812300940318061012118b627c850115b916d655e8e95054d1486292850309b6145c2ae847705820b1c23e85cd0cd638bc2c6439d866a33b40c5419d86ee0e720c8c00b00a60b2c16081910a0e06742da8520821b1b7408645b5801633820cec0530322141c0058025006214942da8d7a8323067400580250062014c316800b159e2b740c88aa4833b002c012803b00a600c40cc804b158a18bc0c88e950d661a9c2b184fb033a140459c46b3803201c2317c00b004a18b6292850309b616d61b985658a4a0ae4237855d10ea1ada1cfc04b033201bc353856309f61ba44bd43738a8a029c2a3410d89da368a029c10d06ea04340298031069e13fc1b58b14822700e400b410d8226014c018814d02a62cc40868ab103aa00e4055410d809a0dcc58a839f006e297c276804d004204321cfc373162a02ce2768021029a054c03789830d5207146788e0301650dce018803b04270edc6c74147829e3622089c0530226051c00c80210af20e7c01841478af2084c047803106e6013403786a919e2051c1cf43738062033459642138062149400585b504260e5c2b28cf10abe15e41b945b5807200ec005808f090211dc237847d038a15946788d1b1a5a) (ReplayFast.packedGroup 6 0xa6419340d981b237b62c482209bd70844133c30104cd377e2d68e2493df0bbc4f74101891e0bbc05181008cb30c0c32c429b86160a6a6afc2e70616357a61bc211186d376617380469baf0b543204dd185b618f20a3c2f1028d3726178859d0c99371e17882ce9b8730cc23c8db4995b32b465b4db589160f046da83be986f0b6461b8c9e811302241ca40c7802a004c0634dbf8baa372a6dac33907e936ce2f48dca9b53029c0eb4da38b16100c1104ce5854a0c9a617c2f10a8630ba52fc30d05ca33922c6c2fd14bd1016202858c990b32342b88c849b1f087c1674d83802a003c0564a43995632945214d7d85a234ca32cc4a50cb135e62d48cca99fb32dc6d780e119f935c664f8cd91c81226662088989abf19f414dc29b064d011e2468046986f039c61b4d41843609f2699c2fd1a470a341914d1f8e1e329462b4d118b52187a545c5810bdd172e18b8a8a8b2f1244327864d0a7a172a11ac0e70b2e08d2685c5a90c912a863388aa09a07002c063412b862a04aa67ec58f196131061708c40810f07c404341eb8bae07aa67dc1a103f133b609e838899cb06dc649878d0da2290a670c5dd19af04a4221459f8b3e2532660c033028932b61188dae993f0b640738cb68f03039c3c04c9585ee0c8a649c2e10d221df46494a438612290a3b9c3010ee5324e3168cd70c8132461818c6498a714142fb4c458082065a119c6c70dea08ca620c6910efa32dc1178dae84cf044425382671926059a61dc30d064d30de67282348d9b0b84366862c985f0774616c1d90072065a60fc4730775306e01c803704992ce659c870e98330bf4632494d8ab22532606c50b0ab92f86128803d049d2f6e0af8b5697ab004400580ae97a712b4184816697a30bb42d7848d0ca12f3609e8b9892ff0c244bf4bbd867e041467f4b9996ea00cc1264b95837a027c7024b8d89b213542f94b8987f62e1619c8cfe970314342f94a5f94be195a5bdc4b50cdd2de6175896302062d5a2dac1ff0b6a07ea5bac195049919662e486588e0708542d0870296e318dc6fb4b6d87f6122c19c841c96cb06b403281f8937f18d44df4555806e00e412941ad83fe07e428581ac83870bb42d58554810f021c0e14b618b5619c429040ff89260bac07f4b5d8806120a54dc31515352d5e723824c96a30c5c72c480b842a202a5a6c5350c792d063c98658967332941c64b358e2636ba095c4b7025605c256ec50d0bdd1b363668adc965b119c20f4b2988f611b420f4ad78a062b5a362c6c506452c86169815c963b016c02f81f8963304947264b15858a08ec0ec4ab585d2063c55a4b118cea0c9a584c2e1196d2bfe20085cf0b4227ea57dc6170d05184e05a897b0c261a3251cc2e91471295e18484ad14ae397a578c47d08ee10fa572c35317512b8610a8278936301744d84ab9811e2ae251fc2e1147d2b763c3863c8cbb17cc32e8c3495b735a428c8ad78a0a19ba3b5c48f0ed52b4e28c8d690a0a19a2567c5050bdd2b2e2038482958b129c18482c10222295a560c239059d2af6070814495731a843164a3d85c228f255ac02f03ad2ac60d181fa955b07fc0fc850b1553017c0d64aa5827a093253bc31b14ed2a862eb81a895371774095827c92c7123c4b141a79cc6069c0328442833f12e418e819e951b0b546644a8b8bd219ba543c5ad150b03f41294a818ab634ba53bc55b0ab227d20f7c479087d064e189814f0242064c16781ef01c529ce18d855b03f61c8e286897a833f1c8c0cf897a94df16bc3844a6789522f32531c12f0289297e44c879494b7049c2214a57994e059a526c46908f20f02524c0fd042e28aa522c13701c60612122c2fd0489290e72f8d1112fd28fe3208cd90c5928f63be869105d20e0c3168641058a2f5251cc0f513dd28de31b81bb059d09163bd8787048a2262519c11f187528c602d807a93df02a44f74a2b823231d2513c1091b9528860a88217197128661708a19196d280e0618a02943f063c07c825294373114604825d18a503fe07f8e78943333646d74a15831e36420d5c065035528462d88250941b094c2b2842294130ba4162823903ad1c8e3918d0b00c6038a0cfc19f1a1601940b84a07858a0adc1274a038182005a4fec3ad070927ee10c858c8d7f175435f49f7842e005a4faccb90432136a3b7c48b06721dbc20e49ef8926058247fc10704a9179e2f388fe93d707ec4ed81fe8bc30c6c31985e70bc2277e65e82ce93b7018c0d649c38272038a4dfc219059d26e616781bb09b526a617489a8936f00ec1a449b38b0e136a4d8c05b01c526be0d48093016926a60ec8983846e0b3a4bdc4b9063a19ba4b1c10302c125362ad84da91ff178426d48fb8376385244ec2f70de12266351832290eb0bec0b4485d8ab23852405c315059d1dce0888771894e059a3b7c47907711dae1748103015205823aac5350c811d1607e84228e530854090827c8e130ce4211470389b61bac0d1827a8dd717442ed84da8dd318ac38140d386a6034a36ec37d1bcd020628080808db30b7474046b9809601c235bc35f17111ace2768d1e8d570da4617439d8b5a0e72275c3071799014627580508d530c5c730469587ba395232ac4ad17b5192e0158dc68c5f0b74742438d895a0e32160c3030581064617681908c5b0b840ae42a780b20a9a2bec36b1bdd))) (q (q (ReplayFast.packedGroup 6 0x84c4dd89c5004237cc5c9857d1c121c8457386af0d71271631a84750c6611ec59385050efe3bac566499f88f611b420e8475087a2ddc58d899f000d26ee31a86311c862ca42d8499b924e1544480420384261f5a03dc07b040609044cd83ed0c6e18d426d86310c66145434189ec9337084c16682c31c3e379c4f089c5078707ec0f38900840701ec4cd89dc80f718dc166863508ea0b0c23d803306fa387c518807b00ba393410184db0a0a0f0a4cdc47508da11ec4e684e5137627944cd85190a0a107421e89e9133f103c2fd842f133d266e4cd8ee713d1266e4f289cd042618dc31a847508da11ec2dd841d087a103c217899b13ab145426d49bb939a084c31a86311c8626ec59485b10bf218344f4842f05fd090631b86310a89084e120834f042638b4770497988fe11b41dd81070771084e109803d01fa065a267c97913a20dc45974213899e0d3c109851e92f30d7c1ab89d4842709041098c451dc1084e236847b0425133e26782410de727641af8b32899f09041eac37506ba27421a9cee513a20d4c4e642418066065c1618efd00b6017402f8637059a18d416483d5146a2b4454182411666136c0fc850503ca0a0c5a182630ffd090677e805d1506017c56882c30592090414286f287ab0d741ea4241869e11b423d8ed91dbe38b469e824087ab3bf4161805b08ea017402f82cd08f607e476a84cf0a0a140c1e1c44702860b0c164828307862a3c1ea8a22878725e45168a2f0786291a4bcca3b15922b9c56f843704c207a44bc4a3b87aa2c045c583c3886e0f0a267c2c3059a07e451d8ad903ca050c5448ad905860b242678af89dfb00cc1a7807a9df70dbc1ab8b329df3097c48943d187a2077277bc575169d3bd631a86330a1a09dc2fb4ef38c6a18cc28685ec806318dc31885790aea275401889dc9de3180c5914eef8aea2cda776c57316c53bae31a86330bda17bc21482591bfd16fe2df8b9a9dd318cc34181830d0937fe6ff8d809dcf18444f6497d83ce153c4be4ee586c20db45874ee38b922c1c573825d152d3b8677089cd06be2c3a770c35106d6274276fc35d15e517fe58585ff17353b762fe8609160d3b6e2b88b5286b33b6c1ac8365161d3b6e597835316253b661ae8369161d3b5e56a8059165d3b5631b863509b53b4e284855c9da315c459d4ecf96662c5c1aa89d89d9b137c26e8b229d9738b41f68e3c9c9b017c7264ec987d214d42794ec78a7214dc4274ec589be0d4c6d24ec389ee144a760c60d1b3d2d0636b8b409ca715443744a778c6629da715c4a11c55364e1728c928edb0bb42448e5282b71a443be815b1b5d1d9e1458c9489a30084272833688bb1a6421884d108ba166c3b6873a8dfb08b437dc25d051e1bec37e85630ecd1bf637e86fb0eda158c6c94ebf869e387275ec38f077d36062808d809d7714141be851a9b27166c2688d929d7303842114eb788f211ac20e4eb5895e30d274ac4710995271e74a89c6835f127c0d74eb189161072757c3eb107937762438ddd09953ab62428cb09bc7151431b8de29d57127c16a82fd09821d3c3a88757194a1df43518e4b19920c8c2dd858f050a1882754c215052a3892744c5ab1d113a9e3388d0b035214f40894dd98cfa3762751c31b0cd13a86105879a9c2b14541bf4d978a7a3852691c2d11a4506c631581b11b2e13aa734c2d9196d29be07e8a6e9b2b123c73440d3809a034a035c01f00d5299e3058d94945703bc515485d837e21721cec30714cd0146175839c805300a40284405843e101274fc2cb000214c415c81dc844f00a411341e38612078a383c2d50e0d0f0e08483c28d8b0b4c3624e9d849e338c1264e9b85be332274cc2dd02b92a1e1518a868d8b1b140ae419b81da066a74bc49f09421f2a29dccd90a75328e1c1862d058a328a6b3c2fb1acd202640487b49d2b004400580aa8d9f1b3c2604e9391aa112446949b7876e26da0e0c1c10a5d3a3e23c846b08413a3616e8cb69d130bb432841af835e1302743c49f1c9502be00a800f015d285617481d9142a0772742c4950ca13a0e17e86e89ce30b1410a89ea92c70bac4b14c23831e010a5e5c0ad031e2f2c60d45a78432169a405c14f10152c560ea8e70934f00ec1a345558aaa36720cdc403184504560cd811491bf072400148dd91be114422b88dc91bf237c22488e2934b0ba458a49a3934a114422b89a2934b269c22489a49d030bb473d86509cf312441dc4acb842e0b2410c8aca8eef124c1dc46a58c0a1dda0b2c4a10d4a0592611c217184539ce68481fc90131ffc3b988088b4f169c6c649b985d226e2730c4010bbe110272ec69102b9262e4c58773132d3966348862e9c9b00cc03d46cf8d9e059a518c0331461260e11f89829c9305ac0a24e478286094a06fc21701da037a722c123087d0186030806315c138fe3b9882293ef27dc1674e3b9d06215422c883e9c6b12f4205845108ae214a718c06100b60512717c4a105f638ae2608e278d9e05a2710c7dd08a21f82508c2510b022842709c2f7104d342e2468d0a84e7053c13981709c1b12346a4864c9c07334c3204125824a068413f4269859e09a40fc4e0181ee0582086c021021909ce16780d984e60362681c00d1a0537ee006800b018937e651b8092936726cc2414df784420b3a6fac38507e937c650180929bdf) (ReplayFast.packedGroup 6 0x15e41e38b628037008476a801b006215cc4ec850313c1006e2bb8ed50af215cc12f8b6316e6141408382571716006c35b425f9daa13bc10986330a062d7c56c81071416006c6db877884af0f1c5094159887e17c2013c2cd05760772010c021004e0f6c4bc857704822cda013c25f02b2009c0108213161e2ccc272832f1c16095c52c8b3f14521c5c198894f168d0cc627785030a0a2cec5a185230afe1d62197c02105860b24579832f06621414283851516862b4413d86011df10cc601080270c6e18cc2b6855d16750cbe10986370c6a136c196caf305860b2428285071686080c568425f84be056217fc6030c122c1212fc575004d095e31a86310d31045e09e8a58804f00845878b37020e2814013825716663b4412f89d105ae07140838a05004e095c59984df042618c43198241072e157c38d8cf10d6a1d7c7598a35022e2b445188ec307da17e43418b4684bf041c502802704ae2ccc10986370c6615c459d8241181a0e5c568852d0abd095e10986370c6a095c4e8825f15a20a9e28384da84bf18dc319804b0d721a9c2b184fb15d22cea12bc213059a0b0c319837d0dba387c59d81fb133505660108b2e806715dc5af402182b200cc010825682b300cc01089790c6e18c40ac85451635095e5898579162d05660108033162618dc31a856b163e039e28184da806700844bc82130c6e18d43188633006600ac07384e502b2095c1cc891b125e24c419a84db0e2e13bc28a85030a0a24b42b58533171616f43ac425782b2039c01980e1004225e41098257165218d431885b10b6e17e4306861904462d6457b841107a5095e07086370c6a11b4318847b084a2d541968415066214d449b415981ce1394019802b004225e410986370c6a18c4319815916960e644978931066a14cc26d87170ad613bc2b18b630eb235ec2848ad916d617146c241598aea039e01089790c6e18c40738545169d039e01980e10042084c31b86351652039c4dd841104ae2472073c03301c22ca4010821301ce143c1bf84111239039e01980e1165200844bc821301ce10b420a891d06fe090419740e781c20aec236808f07360584494887b082a039c17f8b671212056412f403388da11ec0198e43083a0a9a2c9c57916bd10b65bb8107142d0cc6497892909b6164c28a892c865b103c48e42a7854e00cc010897904822d3c7218b550c62103c49b853512510a9e019802112f218dc31882a707320cb42a2832f8c6e18d426d8503078e2dca196c39b0732390c1098e0b06622474196832f027a10b44ff8a17141626d4302804d1b763b12216ce43020e2bf45af8b770d4a2772198c02106fd0a9e0108979054e24a217fc3c7170d097e58286370c6a0b0c16484db0a0e141413d8ae31726097c48742a7804225e4109891b0c6e18d423a847b06fe136c28a8505125a10f4226892a806700844bc821314ba0a9c48d8b29006624a41c0840f1a7a29aa153c3990736299408389f28067294c01082130c6e18d423a847b006610f4536842f0c02247c49d82579c2a136a03ac6370c6a141426d403394ba18dc31983c71da629a2010c2130c6a18c417f84f50066390c4dd8b290bf216dc121802109be309c529807514da182c53840758c6e18d423a863308f616ec2178075087a24f45288d7b0a9e29a2010c0330c6a18c47218b290b6e090c17f84f5042618dc52a8aef004229fc02b84310e8e02043938acd09b6095c2868e0704c22c9a010c0331c86084c0108a55026e0e144e6804d0d7a1a9c6b282a680670bfc27a802104263b340198ef11646144c3ae8d650e8e29fc198841314aa04cc1c289cd054f373c1538b2686632c8c23d846d083a084c15d82c9123a0e140998a5502761c74577403388f611b420e82ff09ea008410980d300660cc448e8385028210b435686030eba309c6b287470276292a216c4f514d61d2438b8d650e8e04ec5494331881e10444f2814114d500ce17f80d309ea084c019840f08222c144f28a6b0c1204cc6ab8a930e321d72019c2ff1d9a11ec236841d0042084c15d82c9123a0e140198331026609440cb43318c6624e427a862708ea11ec21f8933085e10c4216842b14f62a4c4d58cd50ebe33c4198838b0e0a1e3466842ff8042084c23a846d08f62c5c17f841d16ce103c48e83850d2e1c84099843f151210c4499472195f22d9c15d82c914c21c76128822f12150bfe0108b170426390c4dd8b2914c2104448e82ff07091a667218243165216da17fc5f9162e29842088137151210c434c84cd05fd0f4e2178ce707a51aee09e8a608d2f103c274821308ea18c423d814114c2192c38e86bb1a2a04ec21f8a89086238a46f085951341155e207842f1a621a5a153c5630c6e18d4319892709b614342848acd163e155c153426d8c6a18cc286826d0bdd1abe492891d0b32241a2becaf90b7611d416182c908f62a24223827d09a310dc1308910866718c4319832509921a22101c27b1ac101d602c807480f704ec4f6402184061abc03d872108ea11ec2dd843d042610bc6e787250e4e33c468a8333004217ec2be8c2515de382c52a402180f61abc23a820308f616ec21e8721137610bc1998dcf0e4a33c41098b23160a0084705841114d50cce300893a804300842688333133e0e5c12047218c6e18d44ea46af840618dc31a89d500f6)) (q (ReplayFast.packedGroup 6 0xa0c131891081cf14142f6408180522dbc5a380750c66020421481cd01ce2bac77989270b7e248a073c02916de18dc31a813501ce2e3a0e6c615085e2e6a09ac54d03320b34161863303f625f2040c02916de2d1c03a891f01022e3c27c81350e561bbc0e68bef15d5073623a847b0dca10fa09acd81069a2bac02b86e5153d02060148b6f0c6e18d40734029968e11d4319847b06ba07345c78029173610f4217854f133900a65a3835d00ea18cc014826d15d602042f8825904de10546ff4081968e07345c7835d00362b1c03a847508f610a421f8d810276020400f89ec80530d7427a801b158e13842fc860f0a262e5c3af875d1a363594014874714e204d454f41cd8c6a18dc5a381cd1af62baa0e6c35d00362b1c2708059039a2e6c2738ddb1bd1073602c801b158e0d7427a84e10a123bac2fc8ec303c21d7412c8d65133d020600d8ac70c6e18c43928d1b1a5a07142b48547170501d603a8b6f039a09dc04089ed00362b1c0598b4680eb01d45cd808113da006c563801f0c6e18d426d8507168e091c5754277961617e41cc86c10c022e6a0e6cb470dda18dc31a81cd0dda006c563808113da18d423a82c30c660b2423d827704fa02cc2fc877e84ef006c563808113da1bb413b85ff01651bb612c801b158e02044f68aeb168e3614376828100d51b0631a8633159d02060408aeb08ea11ec5a382a70d822614684843c930b2d1c15386c11dea2e6c373c42f123d1b065a38b0b00362b1c15d8475059211ec54f843f086204f4538824d04562612153c6370c6a0d740e6c2a716dd02065858137153e2d1c36080810dce346c00d8ac706ae0d741a88b5b16de2cac0ed80cf143a07345c1499f8a1218d431985f708520d341ae8ebf16dd080e16182c90b76080a4bcc313036e08545f18a2102a63a7c60d801700c233ea4a7c31116f5250616282b7049924fe029802485570aac191439d873a329c6a5493985a61d9a499c31502420a5470749318d161d4a497c4b10ccd12fe16984be92130c2c484429385261cf2496c49f09d524ae1838e528e430c443904929861a337248ec0e1196d243e33a8d42921719f40c849098526383a0d8c3070361237e5218cee8cd30c44334435586aa31ba43fcc870ae231fa43dc01b1556103c55f48538036237a3a0c2cd0e811de618186e88eb3380c72f47459cba1d423a0c01b03b11cd61768e5086a70d4c76747298e6a18ba393c01b059a0aec0ec472185ce2c4236cc5390db11c7628c837e8e370b543aa46f185c61bc238cc3e91d5d0d861b08ba28e2f19c40a347139cb21d42386c31d1cd91bc615083268dbb006c5df46cf8b5619f429046bd862a1ca235bc3df1ca91ad607b89ee8d4b1c4c748428985fa0a2234cc2f302c11a5e24881c28c3316ac176825085130b4468f8d3284cf084414485c304cd181608485bb088517ee17182a106220c9a2e2c5ad0e8916f624484b10ce6132a2cdc4af087d15ae1868d6c8ac7182c05a455f86be0dd41b58c5a8a7712d4241452d86a20d745d2452386d22eaa27dc4a106021b3a1b6c36d15c913be1b18351175110b62168b0889cb14ec31744df8e1a251a209c7510d221df458484131b5d12fe17e8322886b12dc722442d99b2251a1e8c08f147d0e6e292852903fd0d6e26a8548866b013400f835a865f0fec5968c34848716bc754424185be14dc32042138c16190c6cf4155806a0d1a013c345083d00860168336803718d431b82131daa006c013802115ee05545a582411af63b6a120cad5165e1d042b88b590a122d4a0aac0270036008457b8ed5042614142838b2f16b21d0456a40218482006c0138021188a088c76a82130486382c5aa8a5d082605545a584dd1db6142c2848b2f1dae00c45ac41558036009c0108c4504862d547058a5d082611b423d84211c5a090476a86330a0614540aa8b528483006c01380211daa31141978af704862d5430185fb04810cbe300860904832d642828b4a804f00842b282cd05760f443188021065e18d421685f90b6231141218ed506ee0ce401382410735009e0108377085a17e401386310c661a0c19a442d885a00841d68240885b009c0108c45065e090c00d8565059a0aec2168e3d075e0772216c58f057618c431982c90b5a24fc4a18941093e13043a8877d07062a3443f817d123110562188a9e87a310d41e840278042311419785651d9616b40138241082a18c44a0892d0a6a13245c1441580421594622832f0486009c68e824106ee3b541cd84c906690e6e57e8af91dba14242b48b0087332c2c19ac60916dd0cbe0108565065e382c236847b084238f4013c3af075a009a197c0210aca0b3415d832f1c7a0ebc25f43318e8e29ea197c021188a0aec1648e2484bf0b843788946800f2cdc217800684af2cec2178b8a803715e400d40318afe37a46c5859a8037006c0108ed508ea11b423d803106f62ccc12b8d3d1c162d9c2108a6108263bb42848b6b087a10bc429425780360084018837b16663b5410986370c6a2be412f8ad91af63bb2018c0211daa31141098e2d04ae00c407e840904460aec16482510b5a147c57c8a6104be2b642868b6b0c020f4a12fc741078e2dac2848b6284af00847168d1d003611ec69e8e0b1865006e00d8ed50af200c659985030ae62cea00dced50c6e18d400d85071af6) (ReplayFast.packedGroup 6 0x1c671824d120e00cc02580550c6a18dc010800709b6338c23d84750a1a10f401486e715e608ac52c4029838e2c1a003c0070066012c01680550a1e18dc31a84db0a1a1884491402180aa012c0038033005201d4270802d00422bbc58784f51b4a1d7c3ae87631a3635941408d590e8e01ac52a8a7f02662732010c02d00422bcc27a84e101a6369461389c90eba294c0998d65066100b631a84750c6611ec2fc877f1db90086270863508ea18cc23d86090562033c08680d3167e045c01684e10c6a18c46788d1b0042063420482230b6d043627086350c6227444f286b31b4a088c3af8cf1004210242db40cf819e043208bc75f09ce2d0c305877e821b1a6c08b40cf8d360ac430484e10c6a18c43598da504461d7c6788021081204f42db8a6a80eb006c23f847508da11ec5558aaf09ea006c553860901a6309c4e0813d149d01560038ed9000e0dd41ae836f13a22cbc0678eee8097001c02a83d5000e143c019801b00aa0aec23686310c660b2423d8925124e04344918159049e01d431089070b7608c416d817b0d5e16442cc841d026a23b40c0822d00962a8c252849f1d86345c22d418180362a9c0e4857915fa2bdc1d68b7c8097006c313822d044a26b44e08aa309ee012c761857103c21d7c329830309a61e540d9870a82f701d400d89e5157e2b8c00f8ec30eca1ae20acc0330c66249c16482c300520434491860b04f62434181858f0c620564344891702f604d465a417b8c62249416a8633124e00a423f84c902f609140bc88a482f736bc5a6863d10f2246c298877682b318cc4938631124a001c01482bb0d0224840ac82410c7623b4298874082b3127c3bd8785194a1cc432b856f0981043600380330c66249c3188925005217e42fe82ff0b1e1a14341818102f621e44528daf19a60e3203dc6a300df0a1c64a405988ea18cc23d815880ab001c019802900b21f5c16182c9026e09e4037810d006a11b423d805480df143c23a86310c6611ec76e844100de18843418913128624ec2bc85c909922d62037c47b08ea110401a81350a1e006c31b82bb0c620b246718547049a0d1476f807b01020ebc037407b8c6623ac47c88f311d217240e3405980660b0c1648029000e04dc13c8059021a3b6403d410d88ea18cc23d860b02b101ee319892705860b2413c890d08ea11ec2208ee3123d016601982c3059204dc13c801b057611b4318847b049e107402c890d0d5e2c14571825d1525016676c800680ab385c1a34007821a001c0148033031618d431b8e1f0c2218c426d850700aa04d42a38135059a0b0c28381fb08f611d421e863300b2133c0ed808111f2239c479855104ad016628382cd058607ec480832d0aa601ea02ac2cd0586387c0fd86310c6a015402c801b0c663b844cd8b0115762e1c1588b1e831718c477480288283060c341405580360aec164824f0c2e147a003c10d006600a400d863505760b0c31882c9026e04f41268007005e266413c818b00aa08c402cc6170b65015623d84750882006c16482bb049a015402c8a7b15922c1c3ba8af280b30b0c164827903962a0c53c8a9700b205020e5c1cb15ce2d0c2808a2483970984219898080ab294c5288a4b14da01540a04007803600cc15d80290c6e0b3423f846d0c6218cc23d81d70a8e02040e5820309e2001a118c01b0461001e31886370a8e001a118c231154e2afc1178a4e800f18c431a801b05920aec126847b08da107c2db800710f608c44a48951065614d458d42319ad608b41188a52800f18dc31a84750c6211ec4b984db0a6a141421f800712dd080e236847b08ea11fc68382cd0576006c0eb82c90066093401486310c6602040e584f112d6252c442841f1ae225a20e5c3c1077e00d41a384c915f610820e3c01b158608ac536418b8c221b020a0c6011aa904360198029021a006c5598af902822c5c0e5818b038e241a0c5c18b0219050600d8af905760b241018e9d0281080e00d8ab3045a08ac5b38ce314c1072e1a88b32838f08ac35d418b80360aec1648aa4821b006c5598af905760b24086824f16ce08b448383530283006c559813511d207240e38140821b006c55989d915f22ccc379804d0396062c58b810d14c2080c5b581310af9080e31b8635039b143426d41cb95f20b341618ad904062dac3058eeb0a120f0c5b1418b80362acc57c86370c6a0aec31882c919c6093453084db0b6616dc115850d0bf210241e98b6a8283282c27f8b5e806700a4199803280eb006c27084dd157d01be77d8140806701d4019806e8283214c5a740338282062c0198b4a831705042bc8ef68103006c0c58081156d062e0e481c7141d050609a86370c62151a09ac01b059a0aec0eb84ff0e8101be03a801b00de2acc5a58b1709da04d40e2814113b20d9c19a8b328283006c0e28ab309da00b40c586e10e3e050453083630c9504d603a806f169604d4776863119bd01be09a85791db62c4c00d80030c6e18c466f8545038a0e5c1ac806e826b01d409a85750aee2d2a09ac593169d02060e589f880eb01d4014407b80360b3415d81d908f611d421e89e104ae01ec1af896480f7006c55d81c916e501d631886330c360c94342402980522dbc5a3807508ea11ec04082470c2a073421e813506be01ea123c0290a3e2dba09aca9f17360b0c16482a715d6))))) (q (q (q (ReplayFast.packedGroup 6 0x5c650181708207258c08182eb16f2073c126439987ba213a1b9cbd10b5e23fa1b6c48b143236bc0708785157211921b3c4c1093e1284472845711c106ce18882e7092206ca1b2c5150fad0d6633b892e86a70f7c60c854f0f110cd628286110a2d0cce0208d3a866317544bd432d8632091a01ec565007a108a195c67d05ce165a17fc4910ca10b366478e630ccd0b263218dd284fb174410e827c85870bcc742416f86d605ba15dc4b50baa19c418d866a8277110c09d8384852312d414842b18da232ac3be874f1bae15dc26042a984161f32136c29704d9045e00d8116854f0d7c296429386ca0db2148c1291b6508b6242822c83c312340f0428385ca30ea140c30b0525090e176824280d719dc0354029875600a213dc54111f509e632e85ee84d30c4c134427785b232b2137c2eb17b509b61898702832718cc0c94263858e2b2a130c01b130509761518dde84b712d469781bf031909660c6866a84af12d4127c2e7062206ce33a81b3121d011e33880468497246410588f484930c4433c8e6c83cf2a1c2b285c4826719cc09941e583ce2f740f28c48848f18c46e3424586360b3a11ec13f083d08ee16a889d199108e616a828d0d4a18fa118cb35064508b625784ca8457125434c422585be3b220f4c2df0a6e0fac27941e783d2079c5eb4211895e12141fd8cb10c1e1102101c2110f0107b61f684ca83c316a465841d5896a36fa0afc68b19e505062f3841880a717940ac4045850e30da01bc3df07b100c62d78c2a805b3b1c752402180623a7c010830d144206dc17182c718360624193802d04a209244bc8a6700a6050401b86790fba1f4c2e187e0806f299c2a6814d08ee0b1c23e814f05c600dc02288ab122a24f43b985c30da2250c1c1867d1289050623b847d08790116533847708fa053c02288a10b9210f44544053800215d45b440458a9a11dc23e8a570212111c3ee89030fa500de440886510ee295c5628109088e21f2018c021061a28840db8cb917c600dc0478045006232844d280390312153453b80530152332c1f2817702821ebc0a0877903c621aa0a0c141093e1ba426082a90e8905060a08e97098105063a88d9310c5014e0db802117c600dc1868031194200e40be805280630c341718327005a00dc0db89bf0042018c0a0803102ee36220a0c08303aa094c32181b70a4a0dcc71889f680c707fc36f81f880a7364405681ac808b060c3ef403785c606dc0eb80370042354c022818f061a2f0449485250a0627d2022c30d004232e417181b703ae08ec1938d5300c6188402281370886014a031c30d0e2a24a42868e7080a70c3417181b703ae063c010803717c606b40c18a21140602dc02987df00c61144415811101e30f940b24063894220a464e83011c4d014e3e387c308a21f12022c021061a0b8c0db81d7031e28845f18037035a280c65c823b1aa626fc016832700a61b7c4ed84d50a1a018c02283870c4202dc0c780f1068a15140ed867f028a04244218719189e059446d4063929e298a029c021061a0b8c0db81d7197208ec6a98327125229dc38a804501e20e1c17181b703ae063c1a281db0fad011626483f313fa0fd201bc30d05c606dc4df8031030200b471840319a02018c494402d836e0084171830d005a282474f82ce805b00841868a21036e0b8c1938223064200dc0c48141194208e41258979059e00040298045163a057c0f08e1f069e35a42fc8611026200c41d7802d0aee2bd2016c1ed13c6273c4de802d13cd07b61488bc90e0100c623e8477087a07b40188b9116062cf42688a9080630004271803102de2c32018c031081e2c945768a7d005b13f42bf8261005900c622e8031152907b64f189cf1396279c274855683c30c340db814119420b8c0108239059e014c58e832703c213244f88df483c306dc0a08ca105c60c340108239059e014c237815f09020ee458e8037070e03f41a3415f861a06dc0a08ca105c6008411c82cf02a6057c5e541db8abe13bc0e9c52d1741050618680210a62000465c823d036e0b8c4df803714420624193852502be27d453b8d7b0a12140c2b58d9101e3150c310814080430c341718327059218c431a82cd0c6e006c003824f049a00843a081d701e216c44db86170a8a0ec467640f185c60b2400d824d061a0b3401081d71836093c19380070c6e18d431886330b5a106c07881890d061324040c4db0a060dfa010c2e30592006c1268637059a18d41868081004207fc6bd81f881030b24171801b049e163c12686370c62151c040817d01c218c447b8a1910e5074650181fe815b004400580ac839b23f40b341cb842a0a5412841bf837e365a0e4c49501d605820e3c5d30ab63a8a0d9c0750cd506362f285df09b5062e36584be830306dc0fc86df199d05ee348877d19f9056625a8666826b1a443be8b09197e3322099c4b1091219ac03a866c822f07440e982ce821b01e40f640e988ce307a069c2f11b9233cc067c53f09b501d62848d4719e501ae2eb825a80ab2c24074862c809712bc65d40338b02182c2f9402d8ace10dc6e640298a4e02141ca401f8092034408a801e804300dc6d0401f803e0ed2003c055009618dc31a8007039a11ec23f801b08ea11b45578021087a247a010c01b085210bc2188ac31dea29d2003c0330042015400d82bb0592) (q (ReplayFast.packedGroup 6 0x1a443518c9f00de17743e044bf8d8212f424e84c10ea21d5c351818500de1a4464f85dd07f639fc41681d5188212fc41745dd8bba209a377c7b7093a13043a78ca50dde1b2c60c88208ddf205c40f84b708aa206c0ea81231b96208475f8eaa8d831e7c3cb849d09821d5c351806f0f4217762ee86c102551bb61fd848d0b5207846658b7e8dcf3624372c0a700a51b8623c8e78865b06dc19646cb8ce21c32360c16b08851ace41b8459106116666ba859884eb09d442c4667867a0e122ccc59910a919966b8885e8cbb20d4329c81b10aa1b443e0446b8f4a20fc64f881685df20d43d488551272209a161c4bd006e061213ac7af104235c4431425985aa0b4c3d6423b90b224ac40341f3900624ac42441c9808a20ba080c2b30ded03de0a88b5c813b1e5c3db87c11ae21f22029c2750142005a01bc2ef006e12d402983fb091e040407b8161013a0566328843e81d708243da4053806e014c2f48cd68147352c400405380a600dc05181f30391028e25e803700a628e41f9865d0d1a1b0405180eb0ca6002c03b8349070103ae25a8469087d028e0cd80f502e60bbc0938653014611ac09c813701d605643328ad3070d056625a866b057e0c6c35940538cba00dc0298159031a072612c849502e612d41778a5b088239dc200840301461b2c16181c880a7197401b8173097a1a3411d80530942199a122c633036e0912368c2fb1a451b2e17780a31b0e03cc0b046c18cba38ea11dc7bb04761f22359c0c90d66023461186508c7718ec3e846b39c7a075a32ec03705de1acc3608127023a1972360c649006d1ace2ea84b508d210f2295c3e9106511b60dd81dc85870334064866f0ab6033c6674259824e0474051846c83e712543298127096a0bbc2ef85e500ea033c74081bb03de14ba0acc53f1c6e0b0a044c52b011103ae25a81590d6619b2054c0930cd9014e0b984b505de053405489ef147203cc0758053063639942ac825880a7353425a80c904ea07cc15f80530cca296a029c15900a6177c2f181dc83e719ac33681f31bf11ace15e8a10806f1f9428b8036873b0e7422b86b2873b0e7440346bb90561ae622b88268d670e744064037806e09c61e587ba806f09c4419849f073e1d3c65287331922208c09580b70a9e00da357c7bd08aa1f0227ec825104e204c27e8e4084771f043dc823b0f6d1a96037882c8d3704340a246678d36217c42684fd0ccd1a6e22b883510ae08e440d468190c2115c42c465385de03d40cd86528ccf207472088548b33217c2cc881c8b9f20d422b88368777194422143618f82115c3e3431f87ea0eea138c0a906c227bc0b980f301d609d4098813d0886019c286827119c2173c2f1831f05de333a18fc50d0b9e28e44f781f305de053418f869a8bc7150426d41a799c2069a138c9ef0262110c1b0813d015203cc075827500ce143434085e304e109d6333801684e30bbc0a6806704e209d434dca3709b51a064f780f3147202a417786810d3306dc623468182e628e44f78131088601640f9836101d604f407982ef029a0c7c1678d87034e019a1b0c9ef147205cc07980c9032e06dc05482ef03ad006e00d8ac0852739d4149836118b105c618c81708cff0dfc30884428ccf361c7024605995632945e98605071901be168806e8ca3049c328465d8262194e0b080a3813a028a0e4c08d0391091e10d824684770a1c2cc823a833b0fec245819c8ca3047400b464b87d22132324c5d5088518ee14387d28c6f0c2c6f74091892a0242313cd0b1a2214f4375460f87da0ce41c040a38146005a290c49501ea16ac1518e89162a08aa057c08f199d024630b831b05e605343188b610ce2183c2908e570b3a0d6c4a689df1b4e024411080af0455183e17986710a42165c2ce860e8c2f19c40698dc90c1f25342e98ea28c0319c406945ff8b9a25322fecb39127101ee3ab82d100f516263ad8589170117c616c815c8bdf19e467245ed815a36222e8c5311499170e19f84228b7f023c0708dc28b271a44651459187da1dba254c4a90b1915fe31a8d268a4f149c1a3457d867a108a0e7c1cf04a915e62cc8dd08adf121c1f683b08ad3023c6da4273946e09cc06382208acf0f6c1b6455785b63b221e9c3d319910e0e10a83828aa3334c74d45378956154c05e8d4b1a1e00da296c31119c9149e00784068543051c5f88cca80430a84010451787ca144e2a78e8289ef1a443be84f68a030c141f284ff817a38aa27ec737073d13e629b82df07ca13ca27bc2e1161205743aa80d1004636f2278c2d517721b2c3b344ef8cfa3392274c713073d139e14f802089c71b443c6838d17a616ec084890889bf16ac17681ca89a70b9c70644d1891a352432444cf8bb2173c26d44a5891a193432482b50a7a179c0a084819b1a253223fc40113f5075609181d4810b021400b41c985e608ac0e480f3002d11d609380a508db04c411540a5813e029400b40758cb601d2232c68d0351117616a876688370c746a8424f891a093a20cc38f09b510566828017067e107a207c5af19950f66219838c87ab19ec0a34133863604ca1e8c215052a1aa21b6c33906da163c3b78eb70a620f446a743d38b1e1904298876e83db121c0f643c38bd2110a1e0c78d1c650ed629a84de876312c433b84ca875f12dc61a43ad85c635fa1d5c12b1c21) (ReplayFast.packedGroup 6 0x37b42208109191204c461980f10139024e00c801b05ca024c0d382448127006400d84e70cea05f40bb849d04920f9426087510efa05d404984b503e602dc69481651bda289a0f9c0190036139c33a817d02ee127412483e509821d443be8175012612d4680865b0736372a049c3e50032006c18681b705ca12f424b8093060238ac05b8d0103e634e4127843f0001093e0ad83ee83cb0c340db82e519d61c9c6c18df6834f000421f8e9e82eb1f1c3db863f0f91024e27e882c803700640bb801b0a760f942ba80bd0bb9006e00c82e5096a0c4404980190492006c25a824f064a05d200dc01902ee164c0d382cd0035069e2c9801902ee069c29d80cb019207920d3c59300320b9418884b5012719b43358509012606ec19385c705ca0a7c616839c8037069c00d4593803205f40bb86350036006433e85928c6b006412485eb8fc2115c3ed45dd8aea177418483051021164e3e787e30bd61f92166c4b51a9a0b320bac2e50f9e1f843f18c9d0a021d443d8877d02ea18fc3cc87d1187e164a2f5c7db0f32031c49645dd9c5615d63da892b0f9515b62f8881e8a8b1edc64f87968a771ed41aac3cb10210166141813905ca18dc273830d036e110c02c8d290a7509ae141830d036e0b94680856b0a1609ac1aa84e70c6e06b422180130a7737b457882ce8a5f37ec2f684e7058508061e885188127032c049820083b3139c0db84270ad6340418682e503b20a640d086a9043a086c372818083b30c34680856b0a1606dc0ec85e3080206b4093844683b3139c0db82e503b233aa223c4b50cb6111a1d0c1a3074111ee322853f176911b60fa827e887f14c45004427985e1a0a1f7c6330a750f462828442873b171c1ce43c3896a172a1d7cd69070d0e862f5827e873b11b42b0405d80ba30d21cdc3fb01b210f21aac6350bc61c9a187c5d90a350be601a8348858706dc1728c4680430c3401081b704920b94680803919b6018c0c081d983b2029c0cb40398ad63404285830d036e19f412482e503e602b466d80631402076401c86dc84c3031c32b420d88fa056a0f9c30d19d60e6c2a241dd90fe15b42ba8c80827704ec311419f899e188a0c5c57f0bc504b60d0812d084d03160db80c51b120034623415b88f6368c16740a3899e37b451b403785b60b6444b4019803200dc25e83a08033028c00c85ce822b2ec41aa8c60814704540ad80a2818f0b840634115897a00dc08a83af019609ec0c284cf0475045600c8115100220ec419816d87d224aa0adc037097a0b0c0c2412b896e048c0b84115806e12f41d741018192014a063c15b0f1900c6246803080db0ba4661406781fa2e22030c2f705f21ffa00dc361073a1a0200cc037097a061400d80a3036e0ba4091819b096e05c40c78da90031006e00c801b018e12f401b80a30742061409184b7041a032c13d84cf1c7610fc200806d0bd6178c14a85eb019609ec0cd806702da018408a406d8b7601b2033c1230256040456e807700cd01b603686bb05161f8208ac19b05d204040b68d031b0e26fc26d41019aa2014c0538100818f12f401b823b0309006e25e8037014600640c283a1075e0c74319812303360834174823b0bbe17942f18e3b022a031c0dd89a903ba0764050801b0d350456346865b04f6078200cc4bd006e061409184b7186a0062036c68f0d02062c74340498a0a0e1a00cc1f3097a0fcc0cf83e5097a00dc0c280a30246066c25b817101f200640b1842904c22fa46048e3b01a20d3c03c8bb1009204540364261814600dc25e818506320ba410681b7137e1a343458123086a110c23484790cb61794067852f1d01067e0f98037097a028c187819f0a2e1a020cfc3e5097a00dc0c28123041a028c174841b063a0f4405a819f018e340c35d81bb0a4a364450d826103bd0c3e0c2820d1b361a34345830f083608ec2ef85e5019e285416289b88477048c22141f3897a00dc05182a3030a048c0cd84b703e606dc18c81711aa203e455a8e4883e712f41f984bd006e0ebc1f280cb03e608ec64685170aa6204211dc4bd006e028c1d782a3030a048c34485ab143e0d2433f41f3847611540f943af87de06120aec65b02b90e863608184818f106c0d480b5018e340c6f842c3863206dc0cd82a30246354450180f9156a05120f0c4911d01057613d818c814700dc1d782c3102a1e8c16c82ef106a32743a7875119561a44396877d1cd20574070808f171220cc1c583dd03c220dc662883905e2123473e8329074214c436087bb199e028a0f0c833102a038441a849d05b20784764883885df366464f42c3806e12f40c286c1006e0b0c2ee868f05de32743a887570d221a8c64f865c85df00dc16185dd0d1e048c64e87510eae1a443518c9f05de21546be83c310b11a3e3d584570f51177601b84bd030a0b0c01b868f193a1d443ab86910d46327c03785dc8d1f1ea434785170f5d1a3e36587ad1c821cdc64e42c38586206c34786ed88ae2072347c51707de2082324c94d04b50fbe0918648875f00dc25e83af106220543d183e1093a13043a886b30d22327c41a8e6901c21df416c86ed107209dc664817b0b1e122c21183ef1a3a000a25fc68f0d610ebe1f28037097a30f425f83af0f7a11643e343af897e048c1d78e3a8d830fec21a44bf806e1b0437784bf0dda127426087510eae))) (q (q (ReplayFast.packedGroup 6 0x16240fd403d820a00f412a43078efa1a4418384fc83f70b1410c894d03f516363e982c10fc9138e18c814f16e239ec12844279ce625ea183c62d1d321fe214bc94d12f50a3e0fa872313b506ce49b817511e1007e5f48c09003e2ec203ec3fb177900863ee829700fa00840d94261872e00b4348877d09fa18bc4a387f883670a5c29c8019040e1eca03ec28f00f9067622b87aa80fb01f414b853903661efc0be819d0a7609243e48553093a1f043e58797060e09820d9c1b3093e00641b080310b1a1f220d9c7bf0f9605f425a81b30f9200641f2849d09c613043a883fb09161df409a842689c7081c271458d89f21eca2bfc0190f4620e427287ec8aeb1fcc22b87f689c722e422b88b482cb0bac2d582ff0a7a133c0b28442884f219c1208870844b20cc112883886031dec3c28cab0d42059c2138b0880fb01f4147c501052d0256180899080fb0a5c10485391145013e10482071161002616982fb09420e7c1f4874f0ea21d5c7178cab0d221a8c64c877316420c8c027810b051e01f404a8008852f1ff40d2c5750a7206942cb87b510220a5c2bf82e3025a16342ca830b8616138a2cacac50ffd163609682e3089205f42c6888d042a097214bc57f052e16522bfc57f0b3a16dc250880f0fce14ec27488048b6f05f41e5888e8b3b230445688c30d9e14ec24f886909d222fa2cbc1a50a4215d22cac80f1bb2201a290c6790bf506962ba85210c0e069414b82e90c72006425e86890946201a0d2c5750a4214e4303889f034a200214bc449025906960968449100e069414b87ff0942164e1588772897f12fc759458d911e2b14445458b86ca1882290c5391a56181c2ba8521101d15d6406857508a204b22bac5750aff05d43f34055809e015465b4575901e2034228857500621f722bac457100d021625a863307f6019c0cd814d091e258c6ca801917aa120c19e80848adb0fa42b5c11109f514ee248823088571a7c21542218b160882139c633029e26bc0dd82728a7305dc25687d48a5f112441a44ff8c5a251c04785d0852f0a5c2eb81aa89fb1eb4120879a885710ac1eb415f8922150c0af41b983723812268c2050fed12b610487ce894b0824407431585d20a8c0a78315042a1af451b86ea89470a8c2d6825d1d52189430f821918a510562458414892f046c6a044198832349223fc00f001604ba23ac0b512f618443464425975e0d745d442c7908216da10dc21b01de31d2140c5191c1214141404141858e129429e85a3129a05020afc2ed1d12057a163c85d09a2156c0a0425b853a189a0f0c1e10a7a19240c685a508fd078642e81e10ab6096a03ac4910c6215642ad8075129a38346a483fd1b1a198417f8425058e03520e3c31b0ce2071c2cb82b508da25340df84da88db19c42ce8d3680131bfc0044447895a0b4c2a7858c87bb19c41ee418985e206dc667831b0c6628840c4855b0ab229dc2378e80846b0b6411a444187be34620d5c3170e7a383c0d5866e887f03b407c8016884f042455e43ef8ce206442d582a30a7e044c30f43dd8636185c2338e650bfe19aa1d6cb510bae369c14e84670c02140c31143a1831a11fa1cec54f0eb10b360c780168557128c735421d895a052c315821d07650a2e242842084cb0b343b94199895a0bec2e0828b0caa392c05b878f0f2a07f437c86a303320aac132413585c204d2161cd010b6a37ec16140978a72025c31786c90d6d0e6e2f3866e848f17042fe41d3836e0c4c12340d18abe074a02ac0d100a90e0e2ca828d01590dce33b8e6e864b17541ac430f837a005a185c29707050c064ac862f11290b3636b87930cb10a6e3b9895280430f7401042918cf20a6a0f9c1bd03e509f616282b704a109ae16088cc848b153c52b42318cfa1cd210ec3f70e8507ce1898d7e83cb153455841d987d2078a0d5c50b035507463d780970ff5073624e839e8383153c461418185da0dca0bdc30f0a3d03ee07d85c282eb127427c4165823a11d2081c2c50205056e18583ac806f0b4401b412d80321f72078c60d19ed0316170817a815b0b4c11840818a4a0202051c2fb0399024e18c81d080b30ba44bc403985da39ec3264021860a13fa00dc3930381006600c82e500360c34010832702ee139c0be8637054a00e402c826a80730c340db852f035a002c05682c28043006400d81b7097a139c0498299025200e401081d9084e027625a85cb0bd211b2010c29902520e840be8177061a04b413e85e300423624675403980360064049829902520e84273830d036e0b9425e809d034e15fc01c8683019e30b4675403982fa0a64273817705ca04b40628038813b006400d809302fa0a642738177061a0b9412484b50cea0a442e586a9093a0f9410e84c10a5e06043a8808f0d221a3c316856c8127006c00c84bd012603c404e84e7036e109a04ec17d09ce05dc33e815b016e37ec04e83fb0146054c23b8158814705dc0ad8d291bf6139c18681b705ca028c0b285b50585059666d82210bea10f204ec275195202720adc17d004103c604980190036139c0bb81b705ca05f40788dfb0bda311a078c30d05ca34042b58cdb0dbe060450081e48127006433a8249003605dc18681b7097a024c0ec8dfb01e2054c23e8e9f0ca2111c2da40f1803205dc69480b702fa12d400d84e7061a06dc172815b048a) (ReplayFast.packedGroup 6 0x3c407a812b020605f441c88370d66050c2288a0d0fba163c0428092820703c401d817d0b9d03c600180f101fa058c08187dd022212840c0885f0f5a11644238b89109e0e64394418181e203f401d81030fba060414f8a0d0b1e000c0b1811109423a6c3c2873103270f9426041818d6615fc5c4883282231f243cb87c709ca11643df80670f79040e0b180f10076000c227845110be1f1c3d58837108a1394081884d10560db408883db09f5058e07880fd00761fe43f6879b0fee0b8414f845108b228343ee87ef0b1e019c66487f10f0a1cc40e6412f889211444b84103853e0b8c0818038825703d41758215052a2e62082c0ed1731040e10a8bcc807700e4001803b0bd6258c0a1826f0206085415e803d955a2c746c4403b8642000c6954039807a00e401885ea807300e414f84bd0006061401e813f052a1f7401d812f097a24c201dc7dd045612f42d3831b17a216bc0c08423058a086401d83b71b3a018a049c82310761fb42a88bb680cb0444051403d80720a7c001829502560a7c09c8e21096a30d41254039812618c425e8003007a00e403280fd01da0d841f283670e9e32943f2838d0fc2170435c4065812600e40a28003020a0194018810906c20f941b384fb0e9e24546558bd280cb12f40018064820b12f401e82151ae62d5c2b2822b030a0a040684093897a000c01e8039020a0c34049412f934623742288ac51055041601c8105000604ae74b87d30faa1f843f284f10fc5019601e847f16ea0af410b8064820b12f4001803d020a0c4c25e80390125041625e8003030a03d40a281291c4103b610a8b19008610fa01cc003097a00e4390831b030a03d4115826f058a086407640f18366115c3f0406588fe04bc5ba8e3100ca386201cc03901e212f4001803d0fc2115c0d984510fba0c6c2af832681e300e400184bd030a03d40a2810907ca1f4c27d87b0807312f4001803d0c66085458c8043087e072c5ab80f10b4a08ac4a68185121e00e423b85e081e312f40018215163200f43198043087e2dd40788281042a2c643198043087e35cc2b280d1870a03443eb40f1897a1a340c280ff061d03b64a685b4807319d418686690cd6156c2ac84670071024e34183268087054c0f9403d85d62902001c09300060a8c00f803d0182030c21f825305ae000c1518093034600f600f81eb05460c64071811f026209f40d6401f8b420a5a001c1730126000c4d8814302ee12f452280c1003e10fc17680ed05da0c6414781fb1731007e25e81770126119400189b10286030421f801f024604ac01a858d065e33da00fc1770126000c4d880c1087e12f42328143003e0b5c12989410b0203c200fc1770126000c25e8143042a064a001c173012607d418f89c3012607d418f84bd007a048c0f080b107e60f94221812b0062078409180c3018210fc0ca863302c6177c2f282370086000c1a085e508520d3c27e801e807b024c0ca81f5051e0bb43198319029e00f44bd81f103f60b3a01ec09303ea0bb431981051c6a29242d7803d14050eae224845112690c7e0ca81a301c6046408f80e305da0c6412a85a5129a109a0fac09303ea270c0fa84bd02ee024c232819506320304061843f063e292450186c109720eac56b851d1b6215f21d5c7dd0cce170a18fc177049706cc22b824a847f11243ee42378632053c11f823713bd07d604981a301c604c40bb84bd08ca065418c8d0916ca09f42c0894d03f9068e06080c3087e39220cac21502420a5458c80e31c92030421f41938242320c0fa868d016903c653985f281db08540c9409382e6138c049821502ee03b407881e7052a2a6c3ee8449036503c614a813d097a1a1c0ca813d042a0a540908c83034624cc25e858111960eac095859d03ea00d419780f107ea0f9464240ed8126085414a81211632138c0a280ed01f210fc0b88a03037a11cc046808f0b6e3272049c09309c60c3c0bb84e308690c3e2a584bd07ca0fcc11dc02d1915024e11d831f0546024c15bc13d032b0b5c129409389c608ec0bb831f096e0a8c25e82b7032a281c12980ed0d120c3c04942b784760c7c15180f9056e0c640a28e4916c90c7e11d85ad097a0c7c3ee84490fb510d625e8688863f0a8c091812b01f216740a28435138e00d42348479063d04ae0cd812a8b6f0c1c3a8423b847616dc2e88e348b6f16dc2f545d1949203f43a68c33084611c42b2817102722a122c6c0f9028a16745188252847716341ed823b149203f42db85cb06722e142388381026e01e40b8458d847616dc2c645cb8fba170e228844f108916de524807d025508ee71a84e319ee08ea2cec0790289138e31882ed0b3a085409082951632202c64181bd034610fc271459d8b3a16ac25b83e50b1b1f7424d858d098112de15184b70246066c0b880f91982094a2c6c74f194a16322d3c4510815144e3ea85130fc916760bb84bd0d161d4c2ba820b0fa9165e2a7877886170b8c185455f8b2e13f42d3855e89fb0c6c32d85df09f9165e2ad85e5129d157664b855c8abf25344a7452382ea20b2153c2ed008d0346068855f054e148a0c8c67103210a5e14b894d01691656604843118dd16262348dfc89fb32f44f5426d96e209b215bc2c5056e2f82187cbed0c3d0a5e2d0860b052d09560d68255058a2f8212ac30f0359041618c814f058a)) (q (ReplayFast.packedGroup 6 0xb3c23c81bd1a0a28cc19f84231d82151c6da83b9005e37d208ac137070103fe08a8335052501d607f8607010e25ec0718009018603046828074820b24e43cc40ff810e25ec004813100ea181a07ac48b09060e4420a40758ab6156403a8d49056a120204ec4510f55021e0bb83e50a2501ce0e8885080a31ebc3cf87a305121eaa01ecc07086231b2004c173001203fc039800980a2000c11f81770836002422b8087106d002629c8009047e014420d800301ea0b4c091803d193e1b1c34886f50e2201bc04e8323055e08d43f0409d850a0a3404e882a81eb05dc15d82f501e9021e0bb831d0d96175419882f51b56021c0f5820c81eb0c740f586bf0baa021c1068daa80a303d402880ff82ee20d207ac05100e7082c3f9405180120144177817700062052028c0090fca127c01e8c9f009f1a443a88192807b000c10587e8801305dc75087a28007000c01e80090a72013a01ec2e3020a00e417182230006069401e8009020a008424d853900e601440be825d0f921e5c10782df0f9605240d840518446000c0108449001214e43e0404f809e069201ec00901fd00e618885ee8013014407a8223007a00240828003004210a401c822300420694102852e80a303d411180030042112401e8009020a10a43f9803980a200e207ac17d0079021642c8ac5104d00f600181610446000c0d28105004210a401e808501ea0b8c1484085807a088c00181a5020a0084214808501eb08240f381a2810b08540048223020a000c010842905c6097422481cd12e60c2c443403d82b600241118003034a04140108429007a113c07a80fd0b5a0824042870912b103d6224849b0852068c4b9859312ad00f629081048013041411180030042069400480f502fa2d8426f81e7089200f4097400982c6002201ec205007a2622004c00300e606940048209110500261118003004201cc21481a50012090c10481a28013088c0018021089e04140048697025e29bc4aa8ac512cd002611180030042112403981050bf210a4042815b054e00244b4415b820a088c001802103ce04be21481f3039901ce11181050546000c0108429046211bc233853b0cfa242c2d586310c3e01cc487835b0a921364294815b0bed041608282230006008429c80a4820b088c001802108a204140d284d1106d0416082812f0446000c01081a502fa114404f87ab060a102424d82dd10be01543a5410582ca088c0018021034a0414102816988a220da082c223000604120b2c29f025e16bc07e8a0c825f04bc0b1c00302c3081c0d2412f8446000c0978020820b027c01040ff800614e43d940a588a21f1a02ac77b0f0a32ac3508167195601540b4403989420f9426087dd0e9e32ac3b9803904161faa01cc7dd0ee6148c0ca40038006079c01c409f88a21fda01dc77d00761d2c416403b8482224a014c53100020352001c03b0052000c10587b2807700a401d800302fa1eea01ecac508922652014c029041600ec01c8029014a00f43ee81630416027c3fd40a581ea0bac0a68215062609b40e5409f958a1faa01ec029041600e401e84a10ff618143a78192810b254c4ad856d12bd018e29787dc805300ec01487dd02fa14ba014c0630072066c25e8003007600a415180f505d6021408280ff09262dd40b082bd058a027c0528651163a0512082c4a1044902160be803a80c7021401d4029854603d424a8b61045616ac30c8e8904fa0af410c8029020a05942aa8062820b12ec131408582fa1fb201dc1050006021401d8181117900ee0018085020a22d401d81e10546070c457844908aa22dc0d688b307d2165a082c03b03c2041404281c7010a06441e581cc83e711245628956839b25d4224897683472574224895e832300ec0f084a1010a07340c881a307960a8c4ba8455035a0e7c4b641a385f6070c2d582a309421d3c3a88cab0d2205a40d1816683c302142ba41c7879622220d1cc9b016e0424070861904fa0af40ff81f90a162aa40a2419187962582042c0030322068c0f080848347082c0e382a30006064401d81f30a76068c74941f38076064400181c7020a078446c84e911a1078601d81c7039b0c3433e86f0834714ec0d188d308aa233a0e3c00303220d820e1c2a305da18c407684de8323082c0c8818107961eba0c8c181032206ce1e5885883472bfc2d582ed05fe14f426789d50c41064601d81810322128427481a2835b2bfc2d582ed05fe14f426d84cf0b15068e0d183cb1075068e29d83cb10a106460c08457079621820c0c03b0072041618d86710386071c0c8846700e619b201dc0030076041445a80031176000c43384131939041601d879b007604140c087f30ff6031c71941958536257a0c0c03b02c71fcc2ba8449007a1f72095c7f30aea1fb4088c44904921f72082c03b0ff10216105886c807700ec00181750f9100ee01d8085020705d4078c3cb10c502160788175010a1124105803d132d03c612487dd0892024e0ba8856810b082c4c9403d95fe253435f4039807200ec01e80fd0b5e0b5c723403d807600e400184bd007a0d842ba84a10126102c3d584e9010a2132049c03b000600e401e8361094215d422884570fba1ea4274884b010b07841e58680807b18c4176808501ea08ac0a18b57057a0b1401e405b80b63622042c215052a041201dc0390076) (ReplayFast.packedGroup 6 0x4ee14e86eb0c4504be2478e0082570b641118187188a3ae41198e688233118c1eb41158ef60f4a088c39f118d01be3a8875702061a443518c9f00de263a081c2d90ea222643ab40f187d206ba077c49f11bd03b614f8a3c80b30a5402c408d811a1052058c51501dd027e14a80ec812705440e94085829e0cb2010c223004101ce06e8220807702840dc402d8c6211ea004c009005a03640be80730f66128401d839f04c21d4201dc02d00761fc2039c085091a027c06c403b81261284058807300760214245802d0ff21fbc062c36d06720f6c26087510d221df408840b181b20214245809f801200b404f80b104ae1f72058c0b10f65027e016808501b2376404f4073805a01cc22c87f680e7021406c8dd90076122c016844f0fba127403983e1098101ce3a880c50ff100ee01680d902fa1e6a016c0d902fa024c250811901e200ec16e83e5098200b43a8877d04c21904427403b810a123407880930232040c25080d902fa12f41f983e509821d3c3a88ca50d223a64719807304ae19d401d40f1822a03c404283390126046408184a101b205f400183e509821d4434883071d1a023c070812f10b61c2208ac093010a036408a812b07961f9208ac093010a122c08180d90796081c64e8861101a1d3c12b8675028232ac08a87dc823305d406c817d023204ec3d6403b80761f7209dc0d9010a123412b80d9020605f409187aa823304641e58092823303640be87ae8207024c25084f90205044627f81348207021406c8dd9020609243ee80f10cf2024c088817d0db23274427874f0ea20ce46558691060e1dcc746808f105a03846d38cdf025d040e049808501b23764081411181b202140be8dd902ea1eb2078c08501e20464088809301b2211425084e9107a0f2c424812b09f2211a095c48b04ae048e22887dc8233021404980d901e2376442384a109f104563b9882a81e3045407884590fc103c604280d91bb20464078809282371e7c31f87aa8233092422787dc822b024c25081e8822303640be8798812700243d84085810a0364190812b010a024c058c3cb0ff5024e04280090f65021606c817d0006002406c80b1010a1f043d484a109d2212c1e588590126215440d82e7092219d412b87dd04ce18dc413408581b205f4058809301b202c400487c10f5202143ee82490365021625084e910960cac33e82a5089e20fc28a86230bb6174c04240b181b205f405840ff8aa60702058c0ff0006044437680b10d1d044606c8111000603fc08a83cb04e90456001800901fe1f243cb8d710f6d03fe06c817d01fe0454177819c822b000c3e840ff81fe03640be80d90006002408a82a5023211243ee8249193a1d3c3a88ca50d22327c71987ae8233128433e82e70f3e13a440c832b0c9e14f428a819f047d04566cc854481ff03640be81150006115422b80ff130d045606c817d001203640018455089211ac35787dd0d8609246528e33109103fe177889a81f7239413588e281eb126c25088d481df176409d404785e6011a071c4490f81036615487d480eb2e5403a40c38236086a060c85707062152058c4570cc902360a980f48113231422788c8810f32ac65283d917a50196143806480eb0a740928313092e005a004c177001100ee058803a80130024303403b9776114436d400982e600240448075010e12f41f983e50a9600ec0ea868d047500ee03a83e5097a0fcc04680090182000c04482f5010e0c743ee803b018601e40868a331456086c10f82c514e625344f540c381860304682831d0c66053c72483810c260cf40f880171b1e253204ac1610b3e25ea01dc49b00ea021c25e816b098216543a887570d1a1a8c0f5844f0075023604384bd08361f7424d80e30262048452280750112000c17a80b1063a18cc004814f07e60f9426087510eae1a8c227803b01fe0cf41c38a3308ea06f44a6808d059e1614747403b8d22000c40b809500de00ec4aa408980ea02c404384b90c6600240a784bd091a0fcc07d80d9022a0cf407780c10112280c0b580b512f628ac10d83ff043e120c1ca84d504f103be25c80ef063a29140718a33070e06f456b808d1d1e0e4c6a4411580121b04043800901f6172a044c4b90c66053c04481190905036603a84bd010e0fcc004848d01b203fc06080c31a0a107c0ad838081ff045407140d98012021c03a84bd07e60f9406c80c10186341421185a3129a021c4bd80b5066a000c00484230426077206cc009010e01d425e83f307ca106c52280e30fba04c424d84230326168c3a8894d0d2203644bd40fb863a011c33882b5016a11b44a640d981fe32d404a407582ee00240b986c10c0e000c03a8087001212f407d82f5063a12e431980d901c603040618d050246367c0b0c59f0ac503ee24584b912f611942cf80fb01de108408cc3fd129903be077813102e101d63038087063a12e4004811901c603040618d050246168c4a681bf1a922b5c03a8339170a0e140adc3ff021901d604384b90012046407180c30182341409185a3129a06fc6a4800300ea02d410984bd07ea056c19f8a0314560b14539415b8dc233fa08cc075010e18cc25c814f0012122c7538121171a047c08c80f508f226cc28683fd129a05ac0fe412f949a33fa091c48b0842108c1ff833f02e10366245814f023e046406c80f516e2)))) (q (q (ReplayFast.packedGroup 6 0x13c03a801f04ea212424580c480db013c0714037809e058424d803701c5018e0b0844f0012013c031809500da02dc16d807302ee008418681b700ea1e943cb81e314860f6c08a407380ea145c3d1406d82c2112403a87a880c7013c05b8161093601d42ab87a680a3014402780210012018c036816108a2217c52f816102ee0292031c075013a0582028c16108a201442f5804f02c203b4031885f016a058a031c15b016a03b2028c01f00ea01440b0404f809e0b9c010830d09de01cc0b08451009e00840048019003e03b404280630a8633ac0bb808f0be21b0c652808701f5018e027816108a2002401080ed036e0c340bb8062810b058403a8891158a05dc437407382c211440278021001206dc1868d5f02ee03b461780638c9603bc3e3404f80de145c08d806f00c603cc16c849f004200240b0812b091a16a407a808500e61084070804f196d03d64118ac50f7503ce03a87a280c701bc031851700120a740b0844f05e203cc095406382c21144004806f02360eac031848d05fa00840db82f10626007c25e868b0c96193467986e90b46079406740f38b52351429f86eb19f218841b280ce81db007c43040e3803e218a05bc0750f5902d60b482fd0512040c42f409580ea025204fc0751a55025600f87ae80eb01bc03a851700dd01d60be817304e101be00f87e480db007c0918860804314e40104063803e12f41504047801220e441b8d79025500e6071812c804300e400f87cb1d2e1ed40b684eb0f7e1e4c39880470f6e000c01084490f82103c3b587c90f2e058c22785c506721ef2023c161003e3a5c01c87b50f9613ac3c6877d02da1efc22487c1008e1f2416d892b07b60fac1e987bc808f00e400f87b50f9611243e0816d0f7e00246bc80a48073140400f8354806f007c42885571041007e3198047006e000c18d8a21008600e40db82e9097a01b4031814f097226fc03a82a3003e287c5018171023e0952031c16b00da011c01b80630c66000c18d8a21008604b424d8a3907ca13043a8877d0e9e32ac037882d0e362092036c0630c66011c01b800306362884021812d07de02540b9806d013e056a036c1b700d9027e3ab86a30fa604143f04095806e000c1f78047025a006404a815b081e38d204ac0030c660c6c5108043012901b62a1806d03110256001812d0e9e32ac3e9806f8ee61ec2031c633008e00dc001831b1442010c01c81b705d212f4031814f097226fc03780750546007c50f8a0316ca05c203ac68d08ca111405a406f806e000c01c83ef01da000a031c039097a018c0c2404385d20a54021809f042a35cc58c82cc80c700dc0018039025a126c00c82e9008e18cc0a68a3917c6018c29584c10e9e1d44655872d030e18a471f88d10a6a3b241c58695055a0aac047812f11a5018e01b8003008e18cc0a68be3007228e409683ef02b61d3c6558e3f0f7500de01b87d0808f12b429c80390f7600e403a403780c600dc0ba84ad03d6011c1118009016e0b44096849b097a03cc224855700de02541f284f3098214c43a881030d220bdc73485f10b7e2092037cc9d1c2601ba079c17503d60024096849b07ca13043ab86a30d4901ee1048806808f05d40f580470f4201ec64e409184121e7201bc0390012018c0238175044602dc07980f5006e04ac004812d093612f40b2848b07ca13cc04884c082cb0024096849b031504ae004852f025903d601c80470f4503ce01c822302ea002441c80b7863a19c455082f107ba06a42e6812a81231d442988691026a17c423c856880eb1404400406382d6011e0b9800900c6006435a87dd0936011c2ab87d8808f018c0ba80470fc501962ab87be80c705943ee80f50012112404889ef01e61f040318449093605d403282b10bae352c43a8807016e01d207ac1750fba02440c087e280cb112424d82d100ca209a048c009093602443f1844901e9024624d806305a205d4338809104121ed403283ad0ffd03d62ab884a80c705cc0b2803901ea018c0ba804700121ad40c5c8390aae20ca031c1650072018a0c3c98b11ad060638b800882eb1f84091c165024505ae01c8d2a82cb00640044163893613042b385c282370024076c01902d21f7201cc00901da139c00482e50072046c00480190fba0496228881c823705dc0be822301da0c4408d867500120f7409681630ab2156c26983aa8237049400482e5025a00e40ad87510efa002417280ed0072088c0b28c9302350596004812d05ca00e4228885e82b7126c228864b098104960928009025a0b9401c80a4824b002417280ed007204b4188815b0446058c2ad865b024a114441583e50ad5049614c8125092e1b9c0db82e519d63a7c0c54163836e0b0a0adc00905ca00e409680a5001203b4141813f050a0b9431b8311007204b400c84510892056c3358d430b7614242f98deb1b62161c619898c82b70024096846708e2002400c8e350b860ce411e40ed81da0b9c0ad86750a59056e0bb815b02c304b4004415b82b61404052415b88a22032095c4b904e503b60bb817d001203b400c87dd08a20b9401c880c81db00240ad80ed0a021e5a076c0190fba126c28083e509821d4409580ed0f6d04ae00c87dd093613043a8877d1b5e163c1708691196e310405282770452038c33c82a5025630820adc80f0a021f220a0c50704fd) (q (ReplayFast.packedGroup 6 0x190c0d480ed01de03c428c40ed868203b205ec19f017907660a18089178e14620bbc177022a048c635417798e20484640401982ee00620b6c16d003107562c88018829b053400c41d39d6a006207ec0fd003107462cd8018804f009c00c41cd9ab60062079c0f30031072e67a8018838f0a2c00c41c39ade00620e0c1ed003102de05b8018837f370400c41bd87aa0062042c0850031013e02780188087010c00c41bb8ade00620dcc359003106d64978018826704cc00c41b3876200620d8c22d003106be108801880d701ac00c404b809600620d6c5bd003106a67568018834b377400c41a39d9600620d0c4af0031067e2428018833b12c400c4195896600620c9c67b0031064633b8018831b132c00c418b899200620c4c4c70031061e2628018830b130c00c4183890e0062056c0ad0031060600c84870a0623bc64b856080e70064243850300e505fe07287d882af055c00c417d8c1e00620bccbf9086231320bbc4030b35024636680910f45027e04f8346825f04bc0908103174100e617d814b0fc61e6401c87d0815303bc054817582ea2d2408d89d282eb04bc08a89d680f701ec41a4173904e204c052882c82e3300c2198c7c82db16242cd416b82f200620b4c6330972120a0a6c487173d04d609a8125029a31720b2c1651746049462c4165829a047c5d44163906e0824406408b8116120a0abc0890992041e0838125175a046c639403d807a10cc2178bfc828f2f642188bc2826b2e9c08f8bac820f2ecc0918bac81f7058c07d40fd8aca34d40838cf481e719cc0a340a382ca006425987bb01e620e4258883b1c661e34051883508ce11c409a40f381fa0064051883501e612bc3ee84b1107612cc3dd867b0a9e099412d882281fb006425787dd106e055c41b8019095e1f7423980f301fa04b41f68d4e81fb023c00c84af0fba20dc07e8157889a20d207ec837003212cc3dd84b110760c2425787dd18ae1e3434880f308e204b45c280e101fa007c40a87a305b2055a079c83300320e2c258883b0c5612cc3dd814b095e1f7424c854f07be38cc3c6879108561c12051c01909661eec258883b0782006425987bb02d212c441d897f01e612bc3ee84c3098a0fe4315814b09321c1405183c518dd05a600c84b1107612cc3dd86d70f2638ca079c019096212cc07940a386120f3c1e684370145059600f87a2822304443f04027806a0d0c242802682c710c42178c1282c331f408f8c6680db0d3c0364065869e01920afc34f066d056e1a7834c829b0dac3eb414986d21f5a0a0c3e30fad04be1b887d6825b114c3eb412b88961f5a092c35f0fad048e1ae87d682430d5c3eb411f86a21f5a08dc3750fad04561b787d6822314443eb406386ea018a082c4d90741014625a805081ff1db400c402d8a8600b2023c01906e60924023860701fe0f541f885bc81ff00640238373064a19dc07f84b50baa32ec1638104808f011c00c41059c3e1872081c3630fad03fe00c85d50cee0c9407f82a30c4503fe0238e1e81f731e4600844308661f7207ac3ed003103ce41d82450f7503c61e8837e812b0254077c1db07121f5a076c7d70a3e076a072c3e70fad038e2448018818f0d2c3eb4089870e02243eb40c58306006205ec3fb1bc502de2348e94816b208c41a88390f46080c40a40ad8636393a054c3471a7e105c1c78344814b327c66c85788117022c16740a3968225fa037c41100dd027e01a8de4813b1c6c3c1872f0a6a0f7c68c838b0f0a1a840a48c9b081a1c1a04dc53505c20e7204ac3810a3d024e07f80bd0a9e2412044c08906e20dbc1ab8baa811310941ba835f18d1021e18b839a810b12c415f81b7037602a40fb407f853a034c26a85db028204ea03ac4ab0145018e304806280e734342ae4025804a24fc16582b9000214c4453407186f60552001c609000501be1b4874919d201b2001c0030d5501b6001845a80cb000c22f406380061182028c5e51501013e244867b0995011e0bc856f008e1f6429b87b0808f1f3c021c67700860c6c0fb40438bfe399a01cc2d50c52359c36280ad04be1c3c38885330a6a1a4458480e504521a4c03f809b0d6208240da401b8cb6006c0c640218626068470c8b18803f05fc00cc0030fbd00261a78070800701bc28b806f0012000c01084e7003e12f402786390d12011c0048003004206dc00c80390632010c0b084e705d2007c41182c108a2031c41b84a31069013e0378009000600840db801900720c64021816109ce007c25e88391046057c18185c901e220ca023c0090006008427380f280870ba418a880b02420a544998ef315c100e600480030042139c04f40378c62024c021400980a2018c0278037004200240b0801905ca126c01c8177008e324c52f80890ea201b4088406380a2013c0b08037103e37640924051807200dc28b8814809f00dc40d844902c1011e01b80750f3d00e601b801f104100de028804f00c600dc0328161089e0024010804702ee01cc52f87bd00da00e2039c3cb0f91011e0b0849b008e0214095806d1061011e2fc8517008d01960278063006e01cc0b0849b001200840438a5f02ee0192043c04f00c600dc03981610936062c042c2fd0206064a039c00900e605dc010884f03b21f22039c517107101b624581610936031201bc06d006e018c0b0844f0936) (ReplayFast.packedGroup 6 0x7040ce8195011a2e7460183c9178a32bc3ee842f182e0f1c608809100b62e7a048c5091a19023604683db00d20222046cc03011a07040ce8dad0aee303a046c3c71821022e0d081c080fb0e9403ac5830906105c293407380ea048c039407593ae049459840738236273a037c18309b6178c75e405187020142036c51f026e0eba02fc183077d015e03680e6807b18ec3ea4021828204dc00587dd007a0084282850900ce15c40bb40218fba00f409e815500da1e2c0c181b30fba00f42fb813d0286017c0b580350832030c26d805b00ae09ec02980210195017e3c5818302d61f7401e81b3006a0d1c1db8d0d00da17dc26d806f018614a40a38e05002e017c28d817703fa024a037c16b198d01b61fe8581038d019e63484311809006628185c700323432032c113036901060718cf2805f01440c18065031a06940ce80731c3a060c0c6819500b614c40178999011e031400f8143030606340d087dd03fa019c30381bd0c3e163c020406580a200140324067825a058a032c0510fba147c09b861100bb050401e4057803e271a028c12f02c90066021851e801704dc0028019018a015c1bc810d00160de40e9805105f1015e002813703a60552028c16d01420362015c1a103dd001609b813d0852014403c805d06fe062c033807500ca1044037802b00da1cec6788d2102be13b40028bff185201f46f0400580561044036873b19e2057c27684cd0e723594690806f02b6001402b8dc517e601f6111819680cb2fac214860900ca1cfc3b18ec517cd01d6028805d06fe062c631806700a201741bf818b0852182403287391aca317409b842909ea056c02b8bfa80cf014402e837f0316050c09e842918aa2f940378c4a80bb04dc02881d108d2110c0d0837d031a18441004051826e110c0bd8025805a062c00dc025022a006a012c0250242040c62d4025804a317a016c02d023e052463940418122129441c4031845e1bea016cc5d0246318a012c11f18d1006e091814918b1004600881b107f6002c0d481cd004a0cf4016804b03a61414094865100362a2a016c3fb02e500961fd851f02e5004609881d2801706840678031005a002c1fd8b6d1d6206a4003851f01aa04f40ba400b806200042a180c501b1000601880c50342060c0c680cf0d0a00040ae800b0022029c70d8443039604dc19d8d5d0111004601881a1030606340ae863302d6386c21e844301ee10040088650801700c406281a1030606340678685000205740b580ad019200ec70d83bb000200c405380c50342060c0c680cf0d0a05745bd82bf0566072c02081d680030004018854719be0e3c2948051006206840c1818d0016031406786850786007c17a805d0cbe0094127405d815a181a028c0c5034200c40c1818d019e1a1431983c30a52007c17a8051041a0c6c3034001818a06840188183031a033c3428633005a00040b58531003e066c082805d00a2019c0088cdf00ea0324697843b056e051407087cd04161e8c216883880eb151c2948cdf018a181c0d08031030606340678cb303fd004600885e3027e014a033c001006200b402e80c50342060c0c680cf0d0a1944033815d0885019e0008031005a01740cd8017018a06840c1818d019e1a14319805108f2007c05581cb068e296c08687f50111014601881a1008a014202ec0f9143e094c2a3838f01f901460d08158808b060c0a98ccc805b06840188183031a033c00080c50c861a1431980451baa16e46dc85b103360ba4200802d0262049c126818f00a6005c74580cd0115011606281a10062060c0c680cf0c861a1431983fb197617946cf819b00ce01f4046851f00ba02a2018c0cf034200c40778045036100c63ec8531018a033c076803100ea143c02a85370716200404a80510a3102560d0883b0a9e08743b4857a80eb03140188055019e0004627883680ab0f7c3ec40458c86152c0d380548063033c0008531003e06843ec8045013a038c0c6864300621eac3d783df18a20d4a018c0cf0fc2027406787d904161f3416981a101c6063432180ed000200c404a8075040102561ef8c4e80eb0424094863b00e900c629f81a101c606343238643019e00040188a1f0692025409e813704a2080410c8c4f09b603c4072409d819e031402287d901da068434280b70fca0ecc3bd871b0fc5011600f87990fb203b41ef81ad178e152c06780010a620684022885f034e01540778519189d01560d080bc808b0f7c1c584ab05a60bec0a581a1085a251c383809d076a038418083f700aa0ca405f8223016a17a4022417383a204dc044413f80a20322077c2c91ba6038c0c640ed82d61ec2067c1a1009e05ac062801f0fc6011c2988799128e1dec65280c10f7638cc41d40c1994a011c0608c190f9503066528e330fc901162cc8173008a0bdc06040b587f6073201cc143011100060a18089027206840008183031a186c100402d83423982000c139027e0a140b580c5003e0684000804f035e0a74151854b038a02d4006c0390f61000609c813f028605ac062801f03b203bc0d080e3031a191c32181a901da076c1a481ad0c6214c4000800d0a9214942948dfb0fb21f343038269012e1e5c3d587af0f4606643d0400d8a6200041a4800d0342038c0c680cf080200b20edc3d1070d03be0a1813903b20684071818d027e))) (q (q (ReplayFast.packedGroup 6 0x1e1c351845d041200143d882390fa100163e980590f9d000602b82a9000a00040058633030600240d98047032202140088007001a010c00785031082136c1c78135000638b44d385271aee077a003c00303060094003807300f90046004800b0002064400e400f84f600d2006c541003200d2004c0010a3e00040ab8001000a05540008024800b0004004851f00120004002800b1c3e06e2004c001000a012c0ab87dd001a04dc02e40058b7600040058009066a147c03580470226010c3ee827b0a9a015c0308001000a0424007816b01d5003e25387710daa1b4c34f869d009900260048001001b00840ab40098006000400581830366063428f815d0fba022409b8183001606cc088814100cd0006001800b01ea06ec0e0800106720024006800f0cbe0dfc56b80330be60ff4016400f8006002c0078d2f000203cc00f80570412129401c879c801f03d4000833900160dfc0c0894d07fa2e1409e817c801b000c19c81c1037603d4079800d0cb6003c00880030b66253414a81aa8023135c38e400f867203d40ea8cf901010036001827b010d0026000800b037603d40084001801e002c02b8321000200241e1801f01e607140b5819b007a0032007c0010012002c3ee816b1a5238e4032400980060004009800f02a200540e0800b037603cc31981830cb6198c00b802300561f74014801b01ae03742d8800905d2073c4fb401b80060004005863301ea070401181bb0cc605441d48adb003500a6001815101ea00a2015c00301ee0474015402981b60ea4036801a8047000c005863301e606ec00081c10cb6198c00b80f50b6201bc56b837f0112008c2c4843d0fba00a42cc813701f500a609b80de8047000c0a8800b01e618cc0c183a701aa03dc06b80db01ba1f7407d8117179e166200bc841080a28842dc400180ae002c07981bb01ea00a400b816b00620ef46b185310102210453b801f0002008c3ee4031805203d40508030802f000c0058633002e011401480f5006304340284017805203d423c81cb014e028400b402980060704005833b005200c402d8d2f12f601240804031800600a419d800b0c66011400bc049002d00a6001800b00a618cc014800b0062253400f80530a620cec02b80f3037611f42008a770fba00ec50180228063000c00581c10cb6014c1d38183108200ec37180c90886101c018405b82ba396a029c33b01ea017c024801700a6020c0a6404980160124056805a8093000c005807704f6021c0e080f50cbe057402487dd00ca06dc4f54065801606ec02b832100f611340b1405f807605ac02f403b801606ec07a803b021a0eba02fc0f500ca3624689805e80cb002c0dd80f500ee0eba011c02310ae113442f40238b32096431e87870d460194011865280cb1e5c3d586d10f3d008e052844d1039001600181c10009002e00f816b0f62008c3f2800b0f31018e3c68691015e2c82005c05705a6002c60c854f048a12a43c68109050a1a4448e81448047007c0b587b10fca1f7402b83970f3232a405c802280b712b402b402385a630643c686910176082c1228b21196e042c01184be80af03143ea404d8282031c08c8438807f01ac3f2403981ea0db200dc37f003500d60c880648063053c0b4402f81c6034a016c19f0839000e0628003032a1ec2001c003033a1f92001c01f0f320c2424c802d071a1e4c36b81670006061c08481a10fba06142ca8573086231da001c0a3005a195424c8309071a1e4c36b8167000606843ee810f02121e34105819d08ce30745f682a9030e02e403f84f70fc5000e08481a10fba061c001402d861200b436b879318c900b60d087dd0612126421981668007000c2188170804f0bc406c4007800e1892004c59901f5001e0038039001200860c5801d826e0012004c157000f186c09c8005800e00b400e8007001200143ee8ebb000e05842178170803b001c00d8007001200143ee859502fe060c01780e90319001e0048003000e04f401080b70016009c3ee8183031a0674218801d02e2015c038401d98de045463940078012062400587dd030a050c09e83f1074a00740d18e4d0812001c001812d086205e45a28be7188601d40188c7a803b002400583f1074a06243ee8185028600d40038003133210c400e8b4500ea31ea00ec003025604b4218817918861bf46184009820e002409a800308621f7428f844303a6185404f4009801205ec22140098fba38740b840039806016c604800301ea00240928b9c80130024605805b18123aec046400980b6302400180f50121000e00e8bdf00122e740458c0b00b63024049837917f6000c0a18bf8803b002409e8b9c8013022c6058c03007e2f7c00e8009182a137404c4009811601a401f80d100122fd419981448013022c6058069007e02342dd8145050a2f7c00e8c03009a13d40498a9d1532138405980090c061a9c1138c151aca2fdc0ad8429187100fe0458c0b00d2300c068803f182a180c03180b317e9018e0458c0b00d2034401f8c1518061ab40458c0b00b6302403480d1034610243b08d1500c6382c5fc40938116302c048c1231805022e02d8c0901160df41f8408d811a300a045c05b18120fc45ce8c0301163054711808d982e110c21787dc8117016c6048c03009a0ddc0b78bfa80b7015402d81211805016e0c183db0116) (ReplayFast.packedGroup 3 0x64c02780ff07e2003c02081c30b1e0aa4017853f0a2a04ec00887af03922082008c0090326010401785150a7e04ec29880ff00021f641c58c1904121e343c9872d0dae11041d18329011e02c4068880900f21a62007c00905e20aa2003c0090642009c0038008801b00043ec87c70a6e2032005c0010fb21eac04b87cc801305ac00f87990f621f8c00080050fb21c6c3bd8cab00121dcc3ee80c10fc1002600087d9013600143f0803f0fa500160b5801f0f321ec400284ad00021f6412384470136082c14687cd0fa21f4c01b87e2800b1f9410587cd000a0bc4003c133095900163f180010fb2082c3e686330e36)) (q (ReplayFast.packedGroup 1 0xe2c0b580070012001400187c70f562184005800d029612ac3158c1905e21e3403186910e5a1c142988c9b081a1102001c00302d6001c00080550012) (ReplayFast.packedGroup 0 0x6287d500021f6c0048003037e0aa2001c0050fc1000600f80010fb2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25849 : (runProg 6 (evenMask 217) (s25849,get4 s25849 0) p25849).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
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
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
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
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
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
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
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
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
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
  have Z1366 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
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
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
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
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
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
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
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
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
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
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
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
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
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
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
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
  have Z3985 := (m.poolC true [7, 19] [16] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [12, 60] 1 0 (by decide))
  have Z5890 := (m.poolC false [10] [12, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [12, 60] 0 1 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5939 := (m.poolC false [54] [12, 60] 1 0 (by decide))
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
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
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
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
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
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6113 := (m.poolC false [6, 17] [12] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [60] 0 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6289 := (m.poolC false [10, 63] [12] 0 0 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6291 := (m.poolC false [10, 63] [60] 0 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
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
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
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
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 63] [12] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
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
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h8 h20 h24 h44 h46 h56 h64 h72 h76 h80 h84 h99 h103 h108 h114 h120
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u16 := (R u80 Z777 80)
  have u88 := (R u24 Z1201 24)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u17 := (R (R (R (R Z3985 u8 8) u20 20) u72 72) u84 84)
  have u81 := (R (R (R (R Z3986 u8 8) u20 20) u72 72) u84 84)
  have u33 := (R (R (R (R Z3987 u8 8) u20 20) u72 72) u84 84)
  have u97 := (R (R (R (R Z3988 u8 8) u20 20) u72 72) u84 84)
  have u39 := (R (R (R (R (R Z4791 u8 8) u20 20) u72 72) u84 84) u103 103)
  have good : Claims4 f s25849 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4815 u8 8) u72 72),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z1199 u88 88),Z6062,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u109 Z2121 109),(R Z7367 u99 99),(R u109 Z2121 109),(R u109 Z2121 109)⟩,(R u44 Z3062 44)⟩,⟨⟨(R u1 Z201 1),(R (R Z5087 u20 20) u84 84),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1411,(R Z6258 u99 99),Z1411,Z1411⟩,⟨(R u109 Z2326 109),Z7804,(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3309⟩,⟨⟨Z503,(R (R Z5330 u20 20) u84 84),Z503,Z503⟩,⟨(R u29 Z1565 29),Z6520,(R u29 Z1565 29),(R u29 Z1565 29)⟩,(R u49 Z2591 49),Z3586⟩,⟨⟨(R u80 Z819 80),Z5592,(R u80 Z819 80),(R u80 Z819 80)⟩,⟨(R (R Z1866 u99 99) u108 108),(R Z6686 u64 64),(R (R Z1866 u99 99) u108 108),(R (R Z1866 u99 99) u108 108)⟩,(R u113 Z2921 113),Z3876⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4837 u8 8) u72 72),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1304 u81 81),Z6106,(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨(R Z2185 u108 108),(R Z7521 u64 64),(R Z2185 u108 108),(R Z2185 u108 108)⟩,(R Z3102 u108 108)⟩,⟨⟨Z283,(R (R Z5196 u20 20) u84 84),Z283,Z283⟩,⟨Z1452,Z6350,Z1452,Z1452⟩,(R u45 Z2386 45),Z3337⟩,⟨⟨(R u76 Z544 76),(R (R Z5377 u20 20) u84 84),(R u76 Z544 76),(R u76 Z544 76)⟩,⟨Z1606,Z6558,Z1606,Z1606⟩,Z2681,Z3641⟩,⟨⟨Z979,Z5841,Z979,Z979⟩,⟨(R Z1945 u46 46),(R Z6839 u99 99),(R Z1945 u46 46),(R Z1945 u46 46)⟩,Z2976,(R (R Z4756 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4862 u8 8) u72 72),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1347,Z6156,Z1347,Z1347⟩,⟨(R Z2238 u108 108),(R Z7599 u99 99),(R Z2238 u108 108),(R Z2238 u108 108)⟩,(R (R Z3182 u46 46) u64 64)⟩,⟨⟨Z340,Z5233,Z340,Z340⟩,⟨(R u93 Z1491 93),Z6394,(R u93 Z1491 93),(R u93 Z1491 93)⟩,(R (R (R Z2459 u16 16) u46 46) u64 64),Z3430⟩,⟨⟨(R u76 Z605 76),(R (R Z5415 u20 20) u84 84),(R u76 Z605 76),(R u76 Z605 76)⟩,⟨(R (R Z1759 u97 97) u114 114),(R Z6594 u99 99),(R (R Z1759 u97 97) u114 114),(R (R Z1759 u97 97) u114 114)⟩,Z2770,Z3732⟩,⟨⟨(R u93 Z1088 93),Z5976,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1975,Z7054,Z1975,Z1975⟩,Z3006,(R (R Z4777 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4902 u8 8) u72 72),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1370,Z6212,Z1370,Z1370⟩,⟨(R u44 (R Z2268 u12 12) 44),(R Z7747 u64 64),(R u44 (R Z2268 u12 12) 44),(R u44 (R Z2268 u12 12) 44)⟩,Z3245⟩,⟨⟨Z459,Z5297,Z459,Z459⟩,⟨(R u29 Z1510 29),Z6438,(R u29 Z1510 29),(R u29 Z1510 29)⟩,(R u49 Z2526 49),Z3495⟩,⟨⟨Z722,Z5463,Z722,Z722⟩,⟨Z1828,Z6658,Z1828,Z1828⟩,(R (R Z2836 u103 103) u120 120),Z3797⟩,⟨⟨(R Z1147 u88 88),Z6016,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u39 Z2035 39),(R Z7206 u99 99),(R u39 Z2035 39),(R u39 Z2035 39)⟩,Z3038,(R (R (R (R Z4796 u8 8) u20 20) u72 72) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),(R (R Z4820 u8 8) u72 72),(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨(R u56 (R u24 Z1210 24) 56),Z6078,(R u56 (R u24 Z1210 24) 56),(R u56 (R u24 Z1210 24) 56)⟩,⟨Z2136,(R Z7376 u64 64),Z2136,Z2136⟩,(R u44 Z3072 44)⟩,⟨⟨(R u65 Z233 65),Z5101,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1417,Z6272,Z1417,Z1417⟩,⟨(R u109 Z2358 109),Z7810,(R u109 Z2358 109),(R u109 Z2358 109)⟩,(R Z3314 u120 120)⟩,⟨⟨Z512,(R (R Z5343 u20 20) u84 84),Z512,Z512⟩,⟨(R u29 Z1569 29),(R Z6530 u64 64),(R u29 Z1569 29),(R u29 Z1569 29)⟩,(R u113 Z2612 113),Z3595⟩,⟨⟨(R (R Z904 u17 17) u20 20),Z5656,(R (R Z904 u17 17) u20 20),(R (R Z904 u17 17) u20 20)⟩,⟨(R Z1870 u108 108),Z6694,(R Z1870 u108 108),(R Z1870 u108 108)⟩,(R u113 Z2934 113),Z3880⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4843 u8 8) u72 72),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1317,Z6115,Z1317,Z1317⟩,⟨Z2189,(R Z7533 u99 99),Z2189,Z2189⟩,(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨Z293,(R (R Z5202 u20 20) u84 84),Z293,Z293⟩,⟨(R u29 Z1468 29),Z6362,(R u29 Z1468 29),(R u29 Z1468 29)⟩,(R u45 (R u39 Z2396 39) 45),Z3352⟩,⟨⟨(R u76 Z548 76),(R (R Z5383 u20 20) u84 84),(R u76 Z548 76),(R u76 Z548 76)⟩,⟨Z1712,(R Z6566 u64 64),Z1712,Z1712⟩,(R u113 Z2714 113),Z3649⟩,⟨⟨(R (R Z984 u81 81) u84 84),Z5879,(R (R Z984 u81 81) u84 84),(R (R Z984 u81 81) u84 84)⟩,⟨Z1957,(R Z6848 u99 99),Z1957,Z1957⟩,Z2984,(R (R Z4761 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z4867 u8 8) u72 72),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1351,(R Z6166 u64 64),Z1351,Z1351⟩,⟨(R u44 Z2243 44),(R Z7629 u64 64),(R u44 Z2243 44),(R u44 Z2243 44)⟩,Z3205⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z5241,(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨(R u93 Z1495 93),Z6408,(R u93 Z1495 93),(R u93 Z1495 93)⟩,(R u80 Z2481 80),Z3455⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z5433,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R (R Z1763 u97 97) u114 114),Z6606,(R (R Z1763 u97 97) u114 114),(R (R Z1763 u97 97) u114 114)⟩,(R (R Z2783 u114 114) u120 120),Z3739⟩,⟨⟨(R u24 Z1108 24),Z5988,(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨(R u39 Z1984 39),Z7084,(R u39 Z1984 39),(R u39 Z1984 39)⟩,Z3018,(R (R Z4782 u8 8) u72 72)⟩⟩,⟨⟨⟨Z141,Z5059,Z141,Z141⟩,⟨Z1388,Z6220,Z1388,Z1388⟩,⟨(R u109 Z2314 109),(R Z7770 u99 99),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3259⟩,⟨⟨(R Z483 u12 12),(R (R Z5314 u20 20) u84 84),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u93 Z1531 93),(R Z6446 u64 64),(R u93 Z1531 93),(R u93 Z1531 93)⟩,(R u49 Z2530 49),Z3501⟩,⟨⟨(R Z748 u16 16),Z5474,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u44 Z1832 44),Z6666,(R u44 Z1832 44),(R u44 Z1832 44)⟩,(R u56 Z2841 56),Z3826⟩,⟨⟨(R u24 Z1158 24),Z6024,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R u56 Z2044 56),(R Z7271 u64 64),(R u56 Z2044 56),(R u56 Z2044 56)⟩,Z3044,(R (R Z4800 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4825 u8 8) u72 72),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u29 Z1255 29),Z6086,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u44 Z2151 44),(R Z7394 u64 64),(R u44 Z2151 44),(R u44 Z2151 44)⟩,Z3083⟩,⟨⟨Z255,Z5135,Z255,Z255⟩,⟨(R (R Z1439 u12 12) u20 20),Z6282,(R (R Z1439 u12 12) u20 20),(R (R Z1439 u12 12) u20 20)⟩,⟨(R u109 Z2363 109),Z7844,(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3318⟩,⟨⟨Z531,(R (R Z5357 u20 20) u84 84),Z531,Z531⟩,⟨(R u93 Z1583 93),Z6538,(R u93 Z1583 93),(R u93 Z1583 93)⟩,(R u56 Z2645 56),Z3615⟩,⟨⟨(R (R Z930 u81 81) u84 84),Z5708,(R (R Z930 u81 81) u84 84),(R (R Z930 u81 81) u84 84)⟩,⟨(R u109 Z1906 109),Z6702,(R u109 Z1906 109),(R u109 Z1906 109)⟩,Z2953,Z3884⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4849 u8 8) u72 72),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1327,Z6130,Z1327,Z1327⟩,⟨(R u44 Z2198 44),(R (R Z7538 u64 64) u99 99),(R u44 Z2198 44),(R u44 Z2198 44)⟩,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨(R Z297 u72 72),Z5211,(R Z297 u72 72),(R Z297 u72 72)⟩,⟨(R u29 Z1483 29),Z6378,(R u29 Z1483 29),(R u29 Z1483 29)⟩,(R u109 Z2411 109),Z3372⟩,⟨⟨(R u80 (R u76 Z592 76) 80),(R (R Z5389 u20 20) u84 84),(R u80 (R u76 Z592 76) 80),(R u80 (R u76 Z592 76) 80)⟩,⟨(R Z1733 u33 33),(R Z6578 u99 99),(R Z1733 u33 33),(R Z1733 u33 33)⟩,Z2734,Z3677⟩,⟨⟨(R u29 Z1044 29),Z5939,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1966,(R Z6862 u64 64),Z1966,Z1966⟩,(R Z2993 u114 114),(R (R (R (R Z4768 u8 8) u20 20) u72 72) u84 84)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4875 u8 8) u72 72),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1356,Z6184,Z1356,Z1356⟩,⟨(R u44 Z2248 44),Z7709,(R u44 Z2248 44),(R u44 Z2248 44)⟩,Z3209⟩,⟨⟨(R u1 Z408 1),Z5259,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u29 Z1501 29),(R Z6416 u99 99),(R u29 Z1501 29),(R u29 Z1501 29)⟩,(R u49 Z2496 49),Z3462⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z5441,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u44 Z1820 44),Z6614,(R u44 Z1820 44),(R u44 Z1820 44)⟩,(R u56 Z2796 56),Z3759⟩,⟨⟨Z1128,(R Z5996 u99 99),Z1128,Z1128⟩,⟨(R u39 Z1994 39),Z7089,(R u39 Z1994 39),(R u39 Z1994 39)⟩,Z3029,(R (R (R (R Z4786 u8 8) u20 20) u72 72) u84 84)⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),Z5071,(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨Z1401,(R Z6232 u64 64),Z1401,Z1401⟩,⟨(R u109 Z2318 109),(R Z7783 u99 99),(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3291⟩,⟨⟨Z495,(R (R Z5320 u20 20) u84 84),Z495,Z495⟩,⟨(R u93 Z1535 93),(R Z6498 u99 99),(R u93 Z1535 93),(R u93 Z1535 93)⟩,(R u49 Z2576 49),Z3517⟩,⟨⟨Z776,Z5491,Z776,Z776⟩,⟨(R u44 Z1836 44),Z6674,(R u44 Z1836 44),(R u44 Z1836 44)⟩,(R u56 (R u24 Z2847 24) 56),Z3855⟩,⟨⟨Z1190,Z6034,Z1190,Z1190⟩,⟨(R (R (R Z2079 u72 72) u103 103) u120 120),Z7312,(R (R (R Z2079 u72 72) u103 103) u120 120),(R (R (R Z2079 u72 72) u103 103) u120 120)⟩,Z3048,(R (R Z4804 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z4829 u8 8) u72 72),Z35,Z35⟩,⟨(R u93 Z1287 93),Z6094,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2179,(R Z7492 u99 99),Z2179,Z2179⟩,Z3093⟩,⟨⟨(R Z268 u8 8),Z5148,(R Z268 u8 8),(R Z268 u8 8)⟩,⟨(R u76 Z1445 76),(R Z6289 u64 64),(R u76 Z1445 76),(R u76 Z1445 76)⟩,Z2382,Z3324⟩,⟨⟨(R u76 Z539 76),(R (R Z5370 u20 20) u84 84),(R u76 Z539 76),(R u76 Z539 76)⟩,⟨(R u93 Z1593 93),Z6550,(R u93 Z1593 93),(R u93 Z1593 93)⟩,(R (R (R Z2676 u84 84) u114 114) u120 120),Z3633⟩,⟨⟨Z936,Z5755,Z936,Z936⟩,⟨Z1936,(R Z6710 u64 64),Z1936,Z1936⟩,Z2965,(R (R (R (R Z4752 u8 8) u20 20) u72 72) u84 84)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4857 u8 8) u72 72),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1341,Z6146,Z1341,Z1341⟩,⟨Z2215,Z7543,Z2215,Z2215⟩,Z3158⟩,⟨⟨(R u39 Z315 39),Z5219,(R u39 Z315 39),(R u39 Z315 39)⟩,⟨(R u93 Z1487 93),Z6386,(R u93 Z1487 93),(R u93 Z1487 93)⟩,(R u109 Z2424 109),Z3413⟩,⟨⟨(R u80 (R u76 Z597 76) 80),(R (R Z5402 u20 20) u84 84),(R u80 (R u76 Z597 76) 80),(R u80 (R u76 Z597 76) 80)⟩,⟨Z1749,(R Z6586 u99 99),Z1749,Z1749⟩,(R u56 Z2750 56),Z3725⟩,⟨⟨(R u93 Z1076 93),Z5962,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1971,(R Z6950 u99 99),Z1971,Z1971⟩,(R Z2998 u114 114),(R (R Z4772 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4888 u8 8) u72 72),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1360,(R Z6200 u99 99),Z1360,Z1360⟩,⟨(R u44 Z2259 44),(R Z7733 u99 99),(R u44 Z2259 44),(R u44 Z2259 44)⟩,Z3237⟩,⟨⟨(R u65 Z446 65),Z5267,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u29 Z1506 29),Z6428,(R u29 Z1506 29),(R u29 Z1506 29)⟩,(R u113 Z2515 113),Z3467⟩,⟨⟨(R (R Z693 u16 16) u46 46),Z5454,(R (R Z693 u16 16) u46 46),(R (R Z693 u16 16) u46 46)⟩,⟨Z1824,Z6624,Z1824,Z1824⟩,Z2828,Z3765⟩,⟨⟨(R Z1143 u88 88),Z6008,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u39 Z2001 39),(R Z7137 u99 99),(R u39 Z2001 39),(R u39 Z2001 39)⟩,Z3033,(R (R (R (R Z4790 u8 8) u20 20) u72 72) u84 84)⟩⟩,⟨⟨⟨(R u76 Z182 76),(R (R Z5078 u20 20) u84 84),(R u76 Z182 76),(R u76 Z182 76)⟩,⟨Z1407,Z6244,Z1407,Z1407⟩,⟨(R u109 Z2322 109),(R Z7794 u99 99),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3297⟩,⟨⟨(R u76 Z499 76),(R (R Z5326 u20 20) u84 84),(R u76 Z499 76),(R u76 Z499 76)⟩,⟨(R u29 Z1555 29),Z6512,(R u29 Z1555 29),(R u29 Z1555 29)⟩,(R u49 Z2587 49),Z3575⟩,⟨⟨(R u80 (R u76 Z810 76) 80),Z5526,(R u80 (R u76 Z810 76) 80),(R u80 (R u76 Z810 76) 80)⟩,⟨Z1857,Z6681,Z1857,Z1857⟩,(R u56 (R u24 Z2859 24) 56),Z3868⟩,⟨⟨(R Z1195 u88 88),Z6048,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u45 Z2084 45),(R Z7352 u64 64),(R u45 Z2084 45),(R u45 Z2084 45)⟩,Z3052,(R (R Z4811 u8 8) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4816 u8 8) u72 72),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1200,(R Z6066 u99 99),Z1200,Z1200⟩,⟨(R u109 Z2122 109),(R (R Z7369 u64 64) u99 99),(R u109 Z2122 109),(R u109 Z2122 109)⟩,(R u44 Z3066 44)⟩,⟨⟨(R u65 Z221 65),Z5091,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1412,(R Z6260 u99 99),Z1412,Z1412⟩,⟨(R u109 Z2328 109),Z7805,(R u109 Z2328 109),(R u109 Z2328 109)⟩,(R Z3311 u120 120)⟩,⟨⟨Z504,(R (R Z5333 u20 20) u84 84),Z504,Z504⟩,⟨(R u29 Z1566 29),Z6522,(R u29 Z1566 29),(R u29 Z1566 29)⟩,(R u113 Z2602 113),Z3589⟩,⟨⟨(R u80 (R u76 Z822 76) 80),Z5608,(R u80 (R u76 Z822 76) 80),(R u80 (R u76 Z822 76) 80)⟩,⟨(R Z1867 u99 99),(R Z6688 u64 64),(R Z1867 u99 99),(R Z1867 u99 99)⟩,(R u113 Z2927 113),Z3877⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4838 u8 8) u72 72),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1307,Z6108,Z1307,Z1307⟩,⟨(R Z2186 u108 108),(R Z7522 u99 99),(R Z2186 u108 108),(R Z2186 u108 108)⟩,(R Z3103 u108 108)⟩,⟨⟨Z290,(R (R Z5197 u20 20) u84 84),Z290,Z290⟩,⟨(R u76 Z1455 76),Z6352,(R u76 Z1455 76),(R u76 Z1455 76)⟩,(R u45 (R u39 Z2393 39) 45),Z3339⟩,⟨⟨(R u76 Z545 76),(R (R Z5379 u20 20) u84 84),(R u76 Z545 76),(R u76 Z545 76)⟩,⟨(R (R Z1629 u16 16) u64 64),Z6560,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,(R u49 Z2682 49),Z3642⟩,⟨⟨Z980,Z5842,Z980,Z980⟩,⟨(R Z1948 u46 46),Z6840,(R Z1948 u46 46),(R Z1948 u46 46)⟩,Z2978,(R (R Z4757 u8 8) u72 72)⟩⟩,⟨⟨⟨Z87,(R (R Z4863 u8 8) u72 72),Z87,Z87⟩,⟨Z1348,Z6158,Z1348,Z1348⟩,⟨(R (R Z2239 u99 99) u108 108),(R (R Z7604 u64 64) u99 99),(R (R Z2239 u99 99) u108 108),(R (R Z2239 u99 99) u108 108)⟩,Z3195⟩,⟨⟨Z343,Z5234,Z343,Z343⟩,⟨(R u93 Z1492 93),Z6396,(R u93 Z1492 93),(R u93 Z1492 93)⟩,(R u80 Z2470 80),Z3451⟩,⟨⟨(R u80 (R u76 Z608 76) 80),(R (R Z5416 u20 20) u84 84),(R u80 (R u76 Z608 76) 80),(R u80 (R u76 Z608 76) 80)⟩,⟨(R Z1760 u97 97),(R Z6596 u99 99),(R Z1760 u97 97),(R Z1760 u97 97)⟩,Z2780,Z3733⟩,⟨⟨(R Z1091 u81 81),Z5978,(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨Z1976,Z7060,Z1976,Z1976⟩,Z3009,(R (R Z4778 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4903 u8 8) u72 72),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1380,Z6214,Z1380,Z1380⟩,⟨(R u45 Z2306 45),(R Z7758 u64 64),(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3246⟩,⟨⟨Z466,Z5300,Z466,Z466⟩,⟨(R u93 Z1527 93),Z6440,(R u93 Z1527 93),(R u93 Z1527 93)⟩,(R u49 Z2527 49),Z3496⟩,⟨⟨Z724,Z5464,Z724,Z724⟩,⟨(R u44 Z1829 44),Z6660,(R u44 Z1829 44),(R u44 Z1829 44)⟩,(R (R Z2837 u103 103) u120 120),Z3799⟩,⟨⟨Z1148,Z6018,Z1148,Z1148⟩,⟨(R u56 (R u39 Z2036 39) 56),Z7207,(R u56 (R u39 Z2036 39) 56),(R u56 (R u39 Z2036 39) 56)⟩,Z3041,(R (R (R (R Z4797 u8 8) u20 20) u72 72) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4821 u8 8) u72 72),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u56 (R u24 Z1216 24) 56),Z6080,(R u56 (R u24 Z1216 24) 56),(R u56 (R u24 Z1216 24) 56)⟩,⟨(R u44 Z2140 44),(R Z7387 u64 64),(R u44 Z2140 44),(R u44 Z2140 44)⟩,Z3079⟩,⟨⟨(R u65 Z239 65),Z5103,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1420,Z6274,Z1420,Z1420⟩,⟨(R u109 Z2360 109),(R Z7811 u64 64),(R u109 Z2360 109),(R u109 Z2360 109)⟩,(R Z3315 u120 120)⟩,⟨⟨Z525,(R (R Z5345 u20 20) u84 84),Z525,Z525⟩,⟨(R u93 Z1580 93),(R Z6532 u64 64),(R u93 Z1580 93),(R u93 Z1580 93)⟩,(R u113 Z2614 113),Z3596⟩,⟨⟨(R (R Z906 u17 17) u20 20),Z5661,(R (R Z906 u17 17) u20 20),(R (R Z906 u17 17) u20 20)⟩,⟨(R u45 (R u39 Z1873 39) 45),Z6696,(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,(R u113 Z2939 113),Z3881⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4846 u8 8) u72 72),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1321,Z6118,Z1321,Z1321⟩,⟨(R u44 Z2191 44),(R Z7535 u99 99),(R u44 Z2191 44),(R u44 Z2191 44)⟩,(R u45 (R u29 Z3121 29) 45)⟩,⟨⟨(R Z294 u72 72),(R (R Z5207 u20 20) u84 84),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R u29 Z1469 29),Z6364,(R u29 Z1469 29),(R u29 Z1469 29)⟩,(R u45 (R u39 Z2397 39) 45),Z3355⟩,⟨⟨Z557,(R (R Z5384 u20 20) u84 84),Z557,Z557⟩,⟨Z1723,(R Z6568 u64 64),Z1723,Z1723⟩,(R u113 Z2719 113),Z3651⟩,⟨⟨(R (R Z985 u81 81) u84 84),Z5890,(R (R Z985 u81 81) u84 84),(R (R Z985 u81 81) u84 84)⟩,⟨Z1960,(R Z6850 u99 99),Z1960,Z1960⟩,Z2985,(R (R Z4765 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4869 u8 8) u72 72),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1353,Z6172,Z1353,Z1353⟩,⟨(R u44 Z2244 44),(R Z7696 u64 64),(R u44 Z2244 44),(R u44 Z2244 44)⟩,Z3206⟩,⟨⟨(R (R Z351 u72 72) u103 103),Z5244,(R (R Z351 u72 72) u103 103),(R (R Z351 u72 72) u103 103)⟩,⟨(R u93 Z1496 93),Z6410,(R u93 Z1496 93),(R u93 Z1496 93)⟩,(R Z2482 u108 108),Z3456⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z5434,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u39 Z1770 39),Z6608,(R u39 Z1770 39),(R u39 Z1770 39)⟩,(R (R Z2786 u114 114) u120 120),Z3741⟩,⟨⟨(R u24 Z1111 24),Z5990,(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨(R u39 Z1987 39),Z7085,(R u39 Z1987 39),(R u39 Z1987 39)⟩,Z3023,(R (R Z4783 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R (R Z162 u8 8) u12 12) u20 20),Z5061,(R (R (R Z162 u8 8) u12 12) u20 20),(R (R (R Z162 u8 8) u12 12) u20 20)⟩,⟨Z1394,Z6224,Z1394,Z1394⟩,⟨(R u109 Z2315 109),(R Z7772 u99 99),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3260⟩,⟨⟨(R u76 Z486 76),(R (R Z5315 u20 20) u84 84),(R u76 Z486 76),(R u76 Z486 76)⟩,⟨(R u93 Z1532 93),(R Z6448 u64 64),(R u93 Z1532 93),(R u93 Z1532 93)⟩,(R u49 Z2531 49),Z3503⟩,⟨⟨(R u80 Z755 80),Z5479,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u44 Z1833 44),Z6668,(R u44 Z1833 44),(R u44 Z1833 44)⟩,(R u56 Z2843 56),Z3830⟩,⟨⟨Z1160,(R Z6026 u64 64),Z1160,Z1160⟩,⟨(R u56 Z2047 56),(R Z7282 u64 64),(R u56 Z2047 56),(R u56 Z2047 56)⟩,Z3045,(R (R Z4801 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4826 u8 8) u72 72),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u29 Z1266 29),Z6088,(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨(R u44 Z2152 44),Z7395,(R u44 Z2152 44),(R u44 Z2152 44)⟩,Z3085⟩,⟨⟨Z256,Z5136,Z256,Z256⟩,⟨Z1440,Z6284,Z1440,Z1440⟩,⟨(R u109 Z2364 109),Z7846,(R u109 Z2364 109),(R u109 Z2364 109)⟩,Z3319⟩,⟨⟨(R Z533 u12 12),(R (R Z5360 u20 20) u84 84),(R Z533 u12 12),(R Z533 u12 12)⟩,⟨(R u93 Z1590 93),Z6540,(R u93 Z1590 93),(R u93 Z1590 93)⟩,(R Z2652 u20 20),Z3619⟩,⟨⟨(R (R (R Z931 u81 81) u84 84) u114 114),Z5736,(R (R (R Z931 u81 81) u84 84) u114 114),(R (R (R Z931 u81 81) u84 84) u114 114)⟩,⟨(R u109 Z1917 109),Z6704,(R u109 Z1917 109),(R u109 Z1917 109)⟩,Z2958,Z3885⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4850 u8 8) u72 72),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1328,(R Z6134 u99 99),Z1328,Z1328⟩,⟨(R u44 Z2199 44),Z7540,(R u44 Z2199 44),(R u44 Z2199 44)⟩,(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨Z298,Z5213,Z298,Z298⟩,⟨(R u93 Z1484 93),Z6380,(R u93 Z1484 93),(R u93 Z1484 93)⟩,(R u109 Z2412 109),Z3373⟩,⟨⟨(R u76 Z593 76),(R (R Z5397 u20 20) u84 84),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R Z1734 u33 33),(R Z6580 u99 99),(R Z1734 u33 33),(R Z1734 u33 33)⟩,(R u56 Z2736 56),Z3680⟩,⟨⟨(R u29 Z1051 29),Z5954,(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z1967,(R Z6873 u64 64),Z1967,Z1967⟩,(R Z2994 u114 114),(R (R Z4769 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z4883 u8 8) u72 72),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1357,Z6192,Z1357,Z1357⟩,⟨(R u44 Z2250 44),(R Z7711 u64 64),(R u44 Z2250 44),(R u44 Z2250 44)⟩,(R Z3232 u64 64)⟩,⟨⟨(R u65 Z434 65),Z5261,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u29 Z1503 29),Z6418,(R u29 Z1503 29),(R u29 Z1503 29)⟩,(R u49 (R (R Z2505 u17 17) u33 33) 49),Z3463⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z5443,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1821,Z6616,Z1821,Z1821⟩,(R u56 (R u39 Z2797 39) 56),Z3762⟩,⟨⟨Z1139,Z5998,Z1139,Z1139⟩,⟨(R u39 Z1995 39),Z7091,(R u39 Z1995 39),(R u39 Z1995 39)⟩,Z3030,(R (R (R (R Z4787 u8 8) u20 20) u72 72) u84 84)⟩⟩,⟨⟨⟨(R (R (R Z166 u8 8) u12 12) u20 20),(R (R Z5073 u20 20) u84 84),(R (R (R Z166 u8 8) u12 12) u20 20),(R (R (R Z166 u8 8) u12 12) u20 20)⟩,⟨Z1402,Z6238,Z1402,Z1402⟩,⟨(R u109 Z2319 109),(R (R Z7786 u64 64) u99 99),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3293⟩,⟨⟨(R u76 Z496 76),(R (R Z5321 u20 20) u84 84),(R u76 Z496 76),(R u76 Z496 76)⟩,⟨(R u93 Z1536 93),(R Z6500 u99 99),(R u93 Z1536 93),(R u93 Z1536 93)⟩,(R u49 Z2577 49),Z3547⟩,⟨⟨(R u80 (R u76 Z804 76) 80),Z5492,(R u80 (R u76 Z804 76) 80),(R u80 (R u76 Z804 76) 80)⟩,⟨Z1837,Z6676,Z1837,Z1837⟩,(R u56 (R u24 Z2850 24) 56),Z3856⟩,⟨⟨Z1192,Z6036,Z1192,Z1192⟩,⟨(R (R (R Z2080 u72 72) u103 103) u120 120),Z7314,(R (R (R Z2080 u72 72) u103 103) u120 120),(R (R (R Z2080 u72 72) u103 103) u120 120)⟩,Z3049,(R (R Z4806 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R Z4831 u8 8) u72 72),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u93 Z1292 93),(R Z6098 u64 64),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2182,Z7493,Z2182,Z2182⟩,Z3096⟩,⟨⟨(R Z270 u8 8),Z5154,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1446,(R Z6290 u64 64),Z1446,Z1446⟩,(R u45 Z2383 45),Z3328⟩,⟨⟨(R u76 Z541 76),(R (R Z5373 u20 20) u84 84),(R u76 Z541 76),(R u76 Z541 76)⟩,⟨(R u93 Z1594 93),Z6552,(R u93 Z1594 93),(R u93 Z1594 93)⟩,(R (R (R Z2677 u84 84) u114 114) u120 120),Z3635⟩,⟨⟨(R (R Z957 u17 17) u20 20),Z5768,(R (R Z957 u17 17) u20 20),(R (R Z957 u17 17) u20 20)⟩,⟨Z1937,(R Z6712 u64 64),Z1937,Z1937⟩,Z2970,(R (R Z4753 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4858 u8 8) u72 72),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1342,Z6148,Z1342,Z1342⟩,⟨Z2231,Z7544,Z2231,Z2231⟩,(R (R Z3179 u46 46) u64 64)⟩,⟨⟨(R u39 Z318 39),Z5220,(R u39 Z318 39),(R u39 Z318 39)⟩,⟨(R u93 Z1488 93),Z6388,(R u93 Z1488 93),(R u93 Z1488 93)⟩,(R Z2433 u103 103),Z3417⟩,⟨⟨(R u76 Z599 76),(R (R Z5405 u20 20) u84 84),(R u76 Z599 76),(R u76 Z599 76)⟩,⟨Z1751,(R Z6588 u99 99),Z1751,Z1751⟩,Z2754,Z3726⟩,⟨⟨(R u93 Z1077 93),Z5964,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1972,(R Z7015 u64 64),Z1972,Z1972⟩,Z2999,(R (R Z4773 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4891 u8 8) u72 72),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1366,Z6202,Z1366,Z1366⟩,⟨(R u44 (R Z2264 u12 12) 44),(R Z7735 u99 99),(R u44 (R Z2264 u12 12) 44),(R u44 (R Z2264 u12 12) 44)⟩,Z3242⟩,⟨⟨(R u65 Z447 65),Z5274,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u29 Z1507 29),Z6430,(R u29 Z1507 29),(R u29 Z1507 29)⟩,(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114),Z3488⟩,⟨⟨(R (R Z694 u16 16) u46 46),Z5455,(R (R Z694 u16 16) u46 46),(R (R Z694 u16 16) u46 46)⟩,⟨Z1825,(R Z6628 u64 64),Z1825,Z1825⟩,Z2831,Z3767⟩,⟨⟨(R Z1144 u88 88),Z6010,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2030,Z7165,Z2030,Z2030⟩,Z3034,(R (R (R (R Z4792 u8 8) u20 20) u72 72) u84 84)⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u84 84),(R (R Z5079 u20 20) u84 84),(R (R Z190 u72 72) u84 84),(R (R Z190 u72 72) u84 84)⟩,⟨Z1408,Z6252,Z1408,Z1408⟩,⟨(R u109 Z2323 109),(R (R Z7795 u64 64) u99 99),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3302⟩,⟨⟨(R u76 Z500 76),(R (R Z5327 u20 20) u84 84),(R u76 Z500 76),(R u76 Z500 76)⟩,⟨(R u29 Z1556 29),Z6514,(R u29 Z1556 29),(R u29 Z1556 29)⟩,(R u49 Z2588 49),Z3581⟩,⟨⟨(R u80 Z813 80),Z5545,(R u80 Z813 80),(R u80 Z813 80)⟩,⟨Z1860,Z6682,Z1860,Z1860⟩,(R (R u56 Z2861 56) u64 64),Z3873⟩,⟨⟨(R Z1196 u88 88),Z6050,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u109 Z2110 109),(R Z7361 u64 64),(R u109 Z2110 109),(R u109 Z2110 109)⟩,(R u44 Z3055 44),(R (R Z4812 u8 8) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4817 u8 8) u72 72),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u24 Z1203 24),(R Z6068 u99 99),(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨(R u109 Z2128 109),Z7371,(R u109 Z2128 109),(R u109 Z2128 109)⟩,Z3067⟩,⟨⟨(R u65 Z227 65),Z5093,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1413,Z6262,Z1413,Z1413⟩,⟨(R u109 Z2356 109),(R Z7807 u64 64),(R u109 Z2356 109),(R u109 Z2356 109)⟩,(R Z3312 u120 120)⟩,⟨⟨Z505,(R (R Z5339 u20 20) u84 84),Z505,Z505⟩,⟨(R u29 Z1567 29),Z6524,(R u29 Z1567 29),(R u29 Z1567 29)⟩,(R u113 Z2603 113),Z3591⟩,⟨⟨(R u80 (R Z827 u72 72) 80),Z5611,(R u80 (R Z827 u72 72) 80),(R u80 (R Z827 u72 72) 80)⟩,⟨(R (R Z1868 u99 99) u108 108),Z6690,(R (R Z1868 u99 99) u108 108),(R (R Z1868 u99 99) u108 108)⟩,(R u113 Z2928 113),Z3878⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4840 u8 8) u72 72),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1311,Z6113,Z1311,Z1311⟩,⟨Z2187,Z7523,Z2187,Z2187⟩,(R Z3104 u108 108)⟩,⟨⟨Z291,(R (R Z5198 u20 20) u84 84),Z291,Z291⟩,⟨(R u76 Z1458 76),Z6358,(R u76 Z1458 76),(R u76 Z1458 76)⟩,(R u45 Z2394 45),Z3341⟩,⟨⟨(R u76 Z546 76),(R (R Z5380 u20 20) u84 84),(R u76 Z546 76),(R u76 Z546 76)⟩,⟨(R u80 Z1651 80),Z6562,(R u80 Z1651 80),(R u80 Z1651 80)⟩,(R u113 Z2708 113),Z3644⟩,⟨⟨Z981,Z5851,Z981,Z981⟩,⟨Z1951,Z6842,Z1951,Z1951⟩,Z2979,(R (R Z4758 u8 8) u72 72)⟩⟩,⟨⟨⟨Z88,(R (R Z4865 u8 8) u72 72),Z88,Z88⟩,⟨Z1349,Z6162,Z1349,Z1349⟩,⟨(R (R Z2240 u99 99) u108 108),(R Z7611 u64 64),(R (R Z2240 u99 99) u108 108),(R (R Z2240 u99 99) u108 108)⟩,Z3198⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z5237,(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨(R u93 Z1493 93),(R Z6398 u64 64),(R u93 Z1493 93),(R u93 Z1493 93)⟩,(R u80 Z2471 80),Z3452⟩,⟨⟨(R (R u76 Z615 76) u108 108),(R (R Z5417 u20 20) u84 84),(R (R u76 Z615 76) u108 108),(R (R u76 Z615 76) u108 108)⟩,⟨(R (R Z1761 u97 97) u114 114),(R (R Z6598 u64 64) u99 99),(R (R Z1761 u97 97) u114 114),(R (R Z1761 u97 97) u114 114)⟩,(R (R Z2781 u114 114) u120 120),Z3735⟩,⟨⟨Z1095,Z5980,Z1095,Z1095⟩,⟨(R u39 Z1981 39),(R Z7067 u64 64),(R u39 Z1981 39),(R u39 Z1981 39)⟩,Z3012,(R (R Z4779 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z5057 u20 20) u84 84),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1382,Z6216,Z1382,Z1382⟩,⟨(R (R u45 Z2312 45) u46 46),Z7761,(R (R u45 Z2312 45) u46 46),(R (R u45 Z2312 45) u46 46)⟩,Z3255⟩,⟨⟨Z476,Z5311,Z476,Z476⟩,⟨(R u93 Z1528 93),Z6442,(R u93 Z1528 93),(R u93 Z1528 93)⟩,(R u49 Z2528 49),Z3498⟩,⟨⟨(R Z746 u16 16),Z5467,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1830,Z6662,Z1830,Z1830⟩,(R (R Z2838 u103 103) u120 120),Z3800⟩,⟨⟨(R u24 Z1154 24),Z6020,(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨(R u56 (R u39 Z2038 39) 56),(R Z7247 u64 64),(R u56 (R u39 Z2038 39) 56),(R u56 (R u39 Z2038 39) 56)⟩,Z3042,(R (R (R (R Z4798 u8 8) u20 20) u72 72) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4823 u8 8) u72 72),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u24 (R (R Z1222 u8 8) u20 20) 24),Z6082,(R u24 (R (R Z1222 u8 8) u20 20) 24),(R u24 (R (R Z1222 u8 8) u20 20) 24)⟩,⟨Z2145,Z7390,Z2145,Z2145⟩,Z3080⟩,⟨⟨Z244,Z5108,Z244,Z244⟩,⟨Z1426,Z6278,Z1426,Z1426⟩,⟨(R u109 Z2361 109),(R Z7814 u64 64),(R u109 Z2361 109),(R u109 Z2361 109)⟩,(R Z3316 u120 120)⟩,⟨⟨Z528,(R (R Z5353 u20 20) u84 84),Z528,Z528⟩,⟨(R u93 Z1581 93),(R Z6534 u99 99),(R u93 Z1581 93),(R u93 Z1581 93)⟩,(R u113 Z2616 113),Z3613⟩,⟨⟨(R (R Z907 u17 17) u20 20),Z5690,(R (R Z907 u17 17) u20 20),(R (R Z907 u17 17) u20 20)⟩,⟨(R u45 (R u39 Z1886 39) 45),(R Z6698 u64 64),(R u45 (R u39 Z1886 39) 45),(R u45 (R u39 Z1886 39) 45)⟩,Z2942,Z3882⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4847 u8 8) u72 72),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1322,Z6120,Z1322,Z1322⟩,⟨(R u44 Z2194 44),(R Z7536 u99 99),(R u44 Z2194 44),(R u44 Z2194 44)⟩,(R u45 (R u29 Z3124 29) 45)⟩,⟨⟨(R Z295 u72 72),Z5208,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨(R u29 Z1471 29),(R Z6366 u99 99),(R u29 Z1471 29),(R u29 Z1471 29)⟩,(R u45 Z2398 45),Z3357⟩,⟨⟨Z558,(R (R Z5387 u20 20) u84 84),Z558,Z558⟩,⟨Z1729,(R Z6570 u99 99),Z1729,Z1729⟩,(R u113 Z2720 113),Z3672⟩,⟨⟨(R (R Z986 u81 81) u84 84),Z5898,(R (R Z986 u81 81) u84 84),(R (R Z986 u81 81) u84 84)⟩,⟨Z1962,(R (R Z6855 u64 64) u99 99),Z1962,Z1962⟩,Z2988,(R (R Z4766 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4873 u8 8) u72 72),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1354,Z6178,Z1354,Z1354⟩,⟨(R u44 Z2245 44),(R (R Z7704 u64 64) u99 99),(R u44 Z2245 44),(R u44 Z2245 44)⟩,Z3207⟩,⟨⟨(R Z352 u103 103),Z5255,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R u93 Z1497 93),Z6412,(R u93 Z1497 93),(R u93 Z1497 93)⟩,(R u49 Z2490 49),Z3458⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z5436,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R Z1789 u33 33),Z6610,(R Z1789 u33 33),(R Z1789 u33 33)⟩,Z2787,Z3756⟩,⟨⟨Z1114,Z5992,Z1114,Z1114⟩,⟨(R u39 Z1989 39),(R Z7086 u99 99),(R u39 Z1989 39),(R u39 Z1989 39)⟩,Z3026,(R (R (R (R Z4784 u8 8) u20 20) u72 72) u84 84)⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u12 12),Z5062,(R (R Z163 u8 8) u12 12),(R (R Z163 u8 8) u12 12)⟩,⟨Z1395,Z6228,Z1395,Z1395⟩,⟨(R u109 Z2316 109),(R Z7774 u99 99),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3261⟩,⟨⟨(R u76 Z488 76),(R (R Z5317 u20 20) u84 84),(R u76 Z488 76),(R u76 Z488 76)⟩,⟨(R u93 Z1533 93),Z6494,(R u93 Z1533 93),(R u93 Z1533 93)⟩,(R u49 Z2532 49),Z3505⟩,⟨⟨(R u80 Z758 80),Z5480,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨Z1834,(R Z6670 u64 64),Z1834,Z1834⟩,(R u56 (R u24 Z2844 24) 56),Z3843⟩,⟨⟨Z1165,(R Z6028 u64 64),Z1165,Z1165⟩,⟨Z2067,Z7285,Z2067,Z2067⟩,Z3046,(R (R Z4802 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4827 u8 8) u72 72),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u93 Z1281 93),Z6090,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2156,(R Z7396 u64 64),Z2156,Z2156⟩,Z3087⟩,⟨⟨Z265,Z5138,Z265,Z265⟩,⟨(R u76 Z1442 76),Z6286,(R u76 Z1442 76),(R u76 Z1442 76)⟩,⟨(R u109 Z2365 109),(R Z7848 u64 64),(R u109 Z2365 109),(R u109 Z2365 109)⟩,Z3320⟩,⟨⟨(R Z534 u12 12),(R (R Z5362 u20 20) u84 84),(R Z534 u12 12),(R Z534 u12 12)⟩,⟨(R u93 Z1591 93),Z6546,(R u93 Z1591 93),(R u93 Z1591 93)⟩,Z2662,Z3620⟩,⟨⟨(R (R (R Z932 u81 81) u84 84) u114 114),Z5737,(R (R (R Z932 u81 81) u84 84) u114 114),(R (R (R Z932 u81 81) u84 84) u114 114)⟩,⟨(R (R Z1920 u97 97) u103 103),(R Z6706 u64 64),(R (R Z1920 u97 97) u103 103),(R (R Z1920 u97 97) u103 103)⟩,Z2959,Z3886⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4852 u8 8) u72 72),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1330,(R Z6136 u99 99),Z1330,Z1330⟩,⟨Z2204,Z7541,Z2204,Z2204⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨(R Z299 u72 72),Z5215,(R Z299 u72 72),(R Z299 u72 72)⟩,⟨(R u93 Z1485 93),Z6382,(R u93 Z1485 93),(R u93 Z1485 93)⟩,(R u109 Z2420 109),Z3375⟩,⟨⟨(R u76 Z594 76),(R (R Z5400 u20 20) u84 84),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R Z1735 u33 33),(R Z6582 u99 99),(R Z1735 u33 33),(R Z1735 u33 33)⟩,(R u56 Z2748 56),Z3684⟩,⟨⟨(R Z1065 u17 17),Z5956,(R Z1065 u17 17),(R Z1065 u17 17)⟩,⟨Z1968,Z6876,Z1968,Z1968⟩,(R Z2996 u114 114),(R (R Z4770 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z4886 u8 8) u72 72),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1358,Z6196,Z1358,Z1358⟩,⟨(R u44 Z2253 44),(R Z7722 u64 64),(R u44 Z2253 44),(R u44 Z2253 44)⟩,(R Z3234 u64 64)⟩,⟨⟨(R u65 Z440 65),Z5262,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u29 Z1504 29),Z6420,(R u29 Z1504 29),(R u29 Z1504 29)⟩,(R u113 Z2511 113),Z3464⟩,⟨⟨Z688,Z5444,Z688,Z688⟩,⟨Z1822,Z6620,Z1822,Z1822⟩,(R u39 Z2803 39),Z3763⟩,⟨⟨Z1140,Z6000,Z1140,Z1140⟩,⟨(R u39 Z1996 39),Z7093,(R u39 Z1996 39),(R u39 Z1996 39)⟩,Z3031,(R (R (R (R Z4788 u8 8) u20 20) u72 72) u84 84)⟩⟩,⟨⟨⟨(R (R (R Z167 u8 8) u12 12) u20 20),(R (R Z5074 u20 20) u84 84),(R (R (R Z167 u8 8) u12 12) u20 20),(R (R (R Z167 u8 8) u12 12) u20 20)⟩,⟨Z1404,Z6240,Z1404,Z1404⟩,⟨(R u109 Z2320 109),(R Z7789 u99 99),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3294⟩,⟨⟨(R u76 Z497 76),(R (R Z5324 u20 20) u84 84),(R u76 Z497 76),(R u76 Z497 76)⟩,⟨Z1552,Z6502,Z1552,Z1552⟩,(R u49 Z2578 49),Z3566⟩,⟨⟨(R u80 Z806 80),Z5493,(R u80 Z806 80),(R u80 Z806 80)⟩,⟨(R u44 Z1838 44),Z6678,(R u44 Z1838 44),(R u44 Z1838 44)⟩,(R u56 (R u24 Z2853 24) 56),Z3861⟩,⟨⟨Z1193,Z6038,Z1193,Z1193⟩,⟨(R (R (R Z2081 u72 72) u103 103) u120 120),(R Z7319 u64 64),(R (R (R Z2081 u72 72) u103 103) u120 120),(R (R (R Z2081 u72 72) u103 103) u120 120)⟩,Z3050,(R (R Z4807 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R (R Z4835 u8 8) u72 72),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u93 Z1293 93),(R Z6100 u64 64),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R Z2183 u108 108),(R Z7513 u99 99),(R Z2183 u108 108),(R Z2183 u108 108)⟩,(R Z3099 u108 108)⟩,⟨⟨Z281,(R (R Z5193 u20 20) u84 84),Z281,Z281⟩,⟨(R u76 Z1449 76),(R Z6291 u64 64),(R u76 Z1449 76),(R u76 Z1449 76)⟩,(R u45 (R u39 Z2384 39) 45),Z3333⟩,⟨⟨(R u76 Z542 76),(R (R Z5375 u20 20) u84 84),(R u76 Z542 76),(R u76 Z542 76)⟩,⟨(R u93 Z1595 93),Z6554,(R u93 Z1595 93),(R u93 Z1595 93)⟩,(R (R Z2678 u84 84) u114 114),Z3637⟩,⟨⟨(R (R Z959 u17 17) u20 20),Z5778,(R (R Z959 u17 17) u20 20),(R (R Z959 u17 17) u20 20)⟩,⟨Z1940,(R Z6778 u64 64),Z1940,Z1940⟩,Z2973,(R (R Z4754 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4859 u8 8) u72 72),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1343,Z6150,Z1343,Z1343⟩,⟨(R (R Z2236 u99 99) u108 108),(R Z7545 u64 64),(R (R Z2236 u99 99) u108 108),(R (R Z2236 u99 99) u108 108)⟩,(R Z3180 u64 64)⟩,⟨⟨(R u39 Z320 39),Z5221,(R u39 Z320 39),(R u39 Z320 39)⟩,⟨(R u93 Z1489 93),Z6390,(R u93 Z1489 93),(R u93 Z1489 93)⟩,Z2435,Z3422⟩,⟨⟨(R u80 (R u76 Z602 76) 80),(R (R Z5407 u20 20) u84 84),(R u80 (R u76 Z602 76) 80),(R u80 (R u76 Z602 76) 80)⟩,⟨Z1753,(R Z6590 u99 99),Z1753,Z1753⟩,Z2768,Z3729⟩,⟨⟨(R u93 Z1082 93),Z5966,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1973,Z7029,Z1973,Z1973⟩,Z3000,(R (R Z4774 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4895 u8 8) u72 72),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1368,Z6204,Z1368,Z1368⟩,⟨(R u44 (R Z2266 u12 12) 44),(R (R Z7740 u64 64) u99 99),(R u44 (R Z2266 u12 12) 44),(R u44 (R Z2266 u12 12) 44)⟩,Z3243⟩,⟨⟨(R u65 Z452 65),Z5292,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u29 Z1508 29),Z6434,(R u29 Z1508 29),(R u29 Z1508 29)⟩,(R u49 Z2524 49),Z3489⟩,⟨⟨(R (R Z695 u16 16) u46 46),Z5457,(R (R Z695 u16 16) u46 46),(R (R Z695 u16 16) u46 46)⟩,⟨(R u44 Z1826 44),Z6654,(R u44 Z1826 44),(R u44 Z1826 44)⟩,(R (R Z2834 u103 103) u120 120),Z3793⟩,⟨⟨(R Z1145 u88 88),Z6012,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u39 Z2032 39),(R Z7169 u64 64),(R u39 Z2032 39),(R u39 Z2032 39)⟩,Z3035,(R (R (R (R Z4793 u8 8) u20 20) u72 72) u84 84)⟩⟩,⟨⟨⟨(R u1 Z195 1),(R (R Z5082 u20 20) u84 84),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1409,Z6254,Z1409,Z1409⟩,⟨(R u109 Z2324 109),(R (R Z7796 u64 64) u99 99),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3303⟩,⟨⟨(R u76 Z501 76),(R (R Z5328 u20 20) u84 84),(R u76 Z501 76),(R u76 Z501 76)⟩,⟨(R u29 Z1557 29),Z6516,(R u29 Z1557 29),(R u29 Z1557 29)⟩,(R u49 Z2589 49),Z3582⟩,⟨⟨(R u80 (R u76 Z815 76) 80),Z5550,(R u80 (R u76 Z815 76) 80),(R u80 (R u76 Z815 76) 80)⟩,⟨Z1863,Z6683,Z1863,Z1863⟩,Z2893,Z3874⟩,⟨⟨(R Z1197 u88 88),Z6058,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u109 Z2115 109),(R Z7362 u99 99),(R u109 Z2115 109),(R u109 Z2115 109)⟩,(R u44 Z3060 44),(R (R Z4813 u8 8) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4819 u8 8) u72 72),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u56 (R u24 Z1205 24) 56),Z6070,(R u56 (R u24 Z1205 24) 56),(R u56 (R u24 Z1205 24) 56)⟩,⟨(R Z2133 u97 97),Z7375,(R Z2133 u97 97),(R Z2133 u97 97)⟩,(R u44 Z3068 44)⟩,⟨⟨(R u65 Z232 65),Z5095,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1414,Z6270,Z1414,Z1414⟩,⟨(R u109 Z2357 109),Z7808,(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3313⟩,⟨⟨Z510,(R (R Z5342 u20 20) u84 84),Z510,Z510⟩,⟨(R u29 Z1568 29),Z6528,(R u29 Z1568 29),(R u29 Z1568 29)⟩,(R u113 Z2605 113),Z3593⟩,⟨⟨Z883,Z5614,Z883,Z883⟩,⟨(R (R Z1869 u99 99) u108 108),Z6692,(R (R Z1869 u99 99) u108 108),(R (R Z1869 u99 99) u108 108)⟩,(R u113 Z2933 113),Z3879⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4842 u8 8) u72 72),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1315,Z6114,Z1315,Z1315⟩,⟨(R Z2188 u108 108),(R Z7531 u99 99),(R Z2188 u108 108),(R Z2188 u108 108)⟩,Z3105⟩,⟨⟨Z292,(R (R Z5199 u20 20) u84 84),Z292,Z292⟩,⟨(R Z1461 u84 84),Z6360,(R Z1461 u84 84),(R Z1461 u84 84)⟩,(R u45 Z2395 45),Z3351⟩,⟨⟨(R u76 Z547 76),(R (R Z5381 u20 20) u84 84),(R u76 Z547 76),(R u76 Z547 76)⟩,⟨(R Z1654 u88 88),Z6564,(R Z1654 u88 88),(R Z1654 u88 88)⟩,(R u113 Z2713 113),Z3647⟩,⟨⟨(R (R Z983 u81 81) u84 84),Z5861,(R (R Z983 u81 81) u84 84),(R (R Z983 u81 81) u84 84)⟩,⟨Z1956,(R Z6847 u64 64),Z1956,Z1956⟩,Z2982,(R (R Z4759 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4866 u8 8) u72 72),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1350,Z6164,Z1350,Z1350⟩,⟨(R Z2241 u99 99),Z7625,(R Z2241 u99 99),(R Z2241 u99 99)⟩,Z3199⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z5238,(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨(R u93 Z1494 93),(R Z6400 u64 64),(R u93 Z1494 93),(R u93 Z1494 93)⟩,(R u80 Z2476 80),Z3454⟩,⟨⟨Z618,Z5425,Z618,Z618⟩,⟨(R (R Z1762 u97 97) u114 114),(R (R Z6600 u64 64) u99 99),(R (R Z1762 u97 97) u114 114),(R (R Z1762 u97 97) u114 114)⟩,(R (R Z2782 u114 114) u120 120),Z3738⟩,⟨⟨(R u24 Z1107 24),Z5986,(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨(R u39 Z1983 39),Z7082,(R u39 Z1983 39),(R u39 Z1983 39)⟩,Z3015,(R (R Z4781 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z139 u99 99),Z5058,(R Z139 u99 99),(R Z139 u99 99)⟩,⟨Z1383,Z6218,Z1383,Z1383⟩,⟨(R u109 Z2313 109),(R Z7768 u64 64),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3258⟩,⟨⟨Z478,(R (R Z5313 u20 20) u84 84),Z478,Z478⟩,⟨(R u93 Z1530 93),Z6444,(R u93 Z1530 93),(R u93 Z1530 93)⟩,(R u49 Z2529 49),Z3500⟩,⟨⟨(R Z747 u16 16),Z5472,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1831,Z6664,Z1831,Z1831⟩,(R Z2839 u103 103),Z3823⟩,⟨⟨(R u24 Z1155 24),Z6022,(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨(R u56 Z2042 56),(R (R Z7264 u64 64) u99 99),(R u56 Z2042 56),(R u56 Z2042 56)⟩,Z3043,(R (R Z4799 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4824 u8 8) u72 72),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1254,Z6084,Z1254,Z1254⟩,⟨(R u44 Z2150 44),(R Z7391 u64 64),(R u44 Z2150 44),(R u44 Z2150 44)⟩,Z3082⟩,⟨⟨Z247,Z5114,Z247,Z247⟩,⟨(R (R Z1437 u12 12) u20 20),Z6280,(R (R Z1437 u12 12) u20 20),(R (R Z1437 u12 12) u20 20)⟩,⟨(R u109 Z2362 109),Z7835,(R u109 Z2362 109),(R u109 Z2362 109)⟩,Z3317⟩,⟨⟨Z530,(R (R Z5354 u20 20) u84 84),Z530,Z530⟩,⟨(R u93 Z1582 93),(R Z6536 u99 99),(R u93 Z1582 93),(R u93 Z1582 93)⟩,Z2628,Z3614⟩,⟨⟨Z926,Z5691,Z926,Z926⟩,⟨(R u109 Z1905 109),(R Z6700 u64 64),(R u109 Z1905 109),(R u109 Z1905 109)⟩,Z2946,Z3883⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4848 u8 8) u72 72),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1323,Z6128,Z1323,Z1323⟩,⟨(R u44 Z2197 44),(R Z7537 u99 99),(R u44 Z2197 44),(R u44 Z2197 44)⟩,(R u45 (R u29 Z3125 29) 45)⟩,⟨⟨(R Z296 u72 72),Z5210,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R u29 Z1473 29),(R Z6368 u99 99),(R u29 Z1473 29),(R u29 Z1473 29)⟩,(R u109 Z2409 109),Z3359⟩,⟨⟨Z564,(R (R Z5388 u20 20) u84 84),Z564,Z564⟩,⟨Z1730,(R Z6572 u99 99),Z1730,Z1730⟩,Z2731,Z3675⟩,⟨⟨(R Z988 u81 81),Z5935,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1963,Z6857,Z1963,Z1963⟩,Z2991,(R (R Z4767 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z4874 u8 8) u72 72),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1355,Z6180,Z1355,Z1355⟩,⟨(R u44 Z2247 44),Z7706,(R u44 Z2247 44),(R u44 Z2247 44)⟩,Z3208⟩,⟨⟨Z406,Z5258,Z406,Z406⟩,⟨(R u93 Z1499 93),(R Z6414 u99 99),(R u93 Z1499 93),(R u93 Z1499 93)⟩,(R u49 Z2492 49),Z3460⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z5440,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1818,Z6612,Z1818,Z1818⟩,(R u56 (R u39 Z2795 39) 56),Z3758⟩,⟨⟨Z1127,(R Z5994 u99 99),Z1127,Z1127⟩,⟨(R u39 Z1990 39),Z7087,(R u39 Z1990 39),(R u39 Z1990 39)⟩,Z3028,(R (R (R (R Z4785 u8 8) u20 20) u72 72) u84 84)⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u20 20),Z5070,(R (R Z164 u8 8) u20 20),(R (R Z164 u8 8) u20 20)⟩,⟨Z1396,(R Z6230 u64 64),Z1396,Z1396⟩,⟨(R u109 Z2317 109),(R (R Z7775 u64 64) u99 99),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3263⟩,⟨⟨(R u76 Z489 76),(R (R Z5318 u20 20) u84 84),(R u76 Z489 76),(R u76 Z489 76)⟩,⟨(R u93 Z1534 93),Z6496,(R u93 Z1534 93),(R u93 Z1534 93)⟩,Z2575,Z3506⟩,⟨⟨Z767,Z5488,Z767,Z767⟩,⟨(R u44 Z1835 44),(R Z6672 u64 64),(R u44 Z1835 44),(R u44 Z1835 44)⟩,(R u56 Z2846 56),Z3854⟩,⟨⟨Z1186,Z6030,Z1186,Z1186⟩,⟨(R (R Z2078 u72 72) u103 103),(R Z7311 u99 99),(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,Z3047,(R (R Z4803 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),(R (R Z4828 u8 8) u72 72),(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨(R u93 Z1286 93),Z6092,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2170,(R Z7397 u64 64),Z2170,Z2170⟩,Z3089⟩,⟨⟨Z267,Z5146,Z267,Z267⟩,⟨Z1443,Z6288,Z1443,Z1443⟩,Z2381,Z3323⟩,⟨⟨(R Z536 u12 12),(R (R Z5363 u20 20) u84 84),(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u93 Z1592 93),Z6548,(R u93 Z1592 93),(R u93 Z1592 93)⟩,(R (R Z2675 u114 114) u120 120),Z3632⟩,⟨⟨(R (R (R Z933 u81 81) u84 84) u114 114),Z5741,(R (R (R Z933 u81 81) u84 84) u114 114),(R (R (R Z933 u81 81) u84 84) u114 114)⟩,⟨Z1924,(R Z6708 u64 64),Z1924,Z1924⟩,Z2962,(R (R Z4751 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4856 u8 8) u72 72),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1335,Z6138,Z1335,Z1335⟩,⟨Z2209,Z7542,Z2209,Z2209⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨Z300,Z5216,Z300,Z300⟩,⟨(R u93 Z1486 93),Z6384,(R u93 Z1486 93),(R u93 Z1486 93)⟩,(R u109 Z2421 109),Z3382⟩,⟨⟨(R u80 (R u76 Z596 76) 80),(R (R Z5401 u20 20) u84 84),(R u80 (R u76 Z596 76) 80),(R u80 (R u76 Z596 76) 80)⟩,⟨(R Z1736 u33 33),(R Z6584 u99 99),(R Z1736 u33 33),(R Z1736 u33 33)⟩,(R u56 Z2749 56),Z3719⟩,⟨⟨(R u93 Z1070 93),Z5958,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1969,Z6887,Z1969,Z1969⟩,(R Z2997 u114 114),(R (R Z4771 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z4887 u8 8) u72 72),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1359,(R Z6198 u99 99),Z1359,Z1359⟩,⟨(R u44 Z2254 44),Z7725,(R u44 Z2254 44),(R u44 Z2254 44)⟩,(R Z3235 u64 64)⟩,⟨⟨(R u65 Z441 65),Z5266,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u29 Z1505 29),Z6426,(R u29 Z1505 29),(R u29 Z1505 29)⟩,(R u113 Z2512 113),Z3465⟩,⟨⟨(R Z692 u16 16),Z5447,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u44 Z1823 44),Z6622,(R u44 Z1823 44),(R u44 Z1823 44)⟩,(R u39 Z2807 39),Z3764⟩,⟨⟨(R Z1142 u88 88),Z6006,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u39 Z1998 39),(R Z7106 u64 64),(R u39 Z1998 39),(R u39 Z1998 39)⟩,Z3032,(R (R (R (R Z4789 u8 8) u20 20) u72 72) u84 84)⟩⟩,⟨⟨⟨(R u76 Z176 76),(R (R Z5076 u20 20) u84 84),(R u76 Z176 76),(R u76 Z176 76)⟩,⟨Z1406,Z6242,Z1406,Z1406⟩,⟨(R u109 Z2321 109),(R (R Z7793 u64 64) u99 99),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3296⟩,⟨⟨(R u76 Z498 76),(R (R Z5325 u20 20) u84 84),(R u76 Z498 76),(R u76 Z498 76)⟩,⟨(R u29 Z1554 29),Z6504,(R u29 Z1554 29),(R u29 Z1554 29)⟩,(R u49 Z2579 49),Z3574⟩,⟨⟨(R u80 (R u76 Z809 76) 80),Z5498,(R u80 (R u76 Z809 76) 80),(R u80 (R u76 Z809 76) 80)⟩,⟨Z1856,Z6680,Z1856,Z1856⟩,(R u56 (R u24 Z2856 24) 56),Z3866⟩,⟨⟨Z1194,Z6046,Z1194,Z1194⟩,⟨Z2083,(R Z7331 u64 64),Z2083,Z2083⟩,Z3051,(R (R Z4810 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R (R Z4836 u8 8) u72 72),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u93 Z1299 93),Z6102,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R Z2184 u108 108),Z7514,(R Z2184 u108 108),(R Z2184 u108 108)⟩,(R Z3101 u108 108)⟩,⟨⟨Z282,(R (R Z5194 u20 20) u84 84),Z282,Z282⟩,⟨(R u76 Z1451 76),(R Z6292 u64 64),(R u76 Z1451 76),(R u76 Z1451 76)⟩,(R u45 Z2385 45),Z3335⟩,⟨⟨(R u76 Z543 76),(R (R Z5376 u20 20) u84 84),(R u76 Z543 76),(R u76 Z543 76)⟩,⟨Z1604,Z6556,Z1604,Z1604⟩,(R (R (R Z2680 u84 84) u114 114) u120 120),Z3639⟩,⟨⟨(R (R Z960 u17 17) u20 20),Z5840,(R (R Z960 u17 17) u20 20),(R (R Z960 u17 17) u20 20)⟩,⟨Z1943,Z6798,Z1943,Z1943⟩,Z2975,(R (R Z4755 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4861 u8 8) u72 72),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1344,Z6154,Z1344,Z1344⟩,⟨(R (R Z2237 u99 99) u108 108),Z7559,(R (R Z2237 u99 99) u108 108),(R (R Z2237 u99 99) u108 108)⟩,(R (R Z3181 u46 46) u64 64)⟩,⟨⟨(R Z321 u8 8),Z5226,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R u93 Z1490 93),Z6392,(R u93 Z1490 93),(R u93 Z1490 93)⟩,(R u44 Z2440 44),Z3427⟩,⟨⟨(R u80 (R u76 Z603 76) 80),(R (R Z5409 u20 20) u84 84),(R u80 (R u76 Z603 76) 80),(R u80 (R u76 Z603 76) 80)⟩,⟨Z1756,(R Z6592 u99 99),Z1756,Z1756⟩,Z2769,Z3730⟩,⟨⟨(R u93 Z1083 93),Z5974,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1974,Z7039,Z1974,Z1974⟩,Z3005,(R (R Z4775 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4901 u8 8) u72 72),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1369,Z6210,Z1369,Z1369⟩,⟨(R u44 (R Z2267 u12 12) 44),Z7742,(R u44 (R Z2267 u12 12) 44),(R u44 (R Z2267 u12 12) 44)⟩,Z3244⟩,⟨⟨Z455,Z5295,Z455,Z455⟩,⟨(R u29 Z1509 29),Z6436,(R u29 Z1509 29),(R u29 Z1509 29)⟩,(R u49 Z2525 49),Z3491⟩,⟨⟨(R u80 Z708 80),Z5458,(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u44 Z1827 44),Z6656,(R u44 Z1827 44),(R u44 Z1827 44)⟩,(R Z2835 u120 120),Z3794⟩,⟨⟨Z1146,Z6014,Z1146,Z1146⟩,⟨(R u56 (R u39 Z2033 39) 56),(R Z7187 u64 64),(R u56 (R u39 Z2033 39) 56),(R u56 (R u39 Z2033 39) 56)⟩,Z3037,(R (R (R (R Z4794 u8 8) u20 20) u72 72) u84 84)⟩⟩,⟨⟨⟨(R u1 Z200 1),(R (R Z5085 u20 20) u84 84),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1410,Z6256,Z1410,Z1410⟩,⟨(R u109 Z2325 109),Z7803,(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3306⟩,⟨⟨Z502,(R (R Z5329 u20 20) u84 84),Z502,Z502⟩,⟨(R u29 Z1564 29),Z6518,(R u29 Z1564 29),(R u29 Z1564 29)⟩,(R u49 Z2590 49),Z3585⟩,⟨⟨(R u80 (R u76 Z816 76) 80),Z5566,(R u80 (R u76 Z816 76) 80),(R u80 (R u76 Z816 76) 80)⟩,⟨(R (R Z1865 u99 99) u108 108),Z6684,(R (R Z1865 u99 99) u108 108),(R (R Z1865 u99 99) u108 108)⟩,(R u49 Z2895 49),Z3875⟩,⟨⟨(R Z1198 u88 88),Z6060,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u109 Z2116 109),(R Z7364 u99 99),(R u109 Z2116 109),(R u109 Z2116 109)⟩,Z3061,(R (R Z4814 u8 8) u72 72)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25849 ok25849)
