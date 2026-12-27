import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s40160 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 3309867) (lf 127553281785876) (lf 548869)) (node (lf 84122707067016) (lf 13087703092) (lf 84122707067016) (lf 84122707067016)) (node (lf 499741) (lf 7822203200455068467230) (lf 499741) (lf 499741)) (node (lf 15101321431) (lf 11007123492) (lf 15101321431) (lf 15101321431))) (node (node (lf 40133852274697) (lf 3539291) (lf 13959299128) (lf 40133852274697)) (node (lf 3825606695) (lf 17046683715) (lf 3825606695) (lf 3825606695)) (node (lf 1026937276495052932) (lf 117659287601196) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16443547845) (lf 882802294390292528) (lf 16443547845) (lf 16443547845))) (node (node (lf 96216999387275) (lf 783705503086960656) (lf 891802892078989348) (lf 96216999387275)) (node (lf 26941189349415) (lf 109960827043856) (lf 26941189349415) (lf 26941189349415)) (node (lf 44535388872717) (lf 7896161332227578953792) (lf 44535388872717) (lf 44535388872717)) (node (lf 7986896947) (lf 5534689829625983565832) (lf 7986896947) (lf 7986896947))) (node (node (lf 83418980840614172431630340) (lf 10469269532) (lf 140751447654456) (lf 83418980840614172431630340)) (node (lf 31339638464533) (lf 6641539521041959993372) (lf 31339638464533) (lf 31339638464533)) (node (lf 9003002017000365523092) (lf 1130537656016338952) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 9408965512754617893054) (lf 1062924286098604040) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 1597575) (lf 3375425) (lf 127553416003606) (lf 1597575)) (node (lf 846763051944411276) (lf 1144019866924638272) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 12953575599) (lf 8265006123018195828766) (lf 12953575599) (lf 12953575599)) (node (lf 193520556769360) (lf 720923) (lf 193520556769360) (lf 193520556769360))) (node (node (lf 900803498022609028) (lf 3211625) (lf 13288276038) (lf 900803498022609028)) (node (lf 10920724719606016802824) (lf 6641530507245635469328) (lf 10920724719606016802824) (lf 10920724719606016802824)) (node (lf 57729259987013) (lf 7822320302841473335342) (lf 57729259987013) (lf 57729259987013)) (node (lf 16040911047) (lf 10402594872) (lf 16040911047) (lf 16040911047))) (node (node (lf 1187857) (lf 9664225296) (lf 1044926379994841126) (lf 1187857)) (node (lf 131403519221903) (lf 7379400274593406222360) (lf 131403519221903) (lf 131403519221903)) (node (lf 14966907023) (lf 9371900862525073948744) (lf 14966907023) (lf 14966907023)) (node (lf 16443547861) (lf 114358336749576) (lf 16443547861) (lf 16443547861))) (node (node (lf 117110136283269) (lf 954849988058832926) (lf 140750642413636) (lf 117110136283269)) (node (lf 9002857884217955877012) (lf 9371720694350722990108) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 999917328870719638) (lf 1130511268005314572) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 3350935) (lf 129751768203276) (lf 3350935) (lf 3350935)))) (node (node (node (lf 9463472261) (lf 3293511) (lf 96768029491236) (lf 9463472261)) (node (lf 303139) (lf 117653516156995) (lf 303139) (lf 303139)) (node (lf 141300197744817) (lf 123155906297886) (lf 141300197744817) (lf 141300197744817)) (node (lf 942147) (lf 1130494776941264932) (lf 942147) (lf 942147))) (node (node (lf 15944059559941) (lf 3178869) (lf 129757942218856) (lf 15944059559941)) (node (lf 59926403964941) (lf 9371657637358869921808) (lf 59926403964941) (lf 59926403964941)) (node (lf 57729796874249) (lf 864790089602433076) (lf 57729796874249) (lf 57729796874249)) (node (lf 15906726091) (lf 138001863344196) (lf 15906726091) (lf 15906726091))) (node (node (lf 114908697059469) (lf 83567984271384) (lf 140748629147686) (lf 114908697059469)) (node (lf 3288719377) (lf 94568200896536) (lf 3288719377) (lf 3288719377)) (node (lf 15101206673) (lf 123159664394326) (lf 15101206673) (lf 15101206673)) (node (lf 2089207) (lf 7231871349203642138632) (lf 2089207) (lf 2089207))) (node (node (lf 87421443301511) (lf 107213927055404) (lf 1153051260938453072) (lf 87421443301511)) (node (lf 516157) (lf 864776895462899740) (lf 516157) (lf 516157)) (node (lf 12691760790363645214744) (lf 16845488142) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 3293455) (lf 8707800028486463782924) (lf 3293455) (lf 3293455)))) (node (node (node (lf 2617434119) (lf 3375445) (lf 129753513033766) (lf 2617434119)) (node (lf 125906229436549) (lf 1144030864524427348) (lf 125906229436549) (lf 125906229436549)) (node (lf 1613893) (lf 7822284272944942678060) (lf 1613893) (lf 1613893)) (node (lf 1990819) (lf 792724804284579878) (lf 1990819) (lf 1990819))) (node (node (lf 6346382602072256233604) (lf 3391869) (lf 1153012775078117412) (lf 6346382602072256233604)) (node (lf 130303739125901) (lf 95667175669776) (lf 130303739125901) (lf 130303739125901)) (node (lf 1044945627757707400) (lf 8265096207105371308084) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 15906668716) (lf 138002668650576) (lf 15906668716) (lf 15906668716))) (node (node (lf 3422740499) (lf 878288799225069596) (lf 936845485422542896) (lf 3422740499)) (node (lf 3557187603) (lf 105563317338136) (lf 3557187603) (lf 3557187603)) (node (lf 46734814781461) (lf 792718755695558664) (lf 46734814781461) (lf 46734814781461)) (node (lf 2056435) (lf 7305793433487435923464) (lf 2056435) (lf 2056435))) (node (node (lf 31337759301653) (lf 1144021519413788718) (lf 31337759301653) (lf 31337759301653)) (node (lf 1466523) (lf 116558702215196) (lf 1466523) (lf 1466523)) (node (lf 2056403) (lf 85222083723284) (lf 2056403) (lf 2056403)) (node (lf 3375389) (lf 78071231610894) (lf 3375389) (lf 3375389))))) (node (node (node (node (lf 548875) (lf 3457327) (lf 17181081620) (lf 548875)) (node (lf 253979) (lf 954868685058244672) (lf 253979) (lf 253979)) (node (lf 12685058221) (lf 9371729702649489375262) (lf 12685058221) (lf 12685058221)) (node (lf 1827031) (lf 11811553307) (lf 1827031) (lf 1827031))) (node (node (lf 84122371432583) (lf 3440993) (lf 16375513144) (lf 84122371432583)) (node (lf 7046897703) (lf 6346364587667236257808) (lf 7046897703) (lf 7046897703)) (node (lf 12027736542807803314182) (lf 139649520484396) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 7047274567) (lf 138000521166896) (lf 7047274567) (lf 7047274567))) (node (node (lf 9731956871) (lf 810727102260609040) (lf 1044925280483475492) (lf 9731956871)) (node (lf 61026184060943) (lf 1143993478645645328) (lf 61026184060943) (lf 61026184060943)) (node (lf 12249124497688531386380) (lf 8265105220901695832128) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 16577880275) (lf 82472499068936) (lf 16577880275) (lf 16577880275))) (node (node (lf 99516339626131) (lf 1144003926019784732) (lf 140753326932024) (lf 99516339626131)) (node (lf 93089501971846011145191444) (lf 8264852999531353325596) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 48934106587159) (lf 140754333794312) (lf 48934106587159) (lf 48934106587159)) (node (lf 17248821441) (lf 78074720927756) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 1335443) (lf 3506497) (lf 17181098006) (lf 1335443)) (node (lf 8117414155484147122316) (lf 954873085252239432) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1564831) (lf 7896107270340352737310) (lf 1564831) (lf 1564831)) (node (lf 123709958095056) (lf 16846225512) (lf 123709958095056) (lf 123709958095056))) (node (node (lf 5033271307) (lf 3244397) (lf 135253218738246) (lf 5033271307)) (node (lf 7181017131) (lf 7822122127965194256400) (lf 7181017131) (lf 7181017131)) (node (lf 44535120453641) (lf 963865983540887598) (lf 44535120453641) (lf 44535120453641)) (node (lf 15503777959) (lf 138004547862584) (lf 15503777959) (lf 15503777959))) (node (node (lf 26939175854089) (lf 1144021517400522768) (lf 882796792335859750) (lf 26939175854089)) (node (lf 131403384938639) (lf 9371648634557661675544) (lf 131403384938639) (lf 131403384938639)) (node (lf 1071971074081079438) (lf 139651399532616) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 2023543) (lf 135249057988616) (lf 2023543) (lf 2023543))) (node (node (lf 7822230218758660702340) (lf 10940039198) (lf 8560226107782356140102) (lf 7822230218758660702340)) (node (lf 12819161239) (lf 8264925057125391384604) (lf 12819161239) (lf 12819161239)) (node (lf 9076798001593970114710) (lf 85221547114508) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3514795) (lf 7305649320498383061004) (lf 3514795) (lf 3514795)))) (node (node (node (lf 10000375941) (lf 3162443) (lf 11006574628) (lf 10000375941)) (node (lf 1351843) (lf 622659) (lf 1351843) (lf 1351843)) (node (lf 140750441922748) (lf 8264925065921484406828) (lf 140750441922748) (lf 140750441922748)) (node (lf 1925349) (lf 137999715598372) (lf 1925349) (lf 1925349))) (node (node (lf 24740957888517) (lf 3309941) (lf 135255768875116) (lf 24740957888517)) (node (lf 59926403915789) (lf 7379472327789397770256) (lf 59926403915789) (lf 59926403915789)) (node (lf 114912455614661) (lf 105565196386356) (lf 114912455614661) (lf 114912455614661)) (node (lf 1941613) (lf 1071964473856475204) (lf 1941613) (lf 1941613))) (node (node (lf 97316510998665) (lf 954846689523949592) (lf 96762929283120) (lf 97316510998665)) (node (lf 35737416605713) (lf 7895990173451506008088) (lf 35737416605713) (lf 35737416605713)) (node (lf 5839167571) (lf 698134917183275016) (lf 5839167571) (lf 5839167571)) (node (lf 17114783987) (lf 8707610875103090622472) (lf 17114783987) (lf 17114783987))) (node (node (lf 118207768879239) (lf 11543085091) (lf 1153051262549065832) (lf 118207768879239)) (node (lf 417835) (lf 105563585773596) (lf 417835) (lf 417835)) (node (lf 778315) (lf 1130512367651176462) (lf 778315) (lf 778315)) (node (lf 3457297) (lf 1153051256375050252) (lf 3457297) (lf 3457297)))) (node (node (node (lf 10134560903) (lf 3359063) (lf 11811618864) (lf 10134560903)) (node (lf 1026919682161262724) (lf 14362001443) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 97926681115943860034904130) (lf 9371810775139363586092) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 7047258181) (lf 882796796832153638) (lf 7047258181) (lf 7047258181))) (node (node (lf 774704907278172292) (lf 3506557) (lf 882795691481956388) (lf 774704907278172292)) (node (lf 103915728511117) (lf 7822230214356251344912) (lf 103915728511117) (lf 103915728511117)) (node (lf 7181279307) (lf 123157382692916) (lf 7181279307) (lf 7181279307)) (node (lf 1648378493627318318) (lf 138004547862616) (lf 1648378493627318318) (lf 1648378493627318318))) (node (node (lf 14161207443) (lf 878300893853155356) (lf 1062946276331159600) (lf 14161207443)) (node (lf 12148170899) (lf 9371846792941266337816) (lf 12148170899) (lf 12148170899)) (node (lf 64327135043605) (lf 882790748243132424) (lf 64327135043605) (lf 64327135043605)) (node (lf 208914994790460) (lf 8707745983091911983112) (lf 208914994790460) (lf 208914994790460))) (node (node (lf 48932092846103) (lf 900818886352986164) (lf 48932092846103) (lf 48932092846103)) (node (lf 2056347) (lf 123155772080156) (lf 2056347) (lf 2056347)) (node (lf 9224371956932425629850) (lf 1130531059751780372) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3490077) (lf 936826793724870670) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 1106053) (lf 3424565) (lf 936830092259754004) (lf 1106053)) (node (lf 1269899) (lf 963877535526600768) (lf 1269899) (lf 1269899)) (node (lf 1564735) (lf 7822230222052832739358) (lf 1564735) (lf 1564735)) (node (lf 1826975) (lf 2056248) (lf 1826975) (lf 1826975))) (node (node (lf 110510650499205) (lf 3539297) (lf 114362363281476) (lf 110510650499205)) (node (lf 7046832165) (lf 684626313297985552) (lf 7046832165) (lf 7046832165)) (node (lf 13490512007) (lf 98967723868206) (lf 13490512007) (lf 13490512007)) (node (lf 7986798663) (lf 1130533260654116912) (lf 7986798663) (lf 7986798663))) (node (node (lf 96217938911371) (lf 79169938022416) (lf 9003074047650059616292) (lf 96217938911371)) (node (lf 91277957943850287122169894) (lf 117657408552976) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 16040730827) (lf 139650862661696) (lf 16040730827) (lf 16040730827)) (node (lf 7852679221) (lf 8707538817509052563464) (lf 7852679221) (lf 7852679221))) (node (node (lf 99516339658901) (lf 774706001822973982) (lf 8707755023276515573828) (lf 99516339658901)) (node (lf 134702322573477) (lf 6641602571436743295004) (lf 134702322573477) (lf 134702322573477)) (node (lf 65426781003799) (lf 738675560435449868) (lf 65426781003799) (lf 65426781003799)) (node (lf 3195139) (lf 90169349013516) (lf 3195139) (lf 3195139)))) (node (node (node (lf 872488965) (lf 3195205) (lf 140747555143702) (lf 872488965)) (node (lf 10551960982613777399830) (lf 13422362691) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 17114325151) (lf 10603823134) (lf 17114325151) (lf 17114325151)) (node (lf 140752589652176) (lf 15973179502) (lf 140752589652176) (lf 140752589652176))) (node (node (lf 13624254603) (lf 3162479) (lf 129756331606096) (lf 13624254603)) (node (lf 11611234443) (lf 6420178585559972954128) (lf 11611234443) (lf 11611234443)) (node (lf 48933703852101) (lf 116559910174766) (lf 48933703852101) (lf 48933703852101)) (node (lf 15638257865) (lf 138005219033144) (lf 15638257865) (lf 15638257865))) (node (node (lf 44531361882121) (lf 774708756306296856) (lf 891803991590617126) (lf 44531361882121)) (node (lf 8781505959783715651726) (lf 7084261376612771282968) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1712209) (lf 14362001484) (lf 1712209) (lf 1712209)) (node (lf 1684415537856004182) (lf 7231862342004387381256) (lf 1684415537856004182) (lf 1684415537856004182))) (node (node (lf 47830836387863) (lf 1144001175226966046) (lf 1062958370959065158) (lf 47830836387863)) (node (lf 135252682358934) (lf 7379508363183486566428) (lf 135252682358934) (lf 135252682358934)) (node (lf 53332287348809) (lf 1062934733606715404) (lf 53332287348809) (lf 53332287348809)) (node (lf 3260681) (lf 7305703363693911605260) (lf 3260681) (lf 3260681)))) (node (node (node (lf 13221666949) (lf 3440973) (lf 135250937036836) (lf 13221666949)) (node (lf 1351717) (lf 963886874261880899) (lf 1351717) (lf 1351717)) (node (lf 565315) (lf 7379508371979579588652) (lf 565315) (lf 565315)) (node (lf 1925351) (lf 1130512369127571492) (lf 1925351) (lf 1925351))) (node (node (lf 81000834017446539126980612) (lf 3252619) (lf 17181868148) (lf 81000834017446539126980612)) (node (lf 90673421238059478307651596) (lf 94567664025616) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 114912455614601) (lf 7896107282434980642868) (lf 114912455614601) (lf 114912455614601)) (node (lf 7315693613) (lf 1130517868967493702) (lf 7315693613) (lf 7315693613))) (node (node (lf 792713258540826760) (lf 1008913529116033048) (lf 7305793455477668479024) (lf 792713258540826760)) (node (lf 106114751783057) (lf 7379508360984463310872) (lf 106114751783057) (lf 106114751783057)) (node (lf 16309199059) (lf 698140414741495816) (lf 16309199059) (lf 16309199059)) (node (lf 17249001705) (lf 8560081958509419560968) (lf 17249001705) (lf 17249001705))) (node (node (lf 14429642899) (lf 95662612267043) (lf 14429642899) (lf 14429642899)) (node (lf 1548459) (lf 7896107269240841109532) (lf 1548459) (lf 1548459)) (node (lf 1810635) (lf 1071941932995690510) (lf 1810635) (lf 1810635)) (node (lf 3195157) (lf 135249460641806) (lf 3195157) (lf 3195157)))) (node (node (node (lf 11208351879) (lf 3211609) (lf 11811881008) (lf 11208351879)) (node (lf 11745419399) (lf 1144031961552699459) (lf 11745419399) (lf 11745419399)) (node (lf 97926681115943859833552900) (lf 109962706092076) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 6778560549) (lf 1044926383417786406) (lf 6778560549) (lf 6778560549))) (node (node (lf 17043571204103) (lf 3408255) (lf 1098968476816965668) (lf 17043571204103)) (node (lf 130304812884109) (lf 7379562399781945344016) (lf 130304812884109) (lf 130304812884109)) (node (lf 1663115) (lf 8265042170506912530496) (lf 1663115) (lf 1663115)) (node (lf 17114718439) (lf 1130537662458789992) (lf 17114718439) (lf 17114718439))) (node (node (lf 46731190509587) (lf 900827138327379996) (lf 107758045659192) (lf 46731190509587)) (node (lf 16308920467) (lf 116558433779736) (lf 16308920467) (lf 16308920467)) (node (lf 12544308434414017740820) (lf 936833943771676680) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 1720444884026638398) (lf 8560181037701221892104) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 48932092846089) (lf 954862082686738484) (lf 48932092846089) (lf 48932092846089)) (node (lf 4362575917) (lf 6641602572536254922782) (lf 4362575917) (lf 4362575917)) (node (lf 123160135106716) (lf 1130537656821645332) (lf 123160135106716) (lf 123160135106716)) (node (lf 3473695) (lf 675621313871790100) (lf 3473695) (lf 3473695))))) (node (node (node (node (lf 1597573) (lf 3473723) (lf 107762206408726) (lf 1597573)) (node (lf 1279055281468424212) (lf 12886237248) (lf 1279055281468424212) (lf 1279055281468424212)) (node (lf 4228243487) (lf 9371756724247253647390) (lf 4228243487) (lf 4228243487)) (node (lf 1585320401457315920) (lf 13288128539) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 7379382255801213173892) (lf 3260771) (lf 134153572876356) (lf 7379382255801213173892)) (node (lf 3825606665) (lf 9371630615761105649680) (lf 3825606665) (lf 3825606665)) (node (lf 8486466154191170060422) (lf 8265006131814288850990) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16577798375) (lf 107762541953080) (lf 16577798375) (lf 16577798375))) (node (node (lf 10671480967) (lf 1008885487811190800) (lf 792724799788285990) (lf 10671480967)) (node (lf 105015240155303) (lf 5829873772398985314328) (lf 105015240155303) (lf 105015240155303)) (node (lf 16040730767) (lf 13422395464) (lf 16040730767) (lf 16040730767)) (node (lf 13724904574675183108148) (lf 96766150443016) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 117110136316053) (lf 878307491057238046) (lf 8707800059272789360708) (lf 117110136316053)) (node (lf 846776247694688404) (lf 7822194192156302082076) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 135804116164807) (lf 1130500272888872972) (lf 135804116164807) (lf 135804116164807)) (node (lf 3285391) (lf 107761535320076) (lf 3285391) (lf 3285391)))) (node (node (node (lf 2483134469) (lf 3162439) (lf 1062931982679998486) (lf 2483134469)) (node (lf 999886538786652302) (lf 116553870311459) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 1441187619047702584) (lf 116558836432926) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 827427) (lf 16846340214) (lf 827427) (lf 827427))) (node (node (lf 1155085) (lf 3285391) (lf 15838576728) (lf 1155085)) (node (lf 8633859947400709554314) (lf 711647911062257680) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 48933166948361) (lf 123156980039726) (lf 48933166948361) (lf 48933166948361)) (node (lf 7315742795) (lf 1130512371275055172) (lf 7315742795) (lf 7315742795))) (node (node (lf 10035389090457605750792) (lf 864774695835664408) (lf 8560226090190170095654) (lf 10035389090457605750792)) (node (lf 3288719405) (lf 9371657641756916432920) (lf 3288719405) (lf 3288719405)) (node (lf 53331750363153) (lf 117661971955796) (lf 53331750363153) (lf 53331750363153)) (node (lf 16577880279) (lf 9002749773083725561864) (lf 16577880279) (lf 16577880279))) (node (node (lf 10256777027746147745798) (lf 900827139401121836) (lf 1062963868517204048) (lf 10256777027746147745798)) (node (lf 4362543157) (lf 8264952078723155656732) (lf 4362543157) (lf 4362543157)) (node (lf 53332287332377) (lf 140747891376140) (lf 53332287332377) (lf 53332287332377)) (node (lf 3293453) (lf 140746884055052) (lf 3293453) (lf 3293453)))) (node (node (node (lf 4764803079) (lf 3178833) (lf 107763280150566) (lf 4764803079)) (node (lf 88255274414894044026257412) (lf 14227767331) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1614019) (lf 8264952087519248678956) (lf 1614019) (lf 1614019)) (node (lf 1990891) (lf 1130533259848810532) (lf 1990891) (lf 1990891))) (node (node (lf 86321394720901) (lf 3449251) (lf 747687704002871332) (lf 86321394720901)) (node (lf 97318390292621) (lf 7379481334988652527632) (lf 97318390292621) (lf 97318390292621)) (node (lf 128106595131529) (lf 1008905279020564532) (lf 128106595131529) (lf 128106595131529)) (node (lf 130307833233580) (lf 1130533262130511942) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 936845489248256136) (lf 1144003925751349272) (lf 7674737344151785357360) (lf 936845489248256136)) (node (lf 864788446912544912) (lf 864774696439644184) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 16309182611) (lf 738675560167014408) (lf 16309182611) (lf 16309182611)) (node (lf 16510779624) (lf 1044909887320424456) (lf 16510779624) (lf 16510779624))) (node (node (lf 14429642887) (lf 1008901980485607470) (lf 14429642887) (lf 14429642887)) (node (lf 1564843) (lf 1008892084881031196) (lf 1564843) (lf 1564843)) (node (lf 1827019) (lf 16845537300) (lf 1827019) (lf 1827019)) (node (lf 3211543) (lf 747675609374965774) (lf 3211543) (lf 3211543)))) (node (node (node (lf 13356032135) (lf 3391835) (lf 135251742343216) (lf 13356032135)) (node (lf 3288653861) (lf 15033172035) (lf 3288653861) (lf 3288653861)) (node (lf 1026937276696404162) (lf 1144008871808434220) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 15638241445) (lf 1130537658029604902) (lf 15638241445) (lf 15638241445))) (node (node (lf 9961448974183116652550) (lf 878285499884830736) (lf 8560172045895129923620) (lf 9961448974183116652550)) (node (lf 8707709976289488486540) (lf 105562780467216) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 59928551710789) (lf 963875879145537600) (lf 59928551710789) (lf 59928551710789)) (node (lf 1990771) (lf 1108016360619688046) (lf 1990771) (lf 1990771))) (node (node (lf 29139004465157) (lf 954852741669879836) (lf 1062958370958917688) (lf 29139004465157)) (node (lf 64325255864371) (lf 123155503644696) (lf 64325255864371) (lf 64325255864371)) (node (lf 1098999269653364932) (lf 1130531058946473992) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 9445881521099734106334) (lf 936823495189987336) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 84122774184073) (lf 1008913530995081268) (lf 84122774184073) (lf 84122774184073)) (node (lf 4094074909) (lf 94568603549726) (lf 4094074909) (lf 4094074909)) (node (lf 6510338079) (lf 1130511268676403222) (lf 6510338079) (lf 6510338079)) (node (lf 3309861) (lf 107762072190996) (lf 3309861) (lf 3309861)))))) (node (node (node (node (node (lf 90119) (lf 3391789) (lf 129752305074196) (lf 90119)) (node (lf 10268885128) (lf 1144013272338382900) (lf 10268885128) (lf 10268885128)) (node (lf 12953559221) (lf 7895990176750040891422) (lf 12953559221) (lf 12953559221)) (node (lf 1843423) (lf 16845668388) (lf 1843423) (lf 1843423))) (node (node (lf 4899086345) (lf 3318163) (lf 720952) (lf 4899086345)) (node (lf 3288653833) (lf 17047249022) (lf 3288653833) (lf 3288653833)) (node (lf 1630279) (lf 9371909854331165917228) (lf 1630279) (lf 1630279)) (node (lf 16443547813) (lf 1130511270421233712) (lf 16443547813) (lf 16443547813))) (node (node (lf 9731956875) (lf 783705504496336912) (lf 8707755005684329529380) (lf 9731956875)) (node (lf 26941189349391) (lf 9371846788543219826704) (lf 26941189349391) (lf 26941189349391)) (node (lf 59928820162573) (lf 8265096213702441074752) (lf 59928820162573) (lf 59928820162573)) (node (lf 16577896691) (lf 81372987424776) (lf 16577896691) (lf 16577896691))) (node (node (lf 86321931657363) (lf 10940022812) (lf 129749620555832) (lf 86321931657363)) (node (lf 64325255864357) (lf 7084261378811794538524) (lf 64325255864357) (lf 64325255864357)) (node (lf 1098999269653250196) (lf 1107970729612066824) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 17249067233) (lf 140746615881736) (lf 17249067233) (lf 17249067233)))) (node (node (node (lf 1204363) (lf 3408193) (lf 129752439291926) (lf 1204363)) (node (lf 990878240020267148) (lf 1144021520621748288) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 12953575583) (lf 105563719991326) (lf 12953575583) (lf 12953575583)) (node (lf 141302345490641) (lf 1269848) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 1138699) (lf 3309929) (lf 127556637229126) (lf 1138699)) (node (lf 10920940896786848202788) (lf 7084252365015470014480) (lf 10920940896786848202788) (lf 10920940896786848202788)) (node (lf 40136939708425) (lf 7896107279136445759534) (lf 40136939708425) (lf 40136939708425)) (node (lf 16040911015) (lf 16845045816) (lf 16040911015) (lf 16040911015))) (node (node (lf 9346855575561) (lf 13087408144) (lf 1062940778772758566) (lf 9346855575561)) (node (lf 96218744414351) (lf 702645109854011416) (lf 96218744414351) (lf 96218744414351)) (node (lf 16040648847) (lf 8265105225299742343240) (lf 16040648847) (lf 16040648847)) (node (lf 16443547829) (lf 9127526408) (lf 16443547829) (lf 16443547829))) (node (node (lf 6641530511650192507012) (lf 963859941058854942) (lf 1153051260133146692) (lf 6641530511650192507012)) (node (lf 1098981675319459988) (lf 7084333436405832597532) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 1108007568553951382) (lf 891797947766325260) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3416479) (lf 134149814779916) (lf 3416479) (lf 3416479)))) (node (node (node (lf 10000343173) (lf 3342663) (lf 11006312484) (lf 10000343173)) (node (lf 319523) (lf 117660831105100) (lf 319523) (lf 319523)) (node (lf 141300197728433) (lf 139648580960286) (lf 141300197728433) (lf 141300197728433)) (node (lf 548899) (lf 792723704772952100) (lf 548899) (lf 548899))) (node (node (lf 24740957921293) (lf 3195253) (lf 134155988795496) (lf 24740957921293)) (node (lf 26941055082509) (lf 6420241635954756255760) (lf 26941055082509) (lf 26941055082509)) (node (lf 57730333745161) (lf 7822284277342989189172) (lf 57730333745161) (lf 57730333745161)) (node (lf 15906726059) (lf 1044942876092203076) (lf 15906726059) (lf 15906726059))) (node (node (lf 97316511015049) (lf 83567984533528) (lf 1153049059096592422) (lf 97316511015049)) (node (lf 35737416622097) (lf 9371720692151699734552) (lf 35737416622097) (lf 35737416622097)) (node (lf 123709085524113) (lf 9371954913417183887446) (lf 123709085524113) (lf 123709085524113)) (node (lf 16577781975) (lf 7674593206973476683784) (lf 16577781975) (lf 16577781975))) (node (node (lf 10671562903) (lf 954857684640038947) (lf 1153055658985029712) (lf 10671562903)) (node (lf 499755) (lf 7822284264148849655836) (lf 499755) (lf 499755)) (node (lf 12691792317210438467608) (lf 85221681070094) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 3326223) (lf 1062926485121859596) (lf 3326223) (lf 3326223)))) (node (node (node (lf 4764917767) (lf 3391829) (lf 134151559610406) (lf 4764917767)) (node (lf 810742502000967812) (lf 1144030862041055299) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 46734412161093) (lf 7896071249239915102252) (lf 46734412161093) (lf 46734412161093)) (node (lf 8929278100447367282850) (lf 1130500274633703462) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 702640716170477700) (lf 3416479) (lf 792723698129174564) (lf 702640716170477700)) (node (lf 103915728511141) (lf 9371729694952907980816) (lf 103915728511141) (lf 103915728511141)) (node (lf 1044949476249747592) (lf 116560312827956) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 1957999) (lf 1044949473161969744) (lf 1957999) (lf 1957999))) (node (node (lf 5570224147) (lf 774708756574732316) (lf 8560226095687728234544) (lf 5570224147)) (node (lf 7717953587) (lf 9371810764144247308312) (lf 7717953587) (lf 7717953587)) (node (lf 64327403610181) (lf 1130500272620437512) (lf 64327403610181) (lf 64327403610181)) (node (lf 2056427) (lf 7674728314962298044424) (lf 2056427) (lf 2056427))) (node (node (lf 48929945346069) (lf 864790095440904244) (lf 48929945346069) (lf 48929945346069)) (node (lf 2056371) (lf 8265105201110486532124) (lf 2056371) (lf 2056371)) (node (lf 1728667) (lf 137998641856532) (lf 1728667) (lf 1728667)) (node (lf 3391773) (lf 140747018272782) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 286739) (lf 3195187) (lf 8707601874500905631764) (lf 286739)) (node (lf 1286299) (lf 954868679756505152) (lf 1286299) (lf 1286299)) (node (lf 12685058205) (lf 7084360459103108497438) (lf 12685058205) (lf 12685058205)) (node (lf 17114587351) (lf 11812429872) (lf 17114587351) (lf 17114587351))) (node (node (lf 110510650499207) (lf 3473761) (lf 16509747256) (lf 110510650499207)) (node (lf 7046750217) (lf 6641512492847125954576) (lf 7046750217) (lf 7046750217)) (node (lf 98531217821732469624815622) (lf 7084360467899201519662) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7047274535) (lf 1044931880975925296) (lf 7047274535) (lf 7047274535))) (node (node (lf 96217938927759) (lf 864780748316999696) (lf 1062939679261392932) (lf 96217938927759)) (node (lf 61026049810447) (lf 8265096187314162008080) (lf 61026049810447) (lf 61026049810447)) (node (lf 12249124496039062568972) (lf 117660629778496) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 9224480056519836713138) (lf 675614714654539784) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 117108525670547) (lf 1144000075715338268) (lf 140753863868472) (lf 117108525670547)) (node (lf 93091568025198314593337364) (lf 86871887822876) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 65426915254343) (lf 698139315498287116) (lf 65426915254343) (lf 65426915254343)) (node (lf 141304291655872) (lf 81373255860236) (lf 141304291655872) (lf 141304291655872)))) (node (node (node (lf 1597587) (lf 3522881) (lf 936831191234314262) (lf 1597587)) (node (lf 1302559) (lf 963880284506996808) (lf 1302559) (lf 1302559)) (node (lf 2089151) (lf 109961766567966) (lf 2089151) (lf 2089151)) (node (lf 140752589668572) (lf 15838576667) (lf 140752589668572) (lf 140752589668572))) (node (node (lf 5033287691) (lf 3260781) (lf 17181491270) (lf 5033287691)) (node (lf 7181033515) (lf 85771570872336) (lf 7181033515) (lf 7181033515)) (node (lf 57730333745223) (lf 11677564974) (lf 57730333745223) (lf 57730333745223)) (node (lf 1908841) (lf 130852286480440) (lf 1908841) (lf 1908841))) (node (node (lf 44531361898505) (lf 734172511369134104) (lf 8560172046994641551398) (lf 44531361898505)) (node (lf 7010555477762724118670) (lf 6346391613663047041048) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1071978771065159822) (lf 963886874261880908) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 69826975260759) (lf 17180983304) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 7822230220957683957892) (lf 10603749406) (lf 8707800060372300988486) (lf 7822230220957683957892)) (node (lf 16577257623) (lf 95667980976156) (lf 16577257623) (lf 16577257623)) (node (lf 53332287348821) (lf 137998105247756) (lf 53332287348821) (lf 53332287348821)) (node (lf 3547567) (lf 738667310608580620) (lf 3547567) (lf 3547567)))) (node (node (node (lf 11074117765) (lf 3244363) (lf 127554355527716) (lf 11074117765)) (node (lf 1368227) (lf 1597516) (lf 1368227) (lf 1368227)) (node (lf 1153027620231151792) (lf 95669054717996) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 1990885) (lf 882795697320525860) (lf 1990885) (lf 1990885))) (node (node (lf 42333143932933) (lf 3162487) (lf 17181802604) (lf 42333143932933)) (node (lf 90671650296583557193433100) (lf 774698305845559312) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 128106595147973) (lf 9371810779537410097204) (lf 128106595147973) (lf 128106595147973)) (node (lf 7315742797) (lf 1130534361507938372) (lf 7315742797) (lf 7315742797))) (node (node (lf 114908697043081) (lf 963853888912908312) (lf 1044931877552980016) (lf 114908697043081)) (node (lf 4362477585) (lf 95667712540696) (lf 4362477585) (lf 4362477585)) (node (lf 5839151123) (lf 1130480481410842632) (lf 5839151123) (lf 5839151123)) (node (lf 17114783959) (lf 9002758780282980319240) (lf 17114783959) (lf 17114783959))) (node (node (lf 14429659287) (lf 11544059948) (lf 14429659287) (lf 14429659287)) (node (lf 11584834534455200006170) (lf 9371810766343270563868) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 1558297153620230170) (lf 1044920335231418382) (lf 1558297153620230170) (lf 1558297153620230170)) (node (lf 3490065) (lf 96766553096206) (lf 3490065) (lf 3490065)))) (node (node (node (lf 11208302727) (lf 3408215) (lf 107763951239216) (lf 11208302727)) (node (lf 8412526040113556504708) (lf 14362001475) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 97926090784102505085681668) (lf 900814488574951468) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 7852630117) (lf 1130511269750145062) (lf 7852630117) (lf 7852630117))) (node (node (lf 774704907479523460) (lf 3539325) (lf 90165859516452) (lf 774704907479523460)) (node (lf 130304812916909) (lf 8264952072126085890064) (lf 130304812916909) (lf 130304812916909)) (node (lf 5167996939) (lf 139650057355316) (lf 5167996939) (lf 5167996939)) (node (lf 17114718443) (lf 130852286480472) (lf 17114718443) (lf 17114718443))) (node (node (lf 7748434236364146507923) (lf 864780749122306076) (lf 140749300236336) (lf 7748434236364146507923)) (node (lf 16308936883) (lf 10201169944) (lf 16308936883) (lf 16308936883)) (node (lf 12544308436063486623812) (lf 1130511267736879112) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 2089087) (lf 1153029265873731592) (lf 2089087) (lf 2089087))) (node (node (lf 31337759285257) (lf 98966985867316) (lf 31337759285257) (lf 31337759285257)) (node (lf 9224227824150015983770) (lf 9371954881531346681884) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 15101305045) (lf 1130533258775068692) (lf 15101305045) (lf 15101305045)) (node (lf 3522845) (lf 1153049057485979662) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 1138821) (lf 3522869) (lf 140747421188116) (lf 1138821)) (node (lf 1286173) (lf 1008911876090257472) (lf 1286173) (lf 1286173)) (node (lf 4362592303) (lf 7896017198347805163550) (lf 4362592303) (lf 4362592303)) (node (lf 17114587295) (lf 13153894427) (lf 17114587295) (lf 17114587295))) (node (node (lf 110511187370117) (lf 3162467) (lf 13154058308) (lf 110511187370117)) (node (lf 3825508361) (lf 7822104113566684741648) (lf 3825508361) (lf 3825508361)) (node (lf 118210990497927) (lf 7379562416274619760686) (lf 118210990497927) (lf 118210990497927)) (node (lf 7986798631) (lf 1130534360165761072) (lf 7986798631) (lf 7986798631))) (node (node (lf 10671480971) (lf 107212048007184) (lf 1153051257985663012) (lf 10671480971)) (node (lf 91277957943850287122169870) (lf 123154966773776) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 14966988999) (lf 954873077803089992) (lf 14966988999) (lf 14966988999)) (node (lf 7852564565) (lf 1153003977105915912) (lf 7852564565) (lf 7852564565))) (node (node (lf 117108525703317) (lf 810734798842003486) (lf 1153030369411907652) (lf 117108525703317)) (node (lf 103915996881045) (lf 7084324429206577840156) (lf 103915996881045) (lf 103915996881045)) (node (lf 65426780905495) (lf 747682759690207244) (lf 65426780905495) (lf 65426780905495)) (node (lf 3219847) (lf 91268860657676) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1409359877) (lf 3227973) (lf 882787996242837526) (lf 1409359877)) (node (lf 10551960982613777399822) (lf 13423370312) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1581121) (lf 1144001175227039774) (lf 1581121) (lf 1581121)) (node (lf 843877) (lf 16846274670) (lf 843877) (lf 843877))) (node (node (lf 11476787339) (lf 3211631) (lf 135253889826896) (lf 11476787339)) (node (lf 15772000427) (lf 6641539514444890226704) (lf 15772000427) (lf 15772000427)) (node (lf 57729796874309) (lf 9371900848231422787630) (lf 57729796874309) (lf 57729796874309)) (node (lf 15638241481) (lf 17181139000) (lf 15638241481) (lf 15638241481))) (node (node (lf 44533509398541) (lf 810737553325326360) (lf 9002902911963730853926) (lf 44533509398541)) (node (lf 8781505959783715618958) (lf 711652309108768792) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 53331750395977) (lf 1144031961552699468) (lf 53331750395977) (lf 53331750395977)) (node (lf 1684411689229664342) (lf 738665111585325064) (lf 1684411689229664342) (lf 1684411689229664342))) (node (node (lf 47830836371475) (lf 1144021518340046878) (lf 140750776631366) (lf 47830836371475)) (node (lf 135251876954262) (lf 810733699934355484) (lf 135251876954262) (lf 135251876954262)) (node (lf 53332287348761) (lf 1130533258238197772) (lf 53332287348761) (lf 53332287348761)) (node (lf 3326217) (lf 7674638245168773726220) (lf 3326217) (lf 3326217)))) (node (node (node (lf 13221798021) (lf 3457357) (lf 17181212708) (lf 13221798021)) (node (lf 3557138469) (lf 963886881576763476) (lf 3557138469) (lf 3557138469)) (node (lf 581699) (lf 810742496027377708) (lf 581699) (lf 581699)) (node (lf 1990887) (lf 137999715860516) (lf 1990887) (lf 1990887))) (node (node (lf 86321394720907) (lf 3277175) (lf 17181884534) (lf 86321394720907)) (node (lf 90673421238057828838834188) (lf 9371720687753653223440) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 128106595147913) (lf 109963242962996) (lf 128106595147913) (lf 128106595147913)) (node (lf 7315497005) (lf 138001997561926) (lf 7315497005) (lf 7315497005))) (node (node (lf 936828446616682632) (lf 10200834072) (lf 7674728336952530599984) (lf 936828446616682632)) (node (lf 106114751766673) (lf 810731500911099928) (lf 106114751766673) (lf 106114751766673)) (node (lf 14295916691) (lf 1130485978969063432) (lf 14295916691) (lf 14295916691)) (node (lf 17248985321) (lf 882780298319167496) (lf 17248985321) (lf 17248985321))) (node (node (lf 10671546503) (lf 95662612439086) (lf 10671546503) (lf 10671546503)) (node (lf 1548443) (lf 109961632350236) (lf 1548443) (lf 1548443)) (node (lf 2056413) (lf 1130534357884059662) (lf 2056413) (lf 2056413)) (node (lf 3277077) (lf 17181032462) (lf 3277077) (lf 3277077)))) (node (node (node (lf 13355835527) (lf 3277145) (lf 127555160834096) (lf 13355835527)) (node (lf 15503581351) (lf 1144031966183538774) (lf 15503581351) (lf 15503581351)) (node (lf 125908377215173) (lf 954857684640301100) (lf 125908377215173) (lf 125908377215173)) (node (lf 15906709733) (lf 1130531060959739942) (lf 15906709733) (lf 15906709733))) (node (node (lf 25840603766799) (lf 3506559) (lf 140748494667812) (lf 25840603766799)) (node (lf 6936768500368374268044) (lf 864770298393133072) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 15772246155) (lf 109964048269376) (lf 15772246155) (lf 15772246155)) (node (lf 16040911023) (lf 1130538761970434152) (lf 16040911023) (lf 16040911023))) (node (node (lf 29139004497941) (lf 85767007526940) (lf 1062957271447273528) (lf 29139004497941)) (node (lf 1482805) (lf 9371900836136794882072) (lf 1482805) (lf 1482805)) (node (lf 134704470319301) (lf 85221278679048) (lf 134704470319301) (lf 134704470319301)) (node (lf 14093884494345342271550) (lf 8707754990291166740488) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 10330573011789929414664) (lf 963869282075697204) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 4362575901) (lf 7084324430306089467934) (lf 4362575901) (lf 4362575901)) (node (lf 1826911) (lf 10403102742) (lf 1826911) (lf 1826911)) (node (lf 3490079) (lf 90169885884436) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 1138823) (lf 3506491) (lf 108861718052886) (lf 1138823)) (node (lf 1279055281468424204) (lf 12885450816) (lf 1279055281468424204) (lf 1279055281468424204)) (node (lf 8523341871) (lf 7379562407478526738462) (lf 8523341871) (lf 8523341871)) (node (lf 1585320401457315920) (lf 13288824902) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 900799099506311300) (lf 3309923) (lf 135253084520516) (lf 900799099506311300)) (node (lf 7046897713) (lf 5829873768000938803216) (lf 7046897713) (lf 7046897713)) (node (lf 1646665) (lf 105564793733166) (lf 1646665) (lf 1646665)) (node (lf 15638257863) (lf 138001863180344) (lf 15638257863) (lf 15638257863))) (node (node (lf 11745222791) (lf 1008913528579162128) (lf 8560081975002093977638) (lf 11745222791)) (node (lf 97318524477583) (lf 6346382606463792283672) (lf 97318524477583) (lf 97318524477583)) (node (lf 16040681671) (lf 1144024264971223112) (lf 16040681671) (lf 16040681671)) (node (lf 16443662549) (lf 9127264264) (lf 16443662549) (lf 16443662549))) (node (node (lf 99516339626117) (lf 900806791725080606) (lf 1153035866970128452) (lf 99516339626117)) (node (lf 1098981675319574692) (lf 7895981168451274506268) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 118211661586583) (lf 85221546852364) (lf 118211661586583) (lf 118211661586583)) (node (lf 3293443) (lf 114358605185036) (lf 3293443) (lf 3293443)))) (node (node (node (lf 4630618117) (lf 3211591) (lf 140747555405846) (lf 4630618117)) (node (lf 999903581552459926) (lf 116559171977292) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1441187619047702576) (lf 9371900839435329765406) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 942183) (lf 2097307) (lf 942183) (lf 942183))) (node (node (lf 15944059559947) (lf 3309935) (lf 16375513176) (lf 15944059559947)) (node (lf 1417261) (lf 7822131135164449013776) (lf 1417261) (lf 1417261)) (node (lf 57729259970569) (lf 9371954891426951331886) (lf 57729259970569) (lf 57729259970569)) (node (lf 7315742763) (lf 936856485035114564) (lf 7315742763) (lf 7315742763))) (node (node (lf 10035389090457605734408) (lf 878307490654584856) (lf 8707800042780114944038) (lf 10035389090457605734408)) (node (lf 35737416622125) (lf 6641602569237720039448) (lf 35737416622125) (lf 35737416622125)) (node (lf 1513254010118275088) (lf 9371909876321398472788) (lf 1513254010118275088) (lf 1513254010118275088)) (node (lf 2023667) (lf 1153011673687425032) (lf 2023667) (lf 2023667))) (node (node (lf 87421443301523) (lf 94563100622883) (lf 140751447720016) (lf 87421443301523)) (node (lf 35737953542169) (lf 98966515908636) (lf 35737953542169) (lf 35737953542169)) (node (lf 48933972287513) (lf 140754333827084) (lf 48933972287513) (lf 48933972287513)) (node (lf 3162383) (lf 882782498684698636) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1543626759) (lf 3211601) (lf 114360350015526) (lf 1543626759)) (node (lf 99517413499013) (lf 14228414548) (lf 99517413499013) (lf 99517413499013)) (node (lf 1630403) (lf 98967589650476) (lf 1630403) (lf 1630403)) (node (lf 1925315) (lf 1071946881670430756) (lf 1925315) (lf 1925315))) (node (node (lf 95117487743109) (lf 3187075) (lf 8560036937906308562980) (lf 95117487743109)) (node (lf 130304007577771) (lf 783705505100316688) (lf 130304007577771) (lf 130304007577771)) (node (lf 128107132035209) (lf 12080218164) (lf 128107132035209) (lf 128107132035209)) (node (lf 130307833233580) (lf 1071965573368102982) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 936845489248239752) (lf 1143997876692082712) (lf 891809489148756016) (lf 936845489248239752)) (node (lf 105564995960976) (lf 7822284261949826400280) (lf 105564995960976) (lf 105564995960976)) (node (lf 8929188018558074372242) (lf 1130493675550572552) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 17181884648) (lf 1062924286098341896) (lf 17181884648) (lf 17181884648))) (node (node (lf 7895918115861830975622) (lf 11678277678) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1564827) (lf 10469605404) (lf 1564827) (lf 1564827)) (node (lf 2056415) (lf 1130493676355878932) (lf 2056415) (lf 2056415)) (node (lf 3277079) (lf 1153012773601722382) (lf 3277079) (lf 3277079)))) (node (node (node (lf 7305658333200028598407) (lf 3440987) (lf 17181311024) (lf 7305658333200028598407)) (node (lf 3825524773) (lf 15033983072) (lf 3825524773) (lf 3825524773)) (node (lf 954873085387358340) (lf 7896161321232462676012) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 16443613413) (lf 96760781733915) (lf 16443613413) (lf 16443613413))) (node (node (lf 9961448981879765196810) (lf 734172510832263184) (lf 8707745998485074772004) (lf 9961448981879765196810)) (node (lf 8707709974640019669132) (lf 9371810759746200797200) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 42336231399437) (lf 1008911876090331200) (lf 42336231399437) (lf 42336231399437)) (node (lf 7986913395) (lf 76974940848136) (lf 7986913395) (lf 7986913395))) (node (node (lf 46731190509573) (lf 954870333855924252) (lf 140750776483896) (lf 46731190509573)) (node (lf 29140480991253) (lf 139648178307096) (lf 29140480991253) (lf 29140480991253)) (node (lf 990909030104334484) (lf 1130533257969762312) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 9445881521099734106302) (lf 8560226073697495678984) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 84122707067016) (lf 12080021539) (lf 84122707067016) (lf 84122707067016)) (node (lf 499765) (lf 9371720695450234617886) (lf 499765) (lf 499765)) (node (lf 8523604055) (lf 1130531059885998102) (lf 8523604055) (lf 8523604055)) (node (lf 3326245) (lf 108861583835156) (lf 3326245) (lf 3326245)))))) (node (node (node (node (node (lf 155655) (lf 3457325) (lf 134150351650836) (lf 155655)) (node (lf 10268868744) (lf 1144013269854871604) (lf 10268868744) (lf 10268868744)) (node (lf 12953559213) (lf 8264925058224903012382) (lf 12953559213) (lf 12953559213)) (node (lf 17114603743) (lf 11141341222) (lf 17114603743) (lf 17114603743))) (node (node (lf 4899151881) (lf 3375457) (lf 15570108472) (lf 4899151881)) (node (lf 7046832167) (lf 5756068777307456864272) (lf 7046832167) (lf 7046832167)) (node (lf 12027736550504451858498) (lf 123156845821996) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 15369543845) (lf 1130512369932877872) (lf 15369543845) (lf 15369543845))) (node (node (lf 87420906365063) (lf 878297594512916496) (lf 9002902910864219226148) (lf 87420906365063)) (node (lf 61026184060971) (lf 1008885487811264528) (lf 61026184060971) (lf 61026184060971)) (node (lf 59928551661581) (lf 116561118134336) (lf 59928551661581) (lf 59928551661581)) (node (lf 16443662547) (lf 666607517547266056) (lf 16443662547) (lf 16443662547))) (node (node (lf 99516071190675) (lf 10469531676) (lf 17180590136) (lf 99516071190675)) (node (lf 64325255864341) (lf 711654508132024348) (lf 64325255864341) (lf 64325255864341)) (node (lf 1761367) (lf 1130538755527983112) (lf 1761367) (lf 1761367)) (node (lf 17249067201) (lf 1153049057083326472) (lf 17249067201) (lf 17249067201)))) (node (node (node (lf 1335435) (lf 3440961) (lf 134150485868566) (lf 1335435)) (node (lf 990895282651873428) (lf 109964249628744) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 17114341567) (lf 9371810767442782191646) (lf 17114341567) (lf 17114341567)) (node (lf 141302345474257) (lf 2056280) (lf 141302345474257) (lf 141302345474257))) (node (node (lf 1006739467) (lf 3178861) (lf 129755660517446) (lf 1006739467)) (node (lf 3154485291) (lf 7379400270195359711248) (lf 3154485291) (lf 3154485291)) (node (lf 48933703852103) (lf 109962840309806) (lf 48933703852103) (lf 48933703852103)) (node (lf 16577781959) (lf 127553751547960) (lf 16577781959) (lf 16577781959))) (node (node (lf 26939175854093) (lf 1144003925214478352) (lf 1098969576328593446) (lf 26939175854093)) (node (lf 131403384971431) (lf 8264843990133075312664) (lf 131403384971431) (lf 131403384971431)) (node (lf 1071978771065159878) (lf 117661166649416) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 16443416757) (lf 127552476479496) (lf 16443416757) (lf 16443416757))) (node (node (lf 7822122132367603810436) (lf 963857187447791646) (lf 1153055658179723332) (lf 7822122132367603810436)) (node (lf 12013854871) (lf 7822203199355556839452) (lf 12013854871) (lf 12013854871)) (node (lf 1108003719927611542) (lf 1130512367516958732) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3449251) (lf 135249326424076) (lf 3449251) (lf 3449251)))) (node (node (node (lf 11074084997) (lf 3375433) (lf 108862657576996) (lf 11074084997)) (node (lf 352291) (lf 622627) (lf 352291) (lf 352291)) (node (lf 106115624304816) (lf 7084333445201925619756) (lf 106115624304816) (lf 106115624304816)) (node (lf 106994141370981130044981282) (lf 1130500274499485732) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 42333143965709) (lf 3228021) (lf 135255500439656) (lf 42333143965709)) (node (lf 59926672416805) (lf 6641602564839673528336) (lf 59926672416805) (lf 59926672416805)) (node (lf 99135164195684672269221896) (lf 7896071253637961613364) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 16040943819) (lf 1130531062973005892) (lf 16040943819) (lf 16040943819))) (node (node (lf 114908697059465) (lf 107212584878104) (lf 9003074048749571244070) (lf 114908697059465)) (node (lf 4362477613) (lf 6641611576436974796824) (lf 4362477613) (lf 4362477613)) (node (lf 123159329702032) (lf 139652339056726) (lf 123159329702032) (lf 123159329702032)) (node (lf 2023655) (lf 747672310840082440) (lf 2023655) (lf 2023655))) (node (node (lf 118208171548823) (lf 954857689941966892) (lf 140753326932056) (lf 118208171548823)) (node (lf 516147) (lf 7896071240443822080028) (lf 516147) (lf 516147)) (node (lf 12691792317210304249880) (lf 882790748645785614) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 3375377) (lf 140746884317196) (lf 3375377) (lf 3375377)))) (node (node (node (lf 4765048839) (lf 3424597) (lf 135251071254566) (lf 4765048839)) (node (lf 1026919682631049378) (lf 1144030866671910996) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 55531042086981) (lf 8265006130714777223212) (lf 55531042086981) (lf 55531042086981)) (node (lf 7315726437) (lf 91269867438118) (lf 7315726437) (lf 7315726437))) (node (node (lf 774698310208405636) (lf 3441021) (lf 7305703376888051138596) (lf 774698310208405636)) (node (lf 97318390243469) (lf 7084360451406527102992) (lf 97318390243469) (lf 97318390243469)) (node (lf 1044949476249731208) (lf 117659824472116) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 69826438324271) (lf 127553751547992) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 10134659219) (lf 878296495806578716) (lf 8707800048277673082928) (lf 10134659219)) (node (lf 11289920812058490978322) (lf 7822320290746845429784) (lf 11289920812058490978322) (lf 11289920812058490978322)) (node (lf 48933972254741) (lf 85221278416904) (lf 48933972254741) (lf 48933972254741)) (node (lf 25502318652) (lf 882780299661443080) (lf 25502318652) (lf 25502318652))) (node (node (lf 31337759301641) (lf 878307492533633076) (lf 31337759301641) (lf 31337759301641)) (node (lf 1400987) (lf 117658213859356) (lf 1400987) (lf 1400987)) (node (lf 2056395) (lf 1130512368053829652) (lf 2056395) (lf 2056395)) (node (lf 3440925) (lf 882783598196326414) (lf 3440925) (lf 3440925))))) (node (node (node (node (lf 548883) (lf 3277107) (lf 1153018271562596372) (lf 548883)) (node (lf 1302683) (lf 954870336271843392) (lf 1302683) (lf 1302683)) (node (lf 12684992669) (lf 7379508364282998194206) (lf 12684992669) (lf 12684992669)) (node (lf 14967038111) (lf 16845766704) (lf 14967038111) (lf 14967038111))) (node (node (lf 110511187370119) (lf 3490145) (lf 2097208) (lf 110511187370119)) (node (lf 3825606693) (lf 7084234350616960499728) (lf 3825606693) (lf 3825606693)) (node (lf 14430052551) (lf 810743595539005486) (lf 14430052551) (lf 14430052551)) (node (lf 7986864231) (lf 1130531061630828592) (lf 7986864231) (lf 7986864231))) (node (node (lf 10671497359) (lf 864770297789153296) (lf 140748494929956) (lf 10671497359)) (node (lf 61026049777679) (lf 116557896908816) (lf 61026049777679) (lf 61026049777679)) (node (lf 12249124497688531337228) (lf 9371909865326282195008) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 2007157) (lf 7674521149379438624776) (lf 2007157) (lf 2007157))) (node (node (lf 117110136283283) (lf 1144021518205829148) (lf 7674737355146901635140) (lf 117110136283283)) (node (lf 93091568025198314593222676) (lf 9371657643955939688476) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 48934106488855) (lf 1130484879725854732) (lf 48934106488855) (lf 48934106488855)) (node (lf 3162371) (lf 675616915825278988) (lf 3162371) (lf 3162371)))) (node (node (node (lf 7158066364012550996100) (lf 3547567) (lf 82469278122006) (lf 7158066364012550996100)) (node (lf 10551816850382935736334) (lf 1008916280780783688) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 12819226783) (lf 954849988058906654) (lf 12819226783) (lf 12819226783)) (node (lf 1153045214564942032) (lf 15838961772) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 9597722763) (lf 3309933) (lf 13959364688) (lf 9597722763)) (node (lf 90068884478223274941366282) (lf 9371648630159615164432) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 48933166964745) (lf 1144009971320061998) (lf 48933166964745) (lf 48933166964745)) (node (lf 7047258185) (lf 134150821412920) (lf 7047258185) (lf 7047258185))) (node (node (lf 44533509398543) (lf 702645109250031640) (lf 8707745999584586399782) (lf 44533509398543)) (node (lf 8781505959783715651750) (lf 6420178589958019465240) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1071978771065127054) (lf 14227767372) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 69826975162455) (lf 6125057697579801018376) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 7822230220957885309060) (lf 13087522846) (lf 1153035867104346182) (lf 7822230220957885309060)) (node (lf 104465551376534) (lf 9371729701549977747484) (lf 104465551376534) (lf 104465551376534)) (node (lf 48934106603593) (lf 1044920335097200652) (lf 48934106603593) (lf 48934106603593)) (node (lf 3178761) (lf 1153011673955860492) (lf 3178761) (lf 3178761)))) (node (node (node (lf 13221601413) (lf 3293515) (lf 129753378816036) (lf 13221601413)) (node (lf 1400995) (lf 139646433067075) (lf 1400995) (lf 1400995)) (node (lf 140750441922736) (lf 9371729710346070769708) (lf 140750441922736) (lf 140750441922736)) (node (lf 1876163) (lf 1130511269615927332) (lf 1876163) (lf 1876163))) (node (node (lf 42334217805837) (lf 3211639) (lf 135255903092846) (lf 42334217805837)) (node (lf 90673421238059478307651620) (lf 7822194185559232315408) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 110514274869385) (lf 900818886621462580) (lf 110514274869385) (lf 110514274869385)) (node (lf 7315742765) (lf 1130537660042870852) (lf 7315742765) (lf 7315742765))) (node (node (lf 114910844559501) (lf 1008895936929988632) (lf 1107982273275691056) (lf 114910844559501)) (node (lf 106114751783085) (lf 9371729699350954491928) (lf 106114751783085) (lf 106114751783085)) (node (lf 102158438002440724053245970) (lf 698139315229851656) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 17249001717) (lf 1153012773199069192) (lf 17249001717) (lf 17249001717))) (node (node (lf 10671546515) (lf 11543273516) (lf 10671546515) (lf 10671546515)) (node (lf 1564861) (lf 900805692481929244) (lf 1564861) (lf 1564861)) (node (lf 1827037) (lf 1130531059349127182) (lf 1827037) (lf 1827037)) (node (lf 3522833) (lf 9529917454) (lf 3522833) (lf 3522833)))) (node (node (node (lf 13355786375) (lf 3424599) (lf 108863462883376) (lf 13355786375)) (node (lf 1368103) (lf 14362894422) (lf 1368103) (lf 1368103)) (node (lf 97926681079912863791333380) (lf 7822320301741961707564) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7315693637) (lf 1130512369261789222) (lf 7315693637) (lf 7315693637))) (node (node (lf 1171471) (lf 3359103) (lf 1044925280483213348) (lf 1171471)) (node (lf 130304812884133) (lf 98965710602256) (lf 130304812884133) (lf 130304812884133)) (node (lf 12175328511995280900106) (lf 900825483691229248) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 140203773485231) (lf 1130533264412213352) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 1220629) (lf 878307490923020316) (lf 1153051258790969392) (lf 1220629)) (node (lf 1466515) (lf 1143997876692156440) (lf 1466515) (lf 1466515)) (node (lf 12544182333624451366932) (lf 891797947497889800) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 1720444884563640414) (lf 7674737322161552801800) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 48929945329673) (lf 98961147322420) (lf 48929945329673) (lf 48929945329673)) (node (lf 1548349) (lf 139648446742556) (lf 1548349) (lf 1548349)) (node (lf 15101304989) (lf 1071941933398343700) (lf 15101304989) (lf 15101304989)) (node (lf 3359007) (lf 82473304375316) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 1204357) (lf 3359035) (lf 90170020102166) (lf 1204357)) (node (lf 10478020865789331144716) (lf 1008913531800387648) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 4362592287) (lf 8264952079822667284510) (lf 4362592287) (lf 4362592287)) (node (lf 1843297) (lf 13154607172) (lf 1843297) (lf 1843297))) (node (node (lf 110511187435657) (lf 3195235) (lf 127556503011396) (lf 110511187435657)) (node (lf 7046897701) (lf 7895891089861657165840) (lf 7046897701) (lf 7046897701)) (node (lf 15503909063) (lf 864786791067549742) (lf 15503909063) (lf 15503909063)) (node (lf 6912794663) (lf 1130537658700693552) (lf 6912794663) (lf 6912794663))) (node (node (lf 11745222795) (lf 954870333050617872) (lf 792724797640802342) (lf 11745222795)) (node (lf 97318524510375) (lf 9371954874934276915216) (lf 97318524510375) (lf 97318524510375)) (node (lf 16040730823) (lf 963880277192048712) (lf 16040730823) (lf 16040730823)) (node (lf 7852564533) (lf 90169080578056) (lf 7852564533) (lf 7852564533))) (node (node (lf 99516071190661) (lf 864780749256523806) (lf 936856480538820676) (lf 99516071190661)) (node (lf 134702859460757) (lf 7379472334386467536924) (lf 134702859460757) (lf 134702859460757)) (node (lf 103367511432038939215151174) (lf 1130494775330652172) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3227907) (lf 96766418878476) (lf 3227907) (lf 3227907)))) (node (node (node (lf 4630585349) (lf 3260741) (lf 891795195497594902) (lf 4630585349)) (node (lf 86441664369572064459407374) (lf 1144024264971190339) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 11806208975238779568176) (lf 7896161313535881281566) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 942181) (lf 16846323828) (lf 942181) (lf 942181))) (node (node (lf 13624270987) (lf 3244399) (lf 17181573200) (lf 13624270987)) (node (lf 11745452171) (lf 7084261372214724771856) (lf 11745452171) (lf 11745452171)) (node (lf 44535120437257) (lf 117659421818926) (lf 44535120437257) (lf 44535120437257)) (node (lf 128108541542600) (lf 17181925432) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 44533509398537) (lf 810731500307120152) (lf 1153030367398641702) (lf 44533509398537)) (node (lf 8781505959233624260750) (lf 7895918115857467949080) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 44535388905489) (lf 15033172044) (lf 44535388905489) (lf 44535388905489)) (node (lf 1684415537855905878) (lf 8560027915313891016712) (lf 1684415537855905878) (lf 1684415537855905878))) (node (node (lf 47830836371463) (lf 810742501865848876) (lf 1153051260267364422) (lf 47830836371463)) (node (lf 135252682260630) (lf 7822230220953321111580) (lf 135252682260630) (lf 135252682260630)) (node (lf 48934106505241) (lf 1098963530625744908) (lf 48934106505241) (lf 48934106505241)) (node (lf 3195149) (lf 792710506137124876) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1006706695) (lf 3490125) (lf 96768163708966) (lf 1006706695)) (node (lf 3557072901) (lf 1008922871206674499) (lf 3557072901) (lf 3557072901)) (node (lf 614467) (lf 7822230229749414133804) (lf 614467) (lf 614467)) (node (lf 1892547) (lf 1044925283906158628) (lf 1892547) (lf 1892547))) (node (node (lf 95117487743115) (lf 3309943) (lf 747687701855387684) (lf 95117487743115)) (node (lf 90673421238059478307602444) (lf 6641611572038928285712) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 128107132035269) (lf 954862082686812212) (lf 128107132035269) (lf 128107132035269)) (node (lf 13429720636300764741676) (lf 1044943975603830854) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 7674638247921714299016) (lf 10201096216) (lf 882802289893998640) (lf 7674638247921714299016)) (node (lf 105564995961004) (lf 98966247473176) (lf 105564995961004) (lf 105564995961004)) (node (lf 16309215443) (lf 10402988040) (lf 16309215443) (lf 16309215443)) (node (lf 140753999134952) (lf 936823494652919816) (lf 140753999134952) (lf 140753999134952))) (node (node (lf 118208171532423) (lf 963865983540641827) (lf 118208171532423) (lf 118208171532423)) (node (lf 2056381) (lf 954848888547278876) (lf 2056381) (lf 2056381)) (node (lf 1810587) (lf 9932333076) (lf 1810587) (lf 1810587)) (node (lf 3293461) (lf 738668410120208398) (lf 3293461) (lf 3293461)))) (node (node (node (lf 11208417415) (lf 3293529) (lf 129754184122416) (lf 11208417415)) (node (lf 127005338427527) (lf 15033172003) (lf 127005338427527) (lf 127005338427527)) (node (lf 117111478853765) (lf 963864884029259820) (lf 117111478853765) (lf 117111478853765)) (node (lf 16443580645) (lf 1130533259983028262) (lf 16443580645) (lf 16443580645))) (node (node (lf 25840603750411) (lf 3539327) (lf 7305793448880598712356) (lf 25840603750411)) (node (lf 8707709976289488486564) (lf 7822284257551779889168) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 59928820162635) (lf 9371846814931498893376) (lf 59928820162635) (lf 59928820162635)) (node (lf 17114718383) (lf 1130534364192292972) (lf 17114718383) (lf 17114718383))) (node (node (lf 46731190542357) (lf 89620667269148) (lf 1098986069003108408) (lf 46731190542357)) (node (lf 31339638579237) (lf 117657945423896) (lf 31339638579237) (lf 31339638579237)) (node (lf 134705007206597) (lf 137997836812296) (lf 134705007206597) (lf 134705007206597)) (node (lf 141304358953199) (lf 9002902895471056437256) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 10330573028832560988168) (lf 963877534721294388) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 532541) (lf 774706002426953758) (lf 532541) (lf 532541)) (node (lf 6510338135) (lf 1130500273559961622) (lf 6510338135) (lf 6510338135)) (node (lf 3522847) (lf 96766955749396) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 1204359) (lf 3522875) (lf 114359276273686) (lf 1204359)) (node (lf 103914386137229) (lf 13087801408) (lf 103914386137229) (lf 103914386137229)) (node (lf 8523341855) (lf 864777994974527518) (lf 8523341855) (lf 8523341855)) (node (lf 193520556818520) (lf 16845946950) (lf 193520556818520) (lf 193520556818520))) (node (node (lf 900803497552822404) (lf 3342691) (lf 17181474884) (lf 900803497552822404)) (node (lf 7046832137) (lf 6346382602065745772560) (lf 7046832137) (lf 7046832137)) (node (lf 44535120453701) (lf 9371810776238875213870) (lf 44535120453701) (lf 44535120453701)) (node (lf 15638257831) (lf 138001997414456) (lf 15638257831) (lf 15638257831))) (node (node (lf 11745353871) (lf 9663963152) (lf 882796790993584166) (lf 11745353871)) (node (lf 131403519221927) (lf 6420169582758764707864) (lf 131403519221927) (lf 131403519221927)) (node (lf 13624729743) (lf 7896161336625625464904) (lf 13624729743) (lf 13624729743)) (node (lf 16443662517) (lf 107761266884616) (lf 16443662517) (lf 16443662517))) (node (node (lf 117108525670533) (lf 86866519416862) (lf 1044942872669519940) (lf 117108525670533)) (node (lf 1098981675319574676) (lf 8264916049926136627228) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 135804116066455) (lf 137998104985612) (lf 135804116066455) (lf 135804116066455)) (node (lf 3318163) (lf 9395961868) (lf 3318163) (lf 3318163)))) (node (node (node (lf 4630683653) (lf 3227975) (lf 1153051257046138902) (lf 4630683653)) (node (lf 999903581552459918) (lf 116553870311491) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 1441187619047669808) (lf 117658348077086) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 843843) (lf 2097403) (lf 843843) (lf 843843))) (node (node (lf 24740957888523) (lf 3342703) (lf 16509747288) (lf 24740957888523)) (node (lf 59926672416811) (lf 8264852992934283558928) (lf 59926672416811) (lf 59926672416811)) (node (lf 57730333810761) (lf 139649654702126) (lf 57730333810761) (lf 57730333810761)) (node (lf 7449960523) (lf 1130517868833275972) (lf 7449960523) (lf 7449960523))) (node (node (lf 79724190736521) (lf 900803493190197272) (lf 1153035864956862502) (lf 79724190736521)) (node (lf 26941189365777) (lf 7084324427007554584600) (lf 26941189365777) (lf 26941189365777)) (node (lf 15101206729) (lf 123159530176596) (lf 15101206729) (lf 15101206729)) (node (lf 17114783975) (lf 6494001586253917896712) (lf 17114783975) (lf 17114783975))) (node (node (lf 10268893331) (lf 94568939356204) (lf 8707908152260916215888) (lf 10268893331)) (node (lf 3825639449) (lf 9371756723147742019612) (lf 3825639449) (lf 3825639449)) (node (lf 53332287234073) (lf 1130485979371716622) (lf 53332287234073) (lf 53332287234073)) (node (lf 3244303) (lf 8707754992490189996044) (lf 3244303) (lf 3244303)))) (node (node (node (lf 2617368583) (lf 3244369) (lf 11140792358) (lf 2617368583)) (node (lf 125906229502117) (lf 14227767363) (lf 125906229502117) (lf 125906229502117)) (node (lf 1663171) (lf 9371756731943835041836) (lf 1663171) (lf 1663171)) (node (lf 1925283) (lf 1130534359360454692) (lf 1925283) (lf 1925283))) (node (node (lf 95118293082253) (lf 3219847) (lf 8707610890496253411364) (lf 95118293082253)) (node (lf 95119232770189) (lf 7822203192758487072784) (lf 95119232770189) (lf 95119232770189)) (node (lf 1044949476249747652) (lf 1144013269854945332) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 15906717868) (lf 1130534361642156102) (lf 15906717868) (lf 15906717868))) (node (node (lf 1204243) (lf 1144021517937393688) (lf 8707755012281399296048) (lf 1204243)) (node (lf 105564995944592) (lf 7896071238244798824472) (lf 105564995944592) (lf 105564995944592)) (node (lf 1744981) (lf 747682759421771784) (lf 1744981) (lf 1744981)) (node (lf 17181868264) (lf 1098953083654176776) (lf 17181868264) (lf 17181868264))) (node (node (lf 1253401) (lf 11677491246) (lf 1253401) (lf 1253401)) (node (lf 2056383) (lf 1144000075715411996) (lf 2056383) (lf 2056383)) (node (lf 1826971) (lf 1130494775867523092) (lf 1826971) (lf 1826971)) (node (lf 3326231) (lf 8707655914397899292686) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1122313) (lf 3473755) (lf 13153894456) (lf 1122313)) (node (lf 2617548809) (lf 1144037461594194016) (lf 2617548809) (lf 2617548809)) (node (lf 1026930679425286276) (lf 116559775957036) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 15906676933) (lf 96767425577008) (lf 15906676933) (lf 15906676933))) (node (node (lf 9961448981879765196806) (lf 878287698908119056) (lf 9002893903664964468772) (lf 9961448981879765196806)) (node (lf 8707709976289488437388) (lf 900799095412162576) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 59928551710733) (lf 12885524544) (lf 59928551710733) (lf 59928551710733)) (node (lf 7852679251) (lf 78074452492296) (lf 7852679251) (lf 7852679251))) (node (node (lf 46732801187861) (lf 963877533110681628) (lf 114355115524152) (lf 46732801187861)) (node (lf 64324987412517) (lf 6346391615862070296604) (lf 64324987412517) (lf 64324987412517)) (node (lf 1098999269653364884) (lf 1071941932593037320) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 9445881521099733975230) (lf 8707800026287440527368) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 84122707067016) (lf 12080930868) (lf 84122707067016) (lf 84122707067016)) (node (lf 4094009373) (lf 7084333437505344225310) (lf 4094009373) (lf 4094009373)) (node (lf 6376054815) (lf 1130534358420930582) (lf 6376054815) (lf 6376054815)) (node (lf 3326247) (lf 114359142055956) (lf 3326247) (lf 3326247)))))) (node (node (node (node (node (lf 548871) (lf 3359023) (lf 135249863294996) (lf 548871)) (node (lf 237595) (lf 105558217089088) (lf 237595) (lf 237595)) (node (lf 12953559197) (lf 95668115193886) (lf 12953559197) (lf 12953559197)) (node (lf 15101321375) (lf 16845684774) (lf 15101321375) (lf 15101321375))) (node (node (lf 79791760533807327459983364) (lf 3408225) (lf 15838576696) (lf 79791760533807327459983364)) (node (lf 3825524745) (lf 5829855753602429288464) (lf 3825524745) (lf 3825524745)) (node (lf 12027664485213765386246) (lf 9371954890327439704108) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 7449944167) (lf 936845489918836784) (lf 7449944167) (lf 7449944167))) (node (node (lf 96216999387271) (lf 810737552788455440) (lf 1153030367264423972) (lf 96216999387271)) (node (lf 61026184060967) (lf 9664299024) (lf 61026184060967) (lf 61026184060967)) (node (lf 12248998395249496195084) (lf 9371900858127027437632) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 16443662515) (lf 9002677715489687502856) (lf 16443662515) (lf 16443662515))) (node (node (lf 117108257235091) (lf 13087506460) (lf 1099008059235991608) (lf 117108257235091)) (node (lf 64324987297813) (lf 7822131141761518780444) (lf 64324987297813) (lf 64324987297813)) (node (lf 65426915254355) (lf 140747891343368) (lf 65426915254355) (lf 65426915254355)) (node (lf 141304358772929) (lf 1153051256106614792) (lf 141304358772929) (lf 141304358772929)))) (node (node (node (lf 1597579) (lf 3473729) (lf 135249997512726) (lf 1597579)) (node (lf 990895282651873420) (lf 954873077803057219) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 1564847) (lf 900806791993557022) (lf 1564847) (lf 1564847)) (node (lf 1153045214564942032) (lf 15570526312) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 2885787659) (lf 3195245) (lf 134153707094086) (lf 2885787659)) (node (lf 3020251147) (lf 702640711807500304) (lf 3020251147) (lf 3020251147)) (node (lf 57729796874311) (lf 954858784151928878) (lf 57729796874311) (lf 57729796874311)) (node (lf 16577781927) (lf 138004279394360) (lf 16577781927) (lf 16577781927))) (node (node (lf 44531361898509) (lf 1143993478645571600) (lf 140748628885542) (lf 44531361898509)) (node (lf 131404458746023) (lf 85772107743256) (lf 131404458746023) (lf 131404458746023)) (node (lf 999913480043151502) (lf 123158724870216) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 1103514964915290292) (lf 129751499767816) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 7822230220957885309074) (lf 1008893184392585246) (lf 936857580050448454) (lf 7822230220957885309074)) (node (lf 16577355943) (lf 7895990175650529263644) (lf 16577355943) (lf 16577355943)) (node (lf 1108007568553853078) (lf 936833944040112140) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 3482023) (lf 17181016076) (lf 3482023) (lf 3482023)))) (node (node (node (lf 13221568645) (lf 3457353) (lf 114360215797796) (lf 13221568645)) (node (lf 417827) (lf 1335372) (lf 417827) (lf 417827)) (node (lf 1153027620231151792) (lf 783720898263105580) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 1892581) (lf 90170355810340) (lf 1892581) (lf 1892581))) (node (node (lf 42334217707533) (lf 3277173) (lf 17181769832) (lf 42334217707533)) (node (lf 59926672416781) (lf 7084324422609508073488) (lf 59926672416781) (lf 59926672416781)) (node (lf 99135754527527676485861384) (lf 8265006135112823734324) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 9224444023324234301610) (lf 1130533261996294212) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 114910844559503) (lf 954852741401444376) (lf 1153051258119880742) (lf 114910844559503)) (node (lf 3288702993) (lf 7084333434206809341976) (lf 3288702993) (lf 3288702993)) (node (lf 1728595) (lf 139653010145376) (lf 1728595) (lf 1728595)) (node (lf 2023639) (lf 8560036922513145774088) (lf 2023639) (lf 2023639))) (node (node (lf 10268893319) (lf 1008913530458210348) (lf 140753863868504) (lf 10268893319)) (node (lf 516139) (lf 8265006121918684200988) (lf 516139) (lf 516139)) (node (lf 778323) (lf 1130511268139532302) (lf 778323) (lf 778323)) (node (lf 3408145) (lf 1153049057351761932) (lf 3408145) (lf 3408145)))) (node (node (node (lf 9597689991) (lf 3539285) (lf 17181229094) (lf 9597689991)) (node (lf 1026915284114751620) (lf 1008923970718318659) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 46734412128261) (lf 105564659515436) (lf 46734412128261) (lf 46734412128261)) (node (lf 7852597349) (lf 137999849816102) (lf 7852597349) (lf 7852597349))) (node (node (lf 774704907479523466) (lf 3473789) (lf 792723700276658212) (lf 774704907479523466)) (node (lf 130304007577765) (lf 810727102864588816) (lf 130304007577765) (lf 130304007577765)) (node (lf 1663051) (lf 9371909858729212428340) (lf 1663051) (lf 1663051)) (node (lf 69826438291503) (lf 138004279394392) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 14161191059) (lf 810737553593761820) (lf 1044931877553242160) (lf 14161191059)) (node (lf 1482931) (lf 109961363914776) (lf 1482931) (lf 1482931)) (node (lf 64327403610133) (lf 137997836550152) (lf 64327403610133) (lf 64327403610133)) (node (lf 25502253116) (lf 8560172030501967134728) (lf 25502253116) (lf 25502253116))) (node (node (lf 48929945346057) (lf 900818886352863267) (lf 48929945346057) (lf 48929945346057)) (node (lf 2056363) (lf 9371909845535072895004) (lf 2056363) (lf 2056363)) (node (lf 1663131) (lf 1044920335634071572) (lf 1663131) (lf 1663131)) (node (lf 3473693) (lf 891790797451083790) (lf 3473693) (lf 3473693))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3326259) (lf 1062930883168108564) (lf 77978150488493595035746308)) (node (lf 1269907) (lf 963875879145463872) (lf 1269907) (lf 1269907)) (node (lf 864795044384964764) (lf 810734799445983262) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 2089183) (lf 1269816) (lf 2089183) (lf 2089183))) (node (node (lf 84122371432581) (lf 3514795) (lf 108864805060676) (lf 84122371432581)) (node (lf 3288637449) (lf 7379382255796850196496) (lf 3288637449) (lf 3288637449)) (node (lf 15503794375) (lf 8264952088618760306734) (lf 15503794375) (lf 15503794375)) (node (lf 7449927751) (lf 1062946279485440048) (lf 7449927751) (lf 7449927751))) (node (node (lf 11745239183) (lf 79169937760272) (lf 1153049058962374692) (lf 11745239183)) (node (lf 91276186993368266130636814) (lf 9371900831738748370960) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 14027415751) (lf 123158187999296) (lf 14027415751) (lf 14027415751)) (node (lf 7852679253) (lf 675614716802023432) (lf 7852679253) (lf 7852679253))) (node (node (lf 86321931657349) (lf 774708756708950046) (lf 891820484265033796) (lf 86321931657349)) (node (lf 99517816152213) (lf 6420241642551826022428) (lf 99517816152213) (lf 99517816152213)) (node (lf 65426915254295) (lf 10403020812) (lf 65426915254295) (lf 65426915254295)) (node (lf 3187075) (lf 8707538819708075819020) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1089541) (lf 3178821) (lf 1062931982679736342) (lf 1089541)) (node (lf 10551960965571011592206) (lf 13422362659) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 17114325167) (lf 963857187447865374) (lf 17114325167) (lf 17114325167)) (node (lf 140752589668560) (lf 16846258284) (lf 140752589668560) (lf 140752589668560))) (node (node (lf 11476770955) (lf 3342701) (lf 127557308317776) (lf 11476770955)) (node (lf 11745468587) (lf 6346391609265000529936) (lf 11745468587) (lf 11745468587)) (node (lf 57729259986953) (lf 7896161322331974303790) (lf 57729259986953) (lf 57729259986953)) (node (lf 1621353597059760200) (lf 138005084799032) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 26939175837705) (lf 711652308504789016) (lf 9002893904764476096550) (lf 26939175837705)) (node (lf 8781442908838841073806) (lf 6641539518842936737816) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1071978770662473870) (lf 1144030862041055308) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 13798732086116386390102) (lf 738665109437841416) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 1237015) (lf 1144003926154002462) (lf 1044943972181147718) (lf 1237015)) (node (lf 135252682358950) (lf 7084360458003596869660) (lf 135252682358950) (lf 135252682358950)) (node (lf 48934106603545) (lf 1130531059214909452) (lf 48934106603545) (lf 48934106603545)) (node (lf 3211529) (lf 1153012773467504652) (lf 3211529) (lf 3211529)))) (node (node (node (lf 11074183301) (lf 3375437) (lf 134151425392676) (lf 11074183301)) (node (lf 1466531) (lf 139651063988300) (lf 1466531) (lf 1466531)) (node (lf 140750441906352) (lf 7084360466799689891884) (lf 140750441906352) (lf 140750441906352)) (node (lf 1876131) (lf 891802896575283236) (lf 1876131) (lf 1876131))) (node (node (lf 81000833945388945089052676) (lf 3228023) (lf 135256305746036) (lf 81000833945388945089052676)) (node (lf 90673421184014633310388236) (lf 8264916043329066860560) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 128107132035271) (lf 7822320306140008218676) (lf 128107132035271) (lf 128107132035271)) (node (lf 7315693645) (lf 1130538759554515012) (lf 7315693645) (lf 7315693645))) (node (node (lf 114910844559497) (lf 1008889885857701912) (lf 140749299974192) (lf 114910844559497)) (node (lf 97318524526737) (lf 7084360455804573614104) (lf 97318524526737) (lf 97318524526737)) (node (lf 14430150867) (lf 1130484879457419272) (lf 14430150867) (lf 14430150867)) (node (lf 16577896681) (lf 792708304966385672) (lf 16577896681) (lf 16577896681))) (node (node (lf 118208171532435) (lf 13087637548) (lf 118208171532435) (lf 118208171532435)) (node (lf 1548467) (lf 7822320292945868685340) (lf 1548467) (lf 1548467)) (node (lf 1810643) (lf 1130533258372415502) (lf 1810643) (lf 1810643)) (node (lf 3178773) (lf 114358739402766) (lf 3178773) (lf 3178773)))) (node (node (node (lf 10134610055) (lf 3178841) (lf 114361021104176) (lf 10134610055)) (node (lf 10847144907794593103878) (lf 1144031964036055126) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 97926681115941660810297348) (lf 7896107278036934131756) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7852564549) (lf 137999850078246) (lf 7852564549) (lf 7852564549))) (node (node (lf 17043571204107) (lf 3383707) (lf 1062939679261130788) (lf 17043571204107)) (node (lf 130303739076749) (lf 9371756716550672252944) (lf 130303739076749) (lf 130303739076749)) (node (lf 1925323) (lf 7822320312737077985344) (lf 1925323) (lf 1925323)) (node (lf 16040943791) (lf 1071984265065775208) (lf 16040943791) (lf 16040943791))) (node (node (lf 29139004465171) (lf 900805692213452828) (lf 891820483057057848) (lf 29139004465171)) (node (lf 1990835) (lf 7896161310237346398232) (lf 1990835) (lf 1990835)) (node (lf 12544308436063486623764) (lf 1130512367248523272) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 1720444884563509310) (lf 891787498916200456) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 48932092846101) (lf 954862087988478004) (lf 48932092846101) (lf 48932092846101)) (node (lf 4362575925) (lf 6420241643651337650206) (lf 4362575925) (lf 4362575925)) (node (lf 14832803997) (lf 1130534358286712852) (lf 14832803997) (lf 14832803997)) (node (lf 3408159) (lf 675621311724306452) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 1335429) (lf 3391803) (lf 10066788374) (lf 1335429)) (node (lf 1279038238836817932) (lf 12885426211) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 8523358271) (lf 98966650126366) (lf 8523358271) (lf 8523358271)) (node (lf 53332690018385) (lf 16845930564) (lf 53332690018385) (lf 53332690018385))) (node (node (lf 684626317392527492) (lf 3228003) (lf 129755526299716) (lf 684626317392527492)) (node (lf 7046733833) (lf 83572547584016) (lf 7046733833) (lf 7046733833)) (node (lf 14430036103) (lf 7822284274044454305838) (lf 14430036103) (lf 14430036103)) (node (lf 16040927463) (lf 1130538758212337712) (lf 16040927463) (lf 16040927463))) (node (node (lf 96217938911367) (lf 963877532305375248) (lf 7674638259462424887334) (lf 96217938911367)) (node (lf 97318524510351) (lf 139647641436176) (lf 97318524510351) (lf 97318524510351)) (node (lf 14027382927) (lf 1008916274136842312) (lf 14027382927) (lf 14027382927)) (node (lf 7852433461) (lf 91268592222216) (lf 7852433461) (lf 7852433461))) (node (node (lf 117108257235077) (lf 864777994370547742) (lf 8560226106682844512324) (lf 117108257235077)) (node (lf 134702322458773) (lf 774704902915325980) (lf 134702322458773) (lf 134702322458773)) (node (lf 103366625961301253300994070) (lf 792718755963994124) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 3260675) (lf 9395699724) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1409392645) (lf 3293509) (lf 936831191771381782) (lf 1409392645)) (node (lf 855771350710796430) (lf 1144024269602144328) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 11806208975238779568176) (lf 8265096195010743402526) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 827459) (lf 16510050422) (lf 827459) (lf 827459))) (node (node (lf 7453250302387237781643) (lf 3260783) (lf 15570108504) (lf 7453250302387237781643)) (node (lf 15772016811) (lf 7379409277394614468624) (lf 15772016811) (lf 15772016811)) (node (lf 57730333745221) (lf 9371909855430677545006) (lf 57730333745221) (lf 57730333745221)) (node (lf 7449976939) (lf 891820488761327684) (lf 7449976939) (lf 7449976939))) (node (node (lf 10035389090457605750796) (lf 864780748853870616) (lf 936839987864404006) (lf 10035389090457605750796)) (node (lf 1450033) (lf 86871619387416) (lf 1450033) (lf 1450033)) (node (lf 53331750395921) (lf 17046683724) (lf 53331750395921) (lf 53331750395921)) (node (lf 17114783987) (lf 8707601867903835865096) (lf 17114783987) (lf 17114783987))) (node (node (lf 84023517438318590189256710) (lf 864785697394393132) (lf 1044949469739286608) (lf 84023517438318590189256710)) (node (lf 1107989973884518550) (lf 7896017197248293535772) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 53332287332425) (lf 1130538755796418572) (lf 53332287332425) (lf 53332287332425)) (node (lf 3244301) (lf 1062926485121597452) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1543577607) (lf 3539277) (lf 11140530214) (lf 1543577607)) (node (lf 6778429477) (lf 1008922877850550356) (lf 6778429477) (lf 6778429477)) (node (lf 680003) (lf 7896017206044386557996) (lf 680003) (lf 680003)) (node (lf 1892515) (lf 1062939682415673380) (lf 1892515) (lf 1892515))) (node (node (lf 95118293049483) (lf 3342711) (lf 7231871364596804927524) (lf 95118293049483)) (node (lf 97318390292645) (lf 7084333429808762830864) (lf 97318390292645) (lf 97318390292645)) (node (lf 114912455598217) (lf 963869282075770932) (lf 114912455598217) (lf 114912455598217)) (node (lf 15906717924) (lf 1130531063107223622) (lf 15906717924) (lf 15906717924))) (node (node (lf 936845489248256140) (lf 13087473688) (lf 8560172052492199690288) (lf 936845489248256140)) (node (lf 97318457409680) (lf 7379562404179991855128) (lf 97318457409680) (lf 97318457409680)) (node (lf 14430134419) (lf 16845438984) (lf 14430134419) (lf 14430134419)) (node (lf 17181884660) (lf 74772696727560) (lf 17181884660) (lf 17181884660))) (node (node (lf 14429708439) (lf 1008901984982138926) (lf 14429708439) (lf 14429708439)) (node (lf 1564851) (lf 963856087936237596) (lf 1564851) (lf 1564851)) (node (lf 1827027) (lf 10403086356) (lf 1827027) (lf 1827027)) (node (lf 3162391) (lf 7674593210272011567118) (lf 3162391) (lf 3162391)))) (node (node (node (lf 13355901063) (lf 3359067) (lf 134152230699056) (lf 13355901063)) (node (lf 1035923583015338118) (lf 15033720928) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 125907571875973) (lf 11543347244) (lf 125907571875973) (lf 125907571875973)) (node (lf 15638241477) (lf 1130534359494672422) (lf 15638241477) (lf 15638241477))) (node (node (lf 25840603750407) (lf 734170311808974864) (lf 882795692824231972) (lf 25840603750407)) (node (lf 8707655931444491223180) (lf 8265006115321614434320) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 44535388921869) (lf 954868679756578880) (lf 44535388921869) (lf 44535388921869)) (node (lf 1144045712696983726) (lf 1130537662727225452) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 46732801155093) (lf 85767007789084) (lf 140750642249784) (lf 46732801155093)) (node (lf 31339638579221) (lf 9371909843336049639448) (lf 31339638579221) (lf 31339638579221)) (node (lf 134704470204565) (lf 1044920334828765192) (lf 134704470204565) (lf 134704470204565)) (node (lf 141304358887615) (lf 1153030365385375752) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 10330573028832560971784) (lf 1008905279020490804) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 4094074925) (lf 7895981169550786134046) (lf 4094074925) (lf 4094074925)) (node (lf 8523620447) (lf 137998776074262) (lf 8523620447) (lf 8523620447)) (node (lf 3195173) (lf 9932570644) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 1335431) (lf 3350935) (lf 10067050518) (lf 1335431)) (node (lf 121506572181645) (lf 1144019869408149568) (lf 121506572181645) (lf 121506572181645)) (node (lf 1581247) (lf 7822284265248361283614) (lf 1581247) (lf 1581247)) (node (lf 193520556818512) (lf 16846028880) (lf 193520556818512) (lf 193520556818512))) (node (node (lf 900803498022609030) (lf 3178857) (lf 114362497499206) (lf 900803498022609030)) (node (lf 7046897673) (lf 6420169578360718196752) (lf 7046897673) (lf 7046897673)) (node (lf 48933166964805) (lf 900815588086579246) (lf 48933166964805) (lf 48933166964805)) (node (lf 16577847527) (lf 114359611818040) (lf 16577847527) (lf 16577847527))) (node (node (lf 6420178585566483398790) (lf 10939924496) (lf 91265371144230) (lf 6420178585566483398790)) (node (lf 131404458762415) (lf 7084252369413516525592) (lf 131404458762415) (lf 131404458762415)) (node (lf 16040845511) (lf 116561655005256) (lf 16040845511) (lf 16040845511)) (node (lf 134706483601589) (lf 108860778528776) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 117110136348821) (lf 107212987531294) (lf 1062957271447437380) (lf 117110136348821)) (node (lf 1098977826827436180) (lf 94568469331996) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1108007568553951430) (lf 882790748511567884) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 3326211) (lf 127552744914956) (lf 3326211) (lf 3326211)))) (node (node (node (lf 4630814725) (lf 3260743) (lf 91270471270436) (lf 4630814725)) (node (lf 8191210140077751713934) (lf 116561319460940) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1441187618913452080) (lf 9371909846634584522782) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 876611) (lf 747687708499165220) (lf 876611) (lf 876611))) (node (node (lf 42333143932939) (lf 3482023) (lf 2097240) (lf 42333143932939)) (node (lf 59926403964965) (lf 86871082516496) (lf 59926403964965) (lf 59926403964965)) (node (lf 48933703852041) (lf 7379562419573154644020) (lf 48933703852041) (lf 48933703852041)) (node (lf 16040960235) (lf 107762542116932) (lf 16040960235) (lf 16040960235))) (node (node (lf 97316511015053) (lf 900827138058944536) (lf 1044926379995103270) (lf 97316511015053)) (node (lf 4362477615) (lf 774702703892070424) (lf 4362477615) (lf 4362477615)) (node (lf 14027399313) (lf 139652204838996) (lf 14027399313) (lf 14027399313)) (node (lf 17114783959) (lf 747672308692598792) (lf 17114783959) (lf 17114783959))) (node (node (lf 118207768879251) (lf 94563100811308) (lf 1153049061915164752) (lf 118207768879251)) (node (lf 4362543129) (lf 7379562406379015110684) (lf 4362543129) (lf 4362543129)) (node (lf 12691792317210438565960) (lf 10403037198) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 3260687) (lf 936825694213242892) (lf 3260687) (lf 3260687)))) (node (node (node (lf 4764852231) (lf 3342675) (lf 127554489745446) (lf 4764852231)) (node (lf 125905692565637) (lf 14228676692) (lf 125905692565637) (lf 125905692565637)) (node (lf 1728707) (lf 864785691555921964) (lf 1728707) (lf 1728707)) (node (lf 1990851) (lf 1130537657895387172) (lf 1990851) (lf 1990851))) (node (node (lf 95118293049477) (lf 3375485) (lf 9002758795676143108132) (lf 95118293049477)) (node (lf 130303739125925) (lf 8264925050528321617936) (lf 130303739125925) (lf 130303739125925)) (node (lf 936859236700815496) (lf 7896161325630509187124) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 130307833233580) (lf 1130537660177088582) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 1543675923) (lf 711654507528044572) (lf 1153030368069730352) (lf 1543675923)) (node (lf 1466419) (lf 8265006119719660945432) (lf 1466419) (lf 1466419)) (node (lf 64327403610195) (lf 1130494775062216712) (lf 64327403610195) (lf 64327403610195)) (node (lf 2089211) (lf 140746615619592) (lf 2089211) (lf 2089211))) (node (node (lf 13745439023113) (lf 13087653934) (lf 13745439023113) (lf 13745439023113)) (node (lf 1466539) (lf 8265096193911231774748) (lf 1466539) (lf 1466539)) (node (lf 1728715) (lf 1130500273425743892) (lf 1728715) (lf 1728715)) (node (lf 3424537) (lf 936826793187803150) (lf 3424537) (lf 3424537)))) (node (node (node (lf 1677860873) (lf 3490139) (lf 13288128568) (lf 1677860873)) (node (lf 7046750245) (lf 17046986878) (lf 7046750245) (lf 7046750245)) (node (lf 8412670170696942895236) (lf 9371900847131911159852) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15906676901) (lf 138000520904752) (lf 15906676901) (lf 15906676901))) (node (node (lf 87420906365067) (lf 711647910458277904) (lf 1153029267752779812) (lf 87420906365067)) (node (lf 1433647) (lf 7822320286348798918672) (lf 1433647) (lf 1433647)) (node (lf 59928820162629) (lf 1144019866924712000) (lf 59928820162629) (lf 59928820162629)) (node (lf 7852679219) (lf 1152999579059339272) (lf 7852679219) (lf 7852679219))) (node (node (lf 83417800140907063963435012) (lf 1008913529384468508) (lf 1062963868517138488) (lf 83417800140907063963435012)) (node (lf 64324987412501) (lf 6420178592157042720796) (lf 64324987412501) (lf 64324987412501)) (node (lf 1098995421161226388) (lf 1098963530357309448) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 9445881521099197104318) (lf 1044909887320686600) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 10268885140) (lf 12080144436) (lf 10268885140) (lf 10268885140)) (node (lf 499757) (lf 783713201681711134) (lf 499757) (lf 499757)) (node (lf 8523603999) (lf 11006148635) (lf 8523603999) (lf 8523603999)) (node (lf 3457321) (lf 9932832788) (lf 3457321) (lf 3457321)))))))
set_option maxRecDepth 524288 in
private def p40160 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4c4e26586b4a623207c46b530f91ba225432248cb91b6232a949d293010d4c3641d929ea5ff4bfc043530b804603a2984c10f02b14c1e3f187eea60b0adc1f553038a460562949d29310611cd610e81aa8e631cd431d8730a60300d42d352ff8f66207c421929ea5fb114c348858b09154bee18e925885d310c4309823a85b30ba416c83eaa5f348ac41d52f590824bd435752f78cb21bda97ac8831145169e228866f0ac611ba2d2c5a50bae169a979c54f0b454bc62b2846ea5df1a442c9848a876b1a94036849887670ecc1eb83b4a5db010409e92b48f7b23443de52eb8022076a3edc8b90fb50e8e2a09282873f0e8c1e7839ea5d308242fb841d0ede478c11852e78c1212342cf52e58bd64b8e3008628a5c3071430685a2a5bf064c2f7857c8c5b180c316522f885e48ba96ec01b01c94b6e96d8ff703da420a96dc1eb03e23ffa3bdc7410ef54b6696c92db20960a4c84252db852e0a7c82152d99e4a3c6c14a8f14a5af09240258262a5ab10542fc9270a5a74b4c7ff908303c2407a969d2d31fee07a47f652d383de078c80b46e182ca068a36ec5eb0c51192637086490db94b4606392770da60b44967c8e7100b22fc40252cd854a0c4a135c68504d54b2e35f86f6a59302b407052c7822600b2962c42707594b0e0b281daa583191c32486f6a57f1e2431748578f9a14344168856a57b176c29352bb82ca06a295cc0ad023d4ade30485e8a56b02b407252af83164aba936c42124d918c62e68630a567180c31486318ba21492240c4590bd61202317c6310b9a18ba958c5ed250520761e5882d10394abe2f7843ea46310b491842278416089a956c6070c514aae05680e28aa3154438552a99076230e46e88c2a54f0934158802ca54b1dd437b52a388421112950c01f0cc54a7e34a848988a6122218fc31f0eee1bda94ec45300ca122a463c8b9118d4a6e1b383eaa533092c3518662a52f180c29352958d4601ac13b529391ba1eba41cc83911b61eb26f8ceaf070237c2948c56b251f2394432c8d910c91c2633187610e1217a23fcc2410ff20962470c413086d1e8e47087a3110e1872946c3f3087111b6228846c890b114c242528b91b620e2944d2892516417c13c904aa5170a44142903ea5134104839827f20a94a1e0ba8ff88e0b1d84382528588a219a4259846ca507180c31447058e0a17a2940d281026604947e752819f1204b47cd527f82ca0692075c1c50c1a08fa073c0e7002603aa93ec537026d224e2148892a4e349c430e527b8ebe182c3a5877ca4f310943af87370f0a1df2439c41310e549de1ff86d30ecd49d61fa85f524e7187c938c43b24df223444788288477083411d444d8c0a1132936c2af069a0cc2227c5b70c3111363af8787047b10943bf42198baa173411e41ad840e18742b38218834f069c00a81ac8143113c1e6844c813f0284008809ea4d7014423d47938a2e16823c8c00f0f261e42934c0b101c9499e30f92658ee2498e4768884a4230d3490847df91b21f7a930c42f0f01497e33b8478a4bb19e435a525b849609da3eac24b0d5209da3bdc42b0ef51e763ce87d48aeb0ec42d183670a9e06aa2b9c5730aea17a292cc24b0d3a09da92bc0b30646047a92ac36f07d5494e3928758a4a3116c267869b0931493e1b383aea49b01440d4487387ea10ea3ccc79910e61702436c20b10d91e063af8780a4971164240524988b20924029802c9ba719f423c48b18cfa12023e8c8dd0fa1166e46d88b08a27143c289859b0bd137466e98dd10bd1491e342805308f920de44188368fef23743fb47fb8aca2d923d0c7a10ff502de10880b6a48b0c6418a83eaa48722e4439486d8bd20f5411447ed90da1fb2383c3910d061c1c39352418a2e145419847ab8fea187c3d58890a47f0f441985237a46e1fb291ec6e3066148ee442861ea3b317b48ec5239881a089291bc8ef110948d60ce818b005948ce0c38197005908962f78224a4631844106811d047948be3af860f0dea1dfa916c8330f6f23443db5225841648923e9c8b90fa522a646888a890271eac409522b91ba20c2434c8ef10d148a63f188869007238c4015227a3d2221a436c8ef11bd1e963d2886ca44b101c11347f9906e220c3fc5223880a482a910c5c110622374438477b8ebe1dea90fc83111ba228290ec81111b2239290dc2af065948663f488e8a42f02e4364920aa42b01fc78c521391da237a908c4050889483e1ef8334a41b093412783eaa4170abc17c520986962c02903d1f908711e9e3d387c9026d481641187e391c61f8a3e5d1f9086d1ea63d487caa407117422f85e8a40305b4386857ca3ff0d9c8fec2af08120faa8fdc207043147e68f48822a3ef102c0c8843ea3eb0d6c17c51f3844e088c20581a8a3e306641024893841a070c11d482b8f5620aa3c7c78f11261912404c8bf1011201e4778806a3df059401651ed841a08f28f5c54f0af947a647188e0a3cf20848f2c8ef0fd9478e47987f3911e1fca476c8ef11d9478605c82f8a3bf100c22251dd88120bd28edc8ed11de20828ecc40d044d475e20983f3040e0cec21d80c31052086c3f4c7a90fd1475610380c30436474e09b87e311c61f1a112c20b0326089221fc20b044910f621f83c10879474610383f30431473e10485f9082a08c28e6c6c707ca17a28e5c4ef0a49) (q (ReplayFast.packedGroup 6 0x4f9e0358096a7cb18242cf53e380da134c04d53e18c2208ea9efc04709b2026a9eec6a9021e496a9b5c16526d64b0a9edc32911b94f6601681cd023d4f5e21483b08917018c24553d58df6169c399887b106918ce01d85010c654f4e402880ca7a3187440c88868c6714ec42d885924564a2c31953cf86ce0e629e6c6a724b54f2e1b7855081fb100c1cd40fb81fa000c07d53c991421aba9e3c7250e46492a9e1c8b527854f162ee85e70a4d4f0e18486e88aef15dc92553c1890614a29dfc6510dad4ef690f86aea7771c942bc522d8cda029401d82c701a248b423648d188462342942c5eb25054426142910890bb217494253b988560faa9dbc7e323a14ed61e88226a767199c35753b18cca1aba9d7d37d0a022176419885d0a754eb642487e0a75718543c5537d80764df29d4c66f08dd1e563ca80f8a74f011c9cb53a580da02729d1c407087d4e861b4816aa73f010404d539d80d6026a9cdc24b005a4e661b6816aa72f19dc23e47958f7a1e529cac5d90c514e4e2b28afea7230c7494a538f8c0e08e29c6d0452092163480a538b80da22729c4c6970a513946309823e9c9f393c72885e8a70f184411c53858a0211b2319c63308d94e0e03488d2a7031a8424c537fa09612f4824537d8a024a129b6c75d0e061d6a1cac3950af14d7e33e847ca67b0594469531f8bae177c29352f181a600b2977c78901414b4630391eca3e717b42058226a3ab1e0c31751cd8bda088a477d2830c064d9a471c31d11bb1a8c92d48db8c2210c48f648d98fa6003a469c1db0852234630891ec917f1d4c05048b98d52126244ec69b0931226e941860326bd22660f1931e912f116499e488f841647ca446c3fd23a9220e1ff92d091031d8c8e6487f80e24db243ec6970d69096622992ee845b08241164233841208ca120c24104b1086e103821a842b081c10a4217840e085a234c45108d111ae228846a88e311442384235841208d2118c209046108be104822e84df090c137482d896e4bc23fac82d0fe91fae41687ea8f9b20b43e6481b911e206a42ac88f1119207e44788549003207c400479f903e1e7a3e1c81f0f85203e441880e8f37220c3cd4875910621d2420c88310811f0644187c08f73220c3dc4853917e214a423c8bf108d1ffe45f87fe8f9322fc3e4481191b2204240cc8e31031202e471880a909323bc424479791721e5a43dc8b911a513b646884ec90bb234442e436591ba0d923dac8dd0f69205e46d88168f1b236c3c64645913a191243cc89b0c8921de44c864490bf225c32245cb9102172a426c87b0b95212e43e85ca909321dc2e5481b90fe172a40cc8790b95153642f854c89db212c2764817909213b2407c84d09d90f2e40d83ca901b20641e5480b902e0f2a1b2c80b06c9200640783648f2f20341b242ad90020ab2007c797001d1e563ca800e8f1b1e34007479b8f36003a3cfc79f001d4c8e10593228573017c15c537b8bda4ab21dac45b07694c56256931484d70924135529584964a522a8c7610aa14a7e032929e81d70834075526b88b249aa10cc423043148462109210847b1d7c11e4dd388b2374a458c4591161497e22c925ea6f31a7492e525780e2495a8ecc20b23b105ae107816a8e171d8438547798ebe1de23bec75f0ef91dfe3af877e8443082c11042238416088a114c20b045109a6124826884cb092413242678492099a23dc45908f51b1e3b186c68933116c24c455b88be156a131c24904c508e61068238847f083411f4237841a08da9bbc4010ec911f622c847c88f3116423c53438c1e4d0a99fc6a5267d02ce12680b2a63301c498c5375885649ea923c459248d4dce1ef83d9075d09de016865504ed4dc62a7859ea6df06ec016536d8286026a9b5c0ff00594da6035824b063609da17ec4f10bd10bde17b83d105f94d9e2e8852aa6cb1d1c2d152f1807a4bc29b1c10f02ad4d862e6935f8ba2149a9aec35b23fa0d728ffc42723fd1ff640f87fca6b7182c93053118e661f7698887dca6b301ac04e53578f2220ea9aac5df0b514d4e17f80f890c7238c43152f188a219a49785351a40a10d2245c45309154d3e01181aaa69b059c2f4446f88a211ba059c6c301654d2e3448488a6930454016448b8b1a122a9a3c0b10bd14d1635f86d6a6871bd4930534182be078c0dc45218a4217a299fc45b00ee167424c48b38d6e225637486451166237444a533d80a211f245bc8d3117222da933c417114f17dc933400b8d1a1adc39988cd11ae237440f88950fba191400581b88a5b237445345298a52176429647bb91b61eea45ac8d111694cee163866d0a0a4c6a99cc60f24054cde087809e902b23bc40a83caa66b159401e8180a6674c9415c47b38f66021a998c81f0fb94cbe33986bf0db518ce31984888f671ecc40f8843090f114c243483188a207bc418532d88a220c2995c747076523560fc809c8b07010c04b457f8afe173c2c148318aca00f42e0887110ea2374441883111aa11bc31a8732a6531d1c2d2447f88b211fa993c489264b03e43de883ca64717bc11153218bbe17642cf530d90622374032930ca63f00f42b2815f08de06e441787d791b61f5a98ec459009a11f298dc6b70da94c6618d9258862f195432b802c85b71a3c37442b98d1e1222059c31705b602cc15c53178e6e198a98ac05925f9) (ReplayFast.packedGroup 6 0x364c6d88e871ab2557414e925b0d3a3952743cdb11b265574147829124b61a746bb4e818bf20f0a6d8cdb11b1d3986108820d2ab536c64e083d307ca0be46c98d97008e36c472b8e4a9b63011c148827918ee141476192591cd1364e108820f2492270402283d307ca0be46d88d490506364c92d869d053a36b26d8c2c71b62395e2828c769b6335a41418e6924b61a7414e8ec293830f4c1f282f92ac20f4c1f282f91382365c6d84277849609da6d8c20f0422558a6cbcd972aae36c26cbc2c3058e395a4e0c3d307ca0be47478d971c860b2410782111382140c2828e871d021164016824b0c9e398423e84d704fa3582ab1c9cf139600b2ab0c20f0422099c124864d0059557e20a84389383083c10889bd138200b275dcebb0a0613fc6cf4ebb9b4e141475d555daaba09e41478d5caabb38fc1418d58aab7051408f5559852236b2aabc2c51b2155560d8822e8f33162c3cc92fcaaa7033410d555188be116c2d0554f8c1a1d1c0eb85a2aa9b1d8c36285e8a80317bc05a80ad0bd20f5411341a183425002aa5c1cf03aa00b2aa4c5f7040e2062aa3c4290c1a075c11d55458852070c11b55438c1a071411c55418c1a071411d553f8852074c11b553daa5e48a430e553baa5e54e6914861e8f9b1f3444855378bbe17642d143c384660b5691b861c859f0b541e182ceaa6b23b48f2841d29fa08cc37180ed0a5d4d5630493550a5d54ce2a78609091a4b9c2d095318e5206bc974552f87fa030c10d552d8bee17e4612552b81da055aa94c7170ed24a3ca93c5490b5e15baa92c7410856548e307877caa4306441cf551f87e20ceca8a46598cb21c9a199c42f24f50cbe19983d9065d547630481bf0b45546e0c99322a9eb102ca7a55198e7e4d0aa8bd48924ed545615282d0a9ff1d2ca7f5513832615eaa88c82b0b95543e2f691f6a3b7476c3b7550d884a1e1ca80550b854a0cf444155098aae05aaa83c42106ad5416021809aaa071e24224550188061122a6ed4dd11c953fe0e583b0a9fb10742ff8770a9f7181431554f989e202daa7bc42106a21112a7ac191044153ce33f8266a9e31e24a4f54a382da528aa71c42129c551b61fe946d0e2e1fac47594e0a5ef194c97b54ef8bda0e8a91ec0ed2479099633f8264a9db101ca2654eb88065132a74c5eb28e1539e3c2922ea9cb101c22454e386a2477aa70c6d30ed1537e30287830c555376432856ea98b13c4a6254db84e24b12a6cc70d26ed535e20b876ea9ab0ee447054d3883e1112a68c10f0655533e1fd87170ec9533620680dd0442060c0c794610ba2022401692a7295a050c05b54c981b65322a65c2af069e043c37a842f0661532606a802ca98f1e0ca4f54c5820602daa61c3670739530640d88e8a97f1f2c3b254bd8e5206bc1d954bb886e52e68fc8766a96f06642be54b58bda476421f804901ae060c016438b87f60e2c3b254b38d0211f2a57c40d295d219e2a9816a9027219c409838ca9631fac43354af8bda5182a56c0dd04420be4179818f295719fc13454a988021b243b354a783220e72a3bc405069a51daa52c54f0b41528e386839ca9430374110549f8a8218baa4ec5410c59526e2e783a2a93305b41cf549783320e72a4ac5eb0745524e038802ca923125c0e485a4a8bb156ca20464b8c965172a47c5ed291b1e24a45c6030c55522647488550c31112e3c2844aa90f181c44942cda59e0b32a34c42d28d1521620e876f2907478c119521d82e647ea1c5d21d071552061ef82f4a8ff0f6417a547d884a1e1c225547b833e10faa3cc81b11e551de210844aa8eb108419854738f12519aa38c6010c5551bea328506a8db0fdc066946b82fa0852a34c10b25a1519e2f5862aa8cb214c3f35463808a027240fc81f11d1142647388530a11518606e8226a8bf01449af545d8cb21b5aa2dc41f23bd51660278262a8af06bc39483b0a8ab2fe40668b8aa8a719e413254518bda4892a27c5ed044d513620f8448a4fb031c079833d046649f4a25c7c90fe117162b285c5248600f441a9402a89307e4961522183de159401e922108dd511e33c9445808a099aa21d38b09a6072c04e538b89a64e2aa20c0490356082c10f85e8912f19dc44b51ef80de47ba406c16700590c4e189880910194ea62b493a8a7b701c49ed543f80921cd40d5920d25e150f60258266a8771a0c132543988820faa989c677262550ae342942aa86f18348f6473580921cd2a1ad1ff24b550ce027839304c610343705431809e1a0c1cb82688b2b21ac2ca542f809a11eaa16c68500a6492aa0fc31b283d50ae029847ea43f487c23654298cee135498e541b80a64ff2290c6772835147628e8520a84f19c423653858ce24e12a12c4d50d69508e34d86b4a8430d9c1d8541f828e0d5aa0ec07527f9506e265847c806300c4091883980aa0ae441c8086a833219442654178d0609a2a0ac367084e0ec2a09c5cd0b4550463238266a81f1024905540d837e05aaa05c1bd254d5026022806b27f9501e33c8266a56f153c95b54058bae18a2a01c56508dd5006392857ea7ff07e404b53fd8d3a19e49fdd25b04d247fc13353f98d0a09a29fbc3d905f14fd626d86b4a7e7011c26b809aa7e31a1413353ef85ca099a9f6c48b0b1a1e663cc883ea6af057c052803708a64d5c24553eb808a098a9f4c0470135))) (q (ReplayFast.packedGroup 6 0x178c0d785a10baa15ec70d8e231bae2dbc70a4da785ce53ca5b7c58d0aca078c5b74da390fa14ba6cfcac5019a2b9a244c4a3091136462f385dd26324bec2974d6d82964e7a57ec31b00e2238c57e4caf841e08446574d698bfe08ca57ec5e70bba1f5429249c188021d9a48bd1e70871236625d84c31d7d1f5603c87d4915f208c21a485d91b206023c8c6bf07b60f8433992990e760ec2347c6730d6911ae39f859e85b70b6c705829b1c1d0b6e713868f08d60b6c2f383e50bba0f6c33984db0d6a1a5c34e869b065a3984297468f85b61a3c3c8885d1a923b8a42ec7911c160a6c74f479188d635a41258ac9115e2bf43c884a709663ada3c8cafd115e35a434786a324b60bfc705885d02661b8c235824b159209b44e08eb70f221a2402f8916938308441078d69049627040168e0b0d1e4f6c42e81330a02055c48949c19c1622bc16d8d6908d6092c564868f1a92217409993af13812bf670588af1ad211ac125820f0422116c0168045052238024e0c04515f922be16d8d6908d6092c564868f1a924f6c705885d07ca083c1e982111d86140401d93c508b600b4022804305e639546f382c30ce2270463584b11dc9217634782db10ba35246d6485d9c1635a434793db08d6092c2f3820f0bba084442e8045005a116c293485d85223642347cda308d635a41258e0b041e08443478ee31b62116c01680450522411a347c46b1ad2092c2f3820f0bba0844347804510b91a3e705846b1ad2368c347824b15920f941e983db05e636c43ea83311b4e2bf408788ae95fb3b0c1488e4a90bb00b422d85248d1f0aec42d8d9f04962b246b6868f096636b41618e548d1f092c5648d6d041e08443478afd08b600b40178da702660b0c280885d1ca9369eaac8d909b47179c2358d6907ca17741ed869d24b60cc46d185249b3f369c16190469adb35b46cf4da387b60f849c584d3266e35ce0e58d72800714040014d8782ee54a26c1ce01051a383a6bfc04303fd35c626986b495fb179c2ee85d50bc6368c1618e4e9593083c1088459008e00b2552cafd154a03345644d6d8586392a6b4ce0b1c0a0a047074caf84920114016485b808a5582347c4831b6111ae16d8e0b1b6a1a3c657846b0ce64d146d84003893a00ec29d863310b6000c3da80d08f233b246e293db1cd111ae4188d7682e348ac3c8817108d532be6da8caf1c4d35263399344995f382c6578d4905323aca6a4ccaf1c16352414c8d9a9a9332bc3478e0b1a920a6474f4d499c1632bc6b68d4905323a626a4ce0b1d76140470585d50bc61d4c2bc82991a5a158c7564caf8d1e35b46578e0b1a9235c46b481330a022c1c9ee81549afb0bcc3244d738e8e0ec26b6ccaf0d524c4a657c8811aba382c1408d6491032204705483185323a92347cdb51c4e3a1c70582db07ca0f4c339932705e6559c6a48caf2ad635b46be868f0422083c9248d69007635cc4188d831a9b1d446c348318d6a126c2c593d51afe50c46b288311a9932be6be8211041e49241f283db0d3a1a6c34c83171aba0cb402783071a9a360c6b68d690bba17542f18d730b3e15ec2b2858b195d55ae26786b4aad319cc9df86b4aacf382c14c8e0eaacb15943cc55638bce1774297555d86762b42aadc28f0532391aaabc53f023d4c9e32482daa45b0f4c1f094532ac2013c1ce4e8785b61afc743922d0ce61b62916cdb51c4d3aee14c8ea0922f02949934915922e16ac48a4e8785b61afc1e983e51caf0bcc6dcc67f0dad36d6705829d1aa936c62f385dd0a49365e02886e09b271afc94c4d8f8a7e056a6c5c45908b6138218bc20f04220c5a5cac69d0d690b6e16d8e0a9383118424d8d930ff211b2457c1330a022b2a3d0cac9172a031463542db85b638b237cc0a5024a034216dc3d307ca0be44e082db1aaa1be40238e15058e395a37ccd49008e01140218d971b220a446d686f90ea636e237ccd8b1b22367c1e985d507c2178c6da83a10b0222ba16dcd8f05b627043d08db11d0e1be414e85191b951be614e86f91d86014c1478e548df304bc25186f89d0f145414e8ed49b631e8409782c700fa0f4c1f282f91b62056c5654db18a060a7477147a1851e1e826c9c20b172e17542f1817d0af631ca4ddc0510afa497a3d0c7a111030a641418e648f430a6416d812f041e08449ed8e4724924de424d8dc31d321be6282922c85b70b6c14c8d9b1d5617542f389c10bba178c44083e507b6364c19682db051e0a7414c87a1066200bc00b801907a60be409786f9137614146d849bb858e043c56546f98df23b0c336933b0a0a128c41bc8ad106e11b237cc68f08a60b1c35b869d1c8e3a6433c866d2676141433188a513761be43c747a180a6391a16dc9c10f420b6c2308e871d1f0a346b242db8f42352416383d307ca0be41ed8d93066238c435b82ff1ad24cec28288a50b36043c56582db1d1d1e861f283db1b260cc408789c1008e38c43d08e87051a3a623d0c3e507b6364c4e080451b2e17542f380430d6e0bfc01783d305f217742f187a11b224cec28288a51596166c09986e9208e1a3c9208e4e8f430a343d085051b3522be2b4838718a91e8633686b704162e5c36a88ad115e20dc3d08471048205f46f04e8f87ca0f6c6a48d6d026649046b84e879d0e014c0238d589d0f35a40228e4a9b633adc28b8eba9b27) (q (ReplayFast.packedGroup 6 0x1ea63d48828ab0f10fcac3822698930d0c1a48c48ab13012ca03558780920392ac2c227087e012495a5583a40a10f2ac0c3492aa94a069408f9520de049c7e5557f82623e52abec0f3046555eea5a83a0aaf30fac90682b30cc555de8f38434aaeb0d6483d557386923212ab8c25b05ed55be30984310f0155b638c88c710ed55ae1a188729d8717bc76142d18da60b42ab3c741268555964158438aac74ddcab0c16d0e1a15faaaec5fd0465556e20a8232aab30d6c83d555587ea49dc44188eb078e20ac21d555388520faaa8fc8052a3d54a60d781feaa3b0d2c21e53ef80964fba916c40b245953fe2fe8230a9e706642bf54e1877e10f2a66c663290a52de13983aea96b0f7c17d54a7871e0beaa51d1ff06b5524e17b82fb055e0d6aa42c73b0e8a198a168c0c705a14f5e1b393d6a9032014168547b881610faa30c6090a55512e24685a4a8930d2c21a527d883249f2a13ce87299918ce24e86329ac3130c6b047fb89721feaa00c20b28014cce02f9332a84b1a0423c4e8f8bde3a3aa0fc6872761500e1a1955c8913016424453f1885653fa6c3c3fb1b0d4f762ab951ca7ab153ca8953a98bfa55529d3c5ff29094e1620594a6a43b0fe490e53538cee5092996c07927b900e601c9384a64f00f4a01454d88ae1532400c24710011e5e123879686cb091c1b242ad848a0ab2276c45509d9203e22a880e902f115440b531787fa554a759c5ff1d651cf6307873c9ab301b46ac5313807e509a985c69b26254c0625c9300a54300f49d4529380d25122931c3ff29c149462069460a45b17bca3d425980c6096277cc42325a13bbe20382249d3f184474f45778d0215da775c05327e13b9626c93a6917301e445c426b80a609aa76dc41d23ca23b476d4ee38846550276dc5ff1d6608c439481af0b453b56303862a9d9310e490295529d8710fc11380ad24693afe0ce82289d770fd43b28eb78bfe237c47591e511da20ac11994fd061221ca759c41d0edd3ab620087e323d247eca5193769d5705d4752c40123f53a86302842b0ef93a7e216811d047d3a662fb861c9d1f067c392857c9d171034a5a4e8781ba53d273ec42906ce070c738c741076136ae2fa861c9b5336ac6d485e89cd3075c9c34e658466512c09c485d814a00dc42e4e5b8bfa06c41184e558b661882728c0ed0465392e3088e47821a47b2721c61d1c4f498c3b74e1b8c2610c43be4e018e4a52da6f9c1c308520eb26f6c32d066202b4a494de1881252041cd473d8de21cf43bc4dd78fd623ac3b34dd18f06181439f87789b971bac3314dc38802086a6d6c0c50435369e29b8cec9b371cf498b4d91994a33cc1a18b009aef10c472847358092087498587349ac319a49de93009ab313446b6457780a215da6a6c4d3274d2dbe01f867108dd2b2670a8e23093e386a440c6730dad20c601092a08ff707b43fd43e187c22a2c0ba8aa087c305f40bb8a8485b7489c3b3402f9c5a00bc71382db07c11eee24d924687c30f8414f829d1cf90f864188e8a85b719cc9a283e10bce0b6c42d8d55110201c403c95628f23124426f45e780962b221f0c85b07c235846ac885b1d1d0f861f0955b1c850f86149828f1cf900be716802f07c2179c7328e468bcf179c2ee87bb1b061e445b78d511aed2dbe3c88d4d07c21d3c5b78da705ce00449164d779a9a1e441f08d7716dd1e46471802100ea1e426bbcd8309361eec2f385dd0baa178c6d3804f1aca004497d8dd11dd63b6c77c8ded1d923aac02a81f12ac935362ee86e31b061eec2f38d4d1aa3133c2954d4d8f76179c2ee86e30a5d2dbe72d82931d550f865b78d8310b61eec2f183e11aa201d41d592e725f636442f385dd24a214aa1f0c85b035e0f6c1f08d4d07612dbe42d8b6f1cd2013c6d34d6580a6369a5b7cb6f0e9e0f6c1f083ae96df216c1e983e11cd20e741739452805f00bc7164afd918e1c623ddcafd00e21eea46cc07116dd1eee0a38b6e805f216c01787bb1bae392a3ddcd651be635da017c85b1aba369c173804f00960044017805311c63804a0f8d5510b635746e18dcb00aa23647728ea51b5a3b0c25c81f1014a048c04388390f5a3b543dd93530fa9236602a88d9053e37846cd8e991d4207b44168123252538066ae801111c639526aece011aee35741448d649b973aac14f8eee9b87372c14f8dc29cd3391c6ac8d5d04f63592732c2e70c91398608781529cab17742f38afd0a5538c602481529c4f216c6aa4e0f9c1e0a7c7134e019c0238c2723ce4705260a1c71f4e479cca09f47234e4b9d4a0a5c7234dd7853e375a718cea505163992700c29f050e39c26f9c295053e35626ebcd77052639526dac1cb03fd360e34e868e96df0844106831b023d2b2633f82ef04cd216e42d8e4b16de01a4107820d1be6092c1d5869d27222b2471b868f1c623854346849b09a636d47118e1b03b651242c581dd265a375a5b7ce4b10b62dbc6c18df39c0238126c1cdc50086083c1e9820b07b617541f085e3049601ac56483b10e9e0e6c2bc81aa96df392c6f98e011c0a092c035869d15921a3c26981ff16dd216e7008e0500d6382c16d885b1b053806707828104f63802727c4dd0135392e7078e27052a0a6c700ce011b8a382a42dc2ef10b5379e0a185269b8b01146d34db58bba178c269859e9b6319cca114b6f8bba) (ReplayFast.packedGroup 6 0x3e16204819b01be0882707c0971c16010c1104e0b8082025a6f0d2c7046d37666ae8d67053635e26e0c5cd0ba214ba6dfc7ef046135766b18e7f053e3a32657ce7f1cc60a1c6b14ba98d321e0250ac48d0c1214922e2c3df05e502d63bb80b50b8a10242228c99142a04841a08e0d1c160d9c1f58ba907621a9c92d80712a7e3f2c0798c20975341a41b3807524b61a748398295053e410478c825b28162ea22e2c409088a32642048445142a04841a08e0d20d2382c82a828706ce0eb478c8069175206f46f043179f0a3d3205acdc12c423574204844906ce1024ae780b507621a9c39d875124b601ac41895d91c1e355205ac36704961024090807524b2496c05a83172c264b6416b95d11b7d0c5e32a8367081206f465792d904b60b9416b802d062e1712657c40903f20e6412d82e505ae32bc01685c587d6179405b40b580ea238c92c87d511b2495c08f83eb002602d42ed8e111c52149414a829f1c06355c17393e70136135c71781dd03f2389424d8e170cca17146ec4dc19aba04841b38dc12c31577e35395de9b8308341b384090386074c5d4925925b20b5c1f58d571c220a7c7144dbf9b7e37041f54d5dac42589c204844906ce0ebc3a383ad08121d443a69625073a4a4c6ae4dcb80ce025c009811e8e7b183c39e8dcb0efd3c5e7038e11051238a278acf1505260a1c81f4f159e2e09ec78a5629ac520a241438f24ac53417c14f8f16ac4f0834b12c40906ce57641d795cf0e8a1cecab95623871e0faab10c12106b52ea620480691752025ab0fc1c32c3237cab0ec16d0401449e8938f4d05264382affc611047657fc8f6561b852a40fab0cc3b10d4e496c0388236ac2710249f38ba984b62ea2ae5c76f1d5a23c2ac5c40904b6066c1cc4dbf91b236fa81dd185207607947c1521586ce47d63a083aea3c7010417947738e521dca70dc07511c5378620483eb2b9606549534b25855e0cac90d80ed0dc62c946b44b8984ba3782592d1e329f91dde2198776929b1d0470d4777a42a2c941058b890eee584ca5183bf12991dde3bb876b0f16423253ec56322ed1dde5c49215164a082c3bb961323fe528c3af8a7c8eef2e2409083730eee027c8fa8b78a42b4854ad0958aa42b56840908b8906e61ddc04f835b242a2de2b0bc42d23f958561a59068ac270efc4a856118e8e075c1d8560d8b362292b02c5030ecd57c698f85a09f0b3cec13f8f84964b0d2c59254a386ce573c8ff87612c092c960908b250ed61e2c71d8e3d294641eaac5c76b0f1657c2930d1fb26ee05b4ac54ba980860e62592cd47164a1d7c217836723fe2ea42ee874124c20c741d751f580fe3c6a592cb8902425834acf835b164a0fcc8fa560f86d205941cc560d9a8e184c21891ed06ce1d04ab793db075d47d621d91f51045582e1fa8764ac131d2c3c05607835e512ab02c36723fe109c3b194ccac07182445c56018e4a06641cf55ff83764b1a15bc2b72b211b1e27786eb0d8d57f624684deabf756b46d655f9a10e410c1648f96abef05b48fd55f587b20beaaf9c3f31b5957c60909558aaab019c03781fc97132e24aaa55efaaca23d2af6c48d0a5157ae75995e9a3c608c2a2bceb328ae08c2af3c7e306925796411843aabc3093cac74b89abc21dac3c58e3b2bca2e2291ed4fd247a35a25d4ce0d17515786af08d46abcb38f48ff55e3a432370aaf0d5671711564e8f487e31b861d9c05c86c9281d55d637a95929753382c8ff4b8982422ea43c595a12aea2e2465c51f5a3d21f8c2048ead1b861d9c1ef91f497132ea4ad083f52bc2105c21d882323d21e2c5c494f520f60b94acb952097132ea45c455e19752351aaefc07124b557761d995db8faa4ca2aecc76305660faaae7c40904ba1c8c1cd4b8988260d0c204836707ea10ec410882323ca23b47568beb2bb2573c5c455d986ce10a46f981c307621ca4353876f0be608fc08c925aabaf1b8c295557d8bfe55f2aeac7a902712e266b48b88a6df07049b74be380ce026a5d4cba906ce56841fa95b12b3e10ec41191e917c6208c3f195d3990a54bc5f44ba9ab4239f41b393f12b3e10241fa843b1042208c8f291e91d5a2ea45f1d59727092ea65f18ba8aba331040798cb8a3eb02e436491f4ab9f2e240798ba8ab9b56b48fd55cb88120fac1cc825b254d572612e8723073d571e3a0956e8f4f1e9c3f852c782324b1aae2d1e704612f8e5c4955d17c5570e2a792deab83106411955bf854a220c67d534982364d22adec20f06d247f208bc4012b6e47ea088c117022156ee12d8195073d56e61288398aabb03cc20c955cab6f48649bb55b584b64aaaad9d2b900224ad2ad8c613112556be0c4819b005956b6902843a9d3f070c74f55aba3ce10eaad4c39f1dd615faad3d1e70465567e209841518091ddeacf8d470eee1d04ab795a119723104209887301e620848f2822d046606bc2fe944b1a8156861a18cb88eef351c674959f2b421ddc3ba836707620ebcad2c6a32b4701d492d55a186b60d2c83d559faace351aacec3df07a20e6a088c1110059566e0c2802cab330dac3854b25964a0efc834557394ee29ec3315555aae634d4aaa8c84ab2f1c343b2559581da04e2ac9c42f2ade0abc08e8e9f07560cd29adc73f26b5564627786c6ab1f0da4016558d8e461d526ebc3ff1bae54baac5c70d0741)))) (q (q (ReplayFast.packedGroup 6 0x351c05a8ce92e3e5c94b1b82ff2c82343c53a8a791882105c1f7843b1042208c47691e91d6653f43468d350ece1d9436786cb0e222252b1bd6371a1d5c9e0d7872901da1b8ca9b96589d7f17bc20680df1d7d5c96090964120f65c8e918835aae4303cc732557d883655f25efc17317bd5c7eb83971d880a5132b8dc4272d79541ea838448ae331d1c0ed571784a64102b8ac41f088d5c4e3048eda98b30fbc1f88c58ae23070c0ff5637ab42105c05a8ce9197231041f79636ae1f0fd43b3570d89fe346239cd37305f5155639c85550b3d58fe963963f00591c263528708ae17118c2b5552782ee549ab31c2a507ee202a3b4c3fb0ed15966304965928c120263a38756861f1fbc3f8880b10120d7cb31830eae131c1439357078c92432cb4ad69519095c161dd958324395c0e82196adad5a47eab80c025003e047ab7fc42b0c1e5be43758780adfb1d043c056fb8d920bdab7cc60f0cc6366c3788780adef1d2c97956f58092068ab79c3cf05f15aee1a68421080a5aeab78c36f075d4d9e2e69366addf105caf756ed89a202622acc5590e155baeb708770add3008c00a80e2adcf4794476923c87171c5c0bb838aadcb151429355fb87e657eab68d1fb26ee05b4b684bdf82ee2f7a90cd6a92432533ab70c4012dc15b8e1dd964524395b8647888f52acb5ac4ab243c98e8e1d6a188c3c906be0c42b6fc42308895b7632386f6adb70db41d856d9a3ca23b45f594fd01da5b626a1c5fd1a855b663718334ac1310acb0456d78d36198ab6ac3cf07614f4e1c0837727a60b2a1bac3f706e90dee1bd82caada710ac3a087850ef95b4638691eaaa4710ac3a087852a455ac620096b086eb1f843f38815100a0dd2188c3af04da0c421bac3c906ea0b2a3cfc16f02f21e7ab67c6e30e521db2b66c41508755b2e17996c98cfe5afab63c27106555b16157920b05ea5b0e02596c18cf209a218ac31526e55afe0228268ad7b4794476945707be48f2b5dc2af242e23c43f7923cad7308c42c7876eabbb1d1c0e595dcad6f19e417b56b583965ace30492f2ad631f8c8f491fb2d5f0e149bb56ad870e4ddab55c7210eb95aa61fc817d23f5485e20087e323d2485a91ec41d24795a9e02181a2a42f370c90b8766ad4b1f8c8fd56a380a64fe21c4c7e510220e22b50d37711d21fa490e569f802a007404b569d8e42198ab4dc025002e038ab1ad63521095a4622f84590af15a2e025804907315a260958f18accb599441056598a5e12342a2565180220692ae9c39d009e0e6aa1ec01b00220392707c5ff083a08c26b4c04127392fae20e8d68816b594491880b4973b102c5f5481facf601141cc40b5aca2559c40f9651084e100c2248785173a100cb28842728b60d9c05a8e0f1a8e57ac6204e0f8416048413892451c1e5a446ab40b5aca2109c1b380b51882351ca2b95d2973b100cb28842708920d9c05a8beb0f0a2e725f5c191287a53d25cec4032ca2109c1b380b51882351ca2b8beb0fc22e741ce481f816a04841ae96588a1b143440f9276aba71f84ae952dd80824b7404d4b9dabee5a2c5ce55f7880257dab2cd6892cb15a660f88f8697d71c34b28842706ce02d46a38beb28ae2e7446f9376ad2f0c743bd56958da634d2b49c5b51a1152663869498ad2301fc5bc568f8cf219d41cf568d891a57c2b45c7e111be54bc93b8bd8abe31824af8568986960d1c63256878dc603b41974261833609841cf55efabde1dc2b42c2b529f15a0e126824b06595a0627792b6acff182c3c0567da9fa10742ff9482acf70e64b398266ab2f19fc36c472386ce1c8c38e94cca60b1d8c9824beb87fe0d9c38695972b6e237ca2b8beaacf31bbc3798662acef074c0e6802caceb155c2f4566d87e210eab28c0b519725944b3682a5110634d2b36c0b5190958462149610ab7f1c942f7966ca87b59cca1e839899333124adf8c98a8af17fc20e91e511da515ab39c3990d060e7242bc0c70da614d42318857027559c63249074ab7f56fc632566f8e5216a2b34c40b03360e7c0258220aaa70d9caa94c49989259a464c5637ac6e5982b36c19f23d50b3e06386d3059d59ae03f8138acd30d0c19e8c64accf23cc3f98e5aaccb23b4759566384da0ebab30c417087525363c2894cacbf10943c29500acbb0d5c22251f9a3f210eab2dc3592cb31e2c83d5657a3f24dda967c42323d9498e1ff9263259e0b42b2ac6111125594e3f488f2aca30cf464255b7ab6e54ba796cf3f1e5a0a547a3564faba259369e683b0ac9717842e9857aa43f141490f56498fc2106c8f2957cac5358a478d905705164212b23c61324052ea634b8ba8ac8b481421c56438a8a42d2b20c34b1a1d58fe0e09386ac7b03b409b563b87e658e60ba91faac6f479cabe563584fe415a13ad4f90de600b413a8334ac670b941cc54db838e536a1c8c3df07220bd2a3fd47f088d478e204825b23c558c62118448ac5f1a8c37b55eb8bfe10741b383af2ba21ca40d795ea842f031410b4d519aa214bab16c5d92c57035c05b5627880236b2b12c299053a0a0c89056218e4a492a3bbd2c7270d02d63bb8d0f083e02d2accc5550e721c74acc40b58eee02d468756198dea0cd2af4c41d0bfe57a4a7e4b25883a2c92b09c5230b49564e2009592816b484405a55d186ce0eb2930c40124c1502e11d806f23d9) (q (ReplayFast.packedGroup 6 0x74b28547f880a51fa789cf1303e212e48bb4f139ed63d7c24f81e91eee4cfc78957e3af325402bf0c5eb0af2175c3155107a20e127c87f57df8bd647aabeec0130022024cb9f57db9d4a5f669838230afaf48749838e5aafab14f494157d38bee0fd430f8885110e23b48f494d70eca1ca43868758a92f0d9ca4b54dda99e1c5ca6e57d187f247eabe7c07124b15a1620e82349f973f2c29456838836390aa89c82b08793b562f795129ad305246b446ef8bd63b522acc1152d090dc61b88558856f1bbc15b43e587ca00bc36483d305f105c622881709bdb5a0c6f655358bfe54d2a56c40d29594d5e02f9356a6d701bc9b553d980de4f6244cc45111313aee20d8ebaaf9316ac6164b57af9233bc2dc8b56af9316f42db8b5aaf7f0fccbdf5139852209e489c4b898cea2e229ddc7470b3d3ade2098eb6a4cb17dc932861c901b1c94b4881a1277620342bf40e9af9203a2be6cf6509663dfabe5c3ff0ec95f2601181a48a5714ac27880e8af8f0ff410d57c583964ca2be1c3f525a90b6e16d861caf83006c00880e8af7f591410d4369830a0da2bdec5f70bf217d461f57bb8d02492abdcc0f32ea95ede2fb85f915815ed620a8e5aaf6701d496157b1867e21ca8f0cead1b860f7c8f0528d882a4a32bd7c30917d55eb693b8ac6ab8303ccae057ab8bb6179429557a98c121682bd3c5772b395d4e2eb9752af0701dc24c40e18036004407046a98d52198abb3c5f90fc21f8c8f28887046604b430f4fcba8c21262547d783151d3bf67e597671dfa04d47e74f519ea211ea457c76723d2105c45757a58bee49cabd1c3f324e55e863238498af3f177c2e8857caf3b0ff48fd574fae9e23ca713ce270c3d5e6e67a85b71a0d5e661eb83cd07355e5ea9f925aaf2b06441025793a4de10f2bc8c023002a03927cdc5051f3516063928580aeaf059c0d255b584925d5a6ecc40905ea56d417c4d5d9bb23572bc7c5db0bca1492bc2c24b2f094a8e20192a28aa302040fa436b86d61542bc6c4bb2329554e106955295ff1024172978c951f2bfc547578d872e08826eccdd905320a747534f3fab5e10fa2cccf3f0b315e2e2fb861e8723102412d95bb07220e62bc4c3f304355d5e12682f48e3f5d5c1a5871eaf0f0fd4b30578588b61aa445c95990cc55e0e2de85b71525306e59885bd18355e062dc8d12aeff2a342dc8af486d3155c1b4577da62e1fac47592769f830b141618fc0aef7491c23c926b0d020e7abbcc6750cf20e6a565cacb15e55dde7a3847aaeeb41c482e8285216d2d765ae8b5b0b6634025aec5b90b562d72b12c41723f13d662fb841707ea49c27a8c0531ea10e4620483909d930ff47644f4f950e16e455d4e438bee390a7a3c40b033601341104f3d9e9e3cf279fd6251e8e0a1414d8f3e9e8f58947a382811eb15dce20595e1073a0e6c12495aeaee30fd4aaf576f88320b524bac0c312e95db65578a9b262e2ae2bb5c0c516f950368399055051241a21b4c36928195da6b4580e2aecf3f2c094812d1e411c7e55783452ead154638f8550ac6b58d482157659dd615ec1cb8578ad13004c008811eab37183cab78431267e08eaabcc4092af155fe0208156aaf7469c8db84af1ef14ee6021959b0139452e838905d04f241223a4c42b0e925bc2890cfcd2102049c7cb50dba1b63bec7cd81231e413bee093812b1df5446e03690ed808a026a86dcfcf1f1204c477e4fcb9f965a2483742d58bf20b5411850d5818e030c5c24f35808a2f8a797c75f06ce4ee2796cf3521aa3cbc13f82971e59435679a829f05123cb2797cf2f0516435279acf3521b609ec1498f2ca1b7448413e8f589e6b43b486d82871e6944560ca8185258d3d46204804d00a255ea7a7cf4f1f3604bc7904f4f826604d477d4f3da0de55fc78c45998b32445488d829f1e7916662cc8f5105123d3a2ccc28b050e452a28ec5990a395d8e0e285a0aec301bc03895d0aea309ec8204acb95b60cec5654c45aea23112bafc40b0416563e906958f07d55d3e42a861e988b5d3c622834715ad5d461a59750aebb1c348fcc3f523f2582a5fed75d06962ff2baecab1067e2ad25fec34117f95d6e8f4927697df5d6c5f78343155d5d6e19d834915613ed67da82c921cd5d662fc8415246f187c91b8232aeaf2fcc1a38ab4aeab106474043c38bf210541e157538bbe14baba8c33f068a2b0a57fc5b915fd5756aea843cae9f0d0419c8ac6a47b23b48f282af069e109c91e574d8bde4942ba5c10d2a855d2600e801103555a7608695448e371c6cb4e5747a62e4814b3657458852392aba1c10d11b55d06a9294ed19d25cec723908d289a02841f6840506a20cdc6a38be91882321465c841d054a0dd40668d34ae7f48cc102573d877a2de2b9dd63716255bee20087e323d2370c3b380b92df5391e30884231c8d5ce69098766ae6f19ec32cc6590dad11ce2398578ae6b071c13883b2a48b4b5ca2c8220874f0e9c9225733832608a29eac5ef27a95ca62f78226ae035c04b948662ae63037c0c78220ae5f101cb184f078e2e05f4783572d808a025ab95c023003a047ab94c831004e047a670c17519c15c96291851909b95c7e3408726ac8309ec82d423d8c1e145411e485b90b60beab1bd5252c6d51ae1fc946aac670644b1994f4a7a71c94a4b4375840e0dd49e98214ac6f) (ReplayFast.packedGroup 6 0x169c53e8d1e9e871d443a78677230a3d0c53eca7d23153d0e3a886770ce646142d39177231212c424f84b91ea634b22d3c67704aa06843a786792c021d44359918522ee0fd42df85a69e27481475245a78b4e1d1c69245bf893e12e48bd93a51ebd169e2d387411a5216d45bd45a78b0a1ca420b85fb29ae0d9c47a95cf073620ac6bf843722f60d1424f8c7084ab1d3c33b80e104aa33242d385bf0afe05b439483bf16aa064c3a38741177633946758d278bf6535c9db88f08b7f19dc359825519a61d44339918522ee12c424f84b923123d4c66d45a784aa1d44359867719c6334c3a38ce50b5a3c4c8d042558ea21d3c35986790ce619dc0708f4d19e60ee412a8d1f0e2e462a12ac3b9231615741dc918521ea3d6c7a190f304aa169c41a92431a4e1ca47d685bf1eeb17dcba794d69a4f15fc0b68d270b6617d45b3819317a654e48e84f5b87724622693d7e11a4d3d363a8874f0d6619e4339867701c23d342bf8f871f7243d487e8f5b0706442c3a3900e9eb7461487784b1093e12e4129917f22f23d6c633806d1ab2010c7ba50ff829e026a87ec7510cf219dc07090f521fa4614258849f09723d4c67e50fd8ea20e0c3a38f5ca1eb45dc1c190fe9f731d1c6858fb9238d403e6858fb98b625f846874f878ea21d3c33986b30cf219dc1dc91850afe45dc8c490f31e86127c25c8f5304a6470c8bd8f5f1ab201b40218c771eeb026c0a782f69ebb19dc33c910d21fe441c25c938b1e753d363a8874f0cee03847a68d051a5a0ee48c291770ce61d44258849f097246247a9c5051ebe46048bd8d591f713d3638b8f869e27338c2318cda9aff0f341e7933f11720eb242bcf530ac63d723fcc5eb0af103f60b6857e81c319dc33986790d661d3c34c875110ae03842ae8f1301fa35fca4f87f91e9a16ecbfa4f4da30a443413d828d228201ac92d835122d51fe63fc808901420d449e696950b6e4614886827b228135fe07080fd0ea21d3c35986790ce619dc42b8f131e9a35fc23197e3160e336c7ba947f25de31dcb9d854504a614e48234d7f813e43f48ba827b1afe44ba7bac7510e9e19e4359867710ae0384789809f01fa3dd48c2910d04f65f948a04f758b5a3dd27c3d1c7234a16b42318f758e8e34c27a6c7510e9e19e4359867710ae0384bf180fd0e2e2bb466d86d308c614d462d919b1f0e151207ec7510d6603f442b4f13afce3c4c2b180fd0b76118c24f84b916d63dd499f820281fb3464369971d18e1038642b86770cf21acc3a7875101c203f4bf380a106a60d447a68d190da631c27a1c4b12e193c4ebf88f6a81fb5f9c07e857f02da3c4cb008eef2fc25cec7a18cd317a60fec8fd87e3110e3c1c30f85f70bea3eb6694873f1a493d0e78997e12e76080c99f83ab1f5a3cec2a28f071e8609ec7aa4fad897212b48b7829321e93cde79b8f3b04f63d7a79bd1271ed622e424f8f769e271d1c7d68f1316ea16c479b4fad96ce34942d98f37afc25cea041c08316cd03f6b8e819681c3215c33b86790d66193c326874f0ea2038407e973b1f0e5f840cb40fdafd63cdc7d6862f1a79038642b86770cf21acc327864d0e9e1d440708f371f5a347c5b885bd230a0ef4671836701f93eb62bf8043013a007405081492fc6068c20397289e6f02240508353028605240cb857f24663cdc05b83d907a2112279bc5df0ba215e20cbcc7d0da634b2070c6730cf21acc3a787512fc6403c21094e501c2338c0cb834d28fd065e5f08b0d18fa448c12980c31f590386359809f0ea21084a72861510ae19dc33c874f0afe065c79b8be301364e7420280e10a8a3c1c823911122272c1c3698ad0a2235904890500f8ea2403c79b50ddac62403e050840506ad3e1e2028f7d883e540a79bc7512899215e3a8971d10ae1d3c33c87512fc53c1e7838b010a662c1a783c5390a6e346242bc7510e9e1acc33c86730cee3cdc42b8f7d1e6e02841ab842129ca3c1c04f8f8720175d24a824f8783fe0eac7c390870706402a7c3d14522213c1e86e81a71f0e0ef454b8b67164e2dc40418f069f0f45cc80791830ff63d6a7bec6770e9e1d44bf086730cf21acc3a88f872e7615147be825322253df663b8c7115a214dc0418f7c9f0f19dc3a7857f0ce619e435987512fd9215e3a8874f0d6619e433986771e6e2bb4669808310ae15fc7c397ed80864e74bf648578ea21d3c35986790ce619dc79b8aed19a6020c42b500b870a402a891c0e1273d215e5768cdb18b6334c671834710ad3cde05083532fc6448c86e97f72fde5fe45b3910b21f612e479b57f799a62d5404297f71f055fe6bf7825316815fbebfb83bd2305448ebf1835106a65fac317912323125cf4bf783bd16d62d045b382530a66411abf7ccdb19a62d5429985bd23715cf6b9e8ce8a2470224bf750dd84060eac7a4d0dd1e6e3d6c13d8f48a1bb448c149828721b9448e877827d22455fde79381f1210d5fd65b88b790b6e2d9a89ad107226a09ec8bd57f397c614ba713c5f71c4d3d367a684b92fe343fc14991769e9b3dac79d8f5f093e09ec7bb87d51e991fe61a9947e88e31fe423851c3a08e470c1c19180a30f31cc6299219172d45168c3827b22895fbe9e697eda312444c13d9146afd7053c05057e98e8e22e2bf3d185221a0a4c7c157e580d64f341a886b31aff0eac6bf939caca3))) (q (ReplayFast.packedGroup 6 0x149a54dbd8c7638a46de8e07051238426dececd1b7a18ec3ac4df587ba0f8c1d84dbd8d1238940ae86a707563b042458df7053637d49c893691bfa0ae46de4ec18d12057497a4e979d363b1c14d90f49c0307a49f64dbb9d9a1a2497a4db9a61a4a826dbc8371b5d36a673982871d4d368e3b1875f063a58ba6c2cd7b220a358a68ec7631b712036754829f1af51d3e8828e2e8c77361429f8d851a3a368c31d85db09061784394859f0cf21d8c3b085d304921ac43318831004e0064b60880d0e9e3a0c744858b14a615942b18ddf28623a523a7c5db09061784394859f14da162c14c8ea28c77368c6c28d1d0cf205743b1876104921ac433180192d8218ec74182991d3518ee1b9807d1b521d3c31d83ab1b1232ba31dcdb705323a2474a8df503e219bc2b1863a9b6f3abc7518df70cde158c0f3863a9b533a5c14c8eb09b4744146c28d1d0cf21d8c3b082490d62198c00c82672d820b9424185e50bb6174c2f08923149601fc4ab8da30b3e29b46db858b1dd23b042828da89b6f3b3c86485051b6d368e1f187510e9e4e144c380c51b75361668e8679049236146d1925d0caa0f741ea85451c021d8c3b083dd07c65332700d50306b5368e33c887d02ba0f9c1ee9379065a329403e8b01068232ba6c2c3e71b0a051c33c887d07ba497434e832d1a3a3834be78d898506381a68ec6790f76362468e8d7a9b1319e424185e50bb6136ca23887d1aae3cd42974d858bb6120c33c887d1da1355e1f383d51b4534766b5866d1aae34746c287511b1134766c08d6b0cf2120c0ae87630ec2176c2e985e104921ca42bc8d750b3e158c2c58d1d14a61ac43314d579ad60574a188d4f1aea1d3c6b38d850b1648823ddc7630dad05763dd815d1c3a355c2568e249b47052c0a782f88f771eec03385db004205743b185e50ec209246d18ee11dae19e470086629dc31eec0ae806b1cda0a247704da38f7601ac6d184ab1dc20a247374ee182ba43f26d1cda31c513b462f2852e9b471eec033815d093617942ed86791b45380634b852e8f77057424d87bb08b2193432a90ef0d6a3b9c76b849f1d891eee24d804501360f9c2f287bb1c0235b40a280b68f77011424d809d01360f8c2f08249005a3b847008d6d0f764ee40de816a9c03126c022809d02ba174c2f08ed12d463804a154ee182ba126c0a792471da344cc7688ed3093a3b82768c4b1093e3b42899ceb91d7a129476047bb87ce0f5413182690cfe0be20aec15d0f76385a460d12f04921a143548e7305063a32004c8c1118a1e3c3db800901a12bf645586fb15f943d68828e8282bb43d40ae84b3096e12ec24d91331ae945066af82851ac544ce12486a922363b840a78e89050a39ba87ac15d096e12ec230849b21ea44cc0368d74a26b1ff41375133a26601146ba51338c8e145c33f84991aae373622d83e70bca0f54124911b1ab202740a780b705f200b41b4826282bb44bc714405d84860dcc04e81dd08a20f9c2f28145029637346d780b700ba00b49dc815d1bd221742b28ee6a25f092433c91228d531d8c3b0845b0d51449e2c58484a2471d8c3b0845b2dad448602582e5027e4ad2888c2891ce91d563c58754a20f141423651058ec60b9cacb50ffa1fe35d476984a31d8143fe87f8d6b095a3ae287fc49f097235ba87ad0f51d8212cc77050fd9d4612ac74e50f5896e12f475e50f18e86167a877d0ef094212ac76050ef9da612dc75c50ed8ec61d8412484590d0a198a766c6690cce3b327d5c2c51f5543a603590eca01f101c1104fc58b161a443994fb98d6e0b2436a4fad95a20d1457c4e31808638c27c3c4150bf249ca7bbc82310523d763f191e910aa230e0d6937690e3181c211823a88e319c4238463ba7da163431d85c10e32230c43848d580d2010c46a4f5b9eb63d747bb4f5f810a1a6435a4f3ba24e0a1c13d8f3a9ebb464c25c91b29eb73d6c7c184a323413d6e24f84ad1ed53d4e0ee809e9e9b0b947754f4383ce16342e04f3785ca56226bfc6952539349e3a8908c906f141401d8837267529f6821905704fa3c6a2d3d0f121d2158c875425587ea57320d0c5ab1b55038620b85fb23b65e1a042c0e10cf21acc3a7872904aa0e7c0b685a7010a33cc1df8b672a421d1c3a08bd31a4a349c69440858ea219dc84e85a70cf21d3c12a959d073e1d4435986770c9e193404284630342127c25c85b70ac629f43a38f3694fb29f4035806d226609ec8824a7d8086026c9dc94c5029618bc69a41a18b4e09543a8874f0d6619e407081a08b7f1f8c75241a18e8e0d9c1cd8d7f07360f541e99799221a46ccbf3828d093a45ac8dd814f26b9021604284b1093e12e43a8874f0d6619e412a85a7073e1d1c1b3839b1afe19dc33c8f5d235a44d47bb828d00d6010c87f915e810b1d443a786b30cf219cc33b80e104aa02141fa839f02da1ca40d095212c022f843a3874106ce34e469f95cf0bf631f47ae91c529ae0b2447887e3042906863a8874f0d6619e4339867701c209542d380852f321d1c1b395cf07360f4c1ea83bf16820d147ae91c522d60b24bf3935d02923f12042d7991a0a58040d08b61010a1d1c68585b51f060274034806b2ba1169e12a87510d6619e433b80e1230a45dc2d38f4314fa3414b0081a10b7d29f68bb846319f9169e3a8874f0cee1acc070918519e6) (q (ReplayFast.packedGroup 6 0x357a234c005053a1354341405d800a43b402e86a50a621e6202ec46900ba1aac0028683a4a65a8a31dc401240e2702234d42d0009047e37d92fd25521c6202ec05d000a0a7426c8e2880bb017400286850492047c31d8d6f225e11a231dc11f00ba001431d88c11d0a0a6474e463b8e9e047e02e811f000a1a141248d651db23aa489786a922223bb202ec709090614c43b1800508b21d84342880d195e0014876805d1b12120c29888351af10176355805d2281047e298800521da1a142f285db04921a0c38487bb023e35e46b184690a4a1a8c31d44699ac635e4354863a823f001477586c907ce0f5438482f90a6211a4489800521da5a8c02984590bca176c1f185e10492149c3798067027a02b408f8097249244549b7816a88d311a4489c0051063133492347bb800a14c43dd90ec8e1314c400290ed0e121eee89788348e13001429892470bca176c38487bb1bce138a3ddc709000a5a8c298942d248e014c1ea83e309c64f4c9f38f168f331a7cbc74709800a50b4b51868508b21d8c2f283e90bb6174c124870924a51a0e0028531248e1a0c876868504921e64897869708d11e6603e84e30d5236a2341c29d0d5601f4298800521da123c27144698a625e3a14ed2470009017603e8d5c800b0174298800504920a7433c912f1d72347476c84ff2f1e1d8c3b086971496198a14ec0051c3a11a414e86828c770a146af429d853a38bc22d87630ec2092433f91050d52198c350863a853b09243cc8ec70cfe4414354829d1d051e660ae868700ba19a435788a124564df41248e2f0bce19fc88286a91ac11a0e23482491dda19fc88286a91d1a39cc1408ea688d338a470b84690f32092435486831c691e6612484690d521a0c2f085d30af2017427f8d2d0ac6389231dce77050a3a4a234c05d09fe1994703868b051205749de815d08d23a8c2b18d4a853b0a14735405d800a057470f805d0d920a7441887bb1dae3b146bc866d0f3235646db863a8f7719e48978d6f09b6511c43e8d570f763b72418c29d1c3e00146a98ed7000a363435880051d3a017412487610ec619e43318019280e00ac0138831000a3ae414c82871d0a39b498c93ef04ee37246d2834f0a0a048c4894d8da4ba3a7434e82871cd9354e8978e29053b0a746a98e1e9b0b01a49ff4d53800a387431dc5151c650a7670f86ab053a361431d8d5c9a973a6c7518eaf105a50c46f1463b9c3e0a743438d850c760a7c708463b80ba19940ae93c91ad60174332815d0ba61784915863b1a960b949f786831aea36042b185791aa5361602e8665000a05742e985e10f323ae47428ed3283e2284915863b105a36946f282e528624b5cbb28edf0ac6354e23486d318f91eee02286e30bca176cbf947998642383214ece1f00ba1b2414e8799008a01b4268911b028a355c6e697a104cd1e6619b874f8d56357214ec0051c390176002805d1a3a3b6202ec24908b644bc14e8ec51dda19fc88286a91d1a39cc1418d79008a01b4268911b00ba09a214ec74f05390c86268814f22350a761f383dd053a38341428e06853b49043ea40058f32354c00284830ec617943b085db0ebe09246c2829d0cf21a5c3318019280e1eec37b852727b60c8408e8d8d1d2239d41408ea89b1b0f743af84ff149e2c944cf429d9aa6363427f8501053a3bb42f38dae853b36546c28d531b1a140414e4d959aa6363427f850102ba44147768db327de44843418dcf1b76353a6c6c0050906057426e8d18853b001424185e50bb6149c002848327b635840258d951cc60a746c68d5e9b2b012c002848305160a146b18d8d80ce04f47274d619b320a146ca463380be049c3194d538ec6354c76286791ac21b5c7634d619ac2361624180052f1d35866b086c91aa63b1433c80051d7a1d8c3b082490d2e198c6c28da10a06292a6c2cd531d8a19e412487610ec61a5c331801904d2099c9ed8e6b10620f9c2e993ef1d060a0c6b5813d2e5a47dc6ec4d61800a120c2f292bc9aa705743448d531b8e353c42088a31ac23a0c88293b11d8d354e6a98e831ac30a6c74d4d538d5600142418d531ad60a2c73593db2f1d354e02280670286393a6a7c05f269520d634b978e901b4a64bc74799800a387a31dc03b220d0016712863b0906057400284e1101a3b146bc8059106a50c4b258de90ff607b42b282010f323a9c7798287075639ca41ac63b101a3b140028d791c4a05747788563260220bc41a928b24864c547a18ef31bf60eac6d4480d8d120014712815d101a35ac145829d1cd63a0c6d191051d963b1ca0f889f25164c542458ecf075637e2406cd4f0d1218ec7128483000a13846ae8d67220a20346a98d611d5d354e0ae868328624fbcb258de31b1a36726a7c6890c763894241800509c2057414f8289053635746b58d5f1b0a354c341943127de592c6a78d4b1b1b15942828d129aa735ac6c085631c02354c1d58758800b18ec0ae80451b7a1a0ca1882671c5237dc33480051bc60a2414d8ddd1bbe44149c882e51bd637bc6c6941f0076487a6fbc15d0c76389471486891d363a5c144829b1cd63a0c9c88ecb283e227c945848b1bf20eac8938ece800b057431d8e251b7a38a4344882d105e4a2c0028df70e9a3ad26fbd1271d6100160ae863b1c4a01146de941706e638a4416882f251620d43e981ef266a) (ReplayFast.packedGroup 6 0x3b5452b87270e2e4224827828d04f6094c83b9063138e0d3492d496184a6413210fc915043e10943c294e508921014326801906e609a43fc905304a6259210fcac90c9a006448a837304d2116c32f845908be3b543938961043e29942d597c514e5087e48a845f08b23b542fb821f0e2e297a10fc91506e6197c326845f08b23b54393820b07f638d48688765043e23a490188550c1224124b0d0bb21060e0c82449159bba20d450e8ac90ff2245450091f70322087c10294e5014202541eb84212c660d5a48dcf1514f92456203840312d120d641a8a0112360fd43fc8915077210e4aaf841712c256c44c6497b910e25c68f494ce923720d448a864d0cbe116422f8ed50e4e117c22c8ed507ea0ee4aaf89ad07720fd421c84172b62422438b8a64922b20d4311845908be208c8f48ac9122a27e476a94cf14ad2456564882910aa208c8f488351bd6117cb05870d25be24142fa8a53299e27d2482cd650c3920d66f587f90c461164482897f12fa17d441a8823105247a442a960b0c3a1c342d594f312f524166f5845f1d1e246c4b8870d0032548432682671d0e06444828d6f122924164828890922b116430e861f08d2245429b8a3e92370dcc3118d9d145a37a448d4971ac1623ac482c82b106923f62d5861c906b1fe441a9787130e0d9c21980190416102c0c89385073259ecb88870d000a3a1c8ff8bfd1d760d2c482483586ce1fe46ce86550c9a008400c883512e228dc105840b03221d7c6f793fb073120d63fc8835012a5e544c3483587ea10cc3fc8835131a23f4ad8834b2d9a258241ac3670caa193401080190416102c0c8967b073200149fd91ff1bde20d44f04def885648526f5c45b2f8937a604a97949bcf14dc30f4de5a9ae36863948da09bbf17dca6b4ddd9b3a28ca6ecc5190c5d373e1a692229b9b1c9c3ae4dc9935a03cc4ef49cf94961b4c4e74dc78cce407a6dec29104f244fa6d1c423286d22f68ae90e505923ec23e1c8bd0f8603e26cecda31b7a12ac6ce849b0caa193422c86b5212936f622c8d9d08b6423a6cecda3093e12dc22d8d9d214536ee3038db78bda18aa6d7c5cd087d36a63c590be9b47193424d86550d6a11648498da308b642826d2c2c31f8511c614890f6807f00fc2384da188b6117c9f2446b8c1611aa2b0c45b08be4eea27cd43520c1087e2e686230cb61954326845b0cbe116422f8ac90bde1b5cab98a4b14be36848498e21217213fc28284f90c423e74442821f1ffe15842b48849217617d43a6859f14d9368622d845f0b7216ac4ab8a6d2ec611ac2cf9551135a54c45414ac98ff2261a3a7c42d23d9188e3fc86230bda261a311d2830a7a28cc0aec45b08b21d3c3118ac902b9188e22d8e1d09423674714415d9b42188c22d8d9d02b9188e22e845f0c4618942f44da18e9e352e22d90ab093e42fa3a7c74f08b611646a547f98ff2116c22c8d9d1b42423c84a84ab212536863fc8d9d1b42127c6d1c4a1216d36863fc845b1b3a428c25b90a09b3b126c6c6c6550c9a1ad26a5d08f094a424a4a8cd992c4d23061228247101520d6494956b14451fe651988c11b3a20d43fc8d4b14ae48643cc891b1b1a295c109845b0056006422c84df012a25440d281752021363641a8d4b0ff2295c90c891b0a7e28ca6a5c7f91b3a23046a58d8d0f32297a6c6d0ad0c4a42fa6a5cd9d1a961e647128e230c06480a6a5ca5f0ff31fe441a8d8c9a3b100c527c3671d5911ae22d845f08d520d641a8d9d149e221c3f191e91b8614144e04a4f9182347430f4835918220d430f85f3149d20d66ce8459110e20d46a58a3e9b3b2304519874f1b3a14fc6c68da11495293e22d845f0c3e17d42fb8a4308d6293a6d0c9232c4e03143f387e310a6221c28385c90c3d3666062946e8e9f36643a784590c46189470b8e15240536764608d9988b24242460c8c1146536563f288650ad935e620b843892270efc21c48c1922635e46c68213005600643fc81a508b2292c52f895711824a1a6bcc53108b2116c26f80950426196c3268019004e1b5c0718a4b118235e26c6c65b0caa193432f95729237246c05a89f89af311646bc8d898a06425a6bcc4591f31244e68e8913110e35745254d1d8be6117c22d8d6f0b3e17dc68e4d6f8bea29b2489c53108b2116c26f861d122635826b2ca6d0b56297a6b0ca4b1aa714dc53689230b6602544ab49139226354a6aec4011aaf1f8c8f496051b85354e22f92e71a3b1cfc54149138a62116468e8a5f1226352e3f191e92ac63a9268ecd1d08021f8c8f488c29a3b14c4489c8f108ba117c97396cf1429230628084ff0f7520d63f191e91d4a15a49bb47f988b2117c2f587f90af62036386816d022d1fe622c845f0ff11eeeaf189c08f33158c2b281168e9f116484e4709a6fa12cc9de46a9884e4962353c4071d8505760ae90b7215a129c85046678cce406c2c790a88ccf16342c5902688d311a47fc8563200911a62b3856521310a762bd94b30af905760ae90af0956427a0aec4bd094a428a08fc11f20e60a54834411f85220a34842405d8d7e5b7436b400580ba387c00296a3023e1a140299620823f0014a16800521da5a8c1b9815d0aba0a7426b84d5099211a46b38ea71d463abc74e866700b2047c75886a70516399a234c005053a135426b90ed08d21a9c714829f0512))))) (q (q (q (ReplayFast.packedGroup 6 0x87e19b971a8033087c00c445b8b26428222cc5911091057620b802b869259b2013c10b2a890086432885080333b3c3fc898708ba3a3401388f908d6273c20b85f70056057422d8021003211641fa809709be14c4939834b1245117622e870d004e23e42358725139e17dcb0588df11d223b442a94d71b42241222ec70d0416193432f87270bde11722b0c8212abd117623580272c16237c47488ed10aa11742f9856114e5117601388f91b3a057422d80210032116430f853108ba1604515445d9bca23f2013c8f90ff2009c49d896d0b6616e42358a11141a288cadf8e8d0bee279438683fb0eca237c47491e510aa117430f48fd9aca2a0a22ec8fd08b6117429889290a4923e601388f9143924a63048611128923e647c815d08d624a44ae834b1d8a277a47cc15d082e280447c8a4387ea28fe74c8a33912220ac4894a0186963d624efc8fd08b6117430e86210be614c429249cf92ba16e453249ada76e221a4cfc10b085a2666157834f066124fe1f7893e92af0cdc1984945804e24ec51189991da2284249fc3bb0871196e1e192d50612499222fc60d0e9d05760ae8a7b08d6117c013878b1a9505760ae845f88be3b3a32ac6050ef1117e51988fd08b6117c29f863088bf11ac30a8ac924a2117a311c6690e11117e32d864d0dbe009c3c58eb0833f0fcc6bc40278c4629ec013846b1505009e22f89ad083a188c53d85f90caa009c0cf835311fa116c30f88a7110a4794476823304623acc07681af0e5249b44ef830926aa29b42c9906c8cab009c0cf88fd08b614c431892511591117e723819f92462b2449f862314f63a44738899f11fa196c32a864d08ba197c105845f2e02596430f888723d22514500819f14be188c53d893f1ce22a0c4ef8a6d0b5636324a2c3fb299e1d9452f870d1d19117e013840511fa196c32a864d004200641a682af08be1b5c4a28a42927f188c53d846b127e188c7488a7a927f2a0c3118a7b0bee087c4ab861f11161f2449f49b9869a534a49fc027080a23f422d845d0c2214bc07694d3066e59aa45fc41f2841117e210834d243509de06e82f2828317dc6f34027804e2b22015cd9d127d009e4e7865b0c9a1b64203821f004200640a080271b920d5c18d8267012e3d22013c65b0c9a1b6451f802b00420064013814f06a2099c13b8f48828337742038a3f028214fc6e4414188be101c10f8a3f0056008400c80270282403c0d492a3088a108caab445f947e3b4c2f79225029605341058d512406116422f89b90af222fc6c549b98c4629ec2f98a3f0a62187c44391e91b3a26e2769c5ef080e009cac34ed1883a396a14bc31704fa0a5c8a14ea784f6422a729d5070141372647e845b004e3704ac34d8d883626b46e48e8094e717dc2fa8a729af75b9c91d4a259e7642324dcc9b924ee28926b0c40729a528fe3118a7b1ac235ec51f8a329af7358432a864d0d6a196c32686df139e358422d8459235646648de84a11465358632d864d0db63584753483785920b0c8b2466d8cda20da6b0c45908b6137c26e94470c4629ec74888fd08ba116c2948a1508b2137c3118a7b0056008400c8027021e050c13b8d612295354647e845b2f1e196c32686d91aa200144e78e591da23bb26a8c8fd0bb611746bd8d511b1939360028e4c9af7363426d865b0c9a1b647699319139e35ea726ce531c9a158c72f4d7b800a39646bd827d1ce93b4e1ea83dd0889050600c802702820392768c2951d51354e1f38d529d9f188c53d4a298a9205dca6e493f945216e449f4ecd835208a2765d5772f693b161df97928edb17dc3b64ec1906a487275ec0ed2cf91d3e085874e9d735ce4a7e4eb58a0213fc7d04eb1939e432a753c9cf21613a76209843a9d2f1014a3e4e93a1223e6c8584d53800a0bd2525c09502b1210e89a884294874fec17a4a3f8a66292a4d9c3fd058e086a4cfc5f70bf226ca4a2c00507ce0f541a682f491fb1b8c738865b0caa1bdc5648ddd2462188c53d845b08ba116474b85f71d2623cc3f9885511fa187430f85311d22137c0878d530c12149a47ec62314f617dc22d845908be267c20e8231035e5ea45218e5b128a3b5447e8a3e9d2f39c45414e93a9fa26b2748c9230a6e292a746c5ef2d213a1620384449ce3188c2358a7a9b933724491446b9ce225342354e7783d63fc22c0c09709bd11ae235821f12ae28747388581086208343af8655004229b42fa85b30e8218741fa8ac9110e17bc8f48a5f0ece533c4e78a0123fe496c9274e73af6a479caaf4e71aace087c015802108d6076c3a0802b004200640138277076528ae515893e9cdb479c4394a2b8b6628aa731c3f31f0d38ce1fa8f869a9711646a5909c9c5f10943c294e49c3f0d14b364deba4de10e22c0c20d1bd5067e0cf85809bfb186c6fdd229243937e620c97209bef1c94a794deb8ebe591a6f4c253068a438a6b7d6a9296215ba6b2c75f267129f638b900494af1c5c8274a538f16432a51bc4691ffd28b64e0921329f9160622c845f0bde16024fcc403298527d6218954093c30d9c2158e70938f41fc78d84af210926362518f2492ff0fd4a5f47cb87f61f2ca67497d8c1a5d8a4b4c0950409259690291fa922b0d9c1d6c41f075920d69148620843f20d450e891506e6188c32a864d0042006432f845908be09a410f87f912fe) (q (ReplayFast.packedGroup 6 0x7c330824920d23c544b1809729ea546c39389b5018e27ac51d825314ad26d632786610e4e082c4da89c507721c5c4db8e35083e101c906506993961974327824920860b2436c908692eb092c124904320ae09e4834496392ea258c06289bc92eb031c4ba505584960924ba89054a0c7031c0628ba0a02301bc03b93608f9b04e43e6861e9fe35b9c4424fbf803600440714917922e08c27ddcdf7248e58027d8d4730e4d3e76209833b2e8d3e6e20a83432b565702745c7830c0a1de639f877929be18bc2e78e8a9e9310541f988f111e623d43f187f31056086c5f5812508753cfe0d885b305a93cee08693869e2f10b408582369def1b8c2944ef5882a3bce3698ea29de314dc7c34eed8bda537a774cedb10413b9e079822d835e08b2770d5f10a5206bc37195e89dbf06bcb464eddaeb6221a76cc7cd02713b5e36982da9dab1b4c8654eaf880e17b4a278eaf087d3b4e3088ecfa3da502c6b54ec78aae073c2d14ec5804600747084ec38b6636aa758c6030b4a168c28a85cf0c4d3abe43880191df13a8e1fa94b908753a861f980c32bce5f1a74dc5f71d2b1e8ca674e91891a5ea232fc2af0cbd3a361578999069e197e195920b0cbe0bca08ac2af01ae0454a7c4e8b8a2a167a744c6050f0e10943be47c38f861ba24b2c3f312ca067a741c7e323d25b422dfc16d0b7d365e2be8d970af11ea629a80812f0e1ea409d4e7f835e39e68f291ce9c1b153c97347798c161de2701c41714cb0fbcb714881800a38346a98e0311022992738c53d0c5d39be1df8e729cd71f8c8f48ea524021d92733c4171c85397e2f694fa9adf05f46b742ed8de21bac33142df85be0bb41f54e5d8c1e49e2726c093011a00b2237d31f25cd00ee01d846e803302b402480189c9347b4722c3cd044d358e32883670ca6191c6b147d98692560ca9747058e823a822b9c6bf0d42198a1b2c7050ae61c9a095d0b31fa204ac794416182c20d943ec81b88d731ae4055812d09ea14ec40b885890bb3a9442e8dc29c6315242fa859687c70f8c1ea800507321c9a714c60126e1006600c91ee8d4f00643534e1d80325f7270bc0191e7d384600c97729beb0064abc4df1803257826f6c0192229379e00c973e9bcb0064ac74de380325d7a6f0c0192771377600c95ae8e37006438d4ddb803259da6e4c0192c7d36ce00c936e9b430064b7c4d9d80325bfa3bbc0190eed1c8e00c87229b370064b3c4275803209d239ec0190e79364e00c8de09b1b0064aff4d8b80324d226c0c019258d044600c81109afb0064a514d758032366a6b5c0191d85359e00c8dec9acb00647454d63803253326afc0192909356e00c954a9aa300649194d4b803248d2657c019287d328600c94c898ab0064a134b5f80324daa5aec01927b12b2600c939a9507006495346638032198a016c019005900260048718828b05145f14a23808e133423e4a1d809e4ff216dc5f705b526ee2a494dc90db011c23d42f585ea288c14a8e1085eb38f4714875305ea288c5af8e1085eb38a44dd8ee507c638a471e82f513761d443a9886d000a0f541cd85d30bc215e46718e4d143a2a0c2b18eaf04f639e2541cea304f639ba50ece9b04f639aa436c00507c60f541cd83e70bca176c1ee85d30bc21a746b48d830d6a0bec1d8867711aa15e4564886d14223b1c6d98a1d1dd2158c77b4a1d98aa2ed40668cd49423316c506c6d319b526ee7148e3d000a0f542e983e30bc226ec6b38d5b1aea1d4c1cd8d810706283434e86b50cee15e46b5856319c528360028d5b1ace09ec6af49bb800a380c1498e1085eb38a46508e3d1a961d4c2e985e105ea19dc2bc89bb1d123a545ae8d631d06158c25c8cce937700145068d67051a356a17ac00505ea092c4dd8a83141a356a4ddc24b195d0bd600c87610ec61d4c89186630d3a26ec17a4a0d800a0a3c14c8e4885eb21f46a587530ec643fc36b83e707ba0cb400283d505ea334c5ae8a1d142228326a5c00507aa0f8c6a54ca19c5238f400283d507c632846a5c7530735328671e8e291dca0f741ea84450ea632843af878b0bc2174c2bc8e0d1c2e38d471283dd07aa11142b18ccf13de127c70e85d30bb618a400283e707aa0f7428b851522460cc41d1867305ea3112440c763110132861b987531592010c2e985e10ea237d40fc816503523b942bc4b5f870638d25aec0051cfe39141c18e94959300145648e491cbe0e146ed4ac99be20e0c1c38de295070a3413c8e6694f71a043ac4a73aa0a07fa536d75b104529961488e2894bf193c36b4a2b800a0f9c1ea8d7c944700147014a11942217842e98579000a39047268307194128762f085d30af231b47268a1184f20a3c6af49bb8ba6178433b89bb08f928360028e5d058a3bd2500c04300d207e404c49e5882a0fcc10d87e32ece57924efc3bb1ce5273e2a78578930f55ac8f3957c92db006421382af06ce47fcade821107ca5a2c01697612d8d257624a9354928b0f7c1e883989277014c775940f27f124a604286b49247029499949058032036497848fda02e3c6c0ef8ff691f30064718802d01a6068a3fcc34518ed16065ae85808cbf006433f8d928c9b005497545f38e065bc22c9c5930be63efc27f8fba8be7140c28291948b2746e47e18501233d16066818d090b5e2d7a235c53f09c911761dc83450879) (ReplayFast.packedGroup 6 0x1f843f588eb26ee0de41c18815060240fa47bc77911ee275a3ddc0c50f75262619b8988865b0cb44e583371432262620290ec865b0cb44e54937885e0faa196c34b123e0934124833704ee0cb41f98982865b0cdc49b89a9066e0924126827729960cb4124833714062624aaf96fb104509de20682769407092c1248281051a0ee47208e3f23fe280a196c337084e092c126832d06561b8c75e50fd97d60c24a7e50ed8cba193c87e50e5893214a271ac3f3082a17e4731843b024e569a703c5df0a36167a702c4172f4937661fc8dac88df12342374a6f8a6e291a3d3c9e301e61e9a52fc3cd049a09244d782fb0292296e1258249123526be32e8a5e92b3092c126824f1c0a419c70394388c8b1c54388864491ef092c12788f70e8210ac1d748f793fa260c47b89af0ef210cc124895910461e2c876495987e60ee421c48f793fa260c47b842921ca296c6ec872914de256420b96e11bbd29be701921d14de37ce3f188871d853766125824f075d296e2148a098496093c8fa49678b122122498c5b11b5523de125824f1be5203638689668ef324c44c1843311ee180440687830ef12036219880d079a10245048249222229fa4f5c337087524c649887832209263e6ec88da926327ac21988f72212263c71a84091306092488883bf068a24c2504c24b049a0cdc50494d114b54446b1297870e1a208c2df839e93d744244c783bf12b1263e53f89832222263a4d1c54111dd263e20b843311ee092c1278249101a0f344c7870d073e05b475287e111da0ebc394876f290e17ec4d1498f886623dc40684092c4a4ddc47487e91b860cdc32e864f04921b6452d8a0928d227ac4c751118866444447b480d849e09241cd880d073144462ff841707e6092c12795eb22220f3439495caa223092c1278249222144268848982a2230ecc1d781af079a08c41cc87ef02da5a92884c43311ee092453f841707e64014a4c8964a20f1d1c97350f58e524b9a834c73f1c1941860d784150772245a4dbc9eb1f4226dc7c882c51f290e2e84483c507154016b2b84389efb0fccb22963a94fb2facb4394fc94c306bc2cb49ef8bf210e4bdf8821105202e48f288550466187c076853102a9189e300862692cf05b4bef4937849609342168936928f17dc3b8490b8b721872483c9071216251a483c967120e27ba52dca1921ea247a504c9db13960cec50c430591da2054182877093c717e4ae049b5936a272a4e2c5430db924ae4e5892b136b1b4c5234979a452370a49bc10b065524ce88490d892571974327892b12661b6483a49338cba193c12582790db24182495c2490cba193c36c904c921724cc0be892a91f714f495f46df8c0651ca240c543257d0eb60148a5b002e23dc49b84070346242c3c4865d0c9e19841d686071f6251cc31584810dbe25e4499892b128e05f447d4979a22a27bc4bc817311f50eb647b8a5b075924de7be88f6921723dc3c4890b295e448a485c8f7080a242c492c65d0c9e0934124969b0dae0bea485c8f7080a1974327835321f923de52d80e311ee242ca4a893713c6193c00b80290cc21c9c0d48a7d141123ee80190050e2e26d436989c491ef23dc071910691ef296c3278017005219840d188f70e4e41a44fe88fb02ee241e0b9897891f7401438b8a610e0b1e0c38248f781c6296c2f594df292a241c47b88fb1c062492883c5ed0746247a53ec17714f9258e2f697d481c7193c00b80e309025f54071864f002e11f2071c9630242005c01280e30bda5f548884963a20e47644b15107a20e1e0c0908a5b0496005c00f80290492068c88d85eb0afe5f543a980991e59446e0148a5b002e068c32786610e4e41a488a911aa247180c2f694710416296c00b80290cc2519c0d4888f0ab610fc1ea840d24d217a288dca0914c227ba88ac967146d41a652d9069128d441e32b864f220e39c435a51078242296c00b801f012e092c1248f2c94b7441c52d81210a7a444632b864f0496005c00f824901361ad47965107a20e4ac44c15107a20a1e0c53f8a5b220a1e2450c83f30696105c21d88230fc647a4af99377220e4a144da510794b644143c48a190fc657cc8f481211d4a4ddc0b682050e1a007c9f9857f1369441631786570c9e092c124905320ce09fc13e90c727ea3caa83bd053211a0e0483b50ff8fc647a4b589702a1fb1b5cada50f58692272a879c60328cd296e48f8a5b0cae193c125824921e6025435a9289029e4afc50c50f3840a0e8c00b80290bd617b40d54a5b94b6521c4d44a5b94b60fd4879955e94b7296c879c3b913f943bea948e0e94b70924821882323d21f8c41091e507ea42343c189fd14fe533cb568e0f14b6260c0d7819303fd295e4e59277148d0eb6125801f0052093c20f8a57075943b68f487e307f65ac4b5690f2875b092c12783ac94c325e47018a60935f105420b89aea1cb092c127842903ae1d1c1db50e3882e422678a94cea0ef0e0c08b506992664864495496782ea05dc4b3505583964caa7c9c6030a7a189a78ac8eb105624fa784c60b2ded38d600b8029049e09241cd83990e4a06924b1c9630242005c01280e51c6925d682a89749c6b092c1248f911f2609ec7cb4a57ae320eba51dcf0903d23c8a4f5c9b7209a0b0c83a49b785920b1c82049b593d61c5c51d496381720484327824b002e))) (q (ReplayFast.packedGroup 6 0x48ac23684ff0a0243242f38fa481471a74051405980661a7402c8f290642133c18c90bc864342f402c8f290066161445c869d0633199c051c0a32b450166019858509b64e2c85e88d50ccd00ce02c80331e52422c34e829300bf4974828405980663ca484580592152017c3ea42678ea6434a02cc49b0062426c0198f29006a422c34e848300b2099cbe792592b463f44813953f03ca0c6409587b28633080c2d28b49166a03cc29f8a9484cf00cc79480a3a116017e71b8e3905260a648289079009e501cb608319071e47f2019c24b00d6010c92c82ff006623540b28d850936134c0168121020242a40518fd100be4c94243403380d6496417f84271c6e43b482890bd0086422c1259027282a0ec40f4836d005a028c019849b09b6134c85990a900c6099c7e89319051a41e2133c0312136121c41d883d107e48ac3de9243262603e429b85c28067010c125806b06da00b41ef9259084e38dc8769051217a00c484d8e39273a02740808e8d006642a49c596b5195e5312019c483093e1694668825318dd00c61908f2900623b948624031806241441908f2900660a4483c827f0d564192018c03104ce50c486742678066126c29090a90d1242f413390270916210445193b284cf1a141908f290062014471b8e3902ca01a40fc868720ca099c134943315060e3c1d483ea8a430c847948d4d099a00cc86243218062090c862819920a2422c71b80510642409c88d84d7850e4192190c0310486431485e819920a2422c0f8807d1c6e06bc101828720ca28740388521051f0a6483c41998526422a019d08b0062014414f829505123ca4828906522ea1a14a15819904d100c60198f2900624314121c29f211500ce0199051006243140a2c295211500ce85e828f20f200c48628033095612f48548321216500ce85e8033106242a2019c28f20f23714864868527de3e94019804704ce0aec01890c5028a42cc84586890cca1abc450889f0a5a4a2c98d8d4f219a3f449ed828920c9051601890c50d121a14147907927de3e94023900709ae053c0a290e901363f44832806904864d5c81340338a0600ca147c28f20a250b4018828f0d064142147c03105224312029c29120a100ce85984d7248d00c60189079006642a46a68f2900a60a3a019c03120f200cc85984d51dca491c794828f851e4142019cf4d1fa2017c01890790cee401c0969135006621f2141c8a9118900ce2418e370936136479490bd00660a0c0f69065010e1eb494584870cce01d4891908b051a414289acf4d0a624f02018c0311dca3ca2018d0bd1e9a401c01981ed226a3f4433b917b2852135443e930b1f4a433485484ad006145ee7e8807d216604ac25f917b261642a28bdc055010e1eb4945929f1072419497d90cca26b401c85e81ed00663d347e8805500fa44d4813807700ea42a483284ad22f604ac97f517b8cee50a426a887d1f4a00c48665135a00e42f40f680331e9a01f40d781fd217a1484828913504fa419289acfd100aa01f434e807926a642a4333812b095a1eca290c01100fa42f47e88f371f4a048c290807b0b4a199c34e8a9526a6054a7a6cf4d00ce01c4794917b20c93d3671b8f4d20a2448c83291351e5245ee143908a80a7014c29051359c6e448c832913520f20a0484551798e4a1d5a7a6cf4d20ca45e498c907922f60a3c9f48f28a2f74c6483c84d9051e3ca28bcc10f2f9d3d3613c90791e9a44d6033814327bd3d3613e8f28905b011c03684cd01351c2614f8f288d57422c14a90511b8a432424d9391219a166c26b8f4d1dd6507c8598fa505762284281852d2269166e85e86ab0936426c2cd90a909ba1a240a7868720ca4e44866908b052a41446e290c9283e228444f922b251620b424590071b0a409a2cdc49b09a242cc2cd90650d0f0a24845459b8cd24e443ea90cd05fe1a1c38486af1f4a227c2cd86e90d6e432484585e7052a414239dc73b06de0ec28bbc0852d551436369850c9c8b08e411b85cd1c8945d60229358a2df083c65083e4a2d7105c1df95ee9be737cc90e5165882e17dcb754881869e0f544404e8d884e0f3c1b6836f19423a328afc0ed035e57c28aec3f324e1452e0969786a25f182c89751458e8e5ad27d9c3f31042208c8f287e3239e078c8fd4837906e3eca8a1ce872959381e2ec8e0687c71d841f14e318b5638c216fc00505bd277e1f789de943b001450e5141880658c289fc20d2c2d44d6332931aa26701ac705512f83965bda75ed3db1d79449e2fc927ca2470014a0d511b800a507288ac00527f9189e2f58626a22317ac7c94d8580863612763c60d1d8d3b1600a8ec4a213107c92749cf8bd6273a6a7c4a71a9d44162ff9684a1db0014a04503f8cf25afa6a9c3d51aa539660028e5886eb0ff41ba43c588025b42188c3c5062109d632b827482e300f40b84f5187f25ab2391c4270e450e460ca83909ba7374c7a84e178816385a75ec6a32f2d36862158da085a30ffc1684e41a45a5dda5c4c67317111c2e1b7870a9c7f5c6c4104deb882a00aa501c821127d27f6212878524f5275eb008eeb1bed26be6f5861c93130db40de92c491ef0f34725430193962624180432d849a093c3af842507d50c0619689cb049a092419b89af2b6a0bdc8ee83ed081a28644fe80b9130623dc20997bf040e02e412582491b86) (q (ReplayFast.packedGroup 6 0x93400f8025066a378c3718779132a25ac5168a1e82e3038c0a1814f0cba195c3278661049e297c1a781710dee1e2cbd58df5075905c60718a5f14110346126824907a6216a01ec0e32462392c52f83548053038c1258249007a099c014403d81c6195c327824b0492053c29f86b502e100a632e864f0dae092c124802905163b941214029807a0344124824d05f6102452d80e3049609240a1802904870a5c82940298cae193c00b80290d6a025426981a326c24c7c804857b120d00f6071865d0cae193c00f80290516053c0a18149051e090c35a809509a6136436d825904f6349c23788d3136a47047e491a3236a432401e903c8487090c1474297a18e09fc83342438cba193c36d8242851f0924829428b8492092c512426782922892121c25904fe46fc7e38243239109661259147227a3ebc121c2c90a0626f20ccc3ff24ee1b4c1664171852e0c5c870828b221d059e03f95d4828b092c126842f2c3104d62fc8f9a814723b48f285ff014608c2097d489299d049e2048f2e81c7247c19b812f14ee049c50c87791432005c00f802501c61c1453f8e110e1a5892093c12f14ee049c20183ac824f04bc53b841f024d04be0978a19123e29bc327865d0dae0cdc1268249026a082c203832d12b229fc2fb861f110e222c8f487c914ae0d3417d89db017204dc20d830d114d04d652389832efa272c2028924825f0cdc219812f1c665c8c4d4412f94de247a095c1af2cdd04a672c8e7504f63aa2093c127241a1e2471d41278f1238f2068c24d0492103417d40cfa3ca23b470780a3a97a3aca031c1e903ca3c8a02ac71b00a9017e3a392f280b33bac027857e80af153c304849521e101562f78d4b23d5014e12d8df080970ea41d283ea807f092401682b51506504492d403d8a02127498992f904b100ce0af805b0f1900c602d80a50f29000e018909b0006431401984b7217900ee6d7823a8067000c862804b006600c400190c500764194145859b1e5100ee0198003218a422c35587088067000c862803304863ca2019c003218a00f401d90a90066419400190c5007e012e83c829b211500fe87480450062426c6b4887f029e3e947e88633216500ee01d9079217a00fc019906511721614b01806b049600c484d8003218a19a471b8e390faa109c04e809b03965ad4a0a810f204e168c7e8805b0aae22640169007195e156201fc003218a0114029403b8066419445c960300d6092c00190c51ad21f542ac80350076011401ec14520a100ee035824b26b200b40e5836d2a1100d602188d5005a059c2d1403380061a1c8624003800641940198ea720a100ce85e80331e5200e48549447049200d400190650062426c01f9007286200f486785850b4a19bc2b18d7f00d205946c2883b194248ac01d403f84ce00d4018909b2116433c33792210b0a00fa01dc03b1f4900fe0198f290006419401c90a9006a00c484d803d200e099c6dc90ce807b422c001906500663ca401c90a90d2a511c81f8409006a00c484d8e392862433c2b18e01204e4a4c9b99552807319e434d8d70806b00c484d849b217a127c854869b00be00cc7948031213642f424f90a9096242cc6ac8fa509361a6c34790c90a0a000c8328279059241e40a793f527c619d402190cf08d2401c1c3803e8067422c26b800380063ca4019819920a100ce01980031e5238dc01a9079025e04a47d28fd1009601c488a40358066000c79493191e6e3f440918fa4806700e401a80031e5200c484d8033200e00f434e805726323f4402a80590f62490c845829320a2497424d84cf217a42a42b28f431072409c70d90cc80b300c484d8087097242f202bd07900063ca414c908a8073000c794908b051e00cc80380312136000c79490b3096a00e4845829320a200d401e93191e6e3f447d28055014a140404387af24561ed423680cf0c7205c201cd0b31e5204d4095931920f100d60018f290066401c0f5908a800700c484d8033200e00f434e8e3721da01ac828925905fe00d47d280031fa2029402b90b30a02049c02c90792722433401c80d1059243246c1849b09a6248c85440398a0219c43dc87b7115a20cc7dc80392192126c6c140599fa23e9485980312136140416186f90f6e20cc01c84b12179015e018909b09b61a3c8648505059200c484d93f50cea422c86783810ad200fa001c0351f4a00c484d8e3721da414403592590d3a00cc803931927b641e486680032166136c28b868f21524324336849f2179000e1618031213604cc00190a92716134c99b96b5021e42f42589392806b00c484d8e3721da4144338806b24b2109c01990070082016401a931927b60c8c09e8d6727c64e7404b90a9093606f485e902700c6015a02cc4db1ad900d67e8804100d600cc859803500b242a426981ff01390166813805b0062426c71b90ed20a219c401990070906127485e80578cce226201ac0410062426c71b90ed20a219c40358033200e422ca2190a9093a42f4993882f051a4a2c83c82b927224332019c24b006238dc71c80330b0a016401a8f2900d6010c9c590bd24b2109c333816503f2361494983a5005a2d7c8f682b50bae17342ec83eb016e087447c839524fd00d602c90b30062426c71b807d006a12d4051902700ae06648288a1d2862422c03890cf03ca04ac33780870f5e) (ReplayFast.packedGroup 6 0x4660ea832303aa046454085eb1132546c91c80b908a2212c4c889030a19212e228845708aa08242ff884b10a6141c481c531250522660ef8985292a105c22b8455040e24942ff890710b6206c40c85cb035e23cc47488290fde1faca7e8eb326ee5e1c5f595f323a21ca41848385120650544844323950226ac4aa85ff077e241a0eac9050c0e04642f581df0dba14c42a08921113228c44c29231245a2774a8589cd24723afc2068955255e10fc2da83230cda07545354793aa8607142a78792920b181c08c81df0dba25b45188923130a48c44ee950b139a48e448289548233046452e496d8a82248208cc11903be11444ac89ff2ef6424a4acc45108ae533c495c71725212416090845108a602047919093120a428208cc92b14ba25644b585bb0b5a24844aa8a6b1246550caa08985079a17b4ac28119048525ae0ef8a3092b3077c51885bb12aa16b4ba58a6a92572a044958a5d12b217b41d1845508ae26ac10485ff10321fbc424884f1042077c2288a31124214d45f58507024a5e1a492c9251335256620b81df08ae115451889ab130a16ec10485ff12aa212442d87e1035e24ce8e8816d03fd24ae54081df08a2115c22a8a5d135608242ff88490fc221842b5870d12562614b54931713fe27346e990929257114422b845504122124430856d02da15ac2f6947b0e2e27fa492c92311fd165638d8594924714d444c491f88f611e400897a0920f082422b84552a225dc2482c04700da026247cc18307491ede1f983bb26a248720efc1df13565d1429e87b6918b006421f483588a2115c0ba8d952c751ede49087b7118a20d420b8a4911ab0d2cafd48c58c5e1e0c54048ad86ce584244fc36727e121ae2e797a88b2f1c6c43585968a1749dc36988e710a6142a44ec7e32c4d20d629e88349133114422a8d992be5216e104845708aa172c3fa823083bf077c7384775891a4c8450a41df8f121dd43c181df0bfe17f4538896313161234510841510b6298c43fc3bf1ef9216e53887471c51077e3ba87830f6e082422b84550802212440c87e11042237c3f78ea52c7248743b2816d0e1a077c42681b103c2557c50597df141d21367078231082a28820efc16d03be383c4fc8a0483bf114422981e303be424c85084cd1e45210e2f68628907b1cfc9734839868657ea3d2c58f01c11dd63d28774906f49dc4e647758eea150c41ad2bf14351dd629e97d50c5e173c2e885ed106a17fc2fe8a810a7a1e1c3ba8a0e906b082422b845510921f8441a89852c4e248241ad2bf140d1e963d28e70905f190431e88f10e663aca3d2c7a5105e29acbea88338b9e441a3baca150eea4b9a417d7d50bda180c29e86dd0412115c22a85fd10921f8446f960b105e1e0c531898b1063159c752482f88aa082422b85fd10321fbc47884152d711edebea85ed13091e963d287b68f7b02540a947b788a61edc53547b98412115c22a85ff1dc2206407687ef17d51ede24690a08f6b025410047b3891a3b823d2c7a50bfa082422b84550e0a256c20e85cb10361fd447994fd0dc614f472888ee8f4b17f4104845108ae114c22a85cb109a1fac43287a50b2e06bc3d981ff130a05b40c9856d14b91ece22884532142424c75284cd2c391ec630694a483ef01fc1de81f68f5f100c94d479586ce59cc13394208f1b36f4499423f822208fa072c2dd01c91de68f288ed21f91dde0a0873da452376200bc0570bde082c24680168e47015c30485ef0416153c2cf92e7002f125c17a92b709de13c400b471b88aa115c40c45c78b72533ca6e88e90b8e2154485470980e6227237cc565276a02da014cfc1106d007e00f80288db7060c2b2406580ca127c97e92f916dd1b6630383a904751aae2fb85f918751a9ead6821a8d133aac2dc88348d0f0d0c939468587e23812341d56f085659fc32641478a8a051c6e04671856a02da337c66f1eae09f4875466f84f60a1c799466d805a068c0d480d72e5119a602796c08ccb1034113466387ae483a32ac7830ca919860328843253d197632e8661164205f45b2466182e605dc5e7465d97622d440ba8cce8caf1a6404293f480ab04f47054017802e015201ac0170069193e00b8ed28c73005c8b74019802e0062319c0171c9915ce00b857285db005c17645e7802e358a2ebc0171d9d170e00b8eae8b37005c4b64565802e2412290c0170d4d135e00b8e1c8917005c70b4487802e37b2236c0171bcd110e00b8de087a7005c6ee43ad802e1c6a1d4c0171bb50e9600b8dc8872b005c6d9438f802e3682196c0171b390c8e00b87768643005c391431f802e366a18cc0170e790c5e00b8d928603005c6c642cd802e362a15cc0171b01044600b8110852f005c6be428f802e35d2145c0171ad5099e00b8d5e84b3005c6ad424f802e3542126c0171a95092e00b8ca08493005c62a4243802e35920b8c01716bd051600b8b5c8253005c331402d805a005e09482bb0602005c4ba4129802e24aa071c22104460f34068c5cd047500f61f78e0480533ad47cc402587723b2200bc0e30cba193c1258029002e0d4c22184410db226d471681292419005e0718a5b029200940688016804b00a452d8171002d007e7498eb51b11005e0718a5b02860d540a28029007a053c32e86570c9e092c36c878b075a26d40948017063e23ba00bc24b002e)))) (q (q (ReplayFast.packedGroup 6 0x1c3438b856708d237547fd88490c2e141c7fe80b9099253d44f442418aba000431e863708a649dc3b294cf0e1a159c2348ffb285a3fcc12087f711421abc80082598996497a003c00d000e10540dc885a836f008422885f7036e29ac2d985ab0f720d944178a3d124a1f5c91692390326281c12c89ed137e105c7098dd5069209ac8fc83871bfd20be53587b9105e142e91c951b0172142c4e6482f94d616ac52e47d7947a267448888f704491ee62d9895486cb115c22a820928f2107444c425987ea105c2fb84570c7a18dc31f845510922064410888511be23c4bc3956b02821d9c3b883490dd2583498d41b784b217dc22b8455036e089491c951b2b860f341f680b90e1a55043b288df1092082449a41b784b200840db954706c9165e05681fd2aaa010401643658b6e07742fb859706ca06441b494f501721ee40ff8205035e0724020802d01ae1f5c20e885a8faf114447f8923132214dc28647b9a3ee17342e783690fae1ee44cd47d78bee1dac22b84550412107440c88f10fde1dbc39485a3035e21323dcd4f50172064449a80d70b8318cc10243658bee0d9422b845513d2266ca67820929810d962fb8365110a237c30f94cf0a62264c24687b88b2f16dc3ba859686cb115c229845506c9165e22884530b2e082470c8e130b8213344cd45978bee115c22a88490b2d1dd60c8836929ea15940e4808903f9170622884570412264ca67871711ca21942b8816d0409165e46f94cf13fd06de12c85f708ae11540db859714163b8c4d082091092221430f85331479165e0ee85850bee003400384172a8e268442d849311ae4cc40dc41b784b207742c280210b8221bc43a87d71196228c51381dd0b0a17dc228800d000e18f431b8453092626840db81c52032406c26586af2041124e22b84550412206441742598bee008422b845512aa16f42dc8323144e551c4d08209083a212444285f708ae115430f853104b2206447883dd8ede1dc439486e30ee90966229825886cb212412cc48d1c3102c6306922d0a9e17bc10583dd23d610fc2bd82230e420f341ea847506ca08ec058825887bb18342a7818b033a08e4a008259005a124c3d842398c1a153c2f7820b047247b4724825907ba4d1a010c8370b2e0082486c90d0a6e281a36fc40d2941165e2fb8596804320dc4c286df0042299c3b5845108a6269c4a789a914aa25644fb80b506d2246474394f52d2a19242b29097214a124cbbd49a980423bbc6d449a78042269c4fb8959064629524d3d0830042102c05a95bf123229544d383bf1425269e01094f713b2106c72389a7041217fc42d81e1135122de45b8732936b1ca439149a988ae1154a0c899588a2115c2b6498b8a9e553a4bbc74b12ee58224c1ce47124d25de28d85a8920b3e1415c4837930a1b7c0108a81106e241453389fd142524164828a0f0f0a2184b9789a4920b27f450d4837804220dc53c8861120a26aa41bca49004229e443085370c42221c44891e9105655ac4d589dd2aea20da4b7c557039e06249d048618bf221824b5c40d0441257e0de81c70ac924f60828e448a17114422a850a926b114422a89910a162672082c10501fe00b2430c20910c124b6211830090c3115422b93d090a310b40888236909f211421485ef046e47b40e685d90aca1be42624845820a54fa36fc56b0bea165e22b84551c424f422cac8890fbe07da2b5c02114f113161269322847b1e2cb1b41dfa40e49da08cc4070846175a010c1df0ad6131449a81190dbe08f44c585ed28a24e8c05c816d149a114422b8455004108f608c81df1396114c317823d2141077e2b584c513961b7c0ef896b0b5a28d472f896e8ad725ac08c84c50ad616542fe8597083e06bc10389cb289a0f3c4da83b08b2f081c2cb45958dbe077c2d68705146915ae4d584c5139624d408c86df084615ac7239501149a249c50280c513065194a35456b82323be40ef844d120e146449a8453213d131608c86df08a2115c4b5884f040e26a443084c50b2a16b44ca856d0ad606bc0b6817d0e1a21c44fc89928b2b046436f81df133621c40d789950b5e521c49e44c592d61b7c427820713521f844e5811903be1314b5494eb13d11316427841d12d617ec36f82070e361fbc72d89a910c22114109893508a2115c22985ad098a26542ca856d00fa06bc394816d03f624b2427c9cb109e26f44bb484f92d617ec08c86df03be114422b8a090412276c427885110d221944af85ed0b864e8c4cd816d0b5a15b24afc1190dbe077c22b845312de257c2d68a6110e1276e49a811908a211544ed4a0992d624d408c845108aa26a442789db8a0e02e4a28898493971e2408c493582321e2449a49bda9da046249ac5310c5d24b608c86df125a05f445f8934936b1ca42ca496b92d629aa4d4c45708aa17ec42446df82321b7c52e459588ae114c2ca49958bf6165a010c507004215b24c1c45108aa0314283496b92d6046608c8a1a92eb1e246db496b88a2077c4b58789217e4274a74925f08f6431c02384c31e552546228845512a125b69d68ea4924b28f477789429247267477189428b2f115c2298596920f236c291959a920b5d0c490480da3d21f8c752880d26ed240e30092f29133216c425c58f1d650c8e3a3872283ab0bd42f441199492046477681df146226144918921298e) (q (ReplayFast.packedGroup 6 0x23b43b8876f0d1a47e475187110e2a22ca0d6c00107f210ec41187e323f23a8c6e18ea50d6e02943cf864481f30d3495140eb81f21f041564021879a515a006c7ef11e23acc70780098e5206bc45f40079c0e4ada000c007150206b452e8001105e255400489f5001900060108009001a1cfcab78401035a10c400081c52c2603aa000c0010ad6008449c850b2c7205d441a400d8ad600340108009035a184c2b5820708ae11549e88893099106b600481ad03ae3c220d6c56b001a00840d6856b040e115c22a93d10b6629aa0d6c0210ad6081c22b8455080206b45248a6b0bea212412cc7e1110a237c6e196050c3d06b6004879d12a900362fa8a6a801300244d54001852215ac010845708aa081c00093d10bea124c1644001859227f4000800905222692000c021059206b40ee856b040e1904006800108ae18dc22a85f50b561ec440d88e926ee1c343c2875d0eae349c1c2825903010b26004800706c906b600382c9149a0b240038009136206b44c142c9859200242b5829113fa114a148c2911491124e00489fd13490b26004800705920d964d88e47124e06b452642c9801226ac2b5802108ae115410393d10bea0a444fe8a408523214c0d6c0210ad614dc4a840098ad621842b585f90042081c22b8455001210042e5881b0e361fac474888726ee06b452e426b8cee0bb2004c56b0bf20084103845708aa206c474826b29b20022135c56b0bf20d92004c02108020084103845508ae15ac2fc881b11d252a4010856b0bf2115422b82070afe206c474855d138200842b585f908aa115c10385cb0fd6086c05c871b110e187c24985030012281c148841913a6373c4fc826b137e0b243c29052852300842b585f908aa115c10385cb0fd647ec42d81af03c607fc4a140098042081c22a84570ad617e440d88e926ee1c6c443861f0b961fac10d850323f620ac3fa86430c82000431e86370c7e1054148843900125b32249c56b0bf2001c010820708ae115420085cb10361c6c3f588e9110e086c30f960514990d960b687b0800f001c2b585f70042115c22a9549110e187c103881b11d220e43f5836523f6086c0b6960509265c444ce44938042115422b856b06ca001c41c87eb23f605b4aa487ef21dd0d962008020800f008420080210ad620e43f5821b000e17dc22b84552a92221c30f8207103623a4b028942800f15ac010845708aa081c2fb93d10b7220e43f5921d000e0d9420e8493134213244f881d70f71124e010856b10721fac1e0821b23f605b400385f708ae1154aa488870c3e081c40d88e9109a58144f643658ad617dc010845708aa5524443861f040e4f442de8ec30a6223c453583dd1461001e2b585f70042115c22a9549110e081c9e88365000e124c49c850b1d86262c50744938ad617dc010845708aa5524443861f040e206c47488390fd6208c3218641000218f431b863f07e6105c21c91d12f1210ec09993770ece58140d68009870a26cc004400786ca20e43f5845708aa15ac01095491046081c2fb93d111320fcc20b843923a207bc003892e86cb21bc43a8898800f15ac22b84550042081c2fb93d106ca001c3ee8492913315ac2fb802108ae1154aa488870c3e14c410393d10fde23c44cb94fd06ca2fac7078eb30dc6283c07681af0e5215c243ac56b0042115c22a95490fde21d40d791cf135521d601088390fd624ca437d7450852070c2b585f70042115c22a9549110e187c486856b0bee008422b84552a92221c30f8207103623a441c87eb104623c41f984171bbe10e48e8978908761ca4099942112120e14b0548539c8e2482426c72513f120e6010856b040e115c22a85f70b9520de3078e5d063245dc3be470b8e1604a241ac7e510ca2652417c56b004216e441a47f7856a0ea23ebc41712251f462a797128f9f072c99597c52c06017a3dcc747117d1ec6010820708ae11544b6479d838a3c22397c41310711c0e2fd96ee8473103406e8228804300842b5419d843a067411c8019051601cc3d846af9e2a5c3a010c0211309132635785b909911abe4a485b314a1185e783861e8ae354dca30450b941616e449c41b7831e00b20bfc4972f5102c639180172a625ea2010c021036e05fc05844c98b56252a058c0b112aa16e452e445183d25dc2058c0b1080e13242d98451064629c2264c40712b611463c2944c816311444aa85bd0b661324535861301621cfc2a78507920e167a264ca35016229c2228d22d08ae115422889b112b6288450282090bf210544248a0288a348b41c0845708aa114c10485f910921c6c41087ef08a224e44a591cf0b1e1d040014453925e16cc4d244518b66283c4f983bb2ee10e0639f8722852317e41fa84150c3e10ec096823284b31e74464871882ff05fc524850b14b905fe0db817f150238bc50d417f82fe05b40c889ff08a2115c38b94cf04834a3c2b8417f804206dc52483f50b5616dc2ae81dd08a2003400084570482237c47288e711d62194429882b099215c4229817f0a0e426412c942d209e0e04148843c8a0f141c340924b08f2024c102450788a2115c22a8e13109207fc53585f9038a26aa229c64108a218f431b87cf0fa2232c450872f0d5e000c12c870308a61d3484e44538d02492c7a3872684b3114422990a72132096486144c98b6e114422b845308aa) (ReplayFast.packedGroup 6 0x1ec442d494b8c8a1ea44a588a191422f924a5c431060225262069730928700cc98d493998261c5c61a493587ea1ec47c38c3c8f4f035c2e783a5072a05aa322c7a71a1619146a04933901e21e23cfc79b10f1191691887a90f3e2c443ce87b12462539cbde861f110e1f8c3228be48f3f2c443d8879d1dde38bcbde8b110c3e221c44591e90f9224cc3cf8c7b299e315a499c19129ea02e409d807d040924be69886d319011e762108405069a51dcb6f8e850f0a1e7461e49279dba187a3f6c9e30fda533a492c7e323c11e56204820d06ce070c21495452bb2121c3ca49219fb63f8c490828709b63bfa491d3072a5d24867f18fdb05123faa171c2d705c60faa48cd6492c4d244648880c7018a2e6a488cc7501862f5a3d3cb111a82342c65a8d310a6e244461e89e30f4e4794062888517ca05047178d4492232c446a08537196a542c640891117ca0314b1388950fc603b444388db02823512488c42312221ea2489c42312230c040c780df201d24363c494768f531ea45ba49098696241e2ff841507ea3a8c8fc843b0d9e1b2c41088ed29ae53f447bc68d0df622a2463c0c5112922d635b868d0df61b3c454c6e9116a217a43bc66b0e331c64463887690eb1d8492a47a990ea22a409a87a909262c4447f834b11ed23fe20b8415187d23de69883f5087620844768ea323f229a46a28c3d0d961b3ca7e8eb30d1a1bec399887b10ed22a691887a8806722a442f4001800200ca018c00100612176000885c801f0004007400b8002002a42fc00110bd21e60008878919700049874877800221da3c7c0010f1d1e6e000879a91930ac41d447a990ea2c4409a87a9116734c4ac08c809147103431b47a98f5222865888d310e5e32d23d4cb110e0a2f942f6840d044e02e4bea8d31196a351469283430f5121d65ba88751142342a00fc01f1d2522865888be5026a228c3c488a1187a22cc9178d449167000420082072d76107432287e10fd61fa447688eb1d6653f49bb89c10d1a1adc33586fb0e6623349878245048e0f2a451cb1117ca04d465a88a30cbe228461e465f8cbe55f2451c1351a8a180cb6948a18c0e1e248a09467034e40240b9817519bd1da638b876885a30cf415282d0913305d4bed4895a3a6370a43acd0b291e04d2437d42f24d647323bec40b0c6d04d609a8d408db347a4b87450b881a193a09ac13516e90576ab59787196d04d658887b102ba04d458895811a6104d60ae877d026a1b6408e842d07ea21bc6408d45055e142c933486faaea320236cc3f516221b6442dccb51a8a0d0c70246d9886232d4640885b0826103467290890db1216e5888cb52ad620a442a86210b7248b469c415d82ba342a41ac4f12c551a161a486848efb1df45ba47b7910e2244b5895128efb04d49188cb5026a2c440ae877d17ca342c41a840108260d0cab587b723f23a8cae688230e1a1b240b687e32f1202e467288db022610c4309940b0812524c029839c906b2c4464091d719691df6918877d106a342c65a83431a8a5c1420085f7082e58947ac97872b9a3a8cafd85b9104207bc33588ed2dde4c6c57e8dde906b2f145f3883507ea0d0c702853717ad20d69188ba682bb35040ae923102691916a97962718e9057609a894d026a2dd42118b110c8a216c202815d106a35120aec7b110de2f9c6738dfb02b921be2fb861f110e21863f18ce5243a2f9242dcb110c8a108c640877d080e216c41ac7b11069216e65b950b1a6520d62fb861f19ca221c8f494cf0db3193c69c437d800223b419e841b054a20543b8876f0596091c38086e706fa55b2322c7b108461b6474283371a8a191403f888b0c221f24aca91ec8db3100c5f2815d149e221a0aec61f0bee351209acd410db204d4ab386d9162204d417f97bd187a20d43c58d4516ea29a471d8e3d02ba32048ff885b19ca0cdc148415d800210541a4815d1d4647e4410866b0d9a23b46ef94fd0df61a3444a485b85762c4441c85310a6e214c485885b01da04b477e92812f0e20848f288ed226629f242dc41517d64e9c3f791e50fe647a441088f32c165c3c49f94fd0df619ac141d31b05061c62429c88511224794415914b17d520e61a58e32906b1b6468547f580020ffc442888711da47a43fa94fc905f00041ff841d0c3e229c442888711da47a43faceb32f961d9c37d868d0cd61b3444a4135962230f468583f5026a32d23eec3f502691f061fa813386963bc2092c9e51c6a049409997588db3350436c94e716221b6461e84210f820abc1a68d451fe219123e0cb11187a17e4640879f0f6314dc698479f8c3e221c8f492771a611e766a296bb17c91df65f28737aefa34c238dd217110d1b6661e8b75196a17e458886d91a61197e3f784010fc636b469842dfa4160bcc32f836f05bd1b6629b80f3083201fc1a08e648c8b05046984643910a0502187c41d041255f407982a5274e1ca418746418f0a5cba31fc7871cbd18f645f97b3221118de2f6944f087e012421486d9015a4b42068cf8523ee53d40c885cf01ae0e5406883d702d60e9218cc60f0efa1cdc18c43a1a48e0e822b5c33f2f0d142e70286e312ad132619f843a89271e0c9174457867621ca22ac40308a70d9c756800c86cb23cc07687f317d50166131943b00b10b263f088df13662702148c0010bfe10741f7843b1042))) (q (ReplayFast.packedGroup 6 0x5c3c37d86b70e662ff446793c31d01281e48295bf137e04b457a8af115e6118c30a878b213928163068892920b261448249e99576533c55949058646126c09689f12efe24d44828f4f13d21ca4b038a038c2a383c3f791e92c1627fe38689f78f161d5a4f4c209082e17dc1fa93a71d664ba447888f311ea47a442a882b2e1e582c30f978708721ae40f488190abe2a4a49aca990b722c3a482c90513d2241409689f12efe105c2fb83f5081a1854394876f11e223d48f4882b2e1e582cbc384390d921c343c583370eba5b1449a4905920a39a24fac8f51056105c1fa843913e70efc54b49f18c2a36a249ac3b9126927b657a94cf15c927a64ad92e693cb1f6c33249db93b64f524eec5cf2825276ea5995c293b3173c33249d58a9e5ea22e3ca99161e2bbc0bb8a99161e171c57749d387be529a1dbc367076d273620b893e93973b6431049bfa84a374a4dec0052c4526d62e785571d9926c6926804309c126ae35886b3025110b62de85b91a4108fe216823e935305dc2e349a78ea216924d2c5b70c4126862f0859e933b533c682499b8a72369a4cbc5d1016d262e99084e12dc9260eba997a892db18548f288ed17d6383c759972729f925560e5941490b714dcbac468787de1a1a00bc54f002e5ea20dfc1c9037d214e30485f70c2a499cbac861f110a1b8c0768edb0bbe59623edc0d70fb51f063048c95192e05042db88851306324a228c1c90b4201b40fe43658c125ea4a98859e844b1ecc1b283dc825b0c8c42d8225025a214c2fc87c112aa221444891e51056473c30a84508f831f045b649559216187c29b8d2e90a717e41058cff0a6e187c442888723ca47a44f18c9d0e8e0a5c3918ccb299e341a096c85b025a02c62a780b0825b216c1128955025a082c4b689970bf2261c4c5885312160a5c653498b8bf218544c5861e932f18540a0898b910a22448f2882b239e11462288da892db25b45b5412d8576256c304841d0bf204b476d8821110a24fc0a0890b19a9256e20685cf0aae199421f80df035104b64c3895b0a6e04b45a9495b8b0a256a4aac85b12aa262c3f988f3136a3aca4c5cbeb01da262c29885390a6e1ecc676498b8bf2187c3e8888492ab089442d898b110a47944768e0f1d661ca40d782250c2a16946d4848d16ad20e603696ec844b216c4aa88390449265669f85b71a5120e641c85390a6e346c4c2c48d2f8908964aa8951081a089442d85f9199633fc68385371309255642d8955081a254415d8995044a261c0ee858512b6336c096c41d132e04b48fc82910e2e28e24cbcbeb274e1fbc3f991e911e6582cb8794cf29fa1bec38a86b7263628e4346803292b717e4933895b0c3d26560ee896d8b0a14dc0a0926712b75d64442888701e247a4005c8ed1d6647948e7960b2e1e1bec335800a92ab255442d46438bf2570467e91e50c8525564a88949081a08944b689e317d603b44ad82af106a1d1cb9a89550059260e2468edb0bbe54d24adcc8b192e256c64a496d8fde47948f48885028224be67b94cf1981216e4c9892f2a8e310c42d854f245a105c2fb898312da303c1fa893f077620844d788ed0b7a377c87a8c2692db105c0a08891105624fc60b485b8bee082c4c1896d10b630b4607890b052e265242dc96d0416266c4cb82ff028222144768ddf110e47a429b92670b0a1a34b87960b0d961c3c42d499b932a05024cbc29718212656448882b17fa5e1a4b6c4170bee0fbc49f83bb105226bc42a85b912d9260e20b85f7166614dc1fa89829327551c611499187ea38124c5c5f70282187467b85b916b125b60a08c2c925f24bc62189510bee25b46058c0f07ea105c29b8983869649ca4b6c40d044a25b41a58982930b25ec30f4983882e17dc1fd92732c4a14dc4b7c717185925b660f8c1d12b7533c913814092b3125c2d2444f8a66113a0dfc1bf005925560df818303fd25467c2819106d253d406b802d039207fa4a7c5cf2449067620685ef0cca067421f494b950620d2482c96f120924d619f8ad4925f25241d240ad9292550c0e285a51d8e4b8403985cf005a02b433243a5aa820f5caa181c502260e9447c95088f5717e43d589e29223007400881a8916f1b8cba948a196ea16e469c46a787e61a9a1bdc80307de104c152837b2cc51f6e06f802c8f3b1f6c00743479e923aca0aecb1102ba1e741a38c808f3b22843ce815d16220d0465a48b387ea5ac4aaf48a182ba2c441a58d0a8f6319ac4a14111ac4e48a40a0403b885a0abc20689490076214408883952c5a47b201dc1bb030600ea32fc4032a0519161fc821a89271d5c7af875c82bb057432f849304261914588878928ee039c4888649125e3e8232fc15d0c8a124c58887b1114232d461e865f1a8922863d892bf04262c442128605089a5434a8194730a321014073891111423e240798cb4914330bc61a8c1328da2fda3d8c78921b9124e322815d291e2f920aec64502ba124c68582ff246235145348d31120e30f23d4c5ed12921034121843f003623e20aecd0b11421ec432287a9162205744598d0a82bb2c44685815d104e1f2445b8c3d1a8a261c4ea8907195122de2f686650172090c95681c10a6258f49c747b19dda19166a087b10c8a24d458847b1a4621ec242dc8b70dd11ec66a08645162224d43228b1111661914588894b07ea) (q (ReplayFast.packedGroup 6 0x62e2a7818b0a0d18d64d290bf0c6a27b4394873f10a527b631a89a5217e2a3caa38f4f2896224c0d78a03126926964d2873f2755269630a878b11270184acc83672b9e0cb2429c93513ea377a31ac615025a27b431a95190f16141c42983f3024a30c46d687e31886221c0a0485394122fb4429978a8c6b27b4096863511260a6450583f3024a131c70246358c2a04b44f689a50a9e0a645078125107a151431a4a0f8532281c7198b8a94172824503899117d926964d2861500c254643c58e3b052d26964f689a5024a0fcc50589e5180d282e4d289ed10461f8caf981251861281e1a18baa934b26940968a0713da214e5048a0b10a62e2a505cbed112220ac44291e50e7e5464a2581af239e55ac5bf4a098a6e2f6a503c61513da2694283878b025a22148f29519140b2e2c4f18baa93db22b403049e9a9060f724d2c12d13d226945ed85370c3e18842fc8b87091a16e4be28b1893d326940968bdb0a6e05043108be10b722fb4593873f038a512a4d2c12d17a62f8429c89a493cb0d0c74e49d9877254724c6cd0719965aa45e5498b984a33fc64e88d78a6e1eaa462c887112220ac459489391260494619872f1811224e5d687dd171920fe67b8111178520ee67f962717951a566768111177d1a4e3498b0e8d23302c60f89a91661198661d8c1913522ce2140c04726bd062e24690ab09364b9c74883ab211a419c34a866105fe0a04aac406180c2153c0c591070a0f1854348418b80c2153c30a818b107a1e2a0c5c6150c12018441d812d0a0e072c0c5463597fa18d241dcf090f15062e30a87fb1e0e153c30481af0f161d04a8c859f1076224c2fc861f110a479411891cf031520ee0d786150a8a3c1cb0485231f9e20ec07985f90c3e221444391e50fc608c48e783c1192a36b45d1483b982e2e2c60d84c72e0a2cda283c54f0f161cfc28347fd8c2a2312349caad24322bba348cf072c850186030812d15da2c3490c8aaa89771a4425d84a1131912ee85184bb1e3d1a468479095095e3c7232ec20f2ce9097e023805103f9018612f898500c109be02881aa80c318542a28f07216a185412f878b0c2a151478385850ed61cfca8c8003039640742d280610faa416a030c0610d261cc446b87fd04de0d0431ac35b20dd121659b85b91871097e09686150cba123412f81a70c1216143a385551316000c24d93ab217e42ac3488485107620fc915887b0c6a3f124dacd050b722d8231ac6350df64c9c868971f2139262e3c5900884bf1974246874b0c12582437886eb2a3215544d582ed04be29ecb92425fa896262c12f835b2b464a224c5d44b03b2123430486150eb21a0404b898a87c3069c5478fff07c22aa4549817315d119760968615034e3c1c2a28ffd0cba42b430a85bd2fe924de0df8e90920b138c26f89018cee492a336c75f055e24da0dbc40d005a1f6c0db426b891a2854afe826b09c506de0c782288317106456b412d831604b439f93dd0c161034b04842b2f8a072c6b985231c0e125c4ee83df0fb602dc0db8228831704b40c5866d120123162a28f07237519b6336812d0c161cfc4628165136a123441e85552642173c332895b00321f6c297806900ea24124dac66d12ed1fee30a87fa918b23142e792e712ef185454787fb8a8a3c1c856466d825a10343fd85ef1d7e3c240c58193037e035c114418b9e121cfc305854f0b3e01dc2f795bf1d7e1034462818b0cd92316206843e8ff704b439f87fb27ba23142d289dd092e27924b5c5f9246d2316096873f0ff64f740e487db118a276497348c5825a1cfc3fd93dd03921f6ca8c8615118a07e42a2895186b63cf2462c12d0e7e1fec9ee81c90fb625aa3fdc12d0e7e182c30a8901118a25442a28f0712ee01dc4da80df285e02647fe90ad1e421fec84849b5825a2404462895112d525de206859f0442155c98f806f0fb52546305861502ca28044a880770fb6151486d85232c11254639f860b0b3e276400c8545263d231639f840d25ce173c2ab866512b61f6c0348075118a182c24685550e7e4c8430a9659120b1bac17689ab04ba3cb2480c12d0e7e182c2d289dd0b46125c2ab89e4919f182c4bb484786862d2a263c343180d0a6629b8298876f07640e8802c853332ac3ee8c3083af4f6c1db419d8a6e33f2096c12d120a0a640ce8afb16122c0c57783f50a66075c2a78ebf13b62a642de83bb0c422244415955f2a9e2b020ebcaef161e171c2db8a052f6e04ba0cec299120a04b4263819d03ae3afc4ed85ef0a9e211c0588893956e16f454348479d32399c443872923d2582c3868579272e1d620ebc58503ae1d1c0e597c520aa277403c93dd13c9075e20b8a8f1d32399c9328885110e224434691e910565e1c1fa82db2c1627a419b87790d6e19ac37d87332e36233448088ca833b067430684c705322414096840d07ea1d1c73488932a9e075c9948ec7151e173c0398f5905b61f6c19b86c9136a0bdc0278228898f17dc14c8905025a2bc457985330c3e221c8f489ed098e02c455a44c7825a0a642fb8af3120a2bc4299861f110e47a40ce89ec8533241409695bf119e2bec5848b0f16060fd423185b70a6618844458891108e20ac4568ac125aa557c14c829b098d233e48295bf025a082c2c288ad140e0a5c4a88a8f1d32221c8f4841724ca399c346960b1eb2) (ReplayFast.packedGroup 6 0x38cc1fa87652ee20c0c40e86ff06f205824bbd547180e2514aa3897690af104c42b4977966e0cfc4bb926f10e525de31085bd0b7230ac8348c38928b251464d494f835e27824a2d547184610642fc861f110a479411881af1e1227842fc861f110e47a44ce8cc8926b14fcaf649299706487460548b795862b6c45b8ae28b93444c7514509924e49dc36985c90a1124965ac8927167924860868e68919f0cec5a048b78bee249a42bc33b1de520ce20481a48ffb0cdc0d247c1867e53823b6c17519851a263fe874308dd066e205819b044119fe5ac950b168d171e8f683d9132e39222b9d2c10ae513be67789a9197d01861fa89ae802f01849088016890f16e458641a5a3d20692220c59f0a2e42b21f0c6e32bd90d960228043128a478a00bd5dd00c2005cb8e427f84fe411a16cc04724950696a548924802f01843e08609002e153c02b82d9220e027c0d242d9ab46017a0d2d62924ba246a00bc01705b20d94aa396892e56372c0d289f5152d0d9600b82d90c1201844fe92cf2f6e0f8424684ef0a622c3455f861f110a23b41b28aad0d122a621f0c06105b211043a38017151e027c1f090831e46493c14f8487216d0b661918061002e0b64aa389770e8e4b9c39d894e85b3018400b820b088218244fe92cf2f6e25dc24688330a622afc30f888511da0d942e389350cfe0d9c71282d886cb0d940d7876c907f1d8cb40483babb20db441d47fd891a4f1424686092bda158c98f87fc906b3cac846828720cd09fe89c911704fe458a078c0f101de1e6a029c0b700a60bea3b6c5a513061ca4371876c8fdb079481b47998ce65ada0b5c3df02d62a0a3c6c60b2c111ce6a1697a68d2b153c34a866f01311a7e15880b68d2b011c021857a8cdf01a403694a486cb0d9445b95e88be718242b185290a4e4c7c2d488cf1069169e72b82f88ac712349b044ef8c1214a4293932109de1a7c95245198e9a15f20e7c6090476073c15c401780c21ce4a3b801687232c9c2dc8be084fb1e34873911904fe459a00bc0610e721014b8a80170a9e1ce43a386948247048c13e883f072209ec7a085631e950e4679c85631e6109f6149828721be43642b190d68247169c091866f04fa215a091d125223e158c88e40838e8624a200bc0610e72268450780830d6214643598609091a1554094801713fa10141c881228a33568c3a3841f117e17ca1c8c06113fa005c4d08a0f01061acc304848d0aaa1ac409484ef0566101426d91cb0a4e0174b4492ab00ce0becaee972c824727b427782b3144a280c173942d0a6256441c8861f0a322214443892123ca1f8c3f68a0502463dac3cc8f82851358d450c82892c352866825827b20bd284e02397ba941f1ce41e44a0b96e22d5490c8b2694072854afe805d249650b402682fa93430184211873912fb101422448d987f62eea39cc061242201843e095dd0e72236403380972a8e5a2246cc083091a18240308739080a551c4be88d92bbe495c99489a1009527d696d8f031e3607bc79147ed9b86281239cc7390fd927b62fb85f918851ce6aee8061010627f420289ed0e8e1234a2592e700d25d4c70588e32e5a017439c49ed80c2368c220808313fa1d1c304848d28964b9c237855503b2153cba9853111c60e44960924f2c52246cb5186690e4e11a48418f23050e41721c8c3911961269632393be9317194c35a408380c24844aee808291871fbc8f287e323d22214461497dad1258a448d875122125b024b8c5b91a3d020e04f86150a8a3c1c3fd8f21210207c4041496d946e42ec2b4909290fb4b0443e495b87be0ac4bb446c18d8251824acd36d1b99144628885e8907f19bc7a24833891a1824419483b856600b42798642906711bc4198529263e20d63a187fdaa9a1bda34ac7570eb619d434a47ed8f82018200bc061002e1f0620294d28e774ae40378958802f018400b971c8d2b18243ad859f25ce125435a401780c2005c7c28441080a19fc06b82e50d2a0f4c24b81d926511a56304843f07320e7c2e78df10e9a125c2cf467f8c1201841058405044e173c1b38747075e573caec92e72f0a167a2f9c7470be50bce17c867f05e5005e00b971d00c117ce3ab875b0cea1c9c32985f32b461cea330c54f12b5005e03084051372005a283c27103b24caa00bc0610a0e101495785ef244a1f6c00b872300ea01a43a896288c8700b43ed80b68c6b0ac441a45078a0e32c43a395dd12b64b9c3fd85b71949170629b8caa8a0f551c2838537186234b43f68cda8a0f551c03089fd0f5657742834595800a101416b94388a0f0e4461886610282221c4b88c16890f1f5434e95a326510e46355861f110a47944f18c38831705dc2dc85950c3504b626184b71ec501864d2818b00c2141c57c406180c2269491883330a0e54b40ce861f110a221c3f189a5025a48c41998507184625b441d4317880227b2030c50715f2141c31a89a500c2262c61190bf0c861f02030c061025a141c4d2863507220da434a848d12fa0c5c02e97530226121c2e04391936a42fa18bc48d0a0e06740308369038a25f41ad8391062e0ae420897530dc6229c68846958ffa20fc34a8cf493db23c47ae88f2907f16dc41f979a9127242c9148eaa90a7137402384e28c6b1cfc44945078c6a214c4c2850690a718540308635113e1e2a31ac9a50c6a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x14cc2988061044a32945a58e47180e119c344c9fd1979119e20e83e12a66119a112c1470a6614c403089fd044a34a46448e470d12310c07685f908323a0411989930fde3574ba68bec844b051c0308e47083617dc2998531044a2fe461583dd11e223cc6ae885517161874ba68484844b106c2fb85330a6215c46ae839101620894638897106a60374a95975487232f4c1f09533072122de0d78dbe828f23d40a38441818e14220a3c441028e005c03089fd116d23d62208147002e312a220c14700c2110447a950b13fa005c64448f5888227f458b4441802e17dc20d861f1c4e221c39491e9137a28d43d589e90c1a23d40888b9f080e1c8c9678c7d2b0a16e42e7844091eb187c44587c9067a031c47a4a35a4ee2b42514d27715a514b6063976a885b49dc5fd4147828e14b42168060828f01844fe852d028e391c514861f146717dc6214a29910a23b462185f70836286a4f4d27717f1233693b8c4c8a5b051c46689e90a59286e29f83dc93d31d1c5a585b91c1a32c24cecc91243a2eaa296c52d028d25de246812a919b17e430f888523ca051c20c896b046203b40d783078a7e5a320a3c30700c2051c216ce47180d0c1e030814713fa32f42fc861f110a1074051414780c227f40a383071c8e2672183c5f90832187c44291e5046206bc183842d0c12017a183c5f90c3e22143e8897083b30c1c833414780c21d1caa3841f0c42221c3f189fd0c2a25dc4f48403221250840ec81d128b60d4c32488cd0faa238c7208565003e051c11349e9966e305c4d48ec118721c8c5c54977aede06bcaed932a91b3100446c40a381461f5409548cd919a25da4e8d3770eca0fec5c049bda4ee2d02216c42d16d216dc5b949718c2a5fd42de8970933b30ac2de8b36932f14cc694499396f616e469f497797f64c5c5c6412b91da479430495351c1e3acc2ef812a924314dc58b48f5826e03b496748cd8bee187c465c8870fc61cce5fc9317171514b629f90ac88cf16e46584323a0c62ab40668ad2812f14dc54b406193d225dc49080612a8e025c4de89931a6e0c8c2de85b9184e02c468943238b0a3a649328e43110e1a348f48f592c165c3c33586fb0d6e1ccc466852d11964c6c19d89d0812f551c4bb892100c2264c4f484670a6212344de80970bee0f7447988f50fe621544158e99121624fc191854f1d1e02c46074323932e30b204bcc33143616e41918d2e80c327a4233853112ee24844de9547133a025c39f8c310e4601841dd8a29146316f4bc04a2985aa06bc4f08cda80c330c44ce80610b7a3462030c5f900c126b60f089ac93d326f44bb89212a8e26745148a31195627a469b4a318c2a28a43c58921137a182424690bf0b7234b42a793ba945325dc4909547133a26f45148bdb14ca34642de8cdb186228b64a782d49453119c2988096937b24845b546439506190a47cc18f11f10e2e1dd838a8ae74bdc2b94393872626f24e9c40913a51ebe20f87ae944f16bc5144067802e057202ac06700a9179e21385e69443100487f4a1f88023a0a50ec3f32009245e20a8916859b10047bb4275859a09d22cdc4090b3527a668c85bd18622f6c1f9865a933b104c20a8bfe9243119c4bb89e912422672501c8230f812676299853116ce283c6158ca507ea267469485710cb635742dc8bd30162347a4cec5330e8e280c68f8f090e4606bc5e9899d05a9280e2dc908905aa253c669492193d2119c4908f0693d3119c4bb85311406025c4f44a1b8786457c16a49e9942a14c430a868901da27a43c58a190bf208cc8f287f3104223cc1ee87c11979286662185f707ba23c48f4960b0e1a20224f4cb3716f617e44f44a038a6e14c450c873f140604342374a198a6e14c4344810d002e2b845688a05162e115c2fb89b5104128562098417082a3022507c413082a301a502c413082e2b8a501c01715c2215c56849b591da0f724cbc9972ee126761fa8d5d1f66557c3f7899783d2473a4c9c413082e32b22b8c8f10fde3acca7e8e0f17d61ca437181af01da15c24bbccfd08ce25dc4c1c53319e525de23385312a8e025c30a878b217e214e61189b52a66344204bc609091a155439f883d28964c842378557142a09ac03786eb1356214c0168103012d1dce20e877292bb05ccbed49458802355c4434773891a18248f288ed046608c407681af2bda4c7c37187730b510f86740926501da0f8237fd31718d1119eaa38585128a119c37f897712ba302420b85f707ea28cc30f4977969a2cb420b85f724ce5d6430f8885110e47948f482310017016c005495d8bf2187c448882b13411bfe2338c9a8ad74ddc37d8dc31382032c05f86cb0d9e1e7a233c4670ad61bfc2fb89828dff119c2b589452a8e265c62145f387e647440f0955e88cf1bfcaa389452a5a187c44291e51326383c0d7841b114e25ac18680ed0ad61eac71387290dc6221c8f487e30c2a33f43c58af90be625749aa892705ea125c633846719924874a678bc90162341237fc9451a21119e71d943520cd119623384650f3d17ce246853f278a17ca2b5c9452a8e2d842c286ff167217dc30f8891105615aa4a2c94512ee17e44ce861f112220ac5a589a1877e5dc24cec977128a161437f89978bf2260e30f881d912220ac3e046ff882a17e430f888523ca08c4448882b110e47a4bac80f70412) (q (ReplayFast.packedGroup 6 0x30742fc953b2a3214c4429c57119fd16e62dc845f00c116e60e78061001616e4429951917b9214e3eb87f5aa3230ca3ebc3f30bf2105451e861d135e26b416a47bf8fa220822dcc1cf016218543b5878b077e42320e7c0b1001633f2058c00b16d6018491880b113fa002c69b40b1839e018400582ff0bee005c6188a4518ee16e40588d2d0fea242a2dcc01718ee2c1c2fb8bdb0b7a16e4a9d45bd960e54bc63b41cf8016073c03085bd0d130d446b045bd801630c42fb806106a2002c5ed85bd0fc2221490e890b0be7336c6968ea502da21322dec4212d7916e629887e30ae111de23b84e480170184918800a80bf2a7490e8ac48017002c02f8b3680af015c1d6448781160562005c05f0016025c2f9400b80be002c2dc85bd090e002a2dcc0610a6628dc5b34487a9960182005c5f900be16e42438017012e187c448882b00162d8c54c8deb1685002e00b85850015121e02f8b7b00be121c2dc8689112220ac20e8b411c3e2d82398cb41262e2c9a344c05f090e221491e80608b73017c2dc809700be16e42f9c0170b7b17e430f888723d226f22dccb7b090e2214030888723d210841a896e7055e26f2243c5f900c2187c298853316ce043c3d9448586920fc4778400b883a17e430f88a712d62494442888723ca47a40058e0e888314dc49340fb8da62fe202fc05f2a32018202fc0fb00be110429b8abe8883017c07d8017090a2fec2208ac0890b03ec00b85f70c3e0f8644391e913d1017e07d805f0a6214dc58b8f07083a54cc24383e080bf17e407d80170c3e221c8f4805f24ee32220c5c88723d228a202fc0fb00c212142fc861f110e47a493b85f90c3e22144768eb30e52005c44291e51c1e06bc2fc94150c12316c02f818b18f912162fc861f110a185407d8485002e192488990b089df249c644448592ee15121beca9b019a2aba179c40d01ba0d3c90586d7081a0abc06e82f284ef0abc13b40fb86fa03ec03084ef0e8e54643918a33090913be44391e906fa03ec030927704162fe414b8391126913561fa87d686fb17e407d806106fa187430f85310e8e043c391846f12e10df61be84150bf203ec03088851122479441591cf046624fc0d780ed05be1d1ca0a8e1f18b50b7e213820b081a0abc06e834f05be26621bec5b900c20df4a8c8d108723103415780dd069e3afc13b94ab24150df62fc80fb0b7201843b5837d0c3a16f4429437d8e8e17e444291e5247a383c0d780b1289650542778533124e319a07dc5b900c203ec1c88c2311965464519861d0c3e16f42988c430e6630ac20b837c87cb49dc5be43918bf20f9420a84d50c3a187c2de8a3d0a6254641c844d5910a221c44891e50fc620ac8e781af0be626d43a3941487cb17e41f2861d0b7a546442943e59792221c3f1931718cd03ee2dc806109aa0f94a8c810f1846048417f85850c2a109c3a3800313321e2c3718fd301f61efc43d87311d32105c93385bd0a62286461543e580c2546434484d500c20d3c2dc88911056221c30a878b18860f9471e89cd0b362e02344c88709aa01841a785b9125113562dc80612a3217e41a782af09aa187430f85310d110e461c88bec90a7214c67946898b7a109c3a389d10d1228f61f98a471f66557c3f081e91cf12746679810f08dd13563a38a3c87cb47a43f1963b243a5e248e880b902da0f9414b8c1913a230440cf96fb1aba1c342bf81ef2fa642b426a924692531f8c5c19593125129261e69216948f47441f98fb303de557a520d23d04b128f6213834f110a221c44891e5247a1f8c4158a3d082a473c49f81af0be650845de4a3d8fc62f2c90e92170812332a51bc6f511e926d620a893f17751bfe37f8bca8b7301841a88d610b7124d660b89a9187123d60878934890b121430e45b980c20d442dc8b8b13fa23d44da971b17d926d646f8993a4ee2e7a47ac9fd08420abc344cbed0bf21074b7388850c3a187c2de8531072116e61a8977d0b722fe41a885b913fa28cc2028351242e221c2dc88930c3a30e42de854f220e30aa2dcd77d13fa10842fc85b919125af412cc40104b116e62fc889313fa101490b96bb110e34fc30f854f220e265a233c5b7025d0ce61298198844b14dc570412b86725c5a051c1af2fb501860958cab02562dac09580610146073e4fe8d368147089430480a3025601840e785bd0b722c1c2338d2d023230c20e7c5f70c12005cb41861d0e52221c583872323d25ee463b8d2d2f9630c44d4870d08464b3c66d9669039d0896051812b00c227f469b8017160e31dc1128bda88cf106c2fb87ab2afa02c429887f31a2623cc1ee422587fe17dc103952f2b6e375c061889304490df64da87e0844b1f843f3866b0d9a20141be40a38256028c655414786a6534a051c06113fa028c0958d3681470184723812b186204ac5b5812b014616f42dc8d192a6634b2051c41b0bee18740518884825701840a385310a6e089415d812b1e0e2a5c8898ae10c9228d4304977d11be2aac8f28467157e046458685b9217104ae11281470a66018447a8ca5091a49dc72388df180e04ac34448f5844a051c03088f51c8e14cc298927711be47944fe8d2908ce310a47ac225028e14cc29880610836391c2fb927711be47a4476857107ba30aa233c5f9083208cc11880ed1dbd08960a38537044a005c5684225828e) (ReplayFast.packedGroup 6 0x13bc216810b0fea0cdca7044efae8a2fec22b8c0889ab0e745888c8319ce1354ba288fe89ab29b449f43e390ae32da1cecd450bea16cc30e88851122479441597b5073a2c5c10584d5052e0f8a26ac0dd081a3e143328221108a174c0c4845f9506554a1f1c7c118110e766a285f50b66187444291e52f6a0e7458b82df0216310a1cecd450bea16cc30e888523ca5ed4448882b073a2bbc502893e873b0e7449f84132e9a0e2c659439dae8a30621ccd7452f79017e011806100be0c8e090853702ba0c8c72a405f80c2008c0c5805f073217d42d9861d110e47a41ce927717410e760c5802300c2017c1cc85f50b66187444387e303164c5c64443998a0e2f9a02fc399073a17d42d9861d110a4794bda83e1110e47a41b3805f155a2e345d6834f227e0fd43b386c91aa5017e2fa85b30c3a017c44343e1903a18721cec36716222f9c3eb8c3f073a32dc440913e873b0d9c2048ead14050e666a285f50b66187444387e319d648745f64323912220ac16ec3bf2a39086642b8b9a83eb1f0465a418b8316185401184330f16018410c81f4845323249eb41f589aa208441488ed10aa377c74c872922f222820c5c02307ea008c0fa8061024205742d9818a83eb008c03081f5043316cc20b8a4283eb105c58881f519ca1abc87186d31a725d3464041f597ca380c672418b882e28fa0a2ca271a0904ee1b384292842562c0e981cd07520ae44a541198852142a011c0610e66008c0ae85b313e100fe21483672b9e102410695d904ce50840e681d3035e493c03f81f302da530c1cc872507c6096c01f955280bf102452740238e66018402f815d0bea008c08c853709dd0466011806102ba16cc2fa818b0c39008e030811902ba2c5c09d80f900c205742d984070416107c1b3922d05ae562cae795d904ce22fc88480752c5e4b0c0ed89f90732008cb9583e31bca1f5416e8dc1045104ee29b85f50b66187444587c9080e01fc0a294d324220cdc09d89cb017203b410c9224828b01fc2fa85b30c3a22243ef8c43036207d41de8cea8233018458b853702320c8c0a28be7174217d4493414582ba25e4761413b80fe04ec1a08cbc82332c5c03385b30a6e17d430d88870fc6589c5f6405f8e66017c08c814524620e1e21183571d09051608c806102ba17dc1f04119828a0464030815d080e534c19b838685af101ca69944d0846082c916836705ae3e14aec95cf0b2a099c925839b27ae44243a98d850faa13843fd43878a6e16cc30892cf01da01fc4e54145828a07de1a68d60828b01840ae81190a6e179c60385f700c205742d9861d110a21a447685e7080e082c20d96830ee21ca43718145245a0d9c45f91091872573c0d780751c62076c96184832e563b14b0783e31b821ebc16e8228828b187444391e903ee305a08cc06102ba17dc2d9861d110e47a451a815d0bce2afc3089231083e4b3c08c823b02262c340a28a271f0a2bb202fc733070e25c42d985f70c3a221c8f4805f0a6e357493b8a9c80bf1ccc4b885f70b660e1c02f839d124e2e7a0fbc3fb03ed0e762fb85b30c3a2274443405f8c3a221c3f1951700be347454e438792e20e1c29b845f15550e1e20289b912e227442fb85b30c322494088838711121f7c2028423041a0d9cae795d904ce1b5c9eb81af03a607343e682d702da01fc0f942d786ce573c202839d109a0e641f182d72aa51f366a9955312b655c45414387975617dc2d98619110e47a444288ed08361dc45dd88d903ef1d9430c88890fbe222c3ff807f068207dc1de87cd070e0c3415049d1880a17dc2d98619110e2aac6fe8a4f15d925c6030815c924b01840ae85e71716044455f47338e6625c46888e4700c2101c6a294f7124925c64b880612e8a308c2f38d0a92e31ccc7238970936b49dc62549ada4ee32024b8c935080e53dc03085f712e20f862d985e707c218724b8c41f187a320465a8209083a0a9493b83ff11be251640a835f28ad24d62038146924b310c1798cbc8e675d1403087331a8a3444bde8c430b66187444387e305e632f45f68351243a516c675473380c25ef449285e7184616cc30e88870fc6179c5c58733243a0d4ca2d8c16924b342cbde8c3d124a0d4c494cbe52efa3202492c41f17ca0964a6983cf28ad21ee37193668feb10a48f682370b9a211442781cd0aca223c0a8804304451c6676e861c8e0f04240458154890f042424346eda4ee2e4a2f3c41d1e7d16e639687188a0f5df4641445f928a3b0a179c4191e7d0186030800b16d509de41082c92cd909861a28290839f0a5c1f4859a80c30184a8c80b10c2a1e2c1308017039e02c4005835d0ff241ea130c0612a32002c2dc81cf00c209dc69b81d10fea1d1c22f82610e460efc2fb96ef135e1b8c47a8a3084c3105c20a8c3283a31d1c213820b0816179c1b39599282a141c982812903a20c84b398261005a0e6c15a839284ef01842dc827726b61bb4179427780c216e405886150f160abc206834f04ee001410584270e8e47fc1f583910e0e1d5a3fac3f107de314a2dcc87b0b72002c3fa8aa7002e2e5c030892524622e12492c5f91bd62084414874723ca21548e7890b035e5acc5ea47f5801616e443d80610fae48c43fa48cb869231da3fac01715722fd475084170fe921ee05885b9002e002c0308af318be2f04a9787e32462))) (q (ReplayFast.packedGroup 6 0x2de45938417035a235454b41ad835a5d1459b41ad964e5df45a08b61082e075c5ba81ad04b62d520d6c41712a65b8475994fd0e5a0b5c5a582df104247943bc8e0f17d606d40d642df882e5b84a7e83f5116610ec3f797ae85af48f4410828b87725dc20ebcb272efa2d045b0841703ae096e12d8b4b08120fd452788230991096e1a781ce83af2c9c5058145901a1fbc3a38e0f035e240a06fc061051603fc0eb814501be096c0ae85b30bea102c3af955300460b7c3a08def024e55bc1928c4507ea0b5c93842df8516008c67e425b85d2211446d81cd0aca066c08241f38b822b6a06fc28b028a075c07f802300c2096c16f8ec3110e22448f4882b125e037c309874f0f8207ca16fc0d91d86221c44891e9105633f406fd70f05be0efc364843d066e037c465911281bf184c105840d0cda482c1b680de85bf336c49f82d7882632aa12dc15d19ae03644d48d2a83af008c5ed8061004603fc1458d311d86051416b888703ae33f444391e913821f8c6e1889110560b7c63b41d786ce075c204825a85af01840118d311d86221c3f1921d19b505160308023051634c4761888523ca30c4bda8cfc824f0d9c1068145024e0accae7871d071d0a2ea9180ff804603fc69b41f3994e289c64640ff85e6008c0308d31051607cc0118ec30b66221c8f48891105617dc67e841707ea49c4733960b139a1ca438680ff19b507ce14582f3004601846988423080e3b0c44391e90b660834522832319b648b41b38d2d1c8e0b5c63b83ff2f960b6c38687130e1e1b344fc966907363b140b6839303e632ac3fb885085af03e416b43238846101c513864f1a590a2e030802305e634c476188870b660c8c8f48cfd17b60fd4701828b2c16336c63b83918e1a00fa191c02300c234c476188870fc617dc5ed8893243a17ca179c02305e6179c61842f380460bb60308d3081ff102c219820b08520d9c9eb803f2986574c1cd81d307520e4c07f82b5159655ac1a48c4683e716cc2a48ec3110e218c2b688890fbe221443496830e521cb4a108879035e2104718848903e50b7e16394e0851f1adc43b428b882e17dc9388e9905b6221c3f189b284bb0eec1f7843481d30124074423fa45e3242114c77b1bde56944f04219884a1d04b6a944c81ff102cae98ec51c22159408282270b9a171a06cc845109e03fc14584c5049a0f3c06c85650752219a0fac2531f21062e38b9526807f1024106842906ce530cae9839b2bb2573c1c982670451008e030818b0046208c41491e910aa3b0c4d640238046559c01181f5007e062c03082192e863b0c44391e90866311443989b483eb0184011803f031607d47618885110e47948f497b513d107d60fa9567196907d622b8c808317008c03081f5031620a442a8ec304335d0c0ae418b804600fc0c581f52aea1f0408c821919620e2c64840df81be035c1d4823e84331d044f08def2b4a55ba0fac18b007e008c03081f50bea16cc30e88851122479441597b50432559c603956b157d08662fa85b30c3a22148f297b5112220aca6587c1180d07d60ae94cb03ea2084411882923d2215461e860f041217e430f861d0a66228421587411a4a5c3cb0585ef0f0213d438688492796151c23982ec8317062c01f802300c20a3c10c85f50b6618744428887112247948f4882b2f6a0f943a0956f0dea097422b8b9e84330864ab38ba6851f062c01f802300c224a4761888711221f8c41593170f82559c625425da4ee2e3a0c5c023007e0a3c2fa85b30c3a221444391e523d25ed4b05870d031610241f0814504ba301a0c5c5f50b6618744438891105622148f297b50fc6062caba87c113390a3e0308023007e0b7c0ae94cb051e07d441191e92c161c340a242df82ba532c14784090c1e10ac1b389e11bde1d0403a95cf0f024b0c176871d29850a3e4308823196a104c49f8ce484bb1f8c5c595f3242e0d3c55f4145841a049c0eb959c80bf104c49f403f80c2017c090828f02ba00fc12e410bac4e2e7a01fc02300be042c14795750242019c3a0956f007e04640a28ebd1bdd05160a28cc8807f048403385f50b6614dc30d88890fbe221c3f1803f06450a3e011894d021509762fa85b30c3a221c8f4927718cd017e02f802300c20e64085825d0bea16cc30e888723d25d0cbd6425dae862c42085c10b0732008cab382f282170e640308d0a80bf008c085805f01f22be43af834f0b35096e8f487e324c1075e3af84092aa60ac42158367041a576412e825b051e0ea4ab781d71aed042e02f839d24220f8c2fa85b30c3a22148f28af905be0e44076810b27521a421f1c061162233141c889a91a01017e01180610732017c57c97430045017e179805e873b0e742fa85b30c3a221c3f1839906450e76011806100bd0bce61182f319350e66a9180228647332490e8bc883172e2c90e8c1680bf2c44685840506a61e14b8a40238046017c030832280bf017c0c5802300c20e7426a83e3073217d42d9861d110a221c8f291e92f6a28a4245842c87332c446418399091613bc4148855245a242c69d448b82161d3c4228f170b9a17640e686f9091513be47f8e1e87c70e741f185f50b661874443889123d220ac3e088cc87c70f8c64144d580c2008c0c5805f073a13542fa85b30c3a2214443889123ca47a441597b509de2bbc22e8ad289df) (q (ReplayFast.packedGroup 6 0x3d62155c725292d0a0e44387fd24e106061fa85f5087647e47518181104103061a1813505a2034420480670576104c0ee9275018228220c0c8ed05050306ab588230fc6104c1a185f507ea49c42d591f91d4619ac93a85371052208410382551d5a5e241af80c10176205415586d5114a22ac40b87d31036152c0c042838cd603843b8872b05050b461688413086631142e442d188260d0c1688c5b141a3a8a168c135065a0b440c894f511b64bb410242d18686104c1fa89e510461f8c40182d1173e57ec2de42d1aa5e0b445ed432d868610cc30a965a826b185406f8b55152e2d2c456884708260cb409a422d8e8208b2196d275012f025c5b542fb81be2d52175c4151d95021e20a8086833310ac3a0817b837a5b6a05fc42728ad00be0cc802f06a63212017cce9017e1fd40cc802f066e05ec1a79695190e31941fd88ae82f70d5405f87f5005e0cdc68783ef02f6208c8f494cf1a7a5c14ba68be8833300bc1758ce906a20cdc1298d3503320a9465c42eb85765a5432480bf0f161fd48c442e7825a0baa017c02f0f0a5d04017c0bf0fea0bec01782e71e6e02fc3fa81dd02920d5406e80db1236496400e8075034623f2173c0bf0fea00bc17382fb869e192417d42e782920d5417292d8825b0b9c096833285cf12c425e84bf1ecd00be05f802f0fea0b9c1a782fbad2a421a173c2e7005e0d5417d92590d3a568c008842b2d821d041d883cf29690bee1aa82e7005e10ac3a0874926e60ebc1e782fb0cf20cb2173c0bf05ce1fd41a7802f210e3e5c31187d50d1642040a792d9138e5a8c83e85050a7e345a345c5031a69188e842962920ae0a240a7868b2d464204311907c8d7f3ffc7f681e71e051a0e7bd957b09563db2175d7cd1ef10b9eab38354811701dc0ed40658122022c016402f8d92192417582e7134a1fc434786730dae1afc3bd80bf069e07740179259003a004403589f512225d340d1402f8ea202fc3fa802f1236157477284d320ae41f4821908320fe0194001402f8ea202fc3fa802f03ba246c0a1808b0d06088438e4683834e10ac1d9868310751fc632489a50fe11fd61de83bf198d1fc61a782e70fe2496c03592d88fe30b9c14447cd87ea0eeca5d47cbad2633c23dec0db2ae11eb6687833f19710e4e20a8393127d1c760ee81a70e3a3fdc6708bb88f37071c0de824a8b5318240df85a88f2f02546c741fb903e07ea3c0c8f10fde43f21b6c36d030e219a3afd665033d1c760d38bdf1fed1c0627f906a8d5b4b5c9f58150886f14c40a9417b886e238420b8cba8063057c0bd80308cdb17fc6a142158fc60dec10a40cb8376023c06544d5812a080a239c57708d50f8671f8438817f02fc69a43958fc63a940b684092b921cfcacc8ead0eb204a41eb8ba8817f343c05f97451881070606e8105127a070432140bf89aa1dac3c58071072a5c1c157834f228602fc5f4439584121354090807114ea32e41ca83e1001e2fa21f0c417081a09244a480dd0442060c123802d0212054419b871c872b5a543368c84861b042401642a38112080a150c53f149506ee7258f3b07b206ec0e083950496531212bc1cb0405032e79d810d037607041258150817f0fcc20b80bf190a0d3c0e78473077233a205fc3452e8d021e1f983e0801f0cfc1f985ff082e10ec1f288211046209cbc491d123ca23b43ff80bf0196383c11994fd1d66057c02d80010dce1b94185830d0f36003c3d6880b0e0221e43cb825707720a8c15086ad010d135626a8d0e8e6704fc0a693668d8f0acc3634691aa36064c4af81fe89ab01c43488d47299656c46208cb908260cfcaee8d410bfa1c7426a8be88e3b5d347438d3d19d21be61dc87ca8d5f10acb7e46918c925a545299567190a32e419d96950c920d5483a466d8676104c751463f811200b2316c3671739186e7dd85f3812a47c2243c53f090d08b6215924f284256943c041fd81da08b40fe45e7830a065401645d78a7e1ef22cac1af2c39135626a8d3d243233a420489e1149e22da26ac7410c1e10ac3c086eb0de20fcc1d693cb0eb2135433b857f02da0cfcae6424785625312122c245048e20522b2c53d091a18c497145618f2e003a27bd60509ee5302285cf3b021a40449b3938126c1141e36992772a3e239a277c8cf16c113563a0832c8917181ca3944898bd615f2239d23d0ac110d638b8d6e885b100473543e5882e1f843f187792bc90ad61e882b52b0d0f8e98b971b0fc10f86b5483b926a10ea6410839d8772557a1ccc0ed1ded0e4e3bc88208667465c8db84b91ef507662c79030835b2c7c5ad817d169d01c65bc8b6b035a01c4324878903b1033606680c7018a2c6a0ecced51681033654280cd151101c65b594f1152e0ccc2f694510b8618fc59b8b7b121a2d2c079957d0fe21fcc3e488f329fa1e2405c8fd30c5a4ae4298807103b204da199ca97164e589c3f091e506662cdc211878912f90cce54b833316f65aecabe8b4a86672a5c744878728ee2d2caae873f16e90c8e06280ed1129001e3af878d0e96001a0d6c1ad16f10bce0af885c835b1c140d642e9881a175a16bc7830e7e3ac46e841d78f060cca0d6cb7b035a2dac5b08b7912a6075c54b95811682103431b8b3704b7261c48441d7882e52bc5a089bd0da6237c751833706762d2ca34971b166d06b65bd8b6b16c2) (ReplayFast.packedGroup 6 0x16f614c81a50182037c5b085bd0cf22c9a2decb61245a2cdc5b885ab067e5f0a169c53f0e0d0a6614c840305a6051c03342d3834a030414c800b187a106410484030b7a218c64082a52efa2f940c894f501720b4a431c02316e916f60058d3085a749dc1ff86d305a5002e2de95dd0015217629887b9a3d215c23bad11323d2270455545bd8532018442e81a50b7a186c3ba84190bf22f6c696883d046206bc3dc45bd80c2217414c81a50182218c00b8b070bf257043d587ef14121f8c2de4863802e18548fb81910ba253d4ad996590dc6218c0ff81af2bd234da431c01708061094b2e4861867a4b3242ec0c1186118fe047863e90a3006410142d391be239c40a880506be56e4169484590ae2df241ec40111850a660d280c1053205746858c3d082617e469886c710ae32047438be50b9209648f28779239e253c6a246c781be2dd21cad529239d0a660d280c1107a0e5414c86c700ce0cfc03085f906d2104c43988211052479442a8233239e187430f80ed035e14c418395f11f76125c427824b04aa091c0b688448d8f03040d2883d05320e542fc83f51f361b1c19f885082c3058440a485187ea17e40308369082621cc96a8f871042208c29891e50fc608cc8e780ed035e0c1caf88fbb092e213c12a821b02da02e4100808f005a53141ef83d12cf5213e5f085b717a51b1ea01884e85330e5403086150eea005ca0183590c921b1c3c5916d22260a643d546c7913e01821cac06118620cfc209885117163e745fc86090b9221cc8fc8ea30bee208c38686c918861b1c1ca48518eea005c55f950b17f120f661185f90832018467e88510eea2f2412c91e5046608c407681af060e33cc7dd977b107a3412428c01715f2449c633484f802e0d648899670908b00b40478200907b118c2db90928bbf237c47491e50fd208c42ca8ea484d720f429f85df04d513c62a78609091a14fc04a84df08ea24dc27885278206149a40bc3f11f350a0e4768a1a834b002464840e5868a3bd2004c7f1018203941418817080632f42fb8c07083a00247438353175606943f788871c1e2fac30f81af01da14c40ff820302ae028c04480d5088500266038cbd102e100c2298067080600243fa82ab1749002620e85ab05aa00247214817980e205c6258841aefa32aa051c969012a05b40518202902f205c4eb8cb0902f21145d591f703221dd465e841d108214c44b488171d024994076887a908b2eac65e819103e621062fc861f110a479487748178b5616dc6514283acbe03963f880e51936205c1418409055632c2141c2831d0e2eac1c385ab2bba32d2141c3f500ce16ac0d08367070e4b5444391e92c161c349c2834b153d08961fa840905061872072c7f113ae205c3f880c1044a03920fdc95f03f520761fa85ab068a4b52072cc9b07ea32c4072881d196a16ac0d0836725aa221c3f191e92c165c3c3869385189626cc5d5481d882a32c41fa85f90eea2eac166843b068a312a072c6150f16105465e8c4506b23d648fc80e50ace064480646cd8bf2110420e82090b56152416d8e431d024f4436886cd0e561cb40778932902f0304603422593ae301c64d84151962227c65a85ab145907ce11281f2806310542fc8885110e47943f1803084d702541354031a39e08cc01891d08ffb2404271403180625e223fdc16d04a91fd68fb85d30322082c201841f06ce358417193ce8b030bcc119438788120fd42fc861d25aa1ff444342f380b60bcc8fd40e599362eac0928ae0815f5a2c05780e480cb01940aa413bac9a2452060c0c102760e1c7238c9a870f030409d83871922160464d438782761fec09d87f52cbe04ec0608c9a82770e1c723813a8f63316c93b8cda827704ec0608cc8870f04ec5768387027603043d88cc9080a1e14b1847b1870e005c40b80c1027633240ae881d125a1ec42d585b119a6135c671481d902e0e1c060813b122633221c3c13b15da205c40e8ee3027605742fa838717760344a9d8c5a907703140618c52903b04ec0608c4f067a0a944418cc0902f04ec17d47b199d61ec45dd4803af964ddc5c84795a5124fac2cc471d88463a1209dc71d1cfa04ea38ec13b2cbe1c72398c73116d51c76060867f81be2d8209dc71d027518662d58cf68b031e54211835723bd04ee06088171006030430c80df163e2d8c20d85f7151a18540308b590cfe14dc59e813b0ede23cc42a922d0b0104ee394813a8c33037c59384231d0a100c30892cf2816044c1e9900f22424f3a2c0c5810c31200e40180c1102f03fc7238b60900703fc401868a8f63106c93296830dca1b9c39585f70c3a221c3f1953d2c4e1ec2401cb6b02222a5a3d8c5f70c3a221c8f49265040e100416d876511821ec23ffc5392a751fee06f8b448fef2edc2d58bb483831b7c9288949030617440e047f581fe2d2a3f8c0df16951f4e20482aa8e3b10a41b3961e8cf301842098b750cf22daa353c33b173d1a2e06f8b7a8cf317d4311c33f0b930fcc3538ea30a0649ca2a5c0df164d0cb642b8bdc81835d1406042d180824b2209ac4171d41049e5049272818304d406081271921060620b8f59132216ac29b8180824f1e545708c4b2b0232aa060c2d100ce03045768413068649d4068c53719b50306168813501a2030455581270812019c58b82ab161a06842d588870ffa)))) (q (q (ReplayFast.packedGroup 6 0x2fc60b473dacaa2e2a383c4150bf20fbc1dc89ae8ddb02fc5dd46d18356083c9a646a7ae6a109c0bd802c8af7064c2f792df0af61c8498e45978e7a187a264c3ef0696381222ad6b11af10e9669b8c89124254ea19ec99317b5071698b8cda81c7550c0e283a5002a063c2cb80e2865b0574166c97b03410a8e2098417175908a6aa3815c82c316ac4dd40f58d4e2eaa064c3ff116e30c447386d328aa520205fc5bd13ae0dcc05f829901ea16ac06480c1187103d60648373017e0a642fa80c111861872064c5bd0c5a0dcc05f85bd053208a40b080c90b5603d44eb8be0819303241b980bf001210645164161acbe03261148373017e002414c85f50b7a077415180c90b5603d40b08707065905862de89d7178503d61b980bf053216ac00485bd03ba100416685bd13ae3412064c5f50c3a221c44891e91056115c0648bcb0dda0ffc16d86d109d903262fa861d110e47a43f1888508320b540d98e8101ea0a942008dc3119e03249bb870f02c10b3622b920511990a8e1148373017e0a6415185b10b56100c1b985bd06ce4f4c05f800905320b345f083730b7a100c1b393d3017e002420c82990bea11540518d20859b2c3419e8be08547107c1b3840306e6002420c85bd053217d4bdc82d50c3a06bc4428887117e2454a2b82a3149e2ab2151c2a3279908a61b980bf001210642de82990bea161416689e1035e0b5411891e5104208a442f83f5099108a63c28228859b0dcc05f8009083216f414c85f50b0a236c47085b10b5623d41fa89d703ba18544458c6d11aa2e644e1889d059923d61b980bf0532238446d85bd0b0a217e4eb885e91c3236c1b980bf0012106414c85f50c3a23841fa833f24e12386443888506ce2e4c63480218042293a46dc36706e616f405f82990b0a100c9e988db1b56068444584551731236e20f840306ce22144439457149e2e8246ac85f159a04945cc48cf88020bca19ec9232ab90c3e19e830e9197237c47491e50fd2232a466c4150bf209dc1798e78919708c4179d1e5041208cc12282f2817f16f44eb80be919300149e748c3910e47a445bc9e9186122be1a58180915728d458340bf8b7a18b405f48a187e217e430e92d5043e2212445cc7f0b56320a42fcc610b56318a41ecc390b5630f218bd3170fc6310c4438e98855b26ac3ac40bf817e217c05f8b9f111602fc15682ff06e616f40ee883d00622b4463e8415086617e430a83170b6e32246388eb3113b1ca4225488b817e2e7c05f82ad05fe0dcc2de81dd107a00c463e85ab2a323202018c415080217e4104861d07860b5444387e3118200c4179483d817e0ab456894e318cd02fe91880bf171602fc9188679aefa30c215ed77d157105862fc861d110e221410482d51d02230440a805b0ac102fe05f85f90c3a221c8f4888523ca082415683730b7a07741ff97cb0ece19e45558be129c61c3c5e4841525aa0f0c8e7881d057a016c0b0467987fe17e430e88870fc647a43b389b325aa5e740b697cb0e1a49dc33c94e319f919e64fc8af8863f0d14bc340bf817e48c461c9231055a02fc2d585b7157e30f461585bd012a566447a853f091a0c7cafe40bf8b7a02fc5f085ab11022f9230cc34504a9112e04a89f70bbe5362166d2e9274e19e475940bf855a222c30c82cd1a0a34fc20a80bf04ed0b3644185f9059a20f42db85ab06e616f410481dd089634946858d45012a105413b91cf2cda2fac2ef805b07fa4ddc4e0870f057a0582445c2ad29c6220ebbe8b068c335df4a8c8d2d0b5634c2217c61919f10ab621788830bf20ab430e888523ca222cab38ba1083a390c7078729112706bca0a488b885e220c2fc82ad0c3a221c44281252ace0d9c68e842728ae31a2444c66b09d910be21788830bf20ab430e8891105637aca9e8885179210841b3945717d9112e44085bc885f10bc44185f9055a1874448882b1bd654f45e484030f0a112c43dd6971bdd0ab644182ad173e0484092887b2a3205742d594e718c121ee644811118ed0ab644182ad10a717e42208bda863f138c33b831e855b220c42994e71106214ca9787e3110e0484156815d0342003469f42ad910616f4acc83690bf254ec298952f0fc604846eb86c90ae20adc4ca89ab091a0ab42714853aa5e1f843f185f92a760494429812110f63412429c8870a6e14c409281211112214c0ae48898342341c05fc367017d220e9188bf924622e2ca9787eb11d648c493b8c3091031d1c4aa487b8b5654640ae485fa4622fe237fcaa3082a387a156c63301ce1562078c0f1055914b629690d517e9177637f8cfe8b7b16f41b9845301f3185407c8297039e177471d878b1bde0c7435744ed8412187444291e5110e10749328e4317d6383c46086b70d1a1cac2c8885f27a202ac27645bd8b7a037c43d86c716d62cdc5b08b412efa2074593922d16e121ee06f85bd06e6114c2018b6b166e2d042fc94f7012e249a43ccb2710ef5df45a04869966649dc59546c780c21b1a433d6a5110d218e25491ae8b6716ac2d98b708b7b0dcc91884538182069414c85bd01be597c431886708062cdc5bd8453164d219e49a8b3716f62d045b5975b0019218eb2f8b37083e0d9c43187e1110a06845b8884d245a05b47528b2690c74794a2b955d15311e9673b8f0e8e0f104c19d84570f4a571233cd65305e5) (q (ReplayFast.packedGroup 6 0xac348845d07e2105421d88230bf232ac7cd91130db100aeab3802a8c33595416d86192b022afa30cc0010d22039216dd6551861039616d80e50c3119e65868f9b1961186616d8d31103a34b222ec34915950b6eb2a80bf05b6304c22e853b918623aa16dd655017e04d2130c2cd157504d661c82cd182d00ae09a96552f7a04840ae802b1bd62084414885504c21e7430e4261826a02fcb2a8001024209840158deb104247948e781af07e20d24778819319ba08049f583b906ba37a2015c3490c2a0b6c20b802b104223b46ef87292eba27da16dd5811865098609a812102ba0d24b2a97bd07e202fc1308deb1f363bc44148855034234bc51c829119a90986090815d2f7a09841a483f1082e1a1493885372f9109860908c19065a30ea09ac13502ba14ec1f8861905b6115c05f8ae7121e098230cc0e5161114eeb2a8ab91582105c369871f1d4504d609a869100010e5693b88df23ca0e5216dc2db24ed115e20a83f108ae165c32d43c3882a08240d085490b562214424865b0786499473382d509d213ac02d868d0f8504d609a86150f161924865853b0da634c229dc6d30a76068469645978f3a208229dc885112220ac22b8d3719561e744504135acaa5ef405f853b0c3e14c409a8c35185e30fc49c844f10ae58946148c03066e025498441358c2a06841a281348a77221c8f4845da4ee582c4b78c0e87c717d457885b10c390f1e6778cbf0f72533a1b6c6bd0dd2203c45d42158ee64794476836302b904d661d80e12c4a1ca44ff40f59a0e48646654001842a04d400080ed2caa0f1c0878c230bf2326c20c82330fde1f8c07a42bd8bf225ac30f8419110e1f8c15e4361883a106464e42bd834a5aa464b4215979204d61b08135057a17e400080ed082a08cc8f28821251a049410a80bf07722b121b0c2bd026a17e400080ed082a08cc8f28276857b595410a8135000203b405f82bd17ea2fc455780c51bb214dc3f387c90e3e04da15ed655026a085400080bf06c21f8c41180ed05790d86a97976c857b11745598c0f069214dc4464215826a000410a85f901da105411987ef23ca20841f9810f116610548f28821117e10ea10ad65517f259540008135021e222c41187e3262e30c20fac1bd06d904d600080ed2caa04d45c585f9082a08cc8f2882103ea2a7442d8b96826b000407682150bf2105411991e51042043c1458134842b59545c28001021e08520facdeb0dfd04d605f836117210006b2a80bf000204d415e81f517e62b1c62f8c4f0bf2098e29b859683eb59540008135057a039c05f83e30bf214ec061953b1f12266c29b8efb1982024c13181f48a775df457943c798ce308c2fc8af9033a54ea165c8f10fde221c1b1861c857b04d4b2a800115462e4c5c185f908822f0209ac2bd2caa000429d81250a5a039c05f8c1717f25e243f188230fce20147d3812507e60d2475087d9026a222c1e382cb07063e8c621874d26850af60008ad100023eb400082bd0a761054ba38b06857b14ecb2a8001057a2aba29dd6550a762e2c5048b9f07e20d247c3453b80022aaa16dc6d311be1e7416d43e3aefa307210dc7e111be0f1210ac84516fd0716bac8f870612499a000c00110962f220bcc1bd005903d6633931719f902f60e38200800319e41f180f50002312c63b84150bf2188a000c619038a19e41f180f5017e086c00080bd1f3a115c69886ed104102f68978cb480030fcc20a85f90412048405f85b110820cec7ce84571cc6095466d8a451042208c29d817923ca085442c91cf046602f4000421b843632f465593170fc2479447687d1239e377c2c78cb484373e7469b821b19b503d65cf80f51dea2f6a39ed1e5239e23b43e88ddf0b1e2f92376ce7f1e110f8e33c81c50c321bb41f1873d19021d7c8978c888ebf02fc62d83b90f7e4a3239ec0bf18b60fcc20a85f90b6231c404a83b9122e27bc0d783370ff608021f1c73d2ace0f8c46684f10ebd233624d87ce87c7105469883e31a891cf6ab3873c916f5df468c473d817e1cf42fc8415004a1ece1dc870787e61c1a012c0251a6d1d7e20a8d191a520f8eba3833707c51cf620a8cdb119e5d1a376c6790bf2071430c80bf173e2eec5ed88cd0c3e14cc5e984f117ca1bb4ab38bec8ddb0fc420a85f91c3e20841dc88ed0dda245a383c9170b1e1d7a376c58f1bbd19e6b2a8bf9062f19e45c541c58c320c5c2fc861d110e22443f1882b0dda4a341dc80bf03891bb638386ec862f595439e8bf918620c5c98b87e3110e36ac8978c3c8c3318643d9884b99fa5df463347b38c322f223ced1e511da0d8e4258e0e855305f41dc8964854f0ee41f0421b87e610542fc820908ae0cec1f2882104aa086c8f288ed048a05e40b780bd239e08cc3b7858f01ee1e749a041b991da016c10487710ede1a34153881503720d8c98842a7854e0aa43e1436188ae06920dcc209102a0d840dc4619916e17e43d988db0c3231dc63e96a90fc21f8c8f28887239e068422781af19020c1c6384619916e1ecc46d84150c3200946964619882a1ecc46d817d0c31236e05f8c5b017e2356bbe8cda8f672e7c37687070bf2233430f853117c2213c2d58be50f6611bc39f8bec919f0d1462d48cd9122230e415845c917f0cfc0d241c5838a316a45bd65510be1cf444ed2191871222e22b8c0690bf) (ReplayFast.packedGroup 6 0x28c7779655062d0586000842502c2028a167c42502c31e1441b40f1a3ca082420e8beb01e22052051c161014631f20b0c2cf0146000418f8e2f091a058464494cf059a3a6c46f815d0b6e25dc638416181460b3c18f848d000238bc2fc8c771912533c20e88df11d223b442a844f18e225a429f816d07ba0584640431f8146123490c8b9e825f04bca7b42cf84d6028e0519655059e000418f8e2f0d56110469640a3859e028c586431f859e028c0009655161a30e42fc8be12a5e54f418f87e123ca0cb44f18d3f29ce32c2196c79d12ee34e218fd53b0a72347a167c2cf0bf20004196831f014602fc7178437088215540ae8d3719b6533c4bb88de8aab0ffc16689fb0d9a33aa21bc001080e02fc21b8649222649144b04437817e2bb2167c001065a028cb2a8437299e239c4028abf059e301ca858c30859f1084742833704a60b3c6184437acaa217a196c555063e028c00084370aea182c4fe832c8c170004051831f0aaa10dc2ba92190002028c18f8555086e15d45f694cf059a237c4bb815c8aeb17e405f8bbb2a5e54f43f085ab02ba27f44bb8cea886f15540518001017e2bb41fb857513fa05742d58437155515d605f80a3063e155457683f70d262aac21b96a90b561f844bb8b108aab595405f8c1724322e2a284c5f90f5654ec5d5443782fa0b6a18fc0a32caa0c7c2db8437185617e42208d18886f16dc580431f814610dc0008e2f017e142418f8e9b1a510c7eb2a8001014610dc05f85090aaa14e418f45559c5e5edc74a450995da334c30a85390a8a42b221bc0012caa10dc28489fd13da3a52284c43701460cb221bc0a30a1210da29dc53b1f6a0b1c7d5453ba21636948b44509817e028c22e908320920a4c791900b1b691176a2c93eb040910de05f815d0bea2eeca9e8aec867321441024283812a21444b440d3854a0ce2051c001014659547178437012a080c0d780d31a7e30e4696853b24ed034e0518001086e034c04a82031c5e16ac22e8509050606bca67853b91be479488280ed12be175a141c41d0bee02fc67287b10506237a284d65501a610dc04a82571079117612b8d44886f034c0518001080e53dc7179655017e10dc68f85b12bba34e221bc5b7086e334c6948c2b1a3217dca67885d124d10de2db85ab1a4908be2fc8205040605b40d797d92f3904be1e8812e8147028c10c80008147117405183f701a6000405f8437243208bc69c84ed8b62347a21bcbe10b6e16aca678bd111be02544b491e5040606bc0de81ab0092548c5f3910501da175a117c0950bf225a4101816d035e06f40d5804923f61f843f191e5110e08bc30f80ed086d117606996551079028e06980012caa02fc60b845d0bf227f45dd8ceb19c610742db80a319a5117605f96550002034c60b87f707fe17e40ee845d0f0a02841a881a50832028c249870d1006232c2d58ce488bb338c2fc85b70b563344673839d883a028a16dc5f910ce1872069c0d300020b6c34495dc85b70004069821984ae072c3a390552f8a107c6da8095011e05ecb018574825f043ca3a40d3825e17e438c80d2825f595405f8135187903aea368c3881a7034c16d8d31017e336c69680011c5e15242fc82090002358469b841d299e058409788df02da14c447688492746403c4a384e70b9a04fcaeb40d38002034c10c841f01d60fdc2fc839d2432187444391e90eca1d9c69f8d390e2a13b21cecbd50bf23a5210cc00104321094075421981a617e405f83ff0c3a221c8f488030ece339467584ed0e26338a075c7410f0a1dec0508219289a071c1e788e3075d034eb2a80bf182e2e2c61e8c3902fa0582015c54521c900060158c6700565954075800101a614dc57c40d3924e14242fc80c71569000600080eb0056185432486d3073a034c86590b90f1634142db80e519e50e7601580eb0da6192400080bf1a160e740c9932325ae41341298cc8873b00ac05f8cc9059a34121cac5f90f5620ba075ccfd005700ac1ca80eb07ea31dc22e85f9073a0f2a22ec0bf07ea04cc56243cb8c3e14dc56840eb81d6117429d83cb072a00ac63883f50bf214cc30f839d912220ac1ce453b817e00ac62d43cb81d60f2c22ec09504ad0f2e05f802b18a60e542fc80010af631ac30c8c7281d70fd41ca85f900561234075809520c2080a075c00100560e5422e848d0bf203ac637853308ce1a4463d40eb800200ac1ca845d091a048434880eb059a31b2075c3f50bf2105410485330b625d647c3861f05aa21540d781b50a761d042158003076216441af93d1079613a4275830301d514ee2fc861f110a0fd47c3833719120714b8d8c4a891b02fc62d445d817e00ac0008c5318ea0b343488c72872b59540158bf8863f25ec310426bacaa2fe2072c60b091a1554135402b80560c7c072845c863f1174000802b082a17e493b8ef5072a249c46f83370a6247948e78233035e03b4101815701121b6a015c0bf2caa00ac22e831f0a7649da18fd27710ae23ac0d2882b2a320c7c60c4685925649da2bdc1930a9e15ec991445d800200ac22e95c30e1a595461884150d091176b2a8c3108ba34b420a87170d0b0d148fc4619a99e16dc3d144858b6e34b222ec0bf19b5034e0c993d52646013406989db037e1ed2072c4851f5a3bd2015c02b0c3200040728193072900ae30c800101ca))) (q (ReplayFast.packedGroup 6 0x126c2ae841507e617e410381dd08820ddc2e48d5d119609643f7888726ee5c3c8e782330c3a1ae41818849102a16240b186fd100215321bbc095082a042c1f985f9040e17246ae8259066e1fbc11783770465110604a84150bf2042c0d285c9066e11021e5cfbb073a336c20a8d1905b624c48a28d30873b10541f985f9040e14cc6698ca50b9235741ce4225853216ac112439d84b21fbc4118233251a0dde181837710290bce20a810b07e617e410381dd02425d64731861f110a221c8f287e323d2473cbc491d100b6057c01b80a500620c0c1ef937705e6091440a870f0ac10c1e0858415024207741ce83f3012a0b54103830707960a642d58a591a5a003c69f43cb8216105411783f3090a0f941e591d11a5a05f466d4485877233aa1e5c531082a042c1f985f9040e077409083e52f1202e40aa80ed04661fbc460800e860f0c1c65e439d87e60d84183839d04d60a642d584ec873b0d841f9830704d60e742998484873b347c1548cd2860f06941548cb0819725644c587268063221c3f191d1110a47948e791e9082a0fcc2fc82db26ee00c42b382f28063105416d803080175d1461197450002002c1a78337021657740658c0710e6208c6ae8c308197283cbd185f51879002e00580010196308a005c3cb0016043c00094cb0196091c1ce80950a7e055406d848d060e5ef2246c10b012a043c29f815501725e243f588eb0fc6221c00082af0196081c30f861d26ee5c3c61c92190abe1b240d08c170b96477427a942d2bfa30ba1cec0010016532c0658a330002002c06585090796042c08794cb0c3e221c246839d082e229c3718a4913310f2e000800b2996032c1e591452f790f2e000800b0216043ca6580cb0796025429f815501725e243f188230ad61f4c60b456b98860ee40cf43cb8216142430f8453110d002e00080cb18460004065810b0796002c2fa82991872486460b400b980e30e42099219182e002c11243cb82160004065855d0ad615d42fa83ca8aeb042c00080cb180e104c3118c308ad7114c28488870c3e17d48a28c3c8aab10249e9453987e6081c1bb830506f31f8446f96af23a10dde1bb8379022d142661885331855123608580271139114e00087e323d25bec8e89377248e5582005c00b1079113e67984671a09110620a83b9045d10de0e283e51d6e5814bc444258f3a0962183c1bf060d0b6e1fc88872aca224216ac2db0b2a0b521e5cc3909e230f21d2c5f71af50e76ac98c18860b106c182439587de0cfca6a430d9f7626fa085c001028e042a0e0c1510306091c186410b8002042c1248e87247207046828cc9059a0e720e0c10b0002037420682210306252412481c107ea091c016810902a2054c19b85311f0d0706085800124723a1c0e08249026a095c61e410b9792042cba28b8b0bf20e945ed83951756183c1e583df0a662f4c1fec7410d5e1bac37883ad27960ab21efc4150bf208241f797591f0e187c18188871122202c8f4882b2c160de4aaf43cb97c20b34a678be511d2039442a884f0c390e96ba28b8b02160fbc5f683a5175609ac75b94cf17c21cf441097b0874b10541f78001069e0a9a085c10b17760f2c0d28299074a0f76307822c879700041a781cf17750e961fa800108122fb413585ab05562f82085c10b17150e7612b8d0a872b532c000437b869e4d8a1b0c9971a6d0cf63068792812f025c03842e3800a0b8a174c60705d10cb620a8360801716140054147880a051a18fc5f90cd90c5e0d28c8e83730aec0dc42cf86e6114a14cc373053100261b9800881ff077407f424781aa091a06fc1dd01bd09ae209865a845f0fcc4f7405387be014a0d4c33b06f505864d881a88217009c06040a38a6e54e4b134001acaa06e400080a31dde05845fc85f9045e0f2c44387e302161dd2117c1b918ed05860b0826b0bf2028c117809500023bbc0dc82cf19120c5c8f28e0f035e080a18bc259173d0b3e13585f9014608bc00081b91dde2e5c1ce8c7884d706e4135422f8146000416781b90002028c777965517f217e463b8c89083a2e7c4e48c7104b214cc8f287d10c3e229c4b58e271c1e3204443868d00b608660d987e323d215aa10ac1b30ad506e600080a3059e0c5c10c81b90bf208bc18f952f2a7654f43f08531042a0e9218fc219110608be18b821903720254117841d2efa34da10cc00101463bbc18b88530146000410c8eef1555086600080a31dde192410c87851daa2f6a10cc0a300023bbc5f683ff0002028c77781b9012a080c0d783170a7e2f6c19e86d311be239c75c91e5100a1b8c88280ed0bae08640ac80b917560cdca8a421988420d4491f94f6837306e445b8218837306e418b82190bf25df43ff8b06863300a482342198002028c7778bd30002028c77781b9062e2aac4c08539072a1424a738bec8373000405181b9084a1e142498721063106e605f80a3062e0c7c0dc8cd304a600047778059209234a4510821911e21fbc1b18d2483730c7c18b83fd000204842fc820901463bbc0ee80bf00b2235412990432092414c2d8832d083a08bc1ee8753209e0e141bc8ff323f607e43f0901523ca20545f582a503710f769bf904b208e0a6c0a79040865b08646a2431f8002028c7778bd3017e00040518eef17760c7c2d887cf17c90c7e7778bed07ee3b5c5ed43178002) (q (ReplayFast.packedGroup 6 0xb4e03082d302b90c06133801b05e7037c54b42d584ce006c15e80df05aa019c06f85f5012e187c448882b13b10b56133801b152d0b4e16680df16e109ae91c800084cf0af4169800101be025c1358e3304ce2afcac08b3285a7005c0ae85f505a60af41f782d5157e087c30f889110562794ab38c0685ab0af41f782d50fba559c2e0834b1f0d0b5615e956706ee2b8478383de85a701840ae85f5057a0fbc1668c392ace19e215ec0d32a460af433f801b8036000215ed5232ace0aa657c8c23193606743d54283859a2bd2135ca9706922d02133c001165501860308017000109365ed8aab1756235c5c5401b84ce060c47c824d00361f6a133c94906020f5c20682210f4e10fa126c611031e060c47c82b90b8d08e613394b6846f17d42fb8b76846717bcb99422f80d2076a10fc537186103f61fc837304a25a8c07e821e844b0fbc1dc944884474b5ca2c8222843f0e24be841ad835a1db410cc17302ee2f0a10ac5490869008e59b8023186103de0de939881a70194a9180f680cb037c0728b7b01ee034c1a88d6101ee019406f80e516d621e4b5d8b2681a703942de80df16aa037c0728b7b01ca037c5b580f701ca037c5a58215164e24d4069421580ca039406f80f707f22dac20c85f90412096420f810da3ca23b44a28233061653f2069c0e501be03dc20394d3066e1fc40698b4081ef037c0728b61021a559c07b410d81be039410a810d0d8d08562de8b54821b039406f806516962dac2fc83ef082a08241ef833f2f8610ec75183b9104213d44b3891681ef039406f8b7b01ca037c5b080f705fe03942de806501be04345a9894107de0a4419b971b0751043607285bd01be2d5407280df01ee0bfc032810d12a626f414881c5843e237a086c3ef00ca48f41d440f781ca037c5bd80f700ca0cb407280df16c22dac07286c70b7a037c08685ef05f6058e1668b70821b039436385bd00ca17e406f8121021a115c17d8b4107de037411c8247078607141358b710a661e741268b67104227ac169410d81ca1fc207bc06501be03943458b270d8e2d845b583f3086e03da085c26b0f3a20841ca40f78bf206940b18b1d084a36aa032c0e501be2cdc72380e501be2cdc91880df01ca2d84ba180e501be03d4032810b0d8e18543c580e501be0fbc2fa8b4b082613bc83d927101ee16ca085c0652e9a042a032c0e501be2cdc07285bd01be04345aa80e501be2d8403280df01ca2dac072854b01be21da032d57501ca037c593899f0dc60d3c10a80e500ca499c5bd410d81be039407a8b6101ca037c1f7810d0fe213bc209843b10461f8c398410d81ca037c5b0810d066e039403080df164e2dd407280df0bea2d2c20985c916d5043607280df16c2039403080df164e2dd406f80e50bea04345b5806581ca0192086c0df1696187c20982da80cb14c4123810d0a6601945b34215a2ca2db2032c429046e074c0e6824b00c9058e448882b110e0fec5a38b1d08aa2d32085c0e5059e018436f8911021a4cf479d40f7ae9a0d5207ac2cf01822cba072c001028e002a03dc1ff04060224127403185420a0c3cb400b800201ec1a780310016042ca65810f01ca025429f81550172370c688923d0fc10396000807b069e532c1578031001617e408580f70c3e34444438a49074901ee000810b042601ec0b1800b0062025407280f50c1e14fc12380950e820664357822d0dd61bc410a81c72b4600b43a4838f135611da10ac3b30f6a5d2492d40f5865a341c07a8401053216ac16a416380f600c407283771a21039603d800b083a1dac2fc810b0c2a112c39492e91d6606bc47885bf0f6901ee01880f700f6039400580310bf23444227860f045a332203dc0e50062002c03d85850532058c2988571078e47a4299892e82c7161414c85f9089e332203dc0e50062002c2fc810b02c614c403d888504b210bc30e41638016107407280310bf2042c30f82bd1c4e229c44288870d1a47943f191e91c1e016c67e8a17042a342a07bc98319f90396085800b00623eec2fc80e5193633f46798cc91a22106412c853323ca187c1188887035e1f8c8f496b11e123a949bb8f511a1605b438685b10afe491c87540e58216002c01885f9083a326c67e8a1719e6096429991e50fa2187c4b58e27114e08c4685888701ee1a3410c407b883a479447680cf046653f445c83988063002c072803100020d3c08794cb082a042c03d80950a7e08bc0aa80b92f121f840e7923d090901ee000834f299617e40e7807b02c60d84694846719d5058e000834f039e17e408582a9247a096466d407b8bf2042c0008d2d148234fa018c0e5001600041a7810f048e042c01880950a7e055405c97890fc247948e781af0f6a093c248827100f500c6000834f29960bfc2fc810b03ba04847dd8453006223c43f788230c3e1874946853106c215c41b18ce52e360de2072c10b001600041798163044a025418180e51a5a16ac90c829919b50396085800105e6089404a8303082a17e410385c91aba096419b87ef060e473c2ef80e526ee5c3c27a88490b12157c69c4303882a0fcc16a4225844a346469692190b6e0e1c66d4225882a17e4299839d044a347a0b1c00b05e6042c1e584f102c60c0c69b83778c1e0ff2181c0010fa60fcc6558cdb1a6209ac2cb82de82c7042c00582f30796) (ReplayFast.packedGroup 6 0xec2fb80170b7a008c09080970c3e2244415802b007a2d52015c0d1017a005c01d85f70046048404b861f110e47a4004802b246221a2015c6490bee048404b861f110a23b40308009084e185420e896b1d6653f4067945701da1ca4371827104e60dbc15b802b075a0ab2068c009055e005c01d85f70046048404b861f110a109c5b0834d2dce1c7459b40bd802e008c09085bd05a62d5201ec417044900ee0058b7b002f008c00b803d007602f400d81b9115d00ee05e8009000200ec060c21f099102f6004800100760194611403d802e0024000803b0016310a00bc0230216030400081210416002401e8017052e034200bc009084e006c10485f500020abc00b861524ce3dd4bac861f0dc61ca40768885066a479413882731c1e06bc2c8884902f6139c08a802b01ca190a01ec1210182042c0048427083a006c00082af05fe02f401e853701de34b201ec00924ce5d6401e86e301da255a085c0c1003610742fa800900020abc09080170c2a109c0fb819d0c3e25ac71388a7110a03b439486e323ca5b64707827104e606bc08a802b02f61a9c072c633031e0802060c0c100120004206820b001603946758191119247fa072c00b07de04cc69b40c18012002c6888065a4220002011c0d3152e0024000803b157e03d4004820b000248440118065082e02f400d80f50012082c00092110046019414b811123d217d457483f50ece1d942d583c31111019614b8ae4804703d400480010076008c20b8065017b0004206823301ae3afc0c985ef001207d435381b70e5202f4713808d1e0d019600d82610036105c1f7800905fe082408888c105220cdc153402381ea0024000803b00360a0c0858ab48037000407280668013002c07f8009003659545a5401b801603fc0328023003607cc00480c1164e1ddc5b540238046002472382f300cb5954004402383e6106c00480c100460194086882910aa05040b1801b05da068459141638046048400d81f3083617dc00480c1037200040338065068604340d296251d46038441085370e221c5439688ed03021dc4372931b114a25cc3c740658036008c00480c103e62f243bb8cfc8047006c0f980090182008c1fd841b0bee002c0328a91150a2a3412c85c9040e14e4182896506fe2872058c82b0729008e00480c103e6106c072800100ce17dc005861515f21e2c5558b072dc20b6c2e481c30ede3a6429c81d88037008c0908009049a02c40ae84070846030400d864f02c50936004801b004604840f985f7001203045b080970349008e126800901a6101c211801b0c9e008a126c00901a6006c54682bd0012006c06980c1059a2a4c08c8a8910ae2a42058cee3016107ce00580ff03e6002c032806102ba17d412682630147028c69b426380162fb2126c00b00ca03d211bc00b00ca01845948b6d153208dc13141f383e609ac0058b7a83e70024060800b00ca01840ae82cd1a7d069620986868013034c0044135801604d20d0cea10303081c20d85f5068655ac070915d0302208c395872d0b0e4594aa486e5017504d607f8b38817747a43f184011b864ddc4e088c10175049e3839082822317e4165410b881a08cc06b819303ea1f6c05e863300d60f8c0678884817702ec3358932804701840ae80df059e2a4c1668a8a80130024603800b1886042c0118c31028222444158127022255ac5c58eef1845049e0048061187a002c621810b180e30c40a088911056008c0008135022255ac5c587f5184504361f789e482172afc004c10b0b7a002414c810d13c6235c8f28885034202fc20482ab1a5904360858009053216f405f8367021a1554586410d80162c5c1b381a1110a22443bc94571056107c4398af881df10742fc82090b5615247218e8124ca4f4439680ef06d9042e2fc8209021604340d281f307f6187c44391e90eca1d9c38a8711024e107471388a711821a3435b88a8824f002c65e410d80c2037c00589e311ae03cc3f787f323d223cc0ae8d3719b62dac52293a729fa0fec0dc872b0e5a1b943b287670e2a250a085cae1160e0bcc0308b110832042c2fc80f504122bb41fd82cd083e2c34777824d021a0962085c06116222be41fa80f502162bb207acb170017559c06980df001603040938267034a03d40008067157e131c209821f24e9099e00581a5024e1f7400581a5024e099c033800b034a049c583833f0bf208242098e3310e63a8cbe18821105613d48f285cb0b1208c2133c5f9017e000459d88171515049e069800b01820aa2005c0df001648c4183400b860e5d0c181800b060e049c13388470f6e08a42fa80970c3d099e0058a96824f002c1338b2680170c1c18095230016000403385f52aea049c1a4836301460d8465543638002548c00580670bea2b841b0c41305b60ddc30b4349824e548c005800100ce0b342fa8b0d014634b2093d52300160004033957507de17d41338aab1756104c1a181268603548c00580010602019a183c0d3057a559c18185f504ce0c1c55f84c717161edc185c21f0c3d0c1e13383070fba04945d543078bea0fbc1668307118a24c433c837716010c1e1338aaa8607548c18180d300ce00045b0430381a6548c180c2670bea0b565e48af9014633f2154d5230551099e06980df04cd0af6030815c84cf099c00d82d5057a0c045a0958116d5))))) (q (q (q (ReplayFast.packedGroup 6 0x150430186dd00ce2f8206bc66708b6000a01ec17d0a92533c46f88e910921fa401e946a819f02c4016815d12c61d1c12b8db52922063c04d40b180022c4c02bc02d02ba082c05885ef00ae570a058c0af015a00b40ae80b11dda1cfc9a180d68163000405680af047a17b4941853112c633f463380c70a1a34142318cf2815f02bc4b1802d02ba15ec07180ad01622fe4ac08c30816302bc056864912c63bb443780b11912033c6718a1118a2314c2319096819f261c63e89c918ee312ca6781c5120d02c60568deb104647a4ac08d2d299e1ec2057c001005a057405680cf01c6037c39f9519015e567c39180b081bf000411e40b1800210ec41191e9016233a202bc83f00ad035e0008c9881a70b9c09680d3066612d48ce40d389825e32057c0af00023122067c00118b102be0008af7159e0cec56f40ad805a057405692112bb902b6016815d015a2524206874703961a9c4ee80d7044d02b6016815d0e8e00b40ae80ad015e182439d86650b9e167c4ee8517081a08840fc91d912a2006a057c02d02ba25242068635037e1694a9b89dd087e125c05740b580025682057c18f0306190a016c0010012543c05a80010012543c589401d82463412004c0af0012258c17a802d003a064c91c92dd0409007600480af005a17b4941860312c6161400e80ce805b4734a278559031e060c01640cf815e17b400482b5084e16141059791287a4e7c102818f043a49a443a945c803b180c21385ed04161034157824310ea0fac00e82710236156c2888662805b00b41e794da815f00046748009015e101c9089245019e034600082532d2a192482640cf8002484464240af8002002400d956704790026057950f00123244057948f015e543c00480cf0f522bb462d950b19b5033e06780af2a1e00240688c17130e3322068c0af2a1e002457640cf815e3bb4a87800919962bbc06787a918ba542c66e40cf87ea02bc77680092a1e2bbc0058c18815f000400480af062e2b7c066c001016902be00480af01821fd431640afacaa000400480cd08160644a61870d015e02d40008abd15ee3aec58a40af881606441b393cf04163cbc05794f4819b00045758c15198e0d0c736955c818300046744009acaa0022058d4cf00c1028e2fd94d6812f152404b40098146002421980b1017a48e45f78359180e064c8e680b924722afcab58e091fea208c0d48bf8817b000462040b1814600240588eed142a02f45588c01098e1be205ec009017a028cab580bf904647a4a678c38817b028c55f40b18002567c61b8c05157a1c5c1a183b912fd028e05880a3001210cc1fd80bd1dda48e4622835920e2105421d88210f3a32f205ec001197202c60518009016248e42198359188a064c8e680b907f6002c7768415041241c47fa843b1042208c3ce81a915a502c62fe83fb1f36000491c951b159e02e42838b0481470fec00480a30162002c776841504120d2c21d8821104609148f494cf1966241c65340b180ca002405185fd07f63e6a051c0a301622b7438b94cf11ca21942a4896315b22b6c2d6970a81632c340338008814700040048b0b15be019ea6780b111d500f638b84fb09fa09043b44009807a523c64d803d291e308c01e948f00ce03cc01e80a3188a0d6405e951b18ce19240048cfc817b31146338d05054a1c5c9318cfc814717b42069239087e05b4682854912c633cc04bc5ad29b9019e01e948f15f100f60008c41007a01960008cb8807b000401e8eef1a1d00f600d8023007a01860008d3c807b0004717841901e617f42a494cf11be47944768235035e07fc0b694dd0b1e3acc6a340238002343a00dc0011625005e1a184132aee5572005c5fd1f35002636995b31fb90006004800101f202fa000c0d300460bec00d802300120004202834d00165b7c00b96bb182d006e01182fb004606e400d800b007a22bc664403d80462bb200bc023002e2eea005c023001633aa011c0d3007a008c03080650eee037c5b5406580460bca01ec023007900ee74f8c3880470194011801b0bea0004004806700760d3420296bb242e5b7c443830a80cf008c0328001001200ec1a684052d765b7c55f403b8046019400d85f5001618543c5803b00ce105cb7082db0ede1ca43ad90770c2e1acc26b826880cf005c16a403b80ca00ec01140658046006c2fa800b014603d2011c023003617d40008017001201940338097069a1014b6f8a090c3e22143ce8b8a812f006c0328067002e17d4504861f110a1e7400b80091d3e03045c14067802e2aaa01ec01701be08da01dc023003616ac58687771a59008e0698022805703f48244023802e00ac0118097007a17dc30e88870fc64874322803b019a019ca9e8b3e80cf1f8c90e8645002e0334548403d8056008c04b803b007a25c201dc0090076019a04bc02300c3037c00b8b268047008c015c02b0bee0fec00586150c3a221c8f487650f161c348c2875d070a0e0c8098669221900ae032809700c202f4033815d0056551c0928134817b002c6f98dab16c6221c44896b110565472030c00b15322bec0308df30451025e032801b1b56221cb58908280cb005c131406180162a643eb8ac0807b002c2fa8df3153254f45a1403b869a101438d8daa8057005c0058bcb15f631a4a9e8009001648c4a96402380ca002200bc00b01fe) (q (ReplayFast.packedGroup 6 0x3c60b860728e633241fa842925a203b436e8531281627941a188270f9204dc09c80b9010214f4089812d098a2f4a05dc00f182e02ecba28aec817702ec060800f182e170c6648637081a316cac08cda8177338c0578b55017633942d78bbb034e05d47ff40bb801e551c60b40af8182003c60b80bb15da02fc5dd80af025a3322057c125015e338c0078c17022233247718ce50182108c05d8aed017e2eec3178cdb018a540c20286491422039c7e185ad02810446060800f182e02ec57680bf025a2eea05fc5c300ad02be0078c17018202bc37740bb8182003c60b86070176048c5dd40bb817633240078c1704265d2c06440bba9e20302007c0bf1776082406089fb01d6332420a83f3001e04d467285fd0f0633ac0eb8ce30a9208a45aa812715da0444005834729fa1cb4395834b0876241c751882110461adc05d8848845317f40d8889883af030400780eb0f0633ac05f813519ca17f46648415177627ec2ae80af16aa06c472d95e90fde1fcc8f488f313824ddca6b81338d6e1bec33585b8801f08a457680bf177603ac6648235018204cc67280eb199202fc5dd81d719d605140078ce283af03ac664822915da04cc67284150182075c16b8ee7192104ce1148aed01d633241198ceb046e55f4099423781d633241148aed017e08d45dd42338bfa08a457680eb199202fc5dd8233046b1fbc3f195f319b508ce1148aed2b8208fa114d49f018103ae09280c101d6527c57640018002567a112c0010f95087e00087ac805f00040174071800201c210ec0012e79086e000963684030004b4a41f7800229d20f9c001160907660008b0a838b000468141c38002348a0dcc0011a1106de0008d40836b000461041b3800233ea0d4c001198d06960008b7883430004567419d800232120c9c001178d063e0008bd88307000469a418180022fa20a5c001162904560008d1681d70004674811519d611343718787017e2eec0a58c5b1d2e51dc19b8c9101e600046748cdb018a225429880ea829702fc5dd952f0fc2201c9178c91083203cc4304115824202fc5dd812519b6031448c8c9128ee039c3248a111f4102fe000811519d217b4a388ce5022a02fca768cc8817f052c67580bf16aa10740c08e5a822b00040a58ceb083a02fc5aa8ce9022a339472d87890302332208ac00119d2180408a8aed029633ac05f85ed024a332497189871922109c3a3818117d6383c07681af0b464ca4330851506ba0ad41984181817e2d5408a8aed02c7479441082dc829700043828ce8817f000467485ed0296339401680bf2939052e0008ce90c02048e4ba8122828314f46694135800233a43008bbb19921e0c675800f19c617ac2a78edb0435003e5dd8415001e21fc5aa400f8aba003c5768987026727ec1a5890719b5003e5dd8cdb001e324412b84270e8e36d4047817b0355049e05f81250192332205fc00119d21e2409140af824e00042ae81dd19d227ec5768133182e02bc0ae85fd005a2eec0928cc9082a0fcc3c180bf19d60d1c4658f490e5a1cac9bb828f29f90496000878919d102be0008133182e33a42f5855d03ba27ec300854f015e33243c38eef19d62eec46c85ff083a10b476d87ef0fc2160411840af8002153c67486010266305c57685eb0aba07742198415015e2eec1f9878319d617fc0924133800233a42f592ad067a0004674815d005a2eec0998789199104ce576812da46232443978cda824f0004a4a8ce8824b232c76d87e10789048e08a800119d2015c5764115800253bc6744111999223cc3f997b516aa00245768f491775043620b97be82173efc6b640578bda47dc02b40ff8ec21d8c09440fd8a7a475207cc3cd27ed03d6036849881df17b4a3d40eb8f0e18ba01ec2070079039601180c9800202ac012802f07ea03246a08ce9188217f43a095670f5a0ee48a4914d0b1e245a064d74301570004012969d18822fa46a08ce90f16351c18f87b3217d019e0008cd8805700046a34025a98e00ac03380ab004a5a74621402599d6105401240ab8056019c39b80ab0c06150436e80e5019251a40758c3081930324b4e8c0681930aec19d82a52d3a0322072d69d182d02ae07282ff0bf6105c10382772efa47944768e0f17d63acca7e872d0b222124055836c81cb105c15d827706aa1e741a2907080cf2fb45f280670a82180c36e83f1177608242fd898117b62f8436992770a923ae446f88e910361b8c8f288ed09d213ac4778eb301da1cb43959105036a06cc2c784650d09019eb4e8b8a8057019c0158ce50c06150436e92191a71038e0a596ca817f0fcc60b88cb138100aeb4e80670056322469b8c4319d602fc65e834f090a1054946863b2f7e208c28296fb2d4641f205fc33f010e525469f402b80ce00ac07280bf01c62fe205fc3b901dd00ae07280bf186232ac90c802b1a5902fe07280f5180e180c2a086dd017e0e5207ac5fb082e0fcc10396e11d660ee40cf863b2f7e245c41084fd08b103be2fd812680570fcc75b83e505be4ddc7a88ea510421c341bf83850f3a00aa072cc1719b6316c0078c91069e109c91e8b250fc2237cbc48ea526ee270405c816d0e1a1b2410281ff05ee0eac81f8758801f27ec10381dd0242003a033c067173e038e1a782470a820dec08783a301b605641509361076a1a9a033cbbb1756) (ReplayFast.packedGroup 6 0x383c5f5868d0df61adc02d815f014a1e7a0ddc705003506a600d81a9036b1c1458b41a9886606a45869219001e3eb419b88330f02073c57041a995f210742ff801b123a17ac0a28b110352003cb70876f29fa1cac0da82bb037206ec3f0882111be5f44b57928c83770cdc3bc971b15c106e6b70876f0d1a1004103962508763a8c38a88230d6e1e3c3f1842d114a370c2a386d509fa20620dac88315a106a600d8af9028a2c440109787066e066c54b8ed10fde479441982c915a1066e1b38df72c02155477540eba89a107ca7583cf080a35cc075946d01510666125879882cf02dc31f414b8a82052a0a8c5412e96052e28583a2826b150436e41338c0e2712010c3671042008441140a9990202a45fc9745033a521c5a0813518ce052c3be8b9f0e0a32241b989c915a203861fa84170bf60efc1a58f7d0c765bbc50e813301c1052e0ce9487168204d463384290c0e003c1dd814b26f647b429880ed144e31f406c8ad10696059a0a5c19d290e2d040a8800e826b06743c480672282052c00740a99902067410485fd03322e7c09a8c67082a066c5a081b12f6a05443f787f3001e1f8c8f488f32c7631f4bed8dc30bd61c940b6857d0a8e2064054819d082a17f44e4870519121dbc3b8937713821cac39686bd0cd613f4499419b83322e7c09a8c6707e606740cd8705191206a44eb8c7d0366312c75b833f07ca4ddc418907083670d9c21394570fc2237c7528dc326ee27040b680b90e1a15a42b386c9073e24ec84941a998ce0674007802507725854568419b866e04d4633841503322e7c1f98c810bfa06741ae83550192066c31787830876322441080e123ca1ca44498230833715040ce413583322e7c640819d0f1253c4568819b16824afc9778531066e53ac0d48135189506a62fe955d034337e43f7807d0fc657dc102419b833a1e240cc8151001e100c0cd8411083a10642238c8910f6312a0cdc19902a2003c64081b1173e17f4bed822902da213463e4199833a0664a478c668333320420a819915a200b45a081631cb50666a77819c832753bc0164191a1c61df4007416b8a9e18042f587830e7e374493d8f091c521a841ed8d972a9a0eb20a8cb9f02e6052c0ce8bf902d617aca6f8c89083a17fc0c88151190106462f594df028a32220b5cb9f033a052c5fc817306e607740d38c7d1ffe5aa42d785bb0fc2320463891e50e0a1d1c6448e0f035e4ca435f816193ba1344971415183625f6a0a5c19d02a22e7c0a581612a8e32020b0c5af18f905465cf817306e607747ff81a7033a052e2f5848b29be32247018c6682831e248a04137827a0ce209ac4210f12540c95f83cf026a0c6c18e853d291637046b988b8826b0d3422e92bf0f120a2409a8757123619d43c484db0c0651cc06541358512195c48d40d180ca04dc1a6819d019a003c09a834d01a104fe1078989074e05ea09bc06506a2006a09ac34d04020d3409a93eb28a609947939087053e430209ac351019a006a098c91b24b24b62096cff71e365a7cb534127a8e22c42091c1230f4a07c40f78f0082473c2c81681ed1fdd047664486d31a6d03ee07d8c3082272e7c3698bda816718040ae4067aa8e108c9f08e4702ba00b40e681d311a6391c0ae802d039a074c03885c300ce403c3ed92ed040219248438f2703d6400a033c4070846111400c82270ba6074c2908e4702ba00b410581130b06047495d804f00ce02cc072c04b1235019e00c85c31c8e07340e9815d005a160c072852100ce006a08ec2270ba6074c0e6819b08bd019e038807f019a493478d801f077a019a089c64101ca00640e985211c8e05740e685c30c9208047d08e2b2162044c0988f2700860ae2089c14b034207cc0ec85fb07fe152427b40e59c8e101c072811d06ae534a072ce4702ba00b40e98583242214840e685c30a8a044c15c851707a6013c0b09259123501ee1b394f503223a1c20581fa807b1e0421d403580a2492a002c147000a01ec01a80e500f600f409181510f36080a091c2470212179c10241158672056a088c247022101ee01e8247005e01ec088c5f30a7e25a42f3819509221ff43c8407b805e0d3c0a3807b01c70f743c5407b869e00f4060807b05ca04fc0a68a250faa1a7429486b52a4a4b02060d0c7211a0a7c795407b805e0c341a7803d2ad242347958fa7213a432c143850520ce04543ea8f5a807b091c31f808f037609240448095000a051c0cc81bd03ea01ec06481b5032606e40d481b3038a0c7c01e407b888607fa002c2470c12072c26a8257011e18fc1b48557005e001424a87430b5100d64a4824901ba10340e08220800b091c04781bf049201ec2f88005048e18fc2ab808f037e5ea4287865d07aa0f9c0718d52800b091c04781bf0c7e155cbd485a32fd2091c04781bf00f618fc2ab97a903fe09242f88125011218e494480050bd200d428d832f0182091c31f81250222048c944412581064f72091d6c3281a051c10f4111848e18fc2ab808f037e022431c824902ae044400296c9006a54240b596f2806b155c01a4111848e18fc2ab808f037e022431c824905ee0444a848a2b006b061c01a85f10a3a5ea2088c3cf0b890306044925a81771364023847e801f030405d85eb001e0e8c57640bf8b6a1542007c00f182e02fc9188c90817f02bc5aa80c10176))) (q (ReplayFast.packedGroup 6 0x13c93590f71eca0a4c8b84087800a52bc04b8037069e0cdc0438cb117c2104c3fd8204810f001406a814b024e025c043834f006e00144df80d500120cdc50780b3185630f423185ad2125049e06a8087006e025c0028009295e2f945e985ad021b118c4df91711eca0a1c14f8293225246749bc90f681ab00dc12b40b387e610ec410882323ca1f8c2a080b2810f0cdc1a98037012e0014a5780c92e96003c043810d0a820354069410d866e0d4c01b8097000a52bc064974b021a002492f8db10a82125c092824b003d04360648601021a3d7ca4d859e821b003c04384bb01ab49ac10240879a3e30ac0438bd281671054bc491fb017205b40fe8152812f025c2f58004812f0e8c0024037800a050c0a4814f012a023c04480e10d3e18fc01b824f0bd6154c14e40378286053c0028037069e02cc00281430292053c070869f0c7e03540c2816d012a0924047834f06a611ecaee80c9003e33b467b8cf9012e330206ac143000a053c0448095029207fc04780e10d3e06fc06a40e18ba24e5206ac89b2702268a05fc9dd250502ce02e88ee806f00140a791d4802f0ac406a80b709e6169a004c183000e33f40af8183001201c400b800719fa06bc4388c31036234c430080370e8e1d6c48189dd0b4654dc3ab86750bc65c2201bc00719fa1e240c14017800e33f40c18789024e34dc00b8c310bfe1074007800719fa0024038895d17b6101c003944d19f9005e0078183000e33f40338bdb0c0e0024038921d0fca2194a398d2d0316551c6984007800e003c01b8bdb024e34dc00b922d1a59005e0048071016632ac01b8bdb01e2006c0c18987032230c2003c0f1003602cc65583430826001c6988183006e2f6c2f6800900e20eec1f7825d002e209461887df0c0e10a4bea823b1a3206bc05f40b38166001c698800900e203c400d81632f6902ce9188c30800f060c01b8bdb0166038469b85ed0416001a070c0e12a8e30c2070c0b30a9e060c300803717b6002403895bf001e0eec7749770816734b40c1800900e202cc3c1838b1a6e003c01b8bdb01e2006c45681d102fa30c2059c183006e2f6c004807101e2006c6dd8c31024e34dc8718987021900de0708213001201c40c180b3001e380c69b816b006d02ce078801b016622b4070cd31001201c4078801b148a049c69b8e0301c1043600781d1195503c60938d37082e0024038818329de2f6c078887f1a5903c60c194ef17b60fcc00480710a82049c69b85eb255a30c40788e6f1a6103c60a28182819f203441140a78f061814a3340098012003c08680f10306543c05380ce821b00240d0800e81e3006c0c18009001e543c5ed8cfd290e02ce0788c3080130dcc059818319fa0dcca43841f18624bbca7895030e0a523c19b801b080a34dc5ed8c770c92039c20e800901863e841ba845d057e3e42059c00f021a05bc0598bda821b10cc0c1801b00ae04345ed417d930e32aa0b7c4330426029c064410d83061c1469b8e0300e20ee400440f187e6060c3828d37083a00844c3843b1bd632ac19b81cf18ed033e5ed8cfd07e6060c3828d37290e30c420e80c90c3634b4010843b066e0cfc0d98caa8167029c69881930305029e0c1860103961d1cbe289dd014e2f6c4ba950f2506145406785171345029e053800f01572204aee40a78396060c300874725e600de90c8d2c8013067c0c1803729e2029c5ed8975001202ca053c183006e1e240cf90f303061e2400783fb1a5a05f4b5487171fee1f943f5881111d60e343b4944d04a21b2420287352bf231da01bc1830e0a33f40cf800f07f634dc20b8439104647a4a678d2d006e2f6c34880ce806f33f469b819f001e105c1fd8439104647a4a678d2d104247945228183040e084c0868965143a18ec406803702de0dfc69880ab1016521c2fd801b014e0b0435d8c312b8203c20cfc19f0343060ca878bdb2a1a100c9778789257e53c469b9503066e4504298801b084230c465585ff034255f20cfc1832a1e2f6c67e81271a6e067ca4380211861049e382818281d74b04ae495cf17121ccc4e940a5aa1e01c202dc00f02ee2f8200dc0a50036016c55f80eb104647a4093800f299e2c340d48aab0bd610a41748ad104463eb41ae97168353006c0758823024e003c3f1805b157e4874a438a96824f03ac41191e9115603ac411805b157e006c204877d149e2aaa075c01b00b62afc30380eb162e1e0c218898f0efd03ae0528af907ea105c21c805b157e006ca4389f2814b016c55f801b0846029432f800e814b016c55f80671556108c00d9503091610145868ad128da2c1a02dc01b03522a5c02d8789014a2aac09385eb160e03ac58641278036523402d40a58bda00b4093405b814a2aac02d8af8814b06a454b80a506e6033a0d4c0a503522c440da89df15f106d600d81b503522c44052841d037a5f5c55541bda91e006a0d4c01b03522be43c4801b0c0202943a38db70eae2aac38696a08353006c30080a5082a24fc1c58821161a153c76d81b4814b003c00d81a915f20294a87805b1555029654b80a5035e06c4588874726524caca0a87d4814b06a40528af8837706c481441a98036057e3c494ea814b06ec58b8e0f23ca20844d0405b8802247420a81a9087647e47518821104619ac8f288ed0fc6370c752803703762c5c2ff876f29fa) (q (ReplayFast.packedGroup 6 0x1a4403094cf11d620ac145402b80be02f40138023082a0034007821314ca486403d81a5228a0182013c00d001e107c015802f004e3a140328181243201840a3819d00b204aa015c41f00be02f4104800d001e006c02e81a5006606046b0802d015a0cdc068815d033a03cc20c83f7061e0a9401593f10f1a0d7c37183128067006c10d841f00be02f4006800f03ee1e14015803300ca0344b8d96bb0fc254bc0ce403387f255f4079830f12321fbcb3e91e90dca1b9c4e093770cd64c6c388803280bb006c02e800d03ba087402f80bd0036086c3c2802b00ce021c006800f2afa1fbc8f494cf00c21c8c0db81b10bde03cc0ee93a31f9a405c03792c2810f101c20f80d10889019e02f80bd083a1ca43a38eb32cce06da02fc087129a028c0d2806700ca003400780230826017c1c58a6500c203640c0405f8046019c00d80b500ca003400780a3034a017c410880710460eec20980870852571c1c58a650e821b8c0308181062204640ce83591cf6598a051d5b1010d019e04395b1010e184c033874f0035019e0d280df01aa019c0514087810e59540d24087810e5d14051c05d0035021eba280c7003501ee0118415036e003c0c080c92fae0692006c0cd003600340c0807b034a0374ba280bc801b033400d800d00460d9c05180bd082a03740968087026200ac2ff8e0f17d63acc3b881af0e525054a108065079a0c2475688232f0d028e066801b001a008c1b3820d2c2206dc0518065052e0674bbe80f08147033400d800d00460d9c209808701c61ca43a080a30055038e066801b001a008c20982ff08524f5c92781d3043e568c92c91f90d461c34ae38754810f23c4476808681bb033400d800d00460fd41b3841501ba060409680e32f6a00ac3c581b71c1e42343a381af03c2505475283e500c90376066801b001a008c1fa80dd1cde06da06ec0cd0036003401183f5024e00ac3a381d100ca3adc09b8767033a1b2406e80010f7a091c07c83b7284104de066801b001a008c0e8806510ae03c2093c40b04160d9c2158f2f0e961e349b983b10d46049cad140e3819a006c0068023082a04c41b3812d2f6a06dc9ba878d0dea038a098c0cd003600340118367034a56c444f807b017a06dc0c0841513c206bca7f812d8fde4794043cead04ee10240ce400dacbe00ac0068e4701790036a2d8001033a003403fd1e924ee0022031c023082a0eec015878b07c2453c1c9806480bb0604066800f02e604840ee83bd00fe04b2029c05300c601740438f6e825f519c0d3411f821e04c206ac35125de009a057c0d5012a04dc0ac4027a4220d44a718027025e349c08f80af0349047e22e811f208502be1a894e3025e009c69387950756047c821945925a5009e0a5802706a210849088e85025e1ca4a718741015e00ac05e8eb311e247a4b588b9f24ee063a0a5d4e3043904c62a08156825f0d44097835101421e241a894f7080a192410094e3084e0f3c1d783290d5a413483a828d210d049e192937281bf559c06f410d8576043455280c3179904460d68219175d016e007817300b504360628aa4818f019c06f40c5818a031c5cf40eb87e2077a06ac0950a86056a04bd02b1eaa079c8be408780c6129c7bf406380a6017425e84a51ee1017626084bf10c5014e341957b098612b48d440378b9e501201ac3cd2be9007600f8008800b19f401a4001ae8a00041d18353006e0014038801d029e050c4d194af02920d3c44d862f0b9e180c36e80530f0601749608a23003d014e60e8cf7192a2f0420c8229080258e467c87e10f063b6c67f4037803a050c00089a30dc6053ca578005066e5d14004862f00e200dc1df843d104635748404037877e10f441088ed171653f43c18bec80035d141a7806506a6008c00e814f0292050c0178063006e1f0441187e3069e00041df8143029e06047be8ea502da014c9b0931f085a0182029c34f00020604017814302920cdc030897f0e1a5e7c036840912fe18ec38686c90afe014c26683a080c71024123925104420f4c0369360806f0014038401d800a01c404385410c5e1e0c04383a30a8200dc00e834f00c621f4ab4863101d6508a031c34f010e15041d189f500c6001430186dd2ca2025cb1440c1882a095204bc7d511c618c2043c03713ea0d4c1a78005003a018c1ee878b09261c941cb9651018249640434063806e00741a994af00c62bfc04b878b0925025e01b92510b9a0d3c1164063a4a217342e7803713ea062412383d301ba3e1400e94af08120d3c1a9806300ea08b4043c78b1449018e19b893d02fe0d9c116839b0f161c3481d9029044a018c000897e806f001401794af0c06150436e8036803b001429f801d005e52bc30186dd009f01c401bc1a713e9007629f800508120074a5786032faa18bc36e85cf0baa01c41b3974513ea594488392c3006e0e6ca1682e309ca1aa43a883b2806f1d4c239402583e2407a00ec409000a0d3c1a9801d01ba0b941b393cf073604c43929650803b14fc0a980b31bde1e2c41a4005810e0014a578097006e0d3c1a980d50a8618bcbea85d30b9e180c070820504060594a2081ab02a6014402780b32bfa13940128753003903560438037022102ce3ea97cf09c5021e01b8257006e025c002800906a6021c6828cf308c652bc68585ad021a081410181650356) (ReplayFast.packedGroup 6 0x1ce0058149250a0762024c1df001601940009453004218bc069842700e605243a88257062a080c05e817b081e192406480490356074c36e8e2d0bb60392039c0650042034c213800b01c218bc3a8831502f639840a18166801b01c40068089029e05240a1800b000200dc07080730c7e179c07b407386ce02dc33883d907a2207c0fc964e801b01c400580a5040602f48f881cb038e179c03988e3019a003499688ee801b06540b6800100a619240f381e112020032066c0bd02da00040058543031219240f381e080e7002c10181c7017a179c0e591f100ca01cc2a1977b0312019c7af81a101a501ce0058203038e02f42f380e1031e002c10180bd032a072c8f88073001a132c066400d8016003423540739172002c00080730932180c0dc86a5020605e41d9407380e606da0f6d495123d07ae1d1800a83c349ac0f041e783ae000419b81d301f6030408941e183c23dcc7c081231ed107860f0919f028a46420f0c007025646c20efd4ef001506e60a981b90a55076610180bd016a059413741d780ca48c406941d380ca00040e8cc670da600220e6cf2302763c7a0cfc5cd0b9e4d920ced42f10da056a031c13d00c504360ce8625021a067a0e2c747249d04c63928808824f049c09890950232428a098c16b0262423a093d09f2122049c85741c38a7a002a0e0c34b184506feab4817c837b3c7c0918f1c805b00b40ae419fa12a067c85b41b98d42148c24c81b7af82054a0bbc3ff04a60ef40bb87171026062a0dacf1b2106079c80b41b38bda00b4a38815c835b100c72941a9a356048c8cc406f856e01ba0d2c40107fe2e7a0d0c427249d05860b085a4833311a44b6402ba17600ac812417d8332428c85b812321290436086816b02fa42b2086d093021a42420cfc0dd215d067685f909d02fa431a0ccc199027605f48474199a142049c84940fd81fa002a0c9d7d50a7a158a0c8c04708f617ac14e418f8c06149a0c4d3810206268a0c2c3190a7604b403d418388120be202cc5d100b1060613e827f021a0374895915704f243e20bfc0c702b9001e25c800682fb12dc00341738a6a001a0b7c4b5000d05ae259800682c712fc003415f8b6a001a0a5c5ad000d051e2578006828b12b4003413b8956001a09bc4a9000d04c62538006825b1294003412b8946001a093c4a1000d048e24f80068233127400341118986001a086c4bd000d03fe213823881f312cc9d740f380020662064c433019103c609e82d080af048402b40bb8cee02ea075c0ff1be9038e2f691cd0086223a06fc64d0dc10376258800681b3341400792191791028e745800a812f028c04b40d7aef25632069c35500020d6a068c5bb000d003624086b10d66150c31787510ea60034000864906aa150c01b82b70e1503362a18095040625a4272942d0aee1d641d58f2c818f035c6e340c5940e2f22040c081000d018e00c89f480c3018403140c386960d0464d40bd840a27d403840b191fa02c409140a3814607c43f640b581a6139400340b183c207a40f28f04815f13fc00440a39ef207a478640a183ba0442043c075075d01ee45e807b1f520b147de407b85860b1c881406f86420e7a029c4e300a6001a033c4bb000d009e2318007804e001a032d4f1001500beb7496f4804f00f42498065001600f401386750d6a194ca4585cd1f61009e032803d0142009c033947706a250ec01780e71f3e3e5c14a8f9080cf00f400592bf01421504b8e835680cb53ac01ec7890015009e0138007800e33ca013d48f0015001e0058705000d00862a0800a800f34a4003802118e1001e01e9581000d0086005802717a610341fa8065007a00844f38ccd069618dc60685ff1f36241a010c0671042002c219802717a6008410582f5007a1df48ff8d9118560fd420b82090bfe3e6c1228907193d019e219802717a6082c1fa82f50042105c21d91ff1b21009e013840907ea0bd401084170866293c411843b066e166c6c8402780ca00f420b802680cb00f415d8021082e002c219806500ae2f4c90c96e100ce28bc68f8c2b0bd617fc1a394fd028a057439592090371019eb2a806580ce01c41c58c2b07de008400580651a3d019e005841711462f4c532807080cb105c49f882111da0eec2ff89df1d66019448b403d80360086005854101e21dac010800b00ce30ac01e83a280cf0544005402196ce5d1461580212e8a30ac20b800b0c02210c5e9814510fe347a032c1af0e52240c0ae4027869657ec6664021877e0fd4bb88e730386009c5e98e0300423342013c3bf07ea084c20e8e7302ba009c0758d14807b17b45e9977d0bd6175420a82f507ea31c468f8d292432003c8ff840900423294527803c80c72a840628bb280c320ec6cf405f8a5a0df455c405d818a2f540618c7280b3176431540339ffa13fc7fc402f821a1e82015c58d214d009e5e894af18dd008e1b3841f027500362a180ae801700ac00d80270046017c05e800d001e0fbc01781b70016037c032402f804e00ac006802f0162072c3048747228a261412b89dd1b6a54dc17a80430da100be006800f004e008c02f80bd082a069401589df02ba29940c08747001e0694391838b00c100ae006800f004e008c1f7805f017a00bc01581810066069403189df071606dc1c08060806700ac0c0800d00be02f40138023001e)))) (q (q (ReplayFast.packedGroup 6 0x3bc0a88089006e11440a1839f03f601143ac859d1c9d07ee0a887510072167a098c20502a2050c01b81310ea2167c2699568826305a40b3820501de043410281ff02d203bc26e859d0eb204c432c41f7829e0222096d093214204648564123824604b406e915082474564091915281530d1405441f58cea02143ab41f3a2b6458408c91548183411c08c910080170304005400d801a002a086c10d001506ce0d9800a82c3058400541918322002a0f6c8fb0015038e071800a83cf1224005405980b2002a08fc11f00150796959800a825f04bc00541e1a52e002a0edd1d5001502fe05f800a83b3122c00541418282002a0ebc843001500de01b800a81c3038400541338266002a0ead4710015074e4d1800a80af015c00541cb90de002a0e3cdb7001506f632a800a83734b8c00541b78c4e002a0d8c481001506a6714800a83433ec4005419f939e002a0cad4730015064e95f800a831f53a4005418ba8ce002a0c4d4df001505ee977800a82f352bc005417791de002a0b9c89b001505c69bd800a82d34b940054167a506002a0a9c6dd00150546300800a829f180c005414d8bd6002a0a4c7830015050e317800a824b18ac00541038c52002a079c625001502562f6800a8113002c0448095000203cc85080210dba42b40ce8119212503ce0058089012a150400580010dba0674047c08f213e048c848408f825a037484740898016050c2a0949f006e03849c592e5012a054434d808f272e022409280830d1e1d4c35a87830c7e168c0798103035e07e47e581990dc6022c61c95e90239050e00580950002008436e8629033a043209ac135001504fe85c81ef210d04ee00585e10ba6176c1f485e50c565f5400641318ce619ec3ac412b8b3a019a053c0a70015041e84190170b1a41fa080c5132679019e270806681ef3e4c005404dafaa002a023c00102b1004e000804700990046009801100821312012c07d036a079401240ef8cfa0b62072d42d05ee19f49a2407f80fe006a067c53b0b26461a066c0cf2f8a033412b40cf8016072c2a0819f2505033624b95051b6903260b1812d01ba3d82060c48b0f121c9442681310c7a1d743a2917722221ad2026c04d02b502ae040809f1e45029e0c997250ac902960a2813b02463c648398ee520d502867c78fc303d23eda045c021011600e485c80a70a460284020806d27161a5c71680c105ea029492d8327013a020c6da80ab228a05ec65740c1a2fe03748b940a7a1f6037482340a584f644ec06e912c814300040ab408b811606a406e812d2321022e8dc919f023246c2043c00102b501fe0b9800880eb144cbc1406f9fbe09ec7eb406580ca3c8c849812b214101960de8007028a423a029d0831e36001c83e4049809246547b181452319012602480070256469a024cf6d02463de2006c62503a9000600586030a821b74024800d00020194685400d80161c1402480011a7200040eb804911fe077c006833707ea10ec41187e32c722f92000c06500a6000463381df17925df40044053801653bc1fa81d70146002c19b805300de17ac03a96cd143e208a03acc43019e5e1a037c053000200340eb833700125df45fc8c7d02ea0302029c00107ea075c19b8b9f17165b3403f8822809302840058053029247cc06680530002192485c80010c92003402481b10b0a075c8119293210e07bc8014053801a02942d7800b010e150c050804903ae01940008053019a48b40cb40538c9206c42c280531e2207c481740538c920774326805300ee022c961816900de02d49e3839f091250b2037d40700de034a029c1dd06ce193432484df00a619dca03924b01a61c94213839f258601d41d787512d324622052c00b010e150c00080a1001a01240d8858503ba075c05280c90c9a029c26f80530cee501c9258725073e05c40a940a78b0a075c0508049001a06c400580870a86029405380c8819b01242c2800d0002074c08997b501521fbc3f193170011032600086491f1a40dc81c85030011029600681d7014a407c053c1dd00ee4b0c4fa40a58016150c317800d03ba075c00084df00a619dc02694070ea6492c1cf922d031a407cbe081da810f02840068049036216140ee81d70016057c053802100a602941b380c91e6e18bc4fa87530ea24b0cbcc80868193161400680490362057c053802100a6075c0ee80a50c9a4e5c0008649016f164c00440a78016150405380b50d365e0c819903702de3c3a053c1ed0015029681a9037026e3c3a050c1df066e0004032800d0092069403980a701422e7c5d7817717850286032800d014206c42fe800b2fb63a9420e87e5014a21940c587051a0d029e1df82ea814b0194005870519950126053800d03ae000419b80a501f6012420b87cd001d012600081d7014e03ec006800f1886361c0248c38814f075c0328c23014e075c1b38b8b001a075c000800b245a03bc20591f301f630e40b6814d029216bc2a4970f11ca21942b7856d0e1a11841cd8f370169029e05380a5016e00341df83371e2610f205bc00d03ae00040b6817518721c94ad440a783ae01cc61c800d0b5e085400740a583ae01946114073a92a002a024c0a7001500360058071001a150400580e10092077c032800101a6103c03980a502860404083846d03b1029621381530ce2025431f82f5027d) (q (ReplayFast.packedGroup 6 0x12402a803100e200640d880fd003e03ec08e81d1022604cc20b83bf1efa065a00fc049265e01e40188071003242e484381e903e207bc8118f2720060594269809100a6007c9f240558042050c00c80fd009200c4038875100a901ce2c5851f214901560d8808700421b8c0ef810f08de01541fa8073077e39cc6a240878dc60cb40ef808700a900c600c80010061021e1fa807317da04741df863a80ab07440d28bc913823ae447487e90bb9012600c80210002012402a9303010d02368f288ed1cb653f4686408b811628541df97be81172e2c1fa8bed00e717fc8b5406f80de57a461197bf171501be69f8bed1efa344202acd49003203f4010800109a607dc048806f00aa05ca037c69705ee01cc81f806f0ded012600c8021029a022c02484d90af21d4c0a140498032008434b8d490116023426f84750d66000405687510ea6079c018808f06d6063409486c505660124125802102120782047c1e7029a05e40d1820f06e204a40a7954c811b053400c84cb0af21d4c07b408b804200da024c0210002012417b81830a465a8c26f40878042000426f890501b6039203ecf97210a420407c907c80f741b4052907080e70bdca0796c080df0acc0c1406b930e5c3cb0595e9116a535a02cc1df02b901260008154808f000404f4043829e149201cc05b00e100a604f8005829e0014010800102a6067200cc0191dca001200fc54f2ead00660028021010e07ac0a6942e800b00840008043028600dc002804902b2021c03e81510ea2168c00c80bc800b00a409e8021003e050c00280b6805307dc010801f008600a4000808d02ae00e40208fd526b23f6413d8fe0803f010c00f869b00b1007e010807500e2034403980430052011c92e904700b2007c035806e80b3008402c4047804201d40388073008e021c031809680eb008400081f7022a011a039c0dd02c601d478e401f8042050c09e80050086000401c807305ee26dc00f8c72808704340f54029805201ec0108043024e01b40fb946280530084014826d008600040c0404380f6023c076804303a63524057808a815b00840a14043815a4974021802921ee09ec8b840ad81da008434d9388811f008402190ac80f703b4023404381da0084000815900ea010c0fb807100f607bc010908080f700847fe4079804203ba03ac0750087010c010808e8087010c0fb93a480eb07dc038807501ba07bc7fc407581ba41f2014c0ed005201ac03a80dd20b101d6010905a80d7011c0fb8021000255fc9ac402980520084856402980d605ac85b802901da011c0ef80210d364e2c03a803903ee000482e93590d6a1a3c02080430f325a3c06740478042011a035c02901da0084000912902b201e4000915503ee01ac8ce917508e101ae0fb800126b24964020811e805300840008127009202b40fb802922524de434e806b24b24d6435a868f01aa01043cc8593030a0332014c029004201240fb8001015a049c08c913126f21a74035925926b21ad434780d500821e642c9807b019900a6010804903ee00040568127232a44dc9bc869d00d649649ac80c10d6a1a3c06a804100521e642c980cd8ff2317a046cfe51fce04647f44075811a06da006c151029a153c006812480a74e0c082822e804b145c28988d2800f01dc28b8100800b001c0028281037d00160028007134a120c07a8089013d001e05e945f000e55a405a4007817a517c4d282f501e6014c032800700ea080c03880251475001e70a8d55000e388a04ec1cd0222051c85040058042034c002814f01fe07ac08680370ea2168c03e40058292269406980ff2f0607ac0868673000a043c0664005934a00040f5857326ce19240a781352f060014038859d00ee018c0ad809d2e6e55a43ac40d381fe034c09340ff80264d7a069cd4903c902761b2809c819b1b5c9a286c0819305440a68694815b048c0f940498092032402480cd1eca04647b7407d80024e2c384815880b3023c09640358d2e079402c8131026e1a7434c800102de034c1ae8753015a042c01a800103ca0d74056810b01a648c40de807d134a01fc19b80ff01da046c5f18f352a0a56eca49819907da30e40c381390035061e3e287c70f9247943f1882717d65b344c640ff8ca2191c33180fe82df04c40324059826e00041ae86470d2e053c092814d08f22694000813700b214bc0d981e500ca00040858f350926524c20480ca826f1a5c32386530002064c01e80590366124c09b814f0a5e0684ab4810b02dd04de01e84930d2e191c3298001040a50c4101803d00b2053c29781a12ad2006409b4035855e053c6fb818b207e1d4cab4857f006a010c0c3827482df3cd409bc1ad006a5402098cee5112e02f2066c049026e05bc8c740bb84220bf2046c753033d02260a8808d011202ec0a18037019a029c26987510b3d03be3a88142811b02ec0a8806900da0234bd485cf024a02fe4d3817c8113022404980cc813700f43ad408981760544044809b09b6029a05dc151011202ec0b4866f27e502eea168151011220b482280bb02a20224416907e817702ec0a88089105a0a54851404587e65b32002c169008a001401b8151017e02d404481f90b4201b40539504817f050c3a880bf008a07e40b480052bfa55a2022c143008a1d4c0b4820501de059c053810c808b04c410281ff02d2) (ReplayFast.packedGroup 6 0x1fc013814b003203cc8ca926b032202f200cc14d0039004e85f80f32159001e04a8025171500160008009009a01fc0c4800b000a004c0118007003200a40158a1480330064001402b829e000c014841105460c8c8f64029800657ec5f64007800600140058189009a00240098023002e00945c580c52caa01c400383bf000600040408f1b14020122012c003130e2eaa00bc003082e005cafd402380062f2468880230456008648c80208047308c00b8003029e000403f88c701da10a48f640138312002c17f923100262f24010c0030f76589c50b8d1118461b2c36787e10fd617fc20e88ed11d61dc43b788f726ed004e91881890016004c00d8c43003f000caf987e310460fcc0e096608037000c00ad5f30fc6208c1a58044802748c40c48b8b17da015400140118006383c3f988f30fde47a42ff841504122304035400d80e206bc0154007829e000403882f5020602f4969806901320054009804700f500160268003003600a400380050006006c038805902be020479140058002000c00d82f50416063c0b4800d01920014287875100b5001e0a780010006006c00f804d039604940818007002220e404c8069017d001e0a78003009a040c00d80710102072c17a820b13ea019478d80071475007e0a781030006016400d802500e1007600e91a08027145c0094005800a5aca006c00d02d1004600880408037007c02b400b807a002c3a3809b03ea1d5c0f6802d0d6a1a6c0d480ca801700840a780010036002c028803d038e007c0738fbf28ee008c705802f0161008601e971d029e000400d800b00a200f40e3815d0c92008405081bb01f50086000805f000206ec0ae401b829e0004028841f007a071c00f88d103b20504224815d009e04bc20280f10062018400d8a2700b9002e00f802100a227d40a7801f0c9a00f40e380df001649fa015c02b04050096000801b03ba070c0af80aa80430004b4f822e803b497ca12875c802f030c0014013841a00949c34005829a144c0d4400380360006010814f02a6005c000801311610006010800100060484004807d00a60a6c0364001829e008400b8649048e001400180b50122269402685d50ba6075c01b81db02a600042438075027a0bc417081d3259600740d384270656012c564401d802e000c4d2864905de001402685d50ba60004243943500ed000e0a78021002e1924123864b000a01342ea85d303ae050c0a98001090e01d43a98003135618c436184d302b6013c17782f101b65e646f24017800a00840a1807500e20004039801702b211ac08780b30ea2018c1d9401780e60084000801d0dc6000c00b86f30012010c019870120dd00ce0028021029e054c0eb80090066000408f80b9014e01342ea85d303b606c403a8071090e5d1403c9775006a00e40e780e8806b078c0f7803500de16bc1e08d3f0e06341201ccff9015e3ff2019c0750042069c01c803280f300140d8943501520742021c01d00060014010814f02a6075c0008017023e1bcc02685d50ba601d40388487027e430483a9003050a069c27c80e8803b01cc0e9813d0039005e010800501c2010c0488073009a17540a781d703b606c403a80710002121cba286e300064b0497b80a709ba5c942478157017201dc1349445002e37c407584110116308c04687e11b862f2203bc001251101ce01081db000a053c0a98013249601cc266817303ca043c96040738042053c002800102b2043c0098153249619dc026848700e6166200ec021003901ce3ea88dd0c61010e3ea92950085018e010800102b2018c0ad40178002102400b406d80420004837906b0a023e52029d0af212a14047cf4051803e01c2020c0150082038a012c077004900d66858d3900a62f92016c403083e0d9c3a383c9038a035c5ca402b8056024c0fb8035005a4f8c3a8816102fd00b6028872903ee01b43a3802c80db00d40a481ff02da07dcb2a801b001201b410b87e10fc623b44118079069601ca03cc01f18463acc688407387e60114b308c4280db007c5e48bed00cf2e2c02ac98104b50146015809303fe07dc0b0802d02ba1d64a1880c700a20a243ea86a7282a4d3a028c055005707dc015806d14e500ae01a802b0ea207dc2d2817e805707dc0be825f08f6491c23e819b13aa1a040ae802b271a041c1c1800e806b050c0e1803500a2053c0c5886d02fa0ed43ad4051828602b401a938b02ba195c063403581120754241886a803f064c0e1805102f600d4039938b003e04dc9fa4051806a01cc028817d076a026a028c14f006a0654436403582f601cc000802d006a019c02681c30ba617540a680b5040a080c0b2805103561ce43d74067806a00f404d875d040a080c2bb933f00cd00d603c803d02f607d40f680350d6901e603c84cf032501e634d80732f06080a039c07303da00f40fa942300e600f40ea85cf03da020c9f2407383da01cc03c803d0eba284c044848302f901e6044848302a205342a7818f26e227540fc851880e7080c102807303da026c935812a80e7080c0e4807302a205342a780bb08d901ce2e9813b02cd016e04e8f25216e05148514055829a0132029c8ff1ef901260da80051ea500c602d8f8a803f19d4042803d0ead00661a18cbc80070124997802100aa01e400c809503ae05c40dc80fb000642e403980588033))) (q (ReplayFast.packedGroup 3 0x24af995fb0fc24794476801f02ba17ec3b886e302ee03b4aad81c0800f000c00080950012005c003814d00fe004c00d800d2be6007c3f0815d02be00643ce8c07007601c2006c00917c22e2c1fa80d1001a004200fc003029e00242e795f30fc23b6c00f401b801202545f6801b1885001e0018009012a0bfc397800717d9005e0018bc91a220084611400f8012053404a92312caa01c400e800f17920364bbe817518ce0e4408b400f800648c400e965500e2002404a8017018a2fb45d596252a160e2c3868b9f007e003a00bc00300121cbc00b8cbc803b000c004814d012a3414658872f17c10066000814d0b9e) (q (ReplayFast.packedGroup 1 0x14000800303b605240519567038642fc0ae814b0039000e0018009012a003c00b8007001a2fb400a8c42801b000c0e18009012a019c0008003082e) (ReplayFast.packedGroup 0 0x16)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40160 : (runProg 6 (evenMask 217) (s40160,get4 s40160 0) p40160).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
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
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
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
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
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
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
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
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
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
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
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
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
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
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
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
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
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
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2504 := (m.upC 48 0 [32, 16] (by decide))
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
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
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
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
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
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3993 := (m.poolC true [7, 22] [16] 0 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4085 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4105 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4153 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4173 := (m.poolC true [13, 55] [16] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4341 := (m.poolC true [21, 41] [16] 0 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4353 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4385 := (m.poolC true [22, 37] [16] 0 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4397 := (m.poolC true [22, 42] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4429 := (m.poolC true [25, 35] [16] 0 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4453 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4605 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4677 := (m.poolC true [42, 55] [16] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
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
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6173 := (m.poolC false [9, 15] [12] 0 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6293 := (m.poolC false [15, 17] [12] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6301 := (m.poolC false [15, 23] [12] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [12] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6329 := (m.poolC false [15, 53] [12] 0 0 (by decide))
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
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 27] [12] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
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
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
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
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  intro h16 h20 h46 h56 h62 h64 h80 h84 h91 h92 h102 h103 h108 h120 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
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
  have u60 := (R u124 Z3052 124)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have good : Claims4 f s40160 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),Z3524,(R (R Z7196 u16 16) u80 80),(R u1 Z7 1)⟩,⟨(R (R Z615 u92 92) u108 108),(R (R Z4456 u56 56) u120 120),(R (R Z615 u92 92) u108 108),(R (R Z615 u92 92) u108 108)⟩,⟨(R u62 (R u29 Z1510 29) 62),Z5228,(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨(R u109 Z2409 109),(R (R Z6294 u16 16) u80 80),(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨Z159,Z3741,(R (R (R Z7436 u16 16) u80 80) u92 92),Z159⟩,⟨(R u20 Z994 20),(R (R Z4719 u56 56) u120 120),(R u20 Z994 20),(R u20 Z994 20)⟩,⟨(R Z1763 u102 102),(R (R Z5495 u56 56) u120 120),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u113 Z2556 113),Z6454,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z329,Z3993,(R Z7532 u108 108),Z329⟩,⟨Z1149,(R (R Z4864 u56 56) u120 120),Z1149,Z1149⟩,⟨Z1937,Z5732,Z1937,Z1937⟩,⟨(R u49 Z2908 49),Z6748,(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨Z483,(R (R Z4173 u56 56) u120 120),(R (R Z7711 u64 64) u92 92),Z483⟩,⟨Z1321,Z5060,Z1321,Z1321⟩,⟨Z2187,Z6020,Z2187,Z2187⟩,⟨Z3263,(R Z6864 u108 108),Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3614,(R (R Z7301 u16 16) u80 80),(R u65 Z27 65)⟩,⟨(R Z718 u80 80),Z4551,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u93 Z1581 93),Z5263,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R (R (R Z2461 u16 16) u46 46) u64 64),(R (R (R Z6321 u16 16) u80 80) u108 108),(R (R (R Z2461 u16 16) u46 46) u64 64),(R (R (R Z2461 u16 16) u46 46) u64 64)⟩⟩,⟨⟨(R Z193 u84 84),Z3794,(R (R (R Z7454 u16 16) u80 80) u108 108),(R Z193 u84 84)⟩,⟨(R u20 Z1010 20),Z4755,(R u20 Z1010 20),(R u20 Z1010 20)⟩,⟨Z1821,Z5544,Z1821,Z1821⟩,⟨(R u113 Z2613 113),(R (R Z6506 u92 92) u108 108),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z353,(R (R Z4035 u56 56) u120 120),(R Z7582 u92 92),Z353⟩,⟨Z1184,Z4911,Z1184,Z1184⟩,⟨(R u103 Z2021 103),Z5773,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u124 Z2986 124),(R (R Z6785 u16 16) u80 80),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨Z505,Z4227,(R (R Z7753 u64 64) u108 108),Z505⟩,⟨Z1358,Z5101,Z1358,Z1358⟩,⟨(R Z2237 u108 108),Z6064,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3328,(R (R Z6941 u16 16) u80 80),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3649,(R (R Z7399 u16 16) u80 80),(R u65 Z62 65)⟩,⟨(R u49 (R u1 Z840 1) 49),(R Z4599 u102 102),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1641,(R (R Z5303 u56 56) u120 120),Z1641,Z1641⟩,⟨(R u49 Z2502 49),Z6352,(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨Z258,Z3842,(R (R Z7474 u16 16) u80 80),Z258⟩,⟨Z1105,Z4783,Z1105,Z1105⟩,⟨Z1837,(R Z5599 u102 102),Z1837,Z1837⟩,⟨(R u113 Z2713 113),(R Z6544 u108 108),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z383,(R Z4085 u102 102),(R (R Z7617 u64 64) u108 108),Z383⟩,⟨(R u20 Z1207 20),(R (R Z4962 u56 56) u120 120),(R u20 Z1207 20),(R u20 Z1207 20)⟩,⟨(R u103 Z2065 103),(R (R Z5853 u56 56) u120 120),(R u103 Z2065 103),(R u103 Z2065 103)⟩,⟨(R u124 (R u91 Z3032 91) 124),Z6808,(R u124 (R u91 Z3032 91) 124),(R u124 (R u91 Z3032 91) 124)⟩⟩,⟨⟨Z543,(R Z4336 u102 102),(R Z7811 u64 64),Z543⟩,⟨(R u29 Z1468 29),(R Z5139 u102 102),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R Z2266 u60 60),(R (R Z6112 u16 16) u80 80),(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨Z3388,Z7011,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3707,(R (R Z7418 u16 16) u80 80),(R u1 Z102 1)⟩,⟨Z929,Z4670,Z929,Z929⟩,⟨Z1712,Z5457,Z1712,Z1712⟩,⟨(R u113 Z2519 113),Z6402,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z294,Z3874,(R Z7500 u64 64),Z294⟩,⟨Z1131,(R (R Z4822 u56 56) u120 120),Z1131,Z1131⟩,⟨(R Z1868 u108 108),Z5633,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R (R (R Z2786 u102 102) u120 120) u126 126),(R Z6604 u108 108),(R (R (R Z2786 u102 102) u120 120) u126 126),(R (R (R Z2786 u102 102) u120 120) u126 126)⟩⟩,⟨⟨(R u1 Z420 1),Z4124,(R Z7660 u108 108),(R u1 Z420 1)⟩,⟨(R u29 Z1260 29),(R (R Z5008 u56 56) u120 120),(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z2145,Z5982,Z2145,Z2145⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6839,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z568,Z4420,Z568,Z568⟩,⟨(R u93 Z1494 93),(R (R Z5174 u56 56) u120 120),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2323 109),(R Z6190 u92 92),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3451,(R (R Z7121 u92 92) u108 108),Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3540,(R (R (R Z7201 u16 16) u64 64) u80 80),(R u1 Z14 1)⟩,⟨(R u45 (R u29 Z634 29) 45),Z4526,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1531 93),Z5234,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 (R u103 Z2419 103) 109),(R (R Z6301 u16 16) u80 80),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩⟩,⟨⟨Z172,Z3760,(R (R (R Z7441 u16 16) u80 80) u92 92),Z172⟩,⟨(R u20 Z998 20),Z4736,(R u20 Z998 20),(R u20 Z998 20)⟩,⟨(R Z1788 u39 39),(R (R Z5505 u56 56) u120 120),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u49 Z2578 49),(R Z6468 u108 108),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u103 Z333 103),Z3999,(R Z7546 u108 108),(R u103 Z333 103)⟩,⟨Z1158,(R Z4875 u102 102),Z1158,Z1158⟩,⟨(R Z1948 u46 46),Z5738,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u113 Z2933 113),(R (R Z6764 u16 16) u80 80),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z491,Z4186,(R (R Z7726 u64 64) u92 92),Z491⟩,⟨Z1328,Z5068,Z1328,Z1328⟩,⟨Z2193,(R Z6028 u64 64),Z2193,Z2193⟩,⟨(R u124 Z3309 124),(R (R Z6886 u16 16) u80 80),(R u124 Z3309 124),(R u124 Z3309 124)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3618,(R (R (R Z7306 u16 16) u64 64) u80 80),(R u65 Z31 65)⟩,⟨Z722,Z4564,Z722,Z722⟩,⟨(R u93 (R u91 Z1591 91) 93),Z5271,(R u93 (R u91 Z1591 91) 93),(R u93 (R u91 Z1591 91) 93)⟩,⟨(R (R Z2483 u80 80) u108 108),(R (R Z6328 u16 16) u80 80),(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩⟩,⟨⟨(R u1 Z201 1),Z3813,(R (R Z7459 u16 16) u80 80),(R u1 Z201 1)⟩,⟨(R u29 Z1051 29),Z4761,(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z1825,(R Z5553 u102 102),Z1825,Z1825⟩,⟨(R u113 Z2617 113),(R Z6516 u92 92),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z359,Z4048,(R Z7590 u108 108),Z359⟩,⟨Z1193,Z4920,Z1193,Z1193⟩,⟨(R u103 Z2026 103),(R (R Z5785 u56 56) u120 120),(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨Z2999,(R (R Z6791 u16 16) u80 80),Z2999,Z2999⟩⟩,⟨⟨Z509,(R (R Z4238 u56 56) u120 120),Z7770,Z509⟩,⟨(R u91 Z1403 91),Z5110,(R u91 Z1403 91),(R u91 Z1403 91)⟩,⟨Z2241,(R Z6074 u108 108),Z2241,Z2241⟩,⟨Z3337,Z6950,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3661,(R (R (R Z7404 u16 16) u80 80) u108 108),(R u65 Z66 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R (R (R Z4607 u56 56) u102 102) u120 120),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R (R Z1655 u80 80) u92 92),Z5426,(R (R Z1655 u80 80) u92 92),(R (R Z1655 u80 80) u92 92)⟩,⟨(R u113 Z2507 113),(R Z6360 u92 92),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z264,Z3848,(R (R Z7481 u16 16) u80 80),Z264⟩,⟨Z1114,Z4803,Z1114,Z1114⟩,⟨Z1845,(R (R Z5604 u56 56) u120 120),Z1845,Z1845⟩,⟨Z2734,Z6554,Z2734,Z2734⟩⟩,⟨⟨Z391,Z4095,(R (R Z7636 u92 92) u108 108),Z391⟩,⟨Z1215,Z4973,Z1215,Z1215⟩,⟨(R u45 Z2084 45),Z5954,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u91 Z3038 91),Z6813,(R u91 Z3038 91),(R u91 Z3038 91)⟩⟩,⟨⟨Z547,(R (R Z4353 u56 56) u120 120),(R Z7836 u64 64),Z547⟩,⟨(R u29 Z1477 29),(R (R Z5144 u56 56) u120 120),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2303 45),Z6136,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3395,(R Z7030 u64 64),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3716,(R (R (R Z7423 u16 16) u80 80) u92 92),(R u65 Z116 65)⟩,⟨(R Z933 u84 84),(R (R Z4677 u56 56) u120 120),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1733,Z5463,Z1733,Z1733⟩,⟨(R u49 Z2525 49),Z6410,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R Z298 u102 102),Z3878,(R Z7512 u92 92),(R Z298 u102 102)⟩,⟨Z1135,Z4831,Z1135,Z1135⟩,⟨(R u45 Z1879 45),(R (R Z5643 u56 56) u120 120),(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R (R Z2810 u39 39) u56 56),(R Z6636 u108 108),(R (R Z2810 u39 39) u56 56),(R (R Z2810 u39 39) u56 56)⟩⟩,⟨⟨(R u65 Z447 65),Z4140,(R Z7668 u108 108),(R u65 Z447 65)⟩,⟨(R u93 Z1286 93),Z5020,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2156,Z5990,Z2156,Z2156⟩,⟨(R u62 (R (R Z3183 u46 46) u61 61) 62),Z6843,(R u62 (R (R Z3183 u46 46) u61 61) 62),(R u62 (R (R Z3183 u46 46) u61 61) 62)⟩⟩,⟨⟨Z575,Z4431,Z575,Z575⟩,⟨(R u93 Z1498 93),(R (R Z5183 u56 56) u120 120),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2328 109),Z6212,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3456,(R Z7145 u108 108),Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3566,(R Z7265 u108 108),(R u65 Z19 65)⟩,⟨(R u109 (R u93 Z664 93) 109),Z4532,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1553,Z5240,Z1553,Z1553⟩,⟨(R u109 (R u103 Z2423 103) 109),(R (R (R Z6308 u16 16) u80 80) u92 92),(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩⟩,⟨⟨Z180,Z3764,(R (R Z7445 u16 16) u80 80),Z180⟩,⟨(R u20 Z1002 20),(R Z4742 u102 102),(R u20 Z1002 20),(R u20 Z1002 20)⟩,⟨(R u103 Z1798 103),(R (R Z5517 u56 56) u120 120),(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u49 Z2589 49),Z6476,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z340,(R Z4015 u102 102),Z7558,Z340⟩,⟨Z1170,(R (R Z4890 u56 56) u120 120),Z1170,Z1170⟩,⟨(R u103 Z2006 103),(R (R Z5749 u56 56) u120 120),(R u103 Z2006 103),(R u103 Z2006 103)⟩,⟨(R u62 Z2953 62),Z6774,(R u62 Z2953 62),(R u62 Z2953 62)⟩⟩,⟨⟨Z497,Z4195,Z7736,Z497⟩,⟨Z1342,Z5089,Z1342,Z1342⟩,⟨Z2205,Z6046,Z2205,Z2205⟩,⟨Z3319,(R (R Z6932 u16 16) u80 80),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3633,(R (R Z7352 u64 64) u92 92),(R u1 Z36 1)⟩,⟨(R Z747 u16 16),(R (R Z4575 u56 56) u120 120),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u93 Z1595 93),(R (R (R Z5281 u56 56) u102 102) u120 120),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R (R Z2487 u80 80) u108 108),(R (R Z6334 u16 16) u80 80),(R (R Z2487 u80 80) u108 108),(R (R Z2487 u80 80) u108 108)⟩⟩,⟨⟨(R u65 Z227 65),Z3818,(R (R Z7463 u16 16) u80 80),(R u65 Z227 65)⟩,⟨(R u93 Z1076 93),Z4770,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1829,(R (R Z5568 u56 56) u120 120),Z1829,Z1829⟩,⟨(R u124 Z2662 124),(R Z6528 u92 92),(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨Z366,Z4062,(R Z7598 u108 108),Z366⟩,⟨Z1198,Z4926,Z1198,Z1198⟩,⟨Z2030,(R (R (R Z5803 u56 56) u102 102) u120 120),Z2030,Z2030⟩,⟨(R (R Z3022 u27 27) u60 60),Z6796,(R (R Z3022 u27 27) u60 60),(R (R Z3022 u27 27) u60 60)⟩⟩,⟨⟨Z519,Z4251,(R Z7777 u108 108),Z519⟩,⟨(R (R u91 Z1409 91) u92 92),Z5117,(R (R u91 Z1409 91) u92 92),(R (R u91 Z1409 91) u92 92)⟩,⟨Z2247,Z6082,Z2247,Z2247⟩,⟨Z3355,Z6973,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3674,(R (R Z7409 u16 16) u80 80),(R u65 Z70 65)⟩,⟨Z883,Z4651,Z883,Z883⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5433,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2511 113),Z6368,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z270,Z3854,(R (R (R Z7487 u16 16) u64 64) u80 80),Z270⟩,⟨Z1119,(R (R Z4809 u56 56) u120 120),Z1119,Z1119⟩,⟨Z1851,Z5611,Z1851,Z1851⟩,⟨(R u62 Z2752 62),Z6572,(R u62 Z2752 62),(R u62 Z2752 62)⟩⟩,⟨⟨(R Z400 u80 80),Z4104,Z7643,(R Z400 u80 80)⟩,⟨Z1235,Z4981,Z1235,Z1235⟩,⟨(R u109 Z2115 109),Z5966,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u124 Z3083 124),Z6823,(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨(R u91 Z554 91),(R Z4385 u102 102),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u93 Z1486 93),Z5151,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2315 109),Z6154,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3413,(R (R Z7080 u16 16) u80 80),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3726,(R (R (R Z7427 u16 16) u80 80) u108 108),(R u65 Z126 65)⟩,⟨(R u91 Z979 91),Z4691,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1737,(R (R Z5469 u56 56) u120 120),Z1737,Z1737⟩,⟨(R u49 Z2532 49),Z6426,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z305,Z3882,(R Z7519 u92 92),Z305⟩,⟨Z1141,Z4849,Z1141,Z1141⟩,⟨(R u109 (R u103 Z1912 103) 109),Z5712,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u103 Z2830 103),Z6664,(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨Z466,Z4152,(R (R Z7690 u92 92) u108 108),Z466⟩,⟨(R u93 Z1299 93),(R (R Z5038 u56 56) u120 120),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R Z2161 u46 46),Z5998,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R (R Z3235 u61 61) u64 64),Z6850,(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨Z585,Z4443,Z585,Z585⟩,⟨(R u29 Z1502 29),Z5209,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R (R Z2381 u102 102) u126 126),Z6224,(R (R Z2381 u102 102) u126 126),(R (R Z2381 u102 102) u126 126)⟩,⟨Z3464,(R Z7181 u108 108),Z3464,Z3464⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3594,(R (R Z7297 u16 16) u80 80),(R u65 Z23 65)⟩,⟨(R (R Z694 u16 16) u46 46),(R (R Z4538 u56 56) u120 120),(R (R Z694 u16 16) u46 46),(R (R Z694 u16 16) u46 46)⟩,⟨(R u29 Z1567 29),Z5246,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R (R Z2456 u46 46) u64 64),(R (R Z6313 u16 16) u80 80),(R (R Z2456 u46 46) u64 64),(R (R Z2456 u46 46) u64 64)⟩⟩,⟨⟨Z189,Z3771,(R (R Z7450 u16 16) u80 80),Z189⟩,⟨(R u20 Z1006 20),Z4750,(R u20 Z1006 20),(R u20 Z1006 20)⟩,⟨Z1815,Z5537,Z1815,Z1815⟩,⟨(R u113 Z2603 113),(R Z6494 u92 92),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u103 Z344 103),Z4031,(R Z7571 u108 108),(R u103 Z344 103)⟩,⟨Z1179,Z4904,Z1179,Z1179⟩,⟨(R u103 Z2013 103),(R (R (R Z5757 u56 56) u102 102) u120 120),(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R Z2970 u60 60),(R (R Z6781 u16 16) u80 80),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z501,Z4212,Z7743,Z501⟩,⟨(R Z1354 u92 92),Z5095,(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨Z2229,Z6056,Z2229,Z2229⟩,⟨Z3324,(R (R Z6936 u16 16) u80 80),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3642,(R Z7378 u108 108),(R u1 Z41 1)⟩,⟨(R Z772 u80 80),(R Z4593 u102 102),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R (R Z1629 u16 16) u64 64),(R (R Z5294 u56 56) u120 120),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u49 Z2494 49),(R (R Z6344 u16 16) u80 80),(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨Z247,Z3823,(R (R (R Z7469 u16 16) u80 80) u108 108),Z247⟩,⟨Z1091,(R Z4775 u102 102),Z1091,Z1091⟩,⟨Z1833,(R (R Z5577 u56 56) u120 120),Z1833,Z1833⟩,⟨(R u49 Z2687 49),Z6536,(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨(R Z378 u16 16),Z4079,Z7606,(R Z378 u16 16)⟩,⟨(R u20 Z1202 20),Z4936,(R u20 Z1202 20),(R u20 Z1202 20)⟩,⟨Z2048,(R (R Z5839 u56 56) u120 120),Z2048,Z2048⟩,⟨(R u124 Z3028 124),Z6803,(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨(R Z536 u27 27),Z4332,(R Z7798 u108 108),(R Z536 u27 27)⟩,⟨(R u20 Z1424 20),Z5122,(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨Z2255,(R Z6098 u64 64),Z2255,Z2255⟩,⟨Z3378,(R (R Z6991 u64 64) u92 92),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3689,(R (R Z7413 u16 16) u80 80),(R u1 Z92 1)⟩,⟨Z908,(R (R Z4657 u56 56) u120 120),Z908,Z908⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5438,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2515 113),Z6384,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z284,Z3861,(R Z7494 u108 108),Z284⟩,⟨Z1124,Z4816,Z1124,Z1124⟩,⟨Z1860,(R Z5620 u102 102),Z1860,Z1860⟩,⟨(R (R Z2782 u120 120) u126 126),Z6584,(R (R Z2782 u120 120) u126 126),(R (R Z2782 u120 120) u126 126)⟩⟩,⟨⟨(R Z404 u80 80),Z4118,Z7652,(R Z404 u80 80)⟩,⟨(R Z1251 u120 120),(R Z5003 u102 102),(R Z1251 u120 120),(R Z1251 u120 120)⟩,⟨(R u109 Z2128 109),Z5974,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u124 (R (R Z3102 u92 92) u108 108) 124),(R Z6833 u92 92),(R u124 (R (R Z3102 u92 92) u108 108) 124),(R u124 (R (R Z3102 u92 92) u108 108) 124)⟩⟩,⟨⟨(R u91 Z558 91),Z4403,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u93 Z1490 93),(R Z5160 u102 102),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2319 109),(R (R Z6176 u16 16) u80 80),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3424,(R Z7100 u108 108),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3735,(R (R Z7432 u16 16) u80 80),(R u65 Z130 65)⟩,⟨(R u20 Z990 20),(R (R Z4695 u56 56) u120 120),(R u20 Z990 20),(R u20 Z990 20)⟩,⟨(R Z1759 u102 102),(R Z5480 u102 102),(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R u113 Z2552 113),Z6440,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R Z323 u39 39),Z3976,Z7525,(R Z323 u39 39)⟩,⟨Z1145,(R (R Z4855 u56 56) u120 120),Z1145,Z1145⟩,⟨Z1930,(R Z5719 u102 102),Z1930,Z1930⟩,⟨Z2893,Z6694,Z2893,Z2893⟩⟩,⟨⟨Z476,Z4162,(R Z7700 u92 92),Z476⟩,⟨Z1311,(R (R Z5047 u56 56) u120 120),Z1311,Z1311⟩,⟨(R Z2183 u108 108),Z6008,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3258,(R Z6856 u108 108),Z3258,Z3258⟩⟩,⟨⟨Z593,Z4452,Z593,Z593⟩,⟨(R u29 Z1506 29),(R (R Z5218 u56 56) u120 120),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 Z2386 45),Z6256,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3495,(R (R Z7192 u16 16) u80 80),Z3495,Z3495⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3528,(R (R Z7197 u16 16) u80 80),(R u1 Z8 1)⟩,⟨(R (R (R Z616 u80 80) u92 92) u108 108),Z4466,(R (R (R Z616 u80 80) u92 92) u108 108),(R (R (R Z616 u80 80) u92 92) u108 108)⟩,⟨(R u93 Z1527 93),Z5229,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 (R u103 Z2410 103) 109),(R (R Z6296 u16 16) u80 80),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩⟩,⟨⟨(R u20 Z160 20),Z3756,(R (R (R (R Z7437 u16 16) u80 80) u92 92) u108 108),(R u20 Z160 20)⟩,⟨(R u20 Z995 20),(R (R Z4720 u56 56) u120 120),(R u20 Z995 20),(R u20 Z995 20)⟩,⟨Z1765,Z5498,Z1765,Z1765⟩,⟨(R u113 Z2557 113),Z6456,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u103 Z330 103),Z3995,Z7534,(R u103 Z330 103)⟩,⟨Z1151,Z4867,Z1151,Z1151⟩,⟨Z1940,Z5733,Z1940,Z1940⟩,⟨(R u113 Z2921 113),(R (R Z6749 u16 16) u80 80),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z486,(R (R Z4174 u56 56) u120 120),(R (R Z7713 u92 92) u108 108),Z486⟩,⟨Z1322,Z5062,Z1322,Z1322⟩,⟨(R Z2188 u108 108),Z6022,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u124 Z3296 124),(R (R Z6868 u64 64) u108 108),(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3615,(R (R Z7302 u16 16) u80 80),(R u65 Z28 65)⟩,⟨(R Z719 u80 80),Z4552,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u93 Z1582 93),(R (R Z5264 u56 56) u120 120),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨Z2469,(R (R (R Z6322 u16 16) u80 80) u108 108),Z2469,Z2469⟩⟩,⟨⟨Z194,Z3799,(R (R Z7455 u16 16) u80 80),Z194⟩,⟨(R u20 Z1011 20),Z4757,(R u20 Z1011 20),(R u20 Z1011 20)⟩,⟨Z1822,Z5545,Z1822,Z1822⟩,⟨(R u113 Z2614 113),(R (R Z6508 u92 92) u108 108),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z354,(R (R Z4036 u56 56) u120 120),(R Z7583 u92 92),Z354⟩,⟨Z1186,(R Z4912 u102 102),Z1186,Z1186⟩,⟨(R u103 Z2022 103),Z5774,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u124 Z2987 124),(R (R (R Z6786 u16 16) u80 80) u108 108),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨Z506,Z4230,(R Z7762 u64 64),Z506⟩,⟨(R Z1359 u92 92),Z5104,(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R Z2238 u108 108),Z6066,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3331,(R (R Z6943 u16 16) u80 80),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3651,(R (R (R Z7400 u16 16) u80 80) u92 92),(R u65 Z63 65)⟩,⟨(R u49 (R u1 Z846 1) 49),(R Z4600 u102 102),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1647,(R (R Z5309 u56 56) u120 120),Z1647,Z1647⟩,⟨(R u49 Z2504 49),Z6354,(R u49 Z2504 49),(R u49 Z2504 49)⟩⟩,⟨⟨Z261,Z3843,(R (R Z7476 u16 16) u80 80),Z261⟩,⟨Z1107,Z4799,Z1107,Z1107⟩,⟨Z1838,Z5601,Z1838,Z1838⟩,⟨(R u113 Z2714 113),Z6546,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z385,(R Z4087 u102 102),(R Z7622 u64 64),Z385⟩,⟨Z1209,Z4965,Z1209,Z1209⟩,⟨Z2074,Z5856,Z2074,Z2074⟩,⟨(R u124 Z3033 124),Z6810,(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨(R u91 Z544 91),Z4341,(R Z7816 u64 64),(R u91 Z544 91)⟩,⟨(R u29 Z1470 29),Z5141,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R Z2267 u60 60),(R Z6126 u92 92),(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨Z3390,(R Z7017 u108 108),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3708,(R (R Z7420 u16 16) u80 80),(R u1 Z103 1)⟩,⟨(R Z930 u84 84),Z4671,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1723,Z5458,Z1723,Z1723⟩,⟨(R u113 Z2521 113),Z6404,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R Z295 u102 102),Z3875,(R Z7501 u92 92),(R Z295 u102 102)⟩,⟨Z1132,Z4825,Z1132,Z1132⟩,⟨(R Z1869 u108 108),(R (R Z5634 u56 56) u120 120),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨Z2787,Z6606,Z2787,Z2787⟩⟩,⟨⟨(R u1 Z421 1),Z4130,Z7661,(R u1 Z421 1)⟩,⟨(R u29 Z1261 29),Z5011,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z2150,Z5984,Z2150,Z2150⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6840,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z569,Z4426,Z569,Z569⟩,⟨(R u93 Z1495 93),Z5178,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2324 109),(R Z6192 u92 92),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3452,(R (R Z7127 u64 64) u92 92),Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3555,Z7210,(R u1 Z15 1)⟩,⟨(R u109 (R u93 Z654 93) 109),Z4527,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1532 93),Z5236,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2420 109),(R (R Z6302 u16 16) u80 80),(R u109 Z2420 109),(R u109 Z2420 109)⟩⟩,⟨⟨Z174,Z3761,(R (R (R Z7442 u16 16) u80 80) u92 92),Z174⟩,⟨(R u20 Z999 20),Z4738,(R u20 Z999 20),(R u20 Z999 20)⟩,⟨Z1789,Z5510,Z1789,Z1789⟩,⟨(R u49 Z2579 49),Z6470,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z334,Z4006,(R Z7547 u108 108),Z334⟩,⟨Z1164,Z4884,Z1164,Z1164⟩,⟨(R Z1949 u46 46),(R (R Z5739 u56 56) u120 120),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨Z2942,(R Z6768 u92 92),Z2942,Z2942⟩⟩,⟨⟨Z492,Z4187,(R (R Z7731 u64 64) u92 92),Z492⟩,⟨Z1330,(R (R Z5069 u56 56) u120 120),Z1330,Z1330⟩,⟨Z2197,Z6034,Z2197,Z2197⟩,⟨(R (R Z3314 u120 120) u126 126),(R (R Z6902 u16 16) u80 80),(R (R Z3314 u120 120) u126 126),(R (R Z3314 u120 120) u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3619,(R Z7345 u92 92),(R u65 Z32 65)⟩,⟨Z724,Z4568,Z724,Z724⟩,⟨(R u93 (R u91 Z1592 91) 93),(R (R Z5273 u56 56) u120 120),(R u93 (R u91 Z1592 91) 93),(R u93 (R u91 Z1592 91) 93)⟩,⟨(R (R Z2484 u80 80) u108 108),(R (R Z6329 u16 16) u80 80),(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩⟩,⟨⟨(R u1 Z207 1),Z3814,(R (R (R Z7460 u16 16) u64 64) u80 80),(R u1 Z207 1)⟩,⟨(R u29 Z1057 29),(R (R Z4764 u56 56) u120 120),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1826,(R (R (R Z5555 u56 56) u102 102) u120 120),Z1826,Z1826⟩,⟨Z2628,(R Z6518 u92 92),Z2628,Z2628⟩⟩,⟨⟨Z360,Z4050,Z7591,Z360⟩,⟨Z1195,Z4922,Z1195,Z1195⟩,⟨(R u103 Z2027 103),(R Z5796 u102 102),(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨Z3011,(R (R (R Z6792 u16 16) u64 64) u80 80),Z3011,Z3011⟩⟩,⟨⟨Z510,(R (R Z4239 u56 56) u120 120),Z7771,Z510⟩,⟨(R u91 Z1406 91),(R (R Z5111 u56 56) u120 120),(R u91 Z1406 91),(R u91 Z1406 91)⟩,⟨Z2243,(R Z6076 u108 108),Z2243,Z2243⟩,⟨Z3339,(R Z6952 u108 108),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3665,(R (R Z7405 u16 16) u80 80),(R u65 Z67 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R (R (R Z4608 u56 56) u102 102) u120 120),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1656 u80 80),(R (R Z5427 u56 56) u120 120),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u113 Z2508 113),Z6362,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z265,Z3850,(R (R (R Z7482 u16 16) u64 64) u80 80),Z265⟩,⟨Z1116,(R Z4804 u102 102),Z1116,Z1116⟩,⟨Z1847,Z5607,Z1847,Z1847⟩,⟨(R u62 Z2742 62),Z6556,(R u62 Z2742 62),(R u62 Z2742 62)⟩⟩,⟨⟨Z392,Z4099,(R Z7637 u92 92),Z392⟩,⟨(R u20 Z1218 20),(R (R Z4975 u56 56) u120 120),(R u20 Z1218 20),(R u20 Z1218 20)⟩,⟨(R u45 Z2096 45),Z5956,(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨(R u91 Z3044 91),Z6815,(R u91 Z3044 91),(R u91 Z3044 91)⟩⟩,⟨⟨(R u91 Z548 91),(R (R Z4354 u56 56) u120 120),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R (R u29 Z1483 29) u61 61),Z5147,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R (R (R u45 Z2312 45) u46 46) u61 61),Z6146,(R (R (R u45 Z2312 45) u46 46) u61 61),(R (R (R u45 Z2312 45) u46 46) u61 61)⟩,⟨Z3397,(R (R Z7070 u16 16) u80 80),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3718,(R (R Z7424 u16 16) u80 80),(R u65 Z117 65)⟩,⟨Z934,(R (R Z4679 u56 56) u120 120),Z934,Z934⟩,⟨Z1734,(R Z5464 u102 102),Z1734,Z1734⟩,⟨(R u49 Z2527 49),Z6412,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R Z299 u102 102),Z3879,(R (R Z7515 u92 92) u108 108),(R Z299 u102 102)⟩,⟨Z1136,Z4833,Z1136,Z1136⟩,⟨(R u45 Z1880 45),(R (R Z5649 u56 56) u120 120),(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨(R u103 Z2827 103),(R Z6638 u108 108),(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨Z455,Z4146,(R (R Z7672 u64 64) u108 108),Z455⟩,⟨(R u93 Z1287 93),(R (R (R Z5025 u56 56) u102 102) u120 120),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R Z2157 u46 46),Z5992,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨Z3211,(R Z6847 u64 64),Z3211,Z3211⟩⟩,⟨⟨Z579,(R Z4434 u102 102),Z579,Z579⟩,⟨(R u93 Z1499 93),Z5186,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2356 109),Z6216,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3458,(R Z7162 u64 64),Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3570,(R (R Z7277 u64 64) u108 108),(R u65 Z20 65)⟩,⟨Z671,Z4535,Z671,Z671⟩,⟨(R u29 Z1555 29),Z5241,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2424 109),(R (R Z6309 u16 16) u80 80),(R u109 Z2424 109),(R u109 Z2424 109)⟩⟩,⟨⟨Z182,Z3765,(R (R (R Z7446 u16 16) u80 80) u108 108),Z182⟩,⟨(R u20 Z1003 20),Z4744,(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨Z1800,Z5532,Z1800,Z1800⟩,⟨(R u49 Z2590 49),Z6480,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u103 Z341 103),(R Z4016 u102 102),(R Z7560 u64 64),(R u103 Z341 103)⟩,⟨Z1172,(R (R Z4894 u56 56) u120 120),Z1172,Z1172⟩,⟨(R u103 Z2008 103),(R Z5754 u102 102),(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨(R u62 Z2963 62),(R Z6778 u64 64),(R u62 Z2963 62),(R u62 Z2963 62)⟩⟩,⟨⟨Z498,Z4203,(R Z7740 u64 64),Z498⟩,⟨Z1350,Z5091,Z1350,Z1350⟩,⟨Z2209,Z6050,Z2209,Z2209⟩,⟨Z3320,(R (R Z6933 u16 16) u80 80),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3635,(R Z7355 u108 108),(R u1 Z37 1)⟩,⟨(R Z748 u16 16),(R (R Z4576 u56 56) u120 120),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1606,(R Z5284 u102 102),Z1606,Z1606⟩,⟨(R u49 Z2490 49),(R (R Z6336 u16 16) u80 80),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3820,(R (R Z7466 u16 16) u80 80),(R u65 Z232 65)⟩,⟨(R u93 Z1077 93),Z4771,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1830,Z5571,Z1830,Z1830⟩,⟨(R u124 Z2668 124),(R (R Z6530 u64 64) u92 92),(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨Z369,Z4070,Z7602,Z369⟩,⟨Z1199,(R Z4928 u102 102),Z1199,Z1199⟩,⟨Z2041,(R Z5806 u102 102),Z2041,Z2041⟩,⟨(R (R Z3023 u27 27) u60 60),(R Z6799 u108 108),(R (R Z3023 u27 27) u60 60),(R (R Z3023 u27 27) u60 60)⟩⟩,⟨⟨Z525,Z4252,(R (R Z7781 u64 64) u108 108),Z525⟩,⟨(R (R u91 Z1410 91) u92 92),(R Z5118 u102 102),(R (R u91 Z1410 91) u92 92),(R (R u91 Z1410 91) u92 92)⟩,⟨Z2249,Z6084,Z2249,Z2249⟩,⟨Z3359,Z6974,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3675,(R (R (R Z7410 u16 16) u64 64) u80 80),(R u65 Z71 65)⟩,⟨(R u20 Z894 20),Z4652,(R u20 Z894 20),(R u20 Z894 20)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5434 u102 102),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2512 113),(R Z6376 u108 108),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z275,Z3855,(R (R (R Z7488 u16 16) u64 64) u80 80),Z275⟩,⟨Z1120,Z4812,Z1120,Z1120⟩,⟨Z1854,(R (R Z5613 u56 56) u120 120),Z1854,Z1854⟩,⟨(R u62 Z2754 62),(R Z6576 u108 108),(R u62 Z2754 62),(R u62 Z2754 62)⟩⟩,⟨⟨(R Z401 u80 80),(R (R Z4105 u56 56) u120 120),Z7644,(R Z401 u80 80)⟩,⟨Z1241,(R Z4982 u102 102),Z1241,Z1241⟩,⟨(R u109 Z2116 109),Z5968,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u124 Z3089 124),(R Z6829 u92 92),(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨(R u91 Z555 91),(R Z4387 u102 102),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u93 Z1487 93),(R (R Z5153 u56 56) u120 120),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2316 109),Z6156,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3417,(R (R (R Z7081 u16 16) u64 64) u80 80),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3729,(R (R Z7428 u16 16) u80 80),(R u65 Z127 65)⟩,⟨(R u91 Z980 91),Z4692,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1752,(R Z5474 u102 102),Z1752,Z1752⟩,⟨(R u113 Z2549 113),Z6428,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z308,Z3885,(R (R Z7521 u64 64) u92 92),Z308⟩,⟨Z1142,(R Z4850 u102 102),Z1142,Z1142⟩,⟨(R u109 Z1917 109),(R (R Z5713 u56 56) u120 120),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u103 Z2832 103),Z6668,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨Z471,(R Z4153 u102 102),(R Z7692 u92 92),Z471⟩,⟨Z1307,Z5041,Z1307,Z1307⟩,⟨Z2170,(R Z6002 u108 108),Z2170,Z2170⟩,⟨(R Z3237 u61 61),Z6851,(R Z3237 u61 61),(R Z3237 u61 61)⟩⟩,⟨⟨(R Z587 u16 16),Z4447,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u29 Z1503 29),Z5211,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨Z2382,(R (R Z6234 u16 16) u80 80),Z2382,Z2382⟩,⟨Z3465,(R (R Z7188 u16 16) u80 80),Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3595,(R (R Z7298 u16 16) u80 80),(R u65 Z24 65)⟩,⟨(R (R Z695 u16 16) u46 46),(R (R Z4539 u56 56) u120 120),(R (R Z695 u16 16) u46 46),(R (R Z695 u16 16) u46 46)⟩,⟨(R u29 Z1568 29),Z5258,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R (R Z2457 u16 16) u46 46),(R (R Z6314 u16 16) u80 80),(R (R Z2457 u16 16) u46 46),(R (R Z2457 u16 16) u46 46)⟩⟩,⟨⟨(R Z190 u84 84),Z3773,(R (R Z7451 u16 16) u80 80),(R Z190 u84 84)⟩,⟨(R u20 Z1007 20),Z4751,(R u20 Z1007 20),(R u20 Z1007 20)⟩,⟨Z1818,(R (R Z5538 u56 56) u120 120),Z1818,Z1818⟩,⟨(R u113 Z2604 113),(R Z6496 u92 92),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u103 Z345 103),Z4032,Z7572,(R u103 Z345 103)⟩,⟨Z1180,Z4906,Z1180,Z1180⟩,⟨(R u103 Z2015 103),(R Z5760 u102 102),(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨(R u124 Z2975 124),(R (R (R Z6782 u16 16) u80 80) u92 92),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨Z502,Z4215,(R Z7747 u64 64),Z502⟩,⟨(R Z1355 u92 92),Z5096,(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨Z2230,(R Z6058 u92 92),Z2230,Z2230⟩,⟨Z3325,(R (R Z6938 u16 16) u80 80),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3644,(R (R Z7382 u64 64) u108 108),(R u1 Z42 1)⟩,⟨(R Z773 u80 80),(R Z4594 u102 102),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R (R Z1630 u16 16) u64 64),Z5297,(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R u49 Z2496 49),(R (R (R Z6346 u16 16) u64 64) u80 80),(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z249,Z3824,(R (R (R Z7471 u16 16) u80 80) u108 108),Z249⟩,⟨Z1095,Z4777,Z1095,Z1095⟩,⟨Z1834,Z5580,Z1834,Z1834⟩,⟨(R u49 Z2688 49),Z6538,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R Z379 u16 16),Z4080,Z7607,(R Z379 u16 16)⟩,⟨Z1203,Z4953,Z1203,Z1203⟩,⟨(R (R Z2053 u39 39) u56 56),Z5842,(R (R Z2053 u39 39) u56 56),(R (R Z2053 u39 39) u56 56)⟩,⟨(R u124 (R u91 Z3029 91) 124),(R Z6805 u64 64),(R u124 (R u91 Z3029 91) 124),(R u124 (R u91 Z3029 91) 124)⟩⟩,⟨⟨Z539,(R Z4333 u102 102),(R (R Z7802 u64 64) u108 108),Z539⟩,⟨Z1425,(R (R Z5123 u56 56) u120 120),Z1425,Z1425⟩,⟨Z2257,(R Z6100 u64 64),Z2257,Z2257⟩,⟨Z3382,(R Z6994 u108 108),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3690,(R (R Z7415 u16 16) u80 80),(R u1 Z99 1)⟩,⟨Z926,(R (R Z4658 u56 56) u120 120),Z926,Z926⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5439 u56 56) u120 120),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2516 113),Z6386,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z285,Z3866,Z7495,Z285⟩,⟨Z1125,(R Z4817 u102 102),Z1125,Z1125⟩,⟨Z1863,(R (R (R Z5621 u56 56) u102 102) u120 120),Z1863,Z1863⟩,⟨(R (R Z2783 u102 102) u120 120),Z6586,(R (R Z2783 u102 102) u120 120),(R (R Z2783 u102 102) u120 120)⟩⟩,⟨⟨(R Z405 u80 80),Z4119,(R Z7653 u108 108),(R Z405 u80 80)⟩,⟨(R (R Z1252 u84 84) u120 120),Z5005,(R (R Z1252 u84 84) u120 120),(R (R Z1252 u84 84) u120 120)⟩,⟨Z2133,Z5976,Z2133,Z2133⟩,⟨(R u124 (R (R Z3103 u92 92) u108 108) 124),(R Z6834 u92 92),(R u124 (R (R Z3103 u92 92) u108 108) 124),(R u124 (R (R Z3103 u92 92) u108 108) 124)⟩⟩,⟨⟨Z560,(R (R Z4406 u56 56) u120 120),Z560,Z560⟩,⟨(R u93 Z1491 93),(R (R (R Z5161 u56 56) u102 102) u120 120),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2320 109),Z6180,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3427,(R Z7106 u64 64),Z3427,Z3427⟩⟩⟩,⟨⟨⟨Z139,Z3737,(R (R (R Z7433 u16 16) u64 64) u80 80),Z139⟩,⟨(R u20 Z991 20),(R (R Z4696 u56 56) u120 120),(R u20 Z991 20),(R u20 Z991 20)⟩,⟨(R Z1760 u102 102),Z5488,(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u113 Z2553 113),(R Z6449 u92 92),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R Z324 u39 39),Z3978,Z7526,(R Z324 u39 39)⟩,⟨Z1146,Z4858,Z1146,Z1146⟩,⟨Z1931,(R Z5720 u102 102),Z1931,Z1931⟩,⟨(R u49 Z2895 49),(R (R Z6716 u16 16) u80 80),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z477,Z4164,(R (R Z7704 u64 64) u92 92),Z477⟩,⟨Z1315,(R (R Z5053 u56 56) u120 120),Z1315,Z1315⟩,⟨(R Z2184 u108 108),Z6012,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z3259,Z6857,Z3259,Z3259⟩⟩,⟨⟨(R (R Z612 u80 80) u92 92),(R (R Z4453 u56 56) u120 120),(R (R Z612 u80 80) u92 92),(R (R Z612 u80 80) u92 92)⟩,⟨(R u62 (R u29 Z1507 29) 62),Z5221,(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R u45 Z2394 45),Z6272,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3496,(R (R Z7193 u16 16) u80 80),Z3496,Z3496⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3531,(R (R Z7199 u16 16) u80 80),(R u1 Z9 1)⟩,⟨(R (R (R Z617 u80 80) u92 92) u108 108),Z4467,(R (R (R Z617 u80 80) u92 92) u108 108),(R (R (R Z617 u80 80) u92 92) u108 108)⟩,⟨(R u93 Z1528 93),Z5230,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2411 109),(R (R Z6298 u16 16) u80 80),(R u109 Z2411 109),(R u109 Z2411 109)⟩⟩,⟨⟨(R u20 Z161 20),Z3758,(R (R (R Z7438 u16 16) u80 80) u92 92),(R u20 Z161 20)⟩,⟨(R u20 Z996 20),Z4733,(R u20 Z996 20),(R u20 Z996 20)⟩,⟨(R Z1786 u39 39),(R (R Z5499 u56 56) u120 120),(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u113 Z2558 113),Z6460,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z331,Z3996,Z7536,Z331⟩,⟨Z1152,(R Z4871 u102 102),Z1152,Z1152⟩,⟨Z1943,(R (R Z5734 u56 56) u120 120),Z1943,Z1943⟩,⟨(R u113 Z2927 113),(R Z6757 u108 108),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z488,(R (R Z4175 u56 56) u120 120),(R (R (R Z7717 u64 64) u92 92) u108 108),Z488⟩,⟨Z1323,(R Z5064 u102 102),Z1323,Z1323⟩,⟨Z2189,Z6024,Z2189,Z2189⟩,⟨(R u124 Z3297 124),(R Z6873 u64 64),(R u124 Z3297 124),(R u124 Z3297 124)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3616,(R (R Z7304 u16 16) u80 80),(R u65 Z29 65)⟩,⟨(R Z720 u80 80),(R Z4556 u102 102),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u93 Z1583 93),Z5267,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨Z2475,(R (R (R Z6324 u16 16) u80 80) u108 108),Z2475,Z2475⟩⟩,⟨⟨(R u1 Z195 1),Z3810,(R (R Z7456 u16 16) u80 80),(R u1 Z195 1)⟩,⟨(R u29 Z1044 29),Z4758,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1823,(R (R Z5547 u56 56) u120 120),Z1823,Z1823⟩,⟨(R u113 Z2615 113),(R Z6510 u92 92),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z356,Z4046,(R Z7585 u92 92),Z356⟩,⟨Z1187,Z4916,Z1187,Z1187⟩,⟨(R u103 Z2024 103),(R (R Z5775 u56 56) u120 120),(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨(R u124 Z2988 124),(R (R Z6787 u16 16) u80 80),(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨Z507,Z4231,(R Z7767 u64 64),Z507⟩,⟨(R u91 Z1400 91),Z5108,(R u91 Z1400 91),(R u91 Z1400 91)⟩,⟨(R Z2239 u108 108),Z6068,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z3333,(R (R Z6944 u16 16) u80 80),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3652,(R (R Z7402 u16 16) u80 80),(R u65 Z64 65)⟩,⟨(R u49 (R u1 Z849 1) 49),(R (R (R Z4605 u56 56) u102 102) u120 120),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R (R Z1653 u80 80) u92 92),Z5420,(R (R Z1653 u80 80) u92 92),(R (R Z1653 u80 80) u92 92)⟩,⟨(R u49 Z2505 49),Z6356,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z262,Z3845,(R (R Z7477 u16 16) u80 80),Z262⟩,⟨Z1108,Z4800,Z1108,Z1108⟩,⟨Z1840,Z5602,Z1840,Z1840⟩,⟨(R u113 Z2719 113),Z6548,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z386,(R Z4088 u102 102),Z7624,Z386⟩,⟨(R u20 Z1212 20),Z4966,(R u20 Z1212 20),(R u20 Z1212 20)⟩,⟨(R (R Z2082 u102 102) u120 120),(R (R Z5859 u56 56) u120 120),(R (R Z2082 u102 102) u120 120),(R (R Z2082 u102 102) u120 120)⟩,⟨(R u124 (R u91 Z3034 91) 124),(R Z6811 u108 108),(R u124 (R u91 Z3034 91) 124),(R u124 (R u91 Z3034 91) 124)⟩⟩,⟨⟨Z545,Z4342,(R (R Z7826 u64 64) u108 108),Z545⟩,⟨(R u29 Z1473 29),Z5142,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R Z2268 u60 60),Z6130,(R Z2268 u60 60),(R Z2268 u60 60)⟩,⟨Z3392,(R (R Z7021 u64 64) u108 108),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3710,(R (R Z7421 u16 16) u80 80),(R u1 Z104 1)⟩,⟨(R Z931 u84 84),Z4672,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1729,Z5459,Z1729,Z1729⟩,⟨(R u49 Z2523 49),(R Z6406 u92 92),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R Z296 u102 102),Z3876,Z7503,(R Z296 u102 102)⟩,⟨Z1133,Z4827,Z1133,Z1133⟩,⟨(R Z1870 u108 108),(R (R Z5639 u56 56) u120 120),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨Z2802,(R Z6630 u108 108),Z2802,Z2802⟩⟩,⟨⟨(R u65 Z434 65),Z4132,Z7662,(R u65 Z434 65)⟩,⟨(R Z1278 u27 27),Z5014,(R Z1278 u27 27),(R Z1278 u27 27)⟩,⟨Z2151,(R Z5986 u92 92),Z2151,Z2151⟩,⟨(R (R u62 (R (R Z3181 u46 46) u61 61) 62) u64 64),(R Z6841 u108 108),(R (R u62 (R (R Z3181 u46 46) u61 61) 62) u64 64),(R (R u62 (R (R Z3181 u46 46) u61 61) 62) u64 64)⟩⟩,⟨⟨Z573,Z4428,Z573,Z573⟩,⟨(R u93 Z1496 93),(R (R Z5179 u56 56) u120 120),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2325 109),Z6200,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3454,(R Z7130 u108 108),Z3454,Z3454⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3559,(R Z7237 u64 64),(R u1 Z16 1)⟩,⟨(R u109 (R u93 Z660 93) 109),Z4528,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1534 93),Z5237,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 Z2421 109),(R (R Z6304 u16 16) u80 80),(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨Z176,Z3762,(R (R (R (R Z7443 u16 16) u64 64) u80 80) u92 92),Z176⟩,⟨(R u20 Z1000 20),Z4740,(R u20 Z1000 20),(R u20 Z1000 20)⟩,⟨(R u103 Z1796 103),(R Z5512 u102 102),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u49 Z2586 49),Z6472,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R u103 Z335 103),Z4007,(R (R Z7551 u64 64) u108 108),(R u103 Z335 103)⟩,⟨Z1167,(R (R Z4885 u56 56) u120 120),Z1167,Z1167⟩,⟨(R Z1950 u46 46),Z5742,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨Z2946,Z6771,Z2946,Z2946⟩⟩,⟨⟨Z495,Z4188,Z7733,Z495⟩,⟨Z1333,Z5072,Z1333,Z1333⟩,⟨Z2198,Z6036,Z2198,Z2198⟩,⟨Z3317,(R Z6925 u108 108),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3620,(R (R Z7346 u92 92) u108 108),(R u65 Z34 65)⟩,⟨(R Z745 u16 16),Z4572,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u93 Z1593 93),(R Z5278 u102 102),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R Z2485 u80 80),(R (R Z6330 u16 16) u80 80),(R Z2485 u80 80),(R Z2485 u80 80)⟩⟩,⟨⟨(R u65 Z221 65),Z3816,(R (R (R Z7461 u16 16) u80 80) u108 108),(R u65 Z221 65)⟩,⟨Z1065,Z4767,Z1065,Z1065⟩,⟨Z1827,(R Z5558 u102 102),Z1827,Z1827⟩,⟨(R u20 Z2644 20),(R Z6522 u92 92),(R u20 Z2644 20),(R u20 Z2644 20)⟩⟩,⟨⟨Z363,Z4051,Z7592,Z363⟩,⟨Z1196,Z4923,Z1196,Z1196⟩,⟨(R u103 Z2028 103),(R (R (R Z5798 u56 56) u102 102) u120 120),(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨Z3016,Z6793,Z3016,Z3016⟩⟩,⟨⟨Z511,(R (R Z4240 u56 56) u120 120),(R Z7775 u64 64),Z511⟩,⟨(R (R u91 Z1407 91) u92 92),Z5114,(R (R u91 Z1407 91) u92 92),(R (R u91 Z1407 91) u92 92)⟩,⟨Z2244,Z6078,Z2244,Z2244⟩,⟨Z3351,(R Z6958 u64 64),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3668,(R (R Z7406 u16 16) u80 80),(R u65 Z68 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R Z4619 u102 102),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R (R Z1657 u80 80) u92 92),Z5430,(R (R Z1657 u80 80) u92 92),(R (R Z1657 u80 80) u92 92)⟩,⟨(R u113 Z2509 113),Z6364,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z267,Z3852,(R (R Z7484 u16 16) u80 80),Z267⟩,⟨Z1117,Z4806,Z1117,Z1117⟩,⟨Z1848,(R Z5608 u102 102),Z1848,Z1848⟩,⟨(R u62 Z2743 62),Z6560,(R u62 Z2743 62),(R u62 Z2743 62)⟩⟩,⟨⟨Z395,Z4102,(R Z7641 u92 92),Z395⟩,⟨Z1229,Z4978,Z1229,Z1229⟩,⟨Z2107,Z5962,Z2107,Z2107⟩,⟨(R u124 Z3079 124),(R Z6817 u64 64),(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨(R u91 Z550 91),(R (R Z4355 u56 56) u120 120),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u93 Z1484 93),(R Z5148 u102 102),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2313 109),Z6148,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3399,(R (R (R Z7071 u16 16) u80 80) u92 92),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3719,(R (R Z7425 u16 16) u80 80),(R u65 Z118 65)⟩,⟨Z936,(R (R Z4680 u56 56) u120 120),Z936,Z936⟩,⟨Z1735,Z5466,Z1735,Z1735⟩,⟨(R u49 Z2528 49),Z6416,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z300,Z3880,(R Z7516 u92 92),Z300⟩,⟨Z1139,(R (R Z4834 u56 56) u120 120),Z1139,Z1139⟩,⟨(R Z1894 u39 39),(R Z5708 u102 102),(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨Z2828,Z6656,Z2828,Z2828⟩⟩,⟨⟨Z459,Z4148,(R Z7681 u64 64),Z459⟩,⟨(R u93 (R u91 Z1292 91) 93),(R Z5028 u102 102),(R u93 (R u91 Z1292 91) 93),(R u93 (R u91 Z1292 91) 93)⟩,⟨(R Z2158 u46 46),Z5994,(R Z2158 u46 46),(R Z2158 u46 46)⟩,⟨(R (R Z3232 u61 61) u64 64),Z6848,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨Z580,(R Z4435 u102 102),Z580,Z580⟩,⟨Z1500,(R (R Z5189 u56 56) u120 120),Z1500,Z1500⟩,⟨(R u109 Z2359 109),Z6218,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3460,(R (R Z7173 u16 16) u80 80),Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3589,(R (R Z7293 u16 16) u80 80),(R u65 Z21 65)⟩,⟨(R Z692 u16 16),Z4536,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u29 Z1556 29),Z5242,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨Z2435,(R (R Z6310 u16 16) u80 80),Z2435,Z2435⟩⟩,⟨⟨Z185,Z3767,(R (R Z7447 u16 16) u80 80),Z185⟩,⟨(R u20 Z1004 20),Z4745,(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨(R u103 Z1808 103),(R Z5533 u102 102),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u49 Z2591 49),Z6484,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u103 Z342 103),Z4024,(R Z7567 u92 92),(R u103 Z342 103)⟩,⟨Z1175,Z4897,Z1175,Z1175⟩,⟨(R u103 Z2009 103),(R Z5755 u102 102),(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨(R u62 Z2964 62),(R (R Z6779 u16 16) u80 80),(R u62 Z2964 62),(R u62 Z2964 62)⟩⟩,⟨⟨Z499,Z4210,(R Z7741 u108 108),Z499⟩,⟨Z1352,Z5092,Z1352,Z1352⟩,⟨Z2210,Z6052,Z2210,Z2210⟩,⟨Z3321,(R (R Z6934 u16 16) u80 80),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3637,(R Z7363 u108 108),(R u1 Z39 1)⟩,⟨Z750,Z4587,Z750,Z750⟩,⟨(R Z1627 u16 16),Z5292,(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u49 Z2492 49),(R (R Z6340 u16 16) u80 80),(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3821,(R (R (R Z7467 u16 16) u64 64) u80 80),(R u65 Z233 65)⟩,⟨(R u93 Z1082 93),Z4773,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1831,(R (R Z5573 u56 56) u120 120),Z1831,Z1831⟩,⟨(R (R Z2677 u84 84) u120 120),(R (R Z6532 u64 64) u92 92),(R (R Z2677 u84 84) u120 120),(R (R Z2677 u84 84) u120 120)⟩⟩,⟨⟨Z372,Z4071,(R Z7604 u64 64),Z372⟩,⟨Z1200,Z4931,Z1200,Z1200⟩,⟨Z2043,(R (R (R Z5807 u56 56) u102 102) u120 120),Z2043,Z2043⟩,⟨(R (R Z3024 u27 27) u60 60),Z6800,(R (R Z3024 u27 27) u60 60),(R (R Z3024 u27 27) u60 60)⟩⟩,⟨⟨Z530,Z4318,(R Z7790 u64 64),Z530⟩,⟨(R (R u91 Z1411 91) u92 92),Z5120,(R (R u91 Z1411 91) u92 92),(R (R u91 Z1411 91) u92 92)⟩,⟨Z2251,Z6090,Z2251,Z2251⟩,⟨Z3373,(R Z6975 u108 108),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3677,(R (R Z7411 u16 16) u80 80),(R u1 Z89 1)⟩,⟨(R u20 Z897 20),Z4655,(R u20 Z897 20),(R u20 Z897 20)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5436,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2513 113),Z6378,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z276,Z3856,(R Z7490 u92 92),Z276⟩,⟨Z1121,Z4813,Z1121,Z1121⟩,⟨Z1856,(R Z5618 u102 102),Z1856,Z1856⟩,⟨(R Z2757 u56 56),Z6578,(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z402,(R (R Z4107 u56 56) u120 120),(R Z7645 u108 108),Z402⟩,⟨(R (R Z1249 u84 84) u120 120),(R (R Z4987 u56 56) u120 120),(R (R Z1249 u84 84) u120 120),(R (R Z1249 u84 84) u120 120)⟩,⟨(R u109 Z2121 109),(R (R Z5970 u16 16) u80 80),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u124 (R Z3100 u92 92) 124),(R Z6831 u92 92),(R u124 (R Z3100 u92 92) 124),(R u124 (R Z3100 u92 92) 124)⟩⟩,⟨⟨Z556,Z4397,Z556,Z556⟩,⟨(R u93 Z1488 93),(R Z5158 u102 102),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2317 109),(R (R Z6173 u16 16) u80 80),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3418,(R Z7088 u108 108),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3730,(R (R Z7429 u16 16) u80 80),(R u65 Z128 65)⟩,⟨Z981,(R (R Z4693 u56 56) u120 120),Z981,Z981⟩,⟨Z1753,(R Z5475 u102 102),Z1753,Z1753⟩,⟨(R u113 Z2550 113),Z6432,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z314,Z3886,Z7522,Z314⟩,⟨Z1143,Z4852,Z1143,Z1143⟩,⟨Z1927,Z5716,Z1927,Z1927⟩,⟨(R u103 Z2833 103),Z6676,(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨Z472,(R Z4154 u102 102),(R Z7694 u92 92),Z472⟩,⟨Z1309,(R (R Z5043 u56 56) u120 120),Z1309,Z1309⟩,⟨Z2179,(R Z6004 u108 108),Z2179,Z2179⟩,⟨Z3242,Z6853,Z3242,Z3242⟩⟩,⟨⟨(R Z590 u16 16),Z4448,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u62 (R u29 Z1504 29) 62),(R Z5213 u102 102),(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨(R u45 Z2383 45),Z6248,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3467,(R (R Z7190 u16 16) u80 80),Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3596,(R (R Z7299 u16 16) u80 80),(R u65 Z25 65)⟩,⟨Z714,(R (R Z4540 u56 56) u120 120),Z714,Z714⟩,⟨(R u29 Z1569 29),(R Z5259 u102 102),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R (R (R Z2458 u16 16) u46 46) u64 64),(R (R Z6316 u16 16) u80 80),(R (R (R Z2458 u16 16) u46 46) u64 64),(R (R (R Z2458 u16 16) u46 46) u64 64)⟩⟩,⟨⟨(R Z191 u84 84),Z3774,(R (R (R Z7452 u16 16) u64 64) u80 80),(R Z191 u84 84)⟩,⟨(R u20 Z1008 20),Z4753,(R u20 Z1008 20),(R u20 Z1008 20)⟩,⟨Z1819,Z5541,Z1819,Z1819⟩,⟨(R u113 Z2605 113),(R Z6500 u92 92),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u103 Z346 103),(R (R Z4033 u56 56) u120 120),(R Z7578 u92 92),(R u103 Z346 103)⟩,⟨Z1181,Z4907,Z1181,Z1181⟩,⟨(R u103 Z2016 103),Z5768,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u124 Z2976 124),(R (R Z6783 u16 16) u80 80),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨Z503,(R Z4219 u102 102),(R Z7748 u108 108),Z503⟩,⟨(R Z1356 u92 92),Z5097,(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨Z2235,(R Z6060 u92 92),Z2235,Z2235⟩,⟨Z3326,(R (R (R Z6939 u16 16) u80 80) u108 108),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3645,(R Z7391 u64 64),(R u1 Z44 1)⟩,⟨(R Z774 u80 80),(R Z4595 u102 102),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R (R Z1631 u16 16) u64 64),(R (R Z5299 u56 56) u120 120),(R (R Z1631 u16 16) u64 64),(R (R Z1631 u16 16) u64 64)⟩,⟨(R u49 Z2497 49),(R (R (R Z6348 u16 16) u64 64) u80 80),(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨Z255,Z3825,(R (R (R Z7472 u16 16) u80 80) u108 108),Z255⟩,⟨Z1099,Z4779,Z1099,Z1099⟩,⟨Z1835,(R (R Z5583 u56 56) u120 120),Z1835,Z1835⟩,⟨(R u49 Z2693 49),Z6540,(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨Z380,Z4083,(R Z7611 u64 64),Z380⟩,⟨Z1204,Z4955,Z1204,Z1204⟩,⟨(R u103 Z2061 103),(R (R Z5843 u56 56) u120 120),(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨(R u124 Z3030 124),Z6806,(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨(R u91 Z541 91),(R Z4334 u102 102),Z7803,(R u91 Z541 91)⟩,⟨(R u20 Z1427 20),Z5126,(R u20 Z1427 20),(R u20 Z1427 20)⟩,⟨Z2260,Z6108,Z2260,Z2260⟩,⟨Z3385,Z7004,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3691,(R (R (R Z7416 u16 16) u80 80) u108 108),(R u1 Z100 1)⟩,⟨Z927,(R (R Z4659 u56 56) u120 120),Z927,Z927⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5442,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2517 113),Z6388,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z287,Z3868,Z7496,Z287⟩,⟨Z1127,Z4819,Z1127,Z1127⟩,⟨(R Z1865 u108 108),(R Z5624 u102 102),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R (R (R Z2784 u102 102) u120 120) u126 126),Z6588,(R (R (R Z2784 u102 102) u120 120) u126 126),(R (R (R Z2784 u102 102) u120 120) u126 126)⟩⟩,⟨⟨Z406,Z4120,Z7655,Z406⟩,⟨(R (R Z1253 u84 84) u120 120),Z5006,(R (R Z1253 u84 84) u120 120),(R (R Z1253 u84 84) u120 120)⟩,⟨Z2136,Z5978,Z2136,Z2136⟩,⟨(R u124 (R (R Z3104 u92 92) u108 108) 124),(R Z6836 u92 92),(R u124 (R (R Z3104 u92 92) u108 108) 124),(R u124 (R (R Z3104 u92 92) u108 108) 124)⟩⟩,⟨⟨Z565,(R (R Z4407 u56 56) u120 120),Z565,Z565⟩,⟨(R u93 Z1492 93),(R Z5164 u102 102),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2321 109),Z6184,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3430,Z7113,Z3430,Z3430⟩⟩⟩,⟨⟨⟨Z141,Z3738,(R (R (R Z7434 u16 16) u80 80) u92 92),Z141⟩,⟨(R u20 Z992 20),Z4706,(R u20 Z992 20),(R u20 Z992 20)⟩,⟨(R Z1761 u102 102),(R (R Z5490 u56 56) u120 120),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u113 Z2554 113),(R Z6450 u92 92),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R Z325 u39 39),Z3980,Z7528,(R Z325 u39 39)⟩,⟨Z1147,(R Z4859 u102 102),Z1147,Z1147⟩,⟨Z1934,(R (R (R Z5721 u56 56) u102 102) u120 120),Z1934,Z1934⟩,⟨(R u49 Z2901 49),(R (R Z6733 u16 16) u80 80),(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩,⟨⟨Z478,Z4168,(R (R Z7705 u92 92) u108 108),Z478⟩,⟨Z1316,Z5058,Z1316,Z1316⟩,⟨(R Z2185 u108 108),Z6014,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3260,Z6858,Z3260,Z3260⟩⟩,⟨⟨(R (R Z613 u80 80) u108 108),(R (R Z4454 u56 56) u120 120),(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨(R u29 Z1508 29),Z5224,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 Z2395 45),Z6280,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3506,(R (R Z7194 u16 16) u80 80),Z3506,Z3506⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3536,(R (R Z7200 u16 16) u80 80),(R u1 Z11 1)⟩,⟨(R u45 (R u29 Z628 29) 45),(R Z4519 u102 102),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1529 93),(R (R Z5231 u56 56) u120 120),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u109 Z2412 109),(R (R Z6300 u16 16) u80 80),(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨Z163,Z3759,(R (R (R Z7439 u16 16) u80 80) u92 92),Z163⟩,⟨(R u20 Z997 20),Z4734,(R u20 Z997 20),(R u20 Z997 20)⟩,⟨(R Z1787 u39 39),Z5502,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u49 Z2576 49),Z6462,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z332,Z3998,(R Z7538 u64 64),Z332⟩,⟨Z1155,(R (R (R Z4872 u56 56) u102 102) u120 120),Z1155,Z1155⟩,⟨(R Z1946 u46 46),Z5737,(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u113 Z2928 113),Z6761,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z489,(R (R Z4176 u56 56) u120 120),(R Z7724 u92 92),Z489⟩,⟨Z1327,Z5066,Z1327,Z1327⟩,⟨Z2192,(R Z6026 u64 64),Z2192,Z2192⟩,⟨Z3300,(R Z6877 u64 64),Z3300,Z3300⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3617,(R (R Z7305 u16 16) u80 80),(R u65 Z30 65)⟩,⟨(R Z721 u80 80),Z4563,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u93 (R u91 Z1590 91) 93),(R Z5268 u102 102),(R u93 (R u91 Z1590 91) 93),(R u93 (R u91 Z1590 91) 93)⟩,⟨(R Z2482 u108 108),(R (R Z6326 u16 16) u80 80),(R Z2482 u108 108),(R Z2482 u108 108)⟩⟩,⟨⟨(R u1 Z200 1),Z3811,(R (R Z7458 u16 16) u80 80),(R u1 Z200 1)⟩,⟨(R u29 Z1050 29),(R Z4759 u102 102),(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z1824,(R Z5552 u102 102),Z1824,Z1824⟩,⟨(R u113 Z2616 113),(R Z6512 u92 92),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z357,Z4047,(R (R Z7587 u64 64) u92 92),Z357⟩,⟨Z1192,(R (R Z4917 u56 56) u120 120),Z1192,Z1192⟩,⟨(R u103 Z2025 103),(R (R Z5779 u56 56) u120 120),(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨(R Z2997 u126 126),(R (R Z6788 u16 16) u80 80),(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨Z508,Z4235,(R Z7769 u108 108),Z508⟩,⟨(R u91 Z1401 91),Z5109,(R u91 Z1401 91),(R u91 Z1401 91)⟩,⟨(R Z2240 u108 108),Z6070,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3335,(R (R (R Z6945 u16 16) u64 64) u80 80),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3656,(R (R Z7403 u16 16) u80 80),(R u65 Z65 65)⟩,⟨(R u49 (R u1 Z850 1) 49),(R (R (R Z4606 u56 56) u102 102) u120 120),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R Z1654 u92 92),(R Z5422 u102 102),(R Z1654 u92 92),(R Z1654 u92 92)⟩,⟨(R u113 Z2506 113),(R Z6358 u92 92),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z263,Z3847,(R (R (R Z7478 u16 16) u64 64) u80 80),Z263⟩,⟨Z1111,Z4802,Z1111,Z1111⟩,⟨Z1844,Z5603,Z1844,Z1844⟩,⟨Z2731,Z6552,Z2731,Z2731⟩⟩,⟨⟨Z389,Z4094,(R Z7626 u64 64),Z389⟩,⟨(R u20 Z1213 20),Z4968,(R u20 Z1213 20),(R u20 Z1213 20)⟩,⟨Z2083,(R (R Z5865 u56 56) u120 120),Z2083,Z2083⟩,⟨(R u124 (R u91 Z3035 91) 124),Z6812,(R u124 (R u91 Z3035 91) 124),(R u124 (R u91 Z3035 91) 124)⟩⟩,⟨⟨(R u91 Z546 91),Z4352,(R (R Z7831 u64 64) u108 108),(R u91 Z546 91)⟩,⟨(R u29 Z1474 29),Z5143,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2302 45),Z6132,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3393,(R Z7026 u64 64),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3715,(R (R (R Z7422 u16 16) u64 64) u80 80),(R u65 Z115 65)⟩,⟨(R Z932 u84 84),Z4675,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1730,(R (R Z5460 u56 56) u120 120),Z1730,Z1730⟩,⟨(R u49 Z2524 49),(R Z6408 u92 92),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R Z297 u102 102),Z3877,(R Z7505 u108 108),(R Z297 u102 102)⟩,⟨Z1134,(R Z4829 u102 102),Z1134,Z1134⟩,⟨Z1871,Z5642,Z1871,Z1871⟩,⟨Z2805,(R Z6632 u108 108),Z2805,Z2805⟩⟩,⟨⟨(R u65 Z441 65),Z4138,(R Z7667 u108 108),(R u65 Z441 65)⟩,⟨(R u93 (R u91 Z1281 91) 93),(R (R Z5017 u56 56) u120 120),(R u93 (R u91 Z1281 91) 93),(R u93 (R u91 Z1281 91) 93)⟩,⟨Z2152,(R Z5988 u92 92),Z2152,Z2152⟩,⟨(R (R u62 (R (R Z3182 u46 46) u61 61) 62) u64 64),Z6842,(R (R u62 (R (R Z3182 u46 46) u61 61) 62) u64 64),(R (R u62 (R (R Z3182 u46 46) u61 61) 62) u64 64)⟩⟩,⟨⟨Z574,Z4429,Z574,Z574⟩,⟨(R u93 Z1497 93),Z5182,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2326 109),Z6210,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3455,(R Z7138 u108 108),Z3455,Z3455⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3561,(R Z7243 u92 92),(R u1 Z18 1)⟩,⟨(R u109 (R u93 Z663 93) 109),Z4531,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R Z1552 u126 126),(R Z5238 u102 102),(R Z1552 u126 126),(R Z1552 u126 126)⟩,⟨(R u109 (R u103 Z2422 103) 109),(R (R (R Z6306 u16 16) u80 80) u92 92),(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩⟩,⟨⟨Z178,Z3763,(R (R Z7444 u16 16) u80 80),Z178⟩,⟨(R u20 Z1001 20),Z4741,(R u20 Z1001 20),(R u20 Z1001 20)⟩,⟨(R u103 Z1797 103),Z5516,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u49 Z2587 49),Z6474,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u103 Z336 103),(R Z4013 u102 102),(R Z7556 u64 64),(R u103 Z336 103)⟩,⟨Z1169,Z4888,Z1169,Z1169⟩,⟨(R u103 Z2004 103),(R (R Z5743 u56 56) u120 120),(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨(R u62 Z2952 62),(R Z6772 u108 108),(R u62 Z2952 62),(R u62 Z2952 62)⟩⟩,⟨⟨Z496,Z4194,(R Z7734 u108 108),Z496⟩,⟨Z1341,Z5088,Z1341,Z1341⟩,⟨Z2199,(R (R Z6042 u16 16) u80 80),Z2199,Z2199⟩,⟨Z3318,Z6927,Z3318,Z3318⟩⟩⟩,⟨⟨⟨Z35,Z3632,(R Z7348 u92 92),Z35⟩,⟨(R Z746 u16 16),(R (R Z4573 u56 56) u120 120),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u93 Z1594 93),(R Z5279 u102 102),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R (R Z2486 u80 80) u108 108),(R (R Z6332 u16 16) u80 80),(R (R Z2486 u80 80) u108 108),(R (R Z2486 u80 80) u108 108)⟩⟩,⟨⟨(R u65 Z226 65),Z3817,(R (R Z7462 u16 16) u80 80),(R u65 Z226 65)⟩,⟨(R u93 Z1070 93),Z4769,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1828,Z5566,Z1828,Z1828⟩,⟨(R (R Z2649 u56 56) u60 60),(R Z6524 u92 92),(R (R Z2649 u56 56) u60 60),(R (R Z2649 u56 56) u60 60)⟩⟩,⟨⟨Z365,Z4055,Z7594,Z365⟩,⟨Z1197,Z4924,Z1197,Z1197⟩,⟨(R u103 Z2029 103),(R Z5801 u102 102),(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R Z3020 u60 60),(R Z6795 u92 92),(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨Z512,Z4250,(R Z7776 u108 108),Z512⟩,⟨(R (R u91 Z1408 91) u92 92),Z5116,(R (R u91 Z1408 91) u92 92),(R (R u91 Z1408 91) u92 92)⟩,⟨Z2246,Z6080,Z2246,Z2246⟩,⟨Z3352,(R Z6970 u64 64),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3671,(R (R Z7408 u16 16) u80 80),(R u65 Z69 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R Z4620 u102 102),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R (R Z1658 u80 80) u92 92),Z5432,(R (R Z1658 u80 80) u92 92),(R (R Z1658 u80 80) u92 92)⟩,⟨(R u113 Z2510 113),Z6366,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z269,Z3853,(R (R Z7486 u16 16) u80 80),Z269⟩,⟨Z1118,Z4808,Z1118,Z1118⟩,⟨Z1850,Z5610,Z1850,Z1850⟩,⟨(R u62 Z2751 62),Z6564,(R u62 Z2751 62),(R u62 Z2751 62)⟩⟩,⟨⟨Z398,Z4103,(R (R Z7642 u64 64) u92 92),Z398⟩,⟨Z1230,Z4980,Z1230,Z1230⟩,⟨(R u109 Z2110 109),Z5964,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u124 Z3080 124),(R Z6818 u92 92),(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨Z551,(R (R Z4356 u56 56) u120 120),Z551,Z551⟩,⟨(R u93 Z1485 93),Z5150,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2314 109),Z6152,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3412,(R (R Z7074 u16 16) u80 80),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3725,(R (R Z7426 u16 16) u80 80),(R u65 Z125 65)⟩,⟨(R Z962 u27 27),Z4690,(R Z962 u27 27),(R Z962 u27 27)⟩,⟨Z1736,Z5467,Z1736,Z1736⟩,⟨(R u49 Z2530 49),(R Z6424 u108 108),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z302,Z3881,(R Z7517 u92 92),Z302⟩,⟨Z1140,Z4837,Z1140,Z1140⟩,⟨(R u109 (R u103 Z1911 103) 109),Z5710,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u103 Z2829 103),Z6658,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨Z465,Z4151,(R Z7688 u92 92),Z465⟩,⟨(R u93 (R u91 Z1293 91) 93),Z5036,(R u93 (R u91 Z1293 91) 93),(R u93 (R u91 Z1293 91) 93)⟩,⟨(R Z2159 u46 46),Z5996,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R (R Z3234 u61 61) u64 64),(R Z6849 u108 108),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨Z581,Z4442,Z581,Z581⟩,⟨(R u29 Z1501 29),Z5208,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2362 109),Z6220,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3462,(R Z7177 u92 92),Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3591,(R (R (R Z7296 u16 16) u80 80) u92 92),(R u65 Z22 65)⟩,⟨(R (R Z693 u16 16) u46 46),(R (R Z4537 u56 56) u120 120),(R (R Z693 u16 16) u46 46),(R (R Z693 u16 16) u46 46)⟩,⟨(R u29 Z1557 29),(R (R Z5243 u56 56) u120 120),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨Z2440,(R (R Z6312 u16 16) u80 80),Z2440,Z2440⟩⟩,⟨⟨(R Z188 u84 84),Z3769,(R (R Z7448 u16 16) u80 80),(R Z188 u84 84)⟩,⟨(R u20 Z1005 20),(R (R Z4747 u56 56) u120 120),(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨(R u103 Z1809 103),Z5535,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u113 Z2602 113),Z6488,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z343,Z4028,Z7570,Z343⟩,⟨Z1177,(R (R Z4900 u56 56) u120 120),Z1177,Z1177⟩,⟨(R u103 Z2010 103),(R Z5756 u102 102),(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R u62 Z2965 62),(R (R Z6780 u16 16) u80 80),(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩,⟨⟨Z500,Z4211,Z7742,Z500⟩,⟨Z1353,(R Z5093 u102 102),Z1353,Z1353⟩,⟨Z2211,Z6054,Z2211,Z2211⟩,⟨Z3323,(R (R (R Z6935 u16 16) u80 80) u92 92),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3639,(R Z7370 u108 108),(R u1 Z40 1)⟩,⟨(R Z771 u80 80),Z4588,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R Z1628 u64 64),Z5293,(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u49 Z2493 49),(R (R Z6342 u16 16) u80 80),(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨Z244,Z3822,(R (R (R Z7468 u16 16) u80 80) u108 108),Z244⟩,⟨(R u93 Z1083 93),Z4774,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1832,Z5576,Z1832,Z1832⟩,⟨(R u49 Z2682 49),Z6534,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R Z377 u16 16),Z4078,(R Z7605 u108 108),(R Z377 u16 16)⟩,⟨Z1201,(R (R Z4933 u56 56) u120 120),Z1201,Z1201⟩,⟨Z2045,(R (R (R Z5813 u56 56) u102 102) u120 120),Z2045,Z2045⟩,⟨(R u124 Z3026 124),Z6801,(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨Z534,Z4326,(R Z7797 u108 108),Z534⟩,⟨(R u91 Z1412 91),Z5121,(R u91 Z1412 91),(R u91 Z1412 91)⟩,⟨Z2253,Z6096,Z2253,Z2253⟩,⟨Z3375,(R Z6987 u92 92),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3679,(R (R (R Z7412 u16 16) u80 80) u92 92),(R u1 Z90 1)⟩,⟨(R u20 Z898 20),Z4656,(R u20 Z898 20),(R u20 Z898 20)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5437,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2514 113),Z6382,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z281,Z3857,Z7491,Z281⟩,⟨Z1122,Z4815,Z1122,Z1122⟩,⟨Z1857,(R Z5619 u102 102),Z1857,Z1857⟩,⟨(R (R (R Z2781 u102 102) u120 120) u126 126),Z6580,(R (R (R Z2781 u102 102) u120 120) u126 126),(R (R (R Z2781 u102 102) u120 120) u126 126)⟩⟩,⟨⟨(R Z403 u80 80),(R (R Z4108 u56 56) u120 120),Z7646,(R Z403 u80 80)⟩,⟨(R (R Z1250 u84 84) u120 120),Z5002,(R (R Z1250 u84 84) u120 120),(R (R Z1250 u84 84) u120 120)⟩,⟨(R u109 Z2122 109),(R (R Z5972 u16 16) u80 80),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u124 (R (R Z3101 u92 92) u108 108) 124),(R (R Z6832 u92 92) u108 108),(R u124 (R (R Z3101 u92 92) u108 108) 124),(R u124 (R (R Z3101 u92 92) u108 108) 124)⟩⟩,⟨⟨(R u91 Z557 91),Z4402,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u93 Z1489 93),(R Z5159 u102 102),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2318 109),(R (R Z6174 u16 16) u80 80),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3422,Z7099,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3733,(R (R Z7431 u16 16) u80 80),(R u65 Z129 65)⟩,⟨(R Z985 u84 84),(R (R Z4694 u56 56) u120 120),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1754,(R (R (R Z5477 u56 56) u102 102) u120 120),Z1754,Z1754⟩,⟨(R u113 Z2551 113),Z6436,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z317,Z3974,(R Z7524 u108 108),Z317⟩,⟨Z1144,Z4854,Z1144,Z1144⟩,⟨Z1928,(R Z5718 u102 102),Z1928,Z1928⟩,⟨(R Z2835 u120 120),Z6680,(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨Z475,(R Z4155 u102 102),(R (R Z7696 u64 64) u92 92),Z475⟩,⟨Z1310,Z5046,Z1310,Z1310⟩,⟨Z2182,Z6006,Z2182,Z2182⟩,⟨Z3246,(R Z6855 u64 64),Z3246,Z3246⟩⟩,⟨⟨(R Z591 u16 16),Z4451,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u29 Z1505 29),Z5216,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2385 45),(R Z6252 u92 92),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3489,(R (R (R Z7191 u16 16) u80 80) u92 92),Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3613,(R (R (R Z7300 u16 16) u80 80) u108 108),(R u65 Z26 65)⟩,⟨Z715,Z4550,Z715,Z715⟩,⟨(R u93 (R u91 Z1580 91) 93),Z5261,(R u93 (R u91 Z1580 91) 93),(R u93 (R u91 Z1580 91) 93)⟩,⟨(R (R (R Z2459 u16 16) u46 46) u64 64),(R (R Z6320 u16 16) u80 80),(R (R (R Z2459 u16 16) u46 46) u64 64),(R (R (R Z2459 u16 16) u46 46) u64 64)⟩⟩,⟨⟨(R Z192 u84 84),Z3793,(R (R Z7453 u16 16) u80 80),(R Z192 u84 84)⟩,⟨(R u20 Z1009 20),Z4754,(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨Z1820,(R Z5542 u102 102),Z1820,Z1820⟩,⟨(R u113 Z2612 113),(R Z6502 u92 92),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z347,(R (R Z4034 u56 56) u120 120),(R (R Z7581 u92 92) u108 108),Z347⟩,⟨Z1183,Z4910,Z1183,Z1183⟩,⟨(R u103 Z2020 103),(R (R Z5770 u56 56) u120 120),(R u103 Z2020 103),(R u103 Z2020 103)⟩,⟨Z2982,(R (R Z6784 u16 16) u80 80),Z2982,Z2982⟩⟩,⟨⟨Z504,(R Z4220 u102 102),(R Z7749 u108 108),Z504⟩,⟨(R Z1357 u92 92),(R (R Z5098 u56 56) u120 120),(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R Z2236 u108 108),Z6062,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3327,(R (R Z6940 u16 16) u80 80),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3647,(R (R Z7398 u16 16) u80 80),(R u1 Z45 1)⟩,⟨Z776,(R Z4596 u102 102),Z776,Z776⟩,⟨(R (R Z1632 u16 16) u64 64),Z5302,(R (R Z1632 u16 16) u64 64),(R (R Z1632 u16 16) u64 64)⟩,⟨(R u49 Z2500 49),Z6350,(R u49 Z2500 49),(R u49 Z2500 49)⟩⟩,⟨⟨Z256,Z3830,(R (R (R (R Z7473 u16 16) u64 64) u80 80) u108 108),Z256⟩,⟨Z1102,(R (R Z4780 u56 56) u120 120),Z1102,Z1102⟩,⟨Z1836,Z5598,Z1836,Z1836⟩,⟨(R u113 Z2708 113),(R Z6542 u108 108),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z382,Z4084,(R Z7612 u108 108),Z382⟩,⟨(R u20 Z1206 20),(R Z4957 u102 102),(R u20 Z1206 20),(R u20 Z1206 20)⟩,⟨(R u103 Z2063 103),(R (R Z5849 u56 56) u120 120),(R u103 Z2063 103),(R u103 Z2063 103)⟩,⟨(R u124 Z3031 124),(R Z6807 u92 92),(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨Z542,(R Z4335 u102 102),(R Z7807 u64 64),Z542⟩,⟨(R u20 Z1430 20),Z5138,(R u20 Z1430 20),(R u20 Z1430 20)⟩,⟨(R Z2263 u60 60),(R (R Z6110 u16 16) u80 80),(R Z2263 u60 60),(R Z2263 u60 60)⟩,⟨Z3386,(R Z7009 u108 108),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3706,(R (R Z7417 u16 16) u80 80),(R u1 Z101 1)⟩,⟨Z928,(R (R Z4660 u56 56) u120 120),Z928,Z928⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5455 u102 102),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2518 113),Z6392,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z290,Z3873,Z7498,Z290⟩,⟨Z1128,Z4821,Z1128,Z1128⟩,⟨(R Z1866 u108 108),Z5632,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R (R Z2785 u102 102) u126 126),Z6592,(R (R Z2785 u102 102) u126 126),(R (R Z2785 u102 102) u126 126)⟩⟩,⟨⟨(R u1 Z408 1),Z4123,(R Z7659 u64 64),(R u1 Z408 1)⟩,⟨Z1254,Z5007,Z1254,Z1254⟩,⟨Z2139,Z5980,Z2139,Z2139⟩,⟨(R u109 (R u93 Z3147 93) 109),(R (R Z6838 u64 64) u92 92),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z567,(R (R Z4408 u56 56) u120 120),Z567,Z567⟩,⟨(R u93 Z1493 93),Z5173,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2322 109),Z6188,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3434,(R Z7120 u92 92),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u20 Z158 20),Z3739,(R (R (R Z7435 u16 16) u80 80) u92 92),(R u20 Z158 20)⟩,⟨(R u20 Z993 20),(R (R Z4718 u56 56) u120 120),(R u20 Z993 20),(R u20 Z993 20)⟩,⟨Z1762,Z5493,Z1762,Z1762⟩,⟨(R u113 Z2555 113),(R Z6452 u92 92),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z328,Z3983,(R Z7530 u64 64),Z328⟩,⟨Z1148,Z4861,Z1148,Z1148⟩,⟨Z1936,(R Z5724 u102 102),Z1936,Z1936⟩,⟨(R u49 Z2902 49),(R Z6747 u64 64),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z480,Z4172,(R Z7707 u92 92),Z480⟩,⟨Z1317,Z5059,Z1317,Z1317⟩,⟨(R Z2186 u108 108),Z6018,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3261,(R Z6863 u108 108),Z3261,Z3261⟩⟩,⟨⟨(R (R (R Z614 u80 80) u92 92) u108 108),(R (R Z4455 u56 56) u120 120),(R (R (R Z614 u80 80) u92 92) u108 108),(R (R (R Z614 u80 80) u92 92) u108 108)⟩,⟨(R u62 (R u29 Z1509 29) 62),(R Z5226 u102 102),(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨(R u45 Z2398 45),(R (R Z6293 u16 16) u80 80),(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3512,(R (R (R Z7195 u16 16) u80 80) u108 108),Z3512,Z3512⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40160 ok40160)
