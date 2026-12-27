import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
private def s19963 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 123156845821996) (lf 57349) (lf 57349)) (node (lf 12282388627) (lf 85221547294732) (lf 12282388627) (lf 12282388627)) (node (lf 123709622509769) (lf 108859033698352) (lf 123709622509769) (lf 123709622509769)) (lf 3195173)) (node (node (lf 9740205152082650513412) (lf 17046683726) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 1007679) (lf 107764488822852) (lf 1007679) (lf 1007679)) (lf 876645) (lf 3260771)) (node (node (lf 118209782145171) (lf 918828887218683948) (lf 118209782145171) (lf 118209782145171)) (node (lf 1663171) (lf 828753600028393480) (lf 1663171) (lf 1663171)) (lf 16443662547) (lf 16644333688)) (node (node (lf 6715398561535624495238) (lf 9150503904843137646664) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 112713566560397) (lf 101165002522644) (lf 112713566560397) (lf 112713566560397)) (lf 16711884985) (lf 105564055699520))) (node (node (node (lf 1335443) (lf 105565196386356) (lf 1335443) (lf 1335443)) (node (lf 134702322458773) (lf 137998642053140) (lf 134702322458773) (lf 134702322458773)) (node (lf 2056413) (lf 1108004267937939544) (lf 2056413) (lf 2056413)) (lf 3391803)) (node (node (lf 13758472325) (lf 7084306415907579953182) (lf 13758472325) (lf 13758472325)) (node (lf 9224227824150015983770) (lf 1130522266879852612) (lf 9224227824150015983770) (lf 9224227824150015983770)) (lf 7315693637) (lf 3539321)) (node (node (lf 153937533632520) (lf 9298077843139431333934) (lf 153937533632520) (lf 153937533632520)) (node (lf 1026930679425286276) (lf 891787498379329544) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 1135043461982863588) (lf 107212987547678)) (node (node (lf 101716168319113) (lf 139646433132622) (lf 101716168319113) (lf 101716168319113)) (node (lf 1513262256791076940) (lf 972859988790345750) (lf 1513262256791076940) (lf 1513262256791076940)) (lf 14093884496544365527102) (lf 1144026468625399884))) (node (node (node (lf 10000375941) (lf 136351656640566) (lf 10000375941) (lf 10000375941)) (node (lf 105015777091735) (lf 137999715532836) (lf 105015777091735) (lf 105015777091735)) (node (lf 6241820749) (lf 1107994367903793222) (lf 6241820749) (lf 6241820749)) (lf 3211591)) (node (node (lf 11745353871) (lf 9150503881753393463326) (lf 11745353871) (lf 11745353871)) (node (lf 4362592287) (lf 118757658394704) (lf 4362592287) (lf 4362592287)) (lf 7986798631) (lf 13087522846)) (node (node (lf 15033958558) (lf 918833285265195060) (lf 15033958558) (lf 15033958558)) (node (lf 48933166964805) (lf 738667310071709708) (lf 48933166964805) (lf 48933166964805)) (lf 136905775440055) (lf 918828892922937388)) (node (node (lf 59926672416781) (lf 747682759421771784) (lf 59926672416781) (lf 59926672416781)) (node (lf 65426915254343) (lf 972867685371740196) (lf 65426915254343) (lf 65426915254343)) (lf 2040033) (lf 94568603549726))) (node (node (node (lf 4765048839) (lf 123158724870216) (lf 4765048839) (lf 4765048839)) (node (lf 106115288719529) (lf 137999850242086) (lf 106115288719529) (lf 106115288719529)) (lf 17114587351) (lf 3490135)) (node (node (lf 1220629) (lf 9371810772940340330536) (lf 1220629) (lf 1220629)) (node (lf 1581121) (lf 5534653800828964536328) (lf 1581121) (lf 1581121)) (lf 1117019166727536808) (lf 13087801408)) (node (node (lf 99517413499013) (lf 963875879145553984) (lf 99517413499013) (lf 99517413499013)) (node (lf 119310502109321) (lf 891790796242944014) (lf 119310502109321) (lf 119310502109321)) (lf 1693419988264583256) (lf 1144021519413788718)) (node (node (lf 855780147877691534) (lf 85221278859272) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 9076798002144061472918) (lf 972868784883367974) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3178765) (lf 105564391079976)))) (node (node (node (node (lf 548871) (lf 98967723868206) (lf 548871) (lf 548871)) (node (lf 64324987297813) (lf 891797947900542990) (lf 64324987297813) (lf 64324987297813)) (node (lf 136354006221000) (lf 135247849947184) (lf 136354006221000) (lf 136354006221000)) (lf 3211559)) (node (node (lf 13490266249) (lf 16912449620) (lf 13490266249) (lf 13490266249)) (node (lf 1548459) (lf 16845832272) (lf 1548459) (lf 1548459)) (lf 1892581) (lf 3309933)) (node (node (lf 118209782145159) (lf 1144008871808450604) (lf 118209782145159) (lf 118209782145159)) (node (lf 55531042086981) (lf 101164196954120) (lf 55531042086981) (lf 55531042086981)) (lf 2007157) (lf 16912449603)) (node (node (lf 8486322024707295297670) (lf 1117002666804412488) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 120960038027404) (lf 882786896194338836) (lf 120960038027404) (lf 120960038027404)) (lf 2089211) (lf 1144019869408149568))) (node (node (node (lf 872488965) (lf 12080283700) (lf 872488965) (lf 872488965)) (node (lf 9002839869819446395028) (lf 137998642298900) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 2056415) (lf 891820485607211076) (lf 2056415) (lf 2056415)) (lf 3408193)) (node (node (lf 1171471) (lf 7084360459103108497438) (lf 1171471) (lf 1171471)) (node (lf 4094074925) (lf 138001863524420) (lf 4094074925) (lf 4094074925)) (lf 6778560549) (lf 3391869)) (node (node (lf 1269899) (lf 1144009971320078382) (lf 1269899) (lf 1269899)) (node (lf 98531217785703672605851654) (lf 74774039101448) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 1135043461982748852) (lf 1144021518340046878)) (node (node (lf 828755251310133384) (lf 1144052852273938510) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 102158438002440724053245970) (lf 1107967979624955926) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (lf 17114833121) (lf 138551552344142))) (node (node (node (lf 13221666949) (lf 112163071557696) (lf 13221666949) (lf 13221666949)) (node (lf 135801968418983) (lf 90170356006948) (lf 135801968418983) (lf 135801968418983)) (node (lf 16980353229) (lf 118754504278096) (lf 16980353229) (lf 16980353229)) (lf 3391821)) (node (node (lf 9597722761) (lf 1144001175227056158) (lf 9597722761) (lf 9597722761)) (node (lf 8523341879) (lf 10402775120) (lf 8523341879) (lf 8523341879)) (lf 1892519) (lf 11544059948)) (node (node (lf 1351843) (lf 1135006070466052148) (lf 1351843) (lf 1351843)) (node (lf 48933166964745) (lf 7969876222341210996748) (lf 48933166964745) (lf 48933166964745)) (lf 135805995245751) (lf 1116987276527599660)) (node (node (lf 103365704237220) (lf 138001058430984) (lf 103365704237220) (lf 103365704237220)) (node (lf 103367511432038939215151174) (lf 1107975676206120996) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3187075) (lf 105563719991326))) (node (node (node (lf 13355786375) (lf 13690847308) (lf 13355786375) (lf 13355786375)) (node (lf 136901614280873) (lf 16845832240) (lf 136901614280873) (lf 136901614280873)) (lf 1843297) (lf 3391835)) (node (node (lf 12080816274) (lf 9150485872852442087464) (lf 12080816274) (lf 12080816274)) (node (lf 1441187619047702576) (lf 639585919246123016) (lf 1441187619047702576) (lf 1441187619047702576)) (lf 68726792429613) (lf 1335374)) (node (node (lf 8412526040113757855906) (lf 1008911876090396736) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 5302231115) (lf 972878684111962126) (lf 5302231115) (lf 5302231115)) (lf 16712130805) (lf 1008905283517022260)) (node (node (lf 104465350049934) (lf 698140415009931276) (lf 104465350049934) (lf 104465350049934)) (node (lf 66526963769431) (lf 107764488110128) (lf 66526963769431) (lf 66526963769431)) (lf 3211535) (lf 123156577386536)))) (node (node (node (node (lf 1204357) (lf 11677581358) (lf 1204357) (lf 1204357)) (node (lf 134702322573477) (lf 85221681496078) (lf 134702322573477) (lf 134702322573477)) (node (lf 761939) (lf 108863999836230) (lf 761939) (lf 761939)) (lf 3178801)) (node (node (lf 9597722763) (lf 138552827412566) (lf 9597722763) (lf 9597722763)) (node (lf 1564843) (lf 16845832302) (lf 1564843) (lf 1564843)) (lf 1990887) (lf 3309935)) (node (node (lf 963870385950048390) (lf 9150404811357684154414) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 97926681115941660810297348) (lf 882806691161735176) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 66528305913909) (lf 17047249022)) (node (node (lf 26940786663433) (lf 1135019264605536332) (lf 26940786663433) (lf 26940786663433)) (node (lf 44535523106831) (lf 828752501456273430) (lf 44535523106831) (lf 44535523106831)) (lf 14020088513050675347548) (lf 1117002669690388552))) (node (node (node (lf 2483134469) (lf 138550545711156) (lf 2483134469) (lf 2483134469)) (node (lf 65424633159703) (lf 882790749182656534) (lf 65424633159703) (lf 65424633159703)) (node (lf 1728667) (lf 972885278900027460) (lf 1728667) (lf 1728667)) (lf 3547567)) (node (node (lf 43433863667727) (lf 9150395795362336374814) (lf 43433863667727) (lf 43433863667727)) (node (lf 12953559213) (lf 972886381565771846) (lf 12953559213) (lf 12953559213)) (lf 16443547845) (lf 3359103)) (node (node (lf 10551960982613777399822) (lf 7896026217641687826484) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 127008023044231) (lf 972852293685411848) (lf 127008023044231) (lf 127008023044231)) (lf 69827109511255) (lf 107213658636328)) (node (node (lf 11611234443) (lf 1135043453861691476) (lf 11611234443) (lf 11611234443)) (node (lf 48933972254741) (lf 101166076002340) (lf 48933972254741) (lf 48933972254741)) (lf 17114800321) (lf 136352529055828))) (node (node (node (lf 1006706695) (lf 123158187999296) (lf 1006706695) (lf 1006706695)) (node (lf 9076653869361651925158) (lf 91269867372582) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 8523620447) (lf 135247849947216) (lf 8523620447) (lf 8523620447)) (lf 3342673)) (node (node (lf 9530605704) (lf 6420241649148895789096) (lf 9530605704) (lf 9530605704)) (node (lf 12953575607) (lf 118757658558552) (lf 12953575607) (lf 12953575607)) (lf 1892553) (lf 12080021539)) (node (node (lf 88253503491431971867082756) (lf 864791189248278582) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 48933703852041) (lf 972854492574449676) (lf 48933703852041) (lf 48933703852041)) (lf 135805189939383) (lf 864786796906020910)) (node (node (lf 103365704188044) (lf 891787497707888648) (lf 103365704188044) (lf 103365704188044)) (node (lf 119311441649815) (lf 101166210220070) (lf 119311441649815) (lf 119311441649815)) (lf 3416479) (lf 10603888670))) (node (node (node (lf 11208417415) (lf 136353133035596) (lf 11208417415) (lf 11208417415)) (node (lf 1116998273120780456) (lf 138001997414448) (lf 1116998273120780456) (lf 1116998273120780456)) (lf 1585320401457348688) (lf 3375457)) (node (node (lf 2080563219) (lf 9298077839840896450600) (lf 2080563219) (lf 2080563219)) (node (lf 1581245) (lf 7305577260705321746440) (lf 1581245) (lf 1581245)) (lf 69826438324303) (lf 688195)) (node (node (lf 30239724216359) (lf 8265105220901695832128) (lf 30239724216359) (lf 30239724216359)) (node (lf 1053954476615417994) (lf 7969885230639977381902) (lf 1053954476615417994) (lf 1053954476615417994)) (lf 16712130745) (lf 864791194952532022)) (node (node (lf 35737416622121) (lf 101165472776204) (lf 35737416622121) (lf 35737416622121)) (node (lf 66526963769429) (lf 12348915760) (lf 66526963769429) (lf 66526963769429)) (lf 3490073) (lf 95669054717996)))) (node (node (node (node (lf 1335431) (lf 136351119769646) (lf 1335431) (lf 1335431)) (node (lf 101716973625493) (lf 85222083657748) (lf 101716973625493) (lf 101716973625493)) (node (lf 104576584825608356753915930) (lf 12348915792) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 3359031)) (node (node (lf 1207006484530044932) (lf 139653010145376) (lf 1207006484530044932) (lf 1207006484530044932)) (node (lf 1466523) (lf 1130512371275055172) (lf 1466523) (lf 1466523)) (lf 1990819) (lf 3252619)) (node (node (lf 5972877321) (lf 900815588220796974) (lf 5972877321) (lf 5972877321)) (node (lf 125907840311429) (lf 7305793433487435923464) (lf 125907840311429) (lf 125907840311429)) (lf 139104664576181) (lf 819744752982736926)) (node (node (lf 11342766245) (lf 9372062994310682837068) (lf 11342766245) (lf 11342766245)) (node (lf 53331750412365) (lf 82468741185558) (lf 53331750412365) (lf 53331750412365)) (lf 16980549821) (lf 112163272900684))) (node (node (node (lf 9463472261) (lf 12214452278) (lf 9463472261) (lf 9463472261)) (node (lf 11437512784544503480342) (lf 85222218383382) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 1810525) (lf 972886377069412422) (lf 1810525) (lf 1810525)) (lf 3260741)) (node (node (lf 10671480971) (lf 7527172388865490616350) (lf 10671480971) (lf 10671480971)) (node (lf 1135012671898681516) (lf 108862053924934) (lf 1135012671898681516) (lf 1135012671898681516)) (lf 7986864231) (lf 3539327)) (node (node (lf 8191210140077751713934) (lf 864790090139303988) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 8486466154191170060422) (lf 666609716033650700) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 69826975031351) (lf 819749701120606252)) (node (node (lf 15771984011) (lf 9372063005305799114848) (lf 15771984011) (lf 15771984011)) (node (lf 102762974726248130400632852) (lf 882795692287361060) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 2072825) (lf 1117015863829921888))) (node (node (node (lf 1543626759) (lf 112163608428616) (lf 1543626759) (lf 1543626759)) (node (lf 9076653868811560468630) (lf 1130511269750145062) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 8523604047) (lf 3424597)) (node (node (lf 14161191059) (lf 783718699776720936) (lf 14161191059) (lf 14161191059)) (node (lf 17114325175) (lf 138005084799084) (lf 17114325175) (lf 17114325175)) (lf 1876169) (lf 12214362166)) (node (node (lf 99517413531813) (lf 8265105215404137693238) (lf 99517413531813) (lf 99517413531813)) (node (lf 14564270279) (lf 738668409583337486) (lf 14564270279) (lf 14564270279)) (lf 9150697582724241866934) (lf 1008901984982138926)) (node (node (lf 61026184060943) (lf 137997836746760) (lf 61026184060943) (lf 61026184060943)) (node (lf 9076798002144061571270) (lf 972878685722574886) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3211529) (lf 138549069316126))) (node (node (node (lf 1122313) (lf 14362001486) (lf 1122313) (lf 1122313)) (node (lf 499739) (lf 10402758704) (lf 499739) (lf 499739)) (lf 15101305049) (lf 3514795)) (node (node (lf 5838921751) (lf 9297969755648862617644) (lf 5838921751) (lf 5838921751)) (node (lf 614467) (lf 828752500516749320) (lf 614467) (lf 614467)) (lf 13503516619794991923246) (lf 14362894422)) (node (node (lf 100617059377319) (lf 9298276011418640646208) (lf 100617059377319) (lf 100617059377319)) (node (lf 44535388872717) (lf 828744804740546580) (lf 44535388872717) (lf 44535388872717)) (lf 136905641107641) (lf 1135014320695902262)) (node (node (lf 3691421747) (lf 85221547048972) (lf 3691421747) (lf 3691421747)) (node (lf 6510288969) (lf 107757508788272) (lf 6510288969) (lf 6510288969)) (lf 3440927) (lf 112161729380396))))) (node (node (node (node (node (lf 90117) (lf 136350985551916) (lf 90117) (lf 90117)) (node (lf 16308953267) (lf 738675560569667598) (lf 16308953267) (lf 16308953267)) (node (lf 136903762043081) (lf 118753162035248) (lf 136903762043081) (lf 136903762043081)) (lf 3227941)) (node (node (lf 13490004103) (lf 14362001492) (lf 13490004103) (lf 13490004103)) (node (lf 94905178124558540946620442) (lf 138001864130628) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (lf 827459) (lf 3309923)) (node (node (lf 100615985488007) (lf 9371864818334892130348) (lf 100615985488007) (lf 100615985488007)) (node (lf 1728707) (lf 7231871349203642138632) (lf 1728707) (lf 1728707)) (lf 16577880275) (lf 16643981379)) (node (node (lf 8486322024707362447522) (lf 9298077857433082495048) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 121509793800333) (lf 972878684514615316) (lf 121509793800333) (lf 121509793800333)) (lf 1024123) (lf 963875884313002048))) (node (node (node (lf 1597587) (lf 109963242962996) (lf 1597587) (lf 1597587)) (node (lf 6936804533563976614036) (lf 1130522263658627092) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1810587) (lf 135252279214188) (lf 1810587) (lf 1810587)) (lf 3506491)) (node (node (lf 13758734477) (lf 6641602572536254922782) (lf 13758734477) (lf 13758734477)) (node (lf 4362575925) (lf 107762542280772) (lf 4362575925) (lf 4362575925)) (lf 7315693605) (lf 3187075)) (node (node (lf 253979) (lf 9371864819434403758126) (lf 253979) (lf 253979)) (node (lf 1026932878448541828) (lf 7969885227341442498568) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 9298276040563618513076) (lf 1116982328389730334)) (node (node (lf 12416524453) (lf 1117010363385823310) (lf 12416524453) (lf 12416524453)) (node (lf 1513262256791060552) (lf 82470754713622) (lf 1513262256791060552) (lf 1513262256791060552)) (lf 115457101795695841518534718) (lf 117660831105102))) (node (node (node (lf 11074117765) (lf 138550679928886) (lf 11074117765) (lf 11074117765)) (node (lf 101717107859607) (lf 101166076878884) (lf 101717107859607) (lf 101717107859607)) (node (lf 8389369941) (lf 972886378411655238) (lf 8389369941) (lf 8389369941)) (lf 3227975)) (node (node (lf 96217938911371) (lf 9371864810638310735902) (lf 96217938911371) (lf 96217938911371)) (node (lf 8523358271) (lf 138003205521488) (lf 8523358271) (lf 8523358271)) (lf 6912794663) (lf 11275624488)) (node (node (lf 303139) (lf 1116991671688085556) (lf 303139) (lf 303139)) (node (lf 40136939708425) (lf 7969732107153134878732) (lf 40136939708425) (lf 40136939708425)) (lf 136905775308983) (lf 918841537910636588)) (node (node (lf 59926403915789) (lf 85221278351368) (lf 59926403915789) (lf 59926403915789)) (node (lf 48934106488855) (lf 90167201890340) (lf 48934106488855) (lf 48934106488855)) (lf 2040001) (lf 95668115193886))) (node (node (node (lf 9597689991) (lf 136352864600136) (lf 9597689991) (lf 9597689991)) (node (lf 136902151184567) (lf 91269867880486) (lf 136902151184567) (lf 136902151184567)) (lf 14967038111) (lf 3539287)) (node (node (lf 5704687637) (lf 7527172394363048755240) (lf 5704687637) (lf 5704687637)) (node (lf 1441187619047702576) (lf 630578719991365640) (lf 1441187619047702576) (lf 1441187619047702576)) (lf 7449976939) (lf 13423108168)) (node (node (lf 125906229502117) (lf 1116998268757852224) (lf 125906229502117) (lf 125906229502117)) (node (lf 13490495625) (lf 972855590743572494) (lf 13490495625) (lf 13490495625)) (lf 206716307161176) (lf 819754099167117364)) (node (node (lf 104465350082726) (lf 137997836992520) (lf 104465350082726) (lf 104465350082726)) (node (lf 9076798001593970114710) (lf 1107976775717748774) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3195149) (lf 112161460944936)))) (node (node (node (node (lf 77978150488493595035746308) (lf 100067235512366) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11363716799950764785684) (lf 1130512367651176462) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 1117015867454570696) (lf 891820490707484740) (lf 1117015867454570696) (lf 1117015867454570696)) (lf 3227943)) (node (node (lf 900812293645844612) (lf 17046683732) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 1548443) (lf 12349300844) (lf 1548443) (lf 1548443)) (lf 1990885) (lf 3162479)) (node (node (lf 819742003734659206) (lf 9298167914032467279916) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 46734412128261) (lf 882780298319101960) (lf 46734412128261) (lf 46734412128261)) (lf 68727597867123) (lf 16913031292)) (node (node (lf 1384489) (lf 9150593976835685220424) (lf 1384489) (lf 1384489)) (node (lf 990904631520952460) (lf 891794095449096212) (lf 990904631520952460) (lf 990904631520952460)) (lf 2056435) (lf 918844288233209928))) (node (node (node (lf 1409359877) (lf 117659824472116) (lf 1409359877) (lf 1409359877)) (node (lf 9002857884217955877012) (lf 1130537656821645332) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1826971) (lf 972885277557784644) (lf 1826971) (lf 1826971)) (lf 3440961)) (node (node (lf 25840603750411) (lf 810734799580200990) (lf 25840603750411) (lf 25840603750411)) (node (lf 8389107765) (lf 108862053679174) (lf 8389107765) (lf 8389107765)) (lf 2007269) (lf 3416479)) (node (node (lf 1302559) (lf 1135002771931168814) (lf 1302559) (lf 1302559)) (node (lf 98531217821732469624815622) (lf 74774173319176) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 2023543) (lf 774711505823563816)) (node (node (lf 1400875) (lf 1008923970718318676) (lf 1400875) (lf 1400875)) (node (lf 16309215443) (lf 828753601907441700) (lf 16309215443) (lf 16309215443)) (lf 17114833089) (lf 139646433083459))) (node (node (node (lf 13221798021) (lf 12885540928) (lf 13221798021) (lf 13221798021)) (node (lf 135802505322663) (lf 137999715794980) (lf 135802505322663) (lf 135802505322663)) (node (lf 138553499295948) (lf 118754638495824) (lf 138553499295948) (lf 138553499295948)) (lf 3178833)) (node (node (lf 1171597) (lf 1116979577060229150) (lf 1171597) (lf 1171597)) (node (lf 4228243487) (lf 16845226064) (lf 4228243487) (lf 4228243487)) (lf 16577781927) (lf 13087637548)) (node (node (lf 1368227) (lf 1144013269855010868) (lf 1368227) (lf 1368227)) (node (lf 48933703852101) (lf 891789697402585100) (lf 48933703852101) (lf 48933703852101)) (lf 140204310323415) (lf 1144008874291871788)) (node (node (lf 95119165653132) (lf 882780298318929928) (lf 95119165653132) (lf 95119165653132)) (node (lf 103366625961301253300994070) (lf 972867686713983012) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (lf 3195139) (lf 109961766567966))) (node (node (node (lf 10134610055) (lf 13690896460) (lf 10134610055) (lf 10134610055)) (node (lf 136902151184553) (lf 107762541953072) (lf 136902151184553) (lf 136902151184553)) (lf 12986944728738600517712) (lf 3440987)) (node (node (lf 98966046916740) (lf 9298059825442386935848) (lf 98966046916740) (lf 98966046916740)) (node (lf 175926223028272) (lf 7969633025762309292040) (lf 175926223028272) (lf 175926223028272)) (lf 59930162339885) (lf 639043)) (node (node (lf 8412490009117514285188) (lf 1116998268757901376) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 15772262603) (lf 101164600115214) (lf 15772262603) (lf 15772262603)) (lf 2040055) (lf 1116991674574110772)) (node (node (lf 855780147877691534) (lf 738675560435449868) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 6510288983) (lf 108863999754288) (lf 6510288983) (lf 6510288983)) (lf 3244303) (lf 136350717116456)))) (node (node (node (node (lf 1335429) (lf 11677630510) (lf 1335429) (lf 1335429)) (node (lf 134702322573461) (lf 85221681512462) (lf 134702322573461) (lf 134702322573461)) (node (lf 1007709) (lf 972886383511928902) (lf 1007709) (lf 1007709)) (lf 3211569)) (node (node (lf 7453250302387237781643) (lf 139652339056726) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1564827) (lf 138005085356148) (lf 1564827) (lf 1564827)) (lf 1892547) (lf 3342703)) (node (node (lf 963870386419851398) (lf 9150449847353957941294) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 125907840344261) (lf 101164197216264) (lf 125907840344261) (lf 125907840344261)) (lf 68727329169461) (lf 774708756708950046)) (node (node (lf 26940786647049) (lf 1144026463994495052) (lf 26940786647049) (lf 26940786647049)) (node (lf 61028331806735) (lf 738672807629848598) (lf 61028331806735) (lf 61028331806735)) (lf 14020088513050675216444) (lf 1117002671837872200))) (node (node (node (lf 4630618117) (lf 139650057355316) (lf 4630618117) (lf 4630618117)) (node (lf 11437260579116744491030) (lf 82468741013526) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 2056395) (lf 972885279034245188) (lf 2056395) (lf 2056395)) (lf 3178821)) (node (node (lf 9961448981879698046982) (lf 9297969747952281223198) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 12685058221) (lf 1130522267014070342) (lf 12685058221) (lf 12685058221)) (lf 16443547813) (lf 3383707)) (node (node (lf 10671546511) (lf 9150404814656219037748) (lf 10671546511) (lf 10671546511)) (node (lf 1035945575462789314) (lf 9002983960264349253640) (lf 1035945575462789314) (lf 1035945575462789314)) (lf 69827109511223) (lf 107213658685480)) (node (node (lf 15772000427) (lf 1144050653250650196) (lf 15772000427) (lf 15772000427)) (node (lf 64327135043605) (lf 90165322580004) (lf 64327135043605) (lf 64327135043605)) (lf 2089185) (lf 138549404860500))) (node (node (node (lf 1543577607) (lf 136352327729216) (lf 1543577607) (lf 1543577607)) (node (lf 9076653869361651925142) (lf 137999849750566) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6510338079) (lf 118754638659672) (lf 6510338079) (lf 6510338079)) (lf 3293523)) (node (node (lf 1204243) (lf 7527046293573482151976) (lf 1204243) (lf 1204243)) (node (lf 12953575599) (lf 138003205685336) (lf 12953575599) (lf 12953575599)) (lf 1892521) (lf 12080930868)) (node (node (lf 88255274378863047984037892) (lf 8265006136212335362102) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 119310502125765) (lf 1107962482066817036) (lf 119310502125765) (lf 119310502125765)) (lf 9372063017957968363734) (lf 900815593925050414)) (node (node (lf 1433647) (lf 891797947497889800) (lf 1433647) (lf 1433647)) (node (lf 135804250415255) (lf 91264834207782) (lf 135804250415255) (lf 135804250415255)) (lf 3449251) (lf 117658348077086))) (node (node (node (lf 13355901063) (lf 138552156323916) (lf 13355901063) (lf 13355901063)) (node (lf 1116998273120764072) (lf 10402529328) (lf 1116998273120764072) (lf 1116998273120764072)) (lf 1585320401457315920) (lf 3408225)) (node (node (lf 2080563207) (lf 1116985074618368040) (lf 2080563207) (lf 2080563207)) (node (lf 1581241) (lf 666607517010395144) (lf 1581241) (lf 1581241)) (lf 69826438291535) (lf 1597524)) (node (node (lf 88859811084653856798556166) (lf 9150548936441364922432) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1679437) (lf 972855590743834638) (lf 1679437) (lf 1679437)) (lf 2040053) (lf 900827140072210486)) (node (node (lf 35737416605737) (lf 882790748511567884) (lf 35737416605737) (lf 35737416605737)) (node (lf 6510288981) (lf 12348932144) (lf 6510288981) (lf 6510288981)) (lf 3522841) (lf 98967589650476)))) (node (node (node (node (lf 1597575) (lf 138550143057966) (lf 1597575) (lf 1597575)) (node (lf 134702591025317) (lf 138001058529300) (lf 134702591025317) (lf 134702591025317)) (node (lf 1827037) (lf 12348932176) (lf 1827037) (lf 1827037)) (lf 3408183)) (node (node (lf 11610988683) (lf 138555109113976) (lf 11610988683) (lf 11610988683)) (node (lf 2056371) (lf 107762542051396) (lf 2056371) (lf 2056371)) (lf 8929278100447367282850) (lf 3309943)) (node (node (lf 5972860937) (lf 918829986730311726) (lf 5972860937) (lf 5972860937)) (node (lf 1026932878649893058) (lf 882780299124572168) (lf 1026932878649893058) (lf 1026932878649893058)) (lf 139104933028021) (lf 864780749256523806)) (node (node (lf 101716168335497) (lf 9372081008709192351820) (lf 101716168335497) (lf 101716168335497)) (node (lf 53331750412361) (lf 101165136740374) (lf 53331750412361) (lf 53331750412361)) (lf 1139548161054572732) (lf 112163272949836))) (node (node (node (lf 10000343173) (lf 12214501430) (lf 10000343173) (lf 10000343173)) (node (lf 101717107957927) (lf 137998776516630) (lf 101717107957927) (lf 101717107957927)) (node (lf 6510321749) (lf 108858899562566) (lf 6510321749) (lf 6510321749)) (lf 3293509)) (node (node (lf 11745222795) (lf 900806792530427934) (lf 11745222795) (lf 11745222795)) (node (lf 1564735) (lf 138001997742150) (lf 1564735) (lf 1564735)) (lf 7449927751) (lf 13086916643)) (node (node (lf 1581215) (lf 7896071253637961613364) (lf 1581215) (lf 1581215)) (node (lf 1035945575395639430) (lf 7969660049559096819724) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 113038991888536552793096246) (lf 864785697394393132)) (node (node (lf 1417261) (lf 698134917183275016) (lf 1417261) (lf 1417261)) (node (lf 102762974708232082422267924) (lf 891802891542118436) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (lf 16980582593) (lf 1135043456478969976))) (node (node (node (lf 2617368583) (lf 13422411848) (lf 2617368583) (lf 2617368583)) (node (lf 106115288719541) (lf 1130512369261789222) (lf 106115288719541) (lf 106115288719541)) (lf 6375989279) (lf 3490133)) (node (node (lf 12013723795) (lf 9150368779262130241576) (lf 12013723795) (lf 12013723795)) (node (lf 12819226783) (lf 135250333057132) (lf 12819226783) (lf 12819226783)) (lf 2040009) (lf 13087719478)) (node (node (lf 95119098552453) (lf 9150593966940080570422) (lf 95119098552453) (lf 95119098552453)) (node (lf 119310502125705) (lf 7969732108252646506510) (lf 119310502125705) (lf 119310502125705)) (lf 9372063017957162926262) (lf 1116988376039227438)) (node (node (lf 61026049810447) (lf 972852292208517128) (lf 61026049810447) (lf 61026049810447)) (node (lf 8191327264458147414166) (lf 7969876236634862157862) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3227913) (lf 139648580960286))) (node (node (node (lf 4899020807) (lf 15033172046) (lf 4899020807) (lf 4899020807)) (node (lf 1007677) (lf 16845209648) (lf 1007677) (lf 1007677)) (lf 1843421) (lf 3539297)) (node (node (lf 47832447049751) (lf 8264961094718503436332) (lf 47832447049751) (lf 47832447049751)) (node (lf 680003) (lf 7231862342004387381256) (lf 680003) (lf 680003)) (lf 7986913395) (lf 15033720928)) (node (node (lf 127005338443943) (lf 9372062987713613070400) (lf 127005338443943) (lf 127005338443943)) (node (lf 59928820162573) (lf 675621313334919188) (lf 59928820162573) (lf 59928820162573)) (lf 2040025) (lf 1144021519950659638)) (node (node (lf 12282405043) (lf 137998105182220) (lf 12282405043) (lf 12282405043)) (node (lf 8120967257) (lf 972885277557686320) (lf 8120967257) (lf 8120967257)) (lf 3490079) (lf 11543363628))))) (node (node (node (node (node (lf 286725) (lf 138550008840236) (lf 286725) (lf 286725)) (node (lf 8929043885775664726162) (lf 747682759824424974) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 123159866687688) (lf 118754504278064) (lf 123159866687688) (lf 123159866687688)) (lf 3309861)) (node (node (lf 11342520453) (lf 15033172052) (lf 11342520453) (lf 11342520453)) (node (lf 1564861) (lf 108864000450630) (lf 1564861) (lf 1564861)) (lf 843843) (lf 3195245)) (node (node (lf 118208171532423) (lf 963864884029276204) (lf 118208171532423) (lf 118208171532423)) (node (lf 1613893) (lf 747672310303211528) (lf 1613893) (lf 1613893)) (lf 16577880243) (lf 16644595832)) (node (node (lf 8486285992611741450374) (lf 9371864833728054919240) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 120960038027460) (lf 101165002768404) (lf 120960038027460) (lf 120960038027460)) (lf 1040507) (lf 1116998271643877440))) (node (node (node (lf 7158066364012550996100) (lf 112162266251316) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 9002857885867424759972) (lf 85222084149268) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1827027) (lf 891820483728162884) (lf 1827027) (lf 1827027)) (lf 3350935)) (node (node (lf 112711552835717) (lf 7527046288075924013086) (lf 112711552835717) (lf 112711552835717)) (node (lf 4362575917) (lf 138001863508036) (lf 4362575917) (lf 4362575917)) (lf 7852564549) (lf 3219847)) (node (node (lf 1302683) (lf 95663149400110) (lf 1302683) (lf 1302683)) (node (lf 1630279) (lf 891787500392595464) (lf 1630279) (lf 1630279)) (lf 1135043461982863540) (lf 1135014319085289502)) (node (node (lf 11342749833) (lf 1135024762163740750) (lf 11342749833) (lf 11342749833)) (node (lf 1728595) (lf 1098960780235767830) (lf 1728595) (lf 1728595)) (lf 1148555360443547838) (lf 136350381572174))) (node (node (node (lf 13221601413) (lf 139650191573046) (lf 13221601413) (lf 13221601413)) (node (lf 135802102669479) (lf 138001058660388) (lf 135802102669479) (lf 135802102669479)) (node (lf 8389369933) (lf 972886378545872966) (lf 8389369933) (lf 8389369933)) (lf 3293511)) (node (node (lf 96217938911367) (lf 963857187447881758) (lf 96217938911367) (lf 96217938911367)) (node (lf 4228309039) (lf 10402758736) (lf 4228309039) (lf 4228309039)) (lf 2023655) (lf 13087604776)) (node (node (lf 319523) (lf 1135006070466002996) (lf 319523) (lf 319523)) (node (lf 48933703852103) (lf 101164465389580) (lf 48933703852103) (lf 48933703852103)) (lf 140204310421719) (lf 107213927071788)) (node (node (lf 95119232770189) (lf 137997836484616) (lf 95119232770189) (lf 95119232770189)) (node (lf 65426915254295) (lf 90167336108068) (lf 65426915254295) (lf 65426915254295)) (lf 1144052860462039232) (lf 98966650126366))) (node (node (node (lf 10134560903) (lf 138551887888456) (lf 10134560903) (lf 10134560903)) (node (lf 136901614297257) (lf 137999850258470) (lf 136901614297257) (lf 136901614297257)) (lf 17114587295) (lf 3211609)) (node (node (lf 98966046916740) (lf 900812289685913640) (lf 98966046916740) (lf 98966046916740)) (node (lf 1441187619047702576) (lf 7969624018563054534664) (lf 1441187619047702576) (lf 1441187619047702576)) (lf 137454725709994) (lf 13423370312)) (node (node (lf 125906229436549) (lf 1144019866924728384) (lf 125906229436549) (lf 125906229436549)) (node (lf 14564270217) (lf 891813890819145742) (lf 14564270217) (lf 14564270217)) (lf 206716307144792) (lf 864790095440904244)) (node (node (lf 96218677297294) (lf 1107970729612066824) (lf 96218677297294) (lf 96218677297294)) (node (lf 1777753) (lf 972868786359828518) (lf 1777753) (lf 1777753)) (lf 3244301) (lf 11274928168)))) (node (node (node (node (lf 1106053) (lf 105564793733166) (lf 1106053) (lf 1106053)) (node (lf 101716973740197) (lf 85221681266702) (lf 101716973740197) (lf 101716973740197)) (node (lf 136354476007624) (lf 107764488208452) (lf 136354476007624) (lf 136354476007624)) (lf 3309863)) (node (node (lf 1138699) (lf 123159664394326) (lf 1138699) (lf 1138699)) (node (lf 2056381) (lf 16845832300) (lf 2056381) (lf 2056381)) (lf 1876163) (lf 3244399)) (node (node (lf 963857191810515078) (lf 7527082325669036064814) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 97926090784102505085681668) (lf 74772159791112) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 68727597867093) (lf 17046986878)) (node (node (lf 26940786663461) (lf 112155823816780) (lf 26940786663461) (lf 26940786663461)) (node (lf 120960037978252) (lf 972858889278717972) (lf 120960037978252) (lf 120960037978252)) (lf 2056427) (lf 109964249645128))) (node (node (node (lf 2483101701) (lf 123157382692916) (lf 2483101701) (lf 2483101701)) (node (lf 9002857885867424645268) (lf 738675561106538518) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1728715) (lf 107759387934788) (lf 1728715) (lf 1728715)) (lf 3506497)) (node (node (lf 43432789794827) (lf 810734799982854174) (lf 43432789794827) (lf 43432789794827)) (node (lf 8389107757) (lf 138001997496390) (lf 8389107757) (lf 8389107757)) (lf 1876165) (lf 3441021)) (node (node (lf 10551960965571011592206) (lf 9372062977818008420398) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 98531217821735768159698950) (lf 1098953083654373384) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 69827109511283) (lf 900827139132686376)) (node (node (lf 3154485291) (lf 1117010363385823316) (lf 3154485291) (lf 3154485291)) (node (lf 14430134419) (lf 747687703466000420) (lf 14430134419) (lf 14430134419)) (lf 2089209) (lf 139651063988302))) (node (node (node (lf 7231862348606289805445) (lf 12885590080) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 135801968320663) (lf 90170356236324) (lf 135801968320663) (lf 135801968320663)) (node (lf 6510338135) (lf 1098997064119550032) (lf 6510338135) (lf 6510338135)) (lf 3211601)) (node (node (lf 1171593) (lf 1134993975838146590) (lf 1171593) (lf 1171593)) (node (lf 8523341871) (lf 138005084799056) (lf 8523341871) (lf 8523341871)) (lf 15503777959) (lf 11678277678)) (node (node (lf 1400995) (lf 9150548929844295155764) (lf 1400995) (lf 1400995)) (node (lf 44535120437257) (lf 7969885229540465754124) (lf 44535120437257) (lf 44535120437257)) (lf 140204310323383) (lf 1144021519279570988)) (node (node (lf 103365704237196) (lf 882790748243132424) (lf 103365704237196) (lf 103365704237196)) (node (lf 103367511432038939215151126) (lf 972867686848200740) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3293443) (lf 112160789856286))) (node (node (node (lf 11208351879) (lf 117661435084876) (lf 11208351879) (lf 11208351879)) (node (lf 1116998273120780468) (lf 138001863180336) (lf 1116998273120780468) (lf 1116998273120780468)) (lf 12986944728738600517712) (lf 3539291)) (node (node (lf 12080816260) (lf 918826688598081576) (lf 12080816260) (lf 12080816260)) (node (lf 175926223011888) (lf 828743704423596040) (lf 175926223011888) (lf 175926223011888)) (lf 68726792233005) (lf 1597518)) (node (node (lf 8412526037914533249156) (lf 1135012667535818816) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 13758980235) (lf 7969876223440722624526) (lf 13758980235) (lf 13758980235)) (lf 16712130745) (lf 1135006073083625524)) (node (node (lf 26941189365801) (lf 747682759690207244) (lf 26941189365801) (lf 26941189365801)) (node (lf 5973401673) (lf 12348686384) (lf 5973401673) (lf 5973401673)) (lf 3326223) (lf 138549740404776)))) (node (node (node (node (lf 1597573) (lf 117659421818926) (lf 1597573) (lf 1597573)) (node (lf 103916265447589) (lf 137998239645710) (lf 103916265447589) (lf 103916265447589)) (node (lf 761883) (lf 108864000081990) (lf 761883) (lf 761883)) (lf 3244337)) (node (node (lf 9887797121270128132100) (lf 136354475212896) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 2056383) (lf 891820483057057819) (lf 2056383) (lf 2056383)) (lf 1892515) (lf 3228021)) (node (node (lf 1543675913) (lf 9371810776238875213870) (lf 1543675913) (lf 1543675913)) (node (lf 112713432342661) (lf 972878683709308936) (lf 112713432342661) (lf 112713432342661)) (lf 112434528969722038816768052) (lf 783715955963707422)) (node (node (lf 101716168335525) (lf 1135019264605585484) (lf 101716168335525) (lf 101716168335525)) (node (lf 61028197556239) (lf 747680006884605974) (lf 61028197556239) (lf 61028197556239)) (lf 14020088513050138345532) (lf 1135017070347386952))) (node (node (node (lf 4630683653) (lf 105565330604086) (lf 4630683653) (lf 4630683653)) (node (lf 11437512784544503578646) (lf 82471627128854) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1663131) (lf 9002983993249698086980) (lf 1663131) (lf 1663131)) (lf 3195205)) (node (node (lf 9961593105863866925062) (lf 7527091324072197799966) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 16980091061) (lf 108862053908550) (lf 16980091061) (lf 16980091061)) (lf 15369543845) (lf 3441023)) (node (node (lf 12819095703) (lf 9297978767246163886132) (lf 12819095703) (lf 12819095703)) (node (lf 963880284776317062) (lf 1107960283043561480) (lf 963880284776317062) (lf 963880284776317062)) (lf 66528440148023) (lf 783720904101576748)) (node (node (lf 11745452171) (lf 9150593984532266614870) (lf 11745452171) (lf 11745452171)) (node (lf 102762974726248130400632900) (lf 972867685371478052) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 2089153) (lf 138551552344148))) (node (node (node (lf 2617319431) (lf 138551351017536) (lf 2617319431) (lf 2617319431)) (node (lf 9076626847213796245654) (lf 138001058676774) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 8523604055) (lf 1108004263508672600) (lf 8523604055) (lf 8523604055)) (lf 3342675)) (node (node (lf 1543675923) (lf 6715398561528040243240) (lf 1543675923) (lf 1543675923)) (node (lf 12819292335) (lf 16845226092) (lf 12819292335) (lf 12819292335)) (lf 16711999689) (lf 13087703092)) (node (node (lf 88255274414891845003001860) (lf 918834384776822838) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 13490512069) (lf 675618014800035854) (lf 13490512069) (lf 13490512069)) (lf 9372063017957968363702) (lf 900827139535339566)) (node (node (lf 26941189316623) (lf 1130512367248523272) (lf 26941189316623) (lf 26941189316623)) (node (lf 135804116164759) (lf 972868784883105830) (lf 135804116164759) (lf 135804116164759)) (lf 3547567) (lf 123155906297886))) (node (node (node (lf 13356032135) (lf 139651667968076) (lf 13356032135) (lf 13356032135)) (node (lf 516157) (lf 16844980272) (lf 516157) (lf 516157)) (lf 1585320401323098192) (lf 3440993)) (node (node (lf 3691241495) (lf 7527055302971760164908) (lf 3691241495) (lf 3691241495)) (node (lf 565315) (lf 828744803935240200) (lf 565315) (lf 565315)) (lf 69826438094895) (lf 14362632278)) (node (node (lf 88859811120682653817520134) (lf 9371909865326282195008) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 59928551710789) (lf 972855592220295182) (lf 59928551710789) (lf 59928551710789)) (lf 16712114393) (lf 963870386754863158)) (node (node (lf 1369121227842879528) (lf 1130511268005314572) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 5973385289) (lf 134152767569968) (lf 5973385289) (lf 5973385289)) (lf 3359007) (lf 100067101294636)))) (node (node (node (node (lf 1204363) (lf 139649654702126) (lf 1204363) (lf 1204363)) (node (lf 134702591025301) (lf 882790749048438804) (lf 134702591025301) (lf 134702591025301)) (node (lf 1810643) (lf 118759604731992) (lf 1810643) (lf 1810643)) (lf 3424567)) (node (node (lf 13758472331) (lf 139654620758136) (lf 13758472331) (lf 13758472331)) (node (lf 1400987) (lf 138001863278660) (lf 1400987) (lf 1400987)) (lf 1876069) (lf 3424633)) (node (node (lf 153937533648916) (lf 918829987132964910) (lf 153937533648916) (lf 153937533648916)) (node (lf 918844288368394372) (lf 7969876220142187741192) (lf 918844288368394372) (lf 918844288368394372)) (lf 136905641205941) (lf 878307491057238046)) (node (node (lf 12416524455) (lf 117653516222542) (lf 12416524455) (lf 12416524455)) (node (lf 53331750395977) (lf 972878684648833046) (lf 53331750395977) (lf 53331750395977)) (lf 2089087) (lf 1117004870861127756))) (node (node (node (lf 11074084997) (lf 117659958689846) (lf 11074084997) (lf 11074084997)) (node (lf 135802102669491) (lf 747687708499165220) (lf 135802102669491) (lf 135802102669491)) (node (lf 6510321741) (lf 108859033780294) (lf 6510321741) (lf 6510321741)) (lf 3342661)) (node (node (lf 10671480967) (lf 918821190637289502) (lf 10671480967) (lf 10671480967)) (node (lf 4362592311) (lf 1130537660177088582) (lf 4362592311) (lf 4362592311)) (lf 7449927719) (lf 10940039198)) (node (node (lf 1843359) (lf 9150449850652492824628) (lf 1843359) (lf 1843359)) (node (lf 1646665) (lf 828744804203675660) (lf 1646665) (lf 1646665)) (lf 136905775538359) (lf 900814494413422636)) (node (node (lf 26941055082509) (lf 698140414741495816) (lf 26941055082509) (lf 26941055082509)) (node (lf 102762974726248130400518164) (lf 7969885242734605287460) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 2072801) (lf 1144050655733727352))) (node (node (node (lf 4764852231) (lf 13422461000) (lf 4764852231) (lf 4764852231)) (node (lf 101717107974313) (lf 137999850012710) (lf 101717107974313) (lf 101717107974313)) (lf 8523603999) (lf 3359063)) (node (node (lf 14161207443) (lf 9297942731852075089960) (lf 14161207443) (lf 14161207443)) (node (lf 17114325167) (lf 138005219033196) (lf 17114325167) (lf 17114325167)) (lf 2039977) (lf 12886237248)) (node (node (lf 99517145063557) (lf 9371954895824997842998) (lf 99517145063557) (lf 99517145063557)) (node (lf 13490512009) (lf 738668411596603406) (lf 13490512009) (lf 13490512009)) (lf 2039929) (lf 1135014320159031342)) (node (node (lf 61026049777679) (lf 85221278842888) (lf 61026049777679) (lf 61026049777679)) (node (lf 9076798002144061571222) (lf 891803991053746214) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3293449) (lf 94569274638376))) (node (node (node (lf 4899020805) (lf 16643981390) (lf 4899020805) (lf 4899020805)) (node (lf 516147) (lf 16845226032) (lf 516147) (lf 516147)) (lf 1843417) (lf 3162467)) (node (node (lf 100615985488019) (lf 8265006130714777223212) (lf 100615985488019) (lf 100615985488019)) (node (lf 1614019) (lf 738665111048454152) (lf 1614019) (lf 1614019)) (lf 7986896979) (lf 15033172035)) (node (node (lf 100617059360903) (lf 918844280381472840) (lf 100617059360903) (lf 100617059360903)) (node (lf 59928551661581) (lf 738671708118220820) (lf 59928551661581) (lf 59928551661581)) (lf 2039993) (lf 900825489529700416)) (node (node (lf 12148170899) (lf 85221547278348) (lf 12148170899) (lf 12148170899)) (node (lf 8120901705) (lf 108857020432432) (lf 8120901705) (lf 8120901705)) (lf 3522847) (lf 11543412780))))) (node (node (node (node (node (lf 548869) (lf 139649520484396) (lf 548869) (lf 548869)) (node (lf 1482805) (lf 1130511268139532302) (lf 1482805) (lf 1482805)) (node (lf 136354476007638) (lf 118754638495792) (lf 136354476007638) (lf 136354476007638)) (lf 3162407)) (node (node (lf 13490004101) (lf 16643981396) (lf 13490004101) (lf 13490004101)) (node (lf 1548467) (lf 138001998348358) (lf 1548467) (lf 1548467)) (lf 106994141370981130044981282) (lf 3244397)) (node (node (lf 118209782210711) (lf 1116987273641574444) (lf 118209782210711) (lf 118209782210711)) (node (lf 46734412161093) (lf 7969741112153366380552) (lf 46734412161093) (lf 46734412161093)) (lf 9224480056519836713138) (lf 16912769148)) (node (node (lf 8486322021408760414342) (lf 1008916274136907848) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 112713499443340) (lf 7305793440084505690132) (lf 112713499443340) (lf 112713499443340)) (lf 2072827) (lf 1135012670153392192))) (node (node (node (lf 1089541) (lf 12080234548) (lf 1089541) (lf 1089541)) (node (lf 9002857885867424759956) (lf 137998642282516) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1827019) (lf 7969885260326791331908) (lf 1827019) (lf 1827019)) (lf 3375425)) (node (node (lf 918828891447050372) (lf 6715425577628246376478) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 8389140541) (lf 107762542297156) (lf 8389140541) (lf 8389140541)) (lf 7852564517) (lf 3375485)) (node (node (lf 1269907) (lf 963865983540903982) (lf 1269907) (lf 1269907)) (node (lf 98531217821735768226848834) (lf 972852292208951304) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (lf 1117027414004498612) (lf 1144003926154002462)) (node (node (lf 12416524425) (lf 1144050653250650190) (lf 12416524425) (lf 12416524425)) (node (lf 5839167571) (lf 1107967979624726550) (lf 5839167571) (lf 5839167571)) (lf 2089213) (lf 136352529055822))) (node (node (node (lf 11074183301) (lf 109964048269376) (lf 11074183301) (lf 11074183301)) (node (lf 135802102669463) (lf 882795697320525860) (lf 135802102669463) (lf 135802102669463)) (node (lf 15101305037) (lf 1107994367904022598) (lf 15101305037) (lf 15101305037)) (lf 3342663)) (node (node (lf 783713206178758790) (lf 1116979577060179998) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 4228309023) (lf 16845209680) (lf 4228309023) (lf 4228309023)) (lf 1892551) (lf 11543085091)) (node (node (lf 417827) (lf 1144013269854961716) (lf 417827) (lf 417827)) (node (lf 44535120453641) (lf 972854491231944716) (lf 44535120453641) (lf 44535120453641)) (lf 140204310421687) (lf 963864889196724268)) (node (node (lf 846771849111306380) (lf 101165472743432) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 65426780905495) (lf 1098968476817162276) (lf 65426780905495) (lf 65426780905495)) (lf 3162371) (lf 100066161770526))) (node (node (node (lf 11208302727) (lf 139651399532616) (lf 11208302727) (lf 11208302727)) (node (lf 136902151184565) (lf 12349300784) (lf 136902151184565) (lf 136902151184565)) (lf 1144037465621446814) (lf 3359067)) (node (node (lf 10000416900) (lf 900812290088566824) (lf 10000416900) (lf 10000416900)) (node (lf 175926223028284) (lf 7305550239107557474312) (lf 175926223028284) (lf 175926223028284)) (lf 68726792478797) (lf 13691805772)) (node (node (lf 6641602578041397330052) (lf 963875879145603136) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 972888033719779464) (lf 101164599869454) (lf 972888033719779464) (lf 972888033719779464)) (lf 16712130805) (lf 98966985932852)) (node (node (lf 104465350082702) (lf 698136016963354636) (lf 104465350082702) (lf 104465350082702)) (node (lf 5973401685) (lf 1107976775717978150) (lf 5973401685) (lf 5973401685)) (lf 3162383) (lf 117659019165736)))) (node (node (node (node (lf 1138821) (lf 112161863598126) (lf 1138821) (lf 1138821)) (node (lf 99517816152213) (lf 137998239399950) (lf 99517816152213) (lf 99517816152213)) (node (lf 778333) (lf 972885284000301124) (lf 778333) (lf 778333)) (lf 3326247)) (node (node (lf 1006739467) (lf 136353804124246) (lf 1006739467) (lf 1006739467)) (node (lf 1564851) (lf 12349300846) (lf 1564851) (lf 1564851)) (lf 1876131) (lf 3285391)) (node (node (lf 963870386419851410) (lf 7527091332868290822190) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 97926681079912863791333380) (lf 972852292208689160) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 68727597867061) (lf 17046683715)) (node (node (lf 22542605918217) (lf 1117004865827618892) (lf 22542605918217) (lf 22542605918217)) (node (lf 61028331806791) (lf 1107966880113328148) (lf 61028331806791) (lf 61028331806791)) (lf 2072701) (lf 109964249694280))) (node (node (node (lf 4630585349) (lf 136351522422836) (lf 4630585349) (lf 4630585349)) (node (lf 1499191) (lf 85222217875478) (lf 1499191) (lf 1499191)) (node (lf 2056403) (lf 1098986069003206724) (lf 2056403) (lf 2056403)) (lf 3522881)) (node (node (lf 43432789794823) (lf 7896017198347805163550) (lf 43432789794823) (lf 43432789794823)) (node (lf 12953559221) (lf 972886377069330459) (lf 12953559221) (lf 12953559221)) (lf 1876133) (lf 3506557)) (node (node (lf 10551960982613777399830) (lf 7084369478396991160372) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 118210990497927) (lf 972852293551194120) (lf 118210990497927) (lf 118210990497927)) (lf 66528440377431) (lf 918841537642201128)) (node (node (lf 11745468587) (lf 1117015860944044116) (lf 11745468587) (lf 11745468587)) (node (lf 64327403610181) (lf 7969741127546529169444) (lf 64327403610181) (lf 64327403610181)) (lf 17114800353) (lf 136350381572180))) (node (node (node (lf 1105927) (lf 117660629778496) (lf 1105927) (lf 1105927)) (node (lf 7010591510958326464662) (lf 90170356252708) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 6510338127) (lf 1108004263508508752) (lf 6510338127) (lf 6510338127)) (lf 3244369)) (node (node (lf 1155209) (lf 9371909846634584522782) (lf 1155209) (lf 1155209)) (node (lf 8523341855) (lf 138005219033168) (lf 8523341855) (lf 8523341855)) (lf 2040039) (lf 13087653934)) (node (node (lf 1466531) (lf 9298276004821570879540) (lf 1466531) (lf 1466531)) (node (lf 48933166948361) (lf 972854491232206860) (lf 48933166948361) (lf 48933166948361)) (lf 140204310192311) (lf 819750800632234030)) (node (node (lf 846771849111306380) (lf 1130511267736879112) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 135804250415303) (lf 1107975676206350372) (lf 135804250415303) (lf 135804250415303)) (lf 3326211) (lf 10603839518))) (node (node (node (lf 13355835527) (lf 123158993305676) (lf 13355835527) (lf 13355835527)) (node (lf 1116994424628740264) (lf 108862053597232) (lf 1116994424628740264) (lf 1116994424628740264)) (lf 1585320401457348696) (lf 3318163)) (node (node (lf 1237015) (lf 9150503887250951602216) (lf 1237015) (lf 1237015)) (node (lf 1581247) (lf 7231790284410349322248) (lf 1581247) (lf 1581247)) (lf 13429720636300764741676) (lf 1335380)) (node (node (lf 1368103) (lf 1144019866924777536) (lf 1368103) (lf 1368103)) (node (lf 15772246155) (lf 891790796914212878) (lf 15772246155) (lf 15772246155)) (lf 16712130777) (lf 1144013272338382900)) (node (node (lf 35737416622125) (lf 85221546786828) (lf 35737416622125) (lf 35737416622125)) (node (lf 8120901719) (lf 118759604551728) (lf 8120901719) (lf 8120901719)) (lf 3424537) (lf 139649252048936)))) (node (node (node (node (lf 1204359) (lf 123156980039726) (lf 1204359) (lf 1204359)) (node (lf 103916265447573) (lf 738675560972320788) (lf 103916265447573) (lf 103916265447573)) (node (lf 778323) (lf 118759604551760) (lf 778323) (lf 778323)) (lf 3391797)) (node (node (lf 1207006484530044938) (lf 138553498501216) (lf 1207006484530044938) (lf 1207006484530044938)) (node (lf 1466539) (lf 891820488761327684) (lf 1466539) (lf 1466539)) (lf 1990851) (lf 3277173)) (node (node (lf 5972877333) (lf 7527172397661583638574) (lf 5972877333) (lf 5972877333)) (node (lf 125907571875973) (lf 101164197462024) (lf 125907571875973) (lf 125907571875973)) (lf 136905641320629) (lf 810737553727979550)) (node (node (lf 92919941079177) (lf 9150548943038434689100) (lf 92919941079177) (lf 92919941079177)) (node (lf 61028197523471) (lf 101165136478230) (lf 61028197523471) (lf 61028197523471)) (lf 16980549853) (lf 1144024269602144328))) (node (node (node (lf 4630814725) (lf 112162400469046) (lf 4630814725) (lf 4630814725)) (node (lf 11437512780695877238806) (lf 85222218366998) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 9224371956932425629850) (lf 1107993268392394820) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3227973)) (node (node (lf 9961593105864873598982) (lf 9150449838557864919070) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 16980091053) (lf 138001997725766) (lf 16980091053) (lf 16980091053)) (lf 1892455) (lf 3506559)) (node (node (lf 14966579343) (lf 864790089736650804) (lf 14966579343) (lf 14966579343)) (node (lf 1035937878814244998) (lf 5534689831825006821388) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 69826975260759) (lf 810742501865848876)) (node (node (lf 15772016811) (lf 9371954913417183887446) (lf 15772016811) (lf 15772016811)) (node (lf 102762089264516544363790356) (lf 101166076264484) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 17114603713) (lf 139651063988308))) (node (node (node (lf 4764803079) (lf 139650862661696) (lf 4764803079) (lf 4764803079)) (node (lf 9076653869361651826838) (lf 882796796832153638) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 6376054815) (lf 135247849963628) (lf 6376054815) (lf 6376054815)) (lf 3391829)) (node (node (lf 10134659219) (lf 7084333443002902364200) (lf 10134659219) (lf 10134659219)) (node (lf 12819292319) (lf 134150821412972) (lf 12819292319) (lf 12819292319)) (lf 2040037) (lf 12215148598)) (node (node (lf 88255274414894044026257412) (lf 7896125297933001785398) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 110514274869385) (lf 7305649321597894688782) (lf 110514274869385) (lf 110514274869385)) (lf 9372063017957968232630) (lf 107214061289518)) (node (node (lf 61026184060967) (lf 85221278613512) (lf 61026184060967) (lf 61026184060967)) (node (lf 135804116066455) (lf 101166210482214) (lf 135804116066455) (lf 135804116066455)) (lf 3178761) (lf 136350046027806))) (node (node (node (lf 7305658333200028598407) (lf 688206) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 499763) (lf 118757658394672) (lf 499763) (lf 499763)) (lf 1843423) (lf 3490145)) (node (node (lf 5838725143) (lf 7084360466799689891884) (lf 5838725143) (lf 5838725143)) (node (lf 581699) (lf 675614716265152520) (lf 581699) (lf 581699)) (lf 13503584176538450182190) (lf 14362001475)) (node (node (lf 88859811120685952352403462) (lf 9371954901322555981888) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 59928820162629) (lf 1107963581578444814) (lf 59928820162629) (lf 59928820162629)) (lf 16712114361) (lf 1116992774085738550)) (node (node (lf 1466419) (lf 891797947766325260) (lf 1466419) (lf 1466419)) (node (lf 8120901717) (lf 135252279214128) (lf 8120901717) (lf 8120901717)) (lf 3408159) (lf 105564659515436)))) (node (node (node (node (lf 1597579) (lf 100067638165556) (lf 1597579) (lf 1597579)) (node (lf 134702859460757) (lf 85222083919892) (lf 134702859460757) (lf 134702859460757)) (node (lf 1810635) (lf 1098997068683182168) (lf 1810635) (lf 1810635)) (lf 3359035)) (node (node (lf 11610988677) (lf 139654889193596) (lf 11610988677) (lf 11610988677)) (node (lf 2056363) (lf 972885277557686299) (lf 2056363) (lf 2056363)) (lf 7852630117) (lf 3449251)) (node (node (lf 153937533648904) (lf 9150503890549486485550) (lf 153937533648904) (lf 153937533648904)) (node (lf 8412634141899923931268) (lf 9002893888271801679880) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 139104664461493) (lf 918841536971112478)) (node (node (lf 11342766217) (lf 136347495596110) (lf 11342766217) (lf 11342766217)) (node (lf 1513254010252525640) (lf 891795194960723990) (lf 1513254010252525640) (lf 1513254010252525640)) (lf 14093884496544902398014) (lf 1135019269370642508))) (node (node (node (lf 13221568645) (lf 123157516910646) (lf 13221568645) (lf 13221568645)) (node (lf 105015777091751) (lf 90170355744804) (lf 105015777091751) (lf 105015777091751)) (node (lf 8389402717) (lf 1098987168514834502) (lf 8389402717) (lf 8389402717)) (lf 3162439)) (node (node (lf 11745222791) (lf 7896125284738862252062) (lf 11745222791) (lf 11745222791)) (node (lf 4362592303) (lf 1130538759688732742) (lf 4362592303) (lf 4362592303)) (lf 7986798663) (lf 10603749406)) (node (node (lf 1843393) (lf 9298023803242437673012) (lf 1843393) (lf 1843393)) (node (lf 44535120453701) (lf 7969669056758351577100) (lf 44535120453701) (lf 44535120453701)) (lf 140204444672215) (lf 900827139401121836)) (node (node (lf 59926672416805) (lf 738675560167014408) (lf 59926672416805) (lf 59926672416805)) (node (lf 1761367) (lf 891802893555384356) (lf 1761367) (lf 1761367)) (lf 2072769) (lf 1144052856904466556))) (node (node (node (lf 4764917767) (lf 117661166649416) (lf 4764917767) (lf 4764917767)) (node (lf 136901614297269) (lf 91269867864102) (lf 136901614297269) (lf 136901614297269)) (lf 15101321431) (lf 3424599)) (node (node (lf 7748434236364146507923) (lf 864783492666884136) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 17114325151) (lf 5460866824533992112136) (lf 17114325151) (lf 17114325151)) (lf 1646761) (lf 12885450816)) (node (node (lf 125906229469349) (lf 9298077853035035983936) (lf 125906229469349) (lf 125906229469349)) (node (lf 14564270277) (lf 7969741115451901263886) (lf 14564270277) (lf 14564270277)) (lf 66528440393817) (lf 1144009973803499566)) (node (node (lf 96218744414351) (lf 137997836976136) (lf 96218744414351) (lf 96218744414351)) (node (lf 9076770979996205891734) (lf 7969885243834116915238) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3326217) (lf 98967321215016))) (node (node (node (lf 4899282953) (lf 16912449614) (lf 4899282953) (lf 4899282953)) (node (lf 516123) (lf 134150821412912) (lf 516123) (lf 516123)) (lf 843877) (lf 3195235)) (node (node (lf 118208171532435) (lf 7527172396562072010796) (lf 118208171532435) (lf 118208171532435)) (node (lf 1630403) (lf 7969732104954111623176) (lf 1630403) (lf 1630403)) (lf 16577896691) (lf 15033983072)) (node (node (lf 127005875364007) (lf 918844280784126024) (lf 127005875364007) (lf 127005875364007)) (node (lf 100344827939109294114947140) (lf 1098959680723877908) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 16711884985) (lf 105564055650368)) (node (node (lf 16308936883) (lf 137998105411596) (lf 16308936883) (lf 16308936883)) (node (lf 103972048137830297584173128) (lf 972886377069330480) (lf 103972048137830297584173128) (lf 103972048137830297584173128)) (lf 3178789) (lf 117659287601196))))))
set_option maxRecDepth 524288 in
private def p19963 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x191c67d8bc909fe1212670c0810232046c0138bb717262df410e8ce0890b120c23f85df0bba189433786470c1a0cac68283bf078612145d6440980ae33fc1af80810bbe04ce312864706560efc20440ed81da04ca681c66f0d3506260a5818681db292c07681891a05345e25684e083130624076cbbb1786062c5db80ed14972eb4524c191176503b602b82f7029613246558187030a2e4c122823f179233cc32086a50c6a03b42adc119178103b617b8cff022a2df40768bb9061f12b42ad40ed94962924187837306fa2d0402080ed01ce31a400e80a69a2b15f45db4d1383ae13e2688c245030d343617a802f0621325609d82708ab70bf464a44858ab209345c94133978604cc0c48bc11a1a2eb402a8bb71a2215f42ec86a50c6a121464e835517720bd40178311061e10941d8855b06fa2f1c5be8bc916820874118804119c22e4a2adc2f50ab5344617f8081004e00bc5dc83551a1f12b4190448580aa05142ec85dd0d4a19bc31a860d02ea12142608bc9193a0d545dc855b805e0c4421283b10ab62f1c10e8b7c9a1b0624681cbc1098e340a685c1b7054134261aa83368ab700bc2128bc70956156a0c4c4c705fe0d6419b413397862eec0c48132992b012464a4791828a130c0ba44f7899232aa0c4c05719fe02042ef86250c8e0bdc3c88bad03122f246798b93099232ac5db418980ae33fc04085df0c4a1a4c3c88bad0c8e15bc0c48245176d0626264814b0312074c27b84bb178913de17b832b077e155c2ce8bc509c613da3c8c0570f2234060408cff804e00bc5dc82fd095a32561af83208f23130c0a285dd0cde32545d9413397821e445db8133175a1324680413397822eec31f8cff17662edc1238132992b18340b981d7178904ce261814500ae0bdc08d83ef16fa0cac64a8645026619bc5ac860d1a0f07540b94d0585ee05142618175065608bc1df85588f232f045db8cff17762f046828bad0c7e15c4123879104e2046c09d8c9516f933a60e980c68f232ecc12385710986015c03c84df0f221e4c08d8b7d01ae3254095813316b203446748041011a009231fcbbb098605145e08057179233ec322863f0cde1a8c30685d702ea0204118811b004e2e4c6608b7c9a0b2f042648d03976e34066558cff82322e4a67ec041198133ee17b84bf07820caa67cc31119ef322c32040eb8c4a191a003c00d002e08740754005884e0e12000c071175a01cc5dd84c300d62d640018001000a001c0ea8ce902e604ac30786250c8e0cac1df83c1021e091c5e44ccf83ae05ca212c2f5094a0ebc18843e185fe0d5c66743df87be10941f04c9380ea324a67ac4ff0962126a679c4bf078e0caa678c66f0bb9095e032808a84ab0954147825699df12ac2ba84e099db12ac2bb84e099d70164047800a99d305140ea81730166322630588f98d3217aa47bc3d1067114a6008800d02150cce17f8332845b01bc19b4229845a0a1c114452580ea32221e7c3cf0665044e089893f055a23da089c2a705460a9447c410f8226005c08741678292010c0b3448b8a52122c2924ce78a1e14444b64ce585aa093a671c0d70219054e0a180310386054a670c0d701d5156e27f85268aaf155c248855a99bf132c0c44cdd85a6324234fc2350d6a187634f861c92bb14c44ae4cdb829a06c40124cd380ae334a66cc0190935335e261832985ee0ca234bc2f700c20caa347c68f0d2d33560fd82a08c03020430086a50bb1185634c86148c231a8c3084cd385ee0ca4668c0810c7e1a8c2eb46598d3e1962667c03f0641333617b81450c0e18fc0ba853506551aa615f82e48ba31aa42e8867308dd1a7615f82e68ba7174c34e4ccb85ea0c3a193c2f7064d3326351863e998f050c0a94cc587c61022661c58b0a0210da660c0d701cd32de65b846e997f048c16380f5025d32f609182cb016204c265dc2ad09da165265cc471196f0ba465ac6770cf218b22fcc3cd0cbe17e2074c0e9002203b20d0c149007a12cc10d81a102d932ce23885a119631ac433845ef8d3e17ba657c2dd0b4932b6256831a9957052c121819d030d32a60fd82508b4b16242d24ca785fa05240258024994b0d5464e468b8d461a2a509ca15142610da651c4b500960c7a31dc66f0c7532863528600993f081c1364c9d898e3262049c12901250cd617f833499330bfc19b4c9385fe32622facc930be916462c18590993716240c484cb0b4932662668336992f132c0c34c9581ae042a649c6b30ce132460d781e686770bfc19d4c8f85fe133419d45e58d321792343c6990d0d323627f852099171a9431a4c89899a061a004c00900021284277830f0d0e1a6431b4c878ce21976359865c990b319433946618cf2198232fc5d30cbd320e31d866f0c0932061588c768ccb18d4352866498ff143c155859298fb06bc0f14c7b84b20a5c0f54c79829a053c1504c77835e073263ac587056e166a639c67d05cd31c633e82e498df056415981c68c2f1aac30b4c6d86020c0c21b4c6b80e60cda634c1fb18cf06bc15982a08cfb3194314462f8d46181a2eac5d50c5d17262e4867d090d319635586a898c7189c630c6b30be9317e35b85fb8cf217ea358c6b30d61317615981c898b70ba4463c6b10d66189a176c44f08a6231a175c2ed04ea0baa23ac36b070911ce23a840f08e53166272829d086d) (ReplayFast.packedGroup 6 0x50c0aa430d85ea0c32097c123025d04b6091812c82ef05140bb432b85ee0caa0b9c14502e5168e2c285a28b3f16142cf46318b0631fa2c9c5830b2516562c185948b4316142d045fd8c6217f22f9c6310be5196e33c86768c4b19e432d45f18cf217c22e7c6250b9d177e31285de8c4319bc31045cd8cde1732322c66f0c89188e35586228b8f1aac2e346498d561922329c6b30ca5186635986188c9f1a6432745e38d4a178a005c6a30015121e34184868ccf1a0424344198cda106232ac66b0831194e33384188c4719a420c43a98caa0ea2310c65307510a0e31182828b8f1884141400b8b8e002a2e6c5cd0015173e2e7800a81d70174075479180c21e42125c349049508b617f822c82a7128c0a94b4180c2335a57ec45b1979292617e8cac81bf049c06f45078b16141a0c2c14b0309060e0a5818286e30c041b8416d829205b20b4c14902d105ae0a4816a8303052c0c0431d85fa0c72191c2fd064513962c684e486730bfc19c4205829e081209cc1250271166e2c3859a863f0bf418f431b85fa0c6a2f5c0710bd513de03884f68d270bf4651468d889231d2109c297052209420e8c2130541072e0e5828903a119fe16a8c6881af035c33f419b80ce066c19b460f8c4a183a33fc24d0221195e1b68388847708ec1504609807e0d8412b45ed88c232ba2f5c14b049a325a19bc14b066d1776339855b8d56195a292c14503ba05ca188c2f5062105d60a28174898301c40a5824d19bd0f3e0a583ce87af051466743cf8486149219bc4cb1a2109be0248cc0816f19bc2ee8080800f01d46474001816e131c17f8001067a001c19b8afc800f09bc52480b7098e0bfc000833d07ae001c1378231079e2f22204c0730811001e05b84c705fe000419e8007178204641ebcc6b1725001e137814500aa0f5c5e484c102ea1824352867f016e2edc2f68073172604545be8007061e2f1c5dc84fb094a0bd42f543d780020cf405b84c707ae2e4c1e7c3cf0ab50f5e17f807307ae0ce21e7c0b7098e0bfc1e7800084df02dc26382ff00020cf41378bac866f01a419b43cf867a0f3a2f6c0b700020cb619e8c9c84df01d419b40fb88a232ca05bcbb316822bf45dd8bc304de018c5ac8067175a01945c9804f178a0754261814505ee0e5c64a868d0d261a6431286430c1617b4196817701f602da64ac3971913138c27c45eb8bd6121a5a0c26f001a006c5dd8001067a0d0c6878bb88d0b1a94342426f9776000419e826f176e16045a0426f9776000419e8bb704de2d065e0834906822bf45dc81a7007e022a2f3c6a30bcd23de34c868c8c6b0704250837d090509be000833d04dd187e30881f48c0f00ec045442589f2183c312869284df11f420640398d66187c1414001807200040378b5900d22bf40398b9300ea2eb4027801b0ab62ecc1ac84c7032234042ee866f0c1a172c26083cf1791000601c804f17762edc000806500ce2e4c5d6826f098615742c085710aee2f045e48bc7078633ec27d823111ed09be0338bad00c62d645d981d5009e01945c984c3028a069c17b860717820f0c19586410c8a1a9433786350c1a05dc117823104de2f242628a4b1772045c5be821d178e109401980cf1681181e0338bad00c62d645d981d5009e130c0a281a706ca33340bb8187845e03b61798270800300e45dd80ed175a130c57e8bb7030e2ecc0358b59009e06442e586070d46175c0408cff00022f022f5cbc509c62f0a2e5c1450322341a0c3cafd172604645e08cff01da2eec5d6804f1492020426182f70bbe1774312866f0c8e183419580f90f2104ce27f855281db2bf40388b93001a005c08a80e716f903ae25d8397065100e60768afd0072034e17f84c706ba0cda059c14b0a49017e64480b4807334545dd80ed15fa2edc0d3805f172613dc5d6803906ca0d8c5e08bb9019e2d0401980d28073017c5c984f7175a069c045802700722d0405980d3178102ce27b8bad034e022c0d384c300c2051464a80cd045e2ecc5ac81d5026605da02fc1a705ee017c075836506c62f045dc83c3019e2d0401980cd17662d640478187175a130c2e581d5065603c40598642830f017c17b814b0992061c0c2824503a62f2467986430d3217ac05a8397178903ae02f81a705ee022c0098027007e00ec01c8bb916fa2d0406a80cd17662d642e58bad0992061c2708ced048a12745e38bc9076633e467940d3898601840a282f7019a2ecc5ac808f03aa3384138813b0216043c06983bf00160cac07585ce99c3130c0a2822f048e05dc5e4860f01d633ea059c6990bd602ca64acc950a51172e2618061028a0bdc04781d519d6173c2e685cb0c4a19bc35286470c1a17a4195817701f602ca190c2fd064133362618061026523e605a88f90c8532ae216842707b11846308860694970d8c68b48f78c8a340c29d463f843a09ca242c24704e1120e27184ee8813131c17f835911ed0e0e1c18381086d04ce17b81330c1d03b60768d150812292c204818b093a13242708bb719562e4c2418bb909422f0a241c35f0ab5102668a84088497015c67d42498492092c1504409978612845dc82fd0812131c6844409978612845dc847f1776015c20484c9098a2eb45e4863f19fe0d7c04085d70d463334431440980ae2f0c2508bb9093e2f1c241847f08122f0467085df0c4a)) (q (ReplayFast.packedGroup 6 0x10d409384230252052c01282fd091a0e2c69989fd1a7229340b58195151534e617e8aa3037a1d0c69bc379158934d602b80809a67108c21a82fd071634cc211843505fa0e2c0df87431a6a27cc1bb89f89a6b0bf469a4d33891a0bf469981c10e8634d61be837b153534ce4f5816b032a27c2698c1bf13d504b607b812c9a5f086c0b44d2d857a08cc1738d2b8c3a18aa694c0ff020a0092693c40d07bd34960da81e69a47146428f849a9a4311446118cb108dd25d6226845112e9308e1648c22884f10b421383dc9a3f04c4666c5f508dd0ee60bc81e483d30e9c1f383b883cb07a414881e48cd310f466686689a3b05e4109c21303c5060e26581829a3710fc31846ad875a037a32cc6590d593466167845d0b41345e05481e69a2b09dc1194d1188760fc42354c2388a2308a687c4450cd1196632c83b89a1305f46724cdf88aa337a683c2c30b3d341615585130b25198633083cc9a07027c04d80249a0307ec1134cff884e0e22638cc710b2530de22e8c36979f110c2b08bcf0b250b96172867d0b2933e6216838886ff0da41bf4cf585ba078c03681e699e71ac42d04ceb82fa02fc0f04ce18baa1a8266fc5310b3d335e0ac81c899a705641124ccf80da0092666c6af0cb611aa65ec0a3039932ee10e848a996713d42d04ca598ca18c264fc22b18af0a5c0e44c55888614342c94c518ba61ad2623c5390b3d08d607c8234986f0b24611c5330b3d302606081e697cf13240c14bcf8ba61ab2330c6610d6d2f1e35685d30ac92f0e077852b04a52ece0bc81e0975312bc0b4407380e60cd25c7c4a900612dde257803d02d51a961ae86a496bb130c0b942c5855207e41624b5387662d725a0c04302d52cd664f81548c1b33dc5a0404f896a013a05bc60d067a02da56ec0471979179e0c2867f03111606038824303110f3e02384b3044205b21c6c04506390c3e25a804b0645018e2ae827280bf18540fa4059832a0f3a027c04b0641002e0058b3500c6311c02f8c5700c6311c6048059009e2f9c0bb8c50809f0e3461b8c5700c6311c25d800b166a013c02c8add15b601b41eb8bcf005a0c3a1ebc04b01a90e3662b8063188e12ec0058b3500b200bc187ccd3071e3142031c00b166a018c0298055178e2ea2031c581009e3144037800b166a0c3c031802f194a30da187c00b166a0d441a6838d18a9018e6048c57009e3144037805900162cd404085d90bae322c317808d17ce0c3c0318b52861f0c3c0238049179e1a0461b430f95ba2b6c64e8355186e1a045e780d583322f0a046c4bd07ad018e065804f9812016462b800b166a2ddc02881d918463334031862f1992179c6598be70992067406a80b5011a023c5a98cbb188e01d40598185047e079c0d7804f0082029c1b98c51176602041cf864f0bb5013e5bb8c2300162cd462b8c0900c618bc6598be709ee013a06ac39318a1018e6118ccd00162cd402880590bae02040058b3500c6311c06a8b8f199e30dc1878c5506a23142667c00b166a0d346284ccd80162cd4013802d00562f3c5c78cbd834612bc10c816c9977018c0754cb3897a172a656c0731939328e2548cca8d0312a43404c9b86d6139264bc1fb04a532561888bc98c7a177c0404bc5867a2f125d9c00b166a0cf41a68c3711f3011425683208c1301bc64e45e1898e0d54676458181aa2e3a02cc05900162cd4604819103262f9c6118bcf09ee011c027c04f1751061e263858106b2138206ac00b166a045408d8ba90812315202cc00b166a01645e781931811018e0058b3500bf0d1c628405980162cd4611805917ce064460440598316002c59a84af09ee05b45d48219009f04545c7400b819e32546288c0916a623e4611800b007e0d84045804f00d2019c0318c4717ce2ddc1c8808f00be16040c3400b98122d4c3048ba9186e0bd40198379179203345bb808f00b2002c0348067188e2f9c19f83911765002e3048ba916a63024303808b171e00f406a8bcf028606f400585e101292f261b288f88c1323e41b28b5311f232543048c371812095c01e8bcf03962f240de8c5106f20e1c4694c95834e308a018c031037a331a647c4b302d931fe01e808a98f70acc63b48f981a623e2635c0a3070d3166033808a91f3311c62a88f9068a314247ccc5918a2311c067839118122d4c04788f918ad31a6257816a98b303345bb4bc9831a2f1e5f384f718452f162548cc719060c425e1c4c9095e2f060c4818502da19fc0b5461b896a05b220fc4b502d5034e03480d2871b0c3c61b42c5835a0b142e3861b04690e1e1c3841f071905de261806103ae0e3c0bb430d806a0c325dfc46f0c4619ca47cc05d01d6076447c4bbb83f6088a5dcc4cb03092ede0db849a9767075402d808f06f202d42f3864b073d2eb60958b9388d20502355c6ab073d0c361d8830c96fb111c1c24b5d894a0c425acc1d502e5017e26181d500bd1ace01f831c826713142b481328d57193c31b46a580d20cd2351c46502711a661b680928d070b5463d468186f2332a33cc62705cd05de0bb8b408c8f0b54128460f8c1e2d5c1c98bbe8c1f0e441c78b5c82ef191c307817280bf017c0bb442589c6109233bc063193119be0a58c9a8cdb163462c40d780e2035a2e5c0550b9519ae17e8cf48cd3160c65d4131824604c20abc14302ad05460a1815082ab) (ReplayFast.packedGroup 6 0x2a2a0a9c11b022a02045688a3700ae102455a415183262e3c3028cf102a22ad402b8343010105460c980ab971e181431d832d0d022b1204ac027009600fc0248741149a27745128193012a02ac08d8ad1004e045451b8409156a015c0408347158902ae0c985d91942331c24e843508460e2418d4095807e27740258a4d032601245128027062e02542ec85d7194233246638151094e081c5458ad706aa0d7c55a857715a2092c29384ff15b5025619e80810236015c56883531569017e14c8431066e054a004c31f00260054145829d039a10d42158293084610c4336809503c600240c5805f032602ac14c843113d627c425784c9066e05ca055c423086a0c7c14e8293012a078c004805f032602ac1c5828b039a2a6c31e41f58d1218ec66541738936054e69785068157012c055405f8012062c14e8293012a078c0f38423085610d4218866d063e004c00a828b039a0a6402f8153137607040b989c7099212b427b8337093626f44f2850719da17841af89d307b6275c1e3838f120905ce0a989bb03820a2c14e81cd086a108c1c589f91399054e14e8293012a03340f3405f819a2782004c29d012a074c18f828b039a0024013817302a626ec01f803d13e61d044f584a100bd054e0e081f50c261a14650863502a6090c025803f137d090e4e6803d148d05ce21a8423140227840e0803f071617945534009853a0a4c04a81e303a60c7c01380090e8205cc251805f998e016602f860280130a74149809503c6079c18f828b039a10d409384230252329c1c580470252049c65381d3004e0494004805909de176c0e081f50c261a1431a8a1d022a28c454082430a51176e4f983430c1513be0948127194e02042ec85db191618540fa81c113e6128454d8cca80b3280455381c106fa234c0ca8a8e801304a40938ca709de014c02b8129024e329c09285ff0012042c02c824315090166029800900b21842004c4e313d20024518461189c627c4540800983820df400445ff80a6015c55c8a3900b22a3a277c057067a182c2ff84ef1571182e19e84ef13ed17fe0e081f50c261a1431a8a9709df133411641738e8227ac52781f50c261a1431a8a470157012450b8127024a04545218a2d0486042a04ac31f05160a740e6860b0e82025405584ef137e17fc30881731479184630580ab09de17fc145829d039a0c7c04a87410c22067452147dd88a6347a308c129024a23440ec80c7140513be055860b09de17fe0c58b59138113be2ff828b053a073418f860b012a138c3a084a302a6180c34384ef06f618543ee8129024a031c50645ff81560a2c14e81cd063e182c04a8741004e27ac4dd84a30326331c2ff862f0c2222944f68055011922960ce89f08c230a2c14e81cd0252049450288d081570a2c14e81cd063e182c04a8741015627ac308818b031a240a308c4a3007e138c01388a5198d02ae2118435063e00fc1c5828b053a0734305809509c61d0405586110946054c452c6030d0e2a6c27747dd83b207d2308c03f148e17961be808511a502ae01f818b0156291c1be88f503ae240451e40ab831600fc0c687f906fa295a04ac741086a108c5008a4f012a02ac4f0803f07162a9c1be88d3031a1842055c09503261f7204aca01004e10d4211818b02a6180c2f2838915920dec21a842b084610c4094812511ea229404a80ab018e284a305c28b053a073421a8127084604a4653838b0c162a9c5398a008c7b07043fc461196b2298a305c423086a04a40938ca707160c7c01e828b053a073427186110c7a26ec305890396b227b2305c1910c1518f609481250382279c1be88f51202031c31e490191ea10ac14981850996169448184f51201279e0e089cd13ce295e52b8b59899206124f3c1d703222342308c03d0252049c653818b13ce070453989cd16b2295c0b9c1d7097a01540fa861102e52d660948127194e06545404a73838227e61be87f893cf062c271803d1376182c0cc89ec8c1704a409281d7097a01540b9860b11ee13e406389e7072627e2502c1d9018e279a3a0c7411a6227f23a0c1bd0382293231ec63d03b20754531463d886a10ac2118431140a075c509431f85160a740e6843508460c7c53c89ef0c7a0e2451f81c30e820dec539463d93de29e4145829d039a10d40938423025205246538b59004a0e2c535818b05fe0df4250803314de34cc3c58ccb011218f44e185df1a6934ce1a181a513852d6609381291a650c7e18f828b053a073421a8127084604a45ac81bf038227ac0a48ca7004a0e2c4f982ff091a27dc0b58a9b13f20cfc26f878a9a6705ac0a4848d00492d66145829d039a0c7c5ac8423086a0e2c54d874099d30b041734741824e04a43a0874300492a6e54d837b06ee27ca54dc9f906fa2a6a5acc28b053a0734093812905fa1b2401249c196b206340c989c096b328f40c889be863f0a2c14e81cd1a6610d40938423025227f452f8b59004a05242478a4d037a06343958ce91546137c1c4831e99d30a2c14e81cd029229344fe81bd086a108c182838b1a6e1d025acc28b053a07346998a5f13fa04a409282fd05fe2a8c55a8033098601846748a4d037a12a40c68cc716b217fa674ca5f05fe2ad403084c305fa2a8c019848d025204940b5818b034a27741a180810bae2d663178b59142305cc6748a109a67))) (q (q (ReplayFast.packedGroup 6 0x6b60d682a90b8d2b6e2228630948f0b3c5238cde951f02a45474ad7942234ac11b4ad1856e0a82509c2cf14252b160bc82d518f9168616185a0957307e46964ab598c21692553c2a315352a8e071888482b7056c05281ca95370b0c1734a978c4e1ac466f4a8f81de14ac3414a8b89fe1552504c2d9141128f6263849a8c270b5c51e421385aa05e413086130bf61adc2cf852b0425184e13082cf08ba090c09780a901de179414b8612950b0b2429c869f0c212a060be81e094ff12bc0b64a7998c227b414b85a493d312bc0e545a5859e27a20c1c1830b4929de025861a9373010c64740418086010411149b794ee26e429a89b694ef14cc29c89b4935f33042a04047844e011c112498b88ba0b3c0974243859e090a4c3c9af130e0fdc4c545ed8bda047a509c2e718c6284a0f5c1ab03d529ce05481e48b4327c42d04a6f829a052c0f14a6b82fa342403581e494cf2fc45d881c3168915061118a4f02d505ee0bd81e48a3b07ec28e85170a81298e2c68d0a94bf040c07e802494af0fdc4d5450b8a16172211ac53504690ba615282e8942f0b5c50b4a51949e2d0411149ed88ba0b3c63086b113d9293e11184b3044d234e0fd88d28bf3115c1f385f8949b0ab462a45a38d6e168a2cdc4490b35291e35b85fb0c01290e2318138947f0ddc3514a3d88c6041c09c4a3988ca31b2108c2970422072251bc509044917e61d385f8946307ec1274a2f8a420892516c4c50b4928961668cde8c3b187411b4a1d80ce062250cc2db18cd285e2a1810704a526be1fe83f5135d284e22e8cbe94230af417344c188ca0b7c2604a0d854e164a504c54f0b4928160b781e49407065c0f04a01835e0ad42cd821b039127f622c887a839f0acc0e7822293f305640e5415f8a3a057c11449f785ba078c26589008983130448049f388b232ca4f8c8f50d7127be64983de93db167c5e1812e93d7053c2a649e99a2e090a4f3c41b19fd27962c681b3054127862848228818b049c0fe8c668187031406149dd8a1a0fdc5e749d3902e05c43f449cd80e206124e3c3e7135d270e29082268cdf0b040b2860089831304337806d0471270614b8289053a26fa2f8c29705120892061c0c3004907fe0ff85068bdb17c4316453f8a7e17b22a6c1fd0049151e2a68546937f31e45db82a0937b010c63445f38be61a824ddc2a118f206cc24d492582c6072a482c165197d140e281849a920705840e5420d841a0a82480c46505be16922a3c547093523fe0d98c9a91eb175417348d385ae0a82468c159050e088a2f0c5fd0bc122961598159050e08aa2a0c49b0a8205fc128474183f61aca0e7c297039d150629e8541093503ee2c280fa80bf0d2402f412d88ae04b2359c2b319a5188617d862087530bec1d4459f88ba167a308c2c90c211a8e01b8ca28d1301845ae46818886341233bc03516a518f61cb84bb03b23222186c2ff0619107e025841e8c7706945bb461f86c61aca30ac2cf18c21ac422e859f025e14ac07783dc8b3f0b3c2cf461382f23392308c455188d182e601811917311816228846e8bf317e4097460385220a1614281c88c03115c07b812e8bff11bc658859e8bcb0b545d945e186d2110420c45db996a11c2143c297050e335a048c1e303ce024466745cb8566315c112456f856609a40ac8c5719a50cde1538c5484730b7c3514195832a0cda11bc23904fa08da277c03709520c4224ec4c50ade13821acc12702520d62204c06b018d0f461cb8aaa8717006c66c43598292010c012432d9382294451f818f13850c7e2a7825886370ecc4924317819e0022186c1270252052c03a802485271804663424b831e0202121c45d026105ce03680c682d32bf40b2cc6305cd05760a9839307222ae20a9c4350856108c2188a0d14260e3c504415188ba30dc62f8cbe811b075c30f808c815714fc1ec40958afa06a202fc05719a2092a029c161038d01261b1832080130c7c004805314d601241af843508460e245244049807e270c02480951431014e00489ef14f20c7c145829d039a10d4211830509420df41c5805f038628fc01e8047138628640298095823629da029c047143200f44e18027012a014c66586330c5e02ac0b484b314fe0ecc43540ab808e286401e89c3024e04940c58115145e299c294810d032a08bc1e88a510f2229ba029c33d0686014a04ac03d1386011c145829902ba0594055834314de131c0c38095044d02ae42c8047143200f44e18127024a04545178a670a52043412d84010281025619e834f19de29da02fc423086a0c141c5800913de29e41be828b053a07343fc4053993a29ba004c31f05160a740e68435084600244fe809507162a8c02989dd007a1d0402f8087156a2b141bc833f11fd017e004831f00a6277401e8a4d012a2a8c4fe805f004e02aa02fc29d0526062c0c68a5f099206141ae867703cd014e004828b053a073418f8095154627f40138013002a0544526804715460544526805f00a60cf41a18c9d1569017e2578435053a062c0c88a5f1516132402f84e50935014e5518151149a12bc51281530bb2175c645862f16a62b5c0298173156a090c52f81991a5e2a2a121c129024a130c2e58a1082e712bc26381730aea0d6427081a3151505ce5128aa315a234dc186405380ae01540298ab514be28dc26381990b02) (ReplayFast.packedGroup 6 0x15f43038a21159a0ecc33b87b50d7612d43d84327864e2b5419381770716278c53e81911522299456e84f71452045451d438b81d60ddc1938433085e163414f858b051a0524257863b09120e4450a80c903990c9e0758433064d0ca6327839e864f0e3c25d842f0332163414f858b052a16240a484af0652126c1c5878d0f5a1e641bb84db0f4e12740c281d303ce120419383bf0a621e4c00544818f4e0ddc2c585870c82190c64588f709f2120426a852115b113561bb837913fe161c3d4842f0a1a343406489de893b29ec14f829514c2078c0eb875686530e3c26484af085e163414f858b052a0524268848906ee298453d81e303ae2462075caa5153a2aa41c78aa9097603ac2578a9d086610bc2c6858b0292122424e837b0d2227d4322832900ae03244e7449d895e10cc21781990b1a162c0a4848914da127425b84c9155229642718d12893b16342c5858709360e2c3d484e7155212ec27c81d303ae2d6452c448992fa1e6424440eb885e281c0758643093a29b2075c0eb1551127647b863d155105de0bb842f03320524257849d153a2aa41c788e4893b2a742c6858b09a2126c554838f0e6105de219842f033216342c5814902ee12bc24e837711c61cbc244449d895e13542178199029212742c585870a4215dc544449d8b1a162c566850b07661ccc244c4d1093505de56384d5085e06642c6858b029215e40bb84b3093a2b4c1d888e70e6612220bbc4d50af20c94217819915b20ecc473817706cd15e626a857f15b212941d981770af115fe2c58587096615d42904579885e277c02b802f1929142e2c388e711d60ebc2868ac30af623a226ac50b09aa2b745444033806634ea285c4d50af2142a0bbc4af085e06642c6858b02922b6453d857f09361324530817715a915fe396873306ca0ebc569457986ee2b74546450b886606643f144d588660c942178199144213544718a1b11da142c5118367075e0684515450b8332161c4788579145614342bf88ee89ab0ddc513449d8966127225ac50b0c6512762c585870a41122626a849a885f0cf421784890d26127425a834706862a7225ac9d9067e273a24ec42f067a12243498a3d13aa2a641a68aac89130cf40278433886610841c2442f896a28f452a89c900ca006c19e81990b1a162c214842f029212bc24d8489093a133c6624a55867a066420f8693053e0a3465e44b5867a12d24e4c9c914aa2acc19f8ac294ab0d2c1a08aac93932a6454e8345154112d663f8199833212d23c9c58b0b12132c2a945798b16161c10d8579168912d60d184b48ee71e4c2998772896b272454184d3096927260d289c9147a2a1c1a18149095e134c5348a550b1a0a7c2c582950936078c54881d709be1d5251ec58d0b16052417f84af147934ee1be8cca9a7329740308aac896b16342c5814905fa12d424d4cc7837e331a5a1c1bf168517ee1d784a50a29168e22e82cd15fa13d42fd85a2996b181465a8a109a6f0b0c21f859093730b042298cb88c0f086c4dc404980ca181a01fc03f0091092e016824a8d2f130c34b41f586fa00cc0fa86349a6b30441a08c0c82af00dc0ab4bf597ea0ebc5f44bcf88a22f3c6834d118146072a163c0f5058e085247ac2c3076a11c22c8c2a70c0a0ed647a867a86eb0fc428684450b060e9c2268d110ce219cc2ad8c65076a164c2c8827906ea194a699c2e716ee18b2199c4c7066534c665a8a9a9a5f0a8c1734d2d889a0fa423746598d02144c32c4cf380da2d624f9c2cd0bfd0a7616689f285170a7414581cc99af00b4000409194de02425dac2b319ad2bfe57f8bb497ab10ec5dbc45119e611ba5afc1d516be2dd40eb8b6283ab07545db8bd49a570ab42c949f1854a27c268fcd0f0fed2f4e586818f17a5345e2288453089a233a685c2c10c01342616780fa837306e4272433989120ce25e7cbcf0d6d33ce67986709a0b11446834cff88a20b0c65c4cf188e632d417540d981b2039a677c18d03262c1266cc14919b133b616180fa80ff01fc08f48d3824a234a66cc14d0391334e21f843b0f69334616787dc999f12ac257822492db10fc21d896c98c7318c1744ccd87e6222a659c3f307d6259a5eccb9d184208c45ec46258c4a18b2653c43d087621aa41ec533107908461598210994710f421d879a8bff11442ff4bb5976a2f540c78b0e95ff328c583818d15fd328e0c98191175d327e165821498e305246384c9d81420092644c43f0fd926ee15989ba98e710fc21d888898e3052c0d44c578566327a628c2a705cd311e15282a7100908562298ccd025d083610a820c896312c42904c37852e0a24115498987f60fcc1fc898897cb01ac0368a3092bf10fc21e895e8a9b31e42a682a0979f196c23841d583b207545f24bb783ba301a517c149029e28ba465c3fb11952ece1538c7091970fcc4654a2f8932123c5174b47866e0a9c63941c3968e070c5da45f588e217d40984b8f87f60fcc4b54995887e10f421d8994949f114c1608d1e9387089c27f8a4f13852dde32d8472935b0fac1fd83f31359182e3058b0c96bb0fec2b14b5383de2fba1e4c44d079125ce1f583fb12e5169663081af05aa16920b3c41f02ce0e1a5a2c4b30a45057e134815e96732b8c5a7811b1671140e6368503086d2d06628856294f30b5453c420b8546082a2e3c0e303d1)) (q (ReplayFast.packedGroup 6 0x5de12d8c96814f0b3c3004051887e34aa011c2ff0046006c08583df08cd007e39f878b1a1e1e5200ac711053a1b3a005c00b05fa0e1c00f82ff05fa122409f86ff0afe002c00f87110dda005424684df02d60cf41b983e50196029c23980010ce2318435882ff019e04ec36082431a320e5c5fe8b2103260142053c13f0dfe15fc2df801f0e22005424684df02d60bfc067813b0d820b3c053838f07262d5c5b08ae70fba064c64440a78e221b041678cd3176d014617f82fd184a2c845b786a3006e01445e4401f8dca08fc09f85c30819002e09f86ff003e1c7c00f8493091a002c2e184e080170bf40538c2d05fe30ec00f8493092e05dc0d3826b04c22ca42da855506861e5c3b9800a82ef3064053c6cb027e1bfc2e185bf003e1b1411f83e50c6615fc05387a10f3e1144235867318ca0e2c69540a78b7e13b4385401f82ee04fc37f8015003e15fc0538ca309b616fc0fa83e506ca0344054848083eb005400f80a7067a1c141fd82fd185631246018c4b169e12840fa41a183be06820bbc13f0dfe15fc0bb83e519460d9431d80a902761be46688710890304ec360860d0fba11bc16786730f7e3194240463b802a007c05380d082ef16fc17e82ff06ce18ec09f86ff052a1ccc0bb83990e861d141c78bff037e2ef23a2cc07037e2f32399c2ff002a007c6298c0518862f2c1c78745037a029c5a846c58f161cfc276879487a317442ca41778f521e64276874482bb0a7c36240eb82ba03ac5658397141d057617f8abb02ee2ab20a9c15d02a60f445644731800233bc5e9472f88860e9c07186588e5b2eac5d8819115f10c0e23e83028e430304309471d99da342438e471f8e3e1e641ce878c8e3f0e641cd878a8df31c841cc871e852b136c14a46c5805e072235dc2a7196d1ae61518a108d2f10fc163469188761bca2bfc5ad0afd1a1e26d84048cef08fc26d86e48c9f0fac07b82148c8b190c1fd846e8c870a9c1da464185ba079a31ec39908e1172638283fb0e1610fc227846f0ce6319419b86f28aff18f4170858908d2050409285c9087215fc26f85a70dda113c382870b0d8a0a9c1fd846f0ce619ec32085d514220bac36d81f303e207ec3658a190d9d15fe37284690afd190663286d50e0a18c4385463d8b6a1b8231bcca50ce518ce21f843d0f3d183622784530e41181e1fd82c68bc300bc5e045c98b1228e2241c449090515fe206823e824304842f7862b05cd15e622d8123074e17846854575854619ba29bc2c305462a5c54d452f82761b02285c2a71421139e168824e89ab0e6433444b79a62181225ac2cd176d128e16185fe893b1b6c38886110df11226067836687b332c42354303860604fc37043038b661c4416186ed08b20c0c35c85d505ce0a9c2de870a86070f6426d870505860bfc1818d0719be14ac19386f889070c0417e8384834b0a743ae416d834a05b2240c7a11a1e1d321ecc23f0dc90c9e22f83d8864b117c1ed423f864e08fc19e82ff05fa0c941a284811a690c96192823f067a0bfc17e8c0b0903124c2468480864b0c9c11f833d003600541a0834b064a022a240c1a708f315f427044338946331a193c2fd064e10cc11f81a7181e0cfc60b432785fe10cc193823e886708fc19e801b002a022a217c0cf039510860de8b508807118421b423f847e100a183c7b5060e1e7a201c2ff05fa100c58e8b23067e2c9a201c2ff05fa100c1a3834d184d100e17f82fd18560d0c61c40ab8046006c08885ad0e221144077843901560f94201846f0dca19d42f7807f09ba1b12055c0ab073f0fcc379431b88f21bfc1f28015198203bc21c84230842123418d86710ce63184358865d18ca1a0436a825f073e04d408386f9089a0e9c1e6852b0dda32a42d68711053a1b3c33f81790d9605ac4f08d2a873f1bfc360814108a604bc2d882cf0e210c6e237831b08a6041c36040ab8872106c17f802300360c0c08886db07b202ac2958711059217fa1c5c79b0a1a1e72192c23f05fe069c608423f847e0bfc17e8324864f069c6094325864a2c641a28b1a864b0d2c1a08b20847f0d3c11f40ab85fe0c0c055431b88de113c22687a2852b0fec3ce83990f4d0a4e1f9878e847f0bfc17e8351069230920a2c38f028908ee5a78001037a300a0d0c23f0475066602b802d052502360e0808c8063129c0de80590061051619f860d147d03ae1c8838f1429032602a8191011900be0178199083e0a7c14681cd033200bc20f80a3061d00ce1fd8d36805f28f40648033153200bc075842f156e12841bb8ccb0c6e1a1c0a281bb09062aea0a2c033153203ac55b8377019200bc21784a1199618cc25782f5033216342c58149175231a400a849b028a2af410d8a86819303ac2198033085e163414f858b051a05242578a3d1532275431d8ab7039a0ddc55d8489019205de1c98a0a828b12dc26284c915762afc52d84e309f605142e440eb806628f45564033895e0c9c075817708660c94217858d053e162c14a8149158e2b2c25d84e30716126c26284c9159e297469c803313f629d40f181d70322276454480c903422b745078acd14420e5c18d4033828a128417b858906fa00cc3198cc90b921a5c67d84fb0a5e14dc5618acd0aea26621c5c199002a31a41938ac71596138c25d80eb09420bdc217829f051a161c0e68a8915ba) (q (ReplayFast.packedGroup 6 0x1cf2048c4dd04121b2463880cd00f2052c0a6814f012203bc36e82a5021a04f409a81e103aa094411883fd023e17bc31582eb03de28443a74231854a1d6c3dc81ef057e0fe412a41d581de0cf40a5852b046207bc171832d0f720fe40ea8b6285c70f4c20542318eb61d641fe8b5d0be6047a086c2a501de31c400c80cd019e01e40a5814d0042053c086810b0bca08c4128852b07a6153c2a9831b05c607bc19685a30f790cb61fe8bee86371c8c38a83fd16a508c60a482d904621c54177c1ef14cd08c615d82a5046207bc171c75f08ba0592118c2bb054a08c43de83fd04ab17b4171423185760bba048cc71019a033c04886dd0296095419e8149054a0c6c1fe84e70a4e0cb42b1823101ea07bc0f287148ac70524273814b04aa125400c871901ee1dd42d98c991a4d0cb636b80f50e4e14cc1964527829609540a686d7046207bc36682db03c10c6e0a58255029a05243bb823103de139c3ad80f503c20b6c391409198e20334067814b029a053c29585270bca093c048854f05760b5c2b1831b0f7a1c8c3ad85a38b461e9218dc2a507fa0c6c17345638a561e2438d87510b461dfa293c52b092a12640a485550472149c3b885630e35149e0a485270e461ddc2b1c0f509cd149e15283fd0659139e5cb8b91037a2cf2196c5630d4217545088ce90e310c6e670856285df318c4c5423197ee2e5c1188bd084130bbc10442f18a221bba104c2f10b0e1c1c178831b0b8604fc010801301ca04ec24784990b0e148c2c482f304121dac3b4876f0e2e10fc1fd82cf02a208543b180ef09cd0c6e178828d029e052418d82670ae6089218dc2f1051a161c1798a2e828b125424784e102960524520831b14960d740a24317891e126429342f1865a0bc40a68019029e0c5c150432d829a053c17882a105e605240a5832d18e21b0a2fcc5f90f761db428887b28bf317e43b3850d0ed5186e06081e08c1b1cb4300cb09031e2f422fcc50f0a261eba2f3c14b029e191a2e4c2bd057e1d3a273c14b029e139a2a9c2c105861c9a249c14b029e0b5c083854304b10a6637780e30da50a4e149829917160d345c3429986860d1c5c4429395e22bbc19f8af2812312540a58499029e093c12a82d90aa5010e2e482d3055e06bc062804305320a2c02080908087172416981af18ba0a4c062804301210a4e2e482d318ce06bc15781c702c20a4c24980bb03cd0a4e66e806d0525030e0f38a6f0185172615785c9053600bc112858b0b0e15cc29045c98536333a0b2c165025d16960db8c9a8b2b07bc354457f895632322a6c3eb08dd151e226849c8a5f0eb407f83dc8a3b152c2a2837c85cb0a9c17244ff81ee17e219ac41f070d0a160d7828518f901be0378334893b10ec237449b854e315433e850a892f13fc2b385588017002c4dd4493801627aa246c00b0a99120e0058a5e88cf002c28e40c38016030a21cc00b137d10ae00589c08853002c2a34091801602421ecc00b1a510f460058d22873f002c68143858016336a1bec00b09350096005802486f70dec5ba839118890dee1c7839316e105b601e816c86f310fc22883d086b3110c32c424b9772094c0c04209805e29145498209143505160a28a70833f13240cf8a1c80ab015412541ad835a18a20a2ca5314ea29ec53e814514d90c6e0178a531482063c4e2430780160b540d781fb0cfe0314094828b008200945f28a8086070a5c14482228603012c20f8c7b0c350bfe005809d193908fe659823e85fb002c1ac8008852b0a5417e8b4f06ee2d2217ec37b06fa30aa14acc4916a20de4618423f92d20f9c4b841a583e60baa09bc29d18be2bf2075c5311a0d02ae3138ce880470b0c228843f0d75007e06082db1921006e21f82a7002b0ed4237400b8dda0c0417e801508360e1418186ff01d615fc1cf844f19a611bc33980150852319433886b10856124c00d800b026e118c37983d90dce1c2c24e8681073219a41dc86d503ca179c365400b8606005437f839f01d6119c2278cd30afe002c237867b0baa19cc63286710d620bfc17e849701561c7414e8d070a56008c39281a5149e0b1c1cb87790b8a30942d284db060e007a011c3030dfe15fc669800b054e16542e2848d09b608fc011852f0d8a16943aa40eb8906005418186ff0016050409b846301d60e6437340eb8dfe0e7c17f80eb0b72101c61c81f5872e312a075cb730b72101a055c67b0baa19c463083030dfe15fc3db872907e6293c57e82c701521d843bd82d503ce06bc3a682a519d1005607584390156120c0fa867b0baa19c435884670606002c0a086ff0afe1c4400a82c305b603040f381af08d61b2a0fac3030dfe113c14a81f508dd02ae181800b028210e437f844f0afe1bcc1f9846f0ce21ac41ec82db018204e437083030dfe1bcc38585c90cee0c6c055452f8e521c94250c2c318a1125e37c83990582293c3d08393176d12362bd85c481d70c0c37f857f00160504348812518da03ac06086f30d9e1c441f98489859a13d45db448185b63022235c2a505cd119e00586e0834b06943d443d9802a1bb214acca308e20a54237417785a205da1c5c25b19510a4e1698c7c8017170c005426b87b2308a005c13f0dfe16fc2bf87050e2211441fd8cd308de19c4376813f0dfe1ac4611829d00161b6c36785a50a5d07d61f2823f0525) (ReplayFast.packedGroup 6 0xce619c8aaf06c2274219cc35306ae276a034c06906720f821b2c43b08aa161417d82f9177d0bfe17f80ab0dfa1c3c35f836506fb14ac480436585f60bdc1e48c870a8d0d66071835885ff02ac17d82f90246115c07b82ff0cc6197c2fe812f0502195421d86fc86bb34641c982428577189415d43598a220aea055c0ab027a1afa18fc27704690c1e0fd8a16815716f43848307063e04fc36f80ab08861bc2196c627081d0c1e2d7859d060e0b043818b470de102ae153858302460bec17c865301550c7e22d845d0f550c1e38785b70dbd0bfe17d82f701ee0f2a171c2af19a90aee1dd841107790ac608e8bc30ac107160e2820c85330fec4b1428587f633c2130c3f30d020d6435784170cb6075212bc2d504c2347207dc4f501f509562f68256846306d40494209818207920f6c507083a10b41c4830e83c7065c2f24013802617220d4c0130a39053e0098306829b004c17f414b8026140a0a4c013090505160098466821b004c214410b80260f62072c01307a10256009839e80a3004c335402580260df2010c0130049006602585f28027008400c8013041201440c5814d0afa09cc0a280950282234c15a8254812b16f4104825480430064104809505aa29ba00cc013041201440c5857d04e1004e072810d029601440a480210ae615ec0f1818b002600642738bef17622f445fb808b06c60d745fa833d17d22fac277806119ee33ea072c14b00a2079406684e68043078c0a580510292062c24a848f0032008427081a905c6179c537828505760b4c16d810b029e139c07281f306ba0d941ef84b283c7125424c856b03520b8c53782d50aa906a6072810d84120252072c0510316139c0a48495091e13841ae8363067a2ec45f88bed17e62fa45f5838f0865025604a805103e6078a04ac0510ea207b40f140518d86014415885e10282025400980210532171411881a9021a085c07242998d860cb402842318bc2050404a853d0d86014424784990b8a04341598523053217e45bf41a98d8601440a58149085e06a204ac6c3029a014404a8c6f041205240e382b7063e004c01080e50a7a15cc14c823116fe1e1c2898780812b1b0c0a58149019e02522f0c6c300a20cb42f0433b88be0cea2f0c13f04a914f636180510376078a259c7890f0a12cc3c144e78296052439684e70c0112ce2988cdf07de2d02033c067007a12cc2f0420184021ab2219c3770d5628fa02cc433037e0162101c53d0406094a20cc44506d210622f9c21b191d17b6008800d0221179601e8c588b93049c1cf828a8b53072c53b83868b470b5464845999706045458a45538d1a0f3c0e5446784be119a075c45101d514be0928a1887af00bc1eb40d5805e03521c5c4630a5d0a7e168838a82af12a40ab428d85220a7a0b6c4af02d90576146815c88cf0b54233442b85462ae2106c02f04190a7e14f842a8a87080c2834527856e32f2196c2b719b1078e0f1832d05630ac466c432d83c6336415b825584621b72128c58715a1078e104873b00a21cac0f8873504a2053e104873b05c6154c3a58713029605340a787490a4e0b540f1414f8b321d1c22e814b029e095450981650e7203bc2a1832c8b33095433744e782960524249c72d031a064c58042e38296053417143f1843a09b2196c2d504b10b9621f82e4863f08c43b242e385ba078a118c2e30e1a0b0c11842e3865a1bd41f8831f0dae0af4118c23105c61c021f8c2310e021af416082e2865b1c1c153832d0cde1af2196c13d0e0e08c438082a70df610fc19686f50cde34b435e867b0baa0b9c15f82510d990cb638382310e021bec1fd8d370e1a0a9c0a5814f07e21b5c18f82d90a9e1af412c82c101de0cb21f8c70704621c0437d83fb087e142c316865b07e108c638385c10df616b438685990dae08c41f586f50926139a118c2c3087e05340a48605004619ec11885d518ba34bc3694599887e0a9c65a83f909b61b8a273c6bd09ce1b3409b86e889cf052c207862718c2158a207c2a719d108c611886c8865b114c0b24317990a34b2118c1f300a21b0a048c453197d014619682310a120244104848f0932157418b852304ba014436e8509188e0b0417386270c52318463286c90dae1c1c65f840f1a55014602886dc88170fec6904051988e1af409e86c90dae28443148c650e0e014437d410d824a043218bc209081602440a085a9062e0974273456394e6090a293c7390e2605443a544e78d7a1b5c0a8870c862f08c42ae83168817082436e81250462102c2cc810c881709442734255854a1b22118c23104aa04f437d425584aa102c11882510b4e139e36486cd0e1a07bc17586270d620a74374431f85ae052c0a78107063d102e2348231024a1374104840b057204342e2440b846209441968255012209742e48c4705ce18b432d870707f610fc1f8c46f089e1ba2196c4dd0e010c6e1f8849c84631af426e82310e010bc622983fb05df10fc237423184aa08c416080130042053c0a480e704560ad4171c6ef168e1c1a118c23107ee1bba118c255046233a431585d30aca0bc4369425584121b72128c14b029a0b6c30d423185460a9439b41d587e6127209ac43f176504362c482df18f10246638820901220434044877c821b02440868c710292022406780cd026a0bbc3a9413582960792086cc710112))))) (q (q (q (ReplayFast.packedGroup 6 0x1754697887d0c0a19ec2ea8d2105d62044413883903e207bc08387e504a61fea2d0c3fb176d15be07d884b073221222b0c2a30b41151e44f87ef100e21144198a0d02b209a40fd82b3146d09963f7880704ca2112283c29d10950ac6181850901c20ac2276cafd0fb50f461ac830b86160c241e8425383f62ed40ac825d052206cc2e582530aa20392247c67b0baa1a721dac2bf07690f6e0d881b306e103ee07d8b92850b215442b84510fee0f2c424418787e60fec44340fb850a061c07d83db1242151c48d844f08e219cc33d8c650baa142c487891d066e098448f830712190f6e142818701f60f6c227886887b7265415f84710cf617546288872876b07bc27682e4850b03ec0c38285076a0f6c408843d089e18f43398c6508af206c68787f087b70f6c43f88810ff607bc22b43db857e311c21e844f05fe32e40f78806876b0a141da8811087a113c31e867b0baa206c250881c876b10f415f83b510fe2204153845708a211b40f8847110fa1f94339867b18ca17545068d2f0a1215bc41343b5857e10f422782ff0c7a19cc33d8c650baa1254697889f0fde20cc1538a0d08da14242b7889c850b0a141da8811087a113c31e867b0baa15841ed43b5988e0afc1da846d0b5a21f21dac2bf087a113c1da863c850b0a1440885ad057e21fc43e82a708db0fec6994285887a113c31e85610cf6175414283db9036142c4054285887a113c31e867b0baa0afc69785cd092a0b9c153883113f21fb20c3c5a701f6061c407886910ea13d46538cec830f169c07d8187087a0a14408844f0c7a19ec2ea87f1103a0df61528a9a850b10f414287fb11020a940f78cfe850b0afc21e844f05fe18f433d85d5100e07bc1744187887a169c07d81870a2620444408451179e11c4295867b0baa34bc41385b910fa1164142826b03e220e43f282d7020e123a0c3c43d0b4e03ec22783690c7a19c433d85d506fa16e42318819103a0fec283826b0b0a0b0c5e782e71012202c295827905ae041c3098653192e032c1d2825d07b60f744f4818686fb10f4227863d0cf6175417f85b9057e34bc44e8833050a07c43f789f902b2027c04d86030b9103ee425880d06fa03ec23683f3109911b64af85ad089e1744236437d909621241be880c8bb719cc6328d1f10a90df622780fb12be0df431e85d18ce21ac414e885686fb2e3c227837c8b9f21544298d1b1041173616f809f0136172606582ba8ac3118c504437d81f621344af846d0cea174c42a88530a1a0df42b040fb909203ec40645b78b6e215a07dc5a7087a212c42b82cd01f5165615285948b6f20d4429859d87f609ae228826a88af10fc22b436f92c625944a882991a4106e61b781b88af7311c291811285f303bc17c423d8a92154411e453d997e24420e3c20d038d08f611e853c880716242014005883600122b3c29701be0e12230c461141115662ac88188acb06c40494559903618c440445438756150a2aac32f00ed080608082008a8715242a1454f971a2c9c08a8ba08a8f10fc21e89208a7b279401245238556215228ec2b311a1146e1fd89988a270b0c15f89288a0f11442ed8aa685eb118417a450588762132281c4f51095056e153889e814b02940ad85a889df0fcc45d41cf804a058c0e744e797ae06445f644d588a617d2084c10902020082259c44f062d126624c893d12f2144c4b5449999ce24fc2868938892b07c4175430784be0c1a247c25d192d09660fd8258890f146c34644838ace15b4113426181c609821edc3e307b60f9429584a288cf0fec1f989b288b30fec1f9899e88af0a9c67f44438a661a7c611443393da19c2217c9ad14ae26d2214c5110ac9105e06d81e084ff0fdc071827e880b0fcc65b43e1854620aa132c2650a361d021cfc39f10290f6630e86b4877b114c1de43d185420d921e5c43f08e2321468743c9911e20f444943bd889e2312026c31500990eee22c85a086c314543478360876f0b0c16088ce873f224c14e887880d301a42e7436580d2121a1b0c0690ccd0a8603485cc81870b6c0d78c7b02ba029406280c2849306bc16d81250b1211942d68caf13ee0a8463e8505049215621adc3fb13450d5e4478631105505c621f863705e104460b881f117a1036e06d811086730b0c152829d03de316a18dc5d10c610c5e62a8c8506350446038811085ff0e6427a8cec85f7057433f42f98a9e05da17bc25b00850bd62a78cae85df157c2c942bb88c6042c09c406985ea01a41f986f084ff0a8c28882bb05cd02ae22784d480d302ac37e82ff01561bf403484510b0a0bec17c827f05de04ec36f427f81561bf4034845104fd0bbe17b86be80d302ac37e870f00d21afc17785a70e110bfe21d86f085df114c17740698dd602ac37e844f00d20754378406980d21bdc09d86df0cf617542308a090db2169c2858708817302f405c802085df048c17c82fb0b0610fc311867305dd0bde0918bbe80d301a4378427f85f60be4237827f0ce209ec13c8652850310fc18b863084ff0bec17c801504fe0a045df406980d20bd605586fc80d30bfc22a83bf01560bd417b843b06ca01a454f8a95080a0d6c1ab89ca80d30bfc1b2843b08aa0efc05582f706721014557806906ae276a19cc2ff06ca10ec22a82f706720d5e23782f505f60bdc33886730cba156c1e58115076d) (ReplayFast.packedGroup 6 0xa0e01380fb0182184c41c423384d603ec01380c10c260b6c521801f0466201c1528845057a0b9c3168ccd16ed08ce077843d08a20b0c23886710cf6082430c85d502de08cc23587f484670b0c1198277153509ae1358399004e04ec425426b81f6009c09d826b003e16e4142426b804e03ec16d80c11486041407f8613087a0b8c185828304d60e6414c8881054a10f4184887c85330b6c0608a4301de184c176890904ee1fd4221880284d710f413582a505320a9421e845111e909ae403880307f609aa185c0950afd0b8e17180268613114416185d085db242422882c30ba2241a171c13b054311a42e24299913a11b415e88448507009c07d813b0182184c21e8283087a16da141c39906dd090e05d80bf0041009e0138b9283571fd46878842828f114c21e846f06b211c42f2829881e70fcc055c3fb1361009e2e180ab004e02b62df87d8804f16d4055802700d316fc44f402788a602ac21e82ed08a619c46308cbf004e16fc421402781f60b4c3388ab518c2158c0da81ab08e629e412d817d0ce231844c580f101e603bc358859f1a32090c2298cbf0cea174c33986490cb610f41df80e90402008401380ad030e01a2056c52b097210f441787f30da214f4414852d073202b4278830b05420dfc275836480d312e42ad82cf0b0a048c2ac8369015a13c431184fd07a20aa41418147054201a434d8365075214ec18482e287a3200c36383d10ff9156643e842910ed11ce22982d3035e2ad433884728a37168c065857e88e710f4176c46f06b207541fd899e8157170c2da80fb05da0fec23980aa89ab0fec21e82f1058e19c43398c651a1e346c26a880681570fec2c7843d01561144690846f0ce219cc6328d0f1a361f0426ac7f50fe6096c53c4473887a11cc338867318ca346c1e587db0f8a3484021825b0f8d0f2e0d782d3156a191c17b883285db03ec176889d079621f2239c43d08de11cc2288582879711441cc83cb10050bb617682d309aa0d6443e44d5835e19c444e8ab50fad02ae44f88810156201a1cdcd1b1049076e22782ad062d03ee0ed880f073603ec0ed84d50a3616c42dd899a8a3703ec0ed84d50ab204ec28d45598c6621d228dc0fb03b6146c26ac1db01f604ec43481370f990e6e0ed880f01f6076c2ac86010b620e6c09d88c2873716c44c9843f09aa0e6c26d89848c0303ec09d8559087e03ec0ed851b8c0216d428d455981f6076c2ac813b059a10fc434813709ea2edc1fc84db1171156609d85588c6716ac4ca451b91860b2c28d44d58596135405886018b6a264a2acc2cd087e156445e88c10bf313d42d04559859a10fc09b898f07f6054417889f3042a2554339852b01de31940bb8d1b1281076e2ac81db073220422acc0fb0bf2076c2ac81db07320e7426d885a8ab30e6443f85590b070e642da88808ab315641fd839910f915661cc843d08a211bc3398c650ce21ac443e8c231a3618f44f9852b193e03bc29ec83902ee209a135c80304d61fd2276c44f08a223220fbc1fb13da20720edc5830bf203ec0fb81db0cb107de07d85c301f617e42c181db03ee04ec46541f781f617e42c181db0caa03ec2fc8583027611cc33886b1053a1f3c0edc4db03ee076c27685b507f624b2276c1f703b610f422984710ce23184276845307f614f2276c6710d62167c2958c61131603bc0bb855883ef170c0ed81f70b6a20720fbc1db0c6e10f422984710ce21ac42cf852b18c2262c07781db0ce605dc30041db887a114c238867118c22bf40ed84db08b1076e2e185b503b610f4319845308e219c46308afd0ce604ac2768c650c89076e229843d08e219c463082cb025e03bc26a8afd0d6218cc2cf8d1905a214ac0ed82f302ee07da32cc13b0f85160e07d85c30b05180663286008cab04ec2da87da8c6f10f431b45598ce631942ac4647858e2112319c43d0c6519164d389471a3626a20fbc5850246196c33889ed03ee0a0c43f82ab104d13b663082d10b6a096c276463d827618ee14e87ce89db07ec4f684ec8c6f0b1c40545839312160a03bc0d100ee0252319c4730ce2318457e8631858e20e2312c2ab0f89187604280d08c0310f42ac45838b0603ea277c3f909dd160e234840d0b0513b627688808bf316fc07d45e7889e0d622c1c2f3182d07666258c0303b22dca221c2c908850bfe21e82fe8833160c20c4359887a18f2171c3f706b1065e16882e280cf065c03345c987ce1cba291c2a30a4515fe15b8c768ad315a42bf4165858205920a7c2b3029d15be1f98bd4820f0a9400a40fb8bce21a42f380fb020e0e6c2b78917089e16b44c2829d0d6e196c0ea897e8adf15bc2f3810701f60e6c48b82bf089e26042fa85c9130517d621f86448bcf03ec1ce81070732216a129c3f30876094a28dc9230a3602c43ee45e5873210f422c845308de19ec2ea840f10fd17861f98876820f2e4c26d81068b9b0a9c43941078b9a041c2b785e1131e246c4c882bf168e26322f0c5cd020e15bc22785e104ea0afc48f8921062e24722f0c995089e21cc32288708ba30fec00a45cd89b6041c43485c98ade169c2e482bf0586248a2e4c80f10e221d427a8ca70b41041e26d810701f615bc1cc887f10fa204415f8513968e21da083c4db020d0bae1f9825385460052083c0fb0ade169c1cc8513087a220422c86050cf6)) (q (ReplayFast.packedGroup 6 0x1a4070811d028e031400f843d089a0fac237867118c2342c3ec40c5828e01a401380e1023a007c21e844d07d611bc3388c611a161f5c14080c50f89051e013806901c204740a3881b087a11341f582bf10fe226c1b485d104f609e45df83a71111051e21e802700d2038408e844d07d611bc3398c65028e206419b8812828f10f422683eb08de0afc321411d8b5a047421e801f02ba051c22789a3134a249c15382bf08d9051e238867b0baa0dc415f8814823b0b8408e85e7028e231208ec891087a19cc632814f018a0d5a070c0e100d2009c11a884f0b4e10f408e41638ce631943ff8d0f112104b623482350281047622683eb0bb611ba070c12d02c608d40348b93004e16b421e884f089a0fac23786750bde0acc12484c1106a03e4425839903d2119416f811d01c228b44528497120107a613887e109ce047a062c58905ba03140d782b30c8233d405d8013012a014c246417985e62e6a0b1c069004e08d442785ad0b4e10f422683eb08de19cc63285ce825b08d40968027109e01a42d3843d07d6113423786730ab607ec1598b9302c6043411282230a1203840f4884c82c7097c42a884b10a621341cc8374821b0acc16c81fb024a27940b1810d120104b60bc8069004e08d4427843d07d61134237867118c2097405480c1025a1f2212ec1af0c8108d62da806882f301a40138179046a16b40bc813b104210f422683eb08de19cc2ad8853109a14442e342358276213a0bcc43d02f216d43e48285101905e60a783bd087a11bc1ac835b0b6225820a7c67118c2053c3e9415d873221e20a7c81515fa21e2083c3eb002901a60a78069087a009c0ae817911262114403844d07d60af40834179804e01a40a7843d02ba224c22683eb08de19ec2ea88070b2a20743388c611a161f6c0d287ef02f208220f0c44d07d609720aec43d02ba224c22683eb08de19c433d8c610c32175468582350fb6207442281af05b6030415e80f903c228440b78d14846b11341f5846f0cf617543388619057e125412e8277108a1fbc11a84dd11390976247846e82bb0bb4449843d089a0fac237867118c2342c12e81fb0fb620740ae852e84bb11bc33d85d50cea174c2f781fb056608bc0dd849505fe161c3ed87ef04ca0b5c469815904ba1acc158889c85ff11bc33d85d5092a0afc3398c65040e06ec44f85470bea2272176c43d05da224c22683eb08de19c46308d0b103a1f6c06085a285db10f415f8893089a0fac237867b0baa34bc419414f80d20bb40a782fe86df0a5c144822685ff10f41f586050cf617541be82ff0b7210f41f584a30a62200a17fc43d07d6181433d85d5188e2a6a176c14f00d2009c176862d0cb611441cd42ed86fa1ffa0a7c069004e0bfc0a782ed087a0fac25185310a7216e442042ed887a11a42dc842f0792128a0a7c2ff05da01a4013837f0b7210f41f586050cf6175425185310a560dbc0a787eb092a20621bfc43d08d216e421784a30c0a14ac33d85d5029e0dbc3f384951029053e2c3867f029e108c500436f82b209744fc851d0c06027c6608c9685ff01a4013843d06fe0fac14c843d0c0a19ec2ea82ff05860b9c153881b003e1f6217fc43d05fe0dbc43f437f88a20dfc316865b06b207544ce439b83aa220a1bfc2c306e30b9c153889085db01a4013837106fe0bb421e83eb094614c42dc882e86ff2a9c228862d0cb60d64161843d054600541f983eb13390dc6034802705da10f41f586050cf617545538831087a0fac1b7c2c30b210bb621e83e10612223c176839d09b6217a176c451087a11c433d85d5154e20aa119c5390cc101a621e8027046601a42e18975109e0bb41f5846f0ce6319400f87f71a1e0c2e2dc885480d308cc21e802700d225d44b98857109e214c1b8846e80d304ec21e830b11261f6c44e83eb06de1354034436f9a5a19c4323851b07960a0444f430b9a2e10f4185836f07d60a6423787d706e319d429885d316b90dbe3e9888f09aa16fc448430b85a610f40d7830b07d60a643eb8d210f8e0bdc28d87c505021f62185c7d310f22ad43388358846710f40138233061604ec42b884f101a0fac1668503176d0c2e21e85c305db215c42787c905330b3c3274233887a009c11983fb05da04ec42b8299109d0bb611982ed07f6345c23786710d620c2c5238a250f850c2e68b846f0ce21ac41cf42338466206444782850fad0a6614c880c85df04ec42b42ed9126207414287da853314c44f942858596193a141c2a7058634dc25086790c521ac463282ef1a0906de227840481f70b044824027836e16e407d81b70a7e009c1418875194e114442482c30b9a00541fc84db10b106de23480fb004e0a6414281b710e90a6607d802705060a6414280c10c26212443888370ff20a94171cc23118e2a6a14cc0fb035e1204142cb930507170c01382830b6a21d2141c13b004e21a43e68ca7059e0a0c013887107f616841c987dc8507170c09d802701f616d443a84510b7e2654238867118c20a0c1428cbf106d0a16460859d11690a0e22885bf132a11c43398c65050619c412d8a790f990a0e439839b10e108ce09d8852804f08cc01380fb08d206de2318caf0b4e0b6c09280c1090208e469281b707aa0dc4225840284d70e943294233804e03ec00f826b04660e64440843d0ff60a9414185e11969) (q (ReplayFast.packedGroup 6 0x3e429a83cc80ef0fa409a4033804e04ec42b80330b72214c426843b059a17e4425403390aa215c42683f3109610fc2444027804e20240198077057e009c413844f0b4e17d441840778066009c2d6882e8067009c41982bf104e20a427a856e804f009c03b80c50066169c019881d102610ec18482a503021fc2019c81b054e00cc40a844d020f0c5c40940338066206c153843f08c2202c15e85d1089e204203bc027103216b403b881507d6113440e82c30b72006c40d40778b5a0c1c40e845110160af42dc881b003601a61f98812804f01dc08385a700d20afc083855d0b4e009c085844f08ca0b7c17085f5025a344405189f9021a09c40c187ed0222210a096c44f057e311c096410b90f221fc22685f4804f169c15f8027009e311c085844f025b31cc2e8410b8b4e118441c887f093621da083c12d02160604083410b81720afc085880711160a9421d85d08217042c21d87fd067221da085c2bf0ba2168415284f50ff5041e2ae82e1054102e6228844f110101de08385a702c201a42d68d11021a013c44d888f01c22102027c2b3197a06c403b8c6b0146249447f8d1108ca0b7c0d482bb009e042c05c8353071505862d682bf188e226c43e8803087e113c0f78cb707e6221a083c10702c203140c0c077056a028c3468d11197a31ac49289f90aa6146410d81b3064213440e7416182c2058e2dc889c82c316e4401833910f9042e15d810b07c60eb405c4107820e031405182b305c211a465e8925052e06cc05183871a221714267856b0ae607b40124107857e311c0838805100e1fec21f84f5176e0fcc3fe4107857e07bc083889f110210fc2278ccd196d041e19c810710fd00ce40d80331039056621f8830826b14c42ff41338876221a083c3b5057e16540f786270c5a04d417286b10cb6127c21f8451053a3414302847103aa13ec1fc851506521a52070c44d057a0a9c21f810681b7028c2d4400f87ea0fb44d5400d801e003205ec08701060082005c5bf00161124119868d014605042d3852703960a5c14881b1044a121c03b821b0442279c1c4842d012a036c0a480bc81bf30745c2811b162d002e119825d003e097409d85b90015036e0928251012a06c408540bd8aae101c124813312b230844ae895a812b037c05c813880ef027c481400b82b208cc11285a7017a09c441f80db0b2e08440b18161079e0c3c5f3825d0266089411982110a3e146415b800b0522073404d810b0d5a025405c80cf00ee1554198840d130e2a2c5ec400b8266097409282250466161c128800b03620f6c08580e08267155c4db840704923082070c13308c604942c384370272033405c80e1075a155c2038bd882c708cc12e8125044a0adc2c381c90396088c1ed809f01ce03646608017086e060423181338aae101c1248bd881b708cc12e8159044a169c40b80bd107e09c415b8c750b96106c0b08133044e0a3c14b81fd039a02e404d81390576274c06d816317a207c43f44133844a08cc0ac8817017a09c42e5820f044a08cc15b885103c221ba05ec25d024a089411982b70b0e07ec16b88d313ca06c405e80e5026605842f98149192e132c1274133844a097416b8233024a0adc0fd89e5017a03942c388d30362072c04f8149049613245dd82250a3e097416b82330b4e049415b8259047a04ca125c1fb043a039c64b8265049d02f62c382b711a606c416b81fb18ea107420d826b02c2052409c80bd0ace0864125824e84d7072c62b809f04d50566119822502b2097409282b7050e180c4f2827709a6039213bc9f9013e05643018c75114a106c135ccc1019604e2070c3e501c2261a132c017177108962df8233044a007c0a04249849210ba112c851044a20b440b82c31a5e189c358829d10f509762df8140846720042dc85bf046509261f789c682c725dc4a9897108aa058a119c85104662254152822505860b9c31386b1107e14cc4fe8d06846705041128233102e0304309889505860a9417386270d62337c446423f859e14c427f423581763492119c33910f508962d3889883d30fdc214416392d225c411f83a702c5078635982250fd20c3c0f88be917e20ddc5f641ad88ba048c2c2826b0c29047615f81f9035a1652070c4c706cd003600680c6818b08cc034c0e1132a047403481e910e6031433d85d500d2142c424411d823a16c4096411d80d2009c0f0886d03d22654062867b0baa19c430c8871023a21220f4c06903d220da0f0c13b132a009c03481e9046a255c4cb83fb058e078211ac3eb0f9a0b1c41b41e983d208ce2d3812c83d301a4096802703d221b44248995018a19c46308d0b0f9a21cc22685ad10e217d415f8147101d07a62da812c83c304ec45f41ab87d61144164853902c610442ff41638c2203e4119415d8baa2a9a0a7c3fb063504b6653812d00d2009c0a7886d10ea0fac25185310b7221c20a7c5cd10da21d422683eb05860052096c069025a04ec424412d81c201a465380c50ce231843e680a710e90386013806910d90316226854c80d303142d38068818b03140708c4700d210f4013812d029e11341f5846f0ce619ec63285d51422057422b81ab028f11940608caf028e08e20aecc47087a07820a7c879089e058c1ac414783ca0ee42f540c580d2169c062411d857a0c7c50840c5818a16b403440c5804e) (ReplayFast.packedGroup 6 0x210c22782bf023a1742099c5b510a903ae2da8b9281c3028c64040a79122223c0b887d280ff0dec11d4077814615fa011c07f0b5a038403b802307d61134053843f08de19cc632807f0b4e00f4075864f04ea164c2da849881d7169c31281c71161038603b802307d61134053843f08de19c4630803d1a161f12053c07f0b4e01dc01e883080ff01dc011803d0f8a20cc14c843b1051008e03b83eb089a009c00f80c1007a008c2d384650276051c11c8caf0af60824077852b02de01fc21f846f0ce2186411b881e80ff24fc56b8934804701dc01e813b10420fac2268077004e007c01e807f0b7220c421f846f0ce21ac406088330fe604e401183b903e61f7a03fc13b00fe01dc01e882080ff01dc01e882f00ee009c00f803d10661fcc07582c313e101de03f85b5172604ec03f85ad00ee10fc1f5844d08de19ec2ea828100fe214c0708d2f10820afc0a3881880ff01dc21f83eb089a11bc33a85ef0ce2318414085c90266029c26d84dd026a1f6c43387ef01ee01fa09ac2990fa1029e3eb80a7113904ce09d8077087e0fac226846f0cf6175433886b105020aac0528133003e04d442b8807034a13743f7413580ee10fc1f5844d08de19ec2ea85c9154e2132099c13310ae05846974133954e141c40640a590a612dc44e407780ee169c05285ad1135029603b85a70292222203bc077014a0c2c2df889f02761f641678c730c9d029603b83eb054616e444f8c73096d01de09a80770266029442b85750fb504ce099889d1116052622681d508760572099c01f02920aa4226813310a6213428281d502bb14442ee85c682670fac22682c30a6e04cc00a407780ee04d62df889b113e291c09d87d880ef01dc42a889b0a6e227a03bc46900ee0502052c0a5148e15d442940a58f9214dc3eb4077889a01dc42b889d054605842e880958876222a03bc207077e03140d580a500ee052404a8135106901de166807702ba214c19c818282bb10ec29b884c80ef0fac226846f00ee19ec0ae8852829306a43fb40a58366203204ac2d70892028c052852713ce0e2414b81b1085a0524074809481b7137406d4043958a010a096c12d12c5071e45588b3096622b2021cd110086041a072c53901c9059e4d68248801f0fe4007410781b6059a04fc989130d026616081c680a7027c0294097840e041a001c0990006025a0e1c1d1038607045a141d19796108460241cf981e307c1d98b82839b081421c41c985820a9417489b9036a189a0e3c2cf059624520dacc610d620d720d9c1b30065060e0c18880823b104c20a811c8367205429b88188353200c29b8806832b07e454241358a6e04d442041838a6e21f20c0cba7189e0f0c6204161857e0b0c40e41399066184440f41358c22231c35c40f3851a1392072c3d90c21030e14489c2817f119465740bb843e0742042c43f1135010e15981af197900f60628469040e041c01e808502820acc0d782d30086028c14581c6815717fc3ee8a8f04290276161801a810b027404285c3030d021605d80ab040e041c229843f08de19cc63286710b8602142da825b14f222744038a4d111502162df8453087e11bc3398c65058e20ec042850d108102ee05585c3007a16d43eb803d0fb611440c187c0815716d405d85bf040e041c2e180bf04b6114c63980c303aa02ac23740c38ce229e444f40bf817616fc2e180f3036502ee2df803d0fb1027601e8b92809b024c05e80d1017e01340104093836a02ec1b6809d0125021663981b3058e34ac3fa403d818a00f426e803d0afa081c08380c101860b6c0728085090103962b9803c810b0a5c14485f101ca107c042410d883a33e207fc2db1486041407f810b029a1872085c0c105b6290c08280ff0576053408540e5808e26ba042c005027100f601e80c480e32e841e38c38807b081c08380c1007a0efc2348207020e0214038813b0b89035e14b8416807b04ec0628207020e030401e808500e204340b0884e80e3030423281470c8232bc11c82970512079406b84cb00e2125c1158195044d021615a859b0b4a079426480e4807b030416d8a430c26041407f814d0216034415d8085007a00ec138830303cd014e0d782b300a5042e0da8698820f00cc083810b0b6a04d40c084db039104d609a81a883930fcc1fc885c836731cc163884283530b2c22987dd08de02c4338863105a207ec12d89ed1101060622c813708cd042e0838033004e06042dd85b109b61f6c277810b096a13d43e74181820e00cc01387d70b6a06020c1c2ad062e1f420c0c3fb0b7e042c276846f0ce21ac431d87da82c322444478283112504d621d888b026e21da096c13712f5044621d87d0821b10fc448410b887e10ec46640698876204a019c809004e00cc08385bb0b621f0c034881b087e114c237810b0ce2099c16881f682171f0c40d8697101500ce013810710321f0c01983fb02160b440fd825b08a6204c40e84330939042e4058151103900ce3e185ab08a60fec08582c71036202c01982750c9e085417c8814821710fc21d892a820f009c5c94033820e2062013c13b0066009c4064033827600cc0138820809f0fe441140338066009c08880c502763444027810d0b5a14144b9884b089e11bc338865d10a6213441a810b109d04462d685a70276215442587f710a6076c426410b874e)))) (q (q (ReplayFast.packedGroup 6 0x42e0fd89c281eb04fc07a4107820e046c08b8ae0820f2cdc08c8ade81ff12f429240f5801602b2078c8b7025a244a075cb9b1626046460b40e39142235c46f813711c1038655381330c55021607087c1027a0212070c7fd01c21fdc160808501c6200c5a385bd1009038e2e0808481c304fc04240db95ea2e7408d8b78805f0a6c0178222812b240409d85ad0a56002c056804300ee0a9c049c9dd0099024604980910a160252062c1a3095e11e205cc45b025d02c609b803880ab0d24016818f00aa129c02f81990bb2175c650862f02aa1a24162879080230044551400b8022002a056c011112d02ae00883a2814f00441ff40a5802220fa04ec0111119025e00887d4812b004447d40938022242a048c01111f90216008880080ef0044428406980222262027c0111059013600888848087004444a403d80220e8201cc01110f500ce0088816804f0a340f340238b161634012401b8022218200acb4710b9004601e80c5004e024c00a80db1066006c0ac8023105600cc3e280c10276007c08587211042044c00880a1103e034465a80bd009d00ce00a80331042036c41986d1003605644188023004e031441380e10fe600e42e1882e80730ab4167812308a216141fd82f10b420c5c2ff82150fba0de433884f309e214b4078839509d20d9431086528067005401380c5104e006c418815901b620cc14182a7142620bc40f80430fe607240f984dd0fbd006e00a80db1066031401380770fe6008c2dc85bf105620bc41082c3054a209c54d846d05c6189c0da881f0e421f1200ac01507f20fcc0c384db10b9005600a8085009a00cc00d813b0b8601a200dc04d010a00540198451004e00e416481ab0122006c16d80c1148603bc04a896d140a10aa04ac04d002a021401984510161006e3ec801b0f910246448801b109d00e62288843013a20d2019c5bf0b0a009c019841501220b240fc81ab012a025c16d80c1148603bc28282a3154e10ac313816f03d600e204bc027018a01dc3e087c905520b8c2dc87d6812b213c15182e30b72223a048c033087620ea019c0c5004e01dc22880db08de19ec2ea8aa7106a1fdc20582a90b72029200ac08501b61f6c177801501b6227c155843f009a00cc4224015810a013406d88450fb602e41778027018a01dc06d880705520af404a8014810b013404b80a7010a170c048408581560b1c0a880848157210c07588408123114c291809108de10fc4b68a131085029e2df8bac812319c433d8c610baa02445538834812f013404b80db108a1a5c44f4097804e031403b845301b6211440380f5055205942df8856809b02ac04b804d027602b43ec40698fae03ac3ec404d804e025c055806908a203fc055812b00d2025c07180a7004e084c06280e918e6041c02640e3804e114407180ff84c629e43388c7308dd038e14c8a47010902c6058846e815716fc04b404d84020b3c062802708d217fc10a80ab0a5603bc0be814d009a10344f74097804601a4228802717261c8442782c31106094c427406980d2036c445809710ae04ec3ed85bb08a6227409a81d4812f036c0b180db012e222c28880b9023901a606d888b04c2227a019c2bd01720052013c0e300d200cc01380ff08a20444553862d0cb60754409411180d2203207fc06901fd02c633d85d5154e04e2034c033027601a4019802708a204440ea884d016221da088c6710cf61ac42ea829d154e212a071c13b0065025e071888a80d300cc09d809501b600cc013888b10ae0afc05c82ea806700cc3e18033012e01a43e280ad84c21f42034c0690066025c08882cd08a21f143e882eb015a1f22058c4f50ac101a601980db0fb500ce0588069006609844094069829202c403482cf0066114c40d881305d616fc4064149816203fe06d881c816303fc0588097026e209c130887681ff025c058843f01b603fc130888a81ff0b2c06d80ff129502c6058813710fe11a412e40b181b60b2c04a8ccd0fba02c444040ff87e61f74058894681d710fc228814e812b025406dc03d01d616d406d8465004e32bc2d3852b02ba031401181470182007c1048239022605bc07785eb01fe2b5c49840db81d6008c2d380db0b5a05240b088b3115e22c445582f507f6113c45382bd0035058601185a701b616b40a480eb08a60b040b082a70bea03ec4a682f5126505860758830829303ac2da88a9127e24ec49e843f05ea05c206dc5a7018a03ac0198183057e0524459843f054e058445880db114622ac45681ef036d058607580330292169c4598183057e17d422788aa829316b42298183057e03ac0a485f5105d05262298183057e169c075894f07f605240588161149d060e2d380eb0b6a22a449f843f03060fcc49c4183859603ac2da87dd016224da0b8c607125d058621d894882bb03ac2da8820829325142fa894281d716b4075413990aa098442640eb8b4e03aa09ac6750267174c0f4411d88760a8c0ea80150ce609f430b820a81d703ac08e8261110d047607583fb0a1e2f1c68d40eb9136031410385b507f6008c44880eb023a0bd409a801f05710476099811d0272222440d8305057e09fa08ec5b50266008c448852308c2047209ccc6b018904d6103826d01d2122c16f81250b1202fc060810b0a96151411c8011039a0f4c18c81cf11110476402887f1036) (ReplayFast.packedGroup 6 0x4745ef804500da132404f80c707ae13840e980770316016200acb27161e2cbc5988b2309c612ec1c7803d0c961a2c03584f9160e074c0b9400f802a033c037800f00ce011200ac065006e0cca007c067070e033c0658065098e01a46498b5f001e062c02d400f80ce0e1c06580cf00ca324c5af8069001e31ac4de8017002a0172033c11d00cd01be03780d1006e1a92037c0cd00ca01bc01bc0d3006e062c08e8067098e324c034805b045a2d7a02dc00f002a01fc0398bdb163a30cc03d805b011a2db40658b4880ff0004062809080e7024c5838b3100b608b45754015802a0162034cc3100d2312201bc03b023a019c01b84c709c212bc04a80cf019601fc64981e5002e2d7c07288d8806f00ec2b484ab024a15cc2908501195a0f7200ac015006e2c7202ec00116b62f345d7805b179500c60eb8030808b040c02e80650d260c74022809480bb017406680cf0206187c1bd8095052a078c0f28b5f1235017606680cf0206300c61c8b4f16e60174047861f185607646258397016a17a43428635012d019e04e804d110d0196033807300ce02c458e8065164502c603380750126309a056c0f3004902560e580b0802f003c398801715fd024604a80910126036a048cb110122303a03fc07f015a2ccc0498c348017035c005409f813e002a034c069001501de03b800a825b0c940054047808e002a095cb7d0015049622f800a82431004005411f8b66002a08ec5c10015045623d800a822711dc0054111888e002a085c3270015041609e800a820711f400540ff806e2f1207ecc830175037e249860c81af0eb4192404f89b206e40274021824e008200bc091002e2bec0c68b02815b02b403f40b183860212039c09100e6005c58c40ad8122005c58f40a5822a2cfa04fc4470cad025e04b80d7002e01cc6144097989230c40328c42805b00b40c98080812b303460b809f162501fe04a8c2e80d7138c0eb84bd09f1019e0338c2b163601fc612406780ce027c0358c3880cf2c840338b26812b2cb404f8c4c80ef11f45de4069802e024c23e8b2e808704fc0214039965e01d46214033854a0212007c0df17f6300c0498b0e8017025c01c800f0066025403484f5008601dc00580ad054e0eea04bc141008704ec2e180b1012e010c052815101f902c609d8097001200cc05880fd8b6a01a207ac38f07222daa073c0e716e501c60c08071078a0f045cf40e796de0f0c5aa40e591ba143446d40df81be024400b8b0a81bf2c3404f8bf880b70e4c25e805b03ba109206dc0171629035e61d80671859030e1568084818321dc43e8b4710fd02fe121823081030cf404040ab867a02aa05dc33d0621029e19e80a680fb0cf4195401580fa005204fc34f002902761fe801481270d3400a407b80f60052048c3510029022e1f6801480ff0d2400a4075868e0052039c345002901ae1a1801480cf0d0400a4065867e005202dc05b01fd00fe256803e809f008c0a5401786960052006c00d002e039a026c3f5002901262a185491986109c1b68108808f133403a833a808301ac1c2401f81b6166408b811915d900762a7801f022e046c57b4017803a005c063403b8b7a002a013c13f0015007e5c68b7b02322bca008c42d075a1594010400f8022133c00884dd0182003c16d8a43020a184c0c48208802304f409d809500161712007c13b027a002c060800f047217140088209027a05bc060800f0472029404e80f9009d004600780c105b6004430d8683052e15b4672401185b60304007817f09ae15f41018026801f04f40078687080d003e09d813d0016007c0a385c5003e03f4081813d00ce01cc00a80c10aba137400780d119fa0534020838d0125003e09e801f09ba15740a38067002a04ec03c8049008200ec008807700d20b0c0078120803f019c09e807301de04ec00580c105b617b466080bb00ca022c00f85ad009a09a4023401f827604f403c800b013e047c2f7862b019e030400f809103ca00e40f1807e817717b4660813d00ce030405d809f03ca13dc01c8c1716d20e4c06f40bb998204f403980150aba137426b80410642024e008829280cf136c09d813d0016019c0a385c480cf04ec09e800b01820b6c06b85ed1982059c03385c5170602fc32080c30021019e09d84df04e1013e03480a501ca0272026c04f00d202940ca809c808f05ec2e2815f004e145c114836f1405010616d80c1008e01041448480808f07ec06b404180860b6c0928a630082097c0a28d008083007c2f6854109b6030416d81e70512035c00f825501a226f42bb822a8037041c59d40118022013a00ac01510ca16f400d40158036005409f8846802b006c00a85c110c50056020886705860052020c01b0b5e218c09e87cb0582005201dc04f054601da004c2f3027e002c09d85b5001202b404b806914f21a9c340804c801304fc004804e805f0b546754009805e0bdc004824d01260212004c25b05aa28c40fd825b027600ec004855114d6338a01dc2af03f600bc241825b027e002c085402f853e05dc0bf8009827e002c0fd825b14d60abc17b85c3001200bc5dd822702160bf414f8257032e019c52881df01a1002609f800b03f6096c535813b055e0b5411a8ce302120104023803b001215a414f8ccf01a2008c0ef80ba812704fc0bb852b01ea0ab42e180930085)) (q (ReplayFast.packedGroup 6 0x4440828121004a0164008845b065e137c0338015000e01240f28271003e038c07d816911a90006028800300ba137c051841f01960414012845b06e60d5400080ab0ca2177c18984d100460d8c02181130076011403681530706002c01f80af07222c940168c008017041401280110262318431382e700ba136c08f8043020a1f8403983ab001d000e082805d06be0094028845b06e60d5400080ab0c9a178c1b184df062a04440688657001606ec01b8409001a000c00d400b820a0174012801106c60344054800a8023047c02182cf0582215a005c03b008601b4082802502623184313800b05ce2152005c5f718ca010c02e84db001602144268a4d10a5002e6308627020a103c01240098cde01ba000c0510206009c004800b00b22c4c5948b2b072e2ba40658b2b00ba136c26f804304e200ac4ec8b0d00522b8c008801d0432087410b8001006a1cc40184011961a13dc00c8b0500c20232005c00b019a00f2005c103020a009422d8123019a01740448083019e00ec043804309b6047c138800b01de121401c81090202042c65583a50756004405f806d00ee05942fb85fd10aa215c07180f118ca106462a8137001e247201cc10300ba136c00480cd020a012c02083e700fd002e02e808909b6010c138800b008e00e2025c1f516e5002e02e81150226040c0138029001604b41ef80bd085a154402740478206041401280cd001203dc07383971745010602e84db007601d201cc05d09b600ec021811f020a01ba015c273162500a602e8129024e02f44eb40278206011c0138079001215f40148a3514662e8400e805b15ba05e4000827107e206745d28055172900a602380790afa0164004805700ba13dc014802b0002335c39880810bb2175c6508cc900ba041408783bf00fa010c23f8b348057068c076402989ee01e41178241048e006401c8cd7005200ac0d18add1672287c0268a768033091c12084f7095a062c3988a770096006420f805f08620374026820d0082034202fc1ff001e0c8a01cc03917c2017c5f1405b845e01e45cc8ba1003a2b740008cd70326017c01c8ba7048a2e5201cc05700720172026c1c51379011e03c808b004e2e6c02e804706be305a023c26f02362e02013c0ef00f2009c08180ea804f009c07780790206182a01cc0b70f2100d60d08cf2804f040c0138193000203bc03c8034804f03bc03c802719ae040c01acadd0039009e02e800900ae02042eb8cc9006a04640138103189e2f842b88245033a03b201ac3c7097e01f2013ccc90c5e130c0234009820600245908c3900b2046408d8b9f04de2e2a004c103187201740448363184a30442be805b171600245ee802700ca0134000863902da086c3478207187e045c5cf806309f6157c2fd4009987201741b18c2500b62e2c1d880351822021c041808917fa2aac0cd8b59033e132406a8581001200040388c3b037e00e202dc05d182215f41b18c251872020c0448add0002050c254806503362d640cf8c3d1882002425c805b0c7e30ec1038c3f09c60ebc27d855f06c10196608805d06c62ff45ee818d004f01746128c39011215f40358b8b00ca0ebc61f8cbb004e18fa032c06500020174612806917f901ae032800100ba309461c8bfd076201a607f81bd019e2d2a032c05d0afa309461c808902da2b7410d8b8b187e0ec447981170abe2e7c031cc4100861212026cbfd00ba06340008c1102da2b7410d8b8b187e00d41d884a5017501163078050807b014401e8c11008a306a01ec0f5009a305201cc4a9007200f41038062808f05d407c807c807f0e4c028403196562cb4582803115c5009601d80430f921f6401f87d1004a0b0c5a3403f823e1f6a012c11d0fad007e00784910316061406f803f019e0e1a003c111008e001c059830d0091003e081800f0206136c03d806909a20164256806b07020c540c5801f007612c4012811102261394032866d01b230da00fc07b00d2136c0818059095a0c540c58a7f008609cc268806b070202b406f80e9139a007a045c10300b101fe1f7888680eb010c08f806f910601d4037407b807e040c007806789a2019a03bc099017101d644783b7168e2242039c06f0fa2259c4b58a4712dd01be427885710a608fc3e4406d8186311c42a406b822200941b5838880d301741aa84c700cf044426c84750049019601288ff02d50176081800e80b7069c139405986ce0192028c11d10fa01640818051001d0166021884a80a300ec08f84db00a226a416180c080a3047c028810511920b045a389a080a30b0c289404d87262d92022c38f072e2d9a01ec0a70cca02ea01cc4a901fa055a00dc107003602945724037839631ec53f401790aa21244108adb10a500564de8334801f005401f800e802b003c00a88f901a100563048015002e01340458882802f003c25680cb020a29241908111021a0e24085812d06d6131429480510a86009200ac0cb020a003c00b860914920dcc04f8014802f1824007801700ea300c01b8ac1032606440008be100da0f5a01bc01700ea032c5a78039006e067460b403780ea300c6248057006d00e603a8c49169e300c02b800f007a0c0401c403d80ea300c5a78c490052015c000805903a600e6679803797c202346254017987200e45ff80cb169a07040148ab1001e12b40828c450192) (q (ReplayFast.packedGroup 3 0xda401d800900ba136c08f8007000a210c418881b024a04840d6862719d200cc02981af18f6026c17d802f0041002e004805d09b6047c003800110e2227444384410016223c09281210076226c028800d86d206b4196400b800e1614004857900a1002602e84db023e001c00080431092215c4298151148e20d44278125024200ec42a884b088a04dc1b4880d035a0b543538d0f002e021417d8c7d02fa004a003c10500490016448810511361f6411f889e800700ec0ad40018076000c0008c6b008601b402e84db023e0414012800900e5000e0008c6b008601b402e83870142032c067812b086a014400284db023e) (ReplayFast.packedGroup 2 0x12047c003800b000219bc523800280030024000800b00ba047c00380051106222c4358125024200ec4448051088a0032002c009000e0b0408f8b47000a00ec44f40058012001c1608b47001e05440708004801f000401d8872800b11040038051026e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19963 : (runProg 6 (evenMask 217) (s19963,get4 s19963 0) p19963).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1_H4_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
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
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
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
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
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
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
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
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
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
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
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
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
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
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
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
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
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
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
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
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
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
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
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
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4129 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4137 := (m.poolC true [13, 25] [16] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5989 := (m.poolC false [3, 33] [12] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 34] [12] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6001 := (m.poolC false [3, 43] [12] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6261 := (m.poolC false [10, 39] [12] 0 0 (by decide))
  have Z6263 := (m.poolC false [10, 39] [60] 0 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 43] [12] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  intro h12 h14 h28 h64 h72 h76 h78 h80 h88 h103 h104 h106 h116 h120 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u52 := (R u116 Z2628 116)
  have u56 := (R u120 Z2840 120)
  have u119 := (R u128 (R u120 (R u116 Z2871 116) 120) 128)
  have u118 := (R u128 (R u120 (R u116 Z2877 116) 120) 128)
  have good : Claims4 f s19963 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z5097 u14 14) u78 78),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u93 Z1292 93),(R Z6086 u119 119),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2273,(R (R Z7656 u88 88) u119 119),Z2273,Z2273⟩,Z3489⟩,⟨⟨(R Z164 u8 8),(R (R (R Z5171 u14 14) u78 78) u103 103),(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R u29 Z1476 29),(R Z6494 u28 28),(R u29 Z1476 29),(R u29 Z1476 29)⟩,(R u49 Z2491 49),Z3771⟩,⟨⟨Z554,(R Z5473 u103 103),Z554,Z554⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6807 u28 28),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u113 Z2927 113),(R (R Z4178 u14 14) u78 78)⟩,⟨⟨Z983,Z5758,Z983,Z983⟩,⟨Z1957,(R (R Z7240 u28 28) u104 104),Z1957,Z1957⟩,(R u116 Z3098 116),(R Z4526 u106 106)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z5116 u14 14) u78 78),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1353,(R Z6204 u104 104),Z1353,Z1353⟩,⟨(R u109 Z2316 109),(R Z7716 u28 28),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3591⟩,⟨⟨(R u72 Z286 72),Z5197,(R u72 Z286 72),(R u72 Z286 72)⟩,⟨(R u93 Z1499 93),Z6544,(R u93 Z1499 93),(R u93 Z1499 93)⟩,(R u49 Z2528 49),Z3864⟩,⟨⟨(R (R (R u12 Z591 12) u16 16) u28 28),Z5557,(R (R (R u12 Z591 12) u16 16) u28 28),(R (R (R u12 Z591 12) u16 16) u28 28)⟩,⟨(R Z1762 u106 106),(R Z6848 u104 104),(R Z1762 u106 106),(R Z1762 u106 106)⟩,(R Z2993 u106 106),(R Z4224 u103 103)⟩,⟨⟨Z1029,(R (R Z5822 u103 103) u106 106),Z1029,Z1029⟩,⟨(R (R Z2054 u8 8) u56 56),(R Z7370 u104 104),(R (R Z2054 u8 8) u56 56),(R (R Z2054 u8 8) u56 56)⟩,(R Z3235 u64 64),Z4620⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5135 u14 14) u78 78),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1392,(R Z6356 u88 88),Z1392,Z1392⟩,⟨(R u45 Z2334 45),(R Z7774 u104 104),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3644⟩,⟨⟨(R u72 Z334 72),Z5282,(R u72 Z334 72),(R u72 Z334 72)⟩,⟨(R u29 Z1556 29),(R Z6602 u104 104),(R u29 Z1556 29),(R u29 Z1556 29)⟩,(R u49 Z2590 49),(R (R Z4124 u14 14) u78 78)⟩,⟨⟨(R u80 (R (R Z826 u76 76) u78 78) 80),(R Z5617 u103 103),(R u80 (R (R Z826 u76 76) u78 78) 80),(R u80 (R (R Z826 u76 76) u78 78) 80)⟩,⟨Z1820,(R Z6951 u104 104),Z1820,Z1820⟩,Z3034,Z4334⟩,⟨⟨Z1111,Z5978,Z1111,Z1111⟩,⟨Z2197,(R Z7539 u104 104),Z2197,Z2197⟩,(R u128 (R u120 Z3307 120) 128),(R (R Z5058 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z5152 u14 14) u78 78),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1444,(R Z6432 u118 118),Z1444,Z1444⟩,(R u109 Z2420 109),Z3722⟩,⟨⟨Z459,Z5372,Z459,Z459⟩,⟨Z1606,Z6715,Z1606,Z1606⟩,(R u116 Z2678 116),(R (R Z4148 u14 14) u78 78)⟩,⟨⟨Z926,(R Z5726 u103 103),Z926,Z926⟩,⟨Z1859,(R Z7109 u88 88),Z1859,Z1859⟩,(R (R Z3075 u28 28) u64 64),Z4420⟩,⟨⟨(R Z1195 u88 88),(R Z6014 u119 119),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2240,(R Z7605 u104 104),Z2240,Z2240⟩,Z3372,(R (R Z5077 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R Z5102 u14 14) u78 78),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1327,Z6134,Z1327,Z1327⟩,⟨(R (R Z2292 u76 76) u106 106),(R (R Z7680 u88 88) u118 118),(R (R Z2292 u76 76) u106 106),(R (R Z2292 u76 76) u106 106)⟩,Z3500⟩,⟨⟨(R u72 Z186 72),(R (R (R Z5176 u14 14) u78 78) u106 106),(R u72 Z186 72),(R u72 Z186 72)⟩,⟨(R u93 Z1486 93),(R (R Z6504 u28 28) u104 104),(R u93 Z1486 93),(R u93 Z1486 93)⟩,(R u113 Z2506 113),Z3816⟩,⟨⟨Z558,(R Z5487 u103 103),Z558,Z558⟩,⟨Z1729,(R (R Z6818 u28 28) u88 88),Z1729,Z1729⟩,Z2946,(R (R Z4183 u14 14) u78 78)⟩,⟨⟨Z988,(R Z5771 u106 106),Z988,Z988⟩,⟨(R (R Z1974 u104 104) u118 118),(R Z7249 u104 104),(R (R Z1974 u104 104) u118 118),(R (R Z1974 u104 104) u118 118)⟩,(R u109 (R u93 Z3147 93) 109),Z4550⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R (R Z5120 u14 14) u78 78) u106 106),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1357,(R Z6220 u119 119),Z1357,Z1357⟩,⟨(R u109 Z2320 109),(R Z7736 u118 118),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3615⟩,⟨⟨Z300,Z5236,Z300,Z300⟩,⟨(R u29 Z1505 29),(R Z6556 u119 119),(R u29 Z1505 29),(R u29 Z1505 29)⟩,(R u49 Z2532 49),Z3874⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z5565 u103 103),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1788,(R (R Z6858 u104 104) u118 118),Z1788,Z1788⟩,(R Z2998 u106 106),Z4252⟩,⟨⟨(R Z1036 u88 88),(R Z5837 u103 103),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z2107,(R Z7390 u118 118),Z2107,Z2107⟩,(R u128 Z3293 128),(R Z4644 u103 103)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5139 u14 14) u78 78),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1401,(R Z6370 u104 104),Z1401,Z1401⟩,⟨(R u109 Z2363 109),(R (R Z7798 u104 104) u118 118),(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3672⟩,⟨⟨(R u72 Z380 72),(R Z5291 u103 103),(R u72 Z380 72),(R u72 Z380 72)⟩,⟨(R u29 Z1566 29),(R (R Z6614 u104 104) u119 119),(R u29 Z1566 29),(R u29 Z1566 29)⟩,(R u116 (R u113 Z2605 113) 116),(R (R Z4130 u14 14) u78 78)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z5636 u106 106),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1827,Z6994,Z1827,Z1827⟩,Z3041,Z4358⟩,⟨⟨(R (R Z1143 u88 88) u118 118),(R Z5988 u28 28),(R (R Z1143 u88 88) u118 118),(R (R Z1143 u88 88) u118 118)⟩,⟨Z2210,(R Z7544 u104 104),Z2210,Z2210⟩,Z3318,(R (R Z5062 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R (R Z5157 u14 14) u78 78) u103 103),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1454,(R (R Z6452 u28 28) u88 88),Z1454,Z1454⟩,Z2435,Z3735⟩,⟨⟨(R (R (R Z508 u76 76) u78 78) u106 106),Z5379,(R (R (R Z508 u76 76) u78 78) u106 106),(R (R (R Z508 u76 76) u78 78) u106 106)⟩,⟨(R (R Z1630 u16 16) u64 64),(R Z6740 u104 104),(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,Z2752,(R (R (R Z4158 u14 14) u78 78) u103 103)⟩,⟨⟨Z931,(R Z5733 u106 106),Z931,Z931⟩,⟨(R u45 Z1873 45),(R Z7121 u28 28),(R u45 Z1873 45),(R u45 Z1873 45)⟩,(R u116 Z3080 116),Z4450⟩,⟨⟨(R (R Z1199 u88 88) u119 119),Z6038,(R (R Z1199 u88 88) u119 119),(R (R Z1199 u88 88) u119 119)⟩,⟨Z2248,(R (R Z7633 u28 28) u88 88),Z2248,Z2248⟩,Z3384,(R (R Z5083 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z5107 u14 14) u78 78) u103 103),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1342,(R Z6150 u118 118),Z1342,Z1342⟩,⟨(R u45 Z2298 45),(R (R Z7697 u28 28) u104 104),(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3545⟩,⟨⟨(R u65 Z221 65),(R (R Z5181 u14 14) u78 78),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u93 Z1490 93),(R (R Z6520 u28 28) u119 119),(R u93 Z1490 93),(R u93 Z1490 93)⟩,(R u113 Z2512 113),Z3824⟩,⟨⟨(R Z562 u76 76),Z5529,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1736,(R Z6829 u28 28),Z1736,Z1736⟩,Z2962,(R (R Z4188 u14 14) u78 78)⟩,⟨⟨Z995,(R Z5794 u103 103),Z995,Z995⟩,⟨Z1984,(R Z7309 u28 28),Z1984,Z1984⟩,(R Z3179 u64 64),Z4578⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z5125 u14 14) u78 78),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1380,Z6254,Z1380,Z1380⟩,⟨(R u109 Z2324 109),(R Z7749 u118 118),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3620⟩,⟨⟨Z320,Z5244,Z320,Z320⟩,⟨(R u93 Z1528 93),Z6574,(R u93 Z1528 93),(R u93 Z1528 93)⟩,(R u113 Z2556 113),Z3880⟩,⟨⟨(R Z748 u16 16),Z5592,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1811,(R Z6865 u119 119),Z1811,Z1811⟩,Z3005,(R Z4284 u103 103)⟩,⟨⟨(R u93 Z1076 93),(R Z5850 u106 106),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z2151,(R (R Z7501 u28 28) u88 88),Z2151,Z2151⟩,(R u128 Z3297 128),(R Z4664 u106 106)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z5143 u14 14) u78 78),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1408,(R Z6402 u88 88),Z1408,Z1408⟩,⟨(R u45 Z2385 45),(R (R Z7810 u104 104) u118 118),(R u45 Z2385 45),(R u45 Z2385 45)⟩,Z3696⟩,⟨⟨(R (R (R u72 Z402 72) u88 88) u104 104),Z5313,(R (R (R u72 Z402 72) u88 88) u104 104),(R (R (R u72 Z402 72) u88 88) u104 104)⟩,⟨(R u93 Z1580 93),(R Z6634 u118 118),(R u93 Z1580 93),(R u93 Z1580 93)⟩,(R u120 (R u116 Z2660 116) 120),(R (R Z4137 u14 14) u78 78)⟩,⟨⟨Z904,(R Z5655 u103 103),Z904,Z904⟩,⟨Z1836,(R Z7017 u118 118),Z1836,Z1836⟩,Z3045,Z4378⟩,⟨⟨(R (R Z1147 u88 88) u118 118),Z5993,(R (R Z1147 u88 88) u118 118),(R (R Z1147 u88 88) u118 118)⟩,⟨Z2224,(R (R Z7567 u28 28) u88 88),Z2224,Z2224⟩,Z3331,(R (R (R Z5066 u14 14) u78 78) u106 106)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z5162 u14 14) u78 78),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1464 u76 76),(R Z6460 u88 88),(R Z1464 u76 76),(R Z1464 u76 76)⟩,(R (R Z2459 u16 16) u64 64),Z3758⟩,⟨⟨(R u12 Z513 12),Z5388,(R u12 Z513 12),(R u12 Z513 12)⟩,⟨(R u128 (R u80 Z1648 80) 128),Z6755,(R u128 (R u80 Z1648 80) 128),(R u128 (R u80 Z1648 80) 128)⟩,Z2801,(R (R (R Z4163 u14 14) u78 78) u106 106)⟩,⟨⟨Z941,Z5738,Z941,Z941⟩,⟨(R Z1920 u103 103),Z7138,(R Z1920 u103 103),(R Z1920 u103 103)⟩,(R u116 Z3087 116),Z4470⟩,⟨⟨Z1206,(R Z6058 u28 28),Z1206,Z1206⟩,⟨Z2254,(R (R (R Z7638 u28 28) u88 88) u118 118),Z2254,Z2254⟩,Z3437,(R (R Z5088 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z5112 u14 14) u78 78),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1347,(R Z6186 u88 88),Z1347,Z1347⟩,⟨(R u45 Z2312 45),(R (R (R Z7707 u28 28) u104 104) u118 118),(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3572⟩,⟨⟨(R (R Z273 u8 8) u14 14),(R (R Z5186 u14 14) u78 78),(R (R Z273 u8 8) u14 14),(R (R Z273 u8 8) u14 14)⟩,⟨(R u93 Z1494 93),Z6536,(R u93 Z1494 93),(R u93 Z1494 93)⟩,(R u113 Z2519 113),Z3854⟩,⟨⟨(R u12 Z574 12),(R Z5543 u103 103),(R u12 Z574 12),(R u12 Z574 12)⟩,⟨Z1757,Z6839,Z1757,Z1757⟩,Z2979,Z4206⟩,⟨⟨(R u116 Z1019 116),Z5815,(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨Z2032,(R (R Z7335 u88 88) u104 104),Z2032,Z2032⟩,(R u128 Z3197 128),(R Z4592 u103 103)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R Z5130 u14 14) u78 78) u103 103),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1385 u28 28),(R Z6278 u119 119),(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨Z2329,(R Z7769 u104 104),Z2329,Z2329⟩,Z3637⟩,⟨⟨(R u72 Z328 72),Z5268,(R u72 Z328 72),(R u72 Z328 72)⟩,⟨(R Z1552 u78 78),(R Z6586 u119 119),(R Z1552 u78 78),(R Z1552 u78 78)⟩,(R u49 Z2586 49),Z3886⟩,⟨⟨Z776,(R Z5601 u106 106),Z776,Z776⟩,⟨Z1815,(R Z6909 u104 104),Z1815,Z1815⟩,Z3018,Z4322⟩,⟨⟨(R u93 Z1088 93),Z5867,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z2159,(R Z7523 u104 104),Z2159,Z2159⟩,(R u128 (R u120 Z3301 120) 128),Z4698⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z5148 u14 14) u78 78),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1412,Z6412,Z1412,Z1412⟩,(R u45 Z2396 45),Z3710⟩,⟨⟨(R u65 Z441 65),(R Z5333 u106 106),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u93 Z1592 93),(R Z6680 u118 118),(R u93 Z1592 93),(R u93 Z1592 93)⟩,(R u120 (R u116 Z2666 116) 120),(R (R Z4143 u14 14) u78 78)⟩,⟨⟨Z920,Z5693,Z920,Z920⟩,⟨(R u116 Z1852 116),(R Z7087 u104 104),(R u116 Z1852 116),(R u116 Z1852 116)⟩,Z3049,Z4402⟩,⟨⟨Z1158,(R Z6000 u104 104),Z1158,Z1158⟩,⟨Z2236,(R Z7581 u28 28),Z2236,Z2236⟩,Z3352,(R (R Z5071 u14 14) u78 78)⟩⟩,⟨⟨⟨Z141,(R (R (R Z5166 u14 14) u78 78) u103 103),Z141,Z141⟩,⟨(R u29 Z1471 29),(R (R Z6474 u88 88) u118 118),(R u29 Z1471 29),(R u29 Z1471 29)⟩,(R u80 Z2474 80),Z3763⟩,⟨⟨(R u12 Z522 12),Z5441,(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6795 u28 28),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R Z2810 u56 56),(R (R Z4168 u14 14) u78 78)⟩,⟨⟨Z967,Z5750,Z967,Z967⟩,⟨Z1937,(R Z7177 u28 28),Z1937,Z1937⟩,Z3094,Z4508⟩,⟨⟨(R u29 Z1255 29),(R Z6070 u104 104),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u12 Z2260 12),(R (R Z7644 u88 88) u104 104),(R u12 Z2260 12),(R u12 Z2260 12)⟩,Z3463,(R (R Z5093 u14 14) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z5099 u14 14) u78 78),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u93 Z1293 93),Z6114,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2276,(R (R Z7660 u88 88) u104 104),Z2276,Z2276⟩,Z3491⟩,⟨⟨(R u72 Z174 72),(R (R (R Z5172 u14 14) u78 78) u106 106),(R u72 Z174 72),(R u72 Z174 72)⟩,⟨(R u29 Z1483 29),(R Z6496 u28 28),(R u29 Z1483 29),(R u29 Z1483 29)⟩,(R u49 Z2493 49),Z3773⟩,⟨⟨Z555,Z5480,Z555,Z555⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6808,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u113 Z2933 113),(R (R Z4179 u14 14) u78 78)⟩,⟨⟨Z984,Z5759,Z984,Z984⟩,⟨Z1968,(R Z7241 u28 28),Z1968,Z1968⟩,(R u45 (R u29 Z3115 29) 45),Z4530⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z5117 u14 14) u78 78),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1354,Z6208,Z1354,Z1354⟩,⟨(R u109 Z2317 109),(R (R Z7725 u28 28) u118 118),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3595⟩,⟨⟨(R u72 Z289 72),Z5209,(R u72 Z289 72),(R u72 Z289 72)⟩,⟨(R u29 Z1501 29),(R Z6550 u118 118),(R u29 Z1501 29),(R u29 Z1501 29)⟩,(R u49 Z2529 49),Z3866⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z5558,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R Z1763 u106 106),Z6849,(R Z1763 u106 106),(R Z1763 u106 106)⟩,Z2994,Z4242⟩,⟨⟨(R u116 Z1030 116),(R Z5825 u103 103),(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨(R (R Z2056 u8 8) u56 56),(R (R Z7373 u104 104) u119 119),(R (R Z2056 u8 8) u56 56),(R (R Z2056 u8 8) u56 56)⟩,Z3237,(R Z4628 u103 103)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5136 u14 14) u78 78),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1394,(R Z6358 u28 28),Z1394,Z1394⟩,⟨(R u45 Z2335 45),(R Z7777 u118 118),(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3645⟩,⟨⟨Z340,Z5284,Z340,Z340⟩,⟨(R u29 Z1557 29),(R Z6604 u104 104),(R u29 Z1557 29),(R u29 Z1557 29)⟩,(R u49 Z2591 49),(R (R Z4126 u14 14) u78 78)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5629 u103 103),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1822,Z6952,Z1822,Z1822⟩,Z3035,Z4336⟩,⟨⟨Z1114,(R Z5982 u88 88),Z1114,Z1114⟩,⟨Z2198,(R (R Z7541 u104 104) u118 118),Z2198,Z2198⟩,(R u128 (R u120 Z3308 120) 128),(R (R Z5059 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z5154 u14 14) u78 78),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1446,(R Z6434 u119 119),Z1446,Z1446⟩,(R u109 Z2421 109),Z3724⟩,⟨⟨(R u12 Z475 12),Z5373,(R u12 Z475 12),(R u12 Z475 12)⟩,⟨(R (R Z1627 u16 16) u28 28),(R Z6723 u104 104),(R (R Z1627 u16 16) u28 28),(R (R Z1627 u16 16) u28 28)⟩,(R u49 Z2682 49),(R (R Z4150 u14 14) u78 78)⟩,⟨⟨Z927,(R Z5729 u103 103),Z927,Z927⟩,⟨(R u116 Z1860 116),(R Z7111 u88 88),(R u116 Z1860 116),(R u116 Z1860 116)⟩,(R (R (R Z3077 u28 28) u52 52) u64 64),Z4422⟩,⟨⟨(R (R Z1196 u88 88) u119 119),(R Z6016 u119 119),(R (R Z1196 u88 88) u119 119),(R (R Z1196 u88 88) u119 119)⟩,⟨Z2241,(R Z7610 u104 104),Z2241,Z2241⟩,Z3373,(R (R Z5079 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z5103 u14 14) u78 78),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1330 u28 28),Z6136,(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨(R Z2293 u76 76),(R Z7688 u28 28),(R Z2293 u76 76),(R Z2293 u76 76)⟩,Z3501⟩,⟨⟨(R Z191 u76 76),(R (R (R Z5177 u14 14) u78 78) u106 106),(R Z191 u76 76),(R Z191 u76 76)⟩,⟨(R u93 Z1487 93),(R (R Z6514 u28 28) u118 118),(R u93 Z1487 93),(R u93 Z1487 93)⟩,(R u113 Z2508 113),Z3818⟩,⟨⟨(R Z559 u76 76),Z5501,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨Z1730,(R Z6819 u88 88),Z1730,Z1730⟩,Z2947,(R (R Z4184 u14 14) u78 78)⟩,⟨⟨Z989,Z5780,Z989,Z989⟩,⟨(R Z1975 u118 118),(R Z7257 u104 104),(R Z1975 u118 118),(R Z1975 u118 118)⟩,(R u109 (R u93 Z3150 93) 109),Z4556⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z5121 u14 14) u78 78),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1358,Z6224,Z1358,Z1358⟩,⟨(R u109 Z2321 109),(R Z7741 u104 104),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3616⟩,⟨⟨Z314,(R Z5239 u103 103),Z314,Z314⟩,⟨(R u29 Z1507 29),(R Z6570 u104 104),(R u29 Z1507 29),(R u29 Z1507 29)⟩,(R u116 (R u113 Z2550 113) 116),Z3875⟩,⟨⟨Z724,(R Z5570 u106 106),Z724,Z724⟩,⟨Z1789,(R (R Z6859 u104 104) u119 119),Z1789,Z1789⟩,Z2999,Z4254⟩,⟨⟨Z1042,(R Z5838 u106 106),Z1042,Z1042⟩,⟨(R u109 Z2121 109),(R Z7490 u28 28),(R u109 Z2121 109),(R u109 Z2121 109)⟩,(R u128 Z3294 128),(R Z4647 u103 103)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R Z5140 u14 14) u78 78) u103 103),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1404,(R Z6372 u104 104),Z1404,Z1404⟩,⟨(R (R Z2381 u78 78) u106 106),(R (R Z7799 u104 104) u119 119),(R (R Z2381 u78 78) u106 106),(R (R Z2381 u78 78) u106 106)⟩,Z3689⟩,⟨⟨(R u80 (R u72 Z381 72) 80),(R Z5295 u106 106),(R u80 (R u72 Z381 72) 80),(R u80 (R u72 Z381 72) 80)⟩,⟨(R u29 Z1567 29),(R (R Z6616 u104 104) u119 119),(R u29 Z1567 29),(R u29 Z1567 29)⟩,(R u113 Z2616 113),(R (R Z4132 u14 14) u78 78)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z5637 u106 106),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1829,(R Z7001 u104 104),Z1829,Z1829⟩,Z3042,Z4366⟩,⟨⟨(R (R Z1144 u88 88) u118 118),Z5989,(R (R Z1144 u88 88) u118 118),(R (R Z1144 u88 88) u118 118)⟩,⟨Z2211,(R Z7547 u118 118),Z2211,Z2211⟩,Z3319,(R (R Z5063 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R (R Z5158 u14 14) u78 78) u106 106),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1457,(R Z6454 u88 88),Z1457,Z1457⟩,(R Z2456 u64 64),Z3737⟩,⟨⟨(R (R Z509 u76 76) u106 106),Z5380,(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨(R (R (R Z1631 u16 16) u28 28) u64 64),Z6741,(R (R (R Z1631 u16 16) u28 28) u64 64),(R (R (R Z1631 u16 16) u28 28) u64 64)⟩,Z2753,(R (R (R Z4159 u14 14) u78 78) u103 103)⟩,⟨⟨Z932,(R Z5735 u106 106),Z932,Z932⟩,⟨(R u109 Z1905 109),(R (R Z7124 u28 28) u119 119),(R u109 Z1905 109),(R u109 Z1905 109)⟩,(R u128 (R u116 Z3083 116) 128),Z4458⟩,⟨⟨(R Z1200 u119 119),Z6046,(R Z1200 u119 119),(R Z1200 u119 119)⟩,⟨(R u12 Z2249 12),(R (R Z7634 u28 28) u88 88),(R u12 Z2249 12),(R u12 Z2249 12)⟩,Z3385,(R (R Z5085 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z5108 u14 14) u78 78) u106 106),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1343,(R Z6154 u119 119),Z1343,Z1343⟩,⟨(R u45 Z2300 45),(R Z7698 u28 28),(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3546⟩,⟨⟨Z244,(R (R Z5182 u14 14) u78 78),Z244,Z244⟩,⟨(R u93 Z1491 93),(R Z6524 u28 28),(R u93 Z1491 93),(R u93 Z1491 93)⟩,(R u113 Z2513 113),Z3825⟩,⟨⟨(R Z563 u76 76),Z5539,(R Z563 u76 76),(R Z563 u76 76)⟩,⟨Z1750,(R (R Z6831 u28 28) u104 104),Z1750,Z1750⟩,Z2965,Z4194⟩,⟨⟨Z1001,(R Z5795 u103 103),Z1001,Z1001⟩,⟨Z1987,(R Z7312 u104 104),Z1987,Z1987⟩,(R Z3181 u64 64),Z4580⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z5126 u14 14) u78 78),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1381 u28 28),(R Z6261 u104 104),(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨(R u109 Z2325 109),(R Z7750 u119 119),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3632⟩,⟨⟨(R Z321 u8 8),Z5245,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R u93 Z1531 93),Z6576,(R u93 Z1531 93),(R u93 Z1531 93)⟩,(R u113 Z2557 113),Z3881⟩,⟨⟨(R u80 Z755 80),Z5595,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R Z1812 u103 103),Z6866,(R Z1812 u103 103),(R Z1812 u103 103)⟩,Z3006,(R Z4288 u106 106)⟩,⟨⟨(R u93 Z1077 93),(R Z5851 u106 106),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z2156,(R (R Z7504 u88 88) u104 104),Z2156,Z2156⟩,(R u128 (R u120 Z3298 120) 128),(R Z4666 u106 106)⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z5145 u14 14) u78 78),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1409,(R Z6404 u88 88),Z1409,Z1409⟩,⟨(R u45 Z2386 45),(R (R Z7823 u118 118) u119 119),(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3704⟩,⟨⟨Z406,Z5318,Z406,Z406⟩,⟨(R u93 Z1581 93),(R Z6636 u118 118),(R u93 Z1581 93),(R u93 Z1581 93)⟩,(R u120 (R u116 Z2661 116) 120),(R (R Z4138 u14 14) u78 78)⟩,⟨⟨Z906,Z5658,Z906,Z906⟩,⟨Z1846,(R Z7029 u118 118),Z1846,Z1846⟩,Z3046,Z4382⟩,⟨⟨Z1148,Z5994,Z1148,Z1148⟩,⟨Z2225,(R (R Z7570 u88 88) u104 104),Z2225,Z2225⟩,Z3333,(R (R Z5067 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z5163 u14 14) u78 78),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1465 u76 76),(R (R Z6462 u88 88) u104 104),(R Z1465 u76 76),(R Z1465 u76 76)⟩,(R (R Z2460 u16 16) u64 64),Z3759⟩,⟨⟨(R u12 Z517 12),(R Z5400 u106 106),(R u12 Z517 12),(R u12 Z517 12)⟩,⟨(R u128 (R u80 Z1651 80) 128),(R Z6756 u104 104),(R u128 (R u80 Z1651 80) 128),(R u128 (R u80 Z1651 80) 128)⟩,Z2804,(R (R (R Z4164 u14 14) u78 78) u106 106)⟩,⟨⟨Z959,Z5740,Z959,Z959⟩,⟨Z1924,(R Z7145 u104 104),Z1924,Z1924⟩,(R u128 (R u116 Z3089 116) 128),Z4476⟩,⟨⟨Z1212,Z6062,Z1212,Z1212⟩,⟨(R u12 Z2255 12),(R (R (R Z7639 u28 28) u88 88) u119 119),(R u12 Z2255 12),(R u12 Z2255 12)⟩,Z3439,(R (R Z5089 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z5113 u14 14) u78 78),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1348,(R Z6192 u28 28),Z1348,Z1348⟩,⟨(R u109 Z2313 109),(R (R (R Z7708 u28 28) u104 104) u119 119),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3574⟩,⟨⟨(R u72 Z276 72),(R (R Z5190 u14 14) u78 78),(R u72 Z276 72),(R u72 Z276 72)⟩,⟨(R u93 Z1495 93),(R Z6538 u104 104),(R u93 Z1495 93),(R u93 Z1495 93)⟩,(R u113 Z2521 113),Z3856⟩,⟨⟨(R u12 Z580 12),(R Z5551 u103 103),(R u12 Z580 12),(R u12 Z580 12)⟩,⟨(R Z1759 u106 106),(R Z6840 u104 104),(R Z1759 u106 106),(R Z1759 u106 106)⟩,Z2985,Z4210⟩,⟨⟨Z1023,Z5816,Z1023,Z1023⟩,⟨Z2035,(R (R Z7345 u28 28) u104 104),Z2035,Z2035⟩,(R Z3209 u118 118),(R Z4596 u106 106)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R Z5131 u14 14) u78 78) u106 106),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1388,(R Z6280 u119 119),Z1388,Z1388⟩,⟨(R u45 Z2330 45),(R (R Z7771 u104 104) u118 118),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3639⟩,⟨⟨(R u72 Z329 72),(R Z5270 u106 106),(R u72 Z329 72),(R u72 Z329 72)⟩,⟨Z1553,(R Z6588 u119 119),Z1553,Z1553⟩,(R u49 Z2587 49),(R Z3946 u106 106)⟩,⟨⟨(R u80 (R u72 Z811 72) 80),Z5602,(R u80 (R u72 Z811 72) 80),(R u80 (R u72 Z811 72) 80)⟩,⟨(R Z1817 u103 103),Z6910,(R Z1817 u103 103),(R Z1817 u103 103)⟩,Z3023,Z4326⟩,⟨⟨Z1095,Z5954,Z1095,Z1095⟩,⟨Z2160,(R Z7531 u104 104),Z2160,Z2160⟩,(R u128 Z3303 128),Z4722⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R (R Z5149 u14 14) u78 78) u103 103),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1440,Z6416,Z1440,Z1440⟩,(R u45 Z2397 45),Z3713⟩,⟨⟨(R u65 Z446 65),Z5337,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u93 Z1593 93),(R Z6682 u118 118),(R u93 Z1593 93),(R u93 Z1593 93)⟩,(R u120 (R u116 Z2671 116) 120),(R (R Z4144 u14 14) u78 78)⟩,⟨⟨Z921,Z5699,Z921,Z921⟩,⟨Z1853,Z7088,Z1853,Z1853⟩,Z3050,Z4410⟩,⟨⟨Z1164,Z6001,Z1164,Z1164⟩,⟨Z2237,Z7590,Z2237,Z2237⟩,Z3353,(R (R Z5072 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u12 Z150 12),(R (R (R Z5167 u14 14) u78 78) u103 103),(R u12 Z150 12),(R u12 Z150 12)⟩,⟨(R u29 Z1472 29),(R (R Z6476 u88 88) u118 118),(R u29 Z1472 29),(R u29 Z1472 29)⟩,(R u128 (R u80 Z2477 80) 128),Z3764⟩,⟨⟨Z531,Z5449,Z531,Z531⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6796,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u49 Z2895 49),(R (R Z4170 u14 14) u78 78)⟩,⟨⟨Z969,Z5751,Z969,Z969⟩,⟨Z1940,(R Z7180 u104 104),Z1940,Z1940⟩,(R u128 (R u116 Z3095 116) 128),Z4512⟩,⟨⟨(R u93 Z1281 93),(R Z6072 u104 104),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u12 Z2261 12),(R Z7645 u88 88),(R u12 Z2261 12),(R u12 Z2261 12)⟩,Z3465,(R (R (R Z5094 u14 14) u78 78) u103 103)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z5100 u14 14) u78 78),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1304,Z6118,Z1304,Z1304⟩,⟨(R (R Z2290 u76 76) u106 106),(R (R Z7668 u88 88) u118 118),(R (R Z2290 u76 76) u106 106),(R (R Z2290 u76 76) u106 106)⟩,Z3495⟩,⟨⟨(R u72 Z179 72),(R (R (R Z5173 u14 14) u78 78) u106 106),(R u72 Z179 72),(R u72 Z179 72)⟩,⟨(R u93 Z1484 93),(R Z6498 u28 28),(R u93 Z1484 93),(R u93 Z1484 93)⟩,(R u49 Z2497 49),Z3811⟩,⟨⟨Z556,(R Z5482 u103 103),Z556,Z556⟩,⟨Z1712,(R Z6810 u104 104),Z1712,Z1712⟩,(R u113 Z2934 113),(R (R Z4180 u14 14) u78 78)⟩,⟨⟨Z985,Z5760,Z985,Z985⟩,⟨(R (R Z1971 u104 104) u118 118),(R (R Z7244 u28 28) u119 119),(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩,(R u45 (R u29 Z3121 29) 45),Z4542⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z5118 u14 14) u78 78),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1355,(R Z6214 u118 118),Z1355,Z1355⟩,⟨(R u109 Z2318 109),(R Z7733 u104 104),(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3613⟩,⟨⟨Z292,Z5213,Z292,Z292⟩,⟨(R u29 Z1502 29),(R Z6552 u118 118),(R u29 Z1502 29),(R u29 Z1502 29)⟩,(R u49 Z2530 49),Z3868⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z5559 u103 103) u106 106),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1765,(R Z6852 u119 119),Z1765,Z1765⟩,(R Z2995 u106 106),Z4248⟩,⟨⟨(R u116 Z1031 116),(R Z5826 u103 103),(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨Z2083,(R Z7374 u104 104),Z2083,Z2083⟩,(R Z3263 u119 119),(R Z4638 u103 103)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5137 u14 14) u78 78),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1395,(R Z6360 u28 28),Z1395,Z1395⟩,⟨(R u45 Z2337 45),(R Z7778 u119 119),(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3649⟩,⟨⟨Z343,(R Z5286 u103 103),Z343,Z343⟩,⟨(R u29 Z1564 29),(R (R Z6610 u104 104) u118 118),(R u29 Z1564 29),(R u29 Z1564 29)⟩,(R u116 (R u113 Z2603 113) 116),(R (R Z4128 u14 14) u78 78)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z5630 u103 103),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1823,(R (R Z6971 u28 28) u88 88),Z1823,Z1823⟩,Z3037,(R Z4340 u103 103)⟩,⟨⟨Z1127,(R Z5984 u88 88),Z1127,Z1127⟩,⟨Z2199,(R (R Z7542 u104 104) u119 119),Z2199,Z2199⟩,(R u128 Z3313 128),(R (R Z5060 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z5155 u14 14) u78 78),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1448,(R Z6436 u119 119),Z1448,Z1448⟩,(R u109 Z2424 109),Z3726⟩,⟨⟨(R (R Z506 u76 76) u78 78),(R Z5374 u103 103),(R (R Z506 u76 76) u78 78),(R (R Z506 u76 76) u78 78)⟩,⟨(R (R Z1628 u28 28) u64 64),Z6724,(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,(R (R Z2731 u118 118) u119 119),(R (R Z4152 u14 14) u78 78)⟩,⟨⟨Z929,(R Z5731 u103 103),Z929,Z929⟩,⟨(R u116 Z1864 116),(R Z7119 u28 28),(R u116 Z1864 116),(R u116 Z1864 116)⟩,(R (R (R Z3078 u28 28) u52 52) u64 64),Z4426⟩,⟨⟨(R (R Z1197 u88 88) u119 119),Z6022,(R (R Z1197 u88 88) u119 119),(R (R Z1197 u88 88) u119 119)⟩,⟨Z2242,(R Z7614 u119 119),Z2242,Z2242⟩,Z3375,(R (R (R Z5080 u14 14) u78 78) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z5104 u14 14) u78 78),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1335,(R Z6138 u104 104),Z1335,Z1335⟩,⟨(R (R Z2294 u76 76) u106 106),(R (R Z7689 u28 28) u104 104),(R (R Z2294 u76 76) u106 106),(R (R Z2294 u76 76) u106 106)⟩,Z3505⟩,⟨⟨Z194,(R (R Z5178 u14 14) u78 78),Z194,Z194⟩,⟨(R u93 Z1488 93),(R (R Z6516 u28 28) u118 118),(R u93 Z1488 93),(R u93 Z1488 93)⟩,(R u113 Z2509 113),Z3821⟩,⟨⟨(R Z560 u76 76),Z5512,(R Z560 u76 76),(R Z560 u76 76)⟩,⟨Z1734,(R (R Z6821 u88 88) u104 104),Z1734,Z1734⟩,Z2958,(R (R Z4186 u14 14) u78 78)⟩,⟨⟨Z990,(R (R Z5789 u103 103) u106 106),Z990,Z990⟩,⟨(R (R Z1976 u104 104) u118 118),(R Z7265 u104 104),(R (R Z1976 u104 104) u118 118),(R (R Z1976 u104 104) u118 118)⟩,(R u109 (R u93 Z3151 93) 109),(R Z4560 u103 103)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z5122 u14 14) u78 78),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1359,Z6238,Z1359,Z1359⟩,⟨(R u109 Z2322 109),(R (R Z7743 u104 104) u118 118),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3618⟩,⟨⟨Z315,(R Z5240 u106 106),Z315,Z315⟩,⟨(R u29 Z1509 29),(R Z6572 u104 104),(R u29 Z1509 29),(R u29 Z1509 29)⟩,(R u116 (R u113 Z2551 113) 116),Z3876⟩,⟨⟨(R Z746 u16 16),Z5585,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1791,(R Z6860 u104 104),Z1791,Z1791⟩,Z3000,Z4276⟩,⟨⟨(R u29 Z1044 29),(R Z5840 u106 106),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u109 Z2122 109),(R Z7493 u104 104),(R u109 Z2122 109),(R u109 Z2122 109)⟩,(R u128 (R u120 Z3295 120) 128),(R Z4648 u103 103)⟩⟩,⟨⟨⟨Z87,(R (R (R Z5141 u14 14) u78 78) u106 106),Z87,Z87⟩,⟨Z1406,(R Z6382 u118 118),Z1406,Z1406⟩,⟨(R u45 Z2383 45),(R Z7800 u104 104),(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3690⟩,⟨⟨(R u80 (R u72 Z384 72) 80),(R Z5296 u106 106),(R u80 (R u72 Z384 72) 80),(R u80 (R u72 Z384 72) 80)⟩,⟨(R u29 Z1568 29),(R Z6620 u104 104),(R u29 Z1568 29),(R u29 Z1568 29)⟩,(R u113 Z2617 113),(R (R Z4134 u14 14) u78 78)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5640,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1831,Z7002,Z1831,Z1831⟩,Z3043,Z4368⟩,⟨⟨(R (R Z1145 u88 88) u118 118),Z5990,(R (R Z1145 u88 88) u118 118),(R (R Z1145 u88 88) u118 118)⟩,⟨Z2212,(R Z7548 u119 119),Z2212,Z2212⟩,Z3325,(R (R Z5064 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z5159 u14 14) u78 78),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1462 u76 76),(R Z6456 u88 88),(R Z1462 u76 76),(R Z1462 u76 76)⟩,(R Z2457 u16 16),Z3741⟩,⟨⟨(R (R (R Z511 u76 76) u78 78) u106 106),(R Z5383 u106 106),(R (R (R Z511 u76 76) u78 78) u106 106),(R (R (R Z511 u76 76) u78 78) u106 106)⟩,⟨(R (R (R Z1632 u16 16) u28 28) u64 64),(R Z6753 u28 28),(R (R (R Z1632 u16 16) u28 28) u64 64),(R (R (R Z1632 u16 16) u28 28) u64 64)⟩,Z2754,(R (R (R Z4160 u14 14) u78 78) u103 103)⟩,⟨⟨Z933,(R Z5736 u106 106),Z933,Z933⟩,⟨(R u109 Z1906 109),Z7130,(R u109 Z1906 109),(R u109 Z1906 109)⟩,(R u128 Z3085 128),Z4462⟩,⟨⟨Z1202,Z6050,Z1202,Z1202⟩,⟨(R u12 Z2251 12),(R (R (R Z7635 u28 28) u88 88) u104 104),(R u12 Z2251 12),(R u12 Z2251 12)⟩,Z3390,(R (R Z5086 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z5109 u14 14) u78 78),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1344,(R Z6156 u119 119),Z1344,Z1344⟩,⟨(R u45 Z2301 45),(R (R Z7701 u28 28) u119 119),(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3547⟩,⟨⟨(R Z270 u8 8),(R (R Z5184 u14 14) u78 78),(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R u93 Z1492 93),Z6533,(R u93 Z1492 93),(R u93 Z1492 93)⟩,(R u113 Z2514 113),Z3845⟩,⟨⟨(R u12 Z567 12),Z5541,(R u12 Z567 12),(R u12 Z567 12)⟩,⟨Z1751,(R Z6832 u28 28),Z1751,Z1751⟩,Z2970,Z4198⟩,⟨⟨Z1017,(R Z5800 u106 106),Z1017,Z1017⟩,⟨Z1993,(R Z7324 u104 104),Z1993,Z1993⟩,(R Z3182 u64 64),Z4584⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5127 u14 14) u78 78),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1383 u28 28),(R Z6263 u104 104),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u109 Z2326 109),Z7751,(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3633⟩,⟨⟨(R Z323 u8 8),Z5249,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R u93 Z1533 93),(R Z6582 u118 118),(R u93 Z1533 93),(R u93 Z1533 93)⟩,(R u113 Z2558 113),Z3883⟩,⟨⟨(R u80 Z756 80),Z5596,(R u80 Z756 80),(R u80 Z756 80)⟩,⟨(R Z1813 u103 103),(R Z6876 u118 118),(R Z1813 u103 103),(R Z1813 u103 103)⟩,Z3009,Z4314⟩,⟨⟨(R u93 Z1082 93),Z5854,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z2157,(R Z7505 u88 88),Z2157,Z2157⟩,(R u128 (R u120 Z3299 120) 128),(R Z4668 u106 106)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z5146 u14 14) u78 78),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1410,(R Z6408 u28 28),Z1410,Z1410⟩,⟨(R u45 Z2394 45),(R Z7825 u118 118),(R u45 Z2394 45),(R u45 Z2394 45)⟩,Z3706⟩,⟨⟨(R u1 Z408 1),Z5328,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u93 Z1590 93),(R (R Z6676 u118 118) u119 119),(R u93 Z1590 93),(R u93 Z1590 93)⟩,(R u116 Z2662 116),(R (R Z4140 u14 14) u78 78)⟩,⟨⟨Z907,(R Z5672 u103 103),Z907,Z907⟩,⟨(R u116 Z1847 116),(R Z7060 u104 104),(R u116 Z1847 116),(R u116 Z1847 116)⟩,Z3047,Z4384⟩,⟨⟨Z1154,Z5996,Z1154,Z1154⟩,⟨Z2231,(R Z7571 u88 88),Z2231,Z2231⟩,Z3339,(R (R Z5068 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z5164 u14 14) u78 78),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u29 Z1468 29),(R (R Z6464 u88 88) u104 104),(R u29 Z1468 29),(R u29 Z1468 29)⟩,(R (R Z2461 u16 16) u64 64),Z3760⟩,⟨⟨(R u12 Z518 12),Z5422,(R u12 Z518 12),(R u12 Z518 12)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z6768 u28 28),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,Z2807,(R (R Z4166 u14 14) u78 78)⟩,⟨⟨Z960,Z5742,Z960,Z960⟩,⟨Z1930,(R Z7154 u119 119),Z1930,Z1930⟩,(R u116 Z3092 116),Z4490⟩,⟨⟨(R (R Z1224 u8 8) u56 56),Z6064,(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨(R u12 Z2257 12),(R (R Z7640 u28 28) u88 88),(R u12 Z2257 12),(R u12 Z2257 12)⟩,Z3460,(R (R Z5090 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z5114 u14 14) u78 78),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1349,Z6194,Z1349,Z1349⟩,⟨(R u109 Z2314 109),(R (R Z7714 u28 28) u119 119),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3575⟩,⟨⟨(R u72 Z277 72),(R (R Z5191 u14 14) u78 78),(R u72 Z277 72),(R u72 Z277 72)⟩,⟨(R u93 Z1496 93),(R Z6540 u104 104),(R u93 Z1496 93),(R u93 Z1496 93)⟩,Z2522,Z3860⟩,⟨⟨(R (R (R u12 Z588 12) u16 16) u28 28),(R Z5552 u106 106),(R (R (R u12 Z588 12) u16 16) u28 28),(R (R (R u12 Z588 12) u16 16) u28 28)⟩,⟨(R Z1760 u106 106),Z6841,(R Z1760 u106 106),(R Z1760 u106 106)⟩,Z2987,Z4212⟩,⟨⟨(R u116 Z1024 116),(R (R Z5817 u103 103) u106 106),(R u116 Z1024 116),(R u116 Z1024 116)⟩,⟨Z2041,(R Z7346 u28 28),Z2041,Z2041⟩,Z3211,Z4612⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z5132 u14 14) u78 78),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1390,Z6350,Z1390,Z1390⟩,⟨(R u45 Z2331 45),(R (R Z7772 u104 104) u119 119),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3641⟩,⟨⟨(R u72 Z331 72),(R Z5277 u103 103),(R u72 Z331 72),(R u72 Z331 72)⟩,⟨(R u29 Z1554 29),Z6592,(R u29 Z1554 29),(R u29 Z1554 29)⟩,(R u49 Z2588 49),(R (R Z4122 u14 14) u78 78)⟩,⟨⟨(R u80 (R u72 Z812 72) 80),Z5605,(R u80 (R u72 Z812 72) 80),(R u80 (R u72 Z812 72) 80)⟩,⟨Z1818,(R Z6921 u28 28),Z1818,Z1818⟩,Z3029,Z4330⟩,⟨⟨Z1107,Z5966,Z1107,Z1107⟩,⟨Z2162,Z7532,Z2162,Z2162⟩,(R u128 (R u120 Z3304 120) 128),Z4726⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R (R Z5150 u14 14) u78 78) u106 106),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1441,(R Z6420 u104 104),Z1441,Z1441⟩,(R u45 Z2398 45),Z3716⟩,⟨⟨(R u65 Z447 65),Z5338,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u93 Z1594 93),(R Z6684 u118 118),(R u93 Z1594 93),(R u93 Z1594 93)⟩,(R u120 (R u116 Z2672 116) 120),(R (R Z4146 u14 14) u78 78)⟩,⟨⟨Z923,Z5701,Z923,Z923⟩,⟨(R u116 Z1854 116),(R Z7091 u119 119),(R u116 Z1854 116),(R u116 Z1854 116)⟩,Z3052,Z4416⟩,⟨⟨Z1167,(R Z6010 u118 118),Z1167,Z1167⟩,⟨Z2238,(R Z7597 u104 104),Z2238,Z2238⟩,Z3357,(R (R Z5073 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u12 Z156 12),(R (R (R Z5169 u14 14) u78 78) u103 103),(R u12 Z156 12),(R u12 Z156 12)⟩,⟨(R u29 Z1473 29),(R (R Z6480 u88 88) u119 119),(R u29 Z1473 29),(R u29 Z1473 29)⟩,(R u128 (R u80 Z2480 80) 128),Z3765⟩,⟨⟨Z550,Z5459,Z550,Z550⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6798 u104 104),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u49 Z2907 49),(R (R Z4171 u14 14) u78 78)⟩,⟨⟨Z979,(R Z5753 u103 103),Z979,Z979⟩,⟨Z1943,(R Z7207 u104 104),Z1943,Z1943⟩,(R u128 (R u116 Z3096 116) 128),Z4514⟩,⟨⟨(R u93 Z1286 93),(R Z6082 u118 118),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u12 Z2262 12),(R (R Z7652 u88 88) u104 104),(R u12 Z2262 12),(R u12 Z2262 12)⟩,Z3467,(R (R (R Z5095 u14 14) u78 78) u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z5101 u14 14) u78 78),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1307,Z6132,Z1307,Z1307⟩,⟨(R (R Z2291 u76 76) u106 106),(R (R Z7669 u88 88) u119 119),(R (R Z2291 u76 76) u106 106),(R (R Z2291 u76 76) u106 106)⟩,Z3498⟩,⟨⟨(R u72 Z180 72),(R (R (R Z5175 u14 14) u78 78) u106 106),(R u72 Z180 72),(R u72 Z180 72)⟩,⟨(R u93 Z1485 93),(R Z6500 u28 28),(R u93 Z1485 93),(R u93 Z1485 93)⟩,(R u49 Z2505 49),Z3813⟩,⟨⟨Z557,(R Z5485 u103 103),Z557,Z557⟩,⟨Z1723,Z6811,Z1723,Z1723⟩,Z2942,(R (R Z4182 u14 14) u78 78)⟩,⟨⟨Z986,(R Z5769 u106 106),Z986,Z986⟩,⟨(R (R Z1973 u104 104) u118 118),Z7248,(R (R Z1973 u104 104) u118 118),(R (R Z1973 u104 104) u118 118)⟩,(R u109 (R u93 Z3141 93) 109),Z4546⟩⟩,⟨⟨⟨Z35,(R (R (R Z5119 u14 14) u78 78) u103 103),Z35,Z35⟩,⟨Z1356,(R Z6216 u118 118),Z1356,Z1356⟩,⟨(R u109 Z2319 109),Z7734,(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3614⟩,⟨⟨(R Z298 u78 78),Z5235,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u29 Z1504 29),(R Z6554 u119 119),(R u29 Z1504 29),(R u29 Z1504 29)⟩,(R u49 Z2531 49),Z3873⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z5560 u103 103),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1786,(R Z6856 u104 104),Z1786,Z1786⟩,(R Z2996 u106 106),Z4250⟩,⟨⟨(R u116 Z1035 116),(R Z5836 u103 103),(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨(R u45 Z2084 45),(R Z7375 u104 104),(R u45 Z2084 45),(R u45 Z2084 45)⟩,(R u128 (R u120 Z3292 120) 128),(R Z4640 u103 103)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5138 u14 14) u78 78),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1396,Z6362,Z1396,Z1396⟩,⟨(R u109 Z2357 109),(R Z7789 u118 118),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3651⟩,⟨⟨(R Z352 u103 103),(R Z5289 u103 103),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R u29 Z1565 29),(R (R Z6612 u104 104) u118 118),(R u29 Z1565 29),(R u29 Z1565 29)⟩,(R u116 (R u113 Z2604 113) 116),(R (R Z4129 u14 14) u78 78)⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z5631 u103 103),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1825,(R Z6975 u88 88),Z1825,Z1825⟩,Z3038,Z4346⟩,⟨⟨(R Z1142 u88 88),(R Z5986 u28 28),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z2209,(R Z7543 u104 104),Z2209,Z2209⟩,Z3317,(R (R Z5061 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z5156 u14 14) u78 78),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1452,(R (R Z6450 u28 28) u88 88),Z1452,Z1452⟩,(R Z2433 u103 103),Z3733⟩,⟨⟨(R (R (R Z507 u76 76) u78 78) u106 106),(R Z5375 u106 106),(R (R (R Z507 u76 76) u78 78) u106 106),(R (R (R Z507 u76 76) u78 78) u106 106)⟩,⟨(R (R (R Z1629 u16 16) u28 28) u64 64),Z6739,(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R (R Z1629 u16 16) u28 28) u64 64)⟩,Z2742,(R (R Z4156 u14 14) u78 78)⟩,⟨⟨Z930,(R Z5732 u106 106),Z930,Z930⟩,⟨(R Z1866 u104 104),(R (R Z7120 u28 28) u104 104),(R Z1866 u104 104),(R Z1866 u104 104)⟩,(R u128 Z3079 128),(R Z4442 u106 106)⟩,⟨⟨(R (R Z1198 u88 88) u119 119),Z6030,(R (R Z1198 u88 88) u119 119),(R (R Z1198 u88 88) u119 119)⟩,⟨(R u12 Z2246 12),(R Z7625 u118 118),(R u12 Z2246 12),(R u12 Z2246 12)⟩,Z3382,(R (R Z5082 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5106 u14 14) u78 78),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1341,(R Z6140 u104 104),Z1341,Z1341⟩,⟨(R u45 Z2297 45),(R Z7690 u28 28),(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3506⟩,⟨⟨(R u1 Z195 1),(R (R Z5180 u14 14) u78 78),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u93 Z1489 93),(R (R Z6518 u28 28) u119 119),(R u93 Z1489 93),(R u93 Z1489 93)⟩,(R u113 Z2510 113),Z3823⟩,⟨⟨(R Z561 u76 76),Z5523,(R Z561 u76 76),(R Z561 u76 76)⟩,⟨Z1735,(R Z6822 u88 88),Z1735,Z1735⟩,Z2959,(R (R Z4187 u14 14) u78 78)⟩,⟨⟨Z992,(R Z5793 u103 103),Z992,Z992⟩,⟨Z1983,(R Z7285 u118 118),Z1983,Z1983⟩,Z3158,(R Z4564 u106 106)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z5124 u14 14) u78 78),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1360,(R Z6246 u88 88),Z1360,Z1360⟩,⟨(R u109 Z2323 109),(R Z7745 u104 104),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3619⟩,⟨⟨Z318,Z5241,Z318,Z318⟩,⟨(R u93 Z1527 93),Z6573,(R u93 Z1527 93),(R u93 Z1527 93)⟩,(R u116 (R u113 Z2552 113) 116),Z3878⟩,⟨⟨(R Z747 u16 16),Z5587,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1800,(R Z6864 u118 118),Z1800,Z1800⟩,Z3002,Z4280⟩,⟨⟨(R u93 Z1070 93),(R Z5844 u106 106),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z2150,Z7494,Z2150,Z2150⟩,(R u128 Z3296 128),(R Z4662 u106 106)⟩⟩,⟨⟨⟨Z88,(R (R Z5142 u14 14) u78 78),Z88,Z88⟩,⟨Z1407,(R Z6386 u119 119),Z1407,Z1407⟩,⟨(R u45 Z2384 45),(R Z7801 u104 104),(R u45 Z2384 45),(R u45 Z2384 45)⟩,Z3691⟩,⟨⟨(R u80 (R u72 Z390 72) 80),Z5302,(R u80 (R u72 Z390 72) 80),(R u80 (R u72 Z390 72) 80)⟩,⟨(R u29 Z1569 29),(R Z6624 u104 104),(R u29 Z1569 29),(R u29 Z1569 29)⟩,(R u120 (R u116 Z2659 116) 120),(R (R Z4136 u14 14) u78 78)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5650,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1833,(R Z7009 u104 104),Z1833,Z1833⟩,Z3044,Z4374⟩,⟨⟨(R Z1146 u118 118),Z5992,(R Z1146 u118 118),(R Z1146 u118 118)⟩,⟨Z2223,(R Z7559 u118 118),Z2223,Z2223⟩,Z3327,(R (R (R Z5065 u14 14) u78 78) u103 103)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z5160 u14 14) u78 78),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1463 u76 76),(R Z6458 u88 88),(R Z1463 u76 76),(R Z1463 u76 76)⟩,(R (R Z2458 u16 16) u64 64),Z3756⟩,⟨⟨Z512,Z5387,Z512,Z512⟩,⟨(R u128 (R u80 Z1642 80) 128),Z6754,(R u128 (R u80 Z1642 80) 128),(R u128 (R u80 Z1642 80) 128)⟩,(R Z2757 u56 56),(R (R (R Z4162 u14 14) u78 78) u106 106)⟩,⟨⟨Z936,(R Z5737 u106 106),Z936,Z936⟩,⟨(R u109 Z1917 109),(R Z7137 u104 104),(R u109 Z1917 109),(R u109 Z1917 109)⟩,(R u116 Z3086 116),Z4466⟩,⟨⟨Z1203,(R Z6054 u88 88),Z1203,Z1203⟩,⟨(R u12 Z2252 12),(R (R Z7636 u28 28) u88 88),(R u12 Z2252 12),(R u12 Z2252 12)⟩,Z3434,(R (R Z5087 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5110 u14 14) u78 78),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1345,Z6178,Z1345,Z1345⟩,⟨(R u45 Z2302 45),(R (R Z7705 u28 28) u104 104),(R u45 Z2302 45),(R u45 Z2302 45)⟩,Z3564⟩,⟨⟨(R (R Z271 u8 8) u14 14),(R (R Z5185 u14 14) u78 78),(R (R Z271 u8 8) u14 14),(R (R Z271 u8 8) u14 14)⟩,⟨(R u93 Z1493 93),Z6534,(R u93 Z1493 93),(R u93 Z1493 93)⟩,(R u113 Z2518 113),Z3847⟩,⟨⟨(R u12 Z569 12),Z5542,(R u12 Z569 12),(R u12 Z569 12)⟩,⟨Z1754,(R (R Z6835 u28 28) u119 119),Z1754,Z1754⟩,Z2976,Z4202⟩,⟨⟨Z1018,Z5804,Z1018,Z1018⟩,⟨Z1996,(R (R Z7332 u28 28) u88 88),Z1996,Z1996⟩,(R u128 Z3196 128),Z4588⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z5129 u14 14) u78 78),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1384 u28 28),(R Z6274 u118 118),(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨(R u109 Z2328 109),(R Z7761 u118 118),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3635⟩,⟨⟨(R Z325 u8 8),Z5265,(R Z325 u8 8),(R Z325 u8 8)⟩,⟨(R u93 Z1535 93),(R Z6584 u118 118),(R u93 Z1535 93),(R u93 Z1535 93)⟩,Z2575,Z3885⟩,⟨⟨(R u80 Z759 80),(R Z5600 u103 103),(R u80 Z759 80),(R u80 Z759 80)⟩,⟨(R Z1814 u103 103),Z6901,(R Z1814 u103 103),(R Z1814 u103 103)⟩,Z3011,Z4318⟩,⟨⟨(R u93 Z1083 93),Z5856,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z2158,(R (R Z7514 u28 28) u104 104),Z2158,Z2158⟩,(R u128 Z3300 128),(R Z4672 u106 106)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z5147 u14 14) u78 78),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1411,Z6410,Z1411,Z1411⟩,⟨(R u45 Z2395 45),(R (R Z7844 u118 118) u119 119),(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3708⟩,⟨⟨(R u65 Z434 65),Z5329,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u93 Z1591 93),(R Z6678 u118 118),(R u93 Z1591 93),(R u93 Z1591 93)⟩,(R u120 (R u116 Z2665 116) 120),(R (R Z4142 u14 14) u78 78)⟩,⟨⟨Z908,Z5674,Z908,Z908⟩,⟨Z1848,Z7086,Z1848,Z1848⟩,Z3048,(R Z4392 u103 103)⟩,⟨⟨Z1155,(R Z5998 u104 104),Z1155,Z1155⟩,⟨Z2235,(R (R Z7580 u28 28) u104 104),Z2235,Z2235⟩,Z3351,(R (R Z5070 u14 14) u78 78)⟩⟩,⟨⟨⟨Z139,(R (R (R (R Z5165 u14 14) u78 78) u103 103) u106 106),Z139,Z139⟩,⟨(R u29 Z1469 29),(R Z6466 u88 88),(R u29 Z1469 29),(R u29 Z1469 29)⟩,(R u128 (R u80 Z2471 80) 128),Z3762⟩,⟨⟨(R u12 Z519 12),Z5432,(R u12 Z519 12),(R u12 Z519 12)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z6771 u104 104),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R Z2809 u56 56),(R (R Z4167 u14 14) u78 78)⟩,⟨⟨Z962,Z5746,Z962,Z962⟩,⟨Z1936,(R Z7165 u118 118),Z1936,Z1936⟩,(R u116 Z3093 116),Z4502⟩,⟨⟨Z1254,Z6066,Z1254,Z1254⟩,⟨(R u12 Z2258 12),(R (R Z7641 u28 28) u88 88),(R u12 Z2258 12),(R u12 Z2258 12)⟩,Z3462,(R (R Z5091 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z5115 u14 14) u78 78),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1352,(R Z6202 u104 104),Z1352,Z1352⟩,⟨(R u109 Z2315 109),(R Z7715 u28 28),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3589⟩,⟨⟨(R u72 Z285 72),(R (R Z5192 u14 14) u78 78),(R u72 Z285 72),(R u72 Z285 72)⟩,⟨(R u93 Z1497 93),Z6541,(R u93 Z1497 93),(R u93 Z1497 93)⟩,(R u49 Z2527 49),Z3861⟩,⟨⟨(R (R (R u12 Z590 12) u16 16) u28 28),Z5556,(R (R (R u12 Z590 12) u16 16) u28 28),(R (R (R u12 Z590 12) u16 16) u28 28)⟩,⟨Z1761,Z6845,Z1761,Z1761⟩,Z2990,Z4220⟩,⟨⟨(R u116 Z1025 116),(R (R Z5820 u103 103) u106 106),(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨(R (R Z2053 u8 8) u56 56),(R Z7362 u104 104),(R (R Z2053 u8 8) u56 56),(R (R Z2053 u8 8) u56 56)⟩,(R Z3234 u64 64),Z4616⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5133 u14 14) u78 78),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1391,(R Z6354 u88 88),Z1391,Z1391⟩,⟨(R u45 Z2332 45),(R Z7773 u104 104),(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3642⟩,⟨⟨(R u72 Z332 72),Z5279,(R u72 Z332 72),(R u72 Z332 72)⟩,⟨(R u29 Z1555 29),Z6596,(R u29 Z1555 29),(R u29 Z1555 29)⟩,(R u49 Z2589 49),(R (R Z4123 u14 14) u78 78)⟩,⟨⟨(R u80 (R u72 Z823 72) 80),Z5606,(R u80 (R u72 Z823 72) 80),(R u80 (R u72 Z823 72) 80)⟩,⟨Z1819,Z6925,Z1819,Z1819⟩,Z3031,Z4332⟩,⟨⟨Z1108,Z5974,Z1108,Z1108⟩,⟨Z2189,(R Z7535 u119 119),Z2189,Z2189⟩,(R u128 (R u120 Z3305 120) 128),Z4732⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z5151 u14 14) u78 78),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1443,(R Z6430 u118 118),Z1443,Z1443⟩,(R u109 Z2409 109),Z3719⟩,⟨⟨Z455,(R Z5365 u103 103),Z455,Z455⟩,⟨(R u93 Z1595 93),Z6714,(R u93 Z1595 93),(R u93 Z1595 93)⟩,(R u120 (R u116 Z2673 116) 120),(R (R Z4147 u14 14) u78 78)⟩,⟨⟨Z924,Z5723,Z924,Z924⟩,⟨(R u116 Z1858 116),Z7100,(R u116 Z1858 116),(R u116 Z1858 116)⟩,Z3055,Z4418⟩,⟨⟨Z1186,(R Z6012 u118 118),Z1186,Z1186⟩,⟨Z2239,Z7598,Z2239,Z2239⟩,Z3359,(R (R Z5075 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u12 Z161 12),(R (R (R Z5170 u14 14) u78 78) u103 103),(R u12 Z161 12),(R u12 Z161 12)⟩,⟨(R u29 Z1475 29),(R Z6482 u88 88),(R u29 Z1475 29),(R u29 Z1475 29)⟩,(R u49 Z2490 49),Z3767⟩,⟨⟨Z551,Z5464,Z551,Z551⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6799,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u113 Z2921 113),(R (R Z4172 u14 14) u78 78)⟩,⟨⟨Z980,(R Z5754 u106 106),Z980,Z980⟩,⟨Z1945,(R Z7235 u88 88),Z1945,Z1945⟩,(R u128 Z3097 128),(R Z4522 u103 103)⟩,⟨⟨(R u93 Z1287 93),(R Z6084 u118 118),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2263,(R Z7653 u88 88),Z2263,Z2263⟩,Z3488,(R (R Z5096 u14 14) u78 78)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19963 ok19963)
