import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1_H3_R1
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
private def s33021 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3359023) (lf 57349) (lf 57349)) (node (lf 15637880999) (lf 109963377180726) (lf 15637880999) (lf 15637880999)) (node (lf 12953526449) (lf 118757658787848) (lf 12953526449) (lf 12953526449)) (node (lf 7047258149) (lf 972867688861040652) (lf 7047258149) (lf 7047258149))) (node (node (lf 5033287691) (lf 3260771) (lf 5033287691) (lf 5033287691)) (node (lf 61026049810471) (lf 7896026204447548293148) (lf 61026049810471) (lf 61026049810471)) (node (lf 1679437) (lf 792718756500865044) (lf 1679437) (lf 1679437)) (node (lf 15906676909) (lf 7674584207470803320854) (lf 15906676909) (lf 15906676909))) (node (node (lf 5704687637) (lf 15033172035) (lf 5704687637) (lf 5704687637)) (node (lf 134702591025301) (lf 9371729710346070769708) (lf 134702591025301) (lf 134702591025301)) (node (lf 1761367) (lf 1130538757541249062) (lf 1761367) (lf 1761367)) (node (lf 134706483601589) (lf 1062968271127281712) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 10671546511) (lf 1144030864524427348) (lf 10671546511) (lf 10671546511)) (node (lf 1564851) (lf 9298023804341949300790) (lf 1564851) (lf 1564851)) (node (lf 8389369933) (lf 138005085618292) (lf 8389369933) (lf 8389369933)) (lf 17114783983))) (node (node (node (lf 1089541) (lf 3391803) (lf 1089541) (lf 1089541)) (node (lf 1044936280432214152) (lf 112163608428616) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 116561924391044) (lf 747682759690207244) (lf 116561924391044) (lf 116561924391044)) (node (lf 7986815079) (lf 1044953870201847820) (lf 7986815079) (lf 7986815079))) (node (node (lf 81000834017453136196747268) (lf 3375481) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 7010555477762724118670) (lf 9298113862040845713436) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 44535523139655) (lf 1130500273559961622) (lf 44535523139655) (lf 44535523139655)) (node (lf 16040943791) (lf 7674638258362913259556) (lf 16040943791) (lf 16040943791))) (node (node (lf 2080563219) (lf 810737553727979550) (lf 2080563219) (lf 2080563219)) (node (lf 65424633159703) (lf 7527172396562072010796) (lf 65424633159703) (lf 65424633159703)) (node (lf 135804116164807) (lf 1130537658700693552) (lf 135804116164807) (lf 135804116164807)) (node (lf 8523800663) (lf 134154915610740) (lf 8523800663) (lf 8523800663))) (node (node (lf 15033958558) (lf 139648446742556) (lf 15033958558) (lf 15033958558)) (node (lf 4094074909) (lf 7822338327135587500096) (lf 4094074909) (lf 4094074909)) (node (lf 6510338079) (lf 1130537662861443182) (lf 6510338079) (lf 6510338079)) (lf 3219847))) (node (node (node (lf 1351813) (lf 3293515) (lf 1351813) (lf 1351813)) (node (lf 24741897609229) (lf 16912449614) (lf 24741897609229) (lf 24741897609229)) (node (lf 126457260597382) (lf 1071941932861472780) (lf 126457260597382) (lf 126457260597382)) (node (lf 16577781959) (lf 891813890819145742) (lf 16577781959) (lf 16577781959))) (node (node (lf 43433863536651) (lf 3408255) (lf 43433863536651) (lf 43433863536651)) (node (lf 1450159) (lf 7084360459103108497438) (lf 1450159) (lf 1450159)) (node (lf 1513262256791076936) (lf 891802896575283236) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 1941737) (lf 1062968270321975332) (lf 1941737) (lf 1941737))) (node (node (lf 963857191810515078) (lf 1144009973803499566) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 135801968418983) (lf 9297978763947629002798) (lf 135801968418983) (lf 135801968418983)) (node (lf 123159866687700) (lf 1130517868967493702) (lf 123159866687700) (lf 123159866687700)) (node (lf 1144050111280365750) (lf 9076843028238220197958) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 15369347237) (lf 100067101294636) (lf 15369347237) (lf 15369347237)) (node (lf 4362592311) (lf 1135019264605536332) (lf 4362592311) (lf 4362592311)) (node (lf 193520556818524) (lf 8707538817509052563464) (lf 193520556818524) (lf 193520556818524)) (lf 3244301))) (node (node (node (lf 10134610055) (lf 3424599) (lf 10134610055) (lf 10134610055)) (node (lf 103915460010125) (lf 6641602571436743295004) (lf 103915460010125) (lf 103915460010125)) (node (lf 14564335817) (lf 1130512367651176462) (lf 14564335817) (lf 14564335817)) (node (lf 16040943819) (lf 6493992585651732906004) (lf 16040943819) (lf 16040943819))) (node (node (lf 5570207763) (lf 12886237248) (lf 5570207763) (lf 5570207763)) (node (lf 1482805) (lf 9298077834343338311710) (lf 1482805) (lf 1482805)) (node (lf 1531287651155091538) (lf 1130500274633703462) (lf 1531287651155091538) (lf 1531287651155091538)) (node (lf 16443662515) (lf 8707908129171172032550) (lf 16443662515) (lf 16443662515))) (node (node (lf 1269899) (lf 1144014371850010678) (lf 1269899) (lf 1269899)) (node (lf 105565532897460) (lf 9372080992216517935150) (lf 105565532897460) (lf 105565532897460)) (node (lf 1827019) (lf 138003206504528) (lf 1827019) (lf 1827019)) (node (lf 2072701) (lf 9076897092324469669996) (lf 2072701) (lf 2072701))) (node (node (lf 12282355879) (lf 116559910174766) (lf 12282355879) (lf 12282355879)) (node (lf 17114325175) (lf 1130481580922486792) (lf 17114325175) (lf 17114325175)) (node (lf 876647) (lf 1062968268442927112) (lf 876647) (lf 876647)) (lf 3440927)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3211569) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15637815461) (lf 117659958689846) (lf 15637815461) (lf 15637815461)) (node (lf 581699) (lf 1062934733338279944) (lf 581699) (lf 581699)) (node (lf 15906709733) (lf 7674638245168773726220) (lf 15906709733) (lf 15906709733))) (node (node (lf 13624254603) (lf 3211625) (lf 13624254603) (lf 13624254603)) (node (lf 91277957943850287122169894) (lf 7822284264148849655836) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 14027432139) (lf 936833944576983060) (lf 14027432139) (lf 14027432139)) (node (lf 139104127590605) (lf 118759605059606) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 117108525670547) (lf 17046683715) (lf 117108525670547) (lf 117108525670547)) (node (lf 6936804533563976614036) (lf 9371756731943835041836) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 12617996332616565440534) (lf 1130512369932877872) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 134705544077493) (lf 936857586492899398) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 14966579343) (lf 94568469331996) (lf 14966579343) (lf 14966579343)) (node (lf 1466539) (lf 9371846809433940754486) (lf 1466539) (lf 1466539)) (node (lf 15101305037) (lf 1130534363923857512) (lf 15101305037) (lf 15101305037)) (lf 17114833089))) (node (node (node (lf 1409392645) (lf 3350935) (lf 1409392645) (lf 1409392645)) (node (lf 3154468875) (lf 123158724870216) (lf 3154468875) (lf 3154468875)) (node (lf 1630279) (lf 101165472776204) (lf 1630279) (lf 1630279)) (node (lf 7449927751) (lf 9076861010750892507148) (lf 7449927751) (lf 7449927751))) (node (node (lf 95118293049477) (lf 3506553) (lf 95118293049477) (lf 95118293049477)) (node (lf 8781505959783715618958) (lf 7084324430306089467934) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 43435743043599) (lf 118757658902550) (lf 43435743043599) (lf 43435743043599)) (node (lf 140203773485231) (lf 1062950678135930916) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 5838921751) (lf 918821190502998046) (lf 5838921751) (lf 5838921751)) (node (lf 11437512780695877238806) (lf 7822338316140471222316) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 122609976533143) (lf 138001998348358) (lf 122609976533143) (lf 122609976533143)) (node (lf 65428660084791) (lf 1108013064030961768) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 352291) (lf 100066161770526) (lf 352291) (lf 352291)) (node (lf 8389107741) (lf 954868679756595264) (lf 8389107741) (lf 8389107741)) (node (lf 8523604047) (lf 6051162634893771505672) (lf 8523604047) (lf 8523604047)) (lf 3416479))) (node (node (node (lf 2617319431) (lf 3211601) (lf 2617319431) (lf 2617319431)) (node (lf 26941055082509) (lf 138552693194836) (lf 26941055082509) (lf 26941055082509)) (node (lf 57729796874311) (lf 1107970729880502284) (lf 57729796874311) (lf 57729796874311)) (node (lf 1908841) (lf 972886380693209102) (lf 1908841) (lf 1908841))) (node (node (lf 9961593105863866925062) (lf 3539327) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 12953460909) (lf 7084369466302363254814) (lf 12953460909) (lf 12953460909)) (node (lf 15101206729) (lf 118758262923300) (lf 15101206729) (lf 15101206729)) (node (lf 1941681) (lf 7305703377987562766374) (lf 1941681) (lf 1941681))) (node (node (lf 7896026205551422750854) (lf 918833285130903604) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 135802505322647) (lf 9298023799943902789678) (lf 135802505322647) (lf 135802505322647)) (node (lf 778333) (lf 1130531063107223622) (lf 778333) (lf 778333)) (node (lf 9372058511608756486326) (lf 1071975472529522768) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 99517413499013) (lf 11543363628) (lf 99517413499013) (lf 99517413499013)) (node (lf 4228309039) (lf 9298122895628379537484) (lf 4228309039) (lf 4228309039)) (node (lf 15101321433) (lf 8707610875103090622472) (lf 15101321433) (lf 15101321433)) (lf 3326223))) (node (node (node (lf 13355901063) (lf 3391835) (lf 13355901063) (lf 13355901063)) (node (lf 8707709976289488486564) (lf 7822203199355556839452) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 14564270217) (lf 138003205963790) (lf 14564270217) (lf 14564270217)) (node (lf 1941613) (lf 9002803822876323872788) (lf 1941613) (lf 1941613))) (node (node (lf 14161191059) (lf 13691543628) (lf 14161191059) (lf 14161191059)) (node (lf 11363716799950764785700) (lf 1144001175227056158) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 1531287651155091476) (lf 936839992360697894) (lf 1531287651155091476) (lf 1531287651155091476)) (node (lf 9224480056519836713138) (lf 118759605272624) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 85837127663780156267462668) (lf 1144019869408149568) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1007677) (lf 7822284277342989189172) (lf 1007677) (lf 1007677)) (node (lf 2056403) (lf 1130533262801600592) (lf 2056403) (lf 2056403)) (lf 14020088513050138345532)) (node (node (lf 15503646887) (lf 139649654702126) (lf 15503646887) (lf 15503646887)) (node (lf 9371810785588483047582) (lf 738675560167014408) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 1925349) (lf 9076842994153359736840) (lf 1925349) (lf 1925349)) (lf 3195173)))) (node (node (node (node (lf 1335429) (lf 3326259) (lf 1335429) (lf 1335429)) (node (lf 12416589961) (lf 109964048269376) (lf 12416589961) (lf 12416589961)) (node (lf 15369609417) (lf 1130537656016338952) (lf 15369609417) (lf 15369609417)) (node (lf 16443613413) (lf 1044936278015803404) (lf 16443613413) (lf 16443613413))) (node (node (lf 7453250302387237781643) (lf 3244397) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 131403519221903) (lf 7822338307344378200092) (lf 131403519221903) (lf 131403519221903)) (node (lf 130305886871693) (lf 1071941933398343700) (lf 130305886871693) (lf 130305886871693)) (node (lf 1957999) (lf 972891878788300822) (lf 1957999) (lf 1957999))) (node (node (lf 117110136348821) (lf 819740898585133084) (lf 117110136348821) (lf 117110136348821)) (node (lf 9002857884217955877012) (lf 7822239236948668891180) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 119311441748167) (lf 138003206242352) (lf 119311441748167) (lf 119311441748167)) (node (lf 1103514964915290292) (lf 1107994372333289542) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 12953313437) (lf 105563585773596) (lf 12953313437) (lf 12953313437)) (node (lf 2056363) (lf 954863182198456374) (lf 2056363) (lf 2056363)) (node (lf 14832803997) (lf 1071986464089030764) (lf 14832803997) (lf 14832803997)) (lf 2072801))) (node (node (node (lf 10000343173) (lf 3506497) (lf 10000343173) (lf 10000343173)) (node (lf 15772000427) (lf 116561923440716) (lf 15772000427) (lf 15772000427)) (node (lf 98531217785703672605851654) (lf 936833944040112140) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 6912794663) (lf 8781388847497343172622) (lf 6912794663) (lf 6912794663))) (node (node (lf 774704907278172292) (lf 3375485) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 1369129474381430828) (lf 7895981169550786134046) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 100948774286038799349235726) (lf 1071941933532561430) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 1958125) (lf 8781541981979301953572) (lf 1958125) (lf 1958125))) (node (node (lf 100615985488019) (lf 810742495423397932) (lf 100615985488019) (lf 100615985488019)) (node (lf 135802102669491) (lf 1144008871808450604) (lf 135802102669491) (lf 135802102669491)) (node (lf 9076798002144061571222) (lf 138004280049768) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 140204310421719) (lf 972891882009526342) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 1400995) (lf 10603839518) (lf 1400995) (lf 1400995)) (node (lf 12685058221) (lf 9371900858127027437632) (lf 12685058221) (lf 12685058221)) (node (lf 17114603743) (lf 8707493781512778776584) (lf 17114603743) (lf 17114603743)) (lf 3178761))) (node (node (node (lf 4764852231) (lf 3195219) (lf 4764852231) (lf 4764852231)) (node (lf 33538124849165) (lf 139652339056726) (lf 33538124849165) (lf 33538124849165)) (node (lf 14027399367) (lf 738675560569667598) (lf 14027399367) (lf 14027399367)) (node (lf 1908965) (lf 8781587005880947834894) (lf 1908965) (lf 1908965))) (node (node (lf 86871016292486) (lf 10603749406) (lf 86871016292486) (lf 86871016292486)) (node (lf 92487031301390908245950482) (lf 7379562407478526738462) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 102158438002440724053245970) (lf 1062939682415673380) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 1071986469257216176) (lf 1107986674543935526) (lf 1071986469257216176) (lf 1071986469257216176))) (node (node (lf 18790662152) (lf 963869287243235380) (lf 18790662152) (lf 18790662152)) (node (lf 9076653869361651925142) (lf 918829986730311726) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 778323) (lf 1130534361642156102) (lf 778323) (lf 778323)) (node (lf 25233883240) (lf 1062977069904658536) (lf 25233883240) (lf 25233883240))) (node (node (lf 1368103) (lf 138550008840236) (lf 1368103) (lf 1368103)) (node (lf 8523341871) (lf 1144052852273938510) (lf 8523341871) (lf 8523341871)) (node (lf 15101272273) (lf 1062950676256882696) (lf 15101272273) (lf 15101272273)) (lf 3375389))) (node (node (node (lf 4899020807) (lf 3408225) (lf 4899020807) (lf 4899020807)) (node (lf 8707709976289488437388) (lf 7527082315773431414812) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1663051) (lf 1130533258372415502) (lf 1663051) (lf 1663051)) (node (lf 13429720636300764741676) (lf 1098979474081218580) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 7748434236364146507923) (lf 639043) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 101716973740181) (lf 6641611587432091074604) (lf 101716973740181) (lf 101716973740181)) (node (lf 14832836821) (lf 1044926383417786406) (lf 14832836821) (lf 14832836821)) (node (lf 8389566565) (lf 8707755012281399296048) (lf 8389566565) (lf 8389566565))) (node (node (lf 14832345229) (lf 112155421147203) (lf 14832345229) (lf 14832345229)) (node (lf 1007679) (lf 9371864822732938641460) (lf 1007679) (lf 1007679)) (node (lf 9224371956932425629850) (lf 1107999867945271376) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 9335178535360133824700)) (node (node (lf 127005338427527) (lf 112162266251316) (lf 127005338427527) (lf 127005338427527)) (node (lf 175926223028284) (lf 792718755695558664) (lf 175926223028284) (lf 175926223028284)) (node (lf 1990887) (lf 9002650696090946486284) (lf 1990887) (lf 1990887)) (lf 3211559)))) (node (node (node (node (lf 1204363) (lf 3408183) (lf 1204363) (lf 1204363)) (node (lf 1044936280432230564) (lf 117660629778496) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 15369576581) (lf 1130484879725854732) (lf 15369576581) (lf 15369576581)) (node (lf 16443547813) (lf 8781541968785162420236) (lf 16443547813) (lf 16443547813))) (node (node (lf 42334217805837) (lf 3342703) (lf 42334217805837) (lf 42334217805837)) (node (lf 105015105872015) (lf 954848888547295260) (lf 105015105872015) (lf 105015105872015)) (node (lf 15906611405) (lf 738675561106538518) (lf 15906611405) (lf 15906611405)) (node (lf 69826438094895) (lf 9076861016248450646038) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 954862087519248530) (lf 963856087936163868) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 65424633258023) (lf 7822284272944942678060) (lf 65424633258023) (lf 65424633258023)) (node (lf 122610110881943) (lf 1130533260654116912) (lf 122610110881943) (lf 122610110881943)) (node (lf 8523800691) (lf 1098992670636671056) (lf 8523800691) (lf 8523800691))) (node (node (lf 12886196380) (lf 116558702215196) (lf 12886196380) (lf 12886196380)) (node (lf 4362575917) (lf 9372080996614564446262) (lf 4362575917) (lf 4362575917)) (node (lf 1826911) (lf 1108015258624950299) (lf 1826911) (lf 1826911)) (lf 139654889996480))) (node (node (node (lf 11074117765) (lf 3227975) (lf 11074117765) (lf 11074117765)) (node (lf 8633859947400709554314) (lf 139651667968076) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 118210990497927) (lf 1044920335097200652) (lf 118210990497927) (lf 118210990497927)) (node (lf 15638257831) (lf 7305703364793423233038) (lf 15638257831) (lf 15638257831))) (node (node (lf 918828892453707908) (lf 3506557) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 11879702701) (lf 7527055295275178770462) (lf 11879702701) (lf 11879702701)) (node (lf 53331750412361) (lf 1130494776941264932) (lf 53331750412361) (lf 53331750412361)) (node (lf 16040927409) (lf 8781587017975575740452) (lf 16040927409) (lf 16040927409))) (node (node (lf 118208171532423) (lf 1135001675037114412) (lf 118208171532423) (lf 118208171532423)) (node (lf 101717107859607) (lf 7084369475098456277038) (lf 101717107859607) (lf 101717107859607)) (node (lf 123709622509781) (lf 138004682702958) (lf 123709622509781) (lf 123709622509781)) (node (lf 140204310323383) (lf 1062968272603676742) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 10773348923200854310916) (lf 138549069316126) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 16980091053) (lf 9371909869724328706120) (lf 16980091053) (lf 16980091053)) (node (lf 17114587295) (lf 9076437670186895654920) (lf 17114587295) (lf 17114587295)) (lf 3326217))) (node (node (node (lf 9597689991) (lf 3424597) (lf 9597689991) (lf 9597689991)) (node (lf 97318390292621) (lf 6641539521041959993372) (lf 97318390292621) (lf 97318390292621)) (node (lf 119311039013063) (lf 792718756098211854) (lf 119311039013063) (lf 119311039013063)) (node (lf 7449960491) (lf 1071975468100337678) (lf 7449960491) (lf 7449960491))) (node (node (lf 783713206178758790) (lf 12080930868) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 12282388627) (lf 7822320294045380313118) (lf 12282388627) (lf 12282388627)) (node (lf 16309215443) (lf 1130537657895387172) (lf 16309215443) (lf 16309215443)) (node (lf 7986896979) (lf 8781587019075087368230) (lf 7986896979) (lf 7986896979))) (node (node (lf 253979) (lf 864791194952532022) (lf 253979) (lf 253979)) (node (lf 106115288719541) (lf 954858784151945262) (lf 106115288719541) (lf 106115288719541)) (node (lf 1810635) (lf 1130538759688732742) (lf 1810635) (lf 1810635)) (node (lf 2072827) (lf 1108015265201700972) (lf 2072827) (lf 2072827))) (node (node (lf 10847144912193109418018) (lf 105564793733166) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 12953575583) (lf 129752774959212) (lf 12953575583) (lf 12953575583)) (node (lf 843877) (lf 972891877848776712) (lf 843877) (lf 843877)) (lf 3490077))) (node (node (node (lf 13490004101) (lf 3539297) (lf 13490004101) (lf 13490004101)) (node (lf 26941189316623) (lf 7084369465202851627036) (lf 26941189316623) (lf 26941189316623)) (node (lf 15772262603) (lf 1107970730014720014) (lf 15772262603) (lf 15772262603)) (node (lf 139104127639757) (lf 1098997066267262996) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 29139004465171) (lf 14362632278) (lf 29139004465171) (lf 29139004465171)) (node (lf 103916265447573) (lf 7527055302971760164908) (lf 103916265447573) (lf 103916265447573)) (node (lf 16443482325) (lf 1071947981182058534) (lf 16443482325) (lf 16443482325)) (node (lf 68727329300533) (lf 8707800048277673082928) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 10551816850382935736334) (lf 116553870327875) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 1548467) (lf 7379562420672666271798) (lf 1548467) (lf 1548467)) (node (lf 8389402717) (lf 129756868862060) (lf 8389402717) (lf 8389402717)) (lf 14093884496544902529086)) (node (node (lf 11208532105) (lf 123157382692916) (lf 11208532105) (lf 11208532105)) (node (lf 12953575601) (lf 891797947497889800) (lf 12953575601) (lf 12953575601)) (node (lf 1089999768121016482) (lf 972859992279531532) (lf 1089999768121016482) (lf 1089999768121016482)) (lf 3326247))))) (node (node (node (node (node (lf 90117) (lf 3457327) (lf 90117) (lf 90117)) (node (lf 15637733513) (lf 112162400469046) (lf 15637733513) (lf 15637733513)) (node (lf 12953526449) (lf 138003205914632) (lf 12953526449) (lf 12953526449)) (node (lf 7852630117) (lf 9002749775282748817420) (lf 7852630117) (lf 7852630117))) (node (node (lf 80396297311661228071944203) (lf 3309923) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 61026049810447) (lf 9297978754052024352796) (lf 61026049810447) (lf 61026049810447)) (node (lf 59928820162573) (lf 792714906532446228) (lf 59928820162573) (lf 59928820162573)) (node (lf 16980484301) (lf 972867689532129302) (lf 16980484301) (lf 16980484301))) (node (node (lf 29139004465157) (lf 16912769148) (lf 29139004465157) (lf 29139004465157)) (node (lf 103915996881045) (lf 6715425585324827770924) (lf 103915996881045) (lf 103915996881045)) (node (lf 65426781003799) (lf 101166882185264) (lf 65426781003799) (lf 65426781003799)) (node (lf 139104664461525) (lf 1108004267401068592) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 12819095703) (lf 1135030262339436640) (lf 12819095703) (lf 12819095703)) (node (lf 1564843) (lf 9371810780636921724982) (lf 1564843) (lf 1564843)) (node (lf 6241755165) (lf 1062977065811017832) (lf 6241755165) (lf 6241755165)) (lf 9408965512754617893054))) (node (node (node (lf 872488965) (lf 3440955) (lf 872488965) (lf 872488965)) (node (lf 1400875) (lf 13422411848) (lf 1400875) (lf 1400875)) (node (lf 125358017413252) (lf 1130494775330652172) (lf 125358017413252) (lf 125358017413252)) (node (lf 7047274567) (lf 1062968268711362572) (lf 7047274567) (lf 7047274567))) (node (node (lf 95118293049483) (lf 3408249) (lf 95118293049483) (lf 95118293049483)) (node (lf 8781505959783715651750) (lf 9371909845535072895004) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 61028331806791) (lf 138001058545686) (lf 61028331806791) (lf 61028331806791)) (node (lf 17114718439) (lf 972874287541518372) (lf 17114718439) (lf 17114718439))) (node (node (lf 3691175955) (lf 819744752982736926) (lf 3691175955) (lf 3691175955)) (node (lf 11437260579116744491030) (lf 900814488709169196) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 118211661586583) (lf 1107982275759226928) (lf 118211661586583) (lf 118211661586583)) (node (lf 8523800631) (lf 135254427238518) (lf 8523800631) (lf 8523800631))) (node (node (lf 15033958556) (lf 94568603549726) (lf 15033958556) (lf 15033958556)) (node (lf 8389107765) (lf 7896125303430559924288) (lf 8389107765) (lf 8389107765)) (node (lf 6376054863) (lf 1108016360619688046) (lf 6376054863) (lf 6376054863)) (lf 3227907))) (node (node (node (lf 1105927) (lf 3391821) (lf 1105927) (lf 1105927)) (node (lf 59926403964965) (lf 17046683726) (lf 59926403964965) (lf 59926403964965)) (node (lf 1035945575462789254) (lf 1130534357749841932) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 16577781927) (lf 936849887092932622) (lf 16577781927) (lf 16577781927))) (node (node (lf 43432789794823) (lf 3441023) (lf 43432789794823) (lf 43432789794823)) (node (lf 12953460911) (lf 7527082316872943042590) (lf 12953460911) (lf 12953460911)) (node (lf 1513262256791060552) (lf 1130512369127571492) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 15906709713) (lf 1108004266595762212) (lf 15906709713) (lf 15906709713))) (node (node (lf 963870386419851410) (lf 819754099167117364) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 135801968418967) (lf 9371765740242601426990) (lf 135801968418967) (lf 135801968418967)) (node (lf 119311374647496) (lf 118760544624710) (lf 119311374647496) (lf 119311374647496)) (node (lf 1144050111280234678) (lf 9076861042636729712710) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 12148056197) (lf 105564659515436) (lf 12148056197) (lf 12148056197)) (node (lf 4362592303) (lf 1144026463994495052) (lf 4362592303) (lf 4362592303)) (node (lf 1585320401457348688) (lf 7674584199774221926408) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3162383))) (node (node (node (lf 11208351879) (lf 3490135) (lf 11208351879) (lf 11208351879)) (node (lf 130304812884133) (lf 7527046286976412385308) (lf 130304812884133) (lf 130304812884133)) (node (lf 15638077641) (lf 936833944174329870) (lf 15638077641) (lf 15638077641)) (node (lf 16040943787) (lf 7674584206371291693076) (lf 16040943787) (lf 16040943787))) (node (node (lf 3422740499) (lf 12885450816) (lf 3422740499) (lf 3422740499)) (node (lf 29140480991253) (lf 9371864810638310735902) (lf 29140480991253) (lf 29140480991253)) (node (lf 1531274456545771540) (lf 138001058676774) (lf 1531274456545771540) (lf 1531274456545771540)) (node (lf 16577880275) (lf 9076861025044543668262) (lf 16577880275) (lf 16577880275))) (node (node (lf 1286173) (lf 918839882200670272) (lf 1286173) (lf 1286173)) (node (lf 516157) (lf 7896026217641687826484) (lf 516157) (lf 516157)) (node (lf 2056415) (lf 1044949473161969744) (lf 2056415) (lf 2056415)) (lf 14020088513050675347548)) (node (node (lf 11745419399) (lf 117659421818926) (lf 11745419399) (lf 11745419399)) (node (lf 12819226783) (lf 698139315229851656) (lf 12819226783) (lf 12819226783)) (node (lf 843843) (lf 1071975467697684488) (lf 843843) (lf 843843)) (lf 3490079)))) (node (node (node (node (lf 1106053) (lf 3244337) (lf 1106053) (lf 1106053)) (node (lf 12416491657) (lf 123157516910646) (lf 12416491657) (lf 12416491657)) (node (lf 614467) (lf 1130533257969762312) (lf 614467) (lf 614467)) (node (lf 16443580645) (lf 972874285930905612) (lf 16443580645) (lf 16443580645))) (node (node (lf 11476787339) (lf 3309929) (lf 11476787339) (lf 11476787339)) (node (lf 91277957943850287122169870) (lf 9298023790048298139676) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 114912724082829) (lf 1044920335634071572) (lf 114912724082829) (lf 114912724082829)) (node (lf 130307497500845) (lf 1098979474215436310) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 117110136283283) (lf 783715955829489692) (lf 117110136283283) (lf 117110136283283)) (node (lf 9002857885867424759972) (lf 7084369473998944649260) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 12618104422856248672278) (lf 936845489918836784) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 1135041812513980628) (lf 118760544862278) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 14966841503) (lf 95667980976156) (lf 14966841503) (lf 14966841503)) (node (lf 1466523) (lf 7896125297933001785398) (lf 1466523) (lf 1466523)) (node (lf 15101304989) (lf 1099005862830047336) (lf 15101304989) (lf 15101304989)) (lf 2089185))) (node (node (node (lf 2483134469) (lf 3375425) (lf 2483134469) (lf 2483134469)) (node (lf 7181033515) (lf 138551887888456) (lf 7181033515) (lf 7181033515)) (node (lf 47834058006599) (lf 138001058463756) (lf 47834058006599) (lf 47834058006599)) (node (lf 7449927719) (lf 7305649321597894688782) (lf 7449927719) (lf 7449927719))) (node (node (lf 112710479093893) (lf 3539321) (lf 112710479093893) (lf 112710479093893)) (node (lf 8781505959233624260750) (lf 7527046288075924013086) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 61028197556239) (lf 1044920335768289302) (lf 61028197556239) (lf 61028197556239)) (node (lf 140203773452463) (lf 7674737337554715590692) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 30238650327059) (lf 1134996726899245086) (lf 30238650327059) (lf 30238650327059)) (node (lf 11437512784544503480342) (lf 9298077842039919706156) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 135804116066455) (lf 114361558589520) (lf 135804116066455) (lf 135804116066455)) (node (lf 69826975162455) (lf 1108015263054217324) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 417827) (lf 105563719991326) (lf 417827) (lf 417827)) (node (lf 12953559221) (lf 1135012667535769664) (lf 12953559221) (lf 12953559221)) (node (lf 6375989279) (lf 6493884492663606050824) (lf 6375989279) (lf 6375989279)) (lf 3449251))) (node (node (node (lf 4764803079) (lf 3244369) (lf 4764803079) (lf 4764803079)) (node (lf 59926672416805) (lf 139652204838996) (lf 59926672416805) (lf 59926672416805)) (node (lf 44535120453641) (lf 1130538755796418572) (lf 44535120453641) (lf 44535120453641)) (node (lf 1621353597059760200) (lf 8781541969884674048014) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 96217938911371) (lf 10940022812) (lf 96217938911371) (lf 96217938911371)) (node (lf 1581233) (lf 7379517371482252951582) (lf 1581233) (lf 1581233)) (node (lf 123159329734856) (lf 138003206144036) (lf 123159329734856) (lf 123159329734856)) (node (lf 15906513073) (lf 7674638259462424887334) (lf 15906513073) (lf 15906513073))) (node (node (lf 1543675913) (lf 98966985883700) (lf 1543675913) (lf 1543675913)) (node (lf 135801968320663) (lf 9371810776238875213870) (lf 135801968320663) (lf 135801968320663)) (node (lf 761939) (lf 1062958374113345606) (lf 761939) (lf 761939)) (node (lf 7986913385) (lf 1108004269548552272) (lf 7986913385) (lf 7986913385))) (node (node (lf 125906229502117) (lf 116559775957036) (lf 125906229502117) (lf 125906229502117)) (node (lf 4228309023) (lf 9371909871923351961676) (lf 4228309023) (lf 4228309023)) (node (lf 1843423) (lf 828759097586614280) (lf 1843423) (lf 1843423)) (lf 3277079))) (node (node (node (lf 13356032135) (lf 3440987) (lf 13356032135) (lf 13356032135)) (node (lf 8707655931444491223180) (lf 9371729701549977747484) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 15638012041) (lf 1044920335231418382) (lf 15638012041) (lf 15638012041)) (node (lf 68726792478765) (lf 891813891221798932) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 12013723795) (lf 13690830915) (lf 12013723795) (lf 12013723795)) (node (lf 11363716799950764785684) (lf 9371900839435329765406) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 14564368595) (lf 1130517866820010022) (lf 14564368595) (lf 14564368595)) (node (lf 2007157) (lf 1062950678941237296) (lf 2007157) (lf 2007157))) (node (node (lf 10537312397) (lf 1144019866924638272) (lf 10537312397) (lf 10537312397)) (node (lf 516147) (lf 9298023803242437673012) (lf 516147) (lf 516147)) (node (lf 1728667) (lf 1071971070926241872) (lf 1728667) (lf 1728667)) (lf 114852565098911132447113276)) (node (node (lf 15503515783) (lf 100067638165556) (lf 15503515783) (lf 15503515783)) (node (lf 1581121) (lf 1130493675550572552) (lf 1581121) (lf 1581121)) (node (lf 1990885) (lf 8781713103371979554824) (lf 1990885) (lf 1990885)) (lf 3227941)))) (node (node (node (node (lf 1138823) (lf 3391797) (lf 1138823) (lf 1138823)) (node (lf 15637881009) (lf 112163071557696) (lf 15637881009) (lf 15637881009)) (node (lf 13758963845) (lf 1130538755527983112) (lf 13758963845) (lf 13758963845)) (node (lf 1941733) (lf 1062950676525318156) (lf 1941733) (lf 1941733))) (node (node (lf 1155085) (lf 3162479) (lf 1155085) (lf 1155085)) (node (lf 96218744414351) (lf 7896125283639350624284) (lf 96218744414351) (lf 96218744414351)) (node (lf 14832771277) (lf 1130534358286712852) (lf 14832771277) (lf 14832771277)) (node (lf 69826438324271) (lf 1044953870872936470) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 117110136283269) (lf 864780749122306076) (lf 117110136283269) (lf 117110136283269)) (node (lf 9002857885867424645268) (lf 9297978762848117375020) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 119311441748119) (lf 1044931880975925296) (lf 119311441748119) (lf 119311441748119)) (node (lf 9298262528114529304756) (lf 118761215950928) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 15100797085) (lf 109961632350236) (lf 15100797085) (lf 15100797085)) (node (lf 2056347) (lf 1144014369366589494) (lf 2056347) (lf 2056347)) (node (lf 16980353229) (lf 1130534364192292972) (lf 16980353229) (lf 16980353229)) (lf 2072769))) (node (node (node (lf 11074084997) (lf 3522881) (lf 11074084997) (lf 11074084997)) (node (lf 11745452171) (lf 117661435084876) (lf 11745452171) (lf 11745452171)) (node (lf 98531217821732469624815622) (lf 1130517865075179532) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16040927463) (lf 9002749776382260445198) (lf 16040927463) (lf 16040927463))) (node (node (lf 918820095354028164) (lf 3391869) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 167129056133164) (lf 9297933719155262193694) (lf 167129056133164) (lf 167129056133164)) (node (lf 100949364644900102929465358) (lf 1130534358420930582) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16040960209) (lf 972891879727824932) (lf 16040960209) (lf 16040960209))) (node (node (lf 118208171532435) (lf 819749701120606252) (lf 118208171532435) (lf 118208171532435)) (node (lf 105015777091751) (lf 9298113870836938735660) (lf 105015777091751) (lf 105015777091751)) (node (lf 9076770979996205891734) (lf 129754721378412) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 140204310421687) (lf 8707800060372300988486) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 1466531) (lf 116558836432926) (lf 1466531) (lf 1466531)) (node (lf 12685058205) (lf 9371909865326282195008) (lf 12685058205) (lf 12685058205)) (node (lf 15101321375) (lf 9076428662987640897544) (lf 15101321375) (lf 15101321375)) (lf 3211529))) (node (node (node (lf 2617434119) (lf 3277139) (lf 2617434119) (lf 2617434119)) (node (lf 59926403915789) (lf 138553498501216) (lf 59926403915789) (lf 59926403915789)) (node (lf 14564270279) (lf 1130493675953225742) (lf 14564270279) (lf 14564270279)) (node (lf 1908937) (lf 9076734911060837531662) (lf 1908937) (lf 1908937))) (node (node (lf 95667109314694) (lf 11544059948) (lf 95667109314694) (lf 95667109314694)) (node (lf 12282405043) (lf 7527136360068471586846) (lf 12282405043) (lf 12282405043)) (node (lf 14430150867) (lf 1130533259848810532) (lf 14430150867) (lf 14430150867)) (node (lf 1990771) (lf 972886382303821862) (lf 1990771) (lf 1990771))) (node (node (lf 18790645768) (lf 1008905283517022260) (lf 18790645768) (lf 18790645768)) (node (lf 9076626847213796245654) (lf 7822338317239982850094) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 104576584825608356753915930) (lf 1098987171132375110) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 2056315) (lf 1071984269159415912) (lf 2056315) (lf 2056315))) (node (node (lf 30239724199943) (lf 139649520484396) (lf 30239724199943) (lf 30239724199943)) (node (lf 8523341855) (lf 9298167936022699835476) (lf 8523341855) (lf 8523341855)) (node (lf 15101272273) (lf 1107986672530669576) (lf 15101272273) (lf 15101272273)) (lf 3391773))) (node (node (node (lf 4899020805) (lf 3440993) (lf 4899020805) (lf 4899020805)) (node (lf 1433647) (lf 8264952078723155656732) (lf 1433647) (lf 1433647)) (node (lf 5302231115) (lf 1071941932995690510) (lf 5302231115) (lf 5302231115)) (node (lf 16980484331) (lf 972891878654083092) (lf 16980484331) (lf 16980484331))) (node (node (lf 1220629) (lf 14228414548) (lf 1220629) (lf 1220629)) (node (lf 99517816152213) (lf 6715398563727063498796) (lf 99517816152213) (lf 99517816152213)) (node (lf 16443449557) (lf 1130531060959739942) (lf 16443449557) (lf 16443449557)) (node (lf 8389566549) (lf 8781541988576371720240) (lf 8389566549) (lf 8389566549))) (node (node (lf 121506572181645) (lf 954875276826345539) (lf 121506572181645) (lf 121506572181645)) (node (lf 417835) (lf 8265096207105371308084) (lf 417835) (lf 417835)) (node (lf 1810525) (lf 1130538760359821392) (lf 1810525) (lf 1810525)) (lf 2089087)) (node (node (lf 8486322024707295297670) (lf 12080234548) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1441187619047702576) (lf 1130500272620437512) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1892515) (lf 6493920523659648335884) (lf 1892515) (lf 1892515)) (lf 3227943)))) (node (node (node (node (lf 1335435) (lf 3424567) (lf 1335435) (lf 1335435)) (node (lf 1044931881714614408) (lf 123158187999296) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 15369674957) (lf 698140415009931276) (lf 15369674957) (lf 15369674957)) (node (lf 1876133) (lf 972891878117212172) (lf 1876133) (lf 1876133))) (node (node (lf 9887652997285959254020) (lf 3482023) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 131404458746023) (lf 1134992876326469660) (lf 131404458746023) (lf 131404458746023)) (node (lf 14832738445) (lf 747682760361295894) (lf 14832738445) (lf 14832738445)) (node (lf 13503584176538450182190) (lf 7674593222366639472676) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 954862087049461892) (lf 1134992876326379548) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 65424633258007) (lf 7896071249239915102252) (lf 65424633258007) (lf 65424633258007)) (node (lf 135804250415303) (lf 1071953478740197424) (lf 135804250415303) (lf 135804250415303)) (node (lf 7986896983) (lf 1107999869891428432) (lf 7986896983) (lf 7986896983))) (node (node (lf 15033680028) (lf 117658213859356) (lf 15033680028) (lf 15033680028)) (node (lf 4362575901) (lf 8265042170506912530496) (lf 4362575901) (lf 4362575901)) (node (lf 6510338135) (lf 1108015261108060268) (lf 6510338135) (lf 6510338135)) (lf 3162371))) (node (node (node (lf 1155205) (lf 3293511) (lf 1155205) (lf 1155205)) (node (lf 1417261) (lf 14227767374) (lf 1417261) (lf 1417261)) (node (lf 127008023044231) (lf 1130531059214909452) (lf 127008023044231) (lf 127008023044231)) (node (lf 16577847527) (lf 7674638246268285353998) (lf 16577847527) (lf 16577847527))) (node (node (lf 1171471) (lf 3539325) (lf 1171471) (lf 1171471)) (node (lf 106114751783085) (lf 783713201815928862) (lf 106114751783085) (lf 106114751783085)) (node (lf 12396644407632502292552) (lf 792723704772952100) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 1958097) (lf 9002947946860493013028) (lf 1958097) (lf 1958097))) (node (node (lf 118209782210711) (lf 810743601377476654) (lf 118209782210711) (lf 118209782210711)) (node (lf 135802102669479) (lf 7527091332868290822190) (lf 135802102669479) (lf 135802102669479)) (node (lf 119311441764553) (lf 138005085356148) (lf 119311441764553) (lf 119311441764553)) (node (lf 140204310192311) (lf 1071975471858434118) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 10773348927598900822020) (lf 139648580960286) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 16980091037) (lf 9371954905720602493000) (lf 16980091037) (lf 16980091037)) (node (lf 1843297) (lf 828743704423596040) (lf 1843297) (lf 1843297)) (lf 3457291))) (node (node (node (lf 10134560903) (lf 3490133) (lf 10134560903) (lf 10134560903)) (node (lf 95119232770189) (lf 7379409283991684235292) (lf 95119232770189) (lf 95119232770189)) (node (lf 114912455614601) (lf 1130500273023090702) (lf 114912455614601) (lf 114912455614601)) (node (lf 16040960235) (lf 1108004265119367182) (lf 16040960235) (lf 16040960235))) (node (node (lf 1204243) (lf 12080144436) (lf 1204243) (lf 1204243)) (node (lf 16308953267) (lf 8265042151815214858270) (lf 16308953267) (lf 16308953267)) (node (lf 14430134419) (lf 1107975678689460260) (lf 14430134419) (lf 14430134419)) (node (lf 7986896947) (lf 9076734924254977064998) (lf 7986896947) (lf 7986896947))) (node (node (lf 1286299) (lf 954863187500105782) (lf 1286299) (lf 1286299)) (node (lf 12416639157) (lf 1135002771931119662) (lf 12416639157) (lf 12416639157)) (node (lf 2056413) (lf 118761215098907) (lf 2056413) (lf 2056413)) (node (lf 2089211) (lf 1108016364713328750) (lf 2089211) (lf 2089211))) (node (node (lf 10847144907794593103878) (lf 109962840309806) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 17114341567) (lf 698134917183275016) (lf 17114341567) (lf 17114341567)) (node (lf 876645) (lf 8707800026287440527368) (lf 876645) (lf 876645)) (lf 3522845))) (node (node (node (lf 109960357789828) (lf 3162467) (lf 109960357789828) (lf 109960357789828)) (node (lf 61026184060967) (lf 7379517370382741323804) (lf 61026184060967) (lf 61026184060967)) (node (lf 13758980235) (lf 1130538755930636302) (lf 13758980235) (lf 13758980235)) (node (lf 130307900154029) (lf 8707908119275567382548) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 1946329093) (lf 14362001475) (lf 1946329093) (lf 1946329093)) (node (lf 134702859493557) (lf 783720898397323308) (lf 134702859493557) (lf 134702859493557)) (node (lf 14832803989) (lf 1130534359494672422) (lf 14832803989) (lf 14832803989)) (node (lf 68727329169461) (lf 8781587024572645507120) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 10551960965571011592206) (lf 139646433083459) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1548459) (lf 7527136373262611120182) (lf 1548459) (lf 1548459)) (node (lf 6510321693) (lf 138004548747372) (lf 6510321693) (lf 6510321693)) (lf 14093884496544902398014)) (node (node (lf 15637733541) (lf 138550545711156) (lf 15637733541) (lf 15637733541)) (node (lf 1581247) (lf 1130512367248523272) (lf 1581247) (lf 1581247)) (node (lf 1876069) (lf 828752500785184780) (lf 1876069) (lf 1876069)) (lf 3375405))))) (node (node (node (node (node (lf 90119) (lf 3506479) (lf 90119) (lf 90119)) (node (lf 12416589989) (lf 12214452278) (lf 12416589989) (lf 12416589989)) (node (lf 1581241) (lf 1044920334828765192) (lf 1581241) (lf 1581241)) (node (lf 7315693605) (lf 828759097855049740) (lf 7315693605) (lf 7315693605))) (node (node (lf 9597722763) (lf 3342691) (lf 9597722763) (lf 9597722763)) (node (lf 34637770711055) (lf 9371765730346996776988) (lf 34637770711055) (lf 34637770711055)) (node (lf 12249124504285802504266) (lf 138001058529300) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 16980484269) (lf 972868789043773462) (lf 16980484269) (lf 16980484269))) (node (node (lf 46732801187861) (lf 16912449603) (lf 46732801187861) (lf 46732801187861)) (node (lf 134702859460773) (lf 7527082324569524437036) (lf 134702859460773) (lf 134702859460773)) (node (lf 65426780905495) (lf 138001058758704) (lf 65426780905495) (lf 65426780905495)) (node (lf 139104664461493) (lf 8781695110963702595632) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 14966579351) (lf 1144037461594194016) (lf 14966579351) (lf 14966579351)) (node (lf 1564827) (lf 7896107283534492270646) (lf 1564827) (lf 1564827)) (node (lf 8389369885) (lf 1130533264412213352) (lf 8389369885) (lf 8389369885)) (lf 2089213))) (node (node (node (lf 1409359877) (lf 3473723) (lf 1409359877) (lf 1409359877)) (node (lf 3154485291) (lf 116561655005256) (lf 3154485291) (lf 3154485291)) (node (lf 125358554284164) (lf 792718755963994124) (lf 125358554284164) (lf 125358554284164)) (node (lf 7047274535) (lf 1108004264985149452) (lf 7047274535) (lf 7047274535))) (node (node (lf 112710479093899) (lf 3424633) (lf 112710479093899) (lf 112710479093899)) (node (lf 8781442908838841073806) (lf 9372080982320913285148) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 44535523106831) (lf 891797948437413910) (lf 44535523106831) (lf 44535523106831)) (node (lf 16040911023) (lf 9002803831672416895012) (lf 16040911023) (lf 16040911023))) (node (node (lf 3691241495) (lf 864780749256523806) (lf 3691241495) (lf 3691241495)) (node (lf 11437512784544503578662) (lf 9298059827641410191404) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 135804116164759) (lf 1130538758212337712) (lf 135804116164759) (lf 135804116164759)) (node (lf 7986667575) (lf 1062977067757174888) (lf 7986667575) (lf 7986667575))) (node (node (lf 303139) (lf 95668115193886) (lf 303139) (lf 303139)) (node (lf 4094009373) (lf 9298077853035035983936) (lf 4094009373) (lf 4094009373)) (node (lf 8523604055) (lf 1130538762373087342) (lf 8523604055) (lf 8523604055)) (lf 3293443))) (node (node (node (lf 1006706695) (lf 3359055) (lf 1006706695) (lf 1006706695)) (node (lf 59926403964941) (lf 117661971955796) (lf 59926403964941) (lf 59926403964941)) (node (lf 126458200121478) (lf 1098963530625744908) (lf 126458200121478) (lf 126458200121478)) (node (lf 15503777959) (lf 118759604994062) (lf 15503777959) (lf 15503777959))) (node (node (lf 43433863667727) (lf 3473791) (lf 43433863667727) (lf 43433863667727)) (node (lf 12953460909) (lf 810734799580200990) (lf 12953460909) (lf 12953460909)) (node (lf 14027432137) (lf 936838892849070116) (lf 14027432137) (lf 14027432137)) (node (lf 15906709681) (lf 8707908128071660404772) (lf 15906709681) (lf 15906709681))) (node (node (lf 963870385950048390) (lf 864790095440904244) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 105015642742935) (lf 7527136368864564609070) (lf 105015642742935) (lf 105015642742935)) (node (lf 123159866687688) (lf 138003206422598) (lf 123159866687688) (lf 123159866687688)) (node (lf 1112522164304265398) (lf 1044953874765250640) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 15369412773) (lf 109962706092076) (lf 15369412773) (lf 15369412773)) (node (lf 4362592287) (lf 9298113888429124780108) (lf 4362592287) (lf 4362592287)) (node (lf 193520556818512) (lf 972867688592605192) (lf 193520556818512) (lf 193520556818512)) (lf 3211535))) (node (node (node (lf 13355835527) (lf 3539287) (lf 13355835527) (lf 13355835527)) (node (lf 130303739076749) (lf 6715398554930970476572) (lf 130303739076749) (lf 130303739076749)) (node (lf 14027399305) (lf 1130517865209397262) (lf 14027399305) (lf 14027399305)) (node (lf 15772246187) (lf 972867689397911572) (lf 15772246187) (lf 15772246187))) (node (node (lf 10134659219) (lf 13423108168) (lf 10134659219) (lf 10134659219)) (node (lf 64324987412517) (lf 963857187447881758) (lf 64324987412517) (lf 64324987412517)) (node (lf 12544308438262509879316) (lf 891803996086911014) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 16577880243) (lf 891813893100847152) (lf 16577880243) (lf 16577880243))) (node (node (lf 10478164998020038606868) (lf 1135012670153392192) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 499763) (lf 9297978767246163886132) (lf 499763) (lf 499763)) (node (lf 1826971) (lf 1130531063778312272) (lf 1826971) (lf 1826971)) (lf 14020088513050675347516)) (node (node (lf 15503581351) (lf 123156980039726) (lf 15503581351) (lf 15503581351)) (node (lf 17114325167) (lf 698140414741495816) (lf 17114325167) (lf 17114325167)) (node (lf 106994141370981130044981282) (lf 1108004264716713992) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3522847)))) (node (node (node (node (lf 1138821) (lf 3309873) (lf 1138821) (lf 1138821)) (node (lf 15637880997) (lf 138550679928886) (lf 15637880997) (lf 15637880997)) (node (lf 680003) (lf 1071941932593037320) (lf 680003) (lf 680003)) (node (lf 1908965) (lf 9002803818478277361676) (lf 1908965) (lf 1908965))) (node (node (lf 13624270987) (lf 3342697) (lf 13624270987) (lf 13624270987)) (node (lf 97318524510351) (lf 9371810766343270563868) (lf 97318524510351) (lf 97318524510351)) (node (lf 15906480331) (lf 1130531059751780372) (lf 15906480331) (lf 15906480331)) (node (lf 139104127393965) (lf 1107986673470193686) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 99516339626117) (lf 810737553593761820) (lf 99516339626117) (lf 99516339626117)) (node (lf 9002857885867424759956) (lf 7527091331768779194412) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 12618104419007622332438) (lf 1130517867491098672) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 1135041812513980596) (lf 1071965575314260038) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 122606218043535) (lf 98966515908636) (lf 122606218043535) (lf 122606218043535)) (node (lf 2056371) (lf 9298077847537477845046) (lf 2056371) (lf 2056371)) (node (lf 14832804045) (lf 1108013062084804712) (lf 14832804045) (lf 14832804045)) (lf 2089153))) (node (node (node (lf 2483200005) (lf 3408193) (lf 2483200005) (lf 2483200005)) (node (lf 11745468587) (lf 139651399532616) (lf 11745468587) (lf 11745468587)) (node (lf 56630687899719) (lf 891797947766325260) (lf 56630687899719) (lf 56630687899719)) (node (lf 7986798663) (lf 7674584203072756809742) (lf 7986798663) (lf 7986798663))) (node (node (lf 112711552835717) (lf 3187075) (lf 112711552835717) (lf 112711552835717)) (node (lf 1450033) (lf 774706002561171486) (lf 1450033) (lf 1450033)) (node (lf 52232104501263) (lf 1130531059885998102) (lf 52232104501263) (lf 52232104501263)) (node (lf 1144045712696983726) (lf 972886382169604132) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 47832446984211) (lf 1134993975838007326) (lf 47832446984211) (lf 47832446984211)) (node (lf 101717107957927) (lf 9371864818334892130348) (lf 101717107957927) (lf 101717107957927)) (node (lf 9076798002144061571270) (lf 138002669437008) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 69826975031351) (lf 1099009163311087726) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 1351843) (lf 109961766567966) (lf 1351843) (lf 1351843)) (node (lf 12953559213) (lf 1144019866924728384) (lf 12953559213) (lf 12953559213)) (node (lf 8523603999) (lf 828739306377019400) (lf 8523603999) (lf 8523603999)) (lf 3514795))) (node (node (node (lf 1543626759) (lf 3293521) (lf 1543626759) (lf 1543626759)) (node (lf 59927477755949) (lf 123159664394326) (lf 59927477755949) (lf 59927477755949)) (node (lf 57729259986953) (lf 698140415144149006) (lf 57729259986953) (lf 57729259986953)) (node (lf 15638257865) (lf 9076689875064563744782) (lf 15638257865) (lf 15638257865))) (node (node (lf 96217938911367) (lf 10469531676) (lf 96217938911367) (lf 96217938911367)) (node (lf 1466419) (lf 7527091324072197799966) (lf 1466419) (lf 1466419)) (node (lf 1728595) (lf 1044925283906158628) (lf 1728595) (lf 1728595)) (node (lf 1908945) (lf 118759605190694) (lf 1908945) (lf 1908945))) (node (node (lf 153933104447496) (lf 954862087988478004) (lf 153933104447496) (lf 153933104447496)) (node (lf 7010591510958326464662) (lf 900815588220796974) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1007709) (lf 1130533262130511942) (lf 1007709) (lf 1007709)) (node (lf 25233899636) (lf 9076843033735778336848) (lf 25233899636) (lf 25233899636))) (node (node (lf 125906229436549) (lf 117659287601196) (lf 125906229436549) (lf 125906229436549)) (node (lf 8523341879) (lf 9372081008709192351820) (lf 8523341879) (lf 8523341879)) (node (lf 15101305041) (lf 972874285662470152) (lf 15101305041) (lf 15101305041)) (lf 3408153))) (node (node (node (lf 7305658333200028598407) (lf 3318163) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 8707709976289488486540) (lf 6715425576528734748700) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 119311039013001) (lf 1130531059349127182) (lf 119311039013001) (lf 119311039013001)) (node (lf 68726792429613) (lf 936849887495585812) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 14161207443) (lf 639011) (lf 14161207443) (lf 14161207443)) (node (lf 11363716799950764670996) (lf 9298122870339612098590) (lf 11363716799950764670996) (lf 11363716799950764670996)) (node (lf 16443416787) (lf 118758397141030) (lf 16443416787) (lf 16443416787)) (node (lf 8389566579) (lf 972886382974910512) (lf 8389566579) (lf 8389566579))) (node (node (lf 12684861589) (lf 918844280247222339) (lf 12684861589) (lf 12684861589)) (node (lf 516139) (lf 7896125296833490157620) (lf 516139) (lf 516139)) (node (lf 2056395) (lf 1130534362313244752) (lf 2056395) (lf 2056395)) (lf 16980549869)) (node (node (lf 100617059360903) (lf 105565196386356) (lf 100617059360903) (lf 100617059360903)) (node (lf 1441187619047702576) (lf 747682759421771784) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1876131) (lf 9003074032256896827400) (lf 1876131) (lf 1876131)) (lf 3309861)))) (node (node (node (node (lf 1204359) (lf 3424565) (lf 1204359) (lf 1204359)) (node (lf 15637880969) (lf 12885540928) (lf 15637880969) (lf 15637880969)) (node (lf 15369674953) (lf 698136016963354636) (lf 15369674953) (lf 15369674953)) (node (lf 15906676901) (lf 972886380558991372) (lf 15906676901) (lf 15906676901))) (node (node (lf 24740957888523) (lf 3285391) (lf 24740957888523) (lf 24740957888523)) (node (lf 131403384971431) (lf 9298077833243826683932) (lf 131403384971431) (lf 131403384971431)) (node (lf 15906513101) (lf 1130537656821645332) (lf 15906513101) (lf 15906513101)) (node (lf 69826438291535) (lf 1062968269382451222) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 810733704834072708) (lf 864776894858919964) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 1499191) (lf 7527136367765052981292) (lf 1499191) (lf 1499191)) (node (lf 122610110881991) (lf 1130531061630828592) (lf 122610110881991) (lf 122610110881991)) (node (lf 1135041811574325428) (lf 1044949475108126800) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 15101075615) (lf 112160655638556) (lf 15101075615) (lf 15101075615)) (node (lf 9224227824150015983770) (lf 8265105215404137693238) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 14832738461) (lf 1099008061853302892) (lf 14832738461) (lf 14832738461)) (lf 16980385985))) (node (node (node (lf 1122437) (lf 3547567) (lf 1122437) (lf 1122437)) (node (lf 15772016811) (lf 123158993305676) (lf 15772016811) (lf 15772016811)) (node (lf 98531217821735768159698950) (lf 118757658820620) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16577798375) (lf 7674593210272011567118) (lf 16577798375) (lf 16577798375))) (node (node (lf 918828891447050372) (lf 3416479) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 167130062790702) (lf 9371720695450234617886) (lf 167130062790702) (lf 167130062790702)) (node (lf 1712209) (lf 1130538756467507222) (lf 1712209) (lf 1712209)) (node (lf 1958121) (lf 8560226089090658467876) (lf 1958121) (lf 1958121))) (node (node (lf 118209782145171) (lf 900814494413422636) (lf 118209782145171) (lf 118209782145171)) (node (lf 105015777091735) (lf 9298122878036193493036) (lf 105015777091735) (lf 105015777091735)) (node (lf 9076798002144061472918) (lf 138004548485228) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 135805995245751) (lf 9076734941847163109446) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 1351717) (lf 117658348077086) (lf 1351717) (lf 1351717)) (node (lf 16980091061) (lf 1144024264971239496) (lf 16980091061) (lf 16980091061)) (node (lf 17114587351) (lf 972855593964519432) (lf 17114587351) (lf 17114587351)) (lf 3227913))) (node (node (node (lf 4764917767) (lf 3342675) (lf 4764917767) (lf 4764917767)) (node (lf 90673421238059478307651620) (lf 139653010145376) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 15638012103) (lf 747682759824424974) (lf 15638012103) (lf 15638012103)) (node (lf 7449976939) (lf 1044953870336065550) (lf 7449976939) (lf 7449976939))) (node (node (lf 95668115988618) (lf 11543273516) (lf 95668115988618) (lf 95668115988618)) (node (lf 12148170899) (lf 864777995108745246) (lf 12148170899) (lf 12148170899)) (node (lf 16309199059) (lf 1071946881670430756) (lf 16309199059) (lf 16309199059)) (node (lf 7986913395) (lf 8781541983078813581350) (lf 7986913395) (lf 7986913395))) (node (node (lf 1269787) (lf 1135006073083625524) (lf 1269787) (lf 1269787)) (node (lf 9076653869361651826838) (lf 9298077843139431333934) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1827037) (lf 1130537660177088582) (lf 1827037) (lf 1827037)) (node (lf 1024123) (lf 1108013066178445416) (lf 1024123) (lf 1024123))) (node (node (lf 56628540203047) (lf 98967723868206) (lf 56628540203047) (lf 56628540203047)) (node (lf 12953575607) (lf 9371954913417183887446) (lf 12953575607) (lf 12953575607)) (node (lf 1843417) (lf 972886380290555912) (lf 1843417) (lf 1843417)) (lf 3440925))) (node (node (node (lf 1188989884648439812) (lf 3490145) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 26941189349415) (lf 9297969746852769595420) (lf 26941189349415) (lf 26941189349415)) (node (lf 5302214667) (lf 1130534357884059662) (lf 5302214667) (lf 5302214667)) (node (lf 15906726093) (lf 1044953870738718740) (lf 15906726093) (lf 15906726093))) (node (node (lf 1946329107) (lf 14227767363) (lf 1946329107) (lf 1946329107)) (node (lf 134702322573477) (lf 7084333445201925619756) (lf 134702322573477) (lf 134702322573477)) (node (lf 14564368533) (lf 1062940781927301158) (lf 14564368533) (lf 14564368533)) (node (lf 8389566517) (lf 972891880533131312) (lf 8389566517) (lf 8389566517))) (node (node (lf 8117414155484147122316) (lf 1144026466477916236) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 94905178124558540946620442) (lf 9298167918430513791028) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 6510321749) (lf 127557845606504) (lf 6510321749) (lf 6510321749)) (lf 69826975227967)) (node (node (lf 11879637157) (lf 116560312827956) (lf 11879637157) (lf 11879637157)) (node (lf 175926223028272) (lf 101165472743432) (lf 175926223028272) (lf 175926223028272)) (node (lf 1990891) (lf 828743704692031500) (lf 1990891) (lf 1990891)) (lf 3260711)))) (node (node (node (node (lf 1335443) (lf 3506487) (lf 1335443) (lf 1335443)) (node (lf 1044936279761125512) (lf 138551351017536) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 14295867525) (lf 738675560435449868) (lf 14295867525) (lf 14295867525)) (node (lf 1892455) (lf 8707800028486463782924) (lf 1892455) (lf 1892455))) (node (node (lf 9887797112474035109892) (lf 3211639) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 131403384938639) (lf 1144000075715428380) (lf 131403384938639) (lf 131403384938639)) (node (lf 15906480269) (lf 1130494776001740822) (lf 15906480269) (lf 15906480269)) (node (lf 13503516619794991923246) (lf 828759099465662500) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 954862087519248516) (lf 1144000075715338268) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 34638307581975) (lf 9298023798844391161900) (lf 34638307581975) (lf 34638307581975)) (node (lf 119311441649815) (lf 1130534360165761072) (lf 119311441649815) (lf 119311441649815)) (node (lf 7986896951) (lf 127557845844072) (lf 7986896951) (lf 7986896951))) (node (node (lf 123158188507292) (lf 123155772080156) (lf 123158188507292) (lf 123158188507292)) (node (lf 8389140541) (lf 9371846814931498893376) (lf 8389140541) (lf 8389140541)) (node (lf 6510338127) (lf 1108015258960576620) (lf 6510338127) (lf 6510338127)) (lf 3187075))) (node (node (node (lf 11074183301) (lf 3342663) (lf 11074183301) (lf 11074183301)) (node (lf 26941055131685) (lf 14362001486) (lf 26941055131685) (lf 26941055131685)) (node (lf 126458200129735) (lf 1062934733606715404) (lf 126458200129735) (lf 126458200129735)) (node (lf 16040911047) (lf 8560081961807954444302) (lf 16040911047) (lf 16040911047))) (node (node (lf 25840603750411) (lf 3359103) (lf 25840603750411) (lf 25840603750411)) (node (lf 11879702701) (lf 9297942726354516951070) (lf 11879702701) (lf 11879702701)) (node (lf 1513254010252525640) (lf 1130500274499485732) (lf 1513254010252525640) (lf 1513254010252525640)) (node (lf 1958065) (lf 9076734923155465437220) (lf 1958065) (lf 1958065))) (node (node (lf 118209782145159) (lf 954858784151855150) (lf 118209782145159) (lf 118209782145159)) (node (lf 135802102669463) (lf 819750794927980590) (lf 135802102669463) (lf 135802102669463)) (node (lf 123709622509769) (lf 138005219573878) (lf 123709622509769) (lf 123709622509769)) (node (lf 135805189939383) (lf 1108004268877463622) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 12148121765) (lf 95669054717996) (lf 12148121765) (lf 12148121765)) (node (lf 9298023808193998979228) (lf 9372081006510169096264) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 1585320401457348688) (lf 972858892499451912) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3178765))) (node (node (node (lf 11208302727) (lf 3359063) (lf 11208302727) (lf 11208302727)) (node (lf 130303739125925) (lf 711654508266242076) (lf 130303739125925) (lf 130303739125925)) (node (lf 128107668906183) (lf 138001058480142) (lf 128107668906183) (lf 128107668906183)) (node (lf 15906726091) (lf 8781695092272004923406) (lf 15906726091) (lf 15906726091))) (node (node (lf 1543675923) (lf 12215148598) (lf 1543675923) (lf 1543675923)) (node (lf 16308920467) (lf 918821190637289502) (lf 16308920467) (lf 16308920467)) (node (lf 16309182611) (lf 1130538757407031332) (lf 16309182611) (lf 16309182611)) (node (lf 16577896691) (lf 1062968270456193062) (lf 16577896691) (lf 16577896691))) (node (node (lf 1302683) (lf 1008906383028650038) (lf 1302683) (lf 1302683)) (node (lf 12953526455) (lf 1144009971320078382) (lf 12953526455) (lf 12953526455)) (node (lf 1810587) (lf 118761215713360) (lf 1810587) (lf 1810587)) (node (lf 2056435) (lf 9076861061328427384936) (lf 2056435) (lf 2056435))) (node (node (lf 10847144912192639614982) (lf 112161863598126) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 12819292335) (lf 1130480481410842632) (lf 12819292335) (lf 12819292335)) (node (lf 827459) (lf 9076734907762302648328) (lf 827459) (lf 827459)) (lf 3359007))) (node (node (node (lf 1138699) (lf 3195235) (lf 1138699) (lf 1138699)) (node (lf 61026184060943) (lf 7527091322972686172188) (lf 61026184060943) (lf 61026184060943)) (node (lf 15772246155) (lf 738675560972320788) (lf 15772246155) (lf 15772246155)) (node (lf 16980484325) (lf 9076861015148939018260) (lf 16980484325) (lf 16980484325))) (node (node (lf 3557007381) (lf 15033172003) (lf 3557007381) (lf 3557007381)) (node (lf 101716973625493) (lf 7822203208151649861676) (lf 101716973625493) (lf 101716973625493)) (node (lf 16443416725) (lf 1130537658029604902) (lf 16443416725) (lf 16443416725)) (node (lf 139104664576213) (lf 9076734929752535203888) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 10551960982613777399830) (lf 1008922875703066708) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1548443) (lf 864791189248278582) (lf 1548443) (lf 1548443)) (node (lf 8389369941) (lf 130856380489838) (lf 8389369941) (lf 8389369941)) (lf 14093884496544365527102)) (node (node (lf 12416589991) (lf 139650057355316) (lf 12416589991) (lf 12416589991)) (node (lf 12953559225) (lf 936833943771676680) (lf 12953559225) (lf 12953559225)) (node (lf 7315726437) (lf 7305649320498383061004) (lf 7315726437) (lf 7315726437)) (lf 3391789))))) (node (node (node (node (node (lf 548871) (lf 3178801) (lf 548871) (lf 548871)) (node (lf 11879620745) (lf 116560447045686) (lf 11879620745) (lf 11879620745)) (node (lf 1581233) (lf 1130531058946473992) (lf 1581233) (lf 1581233)) (node (lf 7852564517) (lf 7305703363693911605260) (lf 7852564517) (lf 7852564517))) (node (node (lf 11476770955) (lf 3178857) (lf 11476770955) (lf 11476770955)) (node (lf 61026049777679) (lf 7527136358968959959068) (lf 61026049777679) (lf 61026049777679)) (node (lf 12249052440094493458444) (lf 891797948303196180) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 15906480301) (lf 972874286601994262) (lf 15906480301) (lf 15906480301))) (node (node (lf 99516339626131) (lf 17046986878) (lf 99516339626131) (lf 99516339626131)) (node (lf 134702322458773) (lf 9297969755648862617644) (lf 134702322458773) (lf 134702322458773)) (node (lf 12618104422856248672326) (lf 891809493645049904) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 139104664330421) (lf 9076861030542101807152) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 12819095695) (lf 1144052854756982908) (lf 12819095695) (lf 12819095695)) (node (lf 2056383) (lf 8265042165009354391606) (lf 2056383) (lf 2056383)) (node (lf 15101305045) (lf 1071984265065775208) (lf 15101305045) (lf 15101305045)) (lf 17114833121))) (node (node (node (lf 2483101701) (lf 3522875) (lf 2483101701) (lf 2483101701)) (node (lf 7181017131) (lf 117661166649416) (lf 7181017131) (lf 7181017131)) (node (lf 125358554316932) (lf 1130500272888872972) (lf 125358554316932) (lf 125358554316932)) (node (lf 7986864231) (lf 8707908114877520871436) (lf 7986864231) (lf 7986864231))) (node (node (lf 112711552835723) (lf 3449251) (lf 112711552835723) (lf 112711552835723)) (node (lf 8781505959783715651726) (lf 6641602572536254922782) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 61028331806735) (lf 936833944711200790) (lf 61028331806735) (lf 61028331806735)) (node (lf 17114718383) (lf 936849888569327652) (lf 17114718383) (lf 17114718383))) (node (node (lf 5838725143) (lf 918823944785068062) (lf 5838725143) (lf 5838725143)) (node (lf 11437512784544503578646) (lf 9371846803936382615596) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 135804653068487) (lf 108864000450630) (lf 135804653068487) (lf 135804653068487)) (node (lf 69826975260727) (lf 1099005864776204392) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 319523) (lf 98966650126366) (lf 319523) (lf 319523)) (node (lf 8389107757) (lf 9371864829330008408128) (lf 8389107757) (lf 8389107757)) (node (lf 6376054815) (lf 1130538762775740532) (lf 6376054815) (lf 6376054815)) (lf 3326211))) (node (node (node (lf 1543577607) (lf 3178833) (lf 1543577607) (lf 1543577607)) (node (lf 33538393350181) (lf 123159530176596) (lf 33538393350181) (lf 33538393350181)) (node (lf 1646665) (lf 1130537656284774412) (lf 1646665) (lf 1646665)) (node (lf 9076870068535266164902) (lf 1071957875914293262) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 9961448981879698046982) (lf 3506559) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 1450157) (lf 9297969747952281223198) (lf 1450157) (lf 1450157)) (node (lf 15101206733) (lf 1130517866685792292) (lf 15101206733) (lf 15101206733)) (node (lf 1941713) (lf 9076861023945032040484) (lf 1941713) (lf 1941713))) (node (node (lf 963870386419851398) (lf 918833290969448500) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 135802505322663) (lf 864786791201767470) (lf 135802505322663) (lf 135802505322663)) (node (lf 123159866671304) (lf 1044943975603830854) (lf 123159866671304) (lf 123159866671304)) (node (lf 1144050110474928310) (lf 1062968273274765392) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 15369281669) (lf 112161729380396) (lf 15369281669) (lf 15369281669)) (node (lf 8523358271) (lf 9371900864724097204300) (lf 8523358271) (lf 8523358271)) (node (lf 193520556802128) (lf 8707601867903835865096) (lf 193520556802128) (lf 193520556802128)) (lf 3244303))) (node (node (node (lf 11208417415) (lf 3359067) (lf 11208417415) (lf 11208417415)) (node (lf 6936768500368374268044) (lf 7527055294175667142684) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 15638143177) (lf 118757658837006) (lf 15638143177) (lf 15638143177)) (node (lf 9224444023324234301610) (lf 972874286467776532) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 12013707411) (lf 13422362691) (lf 12013707411) (lf 12013707411)) (node (lf 64324987297813) (lf 1134993975838097438) (lf 64324987297813) (lf 64324987297813)) (node (lf 1531287650685304852) (lf 1130512369261789222) (lf 1531287650685304852) (lf 1531287650685304852)) (node (lf 16309182643) (lf 936849889374634032) (lf 16309182643) (lf 16309182643))) (node (node (lf 10478164998020038606860) (lf 1135012667535679552) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 499739) (lf 7527136372163099492404) (lf 499739) (lf 499739)) (node (lf 1728715) (lf 1062963871671484496) (lf 1728715) (lf 1728715)) (lf 14020088513050675216444)) (node (node (lf 12282290311) (lf 138550143057966) (lf 12282290311) (lf 12282290311)) (node (lf 17114325151) (lf 1130485978969063432) (lf 17114325151) (lf 17114325151)) (node (lf 1892581) (lf 8707908112678497615880) (lf 1892581) (lf 1892581)) (lf 3178789)))) (node (node (node (node (lf 1204357) (lf 3277107) (lf 1204357) (lf 1204357)) (node (lf 15637717129) (lf 139650191573046) (lf 15637717129) (lf 15637717129)) (node (lf 14295867593) (lf 1130534357481406472) (lf 14295867593) (lf 14295867593)) (node (lf 15638241445) (lf 118759604977676) (lf 15638241445) (lf 15638241445))) (node (node (lf 13624500363) (lf 3195245) (lf 13624500363) (lf 13624500363)) (node (lf 97318524477583) (lf 9371846795140289593372) (lf 97318524477583) (lf 97318524477583)) (node (lf 13758980237) (lf 1062934734143586324) (lf 13758980237) (lf 13758980237)) (node (lf 9298226494919463764140) (lf 972886381230080022) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 117108525670533) (lf 810733699330375708) (lf 117108525670533) (lf 117108525670533)) (node (lf 9002839869819446395028) (lf 819749695416352812) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 12618104422856248573974) (lf 118759068229680) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 1135041812513849524) (lf 1098987173078532166) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 8191210140077751713934) (lf 100066027552796) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1400987) (lf 9371864823832450269238) (lf 1400987) (lf 1400987)) (node (lf 16980353237) (lf 1130538761970434152) (lf 16980353237) (lf 16980353237)) (lf 17114603713))) (node (node (node (lf 9463472261) (lf 3440961) (lf 9463472261) (lf 9463472261)) (node (lf 11611234443) (lf 13690847308) (lf 11611234443) (lf 11611234443)) (node (lf 47833655336967) (lf 1130512367516958732) (lf 47833655336967) (lf 47833655336967)) (node (lf 7986798631) (lf 972867688995258382) (lf 7986798631) (lf 7986798631))) (node (node (lf 112711552966797) (lf 3219847) (lf 112711552966797) (lf 112711552966797)) (node (lf 35737416622125) (lf 7822194193255813709854) (lf 35737416622125) (lf 35737416622125)) (node (lf 61028197523471) (lf 1062934734277804054) (lf 61028197523471) (lf 61028197523471)) (node (lf 16040960233) (lf 8707755005684329529380) (lf 16040960233) (lf 16040960233))) (node (node (lf 84023517546408279781031942) (lf 810742501865848876) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 101717107957911) (lf 1135001672419491884) (lf 101717107957911) (lf 101717107957911)) (node (lf 8191327264458147414166) (lf 16846094520) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 113039213249465437307715638) (lf 1108019661100728436) (lf 113039213249465437307715638) (lf 113039213249465437307715638))) (node (node (lf 1368227) (lf 112160789856286) (lf 1368227) (lf 1368227)) (node (lf 12953559197) (lf 9298113881832055013440) (lf 12953559197) (lf 12953559197)) (node (lf 15101321431) (lf 972854494452875272) (lf 15101321431) (lf 15101321431)) (lf 3547567))) (node (node (node (lf 2617368583) (lf 3342673) (lf 2617368583) (lf 2617368583)) (node (lf 59926672416781) (lf 138552827412566) (lf 59926672416781) (lf 59926672416781)) (node (lf 57729796874249) (lf 1130485979371716622) (lf 57729796874249) (lf 57729796874249)) (node (lf 1908967) (lf 972891878251429902) (lf 1908967) (lf 1908967))) (node (node (lf 783713206178758790) (lf 10940039198) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 3691421747) (lf 819741998834958366) (lf 3691421747) (lf 3691421747)) (node (lf 5839167571) (lf 1130531060825522212) (lf 5839167571) (lf 5839167571)) (node (lf 1908913) (lf 1098979475289178150) (lf 1908913) (lf 1908913))) (node (node (lf 18790662164) (lf 954862082686738484) (lf 18790662164) (lf 18790662164)) (node (lf 9076653869361651925158) (lf 9371846805035894243374) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 761883) (lf 1071965573368102982) (lf 761883) (lf 761883)) (node (lf 25233899624) (lf 9076861048134287851600) (lf 25233899624) (lf 25233899624))) (node (node (lf 8412526040113556504708) (lf 123156845821996) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 4228243487) (lf 1144030862041055310) (lf 4228243487) (lf 4228243487)) (node (lf 1843421) (lf 118759604944904) (lf 1843421) (lf 1843421)) (lf 3424537))) (node (node (node (lf 1122313) (lf 3375457) (lf 1122313) (lf 1122313)) (node (lf 8707709974640019669132) (lf 7084360458003596869660) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 8560262142083443769480) (lf 1062934733740933134) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 68726792233005) (lf 118759605043220) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 14161436819) (lf 1335374) (lf 14161436819) (lf 14161436819)) (node (lf 101716973740197) (lf 9372080983420424912926) (lf 101716973740197) (lf 101716973740197)) (node (lf 14295916693) (lf 138003206160422) (lf 14295916693) (lf 14295916693)) (node (lf 68727329415221) (lf 8560181059691454447664) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 12684861581) (lf 1144024264971190339) (lf 12684861581) (lf 12684861581)) (node (lf 516123) (lf 9298077846437966217268) (lf 516123) (lf 516123)) (node (lf 1663131) (lf 1130537660848177232) (lf 1663131) (lf 1663131)) (lf 16980549821)) (node (node (lf 127005875364007) (lf 109963242962996) (lf 127005875364007) (lf 127005875364007)) (node (lf 1441187619047702576) (lf 1130494775062216712) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1925351) (lf 9076861008551869251592) (lf 1925351) (lf 1925351)) (lf 3162407)))) (node (node (node (node (lf 1335431) (lf 3359031) (lf 1335431) (lf 1335431)) (node (lf 828759099600830600) (lf 116561118134336) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 14295834757) (lf 698139315498287116) (lf 14295834757) (lf 14295834757)) (node (lf 2007269) (lf 8707754992490189996044) (lf 2007269) (lf 2007269))) (node (node (lf 42333143932939) (lf 3309935) (lf 42333143932939) (lf 42333143932939)) (node (lf 131403384971407) (lf 9371864809538799108124) (lf 131403384971407) (lf 131403384971407)) (node (lf 14027432077) (lf 1130538756333289492) (lf 14027432077) (lf 14027432077)) (node (lf 69826438291503) (lf 8707908120375079010326) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 954848892909928580) (lf 954852741669879836) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 30239992635415) (lf 864785691690139692) (lf 30239992635415) (lf 30239992635415)) (node (lf 135804653084887) (lf 1062946279485440048) (lf 135804653084887) (lf 135804653084887)) (node (lf 2023543) (lf 1071971072872398928) (lf 2023543) (lf 2023543))) (node (node (lf 15101075613) (lf 10469621788) (lf 15101075613) (lf 15101075613)) (node (lf 4362575925) (lf 9371954895824997842998) (lf 4362575925) (lf 4362575925)) (node (lf 16980353181) (lf 1130537662727225452) (lf 16980353181) (lf 16980353181)) (lf 1843393))) (node (node (node (lf 10000375941) (lf 3162439) (lf 10000375941) (lf 10000375941)) (node (lf 15771984011) (lf 138552156323916) (lf 15771984011) (lf 15771984011)) (node (lf 127008023060679) (lf 138003205947404) (lf 127008023060679) (lf 127008023060679)) (node (lf 15638257863) (lf 8781397854696597929998) (lf 15638257863) (lf 15638257863))) (node (node (lf 918828892453707914) (lf 3441021) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 167130062790700) (lf 7379481342685233922078) (lf 167130062790700) (lf 167130062790700)) (node (lf 53331750412365) (lf 747687708499165220) (lf 53331750412365) (lf 53331750412365)) (node (lf 16040927441) (lf 8707800041680603316260) (lf 16040927441) (lf 16040927441))) (node (node (lf 100615985488007) (lf 94568939372588) (lf 100615985488007) (lf 100615985488007)) (node (lf 135802505339063) (lf 9372080991117006307372) (lf 135802505339063) (lf 135802505339063)) (node (lf 9076798001593970114710) (lf 130854233006190) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 140204310323415) (lf 1044953874094161990) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 10773132750418740527108) (lf 123155906297886) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 12684992669) (lf 8265105225299742343240) (lf 12684992669) (lf 12684992669)) (node (lf 14967038111) (lf 8707502788712033533960) (lf 14967038111) (lf 14967038111)) (lf 3293449))) (node (node (node (lf 4765048839) (lf 3391829) (lf 4765048839) (lf 4765048839)) (node (lf 90673421238059478307651596) (lf 139654889193596) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 13490512009) (lf 1130494775464869902) (lf 13490512009) (lf 13490512009)) (node (lf 7449960523) (lf 1062968268845580302) (lf 7449960523) (lf 7449960523))) (node (node (lf 95668115988614) (lf 11678277678) (lf 95668115988614) (lf 95668115988614)) (node (lf 16308936883) (lf 9371810767442782191646) (lf 16308936883) (lf 16308936883)) (node (lf 14295916691) (lf 1130534359360454692) (lf 14295916691) (lf 14295916691)) (node (lf 7852679219) (lf 9076689888258703278118) (lf 7852679219) (lf 7852679219))) (node (node (lf 237595) (lf 1144013272338382900) (lf 237595) (lf 237595)) (node (lf 9076653868811560468630) (lf 9371864819434403758126) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1810643) (lf 1107994370387132486) (lf 1810643) (lf 1810643)) (node (lf 1040507) (lf 1071986468182671468) (lf 1040507) (lf 1040507))) (node (node (lf 10846928735012479320070) (lf 100067235512366) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 12953575599) (lf 137997836312584) (lf 12953575599) (lf 12953575599)) (node (lf 1843409) (lf 9076689871766028861448) (lf 1843409) (lf 1843409)) (lf 3473693))) (node (node (node (lf 13490004103) (lf 3514795) (lf 13490004103) (lf 13490004103)) (node (lf 34637904994343) (lf 9371756723147742019612) (lf 34637904994343) (lf 34637904994343)) (node (lf 99740291179273090748661770) (lf 1098963530759962638) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 15906726061) (lf 1062968269248233492) (lf 15906726061) (lf 15906726061))) (node (node (lf 3556941843) (lf 14362001443) (lf 3556941843) (lf 3556941843)) (node (lf 103916265447589) (lf 7379481350381815316524) (lf 103916265447589) (lf 103916265447589)) (node (lf 134704738771093) (lf 1130533259983028262) (lf 134704738771093) (lf 134704738771093)) (node (lf 7852433461) (lf 8560226095687728234544) (lf 7852433461) (lf 7852433461))) (node (node (lf 1302559) (lf 116559171977294) (lf 1302559) (lf 1302559)) (node (lf 1564861) (lf 9372080995515052818484) (lf 1564861) (lf 1564861)) (node (lf 6510321741) (lf 138004280311912) (lf 6510321741) (lf 6510321741)) (lf 14093884496544902529118)) (node (node (lf 12416508069) (lf 117659824472116) (lf 12416508069) (lf 12416508069)) (node (lf 175926223011888) (lf 138001058430984) (lf 175926223011888) (lf 175926223011888)) (node (lf 1990819) (lf 972858892767887372) (lf 1990819) (lf 1990819)) (lf 3309863)))) (node (node (node (node (lf 729663413244969092) (lf 3359035) (lf 729663413244969092) (lf 729663413244969092)) (node (lf 1044936280432230536) (lf 139650862661696) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 125358554317000) (lf 1130493675819008012) (lf 125358554317000) (lf 125358554317000)) (node (lf 7449944167) (lf 9076734909961325903884) (lf 7449944167) (lf 7449944167))) (node (node (lf 9887797121270128132100) (lf 3252619) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 131404458745999) (lf 8265096193911231774748) (lf 131404458745999) (lf 131404458745999)) (node (lf 8707854109071898132620) (lf 792718756635082774) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 17114718443) (lf 7305703376888051138596) (lf 17114718443) (lf 17114718443))) (node (node (lf 1237015) (lf 774708756708950046) (lf 1237015) (lf 1237015)) (node (lf 65425170161703) (lf 9371810775139363586092) (lf 65425170161703) (lf 65425170161703)) (node (lf 135804250415255) (lf 1098975076504469552) (lf 135804250415255) (lf 135804250415255)) (node (lf 8523800679) (lf 130856380727406) (lf 8523800679) (lf 8523800679))) (node (node (lf 123158188507292) (lf 138548935098396) (lf 123158188507292) (lf 123158188507292)) (node (lf 4094074925) (lf 918839882334961728) (lf 4094074925) (lf 4094074925)) (node (lf 8523620447) (lf 1130538762238869612) (lf 8523620447) (lf 8523620447)) (lf 3195139))) (node (node (node (lf 1220741) (lf 3244363) (lf 1220741) (lf 1220741)) (node (lf 59926672416811) (lf 15033172046) (lf 59926672416811) (lf 59926672416811)) (node (lf 117661167575174) (lf 1130533258238197772) (lf 117661167575174) (lf 117661167575174)) (node (lf 16040911015) (lf 9002803819577788989454) (lf 16040911015) (lf 16040911015))) (node (node (lf 43432789794827) (lf 3383707) (lf 43432789794827) (lf 43432789794827)) (node (lf 12953460911) (lf 9371729702649489375262) (lf 12953460911) (lf 12953460911)) (node (lf 1513262256791076940) (lf 101166076878884) (lf 1513262256791076940) (lf 1513262256791076940)) (node (lf 16040730801) (lf 1044953871812460580) (lf 16040730801) (lf 16040730801))) (node (node (lf 819742003734659206) (lf 1135002774548742190) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 100617327796375) (lf 7896026214343152943150) (lf 100617327796375) (lf 100617327796375)) (node (lf 1008925627905638600) (lf 936857584546742342) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 1144050111280365782) (lf 8781695123058330501190) (lf 1144050111280365782) (lf 1144050111280365782))) (node (node (lf 11611185285) (lf 98967589650476) (lf 11611185285) (lf 11611185285)) (node (lf 1564735) (lf 954875276826361932) (lf 1564735) (lf 1564735)) (node (lf 1585320401457348688) (lf 972859992011096072) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3195149))) (node (node (node (lf 13355786375) (lf 3408215) (lf 13355786375) (lf 13355786375)) (node (lf 97318390243469) (lf 6420241642551826022428) (lf 97318390243469) (lf 97318390243469)) (node (lf 119310502125705) (lf 891797947900542990) (lf 119310502125705) (lf 119310502125705)) (node (lf 15906726059) (lf 9076861011850404134926) (lf 15906726059) (lf 15906726059))) (node (node (lf 3422724115) (lf 12214362166) (lf 3422724115) (lf 3422724115)) (node (lf 8929043885775664726162) (lf 7822338308443889827870) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1744981) (lf 792724804284579878) (lf 1744981) (lf 1744981)) (node (lf 16443662547) (lf 1108004266729979942) (lf 16443662547) (lf 16443662547))) (node (node (lf 1269907) (lf 1135007172595253302) (lf 1269907) (lf 1269907)) (node (lf 12953526453) (lf 9371900848231422787630) (lf 12953526453) (lf 12953526453)) (node (lf 1827027) (lf 118761215451216) (lf 1827027) (lf 1827027)) (node (lf 2056427) (lf 9076870070726705397868) (lf 2056427) (lf 2056427))) (node (node (lf 88859811120685952352403462) (lf 11677581358) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 12819292319) (lf 698136016694919176) (lf 12819292319) (lf 12819292319)) (node (lf 827427) (lf 1044953869933412360) (lf 827427) (lf 827427)) (lf 3408159))) (node (node (node (lf 1006739467) (lf 3228003) (lf 1006739467) (lf 1006739467)) (node (lf 25841409253391) (lf 819740899323330588) (lf 25841409253391) (lf 25841409253391)) (node (lf 128656552321162) (lf 1130494775867523092) (lf 128656552321162) (lf 128656552321162)) (node (lf 15906676941) (lf 9076897043945958047764) (lf 15906676941) (lf 15906676941))) (node (node (lf 5704491029) (lf 15033720928) (lf 5704491029) (lf 5704491029)) (node (lf 134702591025317) (lf 9297942734051098345516) (lf 134702591025317) (lf 134702591025317)) (node (lf 9003002018649834406036) (lf 1107976778201088038) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 139104664576181) (lf 1044953872617766960) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 10551960982613777399822) (lf 1135023665269669972) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 2056381) (lf 7896071254737473241142) (lf 2056381) (lf 2056381)) (node (lf 6241820701) (lf 138004682965102) (lf 6241820701) (lf 6241820701)) (lf 115457101795695841518534718)) (node (node (lf 12416508041) (lf 105565330604086) (lf 12416508041) (lf 12416508041)) (node (lf 1581245) (lf 1130517864806744072) (lf 1581245) (lf 1581245)) (node (lf 7852597349) (lf 7674584201973245181964) (lf 7852597349) (lf 7852597349)) (lf 3457325))))))
set_option maxRecDepth 524288 in
private def p33021 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x30487ec1811c5943ee1098ea0a1e718d431881a708121ecc3dc87b7115e20a443686b910fa20f43fb8eb921e6195436985e4a1f31fdc0ed827b21ef1ad475c50f584f2076a879c409034e18c40ee8433062a14043a250f1907643840ed50ef82d600dc05c50a587be4292876c00b0c2e13cc21250eb82d6002c00a90e989ea045a873c5d50a81439628f90e38baa1512870c86d0fed437e2fa86ac8a3314642898570a1bb410c44350db84f6076a29ac181028514ce299855f0a6943660358fd0a1af134c29850d58dba185c2fc50d38c2e13cc82950d1864242f2867c4010331433601380231bfd18b631685050865432e43687b686ab190402f844286a70d4c1c08354a17b069c85e50c9834e09e40ed90c7818e43163f987c7913e1f1a861c51d08854306007800b027d42fe0058140a17b189402981dca177019422043138386044c187c31306f20c3a583c51b0879051e1ce839707322c1a0a1c147002a050a85cc3c50b4240ba38ac0e502291c3e38a85eb0e1d1ffe44d87fea16f1bd437b8baea16b089414550b38c36073a858c34b067a0862857c4ef0ae142b604280b0a1571b7438650a98dba429e30b870ca14b0c441b050a3866e0cc41ca50a187be0f8c0f9509f8c36073c0838111003e0294213509d87ba0d32462c28b0eae231284dc829111906e60d2802b04a606e284cc0e50235425e088830ca12b02140675093810a02d2848c0e5010a007a847c75b0eb21e623a3c6dd0e211d0e3a185f10e8d42360d7908b8c8607ca815c3d720554226069822f010a09ba843c5870b12109a413c375106a209a40dc8a71035421631d87810e81420e04280b2a10305840ad80b2a0ff1354374507d810a034283dc1b1045e007a830c04b20c141e600b85f8a0ef18c4218c409086141d62048057086541ce1698394a0e306bc31f85f8a0df035c3d8506d84f2277a835d06b13f61bcc4fa506b8dea1bdc524506980ea1fa63f488af0f65202e44f880aa0cf192c0ed906581ae221a426c86d1099418e4568806908f410c4235061881210c482fc075106e22b43d8500f802a403a82ec74b1ae5416e227844917f5416611682a0a0af1294511505589c222dc42cc8a710b1414e2349051806a1092827c5f90eba1b8c2b8504d8812069c3f7883703ba1c94219504b86ea20ac45f881e91670f0c1f747a991661ea4824c8710b81229645b874d0f571eac4525047873a1d92822c5790ec5410e4568836a08306940dc47658eaa1d9281fc05b00f540f63ae86df0ae140ee116808b019d02e60728116816f02dc00680b8a05f40bc2e0503982b20f2c092817ca06f05641e780c502fd40161e19004a06b1c0c37e85f88eef1d5c3908776a0670e9c3378768a063170c817c3f3205b21d443b8830a05708b415d82a6a05315d42de50278b4e0564093817b204b142c811cfb50fc1046608c800f0239408601f84208f4300243d0879ea03f198423f501980d2406280ec5c30efa406e45e886e8f9f229c3e7500d8ba6147480650198a561904222501787ca1e0a80ac60d083d404e30081b889f3146c22144ed89da13e42b8501183020504807c01901a1403622c8544a0170b6c1ca500985a60d3a800c1812002033a803c03f023540161ce83f2a00714742225001803205027ffc5d503413f6e0ad8fda9ffb03940a247838eb61e0a7fdc1ad0082007a7fcc4d30ae13fde22a8fe2912722b44494ff58a4615c2639cc7518e615c27f9cfe911113fc630d804108453fbe0c08fed827e3fae00c80ce9fd322bc3f44fe7830203527f2c2e106c13f8e31b84409fc3147422c84429fbf039c1ca4fd583023f52048c16101213f7604680d09fb715c41bf81749fb318f432282a29f9306fc00f47dd9f921f727ebc691054d1d8e3aa87629fab034400c813e9fa71d6c0f9863f0c861e0a7e8c64508813f3e0d781f29f9b03ac09f4fcb81ca04fa7e4c8bf10dd3f1e0878109003d3f1611682a69f873edc2e14fc18c8a11127dfc1af0c8a07ca3e0c89f0f81211645f88449123227c4484fbd8dba1c2a7ddc6c70d921b0477b485d917e21727dcc7d310e11ff645a87fc9f6f3dd4438486390ee218a7dac7ab10c13ece431887710393ec61d68f9c9f5f05740b080d09f5b1bd41d18766902b205445388b69f5708b41514fa98bce1d021fbc3f711713e9e04986691f393e9631d87409f4722f44584f9787423e5a7d0c35707120aaa7cfc1b103660e527cec22d04d93e6e23d85709f331d641dc868d0ee121ee3aa887a9f2f1d542c286f50ecd3e567bf83f09f2720b43e9c8b50fa53e467bf83ee9f1f06f47c6c3b104cd2c961ce83991649204e45a88128917122c2b84f8b899e13927c4c0f30dd613fa7c3c2d31f0b08b41d883949f07055c2c281649f031d5437a83ef0eca3dfe7ba882c9efb288c06289ac9ef70b3c193487b8b0a1d9a419c6170849035e45687ee81ab035400980d68f5f1ebc419479d8f3a21ec2f248c58efa2314401c89b1005200645f88009ef3039400f4f7789a613fa7bac8b511653dce02c80d09ee320ac7b7c8bf0fb93db646387e390ee1f8a45ec8bf11793dae049826c9ed30ec413447d987e61eb645e88bf10550fde3d687d887eb0fdc1b183f49ecf055c2bd839b02c9171e0ac85a1078a05f22e2c5c70a9217127b2c3c107e93d8e333838f0ae1) (ReplayFast.packedGroup 6 0x14748714fc1a266370a583c641160d3ae64388857916a215a731cf9307d9047608e8eb28a3305ac27dc4070345100627d90ae823b036c6e18401023a146c75e851d1d021d2c75d814b1cc6175427b84530a8d100608e85d508a615120eec1a703b904766e18eab00963a9c06d8623081214642808433107621b43fb811d1d42100420181fd1d36069c0ed85d50342060471682870d7a3ae2200ce811b863aac0258ea701b6188c20485190a0210cc41d886d11161fdc08e8ea11f823a6c0d381dd062a052c731840106c20c0475d908b8bfe192a7e0c11d03fa3a8228cc5191d7a036c3a58ebb0baa13cc2a045199d563a9c28c833d0e861e0475391171b86012c06d8623023a3a8475c81fd1d3643f46ffc1a7225a0a1c87845198a323a02453c7810e7d0d2e03381af0696422a435c1a721b52186283855310c2229c4354cc78c4a43d241bc0650889047608e8eb28f871d2c75e47b98dba185c88545199b86052c73184f521cd05ce32e8570823b0ab406d864904360474740806702e607ce322900282e70ab406d864904420474740821b00ce06bc6e18cc7198a3aac2048623089a012c7e081f30a0214ec2198837115a1ec484d8e6301ca00fc05c801f00ea43340b980890a3107ce02580db089a0ce403381af198e33140a281430032003c07280eb02ee398c84d87b90f62060c0c08829115a38b441e87c3225a3ae431f81f304e60a54063839500fe0ff46ff836102de3e140584fc18096036c226862308120ce47e08501086620dc45687b12136180c731509b8096036c226905f804a01d27e0ca2714021c9475ad0e51d79047615680db0c92086c08e806b0c8a1fbe22984408f6f01ac7e0411d9b86052c7318047055a036c32482211d561024311844d0f6e13d487385010a7a10cc41b88ad0f6200fc27a8075219a05ac08e835f03451ede06d8eab089a188c20490e30a0210cc41d886d11161edc01084f5084a17ec32547b781b63aac3118409089a140482f84328c0713d43db445d8f72426c32540db9d6a117431b80db088e1fbc80e8dc28a4f149c30150c380d2430a3f7ceb31d6a11743f7806922694496034852b088543262c88570a03b017c2204fed888e11023f7c45d01b6111c7f18eb48f3f167c80e445d9d6a11748938dc28b93058c275c3eb0331117675580db1d6611740058eb50c1a111c21284eb0846163440f8e630086331c6628ea70f3e08047508e9b0c62052c74080611c5a09e487a87ef115a201c15985c9091e12348928dfe911f22bc447445d9d563a9c759879f08b93ade45687c28f3f084c75a445d9d6a08547508dc3226e3ad406d84470c1a080474d86310f3e012c75b800f007637fc22e8e2d04f243d403f911f0fe243241f588af02ee06843df8141033214e40b190150902027222ec00d1d363a840c090c1062a43e43f788ad100e117406c4eb78c62012c6638cc5084610942c684eb0b92123c2468dff1d6e093c7f68e2d04f243d489dd06305653fb60c08fed0fde22b4403808d2273036413982b28b9314642e485709fdb18c40d390f903b60c541398feca26f3ad489ac81f2267398c0a58e80a23f069c88f513189e6150a44cc7f91052226240fc60d103d43fe11982a0a1f744ac73150f3806a01ea40fc4f521e51ede2ea85468e5322fc40f837488bb09cc36091250565036e75a80db0e523a9c0328e2d00be370c0348e8100d63a6c0218eb321f6117431b90ff0f6e21b43fb90f50c5e2c1c75e47299d6a3a9c10a8728a25f13d482947299d6a036c75587291d3618c46e18ea7225e43ec0308e2d008643d43f788ad0f6201d43cf8eb2a1eb069c87a512f9b863a04759879f0e523aac74d804300ea18c420487b90f6e20a4436883d0fee10cc09490f8a25b18a42578430a25700c403d512989ee151a06dc0db1b863ad4893c2151d4d44961278eb6a24703243e38838a243159c2b0852ca23f076c15a9063a0c61fba88ec37b0541446e017807aa20300ec880511986be066288bc51f067a050a178c2f905e20e5288ac16b0165444e2808742a22305ac0cc50c38c6e1174861510f83020342870c409064218b487c90e1107544360c0907ca2031274211449b89361b1624785708c0714842b845df84e6034a2e4c5c90a8913e631a845d09f117760b5803701650d1e0f0874281b73ad406d91010bb90d061a08347072917767558eb3009617742ef85d90f3e01d43db886d0fee1ca43628e9a8bbb3fdc7558eb70c063aec2ee85d91d66012c3cf846709e601d43dc8829107a10cc280854290fb22bc43e85e4a21713f41808710a20f02140694259806e05ac043825901611b160ed86af0d8a441c75c5109862a051206dceb50d823ad406d9101a2023aca883c27b1d41441611a8394a207069c317832103b9440631b845d0881036e75b8eb51d56036c75950f3807e43ca87cc1a70c62077287bc7811d71036e06d8e9b0e53080475340db80961e7c03a80db0e511e7e010802521f11ca675e8631034e10243d987b90f6e22bc414886d10fa20f43fb843303ba1ca42f2865521ed036e02580db1d021e7c87fc0750296008487cce6309ea1834879c46708491e7e31881a70f6e43cc43690f91d41036e31881a70096102428f8ea7067a050c0a280db01ca398c012807520c21ecc3db88af10da1e7c3fb800903b6)) (q (ReplayFast.packedGroup 6 0x111c224827b1e863d7c28e8eb48bbf3d6423685df201a3d0a6e1cdc308614576027915ca2c300ac12490408bbf015c02d88191e0e01ec0068021006600bc7638e29049241042ef87e6a2bf3d642ff90d31ec1457603f87c8a2b7179c220515987623e72260c4a50981455e02b863110d54556771915384023caa8a8c4971e9d453e7a7860d0a2d4536019807aa29700ac12486010c4a216c8a4cfe9228f2224325514582421e6a8a1ca27024e26b28a0c38304d944fe00c811aa27b0a44883481984223caa171c7b30f623fa406b81bb2082076c0ee839f05c608941e487bb10320c9a884c0d7209a3aac00c9108a26f18c402b81a70812035c821904d1d5610cc03e812d0f3522d6318805704f6128c45a504d8c62015c2efc0d70bbe076a425c6870da120e63118449086220e4821884b110e413289ac29d206f18fc7e74e83a06e3a0a899c01f0262033a897c3df06a144b61708118a24f17044128870a2470144759827d224544961698308a22f08d42fc44bd897a10c2885c27d0d393a0627e8426908f16ec0d044bb9d02211c25d45198b76146287dc3e1072943e62dd819aa1ef1eb43be50e18c7a1112718c04f1c61436e2c38570a16717f432550a58cb6435225ec8470979428608580f0a13f04a4219507f89ea1092826c4bd0c96120482640098012032225fc4bf019141de01a884f8c1a108a3e4c279117d12fe25f87c9109d10d641d81270869419601a805f00f541362fd8422a06f141476147c785aa03c2004c7c7001140ce06e802900fe1e82809c4fd1065400602f843e9fff23bc25c88fe9fdf16e40c74fe188f602427eaccc1198615c27d0c3dd1f413f4e1c483569f7f064c4c94fad90560fc27ccc089091e407a7b1c6230861331e0278cc69e3b18940ed4ebd8c7a110a260c6230862211c26048a78dba229a45ac8b51d013ac630984229c571ba42fc4dff9bfe38ac2538eb09c633aec3188279116937fe25284a31c6122fe06490c503b522d641e90fd03b522be18a8142915b1914221489f835a427a3fcc0370ff1226e3129064912b18a46ff488580c23fba441c061200122060308fd490ff06bc7e948778ebe3d8a43ac045198d21b602490f490d3015c870462d881218b2433c74b1e39216e0d2901290ab1d5481947778b4a1dda0b2c15702c905e60ac817882ff05640bf476b8eaa1daa0dbc1a5036d06ee0d281ba82cf055c0b3416982ae05a20bec15902f905ee0ac817a83bf069c0ef41d7834e075a219c4090865076e0d381da83b3069c0ec47798eae1de23bfc7570efd1dee3ab877a906b1d547d647678eaa1d9a21ac40908691da63aa87688efb1d5c3be47e5906a1f923edc8350fb5214e43b8874905321dc42d42d190520b423d3c8290f4d1f2641487c8902321b440847a590da1e9241dc86d1075020e44d8082904b22d441247bb916a1eea421c8b51085154e45f8552902f22fc40b4821912a20823d1c8950f4511de44f84769097227c4254823915e208a3dfc8af0f7d1e6e456879a8bcb22142f2485191061792420c8810bc920fe43f85e48aa7219c2a9482590d2154a268c85509a1208e42884d09043214c2684477907e11da408c84108ed0dd64118374901f20941ba47bb90420dd2168c81105a11e8e40782d081071eec04140098f4600223cdc79b00111e963d280088f4f1e9c0044ebb8c62015c25284309d6b18f421e4eb380a244b2755c05721f13a9e0d790a09d4306b48594e9b8eba41fa0dcc60503713a0602b90769c5b16ac81b4cc580d23f82078c15f01e11ba63ae86e8847306c411c417582b605d20e7c1ad039d199e3af866685bf06cc16f418f82ba063a3b8c7590ee121ee1d4887a911b190489247f580d63efa3e1c5931f31145e24b842284e30e241c1834e81b709c4755851700ae3a6c0288e2d0f86036c02d87f51faa04ec0f080d48feb1f0c1388eab0a2e01447168fc101b51f2e269852c84e31f0c06d8eb308be426a06dc0db1d4d09ae135837b04e1036e3e181ff01b504be22b844081b73a0474d8ea71d661f0c029851700be036c22f83551d7a0c8485e87f5112a1f2c44690fb01ba04bc0bb84051ffd22363e1845f00be140421f47f982d6045400c80b08c0718f4220435588be146c1aa45178f86036c28b8603088e3acc8698ebb0e963ad2301ceb31d4e180c75082110f85180e88b80db1d56188c3018ebd225e3a6c82688ad110e192a301d1171d4e145c06d8eab0c461f0c0ff851f067a3a6c3a1906521ed145e06d87c3198a180c7538eb30ff2111c01a90d31d761d2c75e85d5080a151428b807b034201640c7838106ee42923fcce811d66445c75387f9224e3a6a301c88d088e180c759488d9d0244bc74d87f921b63aca3fcceab01b6188c204888d10521fe487c8129086620ec436888b221544be8938ea686930d240c1813ea203184c8804f8787ba3e1a893c1ff0f85445e3e180db0bfe434c75d510b81b6188c32550fd90521fe2878c7810e85439e018903ea1cb11ec24f50dd865a0e5286dc7c30bf644ba857c05900f5419e00680d2914f18ec453488d81b6188c446864aa0cb069c13d9066a02341943254fc180b640426e1d0dd0c951f0e6e180db023a3acc2268eab088e3f0427a803f084a179c30b8ebb087a146c3e14fc19b86036c08e8eb3089a3aac2238fc12137) (ReplayFast.packedGroup 6 0x69c31281dd050a03047a180030c7a3a6403490028183009402280750f62410c3d9840920c210cc25680c10f42037407080df064e3ecc28551698bbe37bc001844f089a3d3c7a1863d198a45a28b5c5df1bde00943f78ee31cbe0114001916b1e8618c41098f0721ea1fdc8658075232b112c35b8f4e8fd31fa40dd5189872a45ce37082dea0ff114c83f47ef8bbe37bc72f804522e61fbc7a18f5f23111fbe001863f00d61fba8c9c529088946463009160a31f186c0208426a313454c763501f8112407a8b9c0030d6a3d728b3c82d07e1443640582b29ebf188c22680270a2b180424944638cc608e212cc5f50bd21c42001cf5f08c63d740018e2904b2145476391151e0e44348a7cee3229307f479551158c02187c8a49160a21b177c6f780490bbe37bc7af84631eba000c71482590a2a3b1c30084bca18b008c6e1c04500e9145628a8e990bbe37bc7af91531dc6012412c80031c5245b472f8dc30f62035c2318f5d1e3a09cc7f34dc38a2a3a642ef8def1b8601240228ee31cbe3cac19c88809b8709642ef8def0006463a28ac2590bbe37bc0018e290046011c03a8f2b0a2a3b1c2ef8def1ebe011c3d880d7040a07dc783886b1dc5206602084248a7f008c03a44bd804612f228ac4631eba18042ef8def008e09640018e2900463d7c25ec61f0927117403a42598926096474c449388c63d742ef8def089e3d3c22684bd1e85096622384631eba177c6f7844f1e9e11347a18f591b3e366c0a58e7d09ea174c810853f0912124c28a85110ae1000e2318f5d0bbe37bc0018447089e11347a78f431eb200ec24b8dc30842179c27a8cc51031000e2318f5d04b23b1c3008f5f0c3e431422e8002a18b177c6f78043008e011474c910d1cbd000e001900d8bbe01d46f744bda01a3d6212cc0030bbe37bc12c8e5f008a01d412c8e5f097a3d0c7af84631eba187c3d890cb218a224c4458f070c96176c2fd910b1b86129c7a7425984b239f425e8f4300ca41f43fcc5df1bde052c8b942598bbe37bc01c84bd1e8606b412c8e5f00ca021400f80e51d32011c00180750f62035c2318f5d01a609cc78e917a84b300e400187f904b23c1a3fcc5df1bde01147af84631eba187c13e80750f6a432c405888b0566192c11d85ff1d420c1c7b042599b3e366c12f816b04b21fe418182f322ce0e5474c83f903060662862c5df1bde01142318f5d1ebe1ec406b81f51dc61f261438f1c800712f47a184631eba3d7c2ef8def000200840018027004a3b1c73e9115229e397c3e481f51dc60a1c06490c51e391f267af84631eba187c78387c922f73b8c8a9c1f71e55453e30d8dc3010a01948a7825f0da1453e44f80b0a22b12f47a185df1bde009c763861b1b863d3c7af84a71cbe021403280d304e644542ef8def004a39f40138ec7097a3d0c30d8dc31e9e3d7c2538e5f010a01947fd80e701a641f41f184631eba008430f8d9f1b36192c2ff8f6109fa0c1c38781cf0772096c1ca51158002118c7ae888701ae3c7477186450fdf1fbc7ac4dc388a2145a3dec2fd022912f601d85df1bde012c7af84631eba187c25e8e5f112a12bc771906108c6177c6f780270f7a3b1c0fa86d08f7b177c6f780271d8e186c28b84611eb112f604285df1bde012c7af84631eba187c3de80251cfa445424084971e9e128c25e47bd9b863d3c3de8f589b87177c6f78f5f08c63d7430f917a8f7b11842e98497099513c630f84a31b85118e3de85df1bde46247a18463088e453c2258f591e9e207c73e85df1bde052c74c81810ba6151c0cd81a109e20ebc0ba44639ebe46247a186290bbe37bc02591751e0e18348a98ee304f622d40ed8f4f0fee118c8658517231f01d40118e28a31b00fc80945178076145a8c5c04922a946263de80651fed461e306915e90d718ac435518182d642b23ded1751e0e3d7c2ef8def1cbe3cac3de80d72302080477147bd9e56460c2ef8def22ea3c1c0228f5f0f621ef403a91871c5201fc8c48e7d22d63d0c31484af04021f247715189a30e38a422391830c1a00fc10684231d8e1204124809ea30f453c7a1916b1cfa461640f8f58a307177c6f78027041a3b1a8c0c62b10d945fe0348fe2a2db18ac011916ca2fb18a4011917b894641828bcc4790ccd45de1698350a29f00ec8a7517584263caa8b9c1811d3145c60c0806120f945be315804922db0a1c03a906f03b5206640c8e98a2d7177c6f7814b1d32430c7ac516982963a628b3c5df1bde052c79582fd1cf9457e22a8422a29f177c6f784470896453a89bc125140920660a58e7c8bbf3d642ef88191e86017c22f911a90333cac40c8623226d20667958819226f08547ae48198bbe00bc7ac8f2b10323c1c8af91370026017402c8ee31cbe331c3f880d71fd2221c8b18f4f08da082c7638497084202d427a823b1cfa00b442d51378bbe00bc03d84691eb1177e7958f5910323c1c71485df1d32082c10a81ff1d8e3d74771824900561894029885b0fce035c87a8e5f00b2459c223845f226e3d0a8b3cf2b03fe3b8c40c8f070bbe3a6402982151eba18941058ec71c5200ac124885b0fce035c87a8e5f00b2076c1399165a0ce01ea8b1c4490c95177e7148f2b1eb22064783820b042a07fc7638f5d1dc61804124862522c21f9c3f58fe901ae202c4448cc71cbe177c7a7864b0566))) (q (q (ReplayFast.packedGroup 6 0xb040f082a4a36b197423f51b3a03e15c212bc399055e095a8d8c0650a6d0aa630c81ce854b0aa41c182a490ab15dc7e1885484af089412b51af83c20d4a8d6c271054546ae3d6877aa35315e441a51a789b603c28cdd19b116d46961e985ad0ef93d3e0798f4e8ff31b943fc4fd78e42229443d48058e9a1f343bd476b81763f5a145c28b0fc620120b4c76b07ee05a28d1c1e105450ba616782e8a343186430a8770863b167c18e476b8cde16043b5519f8b02215211ec373047a0ba28cec36b05d5466e42c84e4a33307b484e48518f4a21428cbc6810cee17e28cac3c71fdb16947f6518d878e1dea8c5c8bb101d46161d186fb0ecd460e13a850aa2f706f416a8308a2eb06f4184516b85a60c328b4c561093d455630984249f233e443b3515383ce0d328a8c5ad08e909de2be874d04ee1d9a8a7c3ef1efe1da28a4c567093d44f62398484902b0e8c40a8766a25b206c3f0501d8c2e108a809c8bd0ef9400e26b80f091571ebc4554ffd9eea1d9a7f6c7210ef53f961d485850cd21da27b0c1bd06153d66269852e9e9f1bac1864b858e462e12259c47309653d0e079830e9e57018c00f4f0787a61dec771cf6d02fd3b1e320843c9d331a643be4e7d81fa0592714c1290a1d205640a82ea9bdf23046cfcf7510693676188838904d136662be86f30ecd218e2d48474901f1bcc43d48038e9a1f363d588c28bbf0f5c15345438856143a256c72d0ef51286094832688eb0f3418ec7230ef50c5e172872885c7074415142778f5622da13ac863118d0946320901c848f11fc2b8418d8fa61f32096c4f70e1d030608f871706a102760f082a0810701a421f400380060274128900309763d0c041863122a9020e17191491d8e44b4001809d200612ec7a184ad04a202ec2ef8def1b3236740608e9910063c1c7ae8f2b04023b8c03a81a508121ecc3d88fe901ae410c8208eab086210cc123823d063a0c5c096880f0f4211d404140c184a20304001809d200612ec7a182770f62035c80982751cfa018417191491d8e44b425682510bbe37bc6cf8d9b1eba38a404280d9031a00dc3068f9922790b8e13a8e7d1d8e400c303918d1ec109de8a4912d1ff909d67f28003013a400c25d8f4304a23cac1008ee30c62084c78391491d8e06948968409095a02ec2ef8def1b32367435b8f4f00ea418488f87b30f621ed4250827504ee035c4058eab056e092412382e301ba0c5c3d08083101d0b8e7ac8003013a400c25d8f4304a23cac1008ee30c624524256912d0bbe37bc03a87b1208610cc2808ec71b32367417186071fda150a7f2c003013a400c25d8f4304a23cac1008ee30c62084c78391491d8e44b425685df1bde0fac03a87b30f623fa406b8eab03b60c541578fe5036d4526001809d200612ec7a182510bbe46546f74ec79d8e09427bcc0611ef144f62008424a25b09448c18f2aa02712b404e800304e60a74771900d8c62076a801c65304a13ff6256900c9ebb41a48b04e5f84e60c542808e5e9d8f3b1c1068f2a895b09442ef918b1bdd09462ef8def04a23b1c256804922f512b62568f430006027425d84531eb11fe607382de895b177c6f787f90042009473e80231c520944763861b1e560bf425684f51eb11fe62ef8def1eba1134311900d0f62035c82187f908653fb62798f609fd7018c89a4e5f830201847f581488ff314041288ec71cbe3fb474c9153013a3b8c755831502863ff43fc4fed82523cac75581f71dc5397e04e806300c23b8c74c81291d55094604e85df036a0944031880304351fee30080270f661ec47f480d710b606ec78e839f044a1fea401c6bd00051fe63fc8e7c84a3177c6f78f5d10063d0c22686230096027472f8e291f663fb477182510fce035c8218eab0866140409491091d313fb62ef8def009611347d991491e0d3ece01390692321397e2ef81b5013a397c0014803836a027400185df00ca200c7148e5f810a44f410d829d01a5200e7ae80030c7a02740328fed0bbe37bc01381b510060ab48c8822104361fb489a90cb067201d40238e989007000c31e809d00ca3fb42ef8def004e3c1c40187ed21963cac0fe8ee31033012403a480380060274783863d00ca3fb48a782519eba177c6f7802710b6090412886010376000c04e80bb0d2236646ce862520221fee31280491e3a077416783c90516200c40747ef8c02192a25dc0650c050a160c0814884ff186c2308516818345d4783409d81821fbc77185df1bde397c0228d991b3a02747148f59103e13d47ae84bb1d8e009c13f8075088e113c8a8902084ff18040138625008a1ecc3d88fe901ae216c0dd88751e3a0774167839f04fe0a1428cc7290ff6095a25dc7ef1dc6030401f8f5909ea02747148e5f0c36463c83f84250902125c7a184471e9e38c42528f070a3212ea256c1cf084e02bc08c409d9eb212b47ae80c1007e20648098f610bfe1fbc77186250bbe37bc72f807f0046011400184f5084a108430d84811d8e02743d987f100ea21b42278f070d7e3d3a04ec5df1bde008c3df8fe9013a06ec0b1912c90331fbc77185df1bde397c22390c50f62410c7ac846108a63d3c75d8f42895b4614060cf2b1cfa03047ac40e19fca06ea060c5df1bde052c06040df8c362062060ce5f22d63d742ef8def004a01143f78ee322d201d43d880d71e3a) (ReplayFast.packedGroup 6 0x114c6208c810a363af26d1c075008e368a7afcd9502be05840d6801f007a305c0a58da38282306a6cac15f02c23fec6ca4cff8e8e026c3598c9119fd365660e8c2d1a07012c7af4cff82be058461a8d7d222a33267fd8cc89137015c44d4cdb80fe12bc8914cbb97b61d1c04d815f02c23fec5f491150d623032640cc4919b63ecc88a8049008a368c67f80d918f131f60258432923f196c8384747833e344c48f809b0e8e00d45f8844f0d8e342a0a0c15f02ba14740a04747923e00d40cf8d13123e31f46ca80211a1e2fc4681874700e931f6300804119751d1e3d98fe9221e348c63e8021008200fc65d8c8103760b8417387471a3d31f67f48021008232ec63e81baa21f432c44586210c95340e0af815d009601240238d0719be327c28e81490672340a6cac6130135247e48f8d0e998b184c2308cb7892a108a63ec4f509e632041738d1e923f067c0b0815f003e06b40d7815b02ba0864369c5d5080a067235bc5ef0d1d119e361809a833f1b0404dc91f0136345c6128d0f008232ec129803f190200d45f8802103721fac3f687c12196119c689819f1a16120c227809f000a01d20cfcd13197606e43f690cb17e21adc0cf8d070096113403a419f998a067a35bcbf102be05740a591c9027e327a233c0411976345c61281b90fce035c01f8c81006a2fc4008815d08ce31f435b8d070c72337c755814b062a430464f446788ce309468b8cbb04a632041be838f04da15bc2ae838b093e342c80a848309e6347c18882e716091ade3068cbb1a2e06e43f38605034a320463e8d070d6e102468b856f0aca15742b588771a3617e432a86290da531f6861819f8296327a04dc91f0136067a57ccc911af11e761068d32833f30f40108041006a00fc8f18cd11812323c0cf879d1af2052c6578af91b06216c3f380d702be057486081411a660c5428e83391a963aac67a4af98042052c657815b02ba430c6a5804b00ea112c6b390c11a66174c57c479d987a1ecc7f49041232217ec3038d831b2a35e42b7855d09e6107c366849e833f00d4604804119a200840cf87b31fd246446c1845d88ce35e20cfc44700ea012c6bc84531a95026e48f80350136117460040bd80fe027a04dc37d071e09b448f845d18fa093c2b7855d006a026c24f879d17f9026e48f80bd08ba00d463e824f0042067c0d2803f037211843018bf9081232dc7d78bdf00fe026a65bc16100a201545ef910f17c9026e04d8be29923056c0ae85d3033531f601a8bda88bb47bc22e891f0042056c0ae91e3183a181463e87eb101613ac15b4c7da3c6410460e445d817a247c0108c7d192232dc22e91b91f5e31aa8dcc04b0bfa1134311849288bb012c204824f004201fc22e8041007e333464581a50372026e3f387eb0f361f0407a809a88bb17f4226862308ba431265bccb7049e351c8dc87f110120acc139803f190e24dc62f8cc719ca052c31f8fcf194a0ce469351b98ade057c2b2855d0ad605847f481b91ff63f5265bc63d08a21102648cc7d049e247c1be838f04da15bc2ae849f1922120c6b1804101b606948c887e70fd6202c1598273126e318c022802102b6271c4c488d50906025c01f879b01ea3222648c24f06fa0e3c136856f0aba127c4e34c7d8d6a02f206cc16102ba0a7406c479d8906271a369c6d30f39067e020803517d102f61c78385017a3ebc15340bd923e0df41c7826d23de478c05e91f5033e2fa463e91f3196d31f68f791f5033e2fa448f802119223f3c63e8201197d32662d091b898fb2fa411083391932052c01f8c7c9923187432286391982333402585fd089a124a0cfd1e506fa0e3c136891f23de02f432a91e30c0a06e43f588910ce2120c4058c91056e05840ae819f01b2318a0cfc3eb02b605742eb819ea3cb47d41be838f04da247c8f780bd23c6008460e8bdb0c0a41043f380d723ca30848fbc04910d5479660e8605004241047f4888923ee479461c51f78c3e192c2268c2d186a00fc0f98c170296306a8fac035123d324613e82b2817b478c66a8c41004215bc2ae81b90fd61f0401a803f181a32448fa849f1ad6120c05e51f582be056c0ae814b1a6e35f465885d3027e2be61ae819c817b15bc2b2855d0ad605840ae8af91556027c05e80d918e547ce13d862b0092418e159906303b5478e8f991e3187947ce124824f19a147b68f6827d04f233e28f6c56f0aca15742b58c5523d709ec639493782c2057406c491f86fa0e3c136815f02c205748f68d17184a47bc65d8253003e06bc2f9891f19be47ac0dc8d070fce18c402b80d703b609cc06c8937018a31628f7c15f02c23fea8f6d1ed02be05848f7824b049e3fec60e51f1878a0fc28f7c37d071e09b40af816111a6007a8f6c15f02c230f400f81ad19a209241be838f04da234a8f5c44123d3115c22a821aa3cf07dc69951e5840230a28f1c24b18394786093817aa3bf02640b351dd8cea19fc2fc51db8af247667ca8768a3af0f0419183f123ab206c41751d38ebe19842b851d1836206bc15051cf8af639f28e6c1330272007a8e5c5330a6e134c2a351c983d2086a183c3070551471e11982a68cfb19f433985f8a38b1bfc38285f8a387167c18e901b0b8147062cd859f176546fe2f885e70e210c761e6831ca37b02ac0ba51bb8ace158429851b982fe1f763ee85c0a36f)) (q (ReplayFast.packedGroup 6 0x1ec482180d7012e07cc637815f02c218940ee8ffb00ca01846a5909f195d025e22a8c09004607cc5ec815519a2025c6c1844f0c02033c67a8049097a01d47d987fa819f07cc6378093013705840ae806301360a3c067409788ba0e3c049837d04de025a22ec60d08aa302425a856f0aba024c24f8565071615ac223844b0a2a108c80a8d4b1af221dc00580110c6e13e42798e2a812f12d42b7855d0126127c0ad845d012d11560f98ca918dd07ce25a856f0aba024c24f845518121ae42528d4b00be00d40f984570bda108a35cc455181212d42b7855d0126127c1c7837d02b62f8c1378ff108d235e222ac4b50ade1574049849f071e0df40ad84550d72011c136806b19fe352a35ccd3303fa115667a804500fe024c2f18d9108aa145625a856f0aba127c225844f1a96360c306915f00161ae404d445580fe011467a8455195e008c86287b1025609e468b80231a66084c6c182050a2a334222accf5008a22fc86287b120863aec6a5845501ae077418a879a88ab18943178d831b36115444648bf8896113c6a58d83218635e23cdc7b12086057c0ae8ebb1a9601a409f45e3850e18ac25388be8257069c75b80d703b6075c06385e302561e6a28ac44f0c4a145267fc4a517c532de2d6817e995301647d74c0d8b0a0ea43b44bfd9a16128c6834bf99c5a2fd67b883f097e3344c2268d0697db31ac2248c5e97d3129c2528d4e97cb16143b44be3932e272404c8a2e97bf15bc2b2855d0ad6318c63984a318bd2f6e0938ca88983112426046c382b605740cc42b78b5a45447b69038834b112c8be40dd834a0adc02380dd17be018c361804318122f6c0328bf917da18c45f481b90fce035c65b46c3834a2f6c5f886c304920adc5f446c3834a011c06e8bdf00c62fb45f880430ba61abc60645d384f644ec43541a5808e03745ef8bdb0ba609cc0d245d397be018c5f88c05043e2f7c0318bed008601945fc863103b61fcc40585d318121fc47f4919117d21854005815b02ba1b0c11d9119039d1b0e5ef806317da010c0328bf90c62418a0d2c15d01a903765f8804701ba2fe40358bed04f20e1405d838f05422f6c1be81a504da302412789bc834b06945f8804701ba2fe40358bed04f20e1405d838f05421abc3618c0d17fa129c4ef41a5808e03745fc8bf100d62fb413c804302b6057460286250349174e12782b2834b13ac88f40dd808e05742e9806717ca079c67f85d3180210245ed807f008e002c1c7837d071603740fb861b198a118421290ed04da13d418681ce81bb011c0338be517b62fc4021800b17d203745f1815f02b643a206ec02b034a03743cd87e723222fd46024cff97fa129489b89b08ba7300405d8bf1071e0e145f682a104f2056c0ae819b0ba62ff4664c4a513bd1ef60af815b004a23543de8c16996f0574530c1db04e603523dfc1bf00f51ed67be89da88cb184c01a8465196d067e2028198808f011c0cf81af03e51d1e8c8910d0fd5176622b84ba88cf15bc2b2855d0ad630b41248fd488b331ac13c8cf083e7057c0b08035003d067e7d780470e8e026c1c2838f0542057c0b08035003e235c35891ec8283129462840979442264c04c89c4808f1d1c02380970282067c0f9409f8f7e027a0f9cc39180a358c6a3804b0896008c0af816102ba3fec666824900ea3d743da85d910164184252913918d505060238141033e30140b0815f035e007c01f8c8b029632ac0f98d7485cf01d4837886a82833fdc6644097812e011c233815f02c20b9c7fd814085cf11646ba4097808e119c04b8d4681b3057c0ad803d0f79025e0238467180a33fc0d787471872026c1c7815f06fa05843098ffb092a007c133803f012e35d423080d8812f322c6668249034a012c204802306fa056c1c58d8b0622181c1739161160a298407a87e7012e1e6a67fc4671993057c0b08cbf9ff6086a65dcc2119f2339466d8c54983b056c0ae819a97eb08045fa48d5804e008c60e4307807a0c1a15bc20d17e9011e04d82b70d66026c15b865b008e111c3a3838f02be0df41c5856b02c2184c7fd826711aa2f6c5f48bfd049200ac8c884490fd62fe460087c10c7a12ec75e8bdf0a3602f446984810bf2107c34786fd0dd123561be838f02c2057c0238ffb04ce0adc223874702ba113c2268d5d1862433406d8d3f034a09248c884bb1d7a1f9c631851d11aa268c03f8045228a329a15bc15f02c23fec65d80470e8e056c0ae8cbf17b62fa412491910fd6300440582b707d617540ce4cbf82be0584227844d1aba30c46b580db1a7e09248c887eb10160acc13d8ce9035e07cc00f8ca7007e32960a58c88990f15bc2b2855d0ad63f546a78d43049246443098cc5092a00fc20f87eb190e13cc4058d530566052c3a5827304f632946ab834b19c932ee363809a9903035c43a41419fa2086a06cc4f3083d011e3a38cbb19fe320401180d923de011c3118d0320c2036c2528faf18a1011e324856f0aca15742b58fd51f6644540248045008e353c6728c5f194a44d419c822081b332ec3a38c8102be05840a08cc91f66445402480451afa33b406c8c6682831d1c65d8c8102b605740a091ef0baa06742028cbe926f17d43474141849246447d987eb008a011c40582b304e6050449b8c4c990330d46ca8f5f183a18040138da32196222c325861f0c42) (q (ReplayFast.packedGroup 6 0x364023411d80ee037468780dd023a011c1c2805d071e016415084310282017c2b2856b00b614bc04b815d08b210d48a18c9b04f2313221ac46509f211246a1443180be15942b5805b0a5e05744f18bdb1349050608e804700be15942b580dd00b614bc04b86af0862083c0a04431870a01741c780590542017c6838cdf086210d20a0c04700be01641c2805d071e0a848f6845d13b6278c4ef842b08cd0476369814081bb037408e805f08be1e7206ec11d08a6026c06e411d8aba026c08e40dd812e440406e455d8c561e7464886d30c5218ac04b837d0716017402c879b0aba339462f8cc704f21fcc40582b30c26434c82991010476119c27a81cf04160c322aec62b0c5232443cd805d00b215942b780970aba15ac3d98c6318aa112445a86b118e51ece315862919221e6c1c2805d071e0164150805b008605743da8409012e11246748ca70c26414c88081a7198e13d461887f1206632223cdc0591a0e342c62c844920ad18a664886291a8e026c6028d130c560e3c1c28d630f3a017402c879b17da0a8422c8cc88f3b446c023479b80ba01646788e3118d51b4e005802f008d1ae602b88948c57026c315811d823a0372315c62b00ee011a315c62b012d13e627c8d0a8c5700bc06c46298d82025a22ec38f06fa26f41078266886b341c02b8d1b02ba016402d8c5908ba327c25782870fee10d455d46078d0e02ca04dc0970d82026a28ac06320f910c6314863119f10b9e08080ff1319097e0d68039003d07ae312864a8283036404b409b8136047604b803b01b31274840409b812e011c00580d90136018c28a8141023a30846728cf922fa33a46628cec823b011c04d80630a2a025c06c814103d6018412f8023004a3094616811d1882305c44d85ff18521ee4622425f8c4a011c021800b012e01d43d880d71e3a097c13d8d0720c22ff46628d0e84bf35f412f8d3683d7011c0218d13187233c46c3802305cd0506023800b0f3a050435c8d46828311340f5411d9872306c6108c49089a21a2064c0d72086427c755409b81b2011c0218097023a026c6a38d0718be30b403f81eb218a1ec475b8141019209f428a8d4e8283341c02380430a2a05020f5c44f03d634fa0a0cc2d18be025c6a78be91a7e07ac8b68141197507ae2238494828307dc693409b812e047406c80470086002c0a0844d0c4607ac218802300ea41843d890cb2086222c3038c67013633145ef409b8086019c626862d18f2188c04b86150d22196c04d90710f36458a303c04700ce025c25284af0136329c3598cb08137188c02184330a02025c316809b0c0e1acc6be409b9ad635c404d8d2a8c0f002c66280968863188c2268097182a181c3d890430862129461a8cc51861181e3698c2883d711340238043012e07ac0118c25182a308444a8e3118821acc61841eb80de011c0368623089a010c0ae80750f62035c82184330a0207ac3038c5483d711343118047008601d43d890430866140406b806f00da05740f58cdf0c0f22bc75541eb8c46113483084a5012e331c65d86b319d1050604b8d1318d630e4023800b0d72336c3588d86823b03640238043012e23543ce80750f663fa408e8d471a0e119c42d8cc0823b011c02188d5012e03643ce80750f62410c0f5862320c20474681862a823b01bc04b86b31a06050408e41eb808e01bc10d81eb00ce010c46a809701b21e7403a87b12086005c6898ccd187231ac6558f5d19b618b43038d871b1a42946c5479d808e002c5f8879d089a1ae635c844b1ac51e762238d47185a113c69f86b3190d1ae62268cc51ae918ae6288eb319a90366023806f00d6036410d445d8c5621ac0ed828718b1036604b80d90257114424a40d980de011c035821f070a01941c782a100d2002c35c812b088e025c06c844f194e45546ae84f51949036665580d90296322a095c06500d201ac021812b187232ac6358cf108b21172095c00b008601ac03480650256057428a91ed134a276c4ef843913c61e740938c4c8f3b1b4c25387b1190233e2095cc63194e30c467486d3004601fc13c812a8f3717fc36e8c768da701d486287bc8d73011c032806b00d2005c04b8cdf18b2344c6128c9f1a161894011844f22de431468d87b12196196c31e80d71116434469190d52116347a24ac4951fe11456358809689f333a413c8c62897b1cec1ab445d8046431403f812b82561ec204bc09715f2359a147c38f06fa056c0b080b3016e00e4134415582be05840d7806b003d026e19d90f0812f026c04b8c3d071e0df4147815488ab00bc059428f82b605748678d3284bf056c0ae86d283e741a4820415584d2056c0b080cf807602c204dc15f02c23fec0678d4b23ce33d404b8c3d071e0e1404d8c6f094a055468b82a120d9055601c815b02c2097c058409b80b230248f38cf5019e352c31880430136025c61e815d02aa1ec406b8a6082ab010c03a8025191e43ac6bc40cf80ca017c604804318de026c8f38cf5012e30f401c879d1b0634cc1028d1704f221d43f987f71016432c15980750476009475082fd191d026e0678c09089e22fc6c18d79195e207c04d40cfa3de017c6a58449041e360a04dc14b191d025e04981f318de025c067809b19e9025e04b84b50ade1574049849f088e3fc2067c097019e1e746c140cf88aa3024011804900ea) (ReplayFast.packedGroup 6 0x451606891d0a287016483e513b83ca0a92882c75f220940de45e90370eae0f2c0ac8f6f117a32dc18d80bb0e52088c1535139826e04c400f4f2797da3c9a18dc3cd0b5a22fc18d817c995f1d746574ff98b1a3fe2231c08b08c544de64f807a9a8716541d98d42a26b1b747d4870a9a8f0f9c09d8d4689431c94250427584ea141a6c5c4db0ae104361d9810d1b1544be1cc83f2a25b1c1c6894c4d83a23132891c7e1223f1f3c0a751198dd603cc7c540c18b5a0f4c7b788bd0181445e18486190619445638b8646a21f01a40a2510d8e520b4616885e49e570f7c7954c6785a6319a624c1111a260c3c16b8c48a1eb0e9c6cc50f18432088402e8fcea1d708e41ca50e98b261a0c3b850cf918e1f8c3cd50cd87d6068a428c3c707e507560ea81d310a1430e01d90aca16716dc0c750a59efe21ea75ec2d31d79427e07f8feaa12f16dc09d818ea10319043a0507f8c861d0283bc11f029d4036319900ca0df3e4c1f8479d8b4e1e720c6c22d057209a20a9c18d02a5415e2bf9056a0db04dc098907aa0d3193436850638f9e054a830c57f0736415e07f8164a0a703fc7c55041876207247834f7d876207247be4d7d8e2e047c6be50378d2246927c1c3a91f0535e61e985ad1af246925cac72117293d3e1e98f4ea0670b4c1a64c9f80b6327a812c16b18b138a61d48e289acf0ea42c28d668c0f181c133501780b604fa808c64f0bf1403631a878298a316446284ff7872a15b40484fef8c6a1d027f5c3a91f061f6c8c54fd18fc6231c45f4fb387a23fb2179c2f307293ebe1d881c9021a0c227c0c05b02893df601782669e9f08b41508fab01761a447a78cb69ec307bc1514f5f8442086402e908c9ebb017481b4f4f9eda4692795c13722a53c761f18f84987b1a0461e4f078152099a75ec13b06a13ace09283269d4302bc6c64c8f8b22323a74cc4570a5d3a062d690389cfb160424187689c570f041f84e299f0621ec6d1c0f30e7121fe2dc83e710fd36761ce87669b371cec3c14d958b521dea6c8c1e505451dfe38b86910efd36360de82c704d51aae35590169aa71a1c135425784ae0e643fe8d529b17070c1844d0787ca1aac1518643192121fe43f8d071921361e2d48e989b0732044644d7d917e35e67b6817c818322fc060817c9ae306cc6764d6b878e3e523b5d1a50ed632da6b3c76907ee13e26b1c55522d1355e3af8231072933a60578ce89aa720b41f94d4f9eea1da26a5c15f05aa3e123ffc58507521ffc0b24cf5819a33d26a3c73b06a109de37982769a8704348de4d3f80c6034a3ffc3f710f51f5e12b87ff0fad34de2ac8174909713144254d3384de1b241334d2b82e202bc8d94d278e160c32691c107021a007a68fc5ab2071346e1e28bf50f35345e3758d138766425a0bfcf7102fd343e1d8838905e6099a685c111034521fe1a5887f00c6119a683cfeb10fe019c0c74cff8252053a66ac38906f60e3c66a4cf987120dec1854cf58196007a678c461093d33b616a801e851738b41e7828a99d316540ba47398dd60c42399c7390e6533960f180cd0549337e266850a99b71c94714423988f211ec11c42ab84660aaa66acf9f222e0e52668c039215933364168f750ab933061e08f950ab932ee8968328996306f410d4caf85ae0e52448c8910fd532ae1ca8f9f046217e2654cbf52071329e01d8426994b00640a24c9f80b2119a64dc08b04710bbe1778394992316e41f38782991f04440ba4c8b8d5617e2399c7330bf132261189178990f0f047ca4c818f5e0fc263cc6a718ef194c639c2c10da131be1db80af04d931ae354917898cf0f7c1ca4c63858e06f4315830898bf08c43334c59876206f41638d9c98ab22ec3d783f498a30ec408880af02e931363488288989307142fc4c4585a644ba620c1bd044130f61d882bd039630e61168268986f1a8435285f88f3f1d5c3cf411d889204722f1c04f0bc530d631290b298630e748ed4c2d8aea139211ec39f047913c622484f09853188c8b1489f807e227a3dec2bd0f7930962d391e0984316b47834c1b874239f260bc3b11ec11f2602487c8982b013c87a4821881a2082411c40d1045134620684d085a306ac16847a383561e8a23bc40b08ed2046205881097b70e945ed48bf8b5a22fa256c3cd095913e61d484f89813015c8064c058afa46125fec63d232518b601f907e80ab01543164bf1873a3e025f6cf230e963c8222ec61508b910d630b843497d311ac83b48ad80d622b25f1c0411d412f7e1e98f6f117a16b445f817d0e2e047c2984bdb8b06477a5ecc57b15f30e842e08fb9239d29860f38059043523560878174917f0f4c3bd48af875216143e98f7502ca3d3c43d489b8afa03fc1d48164912b078484e44ad8b4a12b243bc5a5078e1c848d583f490eb167c2e047fb8f7a17e43ae82d71f091ef60f286a51f55171e09285c68f73166c2bd85c08f6730dc61a85708f3b40940be479b8b4e049c0be46d38b82406c3bd409d87ba0272357c54b0a920f1c39091830ef518ae1c48379037a09a2314c2a3054e0214795455d873a366227cc58502cd119e1f38fee88bb00e413281ce8657123424c857086530cac1b5832888b3012478e4435807e3a02218c15f02c2097a0a0c51b0e85047602b84f081bb002c22040d9a022076a04dc09b01ba300404b86d3023a))))) (q (q (q (ReplayFast.packedGroup 6 0x17028cdcc050df6466a1aec3d10da5040e1ae81028983014426052b187364ac2635c23518d5361e1e88d86a39f0e848e7520585ba48125fec06917f90df61c7809b0cd20df4136510980c24422314ce9d0c5144ce0309132a5c30ecc6918d7106214b7e19a91ba96730f3459c52d587364b52900c15f240130c61e08c30a027167c80985c096870f1c1e183c116854b761d38766a5b70e940b352d986ee0d4296bcd6b233d4ac61d292b09a9f0e746a74b0b97b62c2a96ad06f02cd4b4e45e831ca54b183495252d18fa6226a967c59f0b4226ea1fbc3f7233d4b361e2879a9ed722bc27c83891ed54b2e8cf89c2a593004c00580b0a58f19142fc52c589fe1c24961c03b0845329e24e8ca6a58308dc33345598ace156427f52bf876a1dc2809d01310dd4af62cf918ca577167c1e39030a57340b41fa40b58032003c05a40e981d2045a950c1ad25414ade2cb8770a56b0f1c3cf52b38af215ec4cf52b187522c72647c3b3191d1f7626b87dc8293135c0a452af8af615dc4ca4e9b85ae3a6a956ca2d23862802633c15d18cd4aae342858ea553045c18752a7915e21c2952c03b08494a8e1cd8166a54306c41344851873a2142922c3b31a4635c4922529f8aee15d45184e1d8496092470e5247a48e268a94ed1c314054a6e3278fce8c1f182c307830aa53315d48e1525da4ba284a94bc60d08494a561af8798a52715e42ba8baea5231eb48c6528f9f6e1d9a414c82910614a364e989e9055e287a945c57b0aee15d454852898e462a02943c57723854a161da91c50ee11b4e2cf86d2926f17ac49b5283876635c4186830b035a348a940c15b0f32423c2cb8570a4ff0d2c2965271835a49c2850c8d7055e234a3eec2d521411ade2f386b682f716843ee817aa4fb1c24185527b8af215ec2bb8a949d371c0474d52798af215dc51b52778c261a3a93ac6130da132ae1d88caa954315e42bd8575154149ce2ae8b52a4e306bc10b526f9e623d142268dd8994f184c653526d87020ddc188526b80620c42934c5a10fba05f20bfc3c502fd0bde399878285df0bdc17750fb8eb60b4c87d5267830203c2932c6170e15493692689aaa4c70e241bd8310a4c316ec0d1525f80c2018c819525d93ba0abc4e3525b8af215dc570525987320e7449c52578af215dc5d24b33899e2cca92ac3b302b633b67cf8ced0729494e2f885e70e153e461ce8f90a4a315741ce8f94a49f3dd48cf524d93460abc4d2524b9c16094c7515249804646e2923d19f13712f162bc85770aea2f12922c175003e155c07846dd861a1b74693d1171a4d490e7438dcd0296399a920c8530b8948fe1cc839d13a148f62cd8506994b004c652523b878e1f647f65169a2d220d28aac15d22aa063a907c4cd0a6d2f961d487d31eea13e45f28093241d48e62698bdea46707a410f4eb387963aca5e9c6190e192dd69198bd316e948ce37a9232a46f18540e7515586860e52783c1bf1e0d0d0e1a19154a35b00348d6515581d633a637282de8f9b1f343a74179876e33a20a6c14d22aa05e246ac591076e02a446a4a9f81fa2a7a91ac5b721ad47261ee91c8a4671bcc5b95231872e0baa917c3eb034148b601e8266a4570e743b4522989b215c2827c641209d489e38b874ca44b00cc81f4f8b82023e2a8f3c5e723cd488e74087231d671f8440d8eb2a44308941cf87baa43f1a1c6374eb3859e3aca89fc5f121bd433e1e990cf1fd935f6006913e85cb0f740f083d30b5a22546be834e84ab1ff43dd82e504a948762a78768a4370b3c1e08e2b23aa0c928a2c01b002e451290cc3b90729485e0e0826aa42b070410c50118ca24042909c08d08fd484600c801501a51b162c686c497a71bdc5e9520f8cd209aa370c6e10e19483637384db05bd45b61e9916ca4170b6c1a75209857207841ee8f4ea40f0ae40f083dd1f5545461e39150a40b137437451d7859e475a901c361043148063ae82dd072947fe00c800f016547f600c80b2a3f706fc10d476b9ede22f43b551f98df615f40808814a3eb0e5c8f04a9f82022a7a8f7d06f183547b60d681af0431479e2f486aca3cb06fc056826aa3c7474441551e1878e0fc28efc82b23b722f47f642a984320aa410f51b38dba1d026cdc3e11b3546be31b85f8a35b002c069509787be425a8d5c1e11f41447e1ee81e1057e0d7488f87e3118e22fc8d287170d2246b288fc35d057e0f4c2d68cb702fa02ec08f809d071222523ead11f0fa9118e14b846282070afc08142a980660aa2138d1b32355040e0f08271235e060404e40f981f2040c3d351d19ede32da8e4cf6f117a03041c4876aa3671f6c45d8f96a357161460d4fa7905a38aa5eac3a90b0a1f4c7ba8bd48ed70f4c3b54bd589f23e9c3b44b97807200dc1844b9597aa2e545cb4bd58e461c945ea519987320952645c6a91915462e3918802a30b002c08b517d861a00f4185516f8b5a0f4c0be458f876a1c1c2c78770996f0f4c65b516d87e23dc474051698a96142a8b1c43708dd1d9611980a51fc1090e12187649e871bac7a14f6587823d9439185a9235545861e385a907e21eb423a4f7385460a941198f72a2bf1a4405d82a4a2ab1f3c3f04137826e466287bc5a921ed454e0e6830ea2a3360c3be4e9d836206bc1514e059dd63a741298e049dc746941e985ad1dc5145615385150545) (ReplayFast.packedGroup 6 0x4c24312804903ba03243ae87590c760d54317853f050a1ae461a874b0e92206422e8bd3188d20663ae875917a6365a3a4c61b0ebe1d6417f81bd1b2e311c24e868e8d7302f406486250092077466393090c760d543178285110e410c3929074850b012429f831518f6312c03a8025192e0bf422e8003186a221c82190750a0204a41428cb48c5f18943ae87590f62432c821888b20ea192c39285ff03b6369a1aad3090c7618f43ae87591ab21d2c6aa81db85fe2f4a0ebcbd31b4102f6064820d040a081c68a8c0719e602f40ed86b92612187431e863b1a92363c4348cad06aa1fdc43681d718d90d56024835483af01240eb8d8f0c5e077418a888083af1d7c3ae875b0c763e94356831504e6075a35cc1db017a03241068207180e081467980491a2a362443587f706ab432c29f8c3b04fe35da0edc0bd019208341038c0719e601241028d1503b6362443587f70ba6432c11d8075004a3234104c2fd17c5076e0648205041a359405e8cf304120d540ed4631880a423a0edd309041a35243188207180e01240d6863b1b1e21a465680410d7220640ed87b08d730184011802518764244646420999e634543af8391070e1d6c1508c6d0d5a38c431e8d48817b111c064820d040e301c67982051a2a0e441bf861b2612037c7f8861d09021d2435c8d49089635dc6b284f50a2e125461d82091b0a09b412780bd17c631b41ad88808d73037c064820d19e6081c60382050ab615a435c8be305fe0bf484d84fe8e9303241068cad088e037c1068207180e35dc27a814b19191afe13f8cc504d914d682190750a0214d235cd3090c7a362411d80490ba63452142c06101ca0a12128c75f0eba46ba104c023004a30620edc0d720863aac0ed8e5f086503260648207070e0e345fb8ce326121ae469482090c6e0d3c69e821f261218f469c86371a62187402482510d7d1b2e3ac874b1a5e34ec27992528d7f4c2431b8d310e921afa35cd3090d72193c69846b9a61218741038bf719c601240648649089a087c35c8d2d0d7e221c44580d72086432c0ed8ebb04e6317403091070a7e30aa35fcc350d9234d235cc44d0d7230d43658d348d7311340248887208610cc28086bf1a721ae48848c5c910701242494251910e035c0ed87c904e631a2104c75d0eb614ac320873e819309446718ca3110634f41038bf7041234c445a862500921d7c2b683930ac6156c0d6861b209e34a454080c9110d2a061038bf7041234c445a875d0eb22cfc69d8a81037a2f4a59fc62521152a065f1837f0eb20e341838d2f09e61b7245ac44d1a5219049844883840e2fdc6518251041234c4441874b1a760c1c0a58c8491070b1c1284749888e037c69784f3260d18ce279870a88cb35146bf83558c7a4c22128c38d070e0d3410385630ad2087c10793090c6618dc29b8d3d07220e1c151838d069a34146718ca31a5234e41908505167d083e3ae875b1fdd081e0fc820704161d24223820f110622d41288355071a0e1c1a685630eb615a4297874286ab111c019837f071a0d5430d80df21a613d418681cf1a52111c1c8837f089211946968669244922d64418749088e082c0fc88b51a5e158c2b4853700660dfc1c6861b01be108c86984f5061a073c0bc8d3d06fe0e341868387069a338c6518d29190a0c842828b6301fa2a0259fc27b167d4c3603f85e2a617131c84752258a2e09b245ac74900be111c8a648838e92111c91247498e92083e107820b1a611d2645a80d70416081c3af875b1a0a1d2444186251946014c86881db10d634e469e827326151d263a4861d26111d26103820b116a341406b87491106331c0ed81dd04e60c541058c69910a3172441c1f90416338a3a4c1f9040e082c45a8d0501ae1d743ad930d261e19041aa852b0e920c546778cc703b209cc4418c68a61f4c340fc8207041622d468280d70ebe1d6c9888057261e4c4c98a827b2616354298ac1d9062a2212989c3910eba0e1c3ad82730546076431d83150e92147c6a2531183f24c341038391070e4c44151863b26114c4667380511fce315a987ccc700ae3182986d30d071a0e1c0fc820b069e2202986c1f9040e082c45a8d0501ae338c6638c5c916b082c1038d05110e082c0fc820f116a34c2985c63b0d594c263af875d035a186c2fc48b58ebe15b41c985630ab606b445a861b209e4c2245ac8b50ebe1d740d6861b0bf218ec984cd2f1a7a434c983c74b1a7522d66948d390c46192c2fe8ce3116a119669a84651a594c1602b80d8a5eb013c13c80d89c03092c700510b8c2e3dda60ac65504a619c206cc62501b11f5607f87d520ad1fce1e3857925e90bde1ee82f6817b305405e87c10fe5226644c910aa0eb18c483a53038ef62304980c7d31f054bfe7d1918ca5fb16bc7ac5185802a461297dc125079649a297bc58b02e93dde2c385391eed05ce3af8172a3c7478c1fa52f5873a21d4974cc8110f14ace4528d9c89c31bcc2c084cf0b3640a4438885709c14abe95992af0d0615ec97a899125ee2684974857513324acc2c7898d25f30e5c97652f3a5e60fc297bc78525654bd63c992b2a5e7490441852f187d64982977c63708794bb62e292eba05a4782974c57b0aea266495789970972103c4c95291a522478233cc67922f11a2634487030ee14b9e1e98feca5cb0e5c1f852e38b36)) (q (ReplayFast.packedGroup 6 0x364c2528c5304363e563af875b0c7f18fc14e86ac9df301545f5824b181535a67788ef89a5334a46b44ef9855a015486c821a987f015461f8ef919a530fe1258249187d3e4e02a839106fe099c8808cc69edb11846654f039de211846bb4ef184023bc277cc24f183d3bc635a8461042a1b0477c8d7f00aa332c6778c031de235ea77cc2131a213bc612591f29b27015466b824b1b253aee0ba84ff0076185c24784229d5709b413480851f9105a61d4809902d1247e1c4837b06111d1e12487468c2b185448f44318862011a74fc00f217d39f61b283f09cbf361c7b68e2c9c6f0e6c7154e318e424632703c2d30181369e2dd87989b4b15ec43a8da1a05a365a6cfcfb910e9365e1cd91e09ae70f546b94d8f87ae0aec7d54b3f967e0c726c0d241117135ce1ac91769adf1bcc96e4d558af24b726a2c407080a088269ed01b205134ee1d290569a73094c1248ef886670a4c1994d358b3e15e41d38d2d8f521da2694c05501b6092c6864cc78722331a22ec45d1ada12bc63243939aa20e4c6a04d059f46467a680c37f072233f602a826699ef0f1c96a4ce3823605d23cfc3cd0f3d331e02a8268998b0e941278166996b01541c8837f057609a2659c2bb10d932b61cb8e2a994715e497d4ca18b7648ba0a9d05701fe054a64ec12724d1325e2e0839d25d1324e1cb81010dee46741f84c8d878a4ba2642c4b70b8532066cf887098ff3f0c41a4c7da59a049c89148158dea0e7441a881511760dac640428b844a03141454c398d0a30e263dcf7f23e1311e1e38c4698eb0eec0ba4c69873a346a60cc3ab183131761da830c98971bcc7c84c47872e30ae8ef91e098473e4c0b24c1985a60d641864c11873a38aa5fbc2d306b20f541a64bd3896e215235cc6b917b52d8e1e386d2967f406c2de4a81950212bc2518e3495033b642528e36916b0aec7d848998b5e14b22ffc5ff1dd922162d7852e91073bc474f82531c0d21b61eb90589033092471147c99d72138a3d8c5b50ae11d2616983b122e90fde1fb8bda8e7f06a40d587ba8e4f0af48ac46cb87560b4c1ac88ae8d7f4b4443846b98fa621c42e246b38dd61d42318c3a90fa63dd473e84f88c5f1bac07987fe8bff3c0c2828e8686670ccc86e45db8cb6197c153453f8c3e4bd466384a70bb6226203ac045089e01d20f9c04b004e07ca29ac0351065145e80e84fe892b1804614446587523e5460644618baa18c222ec4a5094631d222cc74b00050e4e2538c6086ab30443a58c13017a300a19ecd6f0e9635cc05e8d6084ff311c3a58c4a80a301442528f6284131d743ad864306761d02103c72710f9081682d8bff089a35020edcda50e9636820ebc75f0eba4b1a095c63f0ebe1d6c25286ad053a2f8202ac05503f604ac0fb8d3082570154984864303ee1b2c69e40c98eba1d6c321873e817b1d743ad81d680ab04ac06480bd00aa339c2b181ad0c36156c3af856d0726413c680827f0e9633f202ac20702562fbc06480bd19de186c02a8ceb08c2145c24a8c23249233da02ac27f19fa17fc226804b261201042788c2919f6221c445863b2086432c680805500ea32740128c7f05fa13d484c41418eba1d6c840412b83b6221c06b8207019208140958bf3017a09fc608874b1826300c0a08315067a42f45f341418eba1d6c0a08fa517f6455c60741db840e0324102812b017a18943af856d0726158c2ad87590eb606b430d827f182217fc3a5864b1826300c827905b17fe174494a846483af190428d873e8257032405e81d70fee432c06b88870256113413f883b20ea1404024853f186a02f406482050ada158c2ad85690412076c6bd845d0f6508269848429017a0324106875b06b61d243a185ff0e96191c61480030d6635ca0edc46503b630a42ff8c4708ba365a0edcd6908ba30ca095c1d701ae221c05e8625019208143ae875908b204ac0ed861b035a0d542ff8d8082571d743ac81db041204ac6a242098412111c2288c351a99082630d839106fe156c2b480df0a2e13fc136820888b3075c06b88870fee432c05e8625019208140d6827f0c3611641aa846508c20d7c35c4459809217f42ff84591aaa365c227853f08a64404623435586aa113c32543558ebe15b41c985630ab635046b7904f20b9075e02480bd019208140eb8447089e11341aa862f06be012435c8d0d198e21ac29a46b9a6163fc2317c62f08ca3432317ccc710d614d4232c46517c514d66b68d4109763192232c04107220dfc35f44598bfa17fc6cb8d6f025635521aacd1110d6119213fc75d0eb2076a0ebc0bd019208140eb827f0c4a422c690861b0eba1d6417f871309e6344213fd3090c4a01240ee8315110e222c82190cb06aa347431e863b1a1234947b190d11942344429a8c5b094a4314686827f184d0d563e48c5b110e410c30d86250092077418a845904e61d7c2b683930ac6156c0d68885194243440948d2518fa413c684428580ca034a0ebc049017a1894064886b050a075c17f82fd1b42324c2ff80251105075e024886b198e31d430d862503ba0c543af856d0726158c2ad875b035a075c6d2904f1aa218bc29f8c4308ba364c61a8887208641d40948cb300c20d52317c7b12086444c83a41d7809221ac3ae87590e96075a1aac04908ba02146c98ffb186a03944458c932196417a142c0bd198e) (q (ReplayFast.packedGroup 6 0x1702278c3c71fda1eb46cb44e5873a453a230c3bb0b2e043c8de44439d721392201c22d05423e7430a826686ab0e6c6118d96867b03cc980431f878e0c661cb858523dd0ac61e2912302f90a063e98f751f063e243b3427f873641bc82b425d8dea4aca113c25d04c60e52107c6350dca17e2104c065087d081e81e84ed0e2508162ba85c083e70e7466041eb8b5e1f2a0edc03b194e109c30b877083a71974044847e834b11042f7847e825f11fc276412b825639642528f3a8257128c2538e488093017c09740058af2167c36985c106c64a3a000c1a500920014324800100aa0dfc2b183870ab6074c10e82190baa101c0d0818f00b6439c09541d98af2167c69641d7806e46020e9c0050c9206940008055043a000400281a50c92015410c805900920dfc2ad912b025704ac88d8174834b000400280490c9201540d2822100ba43ca0d2c5d5080e423a095c5d509f504762be919a81b300d421040078eba1d648534005800a1b3c002800701b10386938901081b3000432880550ebe1d7493885f90c72085a028c055187e32f461382531a31001e003800480972b841d38aaa800f0004003856d0ab61b34360849f17d101260008d2e800f0e1c1c6802f040601ec02f805b069a34bc2b190e30baa083c8e540059a62000600084050bae423a000c055000a3c0c00086010bfa04ac65e40018002012c0288f03000e07cc18a8055009207ac44488871fd2410c20280e101b23372070c0550eb605043a1850120ea330c06cc02701c10126781804b00a207cc3128049228d02f6201821a8093036405e8f03009607cc31281a7009221f206cc051000e1d6c391896e817b1c7400340a1a0960fba024c00500963bc4028800703e60c6418f80bd00aa1d4c3ac875b0e462ef410d8403173a0e741f7882b105a3dd402482c7164d0126113866b243a1ca2003c0011e060144002804b0142015406c8cd719f61894024800681b300047818051000a015430f811d0092077406c80d7197a221c61a812b8d92334a08ec04b03e5036630f800783ba035c44387ee800302f47818051000a012c05080550ea62fcc5ff8bef181e2fac5eb8403034e189430087ef023a22244438bfb1fd2035c449812b17c201940d28093010a0364003800100a606ec42d8be7073e223460981d303b20a040eb8273212a04ec22185f3007644ca0ebc7530eb62e245bc87750d260fbc43e882b0db61ca20e9c39f000e069c0e9831f059e075c103869a83af196432a851881b301545f586250fde22247f481a500ca221c06b860101b2077413983150282425460990d103022f9a0d2c05517d62f740dc86c9181502f67818051000a012c05080bd042201546708cbd1a3a316c300812b850e013c06c40bd80b243ca028cef1000a014468a8461034901460028ef100a204ac688405180a208440eb820506aa113c19e405180a202f469281d70e9634820ebc75d0eb2185c31941a59aee04ae1088c03089e3582025c0050096028635e84611a21012e778800503fa012a04fd24f1059012e68a8d0d1a3a027c6848055197a18040ff84f100962fca04fc1af24ea075a028cd151a1a112468440059de20ab47c9812b006a014433491011d62120435881a503fe15b42b1855b0ad2001461d82090f6602f4869827e800b0ab41c88387054601540ed8f6d005609240508cf304f6174c1598005013e2022050c75903e646443f5880b0f821f9c06b861f049200ac13d886b15fe076415880050782119405041db9b1235b42248d7f1aa202f486981da841330ec6198449185d0696028875f055a3e4c30986b1220204ac77883910eba158c1c3875b03fe0a8c104883900be016c02c90790c8e063c29f81a50e2e2adc57b8b4f169a308412484a718651c7e2c292d4834b09f40d28c568a7f015406d8ccf197214fc629420980aa362466b8c43229633ea028c12b21e60824778812b00a20ab47c983910ac60e1c3ad805d00be016c02c818f05421c7c3da8c7118c2313c202824b10d249346108b268e3f0e44156838705421ed462b42099de204ac02882ad1f260e441c3883900ba017c02c820905421c7c13c89bd1a52092c6648d4c8e3f1c7c6364839a1e604aa38fcc6508923182104ccf319ce112467541f388c233ba0d2c56d0ac6156c2b4827923d501461568f9300aa15b42b1855b0ad2333c0288fd5199602f48698cdd0e963362028c05501b6112466985fd1852221c821805118a601640d28c3f010a07fc8268cb8834b016402a8cd301b615b42ad911b093e307c2418b2082570ab47c98ef100aa35a441c81a50256036c6678cd317d6330c22785fd18521b44443821b208601447ca8c5282570ab402a875b03e608143008b270436082444488871fd2410c42d8001004e2ffc5fd84f11ec604ac60742098412350431187ee841312543f7871f041235620f9cd651b0a301c6a48605089607ca0d2c839055a3e4c3af87590c26440434786b1126a35946038c3b1a9206946c449359b260ab402a875d0eb6081449a8b271646477410d861d03ca1fbc57b88890d323fa48c88c429b27015477c483980aa20e488086b11b263be606d8beb1986307c0d28cd69b27092461d8bdd1a0630ba41cc2ad00aa34a477c883919a636146818d4c90733be461f803b055a01541258ccf198617f402584f11072) (ReplayFast.packedGroup 6 0x38ac19e8658803b240c48b88cb0bda004400e85f71645097648b88cb0bda004400e85f704ba1c3408a8f7710fa0be212ec25d09d50be65a6827f12fd0976465891704ba226c1e38d9704fe20b47ba8935130a0be417d8f7712f924d638b893512fe04ec91a425d9196245c481825d078e226e3c5890684bb0e6c1f88659105a1bac3e98f8301e63ddc44d839b07e220b43e9882b117a1e2c4bb825d0b5246325a6c3c5078e0f044958987097a257a593c6eb17392c8e38681151eee21f23dac585055a0e6c0d683f10cb2119496a882d049e2f943da4981930e24d445f49178f162602148cc910522119a43ec91710fa1ffa307c35b0c1d0cf6375882d067a0c3a55bc1b3035a18be185862f0611260e1e3839b0b0a260a4c2c3c7073606cc0d685850cb2368c1aa49838cb23d0c1aa49819196241c27888f892fb240c40788f292bb20ac7b788bd048125361ce8c870ecd24ee1ce8c7b106924be7db92e290b7216c1b591f89167168481c476f8af2367232cd0a507e10ffe392874c856305744a6425da0c22602120ccb722be4692023c241156e0ffc02388e104ba0d6c17d88dd0562232c0cc81a3129a24ec48389031b2e1c1c416865911e50ac655b825d06b6237446983ff11c2090437582b112063044415882d1ede3dd496e85490af240e449988ce85630ffc4708ab704ba0d6c46e83c104820bec4698399008e1f2c59183ed105622f41588933129a0c5e18e89068563237400b801d0342233c09f8b2684bb0ffc1208ab704ba17b42fb870d06c21f2c1f083dd07be241c46b88cf1cbe23ba12ec241156e0ffc02385ed036217dc0d981990e1a0d843ac83df0ede0e52120cab707fe004400e801b169e0ac40ae825d1266257449788ff0162232c46c80fd06c204541ef8241078e241c459894c8483055c4698011036200740d6824121421f0447786910d4e241c87b8d9684830fb46f98e61190639a44158241062d2576158825d12662d3c55b835b07fe068c46e893b0f22240a49dcc11105622f43c588ef10c6241a499c19311fd0976158815d156e097449d835b076a25344998b4d11ba241c94c88f292772adc1ff836104ba16ec15883ff07be1f2c0d1490b90e221e43e987af07e20f0c485893a897b0f7c0d781b3027612f212ecb4f0562057455b83ff035e06cc49989030af21fcc483894d07ce0ecc1b088d9106a097445c871710a60d5c971813b11f124ce1ff926085630ac446748938d4e0a8a158cb4f156e0ffc5bc82b106c224cc44981a092b7168449cc5790b81224e49783c51126346c47c489391b2234c0d68f770b5e14e40b5816d12b6240c449893892b7056c0d887590f96100485192de9267004400e811b1266236447986f70202175473c493387fe0682158cb79169e0f1455b81b3035a0d6c1d98311169a03cc5eb893312b60494158897d194625fa158c3c524a2260c2d082b092b7256c928895e92672614499895d12b60e642d08c8d040926163c282b7130a26042ba92fa97af0f1446e88f3024a494415889030b5a2ef63c38906973b03cc7bb4b7987fe06625a7c3ff11c12d360d981ad02220c4213ec28704fa3b2a497c397073224ba485d1cf1215252e817859d12952c9e09285d51d0d2c8e85083e30f220682455c74d11560fd2590c3b325ed25363ad83e71f3d22ce3c383bc90fb21f4459894c95ef16a48a848939126428249cc6f512722fc255bd27123da004400b865300f525be2cb8c7487ff0fec1ff4385870e0e1426985af0655251e37a892090131bd44a343ff87fe00042028808926b1c8c4af43ff87fe24d249cc93904a6093c75249399c06092c7064935836206cc0238394922f1bd4379894c921b3aa477582491c25011e00880170036056c05880468c0f0eb400881b1035a006c1648607254122ce07e891691270f748a24887878e216e42d8c0490fb03fc080890c90d73a0c7564869874247ba42dc8bb0f5e4b9241cc2bd1871202632991ec8f97056c3ac83bb1f3d13ee27d83f48f6b24bc37a893882ff05fc1fa440387ba08b4153815b076e0e5416c82db0806028c054801e8eeb1a9c3c1460f83c240221c5ca550e46282a01bc60f07560e2c01b91748c2315942b5852d0baa3072307c60f07ae1ed43ba83d70c1e0eac7cf803704ca0c3c30886770ff51ed63158f848eeb08b47c7471d936212dc4d7470b940a12dc5014037845a183c1d583d7006e343c1be8394806f08b401b81bd1ed100de1eb860f045a00dc6a5871c8c1f0eac1c687590eba0154185860f198e184438583ab071a015418483d70722183c1338b9702161d4a307c79707560e3402a830906161d7c1c8875d07ae183c0eb82a70542185c838460f87560e3402a830906161d743ac87750062044c385860f04411dd61d5838d00aa0c24185875d0eb21dd408592648eeb0f5c1d5838d00aa0c2c1c8875d0eb21ed43858c8f03361dd43e0c2a71d3a33d23dac3ab071a0154184830b0e12045c0c8838d00aa0c24185875d0eb2066c08892648eeb01543af875d20e21ad410c475380aa0e4466382670e3b1ac431447138026002c05946db97ea05f234dc68d18dd19e63aa857d104919663e990608c7308d433c41f183e20ab41524633a572171230fc2af116518563058fbc8ba7166c102453f89b604cc29845198e6e1cc42fc44fba05a)))) (q (q (ReplayFast.packedGroup 6 0x3172474d0251b19239616381bd1ebd2386205840d104923762a585490e42141a08ecc05023a22e42a888530409235e70e894691a70ae404e436d8af237bc18e423f88a614da0b3c36d048a08fc7318166919f1a1c45a48cb85b218a228cc405006d004600885188807004420148c580223aaa404c0111ef10bde00882f684a3004412847fb80224b823ebc01125091f2e00892448e67004469146ef8022413a33ec0112271181e0088c8a8bf3004462445f7802233d219ec0110e650ac600887fa851700448cb426f802230da12ec011239906ce008867c836300448ee41af802247120d6c0111f8d062e00890d480a7004481a4047802217e200fc011003d0076029910280371a6414540118316011c0d781ad00220eb495084050d820862008c01b0022068a00dc18b008e0edc950801100361b048f6840503420ac43cc401b8316097402340118316011c12e8010802f16bc22240118316011c00881970c0d004647080110316011c00e83b704de4a843348903002e315491590470b022022008c0170316011c00881b1036606b400d8f6907623e3c3348687067a0d6c2fb83110dd602cc0c9878b0dde0fd4491882b105a22f47ba904713011bbe1af89250dde25a22fbc18b008e06b40d88f690d0e3e3c00d85dc867b06c40c580471f1e006c2ee833c802f062c023823b002d17ce1e888c487f302643eb8bda83170b042f982c911c217dc3ad85f303160ab43e5815b076e0ac47cf83bf12060e741f9882b1ede0fe23e5c5f30592062c48545f7920e17cc16485f711c109be057868704dd17de0c582ad1206235c802882b117a361c47745f3880e17cc0c582ad1206238446788d7200a20ac7b785f68be717cc20388e08be717cc0c588ff032600722f9c18b12060ab40c592590af216ec46988d711de0f0c2ce84e5062e40c433788f31ffe239447443f99196233a18bc39d199a0fca137c1b1035a0edc137418b8f960fe447082ad07ea20ac7b788bd062e062c46785f307ba232e46b85f79c5a23ba2f9c7cb07f20ab447083f5105622f418b818b119e23fc7b788dd1d022ef20c5c8ff077e17cc2fb893307be060c0c583e71196241c3a0839b04fe48ec47988f912ab134c29c8530862f16ec0d083df07ce0c5c46e47cb85961f2c3c881a291cb103c472495383820632489ca1b1416244c4fc47cd8e421f347f64345843e00cc10c433f868a0cfc1ca4009809a01fc004467185b2469a2f0c6710bc2192a4a8c2bd1f3922962bc86f5114a20d2448c3bb256d1816007800b028906e624186050372224460a42f985f2473a4a5ce6f0296373a4a3cd391c1125160bb8ca092870e5c90d4257855e095a113c055044d160e1cb8d1a82d3160c0b449418b3e38c249fc15d1e39083e0d9820e83d714e40f5453f8b6e14fa3bac3e50ee91a262c986888fb7182c855449187061f6a0e9c49103a524d61bf8cc6925719ec6444255873e09520eac1a703a91fee61e87fa924f056c69542578786095a489c39723ad23661e5922285df015417747db872233523dac177108d1c7e25c85c48bdb0b6c37444bd845a487a1edd2e90b8109761dc87b4802f234c0d881b3055a005c1d692a10cd2026c12e83fb10d909761d682ad2542097425e82ad0cd2026c1ed819711fe19a448188d9120e0e8c0ec44bd84ba0ab40d881ad075a099c057801b0bba101419e43db836206cc3ad83db0729097648182ad036206b41d6826701264a843348d671195005e00b88d3036206b415684bd254209ac7b483b9076e024c12e871f12ca17b4489471f84ba024c3ed83c311961c7c48147db919624fc2f6c58509f21f6c45d8834897b005c46988e10bda0efc33486850d0e240c25e88e890db1d6490c45ed8cd21a1434388e9055a026c0d881b30bda0e541db890a8bdb1d6c2f68903097b0e742c091d8802f12f446981b1035a0ab400b8163124e181c4b2886d0fb622ec60686691ed209c44a2486d8b0a06c40d684f91836024c7c68944802f234c0d781b1002e06b4156892b075a21b4133907d0322181a495c4bd11a606bc0d8801700360ab448983b725421ac415282a307c6034225ec4bd11a5249e0d686f8897b06b437c84bd02c60fac485c01d034512f60d781b1055a232c1db92a1097a1ac415144bd855a24d446583b7254206c40d68267015e12f433483dd07c6248c485839d130e0adc4af49239256249c4918c110b02353c416493591961f2c1ee83e507c6237448382b7119d24861f28394922f0f1c232490b835e47c4449882d12ea261c7ba889b8b0248aa449c95d23e11bbe1ad86ee90fb160c96a4839859e48c23dac685254112f60d781b109791be61dc8838820b15fc08283548ddf0adc4ac45ed878e0f0c4a044eb8af2139212ec25d128912f61f28892869f1be437785e4867b06cc0d683b106110bee2bc8c9c85f31f4c43887b884bb00744a98955119615ec1cd825d12860f043da894a84bb232c00e895312aa09741cd83eb035a1fcc4ab84bd056225441de87b910e2242c15c8be484bb00744a988cb12aa09744a383c50af60e6c3da90b884bb15ec1cd876f117222ec42987af25c638ac4a8894304ba256c490425d897a365c4ab401d8baa245c465825d120600740d781b3035a260c55b82f906ee0d3c39d890685f306b44c182f90f16258217cc39b0782) (ReplayFast.packedGroup 6 0x5dc87c49018f220af45ea8a4e91f70aec01b835911f521f61d8822d057206f47c7818d012619a46b38a4f0d1a28cc43e8519143121f61e9887c91f70adc50448f58326266a478c9f704e2266c416887123ea256c50c88eb832e2932473c7df118222fc8b788e38e2e047c6b948df8b0a21d246dc195149921861ea83591c0d1f9660c89f6881b190446d440b802225aa0f8c1f10816058c3f2440b91be241443081f10af61034205875502ae244489348df8f122424430859f03e215ec206840b0eae055c89348db888a4064032846691a308cc33e48cd86b200da432d17d0cf9217e64884d30b72119c4b485308f931cec3ba4679878a4942305c089003d182675d85708be716dc12e818e8b1f08c411782468a130294055801e89c7182c3048890882f105c12e44b1887224ca204c2250be507c6466850910c207c42bc875710be251c20444858b22134c48e44098fe6238a13ac793034107c613a88fb03e21e4c48241f1920a1424430859f119a19e407988e3090a07c42c788f511e212e420788e683e307c42b985c510f21ebc1e388da83e31714079887110ae138c1e388790f5e4b944a7859f10de22f43be8691108a165c204840b12f21f242588d87017624f434186390fae07c41fa44e3881a15d427147c990f21ebc4378845117a0f1c2cf8409081625e497284b11b0e253c05d893d0eca1cca242c3c701e6167c20587c910ca15dc2de8871108612143348435112121962c785c512e621e42b987af25ca25223e4c3c701e6167c3e4858f12e615cc4a4839725ca4544415882f1ede22f43e792bd029e1c5c08f8971094e12e465b896d125214ec91a47c98aee1f2233cc8cd0a122184471867910ca15dc47548658a1221843e4c59f11a119e6471859f0cf223442ba88f48cf319e41dd81a10b6e25bc05580a504ba43a40bc88e30ee6134c2b986fd0e064a0423c80470f9220ac45e92bd063a1c5c29b843b003e03c416c88de8f930f1c1f892e5073224c22c7c40d0aea1f241024573925a163c8808c8e8a1319e4284890089cf0e5c37b84e707e1142648d857511ea246c2bb88eb1232134c466891b0ae61424482896307761d640ad84610d1224242da857108f611e4008886512d716d426983e704ba32440c7923512d314dc29d84ba9237233428489051236258e3c489089237246c471492d8b2e134c3838111123b14ec27f491b9222234248cc27511f524562ce8bd290530f041ed450990c214244308579128e238c1ce882912231674478490f87ce1cec75e485f881a102c0ac85a1224d1f1e26d8133020e1f1a284c5a10a111f9633c81a28a130564205840d0eaa15e44128871127109d64308509023e04a43f28911125a245413a891b0af2166c20684090b8224bc437890f10ba24646b9427584ea1e2448e427590be09d2496c7e50cf243323f2c8610a121f9449688e2925f15e44978834925b24b42bc890512d21e14484492d8b3623462e088790f5e103420588d1224e0dbc1b383f091a30dc41b483f090cb19e40d04829881a102c1ed836f06e2449a3f2c127128d142643088290fca1024206859b0a123ed443985c10af221944968409081a166c2848fb510e617042bc898111a20eec2cd8409081a14247da88730b8215dc42e88a10322258c4b590e90dd61c843a64981925a1e24471486590c21024206859b0a123ed443985c10af22604430859b081210342848fb510e6170435789089053140443289151052166c204840d0a123ed443989390f0a246a432c409081a166c2848fb510e6170442fc57913091f96204840d0b36142443287e502b205f41b8885f0af2260a4c2c7931235260e8b7890913031e1448249678d4e481a0edc3bb0b2e076c4b7803f086a109c3098890928f0644468492d925a06444b349198e2e48f2430c679120109d6430836f04e921863ab840d0812102c2d2872110c105a637981688cf3251c33c40bd817a087242fc40d0812217a414c91d12d22462273c82909cd255e7ba87d31f062c9c43d494792ae251c0c988cd0f161e444848905078e09d447088fa928f23444a3898112af1e444ab49818a721e2c48485af09a62f7c3c8882b12be24124aac5af12a9251e4a388fa92ff00042b848e18b0a23824bec43d087e179c005842291b74b9446d497b8c8242ea4bbc421083e002c8ad495791ea255c48249758bd211fa4a3c5a7128e408c9664969878e09d24aec365094109d620684090b4a1c8413a8fec92b30f1c1ce8c2a91c30f1c1ce8355164e196233cc8e3032a19e242fc8e110be142233cc8d10f2224144ae89590cf125960888f768cf31e5c4ae88e3078a0e7436d85cb02b22594205840d0cf21754093895f1056242447d923911e92596416895e92c30f1436d495f873a47c24aec95d0b5623c24aec78f11c616c42ea839d078a346c92886db11f623d408f812521ae1cec46f49598b5616b44bd4957881a1bcc2be90550ab9251e2068409024e1422499c5b71eb113a61d5907289cf139c2a584e8924b05ac916811a92470b1c0e086510441242e2fb818e920f28dc25b8a409207323c08882d307660d6c086830900aa319c04389030cfa1f72481c2d306b60434795801e91ff0d6c8b540a1878e1d5c11283990141097e116837905b209a412f895091f3078444948f386720cec8dd48ef85a6)) (q (ReplayFast.packedGroup 6 0x4040a748f781da443a47ac6f7020230b2478c57b0aee2a4a083c35b037a0b4c633891f1e563ebc1178107003d23ae37b81012461239e5d9872316fd07560ea832490fb168443e48e38fa63daa46fd2891545236e163921490fb167457248638afa48aa0f8c75d201500260f8800883ab07c40ea47a783e21e9a41fc1f1107d17960f885e4908307c442047a583e21e923d0c1f10f4121460f08895013a3f0410f482987c6063a393c3e302ba1a1c1d8822d057a30f43938caf126a02b41378d4b0f8109567ba87552456411c2a78254897b0af425e480f85b217da372c22d057a0f8c0ae875b0b721dd43538d07072a3eac37283410e891ff61e48f7a8fcb0af411683b707c6057461e8caf208209bc15387c1020e352c16a856924cd1b6e6208cb106b621fa34dc0af1aa5121e04984868d2b16744144559881e15142ac464d97aa21c207cc35901f118be2bc8c8112b511962bc87a888131a6420443f98516097a1a7c66f07f10bd67599038809b01343c582f4809b294402685a914790bde1d881bd05a618ba17ac04d149a167451e404d809a0bd43c88a4c809b01344da82f5149a23d452782f5149a0bdc50c8465069e273417a8a4d147a0c7c3268d9713ee278c41683b1120119361d4869a869f0bd4526834f08cb1e2c528434f83e228f42c283c70752055c3aa88f7063e18a46cb882b0cb211941aa91510de21bb4335816701ea1a5488642f7809a26d417a88da828b03ac0a242f585ee1b6c1dd834f14321e14528864d0d0a28f417a85750aee29145198c51015e27dc4a8839713c61a6e34c915085eb28f436d82f7009a26d43c28a510c9a1a14448834f143205743f289e307c61be411682bd10da1a6c17a8a3313ee321481691f48c9b0bdc36d834f143227341cc83bb147a1f644f187fd0aea15dc5228a330d121a0c87486fd04de4bb431c84b50972014c513864d18e51ff617b834f143227341e3839905ee0d3c1ed8a188fb30f1c1cc8d87055e1f6236dca4f0db628641ce857905ee195452285c1073a01344da887110f23dd43d788351c5627dc4818a088fcb0f1c3dac69920251ea63d488348db70d3c17b46559b323edc102434f809a06444da42f785ee1e141a78a50828b019c0a2434f85ee4abc4cd8793143236842e042f78db60d3c4e68a4f255e266c3c68a19147a0bdc5198c85096e21c432a87d31eea278c27c8c0d1f2e024c334872713ed0bde36d878d1432293c957899b05ee1b6c3c68a191336293c95786550972289c8248f75101e103c522434f949e1b6c3c68a1913360fdc51992af069e0bde4f186a70b8201344da85b910e221e47ba87af181a203c71b8669148a2824635841b05ed0d3e4cd83a9255e0d3a36dca3d14a2293c4cd85bb0f32237c4378871117a1f4c7ba88631f0621ec7cb8a0901e61bac3f246d784de0a9a32ac3c313360ea495792e90b850e8625b869925690d3e1e182af205d0b461d582d306b24a9a026c2d1149a1e2c02642d185a21ed218dcfb719090b463c6804d94a201344f18e5f147909061e9875702b23dbc45e831b0e5103e61d582d3115e239a026ca51009a03e412089f705a227341cf82ad0f26286447c8a0911260744391894285a309044fb87910f26293450c91f5241220ac9698a08848309044e685ad0f2628641cc82e507422822120c7590482056c156822d1f0e1a6c50487912556293494f91c281f329440268a4f01f227341a783a704820ab42d682d1143218a444981e114110b464fb8197149a15e4168434f8b5a0d3c50c862914120b96169835b05c90d3e3cb8a4d0af2238a07cca4f14a2013432a89f70746090415680f914320d3c11683d307ba1dac7d640f981f223aa32ac5ad11f628643149209141118a61ce83a188ea1eb4715434fa2da2822120c241149e266c36b8a1907360ab43c88a4d0af623e48e18a088483266c36b8a1907360ab412089cd045a0d3c5ea83771b2e1dac415434f87a6459a120c99b0b0a1b5c50c839b055a0f4c3ab815901c63dbc45e824103c228246b5831b181a059c39440e38b0a1f444588cc51819013652885ad07a6038c4fb804d14320e5c1f9882b1ede22f48b78cb70ef61df408f80bb0e2e1a4439191ab141101363c9804d11d6038c5278a510af227dc168c8351eea23c207cc2c30af20f5c2d6822d097a1dac519886f190a28f2026c0e313ee29442d683d311ee266c1d08905149a18a450c83f310563dbc45e916f196e1dec3be804d0c4e0b440f883a107e620b43e985851f22139427c8f830caa01fc07c834e8c5324143cb8a4c81c729442d683d301c6056c1d9887d149a162c3148a4f0eb20adc50483dd05a63e1c8828395139a088c119819714320fd41cc882b105a478c8a886db117a1ff405d8691023e1dec38b8fa103de07b43eb81af0e6619a418881b5233118a62d683d3032e2864428839d22da20ac4168a091ede22f47ba83dd05a645bc3bd877d023e1c5c348835703da49445228c8f0fba1424519919f139a08b415e88d50c5121f652881770b76068436bc2b7223e2822071ca511336241452680e305a31e4452740e390fa273417088f701c61e5c50c40e383e216141d285ad07a61d5c0ac912f09ca3e44415866d0cd6059c7b788bd0e5245bc3bd877d01c60c6c36b862705a1238e1e991c324d21b4c4718a08920b) (q (ReplayFast.packedGroup 6 0x1e140ad875b09a616442b888d50b8e1c0c1b0853b226e0c8421d892300210c861db882310ea132c11682bd05461b440fd8268839316d40ad875b09a616442b888d5039225ac04685c6838316ec0d080f703820724398878524ca091c47441c98fca1f1c12383e70b6a0edc64889190d461a7c35a81c90df2327c36d41c181ee1e1428f870f20d612ec0e087170e76146c1b08f0f0e9a1e0445188a91e5a3dd44298a3d0ede17142518a4083831e14387824708ce0f9c2da875b076e1dd46488919242213dc351869f0d761ad40bc832103820d4c1a8806307122312190c36110fe3c647678e8b1e5e0c8438544bb8f0a1c3c49e873b113a12ea49ec3611e41227623385b5076e1dd429985310a7e46b421c86f912f1147e07b85bb03420edc09989710272091c28f82c71139246635e8c90913b09b4135803d20f5147e12389710f0a05e46c6889d0a3e324435e918f04d52276387813b06c241ac79044bb8a66324425d846690eb198490947038b6a056c3ad84d30b2215c446a85c7011a06044b589330e6e019451384408b8f091c1f383b708ce17cc4b88703045e171c6484823876e134c0ad8973242202340c0853719d2355c23f472f8d0e3a82388c13d026a007a30cc1bd058e3da20e0c3b703961be44938a6109b2070402341cb84d609b40fb8fd2839309b4135822f03960724023825d20f617cc26c91b08b8f1af41364285a16e2dac3798b68848f19dc340823f80221ac464840f7850a287c6d38247047e28e4498857313fa0e5c2bb80f7259e26ec238c3c507b503de2b989fd0dd6134c26f85970eb2056c28085b70ae211c452183970aee167464283db10e221cc1b5836f06e20f0440987ab05d620943a6875101ee1b644118621113a1cba123cda7050a292c11f8a390aee287c3ac815b14861674642886f10f23dbc3d7824713760f1471692e513d227f47c385c7141d091e142823f1b4e16dc521859d147215dc64288790f5e21c44098a1f048e324c4fe42479472290c25b8a1f0c660ab4239859d0aee165c3ac815b0d0a1f944f483c307b60da41b381bd1b1a449c7b480a3099a08c412342859b4e1c442b98619047e0a142cf88750aee27c451789af23ea0e5c97c882b22a2129c8e84875878e21d4809891910f21a443d789f7130a1a6490389cc850b1c441db8da7126215cc30c859f047e28642bb89f1145e0e5c97c915109721a6451089dd0a760a1449e4a198e22369c2b988d509a618641e3823f10ea2d8c43c86850f5e286439189f7130a0e8484b813b139a032c06685f7057a06b412f80f094334b944f849f7a3ea27ca48cc72316c51c462dd81a1047e4a7c43a88790f5e21bc45e8da712321c4450c4985a3ea27aa48cc619047e369c3ac87c7253e2d8c38b83b702b6470c48c909707be04ec7c38c6713c646b4031907a9233167c5018a07140a24643f289d68c3308fc6d387590b2e18642dd89310dd606842698a130aee167c0ad85b70ae217048e1887313fe1eac84b813b0e9a023438b92350a6e14ec03281a48c33261411f8a130aee369c8e189ff0c3227da4c2c5bb034208fc50985771b4e1f1c3ac815b12621bfc38291c313fe425c1ef813b130a45dc4f1830100c61be44b74a4f9372279c72f8a408637280c50389eb140a0c6c6024a4d876e056c1ca8d57045a1ab2522d2e513f528f650b8a1d180a27b2519c59d148512c62c887c71a16323c4b884b10df1289e2db80650302235429d897321ae032c48581ad0f8e42a42424a1993ee27341e38d8725ca27ca504c9b3135615744dc49f78b3e285c5098a151232276208eca4b13fa040452b8a4b023a27f24f1c2d306ad1a2e5b1835d13b119ee345867b008d096612c801e939b47d44ea468d8af215d4524423f8b761a3411f8da6936b12f406a499b8e7a1cd483c4987823614ec499468d815e369c3468d8c930b0b4c39e8caa93071cf432342f380aa0bca4c0c3c707a22ce24b8c0a312e112c626984b1258925e62ab84db19c5242e1f1890a9197040408e4703876e056c09981390306060412e834320f6028c7fb4285814602a412e85970eb216dc1db815b09a648d449987030dfa0a144938641008e1d041f1822d057a232c6ab42858eb216dc269923512661bf42b886410e82014c84b847d050925a60d2857089ef242490889688877474c4954259a0f63f8211fc179015e16540d085b70d1a1f0c21d84f704b225e42a38cf10ace08fa12cd1bf04b2062a4bcc53f200d13de0bc81a1087604cc803443b8f861d640bc85950b6e056c26988d509ee15c423d847904ba06b4029843b126525d626985b70a6e1c5c36949738b22134c1db815b00ca034c04685710eba01540009089086e0a2a4b8c0a904b9251e11682b9128d25262db80cb129217da4b6c03112dd25a6833811a92c70b641a6494f8032252626d8246928f0edc7834711845a0f8c2db815b0eb2165c498861910da45cc16e801909b61c444ba857091f70c745be46f9814623ea30cc3b702b608b41ee81f10d0a1be444886190e2124f634289508bdf11fc2fa85ef0e8124c63428890925b08b415e8266925315d42bb8ade86db269c1b689a8923b31fc4dc491ba3160c7248cc4b71a7a361a488c065003d242600a800b023524160f68fa0920307841ab4145828a0a82273c10109cd23ee054801e91f3) (ReplayFast.packedGroup 6 0xa2c1a5892b0e262312003c01100ba1e4c3c685b703220fec18d92af09a60b242dd8b4d20261b4c348871708da14ec3298b230a62212c003446d969a004402e87930f1a06441fd831b255e0b24236818112ea1fd42b280650a3d11b600883d90b6e2d341d68001173a05740c7813908da3f3c2f882df072a41ec01a8bf288db0b2428f8bf304b211b228fd11b00f606fc5b586c104d511b646d8bf30845117e2db84d316461f242968fe30f7d001e0038c23043d0fee52b89fd06a309c44d0431b879a309a118d1c31351047634c89f280bb18ac008879305920eb42dd84050336047402e86c11b1a05ac44e405d837a066c620821900ba300c0f3925321e20b4c5f083091f1e08bc39941e7837a310461a821900ba4a0c0518b26823b18ac00887930d1a30b496785c110e61eac835811d0c921d4208ec0110f261a343158c2d259e170443788bd023a23a4348906b186e1c5c18e870f0b76066c60e83fb080a21c47ba82c9075a3c9c2a3884b01aa117c18d81e717c208c4492851e8463079c0f483fb080a0b241d689231a8a01540df835117ce1b1c4c2823086371a3418d8a0c86a31fd403586450a3a29841a882db008d117e00883fb080a1e4c164821f08be11b432386d1051619a46079045141923a680991a507a22692315c01107b22e743c982c9075a16ec202819111d21b043298547185e363444e862b172e045a474c191080a1e4c16483ad0b7630cc2a38c39037a31044748c3524a6045c89290f098731c3c123811920d639c261bc35d000a279a619c191080a0f640ae879305920eb46198c2f037a310402e8c3500f6045c83d88e9113a32bc929828a986b00c448f8f7c986710140c88219037a30be3878247023241ac73c4c2d8f1a0042615d1c313d130a601a842691c73f944714c2787a2275a611c7f524fd307e4d289d7056e27a260ac6f902d6469a609c07b00b6472a530cd5705b22982607c73524152f9e5f3853b08dd0cc639a873d066112162428532896716742594c078ca2011a601d03b212a099a5ffcfa50c76437a5fdc35f188110c61ea81f087f307b41fc843107292fd605683d7045a0eb460e8bdd0336203c1ca4403857632cc0f6840297d710140c890970276132c14586e183de1b8259cc22d03c6254c37c920120e1289e513845504ca3512513c3d7045a0eb449681bf0bee48043de804689970aec11683ad09950a3e334828e87f30b6c0f783f8939b07b46594331866227323d8c75b0f61260e2da8d9a92432b8c97d8b8e8e2b136419545eb8bd63ea2370c73d06a5159603287f51fc6087a2b1c5330a5e193c242c4d90e810d2e360864f046308c413642c5806a159403d425b886e260a097d0970336235403d81e717e9001e3c983fb058a0eb460e8beb00ee194c00385550ac2158c2db819b025e2adc46d8219037a096c0b5892084b705d424286f90dc2469a097c07900ee405c7e58fcd22f605d41ca841504b60d2c10c400797d6001c22b8f58800f0b142698beb0ca6239403c8c1d07f60eb4097819b167204cc1178715000e289a472c1bd11ca08643fa852c800f001c8c44a278ca6134c27f855b08ae289c472852c825f01dc1d68191202e3f2c7e6801922f612146ab8007025d2fae1fd82c517d601ec02e8bf591b6108a5f5c4d311aa06fc017819b04d61b043df4921835a1c3611780908acb016c02f8f5880db04f42b28be103ce0d4c28d806c8acb0004491870d03d243647ac85330aca1cd449083408e1b3fc410b461183d2191a09ec13d17c10d2e3fa84d30696019c308852d1f9e2fac2aa85f11f961c3427f4bf3858a002c0df8d452536085a118c38904620d445f8c735008d17b626c85ec97d716dc5f54bef869614ba5f5c13320f6289a28fc35306a207e428f4925a12e066c16283ad027a04d45f38be100f241ec7c789251a6e28625f3d18f1a892f760568bdc944f4554513852c97c3425c0cd8bdf8df205ac338c1350ce12f7605380af167117b639a85ec97af1ad410f48c5a0f623125e9d0a909fd2e46860871317212ef629984d92109132e45a84cb04d12e7600c800f242217ca5c8d1fd027d2dfe3ae867b12692df68bf852c96f3018c02c821e96d706fc10c4b4f80aa35125a6c40500212cf60af8fde9673066c1fd85f2964f06f467c8f8e9647066c0c09234956f1fd484685328f7f16dc0c78139156e087c3df8218956f16dc1a590d90a592a8e02c916494c308c400f847d143129467398dd902963a4251ed2010cf5289e2b4920d0729286600f86f9012127de2bc857716a927366ab8046930b04d483d833e91b7194446d49799b0e287a35fc6bf040925ce01a846e92e30a940fd86d092d704f409a8258927b0f041e189d6924308c402348e9837a01e4954489d8762318a411ca39096e290a3e4c4d30a5a01a486b470b979e0c745c8470387820f0c59e46db81fe2f1a2c9c5930fad1a8e4c984b9132d1a7e4f784b913e5171e2da87c88a3f0e2469944cb8072420a25dc39d07362a92258c0351d6110ee0af8d8a8643136433d40118022498212cc259014e007a123c2e7133203f44fa41c98b4216744d841c18eb608b449040f7878a4b92008c5bb034216ec07b81c102b61d6c2da84d30b2215c446a801118a2323c25880a30a7611fc2f48422802303dc0e085bb03921cec2da83e7048e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xf6a3cfc39d07362a5238ec36307860f045aa8b3b0caa085c5a9467393ba1e7c411451587860f1c5ab43f98a2a004425b84f7000e277c52083f9139116fe1cb83da8a2b15dc00884b709ee001c4ef851513920f0c1cc902f0b3e1e1441144f787f60042275cd87142912ce02986b111210fe61e184ea8023004442343a18af617144378871117a1f4c1d08ba723862dea1d0cbdb07420c7458f43a1961629e2008c4f707f20e84259801116ae2d541e385be80230f0c00885bf178100462ce80110ce6170c2bc8b2b0fb22f32339c86f10f222f43d78d870a762cb2259c3a109ee0fe42598b5513ee2d442ce85c310e221e47ba87af18222cec10b927289670e8427b83f900220f0c25985bf873a4bca259c67316550e8627b83f9002212cc1d085bf15f62d745ad859f10a916fe2bb859d190a21e43d785bf073a21548f08b008b7f2d8457f83c707324bca1d0c577074216fc46685c30e27167c52145bf97a216fc59744b380220fe427b871313be15dc2ce8c8510de21e442287af0966217c42a871c90bf2bfc5a083991c551c4e00883f909ee1c4c42f85c5119b21c47ba919f1391217e3398b2e8e2748fc38944eb855e19bc275471d98222bca389c3c30aee16749748c8489ef13dc1fc80110e26277438e8a2f0f3f1f644e3471d8ce62cb2389c71313be0fe427b871313d215dc2ce8c8510f21ebc1e3871d07320fc238ec01113791c4e2bb801109ee0fe41d087130b3e170c43c87af0a762722389cb310ce70abc31943a18aee16741d08c8510f21ebc29d89d28b7f0e6415792ba89ef13dc93043f986020fe45cf8bab0b8a21c47ba919f00222c5a1fcc30124ae16741fc8b45174a170c4378871117a3dd46c38ba70022139458a8d6f17410fe62ce830124ae16fc642886f117a001c4bc83f88b7f0c042df44e5842e13922dfd2570b3a16fc437884509ca12ce2db8d9b212e1a4425943018b76498400885970eb216dc0ae830109a615cc2b884e507be04ec84b8b9d235a023484980d308fe25bc0328673130e3d6489488908603498400884e507be425c8d6909312de0c045ce811a86030f7c1dd875918ce022c64d80d30ce6497c180889089ef0eec2db815d000e13946cd8217212e46b4231909321f613dc4b7451f8a3e2a3230fc0ff16d114ee1cc861e896702ec259451f94f214662cf8b3e89cb001c29d83fb127a1464272878510461c4c25b851e8e2728149438a2e89cb49e491f84e5120d146628c83fa89cb40bc272859d08bd14ee29d863324ba15dc28a859d190a21bc43c88bd0f5e1c4c3c2928d1b0e017495e47138e260abc42a89e68e27274460889c08a77284c50a89c313fe15dc2ce8855238628743c28a1e8a3f3d9450143f996922d1c57a83f91689146692e84b70a2b277c15789c888bf28bc33789c887f7284c25b8a1487f3167442a436d88fa4b021a0c73312dd00f60e7803d007225ba177c02f12d9051e0a383da851f08648a6821e827b08b41fc40078022001c2dd813d097a233c3438cb517ea004400382bb0a3216ec0088007027a0a3c15d822d0d0e32d446784bd0f261e341eb83fb05de0d0428a85f1053a3d3c1b6434189a605742db86c485df4abc12391c320d628343ff898e851f2f74467413d80221e4c3c6800705760a3c09e88cd05dd04f615d813d07ae0eb411681f117d50bbe9678713223e49e44d3871d12390a3e0088007057614640088007051e02ec3c9878d05de032c0c884cb0d821a0433b8a2685df49e42f8871306da0f4c64c428f857604f43c9878d07ae08b41d6902b19661a8435888b504d20a3c1778036851f1a4459c927907f6167c14785c30f3e21c418dca0d17aa263a147d013253a0f3425b8a04850714ec86b421782761cec42f413d81360a3c1be412f93d226ec0628a4280db295c031cbe51341017639189d6800f004402e8793075a16ec3c6800700c60354036853b042e0f541ac82d3183a066c6ab8c8f1a262f8409e87090872266c299406d80c6035400380110f1a01743c982c9075a16ec20282170336323c628812f00d9085e60f85f10af20d4c1ae82310e46397c50240638022017416483ad0b760f640c8840506820174031853b00220b2400385b7080a134c1414063802210140c883d905920eb42dd806300220eb4164805d0f261e340038191080a236c957831b042e06048d6897500ca3f8c03d8bfa842f00442db805d03224abc1d682c90f261e34003840511b60c6c369871707b216ec0c781390b6e06f422f851d042e3f3c3278c41186a304a10bc51f042d236e9578a571342290c2ce85c110e211b67ba88e28507194c4724007800e00443c9878d0e260a0c2bc8a4e850700443c9878d000e1c4c23692cf0b8221bc43888bd1eea23a43df83d31932227472f828307a605643ab83d50f26101406082cd0e5229041d189f2913b279c8d489d48f7f269c8d489b88e2726ec315ca570c5e27f2236c00700221e343c98c1f0be215e423645f19372159652b82b7141911b696785c106a621c41ae8f750e4627ac8d48a0c86a726ec1a5d2fb141d001e2dd8011075a0b2402e83d90322001c2028341a12e04ec031853b0ca624cc91a8b79173a46b421b873505162312031d097027616dc0ae800115462e748d6834b21b2018c8e5907b06810d2e4918353181e087c5eb873d01c2) (ReplayFast.packedGroup 6 0x9bc0f78d8e8997132c42f446d89ee0b242cf85770b7a21c443788bd1eea0eb42b983590d2a11b47d9898a8d2b3ecc4f345739f66227227bc01100990c762bb84b7227909061e98c9c83db1c841ae41c7879e32720b3c3c700960e746b5824102ce3032025c82b01c644ba008c1c70f0a071c0f6804b0022001c3548a39063a0e644bc8b0d0ae625248e1431da3c220ac45e831d1405071e0f680070096236c00892790d29004641185b700961aa40f68011212e04ec4c381c71472278c1cc84f693c70f1c59b91e125e620ac45e92bd0e2e28bc94f84b9050628824c3c011000e012c0f685c711b628e493c8b3692f30e641cb8b04929315d45944925878a32a2025c04b03da284a491c3a7235236645b389031741208e2dd804b03411a565018695145d1aa6025926088e30e6c2bd85a108e118ce2ce83da8c0f0e641cd8a6289c716741d0c3c107f10a4682b8a3080970a44025878d10450a463c9829103da13dc93c84e285a3265460d89f08097012c0c882918f2649ec3c681ed05a1012e3c681ed1472167c0f68793002217144378f6f009615e492d90390c0e2e32025d0f903da167c2e2886f1ede012c1d090391405012e4388f7510de07b4003879300220b0c148804b0c0f0b0c57d404b95c2012c96e85198dd6289a271ca4f146d0b461688a1887431464566429190e23dd44378b2b155646a48e48359160905ce0b9868e83db07b41d084b700221e143c685c7130e290450289e307f5071e0c083bb0b2e1d6c1f1815d0e76260c14886a9052e0a744a481f105de181c27181c68be32f6c2e1d19f133d071e0e3821a874307b400887850b8e0e8400385c307324bcc1e08a050b3a25ba2e1c007247e2c9c4e043a18f1a0e8411d87851b0223a21d0c78d167d07b60f68823074207b44c383990aee2cda0f6c3a1000e15dc0f685c313a6283c1cc8b268b87248c1cc8b3683db249400885f1074225e42cb8759000e16dc1f1815d0aee425c0f680cb1506170c521859d08e618cc1ed82ad06de0dc489381e1099a2bce1a0857095070e641cb89be93c719bc6184979800e48fc2bb89790b87167c97585c2924b4bc41d048f582ba425c09d851f89d20a4c5fb43a1874217c449283fa87430e842f88191143e15dc47a85f10742064428c89fe8743147c00388f50aee1e4c1d0451f91ea147a35cc989183626fa28fc0070d7216742cf851e8d7315dc2e188710fa61ae442a8bdb1506146455246b98d7215dc491c519138123d62f8892303222cec59c80110be207b42bb85c310e2215c2cb87590322425c06585b707c6057416081e1068215c426684d3142e23d44f6434190ea2bcc23f41ed8776425c06680cb027616dc1f1815d0f8e0b4c0f683410e66278c485910500721cf40d78310967f001c4e14b3b8b3a167c5d64b398322369a491c5bb03461e4c2f885bb0346004409d80070d7215dc2cf85c310e21f4c491800713121f4c0038577183626fc16983591129147e59c8b3087430e8428f4b39953a0fdc5e84b378b3e0f1c1ed4b2787824bca591c2c10d4a44ea2f8c5f1161716ec3c681a091d34b2c50e45f191d216ec0d085f110e23dd43c98007248d2a9e5598835154d17c62dd85f103412bfe1ee90728be321bc7b785a120721e4c00882c310e23dd443780070be2238c57dc405239123a696788e895eb0fe45594af3846a0a8a359c6b311212b7e0f08fd3013923fe02a813c83db1d640ad83bb07ba0b4c1ca8233220a07bc0f681af0e6623fa53cc399166d06ce0f781b291d315dc2e0445f86b200da0e4c7d31a7500460e489dd00220724474857b24f226543c481911472117c4d74a6183222b82513c59f238619548d48acd15be289c5614a4f874e167c32a85c1253a28c44388f751aaa46a437589f1144f044460c4a198f2628da4fbc717138f04ec6b942d1947226542cf929d04e2170416889f0931f0e9c32a48e980220724474898e85970b2c1af821e931f1e3451c48e983920f448098699145d117e72f8a2e83930724008845f096e1e34521445f931e08ec0e484b711d2290422f8d34931f07244c3c4b7000e27224c2c191248d072647480070392279c4de88550b3a277a4bcca5713a628cc42a49758b8a21c43e9892292df270442a8a0c92472f6c42a899e8be317c48cf89c091c7295c8cf89d2839323a400888e30322001c3c685c510e23dd443788bd1ede07247168d8715de467c55a41c98392272442a8a4091c700443c680070b8a21bc45e88e30b8a21c43e9892291c7361c35c427d8b3a167c574427b91c609f471d827b1c692396472847e92db1c24089915292572fbc2964925896e15dc0c880071046367c491c99717b6272235cc9a10d72274a48ec9a10132274a474c79300212396332839491c73bec76c82791ca1236e1cc839d1655234e54a87f3152d0c0e83d8a18820f0edc08342f386060bca274c3d509d1233e003804c919b115c832485f845a234a307c3dd0c1d00de15d8036908b0d7c38742078c2e081a3a9c3870ea519661cd865885630b0415847c187c61f021dcc3b90d0a1dc238ec3c3078e0f1455f467387860f1c4f444f7800e271a272c3c507f315e464b43018aea16fa008c84707f20c04008800709ee13943398bc10fe62f0a272c4f70e3a2d445e083c324a213945df471d800e167493c923f0e3a)) (q (ReplayFast.packedGroup 6 0x1d3c03781d10c920b2a168cf750fa612b47f6836302ca03cc51b887b0dd63064501425fa5c621c43e982d0838f01b40088bcb174600440368a930b3e470c5ec85c117162db443882d306b20eac4578793179106767b8853a828f1ccc0ba40a9857a0f7c1db815d045a097a051c0a90146041e33e890a80db01b43c28106827b0d6c81941078b86067403685770022041c09e8399028e01342cd85c110e221cc43c8f750f561ebc8cf853b1c560f6c1fa836f06e20ab4506859b0b720f9c0ad875b0aee279c52086a70eea078423991b70e2e2094065874d099a10c41a090c920d5051e2bb81470b36170443788711ede3dd49669246828f0e642bb887d07b60f14572891515d904f608385c3033a01b42bb8011038e01342cd85c110de21c443c88170f5e051c09e8487162504f6421859b0aee0e74497865518222c445818b0f02220ecc23984b70279051e4e885770b3617040a388730f5616e41ce892f0caa0d9c35387750e2e1d3c32483691206272a1b4c5770b36170443c87af07ea0ab44388f75245619a436884b50ae50d9e578890315f9051e2bb859b0b8221bc40b83c3028e0fe41ed895d1625051e2bb859b0b820f0c43883f907b6051c597836906ce240c2398b331049071e2bb81c70b36170443788711ede210c7ba92cd154e2bd45598aad07660d8c32a8473096e2abc088813c838f2cd4558887d09c9041e0e3857709ee06742cd85c110f21ebc43788170b860edc03680110dca041c3c487a3090e2d023d1c01100da170c1db86e5033a166c49e83f88f1300442bb806d033a170c27b81c7020e0edc37289e7033a166c2e1839d0caa1e2448189e08f1324bc4ea41078b36170443c87af10de205c1e1810707b60fe41b284a11419041e1e1875b07f2041c52246cb8762319a270c3c325c9117e09487250ff9100e169835b22590fee0948127135106760ce806d00221b2c026878507f5043e079810f0212053c08f890a87f715dc2cd85c110e23dd447441c78d96211a0cec06d002206740e386cb0b8601344ff83b10f0a28741fd8a1508e615dc2cd85c110e61f3c438884309c233fc50b80f302790be61af8036838f06742bb80110d96071c1db804d0b361704438887310861f3c4ff89ed025223e40a78a1701e60fec50a84730279071e026899105f227b20cec06d0eb616ec20182d3038e117c7c3893f02b606720e3c40300da1d6c2bb80110d96170c02689d9038e041c4d545c38d964982259cf750fa638a2201c06d0aee00442e184b3076e100c372884688071d6c201804d0176166c2e0886f10e23dbc7ba8c2503221e243df46cb8f1a01b22e1c06d002212cc2e1804d13da24bc3c28a1c8b8701b42bb8191002201342cd85c110e23dd43c487bf038e2272259c06d0aee0044026859b0b8221c43e9878d1322306c4f6448787822574715431b84662bfa09ec591090e05d2036c5c300da004409e85770d960134507859b0b820f6c4378365102e128209ec31b0b8601b42bb8011027a12cc1d987a3009a166c2e0886f10e23dbc7ba92cd1376238c3ac8c67046610c23d1c13d0aee01342cd85c110f21ebc4e9853b13d112ce008806d0b860c6c09e815b0aee01342cd85c110de21c443c8f6f10263dd43d792cd0f4627a44dd89fd11c60f7497287590b2e0fd41b5836f06e20ab40f08a4308e623ac8938a4b099a12cc065818915e512ce0f0809d054a2c8c11a84b28f470f0c29d92e5161104f62bb83b7009a166c2e0886f10e23dbc42b92cd027a26ec4818a4b05a60d6c0de83092232305a09ec04d0aee166c2e0886f1ede4b344388f7502b61e8c1ee822d137627f41cb813d14ae21b416c89470bee217a09ec13d0ed11e8e02685770b36170443c87af13fa19cc97246cb8782283a35cc3b1045a33f449f46a987d6369a34ac8d118cd1a2e3d188408c6306f4496413d8cd204f22e1c06d0aee16f6008804d063b1c845b1406d80da0c7450f443185a60d6c086867d11290c7618d8431002201b402691c10aee17044388f7511d221cc3d588430e421d3437588910cd20c7450a425f827a07c4340828b04de3d8209ec2bd045a0f7c1db815b12a209a449a80a3027a0e5415080cd04bd10c618d8577002201b402691c10e4209044d585c10d1621c443987e51eea1eac4f68835143a1d34375893086374984036c31b00da0044026859b0aee17044388f750f26238a164c79314ad01b62bb801100da01343c98a57125e27f40c882c886a712845cc406d8aee00444d0804d0f7221c43e98bdb00da274a164c9bb06a6071c22f89e880db26843dc88710fa6306c4fe82c90f2606f4036431b86361e4c21845738aee16f44388f7510aa20d44df44cb890636ba236c72d230510c62bb859f002201342e088711eea09044c28011009a15dc120804d0aee167c2e0886f117a12b42188191135110c62bb859f0b8206444388f7510de22f43df8fb308be269218dc7930636167c2bb85c110e23dd4218846d0b862622236c7d30c622f6c4e8443189ee15dc2cf85c110de22f4256831b0aee170443887d312de25d435c89890d96274218dc7930636167c2bb85c110e212dc4cb8631120d0c6e3c984f70b3e15dc2de886f117a12b443882c9075a10c418d859f0aee16f443788bd095a3ecc4eb4431875a43e40ae846d045a10c426586810516) (q (ReplayFast.packedGroup 6 0xd7639088e683db1c945074095812a0da40f68793143e07b416883a1142e15d41e887b5142907b61ae8697132207b40038a1d0af20f4480986990af2167c2e0886f117a2c5c47d83a7120619545d441ed809a071c0f685790aea2e044818bae8d2f287c1aec69703220b44351800706b91a8e36a804c86bb0d746c388c1118e3dd442985c5133e262435183a71b32103c4cc435d953615e48e1835d13ee29fa36ac3d10daa1a6495790128dab0f4436a92e30af22a6a36ad1db10dd1a5e0c889a08d2715b48754477a3862c3a04ac369012a11dc2bd869307a21ed2349c793143d11de002847714ae287c2ce86bf14960ea42bd85c110de21c442e87d31eea3e0c3b380f30dd6103c60c8a2d141e0f2434988cf0856336a349c3ab07521d540ab89d3044a1eec166835f115d11de1e886990af6404a04ac00506d202543c98a14812b290c24083d10b3e1d5c2bd815720260d742e086930d2e21c43e98f750e72233c4768a4113920ea40ec86bf09f23e0c3b3866d012a03d436a8841107e208423b91268e7315ec0f641c9809a1ee443881c91491102e20e841b081501b60368b6e876b167c35f43a1876a0e8231ec87109f61f4c7ba863c8e0f15d41ed46b38b3e167454e413182621f72319c35b121d0da631989d50c660da43c289e90e0e0b446d2839913161acc4de470793d2167c33983b505a20f6c2ba89e107431c1c87443698c66279c39c8007009a166c1ce857907424b8c32a89d710e22784481836913151ce631989e7137a0e742bc89df0b3a195427d83f91272278449e887112061f4c7ba898b0c7b331423846338c6618f44f987390f0a27f239cc2d10fb226fc46787c30dcb1bac28a46338c7a27ec1ce8579078618cc4f946a98af215ec53a463d8c7a1aa235cc59f146518f635c8785076a18f42ba86db0e0e43a4168463d87860fac31e82af251a1ed44e446db9476272c369c7d9149518f627d859f0c791ae697882d10d671a14750402f805e42b2354d2f10d521abe39782d08d5348fc35483c30d660abc35789c88d6715e43f9815d07e6312c31e88310b72214c971804d002218c451d86af8b3a0fe2354d23f078629042ce82d125e60f6c25c868d081e28aa31eca430b3a13ea318c4d3191e103c00086c48c0f0e7453c43a18b360e82174c6f50e9a2284451885d1eea45a2121c2cf073e20b4121881305d1090e3aa882b105a1ca47ba824284ab095441643bd877a0e522e1c03f084516f62c0893a8aef011c07092328ae7014c874446d88da110228cc3d31ede22f465b916f0176047c8db877f07ba2b7a01ec3bb0b2e468401e45158e42200c7d944f7872e48ea0cec19d1c5906ae1668738835306a40d5872889cb34147f644b7a31e47a2259c58709fd0c962d683c50e4630848c680bb11862324152881b0f5e074473e832485030ea4140447388e610f2256c39925ad006e157801a890f175c78a4473841211b631e8403a1b20a921d8c11f0e7625521b7c11f12a90c761d8863085a300143c2806d146e0044026806d063a0b44501857925c621e43d78c1114250c76002878508e60c74201836f12062f14008804d25c621c47ba806d146e1574518436f86de11b2239c2d100da284a238c5792455028e16c80a288db01b4008804d146e24bc4f8440385a2211a1b8c3e10f0631341ab436f8f0a00121b4c2d3037a0ec4259431da4c20b463c68004838f167c1e6872d06de152c369400580da28e40e382d103b6071c1b4819100da0044002804d063a0dc4357812914050dc62a5854906de2dea18ec1c706d201b4008804d12060c7462389f086d3071c1688005002201b402683710f260da42368403219e1abc0948acc88db433c6238ac286e3433c4944369a19e2b4a1b3c6490d821aca168c01100da00142bc8bc9178a152c0e382d115c20d9c1b48ba486df12b4094846c86d3311c3578b6f0252240c5c64367800a15e403681c70a962984168c01100da2f2409383d30e421e72002c06d1472071c00285bd00da0044168831d80da064450942d1809a09043c98ad2800b1aa4002425f8f5e47d2002c06d000a2e9c5e6806d04be2dc40e38191002201b45e592e310e23dd42cd8ae312423274169835906c619543b38d17178d097e008806d125e2f2a002c1c704be01b4008804d25c609044378871117a3dd4256800503222e945bd89231f662c543f28b44800b2b4c5708fed0e420d8c28c800484bf0044036804d0482097c5b381911585097e0368011009a090412f892f03222e9212fc92f15c1071e0368011038e097c2bd88f124f64a2c54b83c705a24aac3038d8312810b466238a7084bf071c036801104be2a4c18e8a9684bf004403681c705a20e6c12f92e310e221e43e987af1ece306c71580f31b4a2dc436d8b8f0e0e0d6c47742d191a61e7c238825f0b364b8c43888790fa63dd43d792a3183636945e68ae316e248ac7158b8f05a6024c1ed83f50a2a0ab412786b91659097e6d28bca838f01b40e3857b24f61e4c54341c780da43e40e3825f05971e4c509425f84be284c971886f117a05741ec83ab05962a5c54a84ad0e423ecc0028a7d14ce1bac37982d306b23064548830b026e45f408582f30466007a165d2e310e61eac3e788711eea1f4c4378817117a0b445e68f8310f603cc3758c19171e04a439281510652) (ReplayFast.packedGroup 6 0x61601082e10472004428085bb035e068c6a18c8f030a17dc8b887dc835f0f8c3c684050e863a6c07081810fba17dc089896d038609bc48f82a303ca06c435940e187562c8c06482a1054e1a8420d907081930e240e2849080430b8411c83e30b760c4c06580cd00420b0c146908f057e068a010c2e104720c4c065802108620b8411c831307c6033406580211a8616ec0c8908f24aa0a4c0ae83b31ae244141a285f703021ccc07884dd0f9616540c480110a02032407087990eea1d148068497093a1b42070c7850d0643a43eb874305fe193c32386d10436116c23940c99a8635c439983b32506349c3b681af0c9e1b44262828e80430c4c0c082e104720044280815d0b76068c202802105a6147c84e80c9188900861708239062616ec0d184050f260eac008872707c60574010829703920a4c0f28caf03621b448bc820301c107262cd85011542170443882e104720a8c1c4827d115e072214bc0cd07c6057435a8297053a32bc14782b5882209ba010c2e104720f8c0088313019a06042dd81a307561e3420285010e860fac2a0815d04e6131436386cd0d7611cc14784770bfe0a4c0fc81e500f632bc8bc886b0042011c2fd81bb0fd6202c15a431386260b8411c82c105c208e400885010b7606161d983e303220614233879921d21c1437f81d784de0a9c5918490830b064484787651a8616541d983e302ba061433e8145220a075c1a282a500ce1ccc00f817501da15c40e986d112e2080418443458d4e1a9435885930f31075e3b28d430b2a0ecc35d82a500ce1ccc0eb801e862716ec170823906260b0c0d1431385c208e4393801107c60c4c0c785550ac20d14280859b0b76068c3c98aa10b8221c47ba87d304fa1b74049849f0cd230340e4434585c208e42dd81a3080a0eac26286cd0d76177c1c48ce501be08848958308862700442cd85010b76068c3c9840505c208e41d5872707c6040c0a2860501720c343758aa10b8221c47ba827d10f607260e489d0857f350c92a4165874a15ec0b241d782ea03b42454103857e0d7c1d582d30206078404e82a50466229c432414587120512008c04d03ae00442db86e705c208e416183e302ba0d1420780011ff211e41af81810fba17dc08981c30626247c384870104de36440234369879e29021a2c01103ae0b8411c85b707c6057420780011ff211ec20e85f283af0b8411c80110dce001c2db82c30f1a16ec1af86e106d203340c081d7068a151c2348fe30ac511a6066870a868b0b8411c86e7000e00443c685bb0dc20da40eb818106be0b0c329847708d223341a2447786be0eac5a7847686d30b8411c86e70022001c0c8879315421e341f1909706d216742e088710fa612a425c827d0dba024c39c85f308264ab2254c6e705c208e43c6801107560644003909706d216741f190b302722c8c2dd86e106be1e4c55085b70586057428985470882356c6af8e4f1e6212a425791271e92133435a852d051e1d0414a8cae8a271e4c550859d0b8221c43e983e3000e0b0c13986530a263bd47a2827d0dba024c3a3873901b6070c2f945138ca60f8c85985b702ba144c23484131a8a17cc02a849b0e711b861af85b705861e341d583e3098a1b3435d85470002339447a828f21b207941ea81810266471c2ef801f0712070c184912b1a891b7627c92db13a10da63c98aa106d21c4c2e041d78f260eac1698359138e04ec47a86e10e6a1b742ad856d0362075c24f440b89a605742c687b108f2102a385c345090b43641474477819a032c1f1815d043e088414981c319d90d162db852f0a66136426d907f068a17da1eac4850a5d0da643887d310de22f438583690aea0f5469d84768e77431c0ef473984663f82373c2e1047216ec026801103461b561f187c71a8617dc3b285f287ab470c53f427d933e26644c78988847308e413e4369979e2a7469d8b3084730da411c43cf897228aa1b4c09501821e343c983d50af20f3c2d08c990b821b541b4812e8dab0f3c64c80c525f62812359d179008d09f611c80c1012a09f2357c9b3259e195213ec7930f1a26e42bc827d0b8221bc45e89b11b0e26ea31ec7f512550f565208e5f14ad0ed60628a408183275404a80c104710da6430886e818316ec0cd89a506d2256c4378f6f0182233c3c690cf025e3092060c36912b621c47ba886f0b420ed41ea82d306b203043c6857916020e9c96e86550dd6344c5af43b586d215e497d89d686d31e4c4f342df8af218f449c4239908e025604a878d05bd025604a82df13aa00143c989e7047201340c8857925c621c47ba87d313163e0c43d80f30dd6306435742398f260f640ae85b70322279c2bc800707560ed41b4840f00023fe411c84e90d5f30ac4eb43b58af21acc52f8a6b074e470c32a8a6514d20b4c2c684d30d2615c4207800086d327841da89e885bf02541b489d8823b1b9c16f4095823a02541b4878d13d9047604a86af13fa4abc1e8811d20251abe04a83690d4706444f6469784320d1491b43a182521c9428541c5838a49f204ac0950f1a02541b485bb03460e84357859b0f0a16e43ad815d143a270c1688579074e4b8c32a886f142e21744818c8f13fe1b14392812919bd0e862dd81a30f0a013400888cf0c624a4c50a859d074118c62dc815d0c610e862e088711eea28744e190f5142d)))) (q (q (ReplayFast.packedGroup 6 0xf740f8851303de23fc1458268812b03242cf809501420dc204ac0c1032203242cf80a1018202540708397078e47d44188853040a001c00289df13c24bcc20784b913b5038605089d88193001c4f480a181c2030404a80a10b3e4abc2e0886f10e222f43e98d87239e265a050c301014203840608095255e032446088c90fa61ebc8e791f5132103261e88d87051e21a44cb40a1852e03842cf80c1012a11c41e488cf014217042bc80c9143a1f644e840a1818202540708297079201342db88cf08e2001c002815d0eb20eec874840f1ff21bac2e280a11b0e12e4464825f14210286060809501c211c42cf85c10a9e17140038005142a272448d80a1023a0c4a1e4c471000e001497185c50af21584003800507761b94874429781c2030404a859f000e0f244678471040a0a5a238c86f10f222f43d78d8723ea28521edc68d0b7d0f26170800707920b7a070c0c1012a0f6c0708579000e1ae457c89a081c303040c880e0864f040419343db81c2001c164430183220302070c0e1000e00140608095143e1384418885306010c6e00380050603171452184b9081e28b208ec3df0635038600380c1012a1ae40038a1f14960f0c18040c187b604740038abf01c22af422180c088cf119c2cf857915f2269a233c0071375110e2bc840b8b3e1ea21edc11d000e26ec1e880e1137215e428f9012823b038408e80c10c5e279a08ec0e1023a0f6c72f8a410c5e27ca1edc0070c550dc60608bd913150b7e4fa8a4b188e285a168c007153903262bc8a40800f00440038b0b012a032402685c706e2102c4f984e313d5032620583710af24b8c4388f750ede1bac238866910e61f3c437885d0b360e7432a850107b60b440038b0b012a16e43ba87170eb616ec4fa89bf01920b7c4c643db85a2001c58580950f1a0f6a205c0070f0a27ea1edc5bb097a068a17dc2fb13f50dc63c6800713d90c9e2ba85d3099e110a003c785000d0c6e166827c856315d41cb820507b621c41b588132461043e38b8370819316540ad810f0ab215c426684d70a16047c485831b015633c42a24007800e232c2bc892f114a46a438b88b910a617042ce80c902f6013415884a907861c0c10b8b5885631e3450a40c9800e15e48d488b910a617042ce86f50c5e1e3456a84a9129a0f0c0648aba800f0b84168854716161554003817b0b8e1c5c50682cf078232b4415882f102e1eac193874d023e119c065840b20d5001e00382b1148216744e889e70d1a0abc27d42b1800e085c50682cf078232b44168a41072e16741ed89d10562279a2a3c04d0792292458585470ac605ec38b804d0b721d6c2b285c506d2103c16845658b360b442ca815b0b7621bc439885d0f9e1eac087874d0dd615642b884cd09ae142c08f831b1216104c2a245638aaa01341e48a4913ce0e5c16883c325e6158620783688aab1e3450e454da3aa38aa2a3c78d24c1041e16c81068a8706c4262849e89a3134446f451f8d3226c21dac3b513cd146624e8fe08a270af47d5437986f24b6207ec0fd0c3d13ae3908725170503f607e810115111346390872515090f262cd82050aea1bdc75c8f8a818726045a583c9170502fe3c085308013002425580c3017e154c3d385030db21342254d2e51efe46a2245d03d24090d763b9835c88ef168c2a1445b857a116a11cc57f20a5073638481cc823b0b8411c40ef81de047219bc3b702f205d42c8918f04cd07561e481d486630cdc198446982be253a050c2af0141116e1bf87528863235c06d43cf8856220a1d2c3a52496093c70043a59d8220647804363858214621a5c6570d3a204444b434594861c7c516431b8b1a13fc26b841d12150c4e50284b914010be648e8a38856315342a79220852f1b6c50b428f89d62762146c4910ccd09f62b7869284eb14240ba42358de62a22118c161063505ee2dc8774814b0b0436b4011802216ec0d080a505c20be411c40a5814a0b42070c5bb04e903262ce827d0b8e2b3a052c28d046a03242bc82e1047202942d085c110e23dd407082d306b205ec68988950dd6047c3b3836324d105ee16183590af216842e0886f23921e344388f7513a61e341d38d99149503860648579014a0b8411c80e10f1a0d2a070c57925f60b0c1eb89c10af216842e0886f117a22fc38c88711eea4bec3aa83a725ba0764378866b02f5029611a8d4302b60b8411c82c307ae0eac11882d306b244141478c8f0222344c05291170e0222542bb80e10e223f02147c28f0022268a147c78d019200441d386ae84631e341188011137508c60648579002208c20bdc8bd1ede05641e9876b22de469445f82230242189c39f868b0e5103261478235052e0d64170823905860b4c6a183d70562323c68980a50c1e22543808717023e1c44064804d017605ec2a5902685630a3c14b85a10f260b8411c82b1040a2922158c35905861e343c9886f2392295a14bc78d0f261592147c793002226e2146c5bb0022068213ec59b10f908d600890f8839b044c0e69262840708b430c8677056107261c4837b006507162258f36835f37946df85051ba906162ab9148806700cc93540c996460ecc06482a1054e1a8483887090bf1004600882d0820708d415340219d221414798401185c208e41608021030a240c16980110a020b8411c85bb0346101444a81810205) (ReplayFast.packedGroup 6 0xd742758bb2880714942f7857082d303fc0b443f987361f521f7c6f30afa4aca1edc2050ae10f5e09e81f522490f3e1c6805506110bd63c6819105de0d9c168828f0b5a0dc417a43c98a923ff21ddc6f50a290ebe01e83131fd60aba1d6c03f084d0e8e2d5817c873f11ac8284005800a2a7a1c5c00516e90df6002891286e300141c5436f800a13021b5c005097d0da600288fc86cf0014505434b800a27921a2c00514350c9e0028a3486470014261431b800a2e1a189c005148d0c060028bb685f7001456d42ef800a26da16cc00517350b4600289f8859300145b942bb800a273a158c00514e50abe002899c852f001451f428f800a295212fc005177507c60028a2883130f4c2d6895711821f7c45f817d0e2e0dba04dc18921b6068a01cd2070d620ae401c826b037e0f741be822d240e026c13781f1075a1ef4102896705b6293442f88750f3206642fb85b309ba02862e7857081371a0490b40398572217c042803902b60edc04d8953014100e6903803904c2217c04282b903c2115435a821a8073217c04282b9045a026c13480390165026e334868101360282121cf3101063a42120c7370d55088e1378491054d08163ae875f008d07be1bb914083db0b1c34391e483b30ab4486824b049e37ea040c5a5078e1d5c0ab858500960fdc7b788bd22de32dc45f91a50e56140c2a9808109560d2a0e3cfd122dd06a679386eb10ce2fb47944165a176100a08ed171054904060028a1b139e0abc4f240bf8b6a02fa056c3b720f61be41334053800a014c5294029800a27e40148a52814f317c02340958e420f4c402406d87460fbc7c8854f0485014e4a68a0a807b00145294029980a291a008c72103d900265ca800580220012003c82d1c6d00160d4806d07521d842bd815700a6167c01e80ad012a09cc00389bf000a1afc4fa80a7009a170443788710fa61b740b2802901e603d48e1800913d61074233811d212d029e05681a900a6167c03686bf13ea001c002803d137e0ea43b0857b012a040416185010f72076443886690fa627cc36e8cc50126103c4f7847317c60f3a036c101015a1e4c4fd403d820207bc1028223007a02b408080950f261aa4467806d0482071c3438ac7014e2d92111c1ef02021e4c0568007040a2dda0f7c03d015a040404a87930d52233c0038a77000a09040e3868714b229b4053ccb5014d06a6056803d1319014e0568052820f04fc1ea4009917a3dbc3ab83d3196e45bc8d288bf03520022056c10703de02b2102c095119e0aec1d6864d0f7107be138857b03de167c57c41ef800e295a056c0ad0af2041c20581ee815b041c05641ef807a001c552803d08ca167416840ad807a267a053c15d07ba08b41d688b5072a02b405382d90bee273400f41078f260406930803d800e00140f78101020e0f1c04a84bd007a004454192f3081e1a7a0f7c101020e0f1c2cf8095000e001425e803d00222a0c38389f4820f041c01e80110d45041e003803d002216ec96789a703420044003803d13fa0f4c04a8005097a26fc1eb83af0f260b0c4fd82fb0af20e9c026810713ea07bc43785c083df0a3c81b89ea820f00f40088095000e001425e89bf0f26263c4fd4101807a0044029c00713f900f601e81070b3e0f1c1fc803d020e47d441588bd012a001c00282c905be040402983970b3e463438b83c712824bcc02682e306d1041e00381070d721192083c00700a6295a080c03d00a604042cf83c707b50406003829681930f8c33e81ef1f42203c1ab4053807a014c8fa883110a6171425a8007000a02542cf882f0f560e5c8a886910d060d9c6394053800e001401e83eb0b76014c20781a101920d12029c007000a0eec87486eb00a600f408080c9000e292c35c82048193001c00280c9077643a43758095007a0e5c2ca887110f2204c3d783f104460dac84b9231019a03cc0834101800e2bac9678101056103261dd8007000a43a43758095007a0fac2dd804d04be118434486fd04de18e406481a105be0c6c04a83e3072e21c443c88130f5e0fc41fa822306d60ab433e81ef24620a9415180f30bee0e24801425f87d6097a171c5b7082e0a0a16fc0cb0ec90b26650803c852f292c4658a56844738ac0038a0e81930eec2b94053928a00f614b803d0f26014c0c889b880a700f43c98095000e001425e89d1073e0b0c1eb80c90eae05641e98053141a0b3c45981250fbe1f846bc87bb10361a4411182e30645014e064805300790a5e22180c8851f22f47b78595196e45bc8d288bf0176047c34887170eca24140d681078ce209d2029d11f012900f601e80070ec2369a01ec0071b4e00f41dd8007000a43a404a86890dfa09bc31c80530dd61184064891b13fe0f740f78847142a0a3c026873d212e04ec2db80cb020e0d5a147c7210e9a228445488bd10ba214c3bb92e30b8a128c46e403d819200f41478b812526470a147c0c9000e00141dd90e90dd6246c4ff403d800e16ec3cc8007000a0eec87486eb012a12f4064859f0022097c4238a17009a081484b813b0b6e21cc06587ab0079097e0088007064e0b7a08ec6710bed038686789aa819303240708191000e15e496787a881c3001c50f40c9800e0b2450f40c18d22481a01ec6eb007a489c0f082c107ba0d5c08382ef06ce086a050c22d07ba07c413782bd045a)) (q (ReplayFast.packedGroup 6 0x1dec9738171823e1c5c4aa804c82af28040008f8702b6264c11686cb0b91040e20b8a2c81ff013439085a525220e745154005800a03fc15840ef81de0ef203ac5a508cd01460ff813704020ce403381d103aa3f3c0fe81f702fa11bc294852300ea0e343ac855b06fe15b41c882050c26104420a84190c2e24d40818fcb027e0c4405a8fdb00a2091c4e589d1137e1bec64a4103823e04cc12e85f7012202dc877819303220c441be40a1994e074c2768f7680eb0ce403380751f96055c10081ff02fa11bc0e381370a4614a4050849b080a06645908360814308040ff817d08de04dc03a833900ce04fc8078fcb02ae14a40ea81f703fa3f3c050819f0032162c97b843b06ee040a050cb9102e202d40b7843b03a6063203ac13702fa07fc100846f0a52148c19c81c702ae073403381d51f9e3a9c0fe8075001a060408180a080eb0ce403381d503ee07f409b817d03fe080423785290a46071c0ab81cd1f9e04cc753852b088e09742fb8233032a0d8417082f103ae17ec03a41d7884e3a6c0eb41cd8826162424d832b21ca09720abc339040207fc0be846f038e04dc291852900ce07547e781570826126c0e6813304ba17dc39c41cd8672019c7e580370b2a05d41fe81a0838f0574860815482af00dc10081ff02fa04dc19c806703aa07dc0fe8fcf02ae071c0c8813308de14ac193828f068a0f1c0e6801f05c6251c0ed82bb013e00f2081c47f0cc2040a0e6c28f078e003405682bb013e15520e3c33903420d7c085417d83fe0804115817c8337108c885842082fb4364114817d02c600da0bec13702fa0ce40ab819b03d606540e6419b82fa08a40e8811f0e2e066c194881b105e065471b8a1083370ce4500417d84520ce40338157026e074408f819b0e2e05f456581c7171105f6194881d10361f8c417823f079645bc0be85ab176908fe2028e3715a108a619c806703aa07dc0ab813703a2047c11490c1027e066c00c87170482091452d8a8f047e29ea122c19706c246cc3fd424185f6097c18d823f8b5a32ec81c42299f7e07c20eac1ff02ae04dc100833900ce07448b186450c8607140cd85b70a5a134c20281cd83e2064c5088a2d140228944c983cd04fd066e08f813f01da14b42cc85af05f60c6c81c87e110360b241944157826e0ce40cd81ff02ad066e2da806710fe18f4076813e82af075463c8201026e08fc19c815700ce16d4120819b026606040fe835f048a1cc415382330922007c0e68228854f0f943c082a6848b07c42da83e50f06180c0f58228847f111c115d0d9038908a60f88a111402064c1e084ce83ab04dc0cd818103fa0f942ed8613047d01d611480751cea39546ef81d51d7d01d603a8dc51cca38bc022802506de124c75686210a563b0a03ac075005a009c6de407583761fb47f490cb11121fbc24a8621045601d46ea852b1bc908ae724852b1cb508a67a280db1ce6393c6ec860103ab00b43f48dc28337055c1af878b0341055e202833906c104de3db8137040207fc23781570672074408f878b06020c6c2aa878d0e4a0b64194839d0a9904de10081ff08de055c19c81370e8607fc6f28f3d04023d540fb8d031d85055e10081ff038904de09b8b85177104de3908725171104c64198617031613b423c842282270f8c0eb410b85ea00da07dce5f052d00de01b819a81eb11dc147403783460abc01b84fb04e20b4201bc78d02160eac15780f5006e0b4c1ac9125026e0f3c3c98231007a427c18981310386007a01bc0f5051e15143ab810b07560abc0ab83670aaa0f3423a87610b0a0ea446088c90fa63dd43b38c0d0dd60d7c01b830d05760b3436e8245104d03d61af834b051e11dc461881b11823dd43e988c907a21d5c1d582af02ae13ec2c283a91f0622bc3b380fb01ea0b3416986f10dda209c1b38371045208ac0ea410b87fe1e34147854501e60eac1ec815d055e1e4c01e83af1f061ffc089810b0fa21bac45e847506ce0b4c18582f308ee0d2c1198137003d0ffe3c6828f0a8a03cc157835906ce0dc42aa83cd260506ae1ff81ab094111de6c3829687db01948704317868a0e741b383c107da20b47ba882b10ba068460e81a30a8e0c5c1898c8f0ac20aec8cf832708ee16e43ad86c488ef134c207804d03e204a43928477052d15861a2836707820c5c1898d0b0346323c1ce80af064e16047c8914f0dd619a462c455589f600f42aa81a28a8f0d1414783710a8d15561a285550dd61e141b383c106e215663c2828f0a8a20122aac785051e165c1a283b906e20aec1cc8547a52215162d482968a3f16a4948450b87c617ca281c08f072913ee3c9803c895319f44b1801e857b0af47e241c5a4de07142548dd489d73f6422044e783b23812271c4830bfa0c8c424884d111e222c2f044cf9326289413f8a108983130421144c39322285c84f8a1c898300fc7bb44bf8c9e301a226c4bf089a11246ee44bf9e9a112c6f442c984be1c8c18d40ff81fe0b2204fc399013e0fc212ac3c3044a095429d44b986b61d2225acf251e2a120c70844a98892377a0e2c44f038911c67698edf0a0a3a121d6d18f0622184c1d6438f871e163a235c5a7124908e66cc86f3116e216411c44678e424a42232c4d309b6046a22ac6f50791110e1e284e687930e744af8961079220b220bd0cf0099102e01d884e86bb) (q (ReplayFast.packedGroup 6 0x3061f190b3027202a622390f280a7065402940a3898e009204fcee71b96112c772403d88de071400d402986563ac2012c053068a00940148037013e0a3c1e380a312060c4c0549251007902a601b80250052028c1ef8053068a027c14783c70a8a0b4c1d9815b0eb2319c05486eb019220140268717212e04ec045917706ae0ccc69f40a98146009401b802907661d64633859707be027c147854500a60d141698931257e0aec32f8399252201d438b804d212e04ec2f68c9b03660d5a04fc02500520d6c02981a1006e00a41d9802505a6027c88b912507c2014c4818d47037a150406080a9112a0f5c0808ee88183070c01440a98052009401b815b076643ec3ad80530d2a19f408082371dd20cf448c409f813e1e1401e40a380a6068204fc0370052044418980f3004a0f8402983450aba0fbc45b87170f9e41dc8bb4053806e1e34147819105de00a4012805305ca0d2a029c0370f1a03ec147402580a600f41b380a9068a0f041ce83f1105620bc42e87cf0f56028c04f804d0e4a04a467f81510e9e00948dc850f0aa2143204fc0a900a600f401480c10626028c01b81a10cd20d141b383c1073a0fc44168f750b22323c04f815b09a61ec40448631064e11fc8cf86650c320aea051c0a9068a0d9c1e08053007a0e7401b802901820c4c1f8882d1eea20ac42e8c8f012648ac2a4854b0b020c9c62882bb04ae0d2c01480370742028c0d040c180a600f4054834503e60d9a054c78d013f0a3c036803703220bbc15b836680db01b415d828f00a600f41a2839d0a8a0d9c1e68029006e0c5c0d081012522027c396832701471b54026406d851e014c01e8345073a15141b3892505de304401480370fca0d2c41588bd01e9014e3b085548053040c01b834505a200a40298313028e216c01e85550f0a02a4147834b23ea1eb423b4053806e00a446a83b700da00f40a380530b020c9c0bc810901461d6c1f385b901820d2c11685f722aa05ea060c02900da00f40a380a30b720f9c3ad803700a61604193817901e6040c1a280af05a21bd446a83b7072e056c1e184e1105620b440088131eea20e417582ed208e0d9c1b982cd036a19a41ca826b20da0ab408788aa814700dc014806d007a014c2c0832702f2042408183450a92051c46a82d1072e0a3c2a3807522a2013414b85b702761a64485834a80a701b40a380370b2200f416886f502060d146ce88bb0f5e00dc01483b702b647d440a805309c20a3c079834b0b7205d405181c080db1d643b080370b2200a408183450f0a0ee42aa828f0dd60f1c064804d052e01b42ac8717021501b60148785051e16a43b0855502060d14168839700da4544060834a8217134c46a859102b616dc05483df0276425c29b8571173a023448840c98b4a1c84402402982060d141688397005201340858075051d00a6081834502160a3c01482d1006e0e5c0ad81570ec21d642cb815909a6051c2a285b722a24a442b886910e2e155409d90970a6e0a0c06680cb2176069423080c882b3040c18981a105a2040c1a2839702160a3c1e3802902ae0fc441688130ec215141f192910e2e155409d88eb059a24020abc10302161e620a3c1030341042e08181a100520f9415d8103068a0b4401b83970b72042c15687850d4e1dd401e8ce50e2e1bd413b83130b22055c02692b3028e15242c0836705d20c9c8d1811f05be0e241bd81ad200609d20abc0290576040c1a2810b0f0a00f416885b90eea1c5c2e38367028f0f0416786f50eaa0e5c3a692b311461eac2a78813047a0dd2085c5b90052040c1a282d10f0a1dd401e87170dea22aa014c2bb02060d2c080829700da040c1a2853b105622f46c38029051d01b6081834507860b441cb8bf905dd00a6081834505a214ec4168f7507861e1401e80290216013410b83670dea01b2085c785007a0b44081834504aa19ac336853b105e1eac415881710020f0c1b482250dea117c3a8874d0c421c5c38d85e5192243f43488289216a013c0ee41038f1a0a3c081834b006e03ee0c880fb05dd040e3c6828f021600dc0c8911f05dd02562d3809481ff0ecc0a3404b9e163c4c2258dce8037006c0258a10810304ec84b893312f648d2025c79703e1006e00d878b03e1006e51681d501fe0f1c0f8801b138a288c2d4877b117a012c4c981cd01fe271451187d913b6076c592815713de0b940e3401b84521c5c0ea80ff078e1d5c0f889c5144626b42d4801b02b2276c08189930b0a012c04081671ede22f40268a01196e45bc3be85af017612ac08f86911f42154c86c920e820707544d6877302ae27bc0cf810282af03fc0ea81db164a07c44438157144908a60f88a23032603fc4e281d50fb2276c2d48717132618a418f8a010c1e27ba0eac1db1455067e280819e82e30d6c17b40ff83b607c4515839d01fe0c7c42d8993144a07340abc3c725ca20ac45e85ad0b0622fc0b8896081ff076c515839d04760fac07f81d5135a16b44928a0102ae276c72f8a2283ab076c51583c703e20fac0ea899311c2133a07fc1db01fd07f603a804c83b71e440f841d7883a09720eac19303e107360c989ac838f45b4500419f83e20f1c1ce83f1105649442c583b302b6000402685af033e2b64088853909a618220cfc17d1449055e18a89c513de055c508417d8b5a0f4c7b788bd22de) (ReplayFast.packedGroup 6 0x6411987c10bbe11140368c8f033101b68e383e50466177c02080190f82009430d8427039e04fc4aa871700da1a140528a0d140626a42de89ea814b250c4fe8325134d01f601280170c360104843805502aa02a40228049084e01ac00f84d7236a15c2024c64500d6127424684990e72009407d801e808b186c02081fb02aa07d486c80a9019a0a6c14a80450092009484380170f2e063c0cc809f039e0edc1364049808a015430d804103f605540fa90d903ee033414d829508a61914024806b009e0bcc0e78261167a1be408a404580aa01040fd815503ea43640f080cd17fa011403e849b0a4623da03ec04121b2103c30d81fb03ea02a4066829b052a01ac7f08025003e1e44052901924024814182870e808b015430d804103f605540fa90d903ee02a40f080cd17fa0a6c14a827308a2114c2238645009201ac2138025210e029435084452032135474d84690ae2073c00f813f1f3208ec03e81771dd20acc406884d100e3adc06b8f1301ce391402280c681cf36b42718dd081af12d41918486819b114436840a9a1b211440fa81fb01ce0a743688645106e02a48c7849901ce0a4c14c80550082055486c845303ee186c3228049019a04042af80d70206073c1318a3c82070b5417991a68203126424680550ae2136433d8be305e6013a07dc445002e10ea073c0a9231e07dc02a804102aa191430d87f501ce02ac07d848d0202149c06a85b7188a15c419081ce8203191441b40fb8c364364054918f01ce02ac22884530c8a20dc3fa864500d6441c07ac1851ac6127c298847917e1039e3fa864501ce04d441b40e780820554054918f00aa4364228864500d6007c04280ab21ca20dc066c5230a520caa055c589004902a605484ef01920154020815521b2114430d81f503f602ac14e829905260bcc0e780cd01af0554035801f011a009400b8570819b039c11386d0815701ac02a804102aa032405484fd21b2114c0fb81fb01a619140358445011a149c0d440a9a1b2114c0fb86450092013c02a804102aa191486c8453019201ac0c080ab015103262c380248163098c19f40a989fe464c05440ab89a620da054cfdd09d9027e1d982f302e9005e322806b002d01b64d589ed143e23644ff40698ad6159c293852306ad019e8df8440809f252c744404b8ace136c386801e806f10ac00d402780220132002c49d0009002633f804b03610016013801b098a001403387b700120644161804f00ca32cc9644009800a019c3db802700360f8c01b85b300da00240c783ed0a26104c856400987c60024034888121c20af2036c193006f0014033803700d9019e013801b098a0f8c03382c10ca61b44029809f097a165416f80ab0daa17cc1b0816f053a064c15487710f31027e00280530346009c00d858902ba027c0a0848f0a4d027e21b85b702ba162429e853f0076242c208848f0a460f6a033c4c518f1013e8709069088900de2dc840d0ee90016013801b098a0b043298c790da21a940028037004a16dc29e818107a900de2db802700360b041f1815d031e04e40998509006e1624208848f0226012e1029228805f14f401240058582009c00d84c50ca61b4401280050b661a9432982c1098a0f8c0ae818f032617540178411007a2dfc24d811309ba3e02002c0270036131400280250582194c63c86d1009a1d0c139829d0096013c28285d503023a22027c5d51e15012e0018f291da217f49828f10800b012c16080270036131432986d10d4a1a8463c800506c21c9c2c992950b66064c017c3e30012063c14e802f19a2086a004cca50c0a02c2002c743032a06443c9835f108a002408c838b000a39fa025c027081e006a021c883008637f41258e16808709241278eae80671c540d84027804a1754012804b098e06541f183610f2216cc3c582c1008603342238181004e013c7f190d9217613ac320838906f6255429f92530bee070c019821a809f0f8c29983d51eb214bc352863503ca494c26d82a3038a07242fb4027808600940c084c70326012c0ca83e306c20b840ae82030f160b04066844704e610fc0268743009e0854100820d0d821ad443581af08e217fc01390c3074a06dc3f380d723ee302479d404f888e43cc0e2404b8096010c06680a88097028c1608043004a013c2ea804a809f03342238fe30909010e029809f088e0b04239804d09020f8c0ae8273004a1e2c2d984c703261d0c008818f194a0514302804300f6032407a8361040602c4033810105420dec07d842f009e3b5a080c44721c604da033cf351dfa113410081008087027c1f180250b66063c30282c1028a3294026878b00221d0c0c984c7088e11cc24082730086016c03380c905420d841bd822d016203d407d81011df903ee07d8dd71b66129403f836a82033cd476d8e1f085610b48ae40fb888e112c2278f411e7a0834898881f062103d67268e53089636e2064c09f088e0f8c012878b0b66131c3a18011031e3c6c6e9808308963c4204fc2c1013e03060c98024813f03041f190b30272111c01b90f3098e16240ca8b2307c642cc09c844708da04cc08f85b702ba03243288113040a13642b8847b003e07b404f849b083a037c19581d91312270c1fc89ca81830304029836081830f8c8598139088e11b436a80370182032410086b50549032626385d50389))))) (q (q (q (ReplayFast.packedGroup 6 0x55c1db86f9023a05641b0804e82b307840a181e503f2063414584dd05ba4444078411d804a1e4408e812d83ca0ae4145818d03f6254c012826f0ba21b4208ec4dd05ba1ba409680f080bf00943c58346809f4444027401180220132018c025047a055c1b08031047e0ae41db8193023a1b0402f411d804a08f40bd803102ae0d8402782b9076e4bdc5eb811c80cb00942d7858b02b62214032857081a31194298405fa2223e72018c17b05720094018823d076e08b40c980d102f23e740c6914304160a841f2815900be43820bcc6b101a300941db822d03260a941519143070e4bdc2e5805901a235f47ee815b080100c6012823d04820edc11681930b16056c2d7817900621194297853100be1fe460a82b904ce3e7402a86b10ae23f741524179857200941db92f70326162c8a181790b5e08f4120822d02b60a94150901f07020e1c1f28c150ae2017c26c8fa50a65090601283b7045a064c0a181af202e0ae42d780e5201e4bdc15282a1070e249a0acc04d02861d0c0ac401180220fec746423f8572087a11ec0fb097a00e2022c0250baa011401242179b9a043c77641d184361fd401e41978016213a032c0651fb906563098c288313136c442416f800e17c407b4167a51a308492641058d6a1b041b684be81f3074460040f7804a03dc50980f90f1e28e207cc195135e041451b80f9056e280a07cc0cd13e203dc5098157132a065407c89ae820b0b2c07bc21701ee26540ca89af073600948f8882b105a05f43e9829081ef009407b8a39020a1e4451b4105832a26bc1e2802524a2257c0b38a3081ef03344f880250766162c0ad8195135e0f143ad85b102de280c16983e10f0e28dc6349251009a28c42698048819b065c5098195135e0094066899501ee28c40c48a3902de280c3c38a3718d211541d8804c81ef065c5098195088626ba066c195135e065c50983c5004a0c6451b80cd146204143c38a38819b00940ca89af032e284c1e28319146e03dc415817d019a28e20cbc025032e26541388795146d06560ca8217817e28e20cac0fb004a06545098193132a28dc2c283c7073600941aa827f0cb203cc51886eb1eee07f20b7c0cd146e0e740b7846b009905be0668a37078200949288a31024a0f2422a86eb12ca27c20a3d18522550256135800680a71bd401280bf143e02547eb8053135502fe3c5802480a7064c4c84007828e270c029804d004a08f44e98787047e134c01285390f0e48fc4e880071346257c4158f6f1392347c2d589c112c2260c08f80be800f00940c9821702de262400389c0847f48fc4e889cb1b3222ec3d781f310b647c44e089bf0c66268a11ec14713860f1c012823d134603ec4e8925112be059c4e5423d804a08f43c889d0847b051c4e183c7004a014c026839d24a20fc44e5816f105906260b391f4828f009411f8189139600940cb814683130094029804d047a00941208025032e06244c440538486270c012878f13a6014c86789a280a7090c02989c2848700943c589d3232a231c3f18243259a268a121c025032613c44c442418f1e274a11fc79513a108f60ca89a28473052c6fc422b946e267c04c89d08453093c6d4422781960aaa112c4cd0a0d07d65f49275185101260e4804883e3162487241dd9d3e40fa0edc2531b55075608481d483b3170c20081c58bce0714009844083ab39d40a58e9283a335740848d7482d33dd48cf8168839b103c5d341cb9bc2043c79c41c98a0615c20e3cb1904722c6a0e2c5e9083611fa0e1c39b073226220e0ce211ea2120c7a241b79bb2132c6f041b586ee44720d9c4a3094a391a053c28b014d06c62698100835f03b480b41ada1523dda010c0211e95068e04280d3000a03420d0ce4f1c92042c72a41499eee0524259419f82f63a8a0c8c5d70049062e2d78ff882f717540124175801610920b7c19302d3255c4c4416782fa20aa0b1c5a9081105667448f0b0a0a3c8a0a8c15113cd055e0cb802482ab1e5c012415193c2262c4ee81691379051e84f8988828b0ea41d389888273175c2ea8242826f12cc31d818a82532a649288a9a8233161c28b408f8b5e023c7ac4113888e192a039c4470865006e039801a80e301c400d410f8896006a085c44900350426227801a813f056c04f410387be12a2080c391071d03f60b180fc81872d0c06140fb8f220092073c37f079d035e306839e819b1e1c01240b183de072a054c585050102962d68362814302341a0408f8b5e25547bb86410882002c098406d876a26e2035d0d709a62df2024c8e50ae101162eb803c808332c41b040178c8a186c02081fb02aa07d402a90d908a20124368806b01520094843801708a601143fa80a1084e01b432e8047088a11fc2f68735011e1c048dd80b1039d01b603685708143421c222807d008e11e421d801f046e14641b6407d8bda1cd481e91bb08f61c42024c64500fa0094022804880fb01f401280170c360104843805502aa436422880450fea02a4322806b08f2196c33191d3093e111426d909704b214245f184e9033101f601280170c3601048438155008a191403584270092474c036c4d3088901263c586ac808b01143588055008205540548045009219140358025002e01b413280b7113e0284222406d8c36010402a81f501520114024842703c2191403581d100fa) (ReplayFast.packedGroup 6 0x6568c7819504d50a5e253807e852300d489b4229802e00f207cc17d01f100de026803700fd076e00d8431021e08a412581da845308a40cf428f878e4942146d16100fd0a260f2804f254a0612143ceef1c7a129477b428187ea3dfc431427f8156011c23c8542825304a477f4279840a10440004275818229d2094cdcd02123bd2051c48d0da101fe0aa8a1500fe055407d80bf014601340608a4300ea13c41ce8a9a814701340518bad219e2b52051c0a317a231a457440a3a19e01d41ce8ae680ff02fc07d8155014609d403f817b0182056409484d304ea02fc07d808104fe29041e3839d07e209e4416427f97a212ec54e8b9301523e9a094c275017e03ec14080c102522f445e7909f153904a607d80c1078e04a413f8a3a850302fc07d81550147290c05189b084eb055450a407f81f6290405f8a43073a0f1c1f8882d00fe030413a8279847e265a13ac3c724a228ea03fc0fb02aa028c1e39251073a0fc441680fb02aa26cc11f8a5d081e01fa137cff10435031e0d380c705f1098626c826084db06dc04b83f084cb05e4132418d95c619bc55a40d981b200f2083c18d020d095e01d918684a301dc01e42499be238fc1248be31c6508e62538e408423128c2578e4283e749444d941df8656109a0a8ca1701ee001c0a88a49069e26620ecc5850b022a5a0e5cdf7047236ba0e2c0c9015106ee9288a4a834f03dc018c031138506967f88095874a02520cdce1b1c2a043c6d7418b8156127a0bec40b007905d638e9250829726cc4dc81f31355050e4d592ff141103760dd8ff30225031e0e1807481470f4c50a8a41073a49448f88a3b012f05f4415407f95aa2b7457383c7073a160492883f1136620b47ba88351b3a2b14375824080e322ec3d7895e80cf05940c740438cba1a3a00ec3610e6a12fa001c1911e8e000c0e5401b8036064400e810f02f63d1a00dc0030322006c799402384d6010c003401d800606446ed801b82f6072a001c07f003601c403380a321b23b8404b8f5121362c1c74b8003003a1fc47f480c7031a14440bc814b0936037c73d8e271d8a18b401185fb0bce06ec22082e11211031e7a8909b1d2e052427a814b1cf5028e86c807f003601c404b863725de3f8c85d800b252e05e40c58489091e1ad476e8e571eae3d1c9868e2280ff006c038809712fa06340ba819b001a002c22081a50bce107c276824280e33614306825080cf006c6f3860d0c6e019c06e842280cf18dc3068c0b012e4bbc7f190d92176002c6e48db7084a062c244848f1bb636c435a807f0bc637aa00dc01b1bc201c40bc897700e205e406f8dc70c0214746e0851b000614440c68c0b012e126c6d890d90056372400e87f11fd206ec170874b1bda43b40334071829213cc6f68b0708b1006e0bd8071003604247a380c7031a35ec04b80a302ea066c73b800d0016052c0d281431fea3a520bac1d92041028e08480a31e8d031e4568edd0c4a020c4be82091d6a3a5424b8e571eae388c143807f018d052621f843d0bce05d2074c4d301d104c610b8ef480c3063406484d30ae202340308711026220240a4412392f608f2090cdc5021e3ab2063c0c70242048c39d40c7834e1e943d087f70f8a077c09280c6838309e43a34053943a014c4f641b7934a27644f3867913c1065e93683608217042c0c8817b09620362085c6c10962011207cc19102f603dc7f88197008a07040e281b7021603e20e2ce1b1e8e036c129809504223c4a0dbce15021638820cbcbe91fe206440bd81b7032e386c06d8f4704a6001c13582131e25065e0e5810f0906385207cc4831e71036606c81971fc5036606c897d0002134c0c680c901f215c40e284230b86002c12b40d9a02a107c06c84210bce037401e4265831a0b12131cbbd04890986023826f0519097e0c685250c2a0c3c8c781611ff5095e064811901f200344b4422184ae073c10fc2c7002d058605581611f3507ce0f989a8802f087c00b822084af087411082c10fe906267a98f4902163cea012c189004907c60f8802482d305a40124137826e009212ad2fd004904e609c8024848b22140124119823200920c5c18b004905260a48024835b06b4012408f811e00920bec17d0049066e0cd802484871304012424192ca009211fc957004908f64aa8024845b2c8401241eb870a00920f2c1eb0049078e7bb802483274bdc012418d8b5e00920bcc539004905962d9802482b3173c01241438b9a0092096c5cb004904762c5802482370094388818881a31bbc24540998c6e059202fc4a31e09013e44c8024806302644c84011804a00c42c5894703c2078c3c584bd002216bc027907f0bea1d7402f80d10a7211a408d40d1804a00c40f181e103260044027878b20fe017c7e584d90572251c44280d1002e02b2068c02500620784008804f0f1641fc3ae85f50b5e12f42c5846880bf00943ae85f50b5e12f41db858b25ee11a437c404f804a00442d784bd0062078c0f08947076e064c027805f25ee1be426d852d01a200940f282b9051624d449390d9099231da068c025076e4bdc37c85af0b1617d43ae846880bf00942d78fcb01a1013e01280110f2200c40f18947076e14e4096870f240a1be408d92f6802300943c5803103c20edc0c9805f009e24b40fb81430021013e012803100be064c0f0814303c6)) (q (ReplayFast.packedGroup 6 0x139a009c4070026000c0cc4015880e0b1c0634013825a0b040c8807f0026013405f817b0d7a1b3c00a804503122a8c01a81a1207e129c0c7802107be1d0a00ac6bd02f602fc009807f1d8e082415483df002a009c7ad84a71cb500560c880271e95004e096807f0182101c36182c1002a03240bc84d304ca25fc05f80130ada020408e80c30a62023c38b80f301f6101c16382ad000e008c8978a1f132228746ca81c51181008e415882d117a1f4c6ca8a571f06268200ac07f0582101c163800b017e001c4f086d3142d004e0c881790d9e0362005c01309be4a5c0058fe30026000c03d811f02aa06640c0807f002a05ec01b86b5025604e200ac12d09be004c80a9297254a055436181ed01ae037c3278651040a064401980150426001c0ed8022802b04b426f8013202a000c94b807b02aa066409d801501f6193c32882050d8600cc01f800b001e064412f817b051100560aa8361002901ee0aa84df00264054952807b01b7064423c8675031501ee096800303321b0c26f8013252e00fc95280df202a193c3288205097e01ec16b80db06120c3c1bb86df031e0cac8d6817b0582025206dc0130426137c00992a501be1b040bd809480f704b400984bf0006066436184df254a037c80a864f0ca2081400a821304020d841ef82db06ae1b8c0bd832b0129005626f8013252e00fc06b800303220b9c7358dbb021e39b2009c12d0006137c009814701be14d44668035207e109403d90af0bce17a40aa801503320a4448580670d5a0f7c9368361021502f611582f9051e069a009c04521b2137c06f80bd043a052410d80130bce109401d82c703221b240bd801b024e036c70d8253000d049e26f804521b2037c05e821d0292004c10d86c9003605ec35e85e7084a00ec09381091d7e38840dc8f52824f137c06f8dc51b5e06e46f140138006066426f80df088242ec009800b230a425c41981970be5000e07d8002824705dc11c40718ad201c2090c0c917a5023e0bc808e80c30f74030411d89a6059208dc123010504660c881f480d315a4034410d8582088a055c0ab0a85042e0c881b281f3006408d408182f2020204fc11d013d00be017916281eb194c42540ef87c6089a052c2c70d3502660c886d0810705e412a40718ad603ba034c55700d101860f083b3027a0d6c1698231021a1c42001c1570182000c05f803980720f4c1e28a1e807326ac1e389ba8007018401c8157000601ae05f8a1e8007018401c8003017e295a001c0610072000c038855d017e292a030c00302ae03044dc81f3135500e600181570182018400e815f036d007615b806b13fe007401c800680d70adc0358a49141a110c17289fa80d70b041ce92511126078450340618006055c060815f036e12f400382c10b5a1dcc15b801d247e224c94881e1044a4944506401d943a285c4ff83a71b320294458400382f6000c0ab80c101f602fc00e804d006e01846ea81dd1d1e049c4d582b3137501860018191003a23340eb401d803a134c030816b00760462030c01d04ca064406c801d01f619440418242803b04b40c8815b023a134c4bf82650002000c0ab848d0836107424d80f5191e0d846e74003825a04740ad800309a625fc07c848d025a01bc001806102b6000407c90d902f20474269897f08f202fc0ab80c10216194435a86cf1fc645fc03580991336023c10783e9022205b413e801d04763b3478f91f31dd1042e096819109a605e40ab815b0836107424d80f5191e0d8411040f980de000c0bc819101b201bc001806101f619441218257010704b40bc8c8f0fb601aa030c19102f2011432786510d6a1b3c360806102fa0692030c12d02f20954269804f032200040ab80c102b6107424d80f500c2323c1b081b2800701bc0608191006e05ec04180451e621ad436786c1042e3cec00180a3052e39244da80071e16092c106812081470114360819101f1020e0bd80bf01f601340378157115a020c085800301464bbc13740a381ee0ab416380070cde287443b8a56810704b40c8817b000202fc07d804d02ae03040ad92ef01063ad40ea80f30222100402980a318fa0ab44dd84f7134d075603781d514a10ae668d89ba851b0e741468a4a837706ec52b40318062001a159c95913710ac63648016806303dc11582f9095a00c2157c22b05f20514155c5a92522130a154c0830412019a153d18f012909862b38260854b37fc06d4225940e1c8c52540ff823a03fa0e6c1cd176102a607d8991143e276450e84c307a2064406482a5009a16943e68fed0e42192446088c3007a02a47da842904490a9611f88c11b0e01fa0ebcdd900fe3ad41048de3094e36d20b2c16502c2075a136cd87157109165718097174d06764f489bb143e067400340c5818a26aa0bfc9d9073a1c7413689a4818b03144ec40978b5605fc1fa812f012e08e606281b68423139c003415d8ada15bc2b3849b016a00ec30541299706049456b402982ca057401f8129109e4bbc31b92970c1a134c1028029093602541068ee88253064409441c780f201dc00f415f9cbe01fa07ac0ab21ca127c38880f50e7a46ea068c15f05161a0433b80d081d303a412240e7838e2c72072c4d301f602fc00c80e5026a103c5e980e7080506ce03f81b31e12084478b41b3836608e478641c9865e072206ec60101b9) (q (ReplayFast.packedGroup 6 0x81422e843718c1002e07d8155017e04bc036869902fd002609680010ca6001434880990c26000c06081550d8605ec0ac80fb0322444401f816d001600b401b8427091a002421b802f007614cc38b8045052e048c9268ef4808b055405f819102ce38e42518e3a806f04b430981550d86056407d8001081e134c0b9402d825a000432980990c26056407a82670362109a005c0010ca6001434880990006002c01b802c801700fc0bd923705fa013a002c00302f600040028077001601141058be300a208b4027c04f1c890146096805502aa1b0c0ac815d087615c428484d3231d013e00080bf018204bc2d4817b01f605543298307022206a4091871702850116000800508ae0112025c17b017e04fc2f591ba808b04b40058001000a01dc03c80030a0205ec3298191007614bc0418533004a159c26c80230a1202ac30e863b0c860a940228a8100ae01cc41e883b21fa222c604827b094a39743008112808b00043298f3f1c963bcc76a81c11c3100ee09680010ca605ec0c8807700f2055436181590076103c2088045026a1c44858807d0a1207c413f86b10c210116096800100ee01e4060817b01f6055432980bf027e06bc31e80190a5a086489a87fb06c100ee000865300ee01e40608155004607948588f5f027e3f2c1b080b50459002e0968001000a01dc03c8003018205543618159017e06441db800b0076029405680ed01d604d408083e904d20124358845d08ae354201dc005006f04b40ac8003000201e403b80550042159c0de820b00160edc0aa86c302f6115c8908343006e463c02480e5069100de096800302aa1b0c057896b065600da005c12d000201dc03c800302f6056400580550042159c74c4021825a10ec181400b825a0edc000807700f205ec0ac80a5015a006426d8025020210dc13491b501a10016096800302f605640008653032200bc01e8439002e00141db8021005a029410d81d106760cb44798bdf21ae02c4068800b032500b60968003076e0084000865302f6064401e80170872055436181bf03ee186c0208bdf0662012c2984021825a0004329817b032200f400b81550d8605642918051043647ec0208055066a072438840058006030407d8005004248fc57b402182aa02fc0ce400582aa02fc0ce89ab018a3b8a001c12d02aa1b0c0bd80010ca602fc0c88199212e008401d807f000600f400b8361008a074402a82fd037a016424d8035093a148c04c8691000a2bdc054400582f6055405f928d2485000e096800102aa06640bd8653004200ec361815901f6001405b80b323fe022401683e30006011422d82030ae2081c29281a8805b04b40108191000200ec00280b30112115c0aa819900fe425c3618159017e008c26981e50ae22ffc22e8392804702fc21391e702310016000807708ae05540cc817b0ca6008401d807f212e03ec05f8005081e1274061809904c62ffc89f8f5d030604cc12e90ef009e499412c808700e20b840d480350002194c04c869101f6055405f820b00464a342d4877d15ee001c45e899101c62872011c0010ca606440cf8023005a0a1c00080dd0c461894764402382f6399a010c12d000205540cc802300ee01e4010804b02f603ec22b852d0a5e04cc12c907b032a3e3c08a81208047425c0bd81550002194c0c8803d002e0d8401180590436014400181d080b30bfc17e81e3231d01160bd819107c6000c2f9805121fd008e09681910002194c01781550d8602fc20980db04f210440198047013207c4285913e804304b40aa8199212e1b0c0bd815901f6000403c80210046115c20780370d621234004925302160d841058045017203a2022d26d24c602442f9403782f6000432980bf032202640c58bff224100a607d81551439008e010800102aa066484b817b01f6194c05f802301321adc49b87410a7e071c014809108fa49da01ac0fb02aa4ac40a281c3151500a611b8613008d008e096800100f2425c0aa86c302f6056405f8bff0a7e071c011809107120dec11b83830722012435684d30bce109a011c17b000202fc23e9121086e1ab2010c00100f205540cc83e30be608cc8e382a10d6207fc0fc8210803713c452b4013817e031a005c435075a401a001c12d105100060aa817b0006066401083df005200040118044800304b401080290036159c00586c3000606640008081006e0f7c00986c1006a058423c841d093612fc33e809505b608340fd834c806b3c2c10a80a28053002c001819901020f7c154401b8016000c0cc808107be0aa4096800b01921b0c4bf84d5000606641ef801b004743cc02c805b00cd006e0098191008a194432786c10d6a041400d80a7019e001c098824f0335008609680bf001600040018199002605ec01085eb0e8609940118f59008a04743608ff125860252011c12d00021b0c00580c9017e00843a184d30ae209942f5871702f603ec001819900262234320811b2366019c0f1824303d6123c1df83e303de00a400d928d000e01fc12685a91b2a4a444608991047e2872010c12d001605ec0008003033200840f287c9047a3f8c13280130322047400b805104dd008605f817b006e009c79e900103224bbc6f28f4b02123d52005c0bf001603ec5248003133209c44fa8585142e004c525828d19ee245c50380930cd205c41ad800701be) (ReplayFast.packedGroup 6 0x3ec0aa919f01ee002c261400d8052001603f800501f602fc52b8003055a0fd441588bd000a0b0407d8d8713cd0016096839d00060b0416382ad01f6055400080bf07ea20b47ba800500fe003400782830e2e002c28f8245012e063444d400f80fe0ab416080fb02aa02fc04b8016801b000c03f86c9058200440c880190016003484b910703e2003a00cc0c100060ab41fa882d1eea1f4c16380fb02dd001600182ad07ea20b41ce82c7017e047c00280c10302425c03f800d047e05a40058a7d22c22a5a006c0bf02aa0b0406180fb03760ab41fa839d105622f416080190a3d001600182ad07ea20ac45e8f6f0582000405f871d00fe0e8c0028017001a3e442c0840f05820b1c05f826d0319005e05f8175136500363758003055a0fd441787cf03c603cc0a7400582aa066400182ad07ea20b47ba8001208e0a0444d86eb1366090420780cd1585000e0018005110204b400b80c1001a134c002800302f6000404182830282019200bc12d001a134c002800302aa1b0c00080bf033206040418283086e05043a0809b081e17d4909400d8002005c22b800c803b02fc07d8a4b04ee295a006c12d0002005c03c806f003a000c0088005001a068c440807f017605ec07d81550ca602fc131802507aa14cc04c801f0c3a494c32187170116008434b8219005a066404f822d077e03cc011807f01f605542d48c21028500b606080cb005a05ec0aa80bf00574a34774402180fe02ec0bd8155017e0d8410582e100560354060802d251a0084705402d806a055407d82aa8057082c0aa836100de01fc0778f73077e49b407980231b2a418c461402381f6055405f802313662bbc9288ad6804702fc0a68125141d008600086530132067c01580dd1dde017c7dd4017825a00740018011000a00340d1888102aa1b0c0bd80010ca602fc0c8802f007a005c209827908220d84019827f013207c40c2913f05ae0a7c231801f05e203c200ec00d0006004400281a301b622040bd81550002194c05f80f50c7e098c2ec8041043d00360028003110200440bd800d235a2adc01d40199b0e0172006c003000a22040bd800d053a00e4131400d800a000c44081550d8605ec07d80010ca602fc04c8037086e046415880390c26329c1b082930532081418e82f1045a00c40e5400982f63892002c02d00060014004800f001a021400e81e9004200640088fe701aa008c060803f09b2148402180450516231413581f706f1011607d8155017e02f40a84043800a000c007800d005a0024042801d03d20084011803f0a42006406a80c1022e3f9c0bd81cb03fe31141238df4807f04b40018005001e0064016800d01aa030408b8fe70012021400e81e900420554361817b02b203ec05f85710a620e341bf80551a020cec1848151048e02f46fa402d80060014004801d03d200b2010c12d02aa1b0c0bd8159000201f4055401d8006001406a8003000a003c042800d0012007426984d9004200ee0118039896e0002011c17b0002194c0c88023007900de0bd80010ca6064408c803c80430004329819103e202ac358825a803b04b40608003000a003c00c800d030e060409e811500fe021400481550d8605ec0ac80fb000202fc2b8852f0a621d7468084370e2e06b405582af0f65003e00880d28013004404680d2800b000c00881e1001202340078005003d003e09680090ace07841ee800302f6000400780f9026a10dc29880a10e6a11e420880468017103c0004009825a07840bd81590002002400780f9087601548f4400983c20f740088005003e08cc15186b10d4a000c042819103e205ec01682a6800b0004329800d00f232fa001c12d00220554361817b02b200043298191000a002c00183dd03c202741c48391046615c421d806912e6007a001c00516460024358800b006e000420880051646002c01680090d22000c06080fb02aa02fc01c814b003a00840dd8128806f04b40aa86c302b209841ed402d825a055436181590002105426983da801704b400280090d42000c060801102f605640aa80010ca6159c2b6802d006e002c23f8469001a04fc025853108ae109c00b813702220d8201bc12d0ada159c002800900060554361815901f6000403083dd03c202740da83890092103c38785ed056900b6096856d0ace0014001817b0002194c890852f005a018442f8be3216100b6096856d000a00243508b2300060304008817b02b202fc0058469020d00460bd80010ca6064421c8250801700140018765097a00240058010804303ec0aa80bf0072052c6bc81bb143d00460aa80010ca63e64209841101fe073c901400b8eca12f42b686b102aa0a6c14a82bf06c23e645f182108013001400180010ca602640968b2302aa1b0c0ac8613040a00cc004857109a613642138ca7021a00fc1bb8192801303ec0e98043063a0042002c07f025a001434880010ca6026430980030182002c016800902aa1b0c0ac80fb004200cc01b857109a613646539265051608b48358249000d00de30981d3236a010c1178336804304b400286910002194c04c861300060304005802d00120554361817b01f6064421b89730042159c89081d303be08b409040218002194c0c8802f00ee05ec21b8973000a1a4404c861300060304005802d02b20084722804503fe4452016c0010322)))) (q (q (ReplayFast.packedGroup 4 0x3ec0aa8a1d000e000c02680fb02aa0034002872f00a5001600382c70002003407a869109020014139800302f6055432980bf0322003c0de8011075205c45f280c306ba0744460877900de054c0e64011801a05540008011081e08d2008c003009a00140aa80bf0a2a2a32007c005000601340aa80bf001e2a341dd8a6e801f003407d81550002103c14280fd0ffd00360028003009a055400783bb13da000c0268005001e3ecc460800d000e0b1c0aa81bd17ca2642007c15500d500360aa80bf143e001c1db80c1058e0014001804d02aa3ecc1e890cf077623044618ad315823dd440d87ab0b0206f4006866904d2363411785dd097206ac564400d8182001c1638003009a055400086530ed21d8c1b286eb0942079c1ad8ac8800f0014001804d01f6055400080bf000e2c7c58e8fb3219e230455487d3018200d44c480e709f2103c0094007800a000c02680fb02aa000405f8a1f143a0f4407084e5018203dc20784c2800b000c02681550d8603ec00080bf13b2287c50e80e100a603041f189910986080c207800707ee03da001c15500060b0400289d9001a030403f800500060b0416382ad02aa02fc00380c502c6287a006c00502aa02fc007800d143d003e0028003058205544ec400d80060b1c003807f1b0e23047ba800d000a) (ReplayFast.packedGroup 3 0x3ec05f81ba802f0b04156800d000a001c1ce8003009a02fc060871d07e620ac7b7879b1375002605f81550582030c0018743058e001c002804d03b2005405b92d509a20022006c005000e0e74006401182f6000432981910451003e0028007073a000c0268075000a001c1ce8003009a02fc68d800f018226ea007c00f017e27f2007c007017e0d42003c0fb017e295c00380050006013407d8c4709e2433c13a8ac6800f001c001804d01f6003c4cf90cf018226e2007c0050006013407d80bf154a03045778c7d078a1e6c68d80f30fc20d9430384b910360d4a006c00303f9001e0028003009a03ec05f801a800b)) (q (ReplayFast.packedGroup 2 0x3c00380bf002605c44d04013800a003c0de8009001a001c1ce80bf00260fc4031882c8027055436180bf077e080c061400b800601340aa80b70026003c001817b017e383c1ad8743004e3892004c00d001e000c026817b017e0b1c00b800b002a02dc707835b0011002e1608005017e19cc002800b001a) (q (ReplayFast.packedGroup 1 0x1c1ce8003000202fc207802700390026009815503320024006800f02f602fc1ad82d30056000400880791e56000c32981e1020608cc4284013801a) (ReplayFast.packedGroup 0 0x4060800d000a001c1ce8003009a02fc15c40018012004c005800d000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33021 : (runProg 6 (evenMask 217) (s33021,get4 s33021 0) p33021).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1_H3_R1.H2 := by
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
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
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
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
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
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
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
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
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
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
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
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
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
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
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
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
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
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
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
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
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
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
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
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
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
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4017 := (m.poolC true [7, 38] [16] 0 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [12, 60] 0 1 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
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
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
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
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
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
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6187 := (m.poolC false [9, 23] [60] 0 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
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
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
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
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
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
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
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
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6601 := (m.poolC false [39, 43] [12] 0 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6603 := (m.poolC false [39, 43] [60] 0 0 (by decide))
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
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h8 h12 h28 h44 h60 h64 h72 h76 h80 h84 h98 h103 h120 h124 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u34 := (R u98 Z1712 98)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have good : Claims4 f s33021 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3536,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u84 Z1024 84),(R (R Z4839 u8 8) u72 72),(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨(R u80 Z1649 80),(R Z6002 u44 44),(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R u49 Z2526 49),(R Z6952 u44 44),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u1 Z207 1),Z3771,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1161,Z5132,Z1161,Z1161⟩,⟨Z1924,Z6186,Z1924,Z1924⟩,⟨(R u120 Z2773 120),Z7312,(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨(R u12 Z475 12),(R (R Z4031 u8 8) u72 72),(R u12 Z475 12),(R u12 Z475 12)⟩,⟨Z1349,Z5430,Z1349,Z1349⟩,⟨Z2189,Z6444,Z2189,Z2189⟩,⟨Z2982,(R Z7668 u44 44),Z2982,Z2982⟩⟩,⟨⟨(R u80 Z755 80),Z4670,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u93 Z1489 93),Z5661,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2337 45),(R Z6644 u44 44),(R u45 Z2337 45),(R u45 Z2337 45)⟩,(R u128 Z3242 128)⟩⟩,⟨⟨⟨Z35,Z3591,Z35,Z35⟩,⟨(R u84 Z1041 84),(R (R Z4859 u8 8) u72 72),(R u84 Z1041 84),(R u84 Z1041 84)⟩,⟨(R u98 (R Z1760 u97 97) 98),Z6050,(R u98 (R Z1760 u97 97) 98),(R u98 (R Z1760 u97 97) 98)⟩,⟨(R u49 Z2577 49),(R Z7016 u44 44),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z272,Z3858,Z272,Z272⟩,⟨Z1195,Z5176,Z1195,Z1195⟩,⟨Z1978,Z6248,Z1978,Z1978⟩,⟨(R u120 Z2817 120),Z7504,(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨(R u12 Z513 12),Z4202,(R u12 Z513 12),(R u12 Z513 12)⟩,⟨Z1380,Z5464,Z1380,Z1380⟩,⟨Z2229,Z6484,Z2229,Z2229⟩,⟨(R u60 Z3005 60),(R (R Z7715 u28 28) u44 44),(R u60 Z3005 60),(R u60 Z3005 60)⟩⟩,⟨⟨(R u80 (R (R Z828 u72 72) u76 76) 80),(R (R Z4767 u8 8) u72 72),(R u80 (R (R Z828 u72 72) u76 76) 80),(R u80 (R (R Z828 u72 72) u76 76) 80)⟩,⟨(R u29 Z1506 29),Z5718,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 Z2386 45),Z6692,(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3320⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),Z3668,(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,⟨Z1101,(R (R (R Z4881 u8 8) u72 72) u103 103),Z1101,Z1101⟩,⟨(R (R Z1814 u97 97) u103 103),Z6086,(R (R Z1814 u97 97) u103 103),(R (R Z1814 u97 97) u103 103)⟩,⟨(R u113 Z2615 113),(R Z7119 u28 28),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z316,Z3882,Z316,Z316⟩,⟨(R u120 (R u84 Z1234 84) 120),Z5236,(R u120 (R u84 Z1234 84) 120),(R u120 (R u84 Z1234 84) 120)⟩,⟨(R (R Z2055 u8 8) u56 56),Z6366,(R (R Z2055 u8 8) u56 56),(R (R Z2055 u8 8) u56 56)⟩,⟨(R u128 (R u120 Z2877 120) 128),(R Z7547 u44 44),(R u128 (R u120 Z2877 120) 128),(R u128 (R u120 Z2877 120) 128)⟩⟩,⟨⟨(R Z560 u76 76),Z4418,(R Z560 u76 76),(R Z560 u76 76)⟩,⟨Z1401,Z5530,Z1401,Z1401⟩,⟨(R (R Z2291 u76 76) u124 124),Z6572,(R (R Z2291 u76 76) u124 124),(R (R Z2291 u76 76) u124 124)⟩,⟨(R Z3047 u124 124),Z7785,(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨(R u84 Z922 84),(R (R Z4801 u8 8) u72 72),(R u84 Z922 84),(R u84 Z922 84)⟩,⟨(R u29 Z1554 29),(R Z5794 u103 103),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R (R (R Z2458 u16 16) u44 44) u64 64),Z6774,(R (R (R Z2458 u16 16) u44 44) u64 64),(R (R (R Z2458 u16 16) u44 44) u64 64)⟩,Z3375⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3719,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1138,Z5089,Z1138,Z1138⟩,⟨(R u98 Z1855 98),Z6136,(R u98 Z1855 98),(R u98 Z1855 98)⟩,⟨(R u113 Z2719 113),Z7203,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z4006 u8 8) u72 72),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1307,Z5283,Z1307,Z1307⟩,⟨(R (R Z2157 u34 34) u44 44),Z6404,(R (R Z2157 u34 34) u44 44),(R (R Z2157 u34 34) u44 44)⟩,⟨(R u113 Z2928 113),Z7618,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4510,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R (R Z1462 u76 76) u124 124),Z5586,(R (R Z1462 u76 76) u124 124),(R (R Z1462 u76 76) u124 124)⟩,⟨(R u109 Z2319 109),(R Z6604 u44 44),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3158,Z7846,Z3158,Z3158⟩⟩,⟨⟨(R u84 Z967 84),(R (R Z4819 u8 8) u72 72),(R u84 Z967 84),(R u84 Z967 84)⟩,⟨(R u93 Z1592 93),Z5960,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2495 49),(R Z6864 u44 44),(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3463⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3546,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u84 Z1028 84),(R (R Z4843 u8 8) u72 72),(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6010,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2549 113),Z6974,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3794,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1170,Z5141,Z1170,Z1170⟩,⟨(R u98 Z1951 98),Z6202,(R u98 Z1951 98),(R u98 Z1951 98)⟩,⟨Z2777,(R (R Z7346 u28 28) u44 44),Z2777,Z2777⟩⟩,⟨⟨Z492,(R (R Z4047 u8 8) u72 72),Z492,Z492⟩,⟨Z1354,Z5442,Z1354,Z1354⟩,⟨(R Z2211 u44 44),Z6460,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨Z2992,(R Z7697 u28 28),Z2992,Z2992⟩⟩,⟨⟨(R u80 Z759 80),(R (R Z4753 u8 8) u72 72),(R u80 Z759 80),(R u80 Z759 80)⟩,⟨(R u93 Z1493 93),Z5671,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2357 109),Z6660,(R u109 Z2357 109),(R u109 Z2357 109)⟩,(R u128 Z3294 128)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3613,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u29 Z1056 29),(R (R Z4863 u8 8) u72 72),(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z1765,(R Z6058 u28 28),Z1765,Z1765⟩,⟨(R u49 Z2587 49),Z7029,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z290,Z3863,Z290,Z290⟩,⟨Z1199,Z5211,Z1199,Z1199⟩,⟨Z1990,(R Z6266 u44 44),Z1990,Z1990⟩,⟨Z2828,(R Z7517 u28 28),Z2828,Z2828⟩⟩,⟨⟨(R u12 Z522 12),Z4219,(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R Z1384 u28 28),Z5474,(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨Z2233,(R Z6500 u28 28),Z2233,Z2233⟩,⟨Z3015,(R Z7721 u28 28),Z3015,Z3015⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z4772 u8 8) u72 72),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u29 Z1510 29),(R Z5725 u103 103),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u45 Z2396 45),Z6717,(R u45 Z2396 45),(R u45 Z2396 45)⟩,Z3331⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3690,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1107,(R (R Z4887 u8 8) u72 72),Z1107,Z1107⟩,⟨Z1824,Z6094,Z1824,Z1824⟩,⟨Z2628,(R Z7138 u44 44),Z2628,Z2628⟩⟩,⟨⟨(R Z323 u8 8),Z3886,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R u120 Z1242 120),Z5247,(R u120 Z1242 120),(R u120 Z1242 120)⟩,⟨(R u120 Z2073 120),(R Z6374 u44 44),(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R u128 (R u120 Z2881 120) 128),Z7569,(R u128 (R u120 Z2881 120) 128),(R u128 (R u120 Z2881 120) 128)⟩⟩,⟨⟨Z564,Z4435,Z564,Z564⟩,⟨Z1405,Z5540,Z1405,Z1405⟩,⟨(R u45 Z2297 45),Z6580,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3051,(R Z7799 u44 44),Z3051,Z3051⟩⟩,⟨⟨Z926,(R (R (R Z4805 u8 8) u72 72) u103 103),Z926,Z926⟩,⟨(R u29 Z1564 29),Z5805,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u80 Z2468 80),Z6813,(R u80 Z2468 80),(R u80 Z2468 80)⟩,Z3390⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3735,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1143,Z5108,Z1143,Z1143⟩,⟨(R u98 Z1859 98),(R Z6144 u44 44),(R u98 Z1859 98),(R u98 Z1859 98)⟩,⟨Z2734,Z7235,Z2734,Z2734⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4014 u8 8) u72 72),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R Z1329 u28 28),(R Z5291 u103 103),(R Z1329 u28 28),(R Z1329 u28 28)⟩,⟨(R (R Z2162 u34 34) u44 44),Z6418,(R (R Z2162 u34 34) u44 44),(R (R Z2162 u34 34) u44 44)⟩,⟨Z2942,(R (R Z7636 u28 28) u44 44),Z2942,Z2942⟩⟩,⟨⟨Z696,Z4550,Z696,Z696⟩,⟨(R u29 Z1472 29),Z5601,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u109 Z2323 109),Z6612,(R u109 Z2323 109),(R u109 Z2323 109)⟩,(R Z3182 u64 64)⟩,⟨⟨(R u84 Z971 84),(R (R Z4825 u8 8) u72 72),(R u84 Z971 84),(R u84 Z971 84)⟩,⟨Z1604,Z5974,Z1604,Z1604⟩,⟨(R u113 Z2507 113),Z6872,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3489⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3561,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u84 Z1032 84),(R (R Z4849 u8 8) u72 72),(R u84 Z1032 84),(R u84 Z1032 84)⟩,⟨(R u98 Z1750 98),Z6020,(R u98 Z1750 98),(R u98 Z1750 98)⟩,⟨(R u113 Z2553 113),(R Z6986 u28 28),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z244,Z3813,Z244,Z244⟩,⟨Z1184,Z5158,Z1184,Z1184⟩,⟨Z1960,Z6218,Z1960,Z1960⟩,⟨Z2787,(R Z7370 u44 44),Z2787,Z2787⟩⟩,⟨⟨Z504,Z4143,Z504,Z504⟩,⟨Z1358,Z5447,Z1358,Z1358⟩,⟨Z2217,(R Z6468 u44 44),Z2217,Z2217⟩,⟨(R Z2996 u124 124),(R Z7703 u28 28),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R u80 Z806 80),(R (R Z4757 u8 8) u72 72),(R u80 Z806 80),(R u80 Z806 80)⟩,⟨(R u93 Z1497 93),(R Z5680 u103 103),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2362 109),Z6674,(R u109 Z2362 109),(R u109 Z2362 109)⟩,(R u128 (R u120 Z3304 120) 128)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3618,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u93 Z1077 93),(R (R Z4869 u8 8) u72 72),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1788,Z6070,Z1788,Z1788⟩,⟨(R u49 Z2591 49),Z7091,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R Z294 u72 72),Z3873,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R (R Z1223 u20 20) u56 56),Z5216,(R (R Z1223 u20 20) u56 56),(R (R Z1223 u20 20) u56 56)⟩,⟨Z1999,Z6278,Z1999,Z1999⟩,⟨(R u128 (R u120 Z2868 120) 128),Z7535,(R u128 (R u120 Z2868 120) 128),(R u128 (R u120 Z2868 120) 128)⟩⟩,⟨⟨Z550,Z4319,Z550,Z550⟩,⟨Z1390,(R Z5487 u103 103),Z1390,Z1390⟩,⟨Z2238,(R Z6512 u28 28),Z2238,Z2238⟩,⟨Z3037,(R Z7769 u44 44),Z3037,Z3037⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R (R Z4776 u8 8) u72 72) u103 103),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1531 93),Z5737,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2411 109),Z6726,(R u109 Z2411 109),(R u109 Z2411 109)⟩,Z3351⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3699,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1112,(R (R Z4893 u8 8) u72 72),Z1112,Z1112⟩,⟨(R u98 Z1845 98),Z6114,(R u98 Z1845 98),(R u98 Z1845 98)⟩,⟨(R u120 (R u84 Z2667 84) 120),Z7148,(R u120 (R u84 Z2667 84) 120),(R u120 (R u84 Z2667 84) 120)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),(R (R Z3983 u8 8) u72 72),(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨Z1278,Z5258,Z1278,Z1278⟩,⟨Z2107,Z6382,Z2107,Z2107⟩,⟨(R u120 Z2889 120),(R Z7586 u28 28),(R u120 Z2889 120),(R u120 Z2889 120)⟩⟩,⟨⟨(R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44),Z4446,(R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44),(R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44)⟩,⟨Z1409,(R Z5551 u103 103),Z1409,Z1409⟩,⟨(R u45 Z2302 45),Z6588,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R (R u60 (R (R Z3078 u28 28) u44 44) 60) u64 64),(R Z7818 u44 44),(R (R u60 (R (R Z3078 u28 28) u44 44) 60) u64 64),(R (R u60 (R (R Z3078 u28 28) u44 44) 60) u64 64)⟩⟩,⟨⟨Z936,(R (R Z4811 u8 8) u72 72),Z936,Z936⟩,⟨(R u29 Z1568 29),(R Z5837 u103 103),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u128 Z2478 128),(R Z6834 u28 28),(R u128 Z2478 128),(R u128 Z2478 128)⟩,Z3451⟩⟩,⟨⟨⟨(R u12 Z150 12),Z3759,(R u12 Z150 12),(R u12 Z150 12)⟩,⟨Z1147,Z5118,Z1147,Z1147⟩,⟨Z1871,Z6152,Z1871,Z1871⟩,⟨(R Z2757 u56 56),(R Z7245 u28 28),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z455,(R (R (R Z4019 u8 8) u72 72) u103 103),Z455,Z455⟩,⟨Z1336,Z5418,Z1336,Z1336⟩,⟨(R u98 Z2173 98),Z6426,(R u98 Z2173 98),(R u98 Z2173 98)⟩,⟨(R u60 Z2957 60),Z7655,(R u60 Z2957 60),(R u60 Z2957 60)⟩⟩,⟨⟨(R u80 Z712 80),(R Z4591 u103 103),(R u80 Z712 80),(R u80 Z712 80)⟩,⟨(R u29 Z1476 29),Z5624,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u109 Z2328 109),Z6622,(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3209⟩,⟨⟨Z981,(R (R Z4829 u8 8) u72 72),Z981,Z981⟩,⟨(R (R (R Z1629 u16 16) u28 28) u64 64),Z5982,(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R (R Z1629 u16 16) u28 28) u64 64)⟩,⟨(R u113 Z2512 113),Z6898,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3500⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3574,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u84 Z1037 84),(R (R Z4853 u8 8) u72 72),(R u84 Z1037 84),(R u84 Z1037 84)⟩,⟨(R u98 Z1754 98),Z6036,(R u98 Z1754 98),(R u98 Z1754 98)⟩,⟨(R u113 Z2557 113),Z7005,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z267,Z3825,Z267,Z267⟩,⟨Z1191,(R Z5165 u103 103),Z1191,Z1191⟩,⟨(R u98 Z1967 98),Z6238,(R u98 Z1967 98),(R u98 Z1967 98)⟩,⟨Z2807,Z7390,Z2807,Z2807⟩⟩,⟨⟨(R Z508 u76 76),Z4167,(R Z508 u76 76),(R Z508 u76 76)⟩,⟨Z1375,Z5457,Z1375,Z1375⟩,⟨Z2222,Z6476,Z2222,Z2222⟩,⟨(R u60 Z3000 60),(R Z7709 u28 28),(R u60 Z3000 60),(R u60 Z3000 60)⟩⟩,⟨⟨(R u80 (R (R Z824 u72 72) u76 76) 80),(R (R Z4761 u8 8) u72 72),(R u80 (R (R Z824 u72 72) u76 76) 80),(R u80 (R (R Z824 u72 72) u76 76) 80)⟩,⟨(R u29 Z1502 29),Z5707,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨Z2382,Z6681,Z2382,Z2382⟩,(R u128 (R Z3313 u124 124) 128)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3645,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1091,(R (R Z4875 u8 8) u72 72),Z1091,Z1091⟩,⟨Z1800,Z6078,Z1800,Z1800⟩,⟨(R u113 Z2605 113),Z7109,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R Z299 u72 72),Z3878,(R Z299 u72 72),(R Z299 u72 72)⟩,⟨(R u84 Z1228 84),Z5226,(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨Z2035,Z6352,Z2035,Z2035⟩,⟨(R u120 Z2873 120),Z7542,(R u120 Z2873 120),(R u120 Z2873 120)⟩⟩,⟨⟨Z556,Z4362,Z556,Z556⟩,⟨Z1394,Z5521,Z1394,Z1394⟩,⟨Z2269,(R Z6520 u28 28),Z2269,Z2269⟩,⟨Z3043,(R Z7777 u44 44),Z3043,Z3043⟩⟩,⟨⟨(R Z906 u20 20),(R (R Z4782 u8 8) u72 72),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u93 Z1535 93),Z5778,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 Z2424 109),Z6746,(R u109 Z2424 109),(R u109 Z2424 109)⟩,Z3359⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3710,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1124,Z5060,Z1124,Z1124⟩,⟨Z1849,Z6122,Z1849,Z1849⟩,⟨(R u49 Z2694 49),(R Z7154 u44 44),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R Z352 u103 103),(R (R Z3998 u8 8) u72 72),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R u93 Z1292 93),Z5270,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u109 Z2121 109),Z6392,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u49 Z2907 49),Z7608,(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4470,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1440,(R Z5559 u103 103),Z1440,Z1440⟩,⟨(R u109 Z2315 109),Z6596,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z7825 u44 44),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R Z958 u20 20),(R (R Z4815 u8 8) u72 72),(R Z958 u20 20),(R Z958 u20 20)⟩,⟨(R u93 Z1582 93),Z5935,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2490 49),(R Z6856 u44 44),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3456⟩⟩,⟨⟨⟨(R u84 Z183 84),Z3764,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1154,Z5127,Z1154,Z1154⟩,⟨(R u109 Z1905 109),Z6162,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2768,(R Z7275 u44 44),Z2768,Z2768⟩⟩,⟨⟨Z465,(R (R Z4026 u8 8) u72 72),Z465,Z465⟩,⟨Z1345,Z5422,Z1345,Z1345⟩,⟨(R u98 Z2179 98),Z6434,(R u98 Z2179 98),(R u98 Z2179 98)⟩,⟨Z2964,Z7662,Z2964,Z2964⟩⟩,⟨⟨(R Z745 u16 16),(R Z4623 u103 103),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u93 Z1485 93),Z5653,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2332 45),(R Z6634 u44 44),(R u45 Z2332 45),(R u45 Z2332 45)⟩,(R Z3233 u64 64)⟩,⟨⟨(R u84 Z1018 84),(R (R Z4833 u8 8) u72 72),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R u80 Z1640 80),Z5994,(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u113 (R Z2521 u97 97) 113),(R Z6925 u44 44),(R u113 (R Z2521 u97 97) 113),(R u113 (R Z2521 u97 97) 113)⟩,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3540,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u84 Z1025 84),(R (R Z4840 u8 8) u72 72),(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨(R u128 Z1650 128),(R Z6004 u44 44),(R u128 Z1650 128),(R u128 Z1650 128)⟩,⟨(R u49 Z2527 49),Z6956,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z218,Z3773,Z218,Z218⟩,⟨Z1164,Z5136,Z1164,Z1164⟩,⟨Z1940,Z6187,Z1940,Z1940⟩,⟨(R u120 Z2774 120),(R Z7313 u44 44),(R u120 Z2774 120),(R u120 Z2774 120)⟩⟩,⟨⟨Z476,(R (R Z4042 u8 8) u72 72),Z476,Z476⟩,⟨Z1350,Z5431,Z1350,Z1350⟩,⟨Z2205,(R Z6450 u28 28),Z2205,Z2205⟩,⟨Z2989,(R Z7671 u44 44),Z2989,Z2989⟩⟩,⟨⟨(R u80 Z756 80),Z4702,(R u80 Z756 80),(R u80 Z756 80)⟩,⟨(R u93 Z1490 93),Z5662,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2338 45),Z6654,(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3263⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3593,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1042,(R (R (R Z4860 u8 8) u72 72) u103 103),Z1042,Z1042⟩,⟨(R u98 (R Z1761 u97 97) 98),Z6052,(R u98 (R Z1761 u97 97) 98),(R u98 (R Z1761 u97 97) 98)⟩,⟨(R u49 Z2578 49),(R Z7017 u44 44),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z281,Z3859,Z281,Z281⟩,⟨Z1196,Z5182,Z1196,Z1196⟩,⟨Z1983,(R Z6252 u28 28),Z1983,Z1983⟩,⟨(R u120 Z2818 120),(R Z7505 u44 44),(R u120 Z2818 120),(R u120 Z2818 120)⟩⟩,⟨⟨(R u12 Z515 12),Z4206,(R u12 Z515 12),(R u12 Z515 12)⟩,⟨(R Z1381 u28 28),(R Z5465 u103 103),(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨Z2230,Z6486,Z2230,Z2230⟩,⟨(R u60 Z3006 60),(R (R Z7716 u28 28) u44 44),(R u60 Z3006 60),(R u60 Z3006 60)⟩⟩,⟨⟨(R u80 (R (R Z829 u72 72) u76 76) 80),(R (R Z4769 u8 8) u72 72),(R u80 (R (R Z829 u72 72) u76 76) 80),(R u80 (R (R Z829 u72 72) u76 76) 80)⟩,⟨(R u29 Z1507 29),Z5719,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 Z2393 45),Z6694,(R u45 Z2393 45),(R u45 Z2393 45)⟩,Z3321⟩⟩,⟨⟨⟨Z88,Z3672,Z88,Z88⟩,⟨Z1102,(R (R (R Z4882 u8 8) u72 72) u103 103),Z1102,Z1102⟩,⟨(R Z1815 u97 97),Z6088,(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨(R u113 Z2616 113),(R Z7120 u28 28),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z318,Z3883,Z318,Z318⟩,⟨(R u120 Z1236 120),Z5238,(R u120 Z1236 120),(R u120 Z1236 120)⟩,⟨(R (R Z2056 u8 8) u56 56),Z6368,(R (R Z2056 u8 8) u56 56),(R (R Z2056 u8 8) u56 56)⟩,⟨(R u120 Z2878 120),(R Z7550 u44 44),(R u120 Z2878 120),(R u120 Z2878 120)⟩⟩,⟨⟨(R Z561 u76 76),Z4422,(R Z561 u76 76),(R Z561 u76 76)⟩,⟨Z1402,Z5531,Z1402,Z1402⟩,⟨(R (R Z2292 u76 76) u124 124),(R Z6574 u44 44),(R (R Z2292 u76 76) u124 124),(R (R Z2292 u76 76) u124 124)⟩,⟨(R Z3048 u124 124),Z7789,(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩,⟨⟨(R u84 Z923 84),(R (R Z4802 u8 8) u72 72),(R u84 Z923 84),(R u84 Z923 84)⟩,⟨(R u29 Z1555 29),(R Z5795 u103 103),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R (R Z2459 u16 16) u64 64),Z6798,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3382⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3722,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1139,Z5093,Z1139,Z1139⟩,⟨(R u98 Z1856 98),Z6138,(R u98 Z1856 98),(R u98 Z1856 98)⟩,⟨(R u113 Z2720 113),Z7207,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u1 Z420 1),(R (R Z4007 u8 8) u72 72),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1315,Z5284,Z1315,Z1315⟩,⟨(R (R Z2158 u34 34) u44 44),(R Z6408 u28 28),(R (R Z2158 u34 34) u44 44),(R (R Z2158 u34 34) u44 44)⟩,⟨(R u113 Z2933 113),Z7625,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z671,Z4519,Z671,Z671⟩,⟨(R u29 Z1468 29),Z5592,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2320 109),Z6606,(R u109 Z2320 109),(R u109 Z2320 109)⟩,(R Z3179 u64 64)⟩,⟨⟨(R u84 Z968 84),(R (R Z4820 u8 8) u72 72),(R u84 Z968 84),(R u84 Z968 84)⟩,⟨(R u93 Z1593 93),Z5962,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2497 49),(R Z6865 u44 44),(R u49 Z2497 49),(R u49 Z2497 49)⟩,Z3465⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3547,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u84 Z1029 84),(R (R Z4844 u8 8) u72 72),(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6012,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2550 113),(R Z6975 u44 44),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3799,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1172,Z5146,Z1172,Z1172⟩,⟨Z1954,Z6210,Z1954,Z1954⟩,⟨Z2779,(R Z7350 u28 28),Z2779,Z2779⟩⟩,⟨⟨Z495,Z4134,Z495,Z495⟩,⟨Z1355,Z5443,Z1355,Z1355⟩,⟨(R Z2212 u44 44),Z6462,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R Z2993 u124 124),(R (R Z7698 u28 28) u44 44),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨(R u80 Z760 80),(R (R Z4754 u8 8) u72 72),(R u80 Z760 80),(R u80 Z760 80)⟩,⟨(R u93 Z1494 93),Z5674,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2359 109),Z6662,(R u109 Z2359 109),(R u109 Z2359 109)⟩,(R u128 (R u120 Z3298 120) 128)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3614,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u29 Z1057 29),(R (R Z4866 u8 8) u72 72),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1770,(R Z6060 u28 28),Z1770,Z1770⟩,⟨(R u49 Z2588 49),Z7086,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z291,Z3864,Z291,Z291⟩,⟨Z1200,Z5213,Z1200,Z1200⟩,⟨Z1993,Z6270,Z1993,Z1993⟩,⟨Z2831,Z7531,Z2831,Z2831⟩⟩,⟨⟨Z524,Z4246,Z524,Z524⟩,⟨(R Z1385 u28 28),Z5479,(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨Z2235,(R Z6502 u28 28),Z2235,Z2235⟩,⟨Z3016,(R Z7725 u28 28),Z3016,Z3016⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z4773 u8 8) u72 72),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 Z1527 93),(R Z5730 u103 103),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2397 45),Z6719,(R u45 Z2397 45),(R u45 Z2397 45)⟩,Z3333⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3691,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1108,(R (R Z4888 u8 8) u72 72),Z1108,Z1108⟩,⟨Z1825,Z6096,Z1825,Z1825⟩,⟨(R (R Z2651 u20 20) u56 56),Z7141,(R (R Z2651 u20 20) u56 56),(R (R Z2651 u20 20) u56 56)⟩⟩,⟨⟨Z340,(R (R Z3978 u8 8) u72 72),Z340,Z340⟩,⟨(R u120 (R u84 Z1245 84) 120),Z5248,(R u120 (R u84 Z1245 84) 120),(R u120 (R u84 Z1245 84) 120)⟩,⟨(R (R Z2078 u72 72) u103 103),(R Z6376 u44 44),(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨(R u120 Z2882 120),Z7570,(R u120 Z2882 120),(R u120 Z2882 120)⟩⟩,⟨⟨(R u12 Z567 12),(R Z4438 u103 103),(R u12 Z567 12),(R u12 Z567 12)⟩,⟨Z1406,Z5541,Z1406,Z1406⟩,⟨(R u45 Z2298 45),Z6582,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R u60 Z3054 60),(R Z7801 u44 44),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨Z927,(R (R Z4806 u8 8) u72 72),Z927,Z927⟩,⟨(R u29 Z1565 29),Z5806,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u128 (R u80 Z2471 80) 128),(R Z6818 u28 28),(R u128 (R u80 Z2471 80) 128),(R u128 (R u80 Z2471 80) 128)⟩,Z3427⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3737,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1144,Z5114,Z1144,Z1144⟩,⟨(R u98 Z1860 98),Z6146,(R u98 Z1860 98),(R u98 Z1860 98)⟩,⟨Z2743,(R Z7239 u28 28),Z2743,Z2743⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4015 u8 8) u72 72),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1330 u28 28),Z5297,(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨(R u98 Z2164 98),Z6420,(R u98 Z2164 98),(R u98 Z2164 98)⟩,⟨Z2946,(R Z7638 u28 28),Z2946,Z2946⟩⟩,⟨⟨(R u80 Z708 80),Z4551,(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u29 Z1473 29),Z5606,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2324 109),Z6614,(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3183⟩,⟨⟨(R u84 Z972 84),(R (R Z4826 u8 8) u72 72),(R u84 Z972 84),(R u84 Z972 84)⟩,⟨Z1606,Z5976,Z1606,Z1606⟩,⟨(R u113 Z2508 113),Z6874,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3491⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3564,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u84 Z1033 84),(R (R Z4850 u8 8) u72 72),(R u84 Z1033 84),(R u84 Z1033 84)⟩,⟨(R u98 Z1751 98),Z6024,(R u98 Z1751 98),(R u98 Z1751 98)⟩,⟨(R u113 (R u98 Z2554 98) 113),(R Z6987 u28 28),(R u113 (R u98 Z2554 98) 113),(R u113 (R u98 Z2554 98) 113)⟩⟩,⟨⟨Z247,Z3818,Z247,Z247⟩,⟨Z1186,Z5159,Z1186,Z1186⟩,⟨(R u98 Z1961 98),Z6220,(R u98 Z1961 98),(R u98 Z1961 98)⟩,⟨Z2802,(R Z7377 u44 44),Z2802,Z2802⟩⟩,⟨⟨Z505,Z4146,Z505,Z505⟩,⟨Z1359,Z5452,Z1359,Z1359⟩,⟨Z2219,Z6470,Z2219,Z2219⟩,⟨Z2997,(R (R Z7705 u28 28) u44 44),Z2997,Z2997⟩⟩,⟨⟨(R u80 Z807 80),(R (R Z4758 u8 8) u72 72),(R u80 Z807 80),(R u80 Z807 80)⟩,⟨(R u93 Z1498 93),(R Z5686 u103 103),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2363 109),Z6676,(R u109 Z2363 109),(R u109 Z2363 109)⟩,(R u128 (R u120 Z3305 120) 128)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3619,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u93 Z1082 93),(R (R Z4870 u8 8) u72 72),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1789,Z6072,Z1789,Z1789⟩,⟨(R u113 Z2602 113),Z7092,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R Z295 u72 72),Z3874,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨(R (R (R Z1224 u8 8) u20 20) u56 56),Z5220,(R (R (R Z1224 u8 8) u20 20) u56 56),(R (R (R Z1224 u8 8) u20 20) u56 56)⟩,⟨Z2001,Z6280,Z2001,Z2001⟩,⟨(R u120 Z2869 120),(R Z7539 u44 44),(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩,⟨⟨Z551,Z4322,Z551,Z551⟩,⟨Z1391,Z5492,Z1391,Z1391⟩,⟨Z2239,(R Z6514 u28 28),Z2239,Z2239⟩,⟨Z3038,Z7771,Z3038,Z3038⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z4777 u8 8) u72 72),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1532 93),Z5742,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2412 109),Z6729,(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3352⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3703,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1114,(R (R Z4896 u8 8) u72 72),Z1114,Z1114⟩,⟨(R u98 Z1846 98),Z6116,(R u98 Z1846 98),(R u98 Z1846 98)⟩,⟨(R u120 (R u84 Z2673 84) 120),Z7150,(R u120 (R u84 Z2673 84) 120),(R u120 (R u84 Z2673 84) 120)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R (R Z3990 u8 8) u72 72),(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨(R u93 Z1281 93),Z5259,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u109 Z2110 109),Z6384,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2893,(R Z7598 u44 44),Z2893,Z2893⟩⟩,⟨⟨(R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44),Z4450,(R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44),(R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44)⟩,⟨Z1410,Z5552,Z1410,Z1410⟩,⟨(R u45 Z2312 45),Z6590,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3105,(R Z7819 u44 44),Z3105,Z3105⟩⟩,⟨⟨Z953,(R (R Z4812 u8 8) u72 72),Z953,Z953⟩,⟨(R u29 Z1569 29),Z5845,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u80 Z2479 80),(R Z6837 u28 28),(R u80 Z2479 80),(R u80 Z2479 80)⟩,Z3452⟩⟩,⟨⟨⟨(R u12 Z156 12),Z3760,(R u12 Z156 12),(R u12 Z156 12)⟩,⟨Z1148,Z5122,Z1148,Z1148⟩,⟨(R u45 Z1873 45),Z6154,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u120 Z2762 120),(R Z7265 u44 44),(R u120 Z2762 120),(R u120 Z2762 120)⟩⟩,⟨⟨Z459,(R (R Z4022 u8 8) u72 72),Z459,Z459⟩,⟨Z1341,Z5419,Z1341,Z1341⟩,⟨(R u98 Z2176 98),Z6428,(R u98 Z2176 98),(R u98 Z2176 98)⟩,⟨(R u60 Z2958 60),Z7656,(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨Z715,Z4595,Z715,Z715⟩,⟨(R u29 Z1477 29),Z5633,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2329,Z6624,Z2329,Z2329⟩,Z3211⟩,⟨⟨Z988,(R (R (R Z4830 u8 8) u72 72) u103 103),Z988,Z988⟩,⟨(R (R Z1630 u16 16) u64 64),Z5984,(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R u113 Z2514 113),Z6905,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3501⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3575,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u84 Z1038 84),(R (R Z4854 u8 8) u72 72),(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨(R u98 Z1755 98),Z6038,(R u98 Z1755 98),(R u98 Z1755 98)⟩,⟨(R u113 (R u98 Z2558 98) 113),(R Z7009 u44 44),(R u113 (R u98 Z2558 98) 113),(R u113 (R u98 Z2558 98) 113)⟩⟩,⟨⟨(R Z268 u8 8),Z3830,(R Z268 u8 8),(R Z268 u8 8)⟩,⟨Z1192,(R Z5170 u103 103),Z1192,Z1192⟩,⟨(R u98 Z1968 98),Z6242,(R u98 Z1968 98),(R u98 Z1968 98)⟩,⟨(R Z2809 u56 56),Z7493,(R Z2809 u56 56),(R Z2809 u56 56)⟩⟩,⟨⟨(R Z509 u76 76),Z4183,(R Z509 u76 76),(R Z509 u76 76)⟩,⟨Z1376,Z5458,Z1376,Z1376⟩,⟨Z2223,Z6478,Z2223,Z2223⟩,⟨(R u60 Z3002 60),(R Z7710 u28 28),(R u60 Z3002 60),(R u60 Z3002 60)⟩⟩,⟨⟨(R u80 (R (R Z825 u72 72) u76 76) 80),(R (R Z4762 u8 8) u72 72),(R u80 (R (R Z825 u72 72) u76 76) 80),(R u80 (R (R Z825 u72 72) u76 76) 80)⟩,⟨(R u29 Z1503 29),Z5712,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u45 Z2383 45),Z6682,(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3317⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),Z3649,(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,⟨Z1095,(R (R (R Z4876 u8 8) u72 72) u103 103),Z1095,Z1095⟩,⟨Z1811,Z6080,Z1811,Z1811⟩,⟨(R u113 Z2612 113),Z7110,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z300,Z3879,Z300,Z300⟩,⟨Z1229,(R Z5227 u103 103),Z1229,Z1229⟩,⟨(R Z2052 u8 8),Z6354,(R Z2052 u8 8),(R Z2052 u8 8)⟩,⟨(R u128 (R u120 Z2874 120) 128),Z7543,(R u128 (R u120 Z2874 120) 128),(R u128 (R u120 Z2874 120) 128)⟩⟩,⟨⟨Z557,Z4370,Z557,Z557⟩,⟨Z1395,Z5523,Z1395,Z1395⟩,⟨Z2270,(R Z6524 u28 28),Z2270,Z2270⟩,⟨Z3044,(R Z7778 u44 44),Z3044,Z3044⟩⟩,⟨⟨(R Z907 u20 20),(R (R Z4783 u8 8) u72 72),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u93 Z1536 93),Z5782,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨Z2435,(R Z6753 u28 28),Z2435,Z2435⟩,Z3366⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3713,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1127,Z5063,Z1127,Z1127⟩,⟨Z1851,Z6124,Z1851,Z1851⟩,⟨(R u113 Z2708 113),(R Z7156 u44 44),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z406,(R (R Z3999 u8 8) u72 72),Z406,Z406⟩,⟨(R u93 Z1293 93),Z5272,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u109 Z2122 109),Z6394,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u49 Z2908 49),Z7610,(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4486,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u84 Z1441 84),(R Z5564 u103 103),(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨(R u109 Z2316 109),(R Z6601 u44 44),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z7828 u44 44),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R Z959 u20 20),(R (R Z4816 u8 8) u72 72),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R u93 Z1583 93),Z5954,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u49 Z2491 49),Z6858,(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3458⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u76 76),Z3765,(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨Z1155,Z5128,Z1155,Z1155⟩,⟨(R u109 Z1906 109),Z6164,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2770,Z7278,Z2770,Z2770⟩⟩,⟨⟨(R u12 Z470 12),(R (R Z4027 u8 8) u72 72),(R u12 Z470 12),(R u12 Z470 12)⟩,⟨Z1346,(R Z5423 u103 103),Z1346,Z1346⟩,⟨(R u98 Z2180 98),Z6436,(R u98 Z2180 98),(R u98 Z2180 98)⟩,⟨Z2965,Z7663,Z2965,Z2965⟩⟩,⟨⟨(R Z746 u16 16),(R Z4647 u103 103),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u93 Z1486 93),Z5654,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2333 45),(R Z6636 u44 44),(R u45 Z2333 45),(R u45 Z2333 45)⟩,(R Z3234 u64 64)⟩,⟨⟨(R u84 Z1019 84),(R (R Z4836 u8 8) u72 72),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R u128 (R u80 Z1642 80) 128),Z5996,(R u128 (R u80 Z1642 80) 128),(R u128 (R u80 Z1642 80) 128)⟩,⟨Z2522,(R Z6948 u28 28),Z2522,Z2522⟩,Z3527⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3542,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u84 Z1026 84),(R (R (R Z4841 u8 8) u72 72) u103 103),(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨(R u128 (R u80 Z1651 80) 128),Z6006,(R u128 (R u80 Z1651 80) 128),(R u128 (R u80 Z1651 80) 128)⟩,⟨(R u49 Z2529 49),(R Z6971 u28 28),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3774,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1165,Z5137,Z1165,Z1165⟩,⟨(R Z1945 u34 34),(R Z6192 u28 28),(R Z1945 u34 34),(R Z1945 u34 34)⟩,⟨(R u120 Z2775 120),(R Z7325 u44 44),(R u120 Z2775 120),(R u120 Z2775 120)⟩⟩,⟨⟨Z478,(R (R Z4043 u8 8) u72 72),Z478,Z478⟩,⟨Z1351,Z5434,Z1351,Z1351⟩,⟨Z2209,(R Z6452 u28 28),Z2209,Z2209⟩,⟨Z2990,Z7674,Z2990,Z2990⟩⟩,⟨⟨(R u80 Z757 80),Z4706,(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u93 Z1491 93),Z5666,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2339 45),Z6656,(R u45 Z2339 45),(R u45 Z2339 45)⟩,(R u128 (R u120 Z3292 120) 128)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3594,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u29 Z1044 29),(R (R Z4861 u8 8) u72 72),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u98 (R Z1762 u97 97) 98),Z6054,(R u98 (R Z1762 u97 97) 98),(R u98 (R Z1762 u97 97) 98)⟩,⟨(R u49 Z2579 49),(R Z7020 u44 44),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z282,Z3860,Z282,Z282⟩,⟨Z1197,Z5192,Z1197,Z1197⟩,⟨Z1984,Z6258,Z1984,Z1984⟩,⟨(R u120 Z2820 120),Z7509,(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨(R u12 Z518 12),Z4210,(R u12 Z518 12),(R u12 Z518 12)⟩,⟨(R Z1382 u28 28),Z5471,(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨Z2231,Z6488,Z2231,Z2231⟩,⟨(R u60 Z3009 60),(R Z7718 u28 28),(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4770 u8 8) u72 72),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1508 29),Z5723,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 Z2394 45),Z6696,(R u45 Z2394 45),(R u45 Z2394 45)⟩,Z3325⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3680,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1105,(R (R Z4883 u8 8) u72 72),Z1105,Z1105⟩,⟨(R (R Z1817 u97 97) u103 103),Z6090,(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩,⟨(R u113 Z2617 113),(R (R Z7121 u28 28) u44 44),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z320,Z3884,Z320,Z320⟩,⟨(R u84 Z1238 84),(R Z5239 u103 103),(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨(R u120 Z2068 120),Z6370,(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R u120 Z2879 120),Z7552,(R u120 Z2879 120),(R u120 Z2879 120)⟩⟩,⟨⟨(R Z562 u76 76),Z4426,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1403,Z5533,Z1403,Z1403⟩,⟨(R (R Z2293 u76 76) u124 124),(R Z6576 u44 44),(R (R Z2293 u76 76) u124 124),(R (R Z2293 u76 76) u124 124)⟩,⟨(R Z3049 u124 124),(R Z7797 u44 44),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨(R u84 Z924 84),(R (R Z4803 u8 8) u72 72),(R u84 Z924 84),(R u84 Z924 84)⟩,⟨(R u29 Z1556 29),Z5800,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R (R (R Z2460 u16 16) u44 44) u64 64),(R Z6799 u44 44),(R (R (R Z2460 u16 16) u44 44) u64 64),(R (R (R Z2460 u16 16) u44 44) u64 64)⟩,Z3384⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3724,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1140,Z5103,Z1140,Z1140⟩,⟨(R u98 Z1857 98),Z6140,(R u98 Z1857 98),(R u98 Z1857 98)⟩,⟨(R u113 Z2726 113),(R Z7208 u44 44),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4010 u8 8) u72 72),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1316,(R Z5286 u103 103),Z1316,Z1316⟩,⟨(R Z2159 u44 44),Z6414,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u113 Z2934 113),(R Z7634 u28 28),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z694 u16 16),Z4546,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u29 Z1469 29),Z5596,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2321 109),Z6608,(R u109 Z2321 109),(R u109 Z2321 109)⟩,(R Z3180 u64 64)⟩,⟨⟨(R u84 Z969 84),(R (R Z4821 u8 8) u72 72),(R u84 Z969 84),(R u84 Z969 84)⟩,⟨(R u93 Z1594 93),Z5966,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2505 49),(R Z6867 u44 44),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3467⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3550,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u84 Z1030 84),(R (R Z4847 u8 8) u72 72),(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6014,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 (R u98 Z2551 98) 113),Z6979,(R u113 (R u98 Z2551 98) 113),(R u113 (R u98 Z2551 98) 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3800,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1177,Z5147,Z1177,Z1177⟩,⟨(R u98 Z1956 98),Z6212,(R u98 Z1956 98),(R u98 Z1956 98)⟩,⟨Z2780,(R Z7351 u28 28),Z2780,Z2780⟩⟩,⟨⟨Z502,Z4138,Z502,Z502⟩,⟨Z1356,Z5445,Z1356,Z1356⟩,⟨(R Z2213 u44 44),Z6464,(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨(R Z2994 u124 124),(R Z7701 u28 28),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨Z768,(R (R Z4755 u8 8) u72 72),Z768,Z768⟩,⟨(R u93 Z1495 93),Z5678,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2360 109),Z6666,(R u109 Z2360 109),(R u109 Z2360 109)⟩,(R u128 (R u120 Z3299 120) 128)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3615,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u93 Z1070 93),(R (R Z4867 u8 8) u72 72),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1773,Z6066,Z1773,Z1773⟩,⟨(R u49 Z2589 49),Z7087,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z292,Z3866,Z292,Z292⟩,⟨Z1201,(R Z5214 u103 103),Z1201,Z1201⟩,⟨Z1995,Z6272,Z1995,Z1995⟩,⟨(R Z2839 u103 103),(R Z7532 u44 44),(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨Z528,Z4247,Z528,Z528⟩,⟨Z1388,Z5480,Z1388,Z1388⟩,⟨Z2236,(R Z6504 u28 28),Z2236,Z2236⟩,⟨Z3018,(R Z7727 u28 28),Z3018,Z3018⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4774 u8 8) u72 72),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1528 93),(R Z5731 u103 103),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2398 45),(R Z6720 u28 28),(R u45 Z2398 45),(R u45 Z2398 45)⟩,Z3337⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3694,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1110,(R (R Z4889 u8 8) u72 72),Z1110,Z1110⟩,⟨Z1828,Z6106,Z1828,Z1828⟩,⟨(R u120 Z2660 120),Z7143,(R u120 Z2660 120),(R u120 Z2660 120)⟩⟩,⟨⟨Z343,(R (R Z3979 u8 8) u72 72),Z343,Z343⟩,⟨Z1254,Z5249,Z1254,Z1254⟩,⟨Z2083,Z6378,Z2083,Z2083⟩,⟨(R u128 (R u120 Z2883 120) 128),(R (R Z7581 u28 28) u44 44),(R u128 (R u120 Z2883 120) 128),(R u128 (R u120 Z2883 120) 128)⟩⟩,⟨⟨(R (R (R u12 Z586 12) u16 16) u28 28),Z4442,(R (R (R u12 Z586 12) u16 16) u28 28),(R (R (R u12 Z586 12) u16 16) u28 28)⟩,⟨Z1407,(R Z5543 u103 103),Z1407,Z1407⟩,⟨(R u45 Z2300 45),Z6584,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R (R u60 (R (R Z3075 u28 28) u44 44) 60) u64 64),Z7806,(R (R u60 (R (R Z3075 u28 28) u44 44) 60) u64 64),(R (R u60 (R (R Z3075 u28 28) u44 44) 60) u64 64)⟩⟩,⟨⟨Z929,(R (R Z4807 u8 8) u72 72),Z929,Z929⟩,⟨(R u29 Z1566 29),Z5816,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u80 Z2476 80),(R Z6822 u44 44),(R u80 Z2476 80),(R u80 Z2476 80)⟩,Z3433⟩⟩,⟨⟨⟨Z139,Z3756,Z139,Z139⟩,⟨Z1145,Z5115,Z1145,Z1145⟩,⟨Z1862,Z6148,Z1862,Z1862⟩,⟨Z2752,(R Z7240 u28 28),Z2752,Z2752⟩⟩,⟨⟨(R u65 Z447 65),(R (R (R Z4017 u8 8) u72 72) u103 103),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R Z1333 u28 28),Z5301,(R Z1333 u28 28),(R Z1333 u28 28)⟩,⟨(R u98 Z2170 98),(R Z6422 u44 44),(R u98 Z2170 98),(R u98 Z2170 98)⟩,⟨(R u60 Z2947 60),(R Z7653 u44 44),(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩,⟨⟨(R u80 Z709 80),Z4555,(R u80 Z709 80),(R u80 Z709 80)⟩,⟨(R u29 Z1474 29),Z5619,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2325 109),Z6616,(R u109 Z2325 109),(R u109 Z2325 109)⟩,(R u128 Z3195 128)⟩,⟨⟨Z979,(R (R Z4827 u8 8) u72 72),Z979,Z979⟩,⟨(R (R Z1627 u16 16) u28 28),Z5978,(R (R Z1627 u16 16) u28 28),(R (R Z1627 u16 16) u28 28)⟩,⟨(R u113 Z2510 113),Z6875,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3495⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3566,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u84 Z1035 84),(R (R (R Z4851 u8 8) u72 72) u103 103),(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨(R u98 Z1752 98),Z6030,(R u98 Z1752 98),(R u98 Z1752 98)⟩,⟨(R u113 Z2555 113),(R Z7002 u44 44),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z255,Z3823,Z255,Z255⟩,⟨Z1187,Z5163,Z1187,Z1187⟩,⟨(R u98 Z1962 98),Z6224,(R u98 Z1962 98),(R u98 Z1962 98)⟩,⟨Z2804,(R Z7378 u44 44),Z2804,Z2804⟩⟩,⟨⟨(R Z506 u76 76),Z4147,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨Z1360,Z5455,Z1360,Z1360⟩,⟨Z2220,Z6472,Z2220,Z2220⟩,⟨(R Z2998 u124 124),(R Z7706 u28 28),(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨(R u80 Z813 80),(R (R Z4759 u8 8) u72 72),(R u80 Z813 80),(R u80 Z813 80)⟩,⟨(R u93 Z1499 93),Z5693,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2364 109),Z6678,(R u109 Z2364 109),(R u109 Z2364 109)⟩,(R u128 Z3306 128)⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z3620,(R u98 (R u65 Z65 65) 98),(R u98 (R u65 Z65 65) 98)⟩,⟨(R u93 Z1083 93),(R (R Z4871 u8 8) u72 72),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1791,(R Z6074 u44 44),Z1791,Z1791⟩,⟨(R u113 Z2603 113),Z7099,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R Z296 u72 72),Z3875,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R (R (R Z1226 u8 8) u20 20) u56 56),Z5221,(R (R (R Z1226 u8 8) u20 20) u56 56),(R (R (R Z1226 u8 8) u20 20) u56 56)⟩,⟨Z2030,Z6288,Z2030,Z2030⟩,⟨(R u128 (R u120 Z2871 120) 128),Z7540,(R u128 (R u120 Z2871 120) 128),(R u128 (R u120 Z2871 120) 128)⟩⟩,⟨⟨Z554,Z4330,Z554,Z554⟩,⟨Z1392,Z5497,Z1392,Z1392⟩,⟨Z2240,(R Z6516 u28 28),Z2240,Z2240⟩,⟨Z3041,Z7774,Z3041,Z3041⟩⟩,⟨⟨Z883,(R (R Z4778 u8 8) u72 72),Z883,Z883⟩,⟨(R u93 Z1533 93),(R Z5767 u103 103),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 Z2420 109),(R Z6741 u44 44),(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3353⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3706,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1117,(R (R Z4897 u8 8) u72 72),Z1117,Z1117⟩,⟨(R u98 Z1847 98),Z6118,(R u98 Z1847 98),(R u98 Z1847 98)⟩,⟨(R u49 Z2682 49),(R Z7152 u44 44),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),(R (R Z3991 u8 8) u72 72),(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨(R u93 Z1286 93),(R Z5260 u103 103),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u109 Z2115 109),Z6386,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u49 Z2895 49),Z7601,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z618,Z4462,Z618,Z618⟩,⟨Z1411,Z5557,Z1411,Z1411⟩,⟨(R u109 Z2313 109),Z6592,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z7821 u44 44),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z954,(R (R Z4813 u8 8) u72 72),Z954,Z954⟩,⟨(R u93 Z1580 93),Z5856,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u128 (R u80 Z2480 80) 128),(R Z6849 u44 44),(R u128 (R u80 Z2480 80) 128),(R u128 (R u80 Z2480 80) 128)⟩,Z3454⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u20 20),Z3762,(R (R Z164 u8 8) u20 20),(R (R Z164 u8 8) u20 20)⟩,⟨Z1149,Z5125,Z1149,Z1149⟩,⟨(R u45 Z1886 45),Z6156,(R u45 Z1886 45),(R u45 Z1886 45)⟩,⟨(R u120 Z2763 120),(R Z7272 u44 44),(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨(R u12 Z460 12),(R (R Z4023 u8 8) u72 72),(R u12 Z460 12),(R u12 Z460 12)⟩,⟨Z1342,Z5420,Z1342,Z1342⟩,⟨(R u98 Z2177 98),Z6430,(R u98 Z2177 98),(R u98 Z2177 98)⟩,⟨(R u60 Z2959 60),(R Z7660 u44 44),(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨Z722,Z4618,Z722,Z722⟩,⟨(R u29 Z1483 29),Z5645,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2330 45),(R Z6630 u44 44),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3229⟩,⟨⟨(R u84 Z1016 84),(R (R Z4831 u8 8) u72 72),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R (R (R Z1631 u16 16) u28 28) u64 64),(R Z5986 u28 28),(R (R (R Z1631 u16 16) u28 28) u64 64),(R (R (R Z1631 u16 16) u28 28) u64 64)⟩,⟨(R u113 Z2515 113),(R Z6906 u28 28),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3503⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3578,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u84 Z1039 84),(R (R Z4857 u8 8) u72 72),(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨(R u98 Z1756 98),Z6046,(R u98 Z1756 98),(R u98 Z1756 98)⟩,⟨Z2575,Z7011,Z2575,Z2575⟩⟩,⟨⟨(R Z269 u8 8),Z3852,(R Z269 u8 8),(R Z269 u8 8)⟩,⟨Z1193,(R Z5171 u103 103),Z1193,Z1193⟩,⟨(R u98 Z1969 98),Z6244,(R u98 Z1969 98),(R u98 Z1969 98)⟩,⟨(R Z2810 u56 56),(R Z7501 u28 28),(R Z2810 u56 56),(R Z2810 u56 56)⟩⟩,⟨⟨(R Z511 u76 76),Z4187,(R Z511 u76 76),(R Z511 u76 76)⟩,⟨Z1377,Z5462,Z1377,Z1377⟩,⟨Z2224,Z6480,Z2224,Z2224⟩,⟨(R u60 Z3003 60),(R (R Z7712 u28 28) u44 44),(R u60 Z3003 60),(R u60 Z3003 60)⟩⟩,⟨⟨(R u80 (R Z826 u76 76) 80),(R (R Z4763 u8 8) u72 72),(R u80 (R Z826 u76 76) 80),(R u80 (R Z826 u76 76) 80)⟩,⟨(R u29 Z1504 29),Z5716,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u45 Z2384 45),Z6683,(R u45 Z2384 45),(R u45 Z2384 45)⟩,Z3318⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3651,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1096,(R (R (R Z4877 u8 8) u72 72) u103 103),Z1096,Z1096⟩,⟨(R (R Z1812 u97 97) u103 103),Z6082,(R (R Z1812 u97 97) u103 103),(R (R Z1812 u97 97) u103 103)⟩,⟨(R u113 Z2613 113),Z7112,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z314,Z3880,Z314,Z314⟩,⟨(R u120 Z1231 120),Z5233,(R u120 Z1231 120),(R u120 Z1231 120)⟩,⟨(R (R Z2053 u8 8) u56 56),Z6356,(R (R Z2053 u8 8) u56 56),(R (R Z2053 u8 8) u56 56)⟩,⟨(R u128 (R u120 Z2875 120) 128),Z7544,(R u128 (R u120 Z2875 120) 128),(R u128 (R u120 Z2875 120) 128)⟩⟩,⟨⟨Z558,Z4395,Z558,Z558⟩,⟨Z1396,(R Z5524 u103 103),Z1396,Z1396⟩,⟨Z2273,(R Z6528 u28 28),Z2273,Z2273⟩,⟨Z3045,(R Z7780 u44 44),Z3045,Z3045⟩⟩,⟨⟨(R u84 Z920 84),(R (R Z4799 u8 8) u72 72),(R u84 Z920 84),(R u84 Z920 84)⟩,⟨Z1552,Z5788,Z1552,Z1552⟩,⟨(R (R Z2456 u44 44) u64 64),(R Z6757 u44 44),(R (R Z2456 u44 44) u64 64),(R (R Z2456 u44 44) u64 64)⟩,Z3372⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3716,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1128,(R Z5065 u103 103),Z1128,Z1128⟩,⟨Z1852,(R Z6128 u28 28),Z1852,Z1852⟩,⟨(R u113 Z2713 113),Z7159,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4002 u8 8) u72 72),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u93 Z1299 93),(R Z5277 u103 103),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u109 Z2128 109),Z6396,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u113 Z2921 113),(R Z7613 u44 44),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4494,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u84 Z1444 84),(R Z5565 u103 103),(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R u109 Z2317 109),(R Z6602 u44 44),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7835,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R Z960 u20 20),(R (R Z4817 u8 8) u72 72),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R u93 Z1590 93),Z5956,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2493 49),Z6861,(R u49 Z2493 49),(R u49 Z2493 49)⟩,Z3460⟩⟩,⟨⟨⟨Z194,Z3767,Z194,Z194⟩,⟨Z1158,Z5129,Z1158,Z1158⟩,⟨(R u109 Z1917 109),Z6178,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u120 Z2771 120),Z7285,(R u120 Z2771 120),(R u120 Z2771 120)⟩⟩,⟨⟨(R u12 Z471 12),(R (R Z4029 u8 8) u72 72),(R u12 Z471 12),(R u12 Z471 12)⟩,⟨Z1347,Z5424,Z1347,Z1347⟩,⟨(R u98 Z2182 98),Z6440,(R u98 Z2182 98),(R u98 Z2182 98)⟩,⟨Z2978,Z7665,Z2978,Z2978⟩⟩,⟨⟨(R Z747 u16 16),Z4654,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u93 Z1487 93),(R Z5655 u103 103),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2335 45),(R Z6638 u44 44),(R u45 Z2335 45),(R u45 Z2335 45)⟩,(R Z3235 u64 64)⟩,⟨⟨(R u84 Z1020 84),(R (R Z4837 u8 8) u72 72),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨(R u80 Z1644 80),Z5998,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u49 Z2523 49),Z6950,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3528⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3545,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u84 Z1027 84),(R (R Z4842 u8 8) u72 72),(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨(R u128 (R u80 Z1652 80) 128),Z6008,(R u128 (R u80 Z1652 80) 128),(R u128 (R u80 Z1652 80) 128)⟩,⟨(R u49 Z2531 49),Z6973,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3793,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1167,Z5139,Z1167,Z1167⟩,⟨(R Z1946 u34 34),Z6198,(R Z1946 u34 34),(R Z1946 u34 34)⟩,⟨(R u120 Z2776 120),(R Z7336 u44 44),(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨Z491,(R (R Z4046 u8 8) u72 72),Z491,Z491⟩,⟨Z1353,Z5441,Z1353,Z1353⟩,⟨(R Z2210 u44 44),Z6458,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z2991,Z7680,Z2991,Z2991⟩⟩,⟨⟨(R u80 Z758 80),Z4730,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u93 Z1492 93),Z5667,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2356 109),Z6658,(R u109 Z2356 109),(R u109 Z2356 109)⟩,(R u128 Z3293 128)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3596,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u29 Z1051 29),(R (R Z4862 u8 8) u72 72),(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨(R u98 (R Z1763 u97 97) 98),Z6056,(R u98 (R Z1763 u97 97) 98),(R u98 (R Z1763 u97 97) 98)⟩,⟨(R u49 Z2586 49),Z7022,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z283,Z3861,Z283,Z283⟩,⟨Z1198,Z5209,Z1198,Z1198⟩,⟨Z1987,Z6262,Z1987,Z1987⟩,⟨(R u120 Z2822 120),(R Z7514 u28 28),(R u120 Z2822 120),(R u120 Z2822 120)⟩⟩,⟨⟨(R u12 Z519 12),Z4218,(R u12 Z519 12),(R u12 Z519 12)⟩,⟨(R Z1383 u28 28),Z5472,(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨Z2232,(R Z6498 u28 28),Z2232,Z2232⟩,⟨Z3012,(R Z7720 u28 28),Z3012,Z3012⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4771 u8 8) u72 72),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1509 29),Z5724,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 Z2395 45),Z6704,(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3327⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3689,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1106,(R (R Z4884 u8 8) u72 72),Z1106,Z1106⟩,⟨Z1818,Z6092,Z1818,Z1818⟩,⟨Z2626,(R Z7124 u28 28),Z2626,Z2626⟩⟩,⟨⟨(R Z321 u8 8),Z3885,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R u120 (R u84 Z1240 84) 120),Z5245,(R u120 (R u84 Z1240 84) 120),(R u120 (R u84 Z1240 84) 120)⟩,⟨(R u120 Z2070 120),Z6372,(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨(R u128 (R u120 Z2880 120) 128),Z7559,(R u128 (R u120 Z2880 120) 128),(R u128 (R u120 Z2880 120) 128)⟩⟩,⟨⟨(R Z563 u76 76),Z4434,(R Z563 u76 76),(R Z563 u76 76)⟩,⟨Z1404,(R Z5534 u103 103),Z1404,Z1404⟩,⟨(R (R Z2294 u76 76) u124 124),Z6578,(R (R Z2294 u76 76) u124 124),(R (R Z2294 u76 76) u124 124)⟩,⟨(R Z3050 u124 124),(R Z7798 u44 44),(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩,⟨⟨(R u84 Z925 84),(R (R Z4804 u8 8) u72 72),(R u84 Z925 84),(R u84 Z925 84)⟩,⟨(R u29 Z1557 29),Z5801,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R (R (R Z2461 u16 16) u44 44) u64 64),Z6801,(R (R (R Z2461 u16 16) u44 44) u64 64),(R (R (R Z2461 u16 16) u44 44) u64 64)⟩,Z3385⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3733,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1142,Z5106,Z1142,Z1142⟩,⟨(R u98 Z1858 98),(R Z6142 u44 44),(R u98 Z1858 98),(R u98 Z1858 98)⟩,⟨Z2731,(R Z7231 u44 44),Z2731,Z2731⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4011 u8 8) u72 72),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1327,(R Z5290 u103 103),Z1327,Z1327⟩,⟨(R (R Z2160 u34 34) u44 44),Z6416,(R (R Z2160 u34 34) u44 44),(R (R Z2160 u34 34) u44 44)⟩,⟨(R u113 Z2939 113),(R Z7635 u28 28),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R Z695 u16 16),Z4547,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u29 Z1471 29),Z5599,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u109 Z2322 109),Z6610,(R u109 Z2322 109),(R u109 Z2322 109)⟩,(R Z3181 u64 64)⟩,⟨⟨(R u84 Z970 84),(R (R Z4824 u8 8) u72 72),(R u84 Z970 84),(R u84 Z970 84)⟩,⟨(R u93 Z1595 93),Z5968,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u113 Z2506 113),Z6869,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3488⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3559,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z1031 84),(R (R Z4848 u8 8) u72 72),(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨(R u98 Z1749 98),Z6016,(R u98 Z1749 98),(R u98 Z1749 98)⟩,⟨(R u113 Z2552 113),(R (R Z6985 u28 28) u44 44),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3811,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1180,Z5156,Z1180,Z1180⟩,⟨(R u98 Z1957 98),Z6214,(R u98 Z1957 98),(R u98 Z1957 98)⟩,⟨Z2785,(R Z7363 u44 44),Z2785,Z2785⟩⟩,⟨⟨Z503,Z4139,Z503,Z503⟩,⟨Z1357,(R Z5446 u103 103),Z1357,Z1357⟩,⟨(R Z2214 u44 44),(R Z6466 u44 44),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R Z2995 u124 124),(R Z7702 u28 28),(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨Z776,(R (R Z4756 u8 8) u72 72),Z776,Z776⟩,⟨(R u93 Z1496 93),Z5679,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2361 109),Z6668,(R u109 Z2361 109),(R u109 Z2361 109)⟩,(R u128 Z3300 128)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3616,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u93 Z1076 93),(R (R (R Z4868 u8 8) u72 72) u103 103),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1774,Z6068,Z1774,Z1774⟩,⟨(R u49 Z2590 49),(R Z7088 u44 44),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z293,Z3868,Z293,Z293⟩,⟨Z1203,Z5215,Z1203,Z1203⟩,⟨Z1996,Z6274,Z1996,Z1996⟩,⟨(R u120 Z2867 120),Z7534,(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨Z538,Z4318,Z538,Z538⟩,⟨Z1389,(R Z5486 u103 103),Z1389,Z1389⟩,⟨Z2237,(R (R Z6508 u28 28) u44 44),Z2237,Z2237⟩,⟨Z3025,(R Z7730 u28 28),Z3025,Z3025⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z4775 u8 8) u72 72),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1529 93),Z5736,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u109 Z2409 109),(R Z6724 u44 44),(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3339⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3696,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1111,(R (R Z4892 u8 8) u72 72),Z1111,Z1111⟩,⟨Z1837,Z6108,Z1837,Z1837⟩,⟨(R u120 (R u84 Z2661 84) 120),(R Z7145 u44 44),(R u120 (R u84 Z2661 84) 120),(R u120 (R u84 Z2661 84) 120)⟩⟩,⟨⟨(R Z347 u72 72),(R (R Z3982 u8 8) u72 72),(R Z347 u72 72),(R Z347 u72 72)⟩,⟨(R u29 Z1255 29),(R Z5250 u103 103),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u45 Z2084 45),Z6380,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u128 (R u120 Z2884 120) 128),(R Z7585 u28 28),(R u128 (R u120 Z2884 120) 128),(R u128 (R u120 Z2884 120) 128)⟩⟩,⟨⟨(R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44),Z4443,(R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44),(R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44)⟩,⟨Z1408,Z5550,Z1408,Z1408⟩,⟨(R u45 Z2301 45),Z6586,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R (R u60 (R (R Z3077 u28 28) u44 44) 60) u64 64),Z7810,(R (R u60 (R (R Z3077 u28 28) u44 44) 60) u64 64),(R (R u60 (R (R Z3077 u28 28) u44 44) 60) u64 64)⟩⟩,⟨⟨Z934,(R (R Z4808 u8 8) u72 72),Z934,Z934⟩,⟨(R u29 Z1567 29),(R Z5822 u103 103),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u128 (R u80 Z2477 80) 128),(R (R Z6832 u28 28) u44 44),(R u128 (R u80 Z2477 80) 128),(R u128 (R u80 Z2477 80) 128)⟩,Z3434⟩⟩,⟨⟨⟨Z141,Z3758,Z141,Z141⟩,⟨Z1146,Z5116,Z1146,Z1146⟩,⟨Z1869,Z6150,Z1869,Z1869⟩,⟨Z2754,(R (R Z7241 u28 28) u44 44),Z2754,Z2754⟩⟩,⟨⟨(R u65 Z452 65),(R (R (R Z4018 u8 8) u72 72) u103 103),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1335,Z5312,Z1335,Z1335⟩,⟨(R u98 Z2171 98),(R Z6424 u44 44),(R u98 Z2171 98),(R u98 Z2171 98)⟩,⟨Z2953,Z7654,Z2953,Z2953⟩⟩,⟨⟨(R u80 Z711 80),Z4587,(R u80 Z711 80),(R u80 Z711 80)⟩,⟨(R u29 Z1475 29),Z5623,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u109 Z2326 109),Z6620,(R u109 Z2326 109),(R u109 Z2326 109)⟩,(R u128 Z3197 128)⟩,⟨⟨Z980,(R (R Z4828 u8 8) u72 72),Z980,Z980⟩,⟨(R (R Z1628 u28 28) u64 64),Z5980,(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨(R u113 Z2511 113),Z6876,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3498⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3572,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u84 Z1036 84),(R (R Z4852 u8 8) u72 72),(R u84 Z1036 84),(R u84 Z1036 84)⟩,⟨(R u98 Z1753 98),Z6034,(R u98 Z1753 98),(R u98 Z1753 98)⟩,⟨(R u113 (R u98 Z2556 98) 113),Z7004,(R u113 (R u98 Z2556 98) 113),(R u113 (R u98 Z2556 98) 113)⟩⟩,⟨⟨Z256,Z3824,Z256,Z256⟩,⟨Z1190,Z5164,Z1190,Z1190⟩,⟨(R u98 Z1963 98),Z6228,(R u98 Z1963 98),(R u98 Z1963 98)⟩,⟨Z2805,Z7383,Z2805,Z2805⟩⟩,⟨⟨(R Z507 u76 76),Z4162,(R Z507 u76 76),(R Z507 u76 76)⟩,⟨Z1374,(R Z5456 u103 103),Z1374,Z1374⟩,⟨Z2221,Z6474,Z2221,Z2221⟩,⟨Z2999,(R Z7708 u28 28),Z2999,Z2999⟩⟩,⟨⟨(R u80 Z819 80),(R (R (R Z4760 u8 8) u72 72) u103 103),(R u80 Z819 80),(R u80 Z819 80)⟩,⟨(R u29 Z1501 29),Z5701,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2365 109),Z6680,(R u109 Z2365 109),(R u109 Z2365 109)⟩,(R u128 (R u120 Z3310 120) 128)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3642,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u93 Z1088 93),(R (R Z4874 u8 8) u72 72),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1799,(R Z6076 u44 44),Z1799,Z1799⟩,⟨(R u113 Z2604 113),Z7103,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R Z297 u72 72),Z3876,(R Z297 u72 72),(R Z297 u72 72)⟩,⟨(R (R (R Z1227 u8 8) u20 20) u56 56),Z5225,(R (R (R Z1227 u8 8) u20 20) u56 56),(R (R (R Z1227 u8 8) u20 20) u56 56)⟩,⟨Z2032,Z6350,Z2032,Z2032⟩,⟨(R u120 Z2872 120),Z7541,(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩,⟨⟨Z555,(R Z4338 u103 103),Z555,Z555⟩,⟨Z1393,Z5508,Z1393,Z1393⟩,⟨Z2241,(R Z6518 u28 28),Z2241,Z2241⟩,⟨Z3042,(R Z7776 u44 44),Z3042,Z3042⟩⟩,⟨⟨(R Z904 u20 20),(R (R Z4779 u8 8) u72 72),(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R u93 Z1534 93),Z5774,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 Z2421 109),Z6743,(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3357⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3708,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1119,(R (R Z4903 u8 8) u72 72),Z1119,Z1119⟩,⟨(R u98 Z1848 98),Z6120,(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨(R u49 Z2693 49),(R Z7153 u44 44),(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),(R (R Z3994 u8 8) u72 72),(R (R Z351 u72 72) u103 103),(R (R Z351 u72 72) u103 103)⟩,⟨(R u93 Z1287 93),Z5267,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u109 Z2116 109),Z6388,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u49 Z2902 49),Z7603,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4466,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1412,Z5558,Z1412,Z1412⟩,⟨(R u109 Z2314 109),Z6594,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z7823 u44 44),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R Z957 u20 20),(R (R Z4814 u8 8) u72 72),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R u93 Z1581 93),Z5874,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u128 (R u80 Z2481 80) 128),Z6854,(R u128 (R u80 Z2481 80) 128),(R u128 (R u80 Z2481 80) 128)⟩,Z3455⟩⟩,⟨⟨⟨(R u84 Z177 84),Z3763,(R u84 Z177 84),(R u84 Z177 84)⟩,⟨Z1153,Z5126,Z1153,Z1153⟩,⟨Z1894,Z6158,Z1894,Z1894⟩,⟨(R u120 Z2764 120),(R Z7273 u44 44),(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨(R u12 Z462 12),(R (R Z4025 u8 8) u72 72),(R u12 Z462 12),(R u12 Z462 12)⟩,⟨Z1344,Z5421,Z1344,Z1344⟩,⟨Z2178,Z6432,Z2178,Z2178⟩,⟨(R u60 Z2962 60),Z7661,(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨Z724,(R Z4622 u103 103),Z724,Z724⟩,⟨(R u93 Z1484 93),Z5652,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2331 45),(R Z6632 u44 44),(R u45 Z2331 45),(R u45 Z2331 45)⟩,(R Z3232 u64 64)⟩,⟨⟨(R u84 Z1017 84),(R (R Z4832 u8 8) u72 72),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R (R (R Z1632 u16 16) u28 28) u64 64),(R Z5988 u28 28),(R (R (R Z1632 u16 16) u28 28) u64 64),(R (R (R Z1632 u16 16) u28 28) u64 64)⟩,⟨(R u113 Z2519 113),(R Z6910 u44 44),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3505⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u97 97),Z3589,(R (R u65 Z34 65) u97 97),(R (R u65 Z34 65) u97 97)⟩,⟨(R u84 Z1040 84),(R (R Z4858 u8 8) u72 72),(R u84 Z1040 84),(R u84 Z1040 84)⟩,⟨(R u98 (R Z1759 u97 97) 98),Z6048,(R u98 (R Z1759 u97 97) 98),(R u98 (R Z1759 u97 97) 98)⟩,⟨(R u49 Z2576 49),Z7014,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R Z270 u8 8),Z3854,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1194,Z5173,Z1194,Z1194⟩,⟨Z1974,Z6246,Z1974,Z1974⟩,⟨(R u120 Z2815 120),Z7503,(R u120 Z2815 120),(R u120 Z2815 120)⟩⟩,⟨⟨Z512,Z4194,Z512,Z512⟩,⟨Z1378,Z5463,Z1378,Z1378⟩,⟨Z2225,Z6482,Z2225,Z2225⟩,⟨(R u60 Z3004 60),(R (R Z7714 u28 28) u44 44),(R u60 Z3004 60),(R u60 Z3004 60)⟩⟩,⟨⟨(R u80 (R Z827 u72 72) 80),(R (R Z4766 u8 8) u72 72),(R u80 (R Z827 u72 72) 80),(R u80 (R Z827 u72 72) 80)⟩,⟨(R u29 Z1505 29),(R Z5717 u103 103),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2385 45),Z6684,(R u45 Z2385 45),(R u45 Z2385 45)⟩,Z3319⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),Z3665,(R u98 (R u65 Z70 65) 98),(R u98 (R u65 Z70 65) 98)⟩,⟨Z1099,(R (R (R Z4878 u8 8) u72 72) u103 103),Z1099,Z1099⟩,⟨(R (R Z1813 u97 97) u103 103),Z6084,(R (R Z1813 u97 97) u103 103),(R (R Z1813 u97 97) u103 103)⟩,⟨(R u113 Z2614 113),Z7115,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z315,Z3881,Z315,Z315⟩,⟨(R u84 Z1232 84),Z5234,(R u84 Z1232 84),(R u84 Z1232 84)⟩,⟨(R (R Z2054 u8 8) u56 56),(R Z6358 u28 28),(R (R Z2054 u8 8) u56 56),(R (R Z2054 u8 8) u56 56)⟩,⟨(R u120 Z2876 120),(R Z7546 u44 44),(R u120 Z2876 120),(R u120 Z2876 120)⟩⟩,⟨⟨(R Z559 u76 76),Z4414,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨Z1400,Z5526,Z1400,Z1400⟩,⟨(R Z2290 u76 76),Z6570,(R Z2290 u76 76),(R Z2290 u76 76)⟩,⟨(R Z3046 u124 124),Z7783,(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩,⟨⟨(R u84 Z921 84),(R (R Z4800 u8 8) u72 72),(R u84 Z921 84),(R u84 Z921 84)⟩,⟨Z1553,(R Z5789 u103 103),Z1553,Z1553⟩,⟨(R (R Z2457 u16 16) u44 44),(R Z6772 u44 44),(R (R Z2457 u16 16) u44 44),(R (R Z2457 u16 16) u44 44)⟩,Z3373⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3718,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1133,Z5088,Z1133,Z1133⟩,⟨Z1853,Z6134,Z1853,Z1853⟩,⟨(R u113 Z2714 113),Z7165,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4003 u8 8) u72 72),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1304,Z5278,Z1304,Z1304⟩,⟨Z2136,Z6402,Z2136,Z2136⟩,⟨(R u113 Z2927 113),(R Z7616 u44 44),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4506,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u84 Z1450 84),Z5571,(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R u109 Z2318 109),(R Z6603 u44 44),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7844,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z962,(R (R (R Z4818 u8 8) u72 72) u103 103),Z962,Z962⟩,⟨(R u93 Z1591 93),Z5958,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2494 49),(R Z6863 u44 44),(R u49 Z2494 49),(R u49 Z2494 49)⟩,Z3462⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3769,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1160,(R Z5130 u103 103),Z1160,Z1160⟩,⟨(R (R Z1920 u97 97) u103 103),Z6184,(R (R Z1920 u97 97) u103 103),(R (R Z1920 u97 97) u103 103)⟩,⟨(R u120 Z2772 120),Z7290,(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨(R u12 Z472 12),(R (R Z4030 u8 8) u72 72),(R u12 Z472 12),(R u12 Z472 12)⟩,⟨Z1348,Z5429,Z1348,Z1348⟩,⟨Z2185,Z6442,Z2185,Z2185⟩,⟨Z2979,(R Z7667 u44 44),Z2979,Z2979⟩⟩,⟨⟨(R Z748 u16 16),Z4666,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u93 Z1488 93),Z5657,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2336 45),(R Z6640 u44 44),(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3237⟩,⟨⟨(R u84 Z1023 84),(R (R Z4838 u8 8) u72 72),(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨(R u128 (R u80 Z1648 80) 128),Z6000,(R u128 (R u80 Z1648 80) 128),(R u128 (R u80 Z1648 80) 128)⟩,⟨(R u49 Z2524 49),Z6951,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3531⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33021 ok33021)
