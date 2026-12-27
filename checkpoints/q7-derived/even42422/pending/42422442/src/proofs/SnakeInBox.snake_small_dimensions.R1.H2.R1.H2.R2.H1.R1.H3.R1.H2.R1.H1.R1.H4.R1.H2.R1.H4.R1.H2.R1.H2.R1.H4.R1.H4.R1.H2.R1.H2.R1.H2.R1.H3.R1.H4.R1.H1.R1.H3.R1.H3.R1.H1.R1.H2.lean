import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H3_R1_H3_R1_H1_R1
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
private def s28252 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 864780748853870616) (lf 57349) (lf 57349)) (node (lf 352291) (lf 810731501447970840) (lf 352291) (lf 352291)) (node (lf 125357547602052) (lf 1130485979371716622) (lf 125357547602052) (lf 125357547602052)) (node (lf 16577781943) (lf 135250937036836) (lf 16577781943) (lf 16577781943))) (node (node (lf 1122313) (lf 100067102187574) (lf 1122313) (lf 1122313)) (node (lf 97318390243469) (lf 85768350040092) (lf 97318390243469) (lf 97318390243469)) (node (lf 12544308436063486509076) (lf 11812429872) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 3375389) (lf 891809490222497840) (lf 3375389) (lf 3375389))) (node (node (lf 1204243) (lf 107215269298240) (lf 1204243) (lf 1204243)) (node (lf 101716973625493) (lf 963875884916981824) (lf 101716973625493) (lf 101716973625493)) (node (lf 1827031) (lf 1071953478740197424) (lf 1827031) (lf 1827031)) (lf 3293511)) (node (node (lf 7896026205551489900678) (lf 95662343831568) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 2056381) (lf 963875879145504832) (lf 2056381) (lf 2056381)) (node (lf 197919140266056) (lf 9127657480) (lf 197919140266056) (lf 197919140266056)) (lf 3252619))) (node (node (node (lf 1204363) (lf 783712101566103580) (lf 1204363) (lf 1204363)) (node (lf 99517413499013) (lf 83569326784536) (lf 99517413499013) (lf 99517413499013)) (node (lf 57730333745221) (lf 85221681463310) (lf 57730333745221) (lf 57730333745221)) (node (lf 140753998905528) (lf 129754184122416) (lf 140753998905528) (lf 140753998905528))) (node (node (lf 9597722763) (lf 810743593928343587) (lf 9597722763) (lf 9597722763)) (node (lf 61026049810447) (lf 7895990176750040891422) (lf 61026049810447) (lf 61026049810447)) (node (lf 135804250415255) (lf 16846274670) (lf 135804250415255) (lf 135804250415255)) (lf 3309861)) (node (node (lf 83417800140907063963435012) (lf 117658683621460) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 65424633258007) (lf 819750794525327406) (lf 65424633258007) (lf 65424633258007)) (node (lf 1876131) (lf 972885282054144068) (lf 1876131) (lf 1876131)) (lf 3408215)) (node (node (lf 10330573028832560988168) (lf 105557948629008) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 4094074909) (lf 698139315229851656) (lf 4094074909) (lf 4094074909)) (node (lf 130307833233580) (lf 101164465455116) (lf 130307833233580) (lf 130307833233580)) (lf 3441023))) (node (node (node (lf 4630814725) (lf 963856087936163868) (lf 4630814725) (lf 4630814725)) (node (lf 100617059360903) (lf 864785696924631068) (lf 100617059360903) (lf 100617059360903)) (node (lf 59928551661581) (lf 1130512368053829652) (lf 59928551661581) (lf 59928551661581)) (node (lf 3195139) (lf 134153572876356) (lf 3195139) (lf 3195139))) (node (node (lf 774704907278172292) (lf 95663954616366) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 167130062790702) (lf 7896071241543333707806) (lf 167130062790702) (lf 167130062790702)) (node (lf 53332287332377) (lf 90170356203556) (lf 53332287332377) (lf 53332287332377)) (lf 3195187)) (node (node (lf 30238247673875) (lf 83567715745808) (lf 30238247673875) (lf 30238247673875)) (node (lf 31339772813337) (lf 963865984212058158) (lf 31339772813337) (lf 31339772813337)) (node (lf 7852564549) (lf 1071965573368102982) (lf 7852564549) (lf 7852564549)) (lf 3162467)) (node (node (lf 237595) (lf 7084252369413516525592) (lf 237595) (lf 237595)) (node (lf 864796144030826654) (lf 1071941932593037320) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 2105521) (lf 118756785979406) (lf 2105521) (lf 2105521)) (lf 98966985670672))) (node (node (node (lf 1543626759) (lf 86866519416862) (lf 1543626759) (lf 1543626759)) (node (lf 101166211170440) (lf 810733699934355484) (lf 101166211170440) (lf 101166211170440)) (node (lf 16040648847) (lf 1130511268676403222) (lf 16040648847) (lf 16040648847)) (node (lf 3244301) (lf 16375513192) (lf 3244301) (lf 3244301))) (node (node (lf 11745222795) (lf 878307492667850806) (lf 11745222795) (lf 11745222795)) (node (lf 12148170899) (lf 95669055127598) (lf 12148170899) (lf 12148170899)) (node (lf 2056415) (lf 137999850209318) (lf 2056415) (lf 2056415)) (lf 3350935)) (node (node (lf 100615985504407) (lf 819741997224149008) (lf 100615985504407) (lf 100615985504407)) (node (lf 12953526453) (lf 98962489573428) (lf 12953526453) (lf 12953526453)) (node (lf 7449927751) (lf 138005084799080) (lf 7449927751) (lf 7449927751)) (lf 3260781)) (node (node (lf 990895282651873428) (lf 819749700382408728) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 614467) (lf 1130511268005314572) (lf 614467) (lf 614467)) (node (lf 7852564533) (lf 96767089967126) (lf 7852564533) (lf 7852564533)) (lf 117660831105040)))) (node (node (node (node (lf 286739) (lf 83567984533528) (lf 286739) (lf 286739)) (node (lf 1400995) (lf 819738700165857304) (lf 1400995) (lf 1400995)) (node (lf 12027736542807803314182) (lf 1130493675953225742) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 16577896665) (lf 107763280150566) (lf 16577896665) (lf 16577896665))) (node (node (lf 9740205138888510980100) (lf 105564659540032) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 8707709976289488486564) (lf 783720903766032414) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 65426915254295) (lf 13154607172) (lf 65426915254295) (lf 65426915254295)) (node (lf 3490077) (lf 7969885260326791331908) (lf 3490077) (lf 3490077))) (node (node (lf 10134659219) (lf 105564055797824) (lf 10134659219) (lf 10134659219)) (node (lf 134702859460757) (lf 117659287601228) (lf 134702859460757) (lf 134702859460757)) (node (lf 193520556818520) (lf 1130511270958104632) (lf 193520556818520) (lf 193520556818520)) (lf 3195211)) (node (node (lf 31337759301653) (lf 819754091852234768) (lf 31337759301653) (lf 31337759301653)) (node (lf 2056383) (lf 105559559340096) (lf 2056383) (lf 2056383)) (node (lf 7315742763) (lf 7231952413996934955016) (lf 7315742763) (lf 7315742763)) (lf 3187075))) (node (node (node (lf 1597587) (lf 819744752848519196) (lf 1597587) (lf 1597587)) (node (lf 1368103) (lf 774706007795548188) (lf 1368103) (lf 1368103)) (node (lf 12101532535098123534404) (lf 1130534357884059662) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 25502318700) (lf 17181311024) (lf 25502318700) (lf 25502318700))) (node (node (lf 7453250302387237781643) (lf 864786790262095907) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 97318524477583) (lf 810734799445983262) (lf 97318524477583) (lf 97318524477583)) (node (lf 8191327264458147414166) (lf 16846340214) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3260711)) (node (node (lf 99516339626131) (lf 10939531348) (lf 99516339626131) (lf 99516339626131)) (node (lf 11437512781245968695318) (lf 864786790799114286) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 1892515) (lf 1062957274601717828) (lf 1892515) (lf 1892515)) (lf 3391835)) (node (node (lf 119307280507029) (lf 105559559241744) (lf 119307280507029) (lf 119307280507029)) (node (lf 12953559213) (lf 738675560167014408) (lf 12953559213) (lf 12953559213)) (node (lf 1648378493627318318) (lf 9396092940) (lf 1648378493627318318) (lf 1648378493627318318)) (lf 117660831105059))) (node (node (node (lf 13221568645) (lf 85768349966364) (lf 13221568645) (lf 13221568645)) (node (lf 12416508069) (lf 963864888726962204) (lf 12416508069) (lf 12416508069)) (node (lf 1495254455082844172) (lf 1130533258775068692) (lf 1495254455082844172) (lf 1495254455082844172)) (node (lf 3293443) (lf 13288407110) (lf 3293443) (lf 3293443))) (node (node (lf 774704907278172292) (lf 878307492533633076) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 11879702701) (lf 963857187447865374) (lf 11879702701) (lf 11879702701)) (node (lf 14564376728) (lf 1130534359360454692) (lf 14564376728) (lf 14564376728)) (lf 3506485)) (node (node (lf 47832447000599) (lf 711654505045000208) (lf 47832447000599) (lf 47832447000599)) (node (lf 106115288719541) (lf 819754093865517108) (lf 106115288719541) (lf 106115288719541)) (node (lf 15906676933) (lf 140754334302278) (lf 15906676933) (lf 15906676933)) (lf 3309923)) (node (node (lf 1302683) (lf 702645111196188696) (lf 1302683) (lf 1302683)) (node (lf 175926223011896) (lf 698136016963354636) (lf 175926223011896) (lf 175926223011896)) (node (lf 7986896947) (lf 134149948997646) (lf 7986896947) (lf 7986896947)) (lf 105557411520528))) (node (node (node (lf 4764917767) (lf 107212987596830) (lf 4764917767) (lf 4764917767)) (node (lf 7181033515) (lf 819740899189112860) (lf 7181033515) (lf 7181033515)) (node (lf 5704933395) (lf 85222218334230) (lf 5704933395) (lf 5704933395)) (node (lf 3408145) (lf 135255903092846) (lf 3408145) (lf 3408145))) (node (node (lf 11745353871) (lf 100061195821110) (lf 11745353871) (lf 11745353871)) (node (lf 8929043885775664726162) (lf 98967589847092) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1728667) (lf 1130534359494672422) (lf 1728667) (lf 1728667)) (lf 3473729)) (node (node (lf 118209782161559) (lf 86867861291024) (lf 118209782161559) (lf 118209782161559)) (node (lf 12953526425) (lf 864791189114060854) (lf 12953526425) (lf 12953526425)) (node (lf 6912794663) (lf 1130537662861443182) (lf 6912794663) (lf 6912794663)) (lf 3211631)) (node (node (lf 1288046537603203086) (lf 963864888458526744) (lf 1288046537603203086) (lf 1288046537603203086)) (node (lf 1663171) (lf 1130522263121756172) (lf 1663171) (lf 1663171)) (node (lf 16443547829) (lf 10067181590) (lf 16443547829) (lf 16443547829)) (lf 702645109250031640)))) (node (node (node (node (lf 1138821) (lf 83569326710808) (lf 1138821) (lf 1138821)) (node (lf 1315106069256880132) (lf 864774696171208728) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 14430036103) (lf 1130500273023090702) (lf 14430036103) (lf 14430036103)) (node (lf 16577667257) (lf 134151559610406) (lf 16577667257) (lf 16577667257))) (node (node (lf 10268778631) (lf 11544059980) (lf 10268778631) (lf 10268778631)) (node (lf 8707709976289488437388) (lf 94568603779102) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 103366625961301253300994070) (lf 16845946950) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (lf 3440927)) (node (node (lf 46730922074131) (lf 10939433032) (lf 46730922074131) (lf 46730922074131)) (node (lf 9002857885867424759956) (lf 117659287683158) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 827459) (lf 138001058168888) (lf 827459) (lf 827459)) (lf 3457357)) (node (node (lf 48932092846103) (lf 963869282075574288) (lf 48932092846103) (lf 48932092846103)) (node (lf 1400987) (lf 5637767240) (lf 1400987) (lf 1400987)) (node (lf 16040960235) (lf 7969885227341442498568) (lf 16040960235) (lf 16040960235)) (lf 3416479))) (node (node (node (lf 1409359877) (lf 864780749122306076) (lf 1409359877) (lf 1409359877)) (node (lf 10847144907794593103878) (lf 7084261378811794538524) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 7181279307) (lf 738675560972320788) (lf 7181279307) (lf 7181279307)) (node (lf 208914994790460) (lf 12348883000) (lf 208914994790460) (lf 208914994790460))) (node (node (lf 42333143932939) (lf 107214061240366) (lf 42333143932939) (lf 42333143932939)) (node (lf 7010555477762724118670) (lf 7084369466302363254814) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 9076798001593970114710) (lf 1130494776941264932) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3244331)) (node (node (lf 99516339626117) (lf 117660831187030) (lf 99516339626117) (lf 99516339626117)) (node (lf 7010591510958326464662) (lf 864786792409727022) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1876069) (lf 1130537660042870852) (lf 1876069) (lf 1876069)) (lf 3318163)) (node (node (lf 119309428007061) (lf 117653516222480) (lf 119309428007061) (lf 119309428007061)) (node (lf 12684992669) (lf 1130504670667014152) (lf 12684992669) (lf 12684992669)) (node (lf 16040911023) (lf 7231916387398939181068) (lf 16040911023) (lf 16040911023)) (lf 85766403489808))) (node (node (node (lf 11074183301) (lf 878297595452440606) (lf 11074183301) (lf 11074183301)) (node (lf 12416508041) (lf 7084333436405832597532) (lf 12416508041) (lf 12416508041)) (node (lf 1827015) (lf 10066550806) (lf 1827015) (lf 1827015)) (node (lf 3449251) (lf 14496366680) (lf 3449251) (lf 3449251))) (node (node (lf 25839664226315) (lf 98966985932852) (lf 25839664226315) (lf 25839664226315)) (node (lf 12953460909) (lf 963857188119035934) (lf 12953460909) (lf 12953460909)) (node (lf 1558297153620230170) (lf 1130500274633703462) (lf 1558297153620230170) (lf 1558297153620230170)) (lf 3506487)) (node (node (lf 47832447049751) (lf 819740897712504848) (lf 47832447049751) (lf 47832447049751)) (node (lf 12953526455) (lf 864790089602433076) (lf 12953526455) (lf 12953526455)) (node (lf 15369543845) (lf 1130534362850115672) (lf 15369543845) (lf 15369543845)) (lf 3228009)) (node (node (lf 10478020865789331144716) (lf 6715326495137909162008) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 9445602264933595545776) (lf 16845471756) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 16577880275) (lf 96766955749396) (lf 16577880275) (lf 16577880275)) (lf 10939334672))) (node (node (node (lf 11208302727) (lf 86867861594142) (lf 11208302727) (lf 11208302727)) (node (lf 15772000427) (lf 864776895194464284) (lf 15772000427) (lf 15772000427)) (node (lf 64327403610181) (lf 1130534358420930582) (lf 64327403610181) (lf 64327403610181)) (node (lf 3391763) (lf 1153029267886997542) (lf 3391763) (lf 3391763))) (node (node (lf 26939175854089) (lf 107214598307894) (lf 26939175854089) (lf 26939175854089)) (node (lf 31339638464533) (lf 864791195556511798) (lf 31339638464533) (lf 31339638464533)) (node (lf 1810588) (lf 882802294390292528) (lf 1810588) (lf 1810588)) (lf 3195205)) (node (node (lf 100615985488007) (lf 105564659515408) (lf 100615985488007) (lf 100615985488007)) (node (lf 499763) (lf 100062001168438) (lf 499763) (lf 499763)) (node (lf 16577781959) (lf 78074452492296) (lf 16577781959) (lf 16577781959)) (lf 3309935)) (node (node (lf 105014031999119) (lf 7084333434206809341976) (lf 105014031999119) (lf 105014031999119)) (node (lf 46734412128261) (lf 1130533258238197772) (lf 46734412128261) (lf 46734412128261)) (node (lf 7986896951) (lf 6789194535126662774806) (lf 7986896951) (lf 7986896951)) (lf 107213927677976)))) (node (node (node (node (lf 1138823) (lf 878288799225069596) (lf 1138823) (lf 1138823)) (node (lf 15369347237) (lf 864774697781821464) (lf 15369347237) (lf 15369347237)) (node (lf 40136939708425) (lf 891797947900542990) (lf 40136939708425) (lf 40136939708425)) (node (lf 17248755897) (lf 107763951239216) (lf 17248755897) (lf 17248755897))) (node (node (lf 1006739467) (lf 117659287601219) (lf 1006739467) (lf 1006739467)) (node (lf 26941189316623) (lf 94568603975710) (lf 26941189316623) (lf 26941189316623)) (node (lf 122610110881991) (lf 1269864) (lf 122610110881991) (lf 122610110881991)) (lf 3178789)) (node (node (lf 46732801155093) (lf 117660831105096) (lf 46732801155093) (lf 46732801155093)) (node (lf 1499191) (lf 810743596075876398) (lf 1499191) (lf 1499191)) (node (lf 106994141370981130044981282) (lf 1130538758749208632) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3424597)) (node (node (lf 48932092846089) (lf 100060658843664) (lf 48932092846089) (lf 48932092846089)) (node (lf 1548349) (lf 6443139148) (lf 1548349) (lf 1548349)) (node (lf 7315693645) (lf 82472767504396) (lf 7315693645) (lf 7315693645)) (lf 3539325))) (node (node (node (lf 2483134469) (lf 107212853280796) (lf 2483134469) (lf 2483134469)) (node (lf 15503581351) (lf 711654509474201628) (lf 15503581351) (lf 15503581351)) (node (lf 1663115) (lf 828747553519894548) (lf 1663115) (lf 1663115)) (node (lf 210014640652382) (lf 17181376568) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 9887580933094851559428) (lf 107214061338670) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 8781505959783715618958) (lf 819742000042917918) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 48934106603545) (lf 882795697320525860) (lf 48934106603545) (lf 48934106603545)) (lf 3178801)) (node (node (lf 810731505810817156) (lf 783709901133381648) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 9076653869361651826838) (lf 963865983540887598) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 7047258149) (lf 108862053875782) (lf 7047258149) (lf 7047258149)) (lf 3473761)) (node (node (lf 972878684850667668) (lf 774704908015468568) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 12953575583) (lf 1130512367248523272) (lf 12953575583) (lf 12953575583)) (node (lf 2105583) (lf 96766553096206) (lf 2105583) (lf 2105583)) (lf 11544059920))) (node (node (node (lf 1006706695) (lf 878307491057238046) (lf 1006706695) (lf 1006706695)) (node (lf 12416589961) (lf 783712103512260636) (lf 12416589961) (lf 12416589961)) (node (lf 1958031) (lf 1130494776001740822) (lf 1958031) (lf 1958031)) (node (lf 3211529) (lf 135254426697816) (lf 3211529) (lf 3211529))) (node (node (lf 81604190059559036492267526) (lf 98966986031156) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 1466419) (lf 95669054930990) (lf 1466419) (lf 1466419)) (node (lf 2056413) (lf 891803996086911014) (lf 2056413) (lf 2056413)) (lf 3326265)) (node (node (lf 87421443301523) (lf 963856087935844368) (lf 87421443301523) (lf 87421443301523)) (node (lf 1515703) (lf 98961684234292) (lf 1515703) (lf 1515703)) (node (lf 7986815079) (lf 138004547862632) (lf 7986815079) (lf 7986815079)) (lf 3506539)) (node (node (lf 103914386137229) (lf 7895918115857467949080) (lf 103914386137229) (lf 103914386137229)) (node (lf 1153027620096901296) (lf 792718755963994124) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 2007157) (lf 9932963860) (lf 2007157) (lf 2007157)) (lf 10939432976))) (node (node (node (lf 13355835527) (lf 107214062059566) (lf 13355835527) (lf 13355835527)) (node (lf 8633859947400709554314) (lf 864776896805077020) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 12544308436063486623812) (lf 16845668388) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 3277079) (lf 8781478938181588418608) (lf 3277079) (lf 3277079))) (node (node (lf 10035244958226898321416) (lf 107215269232704) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 93089501971846011145191444) (lf 100067101638710) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 6510338079) (lf 1130522265537675312) (lf 6510338079) (lf 6510338079)) (lf 3342661)) (node (node (lf 6715326495144419672198) (lf 117659287601168) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1564861) (lf 100062001266742) (lf 1564861) (lf 1564861)) (node (lf 1621353597059760200) (lf 101164197019656) (lf 1621353597059760200) (lf 1621353597059760200)) (lf 3277173)) (node (node (lf 999903581552459918) (lf 783709904489005080) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 15302435010) (lf 1107970729880502284) (lf 15302435010) (lf 15302435010)) (node (lf 13798700558169410289718) (lf 101166076067876) (lf 13798700558169410289718) (lf 13798700558169410289718)) (lf 878300893584719896))))) (node (node (node (node (node (lf 155653) (lf 864774695835664408) (lf 155653) (lf 155653)) (node (lf 417827) (lf 7896017195049270280216) (lf 417827) (lf 417827)) (node (lf 1630279) (lf 10403037198) (lf 1630279) (lf 1630279)) (node (lf 16577650871) (lf 17181212708) (lf 16577650871) (lf 16577650871))) (node (node (lf 40133315338247) (lf 107214598930486) (lf 40133315338247) (lf 40133315338247)) (node (lf 130304007577765) (lf 963856087936303132) (lf 130304007577765) (lf 130304007577765)) (node (lf 1761367) (lf 16845766704) (lf 1761367) (lf 1761367)) (node (lf 3391773) (lf 7305793459875714990136) (lf 3391773) (lf 3391773))) (node (node (lf 1543675923) (lf 963875879145439267) (lf 1543675923) (lf 1543675923)) (node (lf 134702591025317) (lf 105564659777600) (lf 134702591025317) (lf 134702591025317)) (node (lf 14967038111) (lf 1130537658700693552) (lf 14967038111) (lf 14967038111)) (lf 3342663)) (node (node (lf 7896026205551422750854) (lf 95663149137936) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1564851) (lf 105559559307328) (lf 1564851) (lf 1564851)) (node (lf 197919140249672) (lf 135249057988616) (lf 197919140249672) (lf 197919140249672)) (lf 3277175))) (node (node (node (lf 1335435) (lf 878297595318222876) (lf 1335435) (lf 1335435)) (node (lf 125906229502117) (lf 963853888913047576) (lf 125906229502117) (lf 125906229502117)) (node (lf 48933166948361) (lf 137998239596558) (lf 48933166948361) (lf 48933166948361)) (node (lf 140753864687800) (lf 130853695766576) (lf 140753864687800) (lf 140753864687800))) (node (node (lf 11476770955) (lf 810743601377476654) (lf 11476770955) (lf 11476770955)) (node (lf 61026049777679) (lf 783713203023888414) (lf 61026049777679) (lf 61026049777679)) (node (lf 118211661586583) (lf 16375832692) (lf 118211661586583) (lf 118211661586583)) (lf 3326245)) (node (node (lf 83418980840614172431630340) (lf 117653516222531) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 65424633159703) (lf 819750795330633774) (lf 65424633159703) (lf 65424633159703)) (node (lf 1925351) (lf 1130522266879852612) (lf 1925351) (lf 1925351)) (lf 3424599)) (node (node (lf 10330573028832560971784) (lf 105558217064464) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 499765) (lf 1130485978969063432) (lf 499765) (lf 499765)) (node (lf 1957999) (lf 107761535320076) (lf 1957999) (lf 1957999)) (lf 3506559))) (node (node (node (lf 9463472261) (lf 963877533110681628) (lf 9463472261) (lf 9463472261)) (node (lf 127005875364007) (lf 94568469561372) (lf 127005875364007) (lf 127005875364007)) (node (lf 1495254455082893380) (lf 972862741596012564) (lf 1495254455082893380) (lf 1495254455082893380)) (node (lf 3219847) (lf 135253084520516) (lf 3219847) (lf 3219847))) (node (node (lf 85771370446980) (lf 107214061436974) (lf 85771370446980) (lf 85771370446980)) (node (lf 167129056133136) (lf 864777996316704798) (lf 167129056133136) (lf 167129056133136)) (node (lf 48933972287513) (lf 1062939682415673380) (lf 48933972287513) (lf 48933972287513)) (lf 3277107)) (node (node (lf 17044108140551) (lf 83568521052176) (lf 17044108140551) (lf 17044108140551)) (node (lf 35737953558553) (lf 7084369478396991160372) (lf 35737953558553) (lf 35737953558553)) (node (lf 7852564517) (lf 1130534361642156102) (lf 7852564517) (lf 7852564517)) (lf 3195235)) (node (node (lf 253979) (lf 702645109585575960) (lf 253979) (lf 253979)) (node (lf 1581121) (lf 1130534357481406472) (lf 1581121) (lf 1581121)) (node (lf 140753462198448) (lf 9530310670) (lf 140753462198448) (lf 140753462198448)) (lf 98960543219728))) (node (node (node (lf 2617368583) (lf 107212987531294) (lf 2617368583) (lf 2617368583)) (node (lf 101166882275464) (lf 7896017197248293535772) (lf 101166882275464) (lf 101166882275464)) (node (lf 1071978770662473870) (lf 891797948437413910) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 3162383) (lf 16509747304) (lf 3162383) (lf 3162383))) (node (node (lf 96217938911367) (lf 100060390514742) (lf 96217938911367) (lf 96217938911367)) (node (lf 16308936883) (lf 819754099771097140) (lf 16308936883) (lf 16308936883)) (node (lf 1826971) (lf 1062940781927301158) (lf 1826971) (lf 1826971)) (lf 3375425)) (node (node (lf 118208171548823) (lf 864777994168942608) (lf 118208171548823) (lf 118208171548823)) (node (lf 12416622745) (lf 98962489638964) (lf 12416622745) (lf 12416622745)) (node (lf 7449927719) (lf 135250333057128) (lf 7449927719) (lf 7449927719)) (lf 3309933)) (node (node (lf 990895282651873420) (lf 864785696656195608) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 680003) (lf 891797947766325260) (lf 680003) (lf 680003)) (node (lf 7852433461) (lf 101165136543766) (lf 7852433461) (lf 7852433461)) (lf 6442737680)))) (node (node (node (node (lf 548883) (lf 89620398899224) (lf 548883) (lf 548883)) (node (lf 1466531) (lf 819738700702728216) (lf 1466531) (lf 1466531)) (node (lf 98531217821732469624815622) (lf 747682759824424974) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16577896633) (lf 108862791794726) (lf 16577896633) (lf 16577896633))) (node (node (lf 9740205143286557491204) (lf 107215270019136) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 8707655931444491223180) (lf 810742501530304542) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 65426781003799) (lf 16845930564) (lf 65426781003799) (lf 65426781003799)) (node (lf 3522845) (lf 1153030369411907652) (lf 3522845) (lf 3522845))) (node (node (lf 7748434236364146507923) (lf 105559559266368) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 134702322458773) (lf 11543511116) (lf 134702322458773) (lf 134702322458773)) (node (lf 23623114846) (lf 891813891691561016) (lf 23623114846) (lf 23623114846)) (lf 3244363)) (node (node (lf 48929945346069) (lf 864790088797028368) (lf 48929945346069) (lf 48929945346069)) (node (lf 1466539) (lf 963875879145603136) (lf 1466539) (lf 1466539)) (node (lf 7449960523) (lf 7305739390291907379208) (lf 7449960523) (lf 7449960523)) (lf 3219847))) (node (node (node (lf 7158066364012550996100) (lf 819740898585133084) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 56628540203047) (lf 6420178592157042720796) (lf 56628540203047) (lf 56628540203047)) (node (lf 12101460469257547055112) (lf 1130538755930636302) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 208914994790460) (lf 107764488110136) (lf 208914994790460) (lf 208914994790460))) (node (node (lf 1155085) (lf 864786796906020910) (lf 1155085) (lf 1155085)) (node (lf 131403519221927) (lf 810734799982854174) (lf 131403519221927) (lf 131403519221927)) (node (lf 9076798002144061571222) (lf 2097179) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3309863)) (node (node (lf 86321931657349) (lf 6443139139) (lf 86321931657349) (lf 86321931657349)) (node (lf 11437512780695877238806) (lf 864786791067549742) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1990851) (lf 1130533261996294212) (lf 1990851) (lf 1990851)) (lf 3440987)) (node (node (lf 101715094462601) (lf 5637734416) (lf 101715094462601) (lf 101715094462601)) (node (lf 12953559197) (lf 1130493675550572552) (lf 12953559197) (lf 12953559197)) (node (lf 1958123) (lf 134149814779916) (lf 1958123) (lf 1958123)) (lf 83567380201488))) (node (node (node (lf 10000375941) (lf 107212853477404) (lf 10000375941) (lf 10000375941)) (node (lf 11208532105) (lf 94568469757980) (lf 11208532105) (lf 11208532105)) (node (lf 1663175) (lf 1071941933398343700) (lf 1663175) (lf 1663175)) (node (lf 3326211) (lf 134153707094086) (lf 3326211) (lf 3326211))) (node (node (lf 94568470126724) (lf 98960878886964) (lf 94568470126724) (lf 94568470126724)) (node (lf 12953460911) (lf 86867861667870) (lf 12953460911) (lf 12953460911)) (node (lf 778323) (lf 1130537657895387172) (lf 778323) (lf 778323)) (lf 3522869)) (node (node (lf 30238650327059) (lf 94568469200912) (lf 30238650327059) (lf 30238650327059)) (node (lf 12416639157) (lf 7896026217641687826484) (lf 12416639157) (lf 12416639157)) (node (lf 15906676901) (lf 118757658525784) (lf 15906676901) (lf 15906676901)) (lf 3342691)) (node (node (lf 1269907) (lf 774706007527112728) (lf 1269907) (lf 1269907)) (node (lf 175926223011888) (lf 698139315498287116) (lf 175926223011888) (lf 175926223011888)) (node (lf 16577896691) (lf 135249460641806) (lf 16577896691) (lf 16577896691)) (lf 105564055535632))) (node (node (node (lf 4765048839) (lf 963859941058854942) (lf 4765048839) (lf 4765048839)) (node (lf 10994736874783047434250) (lf 819740899725983772) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 16309215443) (lf 137998776467478) (lf 16309215443) (lf 16309215443)) (node (lf 3457297) (lf 135256305746036) (lf 3457297) (lf 3457297))) (node (node (lf 783713206178758790) (lf 107214598209590) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 1482805) (lf 98967589912628) (lf 1482805) (lf 1482805)) (node (lf 2056395) (lf 1130537658029604902) (lf 2056395) (lf 2056395)) (lf 3506497)) (node (node (lf 100615985488019) (lf 95669054717968) (lf 100615985488019) (lf 100615985488019)) (node (lf 1581241) (lf 864791189650931766) (lf 1581241) (lf 1581241)) (node (lf 16577847527) (lf 1130538762373087342) (lf 16577847527) (lf 16577847527)) (lf 3244399)) (node (node (lf 10551960965571011592206) (lf 94568201322520) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1728707) (lf 85221547245580) (lf 1728707) (lf 1728707)) (node (lf 134706416615604) (lf 135249997512726) (lf 134706416615604) (lf 134706416615604)) (lf 711652308504789016)))) (node (node (node (node (lf 1204357) (lf 107212585041944) (lf 1204357) (lf 1204357)) (node (lf 10773348927598900822020) (lf 864774696439644184) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1035945575395639430) (lf 1130504671069667342) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 17248985305) (lf 135251071254566) (lf 17248985305) (lf 17248985305))) (node (node (lf 10268778629) (lf 13087637580) (lf 10268778629) (lf 10268778629)) (node (lf 1433647) (lf 94568603811870) (lf 1433647) (lf 1433647)) (node (lf 103367511432038939215151126) (lf 14496235547) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3473695)) (node (node (lf 29139004465171) (lf 5637734467) (lf 29139004465171) (lf 29139004465171)) (node (lf 9002839869819446395028) (lf 6715425586424339398702) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 843843) (lf 1130533261190987832) (lf 843843) (lf 843843)) (lf 3490125)) (node (node (lf 31337759285257) (lf 98962489376784) (lf 31337759285257) (lf 31337759285257)) (node (lf 2056363) (lf 117653516157000) (lf 2056363) (lf 2056363)) (node (lf 9224444023324234301610) (lf 972852293282758664) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3441021))) (node (node (node (lf 2483101701) (lf 864776894858919964) (lf 2483101701) (lf 2483101701)) (node (lf 10847144912192639614982) (lf 711654508132024348) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 5167996939) (lf 1130493676355878932) (lf 5167996939) (lf 5167996939)) (node (lf 25636552814) (lf 130854232637496) (lf 25636552814) (lf 25636552814))) (node (node (lf 42332338626565) (lf 95662612267043) (lf 42332338626565) (lf 42332338626565)) (node (lf 8781505959783715651750) (lf 819741998700740638) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1777753) (lf 792723704772952100) (lf 1777753) (lf 1777753)) (lf 3326251)) (node (node (lf 6641530511650192507012) (lf 702645106632753168) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 9076653869361651925158) (lf 95663149350958) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 7315726437) (lf 1130538759554515012) (lf 7315726437) (lf 7315726437)) (lf 3375457)) (node (node (lf 119309428007049) (lf 6443139088) (lf 119309428007049) (lf 119309428007049)) (node (lf 864795044384964764) (lf 882790748243132424) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 1958063) (lf 82472901722126) (lf 1958063) (lf 1958063)) (lf 107212852920336))) (node (node (node (lf 13221666949) (lf 810737553727979550) (lf 13221666949) (lf 13221666949)) (node (lf 12416589989) (lf 783712102170083356) (lf 12416589989) (lf 12416589989)) (node (lf 1958087) (lf 16845553686) (lf 1958087) (lf 1958087)) (node (lf 3514795) (lf 129756868477016) (lf 3514795) (lf 3514795))) (node (node (lf 17043571204103) (lf 98961684193332) (lf 17043571204103) (lf 17043571204103)) (node (lf 1450157) (lf 810743601981456430) (lf 1450157) (lf 1450157)) (node (lf 1827037) (lf 1130504672680280102) (lf 1827037) (lf 1827037)) (lf 3178809)) (node (node (lf 84022336846697872777953286) (lf 864776894657298448) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 106115288719513) (lf 864790090139303988) (lf 106115288719513) (lf 106115288719513)) (node (lf 1099008066820014244) (lf 1130537661385048152) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 3260777)) (node (node (lf 1279038238836817932) (lf 7084261376612771282968) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 1153027620231151800) (lf 738675560435449868) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 16577880243) (lf 101165002326036) (lf 16577880243) (lf 16577880243)) (lf 13086818320))) (node (node (node (lf 13355786375) (lf 107212987695134) (lf 13355786375) (lf 13355786375)) (node (lf 11745452171) (lf 864776895462899740) (lf 11745452171) (lf 11745452171)) (node (lf 48933972254741) (lf 1130537656955863062) (lf 48933972254741) (lf 48933972254741)) (node (lf 3277077) (lf 1153040263003439142) (lf 3277077) (lf 3277077))) (node (node (lf 26939175837705) (lf 105557948653632) (lf 26939175837705) (lf 26939175837705)) (node (lf 64325255864357) (lf 100067101474870) (lf 64325255864357) (lf 64325255864357)) (node (lf 1826911) (lf 1130511270421233712) (lf 1826911) (lf 1826911)) (lf 3227973)) (node (node (lf 118208171532423) (lf 11543314448) (lf 118208171532423) (lf 118208171532423)) (node (lf 499739) (lf 963870381587398710) (lf 499739) (lf 499739)) (node (lf 16577781927) (lf 6124994647185017716744) (lf 16577781927) (lf 16577781927)) (lf 3342703)) (node (node (lf 855771350710796430) (lf 783709902878392344) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 97926681079912863791333380) (lf 1071941932861472780) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7986798679) (lf 1153018271696814102) (lf 7986798679) (lf 7986798679)) (lf 783709901133471768)))) (node (node (node (node (lf 1204359) (lf 94568940011548) (lf 1204359) (lf 1204359)) (node (lf 12148056197) (lf 83568521445400) (lf 12148056197) (lf 12148056197)) (node (lf 57730333745223) (lf 1130512367651176462) (lf 57730333745223) (lf 57730333745223)) (node (lf 140753999134936) (lf 108863462883376) (lf 140753999134936) (lf 140753999134936))) (node (node (lf 2885787659) (lf 11544060000) (lf 2885787659) (lf 2885787659)) (node (lf 61026184060967) (lf 6641611579735509680158) (lf 61026184060967) (lf 61026184060967)) (node (lf 122610110881943) (lf 2056296) (lf 122610110881943) (lf 122610110881943)) (lf 3195173)) (node (node (lf 29139004465157) (lf 13087014984) (lf 29139004465157) (lf 29139004465157)) (node (lf 31339772698647) (lf 7896017207143898185774) (lf 31339772698647) (lf 31339772698647)) (node (lf 1892581) (lf 891820483057057819) (lf 1892581) (lf 1892581)) (lf 3490133)) (node (node (lf 10330428896601853558792) (lf 100061195714576) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 4362575925) (lf 117654187327572) (lf 4362575925) (lf 4362575925)) (node (lf 1639370194860933196) (lf 90169349013516) (lf 1639370194860933196) (lf 1639370194860933196)) (lf 3359103))) (node (node (node (lf 4630618117) (lf 89620667334684) (lf 4630618117) (lf 4630618117)) (node (lf 12282290311) (lf 783720903631814684) (lf 12282290311) (lf 12282290311)) (node (lf 59928551710789) (lf 1130504671472320532) (lf 59928551710789) (lf 59928551710789)) (node (lf 2105537) (lf 108864805060676) (lf 2105537) (lf 2105537))) (node (node (lf 9887797105876965343236) (lf 963865988708352046) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 8781505959233624260750) (lf 864777994706092062) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 53332287348809) (lf 891802896575283236) (lf 53332287348809) (lf 53332287348809)) (lf 3211569)) (node (node (lf 810733705035423876) (lf 810731499300257808) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 9076653868811560468630) (lf 95663954690094) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 7852630117) (lf 138001997692998) (lf 7852630117) (lf 7852630117)) (lf 3490145)) (node (node (lf 7969822186296669536392) (lf 6420169582758764707864) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 12819292335) (lf 1130522262853320712) (lf 12819292335) (lf 12819292335)) (node (lf 1958065) (lf 101164599672846) (lf 1958065) (lf 1958065)) (lf 13087637520))) (node (node (node (lf 1543577607) (lf 89620801454110) (lf 1543577607) (lf 1543577607)) (node (lf 828759099600830600) (lf 6715425576528734748700) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 16040681671) (lf 1130500273559961622) (lf 16040681671) (lf 16040681671)) (node (lf 3227913) (lf 17181638744) (lf 3227913) (lf 3227913))) (node (node (lf 9961448974183116652550) (lf 98962489499700) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 3691421747) (lf 95669054963758) (lf 3691421747) (lf 3691421747)) (node (lf 1810587) (lf 1130512369261789222) (lf 1810587) (lf 1810587)) (lf 3359035)) (node (node (lf 100615582834835) (lf 85768349646864) (lf 100615582834835) (lf 100615582834835)) (node (lf 12416639129) (lf 963869282075738164) (lf 12416639129) (lf 12416639129)) (node (lf 7047274567) (lf 130852286480488) (lf 7047274567) (lf 7047274567)) (lf 3178861)) (node (node (lf 121506572181645) (lf 711652310450946072) (lf 121506572181645) (lf 121506572181645)) (node (lf 1597507) (lf 828747552983023628) (lf 1597507) (lf 1597507)) (node (lf 7852679253) (lf 134150351650836) (lf 7852679253) (lf 7852679253)) (lf 5637693456))) (node (node (node (lf 11208417415) (lf 98967590559796) (lf 11208417415) (lf 11208417415)) (node (lf 97318390292645) (lf 85767544700956) (lf 97318390292645) (lf 97318390292645)) (node (lf 12544182333624451366932) (lf 11141341222) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 3326231) (lf 1153022671488221232) (lf 3326231) (lf 3326231))) (node (node (lf 1225005488064806924) (lf 105558753935395) (lf 1225005488064806924) (lf 1225005488064806924)) (node (lf 93091568025198314593337364) (lf 105564659580992) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 778327) (lf 96767425970224) (lf 778327) (lf 778327)) (lf 3162439)) (node (node (lf 7895918115861830975622) (lf 11543511056) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1548467) (lf 963870382258569270) (lf 1548467) (lf 1548467)) (node (lf 197919140266084) (lf 107761266884616) (lf 197919140266084) (lf 197919140266084)) (lf 3162487)) (node (node (lf 8191210140077751713934) (lf 6715425574329711493144) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 13222035588) (lf 1130538755796418572) (lf 13222035588) (lf 13222035588)) (node (lf 16577880279) (lf 108862657576996) (lf 16577880279) (lf 16577880279)) (lf 819738698689306648))))) (node (node (node (node (node (lf 286727) (lf 878307490654584856) (lf 286727) (lf 286727)) (node (lf 1351843) (lf 810731502253277208) (lf 1351843) (lf 1351843)) (node (lf 12027736550504451858498) (lf 16845488142) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 1112522164304265398) (lf 96768163708966) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 40133852274697) (lf 105564659515427) (lf 40133852274697) (lf 40133852274697)) (node (lf 130303739076749) (lf 85768350105628) (lf 130303739076749) (lf 130303739076749)) (node (lf 65426915254343) (lf 16845832248) (lf 65426915254343) (lf 65426915254343)) (node (lf 3440925) (lf 9002983986652628320312) (lf 3440925) (lf 3440925))) (node (node (lf 5570224147) (lf 963877535526600768) (lf 5570224147) (lf 5570224147)) (node (lf 103915996881045) (lf 11543347272) (lf 103915996881045) (lf 103915996881045)) (node (lf 1826975) (lf 1130538758212337712) (lf 1826975) (lf 1826975)) (lf 3457353)) (node (node (lf 1253401) (lf 963865983540641808) (lf 1253401) (lf 1253401)) (node (lf 1564843) (lf 105558754033728) (lf 1564843) (lf 1564843)) (node (lf 7449976939) (lf 17180983304) (lf 7449976939) (lf 7449976939)) (lf 3342711))) (node (node (node (lf 1597579) (lf 810737553593761820) (lf 1597579) (lf 1597579)) (node (lf 125906229436549) (lf 83569326850072) (lf 125906229436549) (lf 125906229436549)) (node (lf 57729259970569) (lf 1062934733740933134) (lf 57729259970569) (lf 57729259970569)) (node (lf 2056435) (lf 134152230699056) (lf 2056435) (lf 2056435))) (node (node (lf 13624254603) (lf 878300895061114926) (lf 13624254603) (lf 13624254603)) (node (lf 11142049619144025096206) (lf 6715425577628246376478) (lf 11142049619144025096206) (lf 11142049619144025096206)) (node (lf 135804116066455) (lf 16846323828) (lf 135804116066455) (lf 135804116066455)) (lf 3162407)) (node (node (lf 86321931657363) (lf 117660831105108) (lf 86321931657363) (lf 86321931657363)) (node (lf 11437233557518980268054) (lf 7896026214343152943150) (lf 11437233557518980268054) (lf 11437233557518980268054)) (node (lf 1990887) (lf 107762542248004) (lf 1990887) (lf 1990887)) (lf 3490135)) (node (node (lf 84122774184073) (lf 105558753935376) (lf 84122774184073) (lf 84122774184073)) (node (lf 499741) (lf 10402988040) (lf 499741) (lf 499741)) (node (lf 7449960495) (lf 108861046964236) (lf 7449960495) (lf 7449960495)) (lf 3539327))) (node (node (node (lf 10000343173) (lf 85768349704220) (lf 10000343173) (lf 10000343173)) (node (lf 8486322024707295297670) (lf 94568469594140) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1495237412451287052) (lf 1130522263658627092) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 3227907) (lf 17181474884) (lf 3227907) (lf 3227907))) (node (node (lf 94567463469188) (lf 878301994975412276) (lf 94567463469188) (lf 94567463469188)) (node (lf 11879702701) (lf 86867861635102) (lf 11879702701) (lf 11879702701)) (node (lf 53332287234073) (lf 1130533259848810532) (lf 53332287234073) (lf 53332287234073)) (lf 3391797)) (node (node (lf 30238650343447) (lf 963853888912556048) (lf 30238650343447) (lf 30238650343447)) (node (lf 35737953542169) (lf 819754093060210740) (lf 35737953542169) (lf 35737953542169)) (node (lf 6778560549) (lf 1130537660177088582) (lf 6778560549) (lf 6778560549)) (lf 3228003)) (node (node (lf 221203) (lf 702645110390882328) (lf 221203) (lf 221203)) (node (lf 1441187618913452080) (lf 1130537656016338952) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 7986913395) (lf 129751902421006) (lf 7986913395) (lf 7986913395)) (lf 107214463729680))) (node (node (node (lf 4764852231) (lf 89620801552414) (lf 4764852231) (lf 4764852231)) (node (lf 101166882259080) (lf 810733701276532764) (lf 101166882259080) (lf 101166882259080)) (node (lf 1728595) (lf 1130512368188047382) (lf 1728595) (lf 1728595)) (node (lf 3244303) (lf 2097256) (lf 3244303) (lf 3244303))) (node (node (lf 10671480967) (lf 107214598111286) (lf 10671480967) (lf 10671480967)) (node (lf 12282388627) (lf 864790096044884020) (lf 12282388627) (lf 12282388627)) (node (lf 1728715) (lf 1130533259983028262) (lf 1728715) (lf 1728715)) (lf 3408193)) (node (node (lf 100615582834823) (lf 86867055984656) (lf 100615582834823) (lf 100615582834823)) (node (lf 1515701) (lf 963869282746941492) (lf 1515701) (lf 1515701)) (node (lf 7986798663) (lf 138005219033192) (lf 7986798663) (lf 7986798663)) (lf 3342701)) (node (node (lf 8117414155484147122316) (lf 94568201158680) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1614019) (lf 1130512367516958732) (lf 1614019) (lf 1614019)) (node (lf 13724904574675183108148) (lf 107762206408726) (lf 13724904574675183108148) (lf 13724904574675183108148)) (lf 6442999824)))) (node (node (node (node (lf 77978150488493595035746308) (lf 83568521404440) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1351717) (lf 7896026202248525037592) (lf 1351717) (lf 1351717)) (node (lf 12027736550504384708614) (lf 1130494775464869902) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 17249001689) (lf 118758396592166) (lf 17249001689) (lf 17249001689))) (node (node (lf 9740205143287027277830) (lf 13087637576) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 8707709976289488486540) (lf 819749700785061918) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 65426780905495) (lf 13288128539) (lf 65426780905495) (lf 65426780905495)) (node (lf 3359007) (lf 972885278631592004) (lf 3359007) (lf 3359007))) (node (node (lf 1220629) (lf 107215269396544) (lf 1220629) (lf 1220629)) (node (lf 6936804533563976614036) (lf 117659287601236) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 23623114840) (lf 1130512370469748792) (lf 23623114840) (lf 23623114840)) (lf 3293515)) (node (node (lf 31337759301641) (lf 98960878764048) (lf 31337759301641) (lf 31337759301641)) (node (lf 1466523) (lf 105559559405632) (lf 1466523) (lf 1466523)) (node (lf 7449960491) (lf 7969876220142187741192) (lf 7449960491) (lf 7449960491)) (lf 3375485))) (node (node (node (lf 1089541) (lf 878301993364799516) (lf 1089541) (lf 1089541)) (node (lf 10846928735012479320070) (lf 6641539521041959993372) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 12101532535098123517960) (lf 698140415546802196) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 25502318652) (lf 108863999754296) (lf 25502318652) (lf 25502318652))) (node (node (lf 15944059559947) (lf 878307492130979886) (lf 15944059559947) (lf 15944059559947)) (node (lf 96218744414351) (lf 7896017198347805163550) (lf 96218744414351) (lf 96218744414351)) (node (lf 9076770979996205891734) (lf 2097307) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3326247)) (node (node (lf 99516339658901) (lf 13087014996) (lf 99516339658901) (lf 99516339658901)) (node (lf 101717107859607) (lf 864786791604420654) (lf 101717107859607) (lf 101717107859607)) (node (lf 1990819) (lf 1071964473856475204) (lf 1990819) (lf 1990819)) (lf 3490139)) (node (node (lf 119307280507017) (lf 6443040784) (lf 119307280507017) (lf 119307280507017)) (node (lf 12685058221) (lf 1130494775062216712) (lf 12685058221) (lf 12685058221)) (node (lf 16040943791) (lf 135249326424076) (lf 16040943791) (lf 16040943791)) (lf 107212584452112))) (node (node (node (lf 11074117765) (lf 94568940027934) (lf 11074117765) (lf 11074117765)) (node (lf 12416589991) (lf 6641611578635998052380) (lf 12416589991) (lf 12416589991)) (node (lf 1958091) (lf 1130537656821645332) (lf 1958091) (lf 1958091)) (node (lf 3350935) (lf 135253218738246) (lf 3350935) (lf 3350935))) (node (node (lf 1171471) (lf 107214463893556) (lf 1171471) (lf 1171471)) (node (lf 1450159) (lf 963857187447930910) (lf 1450159) (lf 1450159)) (node (lf 778267) (lf 1130538757407031332) (lf 778267) (lf 778267)) (lf 3359031)) (node (node (lf 47830836371475) (lf 783712100156669968) (lf 47830836371475) (lf 47830836371475)) (node (lf 101717107974297) (lf 819754094670823476) (lf 101717107974297) (lf 101717107974297)) (node (lf 16443547845) (lf 138003205652568) (lf 16443547845) (lf 16443547845)) (lf 3178857)) (node (node (lf 1269899) (lf 6420178589958019465240) (lf 1269899) (lf 1269899)) (node (lf 175926222979120) (lf 698140415009931276) (lf 175926222979120) (lf 175926222979120)) (node (lf 16443662547) (lf 1153040261392826382) (lf 16443662547) (lf 16443662547)) (lf 105557613084688))) (node (node (node (lf 9597689991) (lf 963877533244899358) (lf 9597689991) (lf 9597689991)) (node (lf 11745468587) (lf 7896026204447548293148) (lf 11745468587) (lf 11745468587)) (node (lf 14430134419) (lf 1130533258909286422) (lf 14430134419) (lf 14430134419)) (node (lf 3490065) (lf 17181868148) (lf 3490065) (lf 3490065))) (node (node (lf 9346855575561) (lf 100062001020963) (lf 9346855575561) (lf 9346855575561)) (node (lf 64325255864371) (lf 963869287847215156) (lf 64325255864371) (lf 64325255864371)) (node (lf 1663131) (lf 1130538757541249062) (lf 1663131) (lf 1663131)) (lf 3522881)) (node (node (lf 118208171532435) (lf 98967589650448) (lf 118208171532435) (lf 118208171532435)) (node (lf 12953526425) (lf 7896071254737473241142) (lf 12953526425) (lf 12953526425)) (node (lf 16040911047) (lf 1130538762775740532) (lf 16040911047) (lf 16040911047)) (lf 3260783)) (node (node (lf 1288081172555055126) (lf 6641611576436974796824) (lf 1288081172555055126) (lf 1288081172555055126)) (node (lf 46734412161093) (lf 137998105378828) (lf 46734412161093) (lf 46734412161093)) (node (lf 2023543) (lf 17181098006) (lf 2023543) (lf 2023543)) (lf 94568939978776)))) (node (node (node (node (lf 1335429) (lf 734173611149213724) (lf 1335429) (lf 1335429)) (node (lf 12148121765) (lf 864774696976515096) (lf 12148121765) (lf 12148121765)) (node (lf 48933166964805) (lf 882790748645785614) (lf 48933166964805) (lf 48933166964805)) (node (lf 17248985273) (lf 17181229094) (lf 17248985273) (lf 17248985273))) (node (node (lf 83572078723204) (lf 11544059988) (lf 83572078723204) (lf 83572078723204)) (node (lf 26941189349415) (lf 94568603877406) (lf 26941189349415) (lf 26941189349415)) (node (lf 119311441748167) (lf 14496784472) (lf 119311441748167) (lf 119311441748167)) (lf 3490079)) (node (node (lf 29139004497941) (lf 13086916680) (lf 29139004497941) (lf 29139004497941)) (node (lf 9002857884217955877012) (lf 7084360467899201519662) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 876611) (lf 1130534360702631992) (lf 876611) (lf 876611)) (lf 3375445)) (node (node (lf 48929945329673) (lf 864791188308672528) (lf 48929945329673) (lf 48929945329673)) (node (lf 2056347) (lf 6443139144) (lf 2056347) (lf 2056347)) (node (lf 1941613) (lf 78074720927756) (lf 1941613) (lf 1941613)) (lf 3473789))) (node (node (node (lf 4630585349) (lf 89620667236380) (lf 4630585349) (lf 4630585349)) (node (lf 12282355879) (lf 711654508668895260) (lf 12282355879) (lf 12282355879)) (node (lf 12175328511995280900106) (lf 1130494775867523092) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 25636552798) (lf 134152767569976) (lf 25636552798) (lf 25636552798))) (node (node (lf 42333143965709) (lf 95663149137955) (lf 42333143965709) (lf 42333143965709)) (node (lf 8781442908838841073806) (lf 819741999237611550) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 53332287348821) (lf 828752501791981604) (lf 53332287348821) (lf 53332287348821)) (lf 3408175)) (node (node (lf 702645114753925252) (lf 711652306021711888) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 9076653869361651925142) (lf 95663954657326) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 7852597349) (lf 140754334285892) (lf 7852597349) (lf 7852597349)) (lf 3408225)) (node (node (lf 828746454143238280) (lf 117654187327504) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 12953575607) (lf 1130511267736879112) (lf 12953575607) (lf 12953575607)) (node (lf 16040911023) (lf 90169483231246) (lf 16040911023) (lf 16040911023)) (lf 86865915133968))) (node (node (node (lf 13221798021) (lf 878300893987373086) (lf 13221798021) (lf 13221798021)) (node (lf 11879620745) (lf 783712102706954268) (lf 11879620745) (lf 11879620745)) (node (lf 1630351) (lf 738675561106538518) (lf 1630351) (lf 1630351)) (node (lf 3547567) (lf 130856380121176) (lf 3547567) (lf 3547567))) (node (node (lf 25839664226311) (lf 963869282075697204) (lf 25839664226311) (lf 25839664226311)) (node (lf 12953460909) (lf 819750801236213806) (lf 12953460909) (lf 12953460909)) (node (lf 1810643) (lf 882796796832153638) (lf 1810643) (lf 1810643)) (lf 3211577)) (node (node (lf 84023517546408279848181778) (lf 85766739034128) (lf 84023517546408279848181778) (lf 84023517546408279848181778)) (node (lf 12953526455) (lf 7896071253637961613364) (lf 12953526455) (lf 12953526455)) (node (lf 1892455) (lf 1130538760896692312) (lf 1892455) (lf 1892455)) (lf 3309929)) (node (node (lf 1279055281468424212) (lf 711652309108768792) (lf 1279055281468424212) (lf 1279055281468424212)) (node (lf 1153027620231151792) (lf 747682759690207244) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 16309182643) (lf 108861583835156) (lf 16309182643) (lf 16309182643)) (lf 13086851088))) (node (node (node (lf 10134610055) (lf 95669055676462) (lf 10134610055) (lf 10134610055)) (node (lf 15772016811) (lf 864776895999770652) (lf 15772016811) (lf 15772016811)) (node (lf 64327403610133) (lf 1130538756467507222) (lf 64327403610133) (lf 64327403610133)) (node (lf 3162391) (lf 7305739412282139934768) (lf 3162391) (lf 3162391))) (node (node (lf 10035244958226898321416) (lf 107215269199936) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 64325255864341) (lf 100067101540406) (lf 64325255864341) (lf 64325255864341)) (node (lf 6510338135) (lf 891809493645049904) (lf 6510338135) (lf 6510338135)) (lf 3260741)) (node (node (lf 118209782210711) (lf 11543347216) (lf 118209782210711) (lf 118209782210711)) (node (lf 417835) (lf 100062001201206) (lf 417835) (lf 417835)) (node (lf 15503777959) (lf 7305586267904576503816) (lf 15503777959) (lf 15503777959)) (lf 3482023)) (node (node (lf 999886538786652302) (lf 783709903683698712) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 97926681115941660810297348) (lf 1130534357749841932) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7986798647) (lf 91270471270436) (lf 7986798647) (lf 7986798647)) (lf 878297595049787416)))) (node (node (node (node (lf 1335431) (lf 107213927710748) (lf 1335431) (lf 1335431)) (node (lf 15369412773) (lf 83569326751768) (lf 15369412773) (lf 15369412773)) (node (lf 48933166964745) (lf 972862741193359374) (lf 48933166964745) (lf 48933166964745)) (node (lf 140753999134904) (lf 118759067680816) (lf 140753999134904) (lf 140753999134904))) (node (node (lf 2885804043) (lf 11543511107) (lf 2885804043) (lf 2885804043)) (node (lf 61026184060943) (lf 7084333437505344225310) (lf 61026184060943) (lf 61026184060943)) (node (lf 135804250415303) (lf 15838961772) (lf 135804250415303) (lf 135804250415303)) (lf 3227941)) (node (node (lf 46731190509573) (lf 117660831105100) (lf 46731190509573) (lf 46731190509573)) (node (lf 65424767508519) (lf 810743596881182766) (lf 65424767508519) (lf 65424767508519)) (node (lf 1925349) (lf 891820488761327684) (lf 1925349) (lf 1925349)) (lf 3539285)) (node (node (lf 10330573011789929414664) (lf 963870381587218448) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 4362575901) (lf 698134917183275016) (lf 4362575901) (lf 4362575901)) (node (lf 15906726061) (lf 91268860657676) (lf 15906726061) (lf 15906726061)) (lf 3383707))) (node (node (node (lf 2483200005) (lf 85767544659996) (lf 2483200005) (lf 2483200005)) (node (lf 15503646887) (lf 810742501396086812) (lf 15503646887) (lf 15503646887)) (node (lf 42336231399437) (lf 882790749048438804) (lf 42336231399437) (lf 42336231399437)) (node (lf 3162371) (lf 118760409858116) (lf 3162371) (lf 3162371))) (node (node (lf 95118293049483) (lf 95663954444323) (lf 95118293049483) (lf 95118293049483)) (node (lf 1450033) (lf 864777994974527518) (lf 1450033) (lf 1450033)) (node (lf 53332287348761) (lf 1130512369127571492) (lf 53332287348761) (lf 53332287348761)) (lf 3244337)) (node (node (lf 1237015) (lf 819738698689216528) (lf 1237015) (lf 1237015)) (node (lf 1515577) (lf 963865983540953134) (lf 1515577) (lf 1515577)) (node (lf 7315693637) (lf 1062958374113345606) (lf 7315693637) (lf 7315693637)) (lf 3514795)) (node (node (lf 972878684850667656) (lf 6641530511643681980440) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 12819292319) (lf 137997836943368) (lf 12819292319) (lf 12819292319)) (node (lf 2105581) (lf 107761669537806) (lf 2105581) (lf 2105581)) (lf 95660598910992))) (node (node (node (lf 2617319431) (lf 86866250981406) (lf 2617319431) (lf 2617319431)) (node (lf 101166882275492) (lf 7084360458003596869660) (lf 101166882275492) (lf 101166882275492)) (node (lf 13624729743) (lf 1130504671606538262) (lf 13624729743) (lf 13624729743)) (node (lf 3293449) (lf 15838576744) (lf 3293449) (lf 3293449))) (node (node (lf 96217938911371) (lf 107214464090164) (lf 96217938911371) (lf 96217938911371)) (node (lf 92487031301390908245950482) (lf 95669055029294) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1827027) (lf 1130522264866586662) (lf 1827027) (lf 1827027)) (lf 3391803)) (node (node (lf 118207768879251) (lf 94568603435024) (lf 118207768879251) (lf 118207768879251)) (node (lf 12953526453) (lf 98962489540660) (lf 12953526453) (lf 12953526453)) (node (lf 7047274535) (lf 138004682096744) (lf 7047274535) (lf 7047274535)) (lf 3195245)) (node (node (lf 846763051944411276) (lf 783720903363379224) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 565315) (lf 1130504670935449612) (lf 565315) (lf 565315)) (node (lf 7852679221) (lf 135249863294996) (lf 7852679221) (lf 7852679221)) (lf 13086916624))) (node (node (node (lf 13355901063) (lf 107214464712756) (lf 13355901063) (lf 13355901063)) (node (lf 95119232770189) (lf 85768350007324) (lf 95119232770189) (lf 95119232770189)) (node (lf 12544308436063486623764) (lf 16845684774) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 3408153) (lf 7305793455477668479024) (lf 3408153) (lf 3408153))) (node (node (lf 1225005488064806920) (lf 105564055699520) (lf 1225005488064806920) (lf 1225005488064806920)) (node (lf 99517816152213) (lf 105564659613760) (lf 99517816152213) (lf 99517816152213)) (node (lf 6376054815) (lf 138000521297968) (lf 6376054815) (lf 6376054815)) (lf 3211591)) (node (node (lf 7896026205551489900690) (lf 810743593928343568) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 1548459) (lf 105558217130048) (lf 1548459) (lf 1548459)) (node (lf 1621353597059760200) (lf 108860778528776) (lf 1621353597059760200) (lf 1621353597059760200)) (lf 3211639)) (node (node (lf 303139) (lf 7084360455804573614104) (lf 303139) (lf 303139)) (node (lf 125357547602052) (lf 698139315632504846) (lf 125357547602052) (lf 125357547602052)) (node (lf 16577880247) (lf 118758262374436) (lf 16577880247) (lf 16577880247)) (lf 819738699561877528))))) (node (node (node (node (node (lf 548871) (lf 107212584845336) (lf 548871) (lf 548871)) (node (lf 1368227) (lf 7084369463003828371480) (lf 1368227) (lf 1368227)) (node (lf 12027664485213765386246) (lf 738675560569667598) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 17249001717) (lf 101166210285606) (lf 17249001717) (lf 17249001717))) (node (node (lf 9739988966106397196292) (lf 105564660326464) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 6936768500368374268044) (lf 963856088607408156) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 48934106488855) (lf 13153894427) (lf 48934106488855) (lf 48934106488855)) (node (lf 3473693) (lf 9076897063737167347768) (lf 3473693) (lf 3473693))) (node (node (lf 82814444134824463330082835) (lf 105559559241763) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 134702859460773) (lf 11543412812) (lf 134702859460773) (lf 134702859460773)) (node (lf 193520556818520) (lf 882806692436803640) (lf 193520556818520) (lf 193520556818520)) (lf 3162443)) (node (node (lf 13745439023113) (lf 95663954444304) (lf 13745439023113) (lf 13745439023113)) (node (lf 1564827) (lf 963875879145537600) (lf 1564827) (lf 1564827)) (node (lf 7315742795) (lf 7305658325498614562824) (lf 7315742795) (lf 7315742795)) (lf 3449251))) (node (node (node (lf 1335443) (lf 810733699330375708) (lf 1335443) (lf 1335443)) (node (lf 8412526040113556504708) (lf 963853889584152600) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 57730333745161) (lf 1071941932995690510) (lf 57730333745161) (lf 57730333745161)) (node (lf 2056427) (lf 135251742343216) (lf 2056427) (lf 2056427))) (node (node (lf 11476787339) (lf 819750793317302307) (lf 11476787339) (lf 11476787339)) (node (lf 11142328842871013425166) (lf 7084360459103108497438) (lf 11142328842871013425166) (lf 11142328842871013425166)) (node (lf 9076798002144061571270) (lf 16510050422) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3211559)) (node (node (lf 99516071190675) (lf 6443139107) (lf 99516071190675) (lf 99516071190675)) (node (lf 11437512781245968695334) (lf 819750796135940142) (lf 11437512781245968695334) (lf 11437512781245968695334)) (node (lf 1892547) (lf 138001863475268) (lf 1892547) (lf 1892547)) (lf 3359067)) (node (node (lf 101715094462613) (lf 963875879145439248) (lf 101715094462613) (lf 101715094462613)) (node (lf 12953559221) (lf 16845438984) (lf 12953559221) (lf 12953559221)) (node (lf 7449927727) (lf 118756651761676) (lf 7449927727) (lf 7449927727)) (lf 13086515216))) (node (node (node (lf 11074084997) (lf 89620667432988) (lf 11074084997) (lf 11074084997)) (node (lf 11879637157) (lf 94568469659676) (lf 11879637157) (lf 11879637157)) (node (lf 1495254455082893324) (lf 85222084116500) (lf 1495254455082893324) (lf 1495254455082893324)) (node (lf 3260675) (lf 118760544075846) (lf 3260675) (lf 3260675))) (node (node (lf 94568470126730) (lf 864790095440904244) (lf 94568470126730) (lf 94568470126730)) (node (lf 106114751783085) (lf 86867056361502) (lf 106114751783085) (lf 106114751783085)) (node (lf 14564384921) (lf 1071946881670430756) (lf 14564384921) (lf 14564384921)) (lf 3424565)) (node (node (lf 47830836387863) (lf 83569326358544) (lf 47830836387863) (lf 47830836387863)) (node (lf 1405154423445291032) (lf 819754093328646196) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 16443613413) (lf 1130538759688732742) (lf 16443613413) (lf 16443613413)) (lf 3260771)) (node (node (lf 1286299) (lf 7895909108658213191704) (lf 1286299) (lf 1286299)) (node (lf 1441187618913452080) (lf 1130538755527983112) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 7986896979) (lf 130851414065166) (lf 7986896979) (lf 7986896979)) (lf 100060054863888))) (node (node (node (lf 2617434119) (lf 86867056287774) (lf 2617434119) (lf 2617434119)) (node (lf 1400875) (lf 7084369465202851627036) (lf 1400875) (lf 1400875)) (node (lf 5839167571) (lf 1130522263792844822) (lf 5839167571) (lf 5839167571)) (node (lf 3326223) (lf 135255768875116) (lf 3326223) (lf 3326223))) (node (node (lf 11745222791) (lf 100066497560630) (lf 11745222791) (lf 11745222791)) (node (lf 16308953267) (lf 98967589814324) (lf 16308953267) (lf 16308953267)) (node (lf 2056403) (lf 1071947981182058534) (lf 2056403) (lf 2056403)) (lf 3440961)) (node (node (lf 118207768879239) (lf 963857187447488528) (lf 118207768879239) (lf 118207768879239)) (node (lf 12416622745) (lf 864791188845625398) (lf 12416622745) (lf 12416622745)) (node (lf 7986798631) (lf 1130537662727225452) (lf 7986798631) (lf 7986798631)) (lf 3162479)) (node (node (lf 1302559) (lf 94568201224216) (lf 1302559) (lf 1302559)) (node (lf 1630403) (lf 972862741059141644) (lf 1630403) (lf 1630403)) (node (lf 16443662517) (lf 108861718052886) (lf 16443662517) (lf 16443662517)) (lf 13087014928)))) (node (node (node (node (lf 1106053) (lf 83569326448664) (lf 1106053) (lf 1106053)) (node (lf 1315106070263537698) (lf 819738701508034584) (lf 1315106070263537698) (lf 1315106070263537698)) (node (lf 15503909063) (lf 792718756098211854) (lf 15503909063) (lf 15503909063)) (node (lf 17249001657) (lf 130853024677926) (lf 17249001657) (lf 17249001657))) (node (node (lf 9740205143287027277828) (lf 11543347235) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 8707709974640019669132) (lf 864785697058848798) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 103367511432038939215151174) (lf 13288824902) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3408159) (lf 972886378143219782) (lf 3408159) (lf 3408159))) (node (node (lf 15944596496403) (lf 13086851144) (lf 15944596496403) (lf 15944596496403)) (node (lf 9002857885867424759972) (lf 11543511124) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 843877) (lf 1130522266074546232) (lf 843877) (lf 843877)) (lf 3391821)) (node (node (lf 48929945346057) (lf 98961684070416) (lf 48929945346057) (lf 48929945346057)) (node (lf 2056371) (lf 963875879816708160) (lf 2056371) (lf 2056371)) (node (lf 13355938164705535279146) (lf 1153029265873731592) (lf 13355938164705535279146) (lf 13355938164705535279146)) (lf 3391869))) (node (node (node (lf 872488965) (lf 864776894657355804) (lf 872488965) (lf 872488965)) (node (lf 10847144912193109418018) (lf 6715326497336932417564) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 1663051) (lf 16845537300) (lf 1663051) (lf 1663051)) (node (lf 25502253116) (lf 118759604551736) (lf 25502253116) (lf 25502253116))) (node (node (lf 42332338626571) (lf 95668450951214) (lf 42332338626571) (lf 42332338626571)) (node (lf 131403384938639) (lf 810734800788160542) (lf 131403384938639) (lf 131403384938639)) (node (lf 9076798002144061472918) (lf 2097403) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3195179)) (node (node (lf 99516071190661) (lf 117654187327555) (lf 99516071190661) (lf 99516071190661)) (node (lf 135801968320663) (lf 7896071250339426730030) (lf 135801968320663) (lf 135801968320663)) (node (lf 8929278100447367282850) (lf 1130534361507938372) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3539291)) (node (node (lf 119307280490633) (lf 6443073552) (lf 119307280490633) (lf 119307280490633)) (node (lf 12685058205) (lf 1130500272620437512) (lf 12685058205) (lf 12685058205)) (node (lf 1958119) (lf 17181016076) (lf 1958119) (lf 1958119)) (lf 89620666875920))) (node (node (node (lf 13221601413) (lf 107213927727134) (lf 13221601413) (lf 13221601413)) (node (lf 11879637129) (lf 6715398554930970476572) (lf 11879637129) (lf 11879637129)) (node (lf 1663119) (lf 1130538756333289492) (lf 1663119) (lf 1663119)) (node (lf 3416479) (lf 17181491270) (lf 3416479) (lf 3416479))) (node (node (lf 17043571204107) (lf 98961147199523) (lf 17043571204107) (lf 17043571204107)) (node (lf 12953460911) (lf 86867861733406) (lf 12953460911) (lf 12953460911)) (node (lf 680011) (lf 792724804284579878) (lf 680011) (lf 680011)) (lf 3424567)) (node (node (lf 47830836371463) (lf 810733698323546128) (lf 47830836371463) (lf 47830836371463)) (node (lf 12416639157) (lf 864790089333997620) (lf 12416639157) (lf 12416639157)) (node (lf 16443547813) (lf 1130533263338471512) (lf 16443547813) (lf 16443547813)) (lf 3211625)) (node (node (lf 1286173) (lf 6641539518842936737816) (lf 1286173) (lf 1286173)) (node (lf 869299194305118384) (lf 10403020812) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 16443662515) (lf 91269397528596) (lf 16443662515) (lf 16443662515)) (lf 107215269134352))) (node (node (node (lf 10134560903) (lf 86867861331998) (lf 10134560903) (lf 10134560903)) (node (lf 11611234443) (lf 819740900531290140) (lf 11611234443) (lf 11611234443)) (node (lf 64327135158293) (lf 1071941933532561430) (lf 64327135158293) (lf 64327135158293)) (node (lf 3522833) (lf 1153018272636338212) (lf 3522833) (lf 3522833))) (node (node (lf 26939175854093) (lf 100062001127478) (lf 26939175854093) (lf 26939175854093)) (node (lf 64324987412501) (lf 98967590010932) (lf 64324987412501) (lf 64324987412501)) (node (lf 9224371956932425629850) (lf 1130504673351368752) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3547567)) (node (node (lf 118209782145171) (lf 100067101294608) (lf 118209782145171) (lf 118209782145171)) (node (lf 1515673) (lf 864791190456238134) (lf 1515673) (lf 1515673)) (node (lf 16040911015) (lf 76974940848136) (lf 16040911015) (lf 16040911015)) (lf 3285391)) (node (node (lf 1288081172555055118) (lf 6715398552731947221016) (lf 1288081172555055118) (lf 1288081172555055118)) (node (lf 55531042086981) (lf 1062934733606715404) (lf 55531042086981) (lf 55531042086981)) (node (lf 7986896983) (lf 7305658333195195957270) (lf 7986896983) (lf 7986896983)) (lf 94568201084952)))) (node (node (node (node (lf 1597573) (lf 711654507528044572) (lf 1597573) (lf 1597573)) (node (lf 11611185285) (lf 7896071238244798824472) (lf 11611185285) (lf 11611185285)) (node (lf 57729259987013) (lf 1130511268139532302) (lf 57729259987013) (lf 57729259987013)) (node (lf 16443449529) (lf 101166881374256) (lf 16443449529) (lf 16443449529))) (node (node (lf 1138699) (lf 117659288232022) (lf 1138699) (lf 1138699)) (node (lf 61026184060971) (lf 963864888861179934) (lf 61026184060971) (lf 61026184060971)) (node (lf 119311441748119) (lf 16846094424) (lf 119311441748119) (lf 119311441748119)) (lf 3522847)) (node (node (lf 46731190542357) (lf 117653516124227) (lf 46731190542357) (lf 46731190542357)) (node (lf 9002857885867424645268) (lf 810743595539005486) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 942147) (lf 1130537659237564472) (lf 942147) (lf 942147)) (lf 3391829)) (node (node (lf 48932092846101) (lf 100060390408208) (lf 48932092846101) (lf 48932092846101)) (node (lf 9224227824150015983770) (lf 117653516222540) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 7315742797) (lf 81373255860236) (lf 7315742797) (lf 7315742797)) (lf 3506557))) (node (node (node (lf 1409392645) (lf 85766739353628) (lf 1409392645) (lf 1409392645)) (node (lf 11745419399) (lf 7895918118056491204636) (lf 11745419399) (lf 11745419399)) (node (lf 1925323) (lf 1130500273425743892) (lf 1925323) (lf 1925323)) (node (lf 25636487262) (lf 135252279214136) (lf 25636487262) (lf 25636487262))) (node (node (lf 42333143932933) (lf 95668451049518) (lf 42333143932933) (lf 42333143932933)) (node (lf 8781505959783715651726) (lf 7896026205547059920926) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 48934106603593) (lf 1130504672546062372) (lf 48934106603593) (lf 48934106603593)) (lf 3457327)) (node (node (lf 810733705035423890) (lf 94568200732688) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 9076626847213796245654) (lf 95663149383726) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 7047258181) (lf 1130522267014070342) (lf 7047258181) (lf 7047258181)) (lf 3440993)) (node (node (lf 972861642219094152) (lf 5829873772398985314328) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 12953575599) (lf 891797947497889800) (lf 12953575599) (lf 12953575599)) (node (lf 1958125) (lf 91268994875406) (lf 1958125) (lf 1958125)) (lf 107212987154448))) (node (node (node (lf 1105927) (lf 878301993499017246) (lf 1105927) (lf 1105927)) (node (lf 12416491657) (lf 7895990175650529263644) (lf 12416491657) (lf 12416491657)) (node (lf 1826959) (lf 1130493676490096662) (lf 1826959) (lf 1826959)) (node (lf 3178761) (lf 134154915053656) (lf 3178761) (lf 3178761))) (node (node (lf 25840603766799) (lf 963877534721294388) (lf 25840603766799) (lf 25840603766799)) (node (lf 1581233) (lf 864786797510000686) (lf 1581233) (lf 1581233)) (node (lf 1810635) (lf 1130511269750145062) (lf 1810635) (lf 1810635)) (lf 3277113)) (node (node (lf 84023517546404981246148614) (lf 85767544340496) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 12416639129) (lf 864790090944610356) (lf 12416639129) (lf 12416639129)) (node (lf 7449944167) (lf 129752774836328) (lf 7449944167) (lf 7449944167)) (lf 3342697)) (node (node (lf 1279055281468424204) (lf 711652309645639704) (lf 1279055281468424204) (lf 1279055281468424204)) (node (lf 1153027620231119024) (lf 1130494775330652172) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 9224480056519836713138) (lf 118757188632596) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 5637431312))) (node (node (node (lf 11208351879) (lf 95669054890030) (lf 11208351879) (lf 11208351879)) (node (lf 15771984011) (lf 7896071240443822080028) (lf 15771984011) (lf 15771984011)) (node (lf 64327135043605) (lf 11007123492) (lf 64327135043605) (lf 64327135043605)) (node (lf 3227927) (lf 828759095439196208) (lf 3227927) (lf 3227927))) (node (node (lf 1224988445433233416) (lf 105558217089088) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 64324987297813) (lf 963870387358842934) (lf 64324987297813) (lf 64324987297813)) (node (lf 794719) (lf 1130512369932877872) (lf 794719) (lf 794719)) (lf 3293509)) (node (node (lf 118209782145159) (lf 11543412752) (lf 118209782145159) (lf 118209782145159)) (node (lf 1414163271698956314) (lf 963870381587464246) (lf 1414163271698956314) (lf 1414163271698956314)) (node (lf 1108016365720617126) (lf 96766150443016) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3178869)) (node (node (lf 999903581552459926) (lf 7895990173451506008088) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 97926681115943859833552900) (lf 1098963530625744908) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7986667575) (lf 96768029491236) (lf 7986667575) (lf 7986667575)) (lf 810731500307120152)))) (node (node (node (node (lf 1597575) (lf 783715955829489692) (lf 1597575) (lf 1597575)) (node (lf 15369281669) (lf 83568521478168) (lf 15369281669) (lf 15369281669)) (node (lf 57729259986953) (lf 1130522263255973902) (lf 57729259986953) (lf 57729259986953)) (node (lf 135256306548920) (lf 11812012080) (lf 135256306548920) (lf 135256306548920))) (node (node (lf 5033287691) (lf 13087637600) (lf 5033287691) (lf 5033287691)) (node (lf 61026049810471) (lf 783713202218582046) (lf 61026049810471) (lf 61026049810471)) (node (lf 119311441649815) (lf 15973179502) (lf 119311441649815) (lf 119311441649815)) (lf 3260709)) (node (node (lf 46732801187861) (lf 6443073603) (lf 46732801187861) (lf 46732801187861)) (node (lf 65424767508503) (lf 7084369475098456277038) (lf 65424767508503) (lf 65424767508503)) (node (lf 1876163) (lf 1130512371275055172) (lf 1876163) (lf 1876163)) (lf 3359063)) (node (node (lf 10330573028832560988180) (lf 100062001020944) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 532541) (lf 1130481580922486792) (lf 532541) (lf 532541)) (node (lf 15906676909) (lf 96766418878476) (lf 15906676909) (lf 15906676909)) (lf 3408255))) (node (node (node (lf 4630683653) (lf 963859940924637212) (lf 4630683653) (lf 4630683653)) (node (lf 15503515783) (lf 819749700650844188) (lf 15503515783) (lf 15503515783)) (node (lf 59928551710733) (lf 891797948303196180) (lf 59928551710733) (lf 59928551710733)) (node (lf 3187075) (lf 13154189380) (lf 3187075) (lf 3187075))) (node (node (lf 95118293049477) (lf 95668451147822) (lf 95118293049477) (lf 95118293049477)) (node (lf 35737416622097) (lf 864777995511398430) (lf 35737416622097) (lf 35737416622097)) (node (lf 53332287332425) (lf 1130522264732368932) (lf 53332287332425) (lf 53332287332425)) (lf 3309873)) (node (node (lf 17044108140563) (lf 864774695634010128) (lf 17044108140563) (lf 17044108140563)) (node (lf 35737953558581) (lf 95663954755630) (lf 35737953558581) (lf 35737953558581)) (node (lf 7315693605) (lf 1130533262130511942) (lf 7315693605) (lf 7315693605)) (lf 3539297)) (node (node (lf 972878684850651272) (lf 6715317487938654404632) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 12819226783) (lf 1130533257969762312) (lf 12819226783) (lf 12819226783)) (node (lf 1941681) (lf 108861181181966) (lf 1941681) (lf 1941681)) (lf 98959536447504))) (node (node (node (lf 4764803079) (lf 107212987498526) (lf 4764803079) (lf 4764803079)) (node (lf 96768164659336) (lf 810733699665920028) (lf 96768164659336) (lf 96768164659336)) (node (lf 14966907023) (lf 882790749182656534) (lf 14966907023) (lf 14966907023)) (node (lf 3326217) (lf 15972810856) (lf 3326217) (lf 3326217))) (node (node (lf 10671480971) (lf 864791188308672547) (lf 10671480971) (lf 10671480971)) (node (lf 12282405043) (lf 963865989312331822) (lf 12282405043) (lf 12282405043)) (node (lf 1827019) (lf 91269867831334) (lf 1827019) (lf 1827019)) (lf 3506491)) (node (node (lf 87421443301511) (lf 810734797835190288) (lf 87421443301511) (lf 87421443301511)) (node (lf 106115288703129) (lf 963869282075770932) (lf 106115288703129) (lf 106115288703129)) (node (lf 7986864231) (lf 134150821412968) (lf 7986864231) (lf 7986864231)) (lf 3244397)) (node (node (lf 990878240020267148) (lf 810742501127651352) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 581699) (lf 882790748511567884) (lf 581699) (lf 581699)) (node (lf 7852564565) (lf 17181081620) (lf 7852564565) (lf 7852564565)) (lf 117653515821072))) (node (node (node (lf 13356032135) (lf 100067101294627) (lf 13356032135) (lf 13356032135)) (node (lf 103915728511141) (lf 963856087936237596) (lf 103915728511141) (lf 103915728511141)) (node (lf 12544308434414017740820) (lf 11811553307) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 3424537) (lf 882802290967740464) (lf 3424537) (lf 3424537))) (node (node (lf 1225005488064790536) (lf 105558753960000) (lf 1225005488064790536) (lf 1225005488064790536)) (node (lf 134702322573477) (lf 105564659679296) (lf 134702322573477) (lf 134702322573477)) (node (lf 778271) (lf 1062946279485440048) (lf 778271) (lf 778271)) (lf 3227975)) (node (node (lf 7896026202252887867526) (lf 864786790262095888) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1548443) (lf 105558754000960) (lf 1548443) (lf 1548443)) (node (lf 1621353597059760200) (lf 118756383326216) (lf 1621353597059760200) (lf 1621353597059760200)) (lf 3228023)) (node (node (lf 319523) (lf 810731500642664472) (lf 319523) (lf 319523)) (node (lf 125357547602052) (lf 698140415144149006) (lf 125357547602052) (lf 125357547602052)) (node (lf 16577781975) (lf 134151425392676) (lf 16577781975) (lf 16577781975)) (lf 878301993096364056))))))
set_option maxRecDepth 524288 in
private def p28252 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x121c7d54fdb8dc219ea203c3df080d3eae1ef85691f563f6618d8fb09faf06bc7eac04501293f4e30183369f9701ac7e54fd18c0612b21ffc3e507fd3eae7d5840a8dff036c33286fe9eab139426f84a68d4b3d5435246758f1219d27e7c31f0bf13f3618d823287fb0f9402783fc9f973eb47d5808f83fe023a7e4c5850b353f1e08181569f8b0f7c1918f9f1f623eae7d587009f8715842d44fc18ac21022378c78b0de211c27dfc05f1f593ef637087849f771e2c3a185188ef717e43bbc7770f121dea7b5c1ff00ba023e2b38f6a811b0234000808e9f730f7401a83f49f6f1a0c3474fb584ea0e5a7d9c03508e13ec60ff856904653d860ff818d06363d840464faf853208c27d6c3df0aca121420547578eae1ab233cc31b05ea3cdc33c4fab8e621aaa24dc5330afd125e24d849709dd3ea62bf8fa79e821d323c7c29b046111c61ee854108e20fd2257c3e70f1d12b625684dd095d172e2e5854d0a5d3e9623983f49f4715347a4400380b6055c001808a9f430c8c33c47578dc21d5c2bd4f9f8aca12342054f9d9f1e017c3aa808b0cbb1cc432e43398ae201cc2094337866e0e0c19c4f9b80863dea79dc1fd1e7519e60ff86789f3305fc00980948ccb1e043324f978026003c0bc46798aba019c11943178ede19e2189c31706f60c4a7cac1630a0612aa0c0c39f15c905f60c0801b02f93e4e27c8f209f2304240994f8f8ab615fa7c6c551044d3e2e06f802a848b0ef41df824488030f942a884009f130eec1984f87821205ea7c2c33f14313e0e37087569f0315fc31fc63f0e9908460fe803904213dfe08481388d4715fc0fe80390d453df605080ea9ef702840624f79840e3dde2b982449eeb0dac1eb478785a20f52367c7870d9d3ade1f28eb69ee70a24148826f01853be61df8ef883c7071c0f14f7186d60f3a7b7c1cd038e030a7b6c20904de00aa7a9c05f1ea53dae18e82329ed30edc1e746fb8cae18fe31f86fb08113d9e2b4840987be10227b2c3df00d6102a3bcc76f0ef13d8e103856f0a5d3d861198f5f9d66195a34dc0890d361e2c32c4f5d8ea21af63c086bc9eb715f47acc2311eaf3acc3a64f558f121ae27a9c3df081202247a8c6fb0f12195a7a7cd1705e231327a6c4791e971e4c38cc7870e313d261f2878f80920ffa2e8c52f0c4a1744277464f8f1e193c39a85089e8f0e741e443f387ba0fca7a2c3df08093d0e34c8f418f121bea79fc1fd04213cf603780948b9b18942e684ee9e770bc429c803d04253ce629b84210afd3cde1a386a50f121b4a79ac26d014e03aa799c1090269032e0b1850303f5031e063801101953ae61de8eb89e433c842844f31838605140f64f2f873e13d4791c50b1e430f2c1ecc73b0e7a1baa0fbc1c903ed07e6328869083ab136c26981f882770704284847503a904de09b801302750f5e1ec837907ad3c7602983fa8c8711b422a84a88c8300343218640814b02940624f078a163b7e31b867f8f361cca154c2c71dbd020e3c3867e800b016c02e805f00b2020c0798f1d1b7e379c70d8e0b05523c1c2aa80049e3f14e410840059c92001400082471e453c1e02b8e49040e00140008245048e0cbc6fd8e4d0a7215647834f1d80b6016478e84551b653c2e1f38f0a9e3b3c7402e80591e3e3c841f380570aea3bcc196832f0826127c2e086209e5b155c2c042ad814e0ab40754f2b85ce0e5a794c2df06653c9e1cf83ca9e4b3c3436a46d78ede1b5a791cdfb0a723c1a790c4551b6d3c7e079805f00b20b3477d4f1d81e6017c02c8efa9e370f94102805500553c66293851b08013c5e2a484009e2b3c442bf47678f121d9a228c44b08a2128c2774f139852309c2774f119e1a1d3a787c55100aa0ff237bc7310ded3c363c5869a9e17127c2094f0988e6286a783c57f0d471d5c108864d8c9a1a8a054c1cd01513bf622a8453056d1a3677e868c9e0b168c15b4f03840e0912780c10902f13bfe07482b69dfb1e743994efb9b72115470d4ef98a0a072407481f89de7081c2ba82448de71bcc330c7810cc11d7e0e38ef28deb048c37a86738ede19ca365c7810ebd195632a86ca9def1e2c378471f8f3a1c7a77ac6830e691c9675487348e471cf439246518ca21c8a368c7250e7a1b42779c3ab03c53bc637b87310d411b1e36387870d093bbe2bf8eed8de21e2c3a74e998a323a643ad4eeb85963b72774c6c70f0e1e4a773c26d05653b9634487969dc702ac2ca8ed89dc31e6c3c64edf87520f3a76ec369079d0cee1af8e9e85770cec1c582ba9db7082410583969db309b41464ed79d820f2276ac6e50d071e44341466d9d820f1a329c6530cd93b4e10a8ed1875a0a1a767c0e303f13b3617d86e50d8b1e443624ecb87d20fac2774ec988ce124a763c2df1d8b09b41d683969d8707040ea4ec19d521b9275fc3af1d7b04b40f04ebb83c6077c1d781389d7307240b081f69d6f15341ff4eb58d323ace3c486a49d630afc1e54eaf8f4a0f1c376c6550dd91d0631f87410a311ade3ba86b69d5b04240154eab839207e2754c7910f1d3a9e3718ea58f3a1a32751c7a30d2b1cf434a479b8f3a1e6a750c0ab05190d761ae8e9f874e0f3a74ec3ad05113a6e28c874d1d331e243a04e978f361e7437146898ca61a2274ac6830f2219a20f0c1c703c13a4e0e0839d03a93a460e184f903d9) (q (ReplayFast.packedGroup 6 0x3cc34d40058116001404650478aba411a811c4772045426e01a878087fb15441fe50998aba15fa84bcf0d0e5940562a29014a12b140c75550938b9e0ba2848c721091d423e02783faa11b14e4108508b8dca0f22844c55b083e00cc29c907ea10f00bc7a95085806a022a814c65d20511a8e29c85570d45420e7c18ffd805e01647fe5081893e1e2283fcf83011141f6225849989321254277507b830e022a22fc0531d6d117622e845e8f1f158c3c7473d8ac61cf283cc2f320f141ce2b1802f01da41ca83cc543042541de16f83349e4b3c941a350758ac608c2839c2a301123d7c1185071835a3cf2837c067063640027c0c06b0aba14dc20b8f80a0db11f438c8708a0d7084c788850ea0c7010420b906304254146828874ea0d30b7c1dd83349ebb0b0c7ae850ea0cf134c255506582ba042a1aec3b706b93d5e7d78f571e71418e786874f1f1d4186020854520be0bc437c864d0425417e23983f4a0bb157482dcf3b0a723c5282cc53920af3cec82acf0d0e9e15ea829c501094d41467868212a09f14140fb50278636409a826c539209715f43a790499e1a3cfa823c5390afd41162ae8f98a02b010480a82129ff301747fc50438ade3c0a820c3bd06693fd60348ff4a07f0d4c1e74fc18a121b7439a46ff80ca3f0414e86fea07b1e7c31b427584ea14ba81dc1af026940e614e85a88de70ee41ea40bb8a7a026401d80bb0de60fca81bc6831d253f360338fcca06b1d34819cf411ecd40c67d3849aa05f3bdc816c74f0a1d40ae2c885caa0531d5428750278a6e08ca812c5350afd408e2a083f4a0231d3475990009fe714dc3b745818b02036a7f1c3ab03c13f661de81f28ccb0b84085458385ca042a2c0c6650c89143e2c1850f0b013f1665d8cbd09dd0aee1dd82ba9f5714140fa4fa59f3214dc01f874f1dee0fd27cfc0631fe53e762ae82309f3314dc2be4f5b8ada104a7acc74d0af51ab603286ac8e0710e401546ad9ece15a414c87030d5a08c278fc63b07ad3b3e299857a801b19cc0064ebb82f605fc1de879d8a0a3aaa3c8c5851fbd1e2e3b585a88f1315d4209478380ea3e623c0c41f1f391dd60e38eba8edf15747ad47598aba3d623a5c1c920211d2602e8fe28e8f01ac7d5474580b23fca39ec05d1f5d172e1f285ca8e7701ac7e2473187be3e7a397c06b1fb11cb60fe8f1e83d3070c0f441ef838607ba107c1fd041d084e0fe821283af07040eb41d1838207420e9c1c103a50fde1ee83f683db070c0f641eb838607aa116c1ff0459102e1ef840a846307fc118422f83fe08ba395c3bf1d9d10361ef840c8ddf10847d246978dde1a5a345c6ef0d1519be377866e8dbf1cf436f471b8e7a1cea389c73d0e351b8639e87128c8f1b84323464b8dc2192a36cc6e10db1199e37086668cbf1b8432f46b38e621aca324c7310c911c0639887008e231dd438847058eea1c12335c7750cd51b763c886dc8d631e4435841078f22041a387c7910e1d1c1e3ce87068d9b1e7436646af8ede1aba394c76f0f0510d63c0843484d71e0413546c38f161b0a16ec78b05b919c63c586708d831e24360463d8f1218f22c7c7590b1d14663a585188e4f1d2428c470d8e8e1462385c7450a31134639784d08e131cac26847078e4e134236fc72d09a11b7639484d0886b1c2c21a46c38e1210d2360c70708691ace386843486ef1b7c1bb46b18dba0dda16ec6c105b91abe36182dc84d71ac413546718d5e09aa323c6b304d5041e3388106801b191c00646458c8a003231ec63d00191926324800c8c97192c0064fc180ca3f027d8c06b1f610ce61f383389f7f10747df4245840e09127c6c2051f19408629f82109ecf01ac7b340cb8392032a78ec3e51e390aa61db82a89e2f0f9478b4f0b80fa3c2a156c0770559042e0e5810a8baf18942eb4279841209e20eec1c703b9077e0e381de83cb071c0f24227840a089a1fdc3e507f5164e313859288270f9c20942e984160ba20fac1c903e907ee0e481fa83e707240f9501f874a18b21fcc3e507f13fa62b88fe89de701fc7794f0f87ca3c3a7d4c38b070a0cca202c55b07be3ea42024eed82b200aa148c4211dd908ce2ae81ff202608ca145c28b06fa0a4280ec54d095d406e259810d03713e9601f8fa4a0330f9c24e8338a02f15241fe4ec787763b1a80ac2eb02711ab637086ac9eb307fc796829b1eb13d6e0ff829b1eb53ef62ad863e9ddb00fc79c8eed1f4919ee2fc8fbd0cf5404e7ab857ea023081c12281f2a01f14dc2ad8f80a01b1394258500b88f2402639a87178f221c5a7d2c3dd0a6e3e92803c20704c1401602e857f1fda3fe2801ced507893fd61ef8ff487eb0f741fa500183fe08ca7e6c1ff0aba3f327ffc55b0df53ff607680889eef01ec103832f1eed3fee2ad84089ff300c40ca808a9fef03840154ff5890e102a3c7c1ff0f1d3fce2ae8fae9fe314dc2ab857c9fdf03cc0444f838cbe3e0c2be4fed9f06197a7f5cf5f010d117e22f84ee9fd30f9c03e84a508253f9e2af87438b0a16a428c87690f161d0a3b6c7830ede1db2783c4f71e0d00262af85850bf21df43c2878b0dc21d0c33d85190012055a3aec78b0eb93f962a084770bc93f8e18e8f37011d198e3c486628ed71e043b54fe18a7a11047e44fdf8b523f7635686e10ee51b6e3ce86db06ed3ebe0ff8fae9f57) (ReplayFast.packedGroup 6 0x1af41618391070e0a4c0798bf31dfa16142d4856117c5196e1c88387071a0acc15b8293026a072c0e68f1b0cb603cc5f98c071dfa16145f1856100be16a420487010ee1196e02881cd03963c6c149802d03922f2c5f7865b180e0b0c35d86bf0eba19747f08087187a06140c3819318be341c618c32d1f2d301e5ef84192281196e32d808897df0a4c6968d5b084a3d725e5c1cd03963c6c5e5465b8cb61af41614bcb80be45045e584551a812f2e16186bb0eba3f8422a8d1c974300b427684e309b613a45e98cc701e60b0c35d86bf0eba19747f08cb900a630c43b1808700be11547e24763839607240c28193030e32d462a832d02f10e361c6876318ed224e27c911e8ec71d8c64f90210d3a1af444881cd039203ac60147638ec604d41c68c9f005a2f4c5ce853f1e7e1a64759889317aa01743c7489397a614fc0168f3f1e1a1d3c34c867517d6155c2be8425083e109c5ef8be317ce014c84087891de62f2c5e684830632016c0c38fc68ec72f3c09a804906fe0e44146838d193e07340e4876320421a7436586bd1fc222440758c1491230a7407782c28ec701240e681c91972110456d829d01d6301a352c0931896045c4f2438d993e04d41bf8391051a014402381cd03963c6c016821b11221d8c5d98c3d01e60e3466a829b0ac6017416186a504610e360e681cb1e3609246838d250326155c1c6849b1fda00121c6c387071a107c2138d1d1a423bcc3c485751e16127419a4763838e110429e8fe1148a2ba43b186f707e60fdc08f8ba1084a311a448c585008e07340e58f1b17be2e7429e889117aa2fac2ab914291230a6c2b1805d1fbe08c209ac13506fe0e4414681cb070e0734449889119860acc103802b17de33fc89f8bea99ff0f942208c8897df071c40e914717dd330e8a28cc309da072c27181cd184a081c0158ce387ce118a661c1cd039203aa612cc25053a0a646734c2589da138c26d84e918160a6c789489386fe0e441468892826b0dfc1c8828d026a224e67f8bd903960734448844119e20f94661802a826b0e1c1bf8391051a04d422c82b1184a072c0e68ce31126451401583e51122110466a82991829338e5ea8bc905324512449c37f07220a340e3881b112202d43dc4891839607344488893005530961bf8391051a04d40e581cd1aae00ac6128d29198714841ff4c2599c608146618bef21461a647598c2508a634f2612c56900d630926abc37f07220a3409a8d56984b3ebc22c8c249aaf355c67183e71a7a01ac2b483e51a52105c8a48701081145260358569039a07243558f9f0462309414980ea826b072c0e68207005604d48a48beea29b156c7a95149838e452209ac3e507ce04d429f8893229a2f7c5f1804117d6156c20b904aa29b0f9401c84411a4a0f9c1f28d1d0a7e156c8a5d0550e5904d61f383e5038e04d48a4c893103a451e05a87ba826b072c0e38bdf17c62f4c29e824904962f6c5ce8beb006a109402f855b0afa1d5432e808b030a064c09a8bcaa27f0dfc1c8828d227e2fcc1bf8391051a2f641c38bd505660a6c8a2c1cb039a21e443a802aa27f072c0e6820700560f9489f8bdea28707340e58f1b17be00b40238051173a2f2c212857d0eaa19748a1819304922f6a8a1c08b213e017c5e4914188aa2f8a89fc3e717c6105c446513d846a0d5c131513b87d60f9c25451399dae18ba89bc5030c0605d42554325864a0f2489ac6cf0dcd44ce0b68173005544c627b81c10db944be1859110a25b09cc15b512b877a140c0ba81f6a2530ef40b081f2a24f140c0b181f4a24b140c0b181f6a2473bd4285466f8cde1cfa890c4e509be12aa88fc1ef223b1a342845119859a446288dc79b1d4a43e40f785a3019a118a806c501201a118a88cc2350569445e23384b908f9445626381bea22704b418951118a9e089a15cc5010822118a15ac2b9070a0ad2887c50102ba131c25550f5875e43d2886c235066d442e11a91099f520aca883c7a10c69441674b8634a20702ac0ee510186d243f287fc46d021543f616b8f1e9dd70edc77550fb876e43ea872c36d21c943ee16583cea1df13fc2fb90ee87a70e9c1af83d2a1b343643c950f989fe18da87bc439015143d609681dca1e7043485c50f1876a0f3a877c1510c723a8c0f54f05819a3c12876c3b721d70d841e950e98c7642b2873c4b3037d43961d583d2a1c70b5c1eb50e1876e0b3c1ea50df8b4643762018462a1b7178c77450d98e3211f286bc6490e4d43562cf859d0a5d40fe1da903ea1a70e8c2f1862c89271c8c24950d186a20f3a867c21505c20c32866c2150619432e16f8310a1933b04316471d8dbe1e5a32ac6550e39431e11d8330878f0f1c862cec10c5d3ba61d18ee90c59430e345871ca1830e9485fc5950c5d42f60968310a177085418750b98bb20c4285bc2d5216b18ec859c36d07ad42c603b802aa15f024413250ad876a0d541e950ab822a3b0a774cee905f542a618a90a787160a22852c5f70c69066e852819a8e471c8c3d150a58d0619f274fc3b506923a7a6f7c13d1b0f17b419a4d75846a0ac26b9cdef1aea01ac0348d729aeb37bc6c380671ae937be02d805d00be37ba7a8c05d083a15a40458f510815428e2a28210a14341e41798f24a13f016407880869de3010483c8ef108e13ab603a8eaca13b15a4118469b8422))) (q (q (ReplayFast.packedGroup 6 0x11545ff44ed81b20abc1f38eb5009a012c29b857d09da3fc42298c4a89db0abc1f38eb501b2012c02685370afa13b432c86571dee3c34759867507ea1bbc229807f07ce3ad40268537050a012c0408391038e0e1c31f82b71de609941ab832d0cc632cc109811f1385198e2ba8bff00fe3fc460384830f1118fe06684e289db0f9c75a804b009a14dc2be85750112023402c819517fe1184271cff109b713b427184db09d21154789457d801e07243a787551dee3c3432e83f50112023402d8185050a30b4618817b18710a1614287628813072465c8c3d0a7234b42ab857d0e9e1d54786865d1e76023409a8d07030a30c462f42858232084a064c0c9050a097a180ccb9187a152c14282270602098a157c0d9193a1024157802d006a00cc0e381cd01920a1478b8cb8855f3dbc026800f055e3c343968c76855f0abc37e8ffb191d0abe0e681c900be017402c8cd918320abc075440981b2198c02f855b0c7e3dbc016804d198e1cb47a184088c7f156c31f8f6f005a013c026904d197118fe2ad805f0c7e3fc2331cd411ede3d74016804d1a3a32ec7f885b79e221cb206ccc9d0172342c007805701b2198c03b85b70df61a6c5ea802f011219743aa8f1703611a6e05c866300ee16dc64e80d90df61bfc03a80571a16157439d802f17b22f8c5e6869b17e62f047b0853517b6182c5fb473b8aba02e402b8d0b0112195c7598f9d0e760a6c7a98cf48e7715746858f531a811bfe05c80571a1633ec5f58cdf1ab600bc63746fb8172003c5ef86fb0e8a34e237dc41f0dfd1a6e5f58bcd17aa2fe420f873a8b6f16dc64e466381b202e402b8d0b193a1a6c37d8d3919ea30645f180990dfe3ff432b866301b60a742db8d408dff10947878d1c8df702e402b8d0b0dfe107c2ad90870ab6107c5e486fb1fbd1cc629b83f28dff327467d8c2117d602e400787450dfe16dc6ad469b81b202e402b8d0b193a2f4c5ef80890cb23c3434d8d390e5a32ea34dcd0b17a6327406c8bdf229a02e4040825f047e01ec685805717a6327406c8bdf0112195c7a086591e1a007467d8cc117d6308463490a30d361bfc3988d250a86356c6b1902b1abd2f7e05c800f0e8a34e45f185b718391d1620f84191e2e349206cc0b9010201fc06c825e8e7b33ec2128cf081b302e403c807f00fa015c685808104c6114c78780d91a0233c46678c0f19f62f64212907281b3036439e8c271842302c7f98c148e7b3f7c32b865d1d661d540d887450e7a356a0d8ccdf19ce3fc466a40d99e1e2f7c7f080d9084a0b0c66a8c5f03621d1461e86ab0cba04d206ccfe117be2fac6348cdf1986349404c842301b13f8661084251829036606c8d4b0cae06c409a8c469fbf3ff45e74fc38e4a18ba7afc7790bc9197e37c865f01193d760278f6e9ea30e441bf81c7039a030c0638f49809a0a2278dc41908113ad60e581cd040e01fc0154d57831a023206cc1ff0cc63acc118822d01b2144c0a5863c9a7b13fc0f74d21874a18ba5d0cea707910b0e21284271a41048e8468ba10585003600681229a53063c2438f509a1702e46408bcf01de03cc601806d174902e605c85bd195932262a48f488d4b1a946444cff882e156c7cc4c4382d2310a661cc210532337a65ad035208d327e1c88387039a072407584610565310e30183349873310c0cc8c3898df02247af878e98c701747f5878e98ab115461041b18396071c0288301036204ca5efc02f006a2f7a5e9c033005e2f4a5dbc419176d30fe028912e976f114c69c4bb38fc212d43ee4ba988a62ecc212841f17512ece5db84171765307627684e309b613a47e28d410aae14e482a908c980f309c6258c6f0e8a040c0c38ce702ae0c647814bff80b2016c60e8f0b17fd2fbe0bd8c5e9797017c8444bc180d61dba37fc09901de1bfa5d4c4531a392e7602f840a8b2316447b14701840a081c12e417b8396072424f817a8def15642bf46bf80be19860cc808a871b148c2d040b9990202e464e413580b6061c04340b986fe0e441468135071a02e43308ba48d773ad481046618cc20124644844108a62c14352cc8f082e3262330c02d173a01240238bdf17a62fac29e872d1e1a1d3c2298be3082e3e3a05ccbcf071a04d4016837f07220a3407986a50172043c22c8c20821f017c299841f0ab641fa05cc05f07be03cc01680990d761afc692805500a6330462381fd20421a6434e86a10c7a198432e80b9021e021a35fc0f3083202ea35dc533083e156c84146a5805a114c0798d390d4a196435386bb05860a4c35f8053187e116460c8f9f213e33640c381930ade3c0c631832d1a151afe35f8d1c8d4b14cc27681cb09c6136c27481cd1dee3c348108fc51e36347432dc441084a0fca05dc44101750e361c68135005a196c35287010a7e3cfc34c87670dee2f040248d2c8def0a4c1c883870b0a16a42b086f700923bf468e46f787220e1c77e8bb68d4b0dfc1c8828d05260e1c15b86a50dee16145d48b9d1fc21d6c77e87671f862eda5d4c04718ed1bde5e08047198d1a9629e802d038e3cfc34c869d0d421d9c36586f717522fcc5e08441008a291435283f6975316142d48fe10ac245025d0cf0d0d751c06380805500922ea2380cbb3008e32e235fc44112e9196e1c88387071a0acc15b8293026a00b432d8ba10a7e3cfc34c869d0ece) (ReplayFast.packedGroup 6 0x3341d6839f19720c441c1879c8f2b0eb41cf9047025a43d4055904d164e2cec59f905f057a0854315830d166a1e543a283ed0e221654224505f873e0f2c37186e90f3619ac5f780f51682020488a504d825a40d2823c39f208e296404d83cb057a08547fc82650b1204340d78ec30c3e1a2c3cc8cb88b1318ac3cb86891f5d026e1d686e51fe61a0c75486ef0d36407c317809b0a761622823c39f057e3c9c3728ea9197218bc820c59519a940d615f8f270dca3aa4815c39f0c570eb416982150c55408e51c80d714b1408610a9112a02b3e347614d5b9d6a0e7c79386e51ab62c2a807c5d918793e2e0728f8a9ff708542ca85d90dfd18ae18683130e8a17642ca862a9ff30b4c10a8ff7215e3de27fbc2d30ecb085412e45898b12191c3b2859a9fe71b9437181c117fa0b6436d437586ea0a7c1934feb9d5601347bd4fe181ce3fda762c1cb05c23b127e3c3a506573f1c76142a5854a0dd41954f5381c63d4a7efc221025e0c4a7ecc0d719e93f1e772901e9f6729bc34d8b749f5f296434d8b3a9f4b3df40078f7a9f3b04a4098802a9f1b3b541e54f6f9d4e0f2a7b0d13303ed3d7610a831284eb0e2c1be839104e93d5e1c5837d061d3d4e06e802a99c70fa46714f4385c6175a78dcaf9068627aa789c4370b253c26170802a9ddf08dc07182b48ca7194c3754d7583c235d40f142759db609d41cb4eb5857e2b826bac04b0189358e0f181e100963dea6afced50799356e341869b1495352e79a8f7d1da535060508ed29a73035c0f74d2d82a207a2692ca850d362e62660ccc1062934765d08f309a17033409e81f29a0f029c13c4d01857e3c9a67dc6ed079133d627e81ee99e30ef41cb4ce782a213f40f64cdf875a085416990a899b308741324cd585a61cea667c5ed0c3d331e16f82350665330e297860104860cca660c38b051d32ee2ed8fba9973176431646018bfa18042974cb3859230f41c18bd8993f16ac2d7852e993b0b7c8204c99875e0782647c21504c932061d682c9044609b41444c7b8b5a16c42974c778aba3d5a1fac41707e918fe213863e82f7108c0bd4c6f873e44e2330c05d0cc11afe20e86be8a8b15148314c69882e403a631c54d07f12f561648bd4974b13d45d245438a6a1bda276c54309d9317e02f8f1a98ab11b48874135806204d205dc0ef0175312e1d790bc988f0e848554005805e001261ec3ad217530e62138ff8986300fc82f4c2d80c63eba083c1c5020d1abe10186ae85bb080c16e46478402191a135c20104d519c61008670886b0f8421a46c387c21b0a359c3e10d651b061f086c08cf3062433c4c2789fe18d2612c06b213930862118fb2983b00fc8114c1980fa4202395c1c90e552f8e2828be28f1301fc3c44c1580aa3e32605cea50f36302a607c3b92249302e27f8c078c6a07b42f6813d09552ffe27f878d0f323a943cd86ed03de43e414e8f2697fb0e943418ea91d8643cc80f4bf9822e2fde1d28ec297e708d47c44bef89f642925f5c4ff1d4a1e6c5f3c1ed063e18d25f1c3bf01d207ea5efc4f70a112f6e13683b1050e02fc05e802b046e09725eccbd50a5e18941718ec497ab08e42d88ee68b9f04b41b18313061a173c170852f0b621cf25e9c1451d212f3627a850897932fa45f384ee976f05d47ec400d813200dc0064ba989fa051c0f6467f8a1219fc31a4ba5896a3b224c0c3bb1ae91e061ec850a8ec705841de83308e8b0e2c1bd821505111cf615982b7014242c237fc3ad0dfd1cee1d68365042a1bfe85390ba8df701dc7bc46ef874a075a352c3a50d3702d40eb43f5806a14dc3c0855b0a6e3e3c01a874f0e9a3bdc7a083f509722e7233ac0330a721e02331c05d1f3918fe29b8eef1f6515f67869014855f072c0e682ae89db0bdc10944e38a723e3a26dd05504250c0618d8232858701d40c140c985860324039830108133dbc05c4387812a06cc12e41b1866a3bca064c0c9174a0c0464e8391070e32247b781b1017201c403682b109b6102464044db80da300a204c0710d4a31ec14c89808603003c02180b8858703245d242858082151479f41b19ede342a0bdc1951e11044e089893b022e253a089c11f023224ca06cc6990cea055a064c081193a0e440e3838701b206c480b873d0192107c21282c31a3a3dbc007802d009601345d48c3d197234b422a82b70a72305402c80f1053a25340bd808718c6196432b8cd51e1a19d42ba87891de6084c78584830632044c0ab8c5e82f706140c38bee819306c406c8c9d202e1cf404081c7039a349420c8d3907ce05ec75a80c882f7108c6a584191a7200d41c88387001e012c1428bb7188e356c22a8c21056e01640bd808718c6195c66f86750aea1e247798f0b09060c647e38c6882f706140c3817b18d10abe102804d00550a160788c548363326406c8081193a0abc1f381b1005a00d401980311d6a405c18041b1855e114c06c82af050a0f9c0d88eb5009e012c0268cf1081203c422a8c1483630364157828509b6327480b8cd5193e01746788c1501e202246788c250361136e0078f6e850b0a1406c80811ede013412f447381e202220d8c6570cba3acc3aa8f9d03610a1615783e701b23ad402584ed190203c4142845517f90a1622983e71d6a01342ba807f0a6e03c426d84e30aae1d3c3aa8fa51e1a197423982850116)) (q (ReplayFast.packedGroup 6 0x35ea853c1f700ea3aaa827c3ad026202fc0ee50438f1a388e3cd8bee9c0b38146dc82a31c4536ce7c581f29a97134c26b84628e071c0c2314d419e6a3df41464bd986560b4c1d68d410eca08ec1e78b31121224346d98ac31a96035c6018bd89b670eb419583cf121224340e48bd89a83085413283ad079e2dbc10a8765166224244868071208628646a08ac31a96035c0a28db3214a05e26a0d04f217608541d690a5214e140c6a08eaaa1770854437c3ad008a010c4374d41a2663db46a050438eca01c48218ef3075a0f3c5b78b3101262e0c85d8ac31a96035c6df8dcb1b8636ec18f841b1b6606b46e050bd8086025285dc909121a417a85cc0d71b6d42c63cf8bee9d2b004407540f58dde3a5407a4cb989fa2fbc0a88cb883370e940cd8ec285fb0bf41cb4589874a165431885891711417e28281f720be3aaa854c3ad044204c418650a780de05fa840c043050d3a8e13682b11dce03342d18ea31a7919f638b867c9dff02f40154bd985be30f41d68ff30bce3bfa2cec62b0b3a2f62821c0711ef13fde03890429d473a8c87c4eff9ff214bc3008cb3847a0cca640c171218d23c626181a290270b241368ec88c57167c640432b8c560b24136832b038e0eb404d839f042a3ebc144859f0b3a0d947fb820704723bfc3c687990dda0f2440988f11965204e13682c9075a0854144859d0b3e0d0c5f5881313b60efc5ec4eff842a0eb485f82889d930efc77f4141817e0a1a088c4b91d91041e0a08111020d1e563018175066918ae19583ad01360e7c10a82d306ca3fdc132820700e218ac3cc86ed1a020f244fc88c306862c9c16f823d187a0c342f38131025243547b682888c57081c16987950c563c0c09881290a4e00ac7b6908090df3b4c1c5830c8f2b0d2c3ca484b89fe3cc2195c86f057a212c7d7832aa1070b7c7f98ec70c4a420a7d7c215069608d412e432b85be0afc1d68a59042a0d2c1cf830f06560c32425c84b1f5d428e1a183c89f5f21bc15f809b13f22c9c1a1839f07921b943418faea13f0d9471c486f86ca21bc04d90a30dca3aa4341839f05a618ac70b810d1d86427a852c2e102120c32851c3cd07960e7484fc9c9068629ba84ec2d31c51422e1cf862c899b133431a508995321e745704eff8b663bfa843c38305c23e2c755437586ea18ca841c2df1d8e0eec3138cc2a0ff131c83f5081817a3b4a83fc163037141ce2808788996743542f38cb28c73168c31c5063842a0b4c145505f82b23e2a826c5e9043a0c4a7c6cf8d0d35411e10d830c9d7b086c18945cf825e0c320eac39d0d35026e1b3809a819701b403a81b68137173c04d80cb038e0ebc09681d505be0eec186821b21ea3af406284d904e60e5a0eac0cb0b9e026c16681d5059a16cc1cf889f11362be454c8e990c5a1764625911307060e2c170821b1fc20ada81accfb0f4907560ea809304360992815c5e7189507561d783bf21ea3af47bd81d48197173c04d80cb05be0eec11a8bf306661d8c09e85ed153213fc6f7cc2719733a8c0f64b0b984e37bc0f640cb8b9e026c1cf8cb915f2032c54c8b0b0d021a0c5f5908a9617292c1cf8af915323a6480f85d909fe1bbc0778d3d0d2a1e8c81540cb8b9e026c57c83bf16161a043cd8bef01962c42585c5cf14960e7c34d8b0a99730e7c1e586e30dca1e6c7548af919722fbc588903509fe408c54c5035873e0f2c371879b15f240ae5f78b110c6a17b4263861e9f671b941e5493184163c22065c0e90195173e1d6809b1f6604b42e782df2199173e09682c904da0eb41cf82151da618ac8898289061a02fc3c687990a8e167410583830f361bb42e783c911e22fac5f78873224a24c2395c3ad077e43d475e80bd017e134c26c872b1d8a00aa7d9c2c9075a212c16f8215046a2fcc18681a504b53c1687c8f051a79212e164826d075a0e7c10a8ed3051202ac2ca859d0b3e0324317878d0f2e1e6434486ed0dde3ecc1e4884b108e2fac5ec83bf1471408e0b18be29ab73b9437745898f2e1a2434d409b8136162475a839f07961b9475482df1ab632e4625458981360b7c1d685891fd704b4866458981360b7c1cf8feb14b2162461e832b821a17641954feb9fd6026a7fcc62704e20e5a7f9c3ad044617a41874feb857e21be1cf83cb0dca3aa43cac2df201e18b204dc09b15c2026c75a839f07961b94754879510de3fac06b8a989fd73ad41cf83cb0dc63a9469e8a9890df0ebc87a8ebd09a618b42ec8c4b22260e0c7f5479d89fe34e23cac09b1ab5194e32980fc81370e7c3ca879d164e2a8c27f809b10de3a663c68799117f2fac67d486f825a40aa04dc39f14b2026c0f7868f0d0616240868ec28f3b0e7c15f8f270dca3aa43ce812d0c551e7615f8f270dca3aa434186e30f361e541d6839f0f3a035c811886f10e22ae47f9869b203e18bc13482a10a7618cc2cd85f10bea3a623cec2bf1e4e1b9434186e31d4a0e7c81a810d1d8634f451c4795875a1e54066879d117e230c04d90f51d7a02f405f84d303ea3bb60af8eec81370e7c52c809b07960af407782150b123fe437782650d1606bc3cc8cb90c3d1e763ca80cd075a0e7c15f8f270dca3aa43ce812d1d7a134c755862d070642e23cec2bf1e4e1b9434186e30f361e54066839f0f3a04347618a6f17de449c543479d857e3c9c3728ea90f2a) (ReplayFast.packedGroup 6 0x299453c834513911d761d2875d0b2a18bc3cb87990d121bb43528d0117111d761d28c7f1c3e026c71085330af61d3c3ae859b0d4a02d434386830d161a2433586e50f3203ec680901f05422d5c1768376a35b1e7c3d2918519f546ae3cf91a98d0646045c651a785a6374a363c11f0d8d46868cf8dd29dbb0ee476e519f85a20ee41d48f70854f08a4153518fa31e1b8a0cfc4b3033d466e67381ed027a06e42638b9aa32f2b0c5ab8b6f1432212c08a868f0d0607421e8c3b506a20f428c5c115023e289215dc2350575374e6e98a4aa11346844c04dd3a112374c04d8aef074a462c581919b0792465c372518b859a468a6e9cdd315322b8404d8aef0f3a465c34750899ba62a648cf9089059a0eec1d28359231a1b8c8c583c8a1130f0c84451a5a30a385a8cfd19f1605468e31d8f74a3430e2c5f9519f85ae0d4478f4dd3a1c6374c525519d8dca3aa489ed0d31509374e04d8aef1ba644f48cdcaf9067e2c0a8bfc341068a2dba89ec3a5232e1b941e48b029ba7026c1ac8dd322fe058489e9185874a46128bfd17f0d161e6486989eb068a2e326e9c3590136374c0b0913d232f1a0c8c08b0e9ba7026c8bf86830dca465c15e8eb513d608d408a825d1ba601440998f9123330b945f95197879a2c0a89ec6e5232e0af475a8235227a2fcc12e809304160e2c17282271302147c7a95197874a0f2c581519586a20f5a871c63b06d6438a8c9c5d90c39464612082b0a31f3a9469e518d9d4a1e6c585838b1e09462e1d2809b0d021e34761901f05ea2bba8c4c26d1dc61e7c3478f04833704540cd51878bda18828c2c6831d523b0c17a901ea3070bdc80f51818742047c76150db823e436a771c3a50d063aa4771517f988e27aa771c6ef1dc618ba8bec5ed0c691b1e36382faa2f7008c00a80c2a2f30134025830ca2ef2b0c50c814516dd3cf616683bf1d923bfc11c82749be705146f94f1b86220144187489b8032003c06245cf8436173a2cec4ff03d9026e44d8ef901350cae7bd81bf0c26458204dc09b069e026c1958a9911360eec11a859c81370d9404d433b9f2e3cf204dc32b15320cac57c809b06760cac5818f1b13d60e7c87dc3c91d4f3a9c425433b91360e9c87d409b8656026c8bb889b05960cea8bbc89b06560edc04dc09b16053bfe0748efea2eb168c06682b4844b04c41128312a2e740d431b517184e643da8b7c209040e0aca8b2cfe122c945b611c82b4a2d70b7c2f485e719853ed63138fb484cf1e6c13385a321f1099e0e18ea50f3634f419080cd0db6099c15b516982e205ac0155165856a44b4120802a864313fc613832103d94586025804d0625457e26b84391ae9226e1b2889aa2a711b42775047875e04c48234f1b9e362c0a86fc20504160c3a484c5d9021a445a3cac3bd0f29124e27d85f717de12e423381490925227e04a8260913745844849153075e0cac44f889b22ca0b7c1de863b1d6a2c0c8af809b1e4e0c4458789eb0dc604c4094879b0e3e14146d98f8b027a05c40ba802b162210e427d84b908ce124486f8636a2cb0cac484863b1d6a2c0c04d8f1b0b82385a8b0c32b22c24222585c4ff1d4a1e6c58551618c7624228acc30d0a9e0c428aac5ed096139b621c84629213438c8ac915522c20cac75a890901363c9c371879b1cda18743118e650bda14d431a863309f6169c2bd874d1e821324250849d1bda393c034840c9213438c484890d22a6459c8b290878a0a421a8b3c3af02620c4c02681dca2cb1414484890d075e312c187831100a204a47c581f50c3a188c25084c8a2c701f40bf51618656438c75a915f8bb22c0c864c39f219132061de8c8099e30b7c67851598656438c844d0891d6b3ad48ac8b30a1132c0c1cf83cb1d4e42228aed0810795432686483caa2b7130c1f68479099e110a370c25d04ca01c478144478dc2111a8acc2bf1605454e8a9832b14953a6e74d857aa2af17b427d86349d7b04bc75e5153a2a6026c1958eb513d60e741e586e50d0644bc587515586562b828a9c32b21fa2c0a0bcc07502f10dd63cd86cd06ea1b6a8a8cec1203d07ee281817503f5453e2828eb8a29b1a243d151498d023a943ce5147837e06d42638182833f04f40cf51459daa0f228a1c26d058a0a220afc15f1f55450623684b08ea31b2c3a8513f873a44be08b8ec2a1033a9c3ce4def875a08840a04bdb875a0884840459d89fe0b7c19990f30b1317b409e8dee86570d942ce8589076e0cac1dd8b6f077e2b0c484890d070a0e0c1d68215058a30f418682870bb202ac8978a1910961a3c34186ef14f204a45ed44df89be449605e80a89dff16cc15a458986ca0b4c77f83ad0b3a0e0c10a830d070a3b4c0258289187a17643b2832b224a2424486858914f204a405e802b00ee450277fc3ad0b3a0e0c10a830d070a3b4c0258289187a17643b2832b224a242448683c10476162453c81291dfd44be10a83ad025a44bc53c868b074a1e643188595227d450603d8faaa27f0b4c14451399f163eaa3b2c2d30ec944be086812d17ee29e23b2c3650ec944961b0911f85a23c7a7a1c46b0bf6179c7a1510fa1aa2f66789852e8b3b2f6488f832b221e2424486859ca23f0b145ec459d84da0eb410a82890b2a03242ce5115898e12b2887c36105522f62879c2df0661431e26a81e497b30d945ec50bf87da)))) (q (q (q (ReplayFast.packedGroup 6 0x4bc7f050f380ea01dc87951a9875e071c784cedb1e120e5a707c29d0532383a8d3c71b0a1502961d7826504c6086c779846309ae02940f251a1873e0f228ceca89057e25728cdc4f92333142c34681ee821f391c6bf8e1d1b4e394c728802f01e6043a56ccad9098a27728cbc4e508c5463626089aaa3171314042842a8ca7194c1e65189857e27728c1c4f5091d3ede8c08fb719cd16b61d286831d521bbc31780ab0b5945fe0b28241066d3a560368e9501290b0e8ab82c2a29714e48a54179a2ae05e2826c3652099050610b8140a2ef02fc09581dc9b3f367c6bb80ed1b7145760d581f6a2af008400d80eaa27b15342f545d38ba60ba289ac0e70569447e2a385eaa22f056c8cc4eaf9d5e2fba878c39f067e19b633690d2a1a3059c03681bc9ec3140c7b050ab808606d284ec3a9076e0b1c8c44633822a18ca81ec3bb23193e361cd82fa9f0b0e6c5774d2585ca3492266ce210bd50dd63cd84cd06e939d61cf862e9c4317ec23584a69c2f17ec2ff90d49be3226c85e415f9f16057c0154de188da042c1c784ee8ba315c42e84dd38232445a379c3ab0de5357e2f18ace8c630e8c3184d2586b22fca63fc011004204e25eac0bf03c916261dd823509fe2fcc2c483328b9b17342f5490d868a357c623432785b60f2489a832690e7168c73c475d9bf2460c761475184320972366c36f04c51b1e08a81331ba11ad61d086c723011756011801d01d50ca61a083288b5b165414541fb8b6639e20e8cee30dc9046e2ea846d05d103d66e980f50d6a243404d811b067a0d641b781d117aa29920e8c09b1be20b141d081d107921b94341875c83a3026c50c91770d9a04546f08dd11f2e3e4208dcdd301ea1ad448682c504da026c38085ad023608643a881d114ca23745578b57169a0e9465c8e990c5a2d942ec84c70c3e17fc2fd8c7b221d07466e982c50b5a046c106875103a228e453c8a6f09fe0e6c19f82db1d320f2486986e30dca3a94362919b021a0be20e8cdd3058a16b408d820d0ea207ec0e883a11c2e0f2437186e51d4a1a0c362918118fe0b6c17c810d159e13fc8cd4751813621cc70b8e21013621cc3a88bd5947229e453789c9073643ea3a8c09b10e60e8436683c90dca1a0c3a846cd8742026c8cb80f317a9046e6e985ad058a09b404d825d0452046c5328aaf16ae2d341d28e990c5e16548a1828b06f202ac46186811a49046e08d8a3914f229bc1cd8e992279046e0fd811b03a30cfc0aa8b7882370e8470b8e311bf20f2429c86e30dca3a94366868318fe0b6c19385f50af61d3c786872d0422046c0e84c7f957231fc0778d3c9c4329946f8caaf16ae28145a683a521f52f5650c9177033521ce71083a51be221cc73a8b5690e745fc7c245ad858a1c0411a83bb1cf23ba412e8bd50b5a21cc10c852f0c023c1617383329dd30b1411a83bb1d453b962d985c29d37178c3184e79858a08d41dd8ee69ceb0d0c502432585b60c926f8cb4d14de2dbc07d8a0e9a4b1bbc5324c7f8dde29ba31fc5570c7d0c9619f8324921b3be407a48c39d4a1e6c78248458bc6046477446b581ea1ad46e9475d87421a6c8558a208ea30e848c58ec28d6b0edc1d482c51ee119ee1da90d081eb026c07a8a59163a055459f40f581ea19ec04d82bf0d6a2994557839d22b91ad633d82bf01ea374c1cd86b522ba28e235ac2d307360afc1e580fb0dc61b9475291850f3a385c1b789da8cf703d404d867b14ca2abc58e83a50f3a1a3c341869b16c119ee07a8dd30cf61a24598467b8cf61a261b5911e8cf729e4561879d23521a3a1bbc35907520b4487842ed873a3e32134c4590b8503d68d0809b01ea09a452c8b1d164e2cc41ce833f07921b943419181167d09a607a82ed06ee0afc6e9809b05a619ec422884914ca29bc1d18d0105b60cfc37186e51d52387c63f8e1706ea1b6c30a85590be209a4712862f0a763a6a33dc2bf01360e741e586e50d061a6c5b0839d0d064604692463382322a121bbc2ed057e42746e942eda34229e404d8b5703f72e340aad1811dca434a07ad1a706b20ef48d08dd301361c0407a8a59163a230c59883a501f627e40b0819f054e05540fd8334854f0e948d641558bda180c31a84fb168103ee1a29145188d03d61ac87011ba6026c07a82bf14f22d5c07d8161033e46ac48683bd02aa07ee1728db2833f085c049826482ab0ef43ca833522ae2e3a07dca79074a07041de8a19225604546238b8f0d021a14345868909f61e6c04187990c6a18dc80f85ed052e176428283770c3e07dc176819e81eb0d643ae80f501361d440b083bd0632026c07d8e75077a2d5c81e918503f63f4c35a80cd054d03ee1d2818503ce37c473b8e7901f6340437186e50f361a0c75486370c663b0c80f84fb0ab2040c2e2867b02a903ee04d8b57235618dc31984fb0bda07cc2309115171d03d61ac875d0b4e16940b0809b01ea1d4404d80fb1ceb34043728683230a1a945b040fb877a026c5ab918503e619a406680fb016a2e2207ac16106b20ef404d80f50ea3299453c919d1a0103d673b83a501ea340437286831d521a9480f862f0a7615ec3a8859a81eb39dc0f980cd08aa2e0c5c48e75016a107c07a475d813644ac70b8e210eba40f468086e30dca1e6c8c2863709f62d9281ecb57171e461427d903c8ebb169c2d2875c9c43) (ReplayFast.packedGroup 6 0x3c4c110ccd90a5d0296052863b0fa202ec30686190c2612cc07385bd0a1a1ccc39a8ea50d060c1c16f845117660eb422b827904420c445e9850119c63ccc445900c97a704341d68bd3051a02ac0e9893312b22ea44a44bd3870a3ea483b807b1f0d2ece286873f0dda1cd434187331d4a24dc4a5895d12e2468474881891d25114605d861901ce3302183c0bb0966029431d87d10a1a1ccc75287350b7a183430c861301ce11442808ce31766164c5e983ad08ae09e4111828d04420c1c1c5900d1e660c425e9c50d0e6a1a0c3998ea5126e252c4ae8971073e2f4c897899a97671404671917b018e4584061827904460c1c7364451998211445d9893712ba2f4c5d4899c97671a0c37780ab075a0a341c58bfc8fa302ec26386190c2618ec25980a501ce2ecc16f8c4b0a1a1ccc39a8ea50d0635dc64787d09aef0b7c6258cc18b26323c0634bb397663afc0968c4b1a9606d4170807d03052ece28687350d061ccc7528c8f018e164c3e8c95d129625c47488e93027a04340da470397fa1bbc1c58ea088a325644a88cb9129105ee58f8cb9165d02ee05d82d306ca323c05d410f8a0212a205dc63b021e0d940df812d018e47342de85b90b82049c09781bd014a039c2c980bb0fa213c4228817b0a02059c671870282f706fc09680c70b2606f40bd8bb30fa206fc0968127025e46c401582df1aee031c21c90f722e2118c1c284f30a163bbc3998b0b235911461f3807d198200ac05c90f7072611426c5c4dd232d1a36346850a9b1315d42974d77934a12d44d34d6f89f2448a5ecc7350a152b661058ad8821f16e431d836501ce17042de91cd17b2158408780c70b27367c6b78d7101e63652087d1cd17b20ebc8af810f08c613cc280850b238a1ccc39a879b1d52422c2ec917d0c3d043e1d7915f07ce33047a182b9081e043c803826519b2086c29785930189043e660840f07ce0ebc0ee900719b2043c7ce4cc18f12098a5eccd7f1b82394470e8e3d01e210944b94ad987160b8c5ec45618ac235da2c9c2770b25222e17f84c9055a0c1a21bcd89082e362a195ce7f08323a02052c0a505a60d9464780a4860f3d0c2078270855b17a415642ff99820fea156c2230aa509c62978271221d09e61d68f72847f0ab411f425b873a3c8a11fcd8d0656364a0bdc07b04c5043e297827721ed02962de85c106ca141407382650436029408786131d563eac1c18379062206a4799410f814a0d94132821b19b2098c12d863b0a0a039c78785b9018e338c77c8e8f08c613942758437087209e476585e70c0e0c2c17f83070a5e129c445823f0056042c0ac810f02f6471456c918d12f217dc4b74ecb8a0a3b2a8c6cf69228313dc79ed1a70f453bbe1cf8edf89ee3c8a765d1410c3d02961b282650436098c28280e7075e029430985b919c63bbc747915f08c53b2627b8edf17bd02962dc836504ca336428280e719c646342f3830b014a3b241c98f3c814b0ebc132821b04c6141476583bd014946362828ce304ca086c131861f1dde45067bb81f49ed313dc31a4eef9dde0efc89691bc9e130e0c1bc830e9d9707cc03d850519c60724747846309d610dc21c82791e113a3e7798bb70f1102ee71e8da71b82394470e8d7f1ca6109405d4e8d8042004c0624457840a115a073c5b901cd3a2624284049b230e9c7b44cf18b8216f439d41a1810a0682445c1c919e1039e07382d3111535de8c6894091174724073463f873a075a156c2ad1d1a1064747445784120a22195c4171b210ab620f84251d11039e2e082ad06ce18ec06684570b7a115422791cd22820cac06384f1111635dc8d6825b04ca039c25991c30a1a1cd434191b881cf039c05c81bf021e46ac185863f1d9545061b380e901be039475c825b04c6099410d8f032282149c8e8514184b6098c77685271e050cae1b3812d065643d23e8c7d1097e1f622b0c4c5097e250a156c63b019a0d948e690070b82115c2de8455089e098c132821b043a3dec2b082ad1aee3c4c44591ad047246d408784c91e86213c297488b89f2142c88d87328ac301dc22a8457239a03a406f914101be03a422a8457019a35dc2b0888b15b2475649b84c512e5222e44591c5005644cc3215141899218348958f030a4e00ac8999140972313045c84efb8bb218a26bbcd771c32387c77d91d380be31a231fcca119362e9c645863f194947468d781b4a0cb11b483251cf94820afc51d51cd9e1e0fe478e854d0625472e27b878082f737446bb817b1c3146fe8df83faa39308541b28264a38f0e7c27b9105079547168e28a15097a2e2a8e2c4c1096a285a8e1c4f70a121ccc7528d3d12b9470627b839f1e41330602a8cc08cff13dc33f51bf875e04c402781dca37b0ebc4988311061e08147ce51bb9eee129a803c205200d46e654986a5145121e615f887884b7081412d51b7816a28a28dad19b2367272c2628a9095b30afc56c47b98f720afc43a506585c241921c6c51b07193dce14582891ee60e2c8bc40118022003c07551b1837e06f4093818284b7081c12d4dc38a920fe2582cdc31b8a36fc6de8d95082e11045824d6f81e203bc6b75031889612642088f51017115867238d7f1ca639547288e3d0ac2107c8188c5e8d1b1a340f6511d89f244740f651af825e049c7c54cc1875a013c0298cc0a35b467454751ab824e)) (q (ReplayFast.packedGroup 6 0x1814241840b1f4e33fa001c31b031a000c3978fcd1a75000e31286a90d560c5c32e80030116120c01a86051a650b0e6708c5919b6335c0c68537213500160358d730aaa0b0c6708bad18b2336c676841f000a195c32e8f410eaa3fd48128cdd0c1233aa002c18d083e00140458bd7006a0ff466b42c38aaa01ac6b9831d058615ac6b28bc718ea351c20f8fcd031a1aac759865d0e9a0014045902517f600c46b68281187e313a161c06b1ae60c742bb82c306362e8c6358c65083e3ef4200456380d62ef420b84af9e1e2ed2161c55520023acc3a684af00d634ec6a18f2d1772109c1618d36895f15548008eb30e9a1aac32e86a90dae146c035840105a612bc2b18bbd19fe15ec5da853300aa3c5c5df456380d6063420f83471fba0bac60a44af80d6143c5de818d068e022c175802d044d10065d18c6b18e2107c796431d84c601ae31384eb072a138426c82050496095412b806b193612bc18e856d08020f9c2b885d1221e152c22984550ac6304c6778cd31a1e34240318c768ac7158c66e8cf918ce35446a7855d1f9a0a6c3c845638842318466b8cf31a5634bc033858508aa158c60b44018ada011c20084a4964b343c20d8d0c8adb406478790ed0ada105c6308cd71a123f34759874d0c121e0e7e1857a8adb43b42b6431d895e326c035825704960c748768f0f0f0615b66868cdb18ca347c2b68fcc8f07105c645431d8496095c257825509c2139c039878309563d6c1c983890566138427384ab071e0cc464b8c83190a32a46298c7d19420c74244829b16491e0e03983e7095e326c12a824b008e0e4c275838f09ce08147eb810b0056115405483fd1952419464585590adb3acc29b8f58895f011c83884af00d61e0c7f483e71936095c12a824b0c4e1894102861f0a9e14bc2aa856d182210846454c1199ba33e46878d551aa2348c18e829b0a6e1d5c11744af895e1e0e0358783193530062ff84a68f073c3c64584171921129625284170836348a252cd370842347a161c60d1a9108b66448d6680d701ac161822d1a750b0e0359117049640cc670422d80d6445c75982571a22092c670825519fa0b0c635862508aa308c14c8063185a08b40478555063212946b242c380ce1cbc18d878f1a7608b48828d5c80d7445c7a08eb304ae09541258389071e30441618331185215747cf878300d6019c837878f182634546878ff508c23432035c62509c2139c62e8c01185631d422a8c65095201ac302878f0ad631c2615cc67063a3f2c66847839f3e15743c18c5d180230ac63a831d1f6233461178c65053611846384c2ba0323d9c63247838aba41bc7d08d1920323d9c68642c38496143c3a78ef7058615542ae878321d90b0e125825504ae445c6088eb30c4a0b0c6148f9f20020c646158cd119d315c4252c4a50c0933467a08eb30f1e400418c862519a218142b58f671a853346241840b192130ae88b8eb30f1e095c6158c131a2a11848198d0c9857445c759878f1e82023c6158d6b08c230de7b38d469853092c63e478384960f9c02386270c4a0814887852f19ae153c10e8ceb183a453461a42c385863fa412587828587092c1618783992201ac63e42c38496095c1618c7d190a0c7465442c3871e0e2412582570666095488b8c111d660e4c16182b116421e0c7cf829b08a630a23c1cc0d053a114c67442c38496445c75982c3045e31f2161c24b04ae0a4c1c783890666457c1f380470c4e1894102861f0a9e14bc1f3840f0f06417c1614c119d660e241c78cd119de15747e68c5b0a1e1d3c77b911b0666341418e808f1f62018c67b8c11186e457e24f81ad0f0530de67c8c3719e612be2a884ae986f0004023829108e230dc681830b229b06947bf511b9d6633bc7e68c5b1e823d9c7f48cf6a22f1d342878c9aa21f189c312820507ca154429751058532118461150ed8ab6157466d50df991234fa832cc7d19063e7c6024fef99ba33e47cf8c1e9fbb34ec693841917793f0e29b85351a613ea631d90ec9f0f0eac0ee4f6597be3d861ec83c88f0f0ea43c34f3789f23c8a799c6e50dd63b2e3418ea90e3604ee09d901e8243045c5fb8ef51d0100fe0c48103007e048275ecf371f61158e14e856304623f7481c4ea1805e3fba747c5691ec93a0625a8bcc9cff13ec8828f269cfb0ee47b04d9f828a44726c9d18f0799363627b839f0a161ccc39a873f0f363aa437686350c5a0f242f685d9067a187a6bbd0d30bc64362195c32b084a107c73e4ce38efa17e266cc2c91f5d1afe01986be99830d5c88b44ed86c63af21c8c03d09d90dfe1c880c90b2a0dfc146473da2de1cf25e9c4ff22350c561d78f9d12620c52508cbd316fe13045084bd3898a12fc50a4221873a08825d9c45f0619222e0b48fd08fa3453474946ff873e3e4a228cbef15610c1e7e185088447088c48c84b5122909e648c88e51972217a13bc5710c09088e25d84bf124908868a281d681cf049c83240bb8b82028e05185a3017612cc76440a581ae224a051c0bb0c26186405283af21be459c3e880e7099214047a18ce30146078c26b8d4b0572103c8de90f704ee0882051c0e70fa202ec05284c91e8616f43098619075e437c8b3860d014613242808ce31e860ebc86f86ff017a088c44591bd04e2403403d85768147140467183af22be031423180a3081e) (ReplayFast.packedGroup 6 0x3702002c53d0009064e29f8f3e831f3fd462e40f3874a3b5c690400580760012076c06518d102363a68f410ab6317a044c05f0062064c04540878bf216143c5877e80d71d842e28f5e805f1d5c7cf400387260e241c7806b0006091c124802f031e15d43c4910f011202345de8423010e3532046c7890aea0e4c1c4838f084a10840438bba81131e242ba839307120e3c5da8d27084e348c043cefd1e1612740d8402f831e021c01780030492091c10285750352153c10c821f011a03b464d80f30112143c3aa865d18a6063602d818d060103ce6778c5b00b606342878fed060103b664d803501da03cc0788f0b194a143c3a78ef718422fa47bd8c1e81db340c785850f19f21bc43a7408d840a000c0d4821d043e153c2ba8087005e092412380ed19fa33bc10d8f0b011903b610280030352087410f82190a9e15d4043802f049203b464d821b0113317402d80891fe2114c68a423388a635a210dc50f0eaa19746ab8c5281db3c2c04680351a2235846a680ed0cbe11c2046c035011a345c687902f08e102360769029011903b60c28f7f01d9021e0438c8a831f063c64841a98c4e18941f38d88831f01ac5d3807d1935022601a87550cba022407980f117ba3dec609408f8c4a15cc1978604800731f4001802f80d62e9a001c02f1d661d3464d80031e1e023c2ae8782805f017464d800304a6063c212841f06ca06a40178cf283531e3c0178d1f00ab114c697402f982a01541c98381005d063e001808f1936021c0c7821b0352329210dc05d0006094c64d808719061d343c78f9f1a5e305c23090331a3d06a664d8087031e1d3c77b8fc30aba07fc1ee8fb91976000c1298c9b010e320c0c787550cba00d43a78ef700ba1cc47508663052a1e3c2cb8431088e163a0c7cfc32131023e31283030a9e17aa043d10f00aa3c62017c3fd1e2e0a32001cc9b190a000c0358f0f005e2eb45da8f811772021c0318455173d021e0358f811772157431280870e9a3acc0479001178e0c6467440878a6e15742bd402f805e01f620f850f083e017c7de402f9e1e01ac1318c85000600bc66b855d00fa3dac759874d1d9e16fc695407d9a3e3fa4699402f884a40bc0018c85005e01f42128537010e19743aa90990351021e0018c85005e01f42128087031e086c6758c1d1869086e21285370c4a017411983010632064c0768c41094209da043c537006a10940018c85005e01f41028051021206a402e808704660c0418c818502720874648862709d60e5427084d907ce458c2e8849f1aa906a666d8fe919d901f6212853707120e3c2f68559066615fc3a7874d1dee3acc7b58cdb19d601f46108c1d19ba30d424f8109035205fa017c4250a6e00d431386250a9e0a042ac857f0e9e1d343aa8ef71d6619747b585eb0436085418585a1186a33940c9802f01162f5c02c8f7b18190a062a784250a6e189c2758625072a138426c820505020f9c29785d10aaa15fc3aa865d031e0c2c2f54281884a14dc01a8cdb1a8e42643aa865d010e182469b418f99da313c02e8193060103b60cc81931889021e2138660800701ac3128389071e0cc418e80031762334c6888c5d00ba15740438d1901da0a046848f990eaa0a0c32e8d0d060215c40c78605093a343a141c55d00ba1d343aa8eb31e8219747d8840b02920c02140c06b17623444076805d0c4e13ac1ca84e109b208141f285510ba234347de806b17623444076855d0586345c14082830936344a161c55d20490a06270820507ca136431384eb072a15442e88d0d187e30ec0188d290c12343a076c425083e34246868571221d021e03580031762334c02e8c5d1a223e843558eb30cba1d3404380ed084a3c3c68440ed8a86345c61f8c3b006241ea043c31d000634446698c5d1f423acc3a6855d05063b3c689402f805e14cc32d400588820fca001c31d00d6189c3128205000617b400282c319c231ac02e8f6b031a1a9c355865d062e349c1ee80350116021c7ee83e70e920bac076831b04320a04297431b8ace07fc88882271ac214c42a585c51ab23eec2c284531ab903b60268bed01da1154611431799c23dac355865d031a17b48878281182a0bac3a4428199c201741408bed005e021c0768c2308aa11642bb42c3863a000c00282d30586143c2128f0f0b8234d2161c74d0ea61d5475986d70cba3dac62c805b063e06341a3830105d6305466b400580d62ef45d68ba31f423acc3a6855d00d615ec29b84ae80070e3c1c4833100d618940018005177a2eb45d18bc70aba3f342b88eb3221e18143a68bb5093a3ce45dd400587ce189c2758625072a138426c8205000a338462c8ced00b606342b885d1221e18142a78cd7093a33ac1808cdd05861962002c05d000a15c46b28c751f9a0634355865d06023c3c6994301884a4212002c05d07ce189c3128205221e14bc298854f000a0c5c1808605093a0c6a180c30118e90c6e2ae805d060215fc6308c7318ce0b0c3a74317800a18946358d651a4e35840c68605006a022c24e86591a9a0b0e77b8c20800b18940028d651a4e1814211849d1a9900163128427084a34cc691849d0c09000e1c78389066201ac002910f00063f74161841f084a347a161c06b0ac62ee2001cd73062e000c5de8bad204e2ed2001c31700060b0a18bc62518d631d46328c6121da))) (q (q (ReplayFast.packedGroup 6 0x10a4215847b08f214d401890d6802f0c2c282801f1d723be400b84f7004a007c33685d1043a0afc12d4017803e060c259801f06160fac5ef87330e6a1e6c75480290a7e186430980170a0a3ae424d90d311ae2fbc46240178b820c2c00f80171d7e312c269838303ee41c40514029803e0fac32d89191d7e2fbc2698eb911c90096012801f005224142638182805300943e78901005221641858679197212d44708893223a19fc06680d7027a17b415d88ac8053009400f83eb120a0c2c25a8bdf0e661e6c5f7914f11c1007e1858029004a007c00b83e50f0e20143e7850d0e6a3aa448090d31192025447a8353010a02ec6c747878f0e1eb41cf8bdf0e6a1cfc75486ed211618bc1e485d90b2a0d143e28cd50f751e1e3c387f1238221e41cf8bdf0cfe1cfc2f686ed0a860f24441833d068a08d41dd8f2910f91e1e8e082bf17be1cd439f8ea90dda1e1c3fa839f211618bc1e485d90b2a0d1466a88a48f0f19e473c87350e7e3aa437687870ffe0e7c845862f079217642ca833f19aa1fe23c3c73f0dda1cd47548543073e422c31783c90bb216541a28cd511891e0e5ef83d91e8d1dce81b87348ea70e6c3a942239d4a1e6c74882230c691d863c083c88ea70d141e4452791263e4c14e8ec886d303341b442d187520b4476e44239c2639a41518dca87d30ea477543699c1e381201dc3b90f0d0096344802500762072014c4b307e6108a012c63b06d2005c01280c50052213c18584f90a161ccc1f383e90a4e2f4a014c3ab0052005c2a081391f0d149e28084c907e6223228fc2d706d6099224dc92517de23aa1b4c49b0e92149c28f8017004a031487a822706d20b5c39886e089370b5c3a4830b0ea60ee4331866d093600ec1f98823096602923a9cf7109360fcc3a483690a3e005c1bd83a7044e0f5c293860d04ca1b840d683348e930da41658f1e8e630eac81f46678726199a33cc67906151cbe23381191aed1bd687c863709f621b2211c9150982201a10dc63b04350d4e21188f485530d4c15446f18c761e1a36bc3ab0d570ee4354c2d71ee11a9e09c81e48d1b09b43338ec68cf3168c783466d80761eca333c0030511198e01d8818843b0874416466187563baa1e7c3ab079d197e1ac910c8cb7233486989148cb30e7479b4657873e3cda302c43b1f8114fe1f2853f1c89174601d88228b431c4439c4415877a058483b43eb87ce0fac2638503082911f68c090c308f9163e5ff862c8ae3068c04186e7079115b62f18dda886f10dc20f84251d0515ae71d8d7b083e38fa295c4191b010c2e185892d1236147c29582eb0bd6178c1f383e51c82392c20b8e608acf0e8c33645639d82434a2a8ced51d85150e1cf90a28a830ee4875453f87ce393c20b8e6489e70d947ae44af9dea143214ace571c5e0bcc6fe4223827a17b4256418387e6060c88088f48307060c11183f31199088e1f9891b052a088c48a849d8e6a3aa48694183830600ec1f9883883070d9c14a8029003e005c1d7812d093a12bc2ec911318960e0c16f81e1037243d426981831d5608547bd44af852a0fcc84587970e36088e48c822317990a561f983e71116239414a849d87e6246a14ac3f3093a0a5419f88cc852b13dc1cf8294893b0e7c01d849d211617641b383f31072444c10a888c893b1e343cc86ed079212743cd83e707d613dc5f586350bda129c7ca84d31d7e206224ec79b1d4a0f9c4458367105a04b427b863520fe17b442b84ad027a3a4214ac3c90dc61e6c14a4409803e005c204449b807620e2238c3b9212910560b184a887fb0d7c6c840db8ee6199c06d43f387fa10541f383f30842392220ac3e5082a106c71f44478ab615ea211c8f907da240220ec4d303c10ff672883e507fa105c71e44018aae3b3a1fec3e71c8d0fde804847a87e70f9c1f28e3a8587107416143d5882a35ea161c4231c7508761f584f70a161ccc3cd8bef0c6a210c2f684c71f2903d627c868c80770f9401d83e71c76087471f841b01ea143439a868317ee107c6bd8e3d1d52407c2ec82c3036638ac0d68de50cf2382417a810d049e092c2d6831310f90b0e00f8017012900ee10e801f07aa106420a84171ca236041f98e31007602ac3778fd70d061a2c6ec87350f32143480f82f5061500ee10e83d5082e105472884191b020fcc7188e65003e005c6d4803b07fa3f5c83880951bb237a40c2810305861cd428680f581ea1f9a161c2c3230a1bd475482c3203e15041fb43fd888216f472e43f3803e005c0d9809487ab08741f38e491c9e10946be84211c8e0f9c30686190c2639347168e4b0b8a073c1f383d51bf6092c70583e7003e005c7eb90711baa19e46f343d587ce00a400b804105e641e434f87791fca40ec6ea40f5839e03d21cac20104061ac21a4c3a71f510c761d382df06922ff218dc6850e3211ea18bc3a707a90c2e3f3809b11b90c0e27b8636850313dc285421d922a246c14083e5043a38f416187350a190b0e3418ea917ee11dc80f421d92360a0410e429587ce0fac31a85ed20a50a0e2ec810d1f8d0a06259890f0502070448d85090e6a1a0c7548bf70dde407c690843f0dba11bc48a428189ee246a10ec21d0982088c39a88070a1613cc27c913b02c6217a13bc5950156356c690421d9d521a0c80f8bf708ea245210dc3ab21c106c670e8d7f01e2) (ReplayFast.packedGroup 6 0x8ce08481a5008a15f2116c3eb195e170402a8c9b000232bc1168d090b720f9c68a422d8002000c1328c9b04f2081c0d4853100aa322c020906b1936015413c8207035208b46458789195e0bac65290610a8e13842738607095608cc15d80451efd0aee6248c4f0ab20c2a119c4e709c212ac0d28c2e845b3bc4645405584f2081c64d8001195e000c02a85d9045a12940d485bd0aa508b66578001193609e411980550bb2000c1c78381061e14d4103822d197e0fcc15d81a90a92353c24d824f0812187c2f6867f15dd126e0018cbf1776114c0198d5120f210a62ab8f111d9d0aee69b855b20aa000c1078cbe845b01542ec80030a6a109c20d822d197a10a45dc8c891a7e16e46a185571d9e1d3c786820e845b109c15d807f0f1215d4001838f07260e24229822d17850aee10381a90a9201fc3c48575084e000c1c7839307120aec5df822d8092093c77e822c8577155c21385850ba211545cf8ecf0e9a1d9c81c85c1175d08ce001839307120e3c6878b250936108403985750f12093c6848efd009208b62a586e080ab081c02a8d0f164a345c21081a90a9a342202ac2bb0a7a081c29f841b08420154320822d046606a486f84a4846715342a38d2a845b08b469840558842106c1038645035201542a682328c8b005c3138625094a35146a1854d1ec5190629f841b0006155c32084a51a8a32f422f8c411d9e3c4479d4641857614f42e8c24f0b0a155c22a8ecf0e9a1d9c64190391809152e62180948a7f0aec29e8207000632fc6a985390a7e129469181a908a6010422a85471aa2307c6a785570b0a152c82487688a9740e41278cf88a7f005c0018cbf0a72081c31386250a9a117c2978c450aaa415a15dc207084e107c2128d531a6e0aec691453d840e2eec5e2841b08422ee415d8bb48937343c2138bb084f332bc2e0800104f1112619f83c888530fcc20d83da87e7343c1798d5286570cac64243db9a8a0bcc6864353868643ea195c2f3194907fe00181ff196e332c17a8c3283ff3d3c17982f7187506ae0018ccd05e2313a000cc9b07b614f415e80030002020412f400187b614f4657832b06a6000424d84530851000600186150c1e186426d8353093600045fd8ced08923332000c45309b60af41c983890566000c2ac857b0e9e0004786854b196100062ac8393057a0e04001828700e6136c229874f0e9a3c347598f9f1f420fcc0d581ff211a3cfc5fa80010f1d07fe0ff80031992332c14d85850b8a21dc7dd43f3800632241f9821108aa302224dc07306de42f21f9c4eb09c213642738bc908422f820d5c00318da33140d5908d217a2fc2195c53d07b60af4657849b0a7e185430c84db07e61294876800300920cac65e8cdb0af61d3c3a68f0d1d6642347cf8be51ef6306a195c4a5009243b415e800309d6138426c84e7083632fc66e857b0e9e1d347868eb3211a30947f78bc9052601b4195453f881214fa24dc53d07b632bc30a860f0c32136c24d874d1e82174461b8cec8ba30d4c001849b0e9e1d347868eb30ba232f466d908d1f3e3e845f28c1b18ca010c03681ab012917467a085d1206633722e8c003090a3eb4747805706de32c485e854ba11a2f5a1edc53d057a32bc001860f04a20f6c2a58bab178e2ee429c855907e618647c78bbb0e9a12147a08f448a9732bc29e82bd07b6152c2e843db87260e2477e83da8ba332bc3078619000631e46548c91192e14e47df8fa70ded0fce1f98bb88a97109c20f86191a6d0fce20d83f28a7f1864252453d9906170465744db800614e429a8cca893742642bf855919d91126846855d20a910a60018c791942326c3518bd0865713841c4832a87b701fc2ba83da8813000c1c98381050e405c33343f38c322eea1f5c00318f10f9e7f883e58e9e0a16786828487b70d647814353857a000c12f432b812a45747be430b8a7a010482542bb8a9a06a2091c0ef02450abe29c84da84f3000c12e406f808a01bc10ec1a50129074e1bc81e0839b0e746b781d68307045c0e94105a102340205cc017077609b416f8ec71d8a07341bf9179005643cc8c840a3881e4032012d1c5004900c600b854b0b2100a600b82af017100965c68b8f0972286200fc34d20d1005e00b873305020c2a00bc3e7003e0c2c3cd8f690bda3a940148e91027a445400b802504f20d6c3e9879d11622234164903c8053009400b885e804b007c1f984c709660c2c01280170a1a1ccc39a873f0f361c5c75486ed1ed217b4014886910da1edc2338bef10ae0d6c43183ed08f2176430e85c10b7a198c427840921a634041d888550d1a2142014c30b07e612cc28687330f363a9400f84c709ee070c0f78e91019a00a43ce80cf0062007c1f984c70cf2126c88c88b8806301841858017003e0fcc26384b30a1a1ccc3cd86f51ed2157c39a87170e1e13dc1ed80310f5224741f680a30e0e110c22281050b0a02cc2d4876b0c89028e2af84cf0b1611ec23c85a9020617143b48fbb0c8214ec01b844880630c2c00b801f07e6131c259850d0e661e6c37a8f690abe1ce438284f707ce0f94233848d1f82162c2d487690d860fb4745842b0b8203c4195402987e612cc185850d0e663a9400b84f703de3a4403081c30f361bd47b4855f0e721c1439a871707b61e9c3ee87e108ce17bc0a6848d1f82162c04f87d507da)) (q (ReplayFast.packedGroup 6 0x2540c2831900720d6414c83bd07760de4294820b040a06940b4830d08260c242428da11b2e36946cd82f11d79121600a802301890c262ea8207040a381c6fa8db70612373a199c207002a1824838833686130bc4303429983b20d6401c8207002a0824105802306320ccc198829901822f445e783971b4208146cd80150c12369c8038da90702365c18481a51f210e061788f3b032e3c9214cc521002a082400e852d00460a6424285ea8533008c26c83811ae907661ac8039002a082400e820b040a008c6d58ca31c6a32946ff80c10a3e136c3138e2505320e5c0ec8ddb05e221ea14cc2071c220ef41dd85d505323722313c01506b20074103820b06320b343138763012a401a313c2071c2208146ff85d51b92018c73085390aba40442bd460790a6035c45142998f720a64455451f838e181a01cc3590a3e16fc43a8039077a21342ea80d71b7500e6103851f1c0e08146fc820b06320ccc19880390d323acc7d88fe91c5900e601c872d1c61147e19e851f0b7f0b34380451f867a081c00a801d041608142df884d22560ef43b188970666189c44380950a3d189e2f687b91cfd16fe102887501ae079c2ea8db518063014313833d0c72180c44b8fd90d1e1a0c2df8887076a3b6c1d583a7103621ec1788bf68b7f1ee42df8db88c7321d4103820b06660ed408288868c4f0cf4103820b0c4e1d8c426863906660ed41dd8887020a21d231cc33d040e082c3138763109a180c44b84fd0bda190431c88750baa42e231cc207067a082c3b1884d04120eec5f9813d03da1a543d18639059a0aca320c33d04160c6410386270ec60074294860308261904426833d04161622320c84d040a21d42ea80d71b8a36fc6da86bb1f61189e19e8207002a0074102889e8c0f0ed41d58eda86530b6c1944031877609b415b81c707620e5c17282e7006202f405f802a8c0303f4337850a8ba3026c4d644cf974207b21a6c2df069a0c420c1c11703060fb434386850e221c6422284cf08f5172e15f8f6f1a71075e1ce879f0f461e9434186950dda075c69e80ef0795051e0a384bd2239164633780fc8aff11b40b684aa8afb12f45e64573873e43141e5455989ee0ac632790d2806309b41588ed900620a1a2a8c26d017a038487b454d86ce06e206dc0db0b51152e1ce85511e8d14fe086868317ed14f62ca8e9c8a6b3a9474840fb873603ea23ec11f08f9012e30181692229005e050804b002d14c6755837903c507fe291834f05be149428d81fe8a5f09b47738379051111ce02c8472801b2fdc00686ee89cf119c27a8490802f005c75644e1802e39f226dc01723790c5600b831484e3005c13844a5802e2b6224dc0171261121e00b91ae890b005c8d4440b802e3e72204c01722d1057e00b815e87eb005c77643f3802e385a1f5c01722710f9600b916487b7005c8b543d5802e327a1c7c0171b650cbe00b905e8657005c843430b802e3f82183c0171f150b0e00b8f5284eb005c13a42bb802e1caa148c01721050a1600b873c84f3005c2c8422d802e43520ffc017198506ae00b8c7a8353005c300418f802e44ca084c0171ed9022e00b852e8057005c01540658aba017429c803300ca4004084808b0682414484c41098a723e0a032c55d0a72404a02bc2c307aa35f202ac4f7060d0006001800100aa32bc3098065195e326c02a861309b618342dc80570af61d3c7868003041e31e2047c04907f5015e2ac85571ad501560c78279040e000402b81a90a9a015430f4065865631e202ac001031e09e4103805703521534001838f07020c3c2a4878900aa08b410381a90a9a0cac1f54057802e0a140c7805504f2081c64d80010006189c275862509c2136427381ab1f8a156c047829105d60aec2b9852f0b9614c40ff8f8f00a61d347a08ff5173a102c62b8bab00ae01947bb832f021206946048f531e010aee312913d0c3d0a4613c82850356139c275800309c213647e2808f0002063c02a8381071e0a442f684a716b62ecc30f4291802e09e414281ab09ce13ac00184e109b23f140478c9b00aa081c3138625199a15cc29785310809023e0018483090a121c666808f18ad06ae00b8001193609e40c78055040e000c3138625070213841c784e70a720a442a6845f0a5e0c342aa85730afe129c3a78f0d03562d6c109823d007a2d142fb8c4e8357005c64d8539000209e402a86250c4e081c0c782910a9a14bc22f8573050a06ac7448d0d05e231020d5c1ab1a310a4600b800104f2063c10386270c4a0a442a4852f0ae6187a148c001193614e413c8285031e015414883db03fe156c7c780530e9a1d547a0865d1fea321417986bf18e62f1403d821c8523000c1c7838100020c3c02a8ae705a6199a142c18f00aa326c0008003197e343c29c82851a6e3e3c3a78f0d1e76311422f83f3041d0a160018cbf0002063c02a8279040e0e041c781a90f1215242a6830f07e6187c116c6031de6450c573418f80aa326c0c78d23205a000c1428cbe831f015464d8001195e08b41f58c8b057634342ad853907ea3e3c1488bb10e9e1d3461d82331e82063a15dc5391de20aec1f283f51a8a0a1418543e58a722ee41f28f8e85770aec648430b8e9e1bdc3038d468577418477885390c4a156c2a28f8f05d61d3c3a68f411fea0c2c62686070bd6151c15d430b98a6) (ReplayFast.packedGroup 6 0x360c129804f1b5a0e0473583910d321a8432e8ffd1b9640cc3a343818c2e017a129c1951c02398c10685391bba3adc7358f15072108c601782591c4d08360ca8e01005e389c10682591b050836731805d083e39347318ddd007a08a439686991d6608c422984550845065601782531c4d017e0178e2700be38dc20d8e63005e389c02f8e37011239641068d83084e377429c8195200a384a0cac02f1c4e017c1268e3681131574032c24d1c25017e02f8e4d1cc639641068d83084e00bc7138ddd01123804032905b0702384c2ab83191cd20aac77940899cc639641068d83084e00bc7138ddd048e384c8148c3880bf377472c820d1b06398c213805f032a38dc7ff8088832b398c6ee8e59041a360c0178e27032a106e1298e00832b065433a420d9cb20834700841b005e389c7318ddd049e0964709905d1c6d106e0178e271cc6377420d8e4d1912114c7338e6904b238dc2148f3a841b00bc12a8e26826b11546e5402f805e048e7878e00805f00bc6e58e631bba00f409185b71b06398c22a8e4d083e138a091ce630e5a3c343a78c890246111c72641239cce398c230875c805f3c3c700802f1c26398c6ee803d02460a4c14e8e69041a399c0c98f0d0e9e15246c180f1026915266ee803d1cc609447fb8e370632111c7268549203a37ac73581892141111e29c84468a9338dc7318ddd18320e0472c41359cc63c3c7008ddd007a064c350865d005e384c23981351796109c6f58e4d065b306472c420d9e1e38040178e131cc6377401e8123053a39a42b78293057a152480b8dad01de4234350865d07fe003c0248f031b06099409a832d1bd5048e0918dad202e08347338e4d03263c343a784530ebb1004734420d8ab614e480b8e6720aa064a0d2c1a51bb900be731855d0a7208340178dca841b08343a3c4551c9915a63b7838788a639a2106ce63196a398c2b482bd041a08a420f84170836360c7218e590e8e01241c3908d00da1a646e58eb318591d1e7318dad196a105c8478e428e7b3e7c6e5472b88aa0ad2388cddd04661d3a37bc5fd05ce0cd237ac2c91db105fe009800f02fd1b868698a3483170e7437186e51d4a1a0c748818b1d85173e754908a864f0e6c19343e587760f921edc34f07b5139e25a84e68a830e9c2a0433385ae0cca060c35b018115fe281857e84eb0e1413a4327867e0c9a1f2d16f07c90f6e1dd83da85ff370c17f427187aa09c2192c39b06490a461a7829087270d8c2e7432b84160caa13ac39304e917ae7b08508802b17ac00a401d841208143778c4701563b444634015802a007415e8095040e081412f44578762115c2ca8c6e86630cc41e446c79a7a0a7487c46c3840a0ebc1e6813286d30da47028dc7053636da013c831118e005401386c710011afe033878f1cd23e8472f46bb867e0b6c7c64695873a4052346c0bb013519e61d0869a8cdf369c6d184211b5119b6099883085ef0e9480a82f72191198e2f085dd0a310ca62448c26861312ec5e640398266198c19488d1073a00e474990150d061b9418483c880730e7401c860708ea1e0a01cc33d0072432423a91c08653055419480fb10150ca60aa820706de0ca48c2833f0e6a239c0608921179a12ec4884329873a0f241ce820506521b92331c13311b20554494453f873a33ea297c34b198d0f368648f270bb21b9429f831285070c3c141830c86631b8c752879b0b7d04ce19887af040e0814336833d02660af415f881f103631bc2ca85b30a5d04ce336833d002a009c10283cd0dca3aa4845866304b20d946fb882502660bdc6e84663840e0814331825e8cdb1c04331c2d310350cc62f58847066217b48e346458bb20dbc30f45eb857a193a296c33f0a430e7c76b862c8663198c2ec83310c8a0af48644331866220a41cf86630bb218b43c6879b17de20fc26385210a5a17ac333c3670c41198e1b7883b066220a43318825108e0cfc2f18e87106a17dc25f883f098e3a12331c8470416081418783ad0cc620ec41a84bf23810cc6103835b018220fc1058763102a13f41cf8331027a19b2198c20704160cc47c48379103e199c5ff85951ce919b60f68ea50dc600e41e54667840e0cdc2f68e7f057a115c40d4663857a196e31c864f86de1c02322c6150e0118e631c83650e0119062628f648c7321ec44a82950fd9189e16d88448c0f45441e445d5873a451489f45bf9a7a45d487c456d89821422294c8870fda0d0c440451f8f361b6c14b863688bf13e469c433386d61c0211fc801118e148400a80270a5a17ac09c88fd023215b202bc057047d0ca63418ea9230a1d72184c33d00710a662fb8328852b434c10ecec10ea5076604288f0818305a47e94039857a1c02011c207002a0074105820506b2008c2ec803903b20cc4060821d06250306060887a83b3030401185d906b20814784887a818300741ac8207041600e400a80950ec6008c0ec907102d216fc10285d9052a1754060829901ae216c43584b710c90a6645788bb096e22da0ecc359040e082c01c8015003a02543b18023040a3e242ea80c1109a035c43a40c19b760bcc6da403986b2401a011c359040e0814130803906b207642948521040e005400e852d00460254199829903723f4c22f84130612030409685ea861336746d08da71b4a36646d48da308421d1a14cc015003a))))) (q (q (q (ReplayFast.packedGroup 6 0xf6e0e18fc087ab0eac874431b89ea0f8c1ef831b23050e1e1cf85ea8703120c1c084f507c60f841c38fc0879b0e6c1a285ea87230f741f085090b4211121c7c3ab0d510e0649583810fca120c1ee83e3070e026c18a88db0e2a046423d43818702120c1c3c4c919250e0618a873317990cce31d8540865f0ee40118fe2865b17dc247831b8ca2441a18ac3e307c213ec383421387c60f7c109430b89f60a461f183df05210c1e0428570860313fc0e183e307c21c1c1808681227d07e60a88ce703f21242180c39f07c20f8c0e186df0f2e18b436e868f0dd6145c2888ba90ea609543bb85e485ef0f741f190d30bc63d32047ce3d011e35fa179c6ed1a01084e109909085e30ebc86542c380920aee0398094856704940af42af87ba0f8c08b831b227d0aae16f87948523084c390849084e31a0c352425983860f8c1f084d10d2e07b212bc2bf05d9095628b85130f3e1a3c3728c2703da3f3c1e4425385a6093610c8264848f0b7c1a7915900be41da11fc2df0696411c640802a846709b41bd82e505121bd4026c04d005508c61dd823505660cc41c5833d0b1108be3708a2c845b3a943cd86c684570a0477a867884270f841f186dc84230eec885420d8982434c6bb879709961c6c2b6420b9c5638c420b8e2c84130b144c0420797f213042574205857e3c8a0ffc5d116b9078e1d881e283fb17dc33f4041808207f44e1811f143507f608a811914f5010652f89ff022e2d6200ac0150081005e00a80168063005401841ab802a07fa05cc015017106a600a84e0834b005418a4199802a09c20cac015090d064e00a840a831f0054204415f802a057a0c6c01507e9061e00a83f2826b00541f54133802a0f6a091c01507a9038e00a838e81b3005419740c3802a0c2a04cc015060d025e00a82c2811b005415d408b802a0a42044c0150459019e00a81aa80bf00540d4405d802a063a01cc015011500ae00a802a804f07740ef83790047134c0fb401d87363b7a00ac01500461c041b7833306ca0cf411f802308ae18e200ac023234619b400e839d0046081400a83cb0dca16b4011865a803b00e44008831004608241028887003a1a2c3cc80151a4214f401340398046193a01bc103006e00d2019c4f90b95008e16b802305a6221a011c2d30b82081470182071c2a0af4011813305ee00e4019833d0799008e02e80230b82019c02f40339c7209646c28e6500661574157405f90f6017c294909e80cf0b3402e80230b82081470182071c2a0af40338e3904b221d44408d851cca08ac019914a80cf0bcc8644065827a455202ec2d700b9017e24290f480bb1f2c15e87d9073e0f2c3728ea90416081486990c90f8217641b286c3061d016e11b91348083038c06e802b0812349201fc2cd04c6011c12e403580c202642c0402f9cc600bc7218035082e393403285370eae398c0178e43006a10946c184171c9a00fc70082551c4e114c2108e590082127c6f586bf00b50106731802f1c8600d420b8e4d0f12384c22a873c807f017c71b8035005e390c73184171c9a01942108e59084a360c1ee81fd0082019c0d681af1bd637740818f3b05e21a6434f8eb30ce641bc01f8e13039e093c22a8e271b9601740308dad0c7a010c04b80c280cf017c71b8035005e390c73184171c9a01942128d8300e6108472c90bd1b5a0174713824f1c263f5c04a8ddd00263cec34c8eb320de37ac24f84551d750176731802f1c8600d420b8e4d08a639a429b805c80bf398c0178e43006a10946c184171c9a114c73480730842396429b81b304b242f47138dad04ae380402ec2110d3a1af4448813480b310740fb40359cc6143c0338d830e9a3acc0448e4d00b200d4713805d08aa114c126805e806b1d5432e80891c9a00bc01a8e42811300bc72180671b06474c73140599c6e00bc72180671b06398c044874d0eaa02347598e4d0cba06346f5845308aa372c02c830100be0664196403580ce360c01a8473026901967318557070d017602e806480cf398c06c8e4d0ab6019c709802f1c86092c1288e011c6e048c67f905b0e21048e6f580691cc600bc6348e4281b303640338e130f12398c6538ca9049609447008e37024636b40c38e6908b61264816802f1c86010473185371e1a3cec1098ddd05d606bc0ed8136830f398c01783e71c85048e73186a3070d036672c802f1c86019c709824b1c02094471b90611bba398c839878901b208cc81640d9805e390c72c824b1c02094471b8ef11cd6398c0208537095611ac044874f1e1a064c1098e6705d6447a044c50f1cc5019e0448e0104aa389c0338e4d01b21ab46e540d99cc600bc72185370112380412a8e2700ce39345e084591cd1019e0448e0104aa389c06c80671b9503660178e431cc614dc031856880cf01cc0448e0104aa389c0238e630aba00bc721853708c239a43b78ff10536019c3a7874d1bd63bdc759822f0632457c72c8c31034a0252044ce6301b21d3c04440d99cc600bc7218041212d022601790451c85017e7098e69084641d202dc24b1c2500be78e8123005e022471b8e6320b23772017c0891c6e017c0178e271cc637742ad855d0aae39347098e69048e30643c4824f055638046f584831b063bcc79d805b030e040c18c80d8811300bc7138e63011200bc71380651bba0654700820d0462) (q (ReplayFast.packedGroup 6 0xda0bec94503ce26740be8df2850b0b3c1db84ff04da230c005403784f226444ac83a1052613fc3ef8285134e1a5479390c90dca0bd43418d93044200dc2674285859e18ec7144279800e0a4c27f87df0692269c2b990c91e4e14ec371879b0c6a18dc2e28fe6806f001c01b8e9284ef0b1c1ae4259875a09b416282151da609dc8a141db876208548a1826d1bde3b4c096836306260c341c182e105c6151c75182790509054e1bc8b0a800f054c27b800707c60f848988bd8835317fc2fd803882a724ac0d4881102a6242c00382af097224bc0ed85d501f60cf41a188db055623ba109c273031d076e0d4881102a6242c003830110e106a648f81531216001c0d483e107c60704383868103aa1f920d4c4ff09f621c449790230fca23040a9890b000e026c46d82bf073a0f2c3728683230224aa0a9c92b000e0f741f181531022045c3f2809b11b6460434287190425054e00381530d0246041c04153800e07041c88871062a303c4974017824a04d2003c0071256005c43883910f1a434c1c04017800e212400b841b021a001c0a9890b1256212412c88db025a0f920a9c0071092005c49583b91f0e1d7c2698eab214e0434003884904b2236c06f8192802f001c495884902a606a408681db07be242c00b892f0972204475f825911b5005e1dc8503002e11c21efc00707be0f96408800707ca1f921efc007109206a40ed810d12560f741f18ebf11b6141475c88ef0bc611fc32a86ba8353001c424892b02a612cc1ef84d509a6227405f80bd0fca06a448583e51022063401181f50706042c06543e5800e24ac04d829511b506a60038849017a02fc0a981a9081224bc25c881087bf001c424840b03c10f6627d9172879b024c660809100550db60428d70865f16cc1f2421d843a39d2003c00702a620dc25f883c865b06448d042f787b2150a178c4f90a1509661ee83e30bc6434c0fccf4b08fd001e0a9800703f212ec25a89128427178c23f41f9924612fc48b41578e660a02003c1f902a6001c25f8157181e44ac14888cb11e6238c0dbc5e30a59032e05081b70196010c0154157897e12cc0ab8ebf09a6135442e84f707c60f840e186dd0f3e1a3c603415789ee0f8c1f088cb10ba434c0e1871c800f07e427b83e307c2001c47f8c0f10ce070c383800b8e66142a003c185090613dc005800707c60f841cf82f110ce070c12c82130e0e1b743c286e30f3e3f6c1e48635063e055a178c4f722560a4447488d304ab0cfc3b0421387c60f840e186dd04a907e60a981f9098a130448941f989ee0f741f183e110120a0439987350e0e1c3c6438cab088a16f405587ef1e1e1704145415382a6084c19683f705e20db417b81f90fd50bde1b6850322561ff41e68803077211c40fb880d02da0bdc19787f6879b13dc1f183df07c23f0433f83871926323418f849f18a10db627b83e307c23f042638c9285e30fdc27b81f905e2142439c870507ba0f7c1e6836d0f6a462c42e43cd821a0f9c1ee83df0fb6462c48942f1879a13dc1ee83df0a121ce438282f10f9a462c47942f187c60f7427b85090e6a1c5c23c85d90e7e1bb433f8ec907ce04340c285170a260e1c2a1833d0bf21dfc3b582f10a121cfc37685130a2a34042d442f187e60bc43e343cd91fe0f8c1f084f71f820dcc28487351d5218b439f86ed0cfe145c2898511079a150c3bd85e487ef0fdc27b83e307c23f0428483730e6a015475485950c5a22642ec892307ce043466f43f791aa0bdc49143f38f861d4c3d543e787ba0f8c1fb850887b71db42fc439189fe070c1f183e10e0d0e0646d809b0fc90db628183dd07be11c41dc8f87014207dc0d4804f1c7a127c71d4017802e07da197c7ef0637413c04c430b8c760b54379429182c6131c096854c825311b40b681290cc9084e3d882131066212427b815310820f741f183df07c23f0428481c30e72205c3828c0f0fd2462c41b4213909213dc1f3881702a621041f183e10cfe3f041c3833d04261fa41e68343104e0aac41542138a06058c75c8c51063e20aa0fcc4f907cd054e0a981f9102e0e04148914f105507e60a981f91066212427a838103860c2c109836d027a05442f6882b076a0cd41bd90e883f3054c42484f507ce054c42481f90dd61c6c5ef41f982a6205c424838106360a442f6882b02c20d6c1de9077104e0e6c3d883cb057e197c410415387020fcc0fc832d09ea054c1f387b5229e0a443e3415389ea06141ee83e102a623dc283873511121c3c1d891030889054e27a800b000e0f8c289851507be0f9c28483870e661cfc38f86ed23061244680831f02a619dc3b585a91e0d0cb63f2892b05ee026c46d429189f60f8c1ef832c83f30fcc7c38291113a02fc05e82d508121cc427d887103f223ba148c3f3072213d41f183e105220f6c43042919fc6134c7c383dd07be0cbc1dc8eab214e04f40ac80a1052200ac02784551a350e4627a8f8701560e421f9c12d07e604ac1ee83e307c213d47e083fb190d106e0ee840b87622272204c18d065d0fd61dc80d883f30f8c1ef81f887e7236c17b892a87d70efc04b81f287030e043f4881107d617b418d43eb90220c6c40884f507ba0f8c1ef85f70ffa203417b87f7075e0d3c1f5813d09ce1c8438b847b08f204342ec90ca87d70b7c4088335077a1fac1f3c3e307c2) (ReplayFast.packedGroup 6 0xc7c73d85bd1cee0a245c087891e1e092c21b408d85021cd43418ea90d4a29dc580808d038911ee341870288e70b4c3a84247875a072416f8161077a44a47fc8195048d09fe7e48585006909ae170826b081109ee13d827f072d11a60359101006e2e3c5978b8708d211c61e78ac088d32e3c01b8b0108b2115c53b44598d4a1a0c39a828088af2e2c1d882810e6a3aa48698b55025a0d9c827832b2199111e27f839f0ae643241e585990b2e1b8c3cd863521f2157c2e284458b521dac20444298a7617943bc83e2884f189479544238432154a210c5f90e520f8a01ac6cb0811001e0038034883b001c331400d800e003220dc0071975102e003864a8013001c0044409800e1c2a1fbc0070e4d0f9e0038fba87cb001c28c43e3800e1c321b8c0070e810c960038648862b09bc0c742f98bb24102124c5e30c6106962f385e90245060e05a84c3030505fe04280fe80d701ac1f18037171e289c04d8b65052a2e6a035c3e3062a00dc0358a1707ca03461cf820e80d701ac18a80d105f20efc1cf80e917c6204c2d9813d1dbe0af477f912d045208dc11a8af702fe0d0c29083250bb22bb40d2824909b50be61cf803705f2083c56f42f9806e3bbc15f82810e6a1cfc75486ed211639d43a985d90b2a335458d420f857e3b7a068c3e3062a03444098b0081a30f8c597803705021cd475480d1038b2d548698b8a820f043479f82f881a3001c27b8b01170e0a04399879b0c6a3c1c2d385a50e7219ac39a8ea90e2e240c0e2837107ce083c07e80ff01a203540598b8b238a041c3148599088211e42e3846921ad041e00385c50bbe1c3439387290c9217e4234810687cf0af414e8215041e03dc05590631da6165431485d906ca3d5a107c08517010716003879b0c6a2e1c481862f0c5a16542cc85d90b8a1c9c28c864d07ce083c07e80ff01a20354059843f0c9207145c584690e0d083e1758b0101021a3410782d3042a39ba1f3cb01057a1cea176c439224901ae1f18037062a01ac50b89c705da0f9677c89f685db13dc1cf8d011e66288a035c3e3006e0c541f383e51df20fdc204890d074a13dc86491c11e4e40542b982ed09821b8c0cb853b0f3645cc7e4806b1ed1102615e82bf09ee03ec58d82150b5a1cd42b68b3c87ef13dc1fb8bf917150fde341873507e7471428443e594ee0fcc15f83e523810fce77c8a5687cf292477c83a516022b7c68084f71e662c321f2c4c115050f8e18a83e307721bc458843e3862a0f8c1dc83e5071e271a1f2c3e51406055451143e5862e27a21f1d19f07720e3c19984f70a161cd434183e3188e2bb21f1c4f70a161cd47548a6321a62a0a18bc63b062d0f861d386a887bf03fc14e80f6862f0b5418b4315806e438c18a8a2715a22e3c04d8b65068a0e7c27f8353020a45cc3a98b7b1682168c3718ea51a7a033488c43518686347218ac3df21c613dc18a835107c227a428587330e7e1bb477491a117d628321f0d0e3062a0d441ef84f707c20b241cf835304da142c39987350e7e230c75486ed0776422c73a87530bb2165439d8b4a87c30e7c1a9865723363c1c15e80cd0b460ad411a8af687bf438c18a835109ee285c580826d05920f8439983de87c33a94461884b07762db21efc56d17150d4656089d9152e0a0439f8f070dda168c2a18e79156d0c5601b831507c20f7c1a843e1942e27dc019c39f00650f7e1e78b2f073e0a0479b87350e7e0af475486ed211618bc3a983dd8bb2165439d8b1a879f117c1c8cea502ad0e060e6865906bb03bc8cd431589ee2b044ec8aa1073e0afc18a4351806e0d4456f810516010d4627b8ac113b246b41cf8315862a3c8219acee30e690c8616f8bfc862b130456643018c760dac2e1861d0b2a3bea177c76920710a5e1df816106b61bdc1218335046702241194023a09e3afc87a812d09aa02f40c680230706042c0af4283876a0d441e74037806e13dc4da417d875a085416f8282806f00dc4da403b842a16b201bc9790076269c01b896710262614003839f0fbe142c78387330e6a1cfc2d385a50f363aa43768635211639d41e485c50bb214ec2ca8fbb19aa1df44c8833f0bf100ee01b8967061625e401b89671026261401d817d134d00ee31d803a84f3019c15b403b92b20e944bc803b134e3b7c285817d057a1cd439f89850d063aa43768ee317ee407c7a383ad05ea26420bec959074a070476f8f070a160af414b87330e6a1b6c3418ea90b5a08545fb901f05de264201dc979006e00ec4b34037800e09e401b898509fe070c3ef817d134e3c9c5ff839f0dc61b94752879b1a7a18d431b855f0542169417086b10b9239d4845853b1f76338a0bec97904f20ea416a867b02f90b860e18ea50f360c8436d417d8c7642cc0be42af85ae3a7a142c33d1ff509e601b8985045a1ccc27f850b136900de01b897884b317b42ec861e83cf0b7c1a58588806f00dc0f38991074609644d38ee9133a3a6486989b084b30a144da41e784ee269c1cf82bd03ce071c045899d06a6076c4a241e792b2079c4d3839d057a13fc4bc826d04b2264415386370b4609e4771918506f23d1c46186e284f31a3c3728d3d0792033419f82b7077626720f3c959213a25e201bc279006e1f7c1498991134e001c27f839b07961b8c3cd86370c6a157c86485730bba17843a140378436))) (q (q (ReplayFast.packedGroup 6 0xaf479345178ea60f6c58c8ee91691145627c85090e7e1bb439a8ea90e66224c06980091d91055e2808c0b02ad144e1d884d508da078c0f080bf02710516135802d05021ccc752879b08be34f42ce8c2721f203342f685a3028a138e14087330f3643e42d18c270abe17b4752859d027a34f406687390e0a1cd4754848309c6144a0a2c13d04d600b40e3904f1e8614540a2900d0822025428b80850176361228bcb2901162d9a15dce5b0b820aec0d8451593e2028c31581988a272d4c4fe8b51201a100c5a7851187da462a271c3a321a618b43178a15170a23ec29d85dd0b2e0514210426b805a09ac0c284e189060e461408f0723361ccc39a873f01a63aa437680098f36309c7528e91211639d48d085c50a762fac004426b805a0ec425784c709f20e44135845f1a7a396c2848471019a1ccc164879b036216fc12585bd2285137e208911484d712bc26383fd0722117c69e80cd08e209b4176826b0c060d6c8bf84d1005509ae1c88d3d019e117c1358b85097e2df2135c2811e0e1ccc39a879b1d52309c2af826b16a612fc5a7426b8746434c316862f11f62dac2f085dd0b2e09aa238cb1509be2cb204bcb8521a62d42016c09709c600b427b81c7020e068c2708ac715520e7c260856d0bd6144423844e18346071c140873f0dda144c270829305021ccc3cd8f690e7e1bb439a8ea91e0e120c1edc55f1cea422c2a185970bb60f6a289c471050114461a1808b15651386555854301162ad2238c73f0dda1cd47548e75211634042ca85d919aa2a6a0d1d1cb0ea5041e27b89d705020e7c39a8f231d520af473a908b21a616542ec873b139d025e271802d13a62afc27084c1154e2af48df8abb07da391471e861319e100b6016912b0762120c04b80bf209e077402881071df20682083c3b1026a09b41628286812f00b404b8135012e44ac24181070343068c0d080d11631068627b84c10ada19fc76487350e7e157c75486ed1a02068458b41a381a227b20d0c39f0c5a18bc2a185df0bb6165c4538420826b137c1cd82811dbe1cfc15f86ed0ea627d2016c02d076204d405f904f03ba2d445a989fd008a014c5a78085217d04d6016810703422d4a083c50302520c6c09a810708e106862818b5113fa13041fd8b4f010a0fb471e8d7b012a41c403681f4820f0e148538108812f140c1df8eab03ee05b404b402d85021cd475486c50e661e6c27b912b07620e8c869862d0c5e28545b58b8511f617842ee859706820b6c31a85f507ca19340d0802d017e041c0ee41a1850244ac28187350e6e3aa404190d3142a2dac1a08a1116fe02140d081a3027a04340fb8135070643fa287c4e1154d138e257846909c612bc263850f1b1a2a9a287c4c707fa138400e82bd06de13440cf85510055138e26384e3154e034454d44e39b1a138655f84dfa1a61c9414044dd882212b20aec15d005513460ae8125037112be82784ae899704241cb44af825a039c87a80bd0056059c255c4c70a9912661a08626892327f450a84f714220ac2247c05d090f0424176447185da017218dc1290635028626383fd224e058c88a857f1f2a01e426a802b0142078a234c3fd002f058c1b7801720fd006e1d88fea801f006c007813886af08d41ab8f0487d7120433e81d887bb1104216435d86e21d32160c0bf005508de1a7906883af075c613419f846e0244366408d86de067a02dc06b011a016c0e6c2bd2169056627c8d6f0dde03bc8cc405b811a00dc0ac805b05822c045248a97039a2c42160c08d02b2016c1608037031a0d74543809b0b6639e45b28b7b067e0b6c86d8b9a86bb16cc27b835d1cf235bc1cf919b0a1603bc399873f0dde1bb45368beb07910d7651b84591591063602d818d006d0b0601b83dd057e295c5a08aa1039b0d740e6405b82b202341f5805b057a16cc580839f152e2c4427c823115ee076e2858d8d0e6612cc5f585ea80b70fac0ac803703b6016c568809b16ca0e7c2d98e7916f63a64234405b811a076c1f5815900d60af42a885b309ee0ec41b7805b1cf2067c0158125219e142c1cf87330e6a1cfc75486ed07920b0419f90d316ed0b065568beb1695076e1f58159011a01ac5c78ac109f2142c399826d057a230c1dd8b6d0f3643e4613855f1d4a34f414982c103b61ae45aa8767074640e42c682e087d7023401b83eb02b20234035803708e20afc5a08aa109f2142c39a873f1d521bb484591a10bb20cf48108b1b21a62cf2238c159006e0f765c78471165d0566046803702b20f744098a491622116458440358a7600d222bc7350e7e461429f43eb95be0afc58043dd831a0afc52b8b4108b22ce20c6cb8f14ee11645c341599df20f7202cc3bf04da0ec41fe805907d6025c0c684df1d5501660ac812500b10f7604682bd006e115c15f8b4115be2cf414087351d52422c73a90d307b9115e0358b8f08ae2c02242c3b90c76439221bc3eb09ba04942c143db87b616a2046c437011a00dc04d8b651e4e1b947548469a1a62e6a21bceef01190ff61d89176806b00d47e441bf8c2606fa1fbcee121a5042e05e84d502be0634085408d80d611a43a4808c864b0b1c1fe41c5864a0fda046c46900d62c045c78037170e023456084f90a161ccc39a86831d521a9453b83b1086e0d9c0e244379d4a1e6c613859d059216fc136903d16da) (ReplayFast.packedGroup 6 0x1a6020811300633d0c26382ff006215542d785ff081e15dc1178e451cca393c29b84170af23e9c034422f8c26186405d824b049e01c47ab8bdb012907560ea8f43047218820eac5e90c45044e089804103aa08ba11cc5ff033108be1b38f43239a199c2ff803083ab0104089813586ce47347a183ad0a0200c427085af081e30040b181671b1616f42e08d40822701047a1803b0ac202e61b287650172473411e803081730bac1b282150eca47346fe8ef31ca238f42a28e468077010405c839d05021cd439f86ed07960af401d40b9805a0a04020811301723d0c24181350c5616cc0cc85ff081e08e42bb41358e7e1bb439a8ea90e661e6c7838f69026a28ac52983db072104d6179873e8173000439f86ed0e663a941d68a3508be0e7c32b91a114aa0c6415e833d017229aa089c2810e7e1bb4020802d026234044098a4f1b1a150c26389ba809b107c72d4041809a00b4089802d026a0134020844f03aa131c72d84bf0575075627181a28083013412a8040820f17648454041805a04d402681371bbe13dc2788cad195e14042418041091e142c72d867f0e661cd42f68ea50d063aa40ea907d096213945e98107045d04d60168813009a0a2c09a844f08e20b94263816309c20aec78384bf0cfe17b4256841108aa37343a582a31ce50b9622781370922377c08b811914b90a2e016804d0227044c2638156822704dc0898dde826b204c026813504ab131c27b91cb0516142c399879b230e3da209ac483225604d2078c4f701e20b941ce844b01f6095449e444b9276262426283431ec90b964a78933068a0e6c32040f19282255407d898c809b00b402684c702ae000427884c70a020e2c27b82e50a161ce4382844f097e325464985c10b7a16e470e8e531ca239542c2808f0aae391c225845509de3704232903901e23f043b8842b013e0fb4359444f970a116453a438b898e3632172cb7f14e205545a742bb96fa11645384157871636344c5815713490a2e19e91a083472a9c55f820d13a50136026828b00021834259802d0a02120c27885c10b7a143439987351d4a1a0c75490310576075425884e517a6068a0eac13d03a90aee172853c83ab16740d1c22f0a1e041e08381d503462aa2026c28b0c1a00b4000850109e20aec2e085bd089e07dc0fa84b106f20e1407280df08da0a340268288889f072428084970872113c02e8eab06f20e147a4828c85770724280849f092a0aec0fa448f897e13141c889d6851700b41458469083f04dc6eb80410b823874728808f1c8e104422a8dc1036203bc85e8da6811f105c20f808e88d33634508440792a646044c5438b92aa26ac0aa898c855715ac15584170a550aae72484251af901fe0e5915280d3120c7a284070aca01a403f428b826e15846eb81138226255c4a18115131d076e146828b00a204220dbc32d03b905d61d881e082530d9430f40c182ee05bc015407f805e12846f6404b842a0b4c74e402d825200b42a0817509060b9426381b70c0605a402580c10a5201fc62a8538836f06dc155848f073e13dc0ed43198e6622fc39f42ab873e13dc5ef85eb05561532172c4f70ac22f7c33f8ec90e661cd439f855f1d521bb4793839f071601548458547057a08b42f583190b0a14ec2e2833d0bf240f43be87bd07cd05d62818541025200b41d8839f05ca11a43018bb71d7244dc0ba8fd10afe158426a8079238201540a282bd0b2a1454145805103c911a601681290a8211a41c5c39f09ee15845ef85eb0a9a1cfc376854885cb0e7c27b83b10966131c5ef867f238201542f5873f0bda0af42ca833d0dda15242a68bb702ea1e5419b807707160b940a2828c8a9b266c2ac89888a93150c19f893a8a8313dc094802d0a161cd4754853c85572fac399412982520aac6c6448f933612fc4cb42ab89660aaa224c7351d520c6e807908a825304a417f802d134a258c4d084bf223a224c09e80cd014504a60168129095e1584155cbdf0e6a3aa484591c10a8239d2094c2ff005a26944d089a307da12fc0948e3c82630d3c1554129805a0bfc4d089a5097e19fc78385ed0b4604a424f831b091e04c422441298252140c7a183b10062028c20780df013203942588193017e431a0dbc96512c206dc4af454792ca434c4af4541857a14fe2ca85d90e7514f64d290d3131514e60a281e28a531354833451997fe434a28bc5910a190bfe63182fe85fb000c17e432d817a0cb2247c17302da123a28ac4d508da1a9a270c40f0bfe12b2106c11904190a3e001828e8893140c1d884631a9610e40f2832d817e0172178c4d701510b1613682c5028104d609a81a0858317b433f42bb88ba12c210bc0bf042e0a2a0a0c3b102810ab66c5810e803f05a400f426b8f2e1c6c178420587360812111c39b089105760b3815c82af12fc2ac4145817a0b02051cf43006217fc2d780a2806302241568198805b051401684f9090600c425988930a1219fc76480d70e6a3aa40ab8d9f010f157c8458e750b8a021a0abc4f90966142439f86ed0e6a3aa476487331126034c2418008806300b413581450062413c27084f90502466c399873f019a3a9411186ed1d220cb415d403189f2120c082851302ae12cc88e88930a1219fc7648001027a033439a873f0bda168c75486ed201a104428a8d9f0ea6145c58b8b470062)) (q (ReplayFast.packedGroup 6 0x46dc6d741f180fe47520eac02d03aa07c41dc850d0e6a1a0c1c783b900fe0f843528a470ab228f20f8c3b900fe24dc1c7807f12ee081c4a541d5805a18ec03f81d5079e2a4454a855907da2a2c1b091cd1c89075603f802d0a1a1ccc752863b09ee24dc4ae8f3112de0b5c0e5c3b506aa0f441bd8b0a838b095426284c1166501963cd8ea50a022f4c2ce8c2709ca01920d8c4c5172106260c48772835704240ea41a1839637820cfc12b0565060618282fc82f30eec1ab4173875a433a00dc363003505b6166819e811b0b4c046415789721cba0a1c07f00b504fe136820882370eec29740f5877606aa078c39d0c0d03ae1d28f3281cb052414c40b1873e149a051c07f12e901061ce85ea805b010424180e5014602c4016918d1e0e157c27c850b0e663a9479887351d52120c07588b3166e39d484585850bbe171420d8ce281d74634783855f09f2142c3998ea503da04fc39f86ed0ea63cc439a8ea90386120c1cf8e752116165c2cc85c50bf21df416e83e704021b6a016c02d151102c64e684f71e0e466c28587330e6a1cfc7528ea90dda07b4004c0610011028e0728041090613dc59588a913e22a74783918d0a16157c39987351d4a1a0c7548f3103da2c7c0a1813f016229440518b15074618bc316859701d5028e56b850b0e663a940f6813d233603341a782df1fe642a41ff80a28163407c2e286ef1a4202dc05885970b320712072c0e5008213dc285873301de08b477740ef805a0e7c8ce8ede81db0e7474981890791039607280bb879e02ea075c5990bba1082072c04101ab00b454740bb80fe25c2053c3f107de0712024c4f90a161ccc75289e31e622bc2020d12b00fe029c02091cb009102e603f8ad6814f01fc4f1897115fe0104106813115c9018e27b850b0e6a1a0c0318a40811f0eb417f406f867a01b615e82fe80c70e948978afe809b01740fb4041809a010403f8063057a278c57e8ad70502463478387350bda168c14d870f0e2e170c57d8595010a2bfc6e1915b07da39c42ec8d8f04a21872031c04d00fe1404241888513c62bc457e8ad709ee0a048c68f070e6a1ce42af85f10b461694387870515f602142628601019a035457f83ed0a2210b4201840d08c61bf421783e70a66110a026c07f1dde462415f8ad505ee0a02024c9370a8625ba023ceab070a0bc4298404180821404023804d01760cec74a8062808f01042e0807f0906013402380e50176012404a82511e06092c022838d0626184c2348e471ca2023c0774047809a01042e08501008e018e05c85b91b15011e05d850102e6012404a806f008e09447bb8ff70626118c3098f54809b17040208ef3082201261b2825c8083000403185c10a0201fc07680411f4a455c0088179078202e416184d509d2046c3ba83b3072e029c03680ea8083170403180ed019a140403f80e5008207dc05c82c306f2135412e8d6305460914259851b0a1a1cd4754804d009203c2026c3a30301010607680df00ba05b40f885c100c603940e480cd000201fc02084b30c32143412e87350e7e3c0c75486ed0a4a146c29182e91a0e0e5c1cc80490a7a0da41e4404987f2143439f86ed0906012410582ab0102145c026837f092101360d0918880930a2c17381a1079101062e0806301da0394280804904ba1bec781851b0081012628080631c42170407685bd0b72039403f8483067a183c30a84a709aa01346b1837d1e2601241288f030a360fe402b826301df391c72982331ca101261208049007101360ab82630099012610f85530092097a076c0630b82140403f80ed0b72118c6c58439017204f419d8f97018a164c07a91ad1dde258a076c0630b82140403f8eab1f560de40b985b90b7a118c6a58d8b087206c46ba80c705da12cc28687350d063aa412e8f030a360fe40768b0501de03c6078853c81df473c07786ee81db386c6dc8e1f01da3862176c2ed04b90dfe57f820d15c90da62a4896e83430d140d042e796fe08345a742c38c1e186425641b18c1e18647aa406388aa104477985c104ba114c20885c1067a186477983690722098c70e8dc11caa383472881b101de018c3ac90bd058619ba131ca11073e472c1e4425d84ba098c0238094805309b401440c981920b9c1bf42ed8a023bcc176810e85ff3aa417f43919272260c106897c85cb0854647886f04ba01c426d80bd05c90bfe860847a85e7174c26542ed9de646ea120c5ff0aed08ce2998404805309041198029072d0b9e2ca8f5084670b9c1218232815309bc054424f984e273210cc21904bd01de310824f0c4501b603b806d04c504ee3478ea50d063aa4399813a85cb08547ab8ed285473bcc7bc84ac80ff00b431d82d500fe0f5a145c9ff0ab2286a12ac9f5097e27ca127c54f035101d67be807509b908e68ab8011027105de12081771fa507560158145015104d613782ec817312c430684a880ff0dac0164041899a187a01dc36f08e500c61d2807e805b0104018802d00820d940ea402d805a00ea03fc79f1d961e8a01dc0410076131c09a40698ada3bd45fc403b807601045088f43006202e201dc069007601040188e5b03aa0d9c2b0406980d200b6020802d00fd08be1cf831880ff18ac7a18067059209b428080bb033213c45ed80310bfe103c0008f5508c601fc0614113875a0854169834b1ee5) (ReplayFast.packedGroup 6 0x1cd43cd871717de072c1998b69170a067457e41cb957a2acc1bb8a92812f00b4004805b0afa1ccc3cd8bef028e025c5b486d71565025e2be87351d520f5404b4071839600b4004839f00e229fc27a84bd0afa01548e087350bd6165415e8ea9068a18b453085d90e762912038c1d5073e15f439a8683188e44fc75484bd09ea19fc7908ec90bde17cc15e8209041601c4103420b9d523b2410481891d9201543168585111e10a2104c8cf00aa18b42c2842883ab13dc0348b968397082c2be87351d521ccc3cd81d5005a072c1998a7317de407c5b485d902262bf20e5c20b0afa1cd475486830e661e6c25e802d041218ec0e58a6117de0e8c534862d06aa1764160861c8397311c5f78b4706ee072a104c20914e5082e0ea802d00122e1c004802d14fe13dc1058c4706662d7a105c6830e6a14242628b9283ab03b4016857d04161ccc39a8ea50f361a0c0ea8147157a0e9c0b78bef156507565d481d48417051c51941f1868a0e6c1e241118da204420d8c5e31ba5044e1d681c9077a0d3c16f90cb1e360c3c7fc8ff30302017c08941a38b46084209fc0cd027d067616f834b042a0c344848c3c83171764172416b8d5e0f8a089c315193901c6754839f211618bc14285ea8093296c73c8a4c805b00b400484c91b1900b603881130012012402d82810e661e6c5f7802d15e20d3c0a384bd151e0a04399879b17de2bc438f867f1d9217b464e813d02d6168c28282df15fe139c2019047047e026473641138012012402d802d02262b9200ac359059a08d401f80151302084c844411382ae2bfa038c02d009225c422c8a40805b012427b802d02260d941698765191e42ec03880948227002402d811305021ccc3cd8bef097a062c0ce8b4310260a0439a8ea9074618b42ee80550b32165c46f87390e0a19ac399879b163e0c0c2d383710e9a10045b38085085a11041ef419d8012016c089818b077a0a0439b80830762002402d84bd0a0a07dc853813d02d605140ee810d033a0214173418b80b6051c0d14113828e258c0c5898b0a0a06c431a87a10ca226940898110836317b42fb899502e30d3c16f83bd20ee42a40b8816b031e0264243418b82ae2692089c13d029207dc1de8994805b0024024805b09ee00b425e85090e6a1ccc3cd8bef031606c4089845914cd044e1d681c9077a0d3c16f8ff31ff2017c7948113187a08f42f38088836312f428487330f362fbc0d8822b14ce06c41de822b097a0e8c02a85970a121cd4754862d0bba166441787390e0a19ac33f85f30a0a0dc475582bb0e9a0334042857b07ba03da0d8c45914b9062e3418953132a311c4c58189875a05be1a78320805b016c0a3802d08b2258a063c3b9062d012602486d70012016c0a384f7097a1424399879b17de031c1ea8a8c818f002402d84bd05aa13dc28487351d521ccc3cd867f0c6e17b42d18300809303b427b84bd0a121ccc3cd8bef02de01240c480c701da05bc27b84bd0a121ccc3cd8bef147e18ec1aa818b066628f20c5c4f70cfe17b428487351d520e8c8c9862c831313dc25e850904e21cd2024c5090e6a1a0c4b78049063a252a0b7c2d50752031c1dc8f7081db002402d40c78012016c0a3816f018e03b20b7c00900b60ea427b84bd0a121ccc3cd8bef028e0b5433d816f08b225820bbcbef15e105be0a38bef145d00b653b814714610026004802d00fe2792016c00900fe062c1cf802d036213dc07ac1f10bd500b60c58009005a062407a84f700fe082c30185b30ec20cf4166821081eb180c1dd81c7075e0d3c07a82df1e8608dc0bb8fb5007205bc0999159044a00ac18782730301082e1cd8ae8831300240c4807f14890626004818b005a062477c807f1525062e08d807f00122bf20c4c39d09f2062c28485eb03124472104cc4716a1081e39f86ed1e8e07c61a18af2823718ec08d41d59466311c55441cb841229120c8c4650e0d00260168ef9001101264a58c4712d90026024800900fe272a08dc11b00590026024819100fe120c27c850b1e0e466c4f187330e6a1cfc7528ea90dda00242ce4191809200b41db82cf069218ec8ca807f005a277c4f082810746099c399411b859e3dd2043c2cd0b6245b2031c2cb05050126140804900c601fc016821b0e7e1bb4547820b0c06046a024c4f90a1613e4031807f005a0a4c24187330e6a3a943cd8ea91e62086c0c880491ed2021c78341918c0607c42ce40638502018c03f80c703222a3c076c95d0c76081a031c4f90a1600b403f81cb0e661cfc37687350d0613e47528f3100fe1674031839f01da0f241e5833d057a40f451f406380fe018a0e5c4f9059e0d2431d81d50395082e39f86ed0a862a3208dc75302362a2a014c003005107c609e865e83231cd43418a29227e2a520c5c39d03e2062c1e48681032214d20f8ce93073a062c0cb83c8839718ec27c850b0e663a9479881cb147d075639987351d4a1a0c7988c4703962b8a051c4bf056100b60ea807f15b6075403f89e503e2075401681b101460eac03f86ab014a2a4a104cc4715d107c60ea84f700fe29140348b0683ab00b403f81d512d60a0439984f713ba07c41d5820915120ccc56e8ad3038a1562104cea51e6243a456a41f188b228ea0eac02d03aa07c41e7807f05021cd4341820907561aac8d942098d4a290c26289b8840f)))) (q (q (q (ReplayFast.packedGroup 6 0x1b4284406f8086031c56b839f09f2061456e811d00b612d4740838700aa19fc76483190be616142d4806f068d04767a184c715ae0d9c4b5826b0406422c73a812d0bb216548268c4b0c3e048c2ff84a4818f00e454440b987ce0752035c4f90e661cd475286831d2207bc0358e9280df1d9c369406b823a18fa020c3ad073e13e42848f93008201bc39a400d80c20034761404380d6010c01c802d139a18ec1d3800913ee32e485689ee808700e401689f1038a0e7c4e684f90fe614244498f930e661cd43cd8ea91cea422c29d824f1d9217142af858507ce0bba01cc129008600e405c9101162902e6097897f16562b5c011845914a100e60218039066601ae01689ec8073010c0948b1513e2072405c806b00e22c7c1de82df069e2b5c1d68038808705dc03f80c7008604a485b8b5509ee2d4c25a8507229e1ccc7118b4282ef031c880804302522b92063c1290086031c1b58129008643f4063c02d13f9010e063812f0252031c021850506ce05dc03f83ad048e016c0d289a5132a17dc5f7879f0f423aa4328901f174a176409e8fdf03ea0cac0ca8310834b08cc1124177825225c422c8afc8087010c097c3b907a60d7c1fa812f09da024c0df41718bb2083a021c04309ee290403f824714ee299c5f787a30e36141c25a8a74808713dc1b380230522016c0968c9909a63ae40bb90f502e20cac283804321cd05de399879b02ed05c60968c9909a63ae41d7829100b60d9c01190f518960e4c7bd81f5027a06946a5840302e21ccc2838233896a12ec5bf41718f361c7c5f784e716d5031e09480c7066600b44e084f70012016c4f181710c6a1e8c38d83f282e317b42fb8171140d08a62ca804a818f04a401680c7127e0ee418b8936818f11644f280c714250896764867f0b4a169c2f784f70a121cd434186a5006b13dc28487351d523b240e083a500aa18b41ca8034832f13dc76491730606065c3e8421f8bee2fbc3918ba4841f312c8b3832a831f176427941298252063c1078ad3028604a48c685f7229e2c4a107c20f048e008c0a183671dde0af410f8a4f0bee463210fc3ad05fe1e7c39a8bef06122c82107c96b041e016c1b3822515aa10542f6821e844b17dc10fc67f096a2b72107c29104070f0c77791cf08b22b6a0c7c129031e050c10f820f073e1efc0a184f5030a263c74084b50e6a3b2433f80550bd63aa42d385a50bde17dc84583470a76080a10fc21f044a063a036c73500da3c82112c12906ce008c1d68143044a0af41148e81096a1cd433f82ff0bda17dc20a8950845304a41b38023044a0af41d6814312ae0bfc39a8309135508961cf814309ea3c848648e7f097617642fb8113132d087e0c78143041f0afc797418f81a225b4068812906ce13dc005879b1ed217b420a896f17de0e2c02d4129825200b40c789ed127204c4035820f0e6a1cfc75486ed21163c9c2ec81132311083e74089f4831f034449d818f0e6a1cfc75486ed21163c9c2ec81130465063e098806b1d02250a094c129073e00b44f7820f1279062e1b2818a8253087c0c78129127213dc285839f0e661cfc3cd86ed17de0f2c0a1918882530e7c1a185430a421b8c2ec879b1eca04a47b4418f843e00b4112833d031e08cc86491c10bb212cc1144233857e24da0c7c14317de17dc3cf87a51cfe3aa437682bd057e063a114c9371a021b8c3cd8ccf1ed108961cf83c90a421b8c37585d90f361c6c7b48bdf025317b42598128843f087c01689fa843f087c1a189ed12763404371879b17de277c03f806a843f0e7c1e486e30dd61e6c38d8bef0286277c27b856d15d5084e1d185e31d36119c25b90d884170bec1f684c30d921c4c240414985b6082a088c79f0d1e1b1a072c4fb01ca17dc0a4811084230d6c16c8d86823b040c08e800684170d1476681f084130af481e4207896e2e0a101c6d907c9049e093812f0055080610082030db5075636a834683a30d64108404d8a0601320c8c4ff0386064460541cb83a246820cec5e308f9063e1cf862f0c5a0f242ca85d90e7615220a3c6810d0608b47d9409d813a1a244f5409d944228640a3818f141e27ac164809d1026276a04ec39f101e3a6473a908b0b2e072c1cf8293067e088c19886e304523a9417083271a7a02742fa86470839063e0a38015028e276c77489ea828f28644fc8147033a283c0c781cb940a026c4a3418f831e14b20cec1c9077a27ac0ce8a05075a0b7c1a7803982263fe47f985e700be32cc01c419d9432251c15f90c9031f178c51241819cea14fc845414793b628644fc89eb17fe39d484585950bb2051c66a8a04828f28644ed8bff21a6289207ad0350c69025e2da85750e550036081800c80e312f40fe402d812e01c4004819d028e016c25e857d0e6a1cfc75486ed0cfe17b427b802d073e47048458e750bd60af42ec8595067a060439d80f483030ebc0e383bd05be327408990cb1e360c3c0c7818104e625d46808ada828f06741e1802d0012072c25e81470afa19fc76487350bda17dc2d1839f23823aa45598055057a422c1a785950bb2084439d91ac839713dc564839f06a22dcc1a78b97098214247c985270e660af481e8b38833b00b407684bd0afa19fc76487350e7e17bc2f98ea90dda1d4c467908b1cea14ec13f409780e2025c1d7802d0012016c2be81470e66) (ReplayFast.packedGroup 6 0x35450a421f88ae142a0b9c04302aa2cb209dccb916d1049e25d830908ae04ea010c02106c6049c0b940ef896a03ba107c3bb2211080e001827a83df010c58e402585d60092020c2eb008100b60c2802c83ab0b2414b41bba2461a9201ad101006905ee51b84b5146900d601a8027001a2a3c57284f90a161cd475481ba806b05ec27c850b02f60e7c10181d509f21ccc39a873f1d4a3aa43768e9103de0f241e5813d019a0cf415e803521a62bd20eac4f90f02088a01ad0d3006a0752101c00d073e13e44b683cf0a16466c02180cd0b66446418c8ae283ab422456e417b89ee009c4ae800d15160e6c285873f0dda088c7588a8d15120d6c00e918d1e0e0af40bd41bf81aa259206dc1c31d02119c25a87330e0e149c4498ec90cfe4474218843300c2157c06d41bba1a62bfa0d2c58b0b521acc3b841a39d32434a0cac5e3219106462f190d31e9612020bdc5ed034505de8698a6a82a743e42d1823082531e7c3478735184e04a40f6414ba3363cdc14e8f06800f080400340cb9d4a1e6c194859c81770cfc0bd40ad873602b2013c0bb090a052c05d80cb004e016a065c0cb1df22b7401c914f15fe2bd41cf82bf0159052e4bb80cb9df204cc02d80bb004f449c0b184c7002e004e009812b0196009a099c0d5007104be75c816106b604bc269812b2156077a097ceb902c210da075c3f717dd02ee05d80eb1df200e4097822b160d04be05d897681d7291c05dc0bb1df2055401c40bb81763be401c80eb181e156425f8a7081d73be401c80a5814a156206ac49d1d0102ee2828eb91df200e41cd83c30176473c2b183ca817713dc05d84bf12a902ee1cd83c31e4217ac8e7833f12a102e65f78e97044502b619f8eae814b12d402d406f8e661e6c5f789e0803f054410f400d85d6003400f8039015a0354547401f85d6003405d806f096a02b42418041003e04144bb406f815a0bac0068041017613d405285090e6601bc4b840ada20200ca043c15302dd019665c8b6a806b0f3c4bb400d80ca3be401a8033001a01ac54a8a8d010e016c7408e230e65021e1c5803280cb3be401a803322022a3a01ac00d05d600cc0c2806500b601ac01a84f9197221fc57a826b073e422c73a84b50cfe3b242f5853b0bb617cc2c280b8806b00d4032c00d1e8600cc263812d06ce01ac8808065010e03348cd408780660034096904d06ce0ebc043806d04ea06ec0bb813d07063a44625868f0bb2173a036c2cd209a021c13a806702ee0ad41c1824b0619019657f897115e201b42808885098e13e4284911d112619fc76487330e7204f4030814b019e17d42f8819100ca1c140dd858b08062bf40408afb014e10aa035c12d075e071c16f83bb02660d3201ac05b069232e40f38af0803f2bfc25a8b00801b3be401a895d006a252c1758033030a0a4c01a806b001a13e44bb8031025e03ac25a8c271d22468401b831f003e25ba035c34912e100361d284f903861424449911d0e6a1a0c1ca806b001900d6019803509f2065428483670e663a941a480ad14820e7c7c98893070e3a4415e80cd027a42245f58a3e815b13e428487351d521a0c39981c307020e943778aff0d363b0c316862f015a177c23787070b0e166c360875a831f14ec0c74195806a065452384bf148506561c0834915fe01b625f8afa803f180c00f40359df201b477c8a2906920e9477c8a8f17be19fc764845900aa1cd42c2855f1d5200d42e2908a800f16740038d3c82f705442674177859a09e2077ce8108ce402a019c17b05d6009466c80ef05d600940bd8277028600b413680331d021ccc39a8ea51d5205dc0c9c2291ce905ee1758025001203bc016817b0326079c004819482f70bac0128349001203bc27b802d0a121ccc3cd89cb223a309c09e85ed046e05ec11789e0832b27a425a80328327275c25a89d8831f070c28487331d4a1cd4764867f1a7a16741ca85850abe17bc24584091f82027c21a416b9d520e94690901f072a1b6c29d858502d505ee0bd8a1682673ed409940ef85d63be401240b183260772012d0e3004900ce07789d6804b009401680bb0086063c01980b1096a250a0c7c025005a02ec01c89d7073e13d474084b50e6a3c8475482bd1cea422c29f89ca804b010c016803913a602ec2418025014a24fa0bdccb9140d05de4e98ce7140d03be65c8a0a8177438c02d8043007202ec07783cf02860e7c2938977097e25ca06ad1ad1ddd02ee05d80d482770e9427c8893223a142477a800c825f0e9409d406f845a4702036ca95097e2a42021c03900822a6c0368043162a01bc1bb8cb9162504a62448508808701bc01c8041153613e44508043030a09ac8458e750a762c5c2cb850b0e661cfc75286ed19ce46841a3918d0daa17cc2f783e680df050c036cad30083010c8808039008601bc094806d008204bc52a8381130504be1d6812d025e0d342ec826b211504be0a18cb9164501061b3814300823a0416f844880db00e4021806f02522a7c27b839f06ce050c25a8eef00da015415e8a2b0b2a1d1400d4129953a13dc59681c311520eb41b3897f028601fc25a8e8108ce05ec33f8ec9223a224c39a8fc105be17bc2f9858b029e0534067871702de29446258b2b023b1764063c0a708f101060a184b51d02010488e873502a23aa4527908b025a063a036c39f075a)) (q (ReplayFast.packedGroup 6 0x50a01cc0dd03a9009e16383a9066a2f32012c01d003e002402d84f50a121ccc39a879b1d522fbc01c8035004a3b242d18e7908ae05da012c01f003a002402d84f50a121cd43418039006a1ccc3cd8bef1d52009c01283a9058e3b8c0bb40398012016c016801d01aa27144a1822b143d009e004805b003a03bc06c4025803e0aa401a401d805a0094019801d003e002402d8f07231a277c2d185f71cf227ea00ec02707360074012801f0526002402d80b90ff60a04783918d0e6a17cc2f78ea90c5a0104317402789ee009400f850b0e6a3aa4869821b14290076013801f003a463478382bd0bda168c0e84027804a03b400f8063004a009a018cef9139d00960128039003e00d402c80470062018427a801f04da463428585f70e6a2a94754819280c3007c0308034806300e4023801f006a016405c803101aa2ad2030c8731e0d00e600f803500b2011c01c83e9008745042284025804a070c02384f5003e0a4c65c80431e0e46348cd850b00c2157c2f780cf0e663a942ce814d09161c1c2c585a90ed20b74338839f0db5018602384f5003e0a4c030850a808700e401a801f0592011c04f87171972070c27a826d05260fa446f8b690502466c8c68f070e66018406980cf0be617bc75280cb11862d0c2ce838306ce05342458c4b0e0e01942ec858b018d00e601a8031803e00a61d881c70aa216cc164826d0776109c11e824300520224144402780660892012c0250032250c2b08558804b007c01a8059020e011c65c801f038e00d402c83e9004a009c27a8031011626644cd839f01b500c604f8ea909ea263c1cf862f0c5a12d406d818e804f262c4b1808b19722652012c01f006a01640378047037e011c05c8035003e0354774899a803f00c400f8039004e061427b8025188e1a0c39a81c50a110096013801f004a00c401c820d14a9009e0218031003e050c0134043804a010c012801f006200e4120822b046e2cda012c02d003e08fc01889f5003e00e405180250149028e018801f047e24e401c89f10146050c8c48194814704cc00f4027804e2772021c031003e00e44a68237130500c6016804301a2007c01c80310146050c0aa89e6814708ac11b8a1e8063010c00f803109ee00e44e280a313850346018801f0072046c021c035003e0b4402180d10062047400f80391382055450a411d808613dc00f8039040a00c4021801f007200d40a180ef81aa2e141158a74808700c400f8039008603ba08dc93302aa250a077c4f71266087c49f406f806a067c0a14043806a050c00f803901aa0e8c27b804312ae02e4005825b03820a9c4cd851f0c6a0ef40b08210808700d40a18953046e2692018c01f0062009402d823f05020c2c1ea806e8063007c11f803109ee00e4004805b01aa081450a4031803e08fc08e4025981e046a00fc01f004a010c01889cd041a2a7a018c025003e010c01a814301aa2a7a012d0e30062009400f80ef021624d44af80fb12c503be018802501de007c51889b7145a0a5451a410b805a275411589ce806303bc00f80350286042c018411582f607f4517410b89ea0a0439987350e7e1e6c3768bef1a02042c1bb8ab3037628ba085c129146206245584031828613d44a489651d020354018873512be2fbc1d6816f12c103be00f811501de049c0854129954e035455f410b805a042a093c143005a0a048c6873f0bee1bb44e88d0106ee274a077c115003e00d40a1803509ee049c740873f0dda340485b8e810e6a3aa4399879b01aa12d423380350762114455e8aa706b604b486585d90c5a18a407783730c09049e140918d0e7e17dc3768ab51a020ddc55f4115803e0454012893512be08344b24115803e041e4b2803502860ec474084b501aa1cd433f895f1d5217dc0968367216e2584865810712c5027e27c812880c30e8c27c81c30e661cd43cd80cb04023aa431b863500aa18b42f985ef008316142f08444803f018400f809f008601040938a55070205cc0a58035026e27d408a863b1bbd052e0a183a905aa32e433d8b22824f010c0938143006a08340aa89ba824f010c11b8240813f0f3c00fc061003e010c4c181551299007e030801f023a255c3eb8185006a050c65c899b06ee269409389aa803f018400f80350239007e0e181431d02007c25a87330e6a1cfc449911d0cfe3b2411686ed029a17cc2f782a101aa3c9c0b5895106ee254a030c061005a002402d83cf008608a401a90b70086027c59b88b5165a09ac73a908b1e0e46342cc85970bba157c222409f81aa010a030c00900b6027c08e8035216e018208ec00900b600b4012894301aa24ea04fc04301aa260a030c061134a0e7c0a54061806a0ec4004805b197213e40e18e8108ce12d439987351f82224c88e867f1d9208b438b8ea9013e162c030814d0be617bc122812d0dfe268c4ca87c9023a0d32122c6ff0a79069627c81c3096a119c33f88931d923f042f980cf0349090602180d514a908fe00b8034833f03544d2410b806a272a004c00900fe00d206cc4071349011e0a18034803300cc49d4017808e04940cf801700320512023c3fd01b20e0c1d881dd0216078200bc505025604940cf8099008d004e893801702c6004a11ec2c91dcd08de25a819d88ce0672119c5e320d908be065903d067a3d92112c22513f908a606a89f4844b) (ReplayFast.packedGroup 6 0x1402d815d09a206f4061802b00e616cc1564017800a016c00683fd0aa231540ae84df0055003600b800500b6003430183c1030e17ec2ff83fd0762131c0e381990032455c2e9803521a20fec01f4035a2ae3cd4020401986de0ff4002805b026a05740068603098e06e40de809100310036002805b098e0ec40e380a1001a455c03a803503c6077479a84d90a5205a40d383c100750036002805b07fa131c1d8813502ba4454890852903c2104400640419efa0a3c179403f8c1e182c13482030aa500ee1cb90930c3d00e60048993130e26a44b48519136500d60b38079222900c600480d7117a111c59d40198762071c0958125001a13ac179400d825604940d54005800a3be400c800d21ea3a3444d803106ce0014035812d075e451c7cd806c80630d9c171902a80330034005d0f5209e02f4005400d801200340028ef9155e0064016ccb916990066004812f155e3ba4577400d800a198400c800d000a00b40188ef90067002454c403180120e8c27e80bb15f100b600483a300b200c455c8d5f005900c600482c502da13f41d180bb16ea23b42a8802b02022de427e81c308ce178c869878d0f263a943cd80cb0e0e1c640f6863508f210cc218814f0be617bc053402380122c3c2f190d30f1a0824864400d80120034581401980320012006c00900462dbc00683a30059008e0148004803f39e411a803b00cd00661ad82cd198208d401f832e800b0024002801903de261c00ec00901350066880801d0032007c1b38023004e05c41cf801b005b410c316402780122c0a012c00912f5007e0048019000a005c5774019801200740028019013600244b48cb9133d00761ea914f0012001400c83af025a0d342ec809b001225a44d4839f0b1d00660048993155e04145ab40058012001459f801d01d62c9a002c019003a007c00282bf015a006e0048af8800b002400f83a3000a453c4cf82db067e17dc1ba878d0035007e0048005090a005c581401da29e001200dd0d31365006600b800580120074002896900122b3c55182bf21e2159c55c833d1532002456783b1011a0b4c00c801b028a04240ee828d021a16541098ac4803b002400e84fd0386007c45e8b3f08ce178c869878d0f263a943cd870701961c6467a81ed21f2309c23c80d3019e05342c585f30bde029c59d401f800a041400ec0091366434c3c6879b17de267c4bd835b09fa070c23390d30f1a1c1c217879b184e3a941d883fd05a6006c00c81ab028a03340ee81e9021a12246bb4019876204940ad801903b900168718009158626a40028b02801b178c5c6400580122cc406b84fd03860ec45c68b89000a0af41b7800d0d1e34b40f58b6f027a006c00e81dd021a04940ed859504262e0a00ec019024a051200dc091003900661d881e1036a135404885830289003600485e308ce1c5c75486dd049210ec1038478800b00241d88b8d0bc6119c5c483fd01ae13f40e1890700322dbc00681dd021a006c34781eb029a053c00f80b3015e102c37c80250e121c1c11987190f1a12dc23f8005049100962f1843d087e07e4124401f80122e245c68b8307f60fb41698db08037178c38b8ea90dba11fc21d82488033070c1d1815105b617dc69690ef0d1e1a4c34886b10d6e1b3c14f82a4801b00340ad816502890036004835b01562e245c6800d0cd2006c0928145003e00640de401f835e0b4c00ec23b0d99006e0da8019810203e2006c5e30e2e3aa436e8249087611fc80d847880170d9c10a801b05a642bc24d4009803e3be40048033008e003400f83ad0592002c00c801d1dc61e7c39a8bef1d022ad200ec01900120034019801f003a0b24005807f022a011a00cc009001a00cc00f8325003a0b240058047075a32e404f8ea91dc60604533400b801200347d7801e801300e427b801900d2002c0048aea8033002c012800913bd002e00c80250012050c01a8027001612d45004019804a002400c802d13bd006601c83a5038200940048143003201040188121097a15f40cb867f00aa1ccc39a85850be617bc1008ea90852407a018c381001200c400f4041828600e4012800913fa04845a94019828600e41d280250012007c00c898b00e2065c43989888073002400e8a3d006b00740048025137a007c1498143097a01c476485a30091009600f803507d2009400f80350072204c02384f5006a002400f804107023cf45f7830310e62a92020c459008e002400f8293154e06945a94039808e002401c87331d02263a01cc009004a262c1d2804709ea007c01a82c904da1e6c5f78635060626242f685a307760d6c117820f056e45fc01c895e804b00740048047006a007c1498f07231a168c2fb80488017050c25e80268013002c01284b3005a002402d8041008608ac4f2802d003e0b240308a1307520ddc77190b11411018600f83811026042a021c00b0ac20092020c00900b600b400e828113721ccc3cd8bef1b1a26fc1bb89c0801700d400f83e90086002c1158025008e12d400f803500820e044098ac6808300d400f804300160b24409822b008e010455e835b013e05648d2400b806a007c1f48025096636340128047006a007c27a800b0196204c4b14043804a00d400f83e90966011c25d801d1b1a29c2020c041045604ec0214041932a32e44b140079d4a001a013c01f004e))) (q (q (ReplayFast.packedGroup 6 0x41a000c0bd008e1b5c01480d70a060274000801900da0144015846103ea02f406b8029008e1b5c04e806d00a20ec400781b68057011c1d884d5001e140c0db85ab021e12c43088603035211cc7fb8252803300042d780bd013a003c02386d70052035c28181c900da014400c83fb0056010422684ef08d6048c04484228083011c00783b103ca0cb4281804109ca116c087860909610106023800f076207940e480d70a0601142e683850b3e153c2dd82888057011c00783b103ca0e24275804480030104000802a808b003c023850300320cb40d080e28083035c01480470dae02f404e806d010a135c281804900820284053813f073e0fb42618f27008a1ba407e8705019a43742154041808e00a436b80490082018c0ca80ee808302f404e804701ae00a436b806d00a201241a2839b010a135c281804f01b20afc02090c91e4e165432980450bb21b8c37480cd02fe1c145db84630156110406e840301520b6c2158375096617b4294861b00ba170410b404f82320fb426185e307d5012606b80470dae02f404e806d013e036c05d811907da130c0c8402b801e011c0158049009e077a028c0af004e00d41a28053023201d2027c1c90a0613bc21c8051009e02f46f88047001e074c04e86d701ae3aac22e82ab00d901460078047018a01740f2837b06f243fc0714049801e05d4023402b801e011c272846d00560ec400c81e501320ae40a2402b805202f404e80d7008e1b5c0368085006a009c01580fd019a362c2518048805700ac0224049817a027401480470dae035c0368027005600d4042800f08aa07cc1bc81e5015603fc022c66b0dd20f2a00cc3b117a9003e028833d008a0ef41df80bd01ae043402386d70052027400c800f006a014a007c045077a011c06b80bd00a20efc0248ef3081e003c7ea838507060b4c060814108d617ec09c813b0afd014e013802b078a1b9c04181d900e9014602283bf077a012477980bd01ae003c7ea826104ba014416982270a3a014c2e0807680a701141df83bd00923bcc05e802901ae003c12e804705a6043436b84b3013a009c00c802b060e0d0c00d4049817a035c02283bd077e011c36b800f1faa043404e8f1d0091011602280470dae035c05e804d80da01e2022c06f009a014c02280570a061154755406f8a063aac0268053008a043402386d701ae02f428180e9013a44ac0fb849f00930aac00cc0490166040400c810b0736178c0a4406d809202cc14a8100809b02f406b8c7f0099011e895806d00d2011c03680ee808f04c405e809d00de00a41a0806d008e0ee408080b5188e1a1c335808501ee342c0cd406f81ba01b605e809d005201b408e81150306042a036c0bd026202742f182db06821ad4036809500dd04ee30b85d68263035c05380d700d600a405e80a30276060c05040478052035c05e8ef9225604c403580a30236027c09f8343008e0282098c0bd2256050c03f81310185050e06b814301f602fa0a1c071052a01a209fc1ef057e027a031c0bb057e018a08bc117014104c604d833f05b6436c0754029a25604cc05e80650052035e199801d01ad037e08b80f881af04a41cf80bd00ca04c409985430dca3aa43178595068614842ec8cd5004903060cc82d3043102fe04f814300e102f61b784c702c6140c89381bd0372037c022864302bd02561d185e30232082a043c34f05be1b8c04386e4801b0254032800d004902560998029814a126407c401186ee02ec89580cb002201c405a86ef0d023a943ce8d3d027e0162008c3772256007404f80cb01760ec401480590f3a035c3478ea9012a02fc00881dd01b636540298249088236f204ad12b0196016406b801d0a260ec428086030186052c05e80c10962104405980951efa0db20a5c09f0176077406d8239049236542208f1d1b79050e0aa80da803f007c2fe8178827b031c00e8155019d00fe01f804880130024319409d8012027209dc00903fd04de00489da826b00243f141338012267a097c009130d04ae00489f8825300244d44127801226ba092c009124d04860048b26823b0024537411b80122d3208ac00916e9042e0048b70820f00245b7410180122e5207cc009136503be0048b9881db002456740eb8012289206ec00916f1036e0048b8c81b3002459f40d580122a1a069c009147103460048aca819f002455740cb80122b0a063c00912d1030e0048a18817700245c440b380122e0a057c00915dd029e0048b60814b00244c940a380122812050c00916c5027e0048b5681370024507407f8012272203cc009143901d60048b0e80e700245254071801229e2037c00914f901b60048a8080d70024532406980122a12033c00912b50196004894680c7002459d40618012296202cc0091661015600489ac809300245ae4047873a400c89f4043801226a44cf833f1325010615f83c68017002c006403f801229f40aa8b94805b00245b2802d155d008e0048013001a25ea009c013001a009a009c00500b6131c009800d0066008c3728ea9001200fa011c009073e0f247588aef15c20cf4111802315f100fe57790d3161d00ee0048aef0ace2c3a01ac02500123ad2015c0091f0900660048b83135a0afc59a400da16e003200bc3b102120514143400d801a001402d80170592061c1fe84c70aa200643078ee48033) (ReplayFast.packedGroup 6 0xaa003c0070006002c0048005001a027c08d803f1e4d003600480030026004400380090006004c00e800b000a055406e80ad0089001e00480030026005c0068007013d005e00f80da801b00240018013003a011c00591810d061b941e580090042000a002c0090006001402d800d002e007400d812501b6028407d80eb00160064077401b803a008c04f801b020a028c0f7800b098e02bc8648695059211d470e402382aa0072006c00f0006004c0124005801a00140118003004b009406780310145009601280ed052a04da012c00300620272011c09f01b6032c0618ba90d1e1c5c0d8400d801e00340118007800e02ba011c00d003a055400fc00700e9003600e8483001a00b405c8024801b00240208106800f003400e8003229e027407d8006801b007c01181fb0019008e021801c803f007400f80d104ae000a00fc105000500768718003003a009c01180d300d6011c03880731026018400f8eb0804f438c001801d008e01ac038803701aa000401780d2804713fc8718003003a011c03980710b963ba4030401f8dca3aa486980688037001c035400b839a002400d813f003e002c0098071023e036a00fc00b0012004c00d813f057e018408f80d88017002c00d8009003e0afc006401f8012004c065807100b245245fb401b8036008c00580090026011c15e801f015e01cc01982a702a5008e00d801f004d006e00d800b004600240098047002e00d4035811b03ae0dbc74c8038806b0024017802503ae14b42f68644805f01a40d1811c80470024010c013017d006e0e6801b005e0af41b786cd098e0934046878907fe008c6bd8d81004235f200dc00b0012004c01782bd006a02bc1b786cd098e1e2411a805b0046006c01e8d78805f131c005805b000a00bc00481b3035a12cc01d804b079a012201dc009027e00ec038819d01b500ee15f803a8097002c02d800500120af407090890093012401e802c8093009408e403d867e0102017c093036600bc19c8e2d1c6200841fd8e2a805f016c0d681b31bc6024415e802f091a00f43c484131eb60cdc7038e3306460a6c04b8120807b00240d981ad035e002c0c28dd51bce38b4263805b007a38ec0248e4e807b3e8c7878e4b1bf60bd401e80cf02a24282024c009036606bc3098dd51c5a392c17a84770141002e15e90b500923be401a82bf00160042024cef9006a007409f800b007701840aa80d8806f01ac05c811c804b046c0aa80dc804702041328f0f004a38fc0118e48804b01f471d84250075008e20c803a8043105c01d4019820a111a00bc0d3027a03b2006c02103dd002600e8002800f001c00e80af0012467c0674009800e00740e78185001207bc00c80ae801313fc00e81cf1a721a3c341800917ed001e00e8007019e0074018809e800f00740578007102604fa003c01d013e3c9c372868317f20282001c025001a001c01181c7011604bc1a7803702520b7c00183bd018e2ffc18d4003801a008c16f834f1fe6001c82781c7075e3fe402f8f2920ee01ec169801700060e5c137827d0161005e1d790a5002d00de00682af0047438c012800d000e008c2578036804704a4099800d00ca012415e8543001a001c094839f0dca3aa40c5862c801b029400680070252008c032829501f1003600383d5001900de0038005006d00ee01d90e30165010e1a5817c807f0144371403b8786015400e803b0026013201dc055003a00fa004c00900fe028c08f80ea8013002408b806a806300c400e803b0b660e7c1a9811b059a08c201dc03100760b24021403b868a012c00e803a80970af40188043873613fc14a83510ea61b8c3cd815301b900c60218031057e0082018c04303e21b8c75280311a79010e00e810503dd008601080d88073096480f4021804204ac1e182eb02aa008c0304021852a0362006c00d000d006684e806a800f001c012801905a2019c0038025009e0064094839d026600e419e8043011a0b4c10a90af0042042402585950c5e01443c6403980ce013c0998039014a0b6c86d80f88073019c0038025009e0064099812900721e7c754908b05f23482028c79b007100660128007233e019c032804f074a04cc003813502520d0c00c80fb01e217548b980f501e617142c285f50851013e003914f009e04a4012800700ce019407d80a50226176406f8fc6809f0ddc012403997de0112003c00700720b540124039800e42d402740078252031c27f8127009e019c01c812f004a0b24064800706ce022c1d6808f0266014c3cf868f17cd001e0948025025e0e7427f81c100a208847a384cf0a9602dc3718103000d00e603380c7004a0a4c094839d17fe051c690863f0b2a02ac831803880a70b240e540519dd2010a027c0c700ce01941d290e3025203ec1a980a502660d3c0438f27057a079c0978035011e0442024c01d025204cc0328343073e01240638ea70789012600e8133025201941a1839f1d5e00aa023c047013e0e74035404787360e840384045817a016a020c0cb013e01c47db80da803313ec00c402b8002016a00cc001006d003e00781290023007405f400f801e04a40098019000a0634073812d0956059c0a28026801f04a4061802b003a003c00880268057030c06d818d02ae007404f40298a660d742004019a1ea004a000cef90001003e04f80db0932)) (q (ReplayFast.packedGroup 2 0x1c1ac8015027e43242ec800100b639fc2f684c90c3d002e007800b000e0014001800d01d600ac1a28125073613ec1ec801506b203d42af80d90bde0afc2d2807505a639dc014821c801b001c14a809c80170014003800b001a037414a809a801b088c371879b17de00aa005c007000a036c08380c301ca) (ReplayFast.packedGroup 1 0x21c6001400480070016028405180010236124c01540018012002c04f80050006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28252 : (runProg 6 (evenMask 217) (s28252,get4 s28252 0) p28252).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H3_R1_H3_R1_H1_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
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
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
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
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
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
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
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
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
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
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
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
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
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
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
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
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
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
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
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
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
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
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3464 := (m.bitC 14 3 (by decide))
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
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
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
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3894 := (m.poolC true [7] [16, 32] 0 1 (by decide))
  have Z3950 := (m.poolC true [42] [16, 32] 0 1 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3993 := (m.poolC true [7, 22] [16] 0 0 (by decide))
  have Z3997 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4021 := (m.poolC true [7, 41] [16] 0 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4073 := (m.poolC true [11, 26] [16] 0 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4145 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4233 := (m.poolC true [14, 47] [16] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4321 := (m.poolC true [21, 26] [16] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4325 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4369 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4373 := (m.poolC true [22, 26] [16] 0 0 (by decide))
  have Z4377 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4385 := (m.poolC true [22, 37] [16] 0 0 (by decide))
  have Z4393 := (m.poolC true [22, 41] [16] 0 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4433 := (m.poolC true [25, 37] [16] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4469 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4653 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6233 := (m.poolC false [10, 15] [12] 0 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6301 := (m.poolC false [15, 23] [12] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [12] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6345 := (m.poolC false [15, 63] [12] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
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
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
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
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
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
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  intro h16 h22 h31 h46 h56 h62 h63 h64 h80 h84 h103 h104 h106 h120 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u40 := (R u104 Z2030 104)
  have u102 := (R u120 (R u104 (R u103 Z2059 103) 104) 120)
  have u100 := (R u120 (R u104 (R u103 Z2062 103) 104) 120)
  have u112 := (R u120 (R u104 (R u103 Z2064 103) 104) 120)
  have u72 := (R u120 (R u104 (R u103 Z2066 103) 104) 120)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u116 := (R u124 (R u120 (R u84 Z2672 84) 120) 124)
  have u60 := (R u124 Z3052 124)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u127 := (R u63 Z3211 63)
  have good : Claims4 f s28252 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4078,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u49 (R u1 Z849 1) 49),(R Z4984 u106 106),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R (R Z1763 u102 102) u106 106),Z6108,(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨(R u124 Z3034 124),(R (R Z7409 u16 16) u80 80),(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨Z141,(R Z4322 u22 22),Z141,Z141⟩,⟨Z1133,(R (R Z5160 u102 102) u112 112),Z1133,Z1133⟩,⟨(R Z2162 u46 46),(R (R Z6302 u16 16) u80 80),(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨Z3451,(R Z7654 u116 116),Z3451,Z3451⟩⟩,⟨⟨Z406,(R Z4528 u106 106),Z406,Z406⟩,⟨Z1347,(R Z5458 u22 22),Z1347,Z1347⟩,⟨(R u109 (R u103 Z2419 103) 109),Z6478,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,Z3649⟩,⟨⟨Z563,(R (R Z4816 u72 72) u100 100),Z563,Z563⟩,⟨(R u93 Z1488 93),(R Z5711 u100 100),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R (R (R Z2653 u20 20) u56 56) u60 60),(R (R (R Z6787 u16 16) u80 80) u116 116),(R (R (R Z2653 u20 20) u56 56) u60 60),(R (R (R Z2653 u20 20) u56 56) u60 60)⟩,Z3854⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4135,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z926,(R (R Z5024 u102 102) u112 112),Z926,Z926⟩,⟨Z1832,(R Z6146 u116 116),Z1832,Z1832⟩,⟨(R u124 (R Z3103 u116 116) 124),(R (R Z7429 u16 16) u80 80),(R u124 (R Z3103 u116 116) 124),(R u124 (R Z3103 u116 116) 124)⟩⟩,⟨⟨(R u65 Z221 65),Z4369,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1164,Z5229,Z1164,Z1164⟩,⟨Z2225,(R (R Z6336 u16 16) u80 80),Z2225,Z2225⟩,Z3495⟩,⟨⟨Z480,(R Z4650 u106 106),Z480,Z480⟩,⟨Z1376,(R Z5522 u100 100),Z1376,Z1376⟩,⟨(R u113 Z2510 113),Z6542,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3718⟩,⟨⟨(R Z590 u16 16),(R (R Z4849 u72 72) u100 100),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u29 Z1506 29),Z5962,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R (R Z2785 u102 102) u126 126),(R (R Z6935 u16 16) u80 80),(R (R Z2785 u102 102) u126 126),(R (R Z2785 u102 102) u126 126)⟩,Z3883⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4167,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z979,(R Z5091 u22 22),Z979,Z979⟩,⟨Z1943,Z6200,Z1943,Z1943⟩,⟨Z3319,(R (R Z7450 u16 16) u80 80),Z3319,Z3319⟩⟩,⟨⟨(R Z294 u72 72),(R Z4403 u112 112),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R (R (R Z1223 u20 20) u22 22) u56 56),Z5262,(R (R (R Z1223 u20 20) u22 22) u56 56),(R (R (R Z1223 u20 20) u22 22) u56 56)⟩,⟨Z2255,(R Z6378 u116 116),Z2255,Z2255⟩,Z3555⟩,⟨⟨Z515,(R (R Z4741 u72 72) u100 100),Z515,Z515⟩,⟨Z1416,(R Z5572 u112 112),Z1416,Z1416⟩,⟨(R u49 Z2530 49),Z6586,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3765⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4910,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R Z1604 u127 127),Z6014,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u120 (R u104 Z2886 104) 120),(R (R Z7075 u16 16) u80 80),(R u120 (R u104 Z2886 104) 120),(R u120 (R u104 Z2886 104) 120)⟩,(R Z3998 u72 72)⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z4219 u102 102),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R (R u84 Z1039 84) u116 116),(R Z5118 u102 102),(R (R u84 Z1039 84) u116 116),(R (R u84 Z1039 84) u116 116)⟩,⟨(R u103 Z2022 103),Z6256,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z3375,(R (R (R Z7476 u16 16) u80 80) u116 116),Z3375,Z3375⟩⟩,⟨⟨(R u103 Z342 103),Z4472,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨(R u93 Z1286 93),(R (R Z5426 u22 22) u112 112),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u109 Z2320 109),(R Z6428 u116 116),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3613⟩,⟨⟨Z544,(R Z4772 u72 72),Z544,Z544⟩,⟨(R u124 Z1452 124),(R (R Z5620 u102 102) u112 112),(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u49 Z2587 49),(R Z6664 u116 116),(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3814⟩,⟨⟨(R Z720 u80 80),(R Z4954 u22 22),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6064,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u62 Z2964 62),(R (R Z7295 u16 16) u80 80),(R u62 Z2964 62),(R u62 Z2964 62)⟩,(R Z4028 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4087 u102 102),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u113 (R u65 Z875 65) 113),(R Z4993 u102 102),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1788 u39 39),Z6116,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u124 Z3081 124),(R (R Z7413 u16 16) u80 80),(R u124 Z3081 124),(R u124 Z3081 124)⟩⟩,⟨⟨(R Z164 u20 20),(R Z4327 u22 22),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1143,(R Z5208 u22 22),Z1143,Z1143⟩,⟨Z2199,(R (R Z6310 u16 16) u80 80),Z2199,Z2199⟩,⟨Z3456,Z7734,Z3456,Z3456⟩⟩,⟨⟨(R u65 Z434 65),(R Z4534 u112 112),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1352,(R (R Z5475 u22 22) u102 102),Z1352,Z1352⟩,⟨(R (R (R Z2458 u16 16) u46 46) u64 64),Z6496,(R (R (R Z2458 u16 16) u46 46) u64 64),(R (R (R Z2458 u16 16) u46 46) u64 64)⟩,Z3663⟩,⟨⟨Z568,(R Z4826 u72 72),Z568,Z568⟩,⟨(R u93 Z1492 93),(R (R Z5720 u102 102) u112 112),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u49 Z2688 49),Z6829,(R u49 Z2688 49),(R u49 Z2688 49)⟩,Z3866⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4142,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z936,(R Z5058 u22 22),Z936,Z936⟩,⟨(R Z1839 u40 40),Z6156,(R Z1839 u40 40),(R Z1839 u40 40)⟩,⟨(R (R u62 (R (R Z3179 u46 46) u61 61) 62) u64 64),(R (R (R Z7433 u16 16) u64 64) u80 80),(R (R u62 (R (R Z3179 u46 46) u61 61) 62) u64 64),(R (R u62 (R (R Z3179 u46 46) u61 61) 62) u64 64)⟩⟩,⟨⟨Z244,Z4377,Z244,Z244⟩,⟨Z1180,(R Z5238 u102 102),Z1180,Z1180⟩,⟨Z2237,(R (R Z6344 u16 16) u80 80),Z2237,Z2237⟩,Z3503⟩,⟨⟨Z491,(R (R Z4654 u106 106) u112 112),Z491,Z491⟩,⟨(R Z1383 u31 31),(R Z5532 u100 100),(R Z1383 u31 31),(R Z1383 u31 31)⟩,⟨(R u113 Z2514 113),Z6550,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3735⟩,⟨⟨Z595,(R (R Z4854 u72 72) u112 112),Z595,Z595⟩,⟨(R u93 Z1528 93),Z5974,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R (R Z2810 u39 39) u56 56),(R (R (R Z6940 u16 16) u80 80) u116 116),(R (R Z2810 u39 39) u56 56),(R (R Z2810 u39 39) u56 56)⟩,Z3950⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4171 u112 112),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u84 Z1017 84),(R Z5096 u22 22),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R (R Z1950 u40 40) u46 46),Z6216,(R (R Z1950 u40 40) u46 46),(R (R Z1950 u40 40) u46 46)⟩,⟨Z3325,(R (R (R Z7455 u16 16) u80 80) u116 116),Z3325,Z3325⟩⟩,⟨⟨(R Z298 u102 102),Z4428,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R u120 Z1231 120),(R Z5279 u102 102),(R u120 Z1231 120),(R u120 Z1231 120)⟩,⟨(R (R (R Z2290 u100 100) u106 106) u112 112),Z6388,(R (R (R Z2290 u100 100) u106 106) u112 112),(R (R (R Z2290 u100 100) u106 106) u112 112)⟩,Z3569⟩,⟨⟨Z522,(R Z4751 u72 72),Z522,Z522⟩,⟨Z1440,(R Z5591 u106 106),Z1440,Z1440⟩,⟨(R u113 Z2554 113),(R Z6600 u64 64),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3773⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z4916 u112 112),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R (R (R Z1629 u16 16) u31 31) u64 64),Z6030,(R (R (R Z1629 u16 16) u31 31) u64 64),(R (R (R Z1629 u16 16) u31 31) u64 64)⟩,⟨(R u49 Z2908 49),(R (R Z7079 u16 16) u80 80),(R u49 Z2908 49),(R u49 Z2908 49)⟩,(R Z4005 u72 72)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4228 u106 106),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u29 Z1057 29),(R Z5129 u102 102),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R u45 Z2090 45),(R Z6270 u116 116),(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨Z3393,(R (R Z7484 u16 16) u80 80),Z3393,Z3393⟩⟩,⟨⟨(R u103 Z346 103),(R Z4487 u106 106),(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1304,(R (R Z5434 u22 22) u102 102),Z1304,Z1304⟩,⟨(R u109 Z2324 109),Z6436,(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3617⟩,⟨⟨Z548,(R (R Z4779 u72 72) u112 112),Z548,Z548⟩,⟨(R u84 Z1456 84),(R Z5654 u102 102),(R u84 Z1456 84),(R u84 Z1456 84)⟩,⟨(R u49 Z2591 49),Z6692,(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3820⟩,⟨⟨(R (R Z745 u16 16) u31 31),(R Z4960 u22 22),(R (R Z745 u16 16) u31 31),(R (R Z745 u16 16) u31 31)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6076,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u124 Z2987 124),(R (R (R Z7301 u16 16) u80 80) u116 116),(R u124 Z2987 124),(R u124 Z2987 124)⟩,Z4051⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4103 u112 112),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z906 u20 20) u22 22),(R Z5002 u100 100),(R (R Z906 u20 20) u22 22),(R (R Z906 u20 20) u22 22)⟩,⟨(R u103 Z1809 103),Z6124,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u124 Z3088 124),(R (R Z7420 u16 16) u80 80),(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩,⟨⟨(R u84 Z175 84),(R (R Z4334 u22 22) u102 102),(R u84 Z175 84),(R u84 Z175 84)⟩,⟨Z1147,(R (R Z5212 u22 22) u100 100),Z1147,Z1147⟩,⟨Z2211,(R (R Z6316 u16 16) u80 80),Z2211,Z2211⟩,Z3463⟩,⟨⟨Z463,(R (R Z4562 u100 100) u106 106),Z463,Z463⟩,⟨Z1356,(R (R Z5494 u22 22) u112 112),Z1356,Z1356⟩,⟨(R u49 Z2493 49),(R Z6512 u116 116),(R u49 Z2493 49),(R u49 Z2493 49)⟩,Z3675⟩,⟨⟨Z575,(R Z4832 u72 72),Z575,Z575⟩,⟨(R u93 Z1496 93),(R (R (R Z5754 u100 100) u102 102) u106 106),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u113 Z2708 113),Z6849,(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3875⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4146,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z959 u20 20),Z5062,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R u45 Z1879 45),Z6178,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R u62 (R (R Z3183 u46 46) u61 61) 62),(R (R (R Z7438 u16 16) u80 80) u116 116),(R u62 (R (R Z3183 u46 46) u61 61) 62),(R u62 (R (R Z3183 u46 46) u61 61) 62)⟩⟩,⟨⟨Z256,(R Z4384 u100 100),Z256,Z256⟩,⟨Z1195,Z5247,Z1195,Z1195⟩,⟨Z2241,Z6352,Z2241,Z2241⟩,Z3521⟩,⟨⟨Z502,(R Z4676 u112 112),Z502,Z502⟩,⟨Z1407,(R Z5537 u112 112),Z1407,Z1407⟩,⟨Z2522,Z6560,Z2522,Z2522⟩,Z3756⟩,⟨⟨Z607,(R (R Z4883 u72 72) u106 106),Z607,Z607⟩,⟨(R u93 Z1534 93),Z5988,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u120 Z2820 120),Z6972,(R u120 Z2820 120),(R u120 Z2820 120)⟩,(R Z3979 u72 72)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4200,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u84 Z1023 84),Z5104,(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨(R u104 (R u103 Z2008 103) 104),(R (R Z6233 u16 16) u80 80),(R u104 (R u103 Z2008 103) 104),(R u104 (R u103 Z2008 103) 104)⟩,⟨Z3333,(R (R (R Z7468 u16 16) u80 80) u116 116),Z3333,Z3333⟩⟩,⟨⟨Z303,(R Z4442 u106 106),Z303,Z303⟩,⟨(R u84 Z1238 84),(R Z5298 u112 112),(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨(R (R (R u45 Z2312 45) u46 46) u61 61),Z6404,(R (R (R u45 Z2312 45) u46 46) u61 61),(R (R (R u45 Z2312 45) u46 46) u61 61)⟩,Z3578⟩,⟨⟨Z531,(R Z4756 u72 72),Z531,Z531⟩,⟨(R u84 Z1444 84),(R Z5599 u102 102),(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R u113 Z2558 113),Z6640,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3795⟩,⟨⟨(R Z692 u16 16),Z4925,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨Z1654,(R (R Z6044 u16 16) u80 80),Z1654,Z1654⟩,⟨(R u113 Z2933 113),(R (R Z7190 u16 16) u80 80),(R u113 Z2933 113),(R u113 Z2933 113)⟩,(R (R Z4010 u72 72) u100 100)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4235 u112 112),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u93 Z1077 93),(R Z5138 u100 100),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z2150,Z6280,Z2150,Z2150⟩,⟨Z3403,(R Z7596 u64 64),Z3403,Z3403⟩⟩,⟨⟨Z359,(R Z4496 u112 112),Z359,Z359⟩,⟨Z1321,(R Z5443 u22 22),Z1321,Z1321⟩,⟨(R (R (R (R Z2381 u102 102) u106 106) u112 112) u126 126),Z6454,(R (R (R (R Z2381 u102 102) u106 106) u112 112) u126 126),(R (R (R (R Z2381 u102 102) u106 106) u112 112) u126 126)⟩,Z3633⟩,⟨⟨Z555,(R (R Z4802 u22 22) u72 72),Z555,Z555⟩,⟨(R u29 Z1469 29),(R (R Z5667 u100 100) u112 112),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u113 Z2615 113),(R (R Z6733 u16 16) u80 80),(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3824⟩,⟨⟨Z767,Z4968,Z767,Z767⟩,⟨Z1730,Z6084,Z1730,Z1730⟩,⟨(R u63 Z3012 63),Z7332,(R u63 Z3012 63),(R u63 Z3012 63)⟩,(R Z4064 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4124,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u84 Z922 84),(R Z5007 u112 112),(R u84 Z922 84),(R u84 Z922 84)⟩,⟨Z1822,Z6134,Z1822,Z1822⟩,⟨(R u124 Z3097 124),(R (R Z7424 u16 16) u80 80),(R u124 Z3097 124),(R u124 Z3097 124)⟩⟩,⟨⟨(R u1 Z195 1),(R Z4347 u22 22),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1154,(R (R Z5217 u22 22) u112 112),Z1154,Z1154⟩,⟨Z2220,(R (R (R Z6326 u16 16) u80 80) u116 116),Z2220,Z2220⟩,Z3488⟩,⟨⟨Z475,(R Z4568 u100 100),Z475,Z475⟩,⟨Z1360,(R Z5514 u106 106),Z1360,Z1360⟩,⟨(R u49 Z2505 49),Z6528,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3710⟩,⟨⟨Z585,(R (R Z4840 u72 72) u102 102),Z585,Z585⟩,⟨Z1500,(R (R (R Z5797 u102 102) u106 106) u112 112),Z1500,Z1500⟩,⟨(R u62 Z2751 62),(R (R Z6917 u16 16) u80 80),(R u62 Z2751 62),(R u62 Z2751 62)⟩,Z3879⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4152 u100 100),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u84 Z969 84),(R Z5068 u112 112),(R u84 Z969 84),(R u84 Z969 84)⟩,⟨(R u109 (R u103 Z1912 103) 109),Z6190,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u63 (R (R Z3237 u31 31) u61 61) 63),(R (R (R Z7443 u16 16) u64 64) u80 80),(R u63 (R (R Z3237 u31 31) u61 61) 63),(R u63 (R (R Z3237 u31 31) u61 61) 63)⟩⟩,⟨⟨(R Z268 u22 22),(R Z4396 u106 106),(R Z268 u22 22),(R Z268 u22 22)⟩,⟨Z1199,(R Z5253 u112 112),Z1199,Z1199⟩,⟨Z2246,Z6362,Z2246,Z2246⟩,Z3545⟩,⟨⟨(R Z509 u106 106),(R Z4737 u72 72),(R Z509 u106 106),(R Z509 u106 106)⟩,⟨Z1411,(R Z5553 u102 102),Z1411,Z1411⟩,⟨(R u49 Z2526 49),(R Z6578 u116 116),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3761⟩,⟨⟨(R Z614 u80 80),(R Z4906 u22 22),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u93 Z1582 93),Z5996,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u120 (R u104 Z2874 104) 120),(R (R Z7070 u16 16) u80 80),(R u120 (R u104 Z2874 104) 120),(R u120 (R u104 Z2874 104) 120)⟩,(R (R Z3990 u22 22) u72 72)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4212,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u84 Z1032 84),(R Z5110 u112 112),(R u84 Z1032 84),(R u84 Z1032 84)⟩,⟨(R u104 (R u103 Z2013 103) 104),Z6244,(R u104 (R u103 Z2013 103) 104),(R u104 (R u103 Z2013 103) 104)⟩,⟨Z3352,(R (R Z7472 u16 16) u80 80),Z3352,Z3352⟩⟩,⟨⟨Z321,(R Z4450 u112 112),Z321,Z321⟩,⟨Z1254,(R (R Z5421 u22 22) u100 100),Z1254,Z1254⟩,⟨(R u109 Z2316 109),Z6414,(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3587⟩,⟨⟨Z539,(R Z4762 u72 72),Z539,Z539⟩,⟨(R u124 (R u84 Z1448 84) 124),(R (R Z5610 u100 100) u106 106),(R u124 (R u84 Z1448 84) 124),(R u124 (R u84 Z1448 84) 124)⟩,⟨(R u49 Z2577 49),(R Z6656 u116 116),(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3808⟩,⟨⟨Z714,Z4931,Z714,Z714⟩,⟨(R Z1658 u80 80),Z6054,(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨Z2946,(R (R (R Z7196 u16 16) u80 80) u116 116),Z2946,Z2946⟩,(R (R Z4022 u72 72) u106 106)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4316 u22 22),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1091,(R Z5143 u112 112),Z1091,Z1091⟩,⟨(R Z2157 u46 46),(R (R Z6296 u16 16) u80 80),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨Z3427,Z7639,Z3427,Z3427⟩⟩,⟨⟨(R Z376 u40 40),(R Z4520 u102 102),(R Z376 u40 40),(R Z376 u40 40)⟩,⟨Z1328,(R (R Z5449 u22 22) u112 112),Z1328,Z1328⟩,⟨(R u45 Z2386 45),Z6468,(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3641⟩,⟨⟨Z559,(R (R Z4807 u22 22) u72 72),Z559,Z559⟩,⟨(R u93 Z1484 93),(R (R Z5688 u106 106) u112 112),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R (R Z2649 u56 56) u60 60),(R (R Z6782 u16 16) u80 80),(R (R Z2649 u56 56) u60 60),(R (R Z2649 u56 56) u60 60)⟩,Z3847⟩,⟨⟨(R Z774 u80 80),(R Z4974 u112 112),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R (R (R Z1759 u100 100) u102 102) u106 106),Z6094,(R (R (R Z1759 u100 100) u102 102) u106 106),(R (R (R Z1759 u100 100) u102 102) u106 106)⟩,⟨(R Z3023 u60 60),(R (R Z7400 u16 16) u80 80),(R Z3023 u60 60),(R Z3023 u60 60)⟩,Z4072⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4079,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4985,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1765,(R (R Z6110 u16 16) u80 80),Z1765,Z1765⟩,⟨(R u124 Z3035 124),(R (R (R Z7410 u16 16) u64 64) u80 80),(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨Z148,(R Z4324 u22 22),Z148,Z148⟩,⟨Z1134,(R Z5172 u106 106),Z1134,Z1134⟩,⟨Z2189,(R (R Z6304 u16 16) u80 80),Z2189,Z2189⟩,⟨Z3452,Z7688,Z3452,Z3452⟩⟩,⟨⟨(R u1 Z408 1),Z4529,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1348,(R (R Z5459 u22 22) u112 112),Z1348,Z1348⟩,⟨(R u109 Z2421 109),Z6484,(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3651⟩,⟨⟨Z564,(R (R Z4819 u72 72) u106 106),Z564,Z564⟩,⟨(R u93 Z1489 93),(R (R Z5712 u100 100) u112 112),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R (R (R Z2654 u20 20) u56 56) u60 60),(R (R Z6791 u16 16) u80 80),(R (R (R Z2654 u20 20) u56 56) u60 60),(R (R (R Z2654 u20 20) u56 56) u60 60)⟩,Z3855⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4136,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z927,(R Z5036 u106 106),Z927,Z927⟩,⟨Z1833,(R Z6148 u116 116),Z1833,Z1833⟩,⟨(R u124 (R Z3104 u116 116) 124),(R (R Z7430 u16 16) u80 80),(R u124 (R Z3104 u116 116) 124),(R u124 (R Z3104 u116 116) 124)⟩⟩,⟨⟨(R u65 Z226 65),Z4370,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1167,(R Z5230 u112 112),Z1167,Z1167⟩,⟨Z2230,(R (R Z6338 u16 16) u80 80),Z2230,Z2230⟩,Z3496⟩,⟨⟨Z483,(R Z4651 u106 106),Z483,Z483⟩,⟨Z1380,(R Z5525 u106 106),Z1380,Z1380⟩,⟨(R u113 Z2511 113),Z6544,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3719⟩,⟨⟨(R Z591 u16 16),(R (R Z4850 u72 72) u102 102),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u62 (R u29 Z1507 29) 62),Z5968,(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨Z2787,(R (R Z6936 u16 16) u80 80),Z2787,Z2787⟩,Z3885⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4168,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z980,(R (R Z5092 u22 22) u100 100),Z980,Z980⟩,⟨(R (R Z1945 u40 40) u46 46),Z6206,(R (R Z1945 u40 40) u46 46),(R (R Z1945 u40 40) u46 46)⟩,⟨Z3320,(R (R Z7451 u16 16) u80 80),Z3320,Z3320⟩⟩,⟨⟨(R (R Z295 u72 72) u102 102),(R Z4404 u112 112),(R (R Z295 u72 72) u102 102),(R (R Z295 u72 72) u102 102)⟩,⟨(R (R (R Z1224 u20 20) u22 22) u56 56),(R Z5263 u112 112),(R (R (R Z1224 u20 20) u22 22) u56 56),(R (R (R Z1224 u20 20) u22 22) u56 56)⟩,⟨Z2257,Z6382,Z2257,Z2257⟩,Z3559⟩,⟨⟨Z517,(R (R Z4744 u72 72) u106 106),Z517,Z517⟩,⟨Z1419,Z5587,Z1419,Z1419⟩,⟨(R u49 Z2531 49),Z6588,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3767⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z4911 u100 100),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1606,Z6016,Z1606,Z1606⟩,⟨(R u120 (R Z2888 u116 116) 120),(R (R (R Z7076 u16 16) u80 80) u116 116),(R u120 (R Z2888 u116 116) 120),(R u120 (R Z2888 u116 116) 120)⟩,(R Z3999 u72 72)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4220 u102 102),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R (R u84 Z1040 84) u116 116),Z5121,(R (R u84 Z1040 84) u116 116),(R (R u84 Z1040 84) u116 116)⟩,⟨(R u103 Z2029 103),Z6258,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨Z3382,(R (R (R Z7477 u16 16) u80 80) u116 116),Z3382,Z3382⟩⟩,⟨⟨Z343,(R Z4475 u100 100),Z343,Z343⟩,⟨(R u93 Z1287 93),(R Z5431 u22 22),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u109 Z2321 109),Z6430,(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3614⟩,⟨⟨Z545,(R Z4773 u72 72),Z545,Z545⟩,⟨(R u84 Z1453 84),(R (R Z5633 u106 106) u112 112),(R u84 Z1453 84),(R u84 Z1453 84)⟩,⟨(R u49 Z2588 49),(R Z6666 u116 116),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3816⟩,⟨⟨(R Z721 u80 80),(R Z4955 u22 22),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6066,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u62 Z2965 62),(R (R Z7296 u16 16) u80 80),(R u62 Z2965 62),(R u62 Z2965 62)⟩,(R (R Z4029 u72 72) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4094 u106 106),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u113 (R u65 Z876 65) 113),(R Z4995 u106 106),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1789,Z6118,Z1789,Z1789⟩,⟨(R u124 Z3082 124),(R (R Z7414 u16 16) u80 80),(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨(R Z165 u20 20),(R Z4328 u22 22),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1144,(R Z5209 u22 22),Z1144,Z1144⟩,⟨Z2205,(R (R Z6312 u16 16) u80 80),Z2205,Z2205⟩,⟨Z3458,(R Z7740 u64 64),Z3458,Z3458⟩⟩,⟨⟨Z455,(R Z4535 u112 112),Z455,Z455⟩,⟨Z1353,(R (R (R Z5476 u22 22) u102 102) u112 112),Z1353,Z1353⟩,⟨(R (R (R (R Z2459 u16 16) u40 40) u46 46) u64 64),Z6498,(R (R (R (R Z2459 u16 16) u40 40) u46 46) u64 64),(R (R (R (R Z2459 u16 16) u40 40) u46 46) u64 64)⟩,Z3665⟩,⟨⟨Z569,(R Z4827 u72 72),Z569,Z569⟩,⟨(R u93 Z1493 93),(R Z5732 u106 106),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u49 Z2693 49),Z6830,(R u49 Z2693 49),(R u49 Z2693 49)⟩,Z3868⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4143,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z954,Z5059,Z954,Z954⟩,⟨(R Z1840 u40 40),Z6164,(R Z1840 u40 40),(R Z1840 u40 40)⟩,⟨(R (R u62 (R Z3180 u61 61) 62) u64 64),(R (R Z7434 u16 16) u80 80),(R (R u62 (R Z3180 u61 61) 62) u64 64),(R (R u62 (R Z3180 u61 61) 62) u64 64)⟩⟩,⟨⟨Z247,Z4378,Z247,Z247⟩,⟨Z1181,(R Z5240 u106 106),Z1181,Z1181⟩,⟨Z2238,(R (R (R Z6345 u16 16) u64 64) u80 80),Z2238,Z2238⟩,Z3505⟩,⟨⟨Z496,(R (R Z4655 u106 106) u112 112),Z496,Z496⟩,⟨(R Z1386 u31 31),(R Z5533 u102 102),(R Z1386 u31 31),(R Z1386 u31 31)⟩,⟨(R u113 Z2518 113),Z6552,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3737⟩,⟨⟨Z599,(R (R (R Z4861 u72 72) u100 100) u106 106),Z599,Z599⟩,⟨(R u93 Z1529 93),Z5976,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u120 (R u103 Z2816 103) 120),(R (R Z6943 u16 16) u80 80),(R u120 (R u103 Z2816 103) 120),(R u120 (R u103 Z2816 103) 120)⟩,(R Z3975 u72 72)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4172 u112 112),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u84 Z1018 84),(R (R Z5097 u22 22) u112 112),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R u104 (R u103 Z2004 103) 104),Z6218,(R u104 (R u103 Z2004 103) 104),(R u104 (R u103 Z2004 103) 104)⟩,⟨Z3327,(R (R Z7458 u16 16) u80 80),Z3327,Z3327⟩⟩,⟨⟨(R (R Z299 u72 72) u102 102),(R Z4431 u100 100),(R (R Z299 u72 72) u102 102),(R (R Z299 u72 72) u102 102)⟩,⟨(R u84 Z1232 84),(R (R Z5280 u102 102) u112 112),(R u84 Z1232 84),(R u84 Z1232 84)⟩,⟨(R u45 Z2302 45),Z6392,(R u45 Z2302 45),(R u45 Z2302 45)⟩,Z3570⟩,⟨⟨Z524,(R (R Z4753 u22 22) u72 72),Z524,Z524⟩,⟨(R u84 Z1441 84),Z5592,(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨(R u113 Z2555 113),(R Z6630 u116 116),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3774⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4922 u22 22),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R (R (R Z1630 u16 16) u31 31) u64 64),Z6034,(R (R (R Z1630 u16 16) u31 31) u64 64),(R (R (R Z1630 u16 16) u31 31) u64 64)⟩,⟨(R u113 Z2921 113),(R (R Z7080 u16 16) u80 80),(R u113 Z2921 113),(R u113 Z2921 113)⟩,(R Z4006 u72 72)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4230,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1065 u22 22),(R Z5131 u106 106),(R Z1065 u22 22),(R Z1065 u22 22)⟩,⟨(R u109 Z2121 109),(R Z6272 u116 116),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z3395,(R (R Z7486 u16 16) u80 80),Z3395,Z3395⟩⟩,⟨⟨(R Z347 u72 72),(R Z4488 u106 106),(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1307,(R (R Z5436 u22 22) u106 106),Z1307,Z1307⟩,⟨(R u109 Z2325 109),Z6440,(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3618⟩,⟨⟨Z550,(R (R Z4799 u22 22) u72 72),Z550,Z550⟩,⟨(R u124 (R u84 Z1457 84) 124),(R Z5656 u106 106),(R u124 (R u84 Z1457 84) 124),(R u124 (R u84 Z1457 84) 124)⟩,⟨(R u113 Z2612 113),Z6696,(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3821⟩,⟨⟨(R Z746 u16 16),(R (R Z4961 u22 22) u112 112),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6078 u116 116),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R (R Z2997 u106 106) u126 126),(R (R Z7305 u16 16) u80 80),(R (R Z2997 u106 106) u126 126),(R (R Z2997 u106 106) u126 126)⟩,Z4055⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4104 u112 112),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z907 u20 20),(R Z5003 u102 102),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R Z1815 u100 100),Z6128,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u124 Z3090 124),(R (R Z7421 u16 16) u80 80),(R u124 Z3090 124),(R u124 Z3090 124)⟩⟩,⟨⟨(R u84 Z181 84),(R (R Z4336 u22 22) u102 102),(R u84 Z181 84),(R u84 Z181 84)⟩,⟨Z1148,(R (R Z5213 u22 22) u102 102),Z1148,Z1148⟩,⟨Z2212,(R (R Z6321 u16 16) u80 80),Z2212,Z2212⟩,Z3464⟩,⟨⟨Z465,(R (R Z4563 u100 100) u106 106),Z465,Z465⟩,⟨Z1357,Z5509,Z1357,Z1357⟩,⟨(R u49 Z2497 49),Z6516,(R u49 Z2497 49),(R u49 Z2497 49)⟩,Z3677⟩,⟨⟨Z579,(R (R Z4833 u72 72) u112 112),Z579,Z579⟩,⟨(R u93 Z1497 93),(R (R Z5755 u100 100) u102 102),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨Z2731,(R Z6863 u116 116),Z2731,Z2731⟩,Z3876⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4147,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z960 u20 20),(R Z5064 u102 102),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R u45 Z1880 45),Z6180,(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64),(R (R Z7440 u16 16) u80 80),(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64),(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64)⟩⟩,⟨⟨Z260,(R Z4385 u102 102),Z260,Z260⟩,⟨Z1196,(R Z5249 u102 102),Z1196,Z1196⟩,⟨Z2242,Z6354,Z2242,Z2242⟩,Z3525⟩,⟨⟨Z506,(R Z4733 u72 72),Z506,Z506⟩,⟨Z1408,(R (R Z5544 u100 100) u106 106),Z1408,Z1408⟩,⟨(R u49 Z2523 49),Z6564,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3758⟩,⟨⟨Z611,(R (R (R Z4884 u72 72) u106 106) u112 112),Z611,Z611⟩,⟨(R Z1552 u126 126),Z5990,(R Z1552 u126 126),(R Z1552 u126 126)⟩,⟨(R u120 (R u103 Z2823 103) 120),(R (R Z7053 u16 16) u80 80),(R u120 (R u103 Z2823 103) 120),(R u120 (R u103 Z2823 103) 120)⟩,(R Z3980 u72 72)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4202,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u84 Z1026 84),(R Z5106 u102 102),(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨(R u104 (R u103 Z2009 103) 104),(R (R Z6236 u16 16) u80 80),(R u104 (R u103 Z2009 103) 104),(R u104 (R u103 Z2009 103) 104)⟩,⟨Z3337,(R (R Z7469 u16 16) u80 80),Z3337,Z3337⟩⟩,⟨⟨Z305,(R Z4443 u106 106),Z305,Z305⟩,⟨(R u120 (R u84 Z1240 84) 120),(R Z5418 u22 22),(R u120 (R u84 Z1240 84) 120),(R u120 (R u84 Z1240 84) 120)⟩,⟨(R u109 Z2313 109),Z6408,(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3581⟩,⟨⟨Z533,(R Z4757 u72 72),Z533,Z533⟩,⟨Z1445,(R Z5601 u106 106),Z1445,Z1445⟩,⟨(R Z2574 u116 116),Z6644,(R Z2574 u116 116),(R Z2574 u116 116)⟩,Z3797⟩,⟨⟨(R (R Z693 u16 16) u46 46),Z4926,(R (R Z693 u16 16) u46 46),(R (R Z693 u16 16) u46 46)⟩,⟨(R Z1655 u80 80),Z6046,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2934 113),(R (R Z7191 u16 16) u80 80),(R u113 Z2934 113),(R u113 Z2934 113)⟩,(R (R Z4012 u72 72) u100 100)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4236 u112 112),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u93 Z1082 93),(R Z5139 u102 102),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z2151,Z6284,Z2151,Z2151⟩,⟨Z3417,(R Z7617 u64 64),Z3417,Z3417⟩⟩,⟨⟨Z365,(R Z4515 u100 100),Z365,Z365⟩,⟨Z1322,(R (R Z5445 u22 22) u102 102),Z1322,Z1322⟩,⟨Z2382,Z6456,Z2382,Z2382⟩,Z3635⟩,⟨⟨Z556,(R (R (R Z4803 u22 22) u72 72) u100 100),Z556,Z556⟩,⟨(R u29 Z1471 29),(R Z5674 u102 102),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u113 Z2616 113),Z6766,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3825⟩,⟨⟨(R Z771 u80 80),(R Z4969 u100 100),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1735,Z6086,Z1735,Z1735⟩,⟨(R u63 Z3016 63),(R Z7342 u64 64),(R u63 Z3016 63),(R u63 Z3016 63)⟩,Z4065⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4130 u22 22),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u84 Z923 84),(R (R Z5014 u100 100) u106 106),(R u84 Z923 84),(R u84 Z923 84)⟩,⟨Z1826,Z6136,Z1826,Z1826⟩,⟨(R u124 (R Z3099 u116 116) 124),(R (R Z7425 u16 16) u80 80),(R u124 (R Z3099 u116 116) 124),(R u124 (R Z3099 u116 116) 124)⟩⟩,⟨⟨(R u1 Z200 1),(R (R Z4350 u22 22) u112 112),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1155,Z5222,Z1155,Z1155⟩,⟨Z2222,(R (R (R Z6328 u16 16) u80 80) u116 116),Z2222,Z2222⟩,Z3489⟩,⟨⟨Z476,(R (R Z4572 u100 100) u112 112),Z476,Z476⟩,⟨Z1368,Z5515,Z1368,Z1368⟩,⟨(R u113 Z2506 113),Z6533,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3713⟩,⟨⟨(R Z586 u16 16),(R (R Z4842 u72 72) u106 106),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u29 Z1501 29),(R (R Z5838 u106 106) u112 112),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R (R Z2757 u22 22) u56 56),(R (R Z6932 u16 16) u80 80),(R (R Z2757 u22 22) u56 56),(R (R Z2757 u22 22) u56 56)⟩,Z3880⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4162 u106 106),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u84 Z970 84),(R Z5088 u22 22),(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1930,Z6192,Z1930,Z1930⟩,⟨(R u124 (R u120 Z3308 120) 124),(R (R Z7444 u16 16) u80 80),(R u124 (R u120 Z3308 120) 124),(R u124 (R u120 Z3308 120) 124)⟩⟩,⟨⟨(R Z270 u22 22),Z4398,(R Z270 u22 22),(R Z270 u22 22)⟩,⟨Z1200,(R Z5258 u100 100),Z1200,Z1200⟩,⟨Z2247,Z6366,Z2247,Z2247⟩,Z3546⟩,⟨⟨(R Z511 u106 106),(R Z4738 u72 72),(R Z511 u106 106),(R Z511 u106 106)⟩,⟨Z1412,(R (R Z5554 u102 102) u112 112),Z1412,Z1412⟩,⟨(R u49 Z2527 49),(R Z6580 u116 116),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3762⟩,⟨⟨Z615,Z4907,Z615,Z615⟩,⟨(R u93 Z1590 93),Z6004,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u120 (R u104 Z2876 104) 120),(R (R Z7071 u16 16) u80 80),(R u120 (R u104 Z2876 104) 120),(R u120 (R u104 Z2876 104) 120)⟩,(R (R Z3992 u22 22) u72 72)⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4214 u100 100),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u84 Z1036 84),Z5115,(R u84 Z1036 84),(R u84 Z1036 84)⟩,⟨(R u103 Z2015 103),Z6248,(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨Z3353,(R (R (R Z7473 u16 16) u64 64) u80 80),Z3353,Z3353⟩⟩,⟨⟨(R Z323 u39 39),(R Z4451 u112 112),(R Z323 u39 39),(R Z323 u39 39)⟩,⟨(R u29 Z1255 29),(R (R Z5422 u22 22) u102 102),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u109 Z2317 109),Z6416,(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3589⟩,⟨⟨Z541,(R (R Z4763 u72 72) u112 112),Z541,Z541⟩,⟨(R u124 Z1449 124),(R Z5611 u100 100),(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R u49 Z2578 49),(R Z6658 u116 116),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3810⟩,⟨⟨Z715,(R Z4932 u112 112),Z715,Z715⟩,⟨Z1659,Z6058,Z1659,Z1659⟩,⟨(R u62 Z2952 62),(R (R Z7199 u16 16) u80 80),(R u62 Z2952 62),(R u62 Z2952 62)⟩,(R (R Z4023 u72 72) u106 106)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4318 u22 22),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1122,(R (R Z5150 u100 100) u106 106),Z1122,Z1122⟩,⟨(R Z2158 u46 46),(R (R Z6298 u16 16) u80 80),(R Z2158 u46 46),(R Z2158 u46 46)⟩,⟨Z3430,(R Z7642 u64 64),Z3430,Z3430⟩⟩,⟨⟨(R (R Z377 u16 16) u40 40),(R Z4525 u106 106),(R (R Z377 u16 16) u40 40),(R (R Z377 u16 16) u40 40)⟩,⟨Z1330,(R (R Z5454 u22 22) u100 100),Z1330,Z1330⟩,⟨(R u63 (R u45 Z2394 45) 63),(R Z6470 u116 116),(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩,Z3642⟩,⟨⟨Z560,(R (R (R Z4808 u22 22) u72 72) u112 112),Z560,Z560⟩,⟨(R u93 Z1485 93),(R Z5693 u112 112),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R (R (R Z2650 u20 20) u56 56) u60 60),(R (R Z6783 u16 16) u80 80),(R (R (R Z2650 u20 20) u56 56) u60 60),(R (R (R Z2650 u20 20) u56 56) u60 60)⟩,Z3850⟩,⟨⟨Z776,Z4979,Z776,Z776⟩,⟨(R (R (R Z1760 u100 100) u102 102) u106 106),Z6096,(R (R (R Z1760 u100 100) u102 102) u106 106),(R (R (R Z1760 u100 100) u102 102) u106 106)⟩,⟨(R u124 Z3028 124),(R (R Z7402 u16 16) u80 80),(R u124 Z3028 124),(R u124 Z3028 124)⟩,Z4073⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z4080,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u113 (R u65 Z866 65) 113),(R Z4986 u112 112),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1786 u39 39),(R (R Z6112 u16 16) u80 80),(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R Z3051 u127 127),(R (R Z7411 u16 16) u80 80),(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩,⟨⟨Z159,(R Z4325 u22 22),Z159,Z159⟩,⟨Z1140,(R (R Z5173 u106 106) u112 112),Z1140,Z1140⟩,⟨Z2197,(R (R Z6308 u16 16) u80 80),Z2197,Z2197⟩,⟨Z3454,Z7715,Z3454,Z3454⟩⟩,⟨⟨(R u1 Z421 1),Z4532,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1350,(R (R (R Z5464 u22 22) u100 100) u102 102),Z1350,Z1350⟩,⟨(R u109 (R u103 Z2423 103) 109),Z6488,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,Z3656⟩,⟨⟨Z565,(R Z4820 u72 72),Z565,Z565⟩,⟨(R u93 Z1490 93),(R (R Z5718 u102 102) u106 106),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u49 Z2682 49),(R (R (R Z6792 u16 16) u64 64) u80 80),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3857⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4138,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z929,(R (R Z5037 u106 106) u112 112),Z929,Z929⟩,⟨Z1834,Z6150,Z1834,Z1834⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z7431 u16 16) u80 80),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u65 Z227 65),Z4372,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1169 u31 31),Z5235,(R Z1169 u31 31),(R Z1169 u31 31)⟩,⟨Z2235,(R (R Z6340 u16 16) u80 80),Z2235,Z2235⟩,Z3498⟩,⟨⟨Z486,(R Z4652 u106 106),Z486,Z486⟩,⟨(R Z1381 u31 31),Z5526,(R Z1381 u31 31),(R Z1381 u31 31)⟩,⟨(R u113 Z2512 113),(R Z6546 u116 116),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3722⟩,⟨⟨Z593,(R (R Z4852 u72 72) u106 106),Z593,Z593⟩,⟨(R u62 (R u29 Z1510 29) 62),(R (R Z5970 u16 16) u80 80),(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨(R u63 Z2802 63),(R (R Z6937 u16 16) u80 80),(R u63 Z2802 63),(R u63 Z2802 63)⟩,Z3886⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4169 u112 112),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z988,(R (R Z5093 u22 22) u102 102),Z988,Z988⟩,⟨(R (R Z1946 u40 40) u46 46),Z6208,(R (R Z1946 u40 40) u46 46),(R (R Z1946 u40 40) u46 46)⟩,⟨Z3321,(R (R (R Z7452 u16 16) u64 64) u80 80),Z3321,Z3321⟩⟩,⟨⟨(R (R Z296 u72 72) u102 102),Z4424,(R (R Z296 u72 72) u102 102),(R (R Z296 u72 72) u102 102)⟩,⟨(R u84 Z1228 84),(R (R Z5272 u100 100) u112 112),(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨Z2260,Z6384,Z2260,Z2260⟩,Z3564⟩,⟨⟨Z518,(R Z4745 u72 72),Z518,Z518⟩,⟨Z1425,(R Z5588 u100 100),Z1425,Z1425⟩,⟨(R u49 Z2532 49),Z6592,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3769⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R Z4914 u106 106),(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R (R Z1627 u16 16) u31 31),Z6020,(R (R Z1627 u16 16) u31 31),(R (R Z1627 u16 16) u31 31)⟩,⟨(R u49 Z2895 49),(R (R Z7077 u16 16) u80 80),(R u49 Z2895 49),(R u49 Z2895 49)⟩,(R Z4000 u72 72)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4226 u106 106),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R (R u84 Z1041 84) u116 116),(R Z5122 u112 112),(R (R u84 Z1041 84) u116 116),(R (R u84 Z1041 84) u116 116)⟩,⟨Z2083,Z6260,Z2083,Z2083⟩,⟨Z3385,(R (R (R (R Z7478 u16 16) u64 64) u80 80) u116 116),Z3385,Z3385⟩⟩,⟨⟨(R u103 Z344 103),(R Z4476 u100 100),(R u103 Z344 103),(R u103 Z344 103)⟩,⟨(R u93 Z1292 93),(R Z5432 u22 22),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u109 Z2322 109),Z6432,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3615⟩,⟨⟨Z546,(R (R Z4777 u72 72) u106 106),Z546,Z546⟩,⟨(R u124 (R u84 Z1454 84) 124),(R Z5638 u112 112),(R u124 (R u84 Z1454 84) 124),(R u124 (R u84 Z1454 84) 124)⟩,⟨(R u49 Z2589 49),(R Z6668 u116 116),(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3817⟩,⟨⟨Z722,(R (R Z4957 u22 22) u102 102),Z722,Z722⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6068,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R Z2970 u60 60),(R (R Z7297 u16 16) u80 80),(R Z2970 u60 60),(R Z2970 u60 60)⟩,(R (R Z4031 u72 72) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4095 u106 106),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z883,Z4996,Z883,Z883⟩,⟨(R Z1791 u39 39),Z6120,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u124 Z3084 124),(R (R Z7416 u16 16) u80 80),(R u124 Z3084 124),(R u124 Z3084 124)⟩⟩,⟨⟨(R Z166 u20 20),(R (R Z4332 u22 22) u100 100),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z1145,(R Z5210 u22 22),Z1145,Z1145⟩,⟨Z2209,(R (R Z6313 u16 16) u80 80),Z2209,Z2209⟩,⟨Z3460,(R Z7748 u116 116),Z3460,Z3460⟩⟩,⟨⟨Z459,(R Z4536 u112 112),Z459,Z459⟩,⟨Z1354,(R (R Z5488 u22 22) u106 106),Z1354,Z1354⟩,⟨(R (R (R (R Z2461 u16 16) u40 40) u46 46) u64 64),Z6500,(R (R (R (R Z2461 u16 16) u40 40) u46 46) u64 64),(R (R (R (R Z2461 u16 16) u40 40) u46 46) u64 64)⟩,Z3668⟩,⟨⟨Z573,(R (R Z4828 u72 72) u100 100),Z573,Z573⟩,⟨(R u93 Z1494 93),(R (R Z5733 u106 106) u112 112),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u49 Z2694 49),Z6841,(R u49 Z2694 49),(R u49 Z2694 49)⟩,Z3873⟩⟩,⟨⟨⟨Z35,Z4144,Z35,Z35⟩,⟨(R Z957 u20 20),Z5060,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R Z1844 u40 40),Z6170,(R Z1844 u40 40),(R Z1844 u40 40)⟩,⟨(R (R u62 (R (R Z3181 u46 46) u61 61) 62) u64 64),(R (R Z7435 u16 16) u80 80),(R (R u62 (R (R Z3181 u46 46) u61 61) 62) u64 64),(R (R u62 (R (R Z3181 u46 46) u61 61) 62) u64 64)⟩⟩,⟨⟨Z249,Z4380,Z249,Z249⟩,⟨Z1186,Z5241,Z1186,Z1186⟩,⟨Z2239,(R (R (R Z6346 u16 16) u64 64) u80 80),Z2239,Z2239⟩,Z3506⟩,⟨⟨Z497,(R (R Z4656 u106 106) u112 112),Z497,Z497⟩,⟨Z1394,(R Z5535 u106 106),Z1394,Z1394⟩,⟨(R u113 Z2519 113),Z6554,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3739⟩,⟨⟨Z600,(R (R (R Z4863 u72 72) u100 100) u112 112),Z600,Z600⟩,⟨(R u93 Z1531 93),Z5980,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u120 Z2817 120),(R (R Z6944 u16 16) u80 80),(R u120 Z2817 120),(R u120 Z2817 120)⟩,(R Z3976 u72 72)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4194 u22 22),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z1020 84),Z5102,(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨(R u104 (R u103 Z2006 103) 104),Z6224,(R u104 (R u103 Z2006 103) 104),(R u104 (R u103 Z2006 103) 104)⟩,⟨Z3328,(R (R Z7459 u16 16) u80 80),Z3328,Z3328⟩⟩,⟨⟨Z300,(R Z4432 u100 100),Z300,Z300⟩,⟨(R u120 (R u84 Z1234 84) 120),(R Z5292 u106 106),(R u120 (R u84 Z1234 84) 120),(R u120 (R u84 Z1234 84) 120)⟩,⟨(R u45 Z2305 45),Z6396,(R u45 Z2305 45),(R u45 Z2305 45)⟩,Z3572⟩,⟨⟨Z525,(R Z4754 u72 72),Z525,Z525⟩,⟨Z1442,(R Z5593 u112 112),Z1442,Z1442⟩,⟨(R u113 Z2556 113),(R Z6632 u116 116),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3793⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4923,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R (R (R Z1631 u16 16) u31 31) u64 64),Z6038,(R (R (R Z1631 u16 16) u31 31) u64 64),(R (R (R Z1631 u16 16) u31 31) u64 64)⟩,⟨(R u113 Z2927 113),(R Z7157 u64 64),(R u113 Z2927 113),(R u113 Z2927 113)⟩,(R Z4007 u72 72)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4232,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u93 Z1070 93),Z5132,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u109 Z2122 109),Z6276,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z3397,(R (R (R Z7487 u16 16) u64 64) u80 80),Z3397,Z3397⟩⟩,⟨⟨Z354,(R Z4493 u112 112),Z354,Z354⟩,⟨Z1311,(R Z5437 u22 22),Z1311,Z1311⟩,⟨(R u109 Z2326 109),Z6444,(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3619⟩,⟨⟨Z551,(R (R Z4800 u22 22) u72 72),Z551,Z551⟩,⟨(R u124 Z1458 124),Z5657,(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u113 Z2613 113),Z6704,(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3822⟩,⟨⟨(R (R Z747 u16 16) u31 31),Z4966,(R (R Z747 u16 16) u31 31),(R (R Z747 u16 16) u31 31)⟩,⟨Z1723,(R Z6080 u116 116),Z1723,Z1723⟩,⟨Z2999,(R (R (R Z7306 u16 16) u64 64) u80 80),Z2999,Z2999⟩,(R Z4062 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4122,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u84 Z920 84),(R Z5005 u106 106),(R u84 Z920 84),(R u84 Z920 84)⟩,⟨Z1820,Z6130,Z1820,Z1820⟩,⟨(R u124 Z3091 124),(R (R (R Z7422 u16 16) u64 64) u80 80),(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩,⟨⟨(R (R Z189 u72 72) u100 100),(R (R Z4342 u22 22) u106 106),(R (R Z189 u72 72) u100 100),(R (R Z189 u72 72) u100 100)⟩,⟨Z1149,(R (R Z5215 u22 22) u106 106),Z1149,Z1149⟩,⟨Z2217,(R (R Z6322 u16 16) u80 80),Z2217,Z2217⟩,Z3465⟩,⟨⟨Z471,(R (R Z4564 u100 100) u106 106),Z471,Z471⟩,⟨Z1358,Z5510,Z1358,Z1358⟩,⟨(R u49 Z2500 49),Z6520,(R u49 Z2500 49),(R u49 Z2500 49)⟩,Z3707⟩,⟨⟨Z580,(R Z4838 u72 72),Z580,Z580⟩,⟨(R u93 Z1498 93),(R (R (R Z5769 u100 100) u106 106) u112 112),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨Z2734,(R (R Z6886 u16 16) u80 80),Z2734,Z2734⟩,Z3877⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4150 u100 100),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 Z967 84),(R Z5066 u106 106),(R u84 Z967 84),(R u84 Z967 84)⟩,⟨(R Z1894 u39 39),Z6184,(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64),(R (R Z7441 u16 16) u80 80),(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64),(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64)⟩⟩,⟨⟨Z262,(R Z4393 u106 106),Z262,Z262⟩,⟨Z1197,(R Z5251 u106 106),Z1197,Z1197⟩,⟨Z2243,Z6358,Z2243,Z2243⟩,Z3538⟩,⟨⟨(R Z507 u106 106),(R Z4734 u72 72),(R Z507 u106 106),(R Z507 u106 106)⟩,⟨Z1409,(R (R Z5546 u100 100) u112 112),Z1409,Z1409⟩,⟨(R u49 Z2524 49),(R Z6568 u64 64),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3759⟩,⟨⟨(R Z612 u80 80),(R (R Z4889 u72 72) u112 112),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u93 Z1580 93),Z5992,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u103 Z2832 103),(R (R Z7068 u16 16) u80 80),(R u103 Z2832 103),(R u103 Z2832 103)⟩,(R Z3983 u72 72)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4204,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z1027 84),(R Z5108 u106 106),(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨(R u104 (R u103 Z2010 103) 104),Z6238,(R u104 (R u103 Z2010 103) 104),(R u104 (R u103 Z2010 103) 104)⟩,⟨Z3339,(R (R Z7470 u16 16) u80 80),Z3339,Z3339⟩⟩,⟨⟨Z306,Z4447,Z306,Z306⟩,⟨(R u120 Z1242 120),(R Z5419 u22 22),(R u120 Z1242 120),(R u120 Z1242 120)⟩,⟨(R u109 Z2314 109),Z6410,(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3582⟩,⟨⟨Z535,(R (R Z4758 u72 72) u100 100),Z535,Z535⟩,⟨(R u124 Z1446 124),Z5602,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨Z2575,Z6648,Z2575,Z2575⟩,Z3799⟩,⟨⟨(R (R Z694 u16 16) u46 46),(R Z4928 u102 102),(R (R Z694 u16 16) u46 46),(R (R Z694 u16 16) u46 46)⟩,⟨(R Z1656 u80 80),Z6050,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u113 Z2939 113),(R (R Z7193 u16 16) u80 80),(R u113 Z2939 113),(R u113 Z2939 113)⟩,(R (R Z4016 u72 72) u102 102)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4314 u22 22),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u93 Z1083 93),(R Z5141 u106 106),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z2152,Z6288,Z2152,Z2152⟩,⟨Z3422,Z7634,Z3422,Z3422⟩⟩,⟨⟨(R Z374 u16 16),(R Z4516 u100 100),(R Z374 u16 16),(R Z374 u16 16)⟩,⟨Z1323,(R (R Z5447 u22 22) u106 106),Z1323,Z1323⟩,⟨(R u45 Z2383 45),Z6458,(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3637⟩,⟨⟨Z557,(R (R (R Z4804 u22 22) u72 72) u102 102),Z557,Z557⟩,⟨(R u29 Z1477 29),(R (R Z5675 u102 102) u112 112),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u113 Z2617 113),Z6770,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3830⟩,⟨⟨(R Z772 u80 80),(R Z4972 u106 106),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1736,Z6088,Z1736,Z1736⟩,⟨(R u63 Z3017 63),(R (R Z7398 u16 16) u80 80),(R u63 Z3017 63),(R u63 Z3017 63)⟩,Z4068⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4132 u22 22),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u84 Z924 84),(R (R Z5016 u100 100) u112 112),(R u84 Z924 84),(R u84 Z924 84)⟩,⟨Z1827,Z6142,Z1827,Z1827⟩,⟨(R u124 (R Z3100 u116 116) 124),(R (R Z7427 u16 16) u80 80),(R u124 (R Z3100 u116 116) 124),(R u124 (R Z3100 u116 116) 124)⟩⟩,⟨⟨(R u1 Z206 1),(R (R Z4351 u22 22) u112 112),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1158,Z5224,Z1158,Z1158⟩,⟨Z2223,(R (R Z6330 u16 16) u80 80),Z2223,Z2223⟩,Z3491⟩,⟨⟨Z477,(R Z4600 u102 102),Z477,Z477⟩,⟨Z1369,(R Z5516 u112 112),Z1369,Z1369⟩,⟨(R u113 Z2507 113),Z6534,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3715⟩,⟨⟨(R Z587 u16 16),(R Z4843 u72 72),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u29 Z1503 29),Z5954,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u120 Z2764 120),(R (R Z6933 u16 16) u80 80),(R u120 Z2764 120),(R u120 Z2764 120)⟩,Z3881⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4163 u106 106),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u84 Z971 84),(R Z5089 u22 22),(R u84 Z971 84),(R u84 Z971 84)⟩,⟨Z1931,Z6194,Z1931,Z1931⟩,⟨Z3317,(R (R Z7446 u16 16) u80 80),Z3317,Z3317⟩⟩,⟨⟨Z281,(R Z4401 u112 112),Z281,Z281⟩,⟨Z1201,(R Z5259 u102 102),Z1201,Z1201⟩,⟨Z2249,Z6368,Z2249,Z2249⟩,Z3547⟩,⟨⟨Z512,(R Z4739 u72 72),Z512,Z512⟩,⟨Z1413,(R Z5566 u106 106),Z1413,Z1413⟩,⟨(R u49 Z2528 49),Z6582,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3763⟩,⟨⟨(R Z616 u80 80),Z4908,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u93 Z1591 93),(R Z6008 u116 116),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u120 (R u104 Z2880 104) 120),(R (R Z7072 u16 16) u80 80),(R u120 (R u104 Z2880 104) 120),(R u120 (R u104 Z2880 104) 120)⟩,(R Z3993 u72 72)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4215 u100 100),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R (R u84 Z1037 84) u116 116),Z5116,(R (R u84 Z1037 84) u116 116),(R (R u84 Z1037 84) u116 116)⟩,⟨(R u103 Z2016 103),Z6252,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨Z3357,(R (R (R Z7474 u16 16) u80 80) u116 116),Z3357,Z3357⟩⟩,⟨⟨Z340,(R Z4452 u112 112),Z340,Z340⟩,⟨Z1278,(R (R Z5424 u22 22) u106 106),Z1278,Z1278⟩,⟨(R u109 Z2318 109),Z6424,(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3591⟩,⟨⟨Z542,(R (R Z4769 u22 22) u72 72),Z542,Z542⟩,⟨(R u84 Z1450 84),(R (R Z5612 u100 100) u112 112),(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R u49 Z2579 49),(R Z6660 u116 116),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3811⟩,⟨⟨(R Z718 u80 80),(R Z4952 u22 22),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6060,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u62 Z2953 62),(R (R Z7200 u16 16) u80 80),(R u62 Z2953 62),(R u62 Z2953 62)⟩,(R (R Z4024 u72 72) u106 106)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4320 u22 22),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1127,(R (R Z5152 u100 100) u112 112),Z1127,Z1127⟩,⟨(R Z2159 u46 46),(R (R Z6300 u16 16) u80 80),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨Z3433,Z7643,Z3433,Z3433⟩⟩,⟨⟨(R (R Z378 u16 16) u40 40),(R Z4526 u106 106),(R (R Z378 u16 16) u40 40),(R (R Z378 u16 16) u40 40)⟩,⟨Z1341,(R (R Z5455 u22 22) u102 102),Z1341,Z1341⟩,⟨(R u45 Z2395 45),(R Z6472 u116 116),(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3644⟩,⟨⟨Z561,(R Z4813 u72 72),Z561,Z561⟩,⟨(R u93 Z1486 93),(R (R Z5708 u100 100) u102 102),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R (R Z2651 u20 20) u56 56),(R (R Z6784 u16 16) u80 80),(R (R Z2651 u20 20) u56 56),(R (R Z2651 u20 20) u56 56)⟩,Z3852⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4980,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R (R Z1761 u100 100) u102 102),Z6102,(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R u124 Z3029 124),(R (R Z7404 u16 16) u80 80),(R u124 Z3029 124),(R u124 Z3029 124)⟩,Z4075⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R Z4084 u100 100),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4991,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1787 u39 39),Z6114,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u124 Z3079 124),(R (R Z7412 u16 16) u80 80),(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨(R Z162 u20 20),(R Z4326 u22 22),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1142,(R Z5178 u112 112),Z1142,Z1142⟩,⟨Z2198,(R (R Z6309 u16 16) u80 80),Z2198,Z2198⟩,⟨Z3455,Z7730,Z3455,Z3455⟩⟩,⟨⟨Z429,(R Z4533 u112 112),Z429,Z429⟩,⟨Z1351,(R (R (R Z5474 u22 22) u102 102) u106 106),Z1351,Z1351⟩,⟨(R (R (R Z2456 u40 40) u46 46) u64 64),Z6494,(R (R (R Z2456 u40 40) u46 46) u64 64),(R (R (R Z2456 u40 40) u46 46) u64 64)⟩,Z3661⟩,⟨⟨Z567,(R (R Z4821 u72 72) u112 112),Z567,Z567⟩,⟨(R u93 Z1491 93),(R Z5719 u102 102),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u49 Z2687 49),Z6809,(R u49 Z2687 49),(R u49 Z2687 49)⟩,Z3861⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4139,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z934,(R Z5042 u112 112),Z934,Z934⟩,⟨Z1838,Z6154,Z1838,Z1838⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R Z7432 u16 16) u80 80),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u65 Z232 65),Z4373,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1173 u31 31),Z5236,(R Z1173 u31 31),(R Z1173 u31 31)⟩,⟨Z2236,(R (R Z6342 u16 16) u80 80),Z2236,Z2236⟩,Z3500⟩,⟨⟨Z488,(R (R Z4653 u106 106) u112 112),Z488,Z488⟩,⟨(R Z1382 u31 31),(R Z5527 u112 112),(R Z1382 u31 31),(R Z1382 u31 31)⟩,⟨(R u113 Z2513 113),(R Z6548 u116 116),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3733⟩,⟨⟨Z594,(R Z4853 u72 72),Z594,Z594⟩,⟨(R u93 Z1527 93),(R (R Z5972 u16 16) u80 80),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u63 Z2805 63),(R (R Z6939 u16 16) u80 80),(R u63 Z2805 63),(R u63 Z2805 63)⟩,(R Z3894 u72 72)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4170 u112 112),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u84 Z1016 84),(R (R Z5095 u22 22) u106 106),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R (R Z1948 u40 40) u46 46),(R Z6210 u116 116),(R (R Z1948 u40 40) u46 46),(R (R Z1948 u40 40) u46 46)⟩,⟨Z3323,(R (R Z7454 u16 16) u80 80),Z3323,Z3323⟩⟩,⟨⟨(R (R Z297 u72 72) u102 102),Z4426,(R (R Z297 u72 72) u102 102),(R (R Z297 u72 72) u102 102)⟩,⟨Z1229,(R (R Z5278 u102 102) u106 106),Z1229,Z1229⟩,⟨(R u124 Z2278 124),Z6386,(R u124 Z2278 124),(R u124 Z2278 124)⟩,Z3566⟩,⟨⟨Z519,(R (R Z4746 u72 72) u112 112),Z519,Z519⟩,⟨(R (R Z1437 u20 20) u60 60),(R Z5589 u102 102),(R (R Z1437 u20 20) u60 60),(R (R Z1437 u20 20) u60 60)⟩,⟨(R u113 Z2553 113),Z6596,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3771⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4915,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R (R Z1628 u31 31) u64 64),Z6024,(R (R Z1628 u31 31) u64 64),(R (R Z1628 u31 31) u64 64)⟩,⟨(R u49 Z2907 49),(R (R Z7078 u16 16) u80 80),(R u49 Z2907 49),(R u49 Z2907 49)⟩,(R Z4003 u72 72)⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4227 u106 106),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1042,Z5127,Z1042,Z1042⟩,⟨(R u45 Z2084 45),Z6268,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z3390,(R (R Z7481 u16 16) u80 80),Z3390,Z3390⟩⟩,⟨⟨(R u103 Z345 103),(R Z4486 u106 106),(R u103 Z345 103),(R u103 Z345 103)⟩,⟨(R u93 Z1293 93),(R (R Z5433 u22 22) u100 100),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u109 Z2323 109),Z6434,(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3616⟩,⟨⟨Z547,(R Z4778 u72 72),Z547,Z547⟩,⟨(R u124 Z1455 124),(R Z5653 u100 100),(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R u49 Z2590 49),Z6680,(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3818⟩,⟨⟨Z724,(R (R Z4959 u22 22) u106 106),Z724,Z724⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6074,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u124 Z2976 124),(R (R Z7298 u16 16) u80 80),(R u124 Z2976 124),(R u124 Z2976 124)⟩,(R (R Z4032 u72 72) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4101 u112 112),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z905 u20 20) u22 22),(R Z4997 u112 112),(R (R Z905 u20 20) u22 22),(R (R Z905 u20 20) u22 22)⟩,⟨(R u103 Z1808 103),Z6122,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u124 Z3085 124),(R (R Z7419 u16 16) u80 80),(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩,⟨⟨(R Z167 u20 20),(R (R Z4333 u22 22) u102 102),(R Z167 u20 20),(R Z167 u20 20)⟩,⟨Z1146,(R Z5211 u22 22),Z1146,Z1146⟩,⟨Z2210,(R (R Z6314 u16 16) u80 80),Z2210,Z2210⟩,⟨Z3462,(R Z7776 u116 116),Z3462,Z3462⟩⟩,⟨⟨Z460,(R (R Z4556 u100 100) u102 102),Z460,Z460⟩,⟨Z1355,(R (R (R Z5489 u22 22) u106 106) u112 112),Z1355,Z1355⟩,⟨(R u49 Z2490 49),Z6508,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3672⟩,⟨⟨Z574,(R (R Z4831 u72 72) u106 106),Z574,Z574⟩,⟨(R u93 Z1495 93),(R Z5738 u112 112),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R Z2705 u61 61),(R Z6847 u64 64),(R Z2705 u61 61),(R Z2705 u61 61)⟩,Z3874⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4145,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z958 u20 20),Z5061,(R Z958 u20 20),(R Z958 u20 20)⟩,⟨Z1871,(R (R Z6176 u16 16) u80 80),Z1871,Z1871⟩,⟨(R (R u62 (R (R Z3182 u46 46) u61 61) 62) u64 64),(R (R Z7437 u16 16) u80 80),(R (R u62 (R (R Z3182 u46 46) u61 61) 62) u64 64),(R (R u62 (R (R Z3182 u46 46) u61 61) 62) u64 64)⟩⟩,⟨⟨Z251,(R Z4382 u100 100),Z251,Z251⟩,⟨Z1193,(R Z5242 u112 112),Z1193,Z1193⟩,⟨Z2240,(R (R (R Z6348 u16 16) u64 64) u80 80),Z2240,Z2240⟩,Z3519⟩,⟨⟨Z499,(R Z4675 u112 112),Z499,Z499⟩,⟨Z1406,Z5536,Z1406,Z1406⟩,⟨(R u113 Z2521 113),Z6556,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3741⟩,⟨⟨Z606,(R (R (R Z4871 u72 72) u102 102) u112 112),Z606,Z606⟩,⟨(R u93 Z1532 93),Z5984,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u120 (R u103 Z2819 103) 120),(R (R (R Z6945 u16 16) u64 64) u80 80),(R u120 (R u103 Z2819 103) 120),(R u120 (R u103 Z2819 103) 120)⟩,(R Z3978 u72 72)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4196 u22 22),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 Z1021 84),Z5103,(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨(R u104 (R u103 Z2007 103) 104),Z6228,(R u104 (R u103 Z2007 103) 104),(R u104 (R u103 Z2007 103) 104)⟩,⟨Z3331,(R (R (R Z7460 u16 16) u64 64) u80 80),Z3331,Z3331⟩⟩,⟨⟨Z302,(R Z4433 u102 102),Z302,Z302⟩,⟨(R u120 Z1236 120),(R (R Z5293 u106 106) u112 112),(R u120 Z1236 120),(R u120 Z1236 120)⟩,⟨(R u45 Z2306 45),Z6402,(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3575⟩,⟨⟨Z530,(R Z4755 u72 72),Z530,Z530⟩,⟨(R u124 Z1443 124),(R Z5598 u100 100),(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u113 Z2557 113),Z6636,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3794⟩,⟨⟨Z671,Z4924,Z671,Z671⟩,⟨(R Z1653 u80 80),(R (R Z6042 u16 16) u80 80),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u113 Z2928 113),(R (R Z7189 u16 16) u80 80),(R u113 Z2928 113),(R u113 Z2928 113)⟩,(R Z4008 u72 72)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4233 u112 112),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u93 Z1076 93),(R Z5133 u112 112),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z2146,Z6278,Z2146,Z2146⟩,⟨Z3399,(R Z7511 u64 64),Z3399,Z3399⟩⟩,⟨⟨Z356,(R Z4495 u112 112),Z356,Z356⟩,⟨Z1317,(R (R Z5438 u22 22) u112 112),Z1317,Z1317⟩,⟨(R u109 Z2328 109),Z6452,(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3620⟩,⟨⟨Z554,(R (R Z4801 u22 22) u72 72),Z554,Z554⟩,⟨(R u124 (R u84 Z1459 84) 124),(R Z5658 u112 112),(R u124 (R u84 Z1459 84) 124),(R u124 (R u84 Z1459 84) 124)⟩,⟨(R u113 Z2614 113),(R (R Z6716 u16 16) u80 80),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3823⟩,⟨⟨(R (R Z748 u16 16) u31 31),Z4967,(R (R Z748 u16 16) u31 31),(R (R Z748 u16 16) u31 31)⟩,⟨Z1729,Z6082,Z1729,Z1729⟩,⟨(R u63 Z3011 63),Z7323,(R u63 Z3011 63),(R u63 Z3011 63)⟩,(R Z4063 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4123,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u84 Z921 84),Z5006,(R u84 Z921 84),(R u84 Z921 84)⟩,⟨Z1821,Z6132,Z1821,Z1821⟩,⟨(R u124 Z3094 124),(R (R Z7423 u16 16) u80 80),(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨Z194,(R Z4346 u22 22),Z194,Z194⟩,⟨Z1152,(R Z5216 u22 22),Z1152,Z1152⟩,⟨Z2219,(R (R Z6324 u16 16) u80 80),Z2219,Z2219⟩,Z3467⟩,⟨⟨Z472,(R Z4567 u100 100),Z472,Z472⟩,⟨Z1359,(R Z5512 u102 102),Z1359,Z1359⟩,⟨(R u49 Z2502 49),Z6524,(R u49 Z2502 49),(R u49 Z2502 49)⟩,Z3708⟩,⟨⟨Z581,(R (R Z4839 u72 72) u100 100),Z581,Z581⟩,⟨(R u93 Z1499 93),(R (R Z5796 u102 102) u106 106),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u62 Z2742 62),(R (R Z6902 u16 16) u80 80),(R u62 Z2742 62),(R u62 Z2742 62)⟩,Z3878⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4151 u100 100),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u84 Z968 84),Z5067,(R u84 Z968 84),(R u84 Z968 84)⟩,⟨(R u109 (R u103 Z1911 103) 109),Z6188,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64),(R (R Z7442 u16 16) u80 80),(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64),(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64)⟩⟩,⟨⟨Z265,(R Z4394 u106 106),Z265,Z265⟩,⟨Z1198,Z5252,Z1198,Z1198⟩,⟨Z2244,Z6360,Z2244,Z2244⟩,Z3540⟩,⟨⟨(R Z508 u106 106),(R (R Z4736 u22 22) u72 72),(R Z508 u106 106),(R Z508 u106 106)⟩,⟨Z1410,(R (R Z5552 u102 102) u106 106),Z1410,Z1410⟩,⟨(R u49 Z2525 49),Z6576,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3760⟩,⟨⟨(R Z613 u80 80),Z4904,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u93 Z1581 93),Z5994,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u120 (R u104 Z2869 104) 120),(R (R Z7069 u16 16) u80 80),(R u120 (R u104 Z2869 104) 120),(R u120 (R u104 Z2869 104) 120)⟩,(R Z3984 u72 72)⟩⟩,⟨⟨⟨Z88,Z4208,Z88,Z88⟩,⟨(R u84 Z1029 84),Z5109,(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨(R u104 (R u103 Z2012 103) 104),Z6240,(R u104 (R u103 Z2012 103) 104),(R u104 (R u103 Z2012 103) 104)⟩,⟨Z3351,(R (R Z7471 u16 16) u80 80),Z3351,Z3351⟩⟩,⟨⟨Z308,Z4448,Z308,Z308⟩,⟨(R u120 (R u84 Z1245 84) 120),(R Z5420 u22 22),(R u120 (R u84 Z1245 84) 120),(R u120 (R u84 Z1245 84) 120)⟩,⟨(R u109 Z2315 109),Z6412,(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3585⟩,⟨⟨Z536,(R (R Z4761 u72 72) u106 106),Z536,Z536⟩,⟨(R u84 Z1447 84),(R Z5603 u112 112),(R u84 Z1447 84),(R u84 Z1447 84)⟩,⟨(R u49 Z2576 49),(R Z6654 u116 116),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3800⟩,⟨⟨(R (R Z695 u16 16) u46 46),(R Z4930 u106 106),(R (R Z695 u16 16) u46 46),(R (R Z695 u16 16) u46 46)⟩,⟨(R Z1657 u80 80),Z6052,(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨Z2942,(R (R Z7195 u16 16) u80 80),Z2942,Z2942⟩,(R (R Z4021 u72 72) u106 106)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4315 u22 22),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u93 Z1088 93),Z5142,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z2156,(R (R Z6294 u16 16) u80 80),Z2156,Z2156⟩,⟨Z3425,(R Z7637 u116 116),Z3425,Z3425⟩⟩,⟨⟨(R (R Z375 u16 16) u40 40),(R Z4519 u102 102),(R (R Z375 u16 16) u40 40),(R (R Z375 u16 16) u40 40)⟩,⟨Z1327,(R Z5448 u22 22),Z1327,Z1327⟩,⟨(R u63 (R u45 Z2385 45) 63),Z6460,(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩,Z3639⟩,⟨⟨Z558,(R (R (R Z4806 u22 22) u72 72) u106 106),Z558,Z558⟩,⟨(R (R (R u29 Z1483 29) u31 31) u61 61),(R Z5687 u106 106),(R (R (R u29 Z1483 29) u31 31) u61 61),(R (R (R u29 Z1483 29) u31 31) u61 61)⟩,⟨(R Z2626 u116 116),(R (R Z6781 u16 16) u80 80),(R Z2626 u116 116),(R Z2626 u116 116)⟩,Z3842⟩,⟨⟨(R Z773 u80 80),Z4973,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1737,Z6090,Z1737,Z1737⟩,⟨(R u63 Z3018 63),(R (R Z7399 u16 16) u80 80),(R u63 Z3018 63),(R u63 Z3018 63)⟩,Z4071⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4134,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u84 Z925 84),(R (R Z5022 u102 102) u106 106),(R u84 Z925 84),(R u84 Z925 84)⟩,⟨Z1828,Z6144,Z1828,Z1828⟩,⟨(R u124 (R Z3102 u116 116) 124),(R (R (R Z7428 u16 16) u80 80) u116 116),(R u124 (R Z3102 u116 116) 124),(R u124 (R Z3102 u116 116) 124)⟩⟩,⟨⟨(R u1 Z207 1),(R (R Z4352 u22 22) u112 112),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1161,(R Z5228 u106 106),Z1161,Z1161⟩,⟨Z2224,(R (R Z6334 u16 16) u80 80),Z2224,Z2224⟩,Z3493⟩,⟨⟨Z478,(R (R Z4603 u102 102) u112 112),Z478,Z478⟩,⟨Z1370,Z5521,Z1370,Z1370⟩,⟨(R u113 Z2509 113),Z6536,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3716⟩,⟨⟨(R Z588 u16 16),(R (R Z4844 u72 72) u112 112),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u62 (R u29 Z1504 29) 62),Z5960,(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨(R u120 Z2773 120),(R (R Z6934 u16 16) u80 80),(R u120 Z2773 120),(R u120 Z2773 120)⟩,Z3882⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4166,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u84 Z972 84),(R Z5090 u22 22),(R u84 Z972 84),(R u84 Z972 84)⟩,⟨Z1934,Z6198,Z1934,Z1934⟩,⟨Z3318,(R (R (R Z7447 u16 16) u80 80) u116 116),Z3318,Z3318⟩⟩,⟨⟨Z290,(R Z4402 u112 112),Z290,Z290⟩,⟨Z1209,(R Z5261 u106 106),Z1209,Z1209⟩,⟨Z2253,Z6376,Z2253,Z2253⟩,Z3550⟩,⟨⟨Z513,(R Z4740 u72 72),Z513,Z513⟩,⟨Z1414,(R (R Z5567 u106 106) u112 112),Z1414,Z1414⟩,⟨(R u49 Z2529 49),Z6584,(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3764⟩,⟨⟨(R Z617 u80 80),Z4909,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u93 Z1593 93),Z6012,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u120 (R u104 Z2882 104) 120),(R (R Z7073 u16 16) u80 80),(R u120 (R u104 Z2882 104) 120),(R u120 (R u104 Z2882 104) 120)⟩,(R Z3997 u72 72)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4216 u100 100),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R (R u84 Z1038 84) u116 116),(R Z5117 u100 100),(R (R u84 Z1038 84) u116 116),(R (R u84 Z1038 84) u116 116)⟩,⟨(R u103 Z2021 103),Z6254,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨Z3359,(R (R (R Z7475 u16 16) u80 80) u116 116),Z3359,Z3359⟩⟩,⟨⟨(R u103 Z341 103),Z4469,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨(R u93 Z1281 93),(R Z5425 u22 22),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u109 Z2319 109),(R Z6426 u116 116),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3595⟩,⟨⟨Z543,(R Z4771 u72 72),Z543,Z543⟩,⟨Z1451,(R Z5619 u102 102),Z1451,Z1451⟩,⟨(R u49 Z2586 49),(R Z6662 u116 116),(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3813⟩,⟨⟨(R Z719 u80 80),(R Z4953 u22 22),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6062,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u62 Z2963 62),(R (R (R Z7201 u16 16) u64 64) u80 80),(R u62 Z2963 62),(R u62 Z2963 62)⟩,(R Z4025 u72 72)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4321 u22 22),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1132,(R Z5159 u102 102),Z1132,Z1132⟩,⟨(R Z2161 u46 46),(R (R Z6301 u16 16) u80 80),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨Z3434,(R Z7646 u116 116),Z3434,Z3434⟩⟩,⟨⟨(R (R Z379 u16 16) u40 40),(R Z4527 u106 106),(R (R Z379 u16 16) u40 40),(R (R Z379 u16 16) u40 40)⟩,⟨Z1342,(R (R Z5457 u22 22) u106 106),Z1342,Z1342⟩,⟨(R u63 (R u45 Z2398 45) 63),Z6474,(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩,Z3645⟩,⟨⟨Z562,(R Z4815 u72 72),Z562,Z562⟩,⟨(R u93 Z1487 93),(R (R Z5710 u100 100) u106 106),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R (R Z2652 u20 20) u60 60),(R (R Z6786 u16 16) u80 80),(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩,Z3853⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4981 u100 100),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R (R Z1762 u100 100) u106 106),Z6106,(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,⟨(R u124 Z3033 124),(R (R Z7408 u16 16) u80 80),(R u124 Z3033 124),(R u124 Z3033 124)⟩,Z4076⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28252 ok28252)
