import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1_H4_R1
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
private def s28195 : Store4 := (node (node (node (node (node (node (lf 77978150488493595035746308) (lf 900818886352986164) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 7583703085) (lf 9372026952319524274228) (lf 7583703085) (lf 7583703085)) (node (lf 990906280788394124) (lf 792716006916489238) (lf 990906280788394124) (lf 990906280788394124)) (lf 1085498367919587536)) (node (node (lf 11611119757) (lf 7379472334386467536924) (lf 11611119757) (lf 11611119757)) (node (lf 105015777091751) (lf 9298113886230101524552) (lf 105015777091751) (lf 105015777091751)) (node (lf 6510272597) (lf 7305658327697637818380) (lf 6510272597) (lf 6510272597)) (lf 140204310323383)) (node (node (lf 8117414155484147122316) (lf 7379517379178834346028) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 2056383) (lf 138001863737412) (lf 2056383) (lf 2056383)) (node (lf 1892581) (lf 8560027923010472411158) (lf 1892581) (lf 1892581)) (lf 3383707)) (node (node (lf 11745452171) (lf 8265042160611307880494) (lf 11745452171) (lf 11745452171)) (node (lf 1663171) (lf 1044926383417786406) (lf 1663171) (lf 1663171)) (node (lf 16040960235) (lf 8560226095687728234544) (lf 16040960235) (lf 16040960235)) (lf 3359067))) (node (node (node (lf 2483134469) (lf 1135007169977540662) (lf 2483134469) (lf 2483134469)) (node (lf 131954281685164) (lf 9298059833138968330294) (lf 131954281685164) (lf 131954281685164)) (node (lf 925777) (lf 882796795557085222) (lf 925777) (lf 925777)) (lf 68727597867061)) (node (node (lf 12013723795) (lf 7379508363183486566428) (lf 12013723795) (lf 12013723795)) (node (lf 9076653869361651826838) (lf 8855401042256591503444) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 12691900407449786155080) (lf 1044917586452348950) (lf 12691900407449786155080) (lf 12691900407449786155080)) (lf 8121032761)) (node (node (lf 1351843) (lf 8855337969871575646252) (lf 1351843) (lf 1351843)) (node (lf 8389107757) (lf 85222084427796) (lf 8389107757) (lf 8389107757)) (node (lf 7852564549) (lf 108861718052886) (lf 7852564549) (lf 7852564549)) (lf 3473695)) (node (node (lf 130304007577771) (lf 8855446057362144362542) (lf 130304007577771) (lf 130304007577771)) (node (lf 118210990497927) (lf 1130537659237564472) (lf 118210990497927) (lf 118210990497927)) (node (lf 16175177957) (lf 9003056044246666379320) (lf 16175177957) (lf 16175177957)) (lf 3285391))) (node (node (node (lf 4765048839) (lf 1144024264971190339) (lf 4765048839) (lf 4765048839)) (node (lf 93091568025198314593337364) (lf 9298239977124063477814) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 7852433477) (lf 882806691161735224) (lf 7852433477) (lf 7852433477)) (lf 136905641205973)) (node (node (lf 954848892909928580) (lf 9298059818845317169180) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 8120639541) (lf 9298167937122211463254) (lf 8120639541) (lf 8120639541)) (node (lf 1728667) (lf 11812323376) (lf 1728667) (lf 1728667)) (lf 2056427)) (node (node (lf 8412526040113556504708) (lf 9150593961442522431532) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 8523358271) (lf 1130504671472320532) (lf 8523358271) (lf 8523358271)) (node (lf 7047274567) (lf 114360215797796) (lf 7047274567) (lf 7047274567)) (lf 3391797)) (node (node (lf 61026184060967) (lf 9297978767246163886132) (lf 61026184060967) (lf 61026184060967)) (node (lf 7047028805) (lf 1130537662727225452) (lf 7047028805) (lf 7047028805)) (node (lf 140203907735787) (lf 134153707094086) (lf 140203907735787) (lf 140203907735787)) (lf 3473789))) (node (node (node (lf 13422895238) (lf 1117015865977405536) (lf 13422895238) (lf 13422895238)) (node (lf 9002857885867424759972) (lf 8855401031261475225664) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1761367) (lf 13959757904) (lf 1761367) (lf 1761367)) (lf 66528440148023)) (node (node (lf 188437) (lf 6641611587432091074604) (lf 188437) (lf 188437)) (node (lf 516157) (lf 9372081028500401651824) (lf 516157) (lf 516157)) (node (lf 16980353237) (lf 15973073006) (lf 16980353237) (lf 16980353237)) (lf 1720444884832075838)) (node (node (lf 3825606695) (lf 9297969756748374245422) (lf 3825606695) (lf 3825606695)) (node (lf 1441187619047702584) (lf 1130511268676403222) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 66528037642313) (lf 108862791794726) (lf 66528037642313) (lf 66528037642313)) (lf 3260741)) (node (node (lf 8781505959783715651750) (lf 8265096207105371308084) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1044949476249747592) (lf 96766553817136) (lf 1044949476249747592) (lf 1044949476249747592)) (lf 62129856913457) (lf 1080949679992627228)))) (node (node (node (node (lf 1335429) (lf 1116991671687995444) (lf 1335429) (lf 1335429)) (node (lf 532529) (lf 7379562420672666271798) (lf 532529) (lf 532529)) (node (lf 1062970472298741900) (lf 1107967980832997398) (lf 1062970472298741900) (lf 1062970472298741900)) (lf 1085498367650955440)) (node (node (lf 95667109314694) (lf 8855211860285916020764) (lf 95667109314694) (lf 95667109314694)) (node (lf 135802102669479) (lf 9150548940839411433544) (lf 135802102669479) (lf 135802102669479)) (node (lf 8120967255) (lf 9076626823570268815372) (lf 8120967255) (lf 8120967255)) (lf 9372063017957968363702)) (node (node (lf 2342974) (lf 9150404810258172526636) (lf 2342974) (lf 2342974)) (node (lf 1400987) (lf 138002669043792) (lf 1400987) (lf 1400987)) (node (lf 1990887) (lf 6789194535126662774806) (lf 1990887) (lf 1990887)) (lf 3522833)) (node (node (lf 26941055131685) (lf 9371846805035894243374) (lf 26941055131685) (lf 26941055131685)) (node (lf 11953940559313576148996) (lf 1130517867491098672) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 16040943787) (lf 129754184122416) (lf 16040943787) (lf 16040943787)) (lf 3539291))) (node (node (node (lf 9463472261) (lf 963875879145463872) (lf 9463472261) (lf 9463472261)) (node (lf 12148170899) (lf 9150539923744552026166) (lf 12148170899) (lf 12148170899)) (node (lf 15101206729) (lf 1107976776926019622) (lf 15101206729) (lf 15101206729)) (lf 112434676557187077582258228)) (node (node (lf 3557007381) (lf 7379517370382741323804) (lf 3557007381) (lf 3557007381)) (node (lf 3825655861) (lf 8855446078252865290324) (lf 3825655861) (lf 3825655861)) (node (lf 1558312547454173258) (lf 828752500919566372) (lf 1558312547454173258) (lf 1558312547454173258)) (lf 136905641238713)) (node (node (lf 1351717) (lf 7896161321232462676012) (lf 1351717) (lf 1351717)) (node (lf 12953559197) (lf 137999850520614) (lf 12953559197) (lf 12953559197)) (node (lf 15638241477) (lf 129752439291926) (lf 15638241477) (lf 15638241477)) (lf 3260709)) (node (node (lf 97318390243469) (lf 9150666020136072118318) (lf 97318390243469) (lf 97318390243469)) (node (lf 1035937878814244998) (lf 1130538759554515012) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 16175177901) (lf 130854232637496) (lf 16175177901) (lf 16175177901)) (lf 3539313))) (node (node (node (lf 13355786375) (lf 1117009263874179139) (lf 13355786375) (lf 13355786375)) (node (lf 134702591025331) (lf 9372080996614564446262) (lf 134702591025331) (lf 134702591025331)) (node (lf 102762974726246480931749908) (lf 1062950676256882744) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 139104664461493)) (node (node (lf 1237015) (lf 9150539909450900865052) (lf 1237015) (lf 1237015)) (node (lf 8120705081) (lf 9372026971011221946454) (lf 8120705081) (lf 8120705081)) (node (lf 1810525) (lf 1098979473678565432) (lf 1810525) (lf 1810525)) (lf 14020088513050675347516)) (node (node (lf 88859811120685952352403462) (lf 9298239971626505338924) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 516143) (lf 1130533258775068692) (lf 516143) (lf 516143)) (node (lf 16040927463) (lf 134151425392676) (lf 16040927463) (lf 16040927463)) (lf 3424567)) (node (node (lf 97318524510375) (lf 8855301945472603127860) (lf 97318524510375) (lf 97318524510375)) (node (lf 110514274869385) (lf 15973179502) (lf 110514274869385) (lf 110514274869385)) (node (lf 140203907735727) (lf 135253889826896) (lf 140203907735727) (lf 140203907735727)) (lf 3383707))) (node (node (node (lf 11476787339) (lf 1144037459110920259) (lf 11476787339) (lf 11476787339)) (node (lf 9002857885867424645268) (lf 8855446067257749012544) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 65426780905495) (lf 15838806124) (lf 65426780905495) (lf 65426780905495)) (lf 140204444672243)) (node (node (lf 1286299) (lf 7895990184446622285868) (lf 1286299) (lf 1286299)) (node (lf 516139) (lf 16845488264) (lf 516139) (lf 516139)) (node (lf 16980353181) (lf 6494001592850987663380) (lf 16980353181) (lf 16980353181)) (lf 1148555360443678910)) (node (node (lf 7046832165) (lf 8264961095818015064110) (lf 7046832165) (lf 7046832165)) (node (lf 12953575609) (lf 1130537656955863062) (lf 12953575609) (lf 12953575609)) (node (lf 132506789404873) (lf 129753513033766) (lf 132506789404873) (lf 132506789404873)) (lf 3260743)) (node (node (lf 8781505959233624260750) (lf 9371900851529957670964) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1663115) (lf 134149949161588) (lf 1663115) (lf 1663115)) (lf 13577312605488510795824) (lf 810742495423397932)))) (node (node (node (node (lf 1335431) (lf 900819985864613942) (lf 1335431) (lf 1335431)) (node (lf 106114751783085) (lf 9150449851752004452406) (lf 106114751783085) (lf 106114751783085)) (node (lf 183625824469066) (lf 828752500516913188) (lf 183625824469066) (lf 183625824469066)) (lf 16443662547)) (node (node (lf 18254004236) (lf 6641611578635998052380) (lf 18254004236) (lf 18254004236)) (node (lf 135801968418967) (lf 9371954905720602493000) (lf 135801968418967) (lf 135801968418967)) (node (lf 8120967253) (lf 9076689873965052117004) (lf 8120967253) (lf 8120967253)) (lf 9372058511608756486326)) (node (node (lf 1835164) (lf 7896071249239915102252) (lf 1835164) (lf 1835164)) (node (lf 4362575925) (lf 138004682309742) (lf 4362575925) (lf 4362575925)) (node (lf 1925315) (lf 7305739397988488773654) (lf 1925315) (lf 1925315)) (lf 3391773)) (node (node (lf 59926672416781) (lf 9150539919346505515054) (lf 59926672416781) (lf 59926672416781)) (node (lf 15369576645) (lf 16845766704) (lf 15369576645) (lf 15369576645)) (node (lf 68727060930605) (lf 9002893914660080746552) (lf 68727060930605) (lf 68727060930605)) (lf 3473761))) (node (node (node (lf 10000375941) (lf 1135012667535679552) (lf 10000375941) (lf 10000375941)) (node (lf 8929043885775664726162) (lf 9150548930943806783542) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 131956429430984) (lf 891809492369981488) (lf 131956429430984) (lf 131956429430984)) (lf 136905641320661)) (node (node (lf 46732801187861) (lf 9297978754052024352796) (lf 46732801187861) (lf 46732801187861)) (node (lf 4362543159) (lf 9150666041026793046100) (lf 4362543159) (lf 4362543159)) (node (lf 2056413) (lf 891803995214495782) (lf 2056413) (lf 2056413)) (lf 1121531563521933496)) (node (node (lf 88255274414894044026257412) (lf 9298113870836938735660) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 16980091061) (lf 138004279705704) (lf 16980091061) (lf 16980091061)) (node (lf 15906676901) (lf 91270471270436) (lf 15906676901) (lf 15906676901)) (lf 3375405)) (node (node (lf 130303739076749) (lf 9372062977818008420398) (lf 130303739076749) (lf 130303739076749)) (node (lf 44535120453701) (lf 16845946950) (lf 44535120453701) (lf 44535120453701)) (node (lf 16980484269) (lf 108864805060676) (lf 16980484269) (lf 16980484269)) (lf 3277175))) (node (node (node (lf 11208417415) (lf 1080981565829988419) (lf 11208417415) (lf 11208417415)) (node (lf 103916265447573) (lf 8855337980866691924032) (lf 103916265447573) (lf 103916265447573)) (node (lf 134705007206597) (lf 891820487486259268) (lf 134705007206597) (lf 134705007206597)) (lf 9298276040563618513076)) (node (node (lf 5838921751) (lf 9371909845535072895004) (lf 5838921751) (lf 5838921751)) (node (lf 136902151184567) (lf 9150666047623862812768) (lf 136902151184567) (lf 136902151184567)) (node (lf 8389369941) (lf 936857583674327110) (lf 8389369941) (lf 8389369941)) (lf 1139548161054703836)) (node (node (lf 819750800901554310) (lf 9372080991117006307372) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 12953575599) (lf 16845537300) (lf 12953575599) (lf 12953575599)) (node (lf 16577847527) (lf 7674638259462424887334) (lf 16577847527) (lf 16577847527)) (lf 3350935)) (node (node (lf 97318524477583) (lf 7822320306140008218676) (lf 97318524477583) (lf 97318524477583)) (node (lf 128107132035269) (lf 747674513084563468) (lf 128107132035269) (lf 128107132035269)) (lf 1080995317913796782) (lf 3506559))) (node (node (node (lf 1155085) (lf 1144046255204073539) (lf 1155085) (lf 1155085)) (node (lf 93694038668630720082395158) (lf 9150666030031676768320) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 135804653068487) (lf 891790800940744716) (lf 135804653068487) (lf 135804653068487)) (lf 140204444672215)) (node (node (lf 1279055281468375052) (lf 9297942734051098345516) (lf 1279055281468375052) (lf 1279055281468375052)) (node (lf 1564861) (lf 137999716253732) (lf 1564861) (lf 1564861)) (node (lf 139653010940118) (lf 101165002326036) (lf 139653010940118) (lf 139653010940118)) (lf 3187075)) (node (node (lf 1333122668064800804) (lf 9371765740242601426990) (lf 1333122668064800804) (lf 1333122668064800804)) (node (lf 12953526449) (lf 792723704772952100) (lf 12953526449) (lf 12953526449)) (node (lf 136904835899593) (lf 101166881374256) (lf 136904835899593) (lf 136904835899593)) (lf 3408207)) (node (node (lf 62125695688749) (lf 9298122882434240004148) (lf 62125695688749) (lf 62125695688749)) (node (lf 15906463941) (lf 747678911131074580) (lf 15906463941) (lf 15906463941)) (lf 132507192107185) (lf 1008913530458210348)))) (node (node (node (node (lf 1597579) (lf 1008913531129298998) (lf 1597579) (lf 1597579)) (node (lf 105564995961004) (lf 7896107283534492270646) (lf 105564995961004) (lf 105564995961004)) (node (lf 7583965257) (lf 1107975677414391844) (lf 7583965257) (lf 7583965257)) (lf 9224480056519836713138)) (node (node (lf 149538950479884) (lf 8264925057125391384604) (lf 149538950479884) (lf 149538950479884)) (node (lf 7010591510958326464662) (lf 9298276015816687157320) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 8120967241) (lf 792716007319142422) (lf 8120967241) (lf 8120967241)) (lf 8121147449)) (node (node (lf 303139) (lf 9371810775139363586092) (lf 303139) (lf 303139)) (node (lf 4094074925) (lf 1269896) (lf 4094074925) (lf 4094074925)) (node (lf 7315726437) (lf 7305793441184017317910) (lf 7315726437) (lf 7315726437)) (lf 3522845)) (node (node (lf 90673421184014633310388236) (lf 8855401021365870575662) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 1630279) (lf 1044936279022436408) (lf 1630279) (lf 1630279)) (node (lf 16980484331) (lf 9076689898154307928120) (lf 16980484331) (lf 16980484331)) (lf 3260771))) (node (node (node (lf 13221666949) (lf 1008916274136809539) (lf 13221666949) (lf 13221666949)) (node (lf 64325255864341) (lf 9150593966940080570422) (lf 64325255864341) (lf 64325255864341)) (node (lf 16309215443) (lf 1071953477465129008) (lf 16309215443) (lf 16309215443)) (lf 134706483601589)) (node (node (lf 117108525670533) (lf 7896107269240841109532) (lf 117108525670533) (lf 117108525670533)) (node (lf 4362543157) (lf 9372062998708729348180) (lf 4362543157) (lf 4362543157)) (node (lf 2056415) (lf 828759097989333040) (lf 2056415) (lf 2056415)) (lf 1040507)) (node (node (lf 810742502000967812) (lf 9150548925446248644652) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 1564735) (lf 747682760227078164) (lf 1564735) (lf 1564735)) (node (lf 9003074085041038983332) (lf 101166076067876) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3359023)) (node (node (lf 8707709976289488486540) (lf 7896026217641687826484) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 57729796874311) (lf 1130538760359821392) (lf 57729796874311) (lf 57729796874311)) (node (lf 8523751535) (lf 9076734941847163109446) (lf 8523751535) (lf 8523751535)) (lf 3375485))) (node (node (node (lf 9195012228) (lf 1080987066810892384) (lf 9195012228) (lf 9195012228)) (node (lf 134702591025301) (lf 7896161332227578953792) (lf 134702591025301) (lf 134702591025301)) (node (lf 990909030104334484) (lf 936857583271673926) (lf 990909030104334484) (lf 990909030104334484)) (lf 9298276040562678857908)) (node (node (lf 117657878806662) (lf 9372026939125384740892) (lf 117657878806662) (lf 117657878806662)) (node (lf 1116998273120780468) (lf 9372063005305799114848) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 1843421) (lf 13959807056) (lf 1843421) (lf 1843421)) (lf 9335178535360133824700)) (node (node (lf 8486322024707295297670) (lf 7896017207143898185774) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 17114325167) (lf 792718756635082774) (lf 17114325167) (lf 17114325167)) (node (lf 16577781927) (lf 7305739406784581795878) (lf 16577781927) (lf 16577781927)) (lf 3522881)) (node (node (lf 131403384971407) (lf 9150485879449511854132) (lf 131403384971407) (lf 131403384971407)) (node (lf 1044949476249747652) (lf 9396355084) (lf 1044949476249747652) (lf 1044949476249747652)) (lf 1974385) (lf 900805692213452828))) (node (node (node (lf 11610988683) (lf 6420241642551826022428) (lf 11610988683) (lf 11610988683)) (node (lf 93696104730988573316399126) (lf 7896161336625625464904) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1108007568553951382) (lf 7305586270103599759372) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 136905775308983)) (node (node (lf 10478164998020038557708) (lf 8264952087519248678956) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 2056381) (lf 138000521560112) (lf 2056381) (lf 2056381)) (node (lf 15101305041) (lf 134150351650836) (lf 15101305041) (lf 15101305041)) (lf 3449251)) (node (node (lf 7181017131) (lf 8855301942174068244526) (lf 7181017131) (lf 7181017131)) (node (lf 614467) (lf 828753601303609382) (lf 614467) (lf 614467)) (node (lf 1080992019110461640) (lf 8560181059691454447664) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3539285)) (node (node (lf 62126769446959) (lf 9298167918430513791028) (lf 62126769446959) (lf 62126769446959)) (node (lf 15906513037) (lf 1071938084302340116) (lf 15906513037) (lf 15906513037)) (lf 132507057856721) (lf 1008901980485607470))))) (node (node (node (node (node (lf 1106053) (lf 963869282075697204) (lf 1106053) (lf 1106053)) (node (lf 4362477613) (lf 9298276004821570879540) (lf 4362477613) (lf 4362477613)) (node (lf 1062963874826322060) (lf 828744803935518742) (lf 1062963874826322060) (lf 1062963874826322060)) (lf 1085498367919587504)) (node (node (lf 774704907278172292) (lf 7822194192156302082076) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 105015777091735) (lf 9371900862525073948744) (lf 105015777091735) (lf 105015777091735)) (node (lf 5839167561) (lf 7231916387398939181068) (lf 5839167561) (lf 5839167561)) (lf 140204310192311)) (node (node (lf 19193643030) (lf 7896026213243641315372) (lf 19193643030) (lf 19193643030)) (node (lf 1466539) (lf 108862054137926) (lf 1466539) (lf 1466539)) (node (lf 1925349) (lf 6494001593950499291158) (lf 1925349) (lf 1925349)) (lf 3375377)) (node (node (lf 15772016811) (lf 8855337970971087274030) (lf 15772016811) (lf 15772016811)) (node (lf 1728707) (lf 1130537658029604902) (lf 1728707) (lf 1728707)) (node (lf 15906726091) (lf 9002947953457562779696) (lf 15906726091) (lf 15906726091)) (lf 3391835))) (node (node (node (lf 4630618117) (lf 900825483422728227) (lf 4630618117) (lf 4630618117)) (node (lf 1466419) (lf 9371846809433940754486) (lf 1466419) (lf 1466419)) (node (lf 6510223433) (lf 936839991085629478) (lf 6510223433) (lf 6510223433)) (lf 66528305913909)) (node (node (lf 7748434236364146507923) (lf 7896017197248293535772) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9076653868811560468630) (lf 9150548947436481200212) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 761939) (lf 1107967981235650582) (lf 761939) (lf 761939)) (lf 136905775554793)) (node (node (lf 1368227) (lf 9150485875051465343020) (lf 1368227) (lf 1368227)) (node (lf 8389107741) (lf 85222218645526) (lf 8389107741) (lf 8389107741)) (node (lf 6778560549) (lf 9076734915458884042774) (lf 6778560549) (lf 6778560549)) (lf 3490079)) (node (node (lf 95119232770189) (lf 9150593962542034059310) (lf 95119232770189) (lf 95119232770189)) (node (lf 127007083520135) (lf 12349300792) (lf 127007083520135) (lf 127007083520135)) (node (lf 132507057823917) (lf 9076843020541638803512) (lf 132507057823917) (lf 132507057823917)) (lf 3375473))) (node (node (node (lf 9597689991) (lf 963886874261880899) (lf 9597689991) (lf 9597689991)) (node (lf 93091568025198314593222676) (lf 9372026953419035902006) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 5704818709) (lf 891813890416492600) (lf 5704818709) (lf 5704818709)) (lf 136905641205941)) (node (node (lf 954862087519248530) (lf 9371846795140289593372) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 8120639541) (lf 9371954913417183887446) (lf 8120639541) (lf 8120639541)) (node (lf 2056395) (lf 1044936278150021176) (lf 2056395) (lf 2056395)) (lf 2072701)) (node (node (lf 1368103) (lf 9298167914032467279916) (lf 1368103) (lf 1368103)) (node (lf 4228309039) (lf 1130511268542185492) (lf 4228309039) (lf 4228309039)) (node (lf 7986798663) (lf 127554355527716) (lf 7986798663) (lf 7986798663)) (lf 3424565)) (node (node (lf 11142112670088899674150) (lf 7379562419573154644020) (lf 11142112670088899674150) (lf 11142112670088899674150)) (node (lf 7047094345) (lf 15838961772) (lf 7047094345) (lf 7047094345)) (node (lf 132507192090799) (lf 135253218738246) (lf 132507192090799) (lf 132507192090799)) (lf 3506557))) (node (node (node (lf 13422895236) (lf 1135030262339436640) (lf 13422895236) (lf 13422895236)) (node (lf 9002857885867424759956) (lf 9150548936441364922432) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 7986667591) (lf 1071984263790706792) (lf 7986667591) (lf 7986667591)) (lf 69826975162423)) (node (node (lf 466967) (lf 6715398563727063498796) (lf 466967) (lf 466967)) (node (lf 499763) (lf 9372081032898448162936) (lf 499763) (lf 499763)) (node (lf 14832803997) (lf 16375726196) (lf 14832803997) (lf 14832803997)) (lf 14093884496544902529086)) (node (node (lf 7046832167) (lf 9371756733043346669614) (lf 7046832167) (lf 7046832167)) (node (lf 1441187619047702576) (lf 1130531059885998102) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 8121098345) (lf 8560226090190170095654) (lf 8121098345) (lf 8121098345)) (lf 3293509)) (node (node (lf 8781442908838841073806) (lf 8855392017465150701620) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1044949476249731208) (lf 101164600328248) (lf 1044949476249731208) (lf 1044949476249731208)) (lf 62129856716849) (lf 1116978477548462108)))) (node (node (node (node (lf 1597573) (lf 1135006070465912884) (lf 1597573) (lf 1597573)) (node (lf 7583834161) (lf 7896071254737473241142) (lf 7583834161) (lf 7583834161)) (node (lf 7449747527) (lf 10067443734) (lf 7449747527) (lf 7449747527)) (lf 1085497268139327664)) (node (node (lf 11678113930) (lf 9150359765465805717532) (lf 11678113930) (lf 11678113930)) (node (lf 135802102669463) (lf 9298122893429356281928) (lf 135802102669463) (lf 135802102669463)) (node (lf 794711) (lf 101164465455116) (lf 794711) (lf 794711)) (lf 9372063017957968232630)) (node (node (lf 19193643030) (lf 9371765739143089799212) (lf 19193643030) (lf 19193643030)) (node (lf 2056363) (lf 127553751810152) (lf 2056363) (lf 2056363)) (node (lf 1892547) (lf 7674638250666331865110) (lf 1892547) (lf 1892547)) (lf 3375385)) (node (node (lf 24741897609229) (lf 7896161322331974303790) (lf 24741897609229) (lf 24741897609229)) (node (lf 97926681115941660810297348) (lf 1044931880975925296) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 9224444023324234301610) (lf 130853695766576) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3318163))) (node (node (node (lf 10000343173) (lf 1008911876090257472) (lf 10000343173) (lf 10000343173)) (node (lf 16308936883) (lf 9371900852629469298742) (lf 16308936883) (lf 16308936883)) (node (lf 16174948553) (lf 11141185574) (lf 16174948553) (lf 16174948553)) (lf 112434528969722038816768052)) (node (node (lf 5704491029) (lf 7896026204447548293148) (lf 5704491029) (lf 5704491029)) (node (lf 3825655861) (lf 9150593983432754987092) (lf 3825655861) (lf 3825655861)) (node (lf 1827037) (lf 11007016996) (lf 1827037) (lf 1827037)) (lf 136905708437736)) (node (node (lf 3557138469) (lf 8265096202707324796972) (lf 3557138469) (lf 3557138469)) (node (lf 16980123837) (lf 96767426281520) (lf 16980123837) (lf 16980123837)) (node (lf 15638241445) (lf 130851950936086) (lf 15638241445) (lf 15638241445)) (lf 3309861)) (node (node (lf 130304007577765) (lf 9298239972726016966702) (lf 130304007577765) (lf 130304007577765)) (node (lf 8486466154191170060422) (lf 13154345028) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16980484325) (lf 9076897063737167347768) (lf 16980484325) (lf 16980484325)) (lf 3195253))) (node (node (node (lf 10134610055) (lf 1135023662652096579) (lf 10134610055) (lf 10134610055)) (node (lf 99517816152213) (lf 7822320312737077985344) (lf 99517816152213) (lf 99517816152213)) (node (lf 134704470319301) (lf 1071957875511640120) (lf 134704470319301) (lf 134704470319301)) (lf 139104664330421)) (node (node (lf 450583) (lf 8855401011470265925660) (lf 450583) (lf 450583)) (node (lf 991289) (lf 9298276023513268551766) (lf 991289) (lf 991289)) (node (lf 6510321749) (lf 1107986672933322808) (lf 6510321749) (lf 6510321749)) (lf 14020088513050675216444)) (node (node (lf 100617059360903) (lf 9372026947921477763116) (lf 100617059360903) (lf 100617059360903)) (node (lf 8523341871) (lf 1130534358286712852) (lf 8523341871) (lf 8523341871)) (node (lf 16577798375) (lf 6789194543922755797030) (lf 16577798375) (lf 16577798375)) (lf 3359035)) (node (node (lf 97318524510351) (lf 9150449850652492824628) (lf 97318524510351) (lf 97318524510351)) (node (lf 128107132035271) (lf 16846323828) (lf 128107132035271) (lf 128107132035271)) (node (lf 140203773485231) (lf 9076897090125446414440) (lf 140203773485231) (lf 140203773485231)) (lf 3408255))) (node (node (node (lf 13624270987) (lf 1144037463741677664) (lf 13624270987) (lf 13624270987)) (node (lf 1499191) (lf 9150593972437638709312) (lf 1499191) (lf 1499191)) (node (lf 12618104419007622332438) (lf 16375677044) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 136905775538391)) (node (node (lf 1269907) (lf 8264925065921484406828) (lf 1269907) (lf 1269907)) (node (lf 1007679) (lf 137998642511892) (lf 1007679) (lf 1007679)) (node (lf 15101321431) (lf 6789194534027151147028) (lf 15101321431) (lf 15101321431)) (lf 1148555360443547838)) (node (node (lf 7046897701) (lf 8855256906177794457646) (lf 7046897701) (lf 7046897701)) (node (lf 12953575601) (lf 1130538756467507222) (lf 12953575601) (lf 12953575601)) (node (lf 136904835915977) (lf 134151559610406) (lf 136904835915977) (lf 136904835915977)) (lf 3293511)) (node (node (lf 1450033) (lf 8265105214304626065460) (lf 1450033) (lf 1450033)) (node (lf 15772246155) (lf 1163400) (lf 15772246155) (lf 15772246155)) (lf 13577312605488242360368) (lf 963864884029186092)))) (node (node (node (node (lf 1597575) (lf 954863182198366262) (lf 1597575) (lf 1597575)) (node (lf 132503030849709) (lf 9298023804341949300790) (lf 132503030849709) (lf 132503030849709)) (node (lf 183625824469062) (lf 882795696045457444) (lf 183625824469062) (lf 183625824469062)) (lf 16443662515)) (node (node (lf 18254266380) (lf 7379481341585722294300) (lf 18254266380) (lf 18254266380)) (node (lf 105015642742935) (lf 9150666034429723279432) (lf 105015642742935) (lf 105015642742935)) (node (lf 794709) (lf 675621317495668756) (lf 794709) (lf 794709)) (lf 2039929)) (node (node (lf 15033958556) (lf 8265006130714777223212) (lf 15033958556) (lf 15033958556)) (node (lf 4362575917) (lf 138005084962932) (lf 4362575917) (lf 4362575917)) (node (lf 1925283) (lf 8560117995003019984918) (lf 1925283) (lf 1925283)) (lf 3440925)) (node (node (lf 59926403915789) (lf 9298113871936450363438) (lf 59926403915789) (lf 59926403915789)) (node (lf 13490495621) (lf 1130511270958104632) (lf 13490495621) (lf 13490495621)) (node (lf 139104396091627) (lf 107764488110136) (lf 139104396091627) (lf 139104396091627)) (lf 3490145))) (node (node (node (lf 11074117765) (lf 1144019866924638272) (lf 11074117765) (lf 11074117765)) (node (lf 1482805) (lf 9298122883533751631926) (lf 1482805) (lf 1482805)) (node (lf 14430150867) (lf 936845488643768368) (lf 14430150867) (lf 14430150867)) (lf 136905641320629)) (node (node (lf 99516339626131) (lf 9371765730346996776988) (lf 99516339626131) (lf 99516339626131)) (node (lf 66524816023607) (lf 9298239993616737894484) (lf 66524816023607) (lf 66524816023607)) (node (lf 1810587) (lf 936839991488282662) (lf 1810587) (lf 1810587)) (lf 136905708339384)) (node (node (lf 99517413499013) (lf 9371900847131911159852) (lf 99517413499013) (lf 99517413499013)) (node (lf 12684992669) (lf 138004682358894) (lf 12684992669) (lf 12684992669)) (node (lf 16443547845) (lf 6789194542823244169252) (lf 16443547845) (lf 16443547845)) (lf 3391789)) (node (node (lf 6936768500368374268044) (lf 9372080992216517935150) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 4899528773) (lf 1130531063778312272) (lf 4899528773) (lf 4899528773)) (node (lf 9298240007368016167084) (lf 114362363281476) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 3449251))) (node (node (node (lf 13355901063) (lf 1117010363385823299) (lf 13355901063) (lf 13355901063)) (node (lf 134702859493557) (lf 9150485886046581620800) (lf 134702859493557) (lf 134702859493557)) (node (lf 121510330671253) (lf 936856483760046148) (lf 121510330671253) (lf 121510330671253)) (lf 9298276040563618382004)) (node (node (lf 118209782145171) (lf 8855446047466539712540) (lf 118209782145171) (lf 118209782145171)) (node (lf 136902151184565) (lf 9298240000213807661152) (lf 136902151184565) (lf 136902151184565)) (node (lf 6241820701) (lf 1044943974731415622) (lf 6241820701) (lf 6241820701)) (lf 1139548161054703804)) (node (node (lf 1035927981531652258) (lf 6715425586424339398702) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 17114341567) (lf 738675561106538518) (lf 17114341567) (lf 17114341567)) (node (lf 16040911047) (lf 8707655927592038826022) (lf 16040911047) (lf 16040911047)) (lf 3375425)) (node (node (lf 131403519221927) (lf 7896107282434980642868) (lf 131403519221927) (lf 131403519221927)) (node (lf 114912455598217) (lf 792710509358350348) (lf 114912455598217) (lf 114912455598217)) (lf 1144046262788374702) (lf 3539327))) (node (node (node (lf 3020136461) (lf 1135043453861691459) (lf 3020136461) (lf 3020136461)) (node (lf 93696104730989123407855638) (lf 9372026958916594040896) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 135804116066455) (lf 9530605580) (lf 135804116066455) (lf 135804116066455)) (lf 140204444672183)) (node (node (lf 1279072873654419468) (lf 9371729710346070769708) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 1548467) (lf 91269868093478) (lf 1548467) (lf 1548467)) (node (lf 1843297) (lf 114359142055956) (lf 1843297) (lf 1843297)) (lf 3318163)) (node (node (lf 1400875) (lf 7379562416274619760686) (lf 1400875) (lf 1400875)) (node (lf 869299194305118384) (lf 828752501791981604) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 136905372803273) (lf 7674728336952530599984) (lf 136905372803273) (lf 136905372803273)) (lf 3457359)) (node (node (lf 4362477615) (lf 9371909858729212428340) (lf 4362477615) (lf 4362477615)) (node (lf 13624713357) (lf 792714907404861460) (lf 13624713357) (lf 13624713357)) (lf 132507192074449) (lf 1144008871808360492)))) (node (node (node (node (lf 1597587) (lf 1080963977066709046) (lf 1597587) (lf 1597587)) (node (lf 131953275027628) (lf 8265042165009354391606) (lf 131953275027628) (lf 131953275027628)) (node (lf 663625) (lf 11006967844) (lf 663625) (lf 663625)) (lf 2007157)) (node (node (lf 10134659219) (lf 9150368772665060474908) (lf 10134659219) (lf 10134659219)) (node (lf 9076653869361651925158) (lf 9372062992111659581512) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 794697) (lf 828744804338171926) (lf 794697) (lf 794697)) (lf 8121131113)) (node (node (lf 319523) (lf 7822320301741961707564) (lf 319523) (lf 319523)) (node (lf 4094074909) (lf 2056328) (lf 4094074909) (lf 4094074909)) (node (lf 7852597349) (lf 9076680872263355498518) (lf 7852597349) (lf 7852597349)) (lf 3359007)) (node (node (lf 90673421238059478307651596) (lf 9150548926545760272430) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 5839069255) (lf 1130531062167699512) (lf 5839069255) (lf 5839069255)) (node (lf 139104127639725) (lf 108863999754296) (lf 139104127639725) (lf 139104127639725)) (lf 3342691))) (node (node (node (lf 13221798021) (lf 1080973869248479299) (lf 13221798021) (lf 13221798021)) (node (lf 64324987297813) (lf 9298167919530025418806) (lf 64324987297813) (lf 64324987297813)) (node (lf 14430134419) (lf 1098975075229401136) (lf 14430134419) (lf 14430134419)) (lf 139104933028069)) (node (node (lf 117110136348821) (lf 8265042150715703230492) (lf 117110136348821) (lf 117110136348821)) (node (lf 4362543157) (lf 9372081013107238862932) (lf 4362543157) (lf 4362543157)) (node (lf 1826971) (lf 891809492772634672) (lf 1826971) (lf 1826971)) (lf 2072827)) (node (node (lf 1026919682631049378) (lf 9298122878036193493036) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 4362592311) (lf 1130494775867523092) (lf 4362592311) (lf 4362592311)) (node (lf 1892455) (lf 107763145932836) (lf 1892455) (lf 1892455)) (lf 3457327)) (node (node (lf 8707709974640019669132) (lf 8264961099116549947444) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 7047028807) (lf 13959913552) (lf 7047028807) (lf 7047028807)) (node (lf 69826572574767) (lf 114362497499206) (lf 69826572574767) (lf 69826572574767)) (lf 3391869))) (node (node (node (lf 109960357789828) (lf 1080987063388209219) (lf 109960357789828) (lf 109960357789828)) (node (lf 103915996881045) (lf 8855392024062220468288) (lf 103915996881045) (lf 103915996881045)) (node (lf 1098999269653364884) (lf 1044943974328762438) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 2023543)) (node (node (lf 117659959222418) (lf 9298275991627431346204) (lf 117659959222418) (lf 117659959222418)) (node (lf 136351858475188) (lf 9372081019704308629600) (lf 136351858475188) (lf 136351858475188)) (node (lf 16980386013) (lf 1099005861957632104) (lf 16980386013) (lf 16980386013)) (lf 2089087)) (node (node (lf 3288653861) (lf 8264952088618760306734) (lf 3288653861) (lf 3288653861)) (node (lf 1581121) (lf 1130500273559961622) (lf 1581121) (lf 1581121)) (node (lf 15503777959) (lf 101166210285606) (lf 15503777959) (lf 15503777959)) (lf 3547567)) (node (node (lf 131403384938639) (lf 9298059832039456702516) (lf 131403384938639) (lf 131403384938639)) (node (lf 936859236700815496) (lf 82472902656022) (lf 936859236700815496) (lf 936859236700815496)) (lf 62129856946281) (lf 954848888547205148))) (node (node (node (lf 95118293049477) (lf 6641602571436743295004) (lf 95118293049477) (lf 95118293049477)) (node (lf 101717107957927) (lf 8265096218100487585864) (lf 101717107957927) (lf 101717107957927)) (node (lf 1108003719927611542) (lf 8559964867118130970636) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 140204310421719)) (node (node (lf 10537312397) (lf 8855247897879028072492) (lf 10537312397) (lf 10537312397)) (node (lf 1564851) (lf 101165472743480) (lf 1564851) (lf 1564851)) (node (lf 123709958095056) (lf 6125057705276382412822) (lf 123709958095056) (lf 123709958095056)) (lf 3482023)) (node (node (lf 11745468587) (lf 9150449847353957941294) (lf 11745468587) (lf 11745468587)) (node (lf 680003) (lf 1130504672680280102) (lf 680003) (lf 680003)) (node (lf 1117020816129425608) (lf 8707755012281399296048) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3424599)) (node (node (lf 7583703087) (lf 9371954894725486215220) (lf 7583703087) (lf 7583703087)) (node (lf 15906611397) (lf 9933226004) (lf 15906611397) (lf 15906611397)) (lf 132507057856689) (lf 1008913530592428078))))) (node (node (node (node (node (lf 1138821) (lf 1008905279020490804) (lf 1138821) (lf 1138821)) (node (lf 62126769446957) (lf 9372062981116543303732) (lf 62126769446957) (lf 62126769446957)) (node (lf 1062970472298791052) (lf 936831194992607254) (lf 1062970472298791052) (lf 1062970472298791052)) (lf 8892402629997261095088)) (node (node (lf 95667109314694) (lf 7895981168451274506268) (lf 95667109314694) (lf 95667109314694)) (node (lf 135802505339063) (lf 8265105225299742343240) (lf 135802505339063) (lf 135802505339063)) (node (lf 712789) (lf 9002803818478277361676) (lf 712789) (lf 712789)) (lf 135805189939383)) (node (node (lf 2342934) (lf 8264961094718503436332) (lf 2342934) (lf 2342934)) (node (lf 1466523) (lf 138001997955142) (lf 1466523) (lf 1466523)) (node (lf 1990885) (lf 6789149499130388987926) (lf 1990885) (lf 1990885)) (lf 3408145)) (node (node (lf 8633859947400709554314) (lf 9150485876150976970798) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1613893) (lf 828759098861748272) (lf 1613893) (lf 1613893)) (node (lf 15906726059) (lf 114361021104176) (lf 15906726059) (lf 15906726059)) (lf 3473755))) (node (node (node (lf 4630683653) (lf 900825483422752832) (lf 4630683653) (lf 4630683653)) (node (lf 3691421747) (lf 8265096208204882935862) (lf 3691421747) (lf 3691421747)) (node (lf 7583965257) (lf 1044926382142717990) (lf 7583965257) (lf 7583965257)) (lf 68727329300533)) (node (node (lf 1220629) (lf 8855247889082935050268) (lf 1220629) (lf 1220629)) (node (lf 1515577) (lf 9298122900026426048596) (lf 1515577) (lf 1515577)) (node (lf 761931) (lf 10067492886) (lf 761931) (lf 761931)) (lf 136905775554745)) (node (node (lf 1400995) (lf 9298059827641410191404) (lf 1400995) (lf 1400995)) (node (lf 12953559221) (lf 137999716302884) (lf 12953559221) (lf 12953559221)) (node (lf 15906709733) (lf 114359276273686) (lf 15906709733) (lf 15906709733)) (lf 3522847)) (node (node (lf 130303739125925) (lf 9298167915131978907694) (lf 130303739125925) (lf 130303739125925)) (node (lf 1035945575462789314) (lf 16845832248) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 16980517101) (lf 127555697705016) (lf 16980517101) (lf 16980517101)) (lf 3408241))) (node (node (node (lf 10134560903) (lf 1008922871206674499) (lf 10134560903) (lf 10134560903)) (node (lf 101716973740197) (lf 9298276005921082507318) (lf 101716973740197) (lf 101716973740197)) (node (lf 7852433429) (lf 936849886690279480) (lf 7852433429) (lf 7852433429)) (lf 136905641074869)) (node (node (lf 954862087049461892) (lf 7896161312436369653788) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 532537) (lf 9150666042126304673878) (lf 532537) (lf 532537)) (node (lf 1663131) (lf 1062950676659535928) (lf 1663131) (lf 1663131)) (lf 68727329366109)) (node (node (lf 3691372583) (lf 9371954890327439704108) (lf 3691372583) (lf 3691372583)) (node (lf 516151) (lf 1130517865612050452) (lf 516151) (lf 516151)) (node (lf 7986798631) (lf 129753378816036) (lf 7986798631) (lf 7986798631)) (lf 3522869)) (node (node (lf 11142328850567662002218) (lf 7896071253637961613364) (lf 11142328850567662002218) (lf 11142328850567662002218)) (node (lf 114912455614661) (lf 16846258284) (lf 114912455614661) (lf 114912455614661)) (node (lf 140203907735783) (lf 127557308317776) (lf 140203907735783) (lf 140203907735783)) (lf 3539325))) (node (node (node (lf 9597722763) (lf 1135030259721961539) (lf 9597722763) (lf 9597722763)) (node (lf 9002839869819446395028) (lf 9298122889031309770816) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 5839052823) (lf 1108013060809736296) (lf 5839052823) (lf 5839052823)) (lf 69826975031351)) (node (node (lf 466965) (lf 7084333445201925619756) (lf 466965) (lf 466965)) (node (lf 499755) (lf 85221547507724) (lf 499755) (lf 499755)) (node (lf 2072797) (lf 6493929535256949604372) (lf 2072797) (lf 2072797)) (lf 140204310388959)) (node (node (lf 7046897703) (lf 7379517380278345973806) (lf 7046897703) (lf 7046897703)) (node (lf 1441187619047669808) (lf 1130533258909286422) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 108807751488355205487820872) (lf 114360350015526) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (lf 3162439)) (node (node (lf 8781505959783715651726) (lf 9150539922645040398388) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1663051) (lf 114358739861584) (lf 1663051) (lf 1663051)) (lf 62129722695729) (lf 1134992876326379548)))) (node (node (node (node (lf 1138823) (lf 1144013269854871604) (lf 1138823) (lf 1138823)) (node (lf 925745) (lf 8265006136212335362102) (lf 925745) (lf 925745)) (node (lf 1504262754050588742) (lf 747687707224096804) (lf 1504262754050588742) (lf 1504262754050588742)) (lf 7986913395)) (node (node (lf 11678113926) (lf 9297933718055750565916) (lf 11678113926) (lf 11678113926)) (node (lf 100617327796375) (lf 9371909869724328706120) (lf 100617327796375) (lf 100617327796375)) (node (lf 712777) (lf 107761535320076) (lf 712777) (lf 712777)) (lf 9150697582724241866934)) (node (node (lf 15101075613) (lf 7379562415175108132908) (lf 15101075613) (lf 15101075613)) (node (lf 9224227824150015983770) (lf 138004279656552) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1892515) (lf 8560081966206000955414) (lf 1892515) (lf 1892515)) (lf 3424537)) (node (node (lf 59926403964941) (lf 8265096203806836424750) (lf 59926403964941) (lf 59926403964941)) (node (lf 11953940565910645915652) (lf 1130537658700693552) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1941613) (lf 134152230699056) (lf 1941613) (lf 1941613)) (lf 3375457))) (node (node (node (lf 11074084997) (lf 1080969471201927232) (lf 11074084997) (lf 11074084997)) (node (lf 12282388627) (lf 8265105215404137693238) (lf 12282388627) (lf 12282388627)) (node (lf 16175079633) (lf 828759097586679856) (lf 16175079633) (lf 16175079633)) (lf 112434676557187076642734132)) (node (node (lf 3556941829) (lf 8855256896282189807644) (lf 3556941829) (lf 3556941829)) (node (lf 66524279136309) (lf 9298167936022699835476) (lf 66524279136309) (lf 66524279136309)) (node (lf 1810643) (lf 792724803412164646) (lf 1810643) (lf 1810643)) (lf 1121531563521933496)) (node (node (lf 3020201989) (lf 8855392013067104190508) (lf 3020201989) (lf 3020201989)) (node (lf 12685058221) (lf 138000521609264) (lf 12685058221) (lf 12685058221)) (node (lf 16443613413) (lf 6494001601647080685604) (lf 16443613413) (lf 16443613413)) (lf 3326247)) (node (node (lf 130304007577741) (lf 9372026949020989390894) (lf 130304007577741) (lf 130304007577741)) (node (lf 1035945575395639430) (lf 16845930564) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 139104127590573) (lf 134152767569976) (lf 139104127590573) (lf 139104127590573)) (lf 3277173))) (node (node (node (lf 11208351879) (lf 1144030862041055299) (lf 11208351879) (lf 11208351879)) (node (lf 134702322573461) (lf 7896107289032050409536) (lf 134702322573461) (lf 134702322573461)) (node (lf 117112149942421) (lf 1098979473275912248) (lf 117112149942421) (lf 117112149942421)) (lf 134705544077493)) (node (node (lf 712727) (lf 9150548916650155622428) (lf 712727) (lf 712727)) (node (lf 106115288719541) (lf 9372062999808240975958) (lf 106115288719541) (lf 106115288719541)) (node (lf 8389402717) (lf 12349194296) (lf 8389402717) (lf 8389402717)) (lf 14020088513050138345532)) (node (node (lf 127005875364007) (lf 9298276000423524368428) (lf 127005875364007) (lf 127005875364007)) (node (lf 1040447) (lf 1130537656821645332) (lf 1040447) (lf 1040447)) (node (lf 15638257863) (lf 7231916401692590342182) (lf 15638257863) (lf 15638257863)) (lf 3391803)) (node (node (lf 131403519221931) (lf 9298023803242437673012) (lf 131403519221931) (lf 131403519221931)) (node (lf 114912455614601) (lf 78074721927180) (lf 114912455614601) (lf 114912455614601)) (node (lf 140203773452463) (lf 135255500439656) (lf 140203773452463) (lf 140203773452463)) (lf 3441023))) (node (node (node (lf 13624500363) (lf 1117024657037197379) (lf 13624500363) (lf 13624500363)) (node (lf 31339772796967) (lf 9298167925027583557696) (lf 31339772796967) (lf 31339772796967)) (node (lf 135804116164807) (lf 16509894774) (lf 135804116164807) (lf 135804116164807)) (lf 136905775538359)) (node (node (lf 1269899) (lf 8855220876281263800364) (lf 1269899) (lf 1269899)) (node (lf 417835) (lf 85222218596374) (lf 417835) (lf 417835)) (node (lf 17114603743) (lf 96766955749396) (lf 17114603743) (lf 17114603743)) (lf 1148555359906676926)) (node (node (lf 7046897713) (lf 9150404811357684154414) (lf 7046897713) (lf 7046897713)) (node (lf 12953559225) (lf 10403102742) (lf 12953559225) (lf 12953559225)) (node (lf 136905372803301) (lf 7231952435987167510576) (lf 136905372803301) (lf 136905372803301)) (lf 3342663)) (node (node (lf 35737416622125) (lf 8855401024664405458996) (lf 35737416622125) (lf 35737416622125)) (node (lf 14027415749) (lf 675621317093015572) (lf 14027415749) (lf 14027415749)) (lf 13577312604388730732592) (lf 1008900885470511148)))) (node (node (node (node (lf 1204363) (lf 963870381587324982) (lf 1204363) (lf 1204363)) (node (lf 132504104607919) (lf 9371810780636921724982) (lf 132504104607919) (lf 132504104607919)) (node (lf 183625824419910) (lf 1044925282631090212) (lf 183625824419910) (lf 183625824419910)) (lf 16577880275)) (node (node (lf 149538950479884) (lf 7822203199355556839452) (lf 149538950479884) (lf 149538950479884)) (node (lf 135802505322663) (lf 9298239987019668127816) (lf 135802505322663) (lf 135802505322663)) (node (lf 696393) (lf 1071938084704993300) (lf 696393) (lf 696393)) (lf 8121147509)) (node (node (lf 1835200) (lf 8855301941074556616748) (lf 1835200) (lf 1835200)) (node (lf 4362575901) (lf 135250333204598) (lf 4362575901) (lf 4362575901)) (node (lf 8929278100447367282850) (lf 9076626829067826954262) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3473693)) (node (node (lf 90671650296583557193433100) (lf 9371900848231422787630) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 15369674949) (lf 1130512370469748792) (lf 15369674949) (lf 15369674949)) (node (lf 16175177963) (lf 8560181064089500958776) (lf 16175177963) (lf 16175177963)) (lf 3514795))) (node (node (node (lf 13221601413) (lf 954873077803057219) (lf 13221601413) (lf 13221601413)) (node (lf 64324987412501) (lf 9371909859828724056118) (lf 64324987412501) (lf 64324987412501)) (node (lf 16309199059) (lf 1044931879700856880) (lf 16309199059) (lf 16309199059)) (lf 139104664576213)) (node (node (lf 117108525670547) (lf 7379562406379015110684) (lf 117108525670547) (lf 117108525670547)) (node (lf 466999) (lf 9372026969911710318676) (lf 466999) (lf 466999)) (node (lf 1827027) (lf 1071947980309643302) (lf 1827027) (lf 1827027)) (lf 136905574121656)) (node (node (lf 125906229502117) (lf 8265105209906579554348) (lf 125906229502117) (lf 125906229502117)) (node (lf 16980091053) (lf 1269902) (lf 16980091053) (lf 16980091053)) (node (lf 16443547813) (lf 96768029491236) (lf 16443547813) (lf 16443547813)) (lf 3457325)) (node (node (lf 8707709976289488486564) (lf 7084369478396991160372) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 57729259987013) (lf 1130534362313244752) (lf 57729259987013) (lf 57729259987013)) (node (lf 1957999) (lf 127556503011396) (lf 1957999) (lf 1957999)) (lf 3187075))) (node (node (node (lf 13356032135) (lf 1135024762163740739) (lf 13356032135) (lf 13356032135)) (node (lf 101716973625493) (lf 9298059838636526469184) (lf 101716973625493) (lf 101716973625493)) (node (lf 134704470204565) (lf 1044942874817134660) (lf 134704470204565) (lf 134704470204565)) (lf 9150688575524852891828)) (node (node (lf 118209782145159) (lf 9298167905236374257692) (lf 118209782145159) (lf 118209782145159)) (node (lf 105565532897460) (lf 9372026976508780085344) (lf 105565532897460) (lf 105565532897460)) (node (lf 8389369885) (lf 13288718406) (lf 8389369885) (lf 8389369885)) (lf 1139548161054572732)) (node (node (lf 1035923583015338118) (lf 7084360467899201519662) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 12819292335) (lf 747682760361295894) (lf 12819292335) (lf 12819292335)) (node (lf 16040911015) (lf 8781442903887011250214) (lf 16040911015) (lf 16040911015)) (lf 3408193)) (node (node (lf 105015240155279) (lf 8265042163909842763828) (lf 105015240155279) (lf 105015240155279)) (node (lf 128106595131529) (lf 828739306377379852) (lf 128106595131529) (lf 128106595131529)) (lf 1144046262788341934) (lf 819740898585133084))) (node (node (node (lf 95118293049483) (lf 1144050653250650179) (lf 95118293049483) (lf 95118293049483)) (node (lf 93696104703966975552176150) (lf 9372062987713613070400) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1108007568553951430) (lf 81373255860236) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 136905775440087)) (node (node (lf 1279072875734867988) (lf 7379508371979579588652) (lf 1279072875734867988) (lf 1279072875734867988)) (node (lf 1548459) (lf 137999850471462) (lf 1548459) (lf 1548459)) (node (lf 193520556802128) (lf 127553281785876) (lf 193520556802128) (lf 193520556802128)) (lf 3326211)) (node (node (lf 3154485291) (lf 7896071250339426730030) (lf 3154485291) (lf 3154485291)) (node (lf 565315) (lf 1044925283906158628) (lf 565315) (lf 565315)) (node (lf 9150666052579048063176) (lf 8707746005082144538672) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3539279)) (node (node (lf 401455) (lf 8855446060660679245876) (lf 401455) (lf 401455)) (node (lf 15906513093) (lf 828743704423890964) (lf 15906513093) (lf 15906513093)) (lf 132507192074417) (lf 963865983540813870)))) (node (node (node (node (lf 7158066364012550996100) (lf 1080963973643788342) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1080969475564880044) (lf 8855337975369133785142) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 7584096337) (lf 792724803009511462) (lf 7584096337) (lf 7584096337)) (lf 68727329415221)) (node (node (lf 12013707411) (lf 9297942725255005323292) (lf 12013707411) (lf 12013707411)) (node (lf 9076653869361651925142) (lf 9372081006510169096264) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 991329) (lf 891795199121473558) (lf 991329) (lf 991329)) (lf 66528306077753)) (node (node (lf 352291) (lf 7896107278036934131756) (lf 352291) (lf 352291)) (node (lf 8389107765) (lf 1130484879725854732) (lf 8389107765) (lf 8389107765)) (node (lf 7047258181) (lf 107762206408726) (lf 7047258181) (lf 7047258181)) (lf 3408159)) (node (node (lf 90673421238059478307602444) (lf 9298122879135705120814) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 98531217821732469624815622) (lf 1130533261190987832) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15906726061) (lf 9076734934150581715000) (lf 15906726061) (lf 15906726061)) (lf 3211625))) (node (node (node (lf 1105927) (lf 1117002666804314179) (lf 1105927) (lf 1105927)) (node (lf 93089501971846011145191444) (lf 9371954895824997842998) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 8929188018558074372242) (lf 1107982274484158512) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 139104933028053)) (node (node (lf 117110136283269) (lf 8855337961075482624028) (lf 117110136283269) (lf 117110136283269)) (node (lf 66524816023605) (lf 8855446079352376918102) (lf 66524816023605) (lf 66524816023605)) (node (lf 1728715) (lf 1044931880103510064) (lf 1728715) (lf 1728715)) (lf 2089211)) (node (node (lf 1026915284114751620) (lf 9371909854331165917228) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 4362592303) (lf 1130500273425743892) (lf 4362592303) (lf 4362592303)) (node (lf 7449944167) (lf 8560181053094384680996) (lf 7449944167) (lf 7449944167)) (lf 3506479)) (node (node (lf 8707709976289488437388) (lf 8855256909476329340980) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 5436416069) (lf 16846028880) (lf 5436416069) (lf 5436416069)) (node (lf 7584210991) (lf 127556637229126) (lf 7584210991) (lf 7584210991)) (lf 3416479))) (node (node (node (lf 109960357789828) (lf 1080987068958376032) (lf 109960357789828) (lf 109960357789828)) (node (lf 134702322458773) (lf 9150539929242110165056) (lf 134702322458773) (lf 134702322458773)) (node (lf 1098995421161226388) (lf 13288669254) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 69827109511255)) (node (node (lf 963870385950048390) (lf 9372062967922403770396) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 136352328261814) (lf 9298276037806919712880) (lf 136352328261814) (lf 136352328261814)) (node (lf 15101304989) (lf 15570419816) (lf 15101304989) (lf 15101304989)) (lf 1720444884832141422)) (node (node (lf 3825524773) (lf 8855247898978539700270) (lf 3825524773) (lf 3825524773)) (node (lf 11806208975238779568176) (lf 828747553654112278) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 9076870068535266164902) (lf 107763280150566) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3178821)) (node (node (lf 131404458745999) (lf 9371846808334429126708) (lf 131404458745999) (lf 131404458745999)) (node (lf 8560226109437932765320) (lf 90169484050468) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 62129856946257) (lf 963856087936163868))) (node (node (node (lf 10537246853) (lf 6715389547731715719196) (lf 10537246853) (lf 10537246853)) (node (lf 101717107957911) (lf 8855392028460266979400) (lf 101717107957911) (lf 101717107957911)) (node (lf 1108007568553853078) (lf 9076473701182937939980) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 140204310421687)) (node (node (lf 14832345237) (lf 9150395803058917769260) (lf 14832345237) (lf 14832345237)) (node (lf 1564843) (lf 138001058431032) (lf 1564843) (lf 1564843)) (node (lf 942181) (lf 6493992586751244533782) (lf 942181) (lf 942181)) (lf 3514795)) (node (node (lf 11611234443) (lf 9371810776238875213870) (lf 11611234443) (lf 11611234443)) (node (lf 1614019) (lf 1130511269750145062) (lf 1614019) (lf 1614019)) (node (lf 1117024664621465800) (lf 9002902917461288992816) (lf 1117024664621465800) (lf 1117024664621465800)) (lf 3539287)) (node (node (lf 4362477613) (lf 9150666023434607001652) (lf 4362477613) (lf 4362477613)) (node (lf 15906414733) (lf 738672811387944982) (lf 15906414733) (lf 15906414733)) (lf 132507057660081) (lf 1135002771931029550))))) (node (node (node (node (node (lf 1204357) (lf 1080962874132160564) (lf 1204357) (lf 1204357)) (node (lf 7583703085) (lf 9372080995515052818484) (lf 7583703085) (lf 7583703085)) (node (lf 1062970471896088716) (lf 1044917586049695766) (lf 1062970471896088716) (lf 1062970471896088716)) (lf 1085498367919390896)) (node (node (lf 9597698182) (lf 8264916049926136627228) (lf 9597698182) (lf 9597698182)) (node (lf 101717107859607) (lf 8855401035659521736776) (lf 101717107859607) (lf 101717107859607)) (node (lf 6510272585) (lf 96766418878476) (lf 6510272585) (lf 6510272585)) (lf 9372063017957968363734)) (node (node (lf 19193643030) (lf 8855256905078282829868) (lf 19193643030) (lf 19193643030)) (node (lf 2056371) (lf 114359612276816) (lf 2056371) (lf 2056371)) (node (lf 1925351) (lf 8560036930209727168534) (lf 1925351) (lf 1925351)) (lf 3457297)) (node (node (lf 1417261) (lf 9298059828740921819182) (lf 1417261) (lf 1417261)) (node (lf 11953940565910847266882) (lf 1130504673351368752) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 16040943819) (lf 127555160834096) (lf 16040943819) (lf 16040943819)) (lf 3490139))) (node (node (node (lf 4630814725) (lf 954868679756505152) (lf 4630814725) (lf 4630814725)) (node (lf 12282405043) (lf 8855392018564662329398) (lf 12282405043) (lf 12282405043)) (node (lf 7584096337) (lf 1071947979906990118) (lf 7584096337) (lf 7584096337)) (lf 68727329169461)) (node (node (lf 3556941843) (lf 9297969746852769595420) (lf 3556941843) (lf 3556941843)) (node (lf 35737953558581) (lf 9371909876321398472788) (lf 35737953558581) (lf 35737953558581)) (node (lf 680011) (lf 792723703900536868) (lf 680011) (lf 680011)) (lf 136905775456441)) (node (node (lf 1466531) (lf 9371846803936382615596) (lf 1466531) (lf 1466531)) (node (lf 12953559213) (lf 91269868142630) (lf 12953559213) (lf 12953559213)) (node (lf 16443580645) (lf 127553416003606) (lf 16443580645) (lf 16443580645)) (lf 3195173)) (node (node (lf 103915728511141) (lf 9371954891426951331886) (lf 103915728511141) (lf 103915728511141)) (node (lf 963880284776317062) (lf 1130537660042870852) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 139104396091565) (lf 129754720993336) (lf 139104396091565) (lf 139104396091565)) (lf 3482023))) (node (node (node (lf 11208302727) (lf 1080980466318344259) (lf 11208302727) (lf 11208302727)) (node (lf 101716973740181) (lf 9372062982216054931510) (lf 101716973740181) (lf 101716973740181)) (node (lf 64327135043605) (lf 1044936277747367992) (lf 64327135043605) (lf 64327135043605)) (lf 139104664461525)) (node (node (lf 954862087519248516) (lf 8855392004271011168284) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 8120705081) (lf 9298239994716249522262) (lf 8120705081) (lf 8120705081)) (node (lf 9224371956932425629850) (lf 1071957875914293304) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 14020088513050675347548)) (node (node (lf 3691307015) (lf 9150666019036560490540) (lf 3691307015) (lf 3691307015)) (node (lf 8523341879) (lf 1130531059751780372) (lf 8523341879) (lf 8523341879)) (node (lf 6912794663) (lf 130852890460196) (lf 6912794663) (lf 6912794663)) (lf 3359031)) (node (node (lf 11142328850567662002214) (lf 8265006135112823734324) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 128106595147973) (lf 1130537662861443182) (lf 128106595147973) (lf 128106595147973)) (node (lf 132507192058031) (lf 134154378182736) (lf 132507192058031) (lf 132507192058031)) (lf 3359103))) (node (node (node (lf 11476770955) (lf 1135030264486920288) (lf 11476770955) (lf 11476770955)) (node (lf 9002857884217955877012) (lf 9371909865326282195008) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 7986667543) (lf 15570370664) (lf 7986667543) (lf 7986667543)) (lf 113038991888536552793096246)) (node (node (lf 153935386165268) (lf 7822203208151649861676) (lf 153935386165268) (lf 153935386165268)) (node (lf 516147) (lf 10403037320) (lf 516147) (lf 516147)) (node (lf 1810589) (lf 90169885884436) (lf 1810589) (lf 1810589)) (lf 1148555360443678942)) (node (node (lf 3825606693) (lf 7896026214343152943150) (lf 3825606693) (lf 3825606693)) (node (lf 1441187618913452080) (lf 1130534358420930582) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 136905372803303) (lf 127554489745446) (lf 136905372803303) (lf 136905372803303)) (lf 3211591)) (node (node (lf 8781505959783715618958) (lf 9298113875234985246772) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1925323) (lf 127552879394920) (lf 1925323) (lf 1925323)) (lf 62129722499121) (lf 1144000075715338268)))) (node (node (node (node (lf 1204359) (lf 864791188510081078) (lf 1204359) (lf 1204359)) (node (lf 7583834161) (lf 8855301946572114755638) (lf 7583834161) (lf 7583834161)) (node (lf 183623811153990) (lf 792723703497883684) (lf 183623811153990) (lf 183623811153990)) (lf 16577896691)) (node (node (lf 5436219405) (lf 9371720694350722990108) (lf 5436219405) (lf 5436219405)) (node (lf 135801968418983) (lf 9150593976835685220424) (lf 135801968418983) (lf 135801968418983)) (node (lf 991319) (lf 8560181039900245147660) (lf 991319) (lf 991319)) (lf 9372063017957162926262)) (node (node (lf 1573020) (lf 7822284272944942678060) (lf 1573020) (lf 1573020)) (node (lf 1548349) (lf 138004548092012) (lf 1548349) (lf 1548349)) (node (lf 1990891) (lf 96767089967126) (lf 1990891) (lf 1990891)) (lf 3375389)) (node (node (lf 59926672416805) (lf 8855392014166615818286) (lf 59926672416805) (lf 59926672416805)) (node (lf 14295834821) (lf 11812429872) (lf 14295834821) (lf 14295834821)) (node (lf 68727060930667) (lf 135251742343216) (lf 68727060930667) (lf 68727060930667)) (lf 3408225))) (node (node (node (lf 13221568645) (lf 1116998268757762112) (lf 13221568645) (lf 13221568645)) (node (lf 16308953267) (lf 8855401025763917086774) (lf 16308953267) (lf 16308953267)) (node (lf 132506252353737) (lf 882802293115224112) (lf 132506252353737) (lf 132506252353737)) (lf 139104933028083)) (node (node (lf 5704687637) (lf 9150404801462079504412) (lf 5704687637) (lf 5704687637)) (node (lf 4362543159) (lf 9371954912317672259668) (lf 4362543159) (lf 4362543159)) (node (lf 1810635) (lf 828753600431194150) (lf 1810635) (lf 1810635)) (lf 136905708437688)) (node (node (lf 3557072901) (lf 9150539918246993887276) (lf 3557072901) (lf 3557072901)) (node (lf 12685058205) (lf 138001998004294) (lf 12685058205) (lf 12685058205)) (node (lf 15906676933) (lf 7305658340891777351716) (lf 15906676933) (lf 15906676933)) (lf 3457321)) (node (node (lf 130304812884133) (lf 9298276001523035996206) (lf 130304812884133) (lf 130304812884133)) (node (lf 1646665) (lf 1130517868967493702) (lf 1646665) (lf 1646665)) (node (lf 15906676909) (lf 9076689904751377694788) (lf 15906676909) (lf 15906676909)) (lf 3309941))) (node (node (node (lf 13355835527) (lf 1008923970718318659) (lf 13355835527) (lf 13355835527)) (node (lf 103916265447589) (lf 8265042170506912530496) (lf 103916265447589) (lf 103916265447589)) (node (lf 134704470319253) (lf 12349145144) (lf 134704470319253) (lf 134704470319253)) (lf 9298276040563618513108)) (node (node (lf 5838921751) (lf 9298122869240100470812) (lf 5838921751) (lf 5838921751)) (node (lf 136901614297269) (lf 9372081014206750490710) (lf 136901614297269) (lf 136901614297269)) (node (lf 6510321693) (lf 13154500676) (lf 6510321693) (lf 6510321693)) (lf 114852565098911132447113276)) (node (node (lf 127005338427527) (lf 9372062976718496792620) (lf 127005338427527) (lf 127005338427527)) (node (lf 12953575607) (lf 9933119508) (lf 12953575607) (lf 12953575607)) (node (lf 15638257831) (lf 7305703377987562766374) (lf 15638257831) (lf 15638257831)) (lf 3506491)) (node (node (lf 105015240155303) (lf 9371810779537410097204) (lf 105015240155303) (lf 105015240155303)) (node (lf 128106595147913) (lf 675616919046504460) (lf 128106595147913) (lf 128106595147913)) (node (lf 1144046262788374758) (lf 134156391448686) (lf 1144046262788374758) (lf 1144046262788374758)) (lf 3473791))) (node (node (node (lf 7453250302387237781643) (lf 1135039055815114819) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 65424633159703) (lf 9371954901322555981888) (lf 65424633159703) (lf 65424633159703)) (node (lf 118211661586583) (lf 675618018826567692) (lf 118211661586583) (lf 118211661586583)) (lf 140204444672231)) (node (node (lf 1286173) (lf 9150368781461153497132) (lf 1286173) (lf 1286173)) (node (lf 11585104751533025017898) (lf 90170356465700) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 17114587351) (lf 7305739396888977145876) (lf 17114587351) (lf 17114587351)) (lf 9408965512754617893054)) (node (node (lf 1333122668064800806) (lf 9297978763947629002798) (lf 1333122668064800806) (lf 1333122668064800806)) (node (lf 12953559217) (lf 747687708499165220) (lf 12953559217) (lf 12953559217)) (node (lf 132506789388489) (lf 8707691961886615994416) (lf 132506789388489) (lf 132506789388489)) (lf 3359055)) (node (node (lf 3288719405) (lf 9150548929844295155764) (lf 3288719405) (lf 3288719405)) (node (lf 15906513099) (lf 738671711876317204) (lf 15906513099) (lf 15906513099)) (lf 132507192107241) (lf 1008900880973979692)))) (node (node (node (node (lf 1335435) (lf 1008906378532118582) (lf 1335435) (lf 1335435)) (node (lf 132504104607917) (lf 7822320307239519846454) (lf 132504104607917) (lf 132504104607917)) (node (lf 1712209) (lf 1071946880395362340) (lf 1712209) (lf 1712209)) (lf 16577880243)) (node (node (lf 18254266416) (lf 7895990175650529263644) (lf 18254266416) (lf 18254266416)) (node (lf 135801968320663) (lf 9372026963314640552008) (lf 135801968320663) (lf 135801968320663)) (node (lf 991317) (lf 9933275156) (lf 991317) (lf 991317)) (lf 8121147497)) (node (node (lf 15033958556) (lf 9150449846254446313516) (lf 15033958556) (lf 15033958556)) (node (lf 8389140541) (lf 138005219180662) (lf 8389140541) (lf 8389140541)) (node (lf 1876069) (lf 101165136543766) (lf 1876069) (lf 1876069)) (lf 3490077)) (node (node (lf 90673421238059478307651620) (lf 8265105211006091182126) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 8412670170696942895236) (lf 1130517868027969592) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 132507057873069) (lf 9002902921859335503928) (lf 132507057873069) (lf 132507057873069)) (lf 3162467))) (node (node (node (lf 11074183301) (lf 963880277192015939) (lf 11074183301) (lf 11074183301)) (node (lf 64325255864357) (lf 8855446061760190873654) (lf 64325255864357) (lf 64325255864357)) (node (lf 14295916691) (lf 1062946278210371632) (lf 14295916691) (lf 14295916691)) (lf 139104664576181)) (node (node (lf 99516339626117) (lf 7822320292945868685340) (lf 99516339626117) (lf 99516339626117)) (node (lf 8120639543) (lf 9298276022413756923988) (lf 8120639543) (lf 8120639543)) (node (lf 1827019) (lf 11141234726) (lf 1827019) (lf 1827019)) (lf 1024123)) (node (node (lf 125906229436549) (lf 8855401020266358947884) (lf 125906229436549) (lf 125906229436549)) (node (lf 16980091037) (lf 1130485979774369812) (lf 16980091037) (lf 16980091037)) (node (lf 15369543845) (lf 7305739405685070168100) (lf 15369543845) (lf 15369543845)) (lf 3522861)) (node (node (lf 8707655931444491223180) (lf 7379517383576880857140) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 5436416071) (lf 1130537660848177232) (lf 5436416071) (lf 5436416071)) (node (lf 69826572574823) (lf 129755526299716) (lf 69826572574823) (lf 69826572574823)) (lf 3219847))) (node (node (node (lf 7305658333200028598407) (lf 1144031961552699459) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 134702591025317) (lf 9371846814931498893376) (lf 134702591025317) (lf 134702591025317)) (node (lf 1098999269653364932) (lf 13154451524) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 9298262528114529304756)) (node (node (lf 100065692762246) (lf 9150666010240467468316) (lf 100065692762246) (lf 100065692762246)) (node (lf 1116998273120780468) (lf 9298276029010826690656) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 15101305045) (lf 1107999867072856144) (lf 15101305045) (lf 15101305045)) (lf 1139548160517701820)) (node (node (lf 1035927981061849222) (lf 7822230230848925761582) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 17114325175) (lf 1130494776001740822) (lf 17114325175) (lf 17114325175)) (node (lf 16577781959) (lf 96768163708966) (lf 16577781959) (lf 16577781959)) (lf 3506497)) (node (node (lf 131403519221903) (lf 8855337974269622157364) (lf 131403519221903) (lf 131403519221903)) (node (lf 128107132035209) (lf 1107962483274858508) (lf 128107132035209) (lf 128107132035209)) (lf 1144045712696983726) (lf 864776894858919964))) (node (node (node (lf 10537246859) (lf 1144052852273938499) (lf 10537246859) (lf 10537246859)) (node (lf 93696104730989123407757334) (lf 9372081002112122585152) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 999917328870719638) (lf 6124994649384040972300) (lf 999917328870719638) (lf 999917328870719638)) (lf 136905775440055)) (node (node (lf 1279072875734867980) (lf 7896017206044386557996) (lf 1279072875734867980) (lf 1279072875734867980)) (node (lf 1548443) (lf 96767426232368) (lf 1548443) (lf 1548443)) (node (lf 15101321425) (lf 130851816718356) (lf 15101321425) (lf 15101321425)) (lf 3416479)) (node (node (lf 3020251147) (lf 8265006131814288850990) (lf 3020251147) (lf 3020251147)) (node (lf 581699) (lf 792724804284579878) (lf 581699) (lf 581699)) (node (lf 1117024664621465828) (lf 107763951239216) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3424597)) (node (node (lf 4362477615) (lf 9150593965840568942644) (lf 4362477615) (lf 4362477615)) (node (lf 14027366541) (lf 936830095480979476) (lf 14027366541) (lf 14027366541)) (lf 132507191877809) (lf 1008901984982138926)))) (node (node (node (node (lf 1089541) (lf 1116992771199623222) (lf 1089541) (lf 1089541)) (node (lf 131954281685166) (lf 9150485880549023481910) (lf 131954281685166) (lf 131954281685166)) (node (lf 794705) (lf 828753600028540966) (lf 794705) (lf 794705)) (lf 68727597867093)) (node (node (lf 14161191059) (lf 9371729701549977747484) (lf 14161191059) (lf 14161191059)) (node (lf 9076626847213796245654) (lf 8265105231896812109908) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 991305) (lf 936831195395260438) (lf 991305) (lf 991305)) (lf 8121131065)) (node (node (lf 417827) (lf 8265042159511796252716) (lf 417827) (lf 417827)) (node (lf 4094009373) (lf 10403020812) (lf 4094009373) (lf 4094009373)) (node (lf 7047258149) (lf 7674737329858134196246) (lf 7047258149) (lf 7047258149)) (lf 3440927)) (node (node (lf 97318390292645) (lf 9371909855430677545006) (lf 97318390292645) (lf 97318390292645)) (node (lf 127008023060679) (lf 1130534360702631992) (lf 127008023060679) (lf 127008023060679)) (node (lf 139104396091621) (lf 114361557975096) (lf 139104396091621) (lf 139104396091621)) (lf 3309929))) (node (node (node (lf 4764917767) (lf 1135017065582231619) (lf 4764917767) (lf 4764917767)) (node (lf 93091568025198314593337380) (lf 9150666024534118629430) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1744981) (lf 11812274224) (lf 1744981) (lf 1744981)) (lf 139104933028021)) (node (node (lf 810733704834072708) (lf 9150485866255372320796) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 466997) (lf 9150593984532266614870) (lf 466997) (lf 466997)) (node (lf 2056403) (lf 1098975075632054320) (lf 2056403) (lf 2056403)) (lf 2056435)) (node (node (lf 1026919682161262724) (lf 8855446056262632734764) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 532543) (lf 828747553519894548) (lf 532543) (lf 532543)) (node (lf 7986815079) (lf 108862657576996) (lf 7986815079) (lf 7986815079)) (lf 3375413)) (node (node (lf 1433647) (lf 9150404814656219037748) (lf 1433647) (lf 1433647)) (node (lf 57729796874309) (lf 15570526312) (lf 57729796874309) (lf 57729796874309)) (node (lf 8523735087) (lf 129755660517446) (lf 8523735087) (lf 8523735087)) (lf 3441021))) (node (node (node (lf 109960357789828) (lf 1117015860944044099) (lf 109960357789828) (lf 109960357789828)) (node (lf 6936804533563976614036) (lf 9371900858127027437632) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1098999269653250196) (lf 1044949471886901328) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 69827109511223)) (node (node (lf 117659959222406) (lf 9372080982320913285148) (lf 117659959222406) (lf 117659959222406)) (node (lf 136352328261812) (lf 9372063014101892137072) (lf 136352328261812) (lf 136352328261812)) (node (lf 1810645) (lf 15838855276) (lf 1810645) (lf 1810645)) (lf 1720444884832141374)) (node (node (lf 7046750245) (lf 9150395804158429397038) (lf 7046750245) (lf 7046750245)) (node (lf 11806208975238779568176) (lf 1130504671606538262) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1908841) (lf 8560181054193896308774) (lf 1908841) (lf 1908841)) (lf 3195205)) (node (node (lf 7010555477762724118670) (lf 7896161325630509187124) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1044945627757707400) (lf 91268995678246) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 62129856913489) (lf 1008892084880957468))) (node (node (node (lf 11610988677) (lf 7084324429206577840156) (lf 11610988677) (lf 11610988677)) (node (lf 135802102669491) (lf 9150539933640156676168) (lf 135802102669491) (lf 135802102669491)) (node (lf 9076798001593970114710) (lf 82472767504396) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 140204310323415)) (node (node (lf 12684861581) (lf 9371756731943835041836) (lf 12684861581) (lf 12684861581)) (node (lf 1564827) (lf 107762542510148) (lf 1564827) (lf 1564827)) (node (lf 106994141370981130044981282) (lf 6789140491931134230550) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3547567)) (node (node (lf 15772000427) (lf 7822320302841473335342) (lf 15772000427) (lf 15772000427)) (node (lf 1630403) (lf 1130517866820010022) (lf 1630403) (lf 1630403)) (node (lf 1117024664621449416) (lf 108863462883376) (lf 1117024664621449416) (lf 1117024664621449416)) (lf 3277145)) (node (node (lf 401453) (lf 9298239976024551850036) (lf 401453) (lf 401453)) (node (lf 1062970472298791108) (lf 747680010642702358) (lf 1062970472298791108) (lf 1062970472298791108)) (lf 132506789224625) (lf 864790088998453300))))))
set_option maxRecDepth 524288 in
private def p28195 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x174278cc54b0aed3c5e18181de9e2b15dc28a81830b860792789c02900b13c46014805a84a30a2c06d424784a2091c1864f0f81f6043a745c1d11d151436285850d00393c2e2948f0a834311b426340698396068403481849e1b19a428a4295851e0a541864763878e15e20abc12302ad1bce37987629e170f1c2ba4f098512055a783c5810ba13c162f785490ba13c0e2f78e5e9e031c4438e4eff83060c3277ec3770a86118c1ce4efb8d161a342a88e9c9df312dc1ff4ef78aa21a4428785d69deb0dd42908441071511f634485cb0a2911ee23d84b508f9394e02a8e529de710cc23c4ef18c1e14cc28a4eef88860e2a2e9c37d0ba50a861b8810e853f0a7c17d82a09ddb193c11586529dd7001c00180d69dd3000c06c43a586fe0e92773c04f075109a6338867301b5099613482f304c93b966f281069c7f015471f40df896212ac1ab86ea81b7037c00780da9dc719cc2284ee1824200cc09c4edf85960b144e54659813602fa329c6590a0a194a76ec42909b2102239ac7a70e691cde3ad87369db705d40e2444d889a131a76cc4210def081c37b4ed780ca020a328c60f0ca10a16142827f0619336e1aa82989993336c6644ed581360362664ccc30d36332266dc6a10d3e336a769c52f0f453b4604d80c49d3702ec131468f9c420c3430b82308d171a2c284868e8f9b0d4474d47b784e61f343a4c7b30e9110d621a86188f571d9c3db87aa9d9f01940434ecd824a05f400e4ecb802214526d5c69b0d4236aa764c37700820e72394c7290f5b1e843d64ec7844e0c32762c1230aaa1452761c2f7098d3b0602180849d7f05ec0ef47778f7e1ecc3bb40218232008428f81309d7b15242bb4ebb856e0b2450447b5823238f4098438986ea0e223b2c7b50ec91b2635b86c89d73011402d4eb78d6e0c743644eb58d7e1844263408582f601a40424eb38c961b52758c09b01813abe26f838f08013ab635e84ef0d061baa755c6e90512079a754c3451d4f032c0834ea586920422751c5730856182a750c3530d7a19a43754e79867a39e274fc6470c6a145236ec6b90cba1b723abc4f506c61e4c3ca87568daf1af41a984ed0dd6154419584db0dae16040634e9d89da3a6274dc17b0422079274cc6bd06a61bb274bc44501e93a5627286d6818f1aec36a86d70c1e14b428a40c38186001c0634063824200b429a8257027d0186031800300c13a4e00a800f010d0eb602983ac9d231af433486eb096a1862747c4f50dc23a366f1878c8e1b1ecc38643ad86fe11cc2ab83ac88a30d5c374444b889611442634e8b8246153c0aa4e8986520442743c5270aed3a1606c8015010d3a0e08a84dd021d3a06117830c9cff137c2024e7d844e0a6a73bce77010939ee01c80c49cf30c5c1b14e77802a0362377c6bd0ddd1ebe21984c68de71bcc3d747278e4e1e7273ac78b0ec539ce06b8015010939c62ff821e8e4f1edc3934e6f879639b62a68e649cd70274186406f81da01ba734c1cf03920c323bfc7a10efd0e9e1bf83a69ccf391c1ef4e6586fe0ea272ec5530ab60782729c37f1cb91c6e729871a9cc7103c730c6fb0e411c06380871a8d8f1adc3634dfd810e005406b47739bfa1dca72fc5810b9d39762ad83a89cb715640ab4e598142035a72bc09b01ad395607781169ca71f243c64e51817202d400e4e4f861a185c3464e4d82f60792725c4df08b139262ab8e4786fe0eb23bdc77b09e939161bf855b07590566091855b02b1390e26c842908011dbe3e4876e8e8b136420046ff8dfe1d12720c6bb0dad1d7e3db875e9c7f156c0ab46fb8df61dca399c7bd0e651c06380878d09e91dee6fb878e8df31be43bd4e3d8ec61e2c3954e3b864e387271cc7430f661c4a374c6bd0dd138de3af87b70f3938d607680869c67188418e86ca8f4716042d945e98f4617a2718c7430f661efa717c5510b9d38b60bd81e08aff152c2ba457d8afa14042bf4e2b8a12143c2e74e298a02140c2e74e2783660c340948223047d389637e87c29c4701c42c68e1c8f8f154434447a38f8e1f243d14e03863e380a709c31b1c25388609281270619387e252870908221bfc3ba4e1d82f606e26eec6b90b72377270dc20f0406248270cc6bb066a16c436c45d58d6e175270bc005010d385602580869c271adc26a86210d9537fe19d8dfe9c231bec38380949c1f1d54388c7bd0e21383618b831312491d063de874087030e041c184c69c1701fc09981ba9c1309143dd4e07841e0d8a702c37f0aa6014c1d44e0389aa16443664e01844e1eea6efc317062a23023ddc17b065a0c323d2c4d501e91bde35b83210b2217a43d187a50e021bdc3b787bb1bbd37fe11282728bab135436545d38a660e5a046c5d30a0e1752045c08b001a02323cbc75306bd1d6637f87588de31bc43cb84fe9bfb1e9c3e7473b8f4e1cea39cc7c90e7137ee04d801c9bf310cc22d4df78f7a1eea6fac043010d37a635c8de89be7083c19f8df186c637be0848ded8ea637ae3e4871a9bd316e41a686e11bcf04246f2c7d10e471e543914de38f921f1a6f0c7c70f9e1c0437d87b90ee6377e36684a5082137761a086e106c61c5e3e387c90ea51bf637e87169bb701cc07b80951bb31c443de870486cf107427a436586ce0b841b24dd7899e0c5407a4dd5867e041a6e9c3e707fd3746158833b06c9) (q (ReplayFast.packedGroup 6 0x62411f504d8b923b8a825c63f0da541260a58cda8b2f168c2cb8514a08f0d0436f50098f8a4022822c31d0c4e1b2a2d3c3350b4d410e1cc8474a0830d3481650358c7a40d281fc4b708091de629783968dff090437f8778a07b196c81dc0c9053d40e622d9037897a101281ac33509b61b4a718c31d1c621b2a085c34501a21984085827320671d2438f45a789b6169a818c55502a540be2e4835903c201340f2502d8b721b82815c65d0dbd40a60d990278a6204fa2f6c563041a17b2812c43308ed408e30d8262a043187c31089d08b4f169c72045e98bd21b8280fce6108213dd62a88f74a03b0d346f386dea037154434350198aae0e9280bc5bf0dc1405632f86651589404e05480f49c6338c412050118dc21dcc208500f8866115a806c2fd0369402e268861f0d95402630f85d49e433bec2a88f20a00f1d3c3e850058cca1b7a801c3470cbe1b7a07cc0b101f140067148fff8a9215e27fec14303c13fee29a813a9ff300dc09c4ff78192196c14e4ff585a215f27f9c52b02753fc609d81390a02000c0aa4fef80a60e9a7f6c7070e413fae2958de1805a04f21e7c3cf1bc11d8e29487629bf7012c6fd4fe9813a08c27f3c04b01b13f9627686ea9ecf013c7a74447888e3d9a7f1c5091e413f86019813c9fbf1d4c1b14fd58a6e3f527e7c0371f9d3f7630982309f5b14dc01d8fac9fb700dc29a825d027d3f6604d825501893f5e12b813e9fab00ec1cb4e379c6e0e227e9c371022d174e01c85d29fa303ec76b4fcf8a563f3612a813e9f97014c7364fc98a460e227e0c54d1f813f1e1f3858a9f8b15342bc4fc3844e0a727e0c3cb0dd93efe2ad81549f7b067c1864fbb844e0d5414e4fb9895611e27dbc02d00bd3ed61968e1c9f6714ac09e4fb188860e2a7d7c02d1e8d3eb60ab8155027e380409e4fab8a6e04fa7d4c2fd03713e9e2ff85789f4b14dc09e4fa3835204f21d4c04907513e8601681389f3f01247364f9d805a01627cdc18704413e6600a80c488130f3402d4403880612bc2044f358b52181201fc03f1e693e5e31785149f2b119467f4f8786e204522c2c5851f0d3e4e1a783729f231d343c74f8f844e097a7c6c3d9005e3d327c5c1830a293e2619282609f0f019c0924f85893a3e12701c5511c053e162458ac49f07152429285ef0aed3e0629285769eff043c741810099f7119467d4f7d8a4a3c627bdc4d909f539ce0228e729ef30d5c1864f7789e604427bace2b0d213dce26d843c9ee313cc08a4f6f8aa6391a7b6c25908ad3dae3c0870e9ce739cc02c4f6989b20ffa7b3c52107153d9606680cb14313d8e17882a29ec3089c1304f5f805e3d76024805a80bb011c02e4f558a961a8c7914ef1845a028a777c459097a1002759c0471bfd174e22a85d29d5701241d34de18092378274bc3e900dd39de0228eb91ce7001c06c4e338d6a183c3594e039c561a1a6ffc1d30aaa05526fec55b075537862a683aa9bb7133c74b47c98d6e378223ec55108f91ef61ab8eaa8f670c7c6ed47b180623d523d3c04b1ce51e860258e768f37012c6fe4799808601623cac37d1de11e4e35d8eb28daf1b5c74e46cf8d6e1b3a098c11902610e1e1ba8386871b0dd41c64149854e37fa08dc11b02910e761bb839c8dc71ae437146df8d721b7a3c5c6b71c051e2635b8e328d971adc36546cd8d6e1b32370c6b90dc11d6e1e08eee8e4b1d6c39247198eb61c62384c75b0e111d3e3ca874e8ea31e543c940018ea200023b5c78b0ed51cbe3d3872e8e0f1e9c38347438f661d0a3a6c7bd0e991bd63de86f48f031f243c047478f921d1a3c3c7a10f6113fe3cd84fe8f0b1e6427f44a98f1212a23c1c78509511e063c084a88e9f1e1c254474d8f0612a2177c74f05dd1bd63a682ee80031bd40004ee78aa60e9274ac0451e251bb61bf8ee6886b1afc21a46198d763a52051c0eb0145061635f8618824b04940c246e78d7a1b9a375c6bd0dd51b5635e86ec82ab048c0aa41538246054a080c0e9020105060908140827f048409f413b824204ea09ec1210279054609181508b171b042c546d38d761b52368c6bb0da510f635d86d087570dfc1d54231824e08c21c1c383087904e609081388db31aec36c45d58646175272dc0511cb53cce2ab8f3280d304940344e8b809a3a2a756c3571d59056602a81589c33139470c4f5b86060bf414d4f59886611d20dec60f0d2106de0db82f503793d5e2ed85649ccb01247324eef804a3bba7aac0fb1ea702fc7a8c01501053d3e2a98e649e9b011c02c4f4b85be3d2610f87bb04413d1e02280589c030d547004f45808e3912396c7510e593d0e1f484049e8309ec1864f3f8086016a79ec059000a022279dc5510b02145272dc123052e396a742c0451d09385e70b80589e73048c144855902a539160918e449ddf0dd428e8eee9e6f383c1ae4f3586ee3cd2229c1ad04411136229844c87170dd41c540698b0a01a279ac46507393c260278e469c8b1564784447180aa39120d0c47103413cce1bf805308e60eaa798c4df08b53cbe2fa85789e5b3c6c2bc4f2b81de3ca61ad810e8e971f243a582ee9e4f0dc41104f0b8a9a3c2a792c1cd06193c8e30786869e43143c2e843a986fe15341e783a89c7f048c71f445f8cf20a7a22ec45d095a117a78fc67908f50e5e1be83969e3b00ac02c4f1b8a06) (ReplayFast.packedGroup 6 0x1172875c78b09aa389484450e9858a0d92873c51521c6053414d50e5836e06ec0bd821ea1c719b433b8514a17f1ce43a950af81f6097a848c5c30b8e1452809c4e721213a3e35c8e8e9d87139476141898632062229ec645217d146629e8518832f0b040cb4fb18636404a012c0251f6140161a39004a08b0cc48574fbf86463efa5c2c04917093f260138fc8827714d409d4dab89a241123b1c54d0ec5111e01284468d2f1a5c6d54b8b849a2e2a581c37f16053e9601d8fa4a0df0cac837508589d242126fec0551bf93cee1a98e991e761baa761c6bb07ea0fb47618e40a1bf0d346f58de321bd43868208e8d06cd437e86d81070cb6032423c50dd8172040285fc227017642fa86dc34d0dbd408e19184d50e2237dc07a90230ba9436626880ab064603d286bc66d0cee42a286ac4ed06ae1baa869c4d9085a13ea868c31304060d72846c4e72119433e2699088a19b191422d50c982123fb404b50c7819a041a3d9c2070f6542ee27a8fdd0f1942be31f86d09f7f135407b427986a63efc52790af04f142c62d481b8a15f0d4c1ac8ecb83ea25ca13cc35306b225cc752871f0e921c8439d84ed06ae0ce476581c7038616d4373835305da196c1ab8a090672032c13c4ca388c6328a830c0951fff1c0c7eecdeb02113efe1a98f709edb10c42004f578b62186278cc3590b921ba2786c66f1e193c46176833b06ba09b613681c29d9725cc0a28a0897870fc41fd84c684ef14b485d427584ee0b9c13a4b999cc604125c5c09d1fb92e161e68f108a3314647ab4b8197be2f840b18be696f32f7c0ad8bdc950b127c24e848f15092dde0fa834b03892dd62c085530b9d2dce0278ece96e301347674b6f80263b2a5aec4bb05fe1b523bdc77b0d992c8e0198b2280bf017c5e14b59806e3e9a5aac03b1f4d017e02f8b1896a706ac7f94b0b8be22d4a57dcab90b722ac2579cb0b15e6059457d4aef95de2bcc0ae8afa967f2cfc5854b538aaa074c7834b3f95e6057c5774b398bf6153c08d4b238a6206c409e405f80be0114856405f80be2ce40158b2301d212ec2598b5d00c12ce602f8b3f1672038c5aa816102ba2d645938b5296bb0f5c8634b3f96ba038459f4b2396462e645b78b2716ea05747a68b8096df017c5cc8b39171605845c04b2380be2c8c59c8b6f16ee05945c24b6f82da058c5bc4b39808e42b2591c05f164e2c8c0b5815f1e9a2de2591cb7302ca3d345b7405f80be42b4021804516452cae3538f18964f00b47d345138bf614947e2405f80be000c85642a181d603b428885130039017e02f812381d20a8202fcfbf00be0164021804702463db459c815b1955048e0218b2a80bf3efc593805f2192048c5b84b278086011c6558b2b02b62c9a5b8c3d5215e2e2c5b88b769f7f14c47d38fbf02793f5e2a885d09f7f06c401e4fa783564182590c5351fad2c562958fa6960703ac076812300aa007257fc1d701152bde26a83230d992bb67528ae59bda0d823b6c0551f7d1cb6074810e873b400c6f28ea8823714942bc403d96422b945908af7215a00f417b80e905fe023c5838ae7009e01340258b0315e62bb42a3810f06e611941ce876d0e5a07d4858811b04de2c521cecaf30a8e0c2417f839d075e0eec1d9808b16162bfc0f085290be63ffa858cb2115e62bdc856800306120bdc8588163161614ac7d986a70a9606e42fc8576964342b40228043164603a408782ff05ee2c841b94b3981c22ce2590d0ad000603a408884b3097613ec866804301c22c82866cf6d21970f4c0304af7a15a2cac0218af6a19303ac076837d005e0072863c4fb022143163178184a18718bc36950c181d2044285fc2cf04c5420601b9080a17b00e432c50bb8b023b125b8c15f16e13db607580e9096613040608f6d017d42e609981b2a16f18f4369450d81d603b428643898f6a0e2285ac08703c942ce19f8360a15f42bc1ea90b195de056c57950afa15e05a40b18b6ea15f2dd40ad8b80a15b38d459a50ab819a04123c9c4e106621e4a7d6c55b00aa3eb209dc257027542a62ca85a10a29429e297852d08ad429619b84e9210a3904317909aa1471b04850c587098d02f605e864508b9423e21585a509ca10cc1c7908f08ae374c74f509f8d72133c3a6509d88661162840c25d2101426e2cf85930a29426631b86490a2902660ff8098a12f14242808654a12b0f8c1ed854d1c8d424e2679088a12304042e98402a11f15a41cf83d8a11b14cc2e98397211701f4080419d897a12dc23c4199833a0b940cc5089863e01cc07b508789c618f4842c3370da5413e274904ea10714b42d9850f0cad420629a8140a0ff0d6483ec67103cf13bc37541e383ce0bf40f1507b8b9241da83cc4ed20ef0d6436a50758b7e07120cbc6210642164436487bf0f821d0c39a8196a0e70d7c38bc7170dbd3ff60b98ffca0e318843118a8082170894085506f89b639020a9c55902a541b621d80a28f930d3421087c8a0d70cac7205069809a0542833c34d0dc141962b182011b0d418e2778e9884870c6409582c104851f262dc87c920594186298813ca0470294811505f8c2e3fa239ec73d038941760288150a0b734d46c490598a6204ea82bc6730dd5415635c86b715391cf6391873c832f0804095819705da08fa829c13b20a314d429886d8a09f0cdc720418985da))) (q (q (ReplayFast.packedGroup 6 0x7c0178d4d0a4604c43958e75004945fe19184d522fd468e0fa81451839462e0708bfaa29307d461f50f383ea2be265cc1150036328e1968372993b328c64e47a781960adc65c87a71a1142be1658a38a0d31c447df4f87859a0452285d1b11855006e7c3801a82ab138c879401b803641a4113850b053a15640aa804d008e2faa79ecbdd17c605ac5f3450b803641a4113832d00a20554285918b022203a479e8b1b061a067c8d18ecca0d3006c889906917d5006e19691e3044e006c08880e9053244a414d865b23aa1af433e830d215e067c8a481590c9e149c8eb91d0a3ab40748d4d1a915b1006e113829b053219b433c8677044e45d41969129022203a48bb8b6f01b2475400d90e2a3c7479c8f18a39059647be6668e4d189d47b62bb8ebd0a961ba28f4c3230f4a402638c9008a3cf479c83e80db23d228b404591eb819a32928f4c2b50196345a8f3c115042e47968ed91e3856a032c68b91b7189d476e8ed8968a3c30e0c2634dd99f7e376404851df8e461f4486d51dd869a40140688ee4a3b728dc51e91c38692470a8eccda523af30ac0b28c66a3ab2c6c71051d38a0a15da8e5c24b061944a61968045225201628ddc6fd1f7d46a61658c4ea3170cb47a69129826646a279ec32d026602dc12f4e4d80863cf2384c2270ce60a6a06ec04501b9071e8e28a6d038e0da48c591c514da071c16682d315ae0dc451d82a501960d14384820d15a6393456d91c11d52197c0a191288e13471453681c7231605ec1b88709238a29b40e382cd14760d14065918b06e2470456d81031c9a1c8456990b98e0e452a384c32d187e011c85c80588bd7025c2f587090f51462e8e28a6d038e0b341b891ba838f4714536832d23960d3c1b991c514da472c1a782270422085c4d28ad30692470c56d81c70ce63b8c14e829b00a237fa0e3cad7238a29b410889a50692085c56991c315b6462c0f591cb069e089c1968ea50e421cec8e98143038e070c2da81730daa12ec18651d3844e0cb414c82cb23a32e8c666830d009602128e5d1c514da0cb48e591bb239f0d441b951c19c5a16d48e051bb934a40bc0fa91baa39728ec1a291c514da084410b89a515a6470c56d8353205e472c8e6d03102a61ba28e5c08b196d47260f281df0aaa471e0238156a1733c4c85c51c586b604528e1c5bb238304246f29066a37f11046c951bd934228dc0a291bb987e444c6ab51b9865a45c40408255036546de7758f46a36b1c8439d81c2a367032c1395109893e1254555415989c644220a8c15302b20544028847aa363306c0af8c66a35f106c04b51ad86760ac41b0519b814a466a81cc4df207146ae0e182ed04e146a6015825ea34f032c51d51a59d4e28ea8d1c2290136097a817d02f1475468618b86caa33f1a0c377519d8c7e421239ec5bb0e7942be07490af0619466e03880f09e6f3cdc078519985ca0d728cbc5510d2146562d481b6a3271ba4277868ca0c3108483043818702031a8c8c98d028a28928c7c4210129463617e81baa3171af435d8adaa313169430c511b8b5206d2817c1451349393610985c9223639342c6902ea1ff43fc3e95003a00624128c3cee521b53fde86d8ff7020d461625684bd080d460e093913ea303084c0bd83590b923c6489585591c5945fe3668e251f7d45f6064829ca2f712ac81f5179882e025a8bbc6c102fe0c328bac32d026a190c1305003a00625028b8c081227138467088720894f45c41cd84a708d545ce0389138a2e3106c1cd840ea2a7186c8a9515fa2be0d728b7c2230e951eee07582290f7545b626a832322d603d2845c0b72115352e15a8145197241a46a5516b9c4a175239ac7350e2945a621585a90c01459e1c7909ca15f0cb40d190aea2cb01440aa5137a26e1c728b1c64f04c51ce639c870ea2c302cc05b801ca2bf37b4081515d9c1e0d8a887c4df221d456e6f68362a2b30cfc1648ae5218d455e1c78402a2ab186c74dc32f1d35454e2c686c8a23b0dfc88e421d843a330278dc5011e35454630d86450d96134455445398b5e14e28a7c3912229453618182f506123e2a8a5c421012d452618182f504c1451e1f083f507bd45160668a2ca287186c3229142845708ac0c251438d921b2c2c884d1125545061308263006e04f289fc229003943d626f838f21ea115a89ecea506921cf289dc4d11bee1b3a89cc4e7020144de38890eea26b01c408051038d02440a895c1e122560792899c3e707d2049201ac03507c53e2e7108f8b061944c60198fb2a25f022c660512d809e0f7a895c04d02ad44a68198274a22f07d488b51278ae61822726c3591c9940be35e808b06b205ec704902f1d9d4496115830ca2471414280868ca21b0cb4886512195ca3aa288fcf470545447602c83dca2370cb435e83590b92084c0bd8e2d205e06d41228e450f7612ec37751199bda0d7288bc1451aad44561f183d90092391a889c04702a138260bd832d00be38240d951118102045a469c08111a5443e1c783fea21b06d4885c2450619442605d8100a20f173428a510583ee39e2881c67d0a2944060bf8fc6a1db029430d90eca1ff1d641b050fd867e042287dc333010206e287cc5cb1f8d3e8e0198fa2a1ef034408350f5897a0ffa879c32d0176020408050e9841243a2878c0bb21d943be26a90888a730e4429c50ed871e) (ReplayFast.packedGroup 6 0x6c8f989a702220cbc00d8b7717a61c8438f87070e5e1c340b882270abf09841318fa501f645e4201417192d244a406582b501ce029413286b50252157c0b84bd3869a3aa408390c712d203244cb8227053a3a6c33c91f096ef0bec1a7826312d202940658ea9056a1fde38f870d01cd1e563e886e28d8f006c088858511d60cbc1a481090e421c7c39d87490d8e485c1a4908d120a089c1a7826104c62d641b946c7803616148f9801b11d60d24084871f0e921c8439d8111065e079c038908d2192241420b822704c23e94201458582220cbc2c287f70d8e0d4c80181eb0be217f474c86e9095612dc30780e9065e1af4710852d1fba1c0c048807102b2193c33785950f2a1002363c111065e186c2c287f70b1a1b1c5bb807102b205d40f783490a5a2f4c113834f1d4a1c8439d81c302860a6c5f4860f0c9e19e433b84e70b2a37960808b6f1da92f4e0ba81ef069204243fd871d0e420c846fb873b0d9e070c268919096ef07bc0f346c78b0a044419783490fee163400d861b1286042438e8df716ee01c40ac86c696ef16140f3858502220cbc1a4801b02121c746fb89430fee163430d81eb06e60d3c6f286450d8f1b1c49547f78fee04441978585003601c45bb86bd06a6400c0f580e91fba1c0c2738bd3020210ac126840522660c325bbc7f716ee16140ba921702220cbc1a4807102b2404c83a8227069e3a9439087070e76070c0e281430b6a0a6c307864f22f247ea83ac17506920424390871f0e761d2484690751479404e1978349202544ee8bc8600a027042439087070e7607142da8bd30ae610ac3004bd3a2f2404a5bbd2170222161419783490fee01c40ac861b0036250c4a2892b0212134438e87211bee1cec5bb8de5069e1b2c8c382e524012dde00d8111065e042438f87490e421cec38380e917a6025c20b836b211a2414113913b03862ddc0a185b505361a8c300513b882e01c40b9830d0962130c202508d8196051415a91aa97a70dcc1a78d4b12092c9639091870e7648023fbc7f703d6079c2c247fba34a40bc8da47f782221614197900306e60bec1a787f700360d246f281ef038d1fde088801b0c86485c751832f00c22f4c07d807d240d161630d8111065e006c4d288eb06422c942c6908d0b0a01c40ac898d09ce1344080836b0d9e09343dc8deb090a265c8f887fb0fee18cc83e90a9134e19d41a68ea9020e45f44b44585934a2c94296858d003623ac1908111065e1fec3fb80e9211a07ac2f8913b1346484416585950b0a1ba40e39103068a25a22c2d129044e2e946458585061944ee00d88eb0642186c322898d09a21b3c3e087070121423630d8373069e48444b486451d52263489d871c964b006c088832f242e486c038815909ce0404126898d09a223ac03883210c36022c59281930d9e1ee46f58ea9215604244b48997069a3ab44d34b2589ce040484080e9164a47dc1869133080e10145ee83d32119486e90b921b038e02441a2870312d237ac75690ab132d486e4d3834d242e071a90ccfed0121485e00d91f2a42b050c14d521386820d8a908c353069e44a2907c2b501cd48362b986b4a0eb0d2c83a520b95b22b441a585bb0389482626f83fea3d302ac8f45207827a097a902c5bd22793f761a48fdca407156434452018286070a8ffc945238624fa8fec1fb03de24fa801c35306e537964a281091bca400a136c71d0e421bd439d826c9bb301cc6ec51fb8a5a149c30051f9983e30340b58c24a3ef0dac65351f5897e12c422c51f383ea07fc47551f1931a125c4d14aa9892e2aa28f1c4d323c547468e88c34a3cf0d1486451e589a60c548f1c0ab01e94756021804703bd40368068372a3a7158c6c351d1981e057c60e51c186a208441b940c19e3a00ac00780c0a15f0ad4857401b80360cb47ab51bb8a9e15da8c3c34d044e0a6c5f4865b0192461a8dcc54b23a61a22858c1f5041a268200dc01b21620d4408a46c789a21b1a858c01b21620d4c08a51b18cba40728d1c3230f4942c68588114a293159c35950b180360da48585129934e25a41ce89a2a163468c8a4801b069e0ce4894896903ea0424390870705fa0cb48588090845710e43358633045542c603890b0a253006c17d82b50196345c8948c4ea347006c1a791e4a2930dac00d5113856a35c200dc01b02293b961a68ee520cd43ce1eb80609fff319c0b48c1a9e731634704401f9bd228da00dc01b0422007c00d817b2372044265cc34d2381328e6158c3f02c6319a5f4c2270531007e00d82111945006e00d8cb9003e045416982cd22263ce4818914912d2268c1ce86e9134d007e08a8cb900360b3400f811117d225a40fa8d2d987e010c6604be9865a0a940658229868a040c38f870d01ce02948b841e78692071e7ff80908267196c0f3408580e246ea00fccb9059a0b4c00d81c7065a044407482290266007c4b481f5010a43cc5f48be0810b0cb478981b3010a330200fc1c7003632e419682cd022203a411482d30266061c119801f1a5a2c6c186808516f32de45f04d2d93460cb47898159092e2632674cdeb1d512fa6042830c826703a4196813304ae016461f81f513462c6c1868085034605644c6861f17d108a619681870466049c1818229048a06cc03a807b003a1fec40c801f83ea05148d18d2d1e3a018402c8ce9075e)) (q (ReplayFast.packedGroup 6 0x157c8c3886a8abf0cc41a882270f52157c14d8be90c6e18fc35d830d0302388400e909901aa014c2a5838309e22f0c1ef87c88abf0cc42af86d897a73ac44304bc584c600dc1304b7781f62dda53dc4e50da5283603683510b660cc41b981eb10b20444907801f803e28f2288c3510a22141c2e591931e75219e1a884ab09663c9474c4863869a041a42ec34d021121662d98819866246223f8c861005a097a3f6c3af1f911f268848a7b092e2a3a3e0c2c5056a28322d9c1150b6601b43e482271032006c19282cd218204448fe8aad0f822b6c756848515811f0611383550f521f043f68ad68f83219c4318355044e3bfc8a082610a561ad22d9c11500da1f241aa82271032006c19282cd042a044407491fd0f521f043f886bd1cd22fa442c885d0b2216cc82b8f4718d116ce2d9855e90bb2aa45684859a40225023f8c06d044e03a482b91f300da0d545f491871e8e46a23f6c2cb230e2e9473447c1822203a43e482cd064a01b41aa82271032476c3e482cd022201b440c8215064a1fb419087f10b22006c3e4822720ae01b41aa80e910321f042af8bc518d239a47a38be88f8320640f5801b17a642e43e047f180da089c1aa80e90f52006c42e885923ee2b523f6c06d044e0d5407487a900361fc43f6894523ef3bfc8c39141026e47ce7348f4d1635476e35e8e690e1142be0e98ee28f931f2408a5075873e0f827c3c18100ee3a5a3e4c11110320dc43e490af189e415c02c8d2d808633323e4c06d103208540f587c91476362456947c980da206410a835103d634b41908f87146e16443e4914b147a1c0c83e8deb23e53e1e0f58111064a483a696c01b1a593d1629291ec9e2b14ac29382649a5b24146c4893e903348147c38115240a20641b683690222486c169801b243e34b461f8061236e343c0658905146e419421083d71b09362621091e69a5b486c0368f190b9230fc7a281e103c606046fa4a259fda42aa40cd2050222486c169881914762b5c56d834d019641d491148198036044490282d323b60db490d921f103228942c8906522fa3622512ca37073a2b5240cd20506da0b4c088921b243e20646c6861f1a5a05645124d2d987e34b4789481980da48141b682d302220da4860921b0036476c19088190c36095c12c9173172234d46438c3f1c423c4c021804703c6355c2da85c702be47ec8fb8d870c9a18e478a5223812248867f68102a43f28e4907cea901961c8438f87070e1a483c052921da2e6024290dc2d300da006c894921b0b923a64277921f2439143e28785070d19487e0ff848f126948760ff8940a43707fc8ed521780c24846219920b871e392a2d9c52d0b6504de05b813704c9481e83b86e909de15643465205a2860452900c497125547fe27786eea3fb0cbc0ac80bb16ed40ce8198270a3f728f46f3d067069a379a8fbcce90f721b2c26891f715552dc60f28b7103c1218612f873d02792066430886b073a2062512ca2523ef0e7455751f3a15628b28f8c0431d9d476e4828945073a25028dac5310b6546ae33286e29dff089c321863321cd1ea63608efe8e6f1cdc3d445e98b7210842f451a58866464626f838f08ad38462108e111d5145f6292857722f3141c2d9515186a20c941b95143864a473c03651258d7e449289dc9451bd224fa894c1ff041a24fa88bc33120951ebe26f87aea2273c4c014800d0105422e24b8a9ea0eb0cbc0388159092e2ab282bc4e7065e422a753cf1d1e260402036c11100da006c08a82cd06d20dc483a91cd2226415c00d806d022a47cc16682d3065e3a9c51c8fdd0e0602440388159092e2892753c175003647cc1a18ea7028a46d282bc11506e20b3482b5113a3e625a4065808b17c246dc64c5075803601b4088811523e60dc416682d3065e44a40f38c3f1a5a01c478e9138a0af445c48250138876131a7fbc31306c53a6e0a182989a97192c74d4bd3a28645422c2c64509c616125bbc73d1fc2097a3fdc34d1bd6378c7fb47a786ae415a39ec25f0a6a098a036c11502220cbc00d806d06a60dcc3fd821a8d8f05d4902406d80361cf43fd91fd00da0444842863f065e47fc0ba86c706920d3c08487210e76482c8ed836b0f4d1fee088832f231201b239ec06d0222421431f879323e105c66f590aa80db01b4088832f003605c41a986c784360dca0e3c349038d05c600d8111065e01b40b84585817637e20e3c73d021105c68f9821b06e60d3c0b8911312d105c66a591da80db044419781710116400c0f586c70b0a006c03685f10abe3a64111822709de036c5e9896901960ad464d40fd8e460bba036c111065e05c41a9900303d61af43638585003603f40ba834900da1fec113913d219209848a085b5082e14ac300406d869205d4088801b0d6e0c840368223024b0bbc391810881fb022c0f581110036269435b832100da088c1138969068a3aa415a81c70e3a33140c686f480db0cbc074826104c645041868fa501f603f4281812500da101a0b8c111065e16143638171242e006c2af822305f6089c1b985fb16ee2f4e0ba834902121fec38e86b706421bd25bbc6b52251157e1308531228105c60b88111065e0d2436381750b0a006c8f981090e3a1c84383873b038a16d42af822704c24504295913a8abf05d4088832f00361fec35b83210dea088c2af41718b0a) (ReplayFast.packedGroup 6 0xae46f7835c846b0ccc8b84197832e490c11a455f8692432211ac18d15b6065c088832901d22b54106801b13f60afc11a817b04220d445c88c3f061a088c7188aaf0336475402c4235803627ec15f832901d208344d38349046a0d3c8f782d115b2188404083711722330461f8ec10f7d08d600d89fb057e28f408482250196051481941978222063456a8197209e163400d832924d627ec4a2812b041a0afc69a837124d9065e00d818d13f62514095811106522b5410682bf032e49c437e4197803606344fd82bf15aa251456d819715b204ac0888329041a01c427381011ff208d41688f27147a303c065802b1e8e33f211acc11005601640218ca8831b006c535818d0229066e271833300f643720c6c23503360634193811101d2157c1a8821106e6234c106801b05b605ec5c8830d04f632e2469c32706a208441b9922b041a234a4d0c0511cb1234e1528c3f236e343c8d3817b01d22e441868223063a447439f925c8abf0234914808b19c1066e11a8ad3063a0634193819b15a2157c31089a1042244743dc86c90b1a234c70e49a193420d1e1a581090e461f4480b419b857e0634193819b06a208449158a37044a0d1c7548cb901961c7c0a192408337063419390b1033648ac8de4a6d82023f6c0d94a6982be317a4f0c3472355271e1a58108846b06341938f568337063410889a10696042439081eb0e3e1d2439d82bf211a28dc1688f3a831b006c89489e106b6063447c8313138d06364f0831122520d041b187550ea6378c1ad82210d72006c0cd812b1a6a416c6438ffb1ff206346c68ced046a1bd24f0ca6914d9187e30f89e094db006c535cde913e929a6894801b14da044489d822114d2244c535812b20ca3fcc69a513ba27644a400d9173025649ca8b9c329003604ac6f286fc94db44a400d811122e6088453489130256416c2c68591209e29b28b9d173227644a400d812b24de49ce93880710652139c08083711ff234d2938c371190d49be0958329003618a437e5173a2760b44194801b02560afc37ec6fd1a723fe48b9526d9b4e416469c526b9ff6416436852699e3a00ac00780c4a4cf0d1c932c0cb0fef1fdc0835263865648ae1a7922a8b6708942d95261865642da92fc03703654976199808122e206cc05281290479496e18b86cca49b1c74052924ca4b33aa432f92578e3e1d248d95255868a0d3451e525382ea0c6437a5251863a1884364524f8b5243ea8d9c225055646ca926c74104813e660028f98a49713c4263524980f60402923c0cd1a2d485638e87210dea1cec11192150385491675a8656a4870cd47ab52418e9209c2861c335218548fe15391189d370cd41864e2789be101c71384048b670c6c2d9886a85db0bb41118e9b0385022600a800f011148f63388ef2a477428c7eb4e27871e10c23dfc31d1c4e06e43a1858d0f7e3ada91cc623155948de01880bea46b1e943aa510984220c9c8845233814a08f2918c22f053548be112823ea45b0d547164bd997b230fa0dec6b3037a1ad25eccc61011e2f626eec20f1bb938c631384d1015e38c20e3c1fb038d38964358e251b5548ae1688372a16f138485b45b3816216ca914c5bf0b7226823dbc0cf0f6d489e88e8752a44b0af41b05223884210328fbcdeb23ed481e2729206938f271c6ee89f4a43f183c344521b8b1a41aa907c32b0da5481e2d5863b0879467e1ab919e9f2f139430c86d30b3216ac7cb52058a9a1452900c5bd082147f631e843ca3f7000c04451f78ea64342802cdeb02053d4e0188f528c930c8c3244e239c462aa23dbc3470cca1edc80251f38c361ab2699c12b1a65476e0a581dea39f05ec70e91a9836a464e01991878a5604fa8abc22f1eb718c421a41c983923d6a643cc871dc234d28a1c6af0a4e1aca89bd13710b944766f5885ca2131e94883c71d10b943de0ff8dd88abf13542af8ad09e772b54045808d0b7e331a792c42b22ad38e690584bd1d5d34ce6168fa11a65388e38c87c51c25157e2af8e129bcb0afc16589f69a971904318806c96ef149c32b4aa989aa3ec2506c6410d6921ae18d84d3016203d2433c33b06c11e9619184d50e2237dc3d24859868a43da3d2cfbf1c461b3237ecc8b1dc234e236cc03b1f5519263888df70f4a08e42ea462d842a473a314c2b5057e26ea2d9ce390481157e3e186fd1f611446003800f00b113f63208514849b12dc2004249806600c412f419ba05a24fa059c62d09fa18a2036c5cb220d006e00d8114803f0c4c0cd401b8b660cc435d806d00360d4442c80b306e20b3416990c12252388408884e9209e42143248259049204043d4905707f20ff400f91ed187e018478980430db2011c2e681e2803f006c8948c3f003644a48db801f016f032c68740b380da0d442d983310d76006c86080b306e602dc1138ead10ce1ea473481110da62fa414d8b770c6e19243408de4816f01b41a885b3066202cc3c986bb2182388442c811109d2467482790850c6e19248f6851120ae02dc181824d02020fe41fe87c90abe1b642e6920703d11b66324863721322dbc88e455f9d9e013c02183dc816f16cc036835106621aec8ce837303d6487c3c9830d039a3a642778aa91b12123c51640b3941a089c2d9801b00da04446a584e906a2430419886bb16ee040405b80b3228639a48278be91e8e)))) (q (q (q (ReplayFast.packedGroup 6 0xecc6214f618476279a6b5c6d11ec240346b589250402276a7b0c36f1ec13a3627a8e8d21b53d863688061189e0afc15a89db1ec228820c6c6a30ae214a40c680610f6b315c2208c6a831b1ed4294856d0ae21a9c3518e75031949be20b9208831b06349375239952e19c45435213a426306c0ae8c4ea42730ac62b8dfd076631720c6d213247211740528a870916063408688bd019a3c041a68345152e19cc50e526fa47229f27c4c2271f1112be25e84af08ad49b62759024a0cb12d427d4e758ae201826b5c32520ca0dca395c02702ba49b46b5872b088239d41c6526d8262057411b8d6aa4d734fc6b0815d1b35497626f84569ad3009c220823724d51ed6294852b0ae2145c35386a31ad20184920859118ae306c6278c6b004e11041c382bf0f69371e6a08db31b8e4974013844124d71ed41c6525d9a82371c11b8d9e9ad314942b8925c9a8b369c6a2815d1ad149760308c68a4af19e471f500d864e4032920c0612473315c62783b301c631747998c0aa453135c807521b89b23be427d521389be403a69fcd3f076634ea368c32b0da147f626e8100a3f7135c6fc4f01a3463c0408351f99f623c0486347b7844a1eda8ecd22706c947562d28628a3a70cac8c451bd86b21ba28d5c54d0749469e1a6902aa3070c449124709859e1c22878c64521e116b619a85aca1f3060c87c50178696405a29ec32f0a7945ce184805f0b1a0bdc0dc477b899a1dea8b8c32f22c2460c1334d6382d2056c6b151638cf211d28a2cce90f1944fe24e848b127144ee19086caa25f0cfc863512980a23b525e6c08f179900360068003010537fe6ff84f4a217126c49350dd893a126c54d50b19cb611d2846c4bd095e116a3a8c7510fa1419617d82f104c1416e1a087569daf056c6114c4784923b5a0acc32f02b12fa66238be8a00b0c5407b4ffb862e484a7bcc5270a5609827abc529072d3d1632f866514c53cf632f88aa97ab2f54616808f1889311e623816302da307a623cc2502c2311a79dc701020937862988de09d971274245849b151109767d2845904ba115a760c2091d953a7e1ab867d246139ee18b83609c4301247db4dff8e36041a6f2c33f1bdd338e127910a99b71af41138f78998b47648eb8c1102be47e2624c5330c9d2fa660e8c3502ca30b253fc49d0926126c53f4ad5809601345f44a6f841229ba568ce21227e0c323a8c75109e929be0fa81ff11c929ae131860f0e7a458a512c48b093a124c551468f90d63c0442c46818692401227ec63109f918a627091fc8ac73e9482c8ee108050a3e259921b00bd080609582011a6909fe2708e9f0da508a60549266839304540c6c01b031a0d4c0e4827f051e0b6c83e80db1cb208a41068c9902220ca40e4827f051e06341a982db20fa158c07486bd011605ec1868ad5010206ca114c1110652072413f828f031a0d4c16d907d0ac639641528229146d158e72c80db2252343a147c37104ff07240c6811106a60ca41b980e904fe18a4666427f8d7a022c57f81cb1d261a3c37441c9831a0d4c088832901d21af40e4828f0ac609fc340817b061a09ec0ef46818ac609fc8948cc084ff06341a985631d5a07241688ad104fe3d14340820d23a51a061068abf144a452a13fc1110ac60a3c13f817b21f509fe0888329031a0d4c2b181c9051e03a435e912914d60764186827f0d021baa535c1110ac644a40c683291d321a0673d8043187d158e1b881c8851f07248588371225d07260c68ead06a6044419480e90d7a0dcc6ff821114d63794568828f08a207242e585cd15fe074c186829f246208b406c800316de04e42b18f8314dd158e6f28111209e1a046248562851f29ac147818d02220ca41a9837315fe3b02624c52719c51a0656b89410b223312147c18d0cfa1a04756811106520d4c5358ad106e637fc1088e9918923cec0c6835314d6044419483731bfe08447568ad10d0219f474c8c491e8a416435e80e9051e07a41818cdb1eae03640228f3c9eaf144479e4f3b831a0d4c7a28de515a23a4c7f38f5700863cea7abc18d06a63a4c7f38f451bca2b44043800500b23cee79d85639bca158c6d24f3b957e03346014c499bca3334088904f096e12ac25a8de5039639ec2c5804316de31242b18da50a52149c22b861f1b59312656b89410b22312273dce93096e12ac0438ecf000a39ec080428f851e39a2568cad1091e2af2535c111065206341a983731bfe3ab435e80e90ce63b8c0e485cb0b9a074c186829f246208b406c8b6f14d63c16292852d0d5929ae0c687a7096e19cc06f8a6b0ce61aca6ffc08b1bfe3b066f28ccc9cf7389c0624dff831a1e9c25b867301be3b8c088832906a60dcc10d8ead010245c46ff829f05363b540508003018a389c2c08f050d6537fe6ff8b0b001e389c73d84069c6303a47184e5981964512718c4e90701385e1a292568f4714943d14cfd862e37ca30fc61f247227e230fc6210c3d338e666869f19c5330e66e86a1199932e62328cba91a70a444694caf8086385a643c00523f52b5656a8e1d0a6204fc5c8c0050006021a56ac0331d9e04fc007850504612abe27786d494df32bc654815f198529ae2b8852908620ffa2d6c5ad0c761b42469c0a10f7f185c11840f98636134c07c41978a5a195a0c6c01b031a27ec56a820d032e29bc37ec311067e) (ReplayFast.packedGroup 6 0x146c5d3454388523f52290c2d30c59145e23185430ccd092e1258fe886bb0cfc188835d0d021d4a250c34b1d4a16fc241c7230f290e2e213838a88db16a430343cf867e1d5a1c6c3210b221dea1c5c4cd217504be2be812f0a9615e21c4c33109b6412a159c2b310cd0e1e1a986ea86bf31841db8c5c857303945fd42af9856057460d423781c6302a105c3e7080906361d780608293038c69240b38d4e02cc627813187aa0182096c1a91f4902ce35380b3189d02f60d49130816702cc35186a70292364c6d680bd08c20f3c6cd84651a2e3a1466640bd8a420ea46cd83870eba1d9405e8d5b1cb6011c68b8f1d01c233c205ec5471d9102ce3538d930a960ebc799405d825e14a429585710d4e152c1af805d18ae0ecc9098c1b0cf205746158c5d00aa055a02ec35f0a5214ac02e8d3b02ce05746bb8d5d1d16333a02ec05d017a02cc2c8835f025e14a429585170d4e1a8c2a583bd0766371c0968679238e49ac3958fc1195504b61d98517079e39946b48dc0816704bc29485250a561a9c2a58db71a8a0ecc02381571b7e19e41e7405d8d4e39d4627805d240e04bc0c682b5091a299433c8a1280bb1a8c35385710a5614a4097920701661ed4098814907120ae4157815d025a00ac02e8d60825b04bc3538f15138219e424189f081671a8c353852b0a5204b428b869301661a8c3538571025e481c09885290a5634fc105802b00ba49ac6b083b302ba364a105c52b0a5234fc78a845d13ce0ae46778d92826315c47cf4027804e04c2059cc571836313c6358027057202cc3948130825b02f4105818d0ada14ac0c382370716088409785290a4a15c428b86a70d461a4c0968d751ade0ecc0ae8c371af6354c92b83ce825b04b40958193094211b41c683bd1aed0e366c1838d1ae512866178c3b071b0e3437980b288db11b46b68c8302ba00a402e8d4c88db0ecc1c687610f5a02cc6be8b8519090e2e10582211a690e2669d84411a9108de05e820b031a14a42b686a31f3636342208d76825f06342b8812f046e481c52a42378d461a9c2b8852b0a4a14a405e812f046e0ae41afc5710d4e018462742378a2e1a4c1af838b04160abc1c48236871736b46c98d390292009c05986f307150e26822865b0ce6089c54e9175058a0d04706907286bf481c4ed4237944241144db412f817a063429485250ada14ac2b885170d4e1a8c2a58389046e04bc236835f055e26da097c673017a152c35186a70ae214ac2b685250a5206341c482370cb611b409789dc88db15c42a586a30d4e14ac2b685250a52063405e8389046e082c37e423b867e37bc1b2412f841604ba11bc9c3047619cc281851708da295c71485b91a8e08dc6e7446d94ae20944118d931b5a369c69c861d0b1e3f243ae86f10b6e173c6d4423b938628241548dad1b4e34e40a485910476292c4868cf1095e137c22b8407013e020491b43898a2e0e242368a0904660ad41af446d8cf2089c526917504c224346b585911b7e35142328e5b1a510e261198517058a0d7e6c98da71a721644013838883fb45746eb412f86821c5c7fd40bd831a15b42b880bd025e0b14528412f817a15b40c682c5056a283c33c848d14c102f609786a30d4e14a42b8856d031a294405e8a7d029346fc6d6412f8d4e15c42948f60817b14a409780bd0d461a9c2958265017615c42b6920708da152c6c9831704ca02940fe88bd0292219c70791a28293052450e8679150d07f61d98d9b1eba313a0a4c14903fa19cc2468a1c83fb123454b414988c2141432d86db06821a4482382270fa645d413087591ad60d7c6cd81fd07662482097c56d031a04bc4e482c50d4614a40a484af0ada15c409789d70d4e14946c983bd0766367c6cd8c4f170a137c20341498ada04bc0c689c90d4e15c429489e3029246fc4f184a113ad05262b68571025e275c0c689c90292128615789bd0cf2120c4f641498ada15c40978dfd13ad04be35186a70ae214ac2b685250a520634903846d15a6294415c812f14fa189c6d6412f857236b4257843f05720c7432d8d91189a1b149378d39025e3bd43b0877f0942052450e8673152e1d461a090ff208d128632d8693247212843a8904682930cec15c831d04120d7c3a98747019e0522626c2b91b4d2b4e35186a70a4a14a45698f89189a1a9c29585290ae236442a58f330ada06341548237141e19e47324d919b2608dc69d4c4d857e12bc6c883b309be48246cb8c4d170a101a7c4c6a70ae214a415c8f618a963ccc6c94e658a5214ac69f83cf183537f629486a70d4636441d98f6095a71a8c35385710ada14a40c6920708da152c6fe8f8914b6189c56982a9141e19e42418a6095a70ecc6cb8e6515a53e2635186a70ada14a40c68571240e11b46fe854b05723cce1d98f329ec31a8c35385710a96365c7328c4c9e67313c7328d9a9bfb37f452d82b91b2537f63138d9109060ae41548a610cf2283a6b5c2f105e63ccc6fe829888db14a42b685710d4611b2569cc4108823132236ca950936123424a8ad3158e48a4559418d8a5214942b6852b0ae21a9c35186d1031a35ac54a80611ec2403424d848d092a2b4c563846d15653d8615f82b513fe3e24520446d88da135c22b4cef8766365c67784411ec135866b083b31ab935ae35385710a5614a43518525031a49046b5500d9882)) (q (ReplayFast.packedGroup 6 0x38b2582c2cd1f852c0e1a690c69603133489d4afd83fe432257dc5730d65049635c834d02492bae1a986e895d31334569c41f09e92a8e0b38d4094270d2c2df90108f570c2c3d549c19a823b5c619486782b605a46124823a23244ba3e9d14509e91c261928708876b315c62e83b518cd1ed619e83628f57008c0da479f814a01c4079479d863e064407b479586560dca2a0c2110a811e1e19f83151c0d1dfe18882bb10cd1dae8978ded21651d861928760879f133c18a83ce8ed3089c430401986b63dc2009c5b50821002e0098019010e002c3b3c05917d51d961a491f88ec30b4c1b944b1859a12c23afc5a5209d1d7619b918903911d6e15d83608eaf05d489e472986e2303a363c1f10d8d1c5e19b81008e130b347c946fd862e4562131c32504c51bc627291168d47138422c4263844e0b3413146a1862e46b234ec227059a0d3c14c469b8ae6182a333c3570e1117fe65a840b196517de26d85e189da13ea2dbc2111c75164627584748aab195c35a454789d611da2a0c3511d7d14d626d852189d613ea28ec4ef098d14661d983bb18a912c61929002888f0d146ff444589ee131a08fc3bd0766316208ec11d023e1bd21c5c34907150f4e1098fb487a30c94290437d841a025a140c0a5234507ce038917e806b00a401a418d87ae17fc2be404185023d0201fc4db241d00b601d802316063eb2011c023005a0df401f8b970e2e2e24020816d176501061be802d00461c5c5c4803f172e16442a7816116fd00fe1e8802d06fa008c36c82330b2214dc7d2818d096212fc12b872b176e116c5a284450e2e08d45c483d31766146c01f8bb50bc23cd45c482a505f21aec22382d3059e2acc4638a5b144e07cc1918867246a263a01fc5530aaa15445d78041007e2ee2223cab10bc2058c5da855516fd0f4e016837d00461b6412b8bb70a6e1cac5a28445096212fc22d8fd507a2164435e85490ad215ac57d8bb487a300b41be80230b221b641e98b9704ae2edc34d869507a10f4e34c86a107a32ee42a58bb286fb0f441e9837d1fb61a8a1e9c0230db20df412b8afd07a3432c011437d80463e941be85370e5612c425f845b0a8608d41fb83f506160be47e981b886fb008c2238fd507a60f4458680231f4a111c1fb830b05f20fd40dc8fd508560f141e883d30b2214dc1be86c10d7e12e425f8b1315fa2c1434e816515ea3b142ac8b110d6211d458b866708c62b12223c023071e10260308b1a82430f24755403f8c1a3bf43d5862a805b2c6c0168023088e00942c88555024200fa016c02d004a1462016c023005a0f2401d8408805b388401641218046164409085490262145a28cc40b1665145e582840b1621111e20b871700451106040811088131e6459740238046105c39441ab80923e72011cbbd00462ec40d58b1a86031b0435e85530bed00b60168f3f165d09be024840883570f34710403f96622cb40b18b28804b00b43cc40238e522c6c2db818d005a009429a8fdb0dfa018c09e8693007e0c0428e826f168205940b68b3b167a06ac75981a916922d2c58e8519004638da180c5b7005a0094031803f172605947a68b7c84df009403180e5174900fe5cd8f4701c62d8a012c5b7096212fc22b8025007e09bc7d78b6284df038c5cd403f8eba2d1c7d780e116c5009625f84b108ae00b40c685410a8e09bc5d38025007e3d1c5b44025831a1d9c3b5875f0f3e00945a6875d174205940b686a117062e340d58eb3178214645e3426f8eca09bc2208301031a150401f87670ebe12fc25884570eba111a180c18d0a8200fc3b5879f097e0e6425c80c908ee1a6c35f83010d7a0c1c14c86910aa2145c0b28163173e2e1c28c81ab1739145e0718b7a888309bc3b2869b0a8e12fc2588457005a11047a38b5702ca2d7a220c541005a063436086bd0ed23ebc5ab81630ec21d7459b875b0ebe1e742b285190bb238bc5b3426f8eca12fc258845704de145c220844516c22d0c37887568a2f1d9413784bf0962115c2db85168ed33d1c5b045178d363e7425c8399097e11d40228b6b08c6145a137c4b9073212fc23a869b0a8212c422b85b7031a119401f87690f0e09bc22085178d562a8a137cba916fa183413785168ecb011c7ce476196b606ac5b2475d805a095428880c48eaf2df40b28b92888f2f2c5d6844716a11cae01b8fcc8dfb1afc35d8fdb23ea193a2fcc5bd0b7e2a5a2dbd0f3163506360c686fd075e17e47ea85b68e53130c258840116460ffa2fcc18d0dfa16dc39587291f9e3f6c0c686fd075e16442a5875707ee17e4357857c8eaf1d74582472b8e5214ac1d787570afa15ec2a485f9164644c40d4872b07ee181a3aec3b716111cae0c686fd0b6d17e626184b10e563e9420085f9080d1d5e0c686fd0eae1b642db4757896212fc866472b8616130c17c84b10b5210142ff81b88e531ca40c68b0c8e531bf40c683bb16091c5e26184b116aa04b420246fd8dfa013c0248ae88dfb0ebc7db8b1a82430484295837e8bef17dc2e746f38ab21a1a378c0371fb1111e1da84468d8b3a4c7f345fd9d76287c1588a5286ff1b0435f837f240906ae2fe81aa8d4703945754681931216e44c141ab8d821aec0d546678d821aec2ec85db161e06ae0d591b48b6f2c041d98b0480832dfc0208bae8b231b0435f812106fa14dc28a45478a3a) (ReplayFast.packedGroup 6 0x241244b2980122ca2005c00900150dfe004837e972f00245cb427f801209fa5c9c009172513f600484fc971b00245c64b8980122e22036c00900d92e1e0048b8696ff00245bf438180120e025bec00916f92dee0048b7a8b2f00242cb4b6b80122daa5b4c00916d12d9e0048b6696cb00245b24b6180122d825adc00916b52d5e0048b5696a300245a8447d801211f236bc0090dad14560048514803b002400e4e7980762c826f6c5bf0ead37460b081671819342607080e51a11369e2758e469b4b33740af8cb69037206c73c4d679d5237b46e84d5b8622369a157c2af189d1d9e0ae8d66802f36946ad815f1a71004627590d2801300240088017010e1d9a766cdef1fed34ee26b8d3a9d933a94762cdeb1d7f1e345744e9f9bc637ac74f81069d73489c7fd438d884e0e32759c2250de93a7e81e90da9d3738fc85846e786562e320a9d03102a61b9a748c6090b02182a745d0fb0b1a1dea149c293051a0c32742c3c70ba539f6116906c9ceb14dc39543c5878a1bb2732c66d045e0a72728c4b7096a3abc8cd920a9c77138431e86290b3e164c36986ab05e6159c21a8514941b0174506427b84263872051c28704f6028a71bc5490a563cba5b1c6d90805179e18b871d1bd637dc3a9878d24b60d8c2f384f48dd32d8c31e86e89c630c543a987551bd61c446ea80e101e92e261678b88834b008c0d24b9f89ce2e7a3ddc3110f7503ce26980f2976b135c2904127824e2ed23d1c5ef0f45336e2708cda9c5b00ac7a34cb3864e4702588c3591965148e1a78b10804f148c0134b8385fa2e0a456c2c711591eae17c87aa9c4316748804af180462bc2136c34304d90e0635d838085db0b9c17642e385c63c425b5c35516d529b61998a6c97130d545c44e0f868a4962671c02319c5381e1a291b297070c2c5c14dff89de30dc3754dfd89de37ee1958353189937861178184989b313474c4dcf866e38642d88081046a3f6c8724b1b867e2c6a6e3c35320f9370621591269b7f1db414f4db782f6493a0e0c1eb038233826d6c6bb1d3536a61ac830c983f30440ad8c1e9b4f0cfc91f88589b37136c27d462583ee08ea30ec35505450f3e20e83ce89ff189430e84fe9afb186c6be4d9789da434a6c8c68308f1360e276907a95eb057c57a4d7d814a47ea6bdc07301e135d6216860a9ae70cbc8fe471789d21c5a6b7c12b1a69070666081c1196d35b6674870e9ad742b41864d6982c630526b0c2a91a7130766168c0f02ba30726aec42f224d354e90580fb1d5d353630d82409a97083c11d4d4983ee457a6a3c4d709f508a615f82289a8b49840874d3f885213ea69dc42f09f534a68fb810899df136c869842d0b4a40fa66dc63d1bf1333e277923c96c719bc3348b630c5132d65bf84508cff19fc5e045b3854e16ca659c5c90ddd2f362a68f088a332f845e68be4823f047c28c8c5095cb2b940834c85844e4122641c4d7071e390c25e845894831adc268874c944f0cfc0fb915b1d490e6e20d839b08250b8638891e4858f0b8408a82e1141e320c4de833f1bde289c5208389147e0b841638a0e99070b845078c25867e28de6f7875a944f0b84507896b867e042418b8deb0ea60b14859481b9bda3a9238dc85d0e362b4a170ca37083e30943c6878f1bd61dbc6fb8ea512d60d4419480e91036042442e90ab05c2290c51786bd20fa13bc51f86eb0daa15442da85cb1c62104452083e52016139c2638433144d28de0868a36989b031c3754c3b8b6a3a72612c4f5092630945134c378cfe19ec28a4c25899e22b42668a41066e127485b8a3e97f713b41c34bcb88b642f422b4bc79bd637525e0c4ef0dcd2ef63a6871d218d2ee626d84eb09f618a431e83f5201d2ede27684db0dd6031c36a41afa03e3a920d2c1a5035e0c325dac54b0c2e14525d9c4ed01192ec6255824c975f141c16782270a1214045b54bad9f4a3784201459b866a430c2d68e410b361452063c5511c8216040634ba98ce643521d3c04f074d2e9e2c085530a29112e75a844b0cad2e862b986aa8dd342dc31482f305e23a4437485c516c52e7e1c9807d08012e762758f5897371a3466d86868017002c6fd4b97801645c2568c00b15a109fe005827e9727002c8b044fd801613f25c6c00b1f2d2e260058efe80db002c0364b878016352a5c2c00b1f152e0e005914c96ff002c8814b7d80163c325bdc00b21ad09de00582768b2f002c2cb4b6b8016439a5b4c00b21212d9e00590e296cb002c8524b638016426a5b0c00b211d2d6e00590a896af002c84c4b518016394223ec00b08f92d360058ecc8daf002c36b40c78016031a28ac00b0a290076005801c88a717ec2294b4b89de19c4373403180623f425a4d1e915052d1e2a791c6968b008c18582f903660ff43d54b4382b62bd2340c681133216e44cf46818b7e16f456445f98bf21a025a0c02f1d712cf6280868695ab41c481089da8f770aec3b540f3815603ca124c00b06aa05ec1138e010f7603b48b98249003a2b548ed4b3b86a647fa372c6e50d0d2cde01d8fa51f6a3eaa599c57d0a962cc602e8578833304ac0cc4b2f800e3ba2596c60f24612ca60058e9f00d90b1e1638b1d84120d9258dc2031fed0ace18a82b28eb70c443ad4b1789da1b9a589c3570da92c161a78b0496230b3473e479586a61e52587c3510422))) (q (q (ReplayFast.packedGroup 6 0x20c2401c37706f22d2c19f85b5082a398408447f586ee0de420647e18b8a2d2a3bec41f081d1dd607c811485c70b8c13945a589c237ea20cc8251076474c41f4123900a006c07cc419087e048c07c8fb71f85106609185a5083220a407c848d1049106620c812301f204343ba8857091a21023bac6d7024603e47cd81230d6e1dd43ee84d506f60de425487250e323aa47528fb1211220543fa88030fd60844384477597f6196c1bd8377019a11ac3f0877c8833048c2d280f90832209424688288833106409180f9021a207220cc419106e048c07c88110eea3edc41a4811824603e47d5883c8eeb498407c877509aa20fc1a688108eeb1ae41bd83791025106641b85a5105e209c09185a5105203e4412837706f20d345d1883123aa20b42dc8419081a1dd439290c697470d3409185a510521ae41bd837909aa2ef241bc48f024603e441b86931f55203e1a4840e8fb30d0c0658fcc82472e8c09185a50fb220cc20783451d5a203a5d1c1230b4a1f6441980f9104a365c20c882c8fb3169409184eb1bd2434c41644f987ce1452091c4eb1ef613ac86980f9024613e47ae8dc7092a20ec6f4884089f320d424f8849108e371c6f4884c824713e420b84eb21a603e420484330fb202940728e4b07ee0fb42638ba3024600f23ecc10d0fb2127c79947d981f220ec3ec8de91e82103c4208771068a1b5c7568d7d10413cce086837706f23f4c43687e31bd23d0443a8b990ee21b5c6be8f329fa70dec1bc8dc724c23f4c43b87e70d6e3f668d184d51ed53f4e1a6840e9f5f0cc41ab4d7d9bee1c448d18d7d0ba916967d780f91fa620ec2d28fd301f2123c00888369fa7127c2d24fd189d63bca70cc64b1c313e6e42a848d107d20763ee848d0fb1204620d840e8b4b20747e8835b01f216946cb90d3021e0cfc084884109d61c7c41b86f9019a12147cd8835102214f43dd88009fa303e441e85a58836169240ec81d1f5f10842d2481d90da03e441d841b103a3ebc438481d89b213b43d385e1103a105c19d840e9f9b488404b4fc989ba17827e1c485106d3ede24a848d10853ebe1a0840e9f57123424f88529f3f155c3764f5d892a125c41e4f3f8d720dec1bc8f5c8ee70d645db42e185c21d520f9d02d0ee61322042c38f010a186c87a84af0b1a07cc7574a418c361b342fbc58d21e913261bb83790b72488a07cc4290992290407c84db06ee0de42fb883309f613ac42b80cd173210848e9887081f3132407c85f7082e1692731c337176d169619f840f86ee0de473140f9867e3cfc52084c906ee0de4084871d0e421c4437d840f084221c486991890b4a33bc25b83370662443c03887e7101a03e44264f3f86ee0de420b8e639cc60422520c37706f23cfc20b8a409e7f3cfc26484db09f613ac7b0834d06ee0de408487210df6103c210848510a13cfe26484db09f612dc25a8f3e9f2f003484a4f3f869a0ddc1bc81090e421bec20784211e7e211c7b0d1d31eb3462419b810e9e7f490c3c9920b0f623aba520c40f0ffb1ff43ba481389521ff6392885c899310a426447d589520cfc7ac44c98ffa204c26487d509ae13ec25a84b709da290426a8d530fcd290640984c90ffa1f5426b84fb09da215c35b837b06f212a43f0c72521551f5635b837b06f21f843ea88430fba13447b590d88fab1adc1bd8379019a121442687db09aa123c3c08b1d10921c3c1a28ba90fa91f8635b84dd021a13ec276884d10ae20cc26880cd067e2c72264c8130ffa0dec1bc84c9019a1f844218a41220d1f8640984c9019a1ff426b84fb096a12dc7cf86b706f60de426a83230f021c3c72844c9869a1b6c40987fd0d6e218c58e8723099213543e884fb096a12dc7cb8f3f1f3e40ac7d58f610fc61f841c78eaf15563eb60248f129f571ff435b834d163a132427d84b5096e354c79f4f9f9aa61f727cdc37b06ee19942354f979e7e0dd41bb838f1b613cfe3fe86b7069a2c744318deb0ea6134426a86db0fb6043479f481389d63dea3eac7d521b2204a58ec37b06f212a439281068ffb1ff442a886f89d63e223fec37706f203343fe887709da21bc27d8417173121be26b848510951ff62478873069a03341bd8377218e3b9438f8deb0e4616d437c87530fa211ac32d85b9202e21bc3fe8d5d0ae608543598831054a2c726c8d0b30ea637ac19f8ae51d5203246c888209f2710dc03b807d009200727c5c31721653e2626c8d3e9ec341043f34f5da00e40b27acc72502113d061bb8379081d3cfe426882704123fea1abc357176d3cd61928ec69e67032c7568a449e5f03ec92f80c49e2b068c6714eff844e3f84133427b82f60bcc11681b504f600cc00e4a139dfe12945094f11868605140fa81c29ddf0de41bd874c810b137c8b685d5014a1f0c0428eee9e1b166428a4aab8ae610ac1f149cb85560ac44e5461f8c3e27dc555862715ad3bfe1a5841f0b7e3a3a77ec5a90b6d3bd6189905a989b0d4c19584e518990f3e10283ce9a23119c2318d1093ab006c4ea4ee9806e461a76bc17b03d1345668884631a291b9e37380a9015e22da373c8a101562742004c0090dcd38ee0048e3a8dd300243744c4d801231326fdc0091bf537f60048dfc9bff00246ff4cb5801232d25d3c009174d30de0048c36818f0024063459b8012166a5dbc009176d2ebe0048bae8493) (ReplayFast.packedGroup 6 0x3bbc3c784f5082e39fa07cc40f06f20dec05884cf0fa903d606380b106ce103c267837b06f221dc35b832301be12a43a78eef014a1c643e1878f01ee175436684f500e2186c6ed858d082e40e442640c7879e03e421984e101ea13bc08990a703fa1b4c31a80c7178219fc17040c7818e2e9c23a41fd89de0bc417b86d5214637fa089c4ef0866138435d843d1c82191c17882f71bfe428436a40f581f213841e780b106ce044c43a8499108203d4052916681eb103c1b38793101a0c6c27080b1099e0dd41bd837901ea1c3c38887810eaa0bac5d58b4f244a115490788328227103c1b380f90f26203418d843f079e1b0c058926119b60cc485b8833014a0cd419f81fd040a1fca07cc40f01de03e4089840d86ce02c44168836879f02c43ba840d0162207c058848b24c20d9c058840f10ae20a485b86e9066a21441e787ea881b12740584367891202c420784cf06f60de484f878f09ea105c24e849b081a20dc41e836710da02148e98872881b0d34058840f099e0dec1bc86b90936124c244909f0f1e13d43a787c30f961b8420c840d106a20ec93085dd15ee20fa206c40f0162133c245840d0e323ec424984191e7e214440384c9108d10661bd83790162103c84f87cb0dc216d436f865b099e1ae424d840d0e323ec4244835b0f1e13d420b874f0f861764272861b0baa106457d857305a6182484982170fd11396058840f099e126c20687191f62122435786ab05a615cc40044898162103c267840d0e3212243fa848b093a3ec424d8829105e1ffc41284c98c8a4692244c0b1081e0dec1bc909f081a1c643aa831506820d840728dd684ff0cac13f44498ade182a20ac64504c5103620780b1099e0dec1bc86b909510e0627e86ad0ada455c28a4377845e4312198c84d10ee21c43148e3b0b3e164c11cc6750cd61452058c0f9016208e20f9c2cd22a1037e207837b06f23f62058c0f901be21140588869081e0cc426a886524c2474c42f885b0036201418d80a9058613240f985b90ee21bec17387410f9e090424f86dd0c3620e48d2884e866303e41bc837b016221a435c87810e1e103c07c841481bf03e405888690d72103c1bd837909a6006c4028f6b10d502c607c80df108a02c4242884e81bf03e406f88650662217c374885b24c220ac85b83350fde081431e84e1222e2014058884f1ab6205c36387f909c21b4c21e82f30b5616645bf8cb5086a01b2198c0f90162123c42740b1816213bc07c80df10ca1bac5e082f106ee0cc42c0861886ef03e406f8a7b10c90cc607c8377108a103c05884ef0dd60d4c41583590ff23ab440b8bc101be219430d85b3100a18fc5ab885f0b8a0b2442d81f904750b8635e86d516ba0bc41c084c70b063902058c0f90d06205c338885f01be21941bb884505c202c4402833109ca031a058c40f09a60c6c1128623055a02c437f844885c303e42778e99105619c442f8377108a1a0c40b840f05660b84207437781f2037c43284ef0b4a08e672a840e82471a0c58840df81f2037c415833f081e0c8c26a86b706f60de43c0874d0e1e1d4c3dc871d200a468c75280710ff2468485986cd06c608e42c681eb0f3a20147da87ee81bf103c26a86c30d6e03e41bd837706f2048c42f8dc7109e1e043c1874d0e1e1bec38e8fbf10b23a9403888170ff21e9c33982d11dc6037c6598f19096e16d4206841708023b4c2024449881e0dd41bd80b10891048e07c84890c42048a244c40f22d603e420784d5082b3ec4091440f81f2045407c8489081e217c24b8845091e213c219849f10721f7c1ba81c900362014161920b071e10ac07d8db31b26323404783711aed103e24480f9082a219420788450c4e201407c84890035189e26880af0c4d105624480f90eba1f7a207c48901f210543ef82350fde138c00d88050eee20ac194840f0fb60402207c0f9081e203c3eb87f88fb7105407c84890fbe105c210841b10b620e42b9838f24160f8c7c983d88eef0aec19f8d28882b122407c87df01f603e424481c9091203e43ef877710560ca405284150ff21f5c10a88132456499440b441581f20ddc1bc8ea5101e1c8420b841b0df620e420a8eaf0b6a16fc25b8e9910d11f5e07c834d068a21a440b86731e3207223bbc33f0eed1df62338dae8eef03e424487df017628dc40244898912124c24e848b0fb61f8c3ee84330efa1f9c6e38ccf0fae20743bb87e4903b138431e9117179512263be84888feb124c41344898fea1224249884c891320743fa848910911dd6249848b1085174661b8dff17820d642a985d0891303e43ba8489105a04523bac4e91bfa1dd203bc07700fa0072424c49310951fd640e87f50efa421c43b848b10aa2044219858509de202c18882bb1b21202625784008feb20743fa87fd893a21ca3fac81d1092202424e849b107a2d8443685b9083a1ff43fa4849893a207e24588529013138c24e848b10e621d4429864b1bfa20244178311057613bc19f8ae50192032c7798683103d20de249849d109120b6249848b109a371c4214777899a1adc1bd8379067e1e0458e875301c63e2a313c37506f6189c6d587770891122624488530922210a244c4890902212240ec4cd0d6e0dec1bc841f1f2213d240ad1d302291df61a6877c902703e415f81228c9713a4219864b0176116a408c8551b8e)) (q (ReplayFast.packedGroup 6 0x1326266835106521d841b9922b054a1324213838d09ea1e346f58ea91372240c18e817b1d151326517834501963aa420f87f70e42124c05287071542024c2719134896313345648499884e13d43c884878e0e0df2206cac7159e10340f58371229636243818a331bd6041424e80c915963b8c33981d3053d1036194820d081a1274565440da456362451942ef824a009408882ef090e12640f584cd081a12a621384f521721e42206c40d1331126619484a9093a1262254c353099a48ac06d91cd0952109c1c587d312cd12a64cc8a2f019605140fa8d0289332b141c5899a8923109c7c24487933e0e2c56442ef933a2b1c09cc427079d04960888329004a04948608487042a0bbc80181392302124424e8a31127207fc20f91e689233c642e48351042a19bc244c6690d4e44ac5c185a10c0504e678c82152006172435e922b09621ef4142817b0302021c00180430272127449c89ef03fe04ac60742ef8d6e0d4410a8489146a0d140658ea9056a1c7c3918749093a124c24d8acd154e2a341e8857313e60c741128e0705de09c432d817302861aac0f086410c622da2244c215065248ac24e8acc83e707cc4f9448786522b3c20f8487146646041a28afd1275121e78c85c9042a400c35e84b10f7a0a2414289f1161e060449d840f810e04ac0ff8003008604e46074125804a0444207812506e2127409281eb081a267c4cd841f23ce259c7718673090317d43594125899a0ca4764899f083e2b4c79d878f019637dc4b3922b09620492211c5a91d45106620f8afc881f2674206c41f079f0d24089c1f521910096088802502260f3c6f48abc879f085c1a38db7132d0dee38f8749245628b472c82ab044a09b60a282708227044c1ba826c824b103c4cd4113804a0444092811286eb447475f4125842e36da089c0250222044c0928ec502df271c09dcea912cd04962668217065248ac574878d0f1e37ac6f18df7138e218c86d899b0f12032432d8b0512b1044e1a3899c804b009456081c9126a04441948113042a049406d8e5903fe343a092c215003627ac49a922b157e07fc15f812b0c4204946994113868e265a012c111004a04ec1a8811306e209b40f5816f071a0dd415f82b5059627b45178ac50a7a124c5504375871a0c846278ebf1bd60dd47548a2e86eb0d3435c8e9f0ff6052c1118f131f3a1d2c645818b1a7105be1a684cd126e109c74684f51d1e196c3c687911bd61cbc4318ea90192240c7dd829f11ee050c18e82bf02de176c3bd4113804a044413684cd06ea0e341bd8113079e28bc15589ed0926126c55090f1150d0f3e15f849313da14f4550437b893a2b12089c38d022628bc67487b90926126c5808aa1150e43b4933411386420e3426682d1223a07fc3c687b9185a124c27a8b010d9a01840898aa086eb438449b426d9bd22b1a05bc0db016e28ca09dc13b04da0e341a3899884db23a48e18936827726748e18ac6804b044401281eb06e20dac10a813b06ea0dec1e78321081a09b415a896684db1ae44e38175203a09b432d849b15f62862206c379057e256429e849313150f3e1a6901d2192196c2118afb12390dee15f82b513e228cc29e8493154904ee10a837123dd0096088802502760a94194862c82770ca409d837586f644fc1ba84810642127435c899b1462271c0ba826c86eb0a941a7837506420f3c1bcc34d0d72271c0ba901d0cb648521bac34d054a2b2c49d899d058605d44e38b2513e104ee91580db06ea038c68741259b1a04ec69a402582220ca40128125083210341bc849d090d044e20b8112890f1c2461f89ef1f4235ba240cacb073a28ca21fc903073a24e220cc1ff06f1049691583d101b610646878125019626e4095843d9a6a3e8461f441981b607fc092c9031276032c2668ee5088e302c2da8417224e0182012c111004a04941e7440f8f122562092c111004a0dec092840d81b6343c065849d146104960888025227e0dec1a7817506961ae438489c70e3a1c8480e8cc10e76196c3d081c302860a8c111812524a60c844f8437b86f60f3e24e899a86f707bc1bcc49d12710096194922b06ea35c416980db1a1e032c48189b90256330461f80251a690dd60fa81ff11d10d9e0958d60866b2c14894852284f7165c13d43318cde2c5a175c335176d0ba68f986ce85c3385c754401f85d21cd400f41fd85a64542089c61b0bed03e619282272046037a07ac0b52415037e38e87cb21b6218c32d80c91609031e10b922a816302c420784cf06f60de406f80c70d6e0c8c254874f0e321f0c2ea8ddb01f2103441340c781be03d406380b110961244240887303fa215206fc0c70162037c35b81130ffa031c42a80f503fb200c4084113891602c206fc0b10916103c1bc837b0162133c3a787c301be044c30d85d509521d6439280f5018e21540fe8315067e0d846ea82c90192333c43941fd818e103c1bc837b0162133c3a787c301be044c30d85d510aa10cc07a881110e61264905883e81bf103c05884cf06f20dec254871901ea031c05280df1bae122c24e881110e5044e20780b1099e0de41bd84a90e4a031c089831506360c8c418880b04c63aa4410411388ba103c1bc837b0162133c3a787c3018e044c2c68af7071e3cc441f8433090e2152089c40f0162133c1bc837b09521c6407b8071211a) (ReplayFast.packedGroup 6 0x80c19f8ecc86bf083c6f8409380e2106c04942e992d6015a0b7c62b0f5a05ba150c6bf1d01092e6f2836083e70d6435e817b046a020419980e903b606ec2829125027f00dc09f41db81d20ccc0408235061a092c0dd419188423362058c0b109fd0006058800082df02c43c24063885e178202bc025032217ac1af8057085a018c10a8d8303b607cc150842d1b0607cc10a83d10ae63a8c6ae816f0b421c3c5b48deb1c660b4434d41f389a207ca0edc057004a018c6c18215085a0d7c09d81db05430a843878deb0d361c2442e850e854343bc0b7893d0e1210fa0edc02500ae018c10a842d0276360c1a8835f064613541e8816f0e1e1c646f587c50d360b4491582f305ea0a842b6806105d2181c2e18b6916ce39949188b2f03b6014428c84239ea20362174c7a316f60794362829c8543182c2c68b7b05d105be26a8fb121de23da09dc215064e16a40bd84d10c0e182c0da85c70a5615ea031c02500ae018c1af40858c8a434c25a8f3080c7108c26480851b2e04ec27290ef0e1e37ac0b78063054104ee2168217011604ec66c8cc10e3a023c83444e5927247a449444c9884610b46cb84c9011604ec66c871d0e2243bc20d891c899310b410b85a90c0e182c2a485d70a0615ea211c36d0ac20214211813b0e3a1c4487790d91251108e10b842286db022c0a9c06117d5015e012835f00ae054c1b68429010a13942c18e9d084233640eb820d1b090db60a9864702a60db48758e9d17f616d42e685750992247410684248aeb10241a88327196608440bd8575050a3fd42c345758812448c34685750c2e0c342c3c05f171e17945df436d86da07ce19382110f4a1c7434d9109159a388c0f945839bd20a82287cacd1c4627ca272cac523d22a820a9c1530ac213920a9c15309cb13941b68ac9226e24da1b6d0eb06d913961938cb3042244243d282d10e3a19fa1b6cde91279054e1a884ed17f61e9c32d8153150e28bc20d82e123ce27b40f5876082a713b47508e9d00da2fec02e8153170e1ad41b880610b05054e2768ea11d3a01b45fd805d203209a43d3840902a60d4474981d703b21d8406187bf09ca1c643e285d515ee186c35a850f06da17945c7830c8a1f33d40708d2689cb13547d890d913bd054e6528cd519ba0eec7b2405786be009402b808b02a613642768d3f17f63a747eb850f0b12140c2a88f0706a61af404590190aea337c66a8b3519ba3cd427285e519820dc466183bb15110a8656691e9154d015e02b808b02a702343408ce082772174752899e80af13642768e9d17f61e9c2b082690aa23f5c80c8f070b12161c02b8fbf0e1e37ac09d405781161e9c038807300de101c02b893711d2240c2ed891c80af1e9c1a986bd064e06ec0a980610db200ec02b82a115a11ab688e870e8d37217433f40c7864e031a0b7c16f0cff3aa451a413b9d4a04ea323ca87093e2b12320c0a90156277a268c3d1042a0c9c2d4817b1dfa46a4305435f804a13442168641042a360c468834d10ba1c743918df70fa21b842da86070b1a16a444283210d920d7c466839d0c4222ac38488a286bf18246ae856711720e94030835e8c83225c1a38d9711a118f610b900289a3232c0128de90842234435e835309da3a745fd85b50aa2196c37b8885064e18f4659817b0c82233426888b908522eec1428e4e89a3083426846418f4e07f445582e1114518f621083cf112d109621284d08bef10bc34d45eb8322043a2d9c0ab1e01158626c84290bc10216214808489a315842f54191804a04340c842439fda024a0c8c0250b6618f40c88d8314ce0d3408487230fa21c84383871d1bee1d042cf8911064210b483390db0b6a196c2688a63201629640ff838f012201c47578e3902b212bc05289c50c36090a268c5731742454c30041919b06299c1a681090e461f4439087070e3a37dc2cf8911064210b4526841b2192024c0f5819100e2419c36686c90b6a13442fb8a5914c6056431089c48c7b00942d9863d12e918fe2d4808122f518f61a38d9714cd189e0478c728bef35742eec06118c116ce01285b314c237a453385dd0bee3f22311c3d90aae44522fbca630852127c52645dd9bd2299c1ac84ed08422ea406d8a0b20ee3f9406585b50b96196c65286f716fa0b8457f89110b5e27140408fb48bb707ec21287d88b6729844ba81fb0692108486445a5871e2aaa2cfc2131b6d165e0409194838b46640e2459384063bd22c1c20d187d07f610881fc89cb2b1471189ec899324e48758ac4896344945cd44a9883e284a207c2170ec100960128114881b0ac4890437b94821b2a177c33f223a08247ef4125868e2b3a031c9c700c6225c07cc2cd01f1018e4e3889712b2388c4cd40258222430401281251586018c0e4801b13d61af419485c9042a18b478c865b05c228b43de828502f60604207893480c704940e48125132e006c4f5808b1d4a1c84383806303d60dc410b8935079e0afc0958091082e2f8c65480711759018e092802515863a94390870706922b0400d89eb02220ca4801837b157e18840fa8be1012232fc030807100c6194c7928ca70b5204ac49a4125804a044409282ef081a12c4264837103d612a42728f848953133425444e583d6107c8f38097145e1c0c77186731bd6074c81d8104899313247c28499899a1262270c20d2295))))) (q (q (q (ReplayFast.packedGroup 6 0x1e5e7b88151064e13cc0a48e570f2e18ae315819d0d5e1acc23d83cb1d0a1002044c089190e03123d1c1b90a6206ca3cec6af0d66149c32b8509165a45947324797a4d2417c15780231f791e5675a8b7688bf0a842ce40d58296035422f4791803a01d40374789801e0114024847b04721efc8bb47858782314a3c1c33f15d914e627e85388f03052472b477b87b200bc1f0477989de41ea3bac32d1c151dc606a80d30a051d76321856d0d691d662ab854b07c1176e32685da8e6b10cc23a80531de514e633886ab0ae61cd209ac1350c8615c429c474f83ee1ed23a6c683053d1d2e27787a6824713bc0914735886613bc3388ccf1782381423a46138cea184a399c0eb2025140e281807900391cbe7ea877903751c0635e817b1b511bfe19f91828dd31c0437486ff14211c967eb86d48e031ba416482bb137d1bfe16189b4846308c428481568def12b47dc46e9856e272a370c227054518ae0ce86af0ba6100431584068b3b16bc2ce85148a07140c00e46dda04e0b8a367c5d70c051b361f48b508d37461c36c83de8d1b08240fa897c84cf099c352825e84b31aac12c86b28cff008c8e546698ad615c428a464980c21462323c49b09262a0a31ac43908f118ae2d484308c4b428c7104613886613f411c85db872a4972281cb4d1d2d13c62cf8dce80eb01d42ed4491893a124c55c427f809e00720e6c4f3022201a6092806923a608720a4c00f0006031204ccb7d0b8a2baa034c21d021a189409280690e2e026404085748133049410e809909d241ac034871707f2361204cc12500d2087408684e906e20724835809909221c5c1fc809d99e603946cf4099843a043409284e920d601a438b81ad0b1a07ac0389261233a18940e4809d0132124c38289df0e66066204ec493125101a610e810d024a13a407486bb01f6140c034809d039241ac84281490c8e15d45128f85089e109c0e68d84829308740868625043a043407d850300d202741b8812509d241ac3158149210a184c2278b5901d21aec2cc827f09e2053426383ef1a82367c0ae8d64839b0fbc9254149824a42143098635043a13a48358b590a5a0d44074832b0d76036c5c5868b061a39a45c28181039a2d4415780490aba18940c681491b3d184e10e812509d241ac5ac90850a5a03a419586bb24d2195430986488c570564315409d843a140c07d812509d203a4930919d210a191c2ba9269187e18bc835852d06563f6c93086bb06e21664004809d1716192673482ae813b2d9c5b5814d013a0a7c59780c48c8f08440bd8a6c80d30874281810d024a13a4907906b0a5a160c2cc80690f2a0964323863500da32d416d4647824a160c315406989d2483c07d864721020d44835852d065603a435d837123da19245c5830d1cd201a46d28caa8c9332d45858b288c8f13a4907821102f6191a281c08b024a490c281821b1981191e2748a6c8c5728948458abe8c4b107c2108abc8c3b2da4303421d824a3d6410e443f829a187210ec1250c4a087419f81091bd61d4c31588cb062a490c21f83628c57087409281150c4a0cfc0848deb0ea618ac56282c921a2373c49b462b8712490c4f68777126d17a615d80a91e6d0c4e0399060843b189410e812524860c4c6f2878686270c4c442436588520e3c1ed421d8c4a049408a820f043a17a419f85eb1bde0d922f5d243024917a61c485eb209e163419f820f0bd117ae10785ea843b18941078125066e04543b9924301160872312c10f14c218946f48a668c4b049419b8a61022a1dcc92189750d8e24422f5c33f021227cc6f5831105761e5a2d6c5ad16f90d967fb8365059224e22f2c2c90c49176e03d801c86270c4c6f94583866e42149038b8d0c5e160a2c3c5ad0b36430c2c1c06d0cde46f221bc66900d903d621b80f489cb16f476d443f89ca10fa2bdcac9202a28ba212c425127915d610681ff126d143e5068b7c8a07140c4cc820711d1140e0fd81ef126d13fe18b864921651396101820714c110fe488820f126d10d63578b330d69109649c865f12050ba64668f3d11a10b8e36c8406836b06d41eb8bea836b333465b816519b9069e0cf81a7061906463808ea4824b009417480b7041a2b1c0fa899d1b062b3c0928a65040624ec2cf88cf062a0bba092c20d158e07d44ce8d83159e10b40f5810d119e217438e8711024a10fc193817b0b523bf409d8cb3036a182c303807100fe15bc5908fcf23262da40798263048a2a943458434824b0f4426889f1127602a418d8d7a816f00941748125016e29940c88ac71b062b3c1a08def06c63fdc18a893b0b3e233a0c8c2e903220ba405b8a65004a139421082e2816f00941748125016e08546c1842d159e217439187d11b0a3304833840b0b6a35fc5e6860885c72ea48f38a32816f0ba40128125158e02dc0c8cde9159d02de35e8e9d17f604342da80b7119e24ec21080730f66387c8c7412585d226740928191004a0ba427f419185d22994174899d024a0ba40128e9d0b6a06446cb8ac683230ba44ce802505c62b2c2128a8b0852022c0c842e38ac22ea454585db1465071617181030cb61c846f58b170e761d4c2da81c485c70cfc15880cb02061c8438f8deb0e761d243a982e289ff359c5198ba909cb2b2c264c2c9047510fe0ff893a816f0c9c659821102f62e3c14280b6885f) (q (ReplayFast.packedGroup 6 0x3aa4223871d1002207420b837a804b3ab401244e59eee139424e89a9135e0e34477880f02aa12144c848df91e626b41c689b2804b42ac01248cf899a132c4c944e58f2620720f8c1f109c9233624580248f9f343c6bf84691b1d0abe1578ff30f9d23162b7914e915f107c2084449885611221cdc39b110122ae32e88ae9147188c35548978d261094330890a90ef05f474b437b9bee0dea43ac8df21262542439c66d22ad164e266880f11c2107c2c94823867e208a438d16f0ff513e682c8ff30c05100e112814510b203448194395880639fc1ca84f890db0bcc7b1478590da1e1462f486d877a0f0c62a486998be0eec62c486580a6036242fcc4b01ca2fe242ac855150a2afa42dc5510a29152e16682271ef215dc8dd854b0a45215e219851c8307060c7174855891a123c54744e99e2e0a8a0a0c33709d241440a04361a44e0d82428d0971d0d16b623d86f7174e39022c3c3590b0e12ac83b86eb0b9616b2420c5c91e3219bc8954737908221622d1c56d0b46182a2e2ce830bc10e9642883a48663171419845ed8f9a2dc442a4199840e17b439b819890ab2e443df485385be20cc16e4851874e154c72981e2909f0f8c2a683da909b0c74759484b8ce22c5a424c0c91fa1211e28085c51969211693081248c7b0c9c31e426d844a09b2421cb930201210639187d113c120fe2e48ee3230119061668f8e8687190445180af118909b61a1826c905f1e44062426d856a09b239ec9e324c227f212dc14d161d04de7a2865d1421034e33c835501d20cbc167844b044e08ac41780d50f5214540698b890e7a04dc00e82610302096a41ec33f081920ee0ff8d348fcf16d43f348398872431241bce89245520d66e3811490670d5476347f19e3a1fc22eec5c70bb909ee011827a9063105c304482f859e3eea267c315105e133c859870f01c62f1a417cdd7062a133c07290b2905b0afc76f482ba1c2242a414c12b19cd209e06583450ffd1cce399801c904b0dc46664191883e0642410c49d092624ba40fc49b15392076249849d1321205e33c82d11b7e3c7a3f9c49b0fe5204e1b882ae8f3b126c3ce476789262ad22eec5690c11066e199819a899f133c71842038406177233fc7670af9096e12d867e8133141c04c40578d86015a408c34f1e691b962a886e4851b0a344d0480f826a07321bbc66d06ed20361e48f5e901708448a8444b86aa2eba1aec53308950a9e153835c900f0cfc57247ab8f564432124c32d049114e629c8b4a8fff02a478045398fc2170429c47f5867a07b47fb47d38cb6410a2eec5dd12f2081c47245dd83f607bc48a44418456190c28a4203841e07dc10188ec8283050401b80330e2d09ee0bd827a87af1fd46a041359ee204d41b6ccb3042205ec19384f30222066e11a808103350dae2e087fe831b137c1ca8458826b022c279818d06da04d4215836a826b06342798f71100a0db422083270222139c7538047036a20147b8832709e604d40c6811109ce3a9c023823500560db422083d70bba49a48d28b210fa5177612a87d2888313cc1b5c4410c4d067e2de8ade831b13cc0888f71026a1774402808b06e20c9c07484e7046a0dac7538047033e005c0c68612833f067c33f8fdb234a49a2402c08b17d517767b88217083e13cc21885dc900726a42df8ade9003126c24e89848d131a2423d47d38fa608340fa849d13511fd66b187f48fff0d4c6ff47fd8aa61b3a3fccca7197a057c65647f59aa2057c6c0462799b2189c660427b829609ec6b547db829a1f6a3f9cea9144509ee117814d04f5147635e851c8fdf08340fa89a88d4710cc35147eb873e152c23d47e989563be23f3c4ef233d1f961f083db0a523af23f1c16d18651f7e1f385d68fb71a1414f468988721a2202dc4330fba1f6c02d47dd805e00ac22c47db808a012481247818f021c5a3ecc07501f6034c73e47d78dee116a3eac7c308f106e68d481b887d731141f58c328fa7355c6c3815f1a6904d609a8f7688871f4c3ea815d17e2110c61047d59826110c5f747d39882110c5fa47678cea2cc200bc0170ece05940b58d308f9f475c62742b98572313a3b3c7671a851f0e7e584748f7f08440bd8327205216da3dec5050a1215e23dacfc508f51eb68c284748f3b124c53e479181d639aa09ad24302691b3e3048e910bad04d67b88135042e0c9c367837305fa493a3c4c6a70c151b3e7b88135042e371c6db8f71042e16a411a924f0b2e1cac0bf8fcf0a021b3a2aace330aa918ae8e888671ad230321f5c161184507060bf801d07d61e420a8cc331846058c62f41359ee20544169822b03fa371c279808d011638843098431026a070211cc2390d65184e20f8cd8838308e433486b282a33dc41938081046a05440bd82111966066e0d987a30e5505467b883270c5648ac6e3808d1c42022c11a84e7010203a427981c1033602d4309850302a20dcc35782fd14d905466e3808d1c42184c39a84b71c4e16bc193836902a21b743c481b30a320c0c2188f5b07422dbc334855c83833dc4193922b1b8e022c046815119820704106898f135a1e5e265871a8c573dc4045823509ce0204279837106d61e5c33c862b0f3a066c3b847979ee20dac1b88dc7011a3884045823509ce020407484f30f2e066c05a86130a061abc35987350c62115433484b71ed9) (ReplayFast.packedGroup 6 0x49844d442bb9bd2064609c8025002626b424989950916203c47988df063237cc24e897d24c226c209cc4a9002604e450081910996133455a8ae1057629cc930825b893a2b7a0acc1f9103504d6066821c8027004c7b8409986a6117c2e6825a802704d41b6813509e6004c6e3838b0b060442009cf770c16004c04c8427016e0e3424e88fc8133004c04c80b702b1109e05b86ea8027184c24484810932122c09284811eee109c24e863d148a0b8475480cb0cb61c842238b3b0df61294009463d89ce03a434184930a3a10cc55b44819eee122c092841f09de03a407780990d7a12042668493093a13d4558878d0fc21ebc3b7834507ca10443f388ac89030264240445f82f6084419385b722e6117a2f6c17b042217b209ac1350c2713cc088860b989a13bc4104159893a27f209ac159026a0e2a0acc1590913371c1c5c48b0249056604c8159091212741c6838a8913133424e81911351056604c849d02b226ba240c49d15b90e2e1c588ee81333ddc305832906a602642408f190b92085482684890c5912067bb860b1b8e01a4194808b0902036c8f5460ba3a6184c7bb81350c7a085c11a85a90b2e3f3c369860a8c273ddc30987791041184e05b8613004a3b24375c49d1405184e1a986131d5a418c27785b50dd6196c24e872905c225b2394c1ef05c22422309c08b0c261b4e2158eca83df07bc3ab46cd96b610ac202424384863aa22e5c46717f9137e0ff812b0e5103d621585ca80ef15cc21585a5071e03d41ec804900ee3abc3668e3885d3137c17446739dc23fe408043818b2a2dec8a483808b9715cc1c7862315f5025604a8fed0209143e2e58b870a1e1aba31dccd708c633422d6c04501b1120677182d10ce6120491542bb86220aec3c145a18c0e149430442fba0fa0bec41c82f10ce22d2c2d686f70c761b4a201c49312610aa645882a90692100a09bc13714ea198450a456d911a04ac45344df89be237433088b28acf15b42b3454b864a152a09bc461026d11262d08448834f008c0d347c994fe1f22403c33f100d141e2838846907319ac41c40998a02026243bc02512b520ae03c88768c333cbc061444b825627a211cc32b0012481c30c85990ad608e2026c04d0895205618c812b055248ba403c34d069225f23f1c1e5029a2e0a3a5c0c9100d1b1e2ab8f088ccf348c2328db88b83140446245859706162a26fc66511550de60f78378899f42bc333444b9c7e055c2a783e088631f8c62f40bb9a4a119c6e440b789e6045405d8233016e13cc40582110e9604421e8cb69044e0b3c2258b6b16b62e0c7e3425d89e6205205dcf71017608cc05b83d104ba13347bb848b00d21de438d84910b82437212ec0bb23a608cc05b83d11eee122c24e849301a601a42e08ab681a7127424d8a9881773dc47bb88211eee097405d8233016e371c2c280d30862133c38d87668863137c2668431071a20aa26fc4df099637a455d44df8862438452444318196109c223425d8de202ea0dacdd30b9d02ee2798111104213cc08a86c706e206d408880bb09be10cc908825d0862107c2be8d411b3e05ac6e246c789e606d408880bb0d8e208624580688d8f137c219921104ba01842be86c6836b22bc11980b710420d64279811506e2289453f8aaf083e2bfc0e981b519b122be279811120ae22bc6608799187d22be10681ff092624b228ec4ef08f211d428e80c907320f945cc4875819a01a2410c491104221861a684188c87112c321863317122e0c5ad8b691f8d207669284651b7520062de86aa8ff712b481b474b82f6066a234cdcd1b7a11a469346c79ffe30fa344cf792281187621585dd16b6112430e464b844e0c94734869c8beb1a2423b45bd8a0a140434840b7891602da12fd24f02210736384825f0046069c43040b7816e07320acc94d0d8e2b7205bcf71004a02dc01281590b7a474c09a8ea50e3a1c440c884cd09360d1c54e88750b8302ec90845bd804a474c0ac85c1032110760f78eda82b313bc74c85b51d4a1c8437d8191094a22ba05bc0b709e60444045813509e6056405d9211083e10c466c41599d9217d205bc4f30222192c37881590e96129426580b70b7a10740d7474b8e3612420acc4f30222430427786bd0e9610cc3d7815901760fcc725474b89de3134764874a8fc3107c85d474b826a17d62498ab30d8e24c22b3c5670bea17ec7e385148bcf2d6c6e945c1899a132c1a38aba8b270d1c53a422b845619c43f08b4b0b82110428a84e58ada1aaa267c4cd09962aca206c493156502de1a38ab4804b00942f38025081a02dc6e38963099e25748e9837512c1133e01285e7016e00942068dc712c6133c4b084cd21c1133e012840d016e371c4b1926112ae132c870440d804a255419f84cf112202dc272875f12c20c5c245840d12b2254c3a58963004a164a2f3c48b12b11396012895d016e255401284cf11220cfc2728961099a179c08444e5804a0cdc85b849312ad02de012849d12bd009601284f30de202dc46684f3022213942c284cd09261c6c4ca40b7804a3dc437882d3064a371c80181eb091602da272c6f10926122c4c98585133900967b884f30222139424e802511de0dee245880e804b474c4d784cd09e60c841bd896d044e0b3401287b9092644ec8aa8990804b0d3c6f587fb004a26c21bdc4cd0196))) (q (q (ReplayFast.packedGroup 6 0x2a7a365c01312d11b0600989ba8d47004c50d469f802628e234cc01314751a5e0098a3c8d2b004c4c6464780262ab231ec0131581184e0098a4e8c17004c47c45ef802627d22e6c01313ed166e00989f88b07004c4fd451d8026241227ac013128513ce009893e89e3004c49544cd80262502265c013110d12a600988ba893b004c44c449b8026265a24cc01312ed124e00989a28923004c56d448b80262b62244c013134d120600989448897004c548444780262a3a213c01313011036009891e85c707ac1088dd911f506fe00989f506ba280474e81f70dae27fc45284d917f615440df8ea51fae3c1c38e83e70b121c448778fbf11f601c419382e303750d7600989f5081a27f41a681f7114a042438e87210e3e1c4438386fb0df2109c05280ab13c61cf44ff90ef1f7e23ec03883271906275c8d781eb245600f44de80cb06ba27b421bc665094d0d7626b84eb176a10cc8fd8459168a0fb41ae440d869a07dc452869302121c743888427014a02ac4f18437081a004c21989f509d62ed476186a2886f123c4f64427a34627fc92188fb083f0c7c6bd41f78026107c4fa84dd021a272427584fb082e07dc500834d0412432220fc9ed002627d420f810d1391107e0fb8a0106af0d3486383379bd61d4c87441f7802627d408689c9083e0cdc3b9835712ba26f40e2c2b101960cfc0fb81c4883f004c4fa810d1392107c4fe8ba9137a0ac406589ff062e0cfc21389ed20fe35244ae4427884e12144f14427802627d408689c9083e27f45d489bd056227fc18b84270ed627b2213c01313ea13b426e84fb082e03a433884330a39107e00989f5021a27244ff83170592456485989ed0ea63ab46f58ea91379103600989fd13fe27d408391e913c5041e1a68d7d0f961c7486d81070cb62122201c403081a057c68984651b29106688a83a107b110366ac84651a09100e7ca8d36871b010c89641e5970607921c5c6bf0d8214521bdc08b17c10af615e836686eb136c2cd436786b23f9215ec43720f10aee295857684bb0bc47d4425b80262b6451e82ad13f5092e00989050cca24d20e4c1c90d2e368434c8dca8393186c34a86970d3e368a0dcc01303fe244a0a0c333169a01d40d9413f8bde06e207ec013039103563368de08037004c00d40d3863a1adc11280fd10b102de18e82bd04950096009812b120900660f587a480273ddc27991c500260dd40698025003202dc24e849b01aa474c501807713b503563af89cc8027034c0128019016e004c24e849b140a01dc4ee40d381a60dd401280d3003202dc7b891d30f2e279a012c4f3238a03541ba80d5003202dc0098025139e28041c6813f11fd035627991c501aa006405b825b02823dc49308019016e12746f489fc84b7035400c80b70026273c5039261093a281206ac0d501a505066f489fe81ab02dc00c87971bd2278a069c019016e004c24989e88033006412e8f710282474c012859f01aa0d3415d848b00d20d9c24d80d300ee106449240d3893a2914069825b12990d9e0a08f7101aa0ca41a68025042a474c2cf922b093a10644a642bb81aa0d347b8814123a600942cf8419080505060a0825d899a1c6c06a42399bd62c0a0a0cf7101aa08e4245849d101e050412e926110c2252212ec861128d08e67b884e7016e122c24e849300d20504206879d1562002483582390cea15ac1cf82d108f6451c74a8780828337a406ac01309ce02dc01280d50d86124c0a0859f1ee20ca410a848b00ae09749158673057601dc1c5878d1bd61fca15dc0131266112c41d425d8926097418e84cd00262ba43c78df70d96186c8d290dc84bb004c24e8ab88283035418e8493099a004c2458057101e050420f84f50f1e37dc365861b234a09741c6849b152d097600991a5221505060098ab5071a24ca06ac0d50282474c009825d002600948e98215065248ac15d4141802603543af8a7681ab3dc420f801301aa050412eca49044a0aac00984e71d52124c38e8abb0e82126c54e848b071e203c034909d12a2469405283191a990506012819106ce49840098767016e05040098493145609744994367891601a401280130322124c24d849d1536253c55c8a4704b74694908831905560894754861b24990356194801309ce02dc012825b06ce0b44245880f00d2254406a86731d4e0afc1b6c12b18210d9e00982bb04b7004c245806904b6498416882390c8d096e009825b091601a4012801303220d9c219849d129e0c6415f837d02562bf438290dd05ce1d04919920a86cf004c248413f866605ec11a8081042206cc3d1813e84bb0d9c1b882008323020427885b10b6d04e645f9261118100967bb819104ba04e41b68025069a0dec03b84270936261a1bdc37b084f13343f0437b893a26ba012c19106da0dec2458069004a004c4d988f3099a12743bb841f0fc226c44be8f3b068a032440b897086db064412e81391d4a37ac3c6836d00ee0d1c1c5c013083e13d4266881e86db3a946f5878d03220d1c574801305771274571425d8322097415d88cf0e350aee0c884a904bb004c12e8493132909760098ea51bd61e342498ae91575064612e8139816e04e40c882bb0716203c4768447084e00943bb8979093a0db2223c139057606443cb898e87171e5c4c7838b084f0dd44d5438b804a1eec8d8897906db) (ReplayFast.packedGroup 6 0x1c7450e871109b210b42d482171f7e181c6ba80710a9200f43fd917b0c4a175a0fdc31114120d844b281fb143e288c03081f50d462fec6e382691eca0d246008f0106e202942d241fb8d460d045118d9706c20c4450486a30682288c5fd8e9d12ca28740fd8693062228240458f1b198215fc1b88cc286c30c44504834114461a8c74e85b506c224041938d830422287421087a50e0a0df21b0c4d50d4643bc0df871912ca1f146c1878b14390d0626a831114120d3408483470e3a2594388910921122402188c33f068228841888a1f06b63aec6f78f8a86230cfc1a08a2106220c5c6f28b1b0e9e0d8c4808965041e20fc50e4341a4862404351842f14121b5c1958a231bd2462450e431194460c44351842d1bd22872188c2c50d460d0418889b70712288418b836086231a8c1a083110e961dac3ad875114321d5432d85351bee3f445108dab142d0ab607786e72346276a099c05900c201241ec40b78216126419f80b682171a4c1198651055a1b2c24e835302160b84099849a8ca31274756848f0935127624e84892362126c34c86950ca20294045921717d5194624486990d2a03f4310831d0ca21b242c6808b17d6325c07d8f2500c11a666d58651a23a1ee224ece230939191e1088327239e3e0c29287e0831b06343284641864a1902140c281082918f60278f6e855b1b2c24982ad10ed18c6219866b0c621f5a0dcc209037108a607e811523a61a641a280cb0036166c11282ab0452124475482e10e3e196c3a48f190ecd08a634c801b0b360aac06583451c1e1edc38d863d0fe20d4410a82290fee1bac05280af0652191c1b984e3086611640808df90a6601c431886a916d220c412147f18d32032c1a2801b0b3608941558ea90e3e1d243b3c76704e11f9e2c1839d0b991bd638e871f0e9209c47fe86f48fc346ec58747cb95be405451f45058a0a2cf20c1c1df0306078a3e0c38b17091e7615f879c8f4f477c581438189aa0e020adcc2b187e056c60d479d85961732274c35509d11e5e54d849715051e3e4c2849712fd1e366848ce501c633aa39ccad519f10ce604c80a906711c9668780e119d91ae65ce88d320491a8619992488d1f0dc45fa46858d721adc24845ab8b563c322f4c577109e15f22c9c59312f5174616282cb14e1169606d8f6505ed13ce2d784f28a1f2f9c5ef815f17b913ce1c88edc899f35045348c22899721a41e183b718b5131685185d0894f34446cc42f185e2463222ec2c505960ad450844378b7226c2149c29320b90e6e6f28f8a870f0c542f4417f89da0bf40bd817f0e4a3f9219cc099015e231a062c43308760312163ce9d1e422fea0fbc93709e607dc04982c7122a0c5419f80cd225e0e1c38e80990e220e248f28949125a3c0432280a508ba0ce441e890686730b3c7d28264858f13cc0fb838701320c9416982c706720d341a2834906e6252c48384cf11d90b1e27981f7070e02641c4894905a624dc06680931e020b8c052892d082a191406d82650d6a3fac17b41f789e607dc086891483ef24dc0fb8485125907de19f90c71bd61d4c84389490d421eec163853d03ed0e1e0498387125a21ac3878deb073624dc3478b03120e2ea44a5439b873638944a4439b89d6366c24a839a870f024c0548233070e24dc21b894b069a129c7808bb91291129e06480cb1fa219e44834437886613ac26b8671109641f46678b9d0aa60bfc5e590a309f90e1e26b838712961784246839b885224821c3c0cd012602a41a68f011a8a25221c0c34d23f1024e049888b0702127c44043818996024c4458381110a125c441842917690e06049848f1115024e794887f012622241c08de9111d0e06794887f0126371c1c38884854f032c1534093898a0e6c2628885019a1a1426590ab094e1c8438f888f0e0e1bec37c850f085a024c2d2887d086e2202049c4cb085a1a1416880f507022204049917a8a1f434c2654387899613b43d3887d070e3a741a9865b090a0b84441887b05a61d84287821a894f132c27687a710fa2214754871f0df21c8437d80d11b0621e40e2887f0d0a0e1c69d865b094e22021cdc10f110a42ac44587230fa21c8437d84cb0d0a469c44784ed1d3a34ec2da839a8b4b0e3c26c85a521a615cc88a84b507b21f741d180588d0b131444284851105131600884ca8967133409585cc855f0abc10a80fc855f12cc00d8371098a3fc47d082ae898b12cc39e801b10ee04ac0458caa8967085c07e43058a0245e217bcc0301ca2fb20dace5f036902fe05f82f722e647c458c42f781da021c05f80e9001a00f205fc211042a3c9c0e88211017e1ce426282f709660c1402f858d0d0a000c3f88aef1f4a101a342c7990d091ce617b80e9060a311a05fc21504223c9c07580e91c6a2e4402180bf05711a165778fb315e51a0e6548371194d17be1938217223516ce1ea802f072d0d761138709069e0b34342829b029a086a171c0cd0b65026604c81f7021d06fe1a490890e72107204cc5ef03ee0d7450086d713fe2fec45281bf12ba1a0c38e87111f7e01c42f786d713fe0b8c87b88fb064e32cc0bd80990f460af416d46839d5242ac4de868313d9004e00988548c3f004c30f4783802627523c0c01324a91dbe00987c08ecf004c817473d802623aa394c01313491c6e0098ad68dd7004c46a46d38026)) (q (ReplayFast.packedGroup 6 0x4e600c91c5027205246cb8982829305242f280f682933ca409c801903f605244c141fb827212648e241498292471209cc337152e0cdc8e28011003d00662178337238a00644938d83124204e44928773061e37ca09cc6c303f500668e283171b060d64175801901a2083c54a91c5027203dc164839a841f47141078139099203da00cd1c5062e0d641758d8306b6092410e835f067e0c54196912f0e3a37ac3a9878706c6006454a4249a0fe03dc1b08de5067e0c5420490b306c60acc152824886c347146c1835f9bca1e1c1af8098862f0cdc18b8c2513b90c5e19b817b08120cb479580d101d220cc0df9243062e2a72124c1eb049206fa0fdc92103f624921afd1c50efe1bfc07b8ba9037d0cde19b885c86af121410e433b8b5235d2191c6af0f2a1aca177d1b113a50ac63968e0081ef0ac454d82ef14a60c8c068831501ee377454940f785de294c19180d1062a0ac454d8447144e261419d89230b4e16a454c84d501ee2174038871d1bd60f4c3a984ff13b10cee177842f14a50c8e1588a9b064637a4549432385622a6c1778a53068e10bc4c2859f12450bbe223833b0562111c1778a9306be248c10b835715320c8c26a80f700e23bf426c842d0b5235d420286070a921f7a1afc35715320c8c26a807301ef0ac454d86ad01ed0d5e17791d315250bbe22382ef15320ac454d834d2486248c103810d06260342177c2b11536111c8e1898505de442419d42ef888e248c875833a8563111c1588a5321fa37ac3a982ef153233f45498d83220a2612177c2b114a643f46f58753067e111c92189230eee43444ec8faf0bf90ac622386d705623aa485581bf1d5a0492158c447021a034436b8a9917f6196c15889d906a61af438e871121de3efc491807105de202c1088f390b6d0bbe223810d01a21b5c54c871d0e223efc03890ef12461c84383808b09c22a4c21682170c910ac6554870f1bd61d1c70381bf1d5a42ac5444171871205c41a682b1149a270c06682bf0fee12140548a4b210e0342158c06107123d849308205056201a454389d30186083415f868f17e50ac606687f7057e12144e84205821a1b9a0b8c35b06ae087200fc44b151a0bbc00f80d1040a421c54e817113ba14f40df810d068a216452b8deb05621d4c73d4171951a05c43dd8a56867704340684205840a2a3218bc317107905c600f80d1021a112a00fc2ef151a05c454e8f61152e007c102c4851505007e225838913ba0c6c0549261206a18a452b89270b1a081403980f1003e0e1a0b8c2ef151a0cec52b817113ba0c9416980cd00c20d7c1138485150619141b086b5018e1a221b0c64508690d7e0df80db056a300a0b8caa902e21c3a19dca8d06460b143b542fb9a9a00fa177ca8d091e2a6a15ec1710e150aa610681f514a224842db8982854f12b483241f9913a0aa445341ed9852119c5ff41c597ae119c5e740d9857e0ad44da40a18eda0a7c14d8053014203620e1cc7108ca31ba08bd04f0da23dcc08b4149866213b483d8ba9037e0d6c26e8b650bc2070c0a481c5130d070e3388b4b045617cc16a86b2829313b483d806917520c5c0df82b106b63b0441141399b2e027c24c8ba9037e0ac409c907f057a01a40e181f30291070e15885af0293383470d88228273261c67e8982813f13742f080e9175213b435e8389210a421c827862f07de0fe42638717013e05241c180d705f5034606888c1095204e446184ed0dae22d40fc81c3117a169c049907b03da224a0fcc4a906be22fc09c88c3175206fc06888c10dae22d41c488a1054e356c449907f1171070e06888c109521b5c45a835f117e08140fc88810b0e224a09ccf29116a12a406888c106be04e445b81c3037e0d84177853506750d861af88bf0cf20cee24288b885df034446084a920de0d7c45f926302720fd41688389018622dc359806116a62ce422141c389520344460835f117e0e2409c86e711420aac93340d185de22d4254833b1172070c0df91dd11862fec32d8e9d0aa20d4c06880db05c22db44508325194a0d8425881d901150d8657f876083870cec45c840905de22d4254834f06be22fc5d482d111860d3458187210e461cec3e886df0cb60de491581c3060608bc359856706c1070e0f5829b053a050c02880d901d60c3473481730386224a1bcc2ef116a12a41af88bf05a20cec45c80cd1752230c1a68b030e461f4436f865b1dca16d41a782f3061e0bd41b7832705360a74049805106f20364449801521690d7e19d848f11710cee19d88c306be0d866f488bc86bf0044254433b89523ab40df84eb067622f426c84fb082e3aa41a0c4870e410cee6cb84a885df0bbc1a088c306be0cec75681be86bf0d7c449834111860bbc2548ead06c10d7e1a088c309521b0c6ef8d8306be22f21a0c2091d710bbe3618ddf06820bbc4614341868222e424d86fd117d126e2548d83112612665d48361838a06fa1a0ccfd11790c465ce87351e9d07ee19f83170bb2386c6f841bf862228240df8a2103f6474c50e41fb83f622a41a0890100e60c4450486a3037e288436b8a23069a081c8304341837e490c51041fb8622282408686a2837f0c4450486a3037e043445441bf8622282435184d506c225940fd890121de1c3c6f589c7037e30ec51141fb86c225943518311141207ec36d89c72386) (ReplayFast.packedGroup 6 0x25fc8e18a7d081e085c2d4825c810700cc03382d3027202ec068805700b6468c05290d915062fec5d48dc704d23d9403082f680cf02ec068805700b6468c05283250272019c0df8227059a03e45358bfb21b22a0a033c0f7073a0d1407b80bb01a2015c02d83250272436406582b715062fec877865b12363aa438f874904e609d41118143028a1e3c38080bf0a81016e540805b153a12145458dc7092e03da02dc057017603448f182e5219e249409c84851516125c07b81fd0022261c0e38a9480670c9406f8227059a1c2401986450d5e1ad45e282610cee19b47d380bd162a0e52019c05b01be1e4c38482cd00ae02ec06880f700661904052841f124a084410b808b0afa330a019c0f701be1c2405d80eb004600cc0d4808301da019c40840eb81be0b3402d87930e1204e405d80d101d62a740818073124a084410b898723862a52081c05b01be1e4c54e834d20aa008c094870903d60b34113834f017603440818925063e2c7c4088173032a21c43984103963e069a02dc0df0e120b341138057017603448d18281014a03dc32080f900ae04e41a7805b01d73a7471b8aff1985016e26b80bb01a2007c275805b21de249c58c81a681bf02ec068805701be02948d181390f2603ac276835302b21c8438381031516123c07b8d470ec2105c0f5809682072fec74e855109da135c219867b0bb61454036817081d702ec068805701be02948d18793037e0d1409c8a9d1d521c8439186fb0fa203ac2758433176a105c8698a950b72104c3e986e281d702ec068805701be02948d18793037e2a7475487230fa20d141928a8b0e6e19940ce82d3094216e44c3862d1529037e0df83450272040c0758793024a216439187d101be067600f902b01ed03ae081813923f618e432284d7086611648fd84eb176a0674075921f2406155c81290d307da1e6c20487af05fe0c245e481e90bf103ae5da84d7086611642758fd10e6a035c07583ed08121eba0cec4eb0f8e0c42081c13909ae13b45fd8e9d01be040c8fd84330cf6193461b847d02e3022c59a90a282072fec26b8efb0c72185422d40df89ae191416984151bf201842d24057820604e436b80570e1e37ac06f885d13b9037e09c810309b61b5c3878de30e22445c3c980f70f2e436c06f865f037d056675490ab037e3ab4545410382061c3c6f58149a1560492081c1030e1e37ac7568158820705c438c87c50e1e37ac09c80bb01a206742ea8af70c361634081801f03e22ed49148a970f16249c1fb85b71d4a2622081c19d02e2052407b80570e1e37ac38881390176034458181070206274a0cec19d153907c60b88139003e10b45da417182e204e40f887150e0e1c3c6f58ea512fe360c2708a7c83e302ec06881f10292402407b41f1829203dc24b8a8082e3052407b80570e2202ec0688171033a47a408189d0833b052407b80570e22040c4ed4171817603445a48a9c829304e43878deb029211840f841498e1e37ac092815905a219e435986af0a4e05243848523160a153c8b282150af1052633c8dc70272015c3878deb13ba218c0648fd10339015e3878deb0272052402b8171024a07c642c8b03037e2ea400f417180ae052409c86d702e2007a02bc149027203dc0f881db0dae007c02b870f1bc637ac5819041150d07c638c87c50176384c06841db891e2a2a0accea9037d05260a4813909d6015c05d80d1063608cc389874303b60b4433c86af0d66186c29384d902b212f4260843308724914102906f24c6490c2cc821b16d6088c15f824083b708cc0ed8ead0e1e1e5c05d80c30272081407b81f10ca61ce20f8c4eb20de00fc29686550c22437a0edc0f708663ab409c84eb0e1e437c05d80d106361c643e287130e861c3c6f581391c2602a41618109153a0b9c17d415985a219e43ea86b280af056400c81db03e203dc247805683e3076c0a481391752007c0ac86c3024a08e438741db802204e20cec4eb05a219e423c819d0dee13041914159a3a61c3c6f5813902b22a746c18ea5130d056609c8b0300222a2a0a4cd6d037d04e605d811082070e740a440bb8176043407e80bb00361e0c19484e7020608542cf840d0ce604ac0ff8061181d040e08180bb084e07d4030837106f5040e0308783020603dc160812f81162f8a081c0bb0652139c0978783003604e403082bf02b2109c081821706e21034339836c82b302ec09780610272006c3c1832909ce18b42cf840d0ce6137a09cc0fd025f043405dc019025e295c309813900d203346f48de7203a294432d842d02b202ec3628cd90816335205dc0bb02ff102c69041599fde0e9c65241398032184c09c801114a104e600c812f1bd2295a097c0190c2613b413c86d50032184c2da8159027204bc48641398032184c6c18a5102723b6452a412f9b06006413c8fe50aa21af40748333010205ec380861700da16740ed87a317520a1457f812f198603da0acc01904f2184c7f285510b6a13b435e84e701d225cc1a48ea50e421cec37d841d121a0ccc04082350bc2105c21684111e0e05fc1f28407037611347ea41038f060d2400c8613245606fc06581030e3e1d24136414981be06fa09cc01904f2398a00cc13900320cdc0a4898903e2056454e41f1866e052400c8989027207c40fdd243124d07c619e87f5217e07c20a4cf29041e)))) (q (q (q (ReplayFast.packedGroup 6 0x4ac08088ee825f474c07a848f024903d600880888157022421682170466158c0558caa819f024c0428089085a13648e980cf0a420492067c0cd21561c7c386812f091e236a049c10d01110216044810d042a474c04480f5019e00440928093010a25bc5d489b28127085410b91d3011210b407a8011024a08cc2b181eb019a3a9438f870d025e024c2b68149057e1e84341412f81520afc07340cf8112004407a91d3042a09ac09280cf046604340fc40cf8556033c05483450fed03d60448011025e036c07a91d3024a085c044842d0466158c066814982560afc1b88cfe825f03d40448ba9021a04bc0ba84d521121c3c6f591d3002205220bad1d3011200440928215010a227a097c08905a20d3c07a831d0d6e474c0088125085a08540f581750692431c0f7871d0e4248542da92530e762dec30082ed0ae61e840a940f5a3a602240088125042e085407a8ba9021a024c09784d50ec904be1c088f281eb022410b8215025e03d4471412fa3a602240088125042e040207ac82701e904061a480cd0ffe03d60868092815708540454089855e07ac08884e706520224080807103cd02260558233042a03d40449269025e0dc45f1412f857e02aa07ac111015608cc10a80f500ee1e741b8812f02223c7407a8371015608cc03b879d1a5903d603080ab042a0dc415f812e8157006c157821703d6182c0558ded0b0502ae0ba8fdd1d4a1d5c381855f0e4216d404884170e7601c4788828f0d810216581871d0e220334086834d042e085405582ad11e21ffc8d18085055102ae10a8217021a2c0c39187d10126469c44d83710156121444a40ab869a2bf407a8268810b029458187230fa202ac15688e7234e021447742ad8e421c1c0f5807301210aa6448896121de238214bc6b50d6609ec30442919aba48342fb858104f62bea147c507162611448bd867d16b50a062148eae84ff170c2e38b6909fa139213dc60f10b509e619690e484eb31ec2328c8e84e7119c63c426d875e159200cc3c1003109a620d801884c3127c00c425d877e0062124c48d003109061dd801884730ee400c422b876e0062111c3b30031083e1d88018840b0f0c00c41db8426076a069c34501a5080e21585c081e3153407842018a9e0aea0fdc5290b6507c61ac884083b70d5413d41c79026056a0dfc8450439069665c8c98813f19c46e381a5106a2ea4425907f038e365c0df8fe31e36027c32b82d50d5d071e6e3810e837f20d483e82ff20fe212c27786710a72135c5ce84331e3613120d4c3bd003106960d2801a81f303e462241a79de610cc3e141a58ce2069412c856110961524115907f1e5906962b08dc720fe08ac10f810f00c208d41018c3e833f125400c419d843a41ac09241958cd618d20c6c17b064e0d4418640d78136035c33c8ed480130024716818d085202f20c6c09b075a014c35982d101ad00267c484eb001105c65f18bdd02ba2f7a004c0db05a20434597856108523e2436282a702e21abc00486450cb2482a0b8cf89097612dc7a38429069e15842b88573075a0a4414b8b6707b605c40468e21043648ac17a858b07fa14620b8c18306de1ea2004c56b0012036c16885710ae61abc0c68cb3011a05c20c6cb2f1d62036c1a7813d0c82195c841923122f60144211417185a20d3c2b58cb31c424594918866882b3128c23541458ab601546d34139841208340fa89788253130425e81a108de0a8a08fc4370b76067a085c5e90205041e5fb80e11809040e3c283e3003103e60718c0481ef008c7ea83ed0f5d03c61e58b1481db042c39440d58c860b3c153875d01aa0f42075c48f090a297206fc69f05561732068cc89011e3672063cb37036d02f61f084cb003102ee0298f6e81070f7408f801880cf0ed400c405b80d609fa02bc673040100f61978842806700642468a0a8033006405d810e803f16a4216921a803304e400c803300ae02ec068801f040a107c921891b10d623d200fc01924c203dc09c86d70066015c05d80d1248600f400f805b01520bba02dc0bb01a2107c247891c807b04e483786bb09d62ed41f7828f0f5d00660198057027202ec068801901ee016c18d8aa910d602a41618a8101e201c420f8925064e019c4c38351042205ec2db803d036604a40d28223047a1cfc67481bf03b6117c2758e5d0d71019e02b80bb01a2016c5548fb110d62a04252801901ee04e4752848f0e422a2c37d84eb176a434c20b92011529016e01980bb01a2015c4ed91a3014a0ab400c80f70272016c4ee8bfb00ce10cc0c691fa80cf123c4e9405b8176034480e865d020e274a00cc03300ae04e405d80d100b60ab44ed84d71f7e01c403388f500322ed46a385e1003e45ec6f485a90131006601980bb01a2015c47a8fbf00e204e400c8417085a275c6f489dd09da2fec5d48ea10cde06fc2ce834505524322033c0bb00e6034202dc0570176034418d8aa9015203c402d80731249016e02b80bb01a22aa409c8fb1094a0c9c02d81bf1752031c9158a9d152a08442dc8987084206ba02dc0bb01a202a4155834524c900ce0198057027202ec068805b0dae019c54190cf03f5019e09c84db222e03dc24b813909b6445c07b803f0c6e41bc8e992430b560e748d881bf06ba29e202dc03300ae02ec068805b1f7e01c403382d301064364877891b1016) (ReplayFast.packedGroup 6 0x9ac11480af06421adc38e811d0e820454088808903360d441948373054a032c11282e1109a09c40bc81770a8a0002057c0fd04d608a435b811503360d440c6801b0112182c1a2831d044a042438e871f109a1d240b980cb05560b8406e81f104e21fdc32d848102860294057824b03be13c413f879b0c61066e0c6821680d701ac08a418d81fa0454044801b022202142d4859701022d8a091c1030a4a042a06fc29301be0adc360411f821a0aca042c08501f901ae8e980fc80cb01ac0328e428227486442e40ed823e200a069c22b03523142068cd2108ce370a05bce91052d021608680138026024c2158085106e034405b871d10ba098424540d18126021441b801b23a6004c20b8583069a43246f383470b6a03b4068804c816f024c042883723a610ac05b82610e3502de009831d01a60c0c184830b016e0d241a68113031a1222069c31d0126097c06981138e82024c04288370036474c00982e7069a122c10a82c305d608fa069c09304be021441b842b082e034a05bc093010a0bd4915842b082e02dc069d0c903fe098426640b78126021417a922b06160c2400d91d3082e063408980b6810b006c00991d30d0a024c20b82290f02042438e808504be05cc0bd90c90336213417740858026006c20b80850c16147424082430556499c0888071014a0ca489c408580261e0420b8afc802702146c1801304521b0c215877905f5004e0428d830856048c8268012810b10b408a8111082e1d7c04283cf0e51021610b85a905ee07ac0888329200608d42cb8fcf0c0616d492781730ebe006c21582ed082e06bc43b80ed010a034a0d7c4e301d206bc1f2885705f7092409240d390ee03b4365809f01a6049210bc21705ef022c08a82b319810bbe36583470d2d02de39480b710ed0b8e1a682e285db0bb40cf82490da50bb6277809f022a3a641b5809308921f2206cc2c501b10bae240812b0b0508f62a4857d0af2400402e823c85cb314c1118c5885af068480c423d962e0d9c78d41a79666069a0a3cee720321bba080c4eb1c7e3a6c2a340b1820215ea056cc5703523182053c09f05ad00061558225025620540a3823d016202b40538000857f1f9c3604085810a48aa159c09301f90a4e16180de84f743e404081f309e62dfa12acaf116862be20fcc17b06aa380441741c984220d440bd83270f9a2dc405f8b911c3a06cc6719026838b088c61741bd9fce07a20dccd0f08ca35fa0cdc1f510ed03760658ea9068a1bd2068c3510bd901360ff860a806708240f381b903fe0134019890e80fb13ac8b1404d837207e410481ff1232079c537801d03d60d3442e87230fa2004410e902b122e21cc30e8248806700441ab401d803a00cc2148114803b04542e2804d003a01f478980d11e3a01640878e830d4235cc16a819a80fb0074288804d01ba087401981eb0086012403e82dd01f21a9c311810f055e023c0e183fd01021e240f341378cce119c2318d1e80fb007402380490086144402680dd043a171401981eb00fa066c0de813903c63dd407cc0cd193901f6026821d0b8a117409b404d89d63a0c27d401d806621bc5f5803303d6087400e82dd01f21e6c0268107011e0714242807d02e9041e3ac86a71e1202f2026c1eb00662fac00e804d05aa1e6c4e08255020d03e62b98d5d0c7a02f200ecbeb003a1e6c07c41378d1604dc66540d188ba0b7410e868b01a204de104813680fb105c5f58033071e2dcc1ed404b81f60ae200ec01d03d6105c5ea8beb011e00cc026816117a100760e48417003a1174160819a803b01f45f5806500963a4c00e404b882e2fac019804b009e300c05e8c43021e1194040821d03f2066c27587eb0be9072688881b880fb01f408741bd8ae6357490686b30b463a4413d419b806607ac53781bd03cd00ce08a803300c207ac15f81e7027205ec17282bf03ce13640cd82c103ce04e40bd81eb14da043a0cdc2bf033615f415982dd0392079c6648f9f05820184149806683370afc0f3813902f613640f582eb021e066c536843485d70afc16081e685cb043c0cd808117a90b06040810e857f004415dc249043900ce104876f041a0ad45078011006506f67b08d831aba15cc90685dd0bee170c0de8e33088213f40cb42b3841a082453842af99a2119464f42ad98ae088c62e42a998ce006462b4293852610b40f581e707ea06da149c1eb1f4a1b641fa842d1f6a04e2147cc670482317210bc1f503fe1cf210ac48b0b06188424840b7816e124a0fcc1e71b0629ba02dc4d70866409402d84c683df08340fa81ff11d903b624980ed10ed04063e581010cba290a0f3c209041a07fc48a41758412083452d4171854e13ac5e14149986608ac618413389d61eba097c2a70a8d040633087ca81eb345423284a6818332bc8e440a18266040a049c0890022474c09281eb21561c8438380f5042a02248e98125019a028406d837101260302050d1d3024a42ac390870703d6028407ac0710121028605091d3024a03340498089042a0dc4060d0d3011612dc64d824901ca2f6c14080c1192502861a78093011210b426c8217042a2cbc067836f06e21e847a38ae701ea10142fd80bd075a028207ac4c322662044149856302e1033e597800d084502ae7d28f6916461d12042d1d301ea049405580cf010a022410b8215025e)) (q (ReplayFast.packedGroup 6 0x21e214800080eb13ec000405b89ee0002028c4dd0001012e26c8000808f3c2423881e280832ed40004037800213642a481b480571644000400580021374074817b0666021400280471d4e00ac8fe8075006e0d54150814d045a1f0418684bf1de2028c72d8ba5228620b201bc2d5009500ae042802b05be00dc0238ed5043a20b4923402b800a021401582d5066605ec0748041029a3c3c01180e902f60d5419982a10b3a06ea015c001006e011c76a84dd06663a9c002808502f603a402880d906aa0a840a6802b052a1e4403a805b03a2021c08981ba810f00041ba8f050a2a070405c81970d5d00ae183802307160a7402e802b066614bc03e81ba80a300dc0238ed50666021410e800502f603a423880f50ab2055c14a8b9508ca2d7a023c09b010a00140a580d905aa053c023805100aa003c01b821d066603a4043807d01ea016c348905f0d7e39a204dc005008e02140a582d5057100de0008005010a0ccc26e803723fa1a847a6809b02960b5403e409b800201d43ec843b020100de0008005006e000c02a8051018a151a01bc09b000a01d402d81d10a0600040748333010a001404d84dd1d4e01d402d81cf09d6035c06f817b017200dc0dd81111cd236b425f86bf020211e423a8197050e02d4358411182f606ec118822f029a167206fc2df01be0a3407e405b866605ec02d80b90c31037e16f817b061a20b45d240d79cb6391407e409b800a003c288843b0136035c0ab80df051203f206fc00109d611e206bc00109d615642ad847e80fb3c3c15c402b88e2001a002c005010a01f416c86e90056313a03ec02b00fa0ae403e8005010a037c000800502223bac768808309d6395c39a80851e1e035a088c07d005603f611b8c4e81bf03645d240118022000206bc08300fa0014199817b01d219d4335905f0b3a0c3408982f08107001406d808500fa00ac43a8082810f00041b3905f0e01020e06c8c0280fb001404282d480f7462c6054043871a3b3a015c001000a021419984dd236e00ac753804301b20b5410e80cd193500ae0008005236e137427582350056031423b826f09f5019e10e80db0d1603d2002c1910009002e22a8006800b001411a400787be019a002c0e902f60d5419982a10016020c0038003017201ec01b802b007206ec0cb800500fa035c1c180df0d5619dc04340df8002137435382a3060e03f406ec001049a13ea06bc67908f61aac2a6859c80fb0004597828b04fa0c3425f807d0d5602d6292837e800b000c00280d70d5d0016001800506aa037c14f408386aa0ccc074808301ba002c04180e902f60d5419982a1016a044c08a81bb0222167208ac0851e1d044e7748fdb0d69044600083550cee0a7c35786b3089e15242a6807d037902be201816b02ba341a043ce670756019a041c001001603a40bd835506660a840428081010606ec2ce8677015e021c1c783f1081204cc15d40af83f23b44183843e810f00040bd83550102021c26180ae821b2bc457a8b0c810f00040748333054202040dd859d0cee1374186827d1fa2087404386a9089e028407ec00109ba03a41f78444810f000440484290491020e000808106661374074802316421b6436e84af03f1002e00080e902f60d5419982a100160014001807b006e00ac01c81bb0b5e021c0f48f83174e020c21482ac81bf05ec2ce80870aa207a2005c08505be0d5419980e9001603760fc8ed1060e0a62005c08505be03a4199859f0102002c02d81d701ba087405a80df053e38b443280890491037e00080810b3e03a40bd835506660a8404285510dca167434390e504f63ba436c8061028e019a06ec0010b3e137407484eb018a428c3b887db0e9a173a02dc17b20523872005c00105be0d540bd81e90f32016c04d8ed100163f9c1f48133015f0a04204405b86aa0a7c14c8307045a07e402d86c7011215f4147408986ca000202dc00109d6016a042c10d000101ae3229190809b177c6c54025983a374460f401b838a30c2009c1031f4a4742000c1150222021408a8025031a006c07e808900021334259804c8003004c0c680010902045400d80fd01120bac026c1ff0879004e0098115031a006c07e808910ba1c746f38df70b6a0134305862102863ada026c0131bce16d403591b1024a217438e8df7069a009400d8321015e013408990c9032609a4364861b234a187a026c18d003601340c79250815f07fc00d818d01fa045404484f91a69004e035818d003603f408a808909ea166c0ff812b0ac634d2000c1110002045407e819b0b922bac33e8b5d0a0e1af4044832920060a1404285a117050006057878102121c7c3a4871d0e82037411486b7004a063400d80df057e0c7408e80130d3e133411280cb05c22134138866302f205dc000401381fa08a408a8025015e006c15f878102121c746fb80dd002602243108de71d6e16d40a1c58d0c0d0376057878104521b0c35b8025031a006c12d8697042a12042c18ea906321c743908741109a1c1c917818903160242057c111022a03f4044802500360ca416d9002804b02bc07e8115031a0224012883703fe1472012c0af01fa04540c6801b011220dc3608025087902be08a80fd0112066c1a8811106520dcc152818d00360d1406581090fee1c840528707015e013490e40af868a042438f874901fa) (ReplayFast.packedGroup 6 0x7b40af85cb183104a6729880d167e33141fb83f507da026c02580b51e4e0bc41b8823d21ca0bcc1e2850105f204cc26383970252331416a877502f6321c287403b80be0fb401181010a6e00ec09e8e210a2a155c0db80b502661cd428641b787ea012c124819c80bf0544025805f036e14dc7d1917b00e906de40681719ca6142a02fc80d1ca62d54267858d00be05c41d3850e82e320341028b0d02e105464068e5304aa06dc2c683f507e214bc02f822f00761b6409e8fd51c32167409985571fde04941128150845f394c40691d110ce08bc60a41b7901a394c12981b702a218ac729880d17d2012c01d8fd5164239d408990191fde08940ce41b7901a394c5f481b7020200ec5908e7502260e9c5c041b784b20fdc1f6809b101a394c12a8b3f036e096c1d281e3016a1ebc5c8839684b707bc8e842599ca6203428085370dda2de2129ce53101a3d9c5c0424d8a5e2e9a125c0df0ec508be102815084473c4c08141c183fa0702069c3db01a507a625c807483831a2c0588c08801f012c1c58e470a2a003c1f391e0834b35e42328d0c809b36140268d868323301c2338c6482f33f3c7ed88010e5505de4a7807311b9055e8d8821c803f026c02580df003e090c25b80b9001a3c4c84a40f180560922073c2430439039605282bd01cd031e09c80c7006502de154809fa3560ab202ec06100ba027c0cd8435055a3c9c1b88e711ca63f04078851302f607a416082f080bb0aa4354805d1f960ab204fc061055101de06182b880c7028c215804b00e900ae21585730056027c0ab806300ee0934751407787f64452015c02b00ee024c1688ea3241a14b40c84077816e01dc08740d5992a039466340c1869a120c58140b7805615cc7b0842b021e01441218075096e080c31f8b9f016e03045d086570a1208bc06a8355029602f47a6911e8297051472380530545035610c86ce818319b433b8b67036a086474840b780a201d431f82cf01aa086405b402b8022052c01585731ec210ac09281770b7a188c06f838f0726030404982131f4a041c0bc83c91e9a32ac0d281c122f617c40ecc1d903bb334c2328ca083b3057c2ff8cb0838709d40af8c8108ca31da0e0c10f065e3c3c1fe82670c02185c5b441a59ec2088c2aa4179885615cc015814b02ee188c1c985bd0182041c1098fa5017a11c428741078d8e1e6405e40c18ae610ac0bb86231ec204947518dc1016e0ff40bc81d903ba030408341798a3205e41e481c3011e0aba0bcc519079206920bbc42b02f2012c03a84b703822e8429985730d663d84092842b036a18cc0bb83fd04463704125863d026e1f3c047825308c609ca129cc7d08ca3242125c519079203e2111c09305a905de2b9817705a906d65ad81b4838315cc3598ba10856171c118860105aa0ff412982591efd05e62b9842b02060f640248f1301be12dc05c414b8022036a015c5730856092c0a5802b017a05e42b9842b0ffa37020bcc42b0126043c10c804b0c7e01d2015c42b02f23d841e4802b024a036c04580f88297088c2b9842b02060f6402481c10aa608c47898f1d05aa052c08740218a3e0084393826c838315cc21583d9020601243678e4701260702125c5730856092c12186750d9e09360498e8284973bdc6e0842b0ae608c48b48218844715cc21586b30096090c03a85bd1dee02dc118810f0c7e08620d4c53300962d547d18404803306a400c8db08353088c0d44225844a08142338c0683fb03340658a2e83e3349412e8d26839f152478141bb83e234820d9c4851565069e05a81a68363022c05fc1b1064e0d4405f821102f62dc42a481b3239e04fc72f814f023506ce0bd821106a207f44058f830f5506c60458b910f7e042e193821102f606cc01185b70b1a0d44704880a804f152c119804b0afa021c1219243030e062c088812501b612dc05185251f0202e48dc810b0a9a06c40e791f119561fb471e8026835b191c2be81ad07aa20120d6c04b0afa021c0d681bb017106b6921804b0afa021c12181ad0249090e05a8074835b191c8c981ad091e1fba0d6c0cd00fe15f404381110a4a06b48dd808b16f23d1c64c424180c20f542b5823f8b3a044211ec2211dae087a0bbc09302ed08de03488d08463024c304422b811a380c274422980960fb416b4225840a319210bc3550305085616f86e105b9083e62e822b18c107e66188241186907c668e820f1a49075e34e86d8839f073c23184651a35073e3be8d18838b08740e0c0b5037b3a0c03a40dd809603720ddc4b700e9034e06982e4836b14545b4858480bb15f433f805d0f6906be67880e11a2d006600c8dbc835309046da40659bd228fa009ca6f00250176293805d0d5d00060328000833708f4000417182e200020c9d26d000104be0978000815702ac000401f803e00020c8c2910001063e1408000826704cc00040d581aa00020a2c145000100260048000831b1d14000418b9f1200020c4c33b000105e6153800082ef35d40004173858e00020abc3310001018e0318000829f1584000414d8bc200020a5cd730001051e6c180008287365c000412b97f6000208ecbb3000104566778000822747ec0004111a436000201fc03f000104062a1800081bf434c00040d99df6000206bcedd000102e67218000816b13ac00040a389da000204dc42d0001))) (q (q (ReplayFast.packedGroup 6 0x9c10d802906e2490c71081250a2a005405c855c80ff047403a404d809603a40348085043e04e43e7804d023a48ea01ec04500c2003c02a802107b20e3c3bd80170a2239347a685ad014e00a401e807f248607d40928485131d00a61ec821f04360dc401492430d6a04940d48014814f011428885ad002e0084030800f00aa1dec7a68e4d07b2029c03f821f04360dc4921812501f2005405cc1d701b1029e3f781f5091e266203fcc9919761fe40fe84650db21a7410e403d9f4a07bc3fc4027841a0132010c13100aa037403f80170262011474a80272226086c010808501f62cac09c878c804f04c402a80810482043c01381ac80433a5400b800f0042444c10d8085007901fe098805500fd017601585690ade04b202cc2651059011605a805c802f01540258243002d00be02a813100b2063200bc02f00c2015400b8131008a0164036c029031901662298110808b04c40178061042200a4036402180c20154034818b22262ec200bc02f0042018402a800f07b21dec7a6804504223e9400b4045801e00bc01085110b5a015403083d90ef63d340538059043a088400a86d9164e3214087823503e602bc16282b5008a37a450a40af819a0392053c21301263e9400a821c8043015401783710a220184007804b0316090c25b84b90976028c10e85ad021e2e7c7a68799014e061c109817b000a0cb411a808104663804429817921ca0904655859d038614ec349802108422072010c02103b9029e0178061031612dc02a8371021e2e7c3cc8f4d0096090c28885ad043a003c11080ab040632ac0da8b690ad20762036c0b9010a444a022c2c5056a283a01bc1e306aa1f8a017c037014e00bc007805500c23d3402c87990722078c0228b6900da02bc06bc04b048502be0f1821d01f2085c8cb4037814e00bc007803706a202bc0308f4d00b21e641c8861d0a82078c022813d00da060c23d8cab02d211a42ba40af814e00bc01b80611e9a1e641c88541027a1fe2053c061001e015401b83d880df353c2058d54806f0154098803680ab021c030403780aa00dc03781e3168e153c1aa81e480df47c40c684b700bb062c030405580c214943f4818a806f2da40368036807b04e43e74001800237d201dcc3108ca3002016cc3108c630f2011c1e306aa078418181811c2a10fa00ac403002a05ac0b28cfb1a5d005600a80af02ba11946af40159a7a11946804013817a021c147400f807600b4009800f00aa008c00a880d031602d40a28f090a1d005601d802d101a004c00780550046156c6628171007600b4009800f00aa2034011855b002a00f42d8822102b500f601e810e802b00ec0098087002a044a01ec1730666439200ac02d101a00ec009800f00aa008c2ad8cc5021a0e8c1c9850d0aae0e3c0258305021e0ccc89c8015007a065c35582de802b00540be882b1f32050412381d5011501562a683c70172035c1f386691f01003e009803b010e003c1e380dc801f004c01d802d072200d41cf855b001d00d6025851507ce1b32007c03b00560544016880d0046331416f8b3f071e0e4400981150c9e0e4c043804b00aa45ec7a1800f074600d202ac03b00560544016880d0046331416e82df044e0e3c1c88013022a193c1c983f116b6155c1d18055002a219410a843f05fa022c0374055998a0b7c01acb97021d00b601d8013017200a625b818a80273eb401d80290252029c02e808700260864081839107fa2da43004013805204a4053805d0076021c081839107fa18145b4876d002500a601d8087014e008c02e81290052040c1f98391006a012c0b9847100aa1db40168ecf1f0e043a0b9c22100664742014c087079200a405041299f5a04a20b8c3710c55054604380630462024c2a9861d0d9d04a6011803b031605140e340a780ba00ec043804b07520f1c09480a6825b012c28a85e70aed04a604282431f2d029e01d83c70a9a017401180870096029c28a8dd30b2a08840948145031504a61d4815a814f0f1c043807f8a4a044202ec03b010e017403f854d047d01fe7d6805d0076021c081405d901a008c01d83c70096021c03f807907220fcc01684710a1500b605a907507420e2c39940238076012c011815107263e940c883f300f200b405a83a10e6500b60a88fa50322068c096803b02e204a473c86d9049e39d41c98391005a008c0db80a71e1201740c4826305a615040b9808c836f01e411a83a30a1a2b441b4810e8357012c28a859d041506460a8803b02e22034016808702262d546514151807605c4043815107463e7408141518076021c0a881710a2a14c406b841904450546025815082e3021c025854d078e14ac28a815187ce374c591818c825300ec0d58087020600b41c8839317d23e8c7d38113a2f6062a053c5151c4204f202fc09b0461017611a810e8077018401d82a90076394c8d583a90a9a02d4053852b00be026c2be815b01360172053c0df0af1017e01d805f0a26044202fc3a91ca6056a01dc03b235602d4125403b901a054401d8553049a017c0b885371faa3e8c1ca405f9e9e000c77380b5101a394c02f810101ee2bcc5908e750225017e1fb830107da026c7a7805300063b9c4068e53167e331411481331e4e0dc41cb90e51c520cb443680a6807705444068e530096017c1fa803b025240647f7819d0322) (ReplayFast.packedGroup 6 0xf4015803f0136010c2c991b10389010e10491d880830864660403d811600f201fc01f1d06026c0a6401f8286007a01ec09b00c209a45f2401f803e022c01e8152803f474c09280f1007e04940428249071e007a01fc125010a024c2478485157226444648ab70696128433280cd1e0202a4514870913c900ee06d8039819a000200cc039007600fc00c8b41000500fe01d8039051d00ee01d8fef000500ee0308039016a012c03a840900060aa423783ed1632131a01cc0390f7a001201cc0610136007201bc2c514e900d68c98f15226100b623982508053012c03a80a3039d009600180230ef61e64010c023025e00040128021043a038c412402599ba00946608163196d00960118f8d0005008e01280491e3a008a012c02500060f34024800101c23c747898cf318ea023c39283710269009601e80028047000407181ae80070184001402188ca3352001c003003b083c056802118ce0814630400380060aa404d840900f6174c01c8249033e09840098c67051e2c6463580b501ee08a41fa851b183631b435584791de631a408b81190a7e18345588ab7018a163c119816e8007000c1cc82ad00f6174c01c8f5703260924009400398ba00740018e6e803b026c00e857d013e02d40ca8004803b31747ab83ed081246ac58c81328003302c00080551a4900060008d1d003a04c460540219cda46ac00180411ead007600e80011a3a349c11c8c0b1ebe348200ec03d0042105c0118d2b004a007405e4025994a2bfc8f88d0f011e31fa011c0011a3a302c090817e8043000468e838f03f6302a000c00100420e1420b81bb0752302a000c001007a00841c2841701a62f346524001870a00046524021882e07c41c2806d082e07c41c280431949007631e8ca480370684724401580a63b52009c21d007e0492007c4c103090016007801500260094002808701a602f4294801b0fca15dc8dd802100521d6416e801d1f4a008c0458b78803b0b74916808b0582146200dc015001e001404380bd0026034c294856b004a006c00e80d304423e940ad401b800a021c009804b01ce003c0098025002a006c72d8035044200cc0164035800a021c00a800f017a15ac00980d30a52007600e810e8037003c0098025000a005404380bd0cd2006c04480351c4202340e9803b090a05d201ac221006600ea00ec0810355006e0a78005800a004c0874005804a004c00a800f006a006c00383f507ee00dc080801d043e088413c8004803b00d400a800f0036001c1fb83f5004a004c00e4037806a0054007801b000e0fdc1fa8025002600dc00ec0c703f1006e0128013002a003c2be8b330336006c0d381bf006e01142a7801d027230fa00ec1e300461b1400e87ce806f087c11081550009006e0128013002a003c00d821f044205ec0028081065a415c39782ac803700940cd80151666004c007801b043a01142a780370f9e04e40f18b911eae0ab2022c5790a5202da00dc025002a2ccc009800f016a11ec01b8579023614a43d6801b0102079a01bc2ad0a02066c7ab8b911dd630fc01b8138806b00940098015001e034c05e80451eae00e411a82210069011600a800f017a009406985290af2153c00981a7006a087c1108155010500d600a800f017a009406985290af2153c0cd8b330026052400e80230271009600a800f004a009e04d820e804b026c0258243001e00ac0a18013004a117416e8066804b00ac00a800f013602f42b480d30a5200d40448013004a206462480df0136043c787832f0c7e3bfa012c0df002a003c04d80d307261a6c009802b105a0b7c0a180bd0ad21a1c294803507e606d45ad804b033a043c07a863f22ca08640124013802a003c0258013004e021c0698529008a00ac0a1856923a6024c5ad80350a2a090c30e81250c0e1a1c042808b0b1203e406d80cf0e120c9c09f4045808a009c00a800f002602240c5808509760134334805d01b6017c061807a80bf0b4c07e405d869e017c3b08325044e017202fc2d1010a01da02ec7a922ee086a026c027001e005400980870112034c1c980450316028c042804d01b6152c42881ad007e45f4067917a809b034c29491bb00ba152c026405d8d36071a026c1c108423182022c027007b021c06b40278026005401381b117d5009e0098027016a037c0d3819f009601d420b800f166611ec06481050e421c1c1be809703fe24b2013c03d0492009a01ec013002a15f4599819b025600f4124819f024a01a40df86f1007e030c55386a90b72217a01ec249033e06fc5504013802a003c009402980420b7416f808700961cb410f8355044e07a47a4402180520054007808700421f942e8882d007a087c11080450a2e0ac2022cb09160e380201ec03d008a0fac2188c3304022a8a022c40b0bc630c201ecc3902ce05b40b08c1718c60804613402988ba008600a8c4e802f0b141658592802b011400a80270a2216b400b8e4d00c2018c015800f0042406c07c4027843a474c0924021808a01840078055002a00843bd8f4d07b214442d680171c9a017c10e810f004e3e9410c8a6f19560f5c0d2815f00dd009e00a804500c2008402f800f00aa00ac11a821d07b20e3c07582c5015d008602a813100b900560228061002e0154007804b00420f643bd838f072200f42888f4d0b5a0e0c026810f00fe)) (q (ReplayFast.packedGroup 6 0x2600680b5000201a4092800b0146003c05882e9069a005c92184248003003402d801d00020924004801518c1002605a800701b60024168809c800300740038085049210840668011000212144634001800e12d4905800900010046005801d0492108442e871d0e2212d400f806b00220c6c04c401f8016001c042801d0842217438e8711069a02d406680a3003e06cc1718aa91e023efc8778099014a01c40fb82d30216022c046898f0b7e035200fc0b524861bc40fb8339083d007605a80a3003a007c32d8e030042123c005800701460d3406080ed15fa251c0e48cb2804309240038085001612dc25a848f11ae217406680c1090a1c7438f840b15621c4437c920b031e05643cf401f803a007c1248007010a002c05a80a310ba03341a6871d0e3e1c4437c8021001e030400d840b0132056424791f911ad00860038085001602d405180b10cba006c46b8099063621ac0088ab0803f02d406680010d8a336200ec00b016a10842dc885d01821c8432d86fb08260e6409b86c50c75002e0058007016a028c00e812523a62b2200ec0a3001a002c003808511b242ac38e8711049212d400f807101e63efc55a8ae1003a482a00fc0a3096e063c2428ab4803b490c3c98f5280171084015820d084202d400580db003e0074066805b1a15007605a80a3127a007411b401f800e02d4051811f004e234449e801d946a0d1400b400b801602d425a8027024a0ddc002400b800e002c192801f000e002c19484210146253c10380208017002c00380a3016a008c007834f084212ac00e82cd041a007c4a7802100ae281200fc20d0049002e00380a3016a008c00784210bb212ec25c81eb023e007c0108025064a006c325854b044e0b342828b2f075a39cc5e9914100161da2011c421016a028c0148023084202d4051802f004e24f40df87b309a62a9a013c421004d00be210802a80471084011802b804e02d42f54023884202d40518023005308dc013c3412155008e05a80a30046081c4a7848f1279008e077865b08420084013801b0045009e21080b50146225c0398e11012a033451a4025816a028c011848f046d008e21080250045008605a80a3159a05dc0104025884202d405184ab091e24f40ce80730b1a0662011c0b5014623fc4f980730043033404a401f8bb2086a00ec373000d006e003834f016a12ec5828335044e0c941668b2f0399005e10383128023021c7284007801a006c0038011002e02d410e91dd00c9001e00880b5043a001c3d3401b802202d40ab40078022001c00b80b5043a028c32d865d0036051414f80c910ca08b414d835501da3b9200dc01b19aa02d4231821c803702d4362801e8023003400880a3002e006c1648036803700440518017059629d2008c0a3002e02d410e848f14ea352c56f4007821e001c02d8003816a00440014007803a001c00b80b5043a12ec25c805b001a0b7c16e8029065e089c01083fd00362fac5ec808b03aa3d2a010c123004e0f647be802e803b00a404384ab096e10141ff80071e1e01ec00dc1fb0049001e02d8007096e12d46a9810e802b008c40e400780c2016c00a8103000e0e3c001401580b6005c00684ab096a00542a68f0b1d0e115a00ac0d3071e15f2003c0b501b60a0c13e828b000e005405a854d02950056044805b0039001e05a8007071e3fbc00d4007816a12ac25a8459002a001a00dc05b0179005e00b80210032006c1d486a9078e00c200dc017004212ec25c84b7095600ac00d83ad0d4a012407e402b802e00ac011802d816a39ca015c6b3016a087408780f1002e051401580db0d8a014c05d8ed5050608f411a803317c100ae05a801e8043006400b802b016a016c016854d078e391c0298021176100c602d84b7095601f4200402d802e02d410e86b50d5600b401c402b80b602d475583a90242228a00bc05b0052005c01480b5043a00ac017c00108ca0342015c0290002038c0594029816a39cc05a86c517d5005e01280bc802339dc00e400f801e00ec065901d1469003e06d8000801b026c00b81470022024c1a8804b001a0c9c0c48efd02f632cc268846d027602fc03c81df0bde04fc30e824303b6095c12280350d16003a006c01101260034042809b222600a2006c011010a00ac0068ecf17d500ae008809301362f62014ccaf0c4d0046008810e804f01440248ea6803f00e410e40118022007c0138029002e026c30485c7005602f47848bea805732bc6604029802e167c0194027843a005c2cf801f013606f401385dd005200cc0dc86c5198100a602383c700521fa2013c01700c20e94013401f802e167c04d802b096e02ac05a802f003e051428585110b5a008a010cf0f00f5007e017802b016a026c00f80bd0a2216b401080bc805f00ac25b801f005e2faa015c09b0379007e04d81bd003e026c8bd8ecf009e02d4362821d002e167c25b80ab0fd212e457f81cb1f8e07440ea8caf0ebe03a405e8529006203fc1868127004e00ac1c782151dda016407a401f802e07440ea8caf1722026c2fd80df016a1b1408380bd074e00ac10a80fc802f007c01e802b007e005c021804512fa29d40fa880702121c84383809100e20104792849714bd010601f801f008a00f40158017008625f40fa808b0b520102022c01f007e00f4015801700861a3411d4043803e) (ReplayFast.packedGroup 3 0x40c58018800302d4000800500b6003c05a800100d2004c09284b7000e000c92180c308aa1ec40c6400780b60044004800d016a12ac000819d0026001c0518e2b04ee3e0c5ba80bd1ce632bc14f83710455000e005805b001e02d40008069096a000c67b920b0685002e007800700120d3c00680b50002049419580690016028c25586810b7217b44658099126e414c05488288023028c05a800100263c8c2ab800f09560674296860f0caa3d5425a805b017a1f74050838f00c1003e00480b50002004c092800701461bc400d863700b63c8c7aa86f30aae1a7401680bc8013000400480b5000b0494009862f0009))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28195 : (runProg 6 (evenMask 217) (s28195,get4 s28195 0) p28195).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1_H4_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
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
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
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
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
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
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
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
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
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
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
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
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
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
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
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
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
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
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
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
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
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
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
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
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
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
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6231 := (m.poolC false [9, 63] [60] 0 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 63] [12] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h8 h12 h15 h20 h39 h44 h64 h72 h76 h79 h80 h84 h102 h103 h108 h128
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u20 (R u12 (R u8 Z158 8) 12) 20)
  have u7 := (R u39 (R u15 (R u8 Z309 8) 15) 39)
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u38 := (R u102 Z1924 102)
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u45 (R u39 (R u15 Z2397 15) 39) 45)
  have u49 := Z2488
  have u113 := Z2489
  have u13 := (R u45 (R u29 (R u15 Z634 15) 29) 45)
  have good : Claims4 f s28195 := ⟨⟨⟨⟨⟨⟨(R u1 Z18 1),Z4431,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u20 Z1214 20),Z5649,(R u20 Z1214 20),(R u20 Z1214 20)⟩,⟨(R u102 Z1972 102),(R Z6767 u4 4),(R u102 Z1972 102),(R u102 Z1972 102)⟩,(R Z2887 u128 128)⟩,⟨⟨(R u102 Z293 102),Z5092,(R u102 Z293 102),(R u102 Z293 102)⟩,⟨Z1391,Z5772,Z1391,Z1391⟩,⟨(R u44 Z2243 44),Z6962,(R u44 Z2243 44),(R u44 Z2243 44)⟩,Z3043⟩,⟨⟨Z722,Z5444,Z722,Z722⟩,⟨(R u93 Z1492 93),(R Z5992 u4 4),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u113 Z2506 113),Z7314,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3341⟩,⟨⟨(R u93 Z1082 93),Z5546,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6426,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2708 113),Z7661,(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3733⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4507,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z1253 u72 72) u84 84),Z5670,(R (R Z1253 u72 72) u84 84),(R (R Z1253 u72 72) u84 84)⟩,⟨(R u39 (R u8 Z2040 8) 39),(R Z6808 u4 4),(R u39 (R u8 Z2040 8) 39),(R u39 (R u8 Z2040 8) 39)⟩,Z2959⟩,⟨⟨(R u65 Z446 65),Z5117,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1411,Z5839,Z1411,Z1411⟩,⟨(R u44 Z2263 44),(R Z7062 u7 7),(R u44 Z2263 44),(R u44 Z2263 44)⟩,(R u44 Z3072 44)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5469,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1509 29),(R Z6102 u7 7),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u49 Z2530 49),(R (R Z7369 u64 64) u128 128),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3464⟩,⟨⟨Z1125,Z5577,Z1125,Z1125⟩,⟨Z1800,Z6524,Z1800,Z1800⟩,⟨(R u102 Z2772 102),Z7720,(R u102 Z2772 102),(R u102 Z2772 102)⟩,Z3823⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4587,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1330,Z5703,Z1330,Z1330⟩,⟨(R u44 Z2150 44),(R Z6829 u4 4),(R u44 Z2150 44),(R u44 Z2150 44)⟩,Z2986⟩,⟨⟨(R Z507 u76 76),Z5155,(R Z507 u76 76),(R Z507 u76 76)⟩,⟨(R u20 Z1428 20),Z5855,(R u20 Z1428 20),(R u20 Z1428 20)⟩,⟨(R u109 Z2324 109),(R (R (R Z7117 u7 7) u64 64) u128 128),(R u109 Z2324 109),(R u109 Z2324 109)⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨Z934,Z5500,Z934,Z934⟩,⟨(R u29 Z1557 29),Z6192,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u49 Z2578 49),(R (R Z7545 u64 64) u128 128),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3564⟩,⟨⟨Z1155,Z5596,Z1155,Z1155⟩,⟨(R u44 Z1832 44),Z6680,(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨Z2815,(R (R Z7795 u64 64) u128 128),Z2815,Z2815⟩,Z3877⟩⟩,⟨⟨⟨(R (R (R Z192 u72 72) u76 76) u84 84),Z4700,(R (R (R Z192 u72 72) u76 76) u84 84),(R (R (R Z192 u72 72) u76 76) u84 84)⟩,⟨Z1355,Z5739,Z1355,Z1355⟩,⟨Z2189,(R (R (R Z6862 u4 4) u64 64) u128 128),Z2189,Z2189⟩,Z3009⟩,⟨⟨(R u44 (R u12 Z569 12) 44),Z5418,(R u44 (R u12 Z569 12) 44),(R u44 (R u12 Z569 12) 44)⟩,⟨(R u29 Z1468 29),Z5871,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2361 109),(R (R (R Z7169 u7 7) u64 64) u128 128),(R u109 Z2361 109),(R u109 Z2361 109)⟩,(R (R Z3235 u47 47) u64 64)⟩,⟨⟨(R u20 Z994 20),Z5519,(R u20 Z994 20),(R u20 Z994 20)⟩,⟨(R (R Z1629 u16 16) u64 64),Z6256,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨Z2645,(R (R Z7604 u64 64) u128 128),Z2645,Z2645⟩,Z3637⟩,⟨⟨Z1196,Z5633,Z1196,Z1196⟩,⟨(R Z1869 u108 108),(R (R Z6736 u4 4) u7 7),(R Z1869 u108 108),(R Z1869 u108 108)⟩,Z2847,Z4175⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4459,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u20 (R u8 Z1218 8) 20),Z5653,(R u20 (R u8 Z1218 8) 20),(R u20 (R u8 Z1218 8) 20)⟩,⟨(R u102 Z1976 102),(R Z6777 u4 4),(R u102 Z1976 102),(R u102 Z1976 102)⟩,(R Z2891 u128 128)⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z5098,(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1395,Z5776,Z1395,Z1395⟩,⟨(R u44 Z2248 44),Z6990,(R u44 Z2248 44),(R u44 Z2248 44)⟩,Z3047⟩,⟨⟨(R (R (R u15 (R (R Z748 u7 7) u13 13) 15) u16 16) u47 47),Z5451,(R (R (R u15 (R (R Z748 u7 7) u13 13) 15) u16 16) u47 47),(R (R (R u15 (R (R Z748 u7 7) u13 13) 15) u16 16) u47 47)⟩,⟨(R u93 Z1496 93),(R Z6000 u4 4),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u113 Z2512 113),Z7332,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3399⟩,⟨⟨Z1096,Z5550,Z1096,Z1096⟩,⟨(R Z1735 u38 38),Z6464,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u113 Z2720 113),(R (R Z7681 u64 64) u128 128),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3741⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4531,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u93 Z1286 93),Z5690,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u102 Z2067 102),(R Z6816 u4 4),(R u102 Z2067 102),(R u102 Z2067 102)⟩,Z2969⟩,⟨⟨(R u12 Z471 12),Z5128,(R u12 Z471 12),(R u12 Z471 12)⟩,⟨(R u20 Z1415 20),Z5843,(R u20 Z1415 20),(R u20 Z1415 20)⟩,⟨(R (R u45 (R Z2312 u13 13) 45) u47 47),(R Z7084 u7 7),(R (R u45 (R Z2312 u13 13) 45) u47 47),(R (R u45 (R Z2312 u13 13) 45) u47 47)⟩,Z3093⟩,⟨⟨Z883,Z5488,Z883,Z883⟩,⟨(R u93 Z1529 93),(R Z6120 u7 7),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u113 Z2551 113),(R (R Z7391 u64 64) u128 128),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3493⟩,⟨⟨Z1133,Z5581,Z1133,Z1133⟩,⟨(R Z1814 u103 103),Z6564,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u102 Z2776 102),(R (R Z7729 u64 64) u128 128),(R u102 Z2776 102),(R u102 Z2776 102)⟩,Z3832⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4663,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1337,Z5707,Z1337,Z1337⟩,⟨Z2161,(R Z6834 u4 4),Z2161,Z2161⟩,Z2990⟩,⟨⟨Z512,Z5175,Z512,Z512⟩,⟨(R u12 Z1432 12),Z5859,(R u12 Z1432 12),(R u12 Z1432 12)⟩,⟨Z2329,(R Z7125 u7 7),Z2329,Z2329⟩,(R Z3180 u64 64)⟩,⟨⟨Z962,Z5504,Z962,Z962⟩,⟨(R u29 (R u15 Z1567 15) 29),Z6216,(R u29 (R u15 Z1567 15) 29),(R u29 (R u15 Z1567 15) 29)⟩,⟨(R u113 Z2602 113),(R (R Z7565 u64 64) u128 128),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3575⟩,⟨⟨Z1175,Z5604,Z1175,Z1175⟩,⟨Z1848,(R (R Z6698 u64 64) u128 128),Z1848,Z1848⟩,⟨Z2822,(R (R Z7817 u64 64) u128 128),Z2822,Z2822⟩,Z3881⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4707,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1359,Z5743,Z1359,Z1359⟩,⟨Z2209,(R (R (R Z6877 u4 4) u64 64) u128 128),Z2209,Z2209⟩,Z3026⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z5425,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1474 29),(R (R Z5960 u4 4) u7 7),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2365 109),Z7215,(R u109 Z2365 109),(R u109 Z2365 109)⟩,(R Z3259 u128 128)⟩,⟨⟨(R u20 Z1002 20),Z5527,(R u20 Z1002 20),(R u20 Z1002 20)⟩,⟨(R u80 Z1638 80),Z6284,(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨Z2660,(R (R Z7626 u64 64) u128 128),Z2660,Z2660⟩,Z3647⟩,⟨⟨Z1200,Z5637,Z1200,Z1200⟩,⟨(R u109 (R u102 Z1906 102) 109),(R (R Z6745 u4 4) u7 7),(R u109 (R u102 Z1906 102) 109),(R u109 (R u102 Z1906 102) 109)⟩,(R Z2864 u64 64),Z4319⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4475,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1229,Z5660,Z1229,Z1229⟩,⟨(R (R u39 (R Z2001 u7 7) 39) u47 47),(R Z6795 u4 4),(R (R u39 (R Z2001 u7 7) 39) u47 47),(R (R u39 (R Z2001 u7 7) 39) u47 47)⟩,(R u113 Z2927 113)⟩,⟨⟨(R (R u8 (R (R Z374 u4 4) u7 7) 8) u16 16),Z5102,(R (R u8 (R (R Z374 u4 4) u7 7) 8) u16 16),(R (R u8 (R (R Z374 u4 4) u7 7) 8) u16 16)⟩,⟨Z1402,Z5782,Z1402,Z1402⟩,⟨(R u44 Z2254 44),Z7007,(R u44 Z2254 44),(R u44 Z2254 44)⟩,Z3051⟩,⟨⟨(R u80 (R (R (R Z825 u72 72) u76 76) u79 79) 80),Z5458,(R u80 (R (R (R Z825 u72 72) u76 76) u79 79) 80),(R u80 (R (R (R Z825 u72 72) u76 76) u79 79) 80)⟩,⟨(R u29 Z1501 29),(R Z6016 u4 4),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u113 Z2516 113),Z7344,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3452⟩,⟨⟨Z1111,Z5569,Z1111,Z1111⟩,⟨(R u102 Z1750 102),(R (R Z6492 u64 64) u128 128),(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨Z2749,Z7694,Z2749,Z2749⟩,Z3761⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4547,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1304,Z5695,Z1304,Z1304⟩,⟨(R (R Z2081 u72 72) u103 103),(R Z6820 u4 4),(R (R Z2081 u72 72) u103 103),(R (R Z2081 u72 72) u103 103)⟩,Z2975⟩,⟨⟨Z478,Z5136,Z478,Z478⟩,⟨(R u12 Z1419 12),Z5847,(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨(R u109 Z2316 109),(R Z7098 u7 7),(R u109 Z2316 109),(R u109 Z2316 109)⟩,(R Z3102 u108 108)⟩,⟨⟨Z908,Z5492,Z908,Z908⟩,⟨(R u93 Z1533 93),(R Z6148 u7 7),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2555 113),(R (R Z7500 u64 64) u128 128),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3527⟩,⟨⟨Z1140,Z5585,Z1140,Z1140⟩,⟨Z1819,(R (R Z6600 u64 64) u128 128),Z1819,Z1819⟩,⟨(R u102 Z2780 102),(R (R Z7740 u64 64) u128 128),(R u102 Z2780 102),(R u102 Z2780 102)⟩,Z3855⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4679,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1345,Z5713,Z1345,Z1345⟩,⟨Z2179,(R Z6839 u4 4),Z2179,Z2179⟩,Z2994⟩,⟨⟨(R u15 Z531 15),Z5182,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1446,Z5863,Z1446,Z1446⟩,⟨(R u45 Z2335 45),(R Z7137 u7 7),(R u45 Z2335 45),(R u45 Z2335 45)⟩,(R Z3205 u128 128)⟩,⟨⟨(R Z983 u84 84),Z5508,(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R u93 Z1581 93),(R (R Z6232 u64 64) u128 128),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2612 113),Z7570,(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3613⟩,⟨⟨Z1180,Z5610,Z1180,Z1180⟩,⟨Z1856,(R Z6718 u4 4),Z1856,Z1856⟩,(R Z2836 u103 103),Z3885⟩⟩,⟨⟨⟨Z247,Z4719,Z247,Z247⟩,⟨Z1381,Z5747,Z1381,Z1381⟩,⟨Z2232,(R Z6892 u7 7),Z2232,Z2232⟩,Z3031⟩,⟨⟨(R (R Z692 u13 13) u16 16),Z5429,(R (R Z692 u13 13) u16 16),(R (R Z692 u13 13) u16 16)⟩,⟨(R u93 Z1484 93),(R Z5976 u4 4),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R (R Z2433 u79 79) u103 103),(R (R Z7247 u64 64) u128 128),(R (R Z2433 u79 79) u103 103),(R (R Z2433 u79 79) u103 103)⟩,Z3318⟩,⟨⟨(R u20 (R Z1015 u4 4) 20),Z5531,(R u20 (R Z1015 u4 4) 20),(R u20 (R Z1015 u4 4) 20)⟩,⟨(R u80 Z1649 80),Z6354,(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨Z2668,(R (R Z7642 u64 64) u128 128),Z2668,Z2668⟩,Z3682⟩,⟨⟨Z1205,Z5641,Z1205,Z1205⟩,⟨(R u102 Z1956 102),(R Z6751 u4 4),(R u102 Z1956 102),(R u102 Z1956 102)⟩,Z2870,Z4352⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4496,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R Z1248 u72 72) u84 84),Z5666,(R (R Z1248 u72 72) u84 84),(R (R Z1248 u72 72) u84 84)⟩,⟨(R u39 Z2036 39),(R Z6804 u4 4),(R u39 Z2036 39),(R u39 Z2036 39)⟩,Z2942⟩,⟨⟨(R (R u8 (R Z379 u4 4) 8) u16 16),Z5110,(R (R u8 (R Z379 u4 4) 8) u16 16),(R (R u8 (R Z379 u4 4) 8) u16 16)⟩,⟨Z1407,Z5786,Z1407,Z1407⟩,⟨(R u44 Z2259 44),(R Z7056 u7 7),(R u44 Z2259 44),(R u44 Z2259 44)⟩,(R u44 Z3062 44)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5463,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1505 29),(R (R (R Z6026 u4 4) u64 64) u128 128),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u49 Z2523 49),Z7353,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3458⟩,⟨⟨Z1118,Z5573,Z1118,Z1118⟩,⟨Z1765,Z6510,Z1765,Z1765⟩,⟨(R u102 Z2768 102),Z7703,(R u102 Z2768 102),(R u102 Z2768 102)⟩,Z3771⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4571,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1323,Z5699,Z1323,Z1323⟩,⟨(R u109 Z2121 109),(R Z6825 u4 4),(R u109 Z2121 109),(R u109 Z2121 109)⟩,Z2982⟩,⟨⟨Z503,Z5151,Z503,Z503⟩,⟨(R u20 Z1424 20),Z5851,(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨(R u109 Z2320 109),(R Z7107 u7 7),(R u109 Z2320 109),(R u109 Z2320 109)⟩,(R u45 (R u29 Z3121 29) 45)⟩,⟨⟨(R Z930 u84 84),Z5496,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1553,Z6182,Z1553,Z1553⟩,⟨Z2574,(R (R Z7521 u64 64) u128 128),Z2574,Z2574⟩,Z3536⟩,⟨⟨Z1145,Z5592,Z1145,Z1145⟩,⟨Z1824,Z6624,Z1824,Z1824⟩,⟨(R u39 Z2795 39),Z7774,(R u39 Z2795 39),(R u39 Z2795 39)⟩,Z3873⟩⟩,⟨⟨⟨(R (R (R Z188 u72 72) u76 76) u84 84),Z4694,(R (R (R Z188 u72 72) u76 76) u84 84),(R (R (R Z188 u72 72) u76 76) u84 84)⟩,⟨Z1349,Z5732,Z1349,Z1349⟩,⟨(R Z2184 u108 108),(R Z6848 u4 4),(R Z2184 u108 108),(R Z2184 u108 108)⟩,Z2998⟩,⟨⟨(R (R Z560 u76 76) u79 79),Z5189,(R (R Z560 u76 76) u79 79),(R (R Z560 u76 76) u79 79)⟩,⟨(R Z1462 u76 76),Z5867,(R Z1462 u76 76),(R Z1462 u76 76)⟩,⟨(R u109 (R u102 Z2357 102) 109),(R (R (R Z7151 u7 7) u64 64) u128 128),(R u109 (R u102 Z2357 102) 109),(R u109 (R u102 Z2357 102) 109)⟩,Z3209⟩,⟨⟨Z988,Z5515,Z988,Z988⟩,⟨(R u93 Z1594 93),Z6246,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2616 113),Z7579,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3619⟩,⟨⟨Z1190,Z5614,Z1190,Z1190⟩,⟨(R Z1865 u108 108),(R (R (R Z6730 u4 4) u64 64) u128 128),(R Z1865 u108 108),(R Z1865 u108 108)⟩,Z2840,Z4151⟩⟩,⟨⟨⟨(R u102 Z283 102),Z5088,(R u102 Z283 102),(R u102 Z283 102)⟩,⟨Z1386,Z5768,Z1386,Z1386⟩,⟨(R Z2238 u108 108),Z6923,(R Z2238 u108 108),(R Z2238 u108 108)⟩,Z3035⟩,⟨⟨(R Z696 u13 13),Z5438,(R Z696 u13 13),(R Z696 u13 13)⟩,⟨(R u93 Z1488 93),(R Z5984 u4 4),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u80 Z2476 80),(R (R Z7291 u64 64) u128 128),(R u80 Z2476 80),(R u80 Z2476 80)⟩,Z3333⟩,⟨⟨(R u29 Z1051 29),Z5538,(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6406,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R Z2677 u84 84),Z7654,(R Z2677 u84 84),(R Z2677 u84 84)⟩,Z3715⟩,⟨⟨Z1210,Z5645,Z1210,Z1210⟩,⟨(R u102 Z1966 102),(R Z6760 u4 4),(R u102 Z1966 102),(R u102 Z1966 102)⟩,Z2878,Z4403⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4447,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u8 Z1215 8),Z5650,(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨(R u102 Z1973 102),(R Z6768 u4 4),(R u102 Z1973 102),(R u102 Z1973 102)⟩,(R Z2888 u128 128)⟩,⟨⟨(R Z294 u72 72),Z5095,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1392,Z5773,Z1392,Z1392⟩,⟨(R u44 Z2244 44),Z6972,(R u44 Z2244 44),(R u44 Z2244 44)⟩,Z3044⟩,⟨⟨(R (R u15 (R (R Z745 u7 7) u13 13) 15) u16 16),Z5448,(R (R u15 (R (R Z745 u7 7) u13 13) 15) u16 16),(R (R u15 (R (R Z745 u7 7) u13 13) 15) u16 16)⟩,⟨(R u93 Z1493 93),(R Z5994 u4 4),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u113 Z2507 113),Z7320,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3392⟩,⟨⟨(R u93 Z1083 93),Z5547,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6440,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2713 113),Z7664,(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3735⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4513,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1254,Z5671,Z1254,Z1254⟩,⟨(R u8 Z2048 8),(R Z6810 u4 4),(R u8 Z2048 8),(R u8 Z2048 8)⟩,Z2962⟩,⟨⟨Z455,Z5121,Z455,Z455⟩,⟨Z1412,Z5840,Z1412,Z1412⟩,⟨(R u45 Z2298 45),(R Z7066 u7 7),(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3080⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5470,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1510 29),(R Z6106 u7 7),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u49 Z2532 49),Z7375,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3465⟩,⟨⟨Z1127,Z5578,Z1127,Z1127⟩,⟨Z1801,(R (R Z6530 u64 64) u128 128),Z1801,Z1801⟩,⟨Z2773,Z7721,Z2773,Z2773⟩,Z3826⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4651,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1333,Z5704,Z1333,Z1333⟩,⟨(R u44 Z2151 44),(R Z6830 u4 4),(R u44 Z2151 44),(R u44 Z2151 44)⟩,Z2987⟩,⟨⟨(R Z508 u76 76),Z5156,(R Z508 u76 76),(R Z508 u76 76)⟩,⟨(R u12 Z1429 12),Z5856,(R u12 Z1429 12),(R u12 Z1429 12)⟩,⟨(R u109 Z2325 109),(R Z7122 u7 7),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3158⟩,⟨⟨Z936,Z5501,Z936,Z936⟩,⟨(R u29 Z1564 29),Z6196,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2589 49),(R (R Z7556 u64 64) u128 128),(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3566⟩,⟨⟨(R Z1169 u7 7),Z5598,(R Z1169 u7 7),(R Z1169 u7 7)⟩,⟨(R u44 Z1835 44),(R (R Z6686 u64 64) u128 128),(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨Z2817,(R (R Z7796 u64 64) u128 128),Z2817,Z2817⟩,Z3878⟩⟩,⟨⟨⟨(R (R (R Z193 u72 72) u76 76) u84 84),Z4702,(R (R (R Z193 u72 72) u76 76) u84 84),(R (R (R Z193 u72 72) u76 76) u84 84)⟩,⟨Z1356,Z5740,Z1356,Z1356⟩,⟨(R u44 Z2197 44),(R Z6870 u4 4),(R u44 Z2197 44),(R u44 Z2197 44)⟩,Z3017⟩,⟨⟨(R u44 (R u12 Z575 12) 44),Z5419,(R u44 (R u12 Z575 12) 44),(R u44 (R u12 Z575 12) 44)⟩,⟨(R u29 Z1469 29),Z5872,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2362 109),(R (R (R Z7171 u7 7) u64 64) u128 128),(R u109 Z2362 109),(R u109 Z2362 109)⟩,(R Z3237 u47 47)⟩,⟨⟨(R u20 Z996 20),Z5520,(R u20 Z996 20),(R u20 Z996 20)⟩,⟨(R (R Z1630 u16 16) u64 64),Z6272,(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R u20 Z2646 20),Z7606,(R u20 Z2646 20),(R u20 Z2646 20)⟩,Z3639⟩,⟨⟨Z1197,Z5634,Z1197,Z1197⟩,⟨(R Z1870 u108 108),(R (R Z6737 u4 4) u7 7),(R Z1870 u108 108),(R Z1870 u108 108)⟩,Z2850,Z4179⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4463,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u20 Z1219 20),Z5657,(R u20 Z1219 20),(R u20 Z1219 20)⟩,⟨(R u39 Z1983 39),(R (R (R Z6778 u4 4) u64 64) u128 128),(R u39 Z1983 39),(R u39 Z1983 39)⟩,(R Z2892 u128 128)⟩,⟨⟨(R (R (R Z350 u72 72) u79 79) u103 103),Z5099,(R (R (R Z350 u72 72) u79 79) u103 103),(R (R (R Z350 u72 72) u79 79) u103 103)⟩,⟨Z1396,Z5777,Z1396,Z1396⟩,⟨(R u44 (R u12 Z2249 12) 44),(R (R Z6991 u64 64) u128 128),(R u44 (R u12 Z2249 12) 44),(R u44 (R u12 Z2249 12) 44)⟩,Z3048⟩,⟨⟨(R (R u15 (R (R Z750 u7 7) u13 13) 15) u47 47),Z5453,(R (R u15 (R (R Z750 u7 7) u13 13) 15) u47 47),(R (R u15 (R (R Z750 u7 7) u13 13) 15) u47 47)⟩,⟨(R u93 Z1497 93),(R Z6006 u4 4),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u113 Z2513 113),Z7335,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3432⟩,⟨⟨Z1101,Z5566,Z1101,Z1101⟩,⟨Z1736,Z6470,Z1736,Z1736⟩,⟨Z2731,(R (R Z7684 u64 64) u128 128),Z2731,Z2731⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4535,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u93 Z1287 93),Z5692,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u102 Z2068 102),(R (R (R Z6817 u4 4) u64 64) u128 128),(R u102 Z2068 102),(R u102 Z2068 102)⟩,Z2970⟩,⟨⟨(R u12 Z472 12),Z5132,(R u12 Z472 12),(R u12 Z472 12)⟩,⟨(R u12 Z1416 12),Z5844,(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨(R u109 Z2313 109),(R (R (R Z7094 u7 7) u64 64) u128 128),(R u109 Z2313 109),(R u109 Z2313 109)⟩,(R (R Z3099 u108 108) u128 128)⟩,⟨⟨(R u20 Z894 20),Z5489,(R u20 Z894 20),(R u20 Z894 20)⟩,⟨(R u93 Z1530 93),(R Z6122 u7 7),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u113 Z2552 113),(R (R Z7394 u64 64) u128 128),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3495⟩,⟨⟨Z1134,Z5582,Z1134,Z1134⟩,⟨Z1815,(R (R Z6567 u64 64) u128 128),Z1815,Z1815⟩,⟨(R u102 Z2777 102),Z7730,(R u102 Z2777 102),(R u102 Z2777 102)⟩,Z3843⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4667,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1341,Z5710,Z1341,Z1341⟩,⟨Z2170,(R Z6835 u4 4),Z2170,Z2170⟩,Z2991⟩,⟨⟨(R u15 (R u12 Z518 12) 15),Z5179,(R u15 (R u12 Z518 12) 15),(R u15 (R u12 Z518 12) 15)⟩,⟨(R u20 (R u12 Z1433 12) 20),Z5860,(R u20 (R u12 Z1433 12) 20),(R u20 (R u12 Z1433 12) 20)⟩,⟨(R u45 Z2330 45),(R Z7126 u7 7),(R u45 Z2330 45),(R u45 Z2330 45)⟩,(R Z3181 u64 64)⟩,⟨⟨Z979,Z5505,Z979,Z979⟩,⟨(R u29 Z1568 29),Z6220,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2603 113),Z7567,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3589⟩,⟨⟨Z1177,Z5605,Z1177,Z1177⟩,⟨Z1850,(R (R Z6708 u64 64) u128 128),Z1850,Z1850⟩,⟨Z2828,Z7840,Z2828,Z2828⟩,Z3882⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4708,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1360,Z5744,Z1360,Z1360⟩,⟨(R Z2215 u47 47),(R (R (R Z6882 u4 4) u64 64) u128 128),(R Z2215 u47 47),(R Z2215 u47 47)⟩,Z3028⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z5426,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1476 29),(R Z5964 u4 4),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u109 Z2409 109),Z7227,(R u109 Z2409 109),(R u109 Z2409 109)⟩,(R Z3260 u128 128)⟩,⟨⟨(R u20 Z1004 20),Z5528,(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨(R u80 Z1640 80),Z6288,(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨Z2662,(R (R Z7631 u64 64) u128 128),Z2662,Z2662⟩,Z3649⟩,⟨⟨Z1201,Z5638,Z1201,Z1201⟩,⟨(R u109 Z1917 109),(R (R (R (R Z6747 u4 4) u7 7) u64 64) u128 128),(R u109 Z1917 109),(R u109 Z1917 109)⟩,(R Z2865 u64 64),Z4347⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4487,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1231,Z5661,Z1231,Z1231⟩,⟨(R (R u39 (R Z2002 u7 7) 39) u47 47),(R Z6796 u4 4),(R (R u39 (R Z2002 u7 7) 39) u47 47),(R (R u39 (R Z2002 u7 7) 39) u47 47)⟩,(R u113 Z2928 113)⟩,⟨⟨(R (R u8 (R (R Z375 u4 4) u7 7) 8) u16 16),Z5105,(R (R u8 (R (R Z375 u4 4) u7 7) 8) u16 16),(R (R u8 (R (R Z375 u4 4) u7 7) 8) u16 16)⟩,⟨Z1403,Z5783,Z1403,Z1403⟩,⟨(R u44 (R u12 Z2255 12) 44),(R Z7037 u7 7),(R u44 (R u12 Z2255 12) 44),(R u44 (R u12 Z2255 12) 44)⟩,Z3052⟩,⟨⟨(R u80 (R (R Z826 u76 76) u79 79) 80),Z5459,(R u80 (R (R Z826 u76 76) u79 79) 80),(R u80 (R (R Z826 u76 76) u79 79) 80)⟩,⟨(R u29 Z1502 29),(R Z6020 u4 4),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u113 Z2517 113),Z7347,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3454⟩,⟨⟨Z1114,Z5570,Z1114,Z1114⟩,⟨(R u102 Z1751 102),Z6496,(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨Z2762,(R (R Z7696 u64 64) u128 128),Z2762,Z2762⟩,Z3762⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4551,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1307,Z5696,Z1307,Z1307⟩,⟨(R u109 Z2110 109),(R Z6821 u4 4),(R u109 Z2110 109),(R u109 Z2110 109)⟩,Z2976⟩,⟨⟨Z491,Z5137,Z491,Z491⟩,⟨Z1420,Z5848,Z1420,Z1420⟩,⟨(R u109 Z2317 109),(R Z7099 u7 7),(R u109 Z2317 109),(R u109 Z2317 109)⟩,(R (R Z3103 u108 108) u128 128)⟩,⟨⟨Z926,Z5493,Z926,Z926⟩,⟨(R u93 Z1534 93),(R Z6156 u7 7),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u113 Z2556 113),Z7501,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3528⟩,⟨⟨Z1142,Z5586,Z1142,Z1142⟩,⟨(R u44 Z1820 44),Z6608,(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨Z2782,(R (R Z7747 u64 64) u128 128),Z2782,Z2782⟩,Z3861⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4683,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1346,Z5714,Z1346,Z1346⟩,⟨Z2180,(R Z6840 u4 4),Z2180,Z2180⟩,Z2995⟩,⟨⟨Z554,Z5183,Z554,Z554⟩,⟨Z1452,Z5864,Z1452,Z1452⟩,⟨(R u45 Z2336 45),(R Z7139 u7 7),(R u45 Z2336 45),(R u45 Z2336 45)⟩,(R Z3206 u128 128)⟩,⟨⟨(R Z984 u84 84),Z5509,(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R u93 Z1583 93),Z6238,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 Z2613 113),Z7573,(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3614⟩,⟨⟨Z1181,Z5611,Z1181,Z1181⟩,⟨Z1857,(R Z6719 u4 4),Z1857,Z1857⟩,(R Z2837 u103 103),Z3886⟩⟩,⟨⟨⟨(R u8 Z261 8),Z4723,(R u8 Z261 8),(R u8 Z261 8)⟩,⟨Z1383,Z5749,Z1383,Z1383⟩,⟨Z2235,(R (R (R Z6900 u7 7) u64 64) u128 128),Z2235,Z2235⟩,Z3032⟩,⟨⟨(R (R Z693 u13 13) u16 16),Z5430,(R (R Z693 u13 13) u16 16),(R (R Z693 u13 13) u16 16)⟩,⟨(R u93 Z1485 93),(R Z5978 u4 4),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2435,(R (R Z7271 u64 64) u128 128),Z2435,Z2435⟩,Z3326⟩,⟨⟨Z1042,Z5532,Z1042,Z1042⟩,⟨(R Z1654 u128 128),Z6358,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨Z2671,Z7644,Z2671,Z2671⟩,Z3684⟩,⟨⟨(R u20 Z1206 20),Z5642,(R u20 Z1206 20),(R u20 Z1206 20)⟩,⟨(R u102 Z1957 102),(R Z6752 u4 4),(R u102 Z1957 102),(R u102 Z1957 102)⟩,Z2872,Z4367⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4498,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z1250 u72 72) u84 84),Z5667,(R (R Z1250 u72 72) u84 84),(R (R Z1250 u72 72) u84 84)⟩,⟨(R u39 (R u8 Z2037 8) 39),(R (R (R Z6805 u4 4) u64 64) u128 128),(R u39 (R u8 Z2037 8) 39),(R u39 (R u8 Z2037 8) 39)⟩,Z2946⟩,⟨⟨(R u65 Z434 65),Z5112,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1408,Z5787,Z1408,Z1408⟩,⟨(R u44 (R u12 Z2260 12) 44),(R Z7057 u7 7),(R u44 (R u12 Z2260 12) 44),(R u44 (R u12 Z2260 12) 44)⟩,(R u44 Z3066 44)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5466,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1506 29),(R (R (R Z6028 u4 4) u64 64) u128 128),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u49 Z2524 49),Z7360,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3460⟩,⟨⟨Z1119,Z5574,Z1119,Z1119⟩,⟨(R u39 Z1770 39),Z6512,(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨Z2769,(R (R Z7704 u64 64) u128 128),Z2769,Z2769⟩,Z3774⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4575,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1327,Z5700,Z1327,Z1327⟩,⟨(R u109 Z2122 109),(R Z6826 u4 4),(R u109 Z2122 109),(R u109 Z2122 109)⟩,Z2983⟩,⟨⟨Z504,Z5152,Z504,Z504⟩,⟨(R u12 Z1425 12),Z5852,(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨(R u109 Z2321 109),(R Z7109 u7 7),(R u109 Z2321 109),(R u109 Z2321 109)⟩,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨(R Z931 u84 84),Z5497,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R u29 Z1554 29),Z6184,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨Z2575,(R (R Z7530 u64 64) u128 128),Z2575,Z2575⟩,Z3540⟩,⟨⟨Z1146,Z5593,Z1146,Z1146⟩,⟨(R u44 Z1826 44),(R (R Z6626 u64 64) u128 128),(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨Z2796,(R (R Z7775 u64 64) u128 128),Z2796,Z2796⟩,Z3874⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u76 76),Z4695,(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨Z1350,Z5734,Z1350,Z1350⟩,⟨(R Z2185 u108 108),(R Z6850 u4 4),(R Z2185 u108 108),(R Z2185 u108 108)⟩,Z2999⟩,⟨⟨(R (R Z561 u76 76) u79 79),Z5190,(R (R Z561 u76 76) u79 79),(R (R Z561 u76 76) u79 79)⟩,⟨(R (R Z1463 u76 76) u84 84),Z5868,(R (R Z1463 u76 76) u84 84),(R (R Z1463 u76 76) u84 84)⟩,⟨(R u109 Z2358 109),(R Z7160 u7 7),(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3211⟩,⟨⟨(R u20 Z990 20),Z5516,(R u20 Z990 20),(R u20 Z990 20)⟩,⟨Z1606,Z6248,Z1606,Z1606⟩,⟨(R u113 Z2617 113),(R (R Z7587 u64 64) u128 128),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3620⟩,⟨⟨Z1193,Z5615,Z1193,Z1193⟩,⟨(R Z1866 u108 108),(R (R Z6732 u4 4) u7 7),(R Z1866 u108 108),(R Z1866 u108 108)⟩,Z2841,Z4163⟩⟩,⟨⟨⟨Z290,Z5089,Z290,Z290⟩,⟨Z1388,Z5769,Z1388,Z1388⟩,⟨(R Z2239 u108 108),Z6926,(R Z2239 u108 108),(R Z2239 u108 108)⟩,Z3037⟩,⟨⟨(R u80 Z708 80),Z5439,(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u93 Z1489 93),(R Z5986 u4 4),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R (R Z2482 u108 108) u128 128),Z7307,(R (R Z2482 u108 108) u128 128),(R (R Z2482 u108 108) u128 128)⟩,Z3335⟩,⟨⟨(R u93 Z1070 93),Z5539,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6408,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R Z2678 u84 84),Z7655,(R Z2678 u84 84),(R Z2678 u84 84)⟩,Z3719⟩,⟨⟨(R u8 Z1211 8),Z5646,(R u8 Z1211 8),(R u8 Z1211 8)⟩,⟨(R u102 Z1967 102),(R (R (R Z6763 u4 4) u64 64) u128 128),(R u102 Z1967 102),(R u102 Z1967 102)⟩,Z2879,Z4404⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z4451,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1216,Z5651,Z1216,Z1216⟩,⟨(R u102 Z1974 102),(R Z6771 u4 4),(R u102 Z1974 102),(R u102 Z1974 102)⟩,Z2889⟩,⟨⟨(R (R Z347 u72 72) u79 79),Z5096,(R (R Z347 u72 72) u79 79),(R (R Z347 u72 72) u79 79)⟩,⟨Z1393,Z5774,Z1393,Z1393⟩,⟨(R u44 (R u12 Z2246 12) 44),Z6979,(R u44 (R u12 Z2246 12) 44),(R u44 (R u12 Z2246 12) 44)⟩,Z3045⟩,⟨⟨(R (R (R u15 (R (R Z746 u7 7) u13 13) 15) u16 16) u47 47),Z5449,(R (R (R u15 (R (R Z746 u7 7) u13 13) 15) u16 16) u47 47),(R (R (R u15 (R (R Z746 u7 7) u13 13) 15) u16 16) u47 47)⟩,⟨(R u93 Z1494 93),(R Z5996 u4 4),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u113 Z2508 113),Z7321,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3393⟩,⟨⟨Z1091,Z5548,Z1091,Z1091⟩,⟨Z1712,Z6450,Z1712,Z1712⟩,⟨(R u113 Z2714 113),(R (R Z7666 u64 64) u128 128),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3738⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4515,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u29 Z1255 29),Z5688,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u8 Z2049 8),(R Z6812 u4 4),(R u8 Z2049 8),(R u8 Z2049 8)⟩,Z2964⟩,⟨⟨Z459,Z5123,Z459,Z459⟩,⟨Z1413,Z5841,Z1413,Z1413⟩,⟨(R u45 Z2299 45),(R (R (R Z7067 u7 7) u64 64) u128 128),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3082⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5471,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1527 93),(R Z6116 u7 7),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2549 113),(R (R Z7376 u64 64) u128 128),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3467⟩,⟨⟨Z1128,Z5579,Z1128,Z1128⟩,⟨(R Z1812 u103 103),(R (R Z6532 u64 64) u128 128),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u102 Z2774 102),(R (R Z7722 u64 64) u128 128),(R u102 Z2774 102),(R u102 Z2774 102)⟩,Z3827⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4655,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1335,Z5705,Z1335,Z1335⟩,⟨(R u44 Z2152 44),(R Z6831 u4 4),(R u44 Z2152 44),(R u44 Z2152 44)⟩,Z2988⟩,⟨⟨(R Z509 u76 76),Z5172,(R Z509 u76 76),(R Z509 u76 76)⟩,⟨(R u20 (R u12 Z1430 12) 20),Z5857,(R u20 (R u12 Z1430 12) 20),(R u20 (R u12 Z1430 12) 20)⟩,⟨(R u109 Z2326 109),(R Z7123 u7 7),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3175⟩,⟨⟨(R u20 Z941 20),Z5502,(R u20 Z941 20),(R u20 Z941 20)⟩,⟨(R u29 (R u15 Z1565 15) 29),Z6204,(R u29 (R u15 Z1565 15) 29),(R u29 (R u15 Z1565 15) 29)⟩,⟨(R u49 Z2590 49),(R (R Z7560 u64 64) u128 128),(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3570⟩,⟨⟨(R Z1172 u7 7),Z5602,(R Z1172 u7 7),(R Z1172 u7 7)⟩,⟨Z1845,(R (R Z6688 u64 64) u128 128),Z1845,Z1845⟩,⟨Z2818,(R (R Z7807 u64 64) u128 128),Z2818,Z2818⟩,Z3879⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4703,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1357,Z5741,Z1357,Z1357⟩,⟨(R u44 Z2198 44),(R Z6872 u4 4),(R u44 Z2198 44),(R u44 Z2198 44)⟩,Z3018⟩,⟨⟨(R u44 (R u12 Z581 12) 44),Z5420,(R u44 (R u12 Z581 12) 44),(R u44 (R u12 Z581 12) 44)⟩,⟨(R u29 Z1470 29),(R Z5954 u4 4),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 (R u102 Z2363 102) 109),Z7176,(R u109 (R u102 Z2363 102) 109),(R u109 (R u102 Z2363 102) 109)⟩,Z3254⟩,⟨⟨(R u20 Z998 20),Z5522,(R u20 Z998 20),(R u20 Z998 20)⟩,⟨(R (R Z1631 u16 16) u64 64),Z6276,(R (R Z1631 u16 16) u64 64),(R (R Z1631 u16 16) u64 64)⟩,⟨Z2649,(R (R Z7611 u64 64) u128 128),Z2649,Z2649⟩,Z3642⟩,⟨⟨Z1198,Z5635,Z1198,Z1198⟩,⟨Z1871,(R (R Z6740 u4 4) u7 7),Z1871,Z1871⟩,Z2853,Z4183⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4467,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u20 (R u8 Z1220 8) 20),Z5658,(R u20 (R u8 Z1220 8) 20),(R u20 (R u8 Z1220 8) 20)⟩,⟨(R (R u39 Z1998 39) u47 47),(R Z6793 u4 4),(R (R u39 Z1998 39) u47 47),(R (R u39 Z1998 39) u47 47)⟩,(R u49 Z2895 49)⟩,⟨⟨(R (R (R Z351 u72 72) u79 79) u103 103),Z5100,(R (R (R Z351 u72 72) u79 79) u103 103),(R (R (R Z351 u72 72) u79 79) u103 103)⟩,⟨Z1400,Z5778,Z1400,Z1400⟩,⟨(R u44 (R u12 Z2251 12) 44),(R (R Z7000 u64 64) u128 128),(R u44 (R u12 Z2251 12) 44),(R u44 (R u12 Z2251 12) 44)⟩,Z3049⟩,⟨⟨(R u80 Z819 80),Z5454,(R u80 Z819 80),(R u80 Z819 80)⟩,⟨(R u93 Z1499 93),(R Z6008 u4 4),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u113 Z2514 113),Z7337,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3434⟩,⟨⟨Z1105,Z5567,Z1105,Z1105⟩,⟨(R Z1737 u38 38),Z6484,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2734,(R (R Z7686 u64 64) u128 128),Z2734,Z2734⟩,Z3758⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4539,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u93 Z1292 93),Z5693,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u102 Z2070 102),(R Z6818 u4 4),(R u102 Z2070 102),(R u102 Z2070 102)⟩,Z2972⟩,⟨⟨(R u12 Z473 12),Z5134,(R u12 Z473 12),(R u12 Z473 12)⟩,⟨Z1417,Z5845,Z1417,Z1417⟩,⟨(R u109 Z2314 109),(R Z7095 u7 7),(R u109 Z2314 109),(R u109 Z2314 109)⟩,(R Z3100 u128 128)⟩,⟨⟨(R u20 Z895 20),Z5490,(R u20 Z895 20),(R u20 Z895 20)⟩,⟨(R u93 Z1531 93),(R Z6124 u7 7),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2553 113),Z7489,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3506⟩,⟨⟨Z1137,Z5583,Z1137,Z1137⟩,⟨(R Z1817 u103 103),(R (R Z6568 u64 64) u128 128),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2778,(R (R Z7731 u64 64) u128 128),Z2778,Z2778⟩,Z3847⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4671,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1343,Z5711,Z1343,Z1343⟩,⟨Z2171,(R Z6836 u4 4),Z2171,Z2171⟩,Z2992⟩,⟨⟨(R u15 (R u12 Z519 12) 15),Z5180,(R u15 (R u12 Z519 12) 15),(R u15 (R u12 Z519 12) 15)⟩,⟨Z1440,Z5861,Z1440,Z1440⟩,⟨(R u45 Z2332 45),(R (R (R Z7127 u7 7) u64 64) u128 128),(R u45 Z2332 45),(R u45 Z2332 45)⟩,(R Z3182 u64 64)⟩,⟨⟨Z980,Z5506,Z980,Z980⟩,⟨(R u29 (R u15 Z1569 15) 29),Z6224,(R u29 (R u15 Z1569 15) 29),(R u29 (R u15 Z1569 15) 29)⟩,⟨(R u113 Z2604 113),Z7568,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3591⟩,⟨⟨Z1178,Z5606,Z1178,Z1178⟩,⟨Z1851,(R (R Z6713 u4 4) u7 7),Z1851,Z1851⟩,⟨Z2831,(R (R Z7842 u64 64) u128 128),Z2831,Z2831⟩,Z3883⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4711,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1362,Z5745,Z1362,Z1362⟩,⟨Z2229,(R (R (R Z6883 u4 4) u64 64) u128 128),Z2229,Z2229⟩,Z3029⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z5427,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1477 29),(R Z5966 u4 4),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2411 109),(R (R Z7237 u64 64) u128 128),(R u109 Z2411 109),(R u109 Z2411 109)⟩,(R Z3261 u128 128)⟩,⟨⟨(R u20 Z1007 20),Z5529,(R u20 Z1007 20),(R u20 Z1007 20)⟩,⟨(R u80 Z1644 80),(R (R Z6290 u64 64) u128 128),(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨Z2665,Z7633,Z2665,Z2665⟩,Z3651⟩,⟨⟨Z1203,Z5639,Z1203,Z1203⟩,⟨(R u102 Z1951 102),(R Z6748 u4 4),(R u102 Z1951 102),(R u102 Z1951 102)⟩,(R Z2866 u64 64),Z4350⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4491,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1236,Z5662,Z1236,Z1236⟩,⟨(R (R u39 (R Z2003 u7 7) 39) u47 47),(R Z6800 u4 4),(R (R u39 (R Z2003 u7 7) 39) u47 47),(R (R u39 (R Z2003 u7 7) 39) u47 47)⟩,(R u113 Z2933 113)⟩,⟨⟨(R (R u8 (R Z377 u7 7) 8) u16 16),Z5108,(R (R u8 (R Z377 u7 7) 8) u16 16),(R (R u8 (R Z377 u7 7) 8) u16 16)⟩,⟨Z1404,Z5784,Z1404,Z1404⟩,⟨(R u44 (R u12 Z2257 12) 44),(R Z7049 u7 7),(R u44 (R u12 Z2257 12) 44),(R u44 (R u12 Z2257 12) 44)⟩,(R u44 Z3055 44)⟩,⟨⟨(R u80 (R (R (R Z828 u72 72) u76 76) u79 79) 80),Z5460,(R u80 (R (R (R Z828 u72 72) u76 76) u79 79) 80),(R u80 (R (R (R Z828 u72 72) u76 76) u79 79) 80)⟩,⟨(R u29 Z1503 29),(R Z6022 u4 4),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u113 Z2521 113),Z7351,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3455⟩,⟨⟨Z1116,Z5571,Z1116,Z1116⟩,⟨(R u102 Z1755 102),Z6500,(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R u102 Z2763 102),Z7699,(R u102 Z2763 102),(R u102 Z2763 102)⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4563,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1317,Z5697,Z1317,Z1317⟩,⟨(R u109 Z2115 109),(R Z6823 u4 4),(R u109 Z2115 109),(R u109 Z2115 109)⟩,Z2978⟩,⟨⟨Z492,Z5138,Z492,Z492⟩,⟨(R u20 (R u12 Z1421 12) 20),Z5849,(R u20 (R u12 Z1421 12) 20),(R u20 (R u12 Z1421 12) 20)⟩,⟨(R u109 Z2318 109),(R Z7103 u7 7),(R u109 Z2318 109),(R u109 Z2318 109)⟩,(R (R Z3104 u108 108) u128 128)⟩,⟨⟨Z927,Z5494,Z927,Z927⟩,⟨(R u93 Z1535 93),(R (R (R Z6166 u7 7) u64 64) u128 128),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2557 113),(R (R Z7511 u64 64) u128 128),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3531⟩,⟨⟨Z1143,Z5587,Z1143,Z1143⟩,⟨Z1821,Z6616,Z1821,Z1821⟩,⟨Z2787,(R (R Z7758 u64 64) u128 128),Z2787,Z2787⟩,Z3866⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4687,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1347,Z5715,Z1347,Z1347⟩,⟨Z2182,(R Z6842 u4 4),Z2182,Z2182⟩,Z2996⟩,⟨⟨Z558,Z5185,Z558,Z558⟩,⟨(R (R Z1460 u76 76) u84 84),Z5865,(R (R Z1460 u76 76) u84 84),(R (R Z1460 u76 76) u84 84)⟩,⟨(R u45 Z2339 45),(R (R (R Z7144 u7 7) u64 64) u128 128),(R u45 Z2339 45),(R u45 Z2339 45)⟩,(R Z3207 u128 128)⟩,⟨⟨(R Z985 u84 84),Z5510,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R u93 Z1590 93),Z6242,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2614 113),Z7574,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3615⟩,⟨⟨Z1182,Z5612,Z1182,Z1182⟩,⟨Z1860,(R Z6720 u4 4),Z1860,Z1860⟩,(R Z2838 u103 103),Z4143⟩⟩,⟨⟨⟨Z281,Z4727,Z281,Z281⟩,⟨Z1384,Z5751,Z1384,Z1384⟩,⟨(R Z2236 u108 108),(R (R Z6916 u64 64) u128 128),(R Z2236 u108 108),(R Z2236 u108 108)⟩,Z3033⟩,⟨⟨(R (R Z694 u13 13) u16 16),Z5433,(R (R Z694 u13 13) u16 16),(R (R Z694 u13 13) u16 16)⟩,⟨(R u93 Z1486 93),(R Z5980 u4 4),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R (R (R Z2459 u16 16) u47 47) u64 64),(R (R Z7282 u64 64) u128 128),(R (R (R Z2459 u16 16) u47 47) u64 64),(R (R (R Z2459 u16 16) u47 47) u64 64)⟩,Z3327⟩,⟨⟨(R u29 Z1044 29),Z5536,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6378,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2675,Z7647,Z2675,Z2675⟩,Z3688⟩,⟨⟨(R u20 (R u8 Z1207 8) 20),Z5643,(R u20 (R u8 Z1207 8) 20),(R u20 (R u8 Z1207 8) 20)⟩,⟨(R u102 Z1962 102),(R Z6753 u4 4),(R u102 Z1962 102),(R u102 Z1962 102)⟩,Z2873,Z4399⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z4499,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1251 u72 72),Z5668,(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨(R u39 Z2038 39),(R Z6806 u4 4),(R u39 Z2038 39),(R u39 Z2038 39)⟩,Z2953⟩,⟨⟨(R u65 Z440 65),Z5113,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1409,Z5788,Z1409,Z1409⟩,⟨(R u44 (R u12 Z2261 12) 44),(R Z7059 u7 7),(R u44 (R u12 Z2261 12) 44),(R u44 (R u12 Z2261 12) 44)⟩,Z3067⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z5467,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u29 Z1507 29),Z6036,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u49 Z2525 49),(R (R Z7361 u64 64) u128 128),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3462⟩,⟨⟨Z1121,Z5575,Z1121,Z1121⟩,⟨Z1789,Z6516,Z1789,Z1789⟩,⟨(R u102 Z2770 102),Z7710,(R u102 Z2770 102),(R u102 Z2770 102)⟩,Z3794⟩⟩,⟨⟨⟨Z88,Z4579,Z88,Z88⟩,⟨Z1328,Z5701,Z1328,Z1328⟩,⟨Z2133,(R Z6827 u4 4),Z2133,Z2133⟩,Z2984⟩,⟨⟨Z505,Z5153,Z505,Z505⟩,⟨Z1426,Z5853,Z1426,Z1426⟩,⟨(R u109 Z2322 109),(R Z7112 u7 7),(R u109 Z2322 109),(R u109 Z2322 109)⟩,(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨(R Z932 u84 84),Z5498,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u29 Z1555 29),Z6188,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2576 49),Z7533,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3542⟩,⟨⟨Z1147,Z5594,Z1147,Z1147⟩,⟨(R u44 Z1829 44),(R (R Z6628 u64 64) u128 128),(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨(R u39 Z2797 39),(R (R Z7786 u64 64) u128 128),(R u39 Z2797 39),(R u39 Z2797 39)⟩,Z3875⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u84 84),Z4696,(R (R Z190 u72 72) u84 84),(R (R Z190 u72 72) u84 84)⟩,⟨Z1353,Z5735,Z1353,Z1353⟩,⟨(R Z2186 u108 108),(R (R (R Z6855 u4 4) u64 64) u128 128),(R Z2186 u108 108),(R Z2186 u108 108)⟩,Z3005⟩,⟨⟨(R Z562 u76 76),Z5191,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R (R Z1464 u76 76) u84 84),Z5869,(R (R Z1464 u76 76) u84 84),(R (R Z1464 u76 76) u84 84)⟩,⟨(R u109 Z2359 109),(R (R (R Z7162 u7 7) u64 64) u128 128),(R u109 Z2359 109),(R u109 Z2359 109)⟩,(R (R Z3232 u47 47) u64 64)⟩,⟨⟨(R u20 Z991 20),Z5517,(R u20 Z991 20),(R u20 Z991 20)⟩,⟨(R Z1627 u16 16),Z6250,(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨Z2626,(R (R Z7596 u64 64) u128 128),Z2626,Z2626⟩,Z3632⟩,⟨⟨Z1194,Z5616,Z1194,Z1194⟩,⟨Z1867,(R (R Z6734 u4 4) u7 7),Z1867,Z1867⟩,Z2843,Z4167⟩⟩,⟨⟨⟨(R u102 Z291 102),Z5090,(R u102 Z291 102),(R u102 Z291 102)⟩,⟨Z1389,Z5770,Z1389,Z1389⟩,⟨(R Z2240 u108 108),Z6930,(R Z2240 u108 108),(R Z2240 u108 108)⟩,Z3038⟩,⟨⟨(R u80 Z710 80),Z5440,(R u80 Z710 80),(R u80 Z710 80)⟩,⟨(R u93 Z1490 93),(R Z5988 u4 4),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u49 Z2492 49),Z7308,(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3337⟩,⟨⟨(R u93 Z1076 93),Z5541,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6412,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R Z2679 u84 84),Z7657,(R Z2679 u84 84),(R Z2679 u84 84)⟩,Z3724⟩,⟨⟨(R u20 Z1212 20),Z5647,(R u20 Z1212 20),(R u20 Z1212 20)⟩,⟨(R u102 Z1969 102),(R Z6765 u4 4),(R u102 Z1969 102),(R u102 Z1969 102)⟩,Z2882,Z4415⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4455,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u8 Z1217 8),Z5652,(R u8 Z1217 8),(R u8 Z1217 8)⟩,⟨(R u102 Z1975 102),(R Z6773 u4 4),(R u102 Z1975 102),(R u102 Z1975 102)⟩,(R Z2890 u128 128)⟩,⟨⟨(R (R (R Z348 u72 72) u79 79) u103 103),Z5097,(R (R (R Z348 u72 72) u79 79) u103 103),(R (R (R Z348 u72 72) u79 79) u103 103)⟩,⟨Z1394,Z5775,Z1394,Z1394⟩,⟨(R u44 Z2247 44),(R (R Z6981 u64 64) u128 128),(R u44 Z2247 44),(R u44 Z2247 44)⟩,Z3046⟩,⟨⟨(R (R (R u15 (R Z747 u13 13) 15) u16 16) u47 47),Z5450,(R (R (R u15 (R Z747 u13 13) 15) u16 16) u47 47),(R (R (R u15 (R Z747 u13 13) 15) u16 16) u47 47)⟩,⟨(R u93 Z1495 93),(R Z5998 u4 4),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u113 Z2511 113),Z7326,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3395⟩,⟨⟨Z1095,Z5549,Z1095,Z1095⟩,⟨(R Z1733 u38 38),Z6452,(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨(R u113 Z2719 113),(R (R Z7677 u64 64) u128 128),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3739⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4527,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u93 Z1281 93),Z5689,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u8 Z2050 8),(R Z6814 u4 4),(R u8 Z2050 8),(R u8 Z2050 8)⟩,Z2965⟩,⟨⟨(R u12 Z462 12),Z5125,(R u12 Z462 12),(R u12 Z462 12)⟩,⟨Z1414,Z5842,Z1414,Z1414⟩,⟨(R u45 Z2306 45),(R Z7083 u7 7),(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3087⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5472,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1528 93),(R Z6118 u7 7),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2550 113),(R (R Z7387 u64 64) u128 128),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3489⟩,⟨⟨Z1132,Z5580,Z1132,Z1132⟩,⟨(R Z1813 u103 103),Z6560,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2775,(R (R Z7726 u64 64) u128 128),Z2775,Z2775⟩,Z3830⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4659,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1336,Z5706,Z1336,Z1336⟩,⟨Z2156,(R Z6833 u4 4),Z2156,Z2156⟩,Z2989⟩,⟨⟨(R Z511 u76 76),Z5174,(R Z511 u76 76),(R Z511 u76 76)⟩,⟨(R u20 Z1431 20),Z5858,(R u20 Z1431 20),(R u20 Z1431 20)⟩,⟨(R u109 Z2328 109),(R Z7124 u7 7),(R u109 Z2328 109),(R u109 Z2328 109)⟩,(R Z3179 u64 64)⟩,⟨⟨(R u20 Z944 20),Z5503,(R u20 Z944 20),(R u20 Z944 20)⟩,⟨(R u29 Z1566 29),Z6212,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u49 Z2591 49),(R (R Z7563 u64 64) u128 128),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3572⟩,⟨⟨(R Z1173 u7 7),Z5603,(R Z1173 u7 7),(R Z1173 u7 7)⟩,⟨Z1847,Z6692,Z1847,Z1847⟩,⟨Z2820,(R (R Z7816 u64 64) u128 128),Z2820,Z2820⟩,Z3880⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4704,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1358,Z5742,Z1358,Z1358⟩,⟨(R u44 Z2199 44),(R (R (R Z6873 u4 4) u64 64) u128 128),(R u44 Z2199 44),(R u44 Z2199 44)⟩,Z3023⟩,⟨⟨(R (R u12 (R Z586 u4 4) 12) u16 16),Z5424,(R (R u12 (R Z586 u4 4) 12) u16 16),(R (R u12 (R Z586 u4 4) 12) u16 16)⟩,⟨(R u29 Z1473 29),(R (R Z5958 u4 4) u7 7),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 (R u102 Z2364 102) 109),(R (R Z7214 u64 64) u128 128),(R u109 (R u102 Z2364 102) 109),(R u109 (R u102 Z2364 102) 109)⟩,(R Z3258 u128 128)⟩,⟨⟨(R u20 Z1000 20),Z5526,(R u20 Z1000 20),(R u20 Z1000 20)⟩,⟨(R (R Z1632 u16 16) u64 64),Z6280,(R (R Z1632 u16 16) u64 64),(R (R Z1632 u16 16) u64 64)⟩,⟨Z2659,(R (R Z7622 u64 64) u128 128),Z2659,Z2659⟩,Z3644⟩,⟨⟨Z1199,Z5636,Z1199,Z1199⟩,⟨(R u109 (R u102 Z1905 102) 109),(R (R Z6742 u4 4) u7 7),(R u109 (R u102 Z1905 102) 109),(R u109 (R u102 Z1905 102) 109)⟩,Z2856,Z4187⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4471,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u8 Z1221 8),Z5659,(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨(R (R u39 (R Z1999 u7 7) 39) u47 47),(R Z6794 u4 4),(R (R u39 (R Z1999 u7 7) 39) u47 47),(R (R u39 (R Z1999 u7 7) 39) u47 47)⟩,(R u113 Z2921 113)⟩,⟨⟨(R u8 Z369 8),Z5101,(R u8 Z369 8),(R u8 Z369 8)⟩,⟨Z1401,Z5780,Z1401,Z1401⟩,⟨(R u44 (R u12 Z2252 12) 44),Z7003,(R u44 (R u12 Z2252 12) 44),(R u44 (R u12 Z2252 12) 44)⟩,Z3050⟩,⟨⟨(R u80 (R (R (R Z824 u72 72) u76 76) u79 79) 80),Z5457,(R u80 (R (R (R Z824 u72 72) u76 76) u79 79) 80),(R u80 (R (R (R Z824 u72 72) u76 76) u79 79) 80)⟩,⟨Z1500,(R Z6012 u4 4),Z1500,Z1500⟩,⟨(R u113 Z2515 113),(R (R Z7342 u64 64) u128 128),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3451⟩,⟨⟨Z1108,Z5568,Z1108,Z1108⟩,⟨(R u102 Z1749 102),(R (R Z6490 u64 64) u128 128),(R u102 Z1749 102),(R u102 Z1749 102)⟩,⟨Z2736,(R (R Z7687 u64 64) u128 128),Z2736,Z2736⟩,Z3759⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4543,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u93 Z1293 93),Z5694,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2073,(R Z6819 u4 4),Z2073,Z2073⟩,Z2973⟩,⟨⟨(R u12 Z475 12),Z5135,(R u12 Z475 12),(R u12 Z475 12)⟩,⟨(R u20 Z1418 20),Z5846,(R u20 Z1418 20),(R u20 Z1418 20)⟩,⟨(R u109 Z2315 109),(R Z7096 u7 7),(R u109 Z2315 109),(R u109 Z2315 109)⟩,(R (R Z3101 u108 108) u128 128)⟩,⟨⟨(R u20 Z897 20),Z5491,(R u20 Z897 20),(R u20 Z897 20)⟩,⟨(R u93 Z1532 93),(R Z6136 u7 7),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u113 Z2554 113),Z7492,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3512⟩,⟨⟨Z1139,Z5584,Z1139,Z1139⟩,⟨Z1818,Z6572,Z1818,Z1818⟩,⟨(R u102 Z2779 102),Z7739,(R u102 Z2779 102),(R u102 Z2779 102)⟩,Z3848⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4675,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1344,Z5712,Z1344,Z1344⟩,⟨Z2172,(R (R (R Z6838 u4 4) u64 64) u128 128),Z2172,Z2172⟩,Z2993⟩,⟨⟨(R u12 Z522 12),Z5181,(R u12 Z522 12),(R u12 Z522 12)⟩,⟨Z1443,Z5862,Z1443,Z1443⟩,⟨(R u45 Z2333 45),(R (R (R Z7136 u7 7) u64 64) u128 128),(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3183⟩,⟨⟨Z981,Z5507,Z981,Z981⟩,⟨(R u93 Z1580 93),(R (R Z6231 u64 64) u128 128),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2605 113),Z7569,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3595⟩,⟨⟨Z1179,Z5607,Z1179,Z1179⟩,⟨Z1854,(R Z6715 u4 4),Z1854,Z1854⟩,⟨(R Z2834 u103 103),(R (R Z7850 u64 64) u128 128),(R Z2834 u103 103),(R Z2834 u103 103)⟩,Z3884⟩⟩,⟨⟨⟨Z244,Z4715,Z244,Z244⟩,⟨Z1380,Z5746,Z1380,Z1380⟩,⟨Z2230,(R Z6885 u7 7),Z2230,Z2230⟩,Z3030⟩,⟨⟨Z671,Z5428,Z671,Z671⟩,⟨(R u29 (R Z1483 u13 13) 29),(R Z5974 u4 4),(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨(R u109 Z2420 109),Z7239,(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3263⟩,⟨⟨(R u20 (R Z1014 u4 4) 20),Z5530,(R u20 (R Z1014 u4 4) 20),(R u20 (R Z1014 u4 4) 20)⟩,⟨(R u80 Z1646 80),Z6350,(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨Z2666,Z7638,Z2666,Z2666⟩,Z3680⟩,⟨⟨(R u8 Z1204 8),Z5640,(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨(R u102 Z1953 102),(R Z6750 u4 4),(R u102 Z1953 102),(R u102 Z1953 102)⟩,Z2867,Z4351⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4495,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1242,Z5665,Z1242,Z1242⟩,⟨Z2030,(R Z6802 u4 4),Z2030,Z2030⟩,(R u113 Z2934 113)⟩,⟨⟨(R (R u8 (R (R Z378 u4 4) u7 7) 8) u16 16),Z5109,(R (R u8 (R (R Z378 u4 4) u7 7) 8) u16 16),(R (R u8 (R (R Z378 u4 4) u7 7) 8) u16 16)⟩,⟨Z1406,Z5785,Z1406,Z1406⟩,⟨(R u44 (R u12 Z2258 12) 44),(R (R (R Z7052 u7 7) u64 64) u128 128),(R u44 (R u12 Z2258 12) 44),(R u44 (R u12 Z2258 12) 44)⟩,(R u44 Z3060 44)⟩,⟨⟨(R u80 (R (R Z829 u72 72) u76 76) 80),Z5461,(R u80 (R (R Z829 u72 72) u76 76) 80),(R u80 (R (R Z829 u72 72) u76 76) 80)⟩,⟨(R u29 Z1504 29),(R Z6024 u4 4),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨Z2522,(R (R Z7352 u64 64) u128 128),Z2522,Z2522⟩,Z3456⟩,⟨⟨Z1117,Z5572,Z1117,Z1117⟩,⟨Z1762,Z6504,Z1762,Z1762⟩,⟨Z2764,Z7702,Z2764,Z2764⟩,Z3765⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4567,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1322,Z5698,Z1322,Z1322⟩,⟨(R u109 Z2116 109),(R Z6824 u4 4),(R u109 Z2116 109),(R u109 Z2116 109)⟩,Z2979⟩,⟨⟨Z502,Z5150,Z502,Z502⟩,⟨(R u12 Z1423 12),Z5850,(R u12 Z1423 12),(R u12 Z1423 12)⟩,⟨(R u109 Z2319 109),(R (R (R Z7106 u7 7) u64 64) u128 128),(R u109 Z2319 109),(R u109 Z2319 109)⟩,(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨Z929,Z5495,Z929,Z929⟩,⟨(R u93 Z1536 93),Z6172,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u113 Z2558 113),Z7513,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3534⟩,⟨⟨Z1144,Z5588,Z1144,Z1144⟩,⟨(R u44 Z1823 44),Z6620,(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨Z2792,(R (R Z7762 u64 64) u128 128),Z2792,Z2792⟩,Z3868⟩⟩,⟨⟨⟨Z139,Z4691,Z139,Z139⟩,⟨Z1348,Z5716,Z1348,Z1348⟩,⟨(R Z2183 u108 108),(R (R (R Z6847 u4 4) u64 64) u128 128),(R Z2183 u108 108),(R Z2183 u108 108)⟩,Z2997⟩,⟨⟨(R (R Z559 u76 76) u79 79),Z5187,(R (R Z559 u76 76) u79 79),(R (R Z559 u76 76) u79 79)⟩,⟨(R Z1461 u84 84),Z5866,(R Z1461 u84 84),(R Z1461 u84 84)⟩,⟨(R u109 Z2356 109),(R Z7150 u7 7),(R u109 Z2356 109),(R u109 Z2356 109)⟩,(R Z3208 u128 128)⟩,⟨⟨(R Z986 u84 84),Z5514,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R u93 Z1592 93),Z6244,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2615 113),(R (R Z7577 u64 64) u128 128),(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3618⟩,⟨⟨Z1184,Z5613,Z1184,Z1184⟩,⟨Z1863,(R Z6729 u4 4),Z1863,Z1863⟩,(R Z2839 u103 103),Z4147⟩⟩,⟨⟨⟨(R u102 Z282 102),Z4731,(R u102 Z282 102),(R u102 Z282 102)⟩,⟨Z1385,Z5752,Z1385,Z1385⟩,⟨(R Z2237 u108 108),Z6919,(R Z2237 u108 108),(R Z2237 u108 108)⟩,Z3034⟩,⟨⟨(R (R Z695 u13 13) u16 16),Z5437,(R (R Z695 u13 13) u16 16),(R (R Z695 u13 13) u16 16)⟩,⟨(R u93 Z1487 93),(R Z5982 u4 4),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u80 Z2470 80),(R (R Z7289 u64 64) u128 128),(R u80 Z2470 80),(R u80 Z2470 80)⟩,Z3331⟩,⟨⟨(R u29 Z1050 29),Z5537,(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6402,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R Z2676 u84 84),(R (R Z7651 u64 64) u128 128),(R Z2676 u84 84),(R Z2676 u84 84)⟩,Z3710⟩,⟨⟨(R u8 Z1209 8),Z5644,(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨(R u102 Z1963 102),(R Z6756 u4 4),(R u102 Z1963 102),(R u102 Z1963 102)⟩,Z2876,Z4402⟩⟩⟩,⟨⟨⟨⟨Z35,Z4503,Z35,Z35⟩,⟨(R (R Z1252 u72 72) u84 84),Z5669,(R (R Z1252 u72 72) u84 84),(R (R Z1252 u72 72) u84 84)⟩,⟨(R u39 (R u8 Z2039 8) 39),(R Z6807 u4 4),(R u39 (R u8 Z2039 8) 39),(R u39 (R u8 Z2039 8) 39)⟩,Z2958⟩,⟨⟨(R u65 Z441 65),Z5114,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1410,Z5838,Z1410,Z1410⟩,⟨(R u44 (R u12 Z2262 12) 44),(R Z7060 u7 7),(R u44 (R u12 Z2262 12) 44),(R u44 (R u12 Z2262 12) 44)⟩,(R u44 Z3068 44)⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z5468,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u29 Z1508 29),(R (R Z6098 u64 64) u128 128),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u49 Z2526 49),Z7362,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3463⟩,⟨⟨Z1122,Z5576,Z1122,Z1122⟩,⟨Z1799,Z6520,Z1799,Z1799⟩,⟨Z2771,(R (R Z7711 u64 64) u128 128),Z2771,Z2771⟩,Z3799⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4583,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1329,Z5702,Z1329,Z1329⟩,⟨Z2136,(R (R (R Z6828 u4 4) u64 64) u128 128),Z2136,Z2136⟩,Z2985⟩,⟨⟨(R Z506 u76 76),Z5154,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R u20 (R u12 Z1427 12) 20),Z5854,(R u20 (R u12 Z1427 12) 20),(R u20 (R u12 Z1427 12) 20)⟩,⟨(R u109 Z2323 109),(R Z7115 u7 7),(R u109 Z2323 109),(R u109 Z2323 109)⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨(R Z933 u84 84),Z5499,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R u29 (R u15 Z1556 15) 29),Z6190,(R u29 (R u15 Z1556 15) 29),(R u29 (R u15 Z1556 15) 29)⟩,⟨(R u49 Z2577 49),(R (R Z7538 u64 64) u128 128),(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3563⟩,⟨⟨Z1148,Z5595,Z1148,Z1148⟩,⟨Z1830,(R (R Z6670 u64 64) u128 128),Z1830,Z1830⟩,⟨(R u39 Z2807 39),(R (R Z7790 u64 64) u128 128),(R u39 Z2807 39),(R u39 Z2807 39)⟩,Z3876⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),Z4699,(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨Z1354,Z5737,Z1354,Z1354⟩,⟨(R Z2188 u108 108),(R Z6857 u4 4),(R Z2188 u108 108),(R Z2188 u108 108)⟩,Z3006⟩,⟨⟨(R (R Z563 u76 76) u79 79),Z5192,(R (R Z563 u76 76) u79 79),(R (R Z563 u76 76) u79 79)⟩,⟨(R (R Z1465 u76 76) u84 84),Z5870,(R (R Z1465 u76 76) u84 84),(R (R Z1465 u76 76) u84 84)⟩,⟨(R u109 (R u102 Z2360 102) 109),(R (R (R Z7166 u7 7) u64 64) u128 128),(R u109 (R u102 Z2360 102) 109),(R u109 (R u102 Z2360 102) 109)⟩,(R (R Z3234 u47 47) u64 64)⟩,⟨⟨(R u20 Z993 20),Z5518,(R u20 Z993 20),(R u20 Z993 20)⟩,⟨(R Z1628 u64 64),Z6252,(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨Z2628,Z7599,Z2628,Z2628⟩,Z3633⟩,⟨⟨Z1195,Z5632,Z1195,Z1195⟩,⟨(R Z1868 u108 108),(R (R Z6735 u4 4) u7 7),(R Z1868 u108 108),(R Z1868 u108 108)⟩,Z2846,Z4171⟩⟩,⟨⟨⟨(R u102 Z292 102),Z5091,(R u102 Z292 102),(R u102 Z292 102)⟩,⟨Z1390,Z5771,Z1390,Z1390⟩,⟨Z2241,(R (R Z6931 u64 64) u128 128),Z2241,Z2241⟩,Z3042⟩,⟨⟨(R u80 Z711 80),Z5442,(R u80 Z711 80),(R u80 Z711 80)⟩,⟨(R u93 Z1491 93),(R Z5990 u4 4),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u49 Z2505 49),Z7309,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3339⟩,⟨⟨(R u93 Z1077 93),Z5544,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6420,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R Z2680 u84 84),(R (R Z7659 u64 64) u128 128),(R Z2680 u84 84),(R Z2680 u84 84)⟩,Z3729⟩,⟨⟨(R u20 (R u8 Z1213 8) 20),Z5648,(R u20 (R u8 Z1213 8) 20),(R u20 (R u8 Z1213 8) 20)⟩,⟨(R u102 Z1971 102),(R Z6766 u4 4),(R u102 Z1971 102),(R u102 Z1971 102)⟩,Z2885,Z4427⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28195 ok28195)
